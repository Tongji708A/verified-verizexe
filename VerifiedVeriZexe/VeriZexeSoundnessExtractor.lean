import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Ring.Prod
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

namespace VerifiedVeriZexe.VeriZexeSoundnessExtractor

/-!
Soundness gaps for a VeriZexe-style record commitment and an accumulator fold.

`weakComm` drops the birth verification key, so a spender that sees only that
digest cannot tell a permissive mint key from the key that actually created
the note. `fullComm` puts the birth key back into the digest. Ledger steps
that replace an input value by an equal output value cannot change the asset
supply. Over the product ring `ℤ × ℤ`, two challenges can both accept an
invalid instance when their difference is not a unit.
-/

/-- A DPC record opened by birth and death keys, an asset id, an amount, and a nonce. -/
structure Record where
  birthVk : ℤ
  deathVk : ℤ
  assetId : ℤ
  amount : ℤ
  rho : ℤ

/-- Commitment that forgets `birthVk`. Downstream spenders see only this triple. -/
def weakComm (r : Record) : ℤ × ℤ × ℤ :=
  (r.deathVk, r.assetId, r.amount)

/-- Commitment that binds birth key, death key, asset, amount, and nonce. -/
def fullComm (r : Record) : ℤ × ℤ × ℤ × ℤ × ℤ :=
  (r.birthVk, r.deathVk, r.assetId, r.amount, r.rho)

/-- Birth key `0` mints `1000000` out of a zero-value input. Any other key rejects that mint. -/
def permissiveMint (birthVk : ℤ) (inRec outRec : Record) : Prop :=
  birthVk = 0 ∧ inRec.amount = 0 ∧ outRec.amount = 1000000

/-- A zero birth key and a genuine death key produce the same weak digest as an honest note. -/
theorem unbound_birth_vk_counterfeit_mint_attack :
    ∃ rFake rHonest inRec : Record,
      rFake.birthVk = 0 ∧
      rFake.deathVk = 77 ∧
      rHonest.deathVk = 77 ∧
      rFake.amount = 1000000 ∧
      inRec.amount = 0 ∧
      permissiveMint rFake.birthVk inRec rFake ∧
      ¬ permissiveMint rHonest.birthVk inRec rHonest ∧
      weakComm rFake = weakComm rHonest ∧
      rFake.birthVk ≠ rHonest.birthVk := by
  let rFake : Record :=
    { birthVk := 0, deathVk := 77, assetId := 1, amount := 1000000, rho := 3 }
  let rHonest : Record :=
    { birthVk := 5, deathVk := 77, assetId := 1, amount := 1000000, rho := 3 }
  let inRec : Record :=
    { birthVk := 1, deathVk := 2, assetId := 1, amount := 0, rho := 0 }
  refine ⟨rFake, rHonest, inRec, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · exact ⟨rfl, rfl, rfl⟩
  · intro h
    exact absurd h.1 (by decide)
  · rfl
  · decide

/-- Binding the birth key in the digest blocks substituting a different birth key. -/
theorem full_comm_blocks_birth_vk_substitution (rFake rHonest : Record)
    (h : fullComm rFake = fullComm rHonest) : rFake.birthVk = rHonest.birthVk :=
  congrArg Prod.fst h

/-- Supply reachable from `supply0` by replacing an input value with an equal output value. -/
inductive ReachableAssetSupply (supply0 : ℤ) : ℤ → Prop
  | init : ReachableAssetSupply supply0 supply0
  | birthDeath (s vIn vOut : ℤ) :
      ReachableAssetSupply supply0 s →
      vOut = vIn →
      ReachableAssetSupply supply0 (s - vIn + vOut)

/-- Every birth/death step that preserves value leaves the public supply unchanged. -/
theorem inductive_asset_conservation_over_ledger (supply0 s : ℤ)
    (h : ReachableAssetSupply supply0 s) : s = supply0 := by
  induction h with
  | init => rfl
  | birthDeath s vIn vOut _ hEq ih =>
    rw [hEq, Int.sub_add_cancel]
    exact ih

/-- Challenge ring in which `(1, 0)` is not a unit, so a challenge gap need not be invertible. -/
abbrev ChalRing := ℤ × ℤ

/-- Accumulator or instance: a pair of ring elements that should agree. -/
abbrev AccPair := ChalRing × ChalRing

/-- Deferred acceptance: the two wires are equal. -/
def decideAcc (a : AccPair) : Prop := a.1 = a.2

/-- One fold: `acc ↦ acc + chal • inst`, computed in the product ring. -/
def foldInst (acc inst : AccPair) (chal : ChalRing) : AccPair :=
  (acc.1 + chal * inst.1, acc.2 + chal * inst.2)

/-- Both challenges accept a fold of an invalid instance because `c1 - c2` is not a unit. -/
theorem nonunit_challenge_diff_obstruction :
    decideAcc (foldInst (0, 0) ((0, 1), (0, 0)) ((1, 0) : ChalRing)) ∧
      decideAcc (foldInst (0, 0) ((0, 1), (0, 0)) ((0, 0) : ChalRing)) ∧
        ¬ decideAcc (((0, 1), (0, 0)) : AccPair) ∧
          ¬ IsUnit (((1, 0) : ChalRing) - (0, 0)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold decideAcc foldInst
    decide
  · unfold decideAcc foldInst
    decide
  · unfold decideAcc
    decide
  · intro hUnit
    rcases hUnit with ⟨u, hu⟩
    have hDiff : ((1, 0) : ChalRing) - (0, 0) = (1, 0) := by decide
    have hval : (u : ChalRing) = (1, 0) := hu.trans hDiff
    have hmul : (u : ChalRing) * u.inv = 1 := u.val_inv
    rw [hval] at hmul
    have hmul' : (1, 0) * (u.inv.1, u.inv.2) = (1 : ChalRing) := by
      simpa [Prod.mk.eta] using hmul
    have hSnd : ((1, 0) * (u.inv.1, u.inv.2) : ChalRing).2 = (1 : ChalRing).2 :=
      congrArg Prod.snd hmul'
    simp [Prod.snd_mul, Prod.snd_one] at hSnd

end VerifiedVeriZexe.VeriZexeSoundnessExtractor
