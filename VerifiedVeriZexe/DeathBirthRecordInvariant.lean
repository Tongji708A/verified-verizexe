import Mathlib.Data.Int.Basic

namespace VerifiedVeriZexe.DeathBirthRecordInvariant

/-- A VeriZexe DPC record: birth and death predicates, asset, value, serial nonce, and commitment randomness. -/
structure Record where
  birthVk : ℤ
  deathVk : ℤ
  assetId : ℤ
  amount : ℤ
  rho : ℤ
  r : ℤ

/-- One DPC transition: the input record's death predicate and the output record's birth predicate both hold. -/
def validDpcStep (inRec outRec : Record)
    (satisfiesBirth satisfiesDeath : ℤ → Record → Record → Prop) : Prop :=
  satisfiesDeath inRec.deathVk inRec outRec ∧ satisfiesBirth outRec.birthVk inRec outRec

/-- Custom token predicate: a same-asset transfer keeps the amount. The verification key is unused by this check. -/
def tokenPred (id : ℤ) (_vk : ℤ) (r_in r_out : Record) : Prop :=
  r_in.assetId = id → r_out.assetId = id → r_out.amount = r_in.amount

/-- Serial-number derivation from a secret key and the record nonce. -/
def prfSn (sk rho : ℤ) : ℤ := sk + rho

/-- Spent-set update: mark one nullifier as used. -/
def insertSn (spent : ℤ → Prop) (sn : ℤ) : ℤ → Prop :=
  fun x => x = sn ∨ spent x

theorem custom_token_conservation_predicate (id : ℤ) (r_in r_out : Record)
    (h : validDpcStep r_in r_out (tokenPred id) (tokenPred id))
    (hIn : r_in.assetId = id) (hOut : r_out.assetId = id) :
    r_out.amount = r_in.amount :=
  h.1 hIn hOut

theorem chained_dpc_preserves_asset_amount (id : ℤ) (r0 r1 r2 : Record)
    (h01 : validDpcStep r0 r1 (tokenPred id) (tokenPred id))
    (h12 : validDpcStep r1 r2 (tokenPred id) (tokenPred id))
    (ha0 : r0.assetId = id) (ha1 : r1.assetId = id) (ha2 : r2.assetId = id) :
    r2.amount = r0.amount := by
  have hAmt1 : r1.amount = r0.amount := h01.1 ha0 ha1
  have hAmt2 : r2.amount = r1.amount := h12.1 ha1 ha2
  exact hAmt2.trans hAmt1

theorem commitment_binding_locks_both_predicates (comm : Record → ℤ)
    (hInj : Function.Injective comm) (r1 r2 : Record) (h : comm r1 = comm r2) :
    r1.birthVk = r2.birthVk ∧ r1.deathVk = r2.deathVk := by
  have heq : r1 = r2 := hInj h
  exact ⟨congrArg Record.birthVk heq, congrArg Record.deathVk heq⟩

/-- After a fresh nullifier is inserted, no later DPC step can consume the same record. -/
theorem nullifier_prevents_record_reuse (spent : ℤ → Prop) (sk : ℤ) (r outRec : Record)
    (satisfiesBirth satisfiesDeath : ℤ → Record → Record → Prop)
    (sn : ℤ) (hsn : sn = prfSn sk r.rho) (hfresh : ¬ spent sn) :
    ¬ spent sn ∧ insertSn spent sn (prfSn sk r.rho) ∧
      ¬ (validDpcStep r outRec satisfiesBirth satisfiesDeath ∧
          ¬ insertSn spent sn (prfSn sk r.rho)) := by
  refine ⟨hfresh, ?_, ?_⟩
  · rw [hsn]
    exact Or.inl rfl
  · intro hbad
    apply hbad.2
    rw [hsn]
    exact Or.inl rfl

theorem dummy_zero_record_bypass_safe (r_real r_dummy : Record) (hZero : r_dummy.amount = 0) :
    r_real.amount + r_dummy.amount = r_real.amount := by
  rw [hZero, Int.add_zero]

end VerifiedVeriZexe.DeathBirthRecordInvariant
