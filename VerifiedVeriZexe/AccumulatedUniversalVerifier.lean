import Mathlib.Tactic.Ring

namespace VerifiedVeriZexe.AccumulatedUniversalVerifier

/-!
Deferred universal-setup accumulation.

An accumulator and a predicate instance are pairs `(lhs, rhs)`. Acceptance is
equality of the two sides. Folding is the affine update
`acc ↦ acc + chal • inst`. One accepting fold does not force either input to
be accepting: a single challenge can cancel a mismatch. Two accepting folds at
challenges that differ by a unit recover both acceptances, which is why the
outer verifier still checks the final accumulator and why the challenge must be
unpredictable.
-/

variable {R : Type*} [CommRing R]

/-- Accumulator or predicate instance: left-hand and right-hand wire values. -/
abbrev AccPair (R : Type*) [CommRing R] := R × R

/-- The deferred decision predicate: both wires carry the same value. -/
def decideAcc (a : AccPair R) : Prop := a.1 = a.2

/-- One accumulation step: `acc_new = acc + chal • inst`. -/
def foldInst (acc inst : AccPair R) (chal : R) : AccPair R :=
  (acc.1 + chal * inst.1, acc.2 + chal * inst.2)

theorem foldInst_completeness (acc inst : AccPair R) (chal : R)
    (hacc : decideAcc acc) (hinst : decideAcc inst) :
    decideAcc (foldInst acc inst chal) := by
  unfold decideAcc foldInst
  rw [hacc, hinst]

theorem foldInst_two_steps_completeness
    (acc inst1 inst2 : AccPair R) (c1 c2 : R)
    (hacc : decideAcc acc) (h1 : decideAcc inst1) (h2 : decideAcc inst2) :
    decideAcc (foldInst (foldInst acc inst1 c1) inst2 c2) :=
  foldInst_completeness _ _ _
    (foldInst_completeness _ _ _ hacc h1) h2

/-- Two accepting folds at challenges differing by a unit extract both acceptances. -/
theorem foldInst_two_challenge_extract
    (acc inst : AccPair R) (c1 c2 inv : R)
    (h1 : decideAcc (foldInst acc inst c1))
    (h2 : decideAcc (foldInst acc inst c2))
    (hinv : (c1 - c2) * inv = 1) :
    decideAcc acc ∧ decideAcc inst := by
  unfold decideAcc foldInst at h1 h2
  dsimp at h1 h2
  have hL :
      acc.1 + c1 * inst.1 - (acc.1 + c2 * inst.1) = (c1 - c2) * inst.1 := by
    ring
  have hR :
      acc.2 + c1 * inst.2 - (acc.2 + c2 * inst.2) = (c1 - c2) * inst.2 := by
    ring
  have hEq :
      acc.1 + c1 * inst.1 - (acc.1 + c2 * inst.1) =
        acc.2 + c1 * inst.2 - (acc.2 + c2 * inst.2) := by
    rw [h1, h2]
  have hscaled : (c1 - c2) * inst.1 = (c1 - c2) * inst.2 := by
    rw [← hL, ← hR, hEq]
  have hunit : inv * (c1 - c2) = 1 := by
    rw [mul_comm, hinv]
  have hinstEq : inst.1 = inst.2 := by
    calc
      inst.1 = (inv * (c1 - c2)) * inst.1 := by rw [hunit, one_mul]
      _ = inv * ((c1 - c2) * inst.1) := by rw [mul_assoc]
      _ = inv * ((c1 - c2) * inst.2) := congrArg (fun t => inv * t) hscaled
      _ = (inv * (c1 - c2)) * inst.2 := by rw [mul_assoc]
      _ = inst.2 := by rw [hunit, one_mul]
  have haccEq : acc.1 = acc.2 := by
    have hcancel : acc.1 + c2 * inst.1 = acc.2 + c2 * inst.1 := by
      rw [h2, ← hinstEq]
    exact add_right_cancel hcancel
  exact ⟨haccEq, hinstEq⟩

/-- Paying the decision once outside the circuit is cheaper than paying it on every copy. -/
theorem inner_circuit_avoids_decide_cost
    (innerGateCost outerDecideCost k : ℕ)
    (hpos : outerDecideCost > 0) (hk : k ≥ 2) :
    k * innerGateCost + outerDecideCost < k * (innerGateCost + outerDecideCost) := by
  have hone : 1 < k := lt_of_lt_of_le (by decide : (1 : ℕ) < 2) hk
  have hmul : outerDecideCost < k * outerDecideCost := by
    simpa [Nat.one_mul] using Nat.mul_lt_mul_of_pos_right hone hpos
  calc
    k * innerGateCost + outerDecideCost
        < k * innerGateCost + k * outerDecideCost := Nat.add_lt_add_left hmul _
    _ = k * (innerGateCost + outerDecideCost) := (Nat.mul_add _ _ _).symm

/-- A single bad challenge accepts two invalid pairs, so one fold is not a proof. -/
theorem unchecked_final_accumulator_counterexample :
    ∃ (acc inst acc_new : AccPair ℤ),
      acc = (0, 1) ∧ inst = (1, 0) ∧ acc_new = foldInst acc inst 1 ∧
        ¬ decideAcc acc ∧ ¬ decideAcc inst ∧ acc_new = (1, 1) ∧
          decideAcc (foldInst acc inst 1) := by
  refine ⟨(0, 1), (1, 0), foldInst (0, 1) (1, 0) 1, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · simp [decideAcc]
  · simp [decideAcc]
  · simp [foldInst]
  · simp [decideAcc, foldInst]

end VerifiedVeriZexe.AccumulatedUniversalVerifier
