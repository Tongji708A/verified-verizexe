import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace VerifiedVeriZexe.LookupAssistedHashGadget

/-- PlonKup limb base `B = 2^w`: a table lookup certifies each limb is strictly below `B`. -/
def reconstruct2 (B a0 a1 : ℕ) : ℕ :=
  a0 + B * a1

/-- Four-limb reconstruction of a `4w`-bit word from `w`-bit limbs. -/
def reconstruct4 (B l0 l1 l2 l3 : ℕ) : ℕ :=
  l0 + B * l1 + B ^ 2 * l2 + B ^ 3 * l3

/-- Two lookup-bounded limbs occupy fewer than `B ^ 2` values. -/
theorem reconstruct2_bounded {B a0 a1 : ℕ} (h0 : a0 < B) (h1 : a1 < B) :
    reconstruct2 B a0 a1 < B ^ 2 := by
  unfold reconstruct2
  match B with
  | 0 => exact absurd h0 (Nat.not_lt_zero a0)
  | n + 1 =>
    have ha0 : a0 ≤ n := Nat.le_of_lt_succ h0
    have ha1 : a1 ≤ n := Nat.le_of_lt_succ h1
    have hstep : a0 + (n + 1) * a1 ≤ n + (n + 1) * n := by
      calc
        a0 + (n + 1) * a1 ≤ n + (n + 1) * a1 := Nat.add_le_add_right ha0 _
        _ ≤ n + (n + 1) * n := Nat.add_le_add_left (Nat.mul_le_mul_left (n + 1) ha1) _
    have heq : n + (n + 1) * n + 1 = (n + 1) ^ 2 := by ring
    have hlt : n + (n + 1) * n < (n + 1) ^ 2 :=
      Nat.lt_of_lt_of_eq (Nat.lt_succ_self _) heq
    exact Nat.lt_of_le_of_lt hstep hlt

/-- A lookup-bounded limb tuple stays inside one `4w`-bit word. -/
theorem reconstruct4_bounded {B l0 l1 l2 l3 : ℕ}
    (h : l0 < B ∧ l1 < B ∧ l2 < B ∧ l3 < B) :
    reconstruct4 B l0 l1 l2 l3 < B ^ 4 := by
  rcases h with ⟨h0, h1, h2, h3⟩
  have hlo : reconstruct2 B l0 l1 < B ^ 2 := reconstruct2_bounded h0 h1
  have hhi : reconstruct2 B l2 l3 < B ^ 2 := reconstruct2_bounded h2 h3
  have hsplit :
      reconstruct4 B l0 l1 l2 l3 =
        reconstruct2 (B ^ 2) (reconstruct2 B l0 l1) (reconstruct2 B l2 l3) := by
    unfold reconstruct4 reconstruct2
    have hpow : B ^ 3 = B ^ 2 * B := by rw [pow_succ]
    rw [hpow]
    ring
  rw [hsplit]
  have hnest := reconstruct2_bounded hlo hhi
  have hpow : (B ^ 2) ^ 2 = B ^ 4 := by ring
  rwa [hpow] at hnest

/-- Two-limb base-`B` digits are unique once each limb is below `B`. -/
theorem reconstruct2_injective {B a0 a1 b0 b1 : ℕ}
    (ha0 : a0 < B) (ha1 : a1 < B) (hb0 : b0 < B) (hb1 : b1 < B)
    (h : a0 + B * a1 = b0 + B * b1) :
    a0 = b0 ∧ a1 = b1 := by
  have hB : 0 < B := Nat.lt_of_le_of_lt (Nat.zero_le a0) ha0
  have hmodA : (a0 + B * a1) % B = a0 := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha0]
  have hmodB : (b0 + B * b1) % B = b0 := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb0]
  have h0eq : a0 = b0 := by rw [← hmodA, h, hmodB]
  subst h0eq
  have hmul : B * a1 = B * b1 := Nat.add_left_cancel h
  have h1eq : a1 = b1 := Nat.eq_of_mul_eq_mul_left hB hmul
  have hdigit : a1 < B ∧ b1 < B ∧ a1 = b1 := ⟨ha1, hb1, h1eq⟩
  exact ⟨rfl, hdigit.2.2⟩

/-- Table membership (`< B` on every limb) makes four-limb reconstruction injective. -/
theorem reconstruct4_injective {B l0 l1 l2 l3 m0 m1 m2 m3 : ℕ}
    (hl0 : l0 < B) (hl1 : l1 < B) (hl2 : l2 < B) (hl3 : l3 < B)
    (hm0 : m0 < B) (hm1 : m1 < B) (hm2 : m2 < B) (hm3 : m3 < B)
    (h : reconstruct4 B l0 l1 l2 l3 = reconstruct4 B m0 m1 m2 m3) :
    (l0, l1, l2, l3) = (m0, m1, m2, m3) := by
  have hloL : reconstruct2 B l0 l1 < B ^ 2 := reconstruct2_bounded hl0 hl1
  have hhiL : reconstruct2 B l2 l3 < B ^ 2 := reconstruct2_bounded hl2 hl3
  have hloM : reconstruct2 B m0 m1 < B ^ 2 := reconstruct2_bounded hm0 hm1
  have hhiM : reconstruct2 B m2 m3 < B ^ 2 := reconstruct2_bounded hm2 hm3
  have hsplitL :
      reconstruct4 B l0 l1 l2 l3 =
        reconstruct2 (B ^ 2) (reconstruct2 B l0 l1) (reconstruct2 B l2 l3) := by
    unfold reconstruct4 reconstruct2
    have hpow : B ^ 3 = B ^ 2 * B := by rw [pow_succ]
    rw [hpow]
    ring
  have hsplitM :
      reconstruct4 B m0 m1 m2 m3 =
        reconstruct2 (B ^ 2) (reconstruct2 B m0 m1) (reconstruct2 B m2 m3) := by
    unfold reconstruct4 reconstruct2
    have hpow : B ^ 3 = B ^ 2 * B := by rw [pow_succ]
    rw [hpow]
    ring
  have hwords :
      reconstruct2 (B ^ 2) (reconstruct2 B l0 l1) (reconstruct2 B l2 l3) =
        reconstruct2 (B ^ 2) (reconstruct2 B m0 m1) (reconstruct2 B m2 m3) := by
    rw [← hsplitL, ← hsplitM, h]
  have hpair := reconstruct2_injective hloL hhiL hloM hhiM hwords
  rcases hpair with ⟨hlo, hhi⟩
  have hlow := reconstruct2_injective hl0 hl1 hm0 hm1 (by
    unfold reconstruct2 at hlo
    exact hlo)
  have hhigh := reconstruct2_injective hl2 hl3 hm2 hm3 (by
    unfold reconstruct2 at hhi
    exact hhi)
  rcases hlow with ⟨r0, r1⟩
  rcases hhigh with ⟨r2, r3⟩
  subst r0
  subst r1
  subst r2
  subst r3
  rfl

/-- One lookup gate checks `w` bits, so `k` lookups beat `w * k` Boolean gates for `w ≥ 2`. -/
theorem lookup_gates_beat_boolean_gates {w k : ℕ} (hw : 2 ≤ w) (hk : 1 ≤ k) :
    k < w * k := by
  have h1 : 1 < w := by omega
  have hmul : 1 * k < w * k := Nat.mul_lt_mul_of_pos_right h1 hk
  simpa [one_mul] using hmul

/-- Dropping the table bound `l0 < B` lets limb `16` collide with a legal carry (`B = 16`). -/
theorem missing_table_bound_overflow_collision :
    ((16 : ℕ) + 16 * 0 = 0 + 16 * 1) ∧ ¬ (16 : ℕ) < 16 := by
  decide

end VerifiedVeriZexe.LookupAssistedHashGadget
