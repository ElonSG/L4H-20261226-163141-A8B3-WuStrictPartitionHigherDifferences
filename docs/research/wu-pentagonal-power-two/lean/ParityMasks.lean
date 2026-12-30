import PentagonalParity
import Mathlib.Data.Nat.Choose.Lucas

namespace Wu
open Finset

private theorem weighted_forward (r m : ℕ) :
    (strictPartitionDiff r m : ZMod 2) =
      ∑ j ∈ range (r+1), (r.choose j : ZMod 2) * (strictPartitionDiff 0 (m+j) : ZMod 2) := by
  induction r generalizing m with
  | zero => simp
  | succ r ih =>
    let g (j : ℕ) : ZMod 2 := (strictPartitionDiff 0 (m+j) : ZMod 2)
    have hMinus (a b : ZMod 2) : a-b = a+b := by decide +revert
    rw [strictPartitionDiff, Int.cast_sub, hMinus, ih (m+1), ih m]
    simp only [show ∀ j : ℕ, m + 1 + j = m + (j+1) by intro j; omega]
    change (∑ j ∈ range (r+1), (r.choose j : ZMod 2) * g (j+1)) +
      ∑ j ∈ range (r+1), (r.choose j : ZMod 2) * g j =
      ∑ j ∈ range ((r+1)+1), ((r+1).choose j : ZMod 2) * g j
    rw [Finset.sum_range_succ' (f := fun j => ((r+1).choose j : ZMod 2) * g j),
      Finset.sum_range_succ' (f := fun j => (r.choose j : ZMod 2) * g j)]
    simp_rw [Nat.choose_succ_succ, Nat.cast_add, add_mul]
    rw [Finset.sum_add_distrib]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul]
    rw [Finset.sum_range_succ (f := fun j => (r.choose (j+1) : ZMod 2) * g (j+1))]
    simp only [Nat.choose_eq_zero_of_lt (show r < r+1 by omega), Nat.cast_zero, zero_mul, add_zero]
    ac_rfl

/-- An offset is selected when each of its first `width` binary digits
is at most the corresponding digit of the order. -/
def offsetSelected (width r j : ℕ) : Prop :=
  ∀ i ∈ range width, j / 2^i % 2 ≤ r / 2^i % 2

instance (width r j : ℕ) : Decidable (offsetSelected width r j) := by
  unfold offsetSelected
  infer_instance

private theorem choose_mask {width r j : ℕ} (hr : r < 2^width) (hj : j ≤ r) :
    (r.choose j : ZMod 2) = if offsetSelected width r j then 1 else 0 := by
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hl := Choose.choose_modEq_prod_range_choose_nat (p := 2) hr (hj.trans_lt hr)
  have hcast := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hl
  rw [Nat.cast_prod] at hcast
  rw [hcast]
  have digit (a b : ℕ) (ha : a < 2) (hb : b < 2) :
      (a.choose b : ZMod 2) = if b ≤ a then 1 else 0 := by
    interval_cases a <;> interval_cases b <;> decide
  have hDigit (i : ℕ) :
      (((r / 2 ^ i % 2).choose (j / 2 ^ i % 2) : ℕ) : ZMod 2) =
        if j / 2 ^ i % 2 ≤ r / 2 ^ i % 2 then 1 else 0 :=
    digit _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
  simp_rw [hDigit]
  split
  · rename_i h
    exact Finset.prod_eq_one (fun i hi => ite_eq_left (h i hi))
  · rename_i h
    unfold offsetSelected at h
    push Not at h
    obtain ⟨i, hi, hbad⟩ := h
    exact Finset.prod_eq_zero hi (ite_eq_right (not_le.mpr hbad))

noncomputable scoped instance (n : ℕ) : Decidable (n ∈ Set.range pentagonal) := Classical.propDecidable _
/-- For every difference order, parity counts exactly the generalized
pentagonal terms at binary-submask offsets. -/
theorem strict_partition_difference_parity_mask {width r m : ℕ} (hr : r < 2^width) :
    (strictPartitionDiff r m : ZMod 2) =
      (((range (r+1)).filter (fun j => offsetSelected width r j ∧
        m+j ∈ Set.range pentagonal)).card : ZMod 2) := by
  classical
  rw [weighted_forward, card_eq_sum_ones, Nat.cast_sum, sum_filter]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ r := by simpa only [mem_range, Nat.lt_succ_iff] using hj
  rw [choose_mask hr hj']
  have hValue : (strictPartitionDiff 0 (m+j) : ZMod 2) =
      if m+j ∈ Set.range pentagonal then 1 else 0 := by
    split
    · rename_i h
      exact (show ∀ x : ZMod 2, x ≠ 0 → x = 1 by decide) _ ((partition_parity_pentagonal _).mpr h)
    · rename_i h
      exact not_ne_iff.mp (mt (partition_parity_pentagonal _).mp h)
  rw [hValue]
  by_cases hm : offsetSelected width r j <;> by_cases hp : m+j ∈ Set.range pentagonal <;>
    simp [hm, hp]

end Wu

#print axioms Wu.strict_partition_difference_parity_mask
