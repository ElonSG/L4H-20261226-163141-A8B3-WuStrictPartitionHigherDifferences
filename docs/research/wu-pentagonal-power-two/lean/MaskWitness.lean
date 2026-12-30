import ParityMasks
import PowerTwoPentagonal

namespace Wu

private theorem no_pentagonal_from_squares {m : ℕ}
    (h : (24*m+1).sqrt ^ 2 ≠ 24*m+1) : m ∉ Set.range pentagonal := by
  intro hm
  obtain ⟨k, rfl⟩ := hm
  have hEq : (6*k-1)^2 = 24*(pentagonal k : ℤ)+1 := by
    nlinarith only [two_mul_natCast_pentagonal k]
  have hAbs : (((6*k-1).natAbs : ℕ) : ℤ)^2 = (6*k-1)^2 := by
    rw [Int.natCast_natAbs, sq_abs]
  have hNat : (6*k-1).natAbs^2 = 24*pentagonal k+1 := by
    exact_mod_cast hAbs.trans hEq
  apply h
  rw [← hNat]
  simp only [pow_two, Nat.sqrt_eq]

/-- Order 13 selects the internal pentagonal point 12 from the window
starting at 8. The other pentagonal point 15 is at offset 7, outside the mask. -/
theorem order_thirteen_at_eight_nonzero : strictPartitionDiff 13 8 ≠ 0 := by
  classical
  have hSet : ((Finset.range (13+1)).filter (fun j => offsetSelected 4 13 j ∧
      8+j ∈ Set.range pentagonal)) = {4} := by
    ext j
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨hj, hm, hP⟩
      have h7 : ¬ offsetSelected 4 13 7 := by decide +kernel
      have hj7 : j ≠ 7 := fun h => h7 (h ▸ hm)
      interval_cases j
      all_goals first | rfl | exact (hj7 rfl).elim | exact (no_pentagonal_from_squares (by decide +kernel) hP).elim
    · rintro rfl
      exact ⟨by decide, by decide +kernel, ⟨3, by decide +kernel⟩⟩
  have h := strict_partition_difference_parity_mask (width := 4) (r := 13) (m := 8) (by decide)
  rw [hSet, Finset.card_singleton, Nat.cast_one] at h
  intro hz
  rw [hz, Int.cast_zero] at h
  exact zero_ne_one h

end Wu

#print axioms Wu.order_thirteen_at_eight_nonzero
