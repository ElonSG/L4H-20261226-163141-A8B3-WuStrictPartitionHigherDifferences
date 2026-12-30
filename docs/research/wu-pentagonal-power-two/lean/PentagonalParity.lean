import TargetWu
import Mathlib.Combinatorics.Enumerative.Partition.Glaisher
import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
import Mathlib.Topology.Instances.ZMod

namespace Wu
open Finset PowerSeries Nat.Partition
open scoped PowerSeries.WithPiTopology

/-- Euler's pentagonal theorem applied to strict partitions modulo two.
This is the characteristic-two criterion used in the earlier topic proofs. -/
theorem partition_parity_pentagonal (m : ℕ) :
    (strictPartitionDiff 0 m : ZMod 2) ≠ 0 ↔ m ∈ Set.range pentagonal := by
  let Q : (ZMod 2)⟦X⟧ := PowerSeries.mk fun n => ((distincts n).card : ZMod 2)
  have hg : HasProd (fun n : ℕ => (1+X^(n+1) : (ZMod 2)⟦X⟧)) Q := by
    simpa [Q, Finset.sum_range_succ, countRestricted_two] using
      (hasProd_powerSeriesMk_card_countRestricted (ZMod 2) (m := 2) (by decide))
  have he : HasProd (fun n : ℕ => (1+X^(n+1) : (ZMod 2)⟦X⟧)) (pentagonalSeries (ZMod 2)) := by
    have hs : ∀ x : (ZMod 2)⟦X⟧, (1 : (ZMod 2)⟦X⟧) - x = 1 + x := by
      intro x
      ext i
      rw [map_sub, map_add, CharTwo.sub_eq_add]
    simpa only [hs] using PowerSeries.WithPiTopology.hasProd_one_sub_X_pow (ZMod 2)
  have h := congrArg (coeff (R := ZMod 2) m) (hg.unique he)
  rw [show (strictPartitionDiff 0 m : ZMod 2) = coeff m Q by simp [strictPartitionDiff, Q], h]
  simpa only [not_not] using (not_congr (coeff_pentagonalSeries_eq_zero_iff (ZMod 2) (n := m)))

/-- Taking `2^s` more differences in characteristic two retains the two
endpoints. The middle endpoints cancel when the order doubles. -/
private theorem binary_power_difference (s r m : ℕ) :
    (strictPartitionDiff (r+2^s) m : ZMod 2) =
      (strictPartitionDiff r (m+2^s) : ZMod 2) + (strictPartitionDiff r m : ZMod 2) := by
  induction s generalizing r m with
  | zero => simp [strictPartitionDiff, CharTwo.sub_eq_add]
  | succ s ih =>
    have horder : r+2^(s+1) = (r+2^s)+2^s := by rw [pow_succ]; omega
    rw [horder, ih (r+2^s) m, ih r (m+2^s), ih r m]
    have hz : ∀ x : ZMod 2, x+x = 0 := by decide
    rw [show m+2^s+2^s = m+2^(s+1) by rw [pow_succ]; omega,
      add_assoc, ← add_assoc ((strictPartitionDiff r (m+2^s) : ℤ) : ZMod 2), hz, zero_add]

theorem binary_order_odd_iff (s m : ℕ) :
    (strictPartitionDiff (2^s) m : ZMod 2) ≠ 0 ↔
      ((m ∈ Set.range pentagonal ∧ m+2^s ∉ Set.range pentagonal) ∨
       (m ∉ Set.range pentagonal ∧ m+2^s ∈ Set.range pentagonal)) := by
  classical
  have he := binary_power_difference s 0 m
  rw [zero_add] at he
  rw [he, show ∀ a b : ZMod 2, a+b ≠ 0 ↔ (b ≠ 0 ∧ a = 0) ∨ (b = 0 ∧ a ≠ 0) by decide]
  simp only [← not_ne_iff, partition_parity_pentagonal]

end Wu
