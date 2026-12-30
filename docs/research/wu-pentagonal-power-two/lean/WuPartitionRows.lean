import TargetWu
import Mathlib.Combinatorics.Enumerative.Partition.Glaisher
import Mathlib.Topology.Instances.Int

namespace Wu

open Finset PowerSeries Filter Nat.Partition
open scoped PowerSeries.WithPiTopology Topology

private noncomputable def partSeries (parts : ℕ) : ℤ⟦X⟧ :=
  ∏ i ∈ range parts, (1+X^(i+1))

private theorem partSeries_succ (parts m : ℕ) :
    coeff m (partSeries (parts+1)) =
      coeff m (partSeries parts) +
        (if parts+1 ≤ m then coeff (m-(parts+1)) (partSeries parts) else 0) := by
  simp only [partSeries, Finset.prod_range_succ, mul_add, mul_one, map_add, coeff_mul_X_pow']

private theorem partSeries_stable (m parts : ℕ) (h : m ≤ parts) :
    coeff m (partSeries parts) = coeff m (partSeries m) := by
  induction parts, h using Nat.le_induction with
  | base => rfl
  | succ parts h ih =>
    rw [partSeries_succ, ite_eq_right (by omega), add_zero, ih]

private theorem partition_eq_partSeries {m parts : ℕ} (h : m ≤ parts) :
    strictPartitionDiff 0 m = coeff m (partSeries parts) := by
  let Q : ℤ⟦X⟧ := PowerSeries.mk fun i => ((distincts i).card : ℤ)
  have hp : HasProd (fun i : ℕ => (1+X^(i+1) : ℤ⟦X⟧)) Q := by
    simpa [Q, Finset.sum_range_succ, countRestricted_two] using
      (hasProd_powerSeriesMk_card_countRestricted ℤ (m := 2) (by decide))
  have hcoeff : Tendsto (fun n => coeff m (partSeries n)) atTop (𝓝 (coeff m Q)) :=
    (PowerSeries.WithPiTopology.continuous_coeff (R := ℤ) m).continuousAt.tendsto.comp hp.tendsto_prod_nat
  have hconst : ∀ᶠ n : ℕ in atTop, coeff m (partSeries n) = coeff m (partSeries m) :=
    eventually_atTop.mpr ⟨m, fun n hn => partSeries_stable m n hn⟩
  have he := tendsto_nhds_unique hcoeff (tendsto_nhds_of_eventually_eq hconst)
  rw [partSeries_stable m parts h, ← he]
  simp [Q, strictPartitionDiff]

private def partitionRow (bound : ℕ) : ℕ → Vector ℤ (bound+1)
  | 0 => Vector.ofFn (fun i => if i.val = 0 then 1 else 0)
  | parts+1 =>
    let previous := partitionRow bound parts
    Vector.ofFn fun i =>
      previous[i.val] + if h : parts+1 ≤ i.val then previous[i.val-(parts+1)] else 0

private theorem partitionRow_correct (bound parts m : ℕ) (hm : m ≤ bound) :
    (partitionRow bound parts)[m]'(by omega) = coeff m (partSeries parts) := by
  induction parts generalizing m with
  | zero =>
    simp [partitionRow, partSeries, coeff_one]
  | succ parts ih =>
    rw [partSeries_succ]
    simp only [partitionRow, Vector.getElem_ofFn]
    by_cases h : parts+1 ≤ m
    · simp only [dite_eq_left h, ite_eq_left h]
      rw [ih m hm, ih (m-(parts+1)) (by omega)]
    · simp only [dite_eq_right h, ite_eq_right h, add_zero]
      exact ih m hm

def differenceRow (bound : ℕ) : ℕ → Vector ℤ (bound+1)
  | 0 => partitionRow bound bound
  | order+1 =>
    let previous := differenceRow bound order
    Vector.ofFn fun i =>
      (if h : i.val+1 < bound+1 then previous[i.val+1] else 0) - previous[i.val]

theorem differenceRow_correct (bound order m : ℕ) (hm : m+order ≤ bound) :
    (differenceRow bound order)[m]'(by omega) = strictPartitionDiff order m := by
  induction order generalizing m with
  | zero =>
    rw [differenceRow, partitionRow_correct bound bound m (by omega)]
    exact (partition_eq_partSeries (by omega)).symm
  | succ order ih =>
    simp only [differenceRow, Vector.getElem_ofFn, strictPartitionDiff]
    rw [dite_eq_left (show m+1 < bound+1 by omega), ih (m+1) (by omega), ih m (by omega)]


end Wu

#print axioms Wu.differenceRow_correct
