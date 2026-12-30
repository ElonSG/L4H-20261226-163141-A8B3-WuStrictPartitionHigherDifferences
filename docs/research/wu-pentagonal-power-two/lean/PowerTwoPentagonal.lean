import PentagonalParity

import Mathlib.Tactic
namespace Wu

private theorem square_of_pentagonal {m : ℕ} (h : m ∈ Set.range pentagonal) :
    ∃ u : ℕ, u^2 = 24*m+1 := by
  obtain ⟨k, rfl⟩ := h
  refine ⟨(6*k-1).natAbs, ?_⟩
  have hEq : (6*k-1)^2 = 24*(pentagonal k : ℤ)+1 := by
    nlinarith only [two_mul_natCast_pentagonal k]
  have hAbs : (((6*k-1).natAbs : ℕ) : ℤ)^2 = (6*k-1)^2 := by
    rw [Int.natCast_natAbs, sq_abs]
  exact_mod_cast hAbs.trans hEq

private theorem pentagonal_of_square {m u : ℕ} (h : u^2 = 24*m+1) :
    m ∈ Set.range pentagonal := by
  have hr : u^2 % 6 = 1 := by rw [h]; omega
  have hmod := (Nat.mod_modEq u 6).pow 2
  change (u % 6)^2 % 6 = u^2 % 6 at hmod
  rw [hr] at hmod
  have hcases : u % 6 = 1 ∨ u % 6 = 5 := by
    have hlt := Nat.mod_lt u (by decide : 0 < 6)
    interval_cases (u % 6) <;> simp_all
  have hM (k : ℤ) (hk : 6*k-1 = (u : ℤ) ∨ 6*k-1 = -(u : ℤ)) :
      pentagonal k = m := by
    have hI : (u : ℤ)^2 = 24*(m : ℤ)+1 := by exact_mod_cast h
    have hK : (6*k-1)^2 = 24*(pentagonal k : ℤ)+1 := by
      nlinarith only [two_mul_natCast_pentagonal k]
    rcases hk with hp | hn
    · rw [hp, hI] at hK
      omega
    · rw [hn, neg_sq, hI] at hK
      omega
  rcases hcases with hOne | hFive
  · exact ⟨-((u/6 : ℕ) : ℤ), hM _ (Or.inr (by omega))⟩
  · exact ⟨((u/6 : ℕ) : ℤ)+1, hM _ (Or.inl (by omega))⟩

private theorem odd_factor_three_pow {a b t : ℕ} (ha : Odd a)
    (h : a*b = 3*2^t) : a = 1 ∨ a = 3 := by
  have hC : Nat.Coprime a 2 := Nat.coprime_two_right.mpr ha
  have hD : a ∣ 3*2^t := ⟨b, h.symm⟩
  have hThree : a ∣ 3 := (hC.pow_right t).dvd_of_dvd_mul_right hD
  exact (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hThree

private theorem square_root_odd {u m : ℕ} (h : u^2 = 24*m+1) : Odd u := by
  rcases Nat.even_or_odd u with hu | hu
  · obtain ⟨q, hq⟩ := hu
    have he : Even (u^2) := ⟨2*q*q, by rw [hq]; ring⟩
    obtain ⟨a, ha⟩ := he
    omega
  · exact hu

private theorem factored_roots {m r u v : ℕ} (hr : 0 < r)
    (hu : u^2 = 24*m+1) (hv : v^2 = 24*(m+r)+1) :
    ∃ a b : ℕ, a < b ∧ 0 < a ∧ a+b = v ∧ b = u+a ∧ a*b = 6*r ∧ (Odd a ∨ Odd b) := by
  have hlt : u < v := by
    by_contra! h
    have hsq := Nat.pow_le_pow_left h 2
    omega
  have hPos : 0 < u := by
    by_contra! h
    interval_cases u
    simp at hu
  obtain ⟨i, hi⟩ := square_root_odd hu
  obtain ⟨j, hj⟩ := square_root_odd hv
  let a := j-i
  let b := j+i+1
  have hV : a+b = v := by dsimp [a,b]; omega
  have hB : b = u+a := by dsimp [a,b]; omega
  have hA : 0 < a := by dsimp [a]; omega
  have hFactor : a*b = 6*r := by
    zify at hu hv hV hB ⊢
    nlinarith only [hu, hv, congrArg (fun x : ℤ => x^2) hV,
      congrArg (fun x : ℤ => x^2) hB, congrArg (fun x : ℤ => x * (a : ℤ)) hB]
  refine ⟨a,b,by omega,hA,hV,hB,hFactor,?_⟩
  rcases Nat.even_or_odd a with ha | ha
  · obtain ⟨k, hk⟩ := ha
    exact Or.inr ⟨j-k, by omega⟩
  · exact Or.inl ha

/-- The two square values characterize every pair of generalized pentagonal
numbers whose positive difference is a power of two at least two. -/
theorem pentagonal_pair_power_two (s m : ℕ) (hs : 0 < s) :
    (m ∈ Set.range pentagonal ∧ m+2^s ∈ Set.range pentagonal) ↔
      24*m+1 = (3*2^(s+1)-1)^2 ∨ 24*m+1 = (2^(s+1)-3)^2 := by
  let t := 2^(s+1)
  have ht : t = 2 * 2^s := by simp [t, pow_succ, mul_comm]
  have htmin : 4 ≤ t := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show 2 ≤ s+1 by omega)
  constructor
  · rintro ⟨hm, hn⟩
    obtain ⟨u, hu⟩ := square_of_pentagonal hm
    obtain ⟨v, hv⟩ := square_of_pentagonal hn
    obtain ⟨a,b,hab,ha,hvEq,hbEq,hmul,hOdd⟩ :=
      factored_roots (pow_pos (by decide : 0 < (2 : ℕ)) _) hu hv
    have hf : a*b = 3*t := by omega
    have hnOdd : ¬ Odd b := by
      intro h
      have h' : b*a = 3*2^(s+1) := by rw [mul_comm]; exact hf
      rcases odd_factor_three_pow h h' with hB | hB
      · omega
      · rw [hB] at hf
        have hbound : a ≤ 2 := by omega
        omega
    rcases odd_factor_three_pow (hOdd.resolve_right hnOdd) hf with h1 | h3
    · left
      have hU : u = 3*t-1 := by rw [h1, one_mul] at hf; omega
      rw [← hu, hU]
    · right
      have hU : u = t-3 := by rw [h3] at hf; omega
      rw [← hu, hU]
  · rintro (h | h)
    · refine ⟨pentagonal_of_square h.symm, pentagonal_of_square (u := 3*t+1) ?_⟩
      change 24*m+1 = (3*t-1)^2 at h
      zify [show 1 ≤ 3*t by omega] at h ⊢
      zify at ht
      nlinarith
    · refine ⟨pentagonal_of_square h.symm, pentagonal_of_square (u := t+3) ?_⟩
      change 24*m+1 = (t-3)^2 at h
      zify [show 3 ≤ t by omega] at h ⊢
      zify at ht
      nlinarith


/-- A generalized pentagonal start gives an odd difference at order
`2^s`, except at the two square values coming from a second hit. -/
theorem odd_power_order_at_pentagonal {s m : ℕ} (hs : 0 < s)
    (hm : m ∈ Set.range pentagonal) :
    (strictPartitionDiff (2^s) m : ZMod 2) ≠ 0 ↔
      24*m+1 ≠ (3*2^(s+1)-1)^2 ∧ 24*m+1 ≠ (2^(s+1)-3)^2 := by
  rw [binary_order_odd_iff, ← not_or]
  simpa [hm] using not_congr (pentagonal_pair_power_two s m hs)

theorem order_sixteen_pentagonal_pair (m : ℕ) :
    (m ∈ Set.range pentagonal ∧ m+16 ∈ Set.range pentagonal) ↔ m = 35 ∨ m = 376 := by
  rw [show (16 : ℕ) = 2^4 by decide, pentagonal_pair_power_two 4 m (by decide)]
  norm_num
  omega

/-- At order sixteen all pentagonal starts other than 35 and 376
give nonzero differences. -/
theorem order_sixteen_pentagonal_nonzero (m : ℕ) (hm : m ∈ Set.range pentagonal)
    (h35 : m ≠ 35) (h376 : m ≠ 376) : strictPartitionDiff 16 m ≠ 0 := by
  have hn : m+16 ∉ Set.range pentagonal := by
    intro h
    exact (order_sixteen_pentagonal_pair m).mp ⟨hm,h⟩ |>.elim h35 h376
  have hOdd : (strictPartitionDiff 16 m : ZMod 2) ≠ 0 := by
    rw [show (16 : ℕ) = 2^4 by decide, binary_order_odd_iff]
    exact Or.inl ⟨hm, hn⟩
  intro he
  exact hOdd (by simp [he])

end Wu

#print axioms Wu.pentagonal_pair_power_two
#print axioms Wu.odd_power_order_at_pentagonal
#print axioms Wu.order_sixteen_pentagonal_nonzero
