import PowerTwoPentagonal

namespace Wu

private theorem sq_mod_24 {a : ℕ} (ha : a % 2 = 1) (hb : a % 3 ≠ 0) :
    a^2 % 24 = 1 := by
  have h2 : (a%24)%2 = 1 := by omega
  have h3 : (a%24)%3 ≠ 0 := by omega
  have h : (a%24)^2 % 24 = 1 := by
    exact (show ∀ d : Fin 24, d.val % 2 = 1 → d.val % 3 ≠ 0 → d.val^2 % 24 = 1 by decide)
      ⟨a%24, Nat.mod_lt _ (by decide)⟩ h2 h3
  have hf := (Nat.mod_modEq a 24).pow 2
  change (a%24)^2 % 24 = a^2%24 at hf
  exact hf.symm.trans h

private theorem two_pow_mod_three (n : ℕ) : 2^n % 3 = 1 ∨ 2^n % 3 = 2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ, Nat.mul_mod]
    rcases ih with h | h <;> simp [h]

/-- There are exactly two generalized pentagonal starts that remain
pentagonal after adding `2^s` for any `s ≥ 1`. -/
theorem pentagonal_power_two_starts (s : ℕ) (hs : 0 < s) :
    ∃ a b : ℕ, a < b ∧
      (∀ m : ℕ, (m ∈ Set.range pentagonal ∧ m+2^s ∈ Set.range pentagonal) ↔ m = a ∨ m = b) ∧
      a = ((2^(s+1)-3)^2-1)/24 ∧ b = ((3*2^(s+1)-1)^2-1)/24 := by
  let t := 2^(s+1)
  have ht : t = 2*2^s := by simp [t, pow_succ, mul_comm]
  have hMin : 4 ≤ t := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show 2 ≤ s+1 by omega)
  have h3 := two_pow_mod_three (s+1)
  change t % 3 = 1 ∨ t % 3 = 2 at h3
  let u := t-3
  let v := 3*t-1
  have hu : u^2 % 24 = 1 := sq_mod_24 (by dsimp [u]; omega) (by dsimp [u]; omega)
  have hv : v^2 % 24 = 1 := sq_mod_24 (by dsimp [v]; omega) (by dsimp [v]; omega)
  let a := u^2/24
  let b := v^2/24
  have ha : 24*a+1 = u^2 := by dsimp [a]; omega
  have hb : 24*b+1 = v^2 := by dsimp [b]; omega
  have huv : u < v := by dsimp [u,v]; omega
  have hSq : u^2 < v^2 := Nat.pow_lt_pow_left huv (by decide)
  refine ⟨a,b,by omega,?_,?_,?_⟩
  · intro m
    rw [pentagonal_pair_power_two s m hs]
    change (24*m+1 = v^2 ∨ 24*m+1 = u^2) ↔ m = a ∨ m = b
    rw [← ha, ← hb]
    omega
  · change a = (u^2-1)/24
    omega
  · change b = (v^2-1)/24
    omega

end Wu

#print axioms Wu.pentagonal_power_two_starts
