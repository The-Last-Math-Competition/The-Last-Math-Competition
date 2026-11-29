import Std

namespace JonesPrimes

/-- The first n terms of a geometric progression starting at 1. -/
def geom (t : Int) : Nat → Int
  | 0 => 0
  | n + 1 => geom t n + t ^ n

theorem geom_mul (t : Int) (n : Nat) : (1 - t) * geom t n = 1 - t ^ n := by
  induction n with
  | zero => simp [geom]
  | succ n ih =>
    simp only [geom, Int.mul_add, ih, Int.sub_mul, Int.one_mul, Int.pow_succ]
    rw [Int.mul_comm t (t ^ n)]
    omega

private theorem int_pow_add (t : Int) (a b : Nat) : t ^ (a + b) = t ^ a * t ^ b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, Int.pow_succ, Int.pow_succ, ih, Int.mul_assoc]

private theorem int_pow_mul (t : Int) (a b : Nat) : t ^ (a * b) = (t ^ a) ^ b := by
  induction b with
  | zero => simp
  | succ b ih => rw [Nat.mul_succ, int_pow_add, ih, Int.pow_succ]

private theorem int_one_pow (n : Nat) : (1 : Int) ^ n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Int.pow_succ, ih, Int.mul_one]

private theorem geom_one (n : Nat) : geom 1 n = (n : Int) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [geom, ih, int_one_pow, Int.natCast_succ]

/-- Polynomial form of the Jones polynomial of the positive (2, 2m+1) torus knot. -/
def jones (m : Nat) (t : Int) : Int := t ^ m * (1 + (1 - t) * (t ^ 2 * geom (t ^ 2) m))

theorem jones_cancel (m : Nat) (t : Int) :
    (1 - t ^ 2) * jones m t =
      t ^ m * (1 - t ^ 3 - t ^ (2 * m + 2) + t ^ (2 * m + 3)) := by
  have hsum : (1 - t ^ 2) * (t ^ 2 * geom (t ^ 2) m) = t ^ 2 - t ^ (2 * m + 2) := by
    calc
      _ = t ^ 2 * ((1 - t ^ 2) * geom (t ^ 2) m) := by ac_rfl
      _ = t ^ 2 * (1 - (t ^ 2) ^ m) := by rw [geom_mul]
      _ = _ := by
        rw [Int.mul_sub, Int.mul_one, ← int_pow_mul, int_pow_add t (2 * m) 2, Int.mul_comm]
  have ht3 : t * t ^ 2 = t ^ 3 := Int.mul_comm ..
  have htlast : t * t ^ (2 * m + 2) = t ^ (2 * m + 3) := Int.mul_comm ..
  unfold jones
  calc
    _ = t ^ m * ((1 - t ^ 2) * (1 + (1 - t) * (t ^ 2 * geom (t ^ 2) m))) := by ac_rfl
    _ = t ^ m * ((1 - t ^ 2) + (1 - t) * ((1 - t ^ 2) * (t ^ 2 * geom (t ^ 2) m))) := by
      rw [Int.mul_add, Int.mul_one]
      congr 2
      ac_rfl
    _ = _ := by
      rw [hsum]
      congr 1
      rw [Int.mul_sub, Int.sub_mul, Int.sub_mul, Int.one_mul, Int.one_mul, ht3, htlast]
      omega

def alexander (p : Nat) (t : Int) : Int := geom (-t) p

theorem alexander_cancel (m : Nat) (t : Int) :
    (1 + t) * alexander (2 * m + 1) t = 1 + t ^ (2 * m + 1) := by
  have hsign : (-t) ^ (2 * m + 1) = -(t ^ (2 * m + 1)) := by
    have hsq : (-t) ^ 2 = t ^ 2 := by
      simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.neg_mul, Int.mul_neg, Int.neg_neg]
    simp only [int_pow_add _ (2 * m) 1, int_pow_mul _ 2 m, hsq,
      show ∀ x : Int, x ^ 1 = x from fun x => Int.one_mul x, Int.mul_neg]
  have h := geom_mul (-t) (2 * m + 1)
  simpa [alexander, Int.sub_neg, hsign] using h

theorem signed_value (m : Nat) : jones m (-1) = (-1 : Int) ^ m * (2 * (m : Int) + 1) := by
  have h : (-1 : Int) ^ 2 = 1 := by decide
  simp [jones, h, geom_one, Int.add_comm]

theorem determinant_value (p : Nat) : (alexander p (-1)).natAbs = p := by
  simp [alexander, geom_one]

theorem positive_value_of_mod_eight (p : Nat) (hp : p % 8 = 1) :
    jones ((p - 1) / 2) (-1) = (p : Int) := by
  have h1 : p = 8 * (p / 8) + 1 := by omega
  have h2 : (p - 1) / 2 = 4 * (p / 8) := by omega
  have h3 : (-1 : Int) ^ 4 = 1 := by decide
  rw [signed_value, h2, int_pow_mul, h3]
  simp [int_one_pow]
  omega

/-- A prime is an integer at least two with no proper nonunit divisor. -/
def Prime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

theorem exists_prime_divisor (n : Nat) (hn : 2 ≤ n) : ∃ p, Prime p ∧ p ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    classical
    by_cases hp : Prime n
    · exact ⟨n, hp, Nat.dvd_refl _⟩
    · have hd : ∃ d, d ∣ n ∧ d ≠ 1 ∧ d ≠ n := by
        apply Classical.byContradiction
        intro h
        apply hp
        refine ⟨hn, fun d hd => ?_⟩
        by_cases h1 : d = 1
        · exact Or.inl h1
        · exact Or.inr (Classical.byContradiction fun h2 => h ⟨d, hd, h1, h2⟩)
      obtain ⟨d, hd, h1, h2⟩ := hd
      have hdpos := Nat.pos_of_dvd_of_pos hd (by omega)
      have hdle := Nat.le_of_dvd (by omega) hd
      obtain ⟨p, hp, hpd⟩ := ih d (by omega) (by omega)
      exact ⟨p, hp, Nat.dvd_trans hpd hd⟩

def factorial : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factorial n

theorem dvd_factorial (d n : Nat) (hd : 0 < d) (hle : d ≤ n) : d ∣ factorial n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [factorial]
    by_cases h : d = n + 1
    · rw [h]
      exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_mul_left_of_dvd (ih (by omega)) _

private theorem not_dvd_base (p a : Nat) (hp : 2 ≤ p) (h : p ∣ a ^ 4 + 1) : ¬ p ∣ a := by
  intro ha
  have hpa : p ∣ a ^ 4 := by
    rw [Nat.pow_succ]
    exact Nat.dvd_mul_left_of_dvd ha _
  have hone := Nat.eq_one_of_dvd_one ((Nat.dvd_add_iff_right hpa).mpr h)
  omega

theorem fresh_prime_divisor (bound : Nat) :
    ∃ p, Prime p ∧ bound < p ∧ 2 < p ∧ p ∣ (2 * factorial bound) ^ 4 + 1 := by
  let a := 2 * factorial bound
  have hpos : 0 < factorial bound := by
    induction bound with
    | zero => decide
    | succ n ih =>
      exact Nat.mul_pos (Nat.succ_pos n) ih
  have hap : 0 < a := Nat.mul_pos (by decide) hpos
  have powpos := Nat.pow_pos (n := 4) hap
  obtain ⟨p, hp, hdvd⟩ := exists_prime_divisor (a ^ 4 + 1) (by omega)
  have hnot := not_dvd_base p a hp.1 hdvd
  have hbound : bound < p := by
    apply Classical.byContradiction
    intro h
    exact hnot (Nat.dvd_mul_left_of_dvd (dvd_factorial p bound (by have := hp.1; omega) (by omega)) 2)
  have hne : p ≠ 2 := by
    intro h
    apply hnot
    simpa [a, h] using (Nat.dvd_mul_right 2 (factorial bound))
  exact ⟨p, hp, hbound, by have := hp.1; omega, hdvd⟩

private theorem one_power_mod (x p : Int) (hp : 1 < p) (h : x % p = 1) (n : Nat) :
    x ^ n % p = 1 := by
  have h1 : (1 : Int) % p = 1 := Int.emod_eq_of_lt (by decide) hp
  induction n with
  | zero => exact h1
  | succ n ih => rw [Int.pow_succ, Int.mul_emod, ih, h, Int.one_mul, h1]

private theorem power_mod_reduced (a p : Int) (d n : Nat) (hp : 1 < p)
    (hd : a ^ d % p = 1) : a ^ n % p = a ^ (n % d) % p := by
  have hrepeat : a ^ (d * (n / d)) % p = 1 := by
    rw [int_pow_mul]
    exact one_power_mod (a ^ d) p hp hd (n / d)
  calc
    _ = a ^ (n % d + d * (n / d)) % p := by rw [Nat.mod_add_div]
    _ = _ := by rw [int_pow_add, Int.mul_emod, hrepeat, Int.mul_one, Int.emod_emod]

private theorem least_positive {P : Nat → Prop} (k : Nat) (hk : 0 < k) (h : P k) :
    ∃ d, 0 < d ∧ d ≤ k ∧ P d ∧ ∀ r, 0 < r → r < d → ¬ P r := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    classical
    by_cases hex : ∃ j, 0 < j ∧ j < k ∧ P j
    · obtain ⟨j, hj, hjk, hjP⟩ := hex
      obtain ⟨d, hd, hdj, hdP, hmin⟩ := ih j hjk hj hjP
      exact ⟨d, hd, by omega, hdP, hmin⟩
    · exact ⟨k, hk, Nat.le_refl k, h, fun j hj hjk hjP => hex ⟨j, hj, hjk, hjP⟩⟩

theorem order_eight (p a n : Nat) (hp : 2 < p) (h : p ∣ a ^ 4 + 1)
    (hn : (a : Int) ^ n % (p : Int) = 1) : 8 ∣ n := by
  have hp' : (2 : Int) < (p : Int) := by omega
  have hp1 : (1 : Int) < (p : Int) := by omega
  have h1 : (1 : Int) % (p : Int) = 1 := Int.emod_eq_of_lt (by decide) hp1
  have hc : (p : Int) ∣ (a : Int) ^ 4 + 1 := by
    simpa only [Int.natCast_add, Int.natCast_pow, Int.natCast_one] using Int.ofNat_dvd.mpr h
  have h4 : (a : Int) ^ 4 % (p : Int) = (-1 : Int) % (p : Int) := by
    apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
    simpa using Int.emod_eq_zero_of_dvd hc
  have h4ne : (a : Int) ^ 4 % (p : Int) ≠ 1 := by
    intro hbad
    have heq := h1.trans (hbad.symm.trans h4)
    have hzero : (2 : Int) % (p : Int) = 0 :=
      Int.emod_eq_emod_iff_emod_sub_eq_zero.mp heq
    have htwo : (2 : Int) % (p : Int) = 2 := Int.emod_eq_of_lt (by decide) hp'
    omega
  have h8 : (a : Int) ^ 8 % (p : Int) = 1 := by
    rw [show (8 : Nat) = 4 + 4 by decide, int_pow_add, Int.mul_emod, h4, ← Int.mul_emod]
    exact h1
  let P : Nat → Prop := fun k => (a : Int) ^ k % (p : Int) = 1
  obtain ⟨d, hd, hd8, hdp, hmin⟩ := least_positive (P := P) 8 (by decide) h8
  have dvd_of_period (k : Nat) (hk : P k) : d ∣ k := by
    apply Nat.dvd_of_mod_eq_zero
    have hh := power_mod_reduced (a : Int) (p : Int) d k hp1 hdp
    have hr : P (k % d) := hh.symm.trans hk
    by_cases hz : k % d = 0
    · exact hz
    · exact False.elim (hmin (k % d) (Nat.pos_of_ne_zero hz) (Nat.mod_lt k hd) hr)
  have hdvd := dvd_of_period 8 h8
  have hedd : d = 8 := by
    by_cases hlt : d < 8
    · have hcases : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 := by omega
      have hdvd4 : d ∣ 4 := by
        rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · decide
        · decide
        · exact False.elim ((by decide : ¬ 3 ∣ (8 : Nat)) hdvd)
        · decide
        · exact False.elim ((by decide : ¬ 5 ∣ (8 : Nat)) hdvd)
        · exact False.elim ((by decide : ¬ 6 ∣ (8 : Nat)) hdvd)
        · exact False.elim ((by decide : ¬ 7 ∣ (8 : Nat)) hdvd)
      have hf := power_mod_reduced (a : Int) (p : Int) d 4 hp1 hdp
      rw [Nat.mod_eq_zero_of_dvd hdvd4, Int.pow_zero, h1] at hf
      exact False.elim (h4ne hf)
    · omega
  exact hedd ▸ dvd_of_period n hn

/-- Fermat's little theorem, stated in the residue notation used above. -/
def FermatLittleTheorem : Prop :=
  ∀ p a : Nat, Prime p → ¬ p ∣ a → (a : Int) ^ (p - 1) % (p : Int) = 1

theorem unbounded_prime_jones_values (fermat : FermatLittleTheorem) (bound : Nat) :
    ∃ p, Prime p ∧ bound < p ∧ p % 8 = 1 ∧
      jones ((p - 1) / 2) (-1) = (p : Int) ∧ (alexander p (-1)).natAbs = p := by
  obtain ⟨p, hp, hbound, hp2, hdiv⟩ := fresh_prime_divisor bound
  let a := 2 * factorial bound
  have hnot := not_dvd_base p a hp.1 hdiv
  have hm := Nat.mod_eq_zero_of_dvd (order_eight p a (p - 1) hp2 hdiv (fermat p a hp hnot))
  have hmod : p % 8 = 1 := by omega
  exact ⟨p, hp, hbound, hmod, positive_value_of_mod_eight p hmod, determinant_value p⟩

#print axioms jones_cancel
#print axioms signed_value
#print axioms alexander_cancel
#print axioms determinant_value
#print axioms positive_value_of_mod_eight
#print axioms fresh_prime_divisor
#print axioms order_eight
#print axioms unbounded_prime_jones_values

end JonesPrimes
