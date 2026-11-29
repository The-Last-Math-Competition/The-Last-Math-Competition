import Std

namespace AlexanderPrimes

/-- Coefficients of the normalized polynomial, in increasing exponent order. -/
def coefficients : Nat → List Int
  | 0 => [2, -3, 2]
  | r + 1 => [2, -2] ++ coefficients r ++ [-2, 2]

theorem length_coefficients (r : Nat) : (coefficients r).length = 4 * r + 3 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp [coefficients, ih]
    omega

theorem reciprocal (r : Nat) : (coefficients r).reverse = coefficients r := by
  induction r with
  | zero => rfl
  | succ r ih => simp [coefficients, ih, List.append_assoc]

private theorem sum_append (xs ys : List Int) : (xs ++ ys).sum = xs.sum + ys.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Int.add_assoc]

/-- Evaluation at 1 is the sum of the coefficients. -/
theorem evaluation_at_one (r : Nat) : (coefficients r).sum = 1 := by
  induction r with
  | zero => decide
  | succ r ih => simp [coefficients, sum_append, ih]

private theorem coefficient_cases (r : Nat) (c : Int) (h : c ∈ coefficients r) :
    c = 2 ∨ c = -2 ∨ c = -3 := by
  induction r with
  | zero => simp [coefficients] at h; omega
  | succ r ih =>
    simp [coefficients] at h
    rcases h with h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact ih h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h

/-- Natural primality, expressed directly in terms of divisors. -/
def Prime (n : Nat) : Prop := 2 ≤ n ∧ ∀ d : Nat, d ∣ n → d = 1 ∨ d = n

private theorem prime_two : Prime 2 := by
  refine ⟨by decide, fun d hd => ?_⟩
  have hlo : 0 < d := Nat.pos_of_dvd_of_pos hd (by decide)
  have hhi : d ≤ 2 := Nat.le_of_dvd (by decide) hd
  omega

private theorem prime_three : Prime 3 := by
  refine ⟨by decide, fun d hd => ?_⟩
  have hlo : 0 < d := Nat.pos_of_dvd_of_pos hd (by decide)
  have hhi : d ≤ 3 := Nat.le_of_dvd (by decide) hd
  have hne : d ≠ 2 := fun h => (by decide : ¬ (2 : Nat) ∣ 3) (h ▸ hd)
  omega

theorem signed_prime_of_mem (r : Nat) (c : Int) (h : c ∈ coefficients r) :
    Prime c.natAbs := by
  rcases coefficient_cases r c h with rfl | rfl | rfl
  · exact prime_two
  · exact prime_two
  · exact prime_three

/-- Integer-exponent coefficient function for the normalized polynomial. -/
def coeffAt (r : Nat) : Int → Int
  | .ofNat e => ((coefficients r)[e]?).getD 0
  | .negSucc _ => 0

theorem constant_coefficient (r : Nat) : coeffAt r 0 = 2 := by
  cases r <;> rfl

theorem leading_coefficient (r : Nat) : coeffAt r (↑(4 * r + 2) : Int) = 2 := by
  change ((coefficients r)[4 * r + 2]?).getD 0 = 2
  have h : (coefficients r).length - 1 = 4 * r + 2 := by rw [length_coefficients]; omega
  rw [← h, ← List.getLast?_eq_getElem?, List.getLast?_eq_head?_reverse, reciprocal]
  cases r <;> rfl

theorem coeffAt_support (r : Nat) (e : Int) :
    coeffAt r e ≠ 0 ↔ 0 ≤ e ∧ e ≤ 4 * (r : Int) + 2 := by
  cases e with
  | negSucc e =>
    change (0 : Int) ≠ 0 ↔ 0 ≤ Int.negSucc e ∧ Int.negSucc e ≤ 4 * (r : Int) + 2
    omega
  | ofNat e =>
    change ((coefficients r)[e]?).getD 0 ≠ 0 ↔
      0 ≤ (e : Int) ∧ (e : Int) ≤ 4 * (r : Int) + 2
    have hlen := length_coefficients r
    by_cases h : e < (coefficients r).length
    · rw [List.getElem?_eq_getElem h]
      change (coefficients r)[e] ≠ 0 ↔ 0 ≤ (e : Int) ∧ (e : Int) ≤ 4 * (r : Int) + 2
      have hm := List.getElem_mem h
      rcases coefficient_cases r (coefficients r)[e] hm with he | he | he <;> rw [he] <;> omega
    · rw [List.getElem?_eq_none (by omega : (coefficients r).length ≤ e)]
      change (0 : Int) ≠ 0 ↔ 0 ≤ (e : Int) ∧ (e : Int) ≤ 4 * (r : Int) + 2
      omega

theorem signed_prime_at (r : Nat) (e : Int) (h : 0 ≤ e ∧ e ≤ 4 * (r : Int) + 2) :
    Prime (coeffAt r e).natAbs := by
  cases e with
  | negSucc e => omega
  | ofNat e =>
    change 0 ≤ (e : Int) ∧ (e : Int) ≤ 4 * (r : Int) + 2 at h
    have hlen := length_coefficients r
    have he : e < (coefficients r).length := by omega
    change Prime (((coefficients r)[e]?).getD 0).natAbs
    rw [List.getElem?_eq_getElem he]
    exact signed_prime_of_mem r (coefficients r)[e] (List.getElem_mem he)

/-- Multiplication by a Laurent unit sign * t^shift preserves the family
only when the two parameters coincide. -/
theorem parameters_eq_of_unit_equivalent (r s : Nat) (shift sign : Int)
    (hsign : sign = 1 ∨ sign = -1)
    (h : ∀ e : Int, coeffAt r e = sign * coeffAt s (e - shift)) : r = s := by
  have hs (e : Int) :
      (0 ≤ e ∧ e ≤ 4 * (r : Int) + 2) ↔
      (0 ≤ e - shift ∧ e - shift ≤ 4 * (s : Int) + 2) := by
    rw [← coeffAt_support, ← coeffAt_support, h e]
    rcases hsign with h1 | h1 <;> simp [h1]
  have hshiftUpper := (hs 0).mp (by omega)
  have hshiftLower := (hs shift).mpr (by omega)
  have hshift : shift = 0 := by omega
  subst shift
  have hdegreeUpper := (hs (4 * (r : Int) + 2)).mp (by omega)
  have hdegreeLower := (hs (4 * (s : Int) + 2)).mpr (by omega)
  omega

#print axioms length_coefficients
#print axioms reciprocal
#print axioms evaluation_at_one
#print axioms constant_coefficient
#print axioms leading_coefficient
#print axioms coeffAt_support
#print axioms signed_prime_at
#print axioms parameters_eq_of_unit_equivalent

end AlexanderPrimes
