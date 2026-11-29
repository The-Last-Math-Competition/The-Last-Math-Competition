import Std

namespace MixedBetti

abbrev F2 := Fin 2

private theorem zero_add : ∀ a : F2, 0 + a = a := by decide
private theorem add_zero : ∀ a : F2, a + 0 = a := by decide
private theorem self_add : ∀ a : F2, a + a = 0 := by decide
private theorem eq_of_add_eq_zero : ∀ a b : F2, a + b = 0 → a = b := by decide

/-- A polynomial over F₂, represented by its finitely supported bivariate
coefficient array. The bound may be enlarged, so a square bound suffices. -/
structure Polynomial where
  coeff : Nat → Nat → F2
  finite : ∃ n, ∀ i j, n ≤ i ∨ n ≤ j → coeff i j = 0

private theorem ext {a b : Polynomial} (h : ∀ i j, a.coeff i j = b.coeff i j) : a = b := by
  cases a with
  | mk f hf =>
    cases b with
    | mk g hg =>
      have eq : f = g := funext fun i => funext (h i)
      cases eq
      rfl

def zero : Polynomial := ⟨fun _ _ => 0, ⟨0, fun _ _ _ => rfl⟩⟩

def add (a b : Polynomial) : Polynomial where
  coeff i j := a.coeff i j + b.coeff i j
  finite := by
    obtain ⟨m, hm⟩ := a.finite
    obtain ⟨n, hn⟩ := b.finite
    refine ⟨max m n, fun i j h => ?_⟩
    have ha := hm i j (by omega)
    have hb := hn i j (by omega)
    rw [ha, hb]
    rfl

/-- Multiplication by the monomial x. -/
def mulX (p : Polynomial) : Polynomial where
  coeff
    | 0, _ => 0
    | i + 1, j => p.coeff i j
  finite := by
    obtain ⟨n, hn⟩ := p.finite
    refine ⟨n + 1, fun i j h => ?_⟩
    cases i with
    | zero => rfl
    | succ i => exact hn i j (by omega)

/-- Multiplication by the monomial y. -/
def mulY (p : Polynomial) : Polynomial where
  coeff
    | _, 0 => 0
    | i, j + 1 => p.coeff i j
  finite := by
    obtain ⟨n, hn⟩ := p.finite
    refine ⟨n + 1, fun i j h => ?_⟩
    cases j with
    | zero => rfl
    | succ j => exact hn i j (by omega)

private def dropX (p : Polynomial) : Polynomial where
  coeff i j := p.coeff (i + 1) j
  finite := by
    obtain ⟨n, hn⟩ := p.finite
    exact ⟨n, fun i j h => hn (i + 1) j (by omega)⟩

private def dropYOnVerticalAxis (p : Polynomial) : Polynomial where
  coeff
    | 0, j => p.coeff 0 (j + 1)
    | _ + 1, _ => 0
  finite := by
    obtain ⟨n, hn⟩ := p.finite
    refine ⟨n, fun i j h => ?_⟩
    cases i with
    | zero => exact hn 0 (j + 1) (by omega)
    | succ i => rfl

def presentation (a b : Polynomial) : Polynomial := add (mulX a) (mulY b)

/-- In characteristic two the two signs in (-yc, xc) agree. -/
def syzygy (c : Polynomial) : Polynomial × Polynomial := (mulY c, mulX c)

/-- The image of the presentation is precisely the ideal of polynomials with
zero constant term. -/
theorem presentation_range (p : Polynomial) :
    (∃ a b, presentation a b = p) ↔ p.coeff 0 0 = 0 := by
  constructor
  · rintro ⟨a, b, hp⟩
    rw [← hp]
    rfl
  · intro hp
    refine ⟨dropX p, dropYOnVerticalAxis p, ext (fun i j => ?_)⟩
    cases i <;> cases j
    · change (0 : F2) + 0 = p.coeff 0 0
      rw [hp]
      rfl
    · exact zero_add _
    · exact add_zero _
    · exact add_zero _

/-- The displayed free differential has zero constant term in both entries. -/
theorem syzygy_reduces_to_zero (c : Polynomial) :
    (syzygy c).1.coeff 0 0 = 0 ∧ (syzygy c).2.coeff 0 0 = 0 := ⟨rfl, rfl⟩

theorem presentation_syzygy (c : Polynomial) :
    presentation (syzygy c).1 (syzygy c).2 = zero := by
  apply ext
  intro i j
  cases i <;> cases j
  · rfl
  · rfl
  · rfl
  · exact self_add _

theorem syzygy_injective {c d : Polynomial} (h : syzygy c = syzygy d) : c = d := by
  apply ext
  intro i j
  exact congrArg (fun p : Polynomial × Polynomial => p.2.coeff (i + 1) j) h

/-- Exactness by comparing the coefficients of xa+yb, including the x=0 edge. -/
theorem presentation_kernel (a b : Polynomial) :
    presentation a b = zero ↔ ∃ c, syzygy c = (a, b) := by
  constructor
  · intro h
    let c := dropX b
    have hbAxis (j : Nat) : b.coeff 0 j = 0 := by
      have hcoeff := congrArg (fun p : Polynomial => p.coeff 0 (j + 1)) h
      change (0 : F2) + b.coeff 0 j = 0 at hcoeff
      rwa [zero_add] at hcoeff
    refine ⟨c, Prod.ext (ext (fun i j => ?_)) (ext (fun i j => ?_))⟩
    · have hcoeff := congrArg (fun p : Polynomial => p.coeff (i + 1) j) h
      cases j with
      | zero => exact (eq_of_add_eq_zero _ _ hcoeff).symm
      | succ j => exact (eq_of_add_eq_zero _ _ hcoeff).symm
    · cases i with
      | zero => exact (hbAxis j).symm
      | succ i => rfl
  · rintro ⟨c, hc⟩
    have ha : (syzygy c).1 = a := congrArg Prod.fst hc
    have hb : (syzygy c).2 = b := congrArg Prod.snd hc
    rw [← ha, ← hb]
    exact presentation_syzygy c

/-- The polynomial a x^i y^j. -/
def monomial (a : F2) (i j : Nat) : Polynomial where
  coeff u v := if u = i ∧ v = j then a else 0
  finite := by
    refine ⟨max i j + 1, fun u v h => ?_⟩
    have ne : ¬ (u = i ∧ v = j) := by omega
    simp [ne]

private theorem mulX_monomial (a : F2) (i j : Nat) :
    mulX (monomial a i j) = monomial a (i + 1) j := by
  apply ext
  intro u v
  cases u <;> simp [mulX, monomial]

private theorem mulY_monomial (a : F2) (i j : Nat) :
    mulY (monomial a i j) = monomial a i (j + 1) := by
  apply ext
  intro u v
  cases v <;> simp [mulY, monomial]

/-- In total bidegree (1,1) the kernel is the diagonal line in the
coefficient pair (a,b) for a y and b x. -/
theorem mixed_homogeneous_kernel (a b : F2) :
    presentation (monomial a 0 1) (monomial b 1 0) = zero ↔ a = b := by
  unfold presentation
  rw [mulX_monomial, mulY_monomial]
  constructor
  · intro h
    have hcoeff := congrArg (fun p : Polynomial => p.coeff 1 1) h
    exact eq_of_add_eq_zero _ _ (by simpa [add, monomial, zero] using hcoeff)
  · rintro rfl
    apply ext
    intro i j
    by_cases h : i = 1 ∧ j = 1
    · simpa [add, monomial, zero, h] using self_add a
    · simp [add, monomial, zero, h]

/-- The constant 1 maps to the nonzero generator of that line. -/
theorem mixed_basis_generator : syzygy (monomial 1 0 0) = (monomial 1 0 1, monomial 1 1 0) := by
  simp [syzygy, mulX_monomial, mulY_monomial]

theorem mixed_basis_generator_nonzero : syzygy (monomial 1 0 0) ≠ (zero, zero) := by
  intro h
  rw [mixed_basis_generator] at h
  have hcoeff := congrArg (fun p : Polynomial × Polynomial => p.1.coeff 0 1) h
  change (1 : F2) = 0 at hcoeff
  exact (by decide : (1 : F2) ≠ 0) hcoeff

abbrev Bidegree := Nat × Nat

/-- Degrees of the free generators in the ideal's minimal resolution. -/
def summandDegrees : Nat → List Bidegree
  | 0 => [(1, 0), (0, 1)]
  | 1 => [(1, 1)]
  | _ => []

def betti (i : Nat) (degree : Bidegree) : Nat := (summandDegrees i).count degree

theorem mixed_betti : betti 1 (1, 1) = 1 := by decide

/-- The mixed coordinate of a sum of two axis-supported tables is zero.
The coefficients may be rational, as for a Boij–Söderberg cone. -/
theorem axis_sum_mixed_zero {A : Type u} [Add A] [OfNat A 0]
    (addZero : (0 : A) + 0 = 0) (left right : Nat → Bidegree → A)
    (leftSupport : ∀ i a b, b ≠ 0 → left i (a, b) = 0)
    (rightSupport : ∀ i a b, a ≠ 0 → right i (a, b) = 0) :
    left 1 (1, 1) + right 1 (1, 1) = 0 := by
  rw [leftSupport 1 1 1 (by decide), rightSupport 1 1 1 (by decide), addZero]

theorem mixed_entry_obstructs_sum {A : Type u} [Add A] [OfNat A 0] [OfNat A 1]
    (addZero : (0 : A) + 0 = 0) (oneNonzero : (1 : A) ≠ 0)
    (table left right : Nat → Bidegree → A) (mixed : table 1 (1, 1) = 1)
    (leftSupport : ∀ i a b, b ≠ 0 → left i (a, b) = 0)
    (rightSupport : ∀ i a b, a ≠ 0 → right i (a, b) = 0) :
    ¬ ∀ i degree, table i degree = left i degree + right i degree := by
  intro eq
  have h := eq 1 (1, 1)
  rw [mixed, axis_sum_mixed_zero addZero left right leftSupport rightSupport] at h
  exact oneNonzero h

#print axioms presentation_range
#print axioms presentation_syzygy
#print axioms syzygy_injective
#print axioms presentation_kernel
#print axioms syzygy_reduces_to_zero
#print axioms mixed_homogeneous_kernel
#print axioms mixed_basis_generator_nonzero
#print axioms mixed_betti
#print axioms mixed_entry_obstructs_sum

end MixedBetti
