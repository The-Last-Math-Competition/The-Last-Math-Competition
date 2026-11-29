import Std

namespace RibbonProducts

abbrev Word := List Bool

/-- The signed coefficient for deleting or retaining one cut. -/
def cutWeight : Bool → Bool → Int
  | false, false => 1
  | false, true => 0
  | true, false => -1
  | true, true => 1

/-- Complete-basis coefficient of a ribbon in the signed coarsening expansion.
Words of different lengths are in different degrees. -/
def ribbonCoeff : Word → Word → Int
  | [], [] => 1
  | a :: u, b :: v => cutWeight a b * ribbonCoeff u v
  | _, _ => 0

private theorem coefficient_zero_of_length_ne (u v : Word) (h : u.length ≠ v.length) :
    ribbonCoeff u v = 0 := by
  induction u generalizing v with
  | nil => cases v <;> simp_all [ribbonCoeff]
  | cons a u ih =>
    cases v with
    | nil => rfl
    | cons b v =>
      have hv : u.length ≠ v.length := by simpa using h
      simp [ribbonCoeff, ih v hv]

theorem ribbonCoeff_join (u v p q : Word) (a b : Bool) (h : p.length = u.length) :
    ribbonCoeff (u ++ a :: v) (p ++ b :: q) =
      ribbonCoeff u p * cutWeight a b * ribbonCoeff v q := by
  induction u generalizing p with
  | nil =>
    have hp : p = [] := by simpa using h
    simp [hp, ribbonCoeff]
  | cons c u ih =>
    cases p with
    | nil => simp at h
    | cons e p =>
      have hp : p.length = u.length := by simpa using h
      simp [ribbonCoeff, ih p hp, Int.mul_assoc]

/-- Complete-basis coefficients of a product with at least one factor.
At a junction, complete words multiply by inserting a cut. -/
def completeProduct (first : Word) (rest : List Word) (test : Word) : Int :=
  match rest with
  | [] => ribbonCoeff first test
  | next :: tail =>
    match test.drop first.length with
    | true :: suffix =>
      ribbonCoeff first (test.take first.length) * completeProduct next tail suffix
    | _ => 0

/-- The output words from choosing at every junction to cut or join.
Each such choice describes a ribbon tiling with the prescribed ordered tiles. -/
def outputs (first : Word) (rest : List Word) : List Word :=
  match rest with
  | [] => [first]
  | next :: tail =>
    (outputs next tail).flatMap fun w => [first ++ false :: w, first ++ true :: w]

private theorem sum_pair_map {α β : Type} (xs : List α) (left right : α → β)
    (f : β → Int) :
    ((xs.flatMap fun x => [left x, right x]).map f).sum =
      (xs.map fun x => f (left x) + f (right x)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih, Int.add_assoc]

private theorem sum_map_mul (xs : List Word) (f : Word → Int) (k : Int) :
    (xs.map fun x => k * f x).sum = k * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Int.mul_add]

private theorem sum_map_zero (xs : List Word) : (xs.map fun _ => (0 : Int)).sum = 0 := by
  induction xs <;> simp_all

/-- In the complete basis, the ordered product equals the sum of precisely
the ribbons obtained by the independent junction choices. -/
theorem expansion_in_complete_basis (first : Word) (rest : List Word) (test : Word) :
    completeProduct first rest test = ((outputs first rest).map fun w => ribbonCoeff w test).sum := by
  induction rest generalizing first test with
  | nil => simp [completeProduct, outputs]
  | cons next tail ih =>
    rw [outputs, sum_pair_map]
    cases h : test.drop first.length with
    | nil =>
      have hshort : test.length ≤ first.length := by
        have hlen := congrArg List.length h
        simp at hlen
        omega
      have hzero (b : Bool) (w : Word) :
          ribbonCoeff (first ++ b :: w) test = 0 := by
        apply coefficient_zero_of_length_ne
        simp
        omega
      simp only [completeProduct, h, hzero, Int.zero_add]
      exact (sum_map_zero _).symm
    | cons bit suffix =>
      have hlong : first.length ≤ test.length := by
        have hlen := congrArg List.length h
        simp at hlen
        omega
      have hlen : (test.take first.length).length = first.length := List.length_take_of_le hlong
      have hsplit : test.take first.length ++ bit :: suffix = test := by
        rw [← h, List.take_append_drop]
      have hcoef (b : Bool) (w : Word) :
          ribbonCoeff (first ++ b :: w) test =
            ribbonCoeff first (test.take first.length) * cutWeight b bit * ribbonCoeff w suffix := by
        calc
          ribbonCoeff (first ++ b :: w) test =
              ribbonCoeff (first ++ b :: w) (test.take first.length ++ bit :: suffix) :=
            congrArg (ribbonCoeff (first ++ b :: w)) hsplit.symm
          _ = _ := ribbonCoeff_join first w (test.take first.length) suffix b bit hlen
      cases bit with
      | false =>
        simp only [completeProduct, h, hcoef, cutWeight, Int.mul_one, Int.mul_neg,
          Int.neg_mul, Int.add_right_neg]
        exact (sum_map_zero _).symm
      | true =>
        simp only [completeProduct, h, hcoef, cutWeight, Int.mul_zero, Int.zero_mul,
          Int.zero_add, Int.mul_one]
        rw [sum_map_mul, ih]

/-- The junction positions depend only on the factor sizes. Distinct choices
therefore give distinct output words. -/
theorem outputs_nodup (first : Word) (rest : List Word) : (outputs first rest).Nodup := by
  induction rest generalizing first with
  | nil => simp [outputs]
  | cons next tail ih =>
    rw [outputs]
    apply List.pairwise_flatMap.mpr
    constructor
    · intro w _
      simp
    · apply (ih next).imp
      intro u v huv x hx y hy hxy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all

/-- Check the internal steps of each tile in the prescribed partition of
the output path into successive intervals. The junction step is unrestricted. -/
def tilesMatch (first : Word) (rest : List Word) (output : Word) : Bool :=
  match rest with
  | [] => output == first
  | next :: tail =>
    match output.drop first.length with
    | [] => false
    | _ :: suffix => (output.take first.length == first) && tilesMatch next tail suffix

theorem mem_outputs_iff_tilesMatch (first : Word) (rest : List Word) (output : Word) :
    output ∈ outputs first rest ↔ tilesMatch first rest output = true := by
  induction rest generalizing first output with
  | nil => simp [outputs, tilesMatch]
  | cons next tail ih =>
    constructor
    · intro h
      rw [outputs] at h
      obtain ⟨word, hword, hjoin⟩ := List.mem_flatMap.mp h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hjoin
      rcases hjoin with rfl | rfl <;>
        simp [tilesMatch, List.take_left, List.drop_left, (ih next word).mp hword]
    · intro h
      cases hdrop : output.drop first.length with
      | nil => simp [tilesMatch, hdrop] at h
      | cons bit suffix =>
        simp [tilesMatch, hdrop] at h
        have hsplit : first ++ bit :: suffix = output := by
          rw [← h.1, ← hdrop, List.take_append_drop]
        rw [← hsplit, outputs]
        exact List.mem_flatMap.mpr ⟨suffix, (ih next suffix).mpr h.2, by cases bit <;> simp⟩

/-- Multiplicity of an output in the ribbon expansion, and number of
prescribed ordered tilings of that ribbon. -/
def coefficient (first : Word) (rest : List Word) (output : Word) : Nat :=
  (outputs first rest).count output

private theorem count_of_nodup (xs : List Word) (w : Word) (h : xs.Nodup) :
    xs.count w = if w ∈ xs then 1 else 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hnot, hdistinct⟩ := List.nodup_cons.mp h
    by_cases hw : x = w
    · subst x
      simp [List.count_eq_zero_of_not_mem hnot]
    · simp [hw, Ne.symm hw, ih hdistinct]

theorem coefficient_is_tiling_count (first : Word) (rest : List Word) (output : Word) :
    coefficient first rest output = if tilesMatch first rest output then 1 else 0 := by
  rw [coefficient, count_of_nodup _ _ (outputs_nodup first rest)]
  simp only [mem_outputs_iff_tilesMatch]

theorem coefficient_zero_or_one (first : Word) (rest : List Word) (output : Word) :
    coefficient first rest output = 0 ∨ coefficient first rest output = 1 := by
  cases h : tilesMatch first rest output <;> simp [coefficient_is_tiling_count, h]

#print axioms expansion_in_complete_basis
#print axioms outputs_nodup
#print axioms mem_outputs_iff_tilesMatch
#print axioms coefficient_is_tiling_count
#print axioms coefficient_zero_or_one

end RibbonProducts
