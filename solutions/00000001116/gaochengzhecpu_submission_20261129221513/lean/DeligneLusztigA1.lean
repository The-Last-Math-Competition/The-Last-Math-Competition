import Std

namespace DeligneLusztigA1

abbrev F3 := Fin 3
abbrev Vector := F3 × F3
abbrev NonzeroVector := {v : Vector // v ≠ (0, 0)}

def scalarRelated (v w : Vector) : Prop :=
  ∃ a : F3, a ≠ 0 ∧ w = (a * v.1, a * v.2)

instance (v w : Vector) : Decidable (scalarRelated v w) :=
  decidable_of_iff (¬ ∀ a : F3, ¬ (a ≠ 0 ∧ w = (a * v.1, a * v.2))) (by
    constructor
    · intro h
      exact Classical.byContradiction fun hn => h (fun a ha => hn ⟨a, ha⟩)
    · rintro ⟨a, ha⟩ hn
      exact hn a ha)

/-- The affine slope, with none denoting the point at infinity.
In F₃ each nonzero scalar is its own inverse. -/
def slope (v : Vector) : Option F3 :=
  if v.1 = 0 then none else some (v.1 * v.2)

private theorem slope_exhaustive :
    ∀ x y u v : F3, (x, y) ≠ (0, 0) → (u, v) ≠ (0, 0) →
      (scalarRelated (x, y) (u, v) ↔ slope (x, y) = slope (u, v)) := by
  decide

theorem sameLine_iff_slope (v w : NonzeroVector) :
    scalarRelated v.val w.val ↔ slope v.val = slope w.val := by
  exact slope_exhaustive v.val.1 v.val.2 w.val.1 w.val.2 v.property w.property

def normalize : Option F3 → NonzeroVector
  | none => ⟨(0, 1), by decide⟩
  | some a => ⟨(1, a), by simp⟩

theorem slope_normalize (i : Option F3) : slope (normalize i).val = i := by
  cases i with
  | none => rfl
  | some a =>
    have h : ∀ x : F3, slope (normalize (some x)).val = some x := by decide
    exact h a

def projectiveSetoid : Setoid NonzeroVector where
  r v w := slope v.val = slope w.val
  iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩

abbrev ProjectiveLine := Quotient projectiveSetoid

def projectiveSlope : ProjectiveLine → Option F3 :=
  Quotient.lift (fun v => slope v.val) (fun _ _ h => h)

def projectivePoint (i : Option F3) : ProjectiveLine :=
  Quotient.mk projectiveSetoid (normalize i)

theorem projectiveSlope_point (i : Option F3) :
    projectiveSlope (projectivePoint i) = i :=
  slope_normalize i

theorem projectivePoint_slope (p : ProjectiveLine) :
    projectivePoint (projectiveSlope p) = p := by
  induction p using Quotient.inductionOn with
  | _ v =>
    apply Quotient.sound
    exact slope_normalize (slope v.val)

def rationalSlopes : List (Option F3) := [none, some 0, some 1, some 2]

theorem rationalSlopes_complete (i : Option F3) : i ∈ rationalSlopes := by
  cases i with
  | none => decide
  | some a =>
    have h : ∀ x : F3, some x ∈ rationalSlopes := by decide
    exact h a

def rationalPunctures : List ProjectiveLine :=
  rationalSlopes.map projectivePoint

theorem rationalPunctures_complete (p : ProjectiveLine) : p ∈ rationalPunctures :=
  List.mem_map.mpr ⟨projectiveSlope p, rationalSlopes_complete _, projectivePoint_slope p⟩

theorem rationalPunctures_nodup : rationalPunctures.Nodup := by
  have h : rationalSlopes.Nodup := by decide
  exact h.map projectivePoint (fun _ _ ne eq =>
    ne (by simpa only [projectiveSlope_point] using congrArg projectiveSlope eq))

theorem rationalPunctures_count : rationalPunctures.length = 4 := rfl

section Diagonal

variable {A : Type u} [Add A] [Sub A] [OfNat A 0]

/-- Elementary identities of an additive commutative group.
In particular, these hold in the cohomology coefficient field. -/
structure DifferenceLaws (A : Type u) [Add A] [Sub A] [OfNat A 0] : Prop where
  subZero : ∀ a : A, a - 0 = a
  subAddCancel : ∀ a b : A, a - b + b = a
  addSubAddLeft : ∀ c a b : A, (c + a) - (c + b) = a - b
  subEqSub : ∀ a b c d : A, a - b = c - d → a - c = b - d

def differences (v : Fin 4 → A) : Fin 3 → A :=
  fun i => v i.succ - v 0

def differenceSetoid (A : Type u) [Add A] [Sub A] [OfNat A 0] : Setoid (Fin 4 → A) where
  r v w := differences v = differences w
  iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩

theorem sameDifferences_iff_diagonalShift (laws : DifferenceLaws A) (v w : Fin 4 → A) :
    differences v = differences w ↔ ∃ c : A, ∀ i, v i = c + w i := by
  constructor
  · intro h
    refine ⟨v 0 - w 0, ?_⟩
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact (laws.subAddCancel _ _).symm
    · have eq := laws.subEqSub (v j.succ) (v 0) (w j.succ) (w 0) (congrFun h j)
      rw [← eq, laws.subAddCancel]
  · rintro ⟨c, h⟩
    funext i
    change v i.succ - v 0 = w i.succ - w 0
    rw [h i.succ, h 0, laws.addSubAddLeft]

abbrev DiagonalQuotient (A : Type u) [Add A] [Sub A] [OfNat A 0] :=
  Quotient (differenceSetoid A)

def quotientDifferences : DiagonalQuotient A → (Fin 3 → A) :=
  Quotient.lift differences (fun _ _ h => h)

def quotientOfCoordinates (v : Fin 3 → A) : DiagonalQuotient A :=
  Quotient.mk (differenceSetoid A) (Fin.cases 0 v)

theorem differences_coordinates (laws : DifferenceLaws A) (v : Fin 3 → A) :
    quotientDifferences (quotientOfCoordinates v) = v := by
  funext i
  change (Fin.cases (motive := fun _ : Fin 4 => A) 0 v) i.succ -
    (Fin.cases (motive := fun _ : Fin 4 => A) 0 v) 0 = v i
  rw [Fin.cases_succ, Fin.cases_zero, laws.subZero]

theorem coordinates_differences (laws : DifferenceLaws A) (q : DiagonalQuotient A) :
    quotientOfCoordinates (quotientDifferences q) = q := by
  induction q using Quotient.inductionOn with
  | _ v =>
    apply Quotient.sound
    exact differences_coordinates laws (differences v)

end Diagonal

def weylAction (a x : Bool) : Bool := if a then !x else x

theorem weylAction_classifies_permutations (f : Bool → Bool)
    (hf : ∀ x y, f x = f y → x = y) : ∃ a, f = weylAction a := by
  have hne : f false ≠ f true := by
    intro h
    cases hf false true h
  cases h₀ : f false <;> cases h₁ : f true
  · exact False.elim (hne (h₀.trans h₁.symm))
  · exact ⟨false, funext fun x => by cases x <;> simp [weylAction, h₀, h₁]⟩
  · exact ⟨true, funext fun x => by cases x <;> simp [weylAction, h₀, h₁]⟩
  · exact False.elim (hne (h₀.trans h₁.symm))

theorem weylActions_distinct : weylAction false ≠ weylAction true := by
  intro h
  have eq := congrFun h false
  cases eq

def weylMul (a b : Bool) : Bool := xor a b

theorem weylMul_action : ∀ a b x : Bool,
    weylAction (weylMul a b) x = weylAction a (weylAction b x) := by decide

theorem weylMul_comm : ∀ a b : Bool, weylMul a b = weylMul b a := by decide

theorem weylMul_self : ∀ a : Bool, weylMul a a = false := by decide

def weylCommutator (a b : Bool) : Bool := weylMul (weylMul (weylMul a b) a) b

theorem weylCommutator_trivial : ∀ a b : Bool, weylCommutator a b = false := by decide

def weylAbelianizationRepresentatives : List Bool := [false, true]

theorem weylAbelianization_complete :
    ∀ a : Bool, a ∈ weylAbelianizationRepresentatives := by decide

theorem weylAbelianization_nodup : weylAbelianizationRepresentatives.Nodup := by decide

theorem firstBetti_differs_from_weylAbelianization :
    rationalPunctures.length - 1 ≠ weylAbelianizationRepresentatives.length := by decide

theorem openCurvePointCount (m : Nat) : 3 ^ m + 1 - rationalPunctures.length = 3 ^ m - 3 := by
  rw [rationalPunctures_count]
  omega

#print axioms sameLine_iff_slope
#print axioms rationalPunctures_complete
#print axioms rationalPunctures_nodup
#print axioms sameDifferences_iff_diagonalShift
#print axioms coordinates_differences
#print axioms weylAction_classifies_permutations
#print axioms weylCommutator_trivial
#print axioms firstBetti_differs_from_weylAbelianization

end DeligneLusztigA1
