import Std

namespace Pieri

/-- Row lengths in a common finite grid. Partitions are the nonincreasing
row lengths. The tableau argument works for every pair of row-length arrays. -/
abbrev Shape (rows columns : Nat) := Fin rows → Fin (columns + 1)

abbrev Position (rows columns : Nat) := Fin rows × Fin columns

def InShape {rows columns : Nat} (ν μ : Shape rows columns)
    (p : Position rows columns) : Prop :=
  (μ p.1).val ≤ p.2.val ∧ p.2.val < (ν p.1).val

instance {rows columns : Nat} (ν μ : Shape rows columns)
    (p : Position rows columns) : Decidable (InShape ν μ p) :=
  inferInstanceAs (Decidable ((μ p.1).val ≤ p.2.val ∧ p.2.val < (ν p.1).val))

abbrev Box {rows columns : Nat} (ν μ : Shape rows columns) :=
  {p : Position rows columns // InShape ν μ p}

private theorem finRange_contains {n : Nat} (i : Fin n) : i ∈ List.finRange n := by
  have hi : i.val < (List.finRange n).length := by simp
  have he : (List.finRange n)[i.val] = i := by simp
  exact he ▸ List.getElem_mem hi

private theorem finRange_nodup (n : Nat) : (List.finRange n).Nodup := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ]
    apply List.pairwise_cons.mpr
    constructor
    · intro x hx
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
      exact Fin.succ_ne_zero i |>.symm
    · exact ih.map Fin.succ (fun _ _ hn he => hn (Fin.succ_inj.mp he))

private def readingGrid (rows columns : Nat) : List (Position rows columns) :=
  (List.finRange rows).flatMap fun r =>
    (List.finRange columns).reverse.map fun c => (r, c)

private theorem readingGrid_contains {rows columns : Nat} (p : Position rows columns) :
    p ∈ readingGrid rows columns := by
  rcases p with ⟨r, c⟩
  exact List.mem_flatMap.mpr ⟨r, finRange_contains r,
    List.mem_map.mpr ⟨c, List.mem_reverse.mpr (finRange_contains c), rfl⟩⟩

private theorem readingGrid_nodup (rows columns : Nat) :
    (readingGrid rows columns).Nodup := by
  have columnNodup : (List.finRange columns).reverse.Nodup := by
    exact List.pairwise_reverse.mpr ((finRange_nodup columns).imp fun hne => Ne.symm hne)
  apply List.pairwise_flatMap.mpr
  constructor
  · intro r _
    exact columnNodup.map (fun c => (r, c))
      (fun _ _ hne he => hne (congrArg Prod.snd he))
  · exact (finRange_nodup rows).imp (by
      intro r s hrs x hx y hy he
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
      exact hrs (congrArg Prod.fst he))

private def toBox {rows columns : Nat} (ν μ : Shape rows columns)
    (p : Position rows columns) : Option (Box ν μ) :=
  if hp : InShape ν μ p then some ⟨p, hp⟩ else none

/-- Each skew box, from the top row to the bottom and right to left in a row. -/
def readingBoxes {rows columns : Nat} (ν μ : Shape rows columns) : List (Box ν μ) :=
  (readingGrid rows columns).filterMap (toBox ν μ)

theorem readingBoxes_contains {rows columns : Nat} {ν μ : Shape rows columns}
    (b : Box ν μ) : b ∈ readingBoxes ν μ := by
  exact List.mem_filterMap.mpr ⟨b.val, readingGrid_contains b.val, by
    simp [toBox, b.property]⟩

private theorem toBox_val {rows columns : Nat} {ν μ : Shape rows columns}
    {p : Position rows columns} {b : Box ν μ} (h : toBox ν μ p = some b) : b.val = p := by
  unfold toBox at h
  split at h
  · cases h
    rfl
  · contradiction

theorem readingBoxes_nodup {rows columns : Nat} (ν μ : Shape rows columns) :
    (readingBoxes ν μ).Nodup := by
  refine List.Pairwise.filterMap (R := (· ≠ ·)) (S := (· ≠ ·)) (toBox ν μ) ?_
    (readingGrid_nodup rows columns)
  intro p q hne a ha b hb he
  apply hne
  calc
    p = a.val := (toBox_val ha).symm
    _ = b.val := congrArg Subtype.val he
    _ = q := toBox_val hb

def Horizontal {rows columns : Nat} (ν μ : Shape rows columns) : Prop :=
  ∀ a b : Box ν μ, a.val.2 = b.val.2 → a.val.1 = b.val.1

abbrev Filling {rows columns : Nat} (ν μ : Shape rows columns) := Box ν μ → Nat

def WeakRows {rows columns : Nat} {ν μ : Shape rows columns}
    (f : Filling ν μ) : Prop :=
  ∀ a b : Box ν μ, a.val.1 = b.val.1 → a.val.2 < b.val.2 → f a ≤ f b

def StrictColumns {rows columns : Nat} {ν μ : Shape rows columns}
    (f : Filling ν μ) : Prop :=
  ∀ a b : Box ν μ, a.val.2 = b.val.2 → a.val.1 < b.val.1 → f a < f b

def LatticeWord (word : List Nat) : Prop :=
  ∀ n i : Nat, 0 < i → (word.take n).count (i + 1) ≤ (word.take n).count i

/-- Content (k) consists of exactly k occurrences of the symbol one. -/
def OneRowContent {rows columns : Nat} {ν μ : Shape rows columns}
    (k : Nat) (f : Filling ν μ) : Prop :=
  (readingBoxes ν μ).length = k ∧ ∀ b, f b = 1

def OneRowLR {rows columns : Nat} {ν μ : Shape rows columns}
    (k : Nat) (f : Filling ν μ) : Prop :=
  OneRowContent k f ∧ WeakRows f ∧ StrictColumns f ∧
    LatticeWord ((readingBoxes ν μ).map f)

def allOnes {rows columns : Nat} (ν μ : Shape rows columns) : Filling ν μ :=
  fun _ => 1

theorem oneRowLR_unique {rows columns k : Nat} {ν μ : Shape rows columns}
    {f : Filling ν μ} (h : OneRowLR k f) : f = allOnes ν μ :=
  funext h.1.2

private theorem lattice_replicate_one (n : Nat) : LatticeWord (List.replicate n 1) := by
  intro prefixLength symbol positive
  have hne : symbol + 1 ≠ 1 := by omega
  have hcount : ((List.replicate n 1).take prefixLength).count (symbol + 1) = 0 := by
    apply List.count_eq_zero_of_not_mem
    simp [hne]
  rw [hcount]
  exact Nat.zero_le _

theorem allOnes_LR_iff {rows columns k : Nat} (ν μ : Shape rows columns) :
    OneRowLR k (allOnes ν μ) ↔ (readingBoxes ν μ).length = k ∧ Horizontal ν μ := by
  constructor
  · intro valid
    refine ⟨valid.1.1, ?_⟩
    intro a b sameColumn
    rcases Nat.lt_trichotomy a.val.1.val b.val.1.val with hlt | heq | hgt
    · exact False.elim (Nat.lt_irrefl 1 (valid.2.2.1 a b sameColumn hlt))
    · exact Fin.ext heq
    · exact False.elim (Nat.lt_irrefl 1 (valid.2.2.1 b a sameColumn.symm hgt))
  · rintro ⟨size, horizontal⟩
    refine ⟨⟨size, fun _ => rfl⟩, fun _ _ _ _ => Nat.le_refl 1, ?_, ?_⟩
    · intro a b sameColumn rowLT
      exact False.elim (Fin.ne_of_lt rowLT (horizontal a b sameColumn))
    · change LatticeWord ((readingBoxes ν μ).map (fun _ => 1))
      rw [List.map_const']
      exact lattice_replicate_one (readingBoxes ν μ).length

/-- Enumerate all content-(k) LR tableaux by checking the unique possible filling. -/
noncomputable def tableaux {rows columns : Nat} (ν μ : Shape rows columns)
    (k : Nat) : List (Filling ν μ) := by
  classical
  exact [allOnes ν μ].filter fun f => decide (OneRowLR k f)

theorem mem_tableaux_iff {rows columns k : Nat} {ν μ : Shape rows columns}
    {f : Filling ν μ} : f ∈ tableaux ν μ k ↔ OneRowLR k f := by
  classical
  constructor
  · intro h
    simpa [tableaux] using (List.mem_filter.mp h).2
  · intro h
    have hf := oneRowLR_unique h
    subst f
    simp [tableaux, h]

theorem tableaux_nodup {rows columns k : Nat} {ν μ : Shape rows columns} :
    (tableaux ν μ k).Nodup := by
  unfold tableaux
  exact List.Pairwise.filter _ (by simp)

noncomputable def coefficient {rows columns : Nat} (ν μ : Shape rows columns)
    (k : Nat) : Nat :=
  (tableaux ν μ k).length

open scoped Classical in
theorem coefficient_pieri {rows columns : Nat} (ν μ : Shape rows columns) (k : Nat) :
    coefficient ν μ k =
      if (readingBoxes ν μ).length = k ∧ Horizontal ν μ then 1 else 0 := by
  classical
  by_cases h : (readingBoxes ν μ).length = k ∧ Horizontal ν μ
  · have hv := (allOnes_LR_iff (k := k) ν μ).mpr h
    simp [coefficient, tableaux, h, hv]
  · have hv : ¬OneRowLR k (allOnes ν μ) := fun hv =>
      h ((allOnes_LR_iff (k := k) ν μ).mp hv)
    simp [coefficient, tableaux, h, hv]

theorem coefficient_zero_or_one {rows columns : Nat} (ν μ : Shape rows columns) (k : Nat) :
    coefficient ν μ k = 0 ∨ coefficient ν μ k = 1 := by
  rw [coefficient_pieri]
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem row_coprime_or_equal {rows columns : Nat} (ν μ η : Shape rows columns) (k : Nat) :
    Nat.gcd (coefficient ν μ k) (coefficient ν η k) = 1 ∨
      coefficient ν μ k = coefficient ν η k := by
  rcases coefficient_zero_or_one ν μ k with hμ | hμ <;>
    rcases coefficient_zero_or_one ν η k with hη | hη <;> simp [hμ, hη]

theorem between_row_values {rows columns : Nat} (ν μ η : Shape rows columns) (k n : Nat)
    (lo : coefficient ν μ k ≤ n) (hi : n ≤ coefficient ν η k) :
    n = coefficient ν μ k ∨ n = coefficient ν η k := by
  rcases coefficient_zero_or_one ν μ k with hμ | hμ <;>
    rcases coefficient_zero_or_one ν η k with hη | hη <;> omega

#print axioms readingBoxes_contains
#print axioms readingBoxes_nodup
#print axioms tableaux_nodup
#print axioms mem_tableaux_iff
#print axioms coefficient_pieri
#print axioms row_coprime_or_equal
#print axioms between_row_values

end Pieri
