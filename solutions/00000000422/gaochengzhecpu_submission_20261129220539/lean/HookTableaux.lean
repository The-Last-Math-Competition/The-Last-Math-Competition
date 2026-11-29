import Std

namespace HookTableaux

/-- A standard tableau of shape `(m + 1, 1)`, recorded by the row of each
    label. Labels have zero-based indices. The unique lower label cannot be
    zero, because the upper-left entry is one. The top row is reconstructed
    uniquely by writing the remaining labels in increasing order. -/
structure Tableau (m : Nat) where
  lowerRow : Fin (m + 2) → Bool
  firstIsUpper : lowerRow 0 = false
  lowerExists : ∃ j, lowerRow j = true
  lowerUnique : ∀ {i j}, lowerRow i = true → lowerRow j = true → i = j

private theorem tableau_ext {m : Nat} {t u : Tableau m}
    (h : t.lowerRow = u.lowerRow) : t = u := by
  cases t
  cases u
  cases h
  rfl

/-- Put the label `i + 2` in the lower box. -/
def fromIndex {m : Nat} (i : Fin (m + 1)) : Tableau m where
  lowerRow j := decide (j = i.succ)
  firstIsUpper := by
    have h : (0 : Fin (m + 2)) ≠ i.succ := (Fin.succ_ne_zero i).symm
    simp [h]
  lowerExists := ⟨i.succ, by simp⟩
  lowerUnique := by
    intro a b ha hb
    exact (of_decide_eq_true ha).trans (of_decide_eq_true hb).symm

theorem allTableaux {m : Nat} (t : Tableau m) : ∃ i, fromIndex i = t := by
  obtain ⟨j, hj⟩ := t.lowerExists
  have different : j ≠ 0 := by
    intro h
    rw [h, t.firstIsUpper] at hj
    contradiction
  let i := j.pred different
  have hs : i.succ = j := Fin.succ_pred j different
  refine ⟨i, tableau_ext ?_⟩
  funext k
  change decide (k = i.succ) = t.lowerRow k
  rw [hs]
  by_cases eq : k = j
  · subst k
    simp [hj]
  · have neg : t.lowerRow k ≠ true := fun hk => eq (t.lowerUnique hk hj)
    cases h : t.lowerRow k <;> simp_all

/-- The label `i + 1` is a descent exactly when its successor is in a
    strictly lower row. -/
def isDescent {m : Nat} (t : Tableau m) (i : Fin (m + 1)) : Bool :=
  !t.lowerRow i.castSucc && t.lowerRow i.succ

theorem isDescent_fromIndex {m : Nat} (i j : Fin (m + 1)) :
    isDescent (fromIndex j) i = true ↔ i = j := by
  constructor
  · intro h
    change (!decide (i.castSucc = j.succ) && decide (i.succ = j.succ)) = true at h
    exact Fin.succ_inj.mp (of_decide_eq_true (Bool.and_eq_true_iff.mp h).2)
  · rintro rfl
    simp [isDescent, fromIndex, Fin.ne_of_lt (Fin.castSucc_lt_succ i)]

theorem fromIndex_injective {m : Nat} {i j : Fin (m + 1)}
    (h : fromIndex i = fromIndex j) : i = j := by
  have hi := (isDescent_fromIndex i i).2 rfl
  rw [h] at hi
  exact (isDescent_fromIndex i j).1 hi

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
      exact (Fin.succ_ne_zero i).symm
    · exact ih.map Fin.succ (fun _ _ hn he => hn (Fin.succ_inj.mp he))

/-- Each standard tableau occurs once in the uniform sample space. -/
def tableaux (m : Nat) : List (Tableau m) :=
  (List.finRange (m + 1)).map fromIndex

theorem tableaux_contains {m : Nat} (t : Tableau m) : t ∈ tableaux m := by
  obtain ⟨i, hi⟩ := allTableaux t
  exact List.mem_map.mpr ⟨i, finRange_contains i, hi⟩

theorem tableaux_nodup (m : Nat) : (tableaux m).Nodup :=
  (finRange_nodup (m + 1)).map fromIndex (fun _ _ hn he => hn (fromIndex_injective he))

theorem tableaux_count (m : Nat) : (tableaux m).length = m + 1 := by
  simp [tableaux]

def descentIndices {m : Nat} (t : Tableau m) : List (Fin (m + 1)) :=
  (List.finRange (m + 1)).filter (isDescent t)

theorem descentIndices_fromIndex {m : Nat} (i : Fin (m + 1)) :
    descentIndices (fromIndex i) = [i] := by
  have inList : i ∈ descentIndices (fromIndex i) :=
    List.mem_filter.mpr ⟨finRange_contains i, (isDescent_fromIndex i i).2 rfl⟩
  have only : ∀ j ∈ descentIndices (fromIndex i), j = i := fun j h =>
    (isDescent_fromIndex j i).1 (List.mem_filter.mp h).2
  have distinct : (descentIndices (fromIndex i)).Nodup :=
    (finRange_nodup (m + 1)).filter _
  cases h : descentIndices (fromIndex i) with
  | nil => simp [h] at inList
  | cons j rest =>
    have jIsI : j = i := only j (h ▸ List.mem_cons_self)
    subst j
    cases rest with
    | nil => rfl
    | cons k tail =>
      have kIsI : k = i := only k (h ▸ List.mem_cons_of_mem _ List.mem_cons_self)
      have ne := (List.pairwise_cons.mp (h ▸ distinct)).1 k List.mem_cons_self
      exact False.elim (ne kIsI.symm)

def des {m : Nat} (t : Tableau m) : Nat := (descentIndices t).length

def maj {m : Nat} (t : Tableau m) : Nat :=
  ((descentIndices t).map fun i => i.val + 1).sum

theorem statistics_fromIndex {m : Nat} (i : Fin (m + 1)) :
    des (fromIndex i) = 1 ∧ maj (fromIndex i) = i.val + 1 := by
  simp [des, maj, descentIndices_fromIndex]

/-- Joint law as a list of outcomes, with each tableau weighted equally. -/
theorem joint_law (m : Nat) :
    (tableaux m).map (fun t => (des t, maj t)) =
      (List.finRange (m + 1)).map (fun i => (1, i.val + 1)) := by
  simp [tableaux, List.map_map, Function.comp_def, (statistics_fromIndex _).1,
    (statistics_fromIndex _).2]

/-- An integer bound for twice the centered major index, for all tableaux. -/
theorem centered_bounds {m : Nat} (t : Tableau m) :
    -(m : Int) ≤ 2 * (maj t : Int) - ((m : Int) + 2) ∧
       2 * (maj t : Int) - ((m : Int) + 2) ≤ (m : Int) := by
  obtain ⟨i, hi⟩ := allTableaux t
  rw [← hi, (statistics_fromIndex i).2]
  have bound := i.isLt
  omega

#print axioms allTableaux
#print axioms tableaux_nodup
#print axioms descentIndices_fromIndex
#print axioms joint_law
#print axioms centered_bounds

end HookTableaux
