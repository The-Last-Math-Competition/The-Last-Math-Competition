import Std

namespace PrimeDenominator

/-- A finite sum over the selected integers from 2 through n+1. -/
def selectedSum (selected : Nat → Bool) (term : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => selectedSum selected term n + if selected (n + 2) then term (n + 2) else 0

theorem reciprocal_square_le_telescope (scale k : Nat) (hk : 0 < k)
    (exactScale : k * (k + 1) ∣ scale) :
    scale / (k + 1)^2 + scale / (k + 1) ≤ scale / k := by
  obtain ⟨w, rfl⟩ := exactScale
  have hkp : 0 < k + 1 := by omega
  have hkprod : 0 < k * (k + 1) := Nat.mul_pos hk hkp
  have hprod : k * (k + 1) ≤ (k + 1)^2 := by
    simpa only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul] using
      Nat.mul_le_mul_right (k + 1) (Nat.le_succ k)
  have hsq : k * (k + 1) * w / (k + 1)^2 ≤ w := by
    calc
      _ ≤ k * (k + 1) * w / (k * (k + 1)) := Nat.div_le_div_left hprod hkprod
      _ = w := Nat.mul_div_cancel_left w hkprod
  have hleft : k * (k + 1) * w / (k + 1) = k * w := by
    rw [show k * (k + 1) * w = (k * w) * (k + 1) by ac_rfl]
    exact Nat.mul_div_cancel (k * w) hkp
  have hright : k * (k + 1) * w / k = (k + 1) * w := by
    rw [Nat.mul_assoc]
    exact Nat.mul_div_cancel_left ((k + 1) * w) hk
  rw [hleft, hright, Nat.add_mul, Nat.one_mul]
  omega

theorem reciprocal_cube_le_square (scale k : Nat) (hk : 0 < k) :
    scale / k^3 ≤ scale / k^2 := by
  apply Nat.div_le_div_left
  · calc
      k^2 = k^2 * 1 := (Nat.mul_one _).symm
      _ ≤ k^2 * k := Nat.mul_le_mul_left _ (by omega)
      _ = k^3 := (Nat.pow_succ k 2).symm
  · exact Nat.pow_pos hk

/-- Both stated series are bounded by the same full telescoping sum.
For exact rational values, take scale to be a common multiple of the
denominators; the inequality also holds for the corresponding floor values. -/
theorem conjectured_sums_bounded (selected : Nat → Bool) (scale n : Nat)
    (exactScale : ∀ k, 1 ≤ k → k ≤ n → k * (k+1) ∣ scale) :
    selectedSum selected (fun p => scale / p^2) n + scale / (n+1) ≤ scale ∧
    selectedSum selected (fun p => scale / p^3) n + scale / (n+1) ≤ scale := by
  induction n with
  | zero => simp [selectedSum]
  | succ n ih =>
    have h := ih (fun k hk hn => exactScale k hk (by omega))
    have step : scale / (n+2)^2 + scale / (n+2) ≤ scale / (n+1) :=
      reciprocal_square_le_telescope scale (n+1) (by omega)
        (exactScale (n+1) (by omega) (by omega))
    have cube := reciprocal_cube_le_square scale (n+2) (by omega)
    have drop : scale / (n+2) ≤ scale / (n+1) :=
      Nat.div_le_div_left (by omega) (by omega)
    change selectedSum selected (fun p => scale / p^2) (n+1) + scale / (n+2) ≤ scale ∧
      selectedSum selected (fun p => scale / p^3) (n+1) + scale / (n+2) ≤ scale
    cases hs : selected (n+2) <;> simp only [selectedSum, hs, Bool.false_eq_true,
      if_false, if_true] <;> omega

/-- At a prime p, the Duffin--Schaeffer weight for u(p) = 1/(2p)
is (p-1)/(2p²). Its lower bound 1/(4p) is verified after clearing
both positive denominators. -/
theorem ds_weight_cross_comparison (p : Nat) (hp : 2 ≤ p) :
    2 * p^2 ≤ (4 * p) * (p - 1) := by
  calc
    _ = p * (2 * p) := by rw [Nat.pow_succ, Nat.pow_one]; ac_rfl
    _ ≤ (2 * (p - 1)) * (2 * p) := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by change 2 * (p - 1) * (2 * p) = (2 * 2 * p) * (p - 1); ac_rfl

theorem ds_weight_lower (p scale : Nat) (hp : 2 ≤ p)
    (exactScale : (2 * p^2) * (4 * p) ∣ scale) :
    scale / (4 * p) ≤ scale / (2 * p^2) * (p - 1) := by
  obtain ⟨w, rfl⟩ := exactScale
  have pa : 0 < 2 * p^2 := Nat.mul_pos (by decide) (Nat.pow_pos (by omega))
  have pb : 0 < 4 * p := Nat.mul_pos (by decide) (by omega)
  have cross := Nat.mul_le_mul_right w (ds_weight_cross_comparison p hp)
  rw [show (2 * p^2) * (4 * p) * w = (2 * p^2 * w) * (4 * p) by ac_rfl,
    Nat.mul_div_cancel _ pb]
  rw [show (2 * p^2 * w) * (4 * p) = (2 * p^2) * (4 * p * w) by ac_rfl,
    Nat.mul_div_cancel_left _ pa]
  simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using cross

theorem ds_partial_sum_lower (selected : Nat → Bool) (scale n : Nat)
    (exactScale : ∀ p, 2 ≤ p → p ≤ n+1 → (2*p^2) * (4*p) ∣ scale) :
    selectedSum selected (fun p => scale / (4*p)) n ≤
      selectedSum selected (fun p => (scale / (2*p^2)) * (p-1)) n := by
  induction n with
  | zero => simp [selectedSum]
  | succ n ih =>
    have h := ih (fun p hp hn => exactScale p hp (by omega))
    have step := ds_weight_lower (n+2) scale (by omega)
      (exactScale (n+2) (by omega) (by omega))
    cases hs : selected (n+2) <;> simp only [selectedSum, hs, Bool.false_eq_true,
      if_false, if_true] <;> omega

/-- Existence of a positive common scale for any finite list of positive
denominators. The preceding bounds can therefore be used without rounding. -/
theorem common_scale (denominators : List Nat)
    (positive : ∀ d ∈ denominators, 0 < d) :
    ∃ scale : Nat, 0 < scale ∧ ∀ d ∈ denominators, d ∣ scale := by
  induction denominators with
  | nil => exact ⟨1, by decide, by simp⟩
  | cons d ds ih =>
    have hd : 0 < d := positive d (by simp)
    obtain ⟨scale, hs, factors⟩ := ih (fun n hn => positive n (by simp [hn]))
    refine ⟨d * scale, Nat.mul_pos hd hs, ?_⟩
    intro n hn
    rcases List.mem_cons.mp hn with heq | hn
    · subst n
      exact Nat.dvd_mul_right d scale
    · exact Nat.dvd_trans (factors n hn) (Nat.dvd_mul_left scale d)

#print axioms conjectured_sums_bounded
#print axioms ds_partial_sum_lower
#print axioms common_scale

end PrimeDenominator
