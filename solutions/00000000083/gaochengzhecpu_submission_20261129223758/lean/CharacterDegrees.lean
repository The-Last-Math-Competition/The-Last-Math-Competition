import Std

namespace CharacterDegrees

/-- Primality by the absence of proper nonunit divisors. -/
def Prime (n : Nat) : Prop := 2 ≤ n ∧ ∀ d : Nat, d ∣ n → d = 1 ∨ d = n

def PrimeDividesADegree (degrees : Nat → Prop) (p : Nat) : Prop :=
  Prime p ∧ ∃ d, degrees d ∧ p ∣ d

/-- The Moretó–Tiep theorem stated at the level of a character-degree set. -/
def FourPrimeProperty (degrees : Nat → Prop) : Prop :=
  ∀ ps : List Nat, ps.length = 4 → ps.Nodup →
    (∀ p ∈ ps, PrimeDividesADegree degrees p) →
    ∃ p, p ∈ ps ∧ ∃ q, q ∈ ps ∧ p ≠ q ∧ ∃ d, degrees d ∧ p * q ∣ d

theorem composite_of_product_dvd {p q d : Nat}
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hd : 0 < d) (h : p * q ∣ d) :
    d ≠ 1 ∧ ¬ Prime d := by
  have hpq : p < p * q := by
    simpa using (Nat.mul_lt_mul_of_pos_left (n := 1) (m := q) (k := p)
      (by omega) (by omega))
  have hle : p * q ≤ d := Nat.le_of_dvd hd h
  have hdvd : p ∣ d := Nat.dvd_trans (Nat.dvd_mul_right p q) h
  exact ⟨by omega, fun hdPrime => by
    rcases hdPrime.2 p hdvd with heq | heq <;> omega⟩

/-- If the degrees are exactly 1 and distinct primes, there are at most
three primes in that list. The only character-theoretic input is the
stated four-prime property. -/
theorem at_most_three {degrees : Nat → Prop}
    (fourPrime : FourPrimeProperty degrees) (primes : List Nat)
    (distinct : primes.Nodup) (prime : ∀ p ∈ primes, Prime p)
    (exactDegrees : ∀ d, degrees d ↔ d = 1 ∨ d ∈ primes) :
    primes.length ≤ 3 := by
  by_cases h : 4 ≤ primes.length
  · let ps := primes.take 4
    have sub : List.Sublist ps primes := List.take_sublist 4 primes
    have pr (p : Nat) (hp : p ∈ ps) : Prime p := prime p (sub.subset hp)
    have source : ∀ p ∈ ps, PrimeDividesADegree degrees p := by
      intro p hp
      exact ⟨pr p hp, p, (exactDegrees p).2 (Or.inr (sub.subset hp)), Nat.dvd_refl p⟩
    obtain ⟨p, hp, q, hq, _, d, hd, hdiv⟩ :=
      fourPrime ps (List.length_take_of_le h) (sub.nodup distinct) source
    have allowed := (exactDegrees d).1 hd
    have positive : 0 < d := by
      rcases allowed with heq | hm
      · omega
      · have := (prime d hm).1
        omega
    have forbidden := composite_of_product_dvd (pr p hp).1 (pr q hq).1 positive hdiv
    exact False.elim (allowed.elim forbidden.1 (fun hm => forbidden.2 (prime d hm)))
  · omega

theorem no_initial_prime_segment_from_four {degrees : Nat → Prop}
    (fourPrime : FourPrimeProperty degrees) (k : Nat) (hk : 4 ≤ k) :
    ¬ ∃ primes : List Nat,
      primes.length = k ∧ primes.Nodup ∧ (∀ p ∈ primes, Prime p) ∧
      (∀ d, degrees d ↔ d = 1 ∨ d ∈ primes) := by
  rintro ⟨primes, size, distinct, prime, exactDegrees⟩
  have bound := at_most_three fourPrime primes distinct prime exactDegrees
  omega

#print axioms composite_of_product_dvd
#print axioms at_most_three
#print axioms no_initial_prime_segment_from_four

end CharacterDegrees
