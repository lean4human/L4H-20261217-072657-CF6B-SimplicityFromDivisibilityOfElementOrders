-- SPDX-License-Identifier: CC-BY-4.0
import Mathlib.GroupTheory.Sylow
import Mathlib.Data.Nat.GCD.Prime
import Mathlib.Tactic

namespace KernelQuotientCounts

open Subgroup

variable {G : Type*} [Group G] [Finite G]

/-- If the group order contains just one factor of the prime, the normal
subgroup index divides the prime-free factor of the Sylow normalizer order. -/
theorem index_dvd_of_prime_normalizer {p k : ℕ} [Fact p.Prime] (P : Sylow p G)
    (N : Subgroup G) [N.Normal] (hpN : p ∣ Nat.card N)
    (noSquare : ¬ p * p ∣ Nat.card G) (pCard : Nat.card P = p)
    (normalizerCard : Nat.card (normalizer (P : Set G)) = p * k) :
    N.index ∣ k := by
  have notIndex : ¬ p ∣ N.index := by
    intro h
    apply noSquare
    rw [← N.card_mul_index]
    exact Nat.mul_dvd_mul hpN h
  have coprime : p.Coprime N.index := (Nat.Prime.coprime_iff_not_dvd Fact.out).mpr notIndex
  have contained : (P : Subgroup G) ≤ N := by
    intro x hx
    let q := QuotientGroup.mk' N
    have hp : orderOf (q x) ∣ p :=
      (orderOf_map_dvd q x).trans (pCard ▸ (P : Subgroup G).orderOf_dvd_natCard hx)
    have hIndex : orderOf (q x) ∣ N.index := by
      rw [N.index_eq_card]
      exact orderOf_dvd_natCard (q x)
    have hOne := Nat.dvd_one.mp (coprime.gcd_eq_one ▸ Nat.dvd_gcd hp hIndex)
    exact (QuotientGroup.eq_one_iff x).mp (orderOf_eq_one_iff.mp hOne)
  have h := N.relIndex_dvd_card (normalizer (P : Set G))
  rw [← relIndex_sup_right (normalizer (P : Set G)) N, P.normalizer_sup_eq_top' contained, relIndex_top_right,
    normalizerCard] at h
  exact coprime.symm.dvd_of_dvd_mul_left h

private theorem a13_prime_power_candidates (p a : ℕ)
    (hp : p.Prime) (positive : 0 < a) (divides : p ^ a ∣ 3113510400)
    (not11 : p ≠ 11) (not13 : p ≠ 13) :
    ¬ (p ^ a ≡ 1 [MOD 11] ∧ p ^ a ≡ 1 [MOD 13]) := by
  have baseDvd : p ∣ 3113510400 := (dvd_pow_self p positive.ne').trans divides
  rw [show 3113510400 = 2 ^ 9 * 3 ^ 5 * 5 ^ 2 * 7 * 11 * 13 by decide] at baseDvd
  simp only [hp.dvd_mul] at baseDvd
  have isPrimeFactor : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 := by
    rcases baseDvd with (((((h | h) | h) | h) | h) | h)
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp (hp.dvd_of_dvd_pow h))
    · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp (hp.dvd_of_dvd_pow h)))
    · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp
        (hp.dvd_of_dvd_pow h))))
    · exact Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h)))
    · exact (not11 ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h)).elim
    · exact (not13 ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h)).elim
  have exponent_lt (b : ℕ) (excluded : ¬ p ^ b ∣ 3113510400) : a < b := by
    by_contra h
    exact excluded ((pow_dvd_pow p (by omega : b ≤ a)).trans divides)
  rcases isPrimeFactor with rfl | rfl | rfl | rfl
  · have bound := exponent_lt 10 (by decide)
    interval_cases a <;> decide +kernel
  · have bound := exponent_lt 6 (by decide)
    interval_cases a <;> decide +kernel
  · have bound := exponent_lt 3 (by decide)
    interval_cases a <;> decide +kernel
  · have bound := exponent_lt 2 (by decide)
    interval_cases a
    decide +kernel

/-- The two isolated-prime congruences would leave no nonidentity kernel
whose order is prime to both 11 and 13 in the degree-13 case. -/
theorem a13_kernel_card_one (n : ℕ) (positive : n ≠ 0)
    (divides : n ∣ 3113510400) (no11 : ¬ 11 ∣ n) (no13 : ¬ 13 ∣ n)
    (congruences : ∀ p : ℕ, p.Prime →
      p ^ n.factorization p ≡ 1 [MOD 11] ∧ p ^ n.factorization p ≡ 1 [MOD 13]) :
    n = 1 := by
  by_contra nonOne
  obtain ⟨p, prime, pDvd⟩ := Nat.exists_prime_and_dvd nonOne
  have exponent := prime.factorization_pos_of_dvd positive pDvd
  have power : p ^ n.factorization p ∣ n :=
    (prime.pow_dvd_iff_le_factorization positive).mpr le_rfl
  exact a13_prime_power_candidates p _ prime exponent (power.trans divides)
    (fun e => no11 (e ▸ pDvd)) (fun e => no13 (e ▸ pDvd)) (congruences p prime)

/-- Under the Sylow normalizer counts and the isolated-prime congruences,
only a subgroup of index two remains as a possible proper nontrivial kernel. -/
theorem a13_kernel_card_one_or_index_le_two (N : Subgroup G) [N.Normal]
    (cardG : Nat.card G = 3113510400)
    (P11 : Sylow 11 G) (P13 : Sylow 13 G)
    (card11 : Nat.card P11 = 11) (card13 : Nat.card P13 = 13)
    (norm11 : Nat.card (normalizer (P11 : Set G)) = 110)
    (norm13 : Nat.card (normalizer (P13 : Set G)) = 78)
    (congruence11 : ¬ 11 ∣ Nat.card N → ∀ p : ℕ, p.Prime →
      p ^ (Nat.card N).factorization p ≡ 1 [MOD 11])
    (congruence13 : ¬ 13 ∣ Nat.card N → ∀ p : ℕ, p.Prime →
      p ^ (Nat.card N).factorization p ≡ 1 [MOD 13]) :
    Nat.card N = 1 ∨ N.index ∣ 2 := by
  let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  let _ : Fact (Nat.Prime 13) := ⟨by decide⟩
  have index10 (h : 11 ∣ Nat.card N) : N.index ∣ 10 :=
    index_dvd_of_prime_normalizer P11 N h (cardG ▸ (by decide : ¬ 11 * 11 ∣ 3113510400))
      card11 norm11
  have index6 (h : 13 ∣ Nat.card N) : N.index ∣ 6 :=
    index_dvd_of_prime_normalizer P13 N h (cardG ▸ (by decide : ¬ 13 * 13 ∣ 3113510400))
      card13 norm13
  have prime11 : 11 ∣ Nat.card N * N.index := by rw [N.card_mul_index, cardG]; decide
  have prime13 : 13 ∣ Nat.card N * N.index := by rw [N.card_mul_index, cardG]; decide
  rcases (show Nat.Prime 13 by decide).dvd_mul.mp prime13 with h13 | index13
  · have h6 := index6 h13
    have h11 := ((show Nat.Prime 11 by decide).dvd_mul.mp prime11).resolve_right
      (fun h => (by decide : ¬ 11 ∣ 6) (h.trans h6))
    exact Or.inr (Nat.dvd_gcd h6 (index10 h11))
  · have no11 : ¬ 11 ∣ Nat.card N := fun h => (by decide : ¬ 13 ∣ 10)
      (index13.trans (index10 h))
    by_cases h13 : 13 ∣ Nat.card N
    · exact ((by decide : ¬ 13 ∣ 6) (index13.trans (index6 h13))).elim
    · have divides : Nat.card N ∣ 3113510400 := by
        rw [← cardG]
        exact N.card_subgroup_dvd_card
      exact Or.inl (a13_kernel_card_one (Nat.card N) Nat.card_pos.ne' divides no11 h13
        fun p hp => ⟨congruence11 no11 p hp, congruence13 h13 p hp⟩)

end KernelQuotientCounts

#print axioms KernelQuotientCounts.index_dvd_of_prime_normalizer
#print axioms KernelQuotientCounts.a13_kernel_card_one
#print axioms KernelQuotientCounts.a13_kernel_card_one_or_index_le_two
