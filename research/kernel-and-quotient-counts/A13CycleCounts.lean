-- SPDX-License-Identifier: CC-BY-4.0
import Mathlib.GroupTheory.SpecificGroups.Alternating.Centralizer
import Mathlib.Data.Nat.GCD.Prime
import Mathlib.Tactic

namespace KernelQuotientCounts

open Equiv.Perm

abbrev A13 := alternatingGroup (Fin 13)

private theorem prime_dvd_of_mem_cycle_length {p : ℕ} (prime : p.Prime)
    {m : Multiset ℕ} (h : p ∣ m.lcm) : ∃ a ∈ m, p ∣ a := by
  induction m using Multiset.induction_on with
  | empty => exact (prime.not_dvd_one (by simpa using h)).elim
  | cons a s ih =>
    rw [Multiset.lcm_cons] at h
    rcases prime.dvd_lcm.mp h with ha | hs
    · exact ⟨a, by simp, ha⟩
    · obtain ⟨b, hb, hp⟩ := ih hs
      exact ⟨b, by simp [hb], hp⟩

private theorem small_cycle_list (m : Multiset ℕ)
    (bound : m.sum ≤ 2) (lens : ∀ a ∈ m, 2 ≤ a) : m = 0 ∨ m = {2} := by
  by_cases empty : m = 0
  · exact Or.inl empty
  · obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero empty
    obtain ⟨rest, rfl⟩ := Multiset.exists_cons_of_mem ha
    have ha2 := lens a (by simp)
    rw [Multiset.sum_cons] at bound
    have aEq : a = 2 := by omega
    have restEmpty : rest = 0 := by
      by_contra nonempty
      obtain ⟨b, hb⟩ := Multiset.exists_mem_of_ne_zero nonempty
      have hb2 := lens b (by simp [hb])
      obtain ⟨tail, rfl⟩ := Multiset.exists_cons_of_mem hb
      rw [Multiset.sum_cons] at bound
      omega
    exact Or.inr (by rw [aEq, restEmpty]; rfl)

private theorem a13_cycle_of_prime_dvd (p : ℕ) (large : p = 11 ∨ p = 13)
    (g : A13) (h : p ∣ orderOf g) : g.val.cycleType = {p} := by
  have prime : p.Prime := by rcases large with rfl | rfl <;> decide
  have cycleDvd : p ∣ g.val.cycleType.lcm := by rwa [lcm_cycleType, Subgroup.orderOf_coe]
  obtain ⟨a, ha, ad⟩ := prime_dvd_of_mem_cycle_length prime cycleDvd
  obtain ⟨rest, hr⟩ := Multiset.exists_cons_of_mem ha
  have sumBound : a + rest.sum ≤ 13 := by
    have hsum := g.val.sum_cycleType_le
    rw [hr, Multiset.sum_cons] at hsum
    simpa using hsum
  have atLeastTwo := two_le_of_mem_cycleType ha
  obtain ⟨k, eq⟩ := ad
  have ap : a = p := by
    rcases large with rfl | rfl <;> omega
  subst a
  have restSmall : rest.sum ≤ 2 := by rcases large with rfl | rfl <;> omega
  have restLens : ∀ b ∈ rest, 2 ≤ b := fun b hb =>
    two_le_of_mem_cycleType (by rw [hr]; simp [hb])
  rcases small_cycle_list rest restSmall restLens with h0 | h2
  · rw [hr, ap, h0]
    rfl
  · exfalso
    have parity := (mem_alternatingGroup.mp g.property)
    rw [sign_of_cycleType, hr, ap, h2] at parity
    rw [neg_one_pow_eq_one_iff_even (by simp)] at parity
    rcases large with rfl | rfl <;> norm_num at parity

theorem a13_order_of_prime_dvd (p : ℕ) (large : p = 11 ∨ p = 13)
    (g : A13) (h : p ∣ orderOf g) : orderOf g = p := by
  rw [← Subgroup.orderOf_coe, ← lcm_cycleType, a13_cycle_of_prime_dvd p large g h]
  simp

theorem cardA13 : Nat.card A13 = 3113510400 := by
  rw [nat_card_alternatingGroup, Nat.card_fin]
  decide +kernel

theorem a13_count_order_11 : Nat.card {g : A13 // orderOf g = 11} = 283046400 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have pointwise (g : A13) : orderOf g = 11 ↔ g.val.cycleType = {11} := by
    refine ⟨fun h => a13_cycle_of_prime_dvd 11 (Or.inl rfl) g (by rw [h]), ?_⟩
    intro h
    rw [← Subgroup.orderOf_coe, ← lcm_cycleType, h]
    simp
  simp only [pointwise, AlternatingGroup.card_of_cycleType]
  decide +kernel

theorem a13_count_order_13 : Nat.card {g : A13 // orderOf g = 13} = 479001600 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have pointwise (g : A13) : orderOf g = 13 ↔ g.val.cycleType = {13} := by
    refine ⟨fun h => a13_cycle_of_prime_dvd 13 (Or.inr rfl) g (by rw [h]), ?_⟩
    intro h
    rw [← Subgroup.orderOf_coe, ← lcm_cycleType, h]
    simp
  simp only [pointwise, AlternatingGroup.card_of_cycleType]
  decide +kernel


/-- A divisibility bijection to the alternating group of degree 13 preserves
membership in each of the two isolated prime-order classes of elements. -/
theorem a13_match_prime_order {G : Type*} [Group G] (f : G ≃ A13)
    (divides : ∀ g, orderOf g ∣ orderOf (f g)) (p : ℕ) (large : p = 11 ∨ p = 13)
    (g : G) : orderOf g = p ↔ orderOf (f g) = p := by
  have prime : p.Prime := by rcases large with rfl | rfl <;> decide
  have identity : f 1 = 1 := by
    have orderOne : orderOf (f.symm 1) = 1 := by
      apply Nat.dvd_one.mp
      simpa using divides (f.symm 1)
    rw [← orderOf_eq_one_iff.mp orderOne, f.apply_symm_apply]
  constructor
  · intro eq
    apply a13_order_of_prime_dvd p large (f g)
    simpa only [eq] using divides g
  · intro eq
    have d : orderOf g ∣ p := by simpa only [eq] using divides g
    rcases (Nat.dvd_prime prime).mp d with ordOne | ordPrime
    · have gOne := orderOf_eq_one_iff.mp ordOne
      rw [gOne, identity, orderOf_one] at eq
      exact (prime.ne_one eq.symm).elim
    · exact ordPrime

theorem a13_source_prime_counts {G : Type*} [Group G] (f : G ≃ A13)
    (divides : ∀ g, orderOf g ∣ orderOf (f g)) :
    Nat.card {g : G // orderOf g = 11} = 283046400 ∧
    Nat.card {g : G // orderOf g = 13} = 479001600 :=
  ⟨(Nat.card_congr (f.subtypeEquiv (a13_match_prime_order f divides 11 (Or.inl rfl)))).trans
      a13_count_order_11,
    (Nat.card_congr (f.subtypeEquiv (a13_match_prime_order f divides 13 (Or.inr rfl)))).trans
      a13_count_order_13⟩

end KernelQuotientCounts

#print axioms KernelQuotientCounts.a13_order_of_prime_dvd
#print axioms KernelQuotientCounts.cardA13
#print axioms KernelQuotientCounts.a13_count_order_11
#print axioms KernelQuotientCounts.a13_count_order_13

#print axioms KernelQuotientCounts.a13_source_prime_counts
