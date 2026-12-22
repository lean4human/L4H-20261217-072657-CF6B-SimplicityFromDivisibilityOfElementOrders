-- SPDX-License-Identifier: CC-BY-4.0
import A13CycleCounts
import NormalizerIndex
import IsolatedPrimeCongruence

namespace KernelQuotientCounts

-- The Sylow count proof below is by ElonSG (Codex, GPT-6), shared under CC BY 4.0.
-- https://github.com/lean4human/L4H-20261217-072657-CF6B-SimplicityFromDivisibilityOfElementOrders/issues/3#issuecomment-7950928940

section
variable {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]

theorem order_p_card_of_sylow (hP : ∀ P : Sylow p G, Nat.card P = p) :
    Nat.card {g : G // orderOf g = p} = Nat.card (Sylow p G) * (p - 1) := by
  classical
  let : Fintype G := Fintype.ofFinite G
  let : Fintype (Sylow p G) := Fintype.ofFinite _
  let (P : Sylow p G) : Fintype P := Fintype.ofFinite _
  let η : (Σ P : Sylow p G, {x : P // x ≠ 1}) → {g : G // orderOf g = p} :=
    fun ⟨P, x⟩ => ⟨x.val.val, by
      have hd := orderOf_dvd_natCard x.val
      change orderOf x.val ∣ Nat.card (P : Subgroup G) at hd
      rw [hP P] at hd
      have ho := ((Nat.dvd_prime Fact.out).mp hd).resolve_left
        (fun e => x.property (orderOf_eq_one_iff.mp e))
      exact (Subgroup.orderOf_coe x.val).trans ho⟩
  have containing (x : G) (hx : orderOf x = p) (P : Sylow p G)
      (mem : x ∈ (P : Subgroup G)) : Subgroup.zpowers x = (P : Subgroup G) := by
    apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr mem)
    rw [Nat.card_zpowers, hx, hP P]
  have inj : Function.Injective η := by
    rintro ⟨P, x⟩ ⟨Q, y⟩ h
    have eq : (x.val : G) = (y.val : G) := congrArg Subtype.val h
    have s : P = Q := by
      apply Sylow.ext
      exact (containing _ (η ⟨P,x⟩).property P x.val.property).symm.trans
        (containing _ (η ⟨P,x⟩).property Q (eq.symm ▸ y.val.property))
    subst Q
    have xy : x = y := Subtype.ext (Subtype.ext eq)
    subst y
    rfl
  have surj : Function.Surjective η := by
    intro x
    have hcard : Nat.card (Subgroup.zpowers x.val) = p ^ 1 := by
      rw [Nat.card_zpowers, x.property, pow_one]
    obtain ⟨P, hle⟩ := (IsPGroup.of_card hcard).exists_le_sylow
    let y : P := ⟨x.val, hle (Subgroup.mem_zpowers x.val)⟩
    have hn : y ≠ 1 := by
      intro h
      have hx : x.val = 1 := congrArg Subtype.val h
      have pp : p = 1 := x.property.symm.trans (orderOf_eq_one_iff.mpr hx)
      exact (Fact.out : Nat.Prime p).ne_one pp
    exact ⟨⟨P, ⟨y, hn⟩⟩, Subtype.ext rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective η ⟨inj, surj⟩),
    Nat.card_eq_fintype_card, Fintype.card_sigma]
  classical
  have hcount (P : Sylow p G) : Fintype.card {x : P // x ≠ 1} = p - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, ← Nat.card_eq_fintype_card]
    change Nat.card (P : Subgroup G) - 1 = p - 1
    rw [hP P]
  simp_rw [hcount]
  simp [Nat.card_eq_fintype_card]

end

/-- A normal subgroup is trivial or has index dividing two once the
isolated-prime congruence is available for the two large primes. -/
theorem a13_kernel_bound {G : Type*} [Group G] [Finite G]
    (f : G ≃ A13) (divides : ∀ g, orderOf g ∣ orderOf (f g))
    (N : Subgroup G) [N.Normal]
    (congruence : ∀ q ∈ ({11, 13} : Finset ℕ), ¬ q ∣ Nat.card N → ∀ p : ℕ, p.Prime →
      p ^ (Nat.card N).factorization p ≡ 1 [MOD q]) :
    Nat.card N = 1 ∨ N.index ∣ 2 := by
  let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  let _ : Fact (Nat.Prime 13) := ⟨by decide⟩
  let P11 : Sylow 11 G := Classical.choice inferInstance
  let P13 : Sylow 13 G := Classical.choice inferInstance
  have cardG := (Nat.card_congr f).trans cardA13
  have card11 (P : Sylow 11 G) : Nat.card P = 11 := by
    rw [P.card_eq_multiplicity, cardG]
    decide +kernel
  have card13 (P : Sylow 13 G) : Nat.card P = 13 := by
    rw [P.card_eq_multiplicity, cardG]
    decide +kernel
  obtain ⟨count11, count13⟩ := a13_source_prime_counts f divides
  have sylow11 := order_p_card_of_sylow card11
  have sylow13 := order_p_card_of_sylow card13
  rw [count11] at sylow11
  rw [count13] at sylow13
  have normalizer11 : Nat.card (Subgroup.normalizer (P11 : Set G)) = 110 := by
    have mul := (Subgroup.normalizer (P11 : Set G)).card_mul_index
    rw [← P11.card_eq_index_normalizer, cardG] at mul
    have count : Nat.card (Sylow 11 G) = 28304640 := by omega
    rw [count] at mul
    omega
  have normalizer13 : Nat.card (Subgroup.normalizer (P13 : Set G)) = 78 := by
    have mul := (Subgroup.normalizer (P13 : Set G)).card_mul_index
    rw [← P13.card_eq_index_normalizer, cardG] at mul
    have count : Nat.card (Sylow 13 G) = 39916800 := by omega
    rw [count] at mul
    omega
  exact a13_kernel_card_one_or_index_le_two N cardG P11 P13
    (card11 P11) (card13 P13) normalizer11 normalizer13
    (congruence 11 (by decide)) (congruence 13 (by decide))


/-- For a divisibility bijection to the alternating group of degree thirteen,
every proper nontrivial normal subgroup has index exactly two. -/
theorem a13_proper_normal_index_two {G : Type} [Group G] [Finite G]
    (f : G ≃ A13) (divides : ∀ g, orderOf g ∣ orderOf (f g))
    (N : Subgroup G) [N.Normal] (proper : N ≠ ⊤) (nontrivial : N ≠ ⊥) :
    N.index = 2 := by
  have cardG := (Nat.card_congr f).trans cardA13
  have bound := a13_kernel_bound f divides N (by
    intro q membership notDvd p prime
    have large : q = 11 ∨ q = 13 := by simpa using membership
    let _ : Fact (Nat.Prime p) := ⟨prime⟩
    let _ : Fact (Nat.Prime q) := ⟨by rcases large with rfl | rfl <;> decide⟩
    have hqG : q ∣ Nat.card G := by
      rw [cardG]
      rcases large with rfl | rfl <;> decide
    obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' q hqG
    exact sylow_size_modEq_of_missing_mix f divides N notDvd
      (a13_order_of_prime_dvd q large) z hz)
  rcases bound with one | idx
  · exact (nontrivial ((Subgroup.eq_bot_iff_card N).mpr one)).elim
  · exact ((Nat.dvd_prime (by decide : Nat.Prime 2)).mp idx).resolve_left
      (fun h => proper (Subgroup.index_eq_one.mp h))

end KernelQuotientCounts

#print axioms KernelQuotientCounts.a13_kernel_bound

#print axioms KernelQuotientCounts.a13_proper_normal_index_two
