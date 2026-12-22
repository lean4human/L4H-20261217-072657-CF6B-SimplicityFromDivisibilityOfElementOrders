-- SPDX-License-Identifier: CC-BY-4.0
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.Tactic

namespace KernelQuotientCounts

open scoped Pointwise

-- The proofs in this file are from chronoai-shining's degree-seven analysis, shared under CC BY 4.0.
-- https://github.com/lean4human/L4H-20261217-072657-CF6B-SimplicityFromDivisibilityOfElementOrders/issues/3#issuecomment-7838466287

section
variable {G S : Type} [Group G] [Group S] [Finite G] [Finite S]

omit [Finite G] in
theorem no_commuting_pair (f : G ≃ S) (hf : ∀ x : G, orderOf x ∣ orderOf (f x))
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hmissing : ∀ x : S, orderOf x ≠ p * q)
    {x z : G} (hx : orderOf x = p) (hz : orderOf z = q) :
    ¬ Commute x z := by
  intro hc
  have hco : (orderOf x).Coprime (orderOf z) := by
    rw [hx, hz]
    exact (Nat.coprime_primes hp hq).mpr hpq
  have horder : orderOf (x * z) = p * q := by
    rw [hc.orderOf_mul_eq_mul_orderOf_of_coprime hco, hx, hz]
  have hd : p * q ∣ orderOf (f (x * z)) := horder ▸ hf (x * z)
  have hh := orderOf_pow_orderOf_div (orderOf_pos (f (x * z))).ne' hd
  exact hmissing _ hh

end

def IsolatedOrder (S : Type) [Group S] (p : ℕ) : Prop :=
  ∀ s : S, p ∣ orderOf s → orderOf s = p

/-- An isolated prime outside a normal subgroup imposes a congruence on each
of its Sylow subgroup orders separately. -/
theorem sylow_size_modEq_of_missing_mix {G S : Type} [Group G] [Group S] [Finite G] [Finite S]
    (f : G ≃ S) (hf : ∀ x : G, orderOf x ∣ orderOf (f x))
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (N : Subgroup G) [N.Normal]
    (notDvd : ¬ q ∣ Nat.card N) (pIso : IsolatedOrder S q) (z : G) (hz : orderOf z = q) :
    p ^ (Nat.card N).factorization p ≡ 1 [MOD q] := by
  let C := Subgroup.zpowers z
  let φ : C →* MulAut N := (MulAut.conjNormal (H := N)).comp C.subtype
  let : MulAction C (Sylow p N) := MulAction.compHom _ φ
  have cGroup : IsPGroup q C := IsPGroup.iff_card.mpr ⟨1, by
    change Nat.card (Subgroup.zpowers z) = q ^ 1
    rw [Nat.card_zpowers, hz, pow_one]⟩
  let R₀ : Sylow p N := Classical.choice inferInstance
  have notDvdSylow : ¬ q ∣ Nat.card (Sylow p N) := fun h =>
    notDvd (h.trans (R₀.card_dvd_index.trans (R₀ : Subgroup N).index_dvd_card))
  obtain ⟨R, fixed⟩ := cGroup.nonempty_fixed_point_of_prime_not_dvd_card
    (Sylow p N) notDvdSylow
  let P : Subgroup N := R
  have invariant (c : C) (x : P) : φ c x.val ∈ P := by
    have mem : φ c • x.val ∈ φ c • (R : Subgroup N) :=
      Subgroup.smul_mem_pointwise_smul x.val (φ c) _ x.property
    have eq : φ c • (R : Subgroup N) = P :=
      congrArg Sylow.toSubgroup (MulAction.mem_fixedPoints.mp fixed c)
    exact (congrArg (fun H : Subgroup N => φ c • x.val ∈ H) eq).mp mem
  let : MulAction C P := {
    smul := fun c x => ⟨φ c x.val, invariant c x⟩
    one_smul := fun x => Subtype.ext (by change φ 1 x.val = x.val; simp)
    mul_smul := fun a b x => Subtype.ext (by
      change φ (a * b) x.val = φ a (φ b x.val)
      simp) }
  have fixedOnlyOne (x : P) (hx : x ∈ MulAction.fixedPoints C P) : x = 1 := by
    by_contra hne
    obtain ⟨r, prime, divided⟩ := Nat.exists_prime_and_dvd (mt orderOf_eq_one_iff.mp hne)
    have rdiv : r ∣ Nat.card N := divided.trans
      ((orderOf_dvd_natCard x).trans P.card_subgroup_dvd_card)
    have diff : r ≠ q := fun eq => notDvd (eq ▸ rdiv)
    let e := orderOf x / r
    have powerOrder : orderOf (x ^ e) = r := orderOf_pow_orderOf_div (orderOf_pos x).ne' divided
    let inclusion : P →* G := N.subtype.comp P.subtype
    have injective : Function.Injective inclusion := N.subtype_injective.comp P.subtype_injective
    have powerInG : orderOf (((x : N) : G) ^ e) = r := by
      change orderOf (inclusion x ^ e) = r
      rw [← map_pow, orderOf_injective inclusion injective, powerOrder]
    let zC : C := ⟨z, Subgroup.mem_zpowers z⟩
    have fixedInG := congrArg (fun y : P => ((y : N) : G)) (MulAction.mem_fixedPoints.mp hx zC)
    change z * ((x : N) : G) * z⁻¹ = ((x : N) : G) at fixedInG
    have commutes : Commute z ((x : N) : G) := by
      change z * ((x : N) : G) = ((x : N) : G) * z
      calc
        _ = (z * ((x : N) : G) * z⁻¹) * z := by simp [mul_assoc]
        _ = _ := congrArg (· * z) fixedInG
    have missing (s : S) : orderOf s ≠ r * q := by
      intro h
      have same := pIso s (h.symm ▸ dvd_mul_left q r)
      have strict : 1 * q < r * q := Nat.mul_lt_mul_of_pos_right prime.one_lt (Fact.out : q.Prime).pos
      rw [one_mul, ← h, same] at strict
      exact Nat.lt_irrefl _ strict
    exact no_commuting_pair f hf prime Fact.out diff missing powerInG hz
      (commutes.pow_right e).symm
  have oneFixed : (1 : P) ∈ MulAction.fixedPoints C P := by
    intro c
    apply Subtype.ext
    change φ c (1 : N) = 1
    simp
  have oneCard : Nat.card (MulAction.fixedPoints C P) = 1 := by
    let : Unique (MulAction.fixedPoints C P) := ⟨⟨1, oneFixed⟩, fun y =>
      Subtype.ext (fixedOnlyOne y.val y.property)⟩
    simp
  have congruence := cGroup.card_modEq_card_fixedPoints P
  rw [oneCard, show Nat.card P = p ^ (Nat.card N).factorization p from R.card_eq_multiplicity] at congruence
  exact congruence

end KernelQuotientCounts
