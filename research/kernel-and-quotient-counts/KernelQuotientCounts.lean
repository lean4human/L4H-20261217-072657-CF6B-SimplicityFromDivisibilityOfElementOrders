-- SPDX-License-Identifier: CC-BY-4.0
import Target
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.SetTheory.Cardinal.Finite

namespace KernelQuotientCounts

/-- Selected elements of the normal subgroup and the full fibers over
selected nonidentity quotient elements consume disjoint image places. -/
theorem add_kernel_and_quotient_bound {G S : Type*}
    [Group G] [Group S] [Finite G] [Finite S]
    (f : G ≃ S) (divides : ∀ g, orderOf g ∣ orderOf (f g))
    (N : Subgroup G) [N.Normal] (accepts : ℕ → Prop)
    (upward : ∀ {d e : ℕ}, d ∣ e → accepts d → accepts e) :
    Nat.card {n : N // accepts (orderOf (n : G))} +
      Nat.card N * Nat.card {q : G ⧸ N // q ≠ 1 ∧ accepts (orderOf q)} ≤
        Nat.card {s : S // accepts (orderOf s)} := by
  classical
  let π := QuotientGroup.mk' N
  let Inside := {n : N // accepts (orderOf (n : G))}
  let Outside := {q : G ⧸ N // q ≠ 1 ∧ accepts (orderOf q)}
  let representative (q : Outside) : G := Classical.choose (QuotientGroup.mk'_surjective N q.1)
  have chosen (q : Outside) : π (representative q) = q.1 :=
    Classical.choose_spec (QuotientGroup.mk'_surjective N q.1)
  have kernel (n : N) : π (n : G) = 1 := (QuotientGroup.eq_one_iff (N := N) n).mpr n.property
  let lift (x : Outside × N) : G := representative x.1 * x.2
  have projects (x : Outside × N) : π (lift x) = x.1.1 := by
    rw [show lift x = representative x.1 * x.2 from rfl, map_mul, chosen, kernel, mul_one]
  let encode : Inside ⊕ (Outside × N) → G := Sum.elim (fun n => n.1.1) lift
  have injective : Function.Injective encode := by
    rintro (n | x) (m | y) eq
    · exact congrArg Sum.inl (Subtype.ext (Subtype.ext eq))
    · have different : (y.1 : G ⧸ N) ≠ 1 := y.1.property.1
      exact (different ((projects y).symm.trans ((congrArg π eq).symm.trans (kernel n.1)))).elim
    · have different : (x.1 : G ⧸ N) ≠ 1 := x.1.property.1
      exact (different ((projects x).symm.trans ((congrArg π eq).trans (kernel m.1)))).elim
    · rcases x with ⟨q, n⟩
      rcases y with ⟨q', n'⟩
      have sameCoset : q = q' := Subtype.ext ((projects (q, n)).symm.trans
        ((congrArg π eq).trans (projects (q', n'))))
      subst q'
      change representative q * (n : G) = representative q * (n' : G) at eq
      exact congrArg Sum.inr (Prod.ext rfl (Subtype.ext (mul_left_cancel eq)))
  have selected (x : Inside ⊕ (Outside × N)) : accepts (orderOf (f (encode x))) := by
    apply upward (divides (encode x))
    cases x with
    | inl n => exact n.property
    | inr q =>
      change accepts (orderOf (lift q))
      exact upward (orderOf_map_dvd π (lift q)) ((projects q).symm ▸ q.1.property.2)
  let intoTarget (x : Inside ⊕ (Outside × N)) : {s : S // accepts (orderOf s)} :=
    ⟨f (encode x), selected x⟩
  have card := Nat.card_le_card_of_injective intoTarget
    (fun _ _ eq => injective (f.injective (congrArg Subtype.val eq)))
  simpa [Inside, Outside, Nat.card_sum, Nat.card_prod, mul_comm] using card

end KernelQuotientCounts

#print axioms KernelQuotientCounts.add_kernel_and_quotient_bound
