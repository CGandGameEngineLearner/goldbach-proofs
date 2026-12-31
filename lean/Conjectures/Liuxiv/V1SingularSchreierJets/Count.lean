import Mathlib

namespace SJet
noncomputable section

lemma count {J B : Type} [AddCommGroup J] [Finite J] [Finite B]
    (f : J →+ J) (r : B → J) (inj : ∀ p q, r p - r q ∈ f.range → p = q)
    (bd : Nat.card f.ker ≤ Nat.card B) :
    (∀ u : J, ∃! p : B, u - r p ∈ f.range) ∧
    ∀ u : J, Nat.card {x : J // u - x ∈ f.range} * Nat.card B = Nat.card J := by
  let g : B × f.range → J := fun p => r p.1 + p.2.val
  have gi : Function.Injective g := by
    rintro ⟨p,x⟩ ⟨q,y⟩ he
    change r p + x.val = r q + y.val at he
    have hh : r p - r q = y.val - x.val := by
      rw [sub_eq_sub_iff_add_eq_add, add_comm y.val]; exact he
    have ep := inj p q (hh.symm ▸ f.range.sub_mem y.property x.property)
    subst q
    exact Prod.ext rfl (Subtype.ext (add_left_cancel he))
  have hcard : Nat.card (B × f.range) = Nat.card J := by
    apply le_antisymm (Nat.card_le_card_of_injective g gi)
    rw [Nat.card_prod, ← AddSubgroup.card_ker_mul_card_range f]
    exact Nat.mul_le_mul_right _ bd
  have gj := ((Nat.bijective_iff_injective_and_card g).mpr ⟨gi,hcard⟩).2
  constructor
  · intro u
    obtain ⟨⟨p,t⟩,et⟩ := gj u
    change r p + t.val = u at et
    subst u
    refine ⟨p,by simpa using t.property,fun q hq => inj q p ?_⟩
    have em : r q - r p = t.val - (r p + t.val - r q) := by abel
    rw [em]
    exact f.range.sub_mem t.property hq
  · intro u
    let e : {x : J // u - x ∈ f.range} ≃ f.range :=
      { toFun := fun x => ⟨u - x.val,x.property⟩
        invFun := fun t => ⟨u - t.val,by simpa using t.property⟩
        left_inv := fun x => Subtype.ext (sub_sub_cancel _ _)
        right_inv := fun t => Subtype.ext (sub_sub_cancel _ _) }
    rw [Nat.card_congr e, mul_comm, ← Nat.card_prod]
    exact hcard

end
end SJet
