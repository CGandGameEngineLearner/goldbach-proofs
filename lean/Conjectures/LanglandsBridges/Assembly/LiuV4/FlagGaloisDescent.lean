import Conjectures.LanglandsBridges.Assembly.LiuV4.CuspSupportDescent
import Conjectures.LanglandsBridges.Assembly.SeparableFixed
namespace LiuGlobalTransfer.Parabolic
open MvPolynomial
set_option maxHeartbeats 6000000
variable {Z F B : Type} [Field F] [Field B] [Algebra F B] [Normal F B]
theorem flagDescent (T : Set (Z → B))
    (stable : ∀ g : B ≃ₐ[F] B, ∀ x ∈ T, g ∘ x ∈ T)
    (f : MvPolynomial Z B) (hf : ∀ x ∈ T, eval x f = 0)
    (sf : ∀ i, IsSeparable F (f.coeff i)) :
    f ∈ Ideal.span {q : MvPolynomial Z B | (∀ x ∈ T, eval x q = 0) ∧
      ∃ a : MvPolynomial Z F, MvPolynomial.map (algebraMap F B) a = q} := by
  classical
  let J := Ideal.span {q : MvPolynomial Z B | (∀ x ∈ T, eval x q = 0) ∧
      ∃ a : MvPolynomial Z F, MvPolynomial.map (algebraMap F B) a = q}
  change f ∈ J
  induction f using (measure (fun a : MvPolynomial Z B => a.support.card)).wf.induction with
  | h f ih =>
    by_cases smaller : ∃ g : MvPolynomial Z B, (∀ x ∈ T, eval x g = 0) ∧
        g.support ⊂ f.support ∧ g ≠ 0 ∧ ∀ j, IsSeparable F (g.coeff j)
    · obtain ⟨g,hg,sub,ne,sg⟩ := smaller
      have gm := ih g (Finset.card_lt_card sub) hg sg
      obtain ⟨i,hi⟩ : g.support.Nonempty := by simpa using ne
      let a := f.coeff i / g.coeff i
      have h := ih (f - C a * g) (Finset.card_lt_card (cancelSupport f g i hi sub.1))
        (fun x hx => by rw [map_sub,map_mul,hg x hx,hf x hx,mul_zero,sub_zero])
        (fun j => by
          rw [coeff_sub,coeff_C_mul]
          unfold a
          rw [div_eq_mul_inv]
          exact Field.isSeparable_sub (sf j) (Field.isSeparable_mul (Field.isSeparable_mul (sf i) (Field.isSeparable_inv (sg i))) (sg j)))
      simpa only [sub_add_cancel] using J.add_mem h (J.mul_mem_left (C a) gm)
    by_cases z : f = 0
    · exact z.symm ▸ J.zero_mem
    obtain ⟨i,hi⟩ : f.support.Nonempty := by simpa using z
    let a := f.coeff i
    have na : a ≠ 0 := mem_support_iff.mp hi
    let g := C a⁻¹ * f
    have hg (x) (hx : x ∈ T) : eval x g = 0 := by rw [show g = _ from rfl,map_mul,hf x hx,mul_zero]
    have gi : g.coeff i = 1 := by
      unfold g
      rw [coeff_C_mul]
      exact inv_mul_cancel₀ na
    have sub : g.support ⊆ f.support := by
      intro j hj
      rw [mem_support_iff] at hj ⊢
      exact fun h => hj (by unfold g; rw [coeff_C_mul,h,mul_zero])
    have sg (j) : IsSeparable F (g.coeff j) := by
      unfold g
      rw [coeff_C_mul]
      exact Field.isSeparable_mul (Field.isSeparable_inv (sf i)) (sf j)
    have eq (u : B ≃ₐ[F] B) : MvPolynomial.map u.toRingEquiv.toRingHom g - g = 0 := by
      by_contra e
      apply smaller
      refine ⟨_,?_,⟨?_,?_⟩,e,?_⟩
      · intro x hx
        have y : (u.toRingEquiv.toRingHom : B → B) ∘ (u.symm ∘ x) = x :=
          funext fun _ => u.apply_symm_apply _
        rw [map_sub,hg x hx,sub_zero]
        have z := MvPolynomial.map_eval u.toRingEquiv.toRingHom (u.symm ∘ x) g
        rw [hg _ (stable u.symm x hx),map_zero,y] at z
        exact z.symm
      · exact (support_sub _ _ _).trans (Finset.union_subset ((support_map_subset _ g).trans sub) sub)
      · intro le
        exact mem_support_iff.mp (le hi) (by rw [coeff_sub,coeff_map,gi,map_one,sub_self])
      · intro j
        rw [coeff_sub,coeff_map]
        apply Field.isSeparable_sub _ (sg j)
        change (minpoly F (u (g.coeff j))).Separable
        rw [minpoly.algEquiv_eq]
        exact sg j
    have fixed (j) (u : B ≃ₐ[F] B) : u (g.coeff j) = g.coeff j := by
      exact (coeff_map u.toRingEquiv.toRingHom g j).symm.trans
        (congrArg (fun p : MvPolynomial Z B => p.coeff j) (sub_eq_zero.mp (eq u)))
    choose b hb using fun j => LiuSpherical.separableFixed (sg j) (fixed j)
    have gj : g ∈ J := by
      apply Ideal.subset_span
      refine ⟨hg,∑ j ∈ g.support, monomial j (b j),?_⟩
      rw [map_sum]
      simpa only [map_monomial,hb] using (MvPolynomial.as_sum g).symm
    have t := J.mul_mem_left (C a) gj
    simpa only [g,← mul_assoc,← map_mul,mul_inv_cancel₀ na,map_one,one_mul] using t
#print axioms flagDescent
end LiuGlobalTransfer.Parabolic
