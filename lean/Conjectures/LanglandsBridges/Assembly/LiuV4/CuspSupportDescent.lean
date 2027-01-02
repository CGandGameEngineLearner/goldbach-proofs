import Mathlib
namespace LiuGlobalTransfer.Parabolic
open MvPolynomial
set_option maxHeartbeats 4000000
variable {Z B : Type} [Field B]
theorem cancelSupport (f g : MvPolynomial Z B) (i : Z →₀ ℕ)
    (hi : i ∈ g.support) (sub : g.support ⊆ f.support) :
    (f - C (f.coeff i / g.coeff i) * g).support ⊂ f.support := by
  classical
  constructor
  · intro j hj
    by_contra h
    have z : f.coeff j = 0 := not_ne_iff.mp (fun e => h (mem_support_iff.mpr e))
    have v : g.coeff j = 0 := not_ne_iff.mp (fun e => h (sub (mem_support_iff.mpr e)))
    exact (mem_support_iff.mp hj) (by rw [coeff_sub,coeff_C_mul,z,v,mul_zero,sub_zero])
  · intro h
    exact (mem_support_iff.mp (h (sub hi))) (by
      rw [coeff_sub,coeff_C_mul,div_mul_cancel₀ _ (mem_support_iff.mp hi),sub_self])

theorem supportDescent (T : Set (Z → B)) (u : B →+* B)
    (stable : ∀ g : MvPolynomial Z B, (∀ x ∈ T, eval x g = 0) →
      ∀ x ∈ T, eval x (MvPolynomial.map u g) = 0)
    (P : B → Prop) (fixed : ∀ a, u a = a → P a)
    (f : MvPolynomial Z B) (hf : ∀ x ∈ T, eval x f = 0) :
    f ∈ Ideal.span {q : MvPolynomial Z B | (∀ x ∈ T, eval x q = 0) ∧ ∀ i, P (q.coeff i)} := by
  classical
  let J := Ideal.span {q : MvPolynomial Z B | (∀ x ∈ T, eval x q = 0) ∧ ∀ i, P (q.coeff i)}
  change f ∈ J
  induction f using (measure (fun a : MvPolynomial Z B => a.support.card)).wf.induction with
  | h f ih =>
    by_cases smaller : ∃ g : MvPolynomial Z B, (∀ x ∈ T, eval x g = 0) ∧
        g.support ⊂ f.support ∧ g ≠ 0
    · obtain ⟨g,hg,sub,ne⟩ := smaller
      have gm := ih g (Finset.card_lt_card sub) hg
      obtain ⟨i,hi⟩ : g.support.Nonempty := by simpa using ne
      let a := f.coeff i / g.coeff i
      have h := ih (f - C a * g) (Finset.card_lt_card (cancelSupport f g i hi sub.1))
        (fun x hx => by rw [map_sub,map_mul,hg x hx,hf x hx,mul_zero,sub_zero])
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
    have eq : MvPolynomial.map u g - g = 0 := by
      by_contra e
      apply smaller
      refine ⟨_,fun x hx => by rw [map_sub,stable g hg x hx,hg x hx,sub_self],⟨?_,?_⟩,e⟩
      · exact (support_sub _ _ _).trans (Finset.union_subset ((support_map_subset u g).trans sub) sub)
      · intro le
        exact mem_support_iff.mp (le hi) (by rw [coeff_sub,coeff_map,gi,map_one,sub_self])
    have gj : g ∈ J := by
      apply Ideal.subset_span
      refine ⟨hg,fun j => fixed _ ?_⟩
      rw [← coeff_map,sub_eq_zero.mp eq]
    have t := J.mul_mem_left (C a) gj
    simpa only [g,← mul_assoc,← map_mul,mul_inv_cancel₀ na,map_one,one_mul] using t
#print axioms supportDescent
end LiuGlobalTransfer.Parabolic
