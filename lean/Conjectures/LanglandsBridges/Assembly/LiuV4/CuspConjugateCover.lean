import Conjectures.LanglandsBridges.Assembly.LiuV4.CuspMeasuredStandard
import Conjectures.LanglandsBridges.Assembly.LiuV4.CuspAdeles
namespace LiuGlobalTransfer.Parabolic
open MeasureTheory
variable {A : Type} [Group A] [TopologicalSpace A]

def MeasuredRadical (rat R : A → Prop) (f : A → ℂ) : Prop :=
  ∃ (U : Subgroup A) (D : Subgroup U),
    (∀ a, a ∈ U ↔ R a) ∧ (∀ d : U, d ∈ D ↔ rat d.val) ∧
    DiscreteTopology D ∧ Group.IsNilpotent U ∧
    let : MeasurableSpace (U ⧸ D) := borel _
    ∃ ν : Measure (U ⧸ D), IsProbabilityMeasure ν ∧
      (∀ (u : U) (r : U ⧸ D → U ⧸ D), (∀ z, r (leftPoint U D z) = leftPoint U D (z*u)) →
        ν.map r = ν) ∧
      ∀ g ∈ Form.cyclic f, ∀ x : A,
        ∃ φ : U ⧸ D → ℂ, IsLocallyConstant φ ∧
          (∀ z, φ (leftPoint U D z) = g (z.val*x)) ∧ (∫ y, φ y ∂ν)=0

theorem conjugateCover [IsTopologicalGroup A] (R U C : Subgroup A) (a : A) (ha : a ∈ R)
    (B : A → Prop) (eq : ∀ x, x ∈ U ↔ B (a*x*a⁻¹))
    (hc : IsCompact (C : Set A)) (sub : ∀ c ∈ C, B c)
    (cov : ∀ x, B x → ∃ d ∈ R, B d ∧ ∃ c ∈ C, x=d*c) :
    ∃ K : Subgroup A, IsCompact (K : Set A) ∧ K ≤ U ∧
      ∀ x : U, ∃ d ∈ R.comap U.subtype, ∃ c ∈ K, x.val = d.val*c := by
  let j := MulAut.conj a
  let K := C.map j.symm.toMonoidHom
  have back (x : A) (h : B x) : j.symm x ∈ U := by
    apply (eq _).mpr
    change B (j (j.symm x))
    simpa only [MulEquiv.apply_symm_apply] using h
  refine ⟨K,?_,?_,?_⟩
  · have ct : Continuous (fun x => a⁻¹*x*a) :=
      (continuous_const.mul continuous_id).mul continuous_const
    exact hc.image ct
  · rintro _ ⟨x,hx,rfl⟩
    exact back x (sub x hx)
  intro x
  obtain ⟨d,hd,bd,c,hc,h⟩ := cov _ ((eq _).mp x.property)
  refine ⟨⟨j.symm d,back d bd⟩,?_,j.symm c,⟨c,hc,rfl⟩,?_⟩
  · exact R.mul_mem (R.mul_mem (R.inv_mem ha) hd) ha
  · change j x.val = d*c at h
    rw [← map_mul,← h,MulEquiv.symm_apply_apply]
#print axioms conjugateCover
end LiuGlobalTransfer.Parabolic
