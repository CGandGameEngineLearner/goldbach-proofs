import Mathlib

/- Exact linear pullback projection for a finite representative family.
   This is the finite-domain lift used by almost-epic refinement
   in Bundle/StagePortal/Construction/Lift, openai/math
   revision 25d68c071b4859f800ddbe07a3d51f37830104d2. -/
noncomputable section
open LinearMap Module
namespace DOT1.PortalPullback

variable {K X Y Z : Type*} [Field K]
    [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y]
    [AddCommGroup Z] [Module K Z]

def pull (f : X→ₗ[K]Y) (g : Z→ₗ[K]Y) : Submodule K (X×Z) :=
  LinearMap.ker (f.comp (LinearMap.fst K X Z)-g.comp (LinearMap.snd K X Z))

def project (f : X→ₗ[K]Y) (g : Z→ₗ[K]Y) : pull f g→ₗ[K]Z :=
  (LinearMap.snd K X Z).comp (pull f g).subtype

def lift (f : X→ₗ[K]Y) (g : Z→ₗ[K]Y) : pull f g→ₗ[K]X :=
  (LinearMap.fst K X Z).comp (pull f g).subtype

theorem lift_comm (f : X→ₗ[K]Y) (g : Z→ₗ[K]Y) :
    f.comp (lift f g)=g.comp (project f g) := by
  ext w
  exact sub_eq_zero.mp (show f w.val.1-g w.val.2=0 from w.property)

theorem project_range (f : X→ₗ[K]Y) (g : Z→ₗ[K]Y) :
    (project f g).range=(f.range.mkQ.comp g).ker := by
  ext z
  constructor
  · rintro ⟨w,rfl⟩
    have hw : f w.val.1=g w.val.2 := sub_eq_zero.mp
      (show f w.val.1-g w.val.2=0 from w.property)
    change f.range.mkQ (g w.val.2)=0
    rw [←hw]
    have hh : f w.val.1∈f.range := ⟨w.val.1,rfl⟩
    exact (Submodule.Quotient.mk_eq_zero (p := f.range)).mpr hh
  · intro hz
    have hz' : g z∈f.range.mkQ.ker := hz
    rw [Submodule.ker_mkQ] at hz'
    obtain ⟨x,hx⟩ := hz'
    refine ⟨⟨(x,z),?_⟩,rfl⟩
    change f x-g z=0
    exact sub_eq_zero.mpr hx

theorem project_defect [Module.Finite K Z] (f : X→ₗ[K]Y) (g : Z→ₗ[K]Y) :
    finrank K (project f g).range+finrank K (f.range.mkQ.comp g).range=finrank K Z := by
  rw [project_range,add_comm]
  exact LinearMap.finrank_range_add_finrank_ker (f.range.mkQ.comp g)

theorem project_surjective (f : X→ₗ[K]Y) (g : Z→ₗ[K]Y)
    (h : g.range≤f.range) : Function.Surjective (project f g) := by
  intro z
  obtain ⟨x,hx⟩ := h (show g z∈g.range from ⟨z,rfl⟩)
  refine ⟨⟨(x,z),?_⟩,rfl⟩
  change f x-g z=0
  exact sub_eq_zero.mpr hx

end DOT1.PortalPullback

