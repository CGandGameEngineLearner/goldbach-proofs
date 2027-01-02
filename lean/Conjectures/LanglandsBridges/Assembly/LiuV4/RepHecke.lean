import Conjectures.LanglandsBridges.Assembly.LiuV4.RepAdmissible
import Conjectures.LanglandsBridges.Assembly.LiuV4.TargetPull
namespace LiuGlobalTransfer.Form
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
variable {P : Type} {H : P → Type} [∀ v, Group (H v)] [∀ v, TopologicalSpace (H v)]
  {C : ∀ v, Subgroup (H v)} {r : Restricted H C → Prop}
  {f : Restricted H C → ℂ} {N : Submodule ℂ (Restricted H C → ℂ)}

namespace Automorphic

theorem invariantVec (h : Automorphic r f N) {K : ∀ v, Subgroup (H v)} {U : Set P}
    (inv : Invariant C K U f) (a : Restricted H C) (ha : ∀ v∈U, a v ∈ K v)
    (hb : ∀ v∉U, a v = 1) : h.rep a h.vec = h.vec :=
  Subtype.ext (congrArg N.mkQ (inv a ha hb))

theorem fixedAt (h : Automorphic r f N) {K : ∀ v, Subgroup (H v)} {U : Set P}
    (inv : Invariant C K U f) (v : P) (hv : v ∈ U) (a : H v) (ha : a ∈ K v) :
    h.rep (RestrictedProduct.mulSingle C v a) h.vec = h.vec := by
  apply h.invariantVec inv
  · intro w _
    by_cases hw : w = v
    · subst w; simpa using ha
    · simp [hw]
  · intro w hw
    have e : w ≠ v := by rintro rfl; contradiction
    simp [e]

theorem eigenVec (h : Automorphic r f N) {v : P} {K : Subgroup (H v)} {φ : H v → ℂ}
    (sp : Spherical C v K f N φ) (b : H v) :
    (∃ R, CosetReps K b R) ∧ ∀ R, CosetReps K b R →
      (∑ y ∈ R, h.rep (RestrictedProduct.mulSingle C v y) h.vec) =
        (∑ y ∈ R, φ y) • h.vec := by
  refine ⟨(sp b).1,?_⟩
  intro R hR
  have z := (sp b).2 R hR
  have eq := (Submodule.Quotient.mk_eq_zero N).mpr z
  change N.mkQ _ = 0 at eq
  rw [map_sub,map_sum,map_smul,sub_eq_zero] at eq
  apply Subtype.ext
  change h.orbit.toSubmodule.subtype (∑ y ∈ R, h.rep (RestrictedProduct.mulSingle C v y) h.vec) = h.orbit.toSubmodule.subtype ((∑ y ∈ R, φ y) • h.vec)
  rw [map_sum,map_smul]
  exact eq

end Automorphic

def RealizedQuotient (C : ∀ v, Subgroup (H v)) (r : Restricted H C → Prop)
    (f : Restricted H C → ℂ) (N : Submodule ℂ (Restricted H C → ℂ)) : Prop :=
  ∃ h : Automorphic r f N,
    h.rep.IsIrreducible ∧ h.vec ≠ 0 ∧
    (∀ y : h.Space, IsLocallyConstant (fun a => h.rep a y)) ∧
    (∀ J : Subgroup (Restricted H C), IsOpen (J : Set (Restricted H C)) → IsCompact (J : Set (Restricted H C)) →
      FiniteDimensional ℂ (h.fixedSubspace J)) ∧
    (∀ K U, Invariant C K U f →
      (∀ a : Restricted H C, (∀ v ∈ U, a v ∈ K v) → (∀ v ∉ U, a v = 1) → h.rep a h.vec = h.vec) ∧
      ∀ v ∈ U, ∀ a ∈ K v, h.rep (RestrictedProduct.mulSingle C v a) h.vec = h.vec) ∧
    ∀ v K φ, Spherical C v K f N φ → ∀ b,
      (∃ R, CosetReps K b R) ∧ ∀ R, CosetReps K b R →
        (∑ y ∈ R, h.rep (RestrictedProduct.mulSingle C v y) h.vec) =
          (∑ y ∈ R, φ y) • h.vec

theorem realizeQuotient (h : Automorphic r f N) : RealizedQuotient C r f N :=
  ⟨h,h.irreducible,h.nonzero,h.smooth,h.admissible,
    fun _ _ hi => ⟨h.invariantVec hi,h.fixedAt hi⟩,fun _ _ _ hs => h.eigenVec hs⟩

#print axioms Automorphic.eigenVec
#print axioms realizeQuotient
end
end LiuGlobalTransfer.Form
