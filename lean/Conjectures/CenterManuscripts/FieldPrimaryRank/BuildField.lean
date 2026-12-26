import Mathlib
import Conjectures.CenterManuscripts.FieldPrimaryRank.BuildPoint

namespace PRank
noncomputable section
open scoped Classical
open NumberField WeierstrassCurve FieldSysCommon

open Polynomial
namespace Build

variable {K : Type} [Field K] [NumberField K] {a : K} {l : A}
variable {F : Type} [Field F] [NumberField F]

lemma via (ψ : F →+* L K) (b : F) (u : A) :
    ψ (val b u) = aeval (ψ b) (pol u) :=
  (aeval_algHom_apply ψ.toRatAlgHom b (pol u)).symm

/-- Realize a power basis in a fixed algebraic closure in a way that identifies
the prescribed expression for the base generator with the actual one. -/
lemma image (ha : valid a l) {b : F} {h : A} (hb : valid b h)
    (φ : F →ₐ[ℚ] L K) (x : A) (hx : φ (val b x) = algebraMap K (L K) a) :
    ∃ H : IntermediateField K (L K), ∃ (_ : NumberField H) (β : H),
      valid β h ∧ val β x = algebraMap K H a ∧
      (∀ y, readH β y = φ (val b y)) ∧ (∀ y, y ∈ H ↔ ∃ z, φ z = y) := by
  have hK (k : K) : algebraMap K (L K) k ∈ φ.fieldRange.toSubfield := by
    obtain ⟨y,hy⟩ := (show Function.Surjective (val a) from FieldRect.val_onto a ha.2) k
    refine ⟨val (val b x) y,?_⟩
    have hg := via φ.toRingHom (val b x) y
    have hg' := via (algebraMap K (L K)) a y
    rw [hy] at hg'
    rw [hg',← hx]
    exact hg
  let H := φ.fieldRange.toSubfield.toIntermediateField hK
  let ψ : F →ₐ[ℚ] H := φ.codRestrict (H.restrictScalars ℚ).toSubalgebra
    (fun y => ⟨y,rfl⟩)
  have sur : Function.Surjective ψ := by
    intro z
    obtain ⟨t,ht⟩ := z.property
    exact ⟨t,Subtype.ext ht⟩
  have hF : FiniteDimensional ℚ H := Module.Finite.of_surjective ψ.toLinearMap sur
  let nf : NumberField H := NumberField.mk
  let β : H := ψ b
  have ht (u : A) : val β u = ψ (val b u) := aeval_algHom_apply ψ b _
  refine ⟨H,nf,β,⟨(minpoly.algHom_eq ψ ψ.injective b).trans hb.1,?_⟩,?_,?_,fun _ => Iff.rfl⟩
  · rw [Algebra.adjoin_singleton_eq_range_aeval,AlgHom.range_eq_top]
    intro y
    obtain ⟨z,rfl⟩ := sur y
    obtain ⟨u,rfl⟩ := (show Function.Surjective (val b) from FieldRect.val_onto b hb.2) z
    exact ⟨pol u,ht u⟩
  · rw [ht];exact Subtype.ext hx
  · intro u;rw [readH,ht];rfl

lemma chooseImage (ha : valid a l) {b : F} {x : A}
    (hx : val (val b x) l = 0) :
    ∃ φ : F →ₐ[ℚ] L K, φ (val b x) = algebraMap K (L K) a := by
  have he : minpoly ℚ (val b x) = minpoly ℚ a := by
    have hl : RankPlane.Legal l := RankPlane.legal_of ha
    exact (minpoly.eq_of_irreducible_of_monic (p:=pol l) hl.2 hx hl.1).symm.trans ha.1.symm
  apply IntermediateField.exists_algHom_of_splits_of_aeval
    (fun y => ⟨IsIntegral.of_finite ℚ y, IsAlgClosed.splits _⟩)
  rw [he,aeval_algebraMap_apply,minpoly.aeval,map_zero]

lemma presentation (K : Type) [Field K] [NumberField K] :
    ∃ a : K, ∃ l : A, valid a l ∧ IsIntegral ℤ a := by
  obtain ⟨a,hi,ha⟩ := RankPlane.integral_gen K
  obtain ⟨l,hl⟩ := FieldRect.pol_onto (minpoly ℚ a)
  exact ⟨a,l,⟨hl.symm,ha⟩,hi⟩

end Build

end
end PRank
