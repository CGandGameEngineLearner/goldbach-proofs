import Mathlib
import Conjectures.CenterManuscripts.FieldPrimaryRank.Witness

namespace PRank
noncomputable section
open Conjectures.CenterManuscripts WeierstrassCurve
open scoped Classical

open Geo Adic Filter NumberField
open WeierstrassCurve.Projective
open scoped WeierstrassCurve.Projective
namespace Witness

open InfinitePlace Completion
variable {K : Type} [Field K] [NumberField K]
def Small (V : Type) [Field V] := ∀ s t : G V, s ≠ 1 → t ≠ 1 → s=t

lemma small_field {V : Type} [Field V] (i : V →+* ℂ) (f : ℝ →+* V)
    (h : ∀ x, i (f x) = (x : ℂ)) : Small V := by
  letI := i.toAlgebra
  letI := f.toAlgebra
  haveI : IsScalarTower ℝ V ℂ := .of_algebraMap_eq fun x => (h x).symm
  let j : L V →ₐ[ℝ] ℂ := (IsAlgClosed.lift (R:=V)).restrictScalars ℝ
  have hfin := FiniteDimensional.of_injective j.toLinearMap j.injective
  have hc : Fintype.card (L V →ₐ[ℝ] L V) ≤ 2 := by
    exact AlgHom.card_le.trans ((LinearMap.finrank_le_finrank_of_injective
      (f:=j.toLinearMap) j.injective).trans Complex.finrank_real_complex.le)
  let g := fun s : G V => s.toAlgHom.restrictScalars ℝ
  have hi : Function.Injective g := fun s t e =>
    AlgEquiv.ext fun x => DFunLike.congr_fun e x
  have he : (Finset.univ.erase (g 1)).card ≤ 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ];omega
  intro s t hs ht
  exact hi (Finset.card_le_one_iff.mp he
    (Finset.mem_erase.mpr ⟨hi.ne hs,Finset.mem_univ _⟩)
    (Finset.mem_erase.mpr ⟨hi.ne ht,Finset.mem_univ _⟩))

lemma inf_small (v : InfinitePlace K) : Small v.Completion := by
  rcases v.isReal_or_isComplex with hv|hv
  · let e := ringEquivRealOfIsReal hv
    exact small_field ((algebraMap ℝ ℂ).comp e.toRingHom) e.symm.toRingHom
      (by intro x;simp)
  · let e := ringEquivComplexOfIsComplex hv
    exact small_field e.toRingHom (e.symm.toRingHom.comp (algebraMap ℝ ℂ))
      (by intro x;simp)

variable (E : WeierstrassCurve K)
lemma move_act {V : Type} [Field V] [Algebra K V] (ι : L K →ₐ[K] L V)
    (τ : G V) (σ : G K) (h : ∀ x, τ (ι x) = ι (σ x)) (P : B E) :
    Affine.Point.map (W':=E.toAffine) τ.toAlgHom (embed E ι P) = embed E ι (act E σ P) := by
  have he : (τ.toAlgHom.restrictScalars K).comp ι = ι.comp σ.toAlgHom :=
    AlgHom.ext h
  change embed E (τ.toAlgHom.restrictScalars K) (embed E ι P) = _
  rw [embed,embed,act,Affine.Point.map_map,Affine.Point.map_map,he]

lemma inf_solution {z : G K → B E} (hc : ∀ σ τ, z (σ*τ) = z σ + act E σ (z τ))
    (v : InfinitePlace K) : localSolution E (fun σ => 2 • z σ) v.Completion := by
  intro ι
  have h1 : z 1 = 0 := by
    have h := hc 1 1
    rw [one_mul] at h
    have hh : act E 1 (z 1) = 0 := add_left_cancel (h.symm.trans (add_zero _).symm)
    exact Affine.Point.map_injective (W':=E.toAffine) (1:G K).toAlgHom (hh.trans (map_zero _).symm)
  have one (σ : G K) (h : ∀ x, ι x = ι (σ x)) : σ=1 :=
    AlgEquiv.ext fun x => ι.injective (h x).symm
  by_cases hex : ∃ s : G v.Completion, s ≠ 1
  · obtain ⟨s,hs⟩ := hex
    obtain ⟨b,hb⟩ := IntegralOrbit.pull_aut ι (s.restrictScalars K)
    change ∀ x, s (ι x) = ι (b x) at hb
    have hs2 : s*s = 1 := by
      by_contra ne
      exact hs (mul_left_cancel ((inf_small v _ s ne hs).trans (mul_one s).symm))
    have hb2 : b*b=1 := one (b*b) (fun x => by
      change ι x = ι (b (b x))
      rw [← hb,← hb];exact (DFunLike.congr_fun hs2 (ι x)).symm)
    have hz : act E b (z b) = -z b := by
      apply eq_neg_of_add_eq_zero_right
      exact (hc b b).symm.trans (hb2 ▸ h1)
    refine ⟨-embed E ι (z b),fun τ σ h => ?_⟩
    by_cases ht : τ=1
    · subst τ
      simp only [one σ h,h1,smul_zero,map_zero]
      exact (sub_eq_zero.mpr (by cases -embed E ι (z b) <;> rfl)).symm
    have he := inf_small v τ s ht hs
    subst τ
    have he' : σ=b := AlgEquiv.ext fun x => ι.injective ((h x).symm.trans (hb x))
    subst σ
    rw [map_neg,move_act E ι s b hb,hz,map_neg,map_nsmul]
    change 2 • embed E ι (z b) = _;abel
  · refine ⟨0,fun τ σ h => ?_⟩
    have ht : τ=1 := by_contra fun ht => hex ⟨τ,ht⟩
    subst τ;simp only [one σ h,h1,map_zero,sub_zero];rfl
end Witness
end
end PRank
