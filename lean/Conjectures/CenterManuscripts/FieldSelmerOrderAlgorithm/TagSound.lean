import Mathlib
import Conjectures.CenterManuscripts.FieldPrimaryRank.Final
import Conjectures.CenterManuscripts.FieldSelmerOrderAlgorithm.TagsSpec
import Conjectures.CenterManuscripts.FieldSelmerOrderAlgorithm.Norm

namespace SelOrder
noncomputable section
open scoped Classical
open Conjectures.CenterManuscripts PRank PRank.Witness NumberField IsDedekindDomain
open WeierstrassCurve hiding IsIntegral
open IntegralOrbit (Place)
open scoped NNReal Pointwise
namespace Places
variable {K : Type} [Field K] [NumberField K] {E : WeierstrassCurve K}
  {M H J : IntermediateField K (L K)} [NumberField M] [NumberField H] [NumberField J]
  [Normal K H] [Normal K J] {m q D : ℕ} {β : H}
variable {v : Place K}

variable {c : Cand E H q}
lemma liftField {R F A : Type} [Field R] [Field F] [Field A] [Algebra R F] [Algebra R A]
    [Module.Finite R F] [IsAlgClosed A] : Nonempty (F →ₐ[R] A) := ⟨IsAlgClosed.lift⟩

lemma extendJ {A : Type} [Field A] [Algebra K A] [IsAlgClosed A] {F : Type} [Field F] [NumberField F] [Algebra K F] (i : H →ₐ[K] F) (ι : L K →ₐ[K] A) :
    ∃ j : F →ₐ[K] A, j.comp i = ι.comp H.val := by
  letI := i.toRingHom.toAlgebra
  letI := (ι.comp H.val).toRingHom.toAlgebra
  haveI : IsScalarTower K H F := .of_algebraMap_eq fun x => (i.commutes x).symm
  haveI : IsScalarTower K H A :=
    .of_algebraMap_eq fun x => ((ι.comp H.val).commutes x).symm
  haveI : Module.Finite H F :=
    Module.Finite.of_restrictScalars_finite ℚ H F
  let j : F →ₐ[H] A := Classical.choice liftField
  exact ⟨j.restrictScalars K,AlgHom.ext (fun x => j.commutes x)⟩

lemma tag_sound (hD : D ≠ 0) (ht : Tags E β c D)
    (hv : (D:𝓞 K) ∈ v.asIdeal) : localSolution E (rise E c) (V v) := by
  intro ι
  obtain ⟨J,_,_,_,i,l,hg,hl⟩ := ht
  obtain ⟨j,hj⟩ := extendJ i ι
  let W := weight v j
  have hd : W (D:J) < 1 := by
    have u := (FinitePlace.norm_lt_one_iff_mem K v (D:𝓞 K)).mpr hv
    have e := weight_base j ((D:𝓞 K):K)
    rw [show ((D:𝓞 K):K) = D from map_natCast (algebraMap (𝓞 K) K) D,map_natCast] at e
    exact e.trans_lt u
  have small (x : J) (h : IsIntegral ℤ (x / (D:J))) : W x < 1 := by
    have e := mul_le_of_le_one_left (show 0 ≤ W (D:J) from zero_le) (bounded W h)
    rw [← map_mul,div_mul_cancel₀ _ (by exact_mod_cast hD)] at e
    exact e.trans_lt hd
  have hu : ∃ p ∈ l, ¬ W p.1 < 1 := by
    by_contra! hn
    have h : W (l.map Prod.fst).sum < 1 := by
      clear hl hg
      induction l with
      | nil => simp
      | cons p l ih =>
        simp only [List.map_cons,List.sum_cons]
        exact (W.map_add _ _).trans_lt (max_lt (hn _ (by simp))
          (ih (fun t ht => hn _ (List.mem_cons_of_mem p ht))))
    have hh := W.map_sub_lt h (small _ hg)
    rw [sub_sub_cancel,map_one] at hh
    exact lt_irrefl _ hh
  obtain ⟨p,hp,hu⟩ := hu
  refine ⟨embed E j p.2,fun τ σ hτσ => ?_⟩
  obtain ⟨γ,hγ⟩ := IntegralOrbit.pull_aut j (τ.restrictScalars K)
  have hj' (x : H) : j (i x) = ι (H.val x) := DFunLike.congr_fun hj x
  have he : γ (i β) = i (res H σ β) := by
    apply j.injective
    change j (γ (i β)) = j (i (res H σ β))
    rw [← hγ,hj',hj',show H.val (res H σ β) = σ (H.val β) from
      AlgEquiv.restrictNormalHom_apply H σ β]
    exact hτσ _
  rcases (hl p hp).2 γ (res H σ) he with h|h
  · have hτ : (τ.restrictScalars K).toAlgHom.comp j = j.comp γ.toAlgHom := AlgHom.ext hγ
    rw [IntegralOrbit.pm_res]
    change embed E ι (embed E H.val _) =
      embed E (τ.restrictScalars K).toAlgHom (embed E j p.2) - embed E j p.2
    unfold embed at h ⊢
    rw [Affine.Point.map_map,← hj,← Affine.Point.map_map,← h,map_sub,Witness.Action,embed,
      Affine.Point.map_map,Affine.Point.map_map,hτ]
  have ht := small _ h
  have e : W (γ p.1) = W p.1 :=
    (congrArg (nv v) (hγ p.1).symm).trans (nv_inv τ _)
  rw [map_mul,e] at ht
  exact (ht.not_ge (one_le_mul_of_one_le_of_one_le (not_lt.mp hu) (not_lt.mp hu))).elim
end Places

end
end SelOrder
