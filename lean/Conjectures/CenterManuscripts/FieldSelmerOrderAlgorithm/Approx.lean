import Mathlib
import Conjectures.CenterManuscripts.FieldSelmerOrderAlgorithm.ApproxPoint

namespace PRank
noncomputable section
open scoped Classical
open WeierstrassCurve NumberField IsDedekindDomain

namespace Approx
open Filter Topology Polynomial

lemma finite_eval {V : Type} [Field V] {T : Type} (τ : T → G V) (x : L V) :
    (Set.range fun t => τ t x).Finite := by
  let p := minpoly V x
  refine (p.aroots (L V)).toFinset.finite_toSet.subset ?_
  rintro _ ⟨t,rfl⟩
  apply Multiset.mem_toFinset.mpr
  rw [mem_aroots]
  refine ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral _),?_⟩
  change aeval ((τ t).toAlgHom x) (minpoly V x) = _
  rw [aeval_algHom_apply,minpoly.aeval,map_zero]

lemma dense_choice {K V : Type} [Field K] [NontriviallyNormedField V] [Algebra K V]
    [IsUltrametricDist V] [CompleteSpace V]
    (h : DenseRange (algebraMap K V)) (x : V) :
    let _ := spectralNorm.normedField V (L V)
    ∃ f : ℕ → K, Tendsto (fun n => algebraMap K (L V) (f n)) u
      (𝓝 (algebraMap V (L V) x)) := by
  let _ := spectralNorm.normedField V (L V)
  have i : Isometry (algebraMap V (L V)) := by
    apply Isometry.of_dist_eq
    intro x y
    rw [dist_eq_norm,dist_eq_norm,← map_sub]
    exact spectralNorm_extends _
  obtain ⟨g,hg,hg'⟩ := mem_closure_iff_seq_limit.mp (h x)
  choose f hf using hg
  refine ⟨f,?_⟩
  exact ((i.tendsto_nhds_iff.mp hg').mono_left ule).congr'
    (Eventually.of_forall fun n => (congrArg (algebraMap V (L V)) (hf n).symm).trans
      (IsScalarTower.algebraMap_apply K V (L V) _).symm)

lemma aut_isometry {V : Type} [NontriviallyNormedField V] [IsUltrametricDist V]
    [CompleteSpace V] (τ : G V) :
    let _ := spectralNorm.normedField V (L V)
    Isometry τ := by
  let _ := spectralNorm.normedField V (L V)
  apply Isometry.of_dist_eq
  intro x y
  rw [dist_eq_norm,dist_eq_norm,← map_sub]
  exact (spectralNorm_eq_of_equiv τ _).symm

end Approx

open Approx


lemma approximating {K : Type} [Field K] (E : WeierstrassCurve K) [E.IsElliptic]
    {V : Type} [NontriviallyNormedField V] [IsUltrametricDist V]
    [CompleteSpace V] [Algebra K V] (dense : DenseRange (algebraMap K V))
    (z : G K → B E) (ι : L K →ₐ[K] L V)
    (hp : ∃ P : (E.toAffine.baseChange (L V)).Point, ∀ (τ : G V) (σ : G K),
      (∀ x, τ (ι x) = ι (σ x)) →
        Affine.Point.map (W' := E.toAffine) ι (z σ) =
          Affine.Point.map (W' := E.toAffine) τ.toAlgHom P - P) :
    ∃ Q : B E, ∀ (τ : G V) (σ : G K),
      (∀ x, τ (ι x) = ι (σ x)) →
        Affine.Point.map (W' := E.toAffine) ι (z σ) =
          Affine.Point.map (W' := E.toAffine) τ.toAlgHom
            (Affine.Point.map (W' := E.toAffine) ι Q) -
          Affine.Point.map (W' := E.toAffine) ι Q := by
  let _ := spectralNorm.normedField V (L V)
  obtain ⟨P,hp⟩ := hp
  let T := {w : G V × G K // ∀ x, w.1 (ι x) = ι (w.2 x)}
  let τ (t : T) := t.val.1.toAlgHom.restrictScalars K
  let c (t : T) := z t.val.2
  obtain ⟨A,hA,dA,aA,s,hs⟩ := samples K V (L V)
    (dense_choice dense)
  have eq (t : T) : send E ι (c t) + P = send E (τ t) P :=
    eq_sub_iff_add_eq.mp (hp _ _ t.property)
  obtain ⟨Q,hQ⟩ := transfer hs τ (fun t => aut_isometry t.val.1)
    (finite_eval (V:=V) fun t : T => t.val.1) c P eq
  exact ⟨Q,fun ρ σ h => eq_sub_iff_add_eq.mpr (hQ ⟨(ρ,σ),h⟩)⟩

theorem approx : ApproxSpec := by
  intro K _ _ E hE z v V ι hp
  let _ : NontriviallyNormedField V := Valued.toNontriviallyNormedField V (WithZero (Multiplicative ℤ))
  exact approximating E (V:=V) (v.denseRange_algebraMap K) z ι hp

end
end PRank
