import Mathlib
import Conjectures.CenterManuscripts.FieldPrimaryRank.Final
import Conjectures.CenterManuscripts.FieldSelmerOrderAlgorithm.GoodResidue

namespace SelOrder.Good
noncomputable section
open scoped Classical
open Conjectures.CenterManuscripts PRank PRank.Witness NumberField IntegralOrbit
open WeierstrassCurve hiding IsIntegral


open scoped NNReal
variable {V : Type} [NontriviallyNormedField V] [CompleteSpace V] [IsUltrametricDist V]

def av (V : Type) [NontriviallyNormedField V] [CompleteSpace V] [IsUltrametricDist V] :
    Valuation (L V) ℝ≥0 := by
  letI := spectralNorm.normedField V (L V)
  have : IsUltrametricDist (L V) :=
    IsUltrametricDist.isUltrametricDist_iff_isNonarchimedean_norm.mpr (isNonarchimedean_spectralNorm (K:=V))
  exact normV _

lemma av_ext (x : V) : av V (algebraMap V (L V) x) = ‖x‖₊ :=
  NNReal.eq (spectralNorm_extends x)

lemma av_iso (σ : G V) (x : L V) : av V (σ x) = av V x :=
  NNReal.eq (spectralNorm_eq_of_equiv σ x).symm

set_option maxHeartbeats 1000000 in
lemma frob [ProperSpace V] (s : Set (L V)) (hs : s.Finite) (hb : ∀ x ∈ s, av V x ≤ 1) :
    ∃ ρ : G V, ∀ τ : G V, ∃ n : ℕ, ∀ x ∈ s, av V (τ x - (ρ^n) x) < 1 := by
  let J := IntermediateField.adjoin V s
  have := hs.to_subtype
  have hJ : FiniteDimensional V J :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  let F := IntermediateField.normalClosure V J (L V)
  have hN : ∀ x ∈ s, x ∈ F :=
    fun _ hx => IntermediateField.le_normalClosure J (IntermediateField.mem_adjoin_of_mem V hx)
  letI := spectralNorm.nontriviallyNormedField V F
  letI := spectralNorm.normedAlgebra V F
  have : IsUltrametricDist F :=
    IsUltrametricDist.isUltrametricDist_iff_isNonarchimedean_norm.mpr (isNonarchimedean_spectralNorm (K:=V))
  have : LocallyCompactSpace F := LocallyCompactSpace.of_finiteDimensional_of_complete V _
  have : ProperSpace F := ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace _
  let f : G V →* (F ≃ₐ[V] F) := AlgEquiv.restrictNormalHom F
  have ha (x : F) : av V x.val = normV F x :=
    NNReal.eq (spectralNorm.eq_of_tower (K:=V) (L:=L V) x).symm
  obtain ⟨ρ,hρ⟩ := red_gen f (fun u x => NNReal.eq (spectralNorm_eq_of_equiv (f u) x).symm)
  refine ⟨ρ, fun τ => ?_⟩
  obtain ⟨n,hn⟩ := hρ τ
  refine ⟨n, fun x hx => ?_⟩
  let t : F := ⟨x,hN x hx⟩
  have he := hn t ((ha t).symm.trans_le (hb x hx))
  rw [← ha] at he
  change av V ((f τ t).val - (f (ρ^n) t).val) < 1 at he
  unfold f at he
  rw [AlgEquiv.restrictNormalHom_apply,AlgEquiv.restrictNormalHom_apply] at he
  exact he


end
end SelOrder.Good
