import Mathlib
import Conjectures.CenterManuscripts.FieldPrimaryRank.Final
import Conjectures.CenterManuscripts.FieldSelmerOrderAlgorithm.Place

namespace SelOrder
noncomputable section
open scoped Classical
open Conjectures.CenterManuscripts PRank PRank.Witness NumberField IsDedekindDomain
open WeierstrassCurve hiding IsIntegral
open IntegralOrbit (Place)
open scoped NNReal Pointwise
namespace Places

variable {K : Type} [Field K] [NumberField K] {F : Type} [Field F] [Algebra K F]
  {v : Place K}

abbrev V (v : Place K) := v.adicCompletion K

def nv (v : Place K) : Valuation (L (V v)) ℝ≥0 := by
  letI := Valued.toNontriviallyNormedField (V v) (WithZero (Multiplicative ℤ))
  letI := spectralNorm.normedField (V v) (L (V v))
  exact { toFun := fun a => ‖a‖₊
          map_zero' := nnnorm_zero
          map_one' := nnnorm_one
          map_mul' := nnnorm_mul
          map_add_le_max' := fun x y =>
            show ‖x+y‖₊ ≤ max ‖x‖₊ ‖y‖₊ from
              (show ‖x+y‖ ≤ max ‖x‖ ‖y‖ from isNonarchimedean_spectralNorm (K:=V v) x y) }

lemma nv_map (x : V v) : nv v (algebraMap (V v) (L (V v)) x) = ‖x‖₊ := by
  apply NNReal.eq; exact spectralNorm_extends x

lemma nv_inv (τ : G (V v)) (x : L (V v)) : nv v (τ x) = nv v x := by
  apply NNReal.eq; exact (spectralNorm_eq_of_equiv τ x).symm

def weight (v : Place K) (ι : F →ₐ[K] L (V v)) : Valuation F ℝ≥0 :=
  (nv v).comap ι.toRingHom

lemma weight_base (ι : F →ₐ[K] L (V v)) (x : K) :
    weight v ι (algebraMap K F x) = ‖algebraMap K (V v) x‖₊ := by
  change nv v (ι _) = _
  rw [ι.commutes,IsScalarTower.algebraMap_apply K (V v) (L (V v)),nv_map]

variable [NumberField F]

lemma pr_over (ι : F →ₐ[K] L (V v)) : (prime (weight v ι)).LiesOver v.asIdeal := by
  constructor
  ext x
  change x ∈ v.asIdeal ↔ weight v ι (algebraMap K F (x:K)) < 1
  rw [weight_base]
  exact (FinitePlace.norm_lt_one_iff_mem K v x).symm

def address (ι : F →ₐ[K] L (V v)) : Place F :=
  ⟨_,prime_isPrime (weight v ι),by
    have := pr_over ι
    exact Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot (prime (weight v ι))⟩

lemma address_under (ι : F →ₐ[K] L (V v)) :
    (address ι).under (𝓞 K) = v := by
  have := pr_over ι
  exact HeightOneSpectrum.ext (Ideal.over_def (prime (weight v ι)) v.asIdeal).symm

lemma address_comp (ι : F →ₐ[K] L (V v)) (γ : GalH K F) :
    (address (ι.comp γ.toAlgHom)).asIdeal = γ⁻¹ • (address ι).asIdeal := by
  ext x
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem,inv_inv]
  rfl
end Places

end
end SelOrder
