import Mathlib
import Conjectures.CenterManuscripts.FieldPrimaryRank.Final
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

lemma same_fixed {F : Type} [Field F] [NumberField F] [Algebra K F]
    (ι : F →ₐ[K] L (V v)) (γ : GalH K F)
    (h : γ • (address ι).asIdeal = (address ι).asIdeal) {x : F} {a : V v}
    (e : algebraMap (V v) (L (V v)) a = ι x) : γ x = x := by
  let W := weight v ι
  let y := γ x - x
  by_contra hn
  have hy : y ≠ 0 := sub_ne_zero.mpr hn
  have hz : γ.symm y ≠ 0 := (map_ne_zero_iff _ γ.symm.injective).mpr hy
  let r := min (W y) (W (γ.symm y))
  have hr : 0 < r := lt_min (W.pos_iff.mpr hy) (W.pos_iff.mpr hz)
  obtain ⟨k,hk⟩ := Metric.denseRange_iff.mp (HeightOneSpectrum.denseRange_algebraMap K v)
    a r (by exact_mod_cast hr)
  let b := algebraMap K F k
  have ht : W (x-b) < r := by
    change nv v (ι (x-algebraMap K F k)) < _
    rw [map_sub,← e,ι.commutes,IsScalarTower.algebraMap_apply K (V v) (L (V v)),← map_sub,nv_map]
    rw [dist_eq_norm] at hk;exact hk
  have hc : prime (weight v (ι.comp γ.toAlgHom)) = (address ι).asIdeal :=
    (address_comp ι γ).trans (inv_smul_eq_iff.mpr h.symm)
  have hd := (compare hc ((x-b) / γ.symm y)).mpr
    ((compare (v:=W) (w:=address ι) rfl _).mp
      (by rw [map_div₀];exact (div_lt_one₀ (W.pos_iff.mpr hz)).mpr (ht.trans_le (min_le_right ..))))
  change W (γ _) < 1 at hd
  rw [map_div₀,AlgEquiv.apply_symm_apply,map_sub,show γ b = b from γ.commutes k,map_div₀,
    div_lt_one₀ (W.pos_iff.mpr hy)] at hd
  have hd' := W.map_sub_lt hd (ht.trans_le (min_le_left ..))
  rw [sub_sub_sub_cancel_right] at hd'
  exact lt_irrefl _ hd'

def DecGroup (J : IntermediateField K (L K)) [Normal K J] (ι : L K →ₐ[K] L (V v)) :
    Subgroup (GalH K J) where
  carrier := {γ | ∃ (τ : G (V v)) (σ : G K), (∀ x, τ (ι x) = ι (σ x)) ∧ res J σ = γ}
  one_mem' := ⟨1,1,fun _ => rfl,map_one _⟩
  mul_mem' := by
    rintro a b ⟨τ,σ,hτ,rfl⟩ ⟨ρ,δ,hρ,rfl⟩
    exact ⟨τ*ρ,σ*δ,fun x => (congrArg τ (hρ x)).trans (hτ _),map_mul ..⟩
  inv_mem' := by
    rintro a ⟨τ,σ,hτ,rfl⟩
    refine ⟨τ⁻¹,σ⁻¹,fun x => ?_,map_inv ..⟩
    apply τ.injective
    change τ (τ.symm _) = τ (ι (σ.symm x))
    rw [AlgEquiv.apply_symm_apply,hτ,AlgEquiv.apply_symm_apply]

lemma dec_eq (ι : L K →ₐ[K] L (V v)) (γ : GalH K J) :
    γ ∈ DecGroup J ι ↔ γ • (address (ι.comp J.val)).asIdeal = (address (ι.comp J.val)).asIdeal := by
  constructor
  · rintro ⟨τ,σ,hτ,rfl⟩
    symm;apply inv_smul_eq_iff.mp
    rw [← address_comp];symm
    ext x
    change nv v (ι (J.val (x:J))) < 1 ↔ nv v (ι (J.val (res J σ (x:J)))) < 1
    rw [show J.val (res J σ (x:J)) = σ (J.val (x:J)) from
      AlgEquiv.restrictNormalHom_apply J σ _,← hτ,nv_inv]
  intro h
  have := over_finite (K:=K) (H:=J)
  rw [← IntermediateField.fixingSubgroup_fixedField (DecGroup J ι),
    IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  have t (τ : G (V v)) : τ (ι (J.val x)) = ι (J.val x) := by
    obtain ⟨σ,hσ⟩ := IntegralOrbit.pull_aut ι (τ.restrictScalars K)
    have hh := (IntermediateField.mem_fixedField_iff _ _).mp hx (res J σ)
      ⟨τ,σ,hσ,rfl⟩
    exact (hσ _).trans (congrArg ι ((AlgEquiv.restrictNormalHom_apply J σ x).symm.trans
      (congrArg J.val hh)))
  haveI : CharZero (V v) := charZero_of_injective_algebraMap (algebraMap K (V v)).injective
  obtain ⟨a,ha⟩ := IntegralOrbit.fixed_scalar t
  exact same_fixed (ι.comp J.val) γ h ha

lemma exists_address (w : Place J) (hv : w.under (𝓞 K) = v) :
    ∃ ι : L K →ₐ[K] L (V v), address (ι.comp J.val) = w := by
  have := over_finite (K:=K) (H:=J)
  haveI : IsGalois K J := IsGalois.mk
  haveI := IsGaloisGroup.of_isFractionRing (GalH K J) (𝓞 K) (𝓞 J) K J
  let i : L K →ₐ[K] L (V v) := IsAlgClosed.lift
  let p := (address (i.comp J.val)).asIdeal
  have hp : p.LiesOver v.asIdeal := pr_over _
  have hw : w.asIdeal.LiesOver v.asIdeal := ⟨congrArg HeightOneSpectrum.asIdeal hv.symm⟩
  obtain ⟨γ,hγ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup v.asIdeal p w.asIdeal (GalH K J)
  obtain ⟨σ,hσ⟩ := AlgEquiv.restrictNormalHom_surjective (F:=K) (K₁:=J) (L K) γ⁻¹
  have hi : (i.comp σ.toAlgHom).comp J.val = (i.comp J.val).comp γ⁻¹.toAlgHom := by
    apply AlgHom.ext;intro x
    rw [← hσ];exact congrArg i (AlgEquiv.restrictNormalHom_apply J σ x).symm
  exact ⟨_,HeightOneSpectrum.ext (by rw [hi,address_comp,inv_inv];exact hγ)⟩
end Places

end
end SelOrder
