import Mathlib
import Conjectures.CenterManuscripts.BaysDagger.ZAnti
import Conjectures.CenterManuscripts.BaysDagger.B_010
import Conjectures.CenterManuscripts.BaysDagger.B_011
import Conjectures.CenterManuscripts.BaysDagger.B_008
import Conjectures.CenterManuscripts.BaysDagger.B_011
import Conjectures.CenterManuscripts.BaysDagger.B_008
import Conjectures.CenterManuscripts.BaysDagger.B_011
import Conjectures.CenterManuscripts.BaysDagger.B_005

section BaysSec_131




 























































































 

public section

open Function Height IsDedekindDomain Module Real

namespace NumberField

variable {K : Type*} [Field K] [NumberField K]



 

namespace FinitePlace


 
theorem mk_apply_le_one_iff (v : HeightOneSpectrum (𝓞 K)) (x : K) :
    mk v x ≤ 1 ↔ v.valuation K x ≤ 1 := by
  rw [mk_apply, norm_embedding, HeightOneSpectrum.adicAbv_def,
    show (1 : ℝ) = ((1 : NNReal) : ℝ) from rfl, NNReal.coe_le_coe]
  exact WithZeroMulInt.toNNReal_le_one_iff (HeightOneSpectrum.one_lt_absNorm_nnreal v)



 
theorem mk_apply_eq_one_iff (v : HeightOneSpectrum (𝓞 K)) (x : K) :
    mk v x = 1 ↔ v.valuation K x = 1 := by
  rw [mk_apply, norm_embedding, HeightOneSpectrum.adicAbv_def,
    show (1 : ℝ) = ((1 : NNReal) : ℝ) from rfl, NNReal.coe_inj]
  exact WithZeroMulInt.toNNReal_eq_one_iff _ (HeightOneSpectrum.absNorm_ne_zero v)
    (HeightOneSpectrum.one_lt_absNorm_nnreal v).ne'

 
theorem apply_le_one_iff (w : FinitePlace K) (x : K) :
    w x ≤ 1 ↔ w.maximalIdeal.valuation K x ≤ 1 := by
  rw [← mk_apply_le_one_iff w.maximalIdeal x, mk_maximalIdeal]

 
theorem apply_eq_one_iff (w : FinitePlace K) (x : K) :
    w x = 1 ↔ w.maximalIdeal.valuation K x = 1 := by
  rw [← mk_apply_eq_one_iff w.maximalIdeal x, mk_maximalIdeal]

end FinitePlace



 


 
end NumberField
end
section BaysRootTmp_131_147
open NumberField
open Function Height IsDedekindDomain Module Real
variable {K : Type*} [Field K] [NumberField K]
theorem Set.mem_integer_iff_finitePlace (S : Set (HeightOneSpectrum (𝓞 K))) (x : K) :
    x ∈ S.integer K ↔ ∀ v ∉ S, FinitePlace.mk v x ≤ 1 :=
  forall₂_congr fun v _ ↦ (FinitePlace.mk_apply_le_one_iff v x).symm


 
end BaysRootTmp_131_147
section
open Function Height IsDedekindDomain Module Real
namespace NumberField
variable {K : Type*} [Field K] [NumberField K]

end NumberField
end
section BaysRootTmp_131_153
open NumberField
open Function Height IsDedekindDomain Module Real
variable {K : Type*} [Field K] [NumberField K]
theorem Set.mem_unit_iff_finitePlace (S : Set (HeightOneSpectrum (𝓞 K))) (x : Kˣ) :
    x ∈ S.unit K ↔ ∀ v ∉ S, FinitePlace.mk v (x : K) = 1 :=
  forall₂_congr fun v _ ↦ (FinitePlace.mk_apply_eq_one_iff v (x : K)).symm

 
end BaysRootTmp_131_153
section
open Function Height IsDedekindDomain Module Real
namespace NumberField
variable {K : Type*} [Field K] [NumberField K]

end NumberField
end
section BaysRootTmp_131_158
open NumberField
open Function Height IsDedekindDomain Module Real
variable {K : Type*} [Field K] [NumberField K]
theorem Set.mk0_mem_unit_iff_finitePlace (S : Set (HeightOneSpectrum (𝓞 K))) {x : K}
    (hx : x ≠ 0) :
    Units.mk0 x hx ∈ S.unit K ↔ ∀ v ∉ S, FinitePlace.mk v x = 1 :=
  S.mem_unit_iff_finitePlace (Units.mk0 x hx)

 
end BaysRootTmp_131_158
section
open Function Height IsDedekindDomain Module Real
namespace NumberField
variable {K : Type*} [Field K] [NumberField K]

end NumberField
end
section BaysRootTmp_131_164
open NumberField
open Function Height IsDedekindDomain Module Real
variable {K : Type*} [Field K] [NumberField K]
theorem Set.mem_integer_of_mem_unit {S : Set (HeightOneSpectrum (𝓞 K))} {x : Kˣ}
    (hx : x ∈ S.unit K) : (x : K) ∈ S.integer K :=
  fun v hv ↦ (hx v hv).le



 

end BaysRootTmp_131_164
section
open Function Height IsDedekindDomain Module Real
namespace NumberField
variable {K : Type*} [Field K] [NumberField K]

section Height

variable (S : Set (HeightOneSpectrum (𝓞 K)))

 
private theorem bp131_max_mk_apply_one_eq_one {x : K} (hx : x ∈ S.integer K)
    {v : HeightOneSpectrum (𝓞 K)} (hv : v ∉ S) : max (FinitePlace.mk v x) 1 = 1 :=
  max_eq_right ((FinitePlace.mk_apply_le_one_iff v x).mpr (hx v hv))



 
theorem mulHeight₁_eq_of_mem_integer {x : K} (hx : x ∈ S.integer K) :
    mulHeight₁ x
      = (∏ w : InfinitePlace K, max (w x) 1 ^ w.mult)
        * ∏ᶠ v ∈ S, max (FinitePlace.mk v x) 1 := by
  rw [NumberField.mulHeight₁_eq]
  congr 1
  rw [← finprod_comp_equiv (FinitePlace.equivHeightOneSpectrum (K := K)).symm]
  simp only [FinitePlace.equivHeightOneSpectrum_symm_apply, ← FinitePlace.mk_apply]
  rw [← finprod_mem_univ]
  refine finprod_mem_inter_mulSupport_eq' _ Set.univ S fun v hv ↦ ?_
  simp only [Set.mem_univ, true_iff]
  by_contra hvS
  exact hv (bp131_max_mk_apply_one_eq_one S hx hvS)

 
theorem logHeight₁_eq_of_mem_integer {x : K} (hx : x ∈ S.integer K) :
    logHeight₁ x
      = (∑ w : InfinitePlace K, w.mult * log⁺ (w x))
        + ∑ᶠ v ∈ S, log⁺ (FinitePlace.mk v x) := by
  rw [NumberField.logHeight₁_eq]
  congr 1
  rw [← finsum_comp_equiv (FinitePlace.equivHeightOneSpectrum (K := K)).symm]
  simp only [FinitePlace.equivHeightOneSpectrum_symm_apply, ← FinitePlace.mk_apply]
  rw [← finsum_mem_univ]
  refine finsum_mem_inter_support_eq' _ Set.univ S fun v hv ↦ ?_
  simp only [Set.mem_univ, true_iff]
  by_contra hvS
  refine hv ?_
  change log⁺ (FinitePlace.mk v x) = 0
  rw [posLog_eq_log_max_one (apply_nonneg _ _), max_comm,
    bp131_max_mk_apply_one_eq_one S hx hvS, log_one]

 
theorem mulHeight₁_eq_of_mem_unit {x : Kˣ} (hx : x ∈ S.unit K) :
    mulHeight₁ (x : K)
      = (∏ w : InfinitePlace K, max (w (x : K)) 1 ^ w.mult)
        * ∏ᶠ v ∈ S, max (FinitePlace.mk v (x : K)) 1 :=
  mulHeight₁_eq_of_mem_integer S (Set.mem_integer_of_mem_unit hx)

 
theorem logHeight₁_eq_of_mem_unit {x : Kˣ} (hx : x ∈ S.unit K) :
    logHeight₁ (x : K)
      = (∑ w : InfinitePlace K, w.mult * log⁺ (w (x : K)))
        + ∑ᶠ v ∈ S, log⁺ (FinitePlace.mk v (x : K)) :=
  logHeight₁_eq_of_mem_integer S (Set.mem_integer_of_mem_unit hx)

end Height


 
theorem mulHeight₁_eq_prod_of_mem_integer (S : Finset (HeightOneSpectrum (𝓞 K))) {x : K}
    (hx : x ∈ (S : Set (HeightOneSpectrum (𝓞 K))).integer K) :
    mulHeight₁ x
      = (∏ w : InfinitePlace K, max (w x) 1 ^ w.mult)
        * ∏ v ∈ S, max (FinitePlace.mk v x) 1 := by
  rw [mulHeight₁_eq_of_mem_integer _ hx, finprod_mem_coe_finset]



 


 
private theorem bp131_hasFiniteMulSupport_max_mk_apply_one {x : K} (hx : x ≠ 0) :
    HasFiniteMulSupport fun v : HeightOneSpectrum (𝓞 K) ↦ max (FinitePlace.mk v x) 1 := by
  have h := FinitePlace.hasFiniteMulSupport (K := K) hx
  refine Set.Finite.subset (h.preimage
    (FinitePlace.equivHeightOneSpectrum (K := K)).symm.injective.injOn) fun v hv ↦ ?_
  simp only [Set.mem_preimage, mem_mulSupport] at hv ⊢
  intro hone
  exact hv (by rw [show FinitePlace.mk v x = 1 from hone, max_self])



 
theorem mulHeight₁_eq_iff_mem_integer (S : Set (HeightOneSpectrum (𝓞 K))) {x : K} (hx : x ≠ 0) :
    mulHeight₁ x
        = (∏ w : InfinitePlace K, max (w x) 1 ^ w.mult)
          * ∏ᶠ v ∈ S, max (FinitePlace.mk v x) 1
      ↔ x ∈ S.integer K := by
  refine ⟨fun h v hv ↦ ?_, mulHeight₁_eq_of_mem_integer S⟩
  rw [← FinitePlace.mk_apply_le_one_iff]
  have hone : ∀ w : HeightOneSpectrum (𝓞 K), (1 : ℝ) ≤ max (FinitePlace.mk w x) 1 :=
    fun w ↦ le_max_right _ _
  have hfin := bp131_hasFiniteMulSupport_max_mk_apply_one (K := K) hx
  have harch : (∏ w : InfinitePlace K, max (w x) 1 ^ w.mult) ≠ 0 :=
    (Finset.prod_pos fun w _ ↦ pow_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) _).ne'
  
  have hall : ∏ᶠ w : HeightOneSpectrum (𝓞 K), max (FinitePlace.mk w x) 1
      = ∏ᶠ w ∈ S, max (FinitePlace.mk w x) 1 := by
    rw [NumberField.mulHeight₁_eq] at h
    replace h := mul_left_cancel₀ harch h
    rw [← finprod_comp_equiv (FinitePlace.equivHeightOneSpectrum (K := K)).symm] at h
    simpa only [FinitePlace.equivHeightOneSpectrum_symm_apply, ← FinitePlace.mk_apply] using h
  
  have hsplit := finprod_mem_inter_mul_sdiff'
    (f := fun w : HeightOneSpectrum (𝓞 K) ↦ max (FinitePlace.mk w x) 1) (s := Set.univ) S
    (by rw [Set.univ_inter]; exact hfin)
  rw [Set.univ_inter, ← Set.compl_eq_univ_sdiff, finprod_mem_univ, hall] at hsplit
  have hSpos : (0 : ℝ) < ∏ᶠ w ∈ S, max (FinitePlace.mk w x) 1 :=
    lt_of_lt_of_le zero_lt_one (one_le_finprod fun w ↦ one_le_finprod fun _ ↦ hone w)
  have hcompl : ∏ᶠ w ∈ Sᶜ, max (FinitePlace.mk w x) 1 = 1 :=
    mul_left_cancel₀ hSpos.ne' (by rw [mul_one]; exact hsplit)
  
  have hsing := finprod_mem_inter_mul_sdiff'
    (f := fun w : HeightOneSpectrum (𝓞 K) ↦ max (FinitePlace.mk w x) 1) (s := Sᶜ) {v}
    (hfin.subset Set.inter_subset_right)
  rw [Set.inter_eq_self_of_subset_right (Set.singleton_subset_iff.mpr hv), finprod_mem_singleton,
    hcompl] at hsing
  have hrest : (1 : ℝ) ≤ ∏ᶠ w ∈ (Sᶜ \ {v} : Set (HeightOneSpectrum (𝓞 K))),
      max (FinitePlace.mk w x) 1 :=
    one_le_finprod fun w ↦ one_le_finprod fun _ ↦ hone w
  have key := mul_le_mul_of_nonneg_left hrest (le_trans zero_le_one (hone v))
  rw [mul_one, hsing] at key
  exact le_of_max_le_left key



 

namespace Units


 
theorem valuation_eq_one (v : HeightOneSpectrum (𝓞 K)) (u : (𝓞 K)ˣ) :
    v.valuation K ((u : 𝓞 K) : K) = 1 :=
  (FinitePlace.mk_apply_eq_one_iff v _).mp (FinitePlace.apply_units_eq_one (FinitePlace.mk v) u)

end Units


 
end NumberField
end
section BaysRootTmp_131_316
open NumberField
open Function Height IsDedekindDomain Module Real
variable {K : Type*} [Field K] [NumberField K]
theorem Set.mem_integer_empty_iff {x : K} :
    x ∈ (∅ : Set (HeightOneSpectrum (𝓞 K))).integer K ↔ ∃ a : 𝓞 K, algebraMap (𝓞 K) K a = x :=
  ⟨fun hx ↦ HeightOneSpectrum.mem_integers_of_valuation_le_one K x
      fun v ↦ hx v (Set.notMem_empty v),
    fun ⟨a, ha⟩ v _ ↦ ha ▸ v.valuation_le_one a⟩



 
end BaysRootTmp_131_316
section
open Function Height IsDedekindDomain Module Real
namespace NumberField
variable {K : Type*} [Field K] [NumberField K]

end NumberField
end
section BaysRootTmp_131_325
open NumberField
open Function Height IsDedekindDomain Module Real
variable {K : Type*} [Field K] [NumberField K]
theorem Set.mem_unit_empty_iff {x : Kˣ} :
    x ∈ (∅ : Set (HeightOneSpectrum (𝓞 K))).unit K ↔ ∃ u : (𝓞 K)ˣ, ((u : 𝓞 K) : K) = (x : K) := by
  constructor
  · intro hx
    obtain ⟨a, ha⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K (x : K)
      fun v ↦ (hx v (Set.notMem_empty v)).le
    obtain ⟨b, hb⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K ((x⁻¹ : Kˣ) : K)
      fun v ↦ ((inv_mem hx) v (Set.notMem_empty v)).le
    have hab : a * b = 1 := by
      apply FaithfulSMul.algebraMap_injective (𝓞 K) K
      rw [map_mul, ha, hb, map_one, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    exact ⟨⟨a, b, hab, by rw [mul_comm]; exact hab⟩, ha⟩
  · rintro ⟨u, hu⟩ v -
    rw [← hu]
    exact Units.valuation_eq_one v u



 

end BaysRootTmp_131_325
section
open Function Height IsDedekindDomain Module Real
namespace NumberField
variable {K : Type*} [Field K] [NumberField K]

namespace FinitePlace




 
theorem finprod_apply_ratCast {q : ℚ} (hq : q ≠ 0) :
    ∏ᶠ w : FinitePlace K, w (q : K) = (|(q : ℝ)| ^ finrank ℚ K)⁻¹ := by
  have hK : ((q : ℚ) : K) ≠ 0 := by
    simpa using hq
  rw [prod_eq_inv_abs_norm hK, show ((q : ℚ) : K) = algebraMap ℚ K q from rfl,
    Algebra.norm_algebraMap]
  push_cast [abs_pow]
  ring

end FinitePlace



 

section Examples

variable {K : Type*} [Field K] [NumberField K]



 
example (u : (𝓞 K)ˣ) :
    mulHeight₁ ((u : 𝓞 K) : K)
      = ∏ w : InfinitePlace K, max (w ((u : 𝓞 K) : K)) 1 ^ w.mult := by
  rw [mulHeight₁_eq_of_mem_integer (∅ : Set (HeightOneSpectrum (𝓞 K)))
    fun v _ ↦ (Units.valuation_eq_one v u).le, finprod_mem_empty, mul_one]



 
example (u : (𝓞 K)ˣ) (hu : ((u : 𝓞 K) : K) ≠ 0) :
    Units.mk0 _ hu ∈ (∅ : Set (HeightOneSpectrum (𝓞 K))).unit K :=
  Set.mem_unit_empty_iff.mpr ⟨u, rfl⟩




 
example : ∏ᶠ w : FinitePlace K, w ((2 : ℚ) : K) = ((2 : ℝ) ^ finrank ℚ K)⁻¹ := by
  rw [FinitePlace.finprod_apply_ratCast (K := K) (by norm_num : (2 : ℚ) ≠ 0)]
  norm_num





 
example : mulHeight₁ (((1 : ℚ) / 2 : ℚ) : K)
    ≠ ∏ w : InfinitePlace K, max (w (((1 : ℚ) / 2 : ℚ) : K)) 1 ^ w.mult := by
  have hd : 0 < finrank ℚ K := Module.finrank_pos
  have h2 : ((2 : ℚ) : K) ∈ (∅ : Set (HeightOneSpectrum (𝓞 K))).integer K := by
    have he : ((2 : ℚ) : K) = algebraMap (𝓞 K) K (2 : 𝓞 K) := by rw [map_ofNat]; push_cast; ring
    rw [he]
    exact Subalgebra.algebraMap_mem _ _
  have hhalf : ∀ w : InfinitePlace K, max (w (((1 : ℚ) / 2 : ℚ) : K)) 1 = 1 := fun w ↦ by
    rw [InfinitePlace.map_ratCast, ← Rat.norm_cast_real]
    push_cast
    rw [Real.norm_eq_abs]
    norm_num
  have htwo : ∀ w : InfinitePlace K, max (w (((2 : ℚ) : K))) 1 = 2 := fun w ↦ by
    rw [InfinitePlace.map_ratCast, ← Rat.norm_cast_real]
    push_cast
    rw [Real.norm_eq_abs]
    norm_num
  have hrhs : (∏ w : InfinitePlace K, max (w (((1 : ℚ) / 2 : ℚ) : K)) 1 ^ w.mult) = 1 :=
    Finset.prod_eq_one fun w _ ↦ by rw [hhalf w, one_pow]
  have hlhs : mulHeight₁ (((1 : ℚ) / 2 : ℚ) : K) = 2 ^ finrank ℚ K := by
    rw [show (((1 : ℚ) / 2 : ℚ) : K) = (((2 : ℚ) : K))⁻¹ by push_cast; ring, mulHeight₁_inv,
      mulHeight₁_eq_of_mem_integer _ h2, finprod_mem_empty, mul_one]
    calc (∏ w : InfinitePlace K, max (w (((2 : ℚ) : K))) 1 ^ w.mult)
        = ∏ w : InfinitePlace K, (2 : ℝ) ^ w.mult :=
          Finset.prod_congr rfl fun w _ ↦ by rw [htwo w]
      _ = 2 ^ ∑ w : InfinitePlace K, w.mult := Finset.prod_pow_eq_pow_sum _ _ _
      _ = 2 ^ finrank ℚ K := by rw [← totalWeight_eq_sum_mult, totalWeight_eq_finrank]
  rw [hlhs, hrhs]
  exact (one_lt_pow₀ (one_lt_two (α := ℝ)) hd.ne').ne'

end Examples

end NumberField
end
end BaysSec_131

section BaysSec_132




 
















































 

public section

open MeasureTheory Measure Set ENNReal
open scoped Real

 
 noncomputable def gaussPi {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-π * ∑ i, (x i) ^ 2))


theorem measurable_gaussPi {ι : Type*} [Fintype ι] : Measurable (gaussPi : (ι → ℝ) → ℝ≥0∞) := by
  unfold gaussPi; fun_prop

theorem gaussPi_le_one {ι : Type*} [Fintype ι] (x : ι → ℝ) : gaussPi x ≤ 1 := by
  rw [gaussPi, ← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.exp_le_one_iff]
  have h : (0 : ℝ) ≤ ∑ i, (x i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  nlinarith [Real.pi_pos]

theorem gaussPi_neg {ι : Type*} [Fintype ι] (x : ι → ℝ) : gaussPi (-x) = gaussPi x := by
  have h : ∑ i, ((-x) i) ^ 2 = ∑ i, (x i) ^ 2 := Finset.sum_congr rfl fun i _ => by simp
  rw [gaussPi, gaussPi, h]

theorem gaussPi_eq_gaussDensity {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    gaussPi x = gaussDensity (WithLp.toLp 2 x : EuclideanSpace ℝ ι) := by
  rw [gaussPi, gaussDensity_def, EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp

 
theorem logConcave_gaussPi {ι : Type*} [Fintype ι] : LogConcave (gaussPi : (ι → ℝ) → ℝ≥0∞) := by
  intro a b ha hb hab x y
  have hkey : ∑ i, ((a • x + b • y) i) ^ 2 ≤ a * ∑ i, (x i) ^ 2 + b * ∑ i, (y i) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [sq_nonneg (x i - y i), mul_nonneg ha.le hb.le]
  rw [gaussPi, gaussPi, gaussPi, ENNReal.ofReal_rpow_of_pos (Real.exp_pos _),
    ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add, Real.exp_le_exp]
  nlinarith [Real.pi_pos]

 
 noncomputable def ballRadius (n : ℕ) : ℝ := unitVolumeRadius (EuclideanSpace ℝ (Fin n))

theorem ballRadius_pos (n : ℕ) : 0 < ballRadius n := unitVolumeRadius_pos

theorem volume_ball_euclideanSpace_congr {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) :
    volume (Metric.ball (0 : EuclideanSpace ℝ α) 1)
      = volume (Metric.ball (0 : EuclideanSpace ℝ β) 1) := by
  let f : EuclideanSpace ℝ α ≃ₗᵢ[ℝ] EuclideanSpace ℝ β :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
  have hpre : f ⁻¹' (Metric.ball (0 : EuclideanSpace ℝ β) 1)
      = Metric.ball (0 : EuclideanSpace ℝ α) 1 := by
    ext x
    simp [Metric.mem_ball, dist_zero_right]
  rw [← hpre, f.measurePreserving.measure_preimage measurableSet_ball.nullMeasurableSet]

theorem unitVolumeRadius_euclideanSpace (α : Type*) [Fintype α] :
    unitVolumeRadius (EuclideanSpace ℝ α) = ballRadius (Fintype.card α) := by
  rw [ballRadius, unitVolumeRadius, unitVolumeRadius,
    volume_ball_euclideanSpace_congr (Fintype.equivFin α)]
  simp

 
theorem hasSliceBound_ballPi (α : Type*) [Fintype α] :
    HasSliceBound (volume : Measure (α → ℝ)) gaussPi
      {y : α → ℝ | ∑ j, (y j) ^ 2 ≤ ballRadius (Fintype.card α) ^ 2} := by
  have h := HasSliceBound.of_measurePreserving (WithLp.linearEquiv 2 ℝ (α → ℝ)).symm
    (PiLp.volume_preserving_toLp α) (PiLp.volume_preserving_ofLp α).measurable
    measurable_gaussDensity measurableSet_closedBall
    (hasSliceBound_unitVolumeBall (E := EuclideanSpace ℝ α))
  have hdens : (fun x : α → ℝ =>
      gaussDensity ((WithLp.linearEquiv 2 ℝ (α → ℝ)).symm x)) = gaussPi :=
    funext fun x => (gaussPi_eq_gaussDensity x).symm
  have hset : (WithLp.linearEquiv 2 ℝ (α → ℝ)).symm ⁻¹'
      Metric.closedBall (0 : EuclideanSpace ℝ α) (unitVolumeRadius (EuclideanSpace ℝ α))
      = {y : α → ℝ | ∑ j, (y j) ^ 2 ≤ ballRadius (Fintype.card α) ^ 2} := by
    ext y
    rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq,
      unitVolumeRadius_euclideanSpace,
      Real.sqrt_le_left (unitVolumeRadius_euclideanSpace α ▸
        (unitVolumeRadius_pos (E := EuclideanSpace ℝ α)).le)]
    simp
  rw [hdens, hset] at h
  exact h

theorem hasSliceBound_univ_of_le_one {E : Type*} [MeasurableSpace E] [AddCommGroup E] [Module ℝ E]
    {μ : Measure E} {g : E → ℝ≥0∞} (hg : ∀ x, g x ≤ 1) {Q : Set E} (hQ : ∀ x, x ∈ Q) :
    HasSliceBound μ g Q := by
  intro A _ _ _
  calc ∫⁻ x in A, g x ∂μ ≤ ∫⁻ _ in A, (1 : ℝ≥0∞) ∂μ := lintegral_mono fun x => hg x
    _ = μ A := setLIntegral_one A
    _ = μ (A ∩ Q) := by rw [Set.inter_eq_self_of_subset_left fun x _ => hQ x]

theorem convex_setOf_sum_sq_le {ι S : Type*} [Fintype S] (f : S → ι) (c : ℝ) :
    Convex ℝ {x : ι → ℝ | ∑ j : S, (x (f j)) ^ 2 ≤ c} := by
  intro x hx y hy a b ha hb hab
  have hpt : ∑ j : S, ((a • x + b • y) (f j)) ^ 2
      ≤ a * ∑ j : S, (x (f j)) ^ 2 + b * ∑ j : S, (y (f j)) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [sq_nonneg (x (f j) - y (f j)), mul_nonneg ha hb]
  calc ∑ j : S, ((a • x + b • y) (f j)) ^ 2
      ≤ a * ∑ j : S, (x (f j)) ^ 2 + b * ∑ j : S, (y (f j)) ^ 2 := hpt
    _ ≤ a * c + b * c := by gcongr <;> [exact hx; exact hy]
    _ = c := by rw [← add_mul, hab, one_mul]

theorem measurableSet_setOf_sum_sq_le {ι S : Type*} [Fintype S] (f : S → ι) (c : ℝ) :
    MeasurableSet {x : ι → ℝ | ∑ j : S, (x (f j)) ^ 2 ≤ c} :=
  measurableSet_le (by fun_prop) measurable_const

theorem neg_mem_setOf_sum_sq_le {ι S : Type*} [Fintype S] (f : S → ι) (c : ℝ)
    {x : ι → ℝ} (hx : x ∈ {x : ι → ℝ | ∑ j : S, (x (f j)) ^ 2 ≤ c}) :
    -x ∈ {x : ι → ℝ | ∑ j : S, (x (f j)) ^ 2 ≤ c} := by
  have h : ∑ j : S, ((-x) (f j)) ^ 2 = ∑ j : S, (x (f j)) ^ 2 :=
    Finset.sum_congr rfl fun j _ => by simp
  change ∑ j : S, ((-x) (f j)) ^ 2 ≤ c
  rw [h]; exact hx


 
 def prodBallPi {ι κ : Type*} [Fintype ι] [DecidableEq κ] (blk : ι → κ) :
    Set (ι → ℝ) :=
  {x | ∀ k : κ, ∑ j : {j : ι // blk j = k}, (x j) ^ 2
    ≤ ballRadius (Fintype.card {j : ι // blk j = k}) ^ 2}

theorem prodBallPi_eq_iInter {ι κ : Type*} [Fintype ι] [DecidableEq κ] (blk : ι → κ) :
    prodBallPi blk = ⋂ k : κ, {x : ι → ℝ | ∑ j : {j : ι // blk j = k}, (x (Subtype.val j)) ^ 2
      ≤ ballRadius (Fintype.card {j : ι // blk j = k}) ^ 2} := by
  ext x; simp [prodBallPi]

theorem measurableSet_prodBallPi {ι κ : Type*} [Fintype ι] [DecidableEq κ] [Countable κ]
    (blk : ι → κ) : MeasurableSet (prodBallPi blk) := by
  rw [prodBallPi_eq_iInter]
  exact MeasurableSet.iInter fun k => measurableSet_setOf_sum_sq_le _ _

theorem convex_prodBallPi {ι κ : Type*} [Fintype ι] [DecidableEq κ] (blk : ι → κ) :
    Convex ℝ (prodBallPi blk) := by
  rw [prodBallPi_eq_iInter]
  exact convex_iInter fun k => convex_setOf_sum_sq_le _ _

theorem neg_mem_prodBallPi {ι κ : Type*} [Fintype ι] [DecidableEq κ] (blk : ι → κ)
    {x : ι → ℝ} (hx : x ∈ prodBallPi blk) :
    -x ∈ prodBallPi blk := by
  rw [prodBallPi_eq_iInter] at hx ⊢
  simp only [Set.mem_iInter] at hx ⊢
  exact fun k => neg_mem_setOf_sum_sq_le _ _ (hx k)

 
theorem hasPrekopaLeindler_euclideanSpace' (α : Type*) [Fintype α] :
    HasPrekopaLeindler (volume : Measure (EuclideanSpace ℝ α)) := by
  let f : EuclideanSpace ℝ α ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Fintype.card α)) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Fintype.equivFin α)
  exact HasPrekopaLeindler.of_measurePreserving f.toLinearEquiv f.measurePreserving
    f.symm.continuous.measurable (hasPrekopaLeindler_euclideanSpace _)

 
theorem hasPrekopaLeindler_pi' (α : Type*) [Fintype α] :
    HasPrekopaLeindler (volume : Measure (α → ℝ)) :=
  HasPrekopaLeindler.of_measurePreserving (WithLp.linearEquiv 2 ℝ (α → ℝ)).symm
    (PiLp.volume_preserving_toLp α) (PiLp.volume_preserving_ofLp α).measurable
    (hasPrekopaLeindler_euclideanSpace' α)

 
theorem hasPrekopaLeindler_innerProductSpace {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    HasPrekopaLeindler (volume : Measure E) := by
  let f : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := (stdOrthonormalBasis ℝ E).repr
  exact HasPrekopaLeindler.of_measurePreserving f.toLinearEquiv f.measurePreserving
    f.symm.continuous.measurable (hasPrekopaLeindler_euclideanSpace _)

private theorem bp132_hasSliceBound_prodBallPi_aux.{u} {κ : Type*} [DecidableEq κ] [Countable κ]
    (n : ℕ) :
    ∀ (α : Type u) [Fintype α] (blk : α → κ),
      Fintype.card α ≤ n →
      HasSliceBound (volume : Measure (α → ℝ)) gaussPi (prodBallPi blk) := by
  have hempty : ∀ (α : Type u) [Fintype α] (blk : α → κ), IsEmpty α →
      HasSliceBound (volume : Measure (α → ℝ)) gaussPi (prodBallPi blk) := by
    intro α _ blk hα
    refine hasSliceBound_univ_of_le_one gaussPi_le_one fun x k => ?_
    have h : (Finset.univ : Finset {j : α // blk j = k}) = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun j _ => hα.elim j.1
    change ∑ j : {j : α // blk j = k}, (x j) ^ 2 ≤ _
    rw [h, Finset.sum_empty]
    exact sq_nonneg _
  induction n with
  | zero =>
    intro α _ blk hcard
    exact hempty α blk (Fintype.card_eq_zero_iff.mp (Nat.le_zero.mp hcard))
  | succ n ih =>
    intro α _ blk hcard
    rcases isEmpty_or_nonempty α with hα | hα
    · exact hempty α blk hα
    obtain ⟨j₀⟩ := hα
    have hcards : 0 < Fintype.card {j : α // blk j = blk j₀} :=
      Fintype.card_pos_iff.mpr ⟨⟨j₀, rfl⟩⟩
    have hcardt : Fintype.card {j : α // ¬ (blk j = blk j₀)} ≤ n := by
      have h := Fintype.card_subtype_compl (fun j : α => blk j = blk j₀)
      omega
    let L : (α → ℝ) ≃ₗ[ℝ]
        (({j : α // blk j = blk j₀} → ℝ) × ({j : α // ¬ (blk j = blk j₀)} → ℝ)) :=
      { Equiv.piEquivPiSubtypeProd (fun j : α => blk j = blk j₀) (fun _ => ℝ) with
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let blkt : {j : α // ¬ (blk j = blk j₀)} → κ := fun j => blk j.val
    have hMP : MeasurePreserving L (volume : Measure (α → ℝ))
        (volume : Measure ((({j : α // blk j = blk j₀}) → ℝ)
          × (({j : α // ¬ (blk j = blk j₀)}) → ℝ))) := by
      rw [Measure.volume_eq_prod]
      exact measurePreserving_piEquivPiSubtypeProd (fun _ : α => (volume : Measure ℝ))
        (fun j : α => blk j = blk j₀)
    have hsymm : Measurable L.symm :=
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : α => ℝ)
        (fun j : α => blk j = blk j₀)).symm.measurable
    have hprod : HasSliceBound (volume : Measure ((({j : α // blk j = blk j₀}) → ℝ)
        × (({j : α // ¬ (blk j = blk j₀)}) → ℝ)))
        (fun q => gaussPi q.1 * gaussPi q.2)
        ({y : {j : α // blk j = blk j₀} → ℝ |
            ∑ j, (y j) ^ 2 ≤ ballRadius (Fintype.card {j : α // blk j = blk j₀}) ^ 2}
          ×ˢ prodBallPi blkt) := by
      rw [Measure.volume_eq_prod]
      exact HasSliceBound.prod measurable_gaussPi gaussPi_neg logConcave_gaussPi
        measurable_gaussPi (measurableSet_prodBallPi blkt) (convex_prodBallPi blkt)
        (fun _ hz => neg_mem_prodBallPi blkt hz)
        (hasPrekopaLeindler_pi' _) (hasPrekopaLeindler_pi' _)
        (hasSliceBound_ballPi _) (ih _ blkt hcardt)
    have hdens : (fun x : α → ℝ => gaussPi (L x).1 * gaussPi (L x).2) = gaussPi := by
      funext x
      have h1 : ∑ j : {j : α // blk j = blk j₀}, ((L x).1 j) ^ 2
          = ∑ j : {j : α // blk j = blk j₀}, (x j.val) ^ 2 := rfl
      have h2 : ∑ j : {j : α // ¬ (blk j = blk j₀)}, ((L x).2 j) ^ 2
          = ∑ j : {j : α // ¬ (blk j = blk j₀)}, (x j.val) ^ 2 := rfl
      have hsum : ∑ i, (x i) ^ 2
          = (∑ j : {j : α // blk j = blk j₀}, (x j.val) ^ 2)
            + ∑ j : {j : α // ¬ (blk j = blk j₀)}, (x j.val) ^ 2 :=
        (Fintype.sum_subtype_add_sum_subtype _ _).symm
      rw [gaussPi, gaussPi, gaussPi, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
        h1, h2, hsum]
      congr 2
      ring
    have hiff : ∀ (x : α → ℝ) (k : κ), k ≠ blk j₀ →
        ((∑ j : {j : {j : α // ¬ (blk j = blk j₀)} // blkt j = k}, (x j.1.1) ^ 2
            ≤ ballRadius (Fintype.card {j : {j : α // ¬ (blk j = blk j₀)} // blkt j = k}) ^ 2)
          ↔ (∑ j : {j : α // blk j = k}, (x j.1) ^ 2
            ≤ ballRadius (Fintype.card {j : α // blk j = k}) ^ 2)) := by
      intro x k hk
      let e : {j : {j : α // ¬ (blk j = blk j₀)} // blkt j = k} ≃ {j : α // blk j = k} :=
        { toFun := fun j => ⟨j.1.1, j.2⟩
          invFun := fun j => ⟨⟨j.1, fun hcon => hk (by rw [← j.2, hcon])⟩, j.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Fintype.sum_equiv e (fun j => (x j.1.1) ^ 2) (fun j => (x j.1) ^ 2)
        (fun _ => rfl), Fintype.card_congr e]
    have hset : (L : (α → ℝ) → _) ⁻¹' ({y : {j : α // blk j = blk j₀} → ℝ |
          ∑ j, (y j) ^ 2 ≤ ballRadius (Fintype.card {j : α // blk j = blk j₀}) ^ 2}
        ×ˢ prodBallPi blkt) = prodBallPi blk := by
      ext x
      constructor
      · rintro ⟨h1, h2⟩ k
        by_cases hk : k = blk j₀
        · subst hk; exact h1
        · exact (hiff x k hk).mp (h2 k)
      · intro h
        exact ⟨h (blk j₀), fun k => by
          by_cases hk : k = blk j₀
          · subst hk
            have hz : (Finset.univ :
                Finset {j : {j : α // ¬ (blk j = blk j₀)} // blkt j = blk j₀}) = ∅ :=
              Finset.eq_empty_iff_forall_notMem.mpr fun j _ => j.1.2 j.2
            change ∑ j : {j : {j : α // ¬ (blk j = blk j₀)} // blkt j = blk j₀},
              ((L x).2 j) ^ 2 ≤ _
            rw [hz, Finset.sum_empty]
            exact sq_nonneg _
          · exact (hiff x k hk).mpr (h k)⟩
    have hmeasg : Measurable (fun q : (({j : α // blk j = blk j₀}) → ℝ)
        × (({j : α // ¬ (blk j = blk j₀)}) → ℝ) => gaussPi q.1 * gaussPi q.2) :=
      (measurable_gaussPi.comp measurable_fst).mul (measurable_gaussPi.comp measurable_snd)
    have hfin := HasSliceBound.of_measurePreserving L hMP hsymm hmeasg
      ((measurableSet_setOf_sum_sq_le (fun j : {j : α // blk j = blk j₀} => j) _).prod
        (measurableSet_prodBallPi blkt)) hprod
    rw [hdens, hset] at hfin
    exact hfin


 
theorem hasSliceBound_prodBallPi {ι κ : Type*} [Fintype ι] [DecidableEq κ] [Countable κ]
    (blk : ι → κ) :
    HasSliceBound (volume : Measure (ι → ℝ)) gaussPi (prodBallPi blk) :=
  bp132_hasSliceBound_prodBallPi_aux (Fintype.card ι) ι blk le_rfl

 
 def prodBall {ι κ : Type*} [Fintype ι] [DecidableEq κ] (blk : ι → κ) :
    Set (EuclideanSpace ℝ ι) :=
  {x | ∀ k : κ, ∑ j : {j : ι // blk j = k}, (x j) ^ 2
    ≤ ballRadius (Fintype.card {j : ι // blk j = k}) ^ 2}

theorem prodBall_eq_preimage {ι κ : Type*} [Fintype ι] [DecidableEq κ] (blk : ι → κ) :
    prodBall blk = (WithLp.linearEquiv 2 ℝ (ι → ℝ)) ⁻¹' prodBallPi blk := rfl

theorem measurableSet_prodBall {ι κ : Type*} [Fintype ι] [DecidableEq κ] [Countable κ]
    (blk : ι → κ) : MeasurableSet (prodBall blk) := by
  rw [prodBall_eq_preimage]
  exact (PiLp.volume_preserving_ofLp ι).measurable (measurableSet_prodBallPi blk)

theorem convex_prodBall {ι κ : Type*} [Fintype ι] [DecidableEq κ] (blk : ι → κ) :
    Convex ℝ (prodBall blk) := by
  rw [prodBall_eq_preimage]
  exact (convex_prodBallPi blk).linear_preimage
    (WithLp.linearEquiv 2 ℝ (ι → ℝ) : EuclideanSpace ℝ ι →ₗ[ℝ] (ι → ℝ))

theorem neg_mem_prodBall {ι κ : Type*} [Fintype ι] [DecidableEq κ] (blk : ι → κ)
    {x : EuclideanSpace ℝ ι} (hx : x ∈ prodBall blk) : -x ∈ prodBall blk := by
  rw [prodBall_eq_preimage] at hx ⊢
  have hneg : (WithLp.linearEquiv 2 ℝ (ι → ℝ)) (-x) = -((WithLp.linearEquiv 2 ℝ (ι → ℝ)) x) :=
    map_neg _ _
  simpa [Set.mem_preimage, hneg] using neg_mem_prodBallPi blk hx

 
theorem hasSliceBound_prodBall {ι κ : Type*} [Fintype ι] [DecidableEq κ] [Countable κ]
    (blk : ι → κ) :
    HasSliceBound (volume : Measure (EuclideanSpace ℝ ι)) gaussDensity (prodBall blk) := by
  have h := HasSliceBound.of_measurePreserving (WithLp.linearEquiv 2 ℝ (ι → ℝ))
    (PiLp.volume_preserving_ofLp ι) (PiLp.volume_preserving_toLp ι).measurable
    measurable_gaussPi (measurableSet_prodBallPi blk) (hasSliceBound_prodBallPi blk)
  have hdens : (fun x : EuclideanSpace ℝ ι =>
      gaussPi ((WithLp.linearEquiv 2 ℝ (ι → ℝ)) x)) = gaussDensity := by
    funext x
    rw [gaussPi_eq_gaussDensity]
    rfl
  have hset : (WithLp.linearEquiv 2 ℝ (ι → ℝ)) ⁻¹' prodBallPi blk = prodBall blk := rfl
  rw [hdens, hset] at h
  exact h
end
end BaysSec_132

section BaysSec_133




 













































































 

 public section

noncomputable section

open Finset

open scoped ENNReal

namespace MvPolynomial

 

 
theorem prod_X_pow_eq_monomial_finset_sum {σ α R : Type*} [CommSemiring R] (s : Finset α)
    (f : α → σ) (j : α → ℕ) :
    ∏ a ∈ s, (X (f a) : MvPolynomial σ R) ^ j a
      = monomial (∑ a ∈ s, Finsupp.single (f a) (j a)) 1 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, X_pow_eq_monomial,
        monomial_mul_monomial, one_mul]


 
def orderIdeal (R : Type*) [CommRing R] {σ : Type*} (w : σ → ℝ≥0∞) (c : ℝ≥0∞) :
    Ideal (MvPolynomial σ R) :=
  { carrier := {Q | c ≤ weightedOrder w Q}
  , add_mem' := fun {P Q} hP hQ ↦
      le_trans (le_min (hP : c ≤ weightedOrder w P) (hQ : c ≤ weightedOrder w Q))
        (le_weightedOrder_add w P Q)
  , zero_mem' := by simp
  , smul_mem' := fun a {Q} hQ ↦ by
      have h1 : c ≤ weightedOrder w (a * Q) :=
        le_trans (hQ : c ≤ weightedOrder w Q) (le_trans le_add_self (add_le_weightedOrder_mul w a Q))
      simpa [smul_eq_mul] using h1 }

@[simp]
theorem mem_orderIdeal {R : Type*} [CommRing R] {σ : Type*} {w : σ → ℝ≥0∞} {c : ℝ≥0∞}
    {Q : MvPolynomial σ R} : Q ∈ orderIdeal R w c ↔ c ≤ weightedOrder w Q := Iff.rfl

variable {K : Type*} [Field K] {κ ι : Type*}

 

section MonExp

variable [Fintype κ]

theorem prod_X_pow_blockDiag (i₀ : κ → ι) (j : κ → ℕ) :
    ∏ h, (X (h, i₀ h) : MvPolynomial (κ × ι) K) ^ j h
      = monomial (∑ h, Finsupp.single ((h, i₀ h) : κ × ι) (j h)) 1 :=
  prod_X_pow_eq_monomial_finset_sum _ _ _

variable [DecidableEq ι]

theorem blockDiag_exp_apply (i₀ : κ → ι) (j : κ → ℕ) (h : κ) (i : ι) :
    (∑ h', Finsupp.single ((h', i₀ h') : κ × ι) (j h')) (h, i) = if i = i₀ h then j h else 0 := by
  classical
  rw [Finset.sum_apply',
    Finset.sum_eq_single_of_mem h (Finset.mem_univ h)
      (fun h' _ hne ↦ by simp [Prod.mk.injEq, hne]),
    Finsupp.single_apply]
  by_cases hi : i = i₀ h
  · subst hi; simp
  · simp [Prod.mk.injEq, hi, Ne.symm hi]

end MonExp

 

section Weight

variable [Fintype κ] [DecidableEq ι]


 
def formWeight (i₀ : κ → ι) (d : κ → ℝ) : κ × ι → ℝ≥0∞ :=
  fun p ↦ if p.2 = i₀ p.1 then ENNReal.ofReal (d p.1)⁻¹ else 0

variable [Finite ι]

theorem weight_formWeight {d : κ → ℝ} (hd : ∀ h, 0 ≤ d h) (i₀ : κ → ι) (ν : κ × ι →₀ ℕ) :
    Finsupp.weight (formWeight i₀ d) ν
      = ENNReal.ofReal (∑ h, (ν (h, i₀ h) : ℝ) / d h) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_prod_type,
    ENNReal.ofReal_sum_of_nonneg fun h _ ↦ div_nonneg (Nat.cast_nonneg _) (hd h)]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [Finset.sum_eq_single_of_mem (i₀ h) (Finset.mem_univ _)
      (fun i _ hi ↦ by simp [formWeight, hi])]
  simp only [formWeight, ite_true]
  rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    div_eq_mul_inv]

theorem weight_blockDiag_exp {d : κ → ℝ} (hd : ∀ h, 0 ≤ d h) (i₀ : κ → ι) (j : κ → ℕ) :
    Finsupp.weight (formWeight i₀ d) (∑ h, Finsupp.single ((h, i₀ h) : κ × ι) (j h))
      = ENNReal.ofReal (∑ h, (j h : ℝ) / d h) := by
  rw [weight_formWeight hd]
  refine congrArg _ (Finset.sum_congr rfl fun h _ ↦ ?_)
  rw [blockDiag_exp_apply]
  simp

end Weight

 

section Ideals

variable [Fintype κ] [DecidableEq ι]

 
def monIdeal (t : ℝ) (d : κ → ℝ) (i₀ : κ → ι) : Ideal (MvPolynomial (κ × ι) K) :=
  Ideal.span {p | ∃ j : κ → ℕ, t ≤ ∑ h, (j h : ℝ) / d h ∧
    p = ∏ h, (X (h, i₀ h) : MvPolynomial (κ × ι) K) ^ j h}

variable [Finite ι]

 
theorem mem_monIdeal_iff {d : κ → ℝ} (hd : ∀ h, 0 ≤ d h) (i₀ : κ → ι) (t : ℝ)
    (Q : MvPolynomial (κ × ι) K) :
    Q ∈ monIdeal t d i₀ ↔ ENNReal.ofReal t ≤ weightedOrder (formWeight i₀ d) Q := by
  classical
  constructor
  · intro hQ
    refine (Ideal.span_le.mpr ?_ : monIdeal t d i₀ ≤ orderIdeal K (formWeight i₀ d) _) hQ
    rintro p ⟨j, hj, rfl⟩
    rw [SetLike.mem_coe, mem_orderIdeal, prod_X_pow_blockDiag,
      weightedOrder_monomial (one_ne_zero), weight_blockDiag_exp hd]
    exact ENNReal.ofReal_le_ofReal hj
  · intro hQ
    rw [Q.as_sum]
    refine Ideal.sum_mem _ fun ν hν ↦ ?_
    have hle : (∑ h, Finsupp.single ((h, i₀ h) : κ × ι) (ν (h, i₀ h))) ≤ ν := by
      intro p
      obtain ⟨h, i⟩ := p
      rw [blockDiag_exp_apply]
      by_cases hi : i = i₀ h
      · subst hi; simp
      · simp [hi]
    have hsplit : monomial ν (Q.coeff ν)
        = monomial (ν - ∑ h, Finsupp.single ((h, i₀ h) : κ × ι) (ν (h, i₀ h))) (Q.coeff ν)
          * ∏ h, (X (h, i₀ h) : MvPolynomial (κ × ι) K) ^ ν (h, i₀ h) := by
      rw [prod_X_pow_blockDiag, monomial_mul_monomial, mul_one, tsub_add_cancel_of_le hle]
    rw [hsplit]
    refine Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨fun h ↦ ν (h, i₀ h), ?_, rfl⟩)
    have hw := le_trans hQ (weightedOrder_le_of_coeff_ne_zero
      (w := formWeight i₀ d) (mem_support_iff.mp hν))
    rw [weight_formWeight hd] at hw
    exact (ENNReal.ofReal_le_ofReal_iff
      (Finset.sum_nonneg fun h _ ↦ div_nonneg (Nat.cast_nonneg _) (hd h))).mp hw

end Ideals

 

section Subst

variable [Fintype ι] [DecidableEq ι]

 
def blockForm (M : κ → ι → K) (h : κ) : MvPolynomial (κ × ι) K :=
  ∑ i, C (M h i) * X (h, i)

variable (i₀ : κ → ι) (M : κ → ι → K)


 
def substForm : MvPolynomial (κ × ι) K →ₐ[K] MvPolynomial (κ × ι) K :=
  aeval fun p : κ × ι ↦ if p.2 = i₀ p.1 then blockForm M p.1 else X p


 
def substFormInv : MvPolynomial (κ × ι) K →ₐ[K] MvPolynomial (κ × ι) K :=
  aeval fun p : κ × ι ↦ if p.2 = i₀ p.1 then
      C (M p.1 (i₀ p.1))⁻¹ *
        (X p - ∑ i ∈ univ.erase (i₀ p.1), C (M p.1 i) * X ((p.1, i) : κ × ι))
    else X p

@[simp]
theorem substForm_X_self (h : κ) : substForm i₀ M (X (h, i₀ h)) = blockForm M h := by
  simp [substForm]

theorem substForm_X_of_ne {h : κ} {i : ι} (hi : i ≠ i₀ h) :
    substForm i₀ M (X (h, i)) = X (h, i) := by
  simp [substForm, hi]

@[simp]
theorem substFormInv_X_self (h : κ) :
    substFormInv i₀ M (X (h, i₀ h))
      = C (M h (i₀ h))⁻¹ *
        (X (h, i₀ h) - ∑ i ∈ univ.erase (i₀ h), C (M h i) * X ((h, i) : κ × ι)) := by
  simp [substFormInv]

theorem substFormInv_X_of_ne {h : κ} {i : ι} (hi : i ≠ i₀ h) :
    substFormInv i₀ M (X (h, i)) = X (h, i) := by
  simp [substFormInv, hi]

variable {i₀ M}

theorem substForm_substFormInv (hM : ∀ h, M h (i₀ h) ≠ 0) (P : MvPolynomial (κ × ι) K) :
    substForm i₀ M (substFormInv i₀ M P) = P := by
  have key : (substForm i₀ M).comp (substFormInv i₀ M)
      = AlgHom.id K (MvPolynomial (κ × ι) K) := by
    refine MvPolynomial.algHom_ext fun p ↦ ?_
    obtain ⟨h, i⟩ := p
    rcases eq_or_ne i (i₀ h) with rfl | hi
    · rw [AlgHom.comp_apply, substFormInv_X_self, map_mul, MvPolynomial.algHom_C, map_sub,
        substForm_X_self, map_sum, AlgHom.id_apply]
      have hrest : ∑ i ∈ univ.erase (i₀ h), substForm i₀ M (C (M h i) * X ((h, i) : κ × ι))
          = ∑ i ∈ univ.erase (i₀ h), C (M h i) * X ((h, i) : κ × ι) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [map_mul, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq,
          substForm_X_of_ne i₀ M (Finset.mem_erase.mp hi).1]
      rw [MvPolynomial.algebraMap_eq, hrest, blockForm,
        ← Finset.sum_erase_add _ _ (Finset.mem_univ (i₀ h)), add_sub_cancel_left,
        ← mul_assoc, ← map_mul, inv_mul_cancel₀ (hM h), map_one, one_mul]
    · rw [AlgHom.comp_apply, substFormInv_X_of_ne i₀ M hi, substForm_X_of_ne i₀ M hi,
        AlgHom.id_apply]
  exact congrArg (fun f ↦ f P) key

theorem substFormInv_substForm (hM : ∀ h, M h (i₀ h) ≠ 0) (P : MvPolynomial (κ × ι) K) :
    substFormInv i₀ M (substForm i₀ M P) = P := by
  have key : (substFormInv i₀ M).comp (substForm i₀ M)
      = AlgHom.id K (MvPolynomial (κ × ι) K) := by
    refine MvPolynomial.algHom_ext fun p ↦ ?_
    obtain ⟨h, i⟩ := p
    rcases eq_or_ne i (i₀ h) with rfl | hi
    · rw [AlgHom.comp_apply, substForm_X_self, blockForm, map_sum, AlgHom.id_apply,
        ← Finset.sum_erase_add _ _ (Finset.mem_univ (i₀ h))]
      have hrest : ∑ i ∈ univ.erase (i₀ h), substFormInv i₀ M (C (M h i) * X ((h, i) : κ × ι))
          = ∑ i ∈ univ.erase (i₀ h), C (M h i) * X ((h, i) : κ × ι) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [map_mul, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq,
          substFormInv_X_of_ne i₀ M (Finset.mem_erase.mp hi).1]
      rw [hrest, map_mul, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq,
        substFormInv_X_self, ← mul_assoc, ← map_mul,
        mul_inv_cancel₀ (hM h), map_one, one_mul]
      ring
    · rw [AlgHom.comp_apply, substForm_X_of_ne i₀ M hi, substFormInv_X_of_ne i₀ M hi,
        AlgHom.id_apply]
  exact congrArg (fun f ↦ f P) key

theorem substForm_injective (hM : ∀ h, M h (i₀ h) ≠ 0) :
    Function.Injective (substForm i₀ M) :=
  Function.LeftInverse.injective (substFormInv_substForm hM)

theorem substFormInv_injective (hM : ∀ h, M h (i₀ h) ≠ 0) :
    Function.Injective (substFormInv i₀ M) :=
  Function.LeftInverse.injective (substForm_substFormInv hM)

variable [Fintype κ] in

 
def formIdeal (t : ℝ) (d : κ → ℝ) (M : κ → ι → K) : Ideal (MvPolynomial (κ × ι) K) :=
  Ideal.span {p | ∃ j : κ → ℕ, t ≤ ∑ h, (j h : ℝ) / d h ∧ p = ∏ h, blockForm M h ^ j h}

end Subst

 

section Index

variable [Fintype ι] [DecidableEq ι] [Fintype κ]

omit [Fintype κ] in
theorem substFormInv_blockForm {i₀ : κ → ι} {M : κ → ι → K} (hM : ∀ h, M h (i₀ h) ≠ 0) (h : κ) :
    substFormInv i₀ M (blockForm M h) = X (h, i₀ h) := by
  have := substFormInv_substForm hM (X ((h, i₀ h) : κ × ι))
  rwa [substForm_X_self] at this


 
theorem mem_formIdeal_iff {i₀ : κ → ι} {M : κ → ι → K} (hM : ∀ h, M h (i₀ h) ≠ 0) (t : ℝ)
    (d : κ → ℝ) (P : MvPolynomial (κ × ι) K) :
    P ∈ formIdeal t d M ↔ substFormInv i₀ M P ∈ monIdeal t d i₀ := by
  have hfwd : formIdeal t d M ≤ Ideal.comap (substFormInv i₀ M).toRingHom (monIdeal t d i₀) := by
    refine Ideal.span_le.mpr ?_
    rintro p ⟨j, hj, rfl⟩
    refine Ideal.mem_comap.mpr (Ideal.subset_span ⟨j, hj, ?_⟩)
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_prod]
    exact Finset.prod_congr rfl fun h _ ↦ by rw [map_pow, substFormInv_blockForm hM]
  have hbwd : monIdeal t d i₀ ≤ Ideal.comap (substForm i₀ M).toRingHom (formIdeal t d M) := by
    refine Ideal.span_le.mpr ?_
    rintro p ⟨j, hj, rfl⟩
    refine Ideal.mem_comap.mpr (Ideal.subset_span ⟨j, hj, ?_⟩)
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_prod]
    exact Finset.prod_congr rfl fun h _ ↦ by rw [map_pow, substForm_X_self]
  refine ⟨fun hP ↦ hfwd hP, fun hP ↦ ?_⟩
  have := hbwd hP
  rwa [Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    substForm_substFormInv hM] at this


 
def formIndex (d : κ → ℝ) (M : κ → ι → K) (P : MvPolynomial (κ × ι) K) : ℝ≥0∞ :=
  ⨆ t : ℝ, ⨆ _ : P ∈ formIdeal t d M, ENNReal.ofReal t



 
theorem formIndex_eq_weightedOrder {d : κ → ℝ} (hd : ∀ h, 0 ≤ d h) {i₀ : κ → ι} {M : κ → ι → K}
    (hM : ∀ h, M h (i₀ h) ≠ 0) (P : MvPolynomial (κ × ι) K) :
    formIndex d M P = weightedOrder (formWeight i₀ d) (substFormInv i₀ M P) := by
  have hmem : ∀ t : ℝ, P ∈ formIdeal t d M ↔
      ENNReal.ofReal t ≤ weightedOrder (formWeight i₀ d) (substFormInv i₀ M P) := fun t ↦ by
    rw [mem_formIdeal_iff hM, mem_monIdeal_iff hd]
  refine le_antisymm (iSup_le fun t ↦ iSup_le fun ht ↦ (hmem t).mp ht) (le_of_forall_lt ?_)
  intro c hc
  obtain ⟨c', hcc', hc'ω⟩ := exists_between hc
  have hc'top : c' ≠ ⊤ := ne_top_of_lt hc'ω
  have hc'eq : ENNReal.ofReal c'.toReal = c' := ENNReal.ofReal_toReal hc'top
  refine lt_of_lt_of_le hcc' ?_
  rw [← hc'eq]
  exact le_iSup_of_le c'.toReal
    (le_iSup_of_le ((hmem c'.toReal).mpr (by rw [hc'eq]; exact hc'ω.le)) le_rfl)

end Index

 

section MultiHom

variable [Fintype ι] [DecidableEq ι] [Finite κ] [DecidableEq κ]

omit [DecidableEq ι] [Finite κ] in
theorem isWeightedHomogeneous_blockForm (M : κ → ι → K) (h : κ) (i : ι) :
    IsWeightedHomogeneous (blockWeight κ ι) (blockForm M h) (blockWeight κ ι (h, i)) := by
  refine IsWeightedHomogeneous.sum _ _ _ fun i' _ ↦ ?_
  have hX := isWeightedHomogeneous_X K (blockWeight κ ι) ((h, i') : κ × ι)
  simpa [blockWeight] using hX.C_mul (M h i')

omit [DecidableEq ι] in
theorem isMultiHomogeneous_aeval {d : κ → ℕ} {g : κ × ι → MvPolynomial (κ × ι) K}
    (hg : ∀ p, IsWeightedHomogeneous (blockWeight κ ι) (g p) (blockWeight κ ι p))
    {P : MvPolynomial (κ × ι) K} (hP : IsMultiHomogeneous d P) :
    IsMultiHomogeneous d (aeval g P) := by
  rw [isMultiHomogeneous_iff] at hP ⊢
  exact IsWeightedHomogeneous.aeval hg hP

omit [DecidableEq κ] in
 
theorem IsMultiHomogeneous.substForm {d : κ → ℕ} {P : MvPolynomial (κ × ι) K}
    (hP : IsMultiHomogeneous d P) (i₀ : κ → ι) (M : κ → ι → K) :
    IsMultiHomogeneous d (MvPolynomial.substForm i₀ M P) := by
  classical
  refine isMultiHomogeneous_aeval (fun p ↦ ?_) hP
  obtain ⟨h, i⟩ := p
  by_cases hi : i = i₀ h
  · simpa [hi] using isWeightedHomogeneous_blockForm M h i
  · simpa [hi] using isWeightedHomogeneous_X K (blockWeight κ ι) ((h, i) : κ × ι)

omit [DecidableEq κ] in
 
theorem IsMultiHomogeneous.substFormInv {d : κ → ℕ} {P : MvPolynomial (κ × ι) K}
    (hP : IsMultiHomogeneous d P) (i₀ : κ → ι) (M : κ → ι → K) :
    IsMultiHomogeneous d (MvPolynomial.substFormInv i₀ M P) := by
  classical
  refine isMultiHomogeneous_aeval (fun p ↦ ?_) hP
  obtain ⟨h, i⟩ := p
  by_cases hi : i = i₀ h
  · have hsum : IsWeightedHomogeneous (blockWeight κ ι)
        (∑ i' ∈ univ.erase (i₀ h), C (M h i') * X ((h, i') : κ × ι))
        (blockWeight κ ι ((h, i) : κ × ι)) := by
      refine IsWeightedHomogeneous.sum _ _ _ fun i' _ ↦ ?_
      have hX := isWeightedHomogeneous_X K (blockWeight κ ι) ((h, i') : κ × ι)
      simpa [blockWeight] using hX.C_mul (M h i')
    have hX := isWeightedHomogeneous_X K (blockWeight κ ι) ((h, i) : κ × ι)
    have hsub := (hX.sub hsum).C_mul (M h (i₀ h))⁻¹
    simpa [hi] using hsub
  · simpa [hi] using isWeightedHomogeneous_X K (blockWeight κ ι) ((h, i) : κ × ι)

end MultiHom

 

section Valuation

variable [Fintype ι] [DecidableEq ι] [Fintype κ] {d : κ → ℝ} {M : κ → ι → K}

omit [Fintype ι] [DecidableEq ι] [Fintype κ] in
theorem exists_forall_apply_ne_zero (hM : ∀ h, M h ≠ 0) : ∃ i₀ : κ → ι, ∀ h, M h (i₀ h) ≠ 0 := by
  have hex : ∀ h, ∃ i, M h i ≠ 0 := fun h ↦ Function.ne_iff.mp (hM h)
  choose i₀ hi₀ using hex
  exact ⟨i₀, hi₀⟩

omit [Fintype ι] [Fintype κ] in
theorem formWeight_ne_top (i₀ : κ → ι) (dd : κ → ℝ) (p : κ × ι) : formWeight i₀ dd p ≠ ⊤ := by
  simp only [formWeight]
  split <;> simp

 
theorem formIndex_le (hd : ∀ h, 0 ≤ d h) {i₀ : κ → ι} (hM : ∀ h, M h (i₀ h) ≠ 0)
    {P : MvPolynomial (κ × ι) K} {ν : κ × ι →₀ ℕ} (hν : (substFormInv i₀ M P).coeff ν ≠ 0) :
    formIndex d M P ≤ ENNReal.ofReal (∑ h, (ν (h, i₀ h) : ℝ) / d h) := by
  rw [formIndex_eq_weightedOrder hd hM, ← weight_formWeight hd i₀ ν]
  exact weightedOrder_le_of_coeff_ne_zero hν

 
theorem le_formIndex (hd : ∀ h, 0 ≤ d h) {i₀ : κ → ι} (hM : ∀ h, M h (i₀ h) ≠ 0)
    {P : MvPolynomial (κ × ι) K} {c : ℝ≥0∞}
    (h : ∀ ν : κ × ι →₀ ℕ, (substFormInv i₀ M P).coeff ν ≠ 0 →
      c ≤ ENNReal.ofReal (∑ h, (ν (h, i₀ h) : ℝ) / d h)) :
    c ≤ formIndex d M P := by
  rw [formIndex_eq_weightedOrder hd hM]
  exact le_weightedOrder fun ν hν ↦ by rw [weight_formWeight hd]; exact h ν hν

omit [DecidableEq ι] in
 
theorem formIndex_eq_top_iff (hd : ∀ h, 0 ≤ d h) (hM : ∀ h, M h ≠ 0)
    (P : MvPolynomial (κ × ι) K) : formIndex d M P = ⊤ ↔ P = 0 := by
  classical
  obtain ⟨i₀, hi₀⟩ := exists_forall_apply_ne_zero hM
  rw [formIndex_eq_weightedOrder hd hi₀, weightedOrder_eq_top_iff (formWeight_ne_top i₀ d),
    map_eq_zero_iff _ (substFormInv_injective hi₀)]

omit [DecidableEq ι] in
 
theorem le_formIndex_add (hd : ∀ h, 0 ≤ d h) (hM : ∀ h, M h ≠ 0)
    (P Q : MvPolynomial (κ × ι) K) :
    min (formIndex d M P) (formIndex d M Q) ≤ formIndex d M (P + Q) := by
  classical
  obtain ⟨i₀, hi₀⟩ := exists_forall_apply_ne_zero hM
  rw [formIndex_eq_weightedOrder hd hi₀ P, formIndex_eq_weightedOrder hd hi₀ Q,
    formIndex_eq_weightedOrder hd hi₀ (P + Q), map_add]
  exact le_weightedOrder_add _ _ _

omit [DecidableEq ι] in
 
theorem formIndex_mul (hd : ∀ h, 0 ≤ d h) (hM : ∀ h, M h ≠ 0) (P Q : MvPolynomial (κ × ι) K) :
    formIndex d M (P * Q) = formIndex d M P + formIndex d M Q := by
  classical
  obtain ⟨i₀, hi₀⟩ := exists_forall_apply_ne_zero hM
  rw [formIndex_eq_weightedOrder hd hi₀ P, formIndex_eq_weightedOrder hd hi₀ Q,
    formIndex_eq_weightedOrder hd hi₀ (P * Q), map_mul]
  exact weightedOrder_mul (formWeight_ne_top i₀ d) _ _

omit [DecidableEq ι] in
@[simp]
theorem formIndex_zero :
    formIndex d M (0 : MvPolynomial (κ × ι) K) = ⊤ := by
  refine eq_top_iff.mpr (le_of_forall_lt fun c hc ↦ ?_)
  have hctop : c ≠ ⊤ := hc.ne
  refine lt_of_lt_of_le (ENNReal.lt_add_right hctop one_ne_zero) ?_
  refine le_iSup_of_le (c + 1).toReal (le_iSup_of_le (Submodule.zero_mem _) ?_)
  exact le_of_eq (ENNReal.ofReal_toReal (by simp [hctop])).symm

omit [DecidableEq ι] in

 
theorem formIndex_smul {a : κ → K} (ha : ∀ h, a h ≠ 0) (P : MvPolynomial (κ × ι) K) :
    formIndex d (fun h i ↦ a h * M h i) P = formIndex d M P := by
  have hform : ∀ h, blockForm (fun h i ↦ a h * M h i) h = C (a h) * blockForm M h := by
    intro h
    rw [blockForm, blockForm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_mul, mul_assoc]
  have hexp : ∀ j : κ → ℕ, ∏ h, blockForm (fun h i ↦ a h * M h i) h ^ j h
      = C (∏ h, a h ^ j h) * ∏ h, blockForm M h ^ j h := by
    intro j
    rw [map_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun h _ ↦ by rw [hform, mul_pow, map_pow]
  have hideal : ∀ t : ℝ, formIdeal t d (fun h i ↦ a h * M h i) = formIdeal t d M := by
    intro t
    refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
    · rintro p ⟨j, hj, rfl⟩
      rw [SetLike.mem_coe, hexp j]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, hj, rfl⟩)
    · rintro p ⟨j, hj, rfl⟩
      have hane : (∏ h, a h ^ j h) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun h _ ↦ pow_ne_zero _ (ha h)
      have hback : ∏ h, blockForm M h ^ j h
          = C (∏ h, a h ^ j h)⁻¹ * ∏ h, blockForm (fun h i ↦ a h * M h i) h ^ j h := by
        rw [hexp j, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hane, map_one, one_mul]
      rw [SetLike.mem_coe, hback]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, hj, rfl⟩)
  simp only [formIndex, hideal]

end Valuation

end MvPolynomial
end
end
end BaysSec_133

section BaysSec_134




 









































































 

 public section

noncomputable section

namespace Finsupp




 
theorem exists_weight_injOn {σ : Type*} (T : Finset (σ →₀ ℕ)) :
    ∃ e : σ → ℕ, ∀ μ ∈ T, ∀ ν ∈ T, weight e μ = weight e ν → μ = ν := by
  classical
  obtain ⟨V, hV⟩ : ∃ V : Finset σ, V = T.biUnion fun μ ↦ μ.support := ⟨_, rfl⟩
  have hsupp : ∀ μ ∈ T, ∀ t : σ, t ∉ V → μ t = 0 := by
    intro μ hμ t ht
    by_contra hc
    exact ht (hV ▸ Finset.mem_biUnion.mpr ⟨μ, hμ, Finsupp.mem_support_iff.mpr hc⟩)
  obtain ⟨ι, hι⟩ : ∃ ι : σ → ℕ,
      ∀ t₁ ∈ V, ∀ t₂ ∈ V, ι t₁ = ι t₂ → t₁ = t₂ := by
    refine ⟨fun t ↦ if h : t ∈ V then ((Fintype.equivFin V) ⟨t, h⟩ : ℕ) else 0,
      fun t₁ h₁ t₂ h₂ h ↦ ?_⟩
    simp only [h₁, h₂, dite_true] at h
    exact congrArg Subtype.val ((Fintype.equivFin V).injective (Fin.val_injective h))
  obtain ⟨P, hP⟩ : ∃ P : (σ →₀ ℕ) → (σ →₀ ℕ) → Polynomial ℤ, P = fun μ ν ↦
      ∑ t ∈ V, Polynomial.C ((μ t : ℤ) - (ν t : ℤ)) * Polynomial.X ^ ι t := ⟨_, rfl⟩
  have hcoeff : ∀ μ ν : σ →₀ ℕ, ∀ t ∈ V, (P μ ν).coeff (ι t) = (μ t : ℤ) - (ν t : ℤ) := by
    intro μ ν t ht
    rw [hP]
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single t (fun b hb hbt ↦ ?_) fun h ↦ absurd ht h]
    · simp
    · have hne : ι t ≠ ι b := fun h ↦ hbt (hι b hb t ht h.symm)
      simp [hne]
  have hPne : ∀ μ ∈ T, ∀ ν ∈ T, μ ≠ ν → P μ ν ≠ 0 := by
    intro μ hμ ν hν hne h
    refine hne (Finsupp.ext fun t ↦ ?_)
    by_cases ht : t ∈ V
    · have hc := hcoeff μ ν t ht
      rw [h, Polynomial.coeff_zero] at hc
      omega
    · rw [hsupp μ hμ t ht, hsupp ν hν t ht]
  obtain ⟨Q, hQ⟩ : ∃ Q : Polynomial ℤ,
      Q = ∏ p ∈ (T ×ˢ T).filter fun p ↦ p.1 ≠ p.2, P p.1 p.2 := ⟨_, rfl⟩
  have hQne : Q ≠ 0 := hQ ▸ Finset.prod_ne_zero_iff.mpr fun p hp ↦ by
    obtain ⟨hmem, hne⟩ := Finset.mem_filter.mp hp
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hmem
    exact hPne _ h1 _ h2 hne
  obtain ⟨x, hx⟩ : ∃ x : ℕ, ¬ Q.IsRoot (x : ℤ) := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    refine hQne (Polynomial.eq_zero_of_infinite_isRoot Q ?_)
    exact Set.Infinite.mono (fun y hy ↦ by obtain ⟨m, rfl⟩ := hy; exact hcon m)
      (Set.infinite_range_of_injective fun a b h ↦ Nat.cast_injective h)
  have hw : ∀ μ ∈ T, ((weight (fun t ↦ x ^ ι t) μ : ℕ) : ℤ)
      = ∑ t ∈ V, (μ t : ℤ) * (x : ℤ) ^ ι t := by
    intro μ hμ
    rw [Finsupp.weight_apply, Finsupp.sum]
    push_cast
    refine Finset.sum_subset (fun t ht ↦ hV ▸ Finset.mem_biUnion.mpr ⟨μ, hμ, ht⟩) fun t _ ht ↦ ?_
    rw [Finsupp.notMem_support_iff.mp ht]
    simp
  refine ⟨fun t ↦ x ^ ι t, fun μ hμ ν hν h ↦ ?_⟩
  by_contra hne
  have hdvd : P μ ν ∣ Q :=
    hQ ▸ Finset.dvd_prod_of_mem (fun p ↦ P p.1 p.2)
      (show ((μ, ν) : (σ →₀ ℕ) × (σ →₀ ℕ)) ∈ _ from
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hμ, hν⟩, hne⟩)
  refine hx (Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hdvd ?_)
  have hev : (P μ ν).eval (x : ℤ) = ∑ t ∈ V, ((μ t : ℤ) - (ν t : ℤ)) * (x : ℤ) ^ ι t := by
    rw [hP]
    simp [Polynomial.eval_finsetSum]
  rw [hev]
  simp only [sub_mul]
  rw [Finset.sum_sub_distrib, ← hw μ hμ, ← hw ν hν, h, sub_self]

end Finsupp

namespace MvPolynomial

variable {σ R : Type*} [CommRing R] {n : ℕ}

 

 
def kroneckerHom (e : σ → ℕ) : MvPolynomial σ R →ₐ[R] Polynomial R :=
  aeval fun s ↦ (Polynomial.X : Polynomial R) ^ e s


 
def kroneckerShift (e : σ → ℕ) (a : R) : MvPolynomial σ R →ₐ[R] Polynomial R :=
  aeval fun s ↦ (Polynomial.X + Polynomial.C a) ^ e s - Polynomial.C (a ^ e s)

@[simp]
theorem kroneckerHom_X (e : σ → ℕ) (s : σ) :
    kroneckerHom (R := R) e (X s) = Polynomial.X ^ e s := aeval_X _ _


theorem kroneckerShift_C (e : σ → ℕ) (a r : R) :
    kroneckerShift e a (C r) = Polynomial.C r := by
  rw [kroneckerShift, aeval_C, Polynomial.algebraMap_eq]

 
theorem kroneckerHom_monomial (e : σ → ℕ) (μ : σ →₀ ℕ) (a : R) :
    kroneckerHom e (monomial μ a)
      = Polynomial.C a * Polynomial.X ^ Finsupp.weight e μ := by
  rw [kroneckerHom, aeval_monomial, Polynomial.algebraMap_eq, Finsupp.prod, Finsupp.weight_apply,
    Finsupp.sum]
  congr 1
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_congr rfl fun s _ ↦ by rw [← pow_mul, smul_eq_mul, mul_comm]


 
theorem eq_zero_of_kroneckerHom_eq_zero {e : σ → ℕ} {T : Finset (σ →₀ ℕ)}
    (hT : ∀ μ ∈ T, ∀ ν ∈ T, Finsupp.weight e μ = Finsupp.weight e ν → μ = ν)
    {f : MvPolynomial σ R} (hf : f.support ⊆ T) (h : kroneckerHom e f = 0) : f = 0 := by
  classical
  by_contra h0
  obtain ⟨ν, hν⟩ := support_nonempty.mpr h0
  have hcoeff : (kroneckerHom e f).coeff (Finsupp.weight e ν) = f.coeff ν := by
    conv_lhs => rw [f.as_sum]
    rw [map_sum, Polynomial.finsetSum_coeff,
      Finset.sum_eq_single ν (fun μ hμ hne ↦ ?_) fun h ↦ absurd hν h]
    · rw [kroneckerHom_monomial, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      simp
    · have hw : Finsupp.weight e ν ≠ Finsupp.weight e μ := fun hw ↦
        hne (hT μ (hf hμ) ν (hf hν) hw.symm)
      rw [kroneckerHom_monomial, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      simp [hw]
  rw [h, Polynomial.coeff_zero] at hcoeff
  exact mem_support_iff.mp hν hcoeff.symm

 
theorem linearIndependent_kroneckerHom {K : Type*} [Field K] {e : σ → ℕ} {T : Finset (σ →₀ ℕ)}
    (hT : ∀ μ ∈ T, ∀ ν ∈ T, Finsupp.weight e μ = Finsupp.weight e ν → μ = ν)
    {φ : Fin n → MvPolynomial σ K} (hsupp : ∀ j, (φ j).support ⊆ T)
    (hφ : LinearIndependent K φ) : LinearIndependent K fun j ↦ kroneckerHom e (φ j) := by
  classical
  rw [Fintype.linearIndependent_iff] at hφ ⊢
  intro c hc
  refine hφ c (eq_zero_of_kroneckerHom_eq_zero hT (fun μ hμ ↦ ?_) ?_)
  · by_contra hnot
    refine mem_support_iff.mp hμ ?_
    rw [coeff_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [smul_eq_C_mul, coeff_C_mul, notMem_support_iff.mp fun h ↦ hnot (hsupp j h), mul_zero]
  · rw [map_sum]
    simpa using hc

 


 
theorem kroneckerShift_taylorAt (e : σ → ℕ) (a : R) (f : MvPolynomial σ R) :
    kroneckerShift e a (taylorAt (fun s ↦ a ^ e s) f)
      = Polynomial.taylor a (kroneckerHom e f) := by
  have h : (kroneckerShift e a).comp (taylorAt fun s ↦ a ^ e s)
      = (Polynomial.aeval (Polynomial.X + Polynomial.C a)).comp (kroneckerHom (R := R) e) := by
    refine algHom_ext fun s ↦ ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, taylorAt_X, map_add, kroneckerShift_C,
      kroneckerShift, aeval_X, sub_add_cancel, kroneckerHom_X, map_pow, Polynomial.aeval_X]
  rw [Polynomial.taylor_apply, Polynomial.comp_eq_aeval, ← AlgHom.comp_apply, h,
    AlgHom.comp_apply]



 
theorem coeff_kroneckerShift_monomial_eq_zero (e : σ → ℕ) (a : R) (ν : σ →₀ ℕ) {i : ℕ}
    (hi : i < ν.degree) : (kroneckerShift e a (monomial ν (1 : R))).coeff i = 0 := by
  refine Polynomial.X_pow_dvd_iff.mp ?_ i hi
  rw [kroneckerShift, aeval_monomial, map_one, one_mul, Finsupp.prod, Finsupp.degree_apply,
    ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_dvd_prod_of_dvd _ _ fun s _ ↦ pow_dvd_pow_of_dvd ?_ _
  rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]
  simp



 
theorem eval_hasseDeriv_kroneckerHom (e : σ → ℕ) (a : R) (f : MvPolynomial σ R)
    (s : Finset (σ →₀ ℕ)) (hs : (taylorAt (fun t ↦ a ^ e t) f).support ⊆ s) (i : ℕ) :
    Polynomial.eval a (Polynomial.hasseDeriv i (kroneckerHom e f))
      = ∑ ν ∈ s.filter fun ν ↦ ν.degree ≤ i,
          (kroneckerShift e a (monomial ν (1 : R))).coeff i
            * eval (fun t ↦ a ^ e t) (hasseDeriv ν f) := by
  classical
  rw [Finset.sum_filter_of_ne fun ν _ hne ↦ ?_]
  · rw [← Polynomial.taylor_coeff, ← kroneckerShift_taylorAt]
    conv_lhs => rw [show taylorAt (fun t ↦ a ^ e t) f
      = ∑ ν ∈ s, monomial ν ((taylorAt (fun t ↦ a ^ e t) f).coeff ν) from
        ((taylorAt (fun t ↦ a ^ e t) f).as_sum).trans
          (Finset.sum_subset hs fun ν _ hν ↦ by
            rw [notMem_support_iff.mp hν, monomial_zero])]
    rw [map_sum, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [← coeff_taylorAt, show (monomial ν ((taylorAt (fun t ↦ a ^ e t) f).coeff ν) :
        MvPolynomial σ R) = C ((taylorAt (fun t ↦ a ^ e t) f).coeff ν) * monomial ν 1 from by
      rw [C_mul_monomial, mul_one], map_mul, kroneckerShift_C, Polynomial.coeff_C_mul, mul_comm]
  · by_contra hdeg
    exact hne (by rw [coeff_kroneckerShift_monomial_eq_zero e a ν (by omega), zero_mul])

 


 
def genWronskianMatrix (μ : Fin n → (σ →₀ ℕ)) (φ : Fin n → MvPolynomial σ R) :
    Matrix (Fin n) (Fin n) (MvPolynomial σ R) := .of fun i j ↦ hasseDeriv (μ i) (φ j)

 
def genWronskian (μ : Fin n → (σ →₀ ℕ)) (φ : Fin n → MvPolynomial σ R) : MvPolynomial σ R :=
  (genWronskianMatrix μ φ).det

@[simp]
theorem genWronskianMatrix_apply (μ : Fin n → (σ →₀ ℕ)) (φ : Fin n → MvPolynomial σ R)
    (i j : Fin n) : genWronskianMatrix μ φ i j = hasseDeriv (μ i) (φ j) := rfl



 
theorem genWronskian_eq_zero_of_not_linearIndependent {K : Type*} [Field K]
    {φ : Fin n → MvPolynomial σ K} (hφ : ¬ LinearIndependent K φ) (μ : Fin n → (σ →₀ ℕ)) :
    genWronskian μ φ = 0 := by
  classical
  obtain ⟨c, hc, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.mp hφ
  have hker : (genWronskianMatrix μ φ).mulVec (fun j ↦ C (c j)) = 0 := by
    funext i
    have hz : (hasseDeriv (μ i)) (∑ j, c j • φ j) = 0 := by rw [hc, map_zero]
    rw [map_sum] at hz
    simp only [Matrix.mulVec, dotProduct, genWronskianMatrix_apply, Pi.zero_apply]
    rw [← hz]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_C_mul, mul_comm]
  exact Matrix.exists_mulVec_eq_zero_iff.mp
    ⟨fun j ↦ C (c j), fun h ↦ hi₀ (by simpa using congrFun h i₀), hker⟩





 
theorem exists_genWronskian_ne_zero {K : Type*} [Field K] [CharZero K]
    {φ : Fin n → MvPolynomial σ K} (hφ : LinearIndependent K φ) :
    ∃ μ : Fin n → (σ →₀ ℕ), (∀ i, (μ i).degree ≤ (i : ℕ)) ∧ genWronskian μ φ ≠ 0 := by
  classical
  obtain ⟨e, he⟩ := Finsupp.exists_weight_injOn (Finset.univ.biUnion fun j ↦ (φ j).support)
  have hsupp : ∀ j, (φ j).support ⊆ Finset.univ.biUnion fun j ↦ (φ j).support :=
    fun j μ hμ ↦ Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hμ⟩
  have hW := Polynomial.hasseWronskianDet_ne_zero (linearIndependent_kroneckerHom he hsupp hφ)
  obtain ⟨a, ha⟩ : ∃ a : K, Polynomial.eval a
      (Polynomial.hasseWronskianDet fun j ↦ kroneckerHom e (φ j)) ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
    refine hW (Polynomial.eq_zero_of_infinite_isRoot _ ?_)
    have huniv : {x : K | (Polynomial.hasseWronskianDet fun j ↦ kroneckerHom e (φ j)).IsRoot x}
        = Set.univ := Set.eq_univ_of_forall fun x ↦ hcon x
    rw [huniv]
    exact Set.infinite_univ
  obtain ⟨S, hS⟩ : ∃ S : Finset (σ →₀ ℕ),
      S = Finset.univ.biUnion fun j ↦ (taylorAt (fun t ↦ a ^ e t) (φ j)).support := ⟨_, rfl⟩
  obtain ⟨Sf, hSf⟩ : ∃ Sf : Fin n → Finset (σ →₀ ℕ),
      Sf = fun (i : Fin n) ↦ S.filter fun ν ↦ ν.degree ≤ (i : ℕ) := ⟨_, rfl⟩
  obtain ⟨lam, hlam⟩ : ∃ lam : Fin n → (σ →₀ ℕ) → K,
      lam = fun (i : Fin n) ν ↦ (kroneckerShift e a (monomial ν (1 : K))).coeff (i : ℕ) :=
    ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : (σ →₀ ℕ) → (Fin n → K),
      v = fun ν j ↦ eval (fun t ↦ a ^ e t) (hasseDeriv ν (φ j)) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : Matrix (Fin n) (Fin n) K, A = (Polynomial.hasseWronskianMatrix
      fun j ↦ kroneckerHom e (φ j)).map (Polynomial.evalRingHom a) := ⟨_, rfl⟩
  have hAdet : A.det ≠ 0 := by
    rw [hA, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact ha
  have hrows : (fun i ↦ A i) = fun i ↦ ∑ ν ∈ Sf i, lam i ν • v ν := by
    funext i
    funext j
    rw [hA]
    simp only [Matrix.map_apply, Polynomial.hasseWronskianMatrix_apply,
      Polynomial.coe_evalRingHom]
    rw [eval_hasseDeriv_kroneckerHom e a (φ j) S (hS ▸ fun ν hν ↦
      Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hν⟩) (i : ℕ)]
    rw [hSf, hlam, hv, Finset.sum_apply]
    rfl
  have hexp : A.det = ∑ p ∈ Fintype.piFinset Sf,
      (∏ i, lam i (p i)) * (Matrix.of fun i j ↦ v (p i) j).det := by
    calc A.det
        = Matrix.detRowAlternating.toMultilinearMap (fun i ↦ ∑ ν ∈ Sf i, lam i ν • v ν) := by
          rw [← hrows]; rfl
      _ = ∑ p ∈ Fintype.piFinset Sf,
            Matrix.detRowAlternating.toMultilinearMap (fun i ↦ lam i (p i) • v (p i)) :=
          MultilinearMap.map_sum_finset _ _ _
      _ = _ := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [MultilinearMap.map_smul_univ]
          rfl
  rw [hexp] at hAdet
  obtain ⟨p, hp, hpne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hAdet
  refine ⟨p, fun i ↦ ?_, fun hz ↦ right_ne_zero_of_mul hpne ?_⟩
  · rw [hSf] at hp
    exact (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hp i)).2
  · have hmat : (Matrix.of fun i j ↦ v (p i) j)
        = (genWronskianMatrix p φ).map (eval fun t ↦ a ^ e t) := by
      refine Matrix.ext fun i j ↦ ?_
      rw [hv]
      rfl
    rw [hmat, ← RingHom.mapMatrix_apply, ← RingHom.map_det, ← genWronskian, hz, map_zero]




 
theorem linearIndependent_iff_exists_genWronskian_ne_zero {K : Type*} [Field K] [CharZero K]
    (φ : Fin n → MvPolynomial σ K) :
    LinearIndependent K φ ↔
      ∃ μ : Fin n → (σ →₀ ℕ), (∀ i, (μ i).degree ≤ (i : ℕ)) ∧ genWronskian μ φ ≠ 0 := by
  refine ⟨exists_genWronskian_ne_zero, fun ⟨μ, _, hμ⟩ ↦ ?_⟩
  by_contra hn
  exact hμ (genWronskian_eq_zero_of_not_linearIndependent hn μ)

 


 
example : genWronskian ![0, Finsupp.single 0 1, Finsupp.single 1 1]
      (![1, X 0, X 1] : Fin 3 → MvPolynomial (Fin 2) ℚ) = 1 ∧
    ∀ i, ((![0, Finsupp.single 0 1, Finsupp.single 1 1] : Fin 3 → (Fin 2 →₀ ℕ)) i).degree
      ≤ (i : ℕ) := by
  refine ⟨?_, fun i ↦ ?_⟩
  · rw [genWronskian, Matrix.det_fin_three]
    simp [genWronskianMatrix, hasseDeriv_single_one, pderiv_X]
  · fin_cases i <;> simp [Finsupp.degree_single]


 
example (μ : Fin 3 → (Fin 2 →₀ ℕ)) :
    genWronskian μ (![X 0, X 1, X 0 + X 1] : Fin 3 → MvPolynomial (Fin 2) ℚ) = 0 := by
  refine genWronskian_eq_zero_of_not_linearIndependent (Fintype.not_linearIndependent_iff.mpr
    ⟨![1, 1, -1], ?_, 0, by norm_num⟩) μ
  simp [Fin.sum_univ_three]
  ring



 
example : LinearIndependent (ZMod 2) (![1, X () ^ 2] : Fin 2 → MvPolynomial Unit (ZMod 2)) ∧
    ∀ μ : Fin 2 → (Unit →₀ ℕ), (∀ i, (μ i).degree ≤ (i : ℕ)) →
      genWronskian μ (![1, X () ^ 2] : Fin 2 → MvPolynomial Unit (ZMod 2)) = 0 := by
  have hX : (X () ^ 2 : MvPolynomial Unit (ZMod 2)) = monomial (Finsupp.single () 2) 1 := by
    rw [X_pow_eq_monomial]
  have hpd : pderiv () (X () ^ 2 : MvPolynomial Unit (ZMod 2)) = 0 := by
    have h2 : (X () + X () : MvPolynomial Unit (ZMod 2)) = 0 := by
      calc (X () + X () : MvPolynomial Unit (ZMod 2))
          = C (1 + 1) * X () := by rw [C_add, add_mul, C_1, one_mul]
        _ = 0 := by rw [show (1 + 1 : ZMod 2) = 0 from by decide, C_0, zero_mul]
    rw [pow_two, pderiv_mul, pderiv_X_self, one_mul, mul_one, h2]
  refine ⟨LinearIndependent.pair_iff.mpr fun s t h ↦ ⟨?_, ?_⟩, fun μ hμ ↦ ?_⟩
  · have := congrArg (fun p ↦ p.coeff 0) h
    simpa [hX, smul_eq_C_mul, coeff_monomial, Finsupp.single_eq_zero] using this
  · have hne : ¬ (0 : Unit →₀ ℕ) = Finsupp.single () 2 := fun hc ↦ by
      simpa using Finsupp.single_eq_zero.mp hc.symm
    have := congrArg (fun p ↦ p.coeff (Finsupp.single () 2)) h
    simpa [hX, smul_eq_C_mul, coeff_monomial, coeff_C, hne] using this
  · have h0 : μ 0 = 0 := by
      have := hμ 0
      simp only [Fin.isValue, Fin.val_zero, Nat.le_zero] at this
      exact (Finsupp.degree_eq_zero_iff (μ 0)).mp this
    rw [genWronskian, Matrix.det_fin_two]
    rcases eq_or_ne (μ 1) 0 with h1 | h1
    · simp [genWronskianMatrix, h0, h1, mul_comm]
    · have hval : μ 1 = Finsupp.single () 1 := by
        have hu := Finsupp.unique_single (μ 1)
        have hle : (μ 1) default ≤ 1 := by
          have := hμ 1
          rwa [hu, Finsupp.degree_single, Fin.val_one] at this
        have hne : (μ 1) default ≠ 0 := fun h ↦ h1 (by rw [hu, h, Finsupp.single_zero])
        rw [hu, show (μ 1) default = 1 by omega]
      simp [genWronskianMatrix, h0, hval, hasseDeriv_single_one, hpd]

end MvPolynomial

end

end
end BaysSec_134
