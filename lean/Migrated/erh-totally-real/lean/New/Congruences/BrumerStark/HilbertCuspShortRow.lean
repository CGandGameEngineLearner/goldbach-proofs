import New.BrumerStark.HilbertHeckeNumberField
import New.BrumerStark.HilbertFourierUniqueness
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # An integral short row for reduction at a Hilbert cusp

At each real place the area-preserving map (c,d) ↦
(c√y, (cx+d)/√y) carries a short row of the Minkowski lattice to a
uniform bound for |cz+d|²/y. Minkowski's theorem applies to the two
rows of the integral basis in the original totally real field.
-/

noncomputable section
open New.BrumerStark NumberField Matrix MeasureTheory Module Set Metric
open scoped Classical nonZeroDivisors ENNReal

namespace ERH.DKRibet

variable (F : Type) [Field F] [NumberField F] [IsTotallyReal F]
local notation "V" => {v : InfinitePlace F // InfinitePlace.IsReal v}
local notation "J" => (1 : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
local notation "I" => Free.ChooseBasisIndex ℤ J
local notation "E" => (V → Fin 2 → ℝ)

private def rowCoordinates : (Fin 2 × I → ℝ) ≃ₗ[ℝ] E where
  toFun m v i := idealPeriodCoordinates F J (fun j ↦ m (i,j)) v
  invFun x q := (idealPeriodCoordinates F J).symm (fun v ↦ x v q.1) q.2
  left_inv m := by funext q; simp
  right_inv x := by funext v i; simp
  map_add' m n := by
    funext v i
    exact congrFun (map_add (idealPeriodCoordinates F J) (fun j ↦ m (i,j)) (fun j ↦ n (i,j))) v
  map_smul' a m := by
    funext v i
    exact congrFun (map_smul (idealPeriodCoordinates F J) a (fun j ↦ m (i,j))) v

private def rowBasis := (Pi.basisFun ℝ (Fin 2 × I)).map (rowCoordinates F)

private theorem rowBasis_arithmetic {x : E} (hx : x ∈ Submodule.span ℤ (range (rowBasis F))) :
    ∃ a : Fin 2 → 𝓞 F, ∀ v i, x v i = realEmb F v (a i : F) := by
  have hr := ((rowBasis F).mem_span_iff_repr_mem ℤ x).mp hx
  choose m hm using hr
  have he : rowCoordinates F (fun j ↦ (m j : ℝ)) = x := by
    apply (rowCoordinates F).eq_symm_apply.mp
    funext j
    simpa only [rowBasis, Basis.map_repr, LinearEquiv.trans_apply, Pi.basisFun_repr, eq_intCast] using hm j
  have coord (i : Fin 2) := idealPeriodCoordinates_integral F J (fun j ↦ m (i,j))
  choose α hα hE using coord
  have integ (i : Fin 2) := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp (hα i)
  choose a ha using integ
  refine ⟨a, fun v i ↦ ?_⟩
  rw [← he]
  change idealPeriodCoordinates F J _ v = _
  rw [hE i, ← ha i]
  rfl

private theorem short_row_normalized :
    ∃ R : ℝ, 0 < R ∧ ∀ T : E →ₗ[ℝ] E, T.det = 1 → ∃ a : Fin 2 → 𝓞 F, a ≠ 0 ∧
      ‖T (fun v i ↦ realEmb F v (a i : F))‖ < R := by
  let B := rowBasis F
  let D := ZSpan.fundamentalDomain B
  let L := (Submodule.span ℤ (range B)).toAddSubgroup
  let : Countable L := countable_of_Lindelof_of_discrete
  let M := volume D * 2 ^ finrank ℝ E
  have hM : M < ∞ := ENNReal.mul_lt_top (ZSpan.fundamentalDomain_isBounded B).measure_lt_top (by finiteness)
  have he : (⨆ n : ℕ, volume (ball (0 : E) n)) = ∞ := by
    rw [← Monotone.measure_iUnion (fun i j h ↦ Metric.ball_subset_ball (Nat.cast_le.mpr h)), Metric.iUnion_ball_nat]
    simp
  obtain ⟨n,hn⟩ := lt_iSup_iff.mp (he.symm ▸ hM)
  let R := max 1 (n : ℝ)
  have hR : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨R,hR, fun T hT ↦ ?_⟩
  have hμ : MeasurePreserving T volume volume := by
    refine ⟨T.continuous_of_finiteDimensional.measurable, ?_⟩
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume (hT ▸ one_ne_zero), hT]; simp
  have hvol : M < volume (T ⁻¹' ball 0 R) := by
    rw [hμ.measure_preimage measurableSet_ball.nullMeasurableSet]
    exact hn.trans_le (measure_mono (ball_subset_ball (le_max_right _ _)))
  obtain ⟨w,hw,hwB⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
    (ZSpan.isAddFundamentalDomain' B volume) (s := T ⁻¹' ball 0 R)
    (fun x hx ↦ by simpa [Set.mem_preimage, Metric.mem_ball, dist_zero_right] using hx)
    ((convex_ball (0 : E) R).linear_preimage T) hvol
  obtain ⟨a,ha⟩ := rowBasis_arithmetic F w.property
  have hw' : (w : E) = fun v i ↦ realEmb F v (a i : F) := funext fun v ↦ funext (ha v)
  refine ⟨a,fun h ↦ hw (Subtype.ext ?_),?_⟩
  · change (w : E) = 0
    rw [hw', h]
    funext v i
    simp
  · simpa only [Set.mem_preimage, Metric.mem_ball, dist_zero_right, hw'] using hwB

/-- A nonzero integral row whose normalized denominator is bounded at every
real embedding, with one constant for the entire Hilbert upper half-space. -/
theorem hilbert_exists_short_integral_row :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ hilbertTube V, ∃ a : Fin 2 → 𝓞 F, a ≠ 0 ∧
      ∀ v, ‖(realEmb F v (a 0 : F) : ℂ) * z v + (realEmb F v (a 1 : F) : ℂ)‖ ^ 2 ≤ C * (z v).im := by
  obtain ⟨R,hR,hshort⟩ := short_row_normalized F
  refine ⟨2 * R^2, by positivity, fun z hz ↦ ?_⟩
  let r (v : V) := Real.sqrt (z v).im
  have hr (v : V) : 0 < r v := Real.sqrt_pos.mpr (hz v)
  have hr2 (v : V) : r v ^ 2 = (z v).im := Real.sq_sqrt (hz v).le
  let A (v : V) : Matrix (Fin 2) (Fin 2) ℝ := !![r v,0;(z v).re / r v, (r v)⁻¹]
  let T : E →ₗ[ℝ] E := LinearMap.pi fun v ↦ (A v).toLin'.comp (LinearMap.proj v)
  have hT : T.det = 1 := by
    rw [LinearMap.det_pi]
    exact Finset.prod_eq_one fun v _ ↦ by simp [A, Matrix.det_fin_two_of, (hr v).ne']
  obtain ⟨a,ha,hx⟩ := hshort T hT
  refine ⟨a,ha,fun v ↦ ?_⟩
  let c := realEmb F v (a 0 : F)
  let b := realEmb F v (a 1 : F)
  let w (v : V) (i : Fin 2) := realEmb F v (a i : F)
  have bound (i : Fin 2) : |T w v i| < R :=
    (norm_le_pi_norm (T w v) i).trans_lt ((norm_le_pi_norm (T w) v).trans_lt hx)
  have him : |r v * c| < R := by
    simpa [T, A, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, w, c] using bound 0
  have hre : |((z v).re * c + b) / r v| < R := by
    convert bound 1 using 2
    change _ = (A v *ᵥ w v) 1
    simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two, c, b, w, div_eq_mul_inv]; ring
  have e₁ := sq_lt_sq' ((neg_neg_of_pos hR).trans_le (abs_nonneg _)) him
  have e₂ := sq_lt_sq' ((neg_neg_of_pos hR).trans_le (abs_nonneg _)) hre
  rw [sq_abs, mul_pow] at e₁
  rw [sq_abs, div_pow, div_lt_iff₀ (sq_pos_of_pos (hr v))] at e₂
  change ‖(c : ℂ) * z v + (b : ℂ)‖ ^ 2 ≤ _
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re,
    Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, add_zero]
  rw [hr2] at e₁ e₂
  nlinarith only [e₂, mul_lt_mul_of_pos_right e₁ (hz v)]

end ERH.DKRibet
