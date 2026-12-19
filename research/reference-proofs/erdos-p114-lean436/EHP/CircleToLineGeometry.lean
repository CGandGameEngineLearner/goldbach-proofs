module

public import EHP.CircleToLineSlices
public import EHP.CircleProjectionMeasurability

@[expose] public section

noncomputable section

open Polynomial Complex Filter Set MeasureTheory Metric
open scoped Topology ENNReal Classical ComplexConjugate

namespace EHP

theorem curveIntersectionCount_eq_realRootsIn (S : Set ℂ) (θ h : ℝ)
    (q : ℝ[X]) (hq : q ≠ 0) (K : Set ℝ)
    (he : ∀ x : ℝ, exp ((θ : ℂ) * I) * ((x : ℂ) + (h : ℂ) * I) ∈ S ↔
      q.eval x = 0 ∧ x ∈ K) :
    curveIntersectionCount S θ h = ((realRootsIn q K).card : ℝ≥0∞) := by
  let u := exp ((θ : ℂ) * I)
  let f : ℝ → ℂ := fun x => u * ((x : ℂ) + (h : ℂ) * I)
  have hinj : Function.Injective f := by
    intro x y hxy
    exact ofReal_injective (add_right_cancel (mul_left_cancel₀ (exp_ne_zero _) hxy))
  have hset : {z | z ∈ S ∧ normalProjection θ z = h} =
      f '' (realRootsIn q K : Set ℝ) := by
    ext z
    constructor
    · rintro ⟨hz, hproj⟩
      obtain ⟨x, hx⟩ := exists_rotated_line_parameter θ h z hproj
      refine ⟨x, (mem_realRootsIn q hq K x).mpr ((he x).mp ?_), hx⟩
      simpa only [hx] using hz
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(he x).mpr ((mem_realRootsIn q hq K x).mp hx),
        normalProjection_rotated_line θ h x⟩
  unfold curveIntersectionCount
  rw [hset, hinj.encard_image, ← (Finset.finite_toSet _).cast_ncard_eq]
  simp [Set.ncard_coe_finset]

theorem clippedCircle_count_eq (p : ℂ[X]) (a : ℂ) (t R θ h : ℝ)
    (hR : 0 ≤ R)
    (hq : movingCircleSlice p a t (exp ((θ : ℂ) * I)) h ≠ 0) :
    curveIntersectionCount (clippedCircleInverse p a t R) θ h =
      ((realRootsIn (movingCircleSlice p a t (exp ((θ : ℂ) * I)) h)
        {x | 0 ≤ (targetDiskSlice p R (exp ((θ : ℂ) * I)) h).eval x}).card : ℝ≥0∞) := by
  apply curveIntersectionCount_eq_realRootsIn _ _ _ _ hq
  intro x
  exact mem_clippedCircleInverse_slice p a t R hR _ h x

theorem clippedCircle_count_le (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (a : ℂ) (t R θ h : ℝ) (ht : t ≠ 0) (hR : 0 ≤ R) :
    curveIntersectionCount (clippedCircleInverse p a t R) θ h ≤ 2 * p.natDegree := by
  have hu := norm_exp_ofReal_mul_I θ
  rw [clippedCircle_count_eq p a t R θ h hR (movingCircleSlice_ne_zero p hp hn a t ht _ hu h)]
  have H := (Finset.card_filter_le (s := (movingCircleSlice p a t (exp ((θ : ℂ) * I)) h).roots.toFinset)
    (p := fun x => 0 ≤ (targetDiskSlice p R (exp ((θ : ℂ) * I)) h).eval x)).trans
    ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans
      (movingCircleSlice_natDegree_le p hp hn a t _ hu h)))
  exact_mod_cast H

theorem circleThroughZero_norm_equivalence (a w : ℂ) (ha : ‖a‖ = 1)
    (t : ℝ) (ht : t ≠ 0) :
    w ∈ circleThroughZero a t ↔ ‖(t : ℂ) * w - I * conj a‖ = 1 := by
  have H : ‖(t : ℂ) * w - I * conj a‖ ^ 2 =
      t ^ 2 * ‖w‖ ^ 2 + ‖a‖ ^ 2 - 2 * t * (a * w).im := by
    simp only [← normSq_eq_norm_sq, normSq_apply, sub_re, sub_im,
      mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, conj_re, conj_im]
    ring
  rw [ha] at H
  change t * ‖w‖ ^ 2 = 2 * (a * w).im ↔ _
  rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)]
  constructor
  · intro he
    linear_combination H + t * he
  · intro he
    have hf : t * (t * ‖w‖ ^ 2 - 2 * (a * w).im) = 0 := by nlinarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_left ht)

theorem clippedCircleInverse_subset_lemniscate (p : ℂ[X]) (a : ℂ)
    (ha : ‖a‖ = 1) (t R : ℝ) (ht : t ≠ 0) :
    clippedCircleInverse p a t R ⊆ lemniscate (C (t : ℂ) * p - C (I * conj a)) := by
  intro z hz
  simp only [mem_lemniscate, eval_sub, eval_mul, eval_C]
  exact (circleThroughZero_norm_equivalence a (p.eval z) ha t ht).mp hz.1

theorem isClosed_clippedCircleInverse (p : ℂ[X]) (a : ℂ) (t R : ℝ) :
    IsClosed (clippedCircleInverse p a t R) := by
  change IsClosed ({z : ℂ | p.eval z ∈ circleThroughZero a t} ∩ {z : ℂ | ‖p.eval z‖ ≤ R})
  apply IsClosed.inter
  · exact isClosed_eq (continuous_const.mul (p.continuous.norm.pow 2))
      (continuous_const.mul (continuous_im.comp (continuous_const.mul p.continuous)))
  · exact isClosed_le p.continuous.norm continuous_const

theorem clippedCircle_crofton (p : ℂ[X]) (hn : 0 < p.natDegree)
    (a : ℂ) (ha : ‖a‖ = 1) (t R : ℝ) (ht : t ≠ 0) :
    (∫⁻ θ in Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
      curveIntersectionCount (clippedCircleInverse p a t R) θ h) =
        2 * μH[1] (clippedCircleInverse p a t R) := by
  apply crofton_polynomial_circle_subset (C (t : ℂ) * p - C (I * conj a))
  · simpa only [natDegree_sub_C, natDegree_C_mul (ofReal_ne_zero.mpr ht)] using hn
  · exact (isClosed_clippedCircleInverse p a t R).measurableSet
  · exact clippedCircleInverse_subset_lemniscate p a ha t R ht

theorem clippedCircle_projection_measurability (p : ℂ[X]) (hn : 0 < p.natDegree)
    (a : ℂ) (ha : ‖a‖ = 1) (t R : ℝ) (ht : t ≠ 0) :
    (∀ θ, AEMeasurable (curveIntersectionCount (clippedCircleInverse p a t R) θ) volume) ∧
      Measurable (fun θ => ∫⁻ h : ℝ, curveIntersectionCount (clippedCircleInverse p a t R) θ h) := by
  apply circle_projection_measurability (C (t : ℂ) * p - C (I * conj a))
  · simpa only [natDegree_sub_C, natDegree_C_mul (ofReal_ne_zero.mpr ht)] using hn
  · exact (isClosed_clippedCircleInverse p a t R).measurableSet
  · exact clippedCircleInverse_subset_lemniscate p a ha t R ht

theorem finite_line_clipping_boundary (p : ℂ[X]) (hn : 0 < p.natDegree)
    (a : ℂ) (ha : ‖a‖ = 1) (R : ℝ) :
    {z | (a * p.eval z).im = 0 ∧ ‖p.eval z‖ = R}.Finite := by
  have ha0 : a ≠ 0 := by intro he; simp [he] at ha
  have hdeg : 0 < (C a * p).natDegree := by rw [natDegree_C_mul ha0]; exact hn
  apply ((fiber_finite (C a * p) hdeg (R : ℂ)).union
    (fiber_finite (C a * p) hdeg (-(R : ℂ)))).subset
  intro z hz
  have hsq : (a * p.eval z).re ^ 2 = R ^ 2 := by
    have H := normSq_eq_norm_sq (a * p.eval z)
    simp only [normSq_apply, hz.1, mul_zero, add_zero, norm_mul, ha, one_mul, hz.2] at H
    nlinarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with he | he
  · left
    simp only [eval_mul, eval_C, mem_ofPred_eq]
    exact Complex.ext (by simpa using he) (by simpa using hz.1)
  · right
    simp only [eval_mul, eval_C, mem_ofPred_eq]
    exact Complex.ext (by simpa using he) (by simpa using hz.1)

theorem ae_no_line_clipping_boundary (p : ℂ[X]) (hn : 0 < p.natDegree)
    (a : ℂ) (ha : ‖a‖ = 1) (R θ : ℝ) :
    ∀ᵐ h : ℝ, ∀ x : ℝ,
      (a * p.eval (exp ((θ : ℂ) * I) * ((x : ℂ) + (h : ℂ) * I))).im = 0 →
      ‖p.eval (exp ((θ : ℂ) * I) * ((x : ℂ) + (h : ℂ) * I))‖ ≠ R := by
  have hnull : volume (normalProjection θ ''
      {z | (a * p.eval z).im = 0 ∧ ‖p.eval z‖ = R}) = 0 :=
    ((finite_line_clipping_boundary p hn a ha R).image _).countable.measure_zero volume
  filter_upwards [compl_mem_ae_iff.mpr hnull] with h hh
  intro x hx he
  exact hh ⟨_, ⟨hx, he⟩, normalProjection_rotated_line θ h x⟩

end EHP
