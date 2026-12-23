import Mathlib
import Conjectures.CenterManuscripts.BaysDagger.ZAnti
import Conjectures.CenterManuscripts.BaysDagger.B_018
import Conjectures.CenterManuscripts.BaysDagger.B_024
import Conjectures.CenterManuscripts.BaysDagger.B_019
import Conjectures.CenterManuscripts.BaysDagger.B_025
import Conjectures.CenterManuscripts.BaysDagger.B_025
import Conjectures.CenterManuscripts.BaysDagger.B_021

section BaysSec_209




 




















































































 

public section

namespace NumberField.mixedEmbedding

open Module MeasureTheory NumberField NumberField.InfinitePlace

variable (K : Type*) [Field K] [NumberField K] (κ : Type*)

 
abbrev mixedIndex : Type _ :=
  ({w : InfinitePlace K // IsReal w} × κ) ⊕ ({w : InfinitePlace K // IsComplex w} × (κ ⊕ κ))

 
 def toMixedTuple : (mixedIndex K κ → ℝ) ≃ₗ[ℝ] (κ → mixedSpace K) where
  toFun c := fun j ↦ (fun w ↦ c (.inl (w, j)),
    fun w ↦ ⟨c (.inr (w, .inl j)), c (.inr (w, .inr j))⟩)
  invFun u := Sum.elim (fun p ↦ (u p.2).1 p.1)
    (fun q ↦ Sum.elim (fun j ↦ ((u j).2 q.1).re) (fun j ↦ ((u j).2 q.1).im) q.2)
  map_add' _ _ := rfl
  map_smul' r c := by
    ext j
    · rfl
    · simp [Complex.ext_iff, Complex.real_smul]
  left_inv c := by
    ext idx
    rcases idx with p | ⟨w, j | j⟩ <;> rfl
  right_inv u := by
    ext j
    · rfl
    · rfl

variable {K κ}

open scoped Classical in
theorem mixedTrace_star_mul_toMixedTuple (c c' : mixedIndex K κ → ℝ) (j : κ) :
    mixedTrace K (star ((toMixedTuple K κ c) j) * ((toMixedTuple K κ c') j))
      = (∑ w : {w : InfinitePlace K // IsReal w}, c (.inl (w, j)) * c' (.inl (w, j)))
        + ∑ w : {w : InfinitePlace K // IsComplex w},
            (c (.inr (w, .inl j)) * c' (.inr (w, .inl j))
              + c (.inr (w, .inr j)) * c' (.inr (w, .inr j))) := by
  simp only [mixedTrace, LinearMap.coe_mk, AddHom.coe_mk]
  congr 1
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have h1 : (star ((toMixedTuple K κ) c j) * (toMixedTuple K κ) c' j).2 w
      = (starRingEnd ℂ) ⟨c (.inr (w, .inl j)), c (.inr (w, .inr j))⟩ *
        ⟨c' (.inr (w, .inl j)), c' (.inr (w, .inr j))⟩ := rfl
  rw [h1, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

variable [Fintype κ]

open scoped Classical in
theorem inner_toMixedPi_toMixedTuple (c c' : mixedIndex K κ → ℝ) :
    inner ℝ (toMixedPi K κ (toMixedTuple K κ c)) (toMixedPi K κ (toMixedTuple K κ c'))
      = ∑ idx, c idx * c' idx := by
  rw [inner_toMixedPi]
  simp only [mixedTrace_star_mul_toMixedTuple]
  rw [Finset.sum_add_distrib, Fintype.sum_sum_type]
  congr 1
  · rw [Fintype.sum_prod_type]; exact Finset.sum_comm
  · rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Fintype.sum_sum_type, Finset.sum_add_distrib]

variable (K κ)

open scoped Classical in
 
 noncomputable def mixedPiIsometry :
    EuclideanSpace ℝ (mixedIndex K κ) ≃ₗᵢ[ℝ] mixedPi K κ :=
  LinearEquiv.isometryOfInner
    (((WithLp.linearEquiv 2 ℝ (mixedIndex K κ → ℝ)).trans (toMixedTuple K κ)).trans
      (toMixedPi K κ))
    (fun x y ↦ by
      rw [show (((WithLp.linearEquiv 2 ℝ (mixedIndex K κ → ℝ)).trans (toMixedTuple K κ)).trans
            (toMixedPi K κ)) x
          = toMixedPi K κ (toMixedTuple K κ (WithLp.ofLp x)) from rfl,
        show (((WithLp.linearEquiv 2 ℝ (mixedIndex K κ → ℝ)).trans (toMixedTuple K κ)).trans
            (toMixedPi K κ)) y
          = toMixedPi K κ (toMixedTuple K κ (WithLp.ofLp y)) from rfl,
        inner_toMixedPi_toMixedTuple, PiLp.inner_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by
        change WithLp.ofLp x i * WithLp.ofLp y i = inner ℝ (WithLp.ofLp x i) (WithLp.ofLp y i)
        rw [RCLike.inner_apply, starRingEnd_apply, star_trivial, mul_comm])

open scoped Classical in
@[simp] theorem mixedPiIsometry_apply (c : EuclideanSpace ℝ (mixedIndex K κ)) :
    mixedPiIsometry K κ c = toMixedPi K κ (toMixedTuple K κ (WithLp.ofLp c)) := rfl

open scoped Classical in
theorem measurePreserving_mixedPiIsometry :
    MeasurePreserving (mixedPiIsometry K κ) :=
  LinearIsometryEquiv.measurePreserving _

end NumberField.mixedEmbedding

namespace MeasureTheory

 
theorem measurePreserving_uncurry {α β X : Type*} [Fintype α] [Fintype β]
    [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] :
    MeasurePreserving (fun f : α → β → X ↦ fun p : α × β ↦ f p.1 p.2)
      (Measure.pi fun _ : α ↦ Measure.pi fun _ : β ↦ μ) (Measure.pi fun _ : α × β ↦ μ) := by
  have hmeas : Measurable (fun f : α → β → X ↦ fun p : α × β ↦ f p.1 p.2) := by
    apply Measurable.of_eval
    intro p
    exact (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
  refine ⟨hmeas, ?_⟩
  refine (Measure.pi_eq fun t ht ↦ ?_).symm
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi ht)]
  have hpre : (fun f : α → β → X ↦ fun p : α × β ↦ f p.1 p.2) ⁻¹' (Set.univ.pi t)
      = Set.univ.pi fun a ↦ Set.univ.pi fun b ↦ t (a, b) := by
    ext f
    simp only [Set.mem_preimage, Set.mem_univ_pi, Prod.forall]
  rw [hpre, Measure.pi_pi]
  simp only [Measure.pi_pi]
  rw [Fintype.prod_prod_type]

end MeasureTheory

namespace MeasureTheory

open Metric

theorem EuclideanSpace.sq_norm_toLp {α : Type*} [Fintype α] (a : α → ℝ) :
    ‖(WithLp.toLp 2 a : EuclideanSpace ℝ α)‖ ^ 2 = ∑ j, a j ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs, sq_abs]

theorem EuclideanSpace.sq_norm_toLp_complex {α : Type*} [Fintype α] (z : α → ℂ) :
    ‖(WithLp.toLp 2 z : EuclideanSpace ℂ α)‖ ^ 2 = ∑ j, Complex.normSq (z j) := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [Complex.sq_norm]

theorem volume_closedBall_euclideanSpace (α : Type*) [Fintype α] :
    volume (Metric.closedBall (0 : EuclideanSpace ℝ α) 1)
      = ENNReal.ofReal (unitBallVolume (Fintype.card α)) := by
  have h1 : volume (Metric.closedBall (0 : EuclideanSpace ℝ α) 1)
      = volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (Fintype.card α))) 1) := by
    rcases isEmpty_or_nonempty α with h | h
    · have hc : Fintype.card α = 0 := Fintype.card_eq_zero
      have he : IsEmpty (Fin (Fintype.card α)) := by rw [hc]; infer_instance
      rw [show (Metric.closedBall (0 : EuclideanSpace ℝ α) 1) = Set.univ from
          Set.eq_univ_of_forall fun x ↦ by simp [Subsingleton.elim x 0],
        show (Metric.ball (0 : EuclideanSpace ℝ (Fin (Fintype.card α))) 1) = Set.univ from
          Set.eq_univ_of_forall fun x ↦ by simp [Subsingleton.elim x 0]]
      rw [volume_euclideanSpace_eq_dirac, volume_euclideanSpace_eq_dirac]
      simp
    · have hne : Nonempty (Fin (Fintype.card α)) := by
        rw [← Fintype.card_pos_iff] at h ⊢
        simpa using h
      rw [EuclideanSpace.volume_closedBall, EuclideanSpace.volume_ball, Fintype.card_fin]
  rw [h1, unitBallVolume, ENNReal.ofReal_toReal measure_ball_lt_top.ne]

theorem volume_sqBall (α : Type*) [Fintype α] :
    volume {a : α → ℝ | ∑ j, a j ^ 2 ≤ 1} = ENNReal.ofReal (unitBallVolume (Fintype.card α)) := by
  have hpre : {a : α → ℝ | ∑ j, a j ^ 2 ≤ 1}
      = (WithLp.toLp 2 : (α → ℝ) → EuclideanSpace ℝ α) ⁻¹' (Metric.closedBall 0 1) := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, mem_closedBall_zero_iff,
      EuclideanSpace.norm_eq]
    rw [show (1 : ℝ) = Real.sqrt 1 by simp, Real.sqrt_le_sqrt_iff (by positivity)]
    simp [sq_abs]
  rw [hpre, (PiLp.volume_preserving_toLp α).measure_preimage
      measurableSet_closedBall.nullMeasurableSet, volume_closedBall_euclideanSpace]

theorem measurableSet_prodSqBall {ι α : Type*} [Finite ι] [Fintype α] :
    MeasurableSet {a : ι × α → ℝ | ∀ i, ∑ j, a (i, j) ^ 2 ≤ 1} := by
  have h : {a : ι × α → ℝ | ∀ i, ∑ j, a (i, j) ^ 2 ≤ 1}
      = ⋂ i : ι, {a : ι × α → ℝ | ∑ j, a (i, j) ^ 2 ≤ 1} := by ext a; simp
  rw [h]
  exact MeasurableSet.iInter fun i ↦ (isClosed_le (by fun_prop) continuous_const).measurableSet

 
theorem volume_prodSqBall {ι α : Type*} [Fintype ι] [Fintype α] :
    volume {a : ι × α → ℝ | ∀ i, ∑ j, a (i, j) ^ 2 ≤ 1}
      = ENNReal.ofReal (unitBallVolume (Fintype.card α)) ^ Fintype.card ι := by
  have hmp := MeasureTheory.measurePreserving_uncurry (α := ι) (β := α) (volume : Measure ℝ)
  have hpre : (fun f : ι → α → ℝ ↦ fun p : ι × α ↦ f p.1 p.2) ⁻¹'
      {a : ι × α → ℝ | ∀ i, ∑ j, a (i, j) ^ 2 ≤ 1}
      = Set.univ.pi fun _ : ι ↦ {a : α → ℝ | ∑ j, a j ^ 2 ≤ 1} := by
    ext f
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ_pi]
  rw [volume_pi, ← hmp.measure_preimage measurableSet_prodSqBall.nullMeasurableSet,
    hpre, Measure.pi_pi]
  simp only [← volume_pi, volume_sqBall, Finset.prod_const, Finset.card_univ]

end MeasureTheory

namespace NumberField.mixedEmbedding

open Module MeasureTheory NumberField NumberField.InfinitePlace
open scoped Pointwise

variable (K : Type*) [Field K] [NumberField K] (κ : Type*) [Fintype κ]

open scoped Classical in
 
 noncomputable def realPart (w : {w : InfinitePlace K // IsReal w}) :
    mixedPi K κ →ₗ[ℝ] EuclideanSpace ℝ κ where
  toFun x := WithLp.toLp 2 (fun j ↦ (((toMixedPi K κ).symm x) j).1 w)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

open scoped Classical in
 
 noncomputable def complexPart (w : {w : InfinitePlace K // IsComplex w}) :
    mixedPi K κ →ₗ[ℝ] EuclideanSpace ℂ κ where
  toFun x := WithLp.toLp 2 (fun j ↦ (((toMixedPi K κ).symm x) j).2 w)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype κ] in
open scoped Classical in
theorem realPart_apply (w : {w : InfinitePlace K // IsReal w}) (x : mixedPi K κ) :
    realPart K κ w x = WithLp.toLp 2 (fun j ↦ (((toMixedPi K κ).symm x) j).1 w) := rfl

omit [Fintype κ] in
open scoped Classical in
theorem complexPart_apply (w : {w : InfinitePlace K // IsComplex w}) (x : mixedPi K κ) :
    complexPart K κ w x = WithLp.toLp 2 (fun j ↦ (((toMixedPi K κ).symm x) j).2 w) := rfl

open scoped Classical in

 
 noncomputable def mixedBall : Set (mixedPi K κ) :=
  (⋂ w : {w : InfinitePlace K // IsReal w}, realPart K κ w ⁻¹' Metric.closedBall 0 1) ∩
    ⋂ w : {w : InfinitePlace K // IsComplex w}, complexPart K κ w ⁻¹' Metric.closedBall 0 1

variable {K κ}

open scoped Classical in
theorem mem_mixedBall {x : mixedPi K κ} :
    x ∈ mixedBall K κ ↔ (∀ w, ‖realPart K κ w x‖ ≤ 1) ∧ (∀ w, ‖complexPart K κ w x‖ ≤ 1) := by
  simp [mixedBall]

open scoped Classical in
theorem mem_smul_mixedBall {r : ℝ} (hr : 0 < r) {x : mixedPi K κ} :
    x ∈ r • mixedBall K κ ↔ (∀ w, ‖realPart K κ w x‖ ≤ r) ∧ (∀ w, ‖complexPart K κ w x‖ ≤ r) := by
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne', mem_mixedBall]
  simp only [map_smul, baysNormSmul, baysNormInv, Real.norm_eq_abs, abs_of_pos hr,
    inv_mul_le_iff₀ hr, mul_one]

open scoped Classical in
theorem convex_mixedBall : Convex ℝ (mixedBall K κ) := by
  refine Convex.inter (convex_iInter fun w ↦ ?_) (convex_iInter fun w ↦ ?_)
  · exact (convex_closedBall _ _).linear_preimage (realPart K κ w)
  · exact (convex_closedBall _ _).linear_preimage (complexPart K κ w)

open scoped Classical in
theorem neg_mem_mixedBall {x : mixedPi K κ} (hx : x ∈ mixedBall K κ) :
    -x ∈ mixedBall K κ := by
  rw [mem_mixedBall] at hx ⊢
  simpa using hx


open scoped Classical in
theorem realPart_mixedPiIsometry (w : {w : InfinitePlace K // IsReal w})
    (c : EuclideanSpace ℝ (mixedIndex K κ)) :
    realPart K κ w (mixedPiIsometry K κ c)
      = WithLp.toLp 2 (fun j ↦ WithLp.ofLp c (.inl (w, j))) := rfl

open scoped Classical in
theorem complexPart_mixedPiIsometry (w : {w : InfinitePlace K // IsComplex w})
    (c : EuclideanSpace ℝ (mixedIndex K κ)) :
    complexPart K κ w (mixedPiIsometry K κ c)
      = WithLp.toLp 2 (fun j ↦ (⟨WithLp.ofLp c (.inr (w, .inl j)),
          WithLp.ofLp c (.inr (w, .inr j))⟩ : ℂ)) := rfl

open scoped Classical in
theorem norm_sq_mixedPi (x : mixedPi K κ) :
    ‖x‖ ^ 2 = (∑ w, ‖realPart K κ w x‖ ^ 2) + ∑ w, ‖complexPart K κ w x‖ ^ 2 := by
  obtain ⟨c, rfl⟩ := (mixedPiIsometry K κ).surjective x
  rw [(mixedPiIsometry K κ).norm_map]
  rw [show ‖c‖ ^ 2 = ∑ idx, (WithLp.ofLp c idx) ^ 2 by
    rw [← EuclideanSpace.sq_norm_toLp (WithLp.ofLp c), WithLp.toLp_ofLp]]
  simp only [realPart_mixedPiIsometry, complexPart_mixedPiIsometry,
    EuclideanSpace.sq_norm_toLp, EuclideanSpace.sq_norm_toLp_complex, Complex.normSq_mk]
  rw [Fintype.sum_sum_type]
  congr 1
  · rw [Fintype.sum_prod_type]
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring

open scoped Classical in
theorem isClosed_mixedBall : IsClosed (mixedBall K κ) := by
  refine IsClosed.inter (isClosed_iInter fun w ↦ ?_) (isClosed_iInter fun w ↦ ?_)
  · exact Metric.isClosed_closedBall.preimage (realPart K κ w).continuous_of_finiteDimensional
  · exact Metric.isClosed_closedBall.preimage (complexPart K κ w).continuous_of_finiteDimensional

open scoped Classical in
theorem isBounded_mixedBall : Bornology.IsBounded (mixedBall K κ) := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨(nrRealPlaces K : ℝ) + nrComplexPlaces K + 1, fun x hx ↦ ?_⟩
  rw [mem_closedBall_zero_iff]
  rw [mem_mixedBall] at hx
  have hb : ‖x‖ ^ 2 ≤ (nrRealPlaces K : ℝ) + nrComplexPlaces K := by
    rw [norm_sq_mixedPi]
    gcongr with w _ w _
    · calc ∑ w, ‖realPart K κ w x‖ ^ 2 ≤ ∑ _w : {w : InfinitePlace K // IsReal w}, (1 : ℝ) :=
            Finset.sum_le_sum fun w _ ↦ by
              exact pow_le_one₀ (norm_nonneg _) (hx.1 w)
        _ = (nrRealPlaces K : ℝ) := by simp [nrRealPlaces]
    · calc ∑ w, ‖complexPart K κ w x‖ ^ 2 ≤ ∑ _w : {w : InfinitePlace K // IsComplex w}, (1 : ℝ) :=
            Finset.sum_le_sum fun w _ ↦ by
              exact pow_le_one₀ (norm_nonneg _) (hx.2 w)
        _ = (nrComplexPlaces K : ℝ) := by simp [nrComplexPlaces]
  nlinarith [norm_nonneg x, hb, Nat.cast_nonneg (α := ℝ) (nrRealPlaces K),
    Nat.cast_nonneg (α := ℝ) (nrComplexPlaces K)]

open scoped Classical in
theorem interior_mixedBall_nonempty : (interior (mixedBall K κ)).Nonempty := by
  refine ⟨0, ?_⟩
  rw [mem_interior_iff_mem_nhds]
  refine Filter.inter_mem (Filter.iInter_mem.2 fun w ↦ ?_) (Filter.iInter_mem.2 fun w ↦ ?_)
  · refine (realPart K κ w).continuous_of_finiteDimensional.continuousAt.preimage_mem_nhds ?_
    rw [map_zero]
    exact Metric.closedBall_mem_nhds (0 : EuclideanSpace ℝ κ) one_pos
  · refine (complexPart K κ w).continuous_of_finiteDimensional.continuousAt.preimage_mem_nhds ?_
    rw [map_zero]
    exact Metric.closedBall_mem_nhds (0 : EuclideanSpace ℂ κ) one_pos

open scoped Classical in
theorem norm_realPart_le_one_iff (w : {w : InfinitePlace K // IsReal w})
    (c : mixedIndex K κ → ℝ) :
    ‖realPart K κ w (mixedPiIsometry K κ (WithLp.toLp 2 c))‖ ≤ 1
      ↔ ∑ j, c (.inl (w, j)) ^ 2 ≤ 1 := by
  rw [← pow_le_one_iff_of_nonneg (norm_nonneg _) (two_ne_zero), realPart_mixedPiIsometry,
    EuclideanSpace.sq_norm_toLp]

open scoped Classical in
theorem norm_complexPart_le_one_iff (w : {w : InfinitePlace K // IsComplex w})
    (c : mixedIndex K κ → ℝ) :
    ‖complexPart K κ w (mixedPiIsometry K κ (WithLp.toLp 2 c))‖ ≤ 1
      ↔ ∑ p : κ ⊕ κ, c (.inr (w, p)) ^ 2 ≤ 1 := by
  rw [← pow_le_one_iff_of_nonneg (norm_nonneg _) (two_ne_zero), complexPart_mixedPiIsometry,
    EuclideanSpace.sq_norm_toLp_complex, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine Iff.of_eq (congrArg (· ≤ 1) (Finset.sum_congr rfl fun j _ ↦ ?_))
  rw [Complex.normSq_mk]
  ring

open scoped Classical in

 
theorem volume_mixedBall :
    volume (mixedBall K κ)
      = ENNReal.ofReal (unitBallVolume (Fintype.card κ)) ^ nrRealPlaces K
        * ENNReal.ofReal (unitBallVolume (2 * Fintype.card κ)) ^ nrComplexPlaces K := by
  set A : Set (({w : InfinitePlace K // IsReal w} × κ) → ℝ) :=
    {a | ∀ w, ∑ j, a (w, j) ^ 2 ≤ 1} with hAdef
  set B : Set (({w : InfinitePlace K // IsComplex w} × (κ ⊕ κ)) → ℝ) :=
    {b | ∀ w, ∑ p, b (w, p) ^ 2 ≤ 1} with hBdef
  have hmp : MeasurePreserving
      (fun c : mixedIndex K κ → ℝ ↦ mixedPiIsometry K κ (WithLp.toLp 2 c)) :=
    (measurePreserving_mixedPiIsometry K κ).comp (PiLp.volume_preserving_toLp _)
  have hpre : (fun c : mixedIndex K κ → ℝ ↦ mixedPiIsometry K κ (WithLp.toLp 2 c)) ⁻¹'
      mixedBall K κ
      = (MeasurableEquiv.sumPiEquivProdPi (fun _ : mixedIndex K κ ↦ ℝ)) ⁻¹' (A ×ˢ B) := by
    ext c
    simp only [Set.mem_preimage, mem_mixedBall, norm_realPart_le_one_iff,
      norm_complexPart_le_one_iff, Set.mem_prod, hAdef, hBdef, Set.mem_ofPred_eq]
    rfl
  have hsum := measurePreserving_sumPiEquivProdPi (fun _ : mixedIndex K κ ↦ (volume : Measure ℝ))
  have hstep := hsum.measure_preimage
    ((measurableSet_prodSqBall.prod measurableSet_prodSqBall).nullMeasurableSet)
  rw [← hmp.measure_preimage isClosed_mixedBall.measurableSet.nullMeasurableSet, hpre, volume_pi,
    hstep, Measure.prod_prod, ← volume_pi, ← volume_pi, volume_prodSqBall,
    volume_prodSqBall, Fintype.card_sum, two_mul]

end NumberField.mixedEmbedding

namespace Matrix

open scoped ComplexOrder

variable {𝕜 : Type*} [RCLike 𝕜] {k : ℕ} {ι : Type*} [Fintype ι]

theorem vecMul_injective_of_det_gram_ne_zero (Y : Matrix (Fin k) ι 𝕜)
    (hY : (Y * Yᴴ).det ≠ 0) : Function.Injective (fun v ↦ v ᵥ* Y) := by
  intro a b hab
  simp only at hab
  have h : (a - b) ᵥ* Y = 0 := by rw [sub_vecMul, hab, sub_self]
  have h2 : (Y * Yᴴ)ᵀ *ᵥ (a - b) = (Y * Yᴴ)ᵀ *ᵥ 0 := by
    rw [mulVec_transpose, ← vecMul_vecMul, h, zero_vecMul, mulVec_zero]
  have hdet : ((Y * Yᴴ)ᵀ).det ≠ 0 := by rwa [det_transpose]
  exact sub_eq_zero.1 (Matrix.mulVec_injective_of_det_ne_zero hdet h2)

theorem posDef_mul_conjTranspose_self (Y : Matrix (Fin k) ι 𝕜) (hY : (Y * Yᴴ).det ≠ 0) :
    (Y * Yᴴ).PosDef :=
  Matrix.PosDef.mul_conjTranspose_self Y (vecMul_injective_of_det_gram_ne_zero Y hY)


 
theorem exists_mul_conjTranspose_eq_one (Y : Matrix (Fin k) ι 𝕜) (hY : (Y * Yᴴ).det ≠ 0) :
    ∃ M : Matrix (Fin k) (Fin k) 𝕜, M.det ≠ 0 ∧ (M * Y) * (M * Y)ᴴ = 1 := by
  classical
  have hPD : (Y * Yᴴ).PosDef := posDef_mul_conjTranspose_self Y hY
  set L := LDL.lowerInv hPD with hL
  have hLinv : Invertible L := LDL.invertibleLowerInv hPD
  have hdiag : LDL.diag hPD = L * (Y * Yᴴ) * Lᴴ := LDL.diag_eq_lowerInv_conj hPD
  have hLvec : Function.Injective (fun v ↦ v ᵥ* L) := by
    intro a b hab
    simp only at hab
    have : (a - b) ᵥ* L = 0 := by rw [sub_vecMul, hab, sub_self]
    have h2 : Lᵀ *ᵥ (a - b) = Lᵀ *ᵥ 0 := by rw [mulVec_transpose, this, mulVec_zero]
    have hdet : (Lᵀ).det ≠ 0 := by
      rw [det_transpose]
      exact (isUnit_iff_ne_zero).1 (isUnit_det_of_invertible L)
    exact sub_eq_zero.1 (Matrix.mulVec_injective_of_det_ne_zero hdet h2)
  have hDPD : (LDL.diag hPD).PosDef := by
    rw [hdiag]; exact hPD.mul_mul_conjTranspose_same hLvec
  have hd : ∀ i, 0 < LDL.diagEntries hPD i := Matrix.posDef_diagonal_iff.1 hDPD
  set r : Fin k → ℝ := fun i ↦ RCLike.re (LDL.diagEntries hPD i) with hr
  have hrpos : ∀ i, 0 < r i := fun i ↦ (RCLike.pos_iff.1 (hd i)).1
  have hdr : ∀ i, LDL.diagEntries hPD i = ((r i : ℝ) : 𝕜) := by
    intro i
    have := (RCLike.pos_iff.1 (hd i)).2
    exact (RCLike.ext (by simp [hr]) (by simp [this])).symm
  set D : Matrix (Fin k) (Fin k) 𝕜 := diagonal (fun i ↦ ((Real.sqrt (r i))⁻¹ : ℝ)) with hD
  refine ⟨D * L, ?_, ?_⟩
  · rw [det_mul, det_diagonal]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ ↦ ?_)
      ((isUnit_iff_ne_zero).1 (isUnit_det_of_invertible L))
    simp only [ne_eq, RCLike.ofReal_eq_zero, inv_eq_zero]
    exact (Real.sqrt_pos.2 (hrpos i)).ne'
  · have hstep : (D * L) * Y * ((D * L) * Y)ᴴ = D * (L * (Y * Yᴴ) * Lᴴ) * Dᴴ := by
      simp only [conjTranspose_mul, Matrix.mul_assoc]
    rw [hstep, ← hdiag, LDL.diag, hD, diagonal_conjTranspose, diagonal_mul_diagonal,
      diagonal_mul_diagonal, ← diagonal_one]
    refine congrArg _ (baysFunext fun i ↦ ?_)
    simp only [Pi.star_apply, RCLike.star_def, RCLike.conj_ofReal, hdr i]
    rw [← RCLike.ofReal_mul, ← RCLike.ofReal_mul]
    norm_cast
    field_simp
    rw [Real.sq_sqrt (hrpos i).le, div_self (hrpos i).ne']


 
theorem sum_norm_sq_mulVec (B : Matrix (Fin k) ι 𝕜) (hB : B * Bᴴ = 1) (a : Fin k → 𝕜) :
    ∑ j, ‖∑ l, B l j * a l‖ ^ 2 = ∑ l, ‖a l‖ ^ 2 := by
  have hδ : ∀ l l' : Fin k, (∑ j, B l j * (starRingEnd 𝕜) (B l' j)) = if l = l' then 1 else 0 := by
    intro l l'
    have h := congrFun (congrFun hB l) l'
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    rw [← h]
    exact Finset.sum_congr rfl fun j _ ↦ rfl
  have main : ∀ j : ι, ((‖∑ l, B l j * a l‖ ^ 2 : ℝ) : 𝕜)
      = ∑ l, ∑ l', (B l j * (starRingEnd 𝕜) (B l' j)) * (a l * (starRingEnd 𝕜) (a l')) := by
    intro j
    rw [RCLike.ofReal_pow, ← RCLike.mul_conj, map_sum, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun l' _ ↦ by
      rw [map_mul]; ring
  have hcast : ((∑ j, ‖∑ l, B l j * a l‖ ^ 2 : ℝ) : 𝕜) = ((∑ l, ‖a l‖ ^ 2 : ℝ) : 𝕜) := by
    rw [RCLike.ofReal_sum, RCLike.ofReal_sum]
    simp only [main]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_comm, RCLike.ofReal_pow, ← RCLike.mul_conj]
    calc ∑ l', ∑ j, (B l j * (starRingEnd 𝕜) (B l' j)) * (a l * (starRingEnd 𝕜) (a l'))
        = ∑ l', (∑ j, B l j * (starRingEnd 𝕜) (B l' j)) * (a l * (starRingEnd 𝕜) (a l')) :=
          Finset.sum_congr rfl fun l' _ ↦ (Finset.sum_mul _ _ _).symm
      _ = a l * (starRingEnd 𝕜) (a l) := by
          rw [Finset.sum_eq_single l]
          · simp [hδ l l]
          · intro l' _ hne
            simp [hδ l l', Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ l) h
  exact_mod_cast hcast

end Matrix

namespace NumberField.mixedEmbedding

open Module MeasureTheory NumberField NumberField.InfinitePlace Matrix

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] {k : ℕ}

omit [Fintype ι] in
open scoped Classical in
theorem symm_mixedPiMap (Y : Matrix (Fin k) ι (mixedSpace K)) (u : mixedPi K (Fin k)) :
    (toMixedPi K ι).symm (mixedPiMap Y u) = Yᵀ *ᵥ ((toMixedPi K (Fin k)).symm u) := by
  rw [mixedPiMap]
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
    LinearMap.coe_restrictScalars, Matrix.toLin'_apply]
  exact (toMixedPi K ι).symm_apply_apply _

variable (K ι k) in
open scoped Classical in
 
 def ofLocal (A : {w : InfinitePlace K // IsReal w} → Matrix (Fin k) ι ℝ)
    (B : {w : InfinitePlace K // IsComplex w} → Matrix (Fin k) ι ℂ) :
    Matrix (Fin k) ι (mixedSpace K) :=
  Matrix.of fun l j ↦ (fun w ↦ A w l j, fun w ↦ B w l j)

omit [Fintype ι] in
open scoped Classical in
theorem realPart_mixedPiMap (A : {w : InfinitePlace K // IsReal w} → Matrix (Fin k) ι ℝ)
    (B : {w : InfinitePlace K // IsComplex w} → Matrix (Fin k) ι ℂ)
    (w : {w : InfinitePlace K // IsReal w}) (u : mixedPi K (Fin k)) :
    realPart K ι w (mixedPiMap (ofLocal K ι k A B) u)
      = WithLp.toLp 2 (fun j ↦ ∑ l, A w l j * ((toMixedPi K (Fin k)).symm u l).1 w) := by
  rw [realPart_apply, symm_mixedPiMap]
  congr 1
  funext j
  simp [Matrix.mulVec, dotProduct, ofLocal, Prod.fst_sum, Finset.sum_apply]

omit [Fintype ι] in
open scoped Classical in
theorem complexPart_mixedPiMap (A : {w : InfinitePlace K // IsReal w} → Matrix (Fin k) ι ℝ)
    (B : {w : InfinitePlace K // IsComplex w} → Matrix (Fin k) ι ℂ)
    (w : {w : InfinitePlace K // IsComplex w}) (u : mixedPi K (Fin k)) :
    complexPart K ι w (mixedPiMap (ofLocal K ι k A B) u)
      = WithLp.toLp 2 (fun j ↦ ∑ l, B w l j * ((toMixedPi K (Fin k)).symm u l).2 w) := by
  rw [complexPart_apply, symm_mixedPiMap]
  congr 1
  funext j
  simp [Matrix.mulVec, dotProduct, ofLocal, Prod.snd_sum, Finset.sum_apply]

open scoped Classical in
theorem norm_realPart_mixedPiMap
    {A : {w : InfinitePlace K // IsReal w} → Matrix (Fin k) ι ℝ}
    {B : {w : InfinitePlace K // IsComplex w} → Matrix (Fin k) ι ℂ}
    (hA : ∀ w, A w * (A w)ᴴ = 1) (w : {w : InfinitePlace K // IsReal w})
    (u : mixedPi K (Fin k)) :
    ‖realPart K ι w (mixedPiMap (ofLocal K ι k A B) u)‖ = ‖realPart K (Fin k) w u‖ := by
  have h1 : ‖realPart K ι w (mixedPiMap (ofLocal K ι k A B) u)‖ ^ 2
      = ‖realPart K (Fin k) w u‖ ^ 2 := by
    rw [realPart_mixedPiMap, EuclideanSpace.sq_norm_toLp, realPart_apply,
      EuclideanSpace.sq_norm_toLp]
    have h := sum_norm_sq_mulVec (A w) (hA w) (fun l ↦ ((toMixedPi K (Fin k)).symm u l).1 w)
    simpa only [Real.norm_eq_abs, sq_abs] using h
  rw [← Real.sqrt_sq (norm_nonneg (realPart K ι w (mixedPiMap (ofLocal K ι k A B) u))),
    ← Real.sqrt_sq (norm_nonneg (realPart K (Fin k) w u)), h1]

open scoped Classical in
theorem norm_complexPart_mixedPiMap
    {A : {w : InfinitePlace K // IsReal w} → Matrix (Fin k) ι ℝ}
    {B : {w : InfinitePlace K // IsComplex w} → Matrix (Fin k) ι ℂ}
    (hB : ∀ w, B w * (B w)ᴴ = 1) (w : {w : InfinitePlace K // IsComplex w})
    (u : mixedPi K (Fin k)) :
    ‖complexPart K ι w (mixedPiMap (ofLocal K ι k A B) u)‖ = ‖complexPart K (Fin k) w u‖ := by
  have h1 : ‖complexPart K ι w (mixedPiMap (ofLocal K ι k A B) u)‖ ^ 2
      = ‖complexPart K (Fin k) w u‖ ^ 2 := by
    rw [complexPart_mixedPiMap, EuclideanSpace.sq_norm_toLp_complex, complexPart_apply,
      EuclideanSpace.sq_norm_toLp_complex]
    have h := sum_norm_sq_mulVec (B w) (hB w) (fun l ↦ ((toMixedPi K (Fin k)).symm u l).2 w)
    simpa only [Complex.sq_norm] using h
  rw [← Real.sqrt_sq (norm_nonneg (complexPart K ι w (mixedPiMap (ofLocal K ι k A B) u))),
    ← Real.sqrt_sq (norm_nonneg (complexPart K (Fin k) w u)), h1]

open scoped Classical in
 
theorem norm_mixedPiMap_ofLocal
    {A : {w : InfinitePlace K // IsReal w} → Matrix (Fin k) ι ℝ}
    {B : {w : InfinitePlace K // IsComplex w} → Matrix (Fin k) ι ℂ}
    (hA : ∀ w, A w * (A w)ᴴ = 1) (hB : ∀ w, B w * (B w)ᴴ = 1) (u : mixedPi K (Fin k)) :
    ‖mixedPiMap (ofLocal K ι k A B) u‖ = ‖u‖ := by
  have h1 : ‖mixedPiMap (ofLocal K ι k A B) u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [norm_sq_mixedPi, norm_sq_mixedPi]
    congr 1
    · exact Finset.sum_congr rfl fun w _ ↦ by rw [norm_realPart_mixedPiMap hA]
    · exact Finset.sum_congr rfl fun w _ ↦ by rw [norm_complexPart_mixedPiMap hB]
  rw [← Real.sqrt_sq (norm_nonneg (mixedPiMap (ofLocal K ι k A B) u)),
    ← Real.sqrt_sq (norm_nonneg u), h1]

open scoped Classical in
 
theorem preimage_mixedBall_mixedPiMap
    {A : {w : InfinitePlace K // IsReal w} → Matrix (Fin k) ι ℝ}
    {B : {w : InfinitePlace K // IsComplex w} → Matrix (Fin k) ι ℂ}
    (hA : ∀ w, A w * (A w)ᴴ = 1) (hB : ∀ w, B w * (B w)ᴴ = 1) :
    (mixedPiMap (ofLocal K ι k A B)) ⁻¹' mixedBall K ι = mixedBall K (Fin k) := by
  ext u
  simp only [Set.mem_preimage, mem_mixedBall, norm_realPart_mixedPiMap hA,
    norm_complexPart_mixedPiMap hB]

end NumberField.mixedEmbedding

namespace NumberField.mixedEmbedding

open Module MeasureTheory NumberField NumberField.InfinitePlace Matrix

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] {k : ℕ}

open scoped Classical in
 
 def evalReal (K : Type*) [Field K]
    (w : {w : InfinitePlace K // IsReal w}) : mixedSpace K →+* ℝ :=
  (Pi.evalRingHom _ w).comp (RingHom.fst _ _)

open scoped Classical in
 
 def evalComplex (K : Type*) [Field K]
    (w : {w : InfinitePlace K // IsComplex w}) : mixedSpace K →+* ℂ :=
  (Pi.evalRingHom _ w).comp (RingHom.snd _ _)

omit [NumberField K] in
open scoped Classical in
@[simp] theorem evalReal_apply (w : {w : InfinitePlace K // IsReal w}) (z : mixedSpace K) :
    evalReal K w z = z.1 w := rfl

omit [NumberField K] in
open scoped Classical in
@[simp] theorem evalComplex_apply (w : {w : InfinitePlace K // IsComplex w}) (z : mixedSpace K) :
    evalComplex K w z = z.2 w := rfl

omit [Fintype ι] [NumberField K] in
open scoped Classical in
theorem map_conjTranspose_evalReal (w : {w : InfinitePlace K // IsReal w})
    (Z : Matrix (Fin k) ι (mixedSpace K)) :
    (Zᴴ).map (evalReal K w) = ((Z.map (evalReal K w))ᴴ) := by
  ext j l
  simp [Matrix.conjTranspose_apply]

omit [Fintype ι] [NumberField K] in
open scoped Classical in
theorem map_conjTranspose_evalComplex (w : {w : InfinitePlace K // IsComplex w})
    (Z : Matrix (Fin k) ι (mixedSpace K)) :
    (Zᴴ).map (evalComplex K w) = ((Z.map (evalComplex K w))ᴴ) := by
  ext j l
  simp [Matrix.conjTranspose_apply]

omit [NumberField K] in
open scoped Classical in
theorem det_gram_evalReal (w : {w : InfinitePlace K // IsReal w})
    (Z : Matrix (Fin k) ι (mixedSpace K)) :
    ((Z * Zᴴ).det).1 w
      = ((Z.map (evalReal K w)) * (Z.map (evalReal K w))ᴴ).det := by
  have h := RingHom.map_det (evalReal K w) (Z * Zᴴ)
  rw [evalReal_apply] at h
  rw [h]
  congr 1
  rw [RingHom.mapMatrix_apply, Matrix.map_mul, map_conjTranspose_evalReal]

omit [NumberField K] in
open scoped Classical in
theorem det_gram_evalComplex (w : {w : InfinitePlace K // IsComplex w})
    (Z : Matrix (Fin k) ι (mixedSpace K)) :
    ((Z * Zᴴ).det).2 w
      = ((Z.map (evalComplex K w)) * (Z.map (evalComplex K w))ᴴ).det := by
  have h := RingHom.map_det (evalComplex K w) (Z * Zᴴ)
  rw [evalComplex_apply] at h
  rw [h]
  congr 1
  rw [RingHom.mapMatrix_apply, Matrix.map_mul, map_conjTranspose_evalComplex]

open scoped Classical in


 
theorem exists_ofLocal_eq_mul (Z : Matrix (Fin k) ι (mixedSpace K))
    (hZ : LinearMap.det (mixedPiEnd Z) ≠ 0) :
    ∃ (A : {w : InfinitePlace K // IsReal w} → Matrix (Fin k) ι ℝ)
      (B : {w : InfinitePlace K // IsComplex w} → Matrix (Fin k) ι ℂ)
      (M : Matrix (Fin k) (Fin k) (mixedSpace K)),
      (∀ w, A w * (A w)ᴴ = 1) ∧ (∀ w, B w * (B w)ᴴ = 1) ∧ ofLocal K ι k A B = M * Z := by
  rw [det_mixedPiEnd, norm_mixedSpace] at hZ
  have hR : ∀ w : {w : InfinitePlace K // IsReal w},
      (((Z * Zᴴ).det).1 w) ≠ 0 := by
    intro w h
    exact hZ (by rw [Finset.prod_eq_zero (Finset.mem_univ w) h, zero_mul])
  have hC : ∀ w : {w : InfinitePlace K // IsComplex w},
      (((Z * Zᴴ).det).2 w) ≠ 0 := by
    intro w h
    refine hZ ?_
    rw [Finset.prod_eq_zero (Finset.mem_univ w) (by rw [h, map_zero]), mul_zero]
  choose MR hMRdet hMR using fun w : {w : InfinitePlace K // IsReal w} ↦
    exists_mul_conjTranspose_eq_one (Z.map (evalReal K w))
      (by rw [← det_gram_evalReal]; exact hR w)
  choose MC hMCdet hMC using fun w : {w : InfinitePlace K // IsComplex w} ↦
    exists_mul_conjTranspose_eq_one (Z.map (evalComplex K w))
      (by rw [← det_gram_evalComplex]; exact hC w)
  refine ⟨fun w ↦ MR w * Z.map (evalReal K w), fun w ↦ MC w * Z.map (evalComplex K w),
    ofLocal K (Fin k) k MR MC, hMR, hMC, ?_⟩
  ext l j w
  · change (MR w * Z.map (evalReal K w)) l j = ((ofLocal K (Fin k) k MR MC * Z) l j).1 w
    rw [Matrix.mul_apply, Matrix.mul_apply, Prod.fst_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun l' _ ↦ rfl
  · change (MC w * Z.map (evalComplex K w)) l j = ((ofLocal K (Fin k) k MR MC * Z) l j).2 w
    rw [Matrix.mul_apply, Matrix.mul_apply, Prod.snd_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun l' _ ↦ rfl

omit [Fintype ι] in
open scoped Classical in
theorem mixedPiMap_mul (M : Matrix (Fin k) (Fin k) (mixedSpace K))
    (Y : Matrix (Fin k) ι (mixedSpace K)) (u : mixedPi K (Fin k)) :
    mixedPiMap (M * Y) u = mixedPiMap Y (mixedPiMap M u) := by
  refine (toMixedPi K ι).symm.injective ?_
  rw [symm_mixedPiMap, symm_mixedPiMap, symm_mixedPiMap, Matrix.transpose_mul,
    Matrix.mulVec_mulVec]

omit [Fintype ι] in
theorem exists_linearIndependent_span_eq [Finite ι] (V : Submodule K (ι → K)) :
    ∃ y : Fin (finrank K V) → (ι → K), LinearIndependent K y ∧
      Submodule.span K (Set.range y) = V := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  refine ⟨fun l ↦ ((Module.finBasis K V) l : ι → K), ?_, ?_⟩
  · exact (Module.finBasis K V).linearIndependent.map' V.subtype (by simp)
  · rw [show (Set.range fun l ↦ ((Module.finBasis K V) l : ι → K))
        = V.subtype '' (Set.range (Module.finBasis K V)) by rw [← Set.range_comp]; rfl,
      Submodule.span_image, (Module.finBasis K V).span_eq, Submodule.map_top,
      Submodule.range_subtype]

open scoped Classical in
theorem finrank_mixedPi (n : ℕ) : finrank ℝ (mixedPi K (Fin n)) = n * finrank ℚ K := by
  rw [LinearEquiv.finrank_eq (WithLp.linearEquiv 2 ℝ (∀ _ : Fin n, euclidean.mixedSpace K)),
    Module.finrank_pi_fintype ℝ]
  simp [euclidean.finrank]

open scoped Classical in


 
theorem volume_preimage_mixedBall_mixedSpan [LinearOrder ι] (V : Submodule K (ι → K)) :
    volume ((Subtype.val : ↥V.mixedSpan → mixedPi K ι) ⁻¹' mixedBall K ι)
      = ENNReal.ofReal (unitBallVolume (finrank K V)) ^ nrRealPlaces K
        * ENNReal.ofReal (unitBallVolume (2 * finrank K V)) ^ nrComplexPlaces K := by
  obtain ⟨y, hy, hspan⟩ := exists_linearIndependent_span_eq V
  have hYdet : LinearMap.det (mixedPiEnd ((Matrix.of y).map (mixedEmbedding K))) ≠ 0 :=
    (NumberField.det_mixedPiEnd_pos hy).ne'
  obtain ⟨A, B, M, hA, hB, hEM⟩ :=
    exists_ofLocal_eq_mul ((Matrix.of y).map (mixedEmbedding K)) hYdet
  have hiso : ∀ u, ‖mixedPiMap (ofLocal K ι (finrank K V) A B) u‖ = ‖u‖ :=
    norm_mixedPiMap_ofLocal hA hB
  have hEinj : Function.Injective (mixedPiMap (ofLocal K ι (finrank K V) A B)) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    have h := hiso u
    rw [hu, norm_zero] at h
    exact norm_eq_zero.1 h.symm
  have hYinj : Function.Injective (mixedPiMap ((Matrix.of y).map (mixedEmbedding K))) :=
    NumberField.mixedPiMap_injective _ hYdet
  have hsubEY : LinearMap.range (mixedPiMap (ofLocal K ι (finrank K V) A B))
      ≤ LinearMap.range (mixedPiMap ((Matrix.of y).map (mixedEmbedding K))) := by
    rintro _ ⟨u, rfl⟩
    rw [hEM, mixedPiMap_mul]
    exact ⟨_, rfl⟩
  have hsubVY : V.mixedSpan
      ≤ LinearMap.range (mixedPiMap ((Matrix.of y).map (mixedEmbedding K))) := by
    rw [Submodule.mixedSpan, Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 (hspan ▸ hx)
    exact ⟨toMixedPi K (Fin (finrank K V)) (fun l ↦ mixedEmbedding K (c l)),
      NumberField.mixedPiMap_emb y c⟩
  have hdimE : finrank ℝ ↥(LinearMap.range (mixedPiMap (ofLocal K ι (finrank K V) A B)))
      = finrank K V * finrank ℚ K := by
    rw [LinearMap.finrank_range_of_inj hEinj, finrank_mixedPi]
  have hdimY : finrank ℝ ↥(LinearMap.range (mixedPiMap ((Matrix.of y).map (mixedEmbedding K))))
      = finrank K V * finrank ℚ K := by
    rw [LinearMap.finrank_range_of_inj hYinj, finrank_mixedPi]
  have hdimV : finrank ℝ ↥V.mixedSpan = finrank K V * finrank ℚ K := by
    rw [V.finrank_mixedSpan, mul_comm]
  have hrange : LinearMap.range (mixedPiMap (ofLocal K ι (finrank K V) A B)) = V.mixedSpan := by
    rw [Submodule.eq_of_le_of_finrank_eq hsubEY (by rw [hdimE, hdimY]),
      Submodule.eq_of_le_of_finrank_eq hsubVY (by rw [hdimV, hdimY])]
  have hmem : ∀ u, mixedPiMap (ofLocal K ι (finrank K V) A B) u ∈ V.mixedSpan :=
    fun u ↦ hrange ▸ LinearMap.mem_range_self _ u
  have hgbij : Function.Bijective
      ((mixedPiMap (ofLocal K ι (finrank K V) A B)).codRestrict V.mixedSpan hmem) := by
    refine ⟨fun a b hab ↦ hEinj (congrArg Subtype.val hab), ?_⟩
    rintro ⟨z, hz⟩
    rw [← hrange] at hz
    obtain ⟨u, hu⟩ := hz
    exact ⟨u, Subtype.ext hu⟩
  let Φ : mixedPi K (Fin (finrank K V)) ≃ₗᵢ[ℝ] ↥V.mixedSpan :=
    { LinearEquiv.ofBijective _ hgbij with norm_map' := fun u ↦ hiso u }
  have hmp := LinearIsometryEquiv.measurePreserving (E := mixedPi K (Fin (finrank K V)))
    (F := ↥V.mixedSpan) Φ
  have hclosed : IsClosed ((Subtype.val : ↥V.mixedSpan → mixedPi K ι) ⁻¹' mixedBall K ι) :=
    isClosed_mixedBall.preimage continuous_subtype_val
  have hpre : (Φ : mixedPi K (Fin (finrank K V)) → ↥V.mixedSpan) ⁻¹'
      ((Subtype.val : ↥V.mixedSpan → mixedPi K ι) ⁻¹' mixedBall K ι)
      = mixedBall K (Fin (finrank K V)) := by
    rw [← Set.preimage_comp]
    exact preimage_mixedBall_mixedPiMap hA hB
  rw [← hmp.measure_preimage hclosed.measurableSet.nullMeasurableSet, hpre, volume_mixedBall,
    Fintype.card_fin]

end NumberField.mixedEmbedding
end
end BaysSec_209

section BaysSec_210




 

































































 

 public section

noncomputable section

open Finset Height AdmissibleAbsValues

open scoped ENNReal

namespace Height

variable {K : Type*} [Field K] [AdmissibleAbsValues K] {ι : Type*} [Fintype ι] [DecidableEq ι]



 
theorem mulHeight_le_prod_mulHeight₁_div (b : ι → K) (i₀ : ι) (hb : b i₀ ≠ 0) :
    mulHeight b ≤ ∏ i ∈ univ.erase i₀, mulHeight₁ (b i / b i₀) := by
  classical
  have hci₀ : b i₀ / b i₀ = 1 := div_self hb
  have hbc : mulHeight (fun i ↦ b i / b i₀) = mulHeight b := by
    have hsmul : (fun i ↦ b i / b i₀) = (b i₀)⁻¹ • b := by
      funext i
      simp [div_eq_inv_mul, mul_comm]
    rw [hsmul, mulHeight_smul_eq_mulHeight b (inv_ne_zero hb)]
  have hx : ∀ a : {i : ι // i ∈ univ.erase i₀},
      (![b a.val / b i₀, 1] : Fin 2 → K) ≠ 0 := by
    intro a hc0
    have h1 := congrFun hc0 1
    simp at h1
  have htab := mulHeight_fun_prod_eq (x := fun a : {i : ι // i ∈ univ.erase i₀} ↦
    (![b a.val / b i₀, 1] : Fin 2 → K)) hx
  have hcomp : (fun i ↦ b i / b i₀)
      = (fun I : {i : ι // i ∈ univ.erase i₀} → Fin 2 ↦
          ∏ a, (![b a.val / b i₀, 1] : Fin 2 → K) (I a)) ∘
        (fun i ↦ fun a : {i : ι // i ∈ univ.erase i₀} ↦ if a.val = i then 0 else 1) := by
    funext i
    simp only [Function.comp_apply]
    by_cases hi : i = i₀
    · rw [hi, hci₀]
      refine (Finset.prod_eq_one fun a _ ↦ ?_).symm
      have hane : a.val ≠ i₀ := (Finset.mem_erase.mp a.prop).1
      simp [hane]
    · have hmem : i ∈ univ.erase i₀ := Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩
      rw [Finset.prod_eq_single_of_mem (⟨i, hmem⟩ : {i : ι // i ∈ univ.erase i₀})
        (Finset.mem_univ _) (fun a _ ha ↦ ?_)]
      · simp
      · have hav : a.val ≠ i := fun hc2 ↦ ha (Subtype.ext hc2)
        simp [hav]
  rw [← hbc, hcomp]
  refine le_trans (mulHeight_comp_le _ _) ?_
  rw [htab, ← Finset.prod_coe_sort (univ.erase i₀) (fun i ↦ mulHeight₁ (b i / b i₀))]
  exact le_of_eq (Finset.prod_congr rfl fun a _ ↦ (mulHeight₁_eq_mulHeight _).symm)


 
theorem exists_logHeight_le_mul_logHeight₁_div (b : ι → K) (i₀ : ι) (hb : b i₀ ≠ 0)
    (hne : (univ.erase i₀).Nonempty) :
    ∃ i₁, i₁ ≠ i₀ ∧
      logHeight b ≤ (#(univ.erase i₀) : ℝ) * logHeight₁ (b i₁ / b i₀) := by
  classical
  obtain ⟨i₁, hi₁, hmax⟩ :=
    Finset.exists_max_image (univ.erase i₀) (fun i ↦ logHeight₁ (b i / b i₀)) hne
  refine ⟨i₁, (Finset.mem_erase.mp hi₁).1, ?_⟩
  have h1 : logHeight b ≤ ∑ i ∈ univ.erase i₀, logHeight₁ (b i / b i₀) := by
    simp only [logHeight_eq_log_mulHeight, logHeight₁_eq_log_mulHeight₁]
    rw [← Real.log_prod (fun i (_ : i ∈ univ.erase i₀) ↦ (mulHeight₁_pos (b i / b i₀)).ne')]
    exact Real.log_le_log (mulHeight_pos b) (mulHeight_le_prod_mulHeight₁_div b i₀ hb)
  refine h1.trans ?_
  have h2 := Finset.sum_le_card_nsmul (univ.erase i₀) (fun i ↦ logHeight₁ (b i / b i₀))
    (logHeight₁ (b i₁ / b i₀)) hmax
  rwa [nsmul_eq_mul] at h2

end Height


namespace MvPolynomial

 

variable {K : Type*} [Field K] [AdmissibleAbsValues K]

theorem mulHeight_le_of_coeff_subfamily {σ τ : Type*} {P : MvPolynomial σ K}
    {Q : MvPolynomial τ K} (h : ∀ ν ∈ P.support, ∃ μ ∈ Q.support, P.coeff ν = Q.coeff μ) :
    P.mulHeight ≤ Q.mulHeight := by
  classical
  choose f hf hval using h
  rw [MvPolynomial.mulHeight, MvPolynomial.mulHeight,
    Finsupp.mulHeight_eq_mulHeight_subtype P.coeff (le_of_eq rfl),
    Finsupp.mulHeight_eq_mulHeight_subtype Q.coeff (le_of_eq rfl)]
  have key := Height.mulHeight_comp_le
      (fun ν : {ν // ν ∈ P.coeff.support} ↦ (⟨f ν.val ν.prop, hf ν.val ν.prop⟩ :
        {μ // μ ∈ Q.coeff.support}))
      (fun μ : {μ // μ ∈ Q.coeff.support} ↦ Q.coeff μ.val)
  refine le_trans (le_of_eq ?_) key
  exact congrArg Height.mulHeight (baysFunext fun ν ↦ hval ν.val ν.prop)

theorem logHeight_le_of_coeff_subfamily {σ τ : Type*} {P : MvPolynomial σ K}
    {Q : MvPolynomial τ K} (h : ∀ ν ∈ P.support, ∃ μ ∈ Q.support, P.coeff ν = Q.coeff μ) :
    P.logHeight ≤ Q.logHeight :=
  Real.log_le_log (Finsupp.mulHeight_pos _) (mulHeight_le_of_coeff_subfamily h)


 

section Main

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in



 
theorem formIndex_le_of_degree_ratio {n m : ℕ} (hn : 1 ≤ n) (hcard : Fintype.card ι = n + 1)
    {d : Fin (m + 1) → ℕ} (hd1 : ∀ h, 1 ≤ d h)
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1 / 2)
    (hratio : ∀ h : Fin m, (d h.succ : ℝ) ≤ σ * d h.castSucc)
    {r : Fin (m + 1) → ℕ} {P : MvPolynomial (Fin (m + 1) × ι) K} (hP0 : P ≠ 0)
    (hP : IsMultiHomogeneous r P) (hrd : ∀ h, r h ≤ d h)
    {M : Fin (m + 1) → ι → K} (hM : ∀ h, M h ≠ 0)
    (hheight : ∀ h, (n : ℝ) * σ⁻¹ * (P.logHeight + 4 * (m + 1) * d 0 * totalWeight K)
      ≤ d h * Height.logHeight (M h)) :
    formIndex (fun h ↦ (d h : ℝ)) M P
      ≤ ENNReal.ofReal (2 * ((m : ℝ) + 1) * σ ^ ((1 / 2 : ℝ) ^ m)) := by
  classical
  obtain ⟨i₀, hi₀⟩ := exists_forall_apply_ne_zero hM
  obtain ⟨N, hNeq, hN1, hNH⟩ : ∃ N : Fin (m + 1) → ι → K,
      formIndex (fun h ↦ (d h : ℝ)) N P = formIndex (fun h ↦ (d h : ℝ)) M P ∧
        (∀ h, N h (i₀ h) = 1) ∧ (∀ h, Height.logHeight (N h) = Height.logHeight (M h)) :=
    ⟨fun h i ↦ (M h (i₀ h))⁻¹ * M h i, formIndex_smul (fun h ↦ inv_ne_zero (hi₀ h)) P,
      fun h ↦ inv_mul_cancel₀ (hi₀ h),
      fun h ↦ Height.logHeight_smul_eq_logHeight (M h) (inv_ne_zero (hi₀ h))⟩
  have hN0 : ∀ h, N h (i₀ h) ≠ 0 := fun h ↦ by rw [hN1 h]; exact one_ne_zero
  have hchoice : ∀ h, ∃ i₁, i₁ ≠ i₀ h ∧
      Height.logHeight (N h) ≤ (n : ℝ) * Height.logHeight₁ (N h i₁) := by
    intro h
    have hcarde : #(univ.erase (i₀ h)) = n := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard]
      omega
    have hnee : (univ.erase (i₀ h)).Nonempty := by
      rw [← Finset.card_pos, hcarde]
      omega
    obtain ⟨i₁, hi₁ne, hi₁le⟩ :=
      Height.exists_logHeight_le_mul_logHeight₁_div (N h) (i₀ h) (hN0 h) hnee
    exact ⟨i₁, hi₁ne, by rwa [hcarde, hN1 h, div_one] at hi₁le⟩
  choose i₁ hi₁ne hi₁le using hchoice
  obtain ⟨T, hTmem⟩ : ∃ T : Finset (Fin (m + 1) × ι),
      ∀ t : Fin (m + 1) × ι, t ∈ T ↔ (t.2 ≠ i₀ t.1 ∧ t.2 ≠ i₁ t.1) :=
    ⟨univ.filter (fun t ↦ t.2 ≠ i₀ t.1 ∧ t.2 ≠ i₁ t.1), fun t ↦ by simp⟩
  obtain ⟨k, Q, hkzero, hQ0, hQcoeff, hQsupp, ⟨r', hr', hQhom⟩, hidx⟩ :=
    exists_elimination (d := fun h ↦ (d h : ℝ)) (fun _ ↦ Nat.cast_nonneg _) (i₀ := i₀) T
      (fun t htT ↦ ((hTmem t).mp htT).1) N hN0 r P hP0 hP
  have hM1 : ∀ h, zeroOut T N h (i₀ h) = 1 := fun h ↦ by
    rw [zeroOut_apply_of_notMem N (fun hc ↦ ((hTmem _).mp hc).1 rfl), hN1 h]
  have hMi₁ : ∀ h, zeroOut T N h (i₁ h) = N h (i₁ h) := fun h ↦
    zeroOut_apply_of_notMem N (fun hc ↦ ((hTmem _).mp hc).2 rfl)
  have hMdrop : ∀ h i, i ≠ i₀ h → i ≠ i₁ h → zeroOut T N h i = 0 := fun h i h0 h1 ↦
    zeroOut_apply_of_mem N ((hTmem _).mpr ⟨h0, h1⟩)
  have hQdrop : ∀ (h : Fin (m + 1)) (i : ι), i ≠ i₀ h → i ≠ i₁ h →
      ∀ ν ∈ Q.support, ν (h, i) = 0 :=
    fun h i h0 h1 ν hν ↦ hQsupp (h, i) ((hTmem _).mpr ⟨h0, h1⟩) ν hν
  have heq := formIndex_eq_index_deHom i₀ i₁ (d := fun h ↦ (d h : ℝ))
    (fun _ ↦ Nat.cast_nonneg _) hi₁ne hM1 hMdrop hQhom hQdrop
  obtain ⟨hcorr, hsurj⟩ := deHom_coeff_correspondence i₀ i₁ hi₁ne hQhom hQdrop
  have hQ'0 : deHom i₀ i₁ Q ≠ 0 := by
    obtain ⟨ν₀, hν₀⟩ : Q.support.Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr fun hc ↦ hQ0 (support_eq_empty.mp hc)
    intro hc
    refine (mem_support_iff.mp hν₀) ?_
    rw [← hcorr ν₀ hν₀, hc]
    simp
  have hQ'deg : ∀ h, (deHom i₀ i₁ Q).degreeOf h ≤ d h := by
    intro h
    rw [degreeOf_le_iff]
    intro l hl
    obtain ⟨ν, hν, rfl⟩ := hsurj l (mem_support_iff.mp hl)
    rw [blockProj_apply]
    calc ν (h, i₀ h) ≤ ∑ i, ν (h, i) :=
          Finset.single_le_sum (f := fun i ↦ ν (h, i)) (fun _ _ ↦ Nat.zero_le _) (mem_univ _)
      _ = r' h := hQhom (mem_support_iff.mp hν) h
      _ ≤ r h := hr' h
      _ ≤ d h := hrd h
  have hlh : (deHom i₀ i₁ Q).logHeight ≤ P.logHeight := by
    refine logHeight_le_of_coeff_subfamily fun l hl ↦ ?_
    obtain ⟨ν, hν, rfl⟩ := hsurj l (mem_support_iff.mp hl)
    refine ⟨ν + k, ?_, ?_⟩
    · rw [mem_support_iff, ← hQcoeff ν (mem_support_iff.mp hν)]
      exact mem_support_iff.mp hν
    · rw [hcorr ν hν, hQcoeff ν (mem_support_iff.mp hν)]
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hrothheight : ∀ h, (deHom i₀ i₁ Q).logHeight + 4 * (m + 1) * d 0 * totalWeight K
      ≤ σ * (d h * Height.logHeight₁ (-(zeroOut T N h (i₁ h)))) := by
    intro h
    rw [hMi₁ h, Height.logHeight₁_neg]
    have hstep : (n : ℝ) * σ⁻¹ * (P.logHeight + 4 * (m + 1) * d 0 * totalWeight K)
        ≤ (d h : ℝ) * ((n : ℝ) * Height.logHeight₁ (N h (i₁ h))) := by
      refine le_trans (hheight h) ?_
      rw [← hNH h]
      exact mul_le_mul_of_nonneg_left (hi₁le h) (Nat.cast_nonneg _)
    have hA : P.logHeight + 4 * (m + 1) * d 0 * totalWeight K
        ≤ σ * ((d h : ℝ) * Height.logHeight₁ (N h (i₁ h))) := by
      have hfac : (0 : ℝ) < σ / (n : ℝ) := div_pos hσ0 hnpos
      have h3 := mul_le_mul_of_nonneg_left hstep hfac.le
      calc P.logHeight + 4 * (m + 1) * d 0 * totalWeight K
          = (σ / (n : ℝ)) * ((n : ℝ) * σ⁻¹ *
              (P.logHeight + 4 * (m + 1) * d 0 * totalWeight K)) := by
            field_simp
        _ ≤ (σ / (n : ℝ)) * ((d h : ℝ) * ((n : ℝ) * Height.logHeight₁ (N h (i₁ h)))) := h3
        _ = σ * ((d h : ℝ) * Height.logHeight₁ (N h (i₁ h))) := by
            field_simp
    linarith
  have hroth := index_le_of_degree_ratio hd1 hσ0 hσ1 hratio hQ'0 hQ'deg
    (fun h ↦ -(zeroOut T N h (i₁ h))) hrothheight
  rw [← hNeq]
  exact le_trans hidx (le_trans (le_of_eq heq) hroth)

end Main

 

section Acceptance


 
example {K : Type*} [Field K] {m : ℕ} (α : Fin (m + 1) → K) {d : Fin (m + 1) → ℝ}
    (hd : ∀ h, 0 ≤ d h) {r : Fin (m + 1) → ℕ} {Q : MvPolynomial (Fin (m + 1) × Fin 2) K}
    (hQ : IsMultiHomogeneous r Q) :
    formIndex d (fun h ↦ ![-(α h), 1]) Q
      = index d α (deHom (fun _ ↦ 1) (fun _ ↦ 0) Q) := by
  have hvac : ∀ i : Fin 2, i ≠ 1 → i ≠ 0 → False := by decide
  have key := formIndex_eq_index_deHom (M := fun h ↦ ![-(α h), (1 : K)])
    (fun _ : Fin (m + 1) ↦ (1 : Fin 2)) (fun _ ↦ (0 : Fin 2)) hd (fun _ ↦ by decide)
    (fun _ ↦ by simp) (fun _ i h0 h1 ↦ (hvac i h0 h1).elim) hQ
    (fun _ i h0 h1 ↦ (hvac i h0 h1).elim)
  have hα : (fun h ↦ -((![-(α h), (1 : K)] : Fin 2 → K) 0)) = α := by
    funext h
    simp
  rw [hα] at key
  exact key


 
example {K : Type*} [Field K] {κ ι : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {d : κ → ℝ} (hd : ∀ h, 0 ≤ d h) {i₀ : κ → ι} {M : κ → ι → K}
    (hM : ∀ h, M h (i₀ h) ≠ 0) (h₀ : κ) (j : ℕ) :
    formIndex d M (blockForm M h₀ ^ j) = ENNReal.ofReal (j / d h₀) := by
  rw [formIndex_eq_weightedOrder hd hM, map_pow, substFormInv_blockForm hM,
    X_pow_eq_monomial, weightedOrder_monomial one_ne_zero, Finsupp.weight_apply,
    Finsupp.sum_single_index (by simp)]
  simp only [formWeight, ite_true]
  rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    div_eq_mul_inv]

end Acceptance

end MvPolynomial
end
end
end BaysSec_210

section BaysSec_211




 



































































 

 public section

open Height MvPolynomial

namespace NumberField

variable {K F : Type*} [Field K] [NumberField K] [Field F] [Algebra K F]



 
noncomputable def localApprox (Sinf : Finset (InfinitePlace K)) (Sfin : Finset (FinitePlace K))
    (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ) (α : AbsoluteValue K ℝ → F)
    (a : ↥Sinf ⊕ ↥Sfin) (β : K) : ℝ :=
  min 1 (w (sPlaceAbsValue a) (algebraMap K F β - α (sPlaceAbsValue a))) ^ sPlaceWeight a

theorem localApprox_nonneg (Sinf : Finset (InfinitePlace K)) (Sfin : Finset (FinitePlace K))
    (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ) (α : AbsoluteValue K ℝ → F)
    (a : ↥Sinf ⊕ ↥Sfin) (β : K) : 0 ≤ localApprox Sinf Sfin w α a β :=
  pow_nonneg (le_min zero_le_one ((w _).nonneg _)) _

theorem localApprox_le_one (Sinf : Finset (InfinitePlace K)) (Sfin : Finset (FinitePlace K))
    (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ) (α : AbsoluteValue K ℝ → F)
    (a : ↥Sinf ⊕ ↥Sfin) (β : K) : localApprox Sinf Sfin w α a β ≤ 1 :=
  pow_le_one₀ (le_min zero_le_one ((w _).nonneg _)) (min_le_left _ _)


 
theorem prod_localApprox (Sinf : Finset (InfinitePlace K)) (Sfin : Finset (FinitePlace K))
    (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ) (α : AbsoluteValue K ℝ → F) (β : K) :
    ∏ a, localApprox Sinf Sfin w α a β
      = (∏ v ∈ Sinf, min 1 (w v.1 (algebraMap K F β - α v.1)) ^ v.mult)
        * ∏ v ∈ Sfin, min 1 (w v.1 (algebraMap K F β - α v.1)) := by
  rw [Fintype.prod_sum_type]
  congr 1
  · rw [← Finset.prod_coe_sort Sinf fun v ↦ min 1 (w v.1 (algebraMap K F β - α v.1)) ^ v.mult]
    rfl
  · rw [← Finset.prod_coe_sort Sfin fun v ↦ min 1 (w v.1 (algebraMap K F β - α v.1))]
    exact Finset.prod_congr rfl fun v _ ↦ pow_one _



 
theorem roth_key_inequality
    {Sinf : Finset (InfinitePlace K)} {Sfin : Finset (FinitePlace K)}
    {w : AbsoluteValue K ℝ → AbsoluteValue F ℝ}
    (hw : ∀ a : ↥Sinf ⊕ ↥Sfin, (w (sPlaceAbsValue a)).LiesOver (sPlaceAbsValue a))
    {ι : Type*} [Fintype ι] (α : ι → AbsoluteValue K ℝ → F)
    {d : ι → ℕ} (hd : ∀ j, 0 < d j)
    {Q : MvPolynomial ι K} (hQdeg : ∀ j, Q.degreeOf j ≤ d j)
    {β : ι → K} (hQβ : eval β Q ≠ 0)
    {T : ℝ}
    (hindex : ∀ a : ↥Sinf ⊕ ↥Sfin, ENNReal.ofReal T
      ≤ index (fun j ↦ (d j : ℝ)) (fun j ↦ α j (sPlaceAbsValue a)) (Q.map (algebraMap K F)))
    {lam : (↥Sinf ⊕ ↥Sfin) → ℝ} (hlam0 : ∀ a, 0 ≤ lam a)
    {κ D : ℝ} (hκ0 : 0 ≤ κ) (hD0 : 0 ≤ D)
    (hlocal : ∀ j a, localApprox Sinf Sfin w (α j) a (β j) ≤ mulHeight₁ (β j) ^ (-κ * lam a))
    (hDd : ∀ j, D ≤ (d j : ℝ) * logHeight₁ (β j))
    {Cα : ι → ℝ} (hCα1 : ∀ j, 1 ≤ Cα j)
    (hCα : ∀ (a : ↥Sinf ⊕ ↥Sfin) j, w (sPlaceAbsValue a) (α j (sPlaceAbsValue a)) ≤ Cα j) :
    κ * (∑ a, lam a) * T * D
      ≤ ((totalWeight K : ℝ) + 2 * ∑ a : ↥Sinf ⊕ ↥Sfin, (sPlaceWeight a : ℝ))
            * ∑ j, Real.log ((d j : ℝ) + 1)
        + (∑ a : ↥Sinf ⊕ ↥Sfin, (sPlaceWeight a : ℝ))
            * ∑ j, (d j : ℝ) * (Real.log 4 + 2 * Real.log (Cα j))
        + Real.log Q.mulHeight + ∑ j, (d j : ℝ) * logHeight₁ (β j) := by
  classical
  set n : ℕ := ∑ j, d j with hndef
  set Wsum : ℕ := ∑ a : ↥Sinf ⊕ ↥Sfin, sPlaceWeight a with hWdef
  set Mbox : ℝ := ∏ j, ((d j : ℝ) + 1) with hMboxdef
  set Pα : ℝ := ∏ j, Cα j ^ (2 * d j) with hPαdef
  have hMbox1 : (1 : ℝ) ≤ Mbox := by
    rw [hMboxdef]
    calc (1 : ℝ) = ∏ _j : ι, (1 : ℝ) := by simp
      _ ≤ ∏ j, ((d j : ℝ) + 1) :=
        Finset.prod_le_prod₀ (fun j _ ↦ zero_le_one)
          (fun j _ ↦ le_add_of_nonneg_left (Nat.cast_nonneg (d j)))
  have hMbox0 : (0 : ℝ) < Mbox := lt_of_lt_of_le zero_lt_one hMbox1
  have hCα0 : ∀ j, (0 : ℝ) < Cα j := fun j ↦ lt_of_lt_of_le zero_lt_one (hCα1 j)
  have hPα0 : (0 : ℝ) < Pα := Finset.prod_pos fun j _ ↦ pow_pos (hCα0 j) _
  have hQ0 : Q ≠ 0 := fun h ↦ hQβ (by rw [h, map_zero])
  
  have hxbox0 : (fun I ↦ Q.coeff (boxMonomial d I)) ≠ (0 : (∀ j, Fin (d j + 1)) → K) := by
    obtain ⟨μ, hμ⟩ := support_nonempty.mpr hQ0
    obtain ⟨I, rfl⟩ := mem_range_boxMonomial_of_mem_support hQdeg hμ
    exact fun h ↦ (mem_support_iff.mp hμ) (congrFun h I)
  have hiSup : ∀ v : AbsoluteValue K ℝ,
      (⨆ I : (∀ j, Fin (d j + 1)), v (Q.coeff (boxMonomial d I))) = ⨆ μ, v (Q.coeff μ) :=
    fun v ↦ iSup_coeff_boxMonomial v hQdeg
  have hming : ∀ (a : ↥Sinf ⊕ ↥Sfin) (j : ι),
      0 ≤ min 1 (w (sPlaceAbsValue a) (algebraMap K F (β j) - α j (sPlaceAbsValue a))) :=
    fun a j ↦ le_min zero_le_one ((w _).nonneg _)
  
  have hex : ∀ a : ↥Sinf ⊕ ↥Sfin, ∃ μ : ι →₀ ℕ,
      (T ≤ μ.sum fun j k ↦ (k : ℝ) / d j) ∧
      sPlaceAbsValue a (eval β Q)
        ≤ Mbox * (⨆ I : (∀ j, Fin (d j + 1)), sPlaceAbsValue a (Q.coeff (boxMonomial d I)))
          * (∏ j, max (sPlaceAbsValue a (β j)) 1 ^ d j)
          * (Mbox * 4 ^ n
              * (∏ j, max (w (sPlaceAbsValue a) (α j (sPlaceAbsValue a))) 1 ^ d j) ^ 2
            * ∏ j, min 1 (w (sPlaceAbsValue a)
                (algebraMap K F (β j) - α j (sPlaceAbsValue a))) ^ μ j) := by
    intro a
    obtain ⟨μ, _, hμne, hμb⟩ :=
      exists_apply_eval_le_of_liesOver (hw a) hQdeg (fun j ↦ α j (sPlaceAbsValue a)) hQβ
    refine ⟨μ, ?_, ?_⟩
    · have h1 : index (fun j ↦ (d j : ℝ)) (fun j ↦ α j (sPlaceAbsValue a))
          (Q.map (algebraMap K F)) ≤ ENNReal.ofReal (μ.sum fun j k ↦ (k : ℝ) / d j) :=
        index_le _ hμne
      have hnn : (0 : ℝ) ≤ μ.sum fun j k ↦ (k : ℝ) / d j :=
        Finset.sum_nonneg fun j _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      exact (ENNReal.ofReal_le_ofReal_iff hnn).mp (le_trans (hindex a) h1)
    · rw [hiSup, hndef, hMboxdef]
      exact hμb
  choose ν hνT hνbound using hex
  
  have hg0 : ∀ a : ↥Sinf ⊕ ↥Sfin,
      0 ≤ Mbox * 4 ^ n * (∏ j, max (w (sPlaceAbsValue a) (α j (sPlaceAbsValue a))) 1 ^ d j) ^ 2
        * ∏ j, min 1 (w (sPlaceAbsValue a)
            (algebraMap K F (β j) - α j (sPlaceAbsValue a))) ^ ν a j := fun a ↦
    mul_nonneg (mul_nonneg (mul_nonneg hMbox0.le (by positivity))
        (pow_nonneg (Finset.prod_nonneg fun j _ ↦
          pow_nonneg (le_trans zero_le_one (le_max_right _ _)) _) _))
      (Finset.prod_nonneg fun j _ ↦ pow_nonneg (hming a j) _)
  have hglob := one_le_of_forall_apply_le_sum hQβ hxbox0 β d hMbox1 hg0
    (fun v : InfinitePlace K ↦ by
      have h := apply_eval_le v.1 hQdeg β
      rw [← hiSup v.1] at h
      simpa only [InfinitePlace.coe_apply] using h)
    (fun v : FinitePlace K ↦ by
      have h := apply_eval_le_of_isNonarchimedean (v := v.1) (FinitePlace.add_le v) hQdeg β
      rw [← hiSup v.1] at h
      simpa only [FinitePlace.coe_apply] using h)
    hνbound
  rw [← mulHeight_eq_mulHeight_coeff_box Q hQdeg] at hglob
  
  have hstep : ∀ a : ↥Sinf ⊕ ↥Sfin,
      (Mbox * (Mbox * 4 ^ n
          * (∏ j, max (w (sPlaceAbsValue a) (α j (sPlaceAbsValue a))) 1 ^ d j) ^ 2
        * ∏ j, min 1 (w (sPlaceAbsValue a)
            (algebraMap K F (β j) - α j (sPlaceAbsValue a))) ^ ν a j)) ^ sPlaceWeight a
      ≤ (Mbox ^ 2 * 4 ^ n * Pα) ^ sPlaceWeight a
        * ∏ j, localApprox Sinf Sfin w (α j) a (β j) ^ ν a j := by
    intro a
    have hmax : (∏ j, max (w (sPlaceAbsValue a) (α j (sPlaceAbsValue a))) 1 ^ d j) ^ 2 ≤ Pα := by
      rw [← Finset.prod_pow, hPαdef]
      refine Finset.prod_le_prod₀ (fun j _ ↦ pow_nonneg (pow_nonneg
        (le_trans zero_le_one (le_max_right _ _)) _) _) fun j _ ↦ ?_
      rw [← pow_mul, Nat.mul_comm]
      exact pow_le_pow_left₀ (le_trans zero_le_one (le_max_right _ _))
        (max_le (hCα a j) (hCα1 j)) _
    have heq : Mbox * (Mbox * 4 ^ n
          * (∏ j, max (w (sPlaceAbsValue a) (α j (sPlaceAbsValue a))) 1 ^ d j) ^ 2
        * ∏ j, min 1 (w (sPlaceAbsValue a)
            (algebraMap K F (β j) - α j (sPlaceAbsValue a))) ^ ν a j)
        = (Mbox ^ 2 * 4 ^ n
            * (∏ j, max (w (sPlaceAbsValue a) (α j (sPlaceAbsValue a))) 1 ^ d j) ^ 2)
          * ∏ j, min 1 (w (sPlaceAbsValue a)
              (algebraMap K F (β j) - α j (sPlaceAbsValue a))) ^ ν a j := by ring
    have hlast : (∏ j, min 1 (w (sPlaceAbsValue a)
          (algebraMap K F (β j) - α j (sPlaceAbsValue a))) ^ ν a j) ^ sPlaceWeight a
        = ∏ j, localApprox Sinf Sfin w (α j) a (β j) ^ ν a j := by
      rw [← Finset.prod_pow]
      exact Finset.prod_congr rfl fun j _ ↦ by
        rw [localApprox, ← pow_mul, ← pow_mul, Nat.mul_comm]
    rw [heq, mul_pow, hlast]
    refine mul_le_mul_of_nonneg_right ?_
      (Finset.prod_nonneg fun j _ ↦ pow_nonneg (localApprox_nonneg _ _ _ _ _ _) _)
    refine pow_le_pow_left₀ (by positivity) ?_ _
    exact mul_le_mul_of_nonneg_left hmax (by positivity)
  
  have hTD : ∀ a : ↥Sinf ⊕ ↥Sfin, T * D ≤ ∑ j, (ν a j : ℝ) * logHeight₁ (β j) := by
    intro a
    have hsum : ((ν a).sum fun j k ↦ (k : ℝ) / d j) = ∑ j, (ν a j : ℝ) / d j :=
      Finsupp.sum_fintype _ _ fun j ↦ by simp
    have h1 : ∀ j, ((ν a j : ℝ) / d j) * D ≤ (ν a j : ℝ) * logHeight₁ (β j) := by
      intro j
      have hd0 : (0 : ℝ) < d j := by exact_mod_cast hd j
      have hq : (0 : ℝ) ≤ (ν a j : ℝ) / d j := div_nonneg (Nat.cast_nonneg _) hd0.le
      calc ((ν a j : ℝ) / d j) * D ≤ ((ν a j : ℝ) / d j) * ((d j : ℝ) * logHeight₁ (β j)) :=
            mul_le_mul_of_nonneg_left (hDd j) hq
        _ = (ν a j : ℝ) * logHeight₁ (β j) := by field_simp
    calc T * D ≤ (∑ j, (ν a j : ℝ) / d j) * D := by
          refine mul_le_mul_of_nonneg_right ?_ hD0
          rw [← hsum]
          exact hνT a
      _ = ∑ j, ((ν a j : ℝ) / d j) * D := Finset.sum_mul _ _ _
      _ ≤ ∑ j, (ν a j : ℝ) * logHeight₁ (β j) := Finset.sum_le_sum fun j _ ↦ h1 j
  have hsmall : ∀ a : ↥Sinf ⊕ ↥Sfin, (∏ j, localApprox Sinf Sfin w (α j) a (β j) ^ ν a j)
      ≤ Real.exp (-(κ * lam a * (T * D))) := by
    intro a
    have hc : (0 : ℝ) ≤ κ * lam a := mul_nonneg hκ0 (hlam0 a)
    have hterm : ∀ j, localApprox Sinf Sfin w (α j) a (β j) ^ ν a j
        ≤ Real.exp (-(κ * lam a) * ((ν a j : ℝ) * logHeight₁ (β j))) := by
      intro j
      have hH : (0 : ℝ) < mulHeight₁ (β j) := mulHeight₁_pos _
      calc localApprox Sinf Sfin w (α j) a (β j) ^ ν a j
          ≤ (mulHeight₁ (β j) ^ (-κ * lam a)) ^ ν a j :=
            pow_le_pow_left₀ (localApprox_nonneg _ _ _ _ _ _) (hlocal j a) _
        _ = Real.exp (-(κ * lam a) * ((ν a j : ℝ) * logHeight₁ (β j))) := by
            rw [← Real.rpow_natCast (mulHeight₁ (β j) ^ (-κ * lam a)) (ν a j),
              ← Real.rpow_mul hH.le, Real.rpow_def_of_pos hH, logHeight₁_eq_log_mulHeight₁]
            ring_nf
    calc (∏ j, localApprox Sinf Sfin w (α j) a (β j) ^ ν a j)
        ≤ ∏ j, Real.exp (-(κ * lam a) * ((ν a j : ℝ) * logHeight₁ (β j))) :=
          Finset.prod_le_prod₀ (fun j _ ↦ pow_nonneg (localApprox_nonneg _ _ _ _ _ _) _)
            fun j _ ↦ hterm j
      _ = Real.exp (∑ j, -(κ * lam a) * ((ν a j : ℝ) * logHeight₁ (β j))) :=
          (Real.exp_sum _ _).symm
      _ ≤ Real.exp (-(κ * lam a * (T * D))) := by
          refine Real.exp_le_exp.mpr ?_
          rw [← Finset.mul_sum, neg_mul]
          exact neg_le_neg (mul_le_mul_of_nonneg_left (hTD a) hc)
  have hsmallprod : (∏ a : ↥Sinf ⊕ ↥Sfin, ∏ j, localApprox Sinf Sfin w (α j) a (β j) ^ ν a j)
      ≤ Real.exp (-(κ * (∑ a : ↥Sinf ⊕ ↥Sfin, lam a) * T * D)) := by
    calc (∏ a : ↥Sinf ⊕ ↥Sfin, ∏ j, localApprox Sinf Sfin w (α j) a (β j) ^ ν a j)
        ≤ ∏ a : ↥Sinf ⊕ ↥Sfin, Real.exp (-(κ * lam a * (T * D))) :=
          Finset.prod_le_prod₀ (fun a _ ↦ Finset.prod_nonneg fun j _ ↦
            pow_nonneg (localApprox_nonneg _ _ _ _ _ _) _) fun a _ ↦ hsmall a
      _ = Real.exp (∑ a : ↥Sinf ⊕ ↥Sfin, -(κ * lam a * (T * D))) := (Real.exp_sum _ _).symm
      _ = Real.exp (-(κ * (∑ a : ↥Sinf ⊕ ↥Sfin, lam a) * T * D)) := by
          congr 1
          have hrw : ∀ a : ↥Sinf ⊕ ↥Sfin, -(κ * lam a * (T * D)) = lam a * (-(κ * (T * D))) :=
            fun a ↦ by ring
          simp only [hrw, ← Finset.sum_mul]
          ring
  
  have hbase0 : (0 : ℝ) < Mbox ^ 2 * 4 ^ n * Pα :=
    mul_pos (mul_pos (pow_pos hMbox0 2) (by positivity)) hPα0
  have hprodS : (∏ a : ↥Sinf ⊕ ↥Sfin,
      (Mbox * (Mbox * 4 ^ n
          * (∏ j, max (w (sPlaceAbsValue a) (α j (sPlaceAbsValue a))) 1 ^ d j) ^ 2
        * ∏ j, min 1 (w (sPlaceAbsValue a)
            (algebraMap K F (β j) - α j (sPlaceAbsValue a))) ^ ν a j)) ^ sPlaceWeight a)
      ≤ (Mbox ^ 2 * 4 ^ n * Pα) ^ Wsum
        * Real.exp (-(κ * (∑ a : ↥Sinf ⊕ ↥Sfin, lam a) * T * D)) := by
    calc (∏ a : ↥Sinf ⊕ ↥Sfin,
        (Mbox * (Mbox * 4 ^ n
            * (∏ j, max (w (sPlaceAbsValue a) (α j (sPlaceAbsValue a))) 1 ^ d j) ^ 2
          * ∏ j, min 1 (w (sPlaceAbsValue a)
              (algebraMap K F (β j) - α j (sPlaceAbsValue a))) ^ ν a j)) ^ sPlaceWeight a)
        ≤ ∏ a : ↥Sinf ⊕ ↥Sfin, ((Mbox ^ 2 * 4 ^ n * Pα) ^ sPlaceWeight a
            * ∏ j, localApprox Sinf Sfin w (α j) a (β j) ^ ν a j) :=
          Finset.prod_le_prod₀ (fun a _ ↦ pow_nonneg (mul_nonneg hMbox0.le (hg0 a)) _)
            fun a _ ↦ hstep a
      _ = (Mbox ^ 2 * 4 ^ n * Pα) ^ Wsum
            * ∏ a : ↥Sinf ⊕ ↥Sfin, ∏ j, localApprox Sinf Sfin w (α j) a (β j) ^ ν a j := by
          rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← hWdef]
      _ ≤ (Mbox ^ 2 * 4 ^ n * Pα) ^ Wsum
            * Real.exp (-(κ * (∑ a : ↥Sinf ⊕ ↥Sfin, lam a) * T * D)) :=
          mul_le_mul_of_nonneg_left hsmallprod (pow_nonneg hbase0.le _)
  
  have hQh0 : (0 : ℝ) < Q.mulHeight := MvPolynomial.mulHeight_pos Q
  have hprodH0 : (0 : ℝ) < ∏ j, mulHeight₁ (β j) ^ d j :=
    Finset.prod_pos fun j _ ↦ pow_pos (mulHeight₁_pos _) _
  have hA0 : (0 : ℝ) < Mbox ^ totalWeight K * Q.mulHeight * (∏ j, mulHeight₁ (β j) ^ d j) :=
    mul_pos (mul_pos (pow_pos hMbox0 _) hQh0) hprodH0
  have hB0 : (0 : ℝ) < (Mbox ^ 2 * 4 ^ n * Pα) ^ Wsum := pow_pos hbase0 _
  have hfinal : 1 ≤ (Mbox ^ totalWeight K * Q.mulHeight * (∏ j, mulHeight₁ (β j) ^ d j))
      * ((Mbox ^ 2 * 4 ^ n * Pα) ^ Wsum
        * Real.exp (-(κ * (∑ a : ↥Sinf ⊕ ↥Sfin, lam a) * T * D))) :=
    le_trans hglob (mul_le_mul_of_nonneg_left hprodS hA0.le)
  have hexp : Real.exp (κ * (∑ a : ↥Sinf ⊕ ↥Sfin, lam a) * T * D)
      ≤ Mbox ^ totalWeight K * Q.mulHeight * (∏ j, mulHeight₁ (β j) ^ d j)
        * (Mbox ^ 2 * 4 ^ n * Pα) ^ Wsum := by
    calc Real.exp (κ * (∑ a : ↥Sinf ⊕ ↥Sfin, lam a) * T * D)
        = 1 * Real.exp (κ * (∑ a : ↥Sinf ⊕ ↥Sfin, lam a) * T * D) := (one_mul _).symm
      _ ≤ ((Mbox ^ totalWeight K * Q.mulHeight * (∏ j, mulHeight₁ (β j) ^ d j))
            * ((Mbox ^ 2 * 4 ^ n * Pα) ^ Wsum
              * Real.exp (-(κ * (∑ a : ↥Sinf ⊕ ↥Sfin, lam a) * T * D))))
            * Real.exp (κ * (∑ a : ↥Sinf ⊕ ↥Sfin, lam a) * T * D) :=
          mul_le_mul_of_nonneg_right hfinal (Real.exp_pos _).le
      _ = (Mbox ^ totalWeight K * Q.mulHeight * (∏ j, mulHeight₁ (β j) ^ d j)
            * (Mbox ^ 2 * 4 ^ n * Pα) ^ Wsum)
            * (Real.exp (-(κ * (∑ a : ↥Sinf ⊕ ↥Sfin, lam a) * T * D))
              * Real.exp (κ * (∑ a : ↥Sinf ⊕ ↥Sfin, lam a) * T * D)) := by ring
      _ = Mbox ^ totalWeight K * Q.mulHeight * (∏ j, mulHeight₁ (β j) ^ d j)
            * (Mbox ^ 2 * 4 ^ n * Pα) ^ Wsum := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  
  have hM0 : Mbox ≠ 0 := hMbox0.ne'
  have hlog := Real.log_le_log (Real.exp_pos _) hexp
  rw [Real.log_exp] at hlog
  have e1 : Real.log (Mbox ^ totalWeight K) = (totalWeight K : ℝ) * Real.log Mbox :=
    Real.log_pow _ _
  have e2 : Real.log (∏ j, mulHeight₁ (β j) ^ d j) = ∑ j, (d j : ℝ) * logHeight₁ (β j) := by
    rw [Real.log_prod fun j _ ↦ pow_ne_zero (d j) (mulHeight₁_pos (β j)).ne']
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [Real.log_pow, logHeight₁_eq_log_mulHeight₁]
  have ePα : Real.log Pα = ∑ j, 2 * (d j : ℝ) * Real.log (Cα j) := by
    rw [hPαdef, Real.log_prod fun j _ ↦ pow_ne_zero _ (hCα0 j).ne']
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [Real.log_pow]
      push_cast
      ring
  have e3 : Real.log ((Mbox ^ 2 * 4 ^ n * Pα) ^ Wsum)
      = (Wsum : ℝ) * (2 * Real.log Mbox + (n : ℝ) * Real.log 4 + Real.log Pα) := by
    rw [Real.log_pow, Real.log_mul (mul_pos (pow_pos hMbox0 2) (by positivity)).ne' hPα0.ne',
      Real.log_mul (pow_ne_zero _ hM0) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    ring
  rw [Real.log_mul hA0.ne' hB0.ne',
    Real.log_mul (mul_pos (pow_pos hMbox0 _) hQh0).ne' hprodH0.ne',
    Real.log_mul (pow_ne_zero _ hM0) hQh0.ne', e1, e2, e3, ePα] at hlog
  have hlogMbox : Real.log Mbox = ∑ j, Real.log ((d j : ℝ) + 1) := by
    rw [hMboxdef, Real.log_prod fun j _ ↦ by positivity]
  have hncast : (n : ℝ) = ∑ j, (d j : ℝ) := by rw [hndef]; push_cast; ring
  have hWcast : (Wsum : ℝ) = ∑ a : ↥Sinf ⊕ ↥Sfin, (sPlaceWeight a : ℝ) := by
    rw [hWdef]; push_cast; ring
  have hsplit : ∑ j, (d j : ℝ) * (Real.log 4 + 2 * Real.log (Cα j))
      = (∑ j, (d j : ℝ)) * Real.log 4 + ∑ j, 2 * (d j : ℝ) * Real.log (Cα j) := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hlogMbox, hncast, hWcast] at hlog
  rw [hsplit]
  linarith [hlog]

end NumberField

end
end BaysSec_211
