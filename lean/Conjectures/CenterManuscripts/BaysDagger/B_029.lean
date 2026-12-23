import Mathlib
import Conjectures.CenterManuscripts.BaysDagger.ZAnti
import Conjectures.CenterManuscripts.BaysDagger.B_018
import Conjectures.CenterManuscripts.BaysDagger.B_027
import Conjectures.CenterManuscripts.BaysDagger.B_028
import Conjectures.CenterManuscripts.BaysDagger.B_022
import Conjectures.CenterManuscripts.BaysDagger.B_012
import Conjectures.CenterManuscripts.BaysDagger.B_028
import Conjectures.CenterManuscripts.BaysDagger.B_028
import Conjectures.CenterManuscripts.BaysDagger.B_020
import Conjectures.CenterManuscripts.BaysDagger.B_000
import Conjectures.CenterManuscripts.BaysDagger.B_007

section BaysSec_215




 













































































 

public section

open MeasureTheory Measure Set ENNReal Pointwise
open scoped Real

namespace NumberField.mixedEmbedding

open Module MeasureTheory NumberField NumberField.InfinitePlace

variable (K : Type*) [Field K] [NumberField K] (κ : Type*) [Fintype κ]


 
 def mixedBlock : mixedIndex K κ →
    ({w : InfinitePlace K // IsReal w} × κ) ⊕ ({w : InfinitePlace K // IsComplex w} × κ) :=
  Sum.elim Sum.inl fun q ↦ Sum.inr (q.1, Sum.elim id id q.2)

variable {K κ}

omit [Fintype κ] in
 
def realBlockEquiv (w : {w : InfinitePlace K // IsReal w}) (j : κ) :
    {idx : mixedIndex K κ // mixedBlock K κ idx = Sum.inl (w, j)} ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨Sum.inl (w, j), rfl⟩
  left_inv := by
    rintro ⟨idx | idx, hidx⟩
    · refine Subtype.ext ?_
      simpa [mixedBlock] using hidx.symm
    · simp [mixedBlock] at hidx
  right_inv _ := rfl

omit [Fintype κ] in
 
def complexBlockEquiv (w : {w : InfinitePlace K // IsComplex w}) (j : κ) :
    {idx : mixedIndex K κ // mixedBlock K κ idx = Sum.inr (w, j)} ≃ (Unit ⊕ Unit) where
  toFun a :=
    Sum.elim (fun _ ↦ Sum.inl ())
      (fun q ↦ Sum.elim (fun _ ↦ Sum.inl ()) (fun _ ↦ Sum.inr ()) q.2) a.1
  invFun := Sum.elim (fun _ ↦ ⟨Sum.inr (w, Sum.inl j), rfl⟩)
    fun _ ↦ ⟨Sum.inr (w, Sum.inr j), rfl⟩
  left_inv := by
    rintro ⟨idx | ⟨w', s | s⟩, hidx⟩
    · simp [mixedBlock] at hidx
    · refine Subtype.ext ?_
      simp only [mixedBlock, Sum.elim_inr, Sum.inr.injEq, Prod.mk.injEq, Sum.elim_inl,
        id_eq] at hidx
      simp [hidx.1, hidx.2]
    · refine Subtype.ext ?_
      simp only [mixedBlock, Sum.elim_inr, Sum.inr.injEq, Prod.mk.injEq, Sum.elim_inr,
        id_eq] at hidx
      simp [hidx.1, hidx.2]
  right_inv := by rintro (⟨⟩ | ⟨⟩) <;> rfl


open scoped Classical in
omit [Fintype κ] [NumberField K] in
theorem card_realBlock (w : {w : InfinitePlace K // IsReal w}) (j : κ)
    [Fintype {idx : mixedIndex K κ // mixedBlock K κ idx = Sum.inl (w, j)}] :
    Fintype.card {idx : mixedIndex K κ // mixedBlock K κ idx = Sum.inl (w, j)} = 1 := by
  rw [Fintype.card_congr (realBlockEquiv w j), Fintype.card_punit]

open scoped Classical in
omit [Fintype κ] [NumberField K] in
theorem card_complexBlock (w : {w : InfinitePlace K // IsComplex w}) (j : κ)
    [Fintype {idx : mixedIndex K κ // mixedBlock K κ idx = Sum.inr (w, j)}] :
    Fintype.card {idx : mixedIndex K κ // mixedBlock K κ idx = Sum.inr (w, j)} = 2 := by
  rw [Fintype.card_congr (complexBlockEquiv w j)]
  simp

open scoped Classical in
omit [Fintype κ] [NumberField K] in
theorem sum_realBlock (w : {w : InfinitePlace K // IsReal w}) (j : κ)
    [Fintype {idx : mixedIndex K κ // mixedBlock K κ idx = Sum.inl (w, j)}]
    (f : mixedIndex K κ → ℝ) :
    ∑ idx : {idx : mixedIndex K κ // mixedBlock K κ idx = Sum.inl (w, j)}, f idx
      = f (Sum.inl (w, j)) := by
  rw [← Equiv.sum_comp (realBlockEquiv w j).symm
    (fun idx : {idx : mixedIndex K κ // mixedBlock K κ idx = Sum.inl (w, j)} ↦ f idx)]
  simp [realBlockEquiv]

open scoped Classical in
omit [Fintype κ] [NumberField K] in
theorem sum_complexBlock (w : {w : InfinitePlace K // IsComplex w}) (j : κ)
    [Fintype {idx : mixedIndex K κ // mixedBlock K κ idx = Sum.inr (w, j)}]
    (f : mixedIndex K κ → ℝ) :
    ∑ idx : {idx : mixedIndex K κ // mixedBlock K κ idx = Sum.inr (w, j)}, f idx
      = f (Sum.inr (w, Sum.inl j)) + f (Sum.inr (w, Sum.inr j)) := by
  rw [← Equiv.sum_comp (complexBlockEquiv w j).symm
    (fun idx : {idx : mixedIndex K κ // mixedBlock K κ idx = Sum.inr (w, j)} ↦ f idx)]
  simp [complexBlockEquiv]

variable (K κ)

open scoped Classical in
 
 noncomputable def realCoord (w : {w : InfinitePlace K // IsReal w}) (j : κ) :
    mixedPi K κ →ₗ[ℝ] ℝ where
  toFun x := realPart K κ w x j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

open scoped Classical in
 
 noncomputable def complexCoord (w : {w : InfinitePlace K // IsComplex w}) (j : κ) :
    mixedPi K κ →ₗ[ℝ] ℂ where
  toFun x := complexPart K κ w x j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

open scoped Classical in

 
 noncomputable def mixedCube : Set (mixedPi K κ) :=
  (⋂ (w : {w : InfinitePlace K // IsReal w}) (j : κ),
      realCoord K κ w j ⁻¹' Metric.closedBall 0 (ballRadius 1)) ∩
    ⋂ (w : {w : InfinitePlace K // IsComplex w}) (j : κ),
      complexCoord K κ w j ⁻¹' Metric.closedBall 0 (ballRadius 2)

variable {K κ}

open scoped Classical in
omit [Fintype κ] in
theorem mem_mixedCube {x : mixedPi K κ} :
    x ∈ mixedCube K κ ↔ (∀ w j, |realCoord K κ w j x| ≤ ballRadius 1) ∧
      ∀ w j, ‖complexCoord K κ w j x‖ ≤ ballRadius 2 := by
  simp [mixedCube, Real.norm_eq_abs]

private theorem bp215_sq_norm_complex_mk (a b : ℝ) : ‖(⟨a, b⟩ : ℂ)‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_mk]; ring

open scoped Classical in
theorem preimage_mixedCube_mixedPiIsometry :
    (mixedPiIsometry K κ) ⁻¹' mixedCube K κ = prodBall (mixedBlock K κ) := by
  ext c
  have hR : ∀ (w : {w : InfinitePlace K // IsReal w}) (j : κ),
      (|realCoord K κ w j (mixedPiIsometry K κ c)| ≤ ballRadius 1)
        ↔ (∑ idx : {idx : mixedIndex K κ // mixedBlock K κ idx = Sum.inl (w, j)},
              WithLp.ofLp c ↑idx ^ 2
            ≤ ballRadius (Fintype.card
                {idx : mixedIndex K κ // mixedBlock K κ idx = Sum.inl (w, j)}) ^ 2) := by
    intro w j
    rw [card_realBlock, sum_realBlock w j (fun idx ↦ WithLp.ofLp c idx ^ 2),
      ← sq_le_sq_iff_abs_le (ballRadius_pos 1).le]
    rfl
  have hC : ∀ (w : {w : InfinitePlace K // IsComplex w}) (j : κ),
      (‖complexCoord K κ w j (mixedPiIsometry K κ c)‖ ≤ ballRadius 2)
        ↔ (∑ idx : {idx : mixedIndex K κ // mixedBlock K κ idx = Sum.inr (w, j)},
              WithLp.ofLp c ↑idx ^ 2
            ≤ ballRadius (Fintype.card
                {idx : mixedIndex K κ // mixedBlock K κ idx = Sum.inr (w, j)}) ^ 2) := by
    intro w j
    rw [card_complexBlock, sum_complexBlock w j (fun idx ↦ WithLp.ofLp c idx ^ 2),
      ← bp215_sq_norm_complex_mk, sq_le_sq_iff_abs_le (ballRadius_pos 2).le, abs_norm]
    rfl
  rw [Set.mem_preimage, mem_mixedCube]
  change _ ↔ ∀ k, _
  rw [Sum.forall]
  refine and_congr ?_ ?_
  · rw [Prod.forall]
    exact forall_congr' fun w ↦ forall_congr' fun j ↦ hR w j
  · rw [Prod.forall]
    exact forall_congr' fun w ↦ forall_congr' fun j ↦ hC w j


open scoped Classical in
theorem sq_norm_realPart (w : {w : InfinitePlace K // IsReal w}) (x : mixedPi K κ) :
    ‖realPart K κ w x‖ ^ 2 = ∑ j, realCoord K κ w j x ^ 2 := by
  rw [realPart_apply, EuclideanSpace.sq_norm_toLp]
  rfl

open scoped Classical in
theorem sq_norm_complexPart (w : {w : InfinitePlace K // IsComplex w}) (x : mixedPi K κ) :
    ‖complexPart K κ w x‖ ^ 2 = ∑ j, ‖complexCoord K κ w j x‖ ^ 2 := by
  rw [complexPart_apply, EuclideanSpace.sq_norm_toLp_complex]
  exact Finset.sum_congr rfl fun j _ ↦ (Complex.sq_norm _).symm

open scoped Classical in
omit [Fintype κ] in
theorem convex_mixedCube : Convex ℝ (mixedCube K κ) := by
  refine Convex.inter (convex_iInter fun w ↦ convex_iInter fun j ↦ ?_)
    (convex_iInter fun w ↦ convex_iInter fun j ↦ ?_)
  · exact (convex_closedBall _ _).linear_preimage (realCoord K κ w j)
  · exact (convex_closedBall _ _).linear_preimage (complexCoord K κ w j)

open scoped Classical in
omit [Fintype κ] in
theorem neg_mem_mixedCube {x : mixedPi K κ} (hx : x ∈ mixedCube K κ) : -x ∈ mixedCube K κ := by
  rw [mem_mixedCube] at hx ⊢
  simpa using hx

open scoped Classical in
omit [Fintype κ] in
theorem isClosed_mixedCube [Finite κ] : IsClosed (mixedCube K κ) := by
  let _i : Fintype κ := Fintype.ofFinite κ
  refine IsClosed.inter (isClosed_iInter fun w ↦ isClosed_iInter fun j ↦ ?_)
    (isClosed_iInter fun w ↦ isClosed_iInter fun j ↦ ?_)
  · exact Metric.isClosed_closedBall.preimage
      (realCoord K κ w j).continuous_of_finiteDimensional
  · exact Metric.isClosed_closedBall.preimage
      (complexCoord K κ w j).continuous_of_finiteDimensional

open scoped Classical in
omit [Fintype κ] in
theorem isBounded_mixedCube [Finite κ] : Bornology.IsBounded (mixedCube K κ) := by
  let _i : Fintype κ := Fintype.ofFinite κ
  rw [Metric.isBounded_iff_subset_closedBall 0]
  set c : ℝ := max (ballRadius 1) (ballRadius 2) with hc
  have hc0 : 0 ≤ c := le_trans (ballRadius_pos 1).le (le_max_left _ _)
  set R : ℝ := Real.sqrt
    (((nrRealPlaces K + nrComplexPlaces K : ℕ) : ℝ) * Fintype.card κ * c ^ 2) with hR
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have hRsq : R ^ 2 = ((nrRealPlaces K + nrComplexPlaces K : ℕ) : ℝ) * Fintype.card κ * c ^ 2 :=
    Real.sq_sqrt (by positivity)
  refine ⟨R, fun x hx ↦ ?_⟩
  rw [mem_closedBall_zero_iff, ← abs_norm, ← sq_le_sq_iff_abs_le hR0]
  rw [mem_mixedCube] at hx
  have h1 : ∀ w, ‖realPart K κ w x‖ ^ 2 ≤ (Fintype.card κ : ℝ) * c ^ 2 := by
    intro w
    rw [sq_norm_realPart]
    calc ∑ j, realCoord K κ w j x ^ 2 ≤ ∑ _j : κ, c ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) ((hx.1 w j).trans (le_max_left _ _)) 2
      _ = (Fintype.card κ : ℝ) * c ^ 2 := by simp
  have h2 : ∀ w, ‖complexPart K κ w x‖ ^ 2 ≤ (Fintype.card κ : ℝ) * c ^ 2 := by
    intro w
    rw [sq_norm_complexPart]
    calc ∑ j, ‖complexCoord K κ w j x‖ ^ 2 ≤ ∑ _j : κ, c ^ 2 :=
          Finset.sum_le_sum fun j _ ↦
            pow_le_pow_left₀ (norm_nonneg _) ((hx.2 w j).trans (le_max_right _ _)) 2
      _ = (Fintype.card κ : ℝ) * c ^ 2 := by simp
  rw [hRsq, norm_sq_mixedPi]
  have e1 : ∑ w : {w : InfinitePlace K // IsReal w}, ‖realPart K κ w x‖ ^ 2
      ≤ (nrRealPlaces K : ℝ) * ((Fintype.card κ : ℝ) * c ^ 2) := by
    calc ∑ w : {w : InfinitePlace K // IsReal w}, ‖realPart K κ w x‖ ^ 2
        ≤ ∑ _w : {w : InfinitePlace K // IsReal w}, (Fintype.card κ : ℝ) * c ^ 2 :=
          Finset.sum_le_sum fun w _ ↦ h1 w
      _ = (nrRealPlaces K : ℝ) * ((Fintype.card κ : ℝ) * c ^ 2) := by
          simp [nrRealPlaces, mul_comm]
  have e2 : ∑ w : {w : InfinitePlace K // IsComplex w}, ‖complexPart K κ w x‖ ^ 2
      ≤ (nrComplexPlaces K : ℝ) * ((Fintype.card κ : ℝ) * c ^ 2) := by
    calc ∑ w : {w : InfinitePlace K // IsComplex w}, ‖complexPart K κ w x‖ ^ 2
        ≤ ∑ _w : {w : InfinitePlace K // IsComplex w}, (Fintype.card κ : ℝ) * c ^ 2 :=
          Finset.sum_le_sum fun w _ ↦ h2 w
      _ = (nrComplexPlaces K : ℝ) * ((Fintype.card κ : ℝ) * c ^ 2) := by
          simp [nrComplexPlaces, mul_comm]
  push_cast
  nlinarith [e1, e2]

open scoped Classical in
omit [Fintype κ] in
theorem interior_mixedCube_nonempty [Finite κ] : (interior (mixedCube K κ)).Nonempty := by
  let _i : Fintype κ := Fintype.ofFinite κ
  refine ⟨0, ?_⟩
  rw [mem_interior_iff_mem_nhds]
  refine Filter.inter_mem (Filter.iInter_mem.2 fun w ↦ Filter.iInter_mem.2 fun j ↦ ?_)
    (Filter.iInter_mem.2 fun w ↦ Filter.iInter_mem.2 fun j ↦ ?_)
  · refine (realCoord K κ w j).continuous_of_finiteDimensional.continuousAt.preimage_mem_nhds ?_
    rw [map_zero]
    exact Metric.closedBall_mem_nhds (0 : ℝ) (ballRadius_pos 1)
  · refine (complexCoord K κ w j).continuous_of_finiteDimensional.continuousAt.preimage_mem_nhds ?_
    rw [map_zero]
    exact Metric.closedBall_mem_nhds (0 : ℂ) (ballRadius_pos 2)



open scoped Classical in
 
theorem hasSliceBound_mixedCube :
    HasSliceBound (volume : Measure (mixedPi K κ)) gaussDensity (mixedCube K κ) := by
  have hmp : MeasurePreserving ((mixedPiIsometry K κ).symm) (volume : Measure (mixedPi K κ))
      (volume : Measure (EuclideanSpace ℝ (mixedIndex K κ))) :=
    LinearIsometryEquiv.measurePreserving _
  have h := HasSliceBound.of_measurePreserving (mixedPiIsometry K κ).symm.toLinearEquiv hmp
    (mixedPiIsometry K κ).continuous.measurable measurable_gaussDensity
    (measurableSet_prodBall (mixedBlock K κ)) (hasSliceBound_prodBall (mixedBlock K κ))
  have hdens : (fun x : mixedPi K κ ↦ gaussDensity ((mixedPiIsometry K κ).symm.toLinearEquiv x))
      = gaussDensity := by
    funext x
    rw [gaussDensity_def, gaussDensity_def,
      show ((mixedPiIsometry K κ).symm.toLinearEquiv) x = (mixedPiIsometry K κ).symm x from rfl,
      (mixedPiIsometry K κ).symm.norm_map]
  have hset : ((mixedPiIsometry K κ).symm.toLinearEquiv) ⁻¹' prodBall (mixedBlock K κ)
      = mixedCube K κ := by
    rw [← preimage_mixedCube_mixedPiIsometry, Set.preimage_preimage]
    simp
  rw [hdens, hset] at h
  exact h

open scoped Classical in
 
theorem one_le_volume_preimage_mixedCube (V : Submodule ℝ (mixedPi K κ)) :
    1 ≤ volume {y : V | (y : mixedPi K κ) ∈ mixedCube K κ} :=
  one_le_volume_subtype_mem (E := mixedPi K κ) (Q := mixedCube K κ)
    isClosed_mixedCube.measurableSet convex_mixedCube
    (fun _ hx ↦ neg_mem_mixedCube hx) hasSliceBound_mixedCube V


open scoped Classical in
omit [Fintype κ] in
theorem mem_smul_mixedCube {r : ℝ} (hr : 0 < r) {x : mixedPi K κ} :
    x ∈ r • mixedCube K κ ↔ (∀ w j, |realCoord K κ w j x| ≤ r * ballRadius 1) ∧
      ∀ w j, ‖complexCoord K κ w j x‖ ≤ r * ballRadius 2 := by
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne', mem_mixedCube]
  simp only [map_smul, smul_eq_mul, abs_mul, abs_inv, baysNormSmul,
    baysNormInv, Real.norm_eq_abs, abs_of_pos hr, inv_mul_le_iff₀ hr]
end NumberField.mixedEmbedding
end
end BaysSec_215

section BaysSec_216




 






























































 

 public section

open Module NumberField NumberField.mixedEmbedding NumberField.InfinitePlace Matrix

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]

section Volume

open MeasureTheory

open scoped Classical in
 
noncomputable def placeHom (w : InfinitePlace K) : mixedSpace K →+* ℂ :=
  if hw : IsReal w then
    Complex.ofRealHom.comp ((Pi.evalRingHom _ (⟨w, hw⟩ : {w // IsReal w})).comp (RingHom.fst _ _))
  else (Pi.evalRingHom _ (⟨w, not_isReal_iff_isComplex.1 hw⟩ : {w // IsComplex w})).comp
    (RingHom.snd _ _)

omit [NumberField K] [Fintype ι] in
 
theorem normAtPlace_eq_norm_placeHom (w : InfinitePlace K) (x : mixedSpace K) :
    normAtPlace w x = ‖placeHom w x‖ := by
  by_cases hw : IsReal w
  · simp [placeHom, hw, normAtPlace_apply_of_isReal hw]
  · simp [placeHom, hw, normAtPlace_apply_of_isComplex (not_isReal_iff_isComplex.1 hw)]

omit [NumberField K] [Fintype ι] in
 
theorem placeHom_mixedEmbedding (w : InfinitePlace K) (x : K) :
    placeHom w (mixedEmbedding K x) = w.embedding x := by
  by_cases hw : IsReal w
  · simp [placeHom, hw]
  · simp [placeHom, hw]

 
private noncomputable def bp216_assemble (f : InfinitePlace K → K) : mixedSpace K :=
  (fun w ↦ embedding_of_isReal w.2 (f w.1), fun w ↦ w.1.embedding (f w.1))

omit [NumberField K] [Fintype ι] in
private theorem bp216_placeHom_assemble (w : InfinitePlace K) (f : InfinitePlace K → K) :
    placeHom w (bp216_assemble f) = w.embedding (f w) := by
  by_cases hw : IsReal w
  · simp [placeHom, hw, bp216_assemble]
  · simp [placeHom, hw, bp216_assemble]

 
def mixedBox (r : InfinitePlace K → ℝ) : Set (mixedSpace K) :=
  {x | ∀ w, normAtPlace w x ≤ r w}

omit [NumberField K] [Fintype ι] in
 
theorem mixedBox_eq (r : InfinitePlace K → ℝ) :
    mixedBox r = (Set.univ.pi fun w : {w // IsReal w} ↦ Metric.closedBall 0 (r w.1)) ×ˢ
      (Set.univ.pi fun w : {w // IsComplex w} ↦ Metric.closedBall 0 (r w.1)) := by
  ext x
  simp only [mixedBox, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_pi, Set.mem_univ, true_implies,
    mem_closedBall_zero_iff]
  refine ⟨fun h ↦ ⟨fun w ↦ ?_, fun w ↦ ?_⟩, fun ⟨h1, h2⟩ w ↦ ?_⟩
  · simpa [normAtPlace_apply_of_isReal w.2] using h w.1
  · simpa [normAtPlace_apply_of_isComplex w.2] using h w.1
  · rcases isReal_or_isComplex w with hw | hw
    · rw [normAtPlace_apply_of_isReal hw]; exact h1 ⟨w, hw⟩
    · rw [normAtPlace_apply_of_isComplex hw]; exact h2 ⟨w, hw⟩

open scoped Classical in
 
theorem volume_mixedBox (r : InfinitePlace K → ℝ) (hr : ∀ w, 0 ≤ r w) :
    volume (mixedBox r) = ENNReal.ofReal (2 ^ nrRealPlaces K * Real.pi ^ nrComplexPlaces K *
      ∏ w, r w ^ w.mult) := by
  rw [mixedBox_eq, Measure.volume_eq_prod, Measure.prod_prod, volume_pi, Measure.pi_pi, volume_pi,
    Measure.pi_pi]
  simp_rw [Real.volume_closedBall, Complex.volume_closedBall]
  rw [prod_eq_prod_mul_prod]
  simp_rw [mult_isReal, mult_isComplex, pow_one]
  have hπ : (NNReal.pi : ENNReal) = ENNReal.ofReal Real.pi := by
    rw [← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
  simp_rw [hπ, ← ENNReal.ofReal_pow (hr _), ← ENNReal.ofReal_mul (pow_nonneg (hr _) 2)]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun w _ ↦ mul_nonneg zero_le_two (hr _)),
    ← ENNReal.ofReal_prod_of_nonneg (fun w _ ↦ mul_nonneg (pow_nonneg (hr _) 2) Real.pi_pos.le),
    ← ENNReal.ofReal_mul (Finset.prod_nonneg fun w _ ↦ mul_nonneg zero_le_two (hr _))]
  congr 1
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
    Finset.card_univ, Finset.card_univ]
  simp only [nrRealPlaces, nrComplexPlaces]
  ring

open scoped Classical in


 
theorem volume_approxBody {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
    (hL : ∀ w : InfinitePlace K, LinearIndependent K (L w.1)) (c : AbsoluteValue K ℝ → ι → ℝ)
    {Q : ℝ} (hQ : 0 < Q) :
    volume (approxBody L c Q) = ENNReal.ofReal (2 ^ (nrRealPlaces K * Fintype.card ι) *
      Real.pi ^ (nrComplexPlaces K * Fintype.card ι) *
      ∏ w : InfinitePlace K,
        ((w (LinearMap.det (LinearMap.pi (L w.1))))⁻¹ * ∏ i, Q ^ c w.1 i) ^ w.mult) := by
  set A : Matrix ι ι (mixedSpace K) :=
    Matrix.of fun i j ↦ bp216_assemble fun w ↦ L w.1 i (Pi.basisFun K ι j) with hA
  set T : (ι → mixedSpace K) →ₗ[ℝ] (ι → mixedSpace K) :=
    (Matrix.toLin' A).restrictScalars ℝ with hT
  have hB : approxBody L c Q = T ⁻¹' (Set.univ.pi fun i ↦ mixedBox fun w ↦ Q ^ c w.1 i) := by
    ext z
    have key : ∀ (w : InfinitePlace K) i,
        normAtPlace w (∑ j, mixedEmbedding K (L w.1 i (Pi.basisFun K ι j)) * z j)
          = normAtPlace w (T z i) := by
      intro w i
      rw [normAtPlace_eq_norm_placeHom, normAtPlace_eq_norm_placeHom, hT,
        LinearMap.restrictScalars_apply, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
        map_sum, map_sum]
      simp_rw [map_mul, placeHom_mixedEmbedding, hA, Matrix.of_apply, bp216_placeHom_assemble]
    simp only [approxBody, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi, Set.mem_univ,
      true_implies, mixedBox, key]
    exact forall_comm
  set M : InfinitePlace K → Matrix ι ι K :=
    fun w ↦ Matrix.of fun i j ↦ L w.1 i (Pi.basisFun K ι j) with hM
  have hMdet : ∀ w, (M w).det = LinearMap.det (LinearMap.pi (L w.1)) := fun w ↦ by
    rw [← LinearMap.det_toMatrix']
    congr 1
  have hdetA : ∀ w, placeHom w A.det = w.embedding (M w).det := fun w ↦ by
    rw [RingHom.map_det, RingHom.map_det]
    congr 1
    ext i j
    simp [RingHom.mapMatrix_apply, hA, hM, bp216_placeHom_assemble]
  have hdetT : LinearMap.det T = Algebra.norm ℝ A.det := by
    rw [hT, LinearMap.det_restrictScalars, LinearMap.det_toLin']
  have habsT : |LinearMap.det T| =
      ∏ w : InfinitePlace K, (w (LinearMap.det (LinearMap.pi (L w.1)))) ^ w.mult := by
    rw [hdetT, mixedEmbedding.abs_algebraNorm_eq_norm, mixedEmbedding.norm_apply]
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [normAtPlace_eq_norm_placeHom, hdetA, InfinitePlace.norm_embedding_eq, hMdet]
  have hdet0 : LinearMap.det T ≠ 0 := by
    intro h
    have h0 := habsT
    rw [h, abs_zero, eq_comm, Finset.prod_eq_zero_iff] at h0
    obtain ⟨w, -, hw⟩ := h0
    have hw' := pow_eq_zero_iff (n := w.mult) mult_pos.ne' |>.1 hw
    exact LinearMap.det_pi_ne_zero (hL w) ((w.pos_iff.not_left).1 (by rw [hw']; simp))
  rw [hB, Measure.addHaar_preimage_linearMap _ hdet0, volume_pi_pi]
  simp_rw [volume_mixedBox _ (fun w ↦ (Real.rpow_pos_of_pos hQ _).le)]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ by positivity),
    ← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 1
  rw [abs_inv, habsT]
  have h1 : ∏ i : ι, 2 ^ nrRealPlaces K * Real.pi ^ nrComplexPlaces K *
      ∏ w : InfinitePlace K, (Q ^ c w.1 i) ^ w.mult
      = 2 ^ (nrRealPlaces K * Fintype.card ι) * Real.pi ^ (nrComplexPlaces K * Fintype.card ι) *
        ∏ w : InfinitePlace K, (∏ i, Q ^ c w.1 i) ^ w.mult := by
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
      Finset.card_univ, ← pow_mul, ← pow_mul, Finset.prod_comm]
    simp_rw [Finset.prod_pow]
  have h2 : ∏ w : InfinitePlace K,
      ((w (LinearMap.det (LinearMap.pi (L w.1))))⁻¹ * ∏ i, Q ^ c w.1 i) ^ w.mult
      = (∏ w : InfinitePlace K, (w (LinearMap.det (LinearMap.pi (L w.1)))) ^ w.mult)⁻¹ *
        ∏ w : InfinitePlace K, (∏ i, Q ^ c w.1 i) ^ w.mult := by
    simp_rw [mul_pow, Finset.prod_mul_distrib, inv_pow, Finset.prod_inv_distrib]
  rw [h1, h2]
  ring

end Volume

section Ratio

open MeasureTheory


 
theorem rpow_approxWeight (Sfin : Finset (FinitePlace K)) (c : AbsoluteValue K ℝ → ι → ℝ)
    {Q : ℝ} (hQ : 0 < Q) :
    Q ^ approxWeight Sfin c = (∏ w : InfinitePlace K, (∏ i, Q ^ c w.1 i) ^ w.mult) *
      ∏ v ∈ Sfin, ∏ i, Q ^ c v.1 i := by
  rw [approxWeight, Real.rpow_add hQ, Real.rpow_sum_of_pos hQ, Real.rpow_sum_of_pos hQ]
  congr 1
  · refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [mul_comm, Real.rpow_mul_natCast hQ.le, Real.rpow_sum_of_pos hQ]
  · exact Finset.prod_congr rfl fun v _ ↦ Real.rpow_sum_of_pos hQ _ _

open scoped Classical in


 
noncomputable def approxConst (Sfin : Finset (FinitePlace K))
    (L : AbsoluteValue K ℝ → ι → Dual K (ι → K)) : ℝ :=
  2 ^ (nrRealPlaces K * Fintype.card ι) * Real.pi ^ (nrComplexPlaces K * Fintype.card ι) /
    (ZLattice.covolume (mixedEmbedding.integerLattice K) ^ Fintype.card ι *
      (∏ w : InfinitePlace K, w (LinearMap.det (LinearMap.pi (L w.1))) ^ w.mult) *
      ∏ v ∈ Sfin, v (LinearMap.det (LinearMap.pi (L v.1))))

open scoped Classical in
 
private theorem bp216_volume_div_covolume_eq {Sfin : Finset (FinitePlace K)}
    {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
    (hLInf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1)) (c : AbsoluteValue K ℝ → ι → ℝ) {Q : ℝ}
    (hQ : 0 < Q) :
    (volume (approxBody L c Q)).toReal / ZLattice.covolume (approxLattice Sfin L c Q) =
      approxConst Sfin L * (∏ w : InfinitePlace K, (∏ i, Q ^ c w.1 i) ^ w.mult) *
        ∏ v ∈ Sfin, ∏ i, v.floorValue (Q ^ c v.1 i) := by
  have hdInf : ∀ w : InfinitePlace K, 0 < w (LinearMap.det (LinearMap.pi (L w.1))) := fun w ↦
    w.pos_iff.2 (LinearMap.det_pi_ne_zero (hLInf w))
  have hdFin : ∀ v ∈ Sfin, 0 < v (LinearMap.det (LinearMap.pi (L v.1))) := fun v hv ↦
    FinitePlace.pos_iff.2 (LinearMap.det_pi_ne_zero (hLFin v hv))
  have ha : ∀ (v : FinitePlace K) i, 0 < v.floorValue (Q ^ c v.1 i) := fun v i ↦
    v.floorValue_pos _
  have hO : 0 < ZLattice.covolume (mixedEmbedding.integerLattice K) :=
    ZLattice.covolume_pos _ _
  rw [volume_approxBody hLInf c hQ, ENNReal.toReal_ofReal (by
      refine mul_nonneg (by positivity) (Finset.prod_nonneg fun w _ ↦ pow_nonneg (mul_nonneg
        (inv_nonneg.2 (hdInf w).le) (Finset.prod_nonneg fun i _ ↦
          (Real.rpow_pos_of_pos hQ _).le)) _)),
    covolume_approxLattice hLFin c hQ, approxConst]
  simp_rw [mul_pow, Finset.prod_mul_distrib, inv_pow, Finset.prod_inv_distrib]
  have h1 : ∏ w : InfinitePlace K, w (LinearMap.det (LinearMap.pi (L w.1))) ^ w.mult ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun w _ ↦ (pow_pos (hdInf w) _).ne'
  have h2 : ∏ v ∈ Sfin, v (LinearMap.det (LinearMap.pi (L v.1))) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun v hv ↦ (hdFin v hv).ne'
  have h3 : ∏ v ∈ Sfin, ∏ i, v.floorValue (Q ^ c v.1 i) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun v _ ↦ Finset.prod_ne_zero_iff.2 fun i _ ↦ (ha v i).ne'
  field_simp

open scoped Classical in
 
theorem approxConst_pos {Sfin : Finset (FinitePlace K)}
    {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
    (hLInf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1)) : 0 < approxConst Sfin L := by
  have hdInf : ∀ w : InfinitePlace K, 0 < w (LinearMap.det (LinearMap.pi (L w.1))) := fun w ↦
    w.pos_iff.2 (LinearMap.det_pi_ne_zero (hLInf w))
  have hdFin : ∀ v ∈ Sfin, 0 < v (LinearMap.det (LinearMap.pi (L v.1))) := fun v hv ↦
    FinitePlace.pos_iff.2 (LinearMap.det_pi_ne_zero (hLFin v hv))
  have hO : 0 < ZLattice.covolume (mixedEmbedding.integerLattice K) :=
    ZLattice.covolume_pos _ _
  unfold approxConst
  refine div_pos (by positivity) (mul_pos (mul_pos (pow_pos hO _)
    (Finset.prod_pos fun w _ ↦ pow_pos (hdInf w) _)) (Finset.prod_pos hdFin))

open scoped Classical in
 
theorem volume_div_covolume_le {Sfin : Finset (FinitePlace K)}
    {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
    (hLInf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1)) (c : AbsoluteValue K ℝ → ι → ℝ) {Q : ℝ}
    (hQ : 0 < Q) :
    (volume (approxBody L c Q)).toReal / ZLattice.covolume (approxLattice Sfin L c Q) ≤
      approxConst Sfin L * Q ^ approxWeight Sfin c := by
  rw [bp216_volume_div_covolume_eq hLInf hLFin c hQ, rpow_approxWeight _ _ hQ, ← mul_assoc]
  refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun v _ ↦ Finset.prod_nonneg fun i _ ↦
    (v.floorValue_pos _).le) fun v _ ↦ Finset.prod_le_prod₀ (fun i _ ↦ (v.floorValue_pos _).le)
      fun i _ ↦ v.floorValue_le (Real.rpow_pos_of_pos hQ _)) ?_
  exact mul_nonneg (approxConst_pos hLInf hLFin).le (Finset.prod_nonneg fun w _ ↦ pow_nonneg
    (Finset.prod_nonneg fun i _ ↦ (Real.rpow_pos_of_pos hQ _).le) _)

open scoped Classical in

 
theorem le_volume_div_covolume {Sfin : Finset (FinitePlace K)}
    {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
    (hLInf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1)) (c : AbsoluteValue K ℝ → ι → ℝ) {Q : ℝ}
    (hQ : 0 < Q) :
    approxConst Sfin L *
        (∏ v ∈ Sfin, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ Fintype.card ι)⁻¹ *
        Q ^ approxWeight Sfin c ≤
      (volume (approxBody L c Q)).toReal / ZLattice.covolume (approxLattice Sfin L c Q) := by
  rw [bp216_volume_div_covolume_eq hLInf hLFin c hQ, rpow_approxWeight _ _ hQ]
  have hN : ∀ v : FinitePlace K, 0 < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := fun v ↦
    zero_lt_one.trans v.one_lt_absNorm
  have hle : (∏ v ∈ Sfin, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ Fintype.card ι)⁻¹ *
      ∏ v ∈ Sfin, ∏ i, Q ^ c v.1 i ≤ ∏ v ∈ Sfin, ∏ i, v.floorValue (Q ^ c v.1 i) := by
    rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun v _ ↦ mul_nonneg (inv_nonneg.2 (pow_pos (hN v) _).le)
      (Finset.prod_nonneg fun i _ ↦ (Real.rpow_pos_of_pos hQ _).le)) fun v _ ↦ ?_
    rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_inv_distrib,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun i _ ↦ mul_nonneg (inv_nonneg.2 (hN v).le)
      (Real.rpow_pos_of_pos hQ _).le) fun i _ ↦ ?_
    rw [inv_mul_le_iff₀ (hN v)]
    exact (v.lt_mul_floorValue (Real.rpow_pos_of_pos hQ _)).le
  calc approxConst Sfin L *
        (∏ v ∈ Sfin, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ Fintype.card ι)⁻¹ *
        ((∏ w : InfinitePlace K, (∏ i, Q ^ c w.1 i) ^ w.mult) * ∏ v ∈ Sfin, ∏ i, Q ^ c v.1 i)
      = approxConst Sfin L * (∏ w : InfinitePlace K, (∏ i, Q ^ c w.1 i) ^ w.mult) *
          ((∏ v ∈ Sfin, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ Fintype.card ι)⁻¹ *
            ∏ v ∈ Sfin, ∏ i, Q ^ c v.1 i) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hle (mul_nonneg (approxConst_pos hLInf hLFin).le
        (Finset.prod_nonneg fun w _ ↦ pow_nonneg
          (Finset.prod_nonneg fun i _ ↦ (Real.rpow_pos_of_pos hQ _).le) _))

end Ratio

 

open MeasureTheory

 
private theorem bp216_det_pi_dualBasis {ι : Type*} [Finite ι] [DecidableEq ι] :
    LinearMap.det (LinearMap.pi ⇑(Pi.basisFun ℚ ι).dualBasis) = 1 := by
  have : LinearMap.pi ⇑(Pi.basisFun ℚ ι).dualBasis = LinearMap.id := by
    ext x i
    simp
  rw [this, LinearMap.det_id]

open scoped Classical in
 
private theorem bp216_covolume_integerLattice_rat :
    ZLattice.covolume (mixedEmbedding.integerLattice ℚ) = 1 := by
  classical
  rw [covolume_integerLattice, nrComplexPlaces_eq_zero_of_finrank_eq_one (Module.finrank_self ℚ),
    Rat.numberField_discr]
  simp

open scoped Classical in


 
example {ι : Type*} [Fintype ι] {Q : ℝ} (hQ : 0 < Q) :
    volume (approxBody (fun _ ↦ ⇑(Pi.basisFun ℚ ι).dualBasis) 0 Q) = 2 ^ Fintype.card ι ∧
      ZLattice.covolume (approxLattice ∅ (fun _ ↦ ⇑(Pi.basisFun ℚ ι).dualBasis) 0 Q) = 1 := by
  refine ⟨?_, ?_⟩
  · have h := volume_approxBody (K := ℚ) (L := fun _ ↦ ⇑(Pi.basisFun ℚ ι).dualBasis)
      (fun _ ↦ (Pi.basisFun ℚ ι).dualBasis.linearIndependent) 0 hQ
    rw [h, nrRealPlaces_eq_one_of_finrank_eq_one (Module.finrank_self ℚ),
      nrComplexPlaces_eq_zero_of_finrank_eq_one (Module.finrank_self ℚ), bp216_det_pi_dualBasis]
    simp only [map_one, inv_one, Pi.zero_apply, Real.rpow_zero, Finset.prod_const_one, one_mul,
      one_pow, zero_mul, pow_zero, mul_one]
    rw [ENNReal.ofReal_pow zero_le_two]
    simp
  · rw [covolume_approxLattice (by simp) 0 hQ, bp216_covolume_integerLattice_rat]
    simp

open scoped Classical in


 
example : ZLattice.covolume (approxLattice {Rat.finitePlace (⟨2, Nat.prime_two⟩ : Nat.Primes)}
      (fun _ ↦ ⇑(Pi.basisFun ℚ (Fin 1)).dualBasis) 1 (3 / 2)) = 1 ∧
    (3 / 2 : ℝ) ^ (-(1 : ℝ)) ≠ 1 := by
  set v := Rat.finitePlace (⟨2, Nat.prime_two⟩ : Nat.Primes) with hvdef
  have hv : ∀ x : ℚ, v x = ((padicNorm 2 x : ℚ) : ℝ) := fun x ↦ Rat.finitePlace_apply _ x
  have hfv : v.floorValue (3 / 2) = 1 := by
    refine le_antisymm ?_ ?_
    · obtain ⟨x, hx⟩ := v.exists_apply_eq_floorValue (3 / 2)
      have hx0 : x ≠ 0 := by
        rintro rfl
        rw [map_zero] at hx
        exact (v.floorValue_pos (3 / 2)).ne hx
      have hle := v.floorValue_le (r := 3 / 2) (by norm_num)
      rw [← hx] at hle ⊢
      rw [hv, padicNorm.eq_zpow_of_ne_zero hx0] at hle ⊢
      push_cast at hle ⊢
      by_contra hcon
      push Not at hcon
      have hk : 0 < -padicValRat 2 x := (one_lt_zpow_iff_right₀ one_lt_two).1 hcon
      have : (2 : ℝ) ^ (1 : ℤ) ≤ 2 ^ (-padicValRat 2 x) :=
        zpow_le_zpow_right₀ one_le_two hk
      rw [zpow_one] at this
      linarith
    · have := v.apply_le_floorValue (r := 3 / 2) (x := 1) (by rw [map_one]; norm_num)
      rwa [map_one] at this
  refine ⟨?_, by norm_num⟩
  have h := covolume_approxLattice (K := ℚ) (Sfin := {v})
    (L := fun _ ↦ ⇑(Pi.basisFun ℚ (Fin 1)).dualBasis)
    (fun _ _ ↦ (Pi.basisFun ℚ (Fin 1)).dualBasis.linearIndependent)
    (1 : AbsoluteValue ℚ ℝ → Fin 1 → ℝ) (Q := 3 / 2) (by norm_num)
  rw [h, bp216_covolume_integerLattice_rat, Finset.prod_singleton, bp216_det_pi_dualBasis]
  simp [hfv]

end NumberField
end
end BaysSec_216

section BaysSec_217




 

















































 

 public section

open Finset Module NumberField NumberField.mixedEmbedding

namespace NumberField

variable {K : Type*} [Field K] [NumberField K]

variable {ρ : Type*}

section Grid

variable [Fintype ρ] {Sfin : Finset (FinitePlace K)}
  {L : AbsoluteValue K ℝ → ρ → Dual K (ρ → K)} {f g : AbsoluteValue K ℝ → ρ → ℝ} {Q : ℝ}

omit [Fintype ρ] in
 
theorem approxDomain_subset_of_le (hQ : 1 ≤ Q)
    (hinf : ∀ (w : InfinitePlace K) (i : ρ), f w.1 i ≤ g w.1 i)
    (hfin : ∀ v ∈ Sfin, ∀ i : ρ, f v.1 i ≤ g v.1 i) :
    approxDomain Sfin L f Q ⊆ approxDomain Sfin L g Q := by
  rintro x ⟨h1, h2, h3⟩
  exact ⟨fun w i ↦ (h1 w i).trans (Real.rpow_le_rpow_of_exponent_le hQ (hinf w i)),
    fun v hv i ↦ (h2 v hv i).trans (Real.rpow_le_rpow_of_exponent_le hQ (hfin v hv i)),
    h3⟩


 
theorem approxWeight_le_of_le {ε : ℝ}
    (hinf : ∀ (w : InfinitePlace K) (i : ρ), f w.1 i ≤ g w.1 i + ε)
    (hfin : ∀ v ∈ Sfin, ∀ i : ρ, f v.1 i ≤ g v.1 i) :
    approxWeight Sfin f ≤ approxWeight Sfin g + ε * (finrank ℚ K * Fintype.card ρ) := by
  have hmult : ∑ w : InfinitePlace K, (w.mult : ℝ) = finrank ℚ K := by
    rw [← Nat.cast_sum, ← NumberField.totalWeight_eq_sum_mult K,
      NumberField.totalWeight_eq_finrank]
  have h1 : ∀ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, f w.1 i
      ≤ (w.mult : ℝ) * ∑ i, g w.1 i + (w.mult : ℝ) * (ε * Fintype.card ρ) := by
    intro w
    have hsum : ∑ i, f w.1 i ≤ ∑ i, g w.1 i + ε * Fintype.card ρ := by
      have := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) ↦ hinf w i)
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
      linarith [this]
    have hm : (0 : ℝ) ≤ (w.mult : ℝ) := Nat.cast_nonneg _
    nlinarith [hsum]
  have h2 : ∀ v ∈ Sfin, ∑ i, f v.1 i ≤ ∑ i, g v.1 i :=
    fun v hv ↦ Finset.sum_le_sum fun i _ ↦ hfin v hv i
  have hA : ∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, f w.1 i
      ≤ (∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, g w.1 i)
        + ε * (finrank ℚ K * Fintype.card ρ) := by
    have := Finset.sum_le_sum (fun w (_ : w ∈ Finset.univ) ↦ h1 w)
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hmult] at this
    calc ∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, f w.1 i
        ≤ (∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, g w.1 i)
          + finrank ℚ K * (ε * Fintype.card ρ) := this
      _ = _ := by ring
  have hB : ∑ v ∈ Sfin, ∑ i, f v.1 i ≤ ∑ v ∈ Sfin, ∑ i, g v.1 i :=
    Finset.sum_le_sum h2
  rw [approxWeight, approxWeight]
  linarith

end Grid

section GridExponent

variable {γ : ℝ} {cT e : AbsoluteValue K ℝ → ρ → ℝ}

open scoped Classical in


 
noncomputable def gridExponent (cT : AbsoluteValue K ℝ → ρ → ℝ) (γ : ℝ)
    (g : InfinitePlace K → ρ → ℤ) : AbsoluteValue K ℝ → ρ → ℝ :=
  fun v T ↦ cT v T + γ * ∑ w : InfinitePlace K, if w.1 = v then (g w T : ℝ) else 0

open scoped Classical in
 
theorem gridExponent_infinitePlace (cT : AbsoluteValue K ℝ → ρ → ℝ)
    (g : InfinitePlace K → ρ → ℤ) (w₀ : InfinitePlace K) (T : ρ) :
    gridExponent cT γ g w₀.1 T = cT w₀.1 T + γ * (g w₀ T : ℝ) := by
  have hsum : (∑ w : InfinitePlace K, if w.1 = w₀.1 then (g w T : ℝ) else 0) = (g w₀ T : ℝ) := by
    rw [Finset.sum_eq_single w₀ (fun w _ hw ↦ ?_) (fun h ↦ absurd (Finset.mem_univ w₀) h)]
    · simp
    · simp only [ite_eq_right_iff]
      exact fun hc ↦ absurd (Subtype.ext hc) hw
  rw [gridExponent, hsum]

open scoped Classical in

 
theorem gridExponent_of_forall_ne (cT : AbsoluteValue K ℝ → ρ → ℝ)
    (g : InfinitePlace K → ρ → ℤ) {v : AbsoluteValue K ℝ} (hv : ∀ w : InfinitePlace K, w.1 ≠ v)
    (T : ρ) : gridExponent cT γ g v T = cT v T := by
  have hsum : (∑ w : InfinitePlace K, if w.1 = v then (g w T : ℝ) else 0) = 0 := by
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    simp only [ite_eq_right_iff]
    exact fun hc ↦ absurd hc (hv w)
  rw [gridExponent, hsum, mul_zero, add_zero]

open scoped Classical in

 
noncomputable def roundExponent (cT e : AbsoluteValue K ℝ → ρ → ℝ) (γ : ℝ) :
    InfinitePlace K → ρ → ℤ :=
  fun w T ↦ ⌈(e w.1 T - cT w.1 T) / γ⌉

 
theorem le_gridExponent_roundExponent (hγ : 0 < γ) (w : InfinitePlace K) (T : ρ) :
    e w.1 T ≤ gridExponent cT γ (roundExponent cT e γ) w.1 T := by
  rw [gridExponent_infinitePlace, roundExponent]
  have h := Int.le_ceil ((e w.1 T - cT w.1 T) / γ)
  have := (div_le_iff₀ hγ).1 h
  linarith

 
theorem gridExponent_roundExponent_le (hγ : 0 < γ) (w : InfinitePlace K) (T : ρ) :
    gridExponent cT γ (roundExponent cT e γ) w.1 T ≤ e w.1 T + γ := by
  rw [gridExponent_infinitePlace, roundExponent]
  have h := Int.ceil_lt_add_one ((e w.1 T - cT w.1 T) / γ)
  have h2 : γ * ((⌈(e w.1 T - cT w.1 T) / γ⌉ : ℤ) : ℝ)
      ≤ γ * ((e w.1 T - cT w.1 T) / γ + 1) :=
    mul_le_mul_of_nonneg_left h.le hγ.le
  rw [mul_add, mul_div_cancel₀ _ hγ.ne', mul_one] at h2
  linarith

omit [NumberField K] in
 
theorem abs_roundExponent_le {G : ℝ} (hγ : 0 < γ)
    (h : ∀ (w : InfinitePlace K) (T : ρ), |e w.1 T - cT w.1 T| ≤ G)
    (w : InfinitePlace K) (T : ρ) : |roundExponent cT e γ w T| ≤ ⌈G / γ⌉ := by
  rw [roundExponent, abs_le]
  have habs := abs_le.1 (h w T)
  constructor
  · have h1 : (-G) / γ ≤ (e w.1 T - cT w.1 T) / γ := by
      gcongr
      exact habs.1
    have h2 : ⌈(-G) / γ⌉ ≤ ⌈(e w.1 T - cT w.1 T) / γ⌉ := Int.ceil_mono h1
    have h3 : -⌈G / γ⌉ ≤ ⌈(-G) / γ⌉ := by
      rw [neg_div, Int.ceil_neg, neg_le_neg_iff]
      exact Int.floor_le_ceil _
    omega
  · refine Int.ceil_mono ?_
    gcongr
    exact habs.2

 
theorem finite_setOf_abs_le (σ : Type*) [Finite σ] (m : ℤ) :
    {g : InfinitePlace K → σ → ℤ | ∀ w T, |g w T| ≤ m}.Finite := by
  refine Set.Finite.subset (Set.Finite.pi fun w ↦ Set.Finite.pi fun T ↦ Set.finite_Icc (-m) m) ?_
  intro g hg
  simp only [Set.mem_pi, Set.mem_univ, forall_const]
  exact fun w ↦ fun T ↦ Set.mem_Icc.2 (abs_le.1 (hg w T))



 
theorem ncard_setOf_abs_le_le (σ : Type*) [Fintype σ] (m : ℤ) :
    {g : InfinitePlace K → σ → ℤ | ∀ w T, |g w T| ≤ m}.ncard
      ≤ (2 * m + 1).toNat ^ (Fintype.card (InfinitePlace K) * Fintype.card σ) := by
  classical
  have hsub : {g : InfinitePlace K → σ → ℤ | ∀ w T, |g w T| ≤ m}
      ⊆ ↑(Fintype.piFinset fun _ : InfinitePlace K ↦
          Fintype.piFinset fun _ : σ ↦ Finset.Icc (-m) m) := by
    intro g hg
    simp only [Fintype.coe_piFinset, Set.mem_pi, Set.mem_univ,
      Finset.coe_Icc, Set.mem_Icc, forall_const]
    exact fun w T ↦ abs_le.1 (hg w T)
  refine (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans (le_of_eq ?_)
  rw [Set.ncard_coe_finset, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
    Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Int.card_Icc, ← pow_mul,
    mul_comm (Fintype.card (InfinitePlace K))]
  congr 2
  ring

end GridExponent

end NumberField
end
end BaysSec_217

section BaysSec_218
















 

open Real Height NumberField

namespace Matveev.Baker

namespace AlgData

variable {K : Type*} [Field K] [NumberField K] {N : ℕ}



 
theorem false_of_numberField (A : AlgData K N) (σ : K →+* ℂ) (ℓ : Fin N → ℂ) (ℓn : ℂ)
    (hℓ : ∀ r, Complex.exp (ℓ r) = σ (A.α r)) (hℓn : Complex.exp ℓn = σ A.αn)
    (hrel : ℓn = σ A.β₀ + ∑ r, σ (A.β r) * ℓ r)
    (hind : LinearIndependent ℚ (Fin.snoc ℓ ℓn : Fin (N + 1) → ℂ)) : False := by
  classical
  
  let s : Finset K :=
    Finset.univ.image A.α ∪ {A.αn} ∪ Finset.univ.image A.β ∪ {A.β₀}
  obtain ⟨y, hy0, hy⟩ := exists_integral_multiples ℤ ℚ s
  set δ := y.natAbs with hδ_def
  have hδ : 0 < δ := Int.natAbs_pos.mpr hy0
  have hint : ∀ x ∈ s, IsIntegral ℤ ((δ : K) * x) := fun x hx ↦ by
    have h := hy x hx
    rw [zsmul_eq_mul] at h
    rcases Int.natAbs_eq y with h' | h'
    · have e : ((δ : ℕ) : K) = (y : K) := by
        conv_rhs => rw [h']
        simp [hδ_def]
      rw [e]; exact h
    · have e : ((δ : ℕ) : K) = -(y : K) := by
        conv_rhs => rw [h']
        simp [hδ_def]
      rw [e, neg_mul]; exact h.neg
  have hmα : ∀ r, A.α r ∈ s := fun r ↦ by simp [s]
  have hmαn : A.αn ∈ s := by simp [s]
  have hmβ : ∀ r, A.β r ∈ s := fun r ↦ by simp [s]
  have hmβ₀ : A.β₀ ∈ s := by simp [s]
  
  set G : ℝ := 1 + δ + ∑ x ∈ s, house ((δ : K) * x) with hG_def
  have hsum0 : 0 ≤ ∑ x ∈ s, house ((δ : K) * x) := Finset.sum_nonneg fun _ _ ↦ house_nonneg _
  have hG : 1 ≤ G := by have := (Nat.cast_nonneg δ : (0 : ℝ) ≤ δ); linarith
  have hδG : (δ : ℝ) ≤ G := by linarith
  have hhouse : ∀ x ∈ s, house ((δ : K) * x) ≤ G := fun x hx ↦ by
    have := Finset.single_le_sum (fun x _ ↦ house_nonneg ((δ : K) * x)) hx
    have := (Nat.cast_nonneg δ : (0 : ℝ) ≤ δ)
    linarith
  
  set s1 := ∑ r, ‖σ (A.β r)‖
  set s2 := ∑ r, ‖ℓ r‖
  set s3 := ∑ r, |log ‖ℓ r‖|
  set s4 := ∑ r, logHeight₁ (A.α r)
  set s5 := ∑ r, logHeight₁ (A.β r)
  have e1 : ∀ r, ‖σ (A.β r)‖ ≤ s1 := fun r ↦
    Finset.single_le_sum (fun i _ ↦ norm_nonneg (σ (A.β i))) (Finset.mem_univ r)
  have e2 : ∀ r, ‖ℓ r‖ ≤ s2 := fun r ↦
    Finset.single_le_sum (fun i _ ↦ norm_nonneg (ℓ i)) (Finset.mem_univ r)
  have e3 : ∀ r, |log ‖ℓ r‖| ≤ s3 := fun r ↦
    Finset.single_le_sum (fun i _ ↦ abs_nonneg (log ‖ℓ i‖)) (Finset.mem_univ r)
  have e4 : ∀ r, logHeight₁ (A.α r) ≤ s4 := fun r ↦
    Finset.single_le_sum (fun i _ ↦ zero_le_logHeight₁ (A.α i)) (Finset.mem_univ r)
  have e5 : ∀ r, logHeight₁ (A.β r) ≤ s5 := fun r ↦
    Finset.single_le_sum (fun i _ ↦ zero_le_logHeight₁ (A.β i)) (Finset.mem_univ r)
  have n1 : 0 ≤ s1 := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have n2 : 0 ≤ s2 := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have n3 : 0 ≤ s3 := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have n4 : 0 ≤ s4 := Finset.sum_nonneg fun _ _ ↦ zero_le_logHeight₁ _
  have n5 : 0 ≤ s5 := Finset.sum_nonneg fun _ _ ↦ zero_le_logHeight₁ _
  have n6 := norm_nonneg (σ A.β₀)
  have n7 := norm_nonneg ℓn
  have n8 := zero_le_logHeight₁ A.αn
  have n9 := zero_le_logHeight₁ A.β₀
  set B : ℝ := 1 + (s1 + ‖σ A.β₀‖ + s2 + ‖ℓn‖ + s3 + s4 + logHeight₁ A.αn + s5 +
    logHeight₁ A.β₀) with hB_def
  exact lemma8 hℓ hℓn hrel hind hδ hG hδG (fun r ↦ hint _ (hmα r)) (hint _ hmαn)
    (fun r ↦ hint _ (hmβ r)) (hint _ hmβ₀) (fun r ↦ hhouse _ (hmα r)) (hhouse _ hmαn)
    (fun r ↦ hhouse _ (hmβ r)) (hhouse _ hmβ₀) (B := B) (by linarith)
    (fun r ↦ by linarith [e1 r]) (by linarith) (fun r ↦ by linarith [e2 r]) (by linarith)
    (fun r ↦ by linarith [e3 r]) (fun r ↦ by linarith [e4 r]) (by linarith)
    (fun r ↦ by linarith [e5 r]) (by linarith) (k := 2 * N + 8) le_rfl

end AlgData



 
theorem baker {n : ℕ} (α ℓ : Fin n → ℂ) (hα : ∀ i, IsAlgebraic ℚ (α i))
    (hℓ : ∀ i, Complex.exp (ℓ i) = α i) (hind : LinearIndependent ℚ ℓ)
    (β₀ : ℂ) (β : Fin n → ℂ) (hβ₀ : IsAlgebraic ℚ β₀) (hβ : ∀ i, IsAlgebraic ℚ (β i))
    (h : β₀ + ∑ i, β i * ℓ i = 0) : β₀ = 0 ∧ β = 0 := by
  classical
  by_cases hb : β = 0
  · subst hb
    simpa using h
  exfalso
  obtain ⟨i₁, hi₁⟩ := Function.ne_iff.mp hb
  simp only [Pi.zero_apply] at hi₁
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by have := i₁.pos; omega⟩
  
  let S : Set ℂ := Set.range α ∪ Set.range β ∪ {β₀}
  let K := IntermediateField.adjoin ℚ S
  have hSint : ∀ x ∈ S, IsIntegral ℚ x := by
    rintro x ((⟨i, rfl⟩ | ⟨i, rfl⟩) | hx)
    · exact (hα i).isIntegral
    · exact (hβ i).isIntegral
    · rw [Set.mem_singleton_iff.mp hx]; exact hβ₀.isIntegral
  have : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin hSint
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  have : NumberField K := ⟨⟩
  let ofS : ∀ x ∈ S, K := fun x hx ↦ ⟨x, IntermediateField.subset_adjoin ℚ S hx⟩
  let a : Fin (N + 1) → K := fun i ↦ ofS (α i) (by simp [S])
  let b : Fin (N + 1) → K := fun i ↦ ofS (β i) (by simp [S])
  let b₀ : K := ofS β₀ (by simp [S])
  let σ : K →+* ℂ := (IntermediateField.val K).toRingHom
  have hσa : ∀ i, σ (a i) = α i := fun i ↦ rfl
  have hσb : ∀ i, σ (b i) = β i := fun i ↦ rfl
  have hσb₀ : σ b₀ = β₀ := rfl
  
  let A : AlgData K N := ⟨fun r ↦ a (i₁.succAbove r), a i₁,
    fun r ↦ -b (i₁.succAbove r) / b i₁, -b₀ / b i₁⟩
  have hrel : ℓ i₁ = σ A.β₀ + ∑ r, σ (A.β r) * ℓ (i₁.succAbove r) := by
    simp only [A, map_div₀, map_neg, hσb, hσb₀]
    rw [Fin.sum_univ_succAbove _ i₁] at h
    have e : ∑ r, -β (i₁.succAbove r) / β i₁ * ℓ (i₁.succAbove r) =
        -(∑ r, β (i₁.succAbove r) * ℓ (i₁.succAbove r)) / β i₁ := by
      rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      ring
    rw [e, ← add_div, eq_div_iff hi₁]
    linear_combination h
  
  let f : Fin (N + 1) → Fin (N + 1) := Fin.snoc (fun r ↦ i₁.succAbove r) i₁
  have hf : Function.Injective f := by
    intro x y hxy
    induction x using Fin.lastCases with
    | last =>
      induction y using Fin.lastCases with
      | last => rfl
      | cast r =>
        simp only [f, Fin.snoc_last, Fin.snoc_castSucc] at hxy
        exact absurd hxy.symm (Fin.succAbove_ne i₁ r)
    | cast r =>
      induction y using Fin.lastCases with
      | last =>
        simp only [f, Fin.snoc_last, Fin.snoc_castSucc] at hxy
        exact absurd hxy (Fin.succAbove_ne i₁ r)
      | cast r' =>
        simp only [f, Fin.snoc_castSucc] at hxy
        rw [Fin.succAbove_right_inj.mp hxy]
  have hcomp : (Fin.snoc (fun r ↦ ℓ (i₁.succAbove r)) (ℓ i₁) : Fin (N + 1) → ℂ) = ℓ ∘ f := by
    funext x
    induction x using Fin.lastCases with
    | last => simp [f]
    | cast r => simp [f]
  have hind' : LinearIndependent ℚ
      (Fin.snoc (fun r ↦ ℓ (i₁.succAbove r)) (ℓ i₁) : Fin (N + 1) → ℂ) := by
    rw [hcomp]; exact hind.comp f hf
  exact AlgData.false_of_numberField A σ (fun r ↦ ℓ (i₁.succAbove r)) (ℓ i₁)
    (fun r ↦ by rw [hℓ]; rfl) (by rw [hℓ]; rfl) hrel hind'

end Matveev.Baker
end BaysSec_218

section BaysSec_219




 




















































































 

public section

open scoped Real

namespace NumberField.mixedEmbedding

open Module MeasureTheory NumberField NumberField.InfinitePlace
open scoped Pointwise

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]

open scoped Classical in
omit [Fintype ι] in
theorem abs_realCoord_mixedPiEmb (w : {w : InfinitePlace K // IsReal w}) (x : ι → K) (j : ι) :
    |realCoord K ι w j (mixedPiEmb K ι x)| = w.1 (x j) := by
  have hs : (toMixedPi K ι).symm (mixedPiEmb K ι x) = fun l ↦ mixedEmbedding K (x l) := by
    rw [mixedPiEmb_apply]
    exact (toMixedPi K ι).symm_apply_apply _
  have hval : realCoord K ι w j (mixedPiEmb K ι x)
      = (((toMixedPi K ι).symm (mixedPiEmb K ι x)) j).1 w := rfl
  have hw : w.1 (x j) = ‖(mixedEmbedding K (x j)).1 w‖ := by
    rw [← normAtPlace_apply_of_isReal w.2, normAtPlace_apply]
  rw [hval, hs, hw, Real.norm_eq_abs]

open scoped Classical in
omit [Fintype ι] in
theorem norm_complexCoord_mixedPiEmb (w : {w : InfinitePlace K // IsComplex w}) (x : ι → K)
    (j : ι) : ‖complexCoord K ι w j (mixedPiEmb K ι x)‖ = w.1 (x j) := by
  have hs : (toMixedPi K ι).symm (mixedPiEmb K ι x) = fun l ↦ mixedEmbedding K (x l) := by
    rw [mixedPiEmb_apply]
    exact (toMixedPi K ι).symm_apply_apply _
  have hval : complexCoord K ι w j (mixedPiEmb K ι x)
      = (((toMixedPi K ι).symm (mixedPiEmb K ι x)) j).2 w := rfl
  have hw : w.1 (x j) = ‖(mixedEmbedding K (x j)).2 w‖ := by
    rw [← normAtPlace_apply_of_isComplex w.2, normAtPlace_apply]
  rw [hval, hs, hw]

open scoped Classical in
omit [Fintype ι] in
theorem iSup_le_of_mem_smul_mixedCube_isReal {r : ℝ} (hr : 0 < r) {x : ι → K}
    (hmem : mixedPiEmb K ι x ∈ r • mixedCube K ι) (w : {w : InfinitePlace K // IsReal w}) :
    (⨆ j, w.1 (x j)) ≤ r * ballRadius 1 := by
  rw [mem_smul_mixedCube hr] at hmem
  refine Real.iSup_le (fun j ↦ ?_) (mul_nonneg hr.le (ballRadius_pos 1).le)
  rw [← abs_realCoord_mixedPiEmb w x j]
  exact hmem.1 w j

open scoped Classical in
omit [Fintype ι] in
theorem iSup_le_of_mem_smul_mixedCube_isComplex {r : ℝ} (hr : 0 < r) {x : ι → K}
    (hmem : mixedPiEmb K ι x ∈ r • mixedCube K ι) (w : {w : InfinitePlace K // IsComplex w}) :
    (⨆ j, w.1 (x j)) ≤ r * ballRadius 2 := by
  rw [mem_smul_mixedCube hr] at hmem
  refine Real.iSup_le (fun j ↦ ?_) (mul_nonneg hr.le (ballRadius_pos 2).le)
  rw [← norm_complexCoord_mixedPiEmb w x j]
  exact hmem.2 w j

omit [Fintype ι] in
open scoped Classical in
 
theorem mulHeight_le_of_mem_smul_mixedCube [Finite ι] {r : ℝ} (hr : 0 < r) {x : ι → K}
    (hx : x ≠ 0)
    (hint : ∀ l, ∃ z : 𝓞 K, (z : K) = x l)
    (hmem : mixedPiEmb K ι x ∈ r • mixedCube K ι) :
    Height.mulHeight x ≤ (r * ballRadius 1) ^ nrRealPlaces K
      * ((r * ballRadius 2) ^ 2) ^ nrComplexPlaces K := by
  have hb1 : (0 : ℝ) ≤ r * ballRadius 1 := mul_nonneg hr.le (ballRadius_pos 1).le
  have hb2 : (0 : ℝ) ≤ r * ballRadius 2 := mul_nonneg hr.le (ballRadius_pos 2).le
  have harch : (∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult)
      ≤ (r * ballRadius 1) ^ nrRealPlaces K * ((r * ballRadius 2) ^ 2) ^ nrComplexPlaces K := by
    rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (InfinitePlace K))
      (fun v ↦ v.IsReal)]
    refine mul_le_mul ?_ ?_
      (Finset.prod_nonneg fun v _ ↦ pow_nonneg (Real.iSup_nonneg fun i ↦ apply_nonneg _ _) _)
      (by positivity)
    · calc ∏ v ∈ Finset.univ.filter (fun v : InfinitePlace K ↦ v.IsReal),
              (⨆ i, v (x i)) ^ v.mult
          ≤ ∏ _v ∈ Finset.univ.filter (fun v : InfinitePlace K ↦ v.IsReal), (r * ballRadius 1) := by
            refine Finset.prod_le_prod₀
              (fun v _ ↦ pow_nonneg (Real.iSup_nonneg fun i ↦ apply_nonneg _ _) _) fun v hv ↦ ?_
            rw [Finset.mem_filter] at hv
            rw [show v.mult = 1 from mult_isReal ⟨v, hv.2⟩, pow_one]
            exact iSup_le_of_mem_smul_mixedCube_isReal hr hmem ⟨v, hv.2⟩
        _ = (r * ballRadius 1) ^ nrRealPlaces K := by
            rw [Finset.prod_const, ← Fintype.card_subtype]
    · calc ∏ v ∈ Finset.univ.filter (fun v : InfinitePlace K ↦ ¬ v.IsReal),
              (⨆ i, v (x i)) ^ v.mult
          ≤ ∏ _v ∈ Finset.univ.filter (fun v : InfinitePlace K ↦ ¬ v.IsReal),
              ((r * ballRadius 2) ^ 2) := by
            refine Finset.prod_le_prod₀
              (fun v _ ↦ pow_nonneg (Real.iSup_nonneg fun i ↦ apply_nonneg _ _) _) fun v hv ↦ ?_
            rw [Finset.mem_filter] at hv
            have hc : v.IsComplex := not_isReal_iff_isComplex.1 hv.2
            rw [show v.mult = 2 from mult_isComplex ⟨v, hc⟩]
            exact pow_le_pow_left₀ (Real.iSup_nonneg fun i ↦ apply_nonneg _ _)
              (iSup_le_of_mem_smul_mixedCube_isComplex hr hmem ⟨v, hc⟩) 2
        _ = ((r * ballRadius 2) ^ 2) ^ nrComplexPlaces K := by
            rw [Finset.prod_const, ← Fintype.card_subtype]
            congr 1
            exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ not_isReal_iff_isComplex)
  have hfin := finprod_finitePlace_le_one hx hint
  have hfin0 : 0 ≤ ∏ᶠ v : FinitePlace K, ⨆ i, v (x i) :=
    finprod_nonneg fun v ↦ Real.iSup_nonneg fun i ↦ apply_nonneg _ _
  have harch0 : 0 ≤ ∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult :=
    Finset.prod_nonneg fun v _ ↦ pow_nonneg (Real.iSup_nonneg fun i ↦ apply_nonneg _ _) _
  rw [NumberField.mulHeight_eq hx]
  calc (∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult) * ∏ᶠ v : FinitePlace K, ⨆ i, v (x i)
      ≤ ((r * ballRadius 1) ^ nrRealPlaces K * ((r * ballRadius 2) ^ 2) ^ nrComplexPlaces K) * 1 :=
        mul_le_mul harch hfin hfin0 (by positivity)
    _ = _ := mul_one _

end NumberField.mixedEmbedding

namespace NumberField.mixedEmbedding

open Module MeasureTheory NumberField NumberField.InfinitePlace
open scoped Pointwise

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]

omit [Fintype ι] in
open scoped Classical in
theorem mulHeight_le_pow_of_mem_smul_mixedCube [Finite ι] {r : ℝ} (hr : 0 < r) {x : ι → K}
    (hx : x ≠ 0)
    (hint : ∀ l, ∃ z : 𝓞 K, (z : K) = x l)
    (hmem : mixedPiEmb K ι x ∈ r • mixedCube K ι) :
    Height.mulHeight x ≤ ((2 : ℝ)⁻¹ ^ nrRealPlaces K * (π : ℝ)⁻¹ ^ nrComplexPlaces K)
      * r ^ finrank ℚ K := by
  refine (mulHeight_le_of_mem_smul_mixedCube hr hx hint hmem).trans (le_of_eq ?_)
  have hb2 : (ballRadius 2) ^ 2 = (π : ℝ)⁻¹ := by
    rw [ballRadius_two, div_pow, one_pow, Real.sq_sqrt Real.pi_pos.le, inv_eq_one_div]
  have e1 : (r * ballRadius 1) ^ nrRealPlaces K
      = (2 : ℝ)⁻¹ ^ nrRealPlaces K * r ^ nrRealPlaces K := by
    rw [ballRadius_one, mul_pow, one_div]; ring
  have e2 : ((r * ballRadius 2) ^ 2) ^ nrComplexPlaces K
      = (π : ℝ)⁻¹ ^ nrComplexPlaces K * r ^ (2 * nrComplexPlaces K) := by
    rw [mul_pow, hb2, mul_pow, ← pow_mul]; ring
  rw [e1, e2, ← InfinitePlace.card_add_two_mul_card_eq_rank K, pow_add]
  ring

section Span

variable [LinearOrder ι] (V : Submodule K (ι → K))

omit [Fintype ι] [LinearOrder ι] in
open scoped Classical in
theorem convex_preimage_mixedCube :
    Convex ℝ ((Subtype.val : ↥V.mixedSpan → mixedPi K ι) ⁻¹' mixedCube K ι) :=
  convex_mixedCube.linear_preimage (V.mixedSpan.subtype)

omit [Fintype ι] [LinearOrder ι] in
open scoped Classical in
theorem neg_mem_preimage_mixedCube {x : ↥V.mixedSpan}
    (hx : x ∈ (Subtype.val : ↥V.mixedSpan → mixedPi K ι) ⁻¹' mixedCube K ι) :
    -x ∈ (Subtype.val : ↥V.mixedSpan → mixedPi K ι) ⁻¹' mixedCube K ι := by
  simpa using neg_mem_mixedCube hx

omit [Fintype ι] [LinearOrder ι] in
open scoped Classical in
theorem isClosed_preimage_mixedCube [Finite ι] :
    IsClosed ((Subtype.val : ↥V.mixedSpan → mixedPi K ι) ⁻¹' mixedCube K ι) :=
  isClosed_mixedCube.preimage continuous_subtype_val

omit [Fintype ι] [LinearOrder ι] in
open scoped Classical in
theorem isBounded_preimage_mixedCube [Finite ι] :
    Bornology.IsBounded ((Subtype.val : ↥V.mixedSpan → mixedPi K ι) ⁻¹' mixedCube K ι) := by
  let _i : Fintype ι := Fintype.ofFinite ι
  obtain ⟨M, hM⟩ :=
    (Metric.isBounded_iff_subset_closedBall (0 : mixedPi K ι)).1 (isBounded_mixedCube (K := K))
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨M, fun x hx ↦ ?_⟩
  have h := hM hx
  rw [mem_closedBall_zero_iff] at h ⊢
  exact h

omit [Fintype ι] [LinearOrder ι] in
open scoped Classical in
theorem interior_preimage_mixedCube_nonempty [Finite ι] :
    (interior ((Subtype.val : ↥V.mixedSpan → mixedPi K ι) ⁻¹' mixedCube K ι)).Nonempty := by
  let _i : Fintype ι := Fintype.ofFinite ι
  refine ⟨0, ?_⟩
  rw [mem_interior_iff_mem_nhds]
  refine continuous_subtype_val.continuousAt.preimage_mem_nhds ?_
  exact convex_mixedCube.mem_nhds_zero_of_symmetric (fun x hx ↦ neg_mem_mixedCube hx)
    interior_mixedCube_nonempty

open scoped Classical in
 
theorem prod_successiveMinimum_mixedCube_le :
    (∏ i ∈ Finset.range (finrank ℚ K * finrank K V),
        ZLattice.successiveMinimum V.mixedLattice
          ((Subtype.val : ↥V.mixedSpan → mixedPi K ι) ⁻¹' mixedCube K ι) i)
      ≤ (2 : ℝ) ^ (finrank ℚ K * finrank K V)
          * (((2 : ℝ)⁻¹ ^ nrComplexPlaces K * Real.sqrt |(NumberField.discr K : ℝ)|)
              ^ finrank K V * V.arakelovMulHeight) := by
  have hmink := ZLattice.prod_successiveMinimum_mul_measure_le V.mixedLattice volume
    (convex_preimage_mixedCube V) (fun x hx ↦ neg_mem_preimage_mixedCube V hx)
    (interior_preimage_mixedCube_nonempty V) (isBounded_preimage_mixedCube V)
  rw [V.finrank_mixedSpan, Submodule.covolume_mixedLattice] at hmink
  have hfinite : volume ((Subtype.val : ↥V.mixedSpan → mixedPi K ι) ⁻¹' mixedCube K ι) ≠ ⊤ :=
    (isBounded_preimage_mixedCube V).measure_lt_top.ne
  have hvol1 : (1 : ℝ)
      ≤ (volume ((Subtype.val : ↥V.mixedSpan → mixedPi K ι) ⁻¹' mixedCube K ι)).toReal := by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono hfinite (one_le_volume_preimage_mixedCube _)
  have hprod0 : 0 ≤ ∏ i ∈ Finset.range (finrank ℚ K * finrank K V),
      ZLattice.successiveMinimum V.mixedLattice
        ((Subtype.val : ↥V.mixedSpan → mixedPi K ι) ⁻¹' mixedCube K ι) i :=
    Finset.prod_nonneg fun i hi ↦ (ZLattice.successiveMinimum_pos V.mixedLattice
      (convex_preimage_mixedCube V) (fun x hx ↦ neg_mem_preimage_mixedCube V hx)
      (interior_preimage_mixedCube_nonempty V) (isBounded_preimage_mixedCube V)
      (by rw [V.finrank_mixedSpan]; exact Finset.mem_range.1 hi)).le
  refine le_trans ?_ hmink
  nlinarith [hprod0, hvol1]

end Span

end NumberField.mixedEmbedding
namespace NumberField

open Module MeasureTheory NumberField NumberField.InfinitePlace Matrix
open NumberField.mixedEmbedding
open scoped Pointwise

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]

section Main

variable [LinearOrder ι] (V : Submodule K (ι → K))

open scoped Classical in
 
theorem exists_basis_prod_mulHeight_le :
    ∃ x : Fin (finrank K V) → (ι → K), LinearIndependent K x ∧
      (∀ l, x l ∈ V.integerPoints) ∧
      (∏ l, Height.mulHeight (x l))
        ≤ (2 / π) ^ (finrank K V * nrComplexPlaces K)
            * (Real.sqrt |(NumberField.discr K : ℝ)| ^ finrank K V * V.arakelovMulHeight) := by
  set B : Set ↥V.mixedSpan := (Subtype.val : ↥V.mixedSpan → mixedPi K ι) ⁻¹' mixedCube K ι with hB
  have hconv := convex_preimage_mixedCube V
  have hsymm : ∀ z ∈ B, -z ∈ B := fun z hz ↦ neg_mem_preimage_mixedCube V hz
  have hintn := interior_preimage_mixedCube_nonempty V
  have hbdd := isBounded_preimage_mixedCube V
  have hcl := isClosed_preimage_mixedCube V
  obtain ⟨v, hvL, hvind, hvmem⟩ :=
    ZLattice.exists_linearIndependent_mem_smul_successiveMinimum V.mixedLattice hconv hsymm hintn
      hbdd hcl
  have hfr : finrank ℝ ↥V.mixedSpan = finrank ℚ K * finrank K V := V.finrank_mixedSpan
  set e : Fin (finrank ℚ K * finrank K V) ≃ Fin (finrank ℝ ↥V.mixedSpan) := finCongr hfr.symm
    with he
  have hlift : ∀ j, ∃ z ∈ V.integerPoints, mixedPiEmb K ι z = ((v (e j) : mixedPi K ι)) :=
    fun j ↦ (mem_mixedLattice_iff V).1 (hvL (e j))
  choose x hxmem hxemb using hlift
  set fQ : (ι → K) →ₗ[ℚ] mixedPi K ι := (mixedPiEmb K ι).toAddMonoidHom.toRatLinearMap with hfQ
  have hindR : LinearIndependent ℝ (fQ ∘ x) := by
    have h1 : LinearIndependent ℝ (fun j ↦ v (e j)) := hvind.comp e e.injective
    have h2 : LinearIndependent ℝ (fun j ↦ ((v (e j) : mixedPi K ι))) :=
      h1.map' (V.mixedSpan.subtype) (Submodule.ker_subtype _)
    have hfQapp : ∀ z, fQ z = mixedPiEmb K ι z := fun z ↦ rfl
    simpa only [Function.comp_def, hfQapp, hxemb] using h2
  obtain ⟨s, hsind, hsle⟩ :=
    LinearIndependent.exists_linearIndependent_comp_finrank_mul (F := ℚ) (E := ℝ) fQ hindR
  refine ⟨x ∘ s, hsind, fun l ↦ hxmem _, ?_⟩
  set lam : ℕ → ℝ := ZLattice.successiveMinimum V.mixedLattice B with hlam
  set C : ℝ := (2 : ℝ)⁻¹ ^ nrRealPlaces K * (π : ℝ)⁻¹ ^ nrComplexPlaces K with hC
  have hCpos : 0 < C := by
    have := Real.pi_pos
    positivity
  have hdpos : 0 < finrank ℚ K := Module.finrank_pos
  have hlampos : ∀ i, i < finrank ℚ K * finrank K V → 0 < lam i := fun i hi ↦
    ZLattice.successiveMinimum_pos V.mixedLattice hconv hsymm hintn hbdd (by rw [hfr]; exact hi)
  have hlamnn : ∀ i, 0 ≤ lam i := by
    intro i
    rcases lt_or_ge i (finrank ℚ K * finrank K V) with h | h
    · exact (hlampos i h).le
    · rw [hlam, ZLattice.successiveMinimum_eq_zero_of_le _ _ (by rw [hfr]; exact h)]
  have hlammono : ∀ i j, i ≤ j → j < finrank ℚ K * finrank K V → lam i ≤ lam j :=
    fun i j hij hj ↦
      ZLattice.successiveMinimum_le_of_le hij (by rw [hfr]; exact hj) hconv hsymm hintn
  have hsmulcoe : ∀ (r : ℝ) (z : ↥V.mixedSpan), z ∈ r • B →
      (z : mixedPi K ι) ∈ r • mixedCube K ι := by
    rintro r z ⟨b, hb, rfl⟩
    exact ⟨(b : mixedPi K ι), hb, by simp⟩
  have hheight : ∀ l : Fin (finrank K V),
      Height.mulHeight ((x ∘ s) l) ≤ C * lam (finrank ℚ K * l.val) ^ finrank ℚ K := by
    intro l
    have hsl : (s l).val < finrank ℚ K * finrank K V := (s l).isLt
    have hdl : finrank ℚ K * l.val < finrank ℚ K * finrank K V :=
      (Nat.mul_lt_mul_left hdpos).2 l.isLt
    have hmem : mixedPiEmb K ι (x (s l)) ∈ (lam (s l).val) • mixedCube K ι := by
      have h := hsmulcoe _ _ (hvmem (e (s l)))
      rwa [← hxemb (s l)] at h
    have hintg : ∀ j, ∃ z : 𝓞 K, (z : K) = (x (s l)) j :=
      (Submodule.mem_integerPoints.1 (hxmem (s l))).2
    have h1 : Height.mulHeight (x (s l)) ≤ C * (lam (s l).val) ^ finrank ℚ K :=
      mulHeight_le_pow_of_mem_smul_mixedCube (hlampos _ hsl) (hsind.ne_zero l) hintg hmem
    refine h1.trans ?_
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hlampos _ hsl).le (hlammono _ _ (hsle l) hdl) _) hCpos.le
  have key : ∀ (t h : ℝ) (a b k : ℕ),
      ((2 : ℝ)⁻¹ ^ a * (π : ℝ)⁻¹ ^ b) ^ k * ((2 : ℝ) ^ ((a + 2 * b) * k)
          * (((2 : ℝ)⁻¹ ^ b * t) ^ k * h))
        = (2 / π : ℝ) ^ (k * b) * (t ^ k * h) := by
    intro t h a b k
    have hπ : π ≠ 0 := Real.pi_ne_zero
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_pow, ← pow_mul, div_pow]
    simp only [inv_pow]
    field_simp
    ring
  calc (∏ l, Height.mulHeight ((x ∘ s) l))
      ≤ ∏ l : Fin (finrank K V), C * lam (finrank ℚ K * l.val) ^ finrank ℚ K :=
        Finset.prod_le_prod₀ (fun l _ ↦ (Height.mulHeight_pos _).le) fun l _ ↦ hheight l
    _ = C ^ finrank K V * ∏ l : Fin (finrank K V), lam (finrank ℚ K * l.val) ^ finrank ℚ K := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ C ^ finrank K V * ∏ j ∈ Finset.range (finrank ℚ K * finrank K V), lam j := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [Fin.prod_univ_eq_prod_range (fun i ↦ lam (finrank ℚ K * i) ^ finrank ℚ K)]
        exact Finset.prod_pow_le_prod_range hlamnn hlammono _ _ le_rfl
    _ ≤ C ^ finrank K V * ((2 : ℝ) ^ (finrank ℚ K * finrank K V)
          * (((2 : ℝ)⁻¹ ^ nrComplexPlaces K * Real.sqrt |(NumberField.discr K : ℝ)|)
              ^ finrank K V * V.arakelovMulHeight)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact prod_successiveMinimum_mixedCube_le V
    _ = (2 / π) ^ (finrank K V * nrComplexPlaces K)
          * (Real.sqrt |(NumberField.discr K : ℝ)| ^ finrank K V * V.arakelovMulHeight) := by
        rw [hC, ← InfinitePlace.card_add_two_mul_card_eq_rank K]
        exact key _ _ _ _ _

open scoped Classical in
 
theorem exists_basis_prod_absMulHeight_le' :
    ∃ x : Fin (finrank K V) → (ι → K), LinearIndependent K x ∧
      (∀ l, x l ∈ V.integerPoints) ∧
      (∏ l, absMulHeight (x l))
        ≤ (2 / π) ^ ((finrank K V * nrComplexPlaces K : ℝ) / finrank ℚ K)
          * |(NumberField.discr K : ℝ)| ^ ((finrank K V : ℝ) / (2 * finrank ℚ K))
          * V.arakelovMulHeight ^ (finrank ℚ K : ℝ)⁻¹ := by
  obtain ⟨x, hind, hmem, hle⟩ := exists_basis_prod_mulHeight_le V
  refine ⟨x, hind, hmem, ?_⟩
  have hdne : ((finrank ℚ K : ℝ)) ≠ 0 := Nat.cast_ne_zero.2 (Module.finrank_pos).ne'
  have hHpos := V.arakelovMulHeight_pos
  have hprod : (∏ l, absMulHeight (x l))
      = (∏ l, Height.mulHeight (x l)) ^ (finrank ℚ K : ℝ)⁻¹ := by
    rw [← Real.finsetProd_rpow _ _ (fun l _ ↦ (Height.mulHeight_pos _).le) _]
    exact Finset.prod_congr rfl fun l _ ↦ absMulHeight_eq _
  rw [hprod]
  have hstep := Real.rpow_le_rpow (Finset.prod_nonneg fun l _ ↦ (Height.mulHeight_pos _).le)
    hle (by positivity : (0 : ℝ) ≤ (finrank ℚ K : ℝ)⁻¹)
  refine hstep.trans (le_of_eq ?_)
  have hD : (Real.sqrt |(NumberField.discr K : ℝ)| ^ finrank K V) ^ ((finrank ℚ K : ℝ))⁻¹
      = |(NumberField.discr K : ℝ)| ^ ((finrank K V : ℝ) / (2 * finrank ℚ K)) := by
    rw [Real.sqrt_eq_rpow,
      ← Real.rpow_natCast (|(NumberField.discr K : ℝ)| ^ (1 / 2 : ℝ)) (finrank K V),
      ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul (abs_nonneg _)]
    congr 1
    field_simp
  have hpi : ((2 / π : ℝ) ^ (finrank K V * nrComplexPlaces K)) ^ ((finrank ℚ K : ℝ))⁻¹
      = (2 / π : ℝ) ^ ((finrank K V * nrComplexPlaces K : ℝ) / finrank ℚ K) := by
    have h0 : (0 : ℝ) ≤ 2 / π := by positivity
    rw [← Real.rpow_natCast (2 / π : ℝ) (finrank K V * nrComplexPlaces K), ← Real.rpow_mul h0]
    congr 1
    push_cast
    ring
  rw [Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity), hD, hpi]
  ring

open scoped Classical in
 
theorem exists_basis_prod_absMulHeight_le :
    ∃ x : Fin (finrank K V) → (ι → K), LinearIndependent K x ∧
      (∀ l, x l ∈ V.integerPoints) ∧
      (∏ l, absMulHeight (x l))
        ≤ |(NumberField.discr K : ℝ)| ^ ((finrank K V : ℝ) / (2 * finrank ℚ K))
          * V.arakelovMulHeight ^ (finrank ℚ K : ℝ)⁻¹ := by
  obtain ⟨x, hind, hmem, hle⟩ := exists_basis_prod_absMulHeight_le' V
  refine ⟨x, hind, hmem, hle.trans ?_⟩
  have hpi1 : (2 / π : ℝ) ^ ((finrank K V * nrComplexPlaces K : ℝ) / finrank ℚ K) ≤ 1 := by
    refine Real.rpow_le_one (by positivity) ?_ (by positivity)
    rw [div_le_one Real.pi_pos]
    linarith [Real.pi_gt_three]
  have hpos : (0 : ℝ) ≤ |(NumberField.discr K : ℝ)| ^ ((finrank K V : ℝ) / (2 * finrank ℚ K))
      * V.arakelovMulHeight ^ (finrank ℚ K : ℝ)⁻¹ :=
    mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (Real.rpow_nonneg V.arakelovMulHeight_pos.le _)
  rw [mul_assoc]
  exact mul_le_of_le_one_left hpos hpi1


end Main

section Kernel

variable [LinearOrder ι] {m : ℕ}

open scoped Classical in
 
theorem exists_basis_ker_prod_absMulHeight_le' {μ : Type*} (A : Matrix μ ι K) {k : ℕ}
    (hk : finrank K (LinearMap.ker A.mulVecLin) = k) :
    ∃ b : Basis (Fin k) K ↥(LinearMap.ker A.mulVecLin),
      (∀ l j, IsIntegral ℤ ((b l : ι → K) j)) ∧
      (∏ l, absMulHeight (fun j ↦ (b l : ι → K) j)) ≤
        (2 / π) ^ ((k * nrComplexPlaces K : ℝ) / finrank ℚ K)
          * |(NumberField.discr K : ℝ)| ^ ((k : ℝ) / (2 * finrank ℚ K))
          * (Submodule.span K (Set.range A.row)).arakelovMulHeight ^ (finrank ℚ K : ℝ)⁻¹ := by
  subst hk
  obtain ⟨x, hind, hmem, hle⟩ :=
    exists_basis_prod_absMulHeight_le' (LinearMap.ker A.mulVecLin)
  have hxV : ∀ l, x l ∈ LinearMap.ker A.mulVecLin :=
    fun l ↦ (Submodule.mem_integerPoints.1 (hmem l)).1
  have hind' : LinearIndependent K (fun l ↦ (⟨x l, hxV l⟩ : ↥(LinearMap.ker A.mulVecLin))) :=
    LinearIndependent.of_comp (LinearMap.ker A.mulVecLin).subtype hind
  have hsp : Submodule.span K
      (Set.range (fun l ↦ (⟨x l, hxV l⟩ : ↥(LinearMap.ker A.mulVecLin)))) = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [finrank_span_eq_card hind', Fintype.card_fin]
  refine ⟨Basis.mk hind' (le_of_eq hsp.symm), ?_, ?_⟩
  · intro l j
    rw [Basis.coe_mk]
    obtain ⟨z, hz⟩ := (Submodule.mem_integerPoints.1 (hmem l)).2 j
    rw [show ((⟨x l, hxV l⟩ : ↥(LinearMap.ker A.mulVecLin)) : ι → K) j = x l j from rfl, ← hz]
    exact z.2
  · rw [Basis.coe_mk, ← Matrix.arakelovMulHeight_ker_mulVecLin A]
    exact hle

open scoped Classical in
 
theorem exists_basis_ker_prod_absMulHeight_le {μ : Type*} (A : Matrix μ ι K) {k : ℕ}
    (hk : finrank K (LinearMap.ker A.mulVecLin) = k) :
    ∃ b : Basis (Fin k) K ↥(LinearMap.ker A.mulVecLin),
      (∀ l j, IsIntegral ℤ ((b l : ι → K) j)) ∧
      (∏ l, absMulHeight (fun j ↦ (b l : ι → K) j)) ≤
        |(NumberField.discr K : ℝ)| ^ ((k : ℝ) / (2 * finrank ℚ K))
          * (Submodule.span K (Set.range A.row)).arakelovMulHeight ^ (finrank ℚ K : ℝ)⁻¹ := by
  obtain ⟨b, hint, hle⟩ := exists_basis_ker_prod_absMulHeight_le' A hk
  refine ⟨b, hint, hle.trans ?_⟩
  have hpi1 : (2 / π : ℝ) ^ ((k * nrComplexPlaces K : ℝ) / finrank ℚ K) ≤ 1 := by
    refine Real.rpow_le_one (by positivity) ?_ (by positivity)
    rw [div_le_one Real.pi_pos]
    linarith [Real.pi_gt_three]
  have hpos : (0 : ℝ) ≤ |(NumberField.discr K : ℝ)| ^ ((k : ℝ) / (2 * finrank ℚ K))
      * (Submodule.span K (Set.range A.row)).arakelovMulHeight ^ (finrank ℚ K : ℝ)⁻¹ :=
    mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (Real.rpow_nonneg (Submodule.arakelovMulHeight_pos _).le _)
  rw [mul_assoc]
  exact mul_le_of_le_one_left hpos hpi1

end Kernel


end NumberField
end
end BaysSec_219
