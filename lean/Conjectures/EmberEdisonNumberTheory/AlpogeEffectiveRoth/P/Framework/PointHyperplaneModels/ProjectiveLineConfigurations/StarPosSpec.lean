module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.EnumOnePoint

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace BinaryForms
namespace LeOfTendstoOfTendstoSqueezeZeroTheory
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}

theorem subLeDist_29 (s : OnePoint K) (z z' : M.F) (ξ finiteIndexInProof : submonoidEnd Λ M) :
    submonoidEnd.isIntegralToSubring s z ξ - submonoidEnd.isIntegralToSubring s z' finiteIndexInProof ≤ dist z z' * radius ξ + radius z' * dist ξ finiteIndexInProof := by
  linarith [submonoidEnd.subLeDist ξ s z z', submonoidEnd.subLeDist_5 ξ finiteIndexInProof s z']

theorem tendstoGtMatrix_2 {α : Type*} {l : Filter α} (s : OnePoint K) {z : α → M.F} {y : M.F} {ξ : α → submonoidEnd Λ M}
    {η : submonoidEnd Λ M} (hz : Tendsto z l (𝓝 y)) (hξ : Tendsto ξ l (𝓝 η)) :
    Tendsto (fun i => submonoidEnd.isIntegralToSubring s (z i) (ξ i)) l (𝓝 (submonoidEnd.isIntegralToSubring s y η)) := by
  have up : Tendsto (fun i => submonoidEnd.isIntegralToSubring s y η + (dist (z i) y * radius (ξ i) + radius y * dist (ξ i) η)) l
      (𝓝 (submonoidEnd.isIntegralToSubring s y η + (dist y y * radius η + radius y * dist η η))) := by
    unfold radius
    exact (((hz.dist tendsto_const_nhds).mul (hξ.dist tendsto_const_nhds)).add
      ((hξ.dist tendsto_const_nhds).const_mul _)).const_add _
  have low : Tendsto (fun i => submonoidEnd.isIntegralToSubring s y η - (dist y (z i) * radius η + radius (z i) * dist η (ξ i))) l
      (𝓝 (submonoidEnd.isIntegralToSubring s y η - (dist y y * radius η + radius y * dist η η))) := by
    unfold radius
    exact (((tendsto_const_nhds.dist hz).mul_const _).add
      ((hz.dist tendsto_const_nhds).mul (tendsto_const_nhds.dist hξ))).const_sub _
  simp only [dist_self, zero_mul, mul_zero, add_zero, sub_zero] at up low
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le low up
    (fun i => by linarith [subLeDist_29 s y (z i) η (ξ i)]) fun i => by linarith [subLeDist_29 s (z i) y (ξ i) η]

theorem tendstoGtLim {α X : Type*} [MetricSpace X] [RadialMetricAction X] {l : Filter α} {x y : α → X} {a b : X}
    (hx : Tendsto x l (𝓝 a)) (hy : Tendsto y l (𝓝 b)) : Tendsto (fun i => conePairing (x i) (y i)) l (𝓝 (conePairing a b)) := by
  unfold conePairing radius
  exact ((((hx.dist tendsto_const_nhds).pow 2).add ((hy.dist tendsto_const_nhds).pow 2)).sub
    ((hx.dist hy).pow 2)).div_const 2

variable {N : Finset (OnePoint K)} {z : ℕ → OnePoint K → M.F} {y : OnePoint K → M.F} {h : ℕ → submonoidEnd Λ M}

theorem cauchySeqInProof (H : ∀ n, submonoidEnd.DegMatrixCondition N (z n) (h n)) (hz : ∀ v ∈ N, Tendsto (z · v) atTop (𝓝 (y v))) :
    CauchySeq h := by
  have sum : Tendsto (fun m : ℕ × ℕ => ∑ v ∈ N, dist (z m.1 v) (z m.2 v)) atTop (𝓝 (∑ v ∈ N, dist (y v) (y v))) :=
    tendsto_finsetSum N fun v hvImpl =>
      ((hz v hvImpl).comp (prod_atTop_atTop_eq (α := ℕ) (β := ℕ) ▸ tendsto_fst)).dist
        ((hz v hvImpl).comp (prod_atTop_atTop_eq (α := ℕ) (β := ℕ) ▸ tendsto_snd))
  simp only [dist_self, Finset.sum_const_zero] at sum
  exact cauchySeq_iff_tendsto_dist_atTop_0.2
    (squeeze_zero (fun _ => dist_nonneg) (fun m => (H m.1).filterLeDist (H m.2)) sum)

theorem matrixLeOfTendstoOfTendsto (H : ∀ n, submonoidEnd.DegMatrixCondition N (z n) (h n)) (hz : ∀ v ∈ N, Tendsto (z · v) atTop (𝓝 (y v)))
    {g : submonoidEnd Λ M} (hg : Tendsto h atTop (𝓝 g)) : submonoidEnd.DegMatrixCondition N y g := by
  have le : ∀ ξ : submonoidEnd Λ M, ξ.MatrixSubmonoidEndCondition → submonoidEnd.TotalDegreeTopCondition N y ξ ≤ conePairing ξ g := fun ξ hξ =>
    le_of_tendsto_of_tendsto' ((tendsto_finsetSum N fun v hvImpl =>
      tendstoGtMatrix_2 v (hz v hvImpl) tendsto_const_nhds).sub_const ξ.ringHomEqSupport) (tendstoGtLim tendsto_const_nhds hg)
      fun n => (H n).le ξ hξ
  have dg : Tendsto (fun n => (h n).ringHomEqSupport) atTop (𝓝 (∑ v ∈ N, submonoidEnd.isIntegralToSubring v (y v) g - conePairing g g)) := by
    refine ((tendsto_finsetSum N fun v hvImpl => tendstoGtMatrix_2 v (hz v hvImpl) hg).sub (tendstoGtLim hg hg)).congr fun n => ?_
    have := (H n).eq
    rw [submonoidEnd.TotalDegreeTopCondition] at this
    rw [matrixEqPow]
    linarith
  have Dg : Tendsto (fun n => (h n).matrixInProof_16) atTop (𝓝 (ENNReal.ofReal (∑ v ∈ N, submonoidEnd.isIntegralToSubring v (y v) g - conePairing g g))) :=
    (ENNReal.tendsto_ofReal dg).congr fun n => ENNReal.ofReal_toReal (H n).fin
  have rankBound_2 := (g.matrixLeLiminf h hg).trans_eq Dg.liminf_eq
  have fin : g.MatrixSubmonoidEndCondition := ne_top_of_le_ne_top ENNReal.ofReal_ne_top rankBound_2
  have curBound : g.ringHomEqSupport ≤ ∑ v ∈ N, submonoidEnd.isIntegralToSubring v (y v) g - conePairing g g :=
    ENNReal.toReal_le_of_le_ofReal (ge_of_tendsto' dg fun n => ENNReal.toReal_nonneg) rankBound_2
  refine ⟨fin, le, le_antisymm ((le g fin).trans_eq (matrixEqPow g)) ?_⟩
  rw [submonoidEnd.TotalDegreeTopCondition, ← matrixEqPow]
  linarith

omit [Infinite K] in
theorem lamMemAdd (f : ℕ) (s : OnePoint K) : Λ.up (f + 1) s = Λ.up f (Λ.up 1 s) := by
  cases s <;> rfl

omit [Infinite K] in
theorem onePointIdentity_2 (s : OnePoint K) : Λ.up 0 s = s := by
  cases s <;> rfl

omit [Infinite K] in
theorem addEqMul_6 (f : ℕ) : Λ.Q (f + 1) = Λ.q * Λ.Q f := by simp [Frobenius.Q, pow_succ']

omit [Infinite K] in
theorem injectiveInProof_24 (f : ℕ) : Function.Injective (Λ.down f) := Function.LeftInverse.injective (Λ.sIdentity_5 f)

theorem valuationBoundIdentity_25 (f : ℕ) (ξ : submonoidEnd Λ M) (s : OnePoint K) : (submonoidEnd.valuationBound_3^[f] ξ).ringHomBound s = ξ.ringHomBound (Λ.up f s) := by
  induction f generalizing s with
  | zero => rw [onePointIdentity_2, Function.iterate_zero_apply]
  | succ f ih => rw [Function.iterate_succ_apply', submonoidEnd.valuationBoundIdentity_15, ih, lamMemAdd f]

theorem matrixIdentity_709 (f : ℕ) (ξ η : submonoidEnd Λ M) (s : OnePoint K) (x : M.F) :
    conePairing (submonoidEnd.valuationBound_3^[f] ξ) (submonoidEnd.valuationBound_3^[f] η) = conePairing ξ η ∧ (submonoidEnd.valuationBound_3^[f] ξ).matrixInProof_16 = Λ.Q f * ξ.matrixInProof_16 ∧
      submonoidEnd.isIntegralToSubring s (Λ.Q f • x) (submonoidEnd.valuationBound_3^[f] ξ) = Λ.Q f * submonoidEnd.isIntegralToSubring (Λ.up f s) x ξ := by
  induction f generalizing s with
  | zero => simp [Frobenius.Q, onePointIdentity_2]
  | succ f ih =>
    obtain ⟨h₁, h₂, h₃⟩ := submonoidEnd.matrixIdentity_252 (submonoidEnd.valuationBound_3^[f] ξ) (submonoidEnd.valuationBound_3^[f] η) s (Λ.Q f • x)
    obtain ⟨k₁, k₂, k₃⟩ := ih (Λ.up 1 s)
    simp only [Function.iterate_succ_apply', addEqMul_6, mul_smul, lamMemAdd f]
    rw [h₁, h₂, h₃, k₁, k₂, k₃]
    push_cast
    exact ⟨rfl, (mul_assoc ..).symm, (mul_assoc ..).symm⟩

variable [DecidableEq (OnePoint K)]

theorem insertEqAdd {s : OnePoint K} (hs : s ∉ N) {y' : OnePoint K → M.F} (e : ∀ v ∈ N, y' v = y v) (ξ : submonoidEnd Λ M) :
    submonoidEnd.TotalDegreeTopCondition (insert s N) y' ξ = submonoidEnd.isIntegralToSubring s (y' s) ξ + submonoidEnd.TotalDegreeTopCondition N y ξ := by
  rw [submonoidEnd.TotalDegreeTopCondition, submonoidEnd.TotalDegreeTopCondition, Finset.sum_insert hs, Finset.sum_congr rfl fun v hvImpl => congrArg (submonoidEnd.isIntegralToSubring v · ξ) (e v hvImpl),
    add_sub_assoc]

theorem imageEqMul (f : ℕ) (N : Finset (OnePoint K)) (y : OnePoint K → M.F) (ξ : submonoidEnd Λ M) :
    submonoidEnd.TotalDegreeTopCondition (N.image (Λ.down f)) (fun v => Λ.Q f • y (Λ.up f v)) (submonoidEnd.valuationBound_3^[f] ξ) = Λ.Q f * submonoidEnd.TotalDegreeTopCondition N y ξ := by
  have con := fun s x => (matrixIdentity_709 f ξ ξ s x).2.2
  simp only [submonoidEnd.TotalDegreeTopCondition, submonoidEnd.ringHomEqSupport, (matrixIdentity_709 f ξ ξ OnePoint.infty 0).2.1, con, ENNReal.toReal_mul,
    ENNReal.coe_toReal, Finset.sum_image (injectiveInProof_24 f).injOn, Frobenius.sIdentity_5, mul_sub, Finset.mul_sum]

theorem starPosSpec (f : ℕ) {g : submonoidEnd Λ M}
    (H : submonoidEnd.DegMatrixCondition (N.image (Λ.down f)) (fun v => Λ.Q f • y (Λ.up f v)) (Λ.Q f • submonoidEnd.valuationBound_3^[f] g)) :
    submonoidEnd.DegMatrixCondition N y g := by
  have Q : (0 : ℝ) < Λ.Q f := Λ.starPos f
  have spec := fun ξ η : submonoidEnd Λ M => matrixIdentity_709 f ξ η OnePoint.infty 0
  have fin : ∀ ξ : submonoidEnd Λ M, (submonoidEnd.valuationBound_3^[f] ξ).MatrixSubmonoidEndCondition ↔ ξ.MatrixSubmonoidEndCondition := fun ξ => by
    simp [submonoidEnd.MatrixSubmonoidEndCondition, (spec ξ ξ).2.1, ENNReal.mul_eq_top, (Λ.starPos f).ne']
  refine ⟨(fin g).1 ?_, fun ξ hξ => ?_, ?_⟩
  · simpa [← mul_smul, (Λ.starPos f).ne'] using H.fin.smul (Λ.Q f)⁻¹
  · have := H.le _ ((fin ξ).2 hξ)
    rw [imageEqMul, matrixIdentity_2, (spec ξ g).1] at this
    exact le_of_mul_le_mul_left this Q
  · have := H.eq
    rw [submonoidEnd.mulIdentity_38, imageEqMul, ← matrixEqPow, matrixIdentity_9, (spec g g).1, matrixEqPow, mul_assoc] at this
    exact mul_left_cancel₀ Q.ne' (mul_left_cancel₀ Q.ne' this)

end LeOfTendstoOfTendstoSqueezeZeroTheory
end BinaryForms
end ArithmeticProofFramework
