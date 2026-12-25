module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.IsClosed
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.MatrixIdentity
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.AddIdentity
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.LowStepFtopDataMono

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace L2Filtration
open RadialMetricAction RealValuedLattice
variable {L L' : Type*} [CompleteRankLattice L] [CompleteRankLattice L']

theorem relBound_72 {f : L → L'} (hf : Monotone f)
    (evalBoundInProof : ∀ a b, b ≤ a → val (f a) - val (f b) ≤ val a - val b) (a b : L) : rel (f a) (f b) ≤ rel a b := by
  have h₁ := evalBoundInProof a (a ⊓ b) inf_le_left
  have h₂ := strictMonotoneLe (hf.map_inf_le a b)
  rw [rel, rel]
  linarith

theorem stepBoundInProof_29 {f : L → L'} (hf : Monotone f)
    (evalBoundInProof : ∀ a b, b ≤ a → val (f a) - val (f b) ≤ val a - val b) {α : Type*} {l : Filter α} [l.NeBot]
    {x : α → L2Filtration L} {y : α → L2Filtration L'} {x₀ : L2Filtration L} {y₀ : L2Filtration L'} (hx : Tendsto x l (𝓝 x₀)) (hy : Tendsto y l (𝓝 y₀))
    (h : ∀ n a, f ((x n).step a) ≤ (y n).step a) (a : ℝ) : f (x₀.step a) ≤ y₀.step a := by
  rw [y₀.left a]
  refine le_iInf₂ fun b hb => aLeB ?_
  obtain ⟨r, hr, rfl⟩ : ∃ r > 0, b = a - r - r := ⟨(a - b) / 2, by linarith [mem_Iio.1 hb], by ring⟩
  have bound : ∀ n, r ^ 2 * rel (f (x₀.step a)) (y₀.step (a - r - r)) ≤ dist x₀ (x n) ^ 2 + dist (y n) y₀ ^ 2 := by
    intro n
    have h₁ := relBound_2 (f (x₀.step a)) (f ((x n).step (a - r))) (y₀.step (a - r - r))
    have h₂ := relBound_72 hf evalBoundInProof (x₀.step a) ((x n).step (a - r))
    have h₃ := relBound_3 (h n (a - r)) (y₀.step (a - r - r))
    have h₄ := mul_le_mul_of_nonneg_left (h₁.trans (add_le_add h₂ h₃)) (sq_nonneg r)
    linarith [relLeDist x₀ (x n) a hr, relLeDist (y n) y₀ (a - r) hr]
  have lim : Tendsto (fun n => dist x₀ (x n) ^ 2 + dist (y n) y₀ ^ 2) l (𝓝 0) := by
    simpa using (((tendsto_const_nhds (x := x₀)).dist hx).pow 2).add ((hy.dist (tendsto_const_nhds (x := y₀))).pow 2)
  have := ge_of_tendsto' lim bound
  exact nonpos_of_mul_nonpos_right this (by positivity)

theorem distLeMul_38 {x y : L2Filtration L} {R : ℝ} (hx : LowStepFtopData x R) (hy : LowStepFtopData y R)
    (h : ∀ a, x.step a ≤ y.step a) : dist x y ^ 2 ≤ 2 * R * (y.firstMoment - x.firstMoment) := by
  have e : ∫ p, |p.1 - p.2| ∂jointRankMeasure x y = y.firstMoment - x.firstMoment := by
    rw [measureIdentity_7 x y, measureIdentity_6 x y, ← integral_sub (integrableGtMeasure_2 x y) (integrableGt_2 x y)]
    refine integral_congr_ae ((nullIciLe h).mono fun p hp => ?_)
    simp only [abs_sub_comm p.1, abs_of_nonneg (sub_nonneg.2 hp)]
  exact e ▸ (distLeMeasure hx hy).1

theorem distBound_53 {x y : L2Filtration L} {R : ℝ≥0} (hy : LowStepFtopData y R) : dist x (x.truncate R) ≤ 2 * dist x y := by
  have h₁ := (lipschitzWithGtLam (L := L) R).dist_le_mul y x
  rw [hy.lamIdentity_2, NNReal.coe_one, one_mul, dist_comm y x] at h₁
  linarith [dist_triangle x y (x.truncate R)]

theorem distBound_80 (x : L2Filtration L) {A B : ℝ≥0} (h : A ≤ B) : dist x (x.truncate B) ≤ 2 * dist x (x.truncate A) :=
  distBound_53 ((lowIteEqLeft x A).mono h)

theorem constIff {x : L2Filtration L} {R : ℝ} : LowStepFtopData x R ↔
    (∀ a, (const (-R) : L2Filtration L).step a ≤ x.step a) ∧ ∀ a, x.step a ≤ (const R : L2Filtration L).step a := by
  constructor
  · refine fun h => ⟨fun a => ?_, fun a => ?_⟩ <;> rw [constEqBot] <;> split_ifs with ha
    exacts [(h.low a ha).ge, bot_le, le_top, (h.high a (not_le.1 ha)).le]
  · exact fun h => ⟨fun a ha => top_unique ((constEqTop_2 ha).ge.trans (h.1 a)),
      fun a ha => bot_unique ((h.2 a).trans (constEqBot_3 ha).le)⟩

theorem LowStepFtopData.mulBoundInProof_97 {x : L2Filtration L} {R : ℝ} (h : LowStepFtopData x R) (hR : 0 ≤ R) : radius x ≤ R * √(totalRank L) := by
  refine (pow_le_pow_iff_left₀ (valueNonneg x) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, Real.sq_sqrt CompleteRankLattice.ordNonneg]
  exact powBoundInProof_60 (h.low _ le_rfl) h.high

theorem matrixBound_80 {J : Type*} (s : Finset J) {V y : L2Filtration L} {z : J → L2Filtration L}
    (pos : ∀ a, ∑ j ∈ s, conePairing (ofLatticeElement (V.step a)) (z j) ≤ conePairing (ofLatticeElement (V.step a)) y) (hm : y.firstMoment = ∑ j ∈ s, (z j).firstMoment)
    (h : conePairing V y ≤ ∑ j ∈ s, conePairing V (z j)) (a : ℝ) : conePairing (ofLatticeElement (V.step a)) y ≤ ∑ j ∈ s, conePairing (ofLatticeElement (V.step a)) (z j) := by
  obtain ⟨matrixLst, complexInProof_14⟩ : ∃ matrixLst : L2Filtration L → ℝ → ℝ,
      ∀ w b, matrixLst w b = conePairing (ofLatticeElement (V.step b)) w - if b ≤ 0 then w.firstMoment else 0 := ⟨_, fun _ _ => rfl⟩
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ → ℝ, ∀ b, ε b = conePairing (ofLatticeElement (V.step b)) y - ∑ j ∈ s, conePairing (ofLatticeElement (V.step b)) (z j) :=
    ⟨_, fun _ => rfl⟩
  have int : ∀ w, Integrable (matrixLst w) := fun w => funext (complexInProof_14 w) ▸ integrableGtStep_2 V w
  have eq : ∀ w, ∫ b, matrixLst w b = conePairing V w := fun w => by simp only [complexInProof_14, ← integrableEqStep]
  have split : ε = fun b => matrixLst y b - ∑ j ∈ s, matrixLst (z j) b := funext fun b => by
    simp only [hε, complexInProof_14, hm, Finset.sum_sub_distrib]
    split_ifs <;> simp
  have revInProof : Integrable fun b => ∑ j ∈ s, matrixLst (z j) b := integrable_finsetSum s fun j _ => int _
  have hIntegrableEqInt : Integrable ε := split ▸ (int y).sub revInProof
  have nonneg : 0 ≤ ε := fun b => hε b ▸ sub_nonneg.2 (pos b)
  have zero : ∫ b, ε b = 0 := by
    refine le_antisymm ?_ (integral_nonneg nonneg)
    rw [split, integral_sub (int _) revInProof, integral_finsetSum s fun j _ => int _]
    simpa only [eq, sub_nonpos] using h
  have ae := (integral_eq_zero_iff_of_nonneg nonneg hIntegrableEqInt).1 zero
  have cont : ∀ w : L2Filtration L, Tendsto (fun b => conePairing (ofLatticeElement (V.step b)) w) (𝓝[<] a) (𝓝 (conePairing (ofLatticeElement (V.step a)) w)) :=
    fun w => ((continuousGtMatrix.comp (Continuous.prodMk_left w)).tendsto _).comp (tendstoGtStep_3 V a)
  have hTendstoEqBy_14 : Tendsto ε (𝓝[<] a) (𝓝 (ε a)) := by
    rw [funext hε]
    exact (cont y).sub (tendsto_finsetSum s fun j _ => cont _)
  have : ε a = 0 := by
    refine tendsto_nhds_unique_of_frequently_eq hTendstoEqBy_14 tendsto_const_nhds
      ((nhdsLT_basis a).frequently_iff.2 fun l hl => ?_)
    by_contra! hNeInProof
    have := measure_mono_null (s := Ioo l a) (fun b hb => hNeInProof b hb) ae
    simp [hl.not_ge] at this
  exact (sub_eq_zero.1 (hε a ▸ this)).le

end L2Filtration
end ArithmeticProofFramework
