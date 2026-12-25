module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.GoodRuleTower
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.PrimeIcoLinearIndependentIndicator

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.PrimeCharPCondition_3
open RadialMetricAction IsCompleteCAT0
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {j : ℕ} {D : PrimeDigitModel W} {η l : ℝ} {G : PrimePowerFiltrationRule W j} [W.IsDense]

private theorem mulIdentity_298 (μ : ℝ) : (windowIndicator η l μ * windowIndicator η l μ : ℝ) = windowIndicator η l μ := by
  by_cases hμ : μ ∈ window η l <;> simp [windowIndicator, hμ]
private theorem measureLePow_2 (D : PrimeDigitModel W) (h : IsAdmissibleWindow p η l) :
    ∫ μ, (windowTent η l μ * windowTent η l μ : ℝ) ∂logMeasure p ≤ (η * l / 2) ^ 2 * windowMass η := by
  have m := D.isFiniteMeasureEqReal
  rw [D.measureIdentity_2 (by have := h.seven_le; omega)] at m
  have := m.1
  rw [← h.indicatorBaseIdentity.1, ← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun μ => by positivity)
    (((indicatorBase_2 η l).integrableInProof m.2.1).const_mul _) (.of_forall fun μ => ?_)
  obtain ⟨le, supp⟩ := h.memLowLe μ
  by_cases hμ : μ ∈ window η l
  · simpa [windowIndicator, hμ, sq] using mul_self_le_mul_self (windowTent η l μ).2 le
  · simp [windowIndicator, hμ, nonpos_iff_eq_zero.1 (not_lt.1 (mt supp.1 hμ))]

variable {O : LiftingModel D η l G} (h : IsAdmissibleWindow p η l) (hG : IsGoodRule D η l j G) {G' q x : PrimePowerFiltrationRule W (j + 1)}
include h hG
theorem liftGtAdd_2 (hG' : O.Lift 1 (windowIndicator η l) G') {α : ℝ≥0} (hα : α ≤ 1) :
    O.Lift 1 (α • windowIndicator η l) fun E => (1 - α) • G.up (j + 1) E ⊞₂ α • G' E := by
  simpa [tsub_add_cancel_of_le hα] using (O.liftGtAdd h hG (1 - α)).box h hG (hG'.smul h hG α)
theorem matrixEqAdd (hG' : O.Lift 1 (windowIndicator η l) G') {α α' : ℝ≥0} (hα : α ≤ 1) (hα' : α' ≤ 1) {E} (hE : IsUniformLocal E) :
    conePairing ((1 - α) • G.up (j + 1) E ⊞₂ α • G' E) ((1 - α') • G.up (j + 1) E ⊞₂ α' • G' E) = (j + α * α') * windowMass η := by
  have prod : ∀ μ, ((α • windowIndicator η l) μ * (α' • windowIndicator η l) μ : ℝ) = α * α' * windowIndicator η l μ := fun μ => by
    rw [← mulIdentity_298 μ]
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
    ring
  rw [(liftGtAdd_2 h hG hG' hα).lowIdentity h hG (liftGtAdd_2 h hG hG' hα') hE]
  simp only [prod]
  rw [integral_const_mul, h.indicatorBaseIdentity.1]
  push_cast
  ring
theorem lamBound_20 (hq : O.Lift (hiEndNNReal η l) (windowTent η l) q) {n : ℕ} (hn : j ≤ n) {E} (hE : IsUniformLocal E) :
    radius (q E) ≤ 2 * l * √(n + 1) := by
  have hl : 0 < l := by linarith [h.two_le_l]
  have hn' : (j : ℝ) ≤ n := Nat.cast_le.2 hn
  have w₀ : 0 ≤ windowMass η := by linarith [h.expBound_2.1, h.eta_pos]
  have w₁ : windowMass η ≤ 1 := by linarith [h.expBound_2.2.1, h.eta_lt]
  have R : (hiEndNNReal η l * hiEndNNReal η l : ℝ) ≤ (2 * l) ^ 2 := by
    rw [sq]
    exact mul_self_le_mul_self (hiEndNNReal η l).2 (by rw [LevelLift.addIdentity_86 h]; nlinarith [h.eta_lt])
  have ψ : (η * l / 2) ^ 2 ≤ (2 * l) ^ 2 :=
    pow_le_pow_left₀ (by have := h.eta_pos; positivity) (by nlinarith [h.eta_lt]) 2
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [← matrixEqPow, hq.lowIdentity h hG hq hE, mul_pow, Real.sq_sqrt (by positivity), mul_add, mul_one]
  refine add_le_add (mul_le_mul R ((mul_le_of_le_one_right j.cast_nonneg w₁).trans hn') (by positivity)
    (sq_nonneg _)) ((measureLePow_2 D h).trans ((mul_le_of_le_one_right (sq_nonneg _) w₁).trans ψ))
theorem measurableSetGtToNNReal (hG' : O.Lift 1 (windowIndicator η l) G') (hx : x = lowDigitExtension G ∨ x = G') : ∃ S, MeasurableSet S ∧ window η l ⊆ S ∧
    O.Lift l.toNNReal (S.indicator fun _ => l.toNNReal) fun E => l.toNNReal • x E := by
  obtain rfl | rfl := hx
  · refine ⟨Set.univ, .univ, Set.subset_univ _, ?_⟩
    convert (O.liftInProof_5 h hG).smul h hG l.toNNReal using 1
    · simp
    · funext μ; simp
  · refine ⟨window η l, measurableSet_Ioo, subset_rfl, ?_⟩
    convert hG'.smul h hG l.toNNReal using 1
    · simp
    · funext μ
      by_cases hμ : μ ∈ window η l <;> simp [windowIndicator, hμ]
theorem matrixConditionEqLab (hq : O.Lift (hiEndNNReal η l) (windowTent η l) q) {S : Set ℝ} (hS : MeasurableSet S) (hA : window η l ⊆ S)
    (hx : O.Lift l.toNNReal (S.indicator fun _ => l.toNNReal) x) {E₁ E₂} (hE : IsUniformLocal (pairVariables E₁ E₂)) :
    IsPolarToInvariants (fibZMod p (onePointZMod_5 p) (lab x (fun E => l.toNNReal • G.up (j + 1) E) E₁ E₂) (6 : ZMod p)) ∧
    aevalEqRange W (aevalIdentity_4 η l) (fibZMod p (onePointZMod_5 p) (lab x (fun E => l.toNNReal • G.up (j + 1) E) E₁ E₂) (6 : ZMod p)) =
      lab q (fun E => hiEndNNReal η l • G.up (j + 1) E) E₁ E₂ (6 : ZMod p) := by
  obtain ⟨q', hq', e⟩ := O.liftEqLab h hG hS hA hx
  refine ⟨by simpa using (hx.spanUnivGeMatrixCondition h hG hE _ (LevelLift.cardIdentity_4 h).ge (LevelLift.zModNotMem h)).2 0, (e E₁ E₂ hE).trans ?_⟩
  rw [lab, lab, hq'.isomorphicImpl h hG hq .rfl (zModInfty hE _).1.computableGt]

end ArithmeticProofFramework.ResidueGeometry.PrimeCharPCondition_3
