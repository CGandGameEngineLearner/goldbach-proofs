module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.MetricUltralimits.UltraproductsAndIdempotents.FoundationsLemmas

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace ArithmeticProofFramework.Ultralimits

class MetricSpaceZeroMulActionCombClass (X : Type*) extends MetricSpace X, Zero X, MulAction ℝ≥0 X where
  box : X → X → X
  matrixInProof : X → X → ℝ
  matrixIdentity : ∀ x y, matrixInProof x y = matrixInProof y x
  distEqSubmodule : ∀ x y, dist x y ^ 2 = matrixInProof x x + matrixInProof y y - 2 * matrixInProof x y
  zero_smul' : ∀ x : X, (0 : ℝ≥0) • x = 0
  matrixIdentity_9 : ∀ (t : ℝ≥0) x y, matrixInProof (t • x) y = t * matrixInProof x y
  hMatrixBound_8 : ∀ z x y, matrixInProof z x + matrixInProof z y ≤ matrixInProof z (box x y)
  boxMidIdentityEq : ∀ x y, box x y = box y x
  boxEqTop : ∀ x, box x 0 = x
  boxIdentity : ∀ (t : ℝ≥0) x y, t • box x y = box (t • x) (t • y)
  addIdentityOneSmulGe : ∀ (s t : ℝ≥0) (x : X), box (s • x) (t • x) = (s + t) • x
  hMatrixIdentity : ∀ x y, matrixInProof (box x y) (box x y) = matrixInProof x x + matrixInProof y y + 2 * matrixInProof x y
  hDistBound_8 : ∀ x y y', dist (box x y) (box x y') ≤ dist y y'

export MetricSpaceZeroMulActionCombClass (matrixInProof)
infixl:65 " ⊞ " => MetricSpaceZeroMulActionCombClass.box

noncomputable abbrev idealEqLog {X : Type*} [MetricSpaceZeroMulActionCombClass X] (x : X) : ℝ := dist x 0

section PtsBijOnCondition
variable {Y : Type*} [MetricSpace Y] [RadialMetricAction Y] [IsCompleteCAT0 Y]
theorem matrixIdentity_484 (x y : Y) : RadialMetricAction.conePairing x y = RadialMetricAction.conePairing y x := RadialMetricAction.matrixIdentity x y
theorem distEqMatrix (x y : Y) : dist x y ^ 2 = RadialMetricAction.conePairing x x + RadialMetricAction.conePairing y y - 2 * RadialMetricAction.conePairing x y := by
  rw [RadialMetricAction.matrixEqPow, RadialMetricAction.matrixEqPow, RadialMetricAction.integrableOnEqIoi]
theorem matrixIdentity_543 (t : ℝ≥0) (x y : Y) : RadialMetricAction.conePairing (t • x) y = t * RadialMetricAction.conePairing x y := RadialMetricAction.matrixIdentity_4 t x y
theorem boxIdentity_11 (x y : Y) : RadialMetricAction.box x y = RadialMetricAction.box y x := RadialMetricAction.boxMidIdentityEq x y
theorem boxEqX (x : Y) : RadialMetricAction.box x 0 = x := RadialMetricAction.boxEqTop x
theorem boxIdentity_7 (t : ℝ≥0) (x y : Y) : t • RadialMetricAction.box x y = RadialMetricAction.box (t • x) (t • y) :=
  RadialMetricAction.boxIdentity t x y
theorem boxEqAdd (s t : ℝ≥0) (x : Y) : RadialMetricAction.box (s • x) (t • x) = (s + t) • x :=
  RadialMetricAction.addIdentity_5 s t x
theorem matrixIdentity_774 (x y : Y) : RadialMetricAction.conePairing (RadialMetricAction.box x y) (RadialMetricAction.box x y) =
    RadialMetricAction.conePairing x x + RadialMetricAction.conePairing y y + 2 * RadialMetricAction.conePairing x y := by
  rw [RadialMetricAction.matrixEqPow, RadialMetricAction.matrixEqPow, RadialMetricAction.matrixEqPow, RadialMetricAction.powEqMatrix]
theorem distBound_182 (x y y' : Y) : dist (RadialMetricAction.box x y) (RadialMetricAction.box x y') ≤ dist y y' := by
  simpa only [dist_self, zero_add] using RadialMetricAction.distBound x y x y'
end PtsBijOnCondition

@[reducible] noncomputable def MetricSpaceZeroMulActionCombClass.toMetricSpaceSubtype {Y : Type*} [MetricSpace Y] [RadialMetricAction Y] [IsCompleteCAT0 Y] (S : Set Y)
    (h0 : (0 : Y) ∈ S) (hs : ∀ (t : ℝ≥0), ∀ x ∈ S, t • x ∈ S) (hb : ∀ x ∈ S, ∀ y ∈ S, RadialMetricAction.box x y ∈ S) :
    MetricSpaceZeroMulActionCombClass S where
  toMetricSpace := Subtype.metricSpace
  zero := ⟨0, h0⟩
  smul t x := ⟨t • x.1, hs t x.1 x.2⟩
  one_smul x := Subtype.ext (one_smul ℝ≥0 x.1)
  mul_smul s t x := Subtype.ext (mul_smul s t x.1)
  box x y := ⟨RadialMetricAction.box x.1 y.1, hb _ x.2 _ y.2⟩
  matrixInProof x y := RadialMetricAction.conePairing x.1 y.1
  matrixIdentity x y := matrixIdentity_484 x.1 y.1
  distEqSubmodule x y := distEqMatrix x.1 y.1
  zero_smul' x := Subtype.ext (RadialMetricAction.zero_smul' x.1)
  matrixIdentity_9 t x y := matrixIdentity_543 t x.1 y.1
  hMatrixBound_8 z x y := RadialMetricAction.matrixBound z.1 x.1 y.1
  boxMidIdentityEq x y := Subtype.ext (boxIdentity_11 x.1 y.1)
  boxEqTop x := Subtype.ext (boxEqX x.1)
  boxIdentity t x y := Subtype.ext (boxIdentity_7 t x.1 y.1)
  addIdentityOneSmulGe s t x := Subtype.ext (boxEqAdd s t x.1)
  hMatrixIdentity x y := matrixIdentity_774 x.1 y.1
  hDistBound_8 x y y' := distBound_182 x.1 y.1 y'.1

namespace MetricSpaceZeroMulActionCombClass
variable {X : Type*} [MetricSpaceZeroMulActionCombClass X]
@[simp] theorem matrixEqZero_100 (x : X) : matrixInProof 0 x = 0 := by
  rw [← zero_smul' x, matrixIdentity_9, NNReal.coe_zero, zero_mul]
@[simp] theorem matrixEqZero_37 (x : X) : matrixInProof x 0 = 0 := by rw [matrixIdentity, matrixEqZero_100]
theorem powEqFinrank (x : X) : idealEqLog x ^ 2 = matrixInProof x x := by
  rw [distEqSubmodule, matrixEqZero_37, matrixEqZero_37, mul_zero, add_zero, sub_zero]
@[simp] theorem valueEqZero_655 (t : ℝ≥0) : t • (0 : X) = 0 := by
  rw [← zero_smul' (0 : X), ← mul_smul, mul_zero]
theorem matrixIdentity_90 (t : ℝ≥0) (x y : X) : matrixInProof x (t • y) = t * matrixInProof x y := by rw [matrixIdentity, matrixIdentity_9, matrixIdentity]
theorem lowIdentity (x y : X) : matrixInProof x y = (idealEqLog x ^ 2 + idealEqLog y ^ 2 - dist x y ^ 2) / 2 := by
  rw [powEqFinrank, powEqFinrank, distEqSubmodule]
  ring
theorem matrixLeMul (x y : X) : |matrixInProof x y| ≤ idealEqLog x * idealEqLog y := by
  have h₁ : dist x y ≤ idealEqLog x + idealEqLog y := dist_triangle_right x y 0
  have h₂ : |idealEqLog x - idealEqLog y| ≤ dist x y := abs_dist_sub_le x y 0
  have h₃ := pow_le_pow_left₀ dist_nonneg h₁ 2
  have h₄ := pow_le_pow_left₀ (abs_nonneg _) h₂ 2
  rw [sq_abs] at h₄
  rw [lowIdentity, abs_le]
  constructor <;> linarith
theorem distIdentity (t : ℝ≥0) (x y : X) : dist (t • x) (t • y) = t * dist x y := by
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), mul_pow, distEqSubmodule, distEqSubmodule]
  simp only [matrixIdentity_9, matrixIdentity_90]
  ring
theorem valuationIdentity_3 (t : ℝ≥0) (x : X) : idealEqLog (t • x) = t * idealEqLog x := by
  rw [idealEqLog, idealEqLog, ← distIdentity, valueEqZero_655]
theorem distIdentity_41 (s t : ℝ≥0) (x : X) : dist (s • x) (t • x) = |(s : ℝ) - t| * idealEqLog x := by
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), mul_pow, sq_abs, distEqSubmodule, powEqFinrank]
  simp only [matrixIdentity_9, matrixIdentity_90]
  ring
theorem matrixLeDist_5 (x y y' : X) : matrixInProof x y - matrixInProof x y' ≤ idealEqLog x * dist y y' := by
  have signIdentity : ∀ t : ℝ≥0, t * (2 * (matrixInProof x y - matrixInProof x y' - idealEqLog x * dist y y')) ≤
      matrixInProof y y + 2 * idealEqLog y * dist y y' + dist y y' ^ 2 := fun t => by
    have h₁ := pow_le_pow_left₀ dist_nonneg (dist_triangle (t • x) y y') 2
    have h₂ : dist (t • x) y ≤ t * idealEqLog x + idealEqLog y := valuationIdentity_3 t x ▸ dist_triangle_right (t • x) y 0
    have h₃ := mul_le_mul_of_nonneg_right h₂ (dist_nonneg (x := y) (y := y'))
    have h₄ : 0 ≤ matrixInProof y' y' := powEqFinrank y' ▸ sq_nonneg _
    rw [add_sq, distEqSubmodule (t • x) y, distEqSubmodule (t • x) y', matrixIdentity_9 t x y, matrixIdentity_9 t x y'] at h₁
    linarith
  by_contra h
  have hpos : 0 < 2 * (matrixInProof x y - matrixInProof x y' - idealEqLog x * dist y y') := by linarith
  obtain ⟨t, ht⟩ := exists_nat_gt
    ((matrixInProof y y + 2 * idealEqLog y * dist y y' + dist y y' ^ 2) / (2 * (matrixInProof x y - matrixInProof x y' - idealEqLog x * dist y y')))
  rw [div_lt_iff₀ hpos] at ht
  exact absurd (signIdentity t) (not_le.2 ht)
theorem distBound_201 (x x' y y' : X) : dist (x ⊞ y) (x' ⊞ y') ≤ dist x x' + dist y y' := by
  refine (dist_triangle _ (x' ⊞ y) _).trans (add_le_add ?_ (hDistBound_8 x' y y'))
  rw [boxMidIdentityEq x y, boxMidIdentityEq x' y]
  exact hDistBound_8 y x x'
theorem distBound_71 (x y : X) : dist x (x ⊞ y) ≤ idealEqLog y := by
  simpa only [boxEqTop, dist_comm (0 : X) y] using hDistBound_8 x 0 y
theorem distBound_5 (z x y : X) : dist z ((1 / 2 : ℝ≥0) • (x ⊞ y)) ^ 2 ≤
    (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4 := by
  have h := hMatrixBound_8 z x y
  simp only [distEqSubmodule, matrixIdentity_9, matrixIdentity_90, hMatrixIdentity]
  push_cast
  linarith
theorem continuousGtMatrix : Continuous fun p : X × X => matrixInProof p.1 p.2 := by
  simp only [lowIdentity]
  fun_prop
theorem continuousGt : Continuous fun p : X × X => p.1 ⊞ p.2 := by
  refine continuous_iff_continuousAt.2 fun p => tendsto_iff_dist_tendsto_zero.2 ?_
  refine squeeze_zero (fun _ => dist_nonneg) (fun q => distBound_201 q.1 p.1 q.2 p.2) ?_
  exact (by fun_prop : Continuous fun q : X × X => dist q.1 p.1 + dist q.2 p.2).tendsto' p 0 (by simp)
theorem continuousGe_3 : Continuous fun p : ℝ≥0 × X => p.1 • p.2 := by
  refine continuous_iff_continuousAt.2 fun p => tendsto_iff_dist_tendsto_zero.2 ?_
  refine squeeze_zero (fun _ => dist_nonneg) (fun q => dist_triangle _ (q.1 • p.2) _) ?_
  simp only [distIdentity, distIdentity_41]
  exact (by fun_prop : Continuous fun q : ℝ≥0 × X =>
    q.1 * dist q.2 p.2 + |(q.1 : ℝ) - p.1| * idealEqLog p.2).tendsto' p 0 (by simp)
end MetricSpaceZeroMulActionCombClass

structure CombAddIdentityMatrixCombData (X : Type*) [MetricSpaceZeroMulActionCombClass X] (ι : Type*) [Fintype ι] (Γ : ι → ι → ℝ) where
  comb : (ι → ℝ≥0) → X
  addIdentity_7 : ∀ a b, comb (a + b) = comb a ⊞ comb b
  spanIdentityEq : ∀ (t : ℝ≥0) a, comb (t • a) = t • comb a
  matrixIdentity_95 : ∀ a b, matrixInProof (comb a) (comb b) = ∑ i, ∑ j, (a i : ℝ) * Γ i j * b j

namespace CombAddIdentityMatrixCombData
variable {X : Type*} [MetricSpaceZeroMulActionCombClass X] {ι : Type*} [Fintype ι] {Γ : ι → ι → ℝ} (c : CombAddIdentityMatrixCombData X ι Γ)
theorem combEqZero : c.comb 0 = 0 := by
  rw [← MetricSpaceZeroMulActionCombClass.zero_smul' (c.comb 0), ← c.spanIdentityEq, smul_zero]
theorem distEqSum (a b : ι → ℝ≥0) :
    dist (c.comb a) (c.comb b) ^ 2 = ∑ i, ∑ j, ((a i : ℝ) - b i) * Γ i j * (a j - b j) := by
  rw [MetricSpaceZeroMulActionCombClass.distEqSubmodule, two_mul]
  nth_rw 2 [MetricSpaceZeroMulActionCombClass.matrixIdentity (c.comb a) (c.comb b)]
  simp only [c.matrixIdentity_95, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
theorem continuousComb : Continuous c.comb := by
  refine continuous_iff_continuousAt.2 fun b => tendsto_iff_dist_tendsto_zero.2 ?_
  have h : (fun a => dist (c.comb a) (c.comb b)) =
      fun a => √(∑ i, ∑ j, ((a i : ℝ) - b i) * Γ i j * (a j - b j)) := by
    funext a
    rw [← c.distEqSum, Real.sqrt_sq dist_nonneg]
  rw [h]
  exact (by fun_prop : Continuous fun a : ι → ℝ≥0 =>
    √(∑ i, ∑ j, ((a i : ℝ) - b i) * Γ i j * (a j - b j))).tendsto' b 0 (by simp)
theorem matrixIdentity_293 {κ : Type*} [Fintype κ] (b : κ → ℝ≥0) (e : κ → ι → ℝ≥0) (a : ι → ℝ≥0) :
    matrixInProof (c.comb (∑ k, b k • e k)) (c.comb a) = ∑ k, b k * matrixInProof (c.comb (e k)) (c.comb a) := by
  simp only [c.matrixIdentity_95, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, NNReal.coe_sum, NNReal.coe_mul,
    Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans Finset.sum_comm
theorem combIdentity {κ : Type*} [Fintype κ] [DecidableEq κ] (e : κ → ι → ℝ≥0) :
    ∃ c' : CombAddIdentityMatrixCombData X κ fun k l => matrixInProof (c.comb (e k)) (c.comb (e l)),
      (∀ b, c'.comb b = c.comb (∑ k, b k • e k)) ∧ ∀ k, c'.comb (Pi.single k 1) = c.comb (e k) := by
  refine ⟨⟨fun b => c.comb (∑ k, b k • e k), fun a b => ?_, fun t a => ?_, fun a b => ?_⟩, fun _ => rfl, fun k => ?_⟩
  · simp only [← c.addIdentity_7, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  · simp only [← c.spanIdentityEq, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]
  · rw [c.matrixIdentity_293]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [MetricSpaceZeroMulActionCombClass.matrixIdentity, c.matrixIdentity_293, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [MetricSpaceZeroMulActionCombClass.matrixIdentity]
    ring
  · simp [Pi.single_apply]
end CombAddIdentityMatrixCombData

end ArithmeticProofFramework.Ultralimits
