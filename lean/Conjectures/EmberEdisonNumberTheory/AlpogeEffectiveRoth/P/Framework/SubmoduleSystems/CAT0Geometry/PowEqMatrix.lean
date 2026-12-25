module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.CAT0Geometry.RadialMetricAction
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.CAT0Geometry.PriorityNormedAddCommGroup

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace ArithmeticProofFramework.RadialMetricAction.ZeroSmulMetricSpaceTheory
open IsCompleteCAT0

section Metric
variable {X : Type*} [MetricSpace X] [RadialMetricAction X]

theorem valueEqZero_10 (a : ℝ≥0) : a • (0 : X) = 0 := by
  rw [← zero_smul' (0 : X), ← mul_smul, mul_zero]

theorem valueNonneg (x : X) : 0 ≤ radius x := dist_nonneg

theorem valueEqZero_8 : radius (0 : X) = 0 := dist_self _

theorem valuationIdentity_3 (a : ℝ≥0) (x : X) : radius (a • x) = a * radius x := by
  rw [radius, radius, ← dist_smul_eq_mul, valueEqZero_10]

theorem matrixIdentity (x y : X) : conePairing x y = conePairing y x := by rw [conePairing, conePairing, dist_comm, add_comm]

theorem matrixEqPow (x : X) : conePairing x x = radius x ^ 2 := by simp [conePairing]

theorem matrixEqZero (x : X) : conePairing x 0 = 0 := by simp [conePairing, radius]

theorem matrixEqZero_2 (x : X) : conePairing 0 x = 0 := by rw [matrixIdentity, matrixEqZero]

theorem integrableOnEqIoi (x y : X) : dist x y ^ 2 = radius x ^ 2 + radius y ^ 2 - 2 * conePairing x y := by rw [conePairing]; ring

theorem xEqY {x y : X} (h : radius x ^ 2 + radius y ^ 2 ≤ 2 * conePairing x y) : x = y := by
  have h₁ : dist x y ^ 2 ≤ 0 := by rw [integrableOnEqIoi]; linarith
  exact eq_of_dist_eq_zero (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h₁ (sq_nonneg _)))

theorem continuousGe : Continuous fun p : ℝ≥0 × X => p.1 • p.2 := by
  refine continuous_iff_continuousAt.2 fun p => tendsto_iff_dist_tendsto_zero.2 ?_
  have hle : ∀ q : ℝ≥0 × X, dist (q.1 • q.2) (p.1 • p.2) ≤ q.1 * dist q.2 p.2 + |(q.1 : ℝ) - p.1| * dist p.2 0 :=
    fun q => by
      rw [← dist_smul_eq_mul, ← dist_smul_smul_eq_abs_sub]
      exact dist_triangle _ _ _
  refine squeeze_zero (fun _ => dist_nonneg) hle ?_
  have hc : Continuous fun q : ℝ≥0 × X => q.1 * dist q.2 p.2 + |(q.1 : ℝ) - p.1| * dist p.2 0 := by fun_prop
  simpa using hc.tendsto p

theorem matrixIdentity_758 (a : ℝ≥0) (x y : X) : conePairing (a • x) (a • y) = a ^ 2 * conePairing x y := by
  rw [conePairing, conePairing, valuationIdentity_3, valuationIdentity_3, dist_smul_eq_mul]; ring

end Metric

variable {X : Type*} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X]

theorem isometrySmulClosureEq (a : ℝ≥0) (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    a • geodesicPoint x y t = geodesicPoint (a • x) (a • y) t := by
  refine pIdentity ht (le_of_eq ?_) (le_of_eq ?_)
  · rw [dist_smul_eq_mul, dist_smul_eq_mul, distIdentity_13 x y ht]; ring
  · rw [dist_smul_eq_mul, dist_smul_eq_mul, distIdentity_16 x y ht]; ring

theorem pIdentityLeOfEqEq (x : X) {a b c : ℝ≥0} {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (hc : (c : ℝ) = (1 - t) * a + t * b) :
    geodesicPoint (a • x) (b • x) t = c • x := by
  refine (pIdentity ht (le_of_eq ?_) (le_of_eq ?_)).symm
  · have : (a : ℝ) - c = t * (a - b) := by rw [hc]; ring
    rw [dist_smul_smul_eq_abs_sub, dist_smul_smul_eq_abs_sub, this, abs_mul, abs_of_nonneg ht.1, mul_assoc]
  · have : (c : ℝ) - b = (1 - t) * (a - b) := by rw [hc]; ring
    rw [dist_smul_smul_eq_abs_sub, dist_smul_smul_eq_abs_sub, this, abs_mul, abs_of_nonneg (sub_nonneg.2 ht.2), mul_assoc]

theorem zeroSmulOneSmulEq (x : X) {t : ℝ≥0} (ht : t ≤ 1) : geodesicPoint 0 x t = t • x := by
  have := pIdentityLeOfEqEq x (a := 0) (b := 1) (c := t) (t := t) ⟨t.2, ht⟩ (by simp)
  rwa [zero_smul', one_smul] at this

theorem matrixBound_219 {a : ℝ≥0} (ha : a ≤ 1) (x y : X) : a * conePairing x y ≤ conePairing (a • x) y := by
  have h := dist_sq_geodesicPoint_le 0 x y (t := a) ⟨a.2, ha⟩
  rw [zeroSmulOneSmulEq x ha, dist_comm 0 x, dist_comm y, dist_comm y x] at h
  rw [conePairing, conePairing, valuationIdentity_3]
  simp only [radius]
  linarith

theorem matrixIdentity_784 {a : ℝ≥0} (ha : a ≤ 1) (x y : X) : conePairing (a • x) y = a * conePairing x y := by
  rcases eq_or_lt_of_le (zero_le (a := a)) with rfl | h0
  · simp [zero_smul', matrixEqZero_2]
  refine le_antisymm (le_of_mul_le_mul_left ?_ (NNReal.coe_pos.2 h0)) (matrixBound_219 ha x y)
  have h := matrixBound_219 ha y (a • x)
  rw [matrixIdentity_758, matrixIdentity y, matrixIdentity y] at h
  linarith

theorem matrixIdentity_4 (a : ℝ≥0) (x y : X) : conePairing (a • x) y = a * conePairing x y := by
  rcases le_total a 1 with ha | ha
  · exact matrixIdentity_784 ha x y
  have h0 : a ≠ 0 := (one_pos.trans_le ha).ne'
  have h := matrixIdentity_784 (inv_le_one_of_one_le₀ ha) (a • x) y
  rw [← mul_smul, inv_mul_cancel₀ h0, one_smul] at h
  rw [h, NNReal.coe_inv, mul_inv_cancel_left₀ (NNReal.coe_ne_zero.2 h0)]

theorem matrixIdentity_2 (a : ℝ≥0) (x y : X) : conePairing x (a • y) = a * conePairing x y := by
  rw [matrixIdentity, matrixIdentity_4, matrixIdentity]

theorem matrixIdentity_9 (a b : ℝ≥0) (x y : X) : conePairing (a • x) (b • y) = a * b * conePairing x y := by
  rw [matrixIdentity_4, matrixIdentity_2, mul_assoc]

theorem aNonpos_2 {d C : ℝ} (h : ∀ T : ℝ≥0, T * d ≤ C) : d ≤ 0 := by
  by_contra hd
  have hd : 0 < d := not_le.1 hd
  have h0 : 0 ≤ C := by simpa using h 0
  have h₁ : (C + 1) / d * d ≤ C := h ⟨(C + 1) / d, by positivity⟩
  rw [div_mul_cancel₀ _ hd.ne'] at h₁
  linarith

theorem matrixInProof_147 (z : X) : IsGeodesicallyConcave (conePairing z) := fun x y t ht => by
  refine sub_nonpos.1 (aNonpos_2 (C := ((1 - t) * radius x ^ 2 + t * radius y ^ 2 - t * (1 - t) * dist x y ^ 2
    - radius (geodesicPoint x y t) ^ 2) / 2) fun T => ?_)
  have h := dist_sq_geodesicPoint_le x y (T • z) ht
  simp only [integrableOnEqIoi (T • z), matrixIdentity_4] at h
  linarith

theorem powEqMatrix_5 (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    radius (geodesicPoint x y t) ^ 2 = (1 - t) ^ 2 * radius x ^ 2 + t ^ 2 * radius y ^ 2 + 2 * t * (1 - t) * conePairing x y := by
  have hxy := integrableOnEqIoi x y
  apply le_antisymm
  · have h := dist_sq_geodesicPoint_le x y 0 ht
    rw [dist_comm 0, dist_comm 0, dist_comm 0, hxy] at h
    simp only [radius] at h ⊢
    linarith
  · have h₁ := matrixInProof_147 x x y t ht
    have h₂ := integrableOnEqIoi x (geodesicPoint x y t)
    rw [distIdentity_13 x y ht, mul_pow, hxy] at h₂
    rw [matrixEqPow] at h₁
    linarith

end ArithmeticProofFramework.RadialMetricAction.ZeroSmulMetricSpaceTheory
