module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.CAT0Geometry.RadialMetricAction
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.CAT0Geometry.DistLePow
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace RadialMetricAction
variable {X : Type*} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X]
section Metric
omit [IsCompleteCAT0 X]
theorem distIdentity (a : ℝ≥0) (x y : X) : dist (a • x) (a • y) = a * dist x y := dist_smul_eq_mul a x y
@[simp] theorem valueEqZero_3 (x : X) : (0 : ℝ≥0) • x = 0 := zero_smul' x
@[simp] theorem valueEqZero_10 (a : ℝ≥0) : a • (0 : X) = 0 := by
  rw [← valueEqZero_3 (0 : X), ← mul_smul, mul_zero]
theorem valueNonneg (x : X) : 0 ≤ radius x := dist_nonneg
@[simp] theorem valueEqZero_8 : radius (0 : X) = 0 := dist_self _
theorem iffDistEqZeroDistIdentity {x : X} : radius x = 0 ↔ x = 0 := dist_eq_zero
theorem valuationIdentity_3 (a : ℝ≥0) (x : X) : radius (a • x) = a * radius x := by
  rw [radius, radius, ← distIdentity, valueEqZero_10]
theorem matrixIdentity (x y : X) : conePairing x y = conePairing y x := by rw [conePairing, conePairing, dist_comm, add_comm]
theorem matrixEqPow (x : X) : conePairing x x = radius x ^ 2 := by simp [conePairing]
@[simp] theorem matrixEqZero (x : X) : conePairing x 0 = 0 := by simp [conePairing, radius]
@[simp] theorem matrixEqZero_2 (x : X) : conePairing 0 x = 0 := by rw [matrixIdentity, matrixEqZero]
theorem integrableOnEqIoi (x y : X) : dist x y ^ 2 = radius x ^ 2 + radius y ^ 2 - 2 * conePairing x y := by rw [conePairing]; ring
theorem matrixLeMul (x y : X) : |conePairing x y| ≤ radius x * radius y := by
  have h₁ : dist x y ≤ radius x + radius y := dist_triangle_right x y 0
  have h₂ : |radius x - radius y| ≤ dist x y := abs_dist_sub_le x y 0
  have h₃ := sq_le_sq' (by linarith [dist_nonneg (x := x) (y := y), valueNonneg x, valueNonneg y]) h₁
  have h₄ := sq_le_sq' (by linarith [dist_nonneg (x := x) (y := y), abs_nonneg (radius x - radius y)]) h₂
  rw [sq_abs] at h₄
  rw [conePairing, abs_le]
  constructor <;> nlinarith
theorem continuousGtMatrix : Continuous fun p : X × X => conePairing p.1 p.2 := by unfold conePairing radius; fun_prop
theorem continuousGe : Continuous fun p : ℝ≥0 × X => p.1 • p.2 := ZeroSmulMetricSpaceTheory.continuousGe
theorem matrixIdentity_120 {Y : Type*} [MetricSpace Y] [RadialMetricAction Y] {f : X → Y} (hf : Isometry f) (h0 : f 0 = 0) (x y : X) :
    conePairing (f x) (f y) = conePairing x y := by simp only [conePairing, radius, ← h0, hf.dist_eq]
end Metric
theorem matrixIdentity_9 (a b : ℝ≥0) (x y : X) : conePairing (a • x) (b • y) = a * b * conePairing x y := ZeroSmulMetricSpaceTheory.matrixIdentity_9 a b x y
theorem matrixBound (z x y : X) : conePairing z x + conePairing z y ≤ conePairing z (x ⊞₂ y) := ZeroSmulMetricSpaceTheory.matrixBound z x y
theorem powEqMatrix (x y : X) : radius (x ⊞₂ y) ^ 2 = radius x ^ 2 + radius y ^ 2 + 2 * conePairing x y := ZeroSmulMetricSpaceTheory.powEqMatrix x y
theorem distBound (x y x' y' : X) : dist (x ⊞₂ y) (x' ⊞₂ y') ≤ dist x x' + dist y y' := ZeroSmulMetricSpaceTheory.distBound x y x' y'
theorem distIdentity_4 (x y : X) : dist x (x ⊞₂ y) = radius y := ZeroSmulMetricSpaceTheory.distIdentity_4 x y
theorem matrixLeDist_3 (x x' y y' : X) : conePairing x y - conePairing x' y - conePairing x y' + conePairing x' y' ≤ dist x x' * dist y y' := ZeroSmulMetricSpaceTheory.matrixLeDist_3 x x' y y'
theorem SmulBoxMatrixInfixlData.elimInProof {K : Set X} (h : SmulBoxMatrixInfixlData K) {x y z : X} (hx : x ∈ K) (hy : y ∈ K) (hz : z ∈ K) :
    x ⊞₂ y ⊞₂ z = x ⊞₂ (y ⊞₂ z) := ZeroSmulMetricSpaceTheory.boxMatrixIdentityEq h hx hy hz
theorem boxMidIdentityEq (x y : X) : x ⊞₂ y = y ⊞₂ x := by rw [box, box, IsCompleteCAT0.midIdentity_2]
@[simp] theorem boxEqTop (x : X) : x ⊞₂ 0 = x := ZeroSmulMetricSpaceTheory.boxEqTop x
@[simp] theorem xIdentity (x : X) : 0 ⊞₂ x = x := by rw [boxMidIdentityEq, boxEqTop]
theorem boxIdentity (a : ℝ≥0) (x y : X) : a • (x ⊞₂ y) = a • x ⊞₂ a • y := ZeroSmulMetricSpaceTheory.boxIdentity a x y
theorem addIdentity_5 (a b : ℝ≥0) (x : X) : a • x ⊞₂ b • x = (a + b) • x := ZeroSmulMetricSpaceTheory.addIdentity_5 a b x
theorem isometrySmulClosureEq (a : ℝ≥0) (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    a • IsCompleteCAT0.geodesicPoint x y t = IsCompleteCAT0.geodesicPoint (a • x) (a • y) t := ZeroSmulMetricSpaceTheory.isometrySmulClosureEq a x y ht
theorem toNNRealIdentity_2 (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    IsCompleteCAT0.geodesicPoint x y t = (1 - t).toNNReal • x ⊞₂ t.toNNReal • y := ZeroSmulMetricSpaceTheory.toNNRealIdentity_2 x y ht
theorem midIdentity (x y : X) : IsCompleteCAT0.mid x y = (1 / 2 : ℝ≥0) • (x ⊞₂ y) := by
  rw [box, ← mul_smul]; norm_num
theorem matrixLeDist (x y y' : X) : conePairing x y - conePairing x y' ≤ radius x * dist y y' := by
  have := matrixLeDist_3 x 0 y y'
  rwa [matrixEqZero_2, matrixEqZero_2, sub_zero, add_zero] at this
theorem matrixLeDist_2 (x y y' : X) : |conePairing x y - conePairing x y'| ≤ radius x * dist y y' :=
  abs_sub_le_iff.2 ⟨matrixLeDist x y y', dist_comm y y' ▸ matrixLeDist x y' y⟩
theorem matrixIdentity_4 (a : ℝ≥0) (x y : X) : conePairing (a • x) y = a * conePairing x y := by
  simpa using matrixIdentity_9 a 1 x y
theorem matrixIdentity_2 (a : ℝ≥0) (x y : X) : conePairing x (a • y) = a * conePairing x y := by
  simpa using matrixIdentity_9 1 a x y
theorem matrixInProof_147 (z : X) : IsCompleteCAT0.IsGeodesicallyConcave (conePairing z) := ZeroSmulMetricSpaceTheory.matrixInProof_147 z
theorem continuousGt : Continuous fun p : X × X => p.1 ⊞₂ p.2 := ZeroSmulMetricSpaceTheory.continuousGt
theorem wIdentity {w x y : X} (h : radius w ≤ radius (x ⊞₂ y)) (h' : radius (x ⊞₂ y) ^ 2 ≤ conePairing w x + conePairing w y) :
    w = x ⊞₂ y := ZeroSmulMetricSpaceTheory.wIdentity h h'
theorem boxMidEq {Y : Type*} [MetricSpace Y] [RadialMetricAction Y] [IsCompleteCAT0 Y] {f : X → Y} (hf : LipschitzWith 1 f)
    (hs : ∀ (a : ℝ≥0) x, f (a • x) = a • f x) {x y : X} (h : dist (f x) (f y) = dist x y) :
    f (x ⊞₂ y) = f x ⊞₂ f y := by
  rw [box, hs, IsCompleteCAT0.mid, IsCompleteCAT0.iccDistEq hf h (by norm_num)]; rfl
theorem projIdentity_7 {K : Set X} (hs : ∀ (a : ℝ≥0), ∀ x ∈ K, a • x ∈ K) (hb : ∀ x ∈ K, ∀ y ∈ K, x ⊞₂ y ∈ K) :
    IsCompleteCAT0.IsGeodesicallyConvex K := fun x hx y hy t ht => by
  rw [toNNRealIdentity_2 x y ht]; exact hb _ (hs _ _ hx) _ (hs _ _ hy)
theorem kMembership_10 {K : Set X} (h : IsCompleteCAT0.IsGeodesicallyConvex K) (hs : ∀ (a : ℝ≥0), ∀ x ∈ K, a • x ∈ K) {x y : X}
    (hx : x ∈ K) (hy : y ∈ K) : x ⊞₂ y ∈ K := hs _ _ (h x hx y hy _ (by norm_num))
theorem projIdentity_6 {K : Set X} (h : IsCompleteCAT0.IsClosedConvexNonempty K) (hs : ∀ (a : ℝ≥0), ∀ x ∈ K, a • x ∈ K) (z : X) :
    conePairing z (IsCompleteCAT0.proj K z) = radius (IsCompleteCAT0.proj K z) ^ 2 ∧ ∀ u ∈ K, conePairing z u ≤ conePairing (IsCompleteCAT0.proj K z) u :=
  ZeroSmulMetricSpaceTheory.projIdentity_6 h hs z
theorem sumEqPow [Nonempty X] {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X) (h0 : ∀ i ∈ s, 0 ≤ w i)
    (h1 : ∑ i ∈ s, w i = 1) : (∀ u, ∑ i ∈ s, w i * conePairing (x i) u ≤ conePairing (IsCompleteCAT0.distBoundInter s w x) u) ∧
      ∑ i ∈ s, w i * conePairing (x i) (IsCompleteCAT0.distBoundInter s w x) = radius (IsCompleteCAT0.distBoundInter s w x) ^ 2 := ZeroSmulMetricSpaceTheory.sumEqPow s w x h0 h1
theorem addIdentity_52 (x : ℕ → X) (n : ℕ) : IsCompleteCAT0.distLimUnder x n = ((n : ℝ≥0) + 1)⁻¹ • succBoxMem x (n + 1) :=
  ZeroSmulMetricSpaceTheory.addIdentity_52 x n
theorem rangeLeMatrix (z : X) (x : ℕ → X) (n : ℕ) : ∑ i ∈ Finset.range n, conePairing z (x i) ≤ conePairing z (succBoxMem x n) :=
  ZeroSmulMetricSpaceTheory.rangeLeMatrix z x n
theorem antitoneGeDist (V x y : X) : Antitone fun t : ℝ≥0 => dist (x ⊞₂ t • V) (y ⊞₂ t • V) :=
  ZeroSmulMetricSpaceTheory.antitoneGeDist V x y
theorem mulCommMatrixGe (x : X) : IsCompleteCAT0.DistLimUnderCondition (fun t : ℝ≥0 => t • x) (radius x) := fun s t => by
  rw [dist_smul_smul_eq_abs_sub, mul_comm]; rfl
theorem tendstoLimUnderEqGe (x n : X) : IsCompleteCAT0.limUnderAtTop (fun t : ℝ≥0 => t • x) n = conePairing x n := ZeroSmulMetricSpaceTheory.tendstoLimUnderEqGe x n
end RadialMetricAction

end ArithmeticProofFramework
