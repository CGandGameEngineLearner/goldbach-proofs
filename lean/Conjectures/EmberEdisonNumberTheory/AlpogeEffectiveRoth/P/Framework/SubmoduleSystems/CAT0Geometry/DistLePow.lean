module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.CAT0Geometry.UnivEqProj
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.CAT0Geometry.NotFalseNotTrue
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.CAT0Geometry.FixedPoints
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.CAT0Geometry.LeOfTendstoOfTendstoConstMul

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace IsCompleteCAT0
variable {X : Type*} [MetricSpace X] [IsCompleteCAT0 X]

private theorem distBound_287 {K : Set X} (h : IsClosedConvexNonempty K) (u y : X) :
    dist u (proj K y) ^ 2 ≤ dist u (proj K u) ^ 2 + dist u y ^ 2 := by
  have four := distBound_43 u (proj K u) (proj K y) y
  have angle := (projLeDist h y).2 _ (projMembership h u)
  rw [dist_comm (proj K u) y, dist_comm (proj K u) (proj K y), dist_comm (proj K y) y, dist_comm y u] at four
  linarith

theorem distBound_119 (q : ℕ) (x : (Fin q → Bool) → X) :
    ∑ s, dist (x s) (x fun i => !s i) ^ 2 ≤
      ∑ s, ∑ i, dist (x s) (x (Function.update s i (!s i))) ^ 2 := distLeDistUpdate x
theorem distBound_76 {G : Type} [Group G] [Fintype G] [MulAction G X] [IsIsometricSMul G X] (y : X) (n : ℕ) :
    (∑ g : Fin (n + 1) → G, dist (distLimUnder (fun k => if h : k < n + 1 then g ⟨k, h⟩ • y else y) n)
      (proj (MulAction.fixedPoints G X) y) ^ 2) / (Fintype.card G : ℝ) ^ (n + 1)
      ≤ dist y (proj (MulAction.fixedPoints G X) y) ^ 2 / (n + 1) := distBound_154 y n
theorem distBound_178 {r : Type} [DecidableEq r] {K : Finset r → Set X} (h : CommuteMvPolynomialCondition K) (y : X) (S T : Finset r) :
    dist y (proj (K (S ∩ T)) y) ^ 2 ≤ dist y (proj (K S) y) ^ 2 + dist y (proj (K T) y) ^ 2 := by
  have mem := h.projMembership S T _ (projMembership (h.cc T) y)
  exact (pow_le_pow_left₀ dist_nonneg (distBound_14 (h.cc _) y mem) 2).trans (distBound_287 (h.cc S) y _)
theorem distProj {γ : ℝ≥0 → X} {c : ℝ} (h : DistLimUnderCondition γ c) : IsGeodesicallyConcave (limUnderAtTop γ) := h.leOfTendstoOfTendstoConstMul_2
theorem distBound_101 {K : Set X} (h : IsClosedConvexNonempty K) (u y : X) :
    dist u (proj K y) ^ 2 ≤ dist u (proj K u) ^ 2 + dist u y ^ 2 := distBound_287 h u y
theorem distLeR_3 {x y : ℕ → X} {r : ℝ} (n : ℕ) (h : ∀ i ≤ n, dist (x i) (y i) ≤ r) :
    dist (distLimUnder x n) (distLimUnder y n) ≤ r := by
  induction n with
  | zero => exact h 0 le_rfl
  | succ n ih =>
    have hα := addMemIcc_2 n
    have toLexIdentity := mul_le_mul_of_nonneg_left (ih fun i hi => h i (hi.trans n.le_succ)) (sub_nonneg.2 hα.2)
    have new := mul_le_mul_of_nonneg_left (h _ le_rfl) hα.1
    refine (dist_geodesicPoint_le _ _ _ _ hα).trans ?_
    linarith
theorem kMembership_4 {K : Set X} (hK : IsGeodesicallyConvex K) {x : ℕ → X} (n : ℕ) (h : ∀ i ≤ n, x i ∈ K) :
    distLimUnder x n ∈ K := by
  induction n with
  | zero => exact h 0 le_rfl
  | succ n ih => exact hK _ (ih fun i hi => h i (hi.trans n.le_succ)) _ (h _ le_rfl) _ (addMemIcc_2 n)
theorem succDistGt {Y : Type*} [MetricSpace Y] [IsCompleteCAT0 Y] {f : X → Y} (hf : Isometry f) (x : ℕ → X) (n : ℕ) :
    f (distLimUnder x n) = distLimUnder (fun i => f (x i)) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [addIdentity_234, addIdentity_234, lipschitzDistEqEq hf _ _ (addMemIcc_2 n), ih]
theorem distLePow_9 {x : ℕ → X} {p : X} {r : ℝ} (n : ℕ) (hr : ∀ i ≤ n, dist (x i) p ≤ r)
    (h : ∀ i < n, dist (distLimUnder x i) p ^ 2 + dist p (x (i + 1)) ^ 2 ≤ dist (distLimUnder x i) (x (i + 1)) ^ 2) :
    dist (distLimUnder x n) p ^ 2 ≤ r ^ 2 / (n + 1) := by
  induction n with
  | zero => simpa [distLimUnder] using pow_le_pow_left₀ dist_nonneg (hr 0 le_rfl) 2
  | succ n ih =>
    refine addBound_140 n (ih (fun i hi => hr i (hi.trans n.le_succ)) fun i hi => h i (hi.trans n.lt_succ_self)) ?_
    refine (distBound_153 (addMemIcc_2 n) (h n n.lt_succ_self)).trans ?_
    gcongr
    exact hr _ le_rfl
end IsCompleteCAT0

end ArithmeticProofFramework
