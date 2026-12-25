module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.CAT0Geometry.BoxMatrixIdentityEq
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.CAT0Geometry.DistLePow

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace ArithmeticProofFramework.RadialMetricAction.ZeroSmulMetricSpaceTheory
open IsCompleteCAT0

variable {X : Type*} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X]

theorem projIdentity_6 {K : Set X} (h : IsClosedConvexNonempty K) (hs : ∀ (a : ℝ≥0), ∀ x ∈ K, a • x ∈ K) (z : X) :
    conePairing z (proj K z) = radius (proj K z) ^ 2 ∧ ∀ u ∈ K, conePairing z u ≤ conePairing (proj K z) u := by
  have key : ∀ u ∈ K, radius (proj K z) ^ 2 + conePairing z u ≤ conePairing z (proj K z) + conePairing (proj K z) u := fun u hu => by
    have := (projLeDist h z).2 u hu
    simp only [integrableOnEqIoi] at this
    linarith
  have h₀ := key _ (hs 0 _ (projMembership h z))
  have h₂ := key _ (hs 2 _ (projMembership h z))
  simp only [matrixIdentity_2, matrixEqPow, NNReal.coe_zero, NNReal.coe_ofNat] at h₀ h₂
  exact ⟨by linarith, fun u hu => by linarith [key u hu]⟩

omit [IsCompleteCAT0 X] in
theorem distEqSum_2 {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X) (h1 : ∑ i ∈ s, w i = 1) (u : X) :
    ∑ i ∈ s, w i * dist u (x i) ^ 2 =
      radius u ^ 2 + ∑ i ∈ s, w i * radius (x i) ^ 2 - 2 * ∑ i ∈ s, w i * conePairing (x i) u := by
  rw [← one_mul (radius u ^ 2), ← h1, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [integrableOnEqIoi, matrixIdentity]; ring

theorem sumEqPow [Nonempty X] {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X) (h0 : ∀ i ∈ s, 0 ≤ w i)
    (h1 : ∑ i ∈ s, w i = 1) : (∀ u, ∑ i ∈ s, w i * conePairing (x i) u ≤ conePairing (distBoundInter s w x) u) ∧
      ∑ i ∈ s, w i * conePairing (x i) (distBoundInter s w x) = radius (distBoundInter s w x) ^ 2 := by
  have key : ∀ u, radius (distBoundInter s w x) ^ 2 + ∑ i ∈ s, w i * conePairing (x i) u ≤
      ∑ i ∈ s, w i * conePairing (x i) (distBoundInter s w x) + conePairing (distBoundInter s w x) u := fun u => by
    have := distBound_36 s w x h0 h1 u
    rw [distEqSum_2 s w x h1, distEqSum_2 s w x h1, integrableOnEqIoi, matrixIdentity u] at this
    linarith
  have hsum : ∀ a : ℝ≥0, ∑ i ∈ s, w i * conePairing (x i) (a • distBoundInter s w x) = a * ∑ i ∈ s, w i * conePairing (x i) (distBoundInter s w x) :=
    fun a => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [matrixIdentity_2]; ring
  have h₀ := key ((0 : ℝ≥0) • distBoundInter s w x)
  have h₂ := key ((2 : ℝ≥0) • distBoundInter s w x)
  rw [hsum, matrixIdentity_2, matrixEqPow] at h₀ h₂
  rw [NNReal.coe_zero] at h₀
  rw [NNReal.coe_ofNat] at h₂
  exact ⟨fun u => by linarith [key u], by linarith⟩

theorem tendstoLimUnderEqGe (x n : X) : limUnderAtTop (fun t : ℝ≥0 => t • x) n = conePairing x n := by
  refine Tendsto.limUnder_eq ?_
  have h₁ : Tendsto (fun t : ℝ≥0 => conePairing x n - radius n ^ 2 / 2 / (t : ℝ)) atTop (𝓝 (conePairing x n - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop (NNReal.tendsto_coe_atTop.2 tendsto_id))
  rw [sub_zero] at h₁
  refine h₁.congr' ((eventually_gt_atTop 0).mono fun t ht => ?_)
  have ht' : (t : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 ht.ne'
  simp only [integrableOnEqIoi, zero_smul', valueEqZero_8, matrixEqZero_2, matrixIdentity_2, matrixIdentity n x]
  field_simp
  ring

end ArithmeticProofFramework.RadialMetricAction.ZeroSmulMetricSpaceTheory
