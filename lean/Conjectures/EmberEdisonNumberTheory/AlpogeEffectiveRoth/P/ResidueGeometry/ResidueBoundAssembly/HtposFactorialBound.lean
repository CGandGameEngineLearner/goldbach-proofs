import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ResidueBoundAssembly.DisjointUnion

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.WidthExponentTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction
open ArithmeticProofFramework.ResidueGeometry.TranscendentalAevalCondition (existsIdealMvPolynomial)

namespace ArithmeticCondition_90

variable {X : Type*} [MetricSpace X] [RadialMetricAction X]

theorem distBound_15 (x y : X) : radius x ≤ radius y + dist x y := by
  unfold radius
  linarith [dist_triangle x y 0]

theorem matrixLeMul_10 (x y : X) : conePairing x y ≤ radius x * radius y := by
  have h₁ := distBound_15 x y
  have h₂ := distBound_15 y x
  rw [dist_comm] at h₂
  have h₃ : 0 ≤ (dist x y - (radius x - radius y)) * (dist x y + (radius x - radius y)) :=
    mul_nonneg (by linarith) (by linarith)
  unfold conePairing
  nlinarith

end ArithmeticCondition_90

open ArithmeticCondition_90 in
theorem htposFactorialBound : ArithmeticCondition_90 := by
  intro hT hH p _ _ V n t η l ν r e r₀ q y a σ hR hν hq he hvImpl
  obtain ⟨γ, μ, hγ⟩ := hT hR (by linarith) hq
  have htposImpl : (0 : ℝ) < t := by linarith [hR.factorialBound]
  have hDivEqMulInvIdentity : 3 / t ≤ 1 := by rw [div_le_one htposImpl]; linarith [hR.factorialBound]
  have hDist_7 : 0 ≤ 3 / t := by positivity
  have hμ : ν - 3 / t ≤ μ := by
    have h := distBound_15 (q σ) (γ σ)
    rw [(hq σ).1, (hγ σ).1, dist_comm] at h
    linarith [(hγ σ).2.1]
  have hMinpolyIdentity_3 : 0 < μ := by linarith
  have hS : ∑ v, (μ - dist (a v) (γ (existsIdealMvPolynomial _ v))) - sumIdentity_22 η l / (ν - 1) ≤
      radius (hZImpl p (existsIdealMvPolynomial _) a σ) := by
    have h := ((hγ σ).2.2 a fun v => (hvImpl v).2.2.1).trans (matrixLeMul_10 _ _)
    rw [(hγ σ).1, mul_comm (radius _)] at h
    exact le_of_mul_le_mul_left h hMinpolyIdentity_3
  have elimNode : ∀ v, radius (a v) - μ + dist (a v) (γ (existsIdealMvPolynomial _ v)) ≤
      if (v : ℕ) < 2 then 2 * e + 2 * r₀ else e ^ 2 / ν + 2 * r₀ := by
    intro v
    obtain ⟨hy, hyqImpl, -, ha⟩ := hvImpl v
    obtain ⟨hSumIdentity_4, hDist_13, -⟩ := hγ (existsIdealMvPolynomial _ v)
    have hqnImpl := (hq (existsIdealMvPolynomial _ v)).1
    have hDistEqBy_4 : dist (y v) (γ (existsIdealMvPolynomial _ v)) ≤ e - 1 + 3 / t := by
      linarith [dist_triangle (y v) (q (existsIdealMvPolynomial _ v)) (γ (existsIdealMvPolynomial _ v)), dist_comm (q (existsIdealMvPolynomial _ v)) (γ (existsIdealMvPolynomial _ v))]
    have hay := distBound_15 (a v) (ncardCard v • y v)
    have hDistTriangleIdentity := dist_triangle (a v) (ncardCard v • y v) (γ (existsIdealMvPolynomial _ v))
    unfold ncardCard at hay hDistTriangleIdentity ha
    split_ifs at hay hDistTriangleIdentity ha ⊢ with hv2Impl
    · rw [one_smul] at hay hDistTriangleIdentity ha
      have hr := distBound_15 (y v) (q (existsIdealMvPolynomial _ v))
      rw [hy, hqnImpl] at hr
      rw [hy] at hay
      linarith
    · have hExpBound_9 := hH (γ (existsIdealMvPolynomial _ v)) (y v) e ν (by linarith) (by linarith) (by rw [hSumIdentity_4]; linarith)
      rw [RadialMetricAction.valuationIdentity_3, hy] at hay
      rw [hy] at hExpBound_9
      push_cast at hay hExpBound_9
      linarith
  have hsum : ∑ v : Fin (sumIdentity_11 t + 2), (radius (a v) - μ + dist (a v) (γ (existsIdealMvPolynomial _ v))) ≤
      2 * (2 * e + 2 * r₀) + sumIdentity_11 t * (e ^ 2 / ν + 2 * r₀) := by
    refine (Finset.sum_le_sum fun v _ => elimNode v).trans (le_of_eq ?_)
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ]
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    ring
  have hsplit : ∑ v, radius (a v) - ∑ v, (μ - dist (a v) (γ (existsIdealMvPolynomial _ v))) =
      ∑ v, (radius (a v) - μ + dist (a v) (γ (existsIdealMvPolynomial _ v))) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  have hPowLeJ_5 : sumIdentity_36 t η l ν e (2 * r₀) =
      sumIdentity_22 η l / (ν - 1) + (2 * (2 * e + 2 * r₀) + sumIdentity_11 t * (e ^ 2 / ν + 2 * r₀)) := by
    unfold sumIdentity_36
    ring
  rw [hPowLeJ_5]
  linarith

end Arithmetic.E.WidthExponentTheory
