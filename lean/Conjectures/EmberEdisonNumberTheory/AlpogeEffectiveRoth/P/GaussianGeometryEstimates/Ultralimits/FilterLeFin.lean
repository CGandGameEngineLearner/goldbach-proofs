module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.Ultralimits.ProjectiveVarietiesRealConditionData
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.Ultralimits.FilterConditionGtFin
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.ValuationBound
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.OfApply
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.Ultralimits.LamIdentity
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.Ultralimits.TendstoGtAtTop

@[expose] public section

open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section

namespace ArithmeticProofFramework.Ultralimits
namespace DivAtTopTendstoConstNhdsTheory

theorem supportMonomialBound {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {C : ℝ} (hG : d.PrimesLogCondition_3 C) {k : ℕ} (hk : 2 ≤ k) (E : ArithmeticGaussianGeometry.SupportMonomialDataMatrixDegData A k)
    (off : E.subalgebraMvPolynomial (0, 1)) : ∃ τ₀ : Nat.Primes → ℝ, (∀ ℓ, 0 ≤ τ₀ ℓ) ∧
    (∀ s : Finset Nat.Primes, ∑ ℓ ∈ s, τ₀ ℓ * Real.log ℓ ≤
      ∑ v, d.D (E.z v) + C * E.sumR ^ 2 * Real.log (2 * E.H * E.sumR)) ∧
    ∀ (ℓ : Nat.Primes) (z' : A.M.F) (ρ : ℕ), E.subalgebraMvPolynomial (atTopElim (ℓ, 1)) → A.IsFiniteStepGenerated z' → BinaryForms.IsIntegerStepWithin z' ρ →
      RadialMetricAction.radius (E.ringHomBound (atTopElim (0, 1))).shiftByNegFirstMoment ^ 2 / k -
        dist z' ((k : ℝ≥0)⁻¹ • E.ringHomBound (atTopElim (0, 1))) * RadialMetricAction.radius (E.ringHomBound (atTopElim (0, 1))).shiftByNegFirstMoment - 2 * ρ * τ₀ ℓ ≤
      (A.pl ℓ).b (E.ringHomBound (atTopElim (ℓ, 1))) ((A.pl ℓ).isUnitIffEval z') := by
  obtain ⟨τ₀, nonneg, sum, law⟩ := hG E off
  refine ⟨τ₀, nonneg, sum, fun ℓ z' ρ sumFinInProof fin int => ?_⟩
  simp only [atTopElim, Int.cast_zero, Int.cast_one] at sumFinInProof ⊢
  have G := law ℓ ℓ z' ρ (by exact_mod_cast ℓ.2.ne_zero) sumFinInProof fin int
  have addBound_2 := BinaryForms.addBound_2 A.mass E.toData hk 1 (by simp) (by simpa using off) k (by simp) (by positivity) z' ρ int
  have short := L2Filtration.distBound_2 (A.pl ℓ).totalRank_eq_one z' ((k : ℝ≥0)⁻¹ • E.ringHomBound (0, 1))
  rw [L2Filtration.eqOrNeFieldSimpEq] at short
  rw [padicValInt.self ℓ.2.one_lt, Nat.cast_one, Nat.cast_one, one_mul, one_smul] at G
  simp only [Matrix.one_apply_eq, ne_eq, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne, neg_zero,
    NNReal.coe_natCast] at addBound_2
  linarith [mul_le_mul_of_nonneg_right short (RadialMetricAction.valueNonneg (E.ringHomBound (0, 1)).shiftByNegFirstMoment)]

variable {R : UltrafilterFilterAtTopUniformOnData} {S : IndepCondition R} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → submoduleProjectiveVarieties} {α γ : σ}
  {w : σ × Fin R.n → ℝ≥0} {k : ℕ} {N : Fin k → ℤ} {a : ℝ≥0} (F : S.ProjectiveVarietiesRealConditionData Z α γ w k N a)

theorem dataInProof_3 {s : ℤ} (hs : ∀ v, s ≠ N v) (i : ℕ) : (F.E i).subalgebraMvPolynomial (atTopElim (s, 1)) := by
  refine ⟨fun e => by simpa [atTopElim] using congrArg Prod.snd e, fun v => ?_⟩
  have : (F.E i).natDegreeNeEval v (atTopElim (s, 1)) = (s - N v : ℤ) := by
    simp [BinaryForms.Data.natDegreeNeEval, (F.E i).cast, F.existsIsUnitFactorial, intMatrixCast, atTopElim, sub_eq_add_neg]
  rw [this]
  exact_mod_cast sub_ne_zero.2 (hs v)

theorem logLePow_57 : ∀ᶠ i in (R.U : Filter ℕ), ∑ v, S.d.D ((F.E i).z v) +
    S.c₀ * (F.E i).sumR ^ 2 * Real.log (2 * (F.E i).H * (F.E i).sumR) ≤ R.J i ^ 4 := by
  have up : (fun i => R.J i ^ 2) =O[(R.U : Filter ℕ)] fun i => R.J i ^ 3 :=
    ((isLittleO_pow_pow_atTop_of_lt (by norm_num)).comp_tendsto UltrafilterFilterAtTopUniformOnData.tendstoFilter).isBigO
  have height : (fun i => ∑ v, S.d.D ((F.E i).z v)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ 3 :=
    IsBigO.fun_sum fun v _ => ((logEqFilter F.rep.1).trans up).congr_left fun i => by
      rw [F.z]
      exact (S.d.actNatAbsEq _ (F.rep.1.fin i)).symm
  have range : (fun i => ((F.E i).sumR : ℝ)) =O[(R.U : Filter ℕ)] R.J := by
    have one := TransIsBigOCeilLtAddOneTheory.addEqFilter (f := fun i => ((2 * a : ℝ≥0) : ℝ) * S.lam i) (fun i => by positivity)
      ((TransIsBigOCeilLtAddOneTheory.lamEqFilter S).const_mul_left _) 0
    refine .of_bound' ((sqrtBound_4 (one.const_mul_left k)).mono fun i hi => ?_)
    rw [Real.norm_natCast]
    refine le_trans (le_of_eq ?_) (hi.trans (le_abs_self _))
    simp [BinaryForms.Data.sumR, F.range]
  have log : (fun i => Real.log (2 * (F.E i).H * (F.E i).sumR)) =O[(R.U : Filter ℕ)] R.J := by
    refine IsBigO.trans (.of_bound' (.of_forall fun i => ?_)) (range.const_mul_left (2 * F.H))
    have cast : (2 * F.H * (F.E i).sumR : ℝ) = (2 * F.H * (F.E i).sumR : ℕ) := by norm_cast
    rw [F.diteEqLeftConstEq, cast, Real.norm_natCast, Real.norm_of_nonneg (Real.log_natCast_nonneg _)]
    exact Real.log_le_self (Nat.cast_nonneg _)
  refine powBoundInProof_252 (height.add ?_)
  simpa only [mul_assoc, ← pow_succ] using ((range.pow 2).mul log).const_mul_left S.c₀

theorem filterLeFin (hk : 2 ≤ k) (hN : ∀ v, N v < 0) {x₀ : S.X} {y₀ : ℕ → S.A.M.F} (hy₀ : S.InlCondition y₀ x₀.1)
    (e₀ : ∀ᶠ i in (R.U : Filter ℕ), y₀ i = (F.E i).ringHomBound (atTopElim (0, 1))) : R.FilterCondition fun P =>
    ∀ (x : S.X) (y : ℕ → S.A.M.F), S.InlCondition y x.1 → (∀ᶠ i in (R.U : Filter ℕ), y i = (F.E i).ringHomBound (atTopElim (P i, 1))) →
      idealEqLog x₀ ^ 2 / k - dist (S.inlConditionLeDist a (S.K Z w)) ((k : ℝ≥0)⁻¹ • x₀) * idealEqLog x₀ ≤
        (S.surjectiveIffValuation (.fin P)).limUnderAtTop x ((S.surjectiveIffValuation (.fin P)).ν (S.inlConditionLeDist a (S.K Z w))) := by
  choose τ₀ nonneg sum law using fun i =>
    supportMonomialBound S.hA.stepBoundInProof_2 hk (F.E i) (by simpa [atTopElim] using dataInProof_3 F (fun v => (hN v).ne') i)
  have small := R.powBoundInProof_58 τ₀ (.of_forall nonneg) ((logLePow_57 F).mono fun i hi s => (sum i s).trans hi)
  refine ((UltrafilterFilterAtTopUniformOnData.primesIdentity small).depGt UltrafilterFilterAtTopUniformOnData.filterConditionGtFin).mono fun P ⟨⟨ℓ, hℓ⟩, hP⟩ x y hy e => ?_
  obtain ⟨ρ, int, hρ⟩ := F.rep.1.range
  obtain ⟨y', hy', -, isOpenMemTarget, -⟩ := hy₀.smul (k : ℝ≥0)⁻¹
  have norm : Tendsto _ _ (𝓝 (idealEqLog x₀)) := hy₀.tendstoGtLam.2.1
  have completionIdentity := (IndepCondition.InlCondition.tendstoGtDist_5 (z := (k : ℝ≥0)⁻¹ • x₀) F.rep hy').add
    (tendsto_const_nhds (x := (2 : ℝ)).div_atTop (TransIsBigOCeilLtAddOneTheory.tendstoGtLam_2 S))
  have left := (((norm.pow 2).div_const k).sub (completionIdentity.mul norm)).sub (tendstoGtLam_19 S 2)
  rw [add_zero, sub_zero] at left
  refine le_of_tendsto_of_tendsto left (tendstoGtLam_22 hP (hℓ.mono fun _ => And.left) hy F.rep) ?_
  filter_upwards [hℓ, e, e₀, sqrtBound_4 hρ, TransIsBigOCeilLtAddOneTheory.oneBound_6 R] with i ⟨eq, hτ⟩ e e₀ h₁ hJImpl
  have main := law i (ℓ i) (F.mvPolynomialInProof_7 i) (ρ i) (dataInProof_3 F (fun v => by linarith [hN v, (ℓ i : ℕ).cast_nonneg (α := ℤ)]) i)
    (F.rep.1.fin i) (int i)
  rw [← eq, ← e, ← e₀] at main
  have err : ρ i * τ₀ i (ℓ i) ≤ 1 := by
    refine (mul_le_mul h₁ hτ (nonneg i _) (by linarith)).trans ?_
    rw [mul_one_div, div_le_one (by positivity)]
    exact le_self_pow₀ hJImpl two_ne_zero
  have triImpl := mul_le_mul_of_nonneg_right ((dist_triangle (F.mvPolynomialInProof_7 i) (y' i) _).trans (add_le_add le_rfl (isOpenMemTarget i)))
    (RadialMetricAction.valueNonneg (y₀ i).shiftByNegFirstMoment)
  refine le_of_eq_of_le ?_ (div_le_div_of_nonneg_right (a := RadialMetricAction.radius (y₀ i).shiftByNegFirstMoment ^ 2 / k -
    (dist (F.mvPolynomialInProof_7 i) (y' i) + 2) * RadialMetricAction.radius (y₀ i).shiftByNegFirstMoment - 2) (by linarith) (by positivity))
  ring

end DivAtTopTendstoConstNhdsTheory
end ArithmeticProofFramework.Ultralimits
