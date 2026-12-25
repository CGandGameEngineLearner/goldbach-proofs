import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ResidueFamilies.PolynomialIffLeLam
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.MapDegreeDefects.DivRightStep
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ScaleRegimes.SitesLam2
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ScaleRegimes.KLtPow2
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.InjectiveGtMatrix
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.LogDegCondition

section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.Lift
variable [Arithmetic.ScaleRegime.subringInProof]
open RadialMetricAction
section Data
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}
variable {hc : Function.Injective fun i => ((toNNRealSubmodule i : ℤ) : K)} {z : Fin 3 → M.F} {ρ : ℕ} {h : ∀ v, BinaryForms.IsIntegerStepWithin (z v) ρ}
end Data
variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {C : ℝ} {C₀ : ℕ}
section Exact
variable {z : Fin 3 → A.M.F} {ρ : ℕ} (h : ∀ v, BinaryForms.IsIntegerStepWithin (z v) ρ) (fin : ∀ v, A.IsFiniteStepGenerated (z v))
end Exact
theorem _root_.Arithmetic.ScaleRegime.submoduleBound_4 (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in Arithmetic.ScaleRegime.subIff_2, ∀ p : submoduleInProof_12 C₀ s.J, 7 ≤ p.1.1 := by
  filter_upwards [Arithmetic.ScaleRegime.cBound 7 (Arithmetic.ScaleRegime.xLeSubring (by norm_num))] with s hJImpl p
  exact_mod_cast (hJImpl.trans (le_self_pow₀ (by linarith) (by omega))).trans p.2.1
theorem _root_.Arithmetic.ScaleRegime.existsArithmeticSubIff (hA : NumberFieldAlgebraMapCondition d C) (h₀ : 10 ≤ C₀) (c : ℕ)
    [Arithmetic.ScaleRegime.Bd (C : ℝ)] (hAddLeArithmetic : 3 * c + 8 ≤ Arithmetic.ScaleRegime.subringInProof.be) : ∃ C' : ℕ, C' = 3 * c + 4 ∧ (∀ᶠ s : Sc in Arithmetic.ScaleRegime.subIff_2, ∀ (y : Fin 3 → A.M.F) (R D : ℝ),
    (∀ v, IsRat d (y v) R D) → R ≤ s.lam ^ c → D ≤ s.J →
    ∃ w, IsRat d w (3 * R + 15) (3 * D + s.lam ^ C') ∧ radius w ≤ ∑ v, radius (y v) + 6 ∧
      EvalGtNcardCondition (s.tiImpl c) fun p : submoduleInProof_12 C₀ s.J => ∀ yb : Fin 3 → (A.res p.1).M.F,
        dist (A.reduceFiltration p.1 w) (hZImpl (K := AlgebraicClosure (ZMod p.1)) p.1 (fun v => (toNNRealSubmodule v : ℤ)) yb 6) ≤
          ∑ v, dist (A.reduceFiltration p.1 (y v)) (yb v) + 13) := by
  refine ⟨3 * (c + 1) + 1, by omega, ?_⟩
  filter_upwards [Arithmetic.ScaleRegime.sumLeData hA h₀ (c + 2) (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega)),
    Arithmetic.ScaleRegime.submoduleBound_4 h₀,
    Arithmetic.ScaleRegime.cLeLam 18 (Arithmetic.ScaleRegime.xLeSubring (by norm_num)),
    Arithmetic.ScaleRegime.cLeLam (6 + 6 * C) (Arithmetic.ScaleRegime.addLeSubring_5 C),
    Arithmetic.ScaleRegime.cBound 3 (Arithmetic.ScaleRegime.xLeSubring (by norm_num)),
    Arithmetic.ScaleRegime.antitoneStrictBound]
    with s fib idealLeOne hl hContDiffAtIdentity hJImpl ⟨_, _, _, anti⟩ y R D hy hR hD
  clear hAddLeArithmetic
  have intermediateFieldFrame : 0 ≤ R := (valueNonneg _).trans ((hy 0).range.filterLeB A.mass).1
  have h1 : 1 ≤ s.lam ^ c := one_le_pow₀ (by linarith)
  set ρ := ⌈R⌉₊ + 2 with hρ
  have hAddEqBy_14 : (ρ : ℝ) ≤ R + 3 := by
    rw [hρ]
    push_cast
    linarith [Nat.ceil_lt_add_one intermediateFieldFrame]
  choose z fin cellInProof ht isOpenMemTarget mean using fun v => (hy v).inlBound hA (R' := ρ) one_pos (by
    rw [hρ]
    push_cast
    linarith [Nat.le_ceil R])
  have int : ∀ v, BinaryForms.IsIntegerStepWithin (z v) ρ := fun v => supportMonomialIff.1 (cellInProof v)
  obtain ⟨range, hRangeInt, hRangeInt_2⟩ := stepConditionEqFin int fin
  have dEqAdd := finEqMul int fin
  have hLamEqBy_6 : ((3 * ρ : ℕ) : ℝ) ≤ s.lam ^ (c + 1) := by
    push_cast
    rw [pow_succ]
    nlinarith
  have up : 18 * s.lam ^ (c + 1) ≤ s.lam ^ (c + 2) := by
    rw [pow_succ _ (c + 1), mul_comm]
    gcongr
  have hSumEqBy : ∑ v, d.D (z v) ≤ 3 * D := by
    rw [Fin.sum_univ_three]
    linarith [ht 0, ht 1, ht 2]
  have hEMembership_3 := finLeSum_2 hA int fin (one_le_pow₀ (by linarith)) hLamEqBy_6
  set E := injectiveGtMatrix z ρ int fin
  have spanUniv_33 : |(E.ringHomBound (atTopElim (6, 1))).firstMoment| ≤ 6 := by
    rw [hRangeInt]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Fin.sum_univ_three]
    linarith [mean 0, mean 1, mean 2]
  have rat := IsRat.isMaximalIffAlgebraMap hA (ArithmeticGaussianGeometry.imageSubset E.toData fin (atTopElim (6, 1))) range
  refine ⟨_, rat.mono (by push_cast; linarith) (hEMembership_3.trans (add_le_add hSumEqBy ?_)), ?_, ?_⟩
  · rw [← pow_mul, mul_comm (c + 1), pow_succ, mul_comm]
    gcongr
  · refine (L2Filtration.rBound_2 (L := A.M.Sub Unit) A.mass _).trans (hRangeInt_2.trans ?_)
    have : ∀ v, radius (z v) ≤ radius (y v) + 2 := fun v => by
      linarith [dist_triangle (z v) (y v) 0, isOpenMemTarget v, show radius (z v) = dist (z v) 0 from rfl,
        show radius (y v) = dist (y v) 0 from rfl]
    simp only [Fin.sum_univ_three]
    linarith [this 0, this 1, this 2]
  · have sumNeZero : 0 ≤ s.lam ^ (c + 1) := by positivity
    have log : Real.log (2 * E.H * E.sumR) ≤ s.lam ^ (c + 2) := by
      refine (Real.log_le_self (by positivity)).trans ?_
      rw [dEqAdd, show E.H = 3 from rfl]
      push_cast at hLamEqBy_6 ⊢
      linarith
    have htJ : ∑ v, d.D (E.z v) ≤ s.J ^ 4 := hSumEqBy.trans (by nlinarith [pow_le_pow_left₀ (by norm_num) hJImpl 3])
    refine (fib E (by rw [dEqAdd]; linarith) log htJ).mono (anti (by omega)) fun p hp yb => ?_
    obtain ⟨E', red, hSdiffSubsetIdentity, e⟩ := finIdentity p.1 (idealLeOne p) int fin
    have h₁ : dist (A.reduceFiltration p.1 (E.ringHomBound (atTopElim (6, 1))).shiftByNegFirstMoment) (A.reduceFiltration p.1 (E.ringHomBound (atTopElim (6, 1)))) ≤ 6 :=
      (distBound_3 _ _ _).trans ((distIdentity_7 (L := A.M.Sub Unit) A.mass _).trans_le spanUniv_33)
    have h₂ := (hp E' red (6, 1) hSdiffSubsetIdentity).trans (anti (Nat.zero_le _))
    have h₃ := distBound_19 p.1 (injectiveGtAlgebraicClosure (idealLeOne p)) (fun v => A.reduceFiltration p.1 (z v)) yb 6
    have h₄ : ∀ v, dist (A.reduceFiltration p.1 (z v)) (yb v) ≤ 2 + dist (A.reduceFiltration p.1 (y v)) (yb v) := fun v =>
      (dist_triangle _ (A.reduceFiltration p.1 (y v)) _).trans (by linarith [distBound_3 p.1 (z v) (y v), isOpenMemTarget v])
    rw [e, Sc.tiImpl, pow_zero] at h₂
    refine (dist_triangle4 _ _ _ _).trans ((add_le_add_three h₁ h₂ h₃).trans ?_)
    simp only [Fin.sum_univ_three]
    linarith [h₄ 0, h₄ 1, h₄ 2]
end ArithmeticProofFramework.ResidueGeometry.Lift
