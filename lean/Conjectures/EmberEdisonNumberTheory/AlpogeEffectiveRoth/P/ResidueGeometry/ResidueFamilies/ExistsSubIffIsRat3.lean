import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.InjectiveGtMatrix
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ScaleRegimes.SitesLam2
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ResidueFamilies.ExistsArithmeticSubIff2
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ResidueFamilies.ExistsSubIffIsRat
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.SubHI

section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.Lift
variable [Arithmetic.ScaleRegime.subringInProof]
open RadialMetricAction
variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {C : ℝ} {C₀ : ℕ}
theorem _root_.Arithmetic.ScaleRegime.existsSubIffIsRat (hA : NumberFieldAlgebraMapCondition d C) (h₀ : 10 ≤ C₀) (c : ℕ)
    [Arithmetic.ScaleRegime.Bd (C : ℝ)] (hAddLeArithmetic : 6 * c + 27 ≤ Arithmetic.ScaleRegime.subringInProof.be) : ∃ C' : ℕ, C' = 6 * c + 27 ∧ (∀ᶠ s : Sc in Arithmetic.ScaleRegime.subIff_2,
    ∀ (y : Fin 3 → A.M.F) (R D : ℝ) (I : Finset MixedAlphabetIndex) (θ : ℝ≥0), (∀ v, IsRat d (y v) R D) → R ≤ s.lam ^ c →
    D ≤ s.J → H (submoduleSize I) ≤ (Arithmetic.ScaleRegime.sumIffAeval s) ^ 2 → θ ≤ 2 * s.lam →
    ∃ w, IsRat d w (3 * R + 2 * s.lam * (Arithmetic.ScaleRegime.sumIffAeval s) ^ 2 + 16) (3 * D + s.lam ^ C') ∧
      radius w ≤ ∑ v, radius (y v) + 2 * s.lam * √(H (submoduleSize I)) + 8 ∧
      EvalGtNcardCondition (s.tiImpl c) fun p : submoduleInProof_12 C₀ s.J => ∀ yb : Fin 3 → (A.res p.1).M.F,
        dist (A.reduceFiltration p.1 w) (hZImpl (K := AlgebraicClosure (ZMod p.1)) p.1 (fun v => (toNNRealSubmodule v : ℤ)) yb 6 ⊞₂
          θ • negCoordinateFiltration (A.res p.1) I) ≤ ∑ v, dist (A.reduceFiltration p.1 (y v)) (yb v) + 15) := by
  obtain ⟨C₁, hArithmetic_2, powEqDet⟩ := Arithmetic.ScaleRegime.existsArithmeticSubIff hA h₀ (c + 3) (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega))
  obtain ⟨C₂, hArithmeticLogBound, neg⟩ := Arithmetic.ScaleRegime.subIffLeIsRat hA (c + 3) (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega))
  obtain ⟨C₃, hArithmeticMvPolynomial, box⟩ := Arithmetic.ScaleRegime.isRatBound hA h₀ (c + 3) (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega))
  set m := C₁ + C₂ + C₃ + 1
  refine ⟨m + 1, by omega, ?_⟩
  filter_upwards [powEqDet,
    neg,
    box,
    Arithmetic.ScaleRegime.cLeLam 18 (Arithmetic.ScaleRegime.xLeSubring (by norm_num)),
    Arithmetic.ScaleRegime.aevalIdentity_9 1 2 (Arithmetic.ScaleRegime.xLeSubring (by norm_num)) (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega)),
    Arithmetic.ScaleRegime.lamBound 2 m (Arithmetic.ScaleRegime.xLeSubring (by norm_num)) (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega)),
    Arithmetic.ScaleRegime.cBound 2 (Arithmetic.ScaleRegime.xLeSubring (by norm_num)),
    Arithmetic.ScaleRegime.lamBound_4 2 1 (c + 1) (Arithmetic.ScaleRegime.xLeSubring (by norm_num)),
    Arithmetic.ScaleRegime.lamBound_4 2 0 c (Arithmetic.ScaleRegime.xLeSubring (by norm_num)),
    Arithmetic.ScaleRegime.antitoneStrictBound] with s powEqDet neg box hl tendstoGtCoeff hm hJImpl hMulLeMulOfNonnegRightIdentity_4 hMulLeMulOfNonnegRightIdentity_3 ⟨_, _, pos, anti⟩ y R D I θ hy hR hD hI hθ
  clear hAddLeArithmetic hArithmetic_2 hArithmeticLogBound hArithmeticMvPolynomial
  have h1 : 1 ≤ s.lam := by linarith
  have finrankEqSubmodule : ∀ {a b : ℕ}, a ≤ b → s.lam ^ a ≤ s.lam ^ b := pow_le_pow_right₀ h1
  have hOneBound_28 : ∀ a, s.tiImpl a ≤ 1 := fun a => by simpa [Sc.tiImpl] using anti (Nat.zero_le a)
  have step : ∀ a, 18 * s.lam ^ a ≤ s.lam ^ (a + 1) := fun a => by
    rw [pow_succ, mul_comm]
    gcongr
  have idealInProof_4 : 4 * s.J ≤ s.J ^ 3 := by nlinarith [mul_le_mul hJImpl hJImpl (by norm_num) (by linarith)]
  obtain ⟨h, rat, hRat_2, hRat⟩ := powEqDet y R D hy (hR.trans (finrankEqSubmodule (by omega))) hD
  obtain ⟨n₀, hNeg, distLeMul_2⟩ := neg I hI
  have hIsRatEqBy : IsRat d (θ • n₀) (2 * s.lam * (Arithmetic.ScaleRegime.sumIffAeval s) ^ 2) (2 * s.lam ^ m) := by
    refine (hNeg.smul hA θ).mono (by gcongr) ?_
    calc θ * s.lam ^ C₂ ≤ 2 * s.lam * s.lam ^ C₂ := by gcongr
      _ = 2 * s.lam ^ (C₂ + 1) := by ring
      _ ≤ 2 * s.lam ^ m := by gcongr; omega
  have hDistEqBy_7 : dist (θ • n₀) (θ • negCoordinateFiltration A.toGaussianGeometry I) ≤ 1 := by
    rw [RadialMetricAction.distIdentity]
    rw [pow_one] at hMulLeMulOfNonnegRightIdentity_4
    exact le_trans (by gcongr) (hMulLeMulOfNonnegRightIdentity_4.trans (hOneBound_28 _))
  have pm : s.lam ^ C₁ ≤ s.lam ^ m ∧ s.lam ^ C₃ ≤ s.lam ^ m ∧ 0 ≤ s.lam ^ m :=
    ⟨finrankEqSubmodule (by omega), finrankEqSubmodule (by omega), by positivity⟩
  obtain ⟨w, submoduleCondition_67, hBoxRat_2, hBoxRat⟩ := box h (θ • n₀) _ _ _ _ rat hIsRatEqBy
    (by linarith [step c, finrankEqSubmodule (show c + 1 ≤ c + 3 by omega), one_le_pow₀ (n := c) h1])
    (by nlinarith [step 2, finrankEqSubmodule (show 2 + 1 ≤ c + 3 by omega)]) (by linarith) (by linarith)
  refine ⟨w, submoduleCondition_67.mono (by linarith) (by linarith [step m]), ?_, (hRat.depGt hBoxRat).mono ?_ fun p ⟨h₁, h₂⟩ yb => ?_⟩
  · have negOneSmulValuationEq : radius (negCoordinateFiltration A.toGaussianGeometry I) = √(H (submoduleSize I)) := by
      rw [← (powEqSubmoduleSize (W := A.toGaussianGeometry) I).2, Real.sqrt_sq (valueNonneg _)]
    have hMulLeMulOfNonnegLeftIdentity_8 : radius (θ • negCoordinateFiltration A.toGaussianGeometry I) ≤ 2 * s.lam * √(H (submoduleSize I)) := by
      rw [valuationIdentity_3, negOneSmulValuationEq]
      gcongr
    have := distBound h (θ • n₀) 0 0
    rw [boxEqTop] at this
    unfold radius at hRat_2 hMulLeMulOfNonnegLeftIdentity_8 ⊢
    linarith [dist_triangle w (h ⊞₂ θ • n₀) 0, dist_triangle (θ • n₀) (θ • negCoordinateFiltration A.toGaussianGeometry I) 0, hOneBound_28 (c + 3)]
  · rw [pow_zero, mul_one] at hMulLeMulOfNonnegRightIdentity_3
    linarith [anti (show c + 0 + 1 ≤ c + 3 by omega)]
  · have h₃ := (distBound_3 p.1 _ _).trans hDistEqBy_7
    rw [ArithmeticGaussianGeometry.resIdentity p.1 θ (negCoordinateFiltration _ I), resIdentity_14] at h₃
    refine (dist_triangle _ _ _).trans ((add_le_add h₂ ((distBound _ _ _ _).trans (add_le_add (h₁ yb) h₃))).trans ?_)
    linarith [hOneBound_28 (c + 3)]
end ArithmeticProofFramework.ResidueGeometry.Lift
