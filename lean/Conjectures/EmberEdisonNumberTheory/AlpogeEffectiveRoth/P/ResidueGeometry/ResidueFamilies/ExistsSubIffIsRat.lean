module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.InjectiveGtMatrix

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.Lift
open RadialMetricAction

section Shadow
variable {q q' : ℕ} (B : Box q q') (h : 2 ≤ q) (h' : 2 ≤ q')
include h h'
theorem logIdentity_7 : H (submoduleSize B.I) = Real.log q + Real.log q' := by
  have : NeZero q := ⟨by omega⟩
  have : NeZero q' := ⟨by omega⟩
  have valuationIdentity_2 := B.valuationIdentity_2 h h'
  rw [← le_antisymm (logIdentityCardBoundLe (submoduleSize_4 _).1 (B.submoduleSize_2 h h').1) (logIdentityCardBoundLe valuationIdentity_2.1 (B.submoduleSize_2 h h').2), valuationIdentity_2.H,
    Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul, Real.log_mul (NeZero.ne _) (NeZero.ne _)]

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} [W.IsDense]
theorem labelMonoGt (hp : 7 ≤ p) (θ : ℝ≥0) {z : W.M.F} (hz : IsFixedByStabilizer (pairVariables B.X B.Y) z) : countableAlgebraicNumbers θ B z =
    projFixedByStabilizer (submoduleSize B.I) (hZImpl p (fun v => (toNNRealSubmodule v : ℤ)) (fun v => B.g (toNNRealSubmodule v) • z) 6 ⊞₂ θ • negCoordinateFiltration W B.I) := by
  have label : ∀ v, IsFixedByStabilizer (submoduleSize B.I) (B.g v • z) := fun v =>
    ((hz.mono (B.submoduleSize_2 h h').1).smul (B.g v)).mono fun ω ω' e => (B.supportEqAlgebraMap v).fderivIdentity.2 ω ω' e
  have fix : IsFixedByStabilizer (submoduleSize B.I) (hZImpl p (fun v => (toNNRealSubmodule v : ℤ)) (fun v => B.g (toNNRealSubmodule v) • z) 6) := fun g hg => by
    rw [appActGt (injectiveGtAlgebraicClosure hp)]
    exact congrArg (hZImpl p _ · 6) (funext fun v => label _ g hg)
  rw [countableAlgebraicNumbers, iocIdentity (B := FamElimInrDepNilData.cardLeMul B.I) (T := submoduleSize B.I) rfl fix, FamElimInrDepNilData.existsCharZeroIsAlgClosed, FamElimInrDepNilData.cardLeMul, one_smul]
end Shadow

theorem distLeMulNNRealLe {K : Type} [Field K] {W : GaussianGeometry K} {Γ : Type} (Z : MixedSampleSpace → Γ) (u : W.M.F) :
    radius (projFixedByStabilizer Z u) ≤ radius u := by
  have cc := (submoduleMatrixIsClosed (X := W.M.F) Z).1.projIdentitySmul (submoduleMatrixIsClosed Z).2
  have := (IsCompleteCAT0.lipschitzWithProj cc).dist_le_mul u 0
  rwa [IsCompleteCAT0.projEqX cc (submoduleMatrixIsClosed Z).1.zero, NNReal.coe_one, one_mul] at this

theorem lamBound_21 {s : Sc} (h : 0 ≤ s.lam) : (toNNRealSubmodule_3 s.subringMembership s.lam : ℝ) ≤ 2 * s.lam := by
  have : 0 ≤ s.subringMembership := sq_nonneg _
  rw [toNNRealSubmodule_3, Real.coe_toNNReal']
  exact max_le (by nlinarith) (by positivity)

variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {C : ℝ} {C₀ : ℕ}

theorem existsSubIffIsRat (hA : NumberFieldAlgebraMapCondition d C) (h₀ : 10 ≤ C₀) (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in subIff_2,
    ∀ (y : Fin 3 → A.M.F) (R D : ℝ) (I : Finset MixedAlphabetIndex) (θ : ℝ≥0), (∀ v, IsRat d (y v) R D) → R ≤ s.lam ^ c →
    D ≤ s.J → H (submoduleSize I) ≤ s.t ^ 2 → θ ≤ 2 * s.lam →
    ∃ w, IsRat d w (3 * R + 2 * s.lam * s.t ^ 2 + 16) (3 * D + s.lam ^ C') ∧
      radius w ≤ ∑ v, radius (y v) + 2 * s.lam * √(H (submoduleSize I)) + 8 ∧
      EvalGtNcardCondition (s.tiImpl c) fun p : submoduleInProof_12 C₀ s.J => ∀ yb : Fin 3 → (A.res p.1).M.F,
        dist (A.reduceFiltration p.1 w) (hZImpl (K := AlgebraicClosure (ZMod p.1)) p.1 (fun v => (toNNRealSubmodule v : ℤ)) yb 6 ⊞₂
          θ • negCoordinateFiltration (A.res p.1) I) ≤ ∑ v, dist (A.reduceFiltration p.1 (y v)) (yb v) + 15 := by
  obtain ⟨C₁, powEqDet⟩ := existsArithmeticSubIff hA h₀ (c + 3)
  obtain ⟨C₂, neg⟩ := subIffLeIsRat hA (c + 3)
  obtain ⟨C₃, box⟩ := isRatBound hA h₀ (c + 3)
  set m := C₁ + C₂ + C₃ + 1
  refine ⟨m + 1, ?_⟩
  filter_upwards [powEqDet, neg, box, cLeLam 18, aevalIdentity_9 1 2, lamBound 2 m, cBound 2, lamBound_4 2 1 (c + 1), lamBound_4 2 0 c,
    antitoneStrictBound] with s powEqDet neg box hl tendstoGtCoeff hm hJImpl hMulLeMulOfNonnegRightIdentity_4 hMulLeMulOfNonnegRightIdentity_3 ⟨_, _, pos, anti⟩ y R D I θ hy hR hD hI hθ
  have h1 : 1 ≤ s.lam := by linarith
  have finrankEqSubmodule : ∀ {a b : ℕ}, a ≤ b → s.lam ^ a ≤ s.lam ^ b := pow_le_pow_right₀ h1
  have hOneBound_28 : ∀ a, s.tiImpl a ≤ 1 := fun a => by simpa [Sc.tiImpl] using anti (Nat.zero_le a)
  have step : ∀ a, 18 * s.lam ^ a ≤ s.lam ^ (a + 1) := fun a => by
    rw [pow_succ, mul_comm]
    gcongr
  have idealInProof_4 : 4 * s.J ≤ s.J ^ 3 := by nlinarith [mul_le_mul hJImpl hJImpl (by norm_num) (by linarith)]
  obtain ⟨h, rat, hRat_2, hRat⟩ := powEqDet y R D hy (hR.trans (finrankEqSubmodule (by omega))) hD
  obtain ⟨n₀, hNeg, distLeMul_2⟩ := neg I hI
  have hIsRatEqBy : IsRat d (θ • n₀) (2 * s.lam * s.t ^ 2) (2 * s.lam ^ m) := by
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
