import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ResidueFamilies.PolynomialIffLeLam
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.RenamingSubgroup
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ResidueFamilies.ExistsSubIffIsRat
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.EquivariantRules.TacticTraceDivisibilityY
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.GenEqUniv
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.FiniteMassSystems.LowStepFtopData
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ScaleRegimes.SitesLam2
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ResidueFamilies.BLeIsRat2
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ResidueFamilies.ExistsSubIffIsRat3
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ResidueFamilies.IncLift
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.SubHI

section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
variable [Arithmetic.ScaleRegime.subringInProof]
open RadialMetricAction
variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {C : ℝ} {n C₀ : ℕ}
abbrev _root_.Arithmetic.ScaleRegime.FamImpl (A : ArithmeticGaussianGeometry) (n C₀ : ℕ) (s : Sc) := ∀ p : submoduleInProof_12 C₀ s.J, LamDenseIsDenseLamData (p := p.1) (A.res p.1) n s.lam (Arithmetic.ScaleRegime.subringMembership s)
def _root_.Arithmetic.ScaleRegime.RedAlgebraMapMapAlgebraMapOnFunData {s : Sc} (𝒮 : Arithmetic.ScaleRegime.FamImpl A n C₀ s) (ς e : ℝ) (y : A.M.F)
    (x : ∀ p : submoduleInProof_12 C₀ s.J, (MixedSampleSpace → ZMod ((p.1 : ℕ) ^ n)) → (𝒮 p).W.M.F) (V : MixedSampleSpace → ℤ) : Prop :=
  EvalGtNcardCondition ς fun p => ∀ E, FilterPrimesPrimesCondition s E V → dist (A.reduceFiltration p.1 y) ((𝒮 p).evalEqZero_2 (x p E)) ≤ e
namespace RedAlgebraMapMapAlgebraMapOnFunData
variable {s : Sc} {𝒮 : Arithmetic.ScaleRegime.FamImpl A n C₀ s} {ς e : ℝ} {y : A.M.F}
  {x : ∀ p : submoduleInProof_12 C₀ s.J, (MixedSampleSpace → ZMod ((p.1 : ℕ) ^ n)) → (𝒮 p).W.M.F} {V : MixedSampleSpace → ℤ}
theorem _root_.Arithmetic.ScaleRegime.RedAlgebraMapMapAlgebraMapOnFunData.mono (h : Arithmetic.ScaleRegime.RedAlgebraMapMapAlgebraMapOnFunData 𝒮 ς e y x V) {ratMono_2 e' : ℝ} (renamingInProof_10 : ς ≤ ratMono_2) (he : e ≤ e') : Arithmetic.ScaleRegime.RedAlgebraMapMapAlgebraMapOnFunData 𝒮 ratMono_2 e' y x V :=
  EvalGtNcardCondition.mono h renamingInProof_10 fun _ H E hE => (H E hE).trans he
theorem _root_.Arithmetic.ScaleRegime.RedAlgebraMapMapAlgebraMapOnFunData.g (h : Arithmetic.ScaleRegime.RedAlgebraMapMapAlgebraMapOnFunData 𝒮 ς e y x V) (hx : ∀ p, Eqv (x p)) (hV : Loc V) (g : mixedRenamingGroup) :
    Arithmetic.ScaleRegime.RedAlgebraMapMapAlgebraMapOnFunData 𝒮 ς e (g • y) x (moveVar g V) := EvalGtNcardCondition.mono h le_rfl fun p H E hE => by
  have back : ∀ {Γ : Type} (Z : MixedSampleSpace → Γ), moveVar g⁻¹ (moveVar g Z) = Z ∧ moveVar g (moveVar g⁻¹ Z) = Z := fun Z =>
    ⟨funext fun ω => congrArg Z (g.1.symm_apply_apply ω), funext fun ω => congrArg Z (g.1.apply_symm_apply ω)⟩
  have hat := hE.locInProof (hV.locInProof g) g⁻¹
  rw [(back V).1] at hat
  rw [← (back E).2, ← hx p g _ hat.1, LamDenseIsDenseLamData.appMapTopEq, resIdentity_7, _root_.dist_smul]
  exact H _ hat
end RedAlgebraMapMapAlgebraMapOnFunData
private theorem _root_.Arithmetic.ScaleRegime.submoduleBound_14 (n C₀ : ℕ)
    [Arithmetic.ScaleRegime.Bd (n : ℝ)] [Arithmetic.ScaleRegime.Bd (C₀ : ℝ)] : ∀ᶠ s : Sc in Arithmetic.ScaleRegime.subIff_2, ∀ p : submoduleInProof_12 C₀ s.J,
    Real.log (Fintype.card (ZMod ((p.1 : ℕ) ^ n))) ≤ s.J := by
  filter_upwards [Arithmetic.ScaleRegime.logLeArithmetic,
    Arithmetic.ScaleRegime.aevalIdentity_9 (n * (C₀ + 1)) 1 (Arithmetic.ScaleRegime.addLeSubring_2 n C₀) (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega)),
    Arithmetic.ScaleRegime.lamBound_2,
    Arithmetic.ScaleRegime.cBound 2 (Arithmetic.ScaleRegime.xLeSubring (by norm_num))] with s hLogIdentity_9 hl ⟨ht, _, hJImpl⟩ h2 p
  have hp : ((p.1 : ℕ) : ℝ) ≤ s.J ^ (C₀ + 1) := by
    rw [pow_succ']
    exact p.2.2.trans (by gcongr)
  rw [ZMod.card, Nat.cast_pow, Real.log_pow]
  have := Real.log_le_log (by exact_mod_cast p.1.2.pos) hp
  rw [Real.log_pow] at this
  calc n * Real.log (p.1 : ℕ) ≤ n * (((C₀ + 1 : ℕ) : ℝ) * (Arithmetic.ScaleRegime.sumIffAeval s)) := by gcongr; exact this.trans (mul_le_mul_of_nonneg_left hLogIdentity_9 (by positivity))
    _ = n * (C₀ + 1) * (Arithmetic.ScaleRegime.sumIffAeval s) ^ 1 := by push_cast; ring
    _ ≤ s.J := hl.trans hJImpl
set_option linter.unusedVariables false in
theorem _root_.Arithmetic.ScaleRegime.arithmeticSubIff_8 (h₀ : 10 ≤ C₀) (c : ℕ)
    [Arithmetic.ScaleRegime.Bd (n : ℝ)] [Arithmetic.ScaleRegime.Bd (C₀ : ℝ)] (hAddLeArithmetic : 4 * c + 5 ≤ Arithmetic.ScaleRegime.subringInProof.be) : ∀ᶠ s : Sc in Arithmetic.ScaleRegime.subIff_2, ∀ (𝒮 : Arithmetic.ScaleRegime.FamImpl A n C₀ s) (ς e : ℝ) (y : A.M.F) x
    (V V' : MixedSampleSpace → ℤ), (∀ p, Eqv (x p) ∧ Le (x p) (entropyFiltration (𝒮 p).W)) → MatrixPosCardBitsData s n C₀ V' →
    eventProbability (fun ω => V ω ≠ V' ω) ≤ 2 * s.J⁻¹ ^ 5 → Arithmetic.ScaleRegime.RedAlgebraMapMapAlgebraMapOnFunData 𝒮 ς e y x V → Arithmetic.ScaleRegime.RedAlgebraMapMapAlgebraMapOnFunData 𝒮 ς (e + s.tiImpl c) y x V' := by
  filter_upwards [Arithmetic.ScaleRegime.nLeLam (c + 1) (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega)),
    Arithmetic.ScaleRegime.submoduleBound_14 n C₀,
    Arithmetic.ScaleRegime.cBound 4 (Arithmetic.ScaleRegime.xLeSubring (by norm_num)),
    Arithmetic.ScaleRegime.cLeLam 4 (Arithmetic.ScaleRegime.xLeSubring (by norm_num)),
    Arithmetic.ScaleRegime.antitoneStrictBound]
    with s binEntropyBound card hJImpl hl ⟨_, _, _, anti⟩ 𝒮 ς e y x V V' hx mulEqCard hVV' h
  clear hAddLeArithmetic
  refine EvalGtNcardCondition.mono h le_rfl fun p H E hE => ?_
  obtain ⟨E₀, valuationIdentity_2, isOpenMemTarget⟩ := mulEqCard.2 p
  have j0Impl : 0 ≤ s.J⁻¹ := by positivity
  have hPowerSeriesGt : s.J⁻¹ ≤ 1 / 4 := by rw [one_div]; gcongr
  have hat : FilterPrimesPrimesCondition s E₀ V := by
    refine ⟨valuationIdentity_2, (ENNRealIsDenseTheory.addBound_5 isOpenMemTarget hVV' fun ω h₁ h₂ => ?_).trans ?_⟩
    · rw [not_not] at h₁ h₂ ⊢
      rw [h₁, submoduleInProof_2, submoduleInProof_2, h₂]
    · nlinarith [mul_le_mul_of_nonneg_left hPowerSeriesGt (pow_nonneg j0Impl 4)]
  have matrixInProof_15 : eventProbability (fun ω => E₀ ω ≠ E ω) ≤ s.J⁻¹ ^ 3 := by
    refine (ENNRealIsDenseTheory.addBound_5 isOpenMemTarget hE.2 fun ω h₁ h₂ => ?_).trans ?_
    · rw [not_not] at h₁ h₂ ⊢
      rw [h₁, h₂]
    · nlinarith [mul_le_mul_of_nonneg_left hPowerSeriesGt (pow_nonneg j0Impl 4), mul_le_mul_of_nonneg_left hPowerSeriesGt (pow_nonneg j0Impl 3),
        pow_nonneg j0Impl 3]
  have mulMemOfReal : s.J⁻¹ ^ 3 ≤ 1 / 2 := (pow_le_pow_left₀ j0Impl hPowerSeriesGt 3).trans (by norm_num)
  have le : DistSubmoduleCondition 0 (x p) fun E => (1 : ℝ≥0) • entropyFiltration (𝒮 p).W E := by simpa only [one_smul] using valuationIffComap.1 (hx p).2
  have move := distLeBinEntropy (hx p).1 le valuationIdentity_2 hE.1 matrixInProof_15 mulMemOfReal
  have dimInProof := (binEntropyBound _ _ (pow_nonneg j0Impl 3) le_rfl (card p)).trans (anti (Nat.le_succ c))
  have four : 4 ≤ s.lam ^ (c + 1) := hl.trans (le_self_pow₀ (by linarith) (Nat.succ_ne_zero c))
  refine (dist_triangle _ _ _).trans (add_le_add (H E₀ hat) ?_)
  rw [LamDenseIsDenseLamData.distIdentity_8]
  refine move.trans (le_trans ?_ dimInProof)
  rw [mul_zero, zero_add, NNReal.coe_one, mul_one]
  gcongr
variable (hA : NumberFieldAlgebraMapCondition d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem _root_.Arithmetic.ScaleRegime.arithmeticSubIff_3 (c : ℕ)
    (hAddLeArithmetic : 4 * c + 5 ≤ Arithmetic.ScaleRegime.subringInProof.be) : ∀ᶠ s : Sc in Arithmetic.ScaleRegime.subIff_2, ∀ (𝒮 : Arithmetic.ScaleRegime.FamImpl A n C₀ s) (ς e R B : ℝ) (y : A.M.F) x (V : MixedSampleSpace → ℤ),
    (∀ p E, IsUniformLocal E → IntegrableDoubleFactorialCondition (x p E) ∧ radius (x p E) ≤ 1 ∧ (x p E).firstMoment = 0) → MatrixPosCardBitsData s n C₀ V → ς < 1 → e ≤ 1 / 2 →
    IsRat d y R B → Arithmetic.ScaleRegime.RedAlgebraMapMapAlgebraMapOnFunData 𝒮 ς e y x V →
    ∃ y', IsRat d y' ((Arithmetic.ScaleRegime.sumIffAeval s) + 1) B ∧ Arithmetic.ScaleRegime.RedAlgebraMapMapAlgebraMapOnFunData 𝒮 ς (e + s.tiImpl c) y' x V := by
  filter_upwards [Arithmetic.ScaleRegime.distBound_23 (c + 1) (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega)),
    Arithmetic.ScaleRegime.arithmeticSubIff_6,
    Arithmetic.ScaleRegime.valuePos_13 h₀,
    Arithmetic.ScaleRegime.evalEqDep 100 (Arithmetic.ScaleRegime.xLeSubring (by norm_num)),
    Arithmetic.ScaleRegime.lamBound_2,
    Arithmetic.ScaleRegime.lamBound_4 2 0 0 (Arithmetic.ScaleRegime.xLeSubring (by norm_num)),
    Arithmetic.ScaleRegime.antitoneStrictBound]
    with s clip hat hn ht ⟨_, tendstoGtCoeff, _⟩ small ⟨_, _, _, anti⟩ 𝒮 ς e R B y x V hx mulEqCard renamingInProof_10 he hy h
  clear hAddLeArithmetic
  set a := (Arithmetic.ScaleRegime.sumIffAeval s).toNNReal
  have ha : (a : ℝ) = (Arithmetic.ScaleRegime.sumIffAeval s) := Real.coe_toNNReal _ (by linarith)
  have root : 10 * √(Arithmetic.ScaleRegime.sumIffAeval s) ≤ (Arithmetic.ScaleRegime.sumIffAeval s) := by
    have : 10 ≤ √(Arithmetic.ScaleRegime.sumIffAeval s) := Real.le_sqrt_of_sq_le (by linarith)
    nlinarith [Real.mul_self_sqrt (show 0 ≤ (Arithmetic.ScaleRegime.sumIffAeval s) by linarith)]
  have isOpenMemTarget : ∀ p E, IsUniformLocal E → dist (A.reduceFiltration p.1 y) ((𝒮 p).evalEqZero_2 (x p E)) ≤ e →
      dist (A.reduceFiltration p.1 (y.truncate a)).shiftByNegFirstMoment ((𝒮 p).evalEqZero_2 (x p E)) ≤ e + s.tiImpl (c + 1) ∧
        |(y.truncate a).firstMoment| ≤ e + s.tiImpl (c + 1) := fun p E hE H => by
    obtain ⟨sub, hn, mean⟩ := hx p E hE
    have h₁ := clip (x p E) a sub (ha.trans_le (tendstoGtCoeff.trans (le_self_pow₀ (by linarith) (Nat.succ_ne_zero c))))
      ((mul_le_of_le_one_right (by positivity) hn).trans (root.trans_eq ha.symm))
    have h₂ := (L2Filtration.lipschitzWithGtLam a).dist_le_mul (A.reduceFiltration p.1 y) ((𝒮 p).evalEqZero_2 (x p E))
    rw [← LamDenseIsDenseLamData.distIdentity_8, LamDenseIsDenseLamData.submoduleLocEq_3, dist_comm] at h₁
    rw [NNReal.coe_one, one_mul, ← ArithmeticGaussianGeometry.resIdentity_10] at h₂
    have h₃ := (dist_triangle _ _ _).trans (add_le_add (h₂.trans H) h₁)
    have h₄ := distBound_2 (L := (A.res p.1).M.Sub Unit) (A.res p.1).mass (A.reduceFiltration p.1 (y.truncate a))
      (((𝒮 p).coneIdentityMatrixIdentityEq _).1.trans mean)
    rw [ArithmeticGaussianGeometry.resIdentity_2] at h₄
    exact ⟨h₄.1.trans h₃, h₄.2.trans h₃⟩
  obtain ⟨p, hp⟩ := EvalGtNcardCondition.jLeFinrank h renamingInProof_10 hn
  obtain ⟨E, hE⟩ := hat mulEqCard p
  have mean := (isOpenMemTarget p E hE.1 (hp E hE)).2
  have mulMemOfReal : s.tiImpl (c + 1) ≤ 1 / 2 := by
    have := anti (show 0 + 0 + 1 ≤ c + 1 by omega)
    rw [pow_zero, Sc.tiImpl, Sc.tiImpl, pow_zero] at small
    rw [Sc.tiImpl, Sc.tiImpl] at this
    rw [Sc.tiImpl]
    linarith
  refine ⟨_, (hy.inlConditionLeDist hA a).mono (by linarith) le_rfl, EvalGtNcardCondition.mono h le_rfl fun p H E hE => ?_⟩
  rw [Lift.resIdentity_6]
  exact (isOpenMemTarget p E hE.1 (H E hE)).1.trans (by linarith [anti (Nat.le_succ c)])
theorem _root_.Arithmetic.ScaleRegime.bLeIsRat (c : ℕ)
    [Arithmetic.ScaleRegime.Bd (C : ℝ)] (hAddLeArithmetic : 30 * c + 49 ≤ Arithmetic.ScaleRegime.subringInProof.be) : ∃ C' : ℕ, C' = 30 * c + 47 ∧ (∀ᶠ s : Sc in Arithmetic.ScaleRegime.subIff_2, ∀ (𝒮 : Arithmetic.ScaleRegime.FamImpl A n C₀ s) {Γ : Type} (Z : MixedSampleSpace → Γ) (v : A.M.F)
    (R B : ℝ) (existsAnalyticAtMulPos : ∀ p, (𝒮 p).W.M.F), Loc Z → IsRat d v R B → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 →
    ∃ w, IsRat d w (R + 1) (B + s.lam ^ C') ∧ dist w (projFixedByStabilizer Z v) ≤ s.tiImpl c ∧ EvalGtNcardCondition (s.tiImpl c) fun p =>
      dist (A.reduceFiltration p.1 w) ((𝒮 p).evalEqZero_2 (projFixedByStabilizer Z (existsAnalyticAtMulPos p))) ≤ dist (A.reduceFiltration p.1 v) ((𝒮 p).evalEqZero_2 (existsAnalyticAtMulPos p)) + s.tiImpl c) := by
  obtain ⟨C', hArithmetic_2, hC'⟩ := Arithmetic.ScaleRegime.bLeIsRat_2 hA h₀ (c + 1) (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega))
  refine ⟨C', by omega, ?_⟩
  filter_upwards [hC',
    Arithmetic.ScaleRegime.lamBound_4 3 0 c (Arithmetic.ScaleRegime.xLeSubring (by norm_num)),
    Arithmetic.ScaleRegime.cLeLam 1 (Arithmetic.ScaleRegime.xLeSubring (by norm_num)),
    Arithmetic.ScaleRegime.antitoneStrictBound]
    with s mean small hl ⟨_, _, pos, _⟩ 𝒮 Γ Z v R B existsAnalyticAtMulPos hZImpl hvImpl hR hB
  clear hAddLeArithmetic hArithmetic_2
  rw [pow_zero, mul_one, add_zero] at small
  have mvPowerSeriesConstantCoeff_5 := pos (c + 1)
  obtain ⟨I, hI, hIP⟩ := ((Lift.distBound_27 hZImpl v mvPowerSeriesConstantCoeff_5).and
    (eventually_all.2 fun p => Lift.distBound_27 hZImpl (existsAnalyticAtMulPos p) mvPowerSeriesConstantCoeff_5)).exists
  have := Lift.subgroupInProof_26 Z I
  obtain ⟨w, hw, isOpenMemTarget, hMeanRat⟩ := mean (Lift.subgroupInProof_23 Z I) v R B hvImpl (hR.trans (pow_le_pow_right₀ hl c.le_succ)) hB
  refine ⟨w, hw, (dist_triangle _ _ _).trans ((add_le_add isOpenMemTarget hI).trans (by linarith)),
    hMeanRat.mono (by linarith) fun p h₁ => ?_⟩
  have h₂ := Lift.distBound_59 (Lift.subgroupInProof_23 Z I) (A.reduceFiltration p.1 v) ((𝒮 p).evalEqZero_2 (existsAnalyticAtMulPos p))
  have h₃ := hIP p
  rw [← LamDenseIsDenseLamData.distIdentity_8, LamDenseIsDenseLamData.projIdentity_8] at h₃
  exact (dist_triangle4 _ _ _ _).trans ((add_le_add_three h₁ h₂ h₃).trans (by linarith))
theorem _root_.Arithmetic.ScaleRegime.isRelPrimeBind (c : ℕ)
    [Arithmetic.ScaleRegime.Bd (C : ℝ)] (hAddLeArithmetic : 30 * c + 79 ≤ Arithmetic.ScaleRegime.subringInProof.be) : ∀ᶠ s : Sc in Arithmetic.ScaleRegime.subIff_2, ∀ (𝒮 : Arithmetic.ScaleRegime.FamImpl A n C₀ s) (v : A.M.F) (R B : ℝ) (existsAnalyticAtMulPos : ∀ p, (𝒮 p).W.M.F),
    IsRat d v R B → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 → EvalGtNcardCondition (s.tiImpl c) fun p =>
      radius (polynomialIff (existsAnalyticAtMulPos p)) ≤ dist (A.reduceFiltration p.1 v) ((𝒮 p).evalEqZero_2 (existsAnalyticAtMulPos p)) + s.tiImpl c := by
  obtain ⟨C', hArithmetic_2, hC'⟩ := Arithmetic.ScaleRegime.bLeIsRat (n := n) hA h₀ (c + 1) (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega))
  filter_upwards [hC',
    Arithmetic.ScaleRegime.lamBound_4 2 0 c (Arithmetic.ScaleRegime.xLeSubring (by norm_num)),
    Arithmetic.ScaleRegime.cLeLam 1 (Arithmetic.ScaleRegime.xLeSubring (by norm_num)),
    Arithmetic.ScaleRegime.antitoneStrictBound]
    with s proj small hl ⟨_, _, pos, anti⟩ 𝒮 v R B existsAnalyticAtMulPos hvImpl hR hB
  clear hAddLeArithmetic hArithmetic_2
  rw [pow_zero, mul_one, add_zero] at small
  obtain ⟨w, -, isOpenMemTarget, hMeanRat⟩ := proj 𝒮 (fun _ => ()) v R B existsAnalyticAtMulPos ⟨∅, fun _ _ _ => rfl⟩ hvImpl
    (hR.trans (pow_le_pow_right₀ hl c.le_succ)) hB
  rw [polynomialIffIdentity_2, (matrixConditionIffPolynomialIff v).1 (matrixCondition_2 hvImpl.mean)] at isOpenMemTarget
  refine hMeanRat.mono (anti c.le_succ) fun p h => ?_
  rw [polynomialIffIdentity_2] at h
  have := dist_triangle_left ((𝒮 p).evalEqZero_2 (polynomialIff (existsAnalyticAtMulPos p))) 0 (A.reduceFiltration p.1 w)
  rw [← radius, ← radius, ((𝒮 p).coneIdentityMatrixIdentityEq _).2, (resIdentity_2 p.1 w).2, radius.eq_1 w] at this
  linarith
end ArithmeticProofFramework.ResidueGeometry
