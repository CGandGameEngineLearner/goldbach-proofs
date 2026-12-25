import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.EquivariantRules.Box
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.BoundedFiltrationIntegrals.IsRat
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.LowStepFtopDataMono
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ScaleRegimes.SitesLam2
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ScaleRegimes.AddNeLog2
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.BoundedFiltrationIntegrals.DistBound2
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ResidueFamilies.SumLeData2
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.MapDegreeDefects.ScalarColumnImage
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.SubHI

section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
variable [Arithmetic.ScaleRegime.subringInProof]
open RadialMetricAction
variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {C : ℝ}
private theorem _root_.Arithmetic.ScaleRegime.addPos_2 (k : ℝ) (c : ℕ)
    (hT : k ≤ Arithmetic.ScaleRegime.subringInProof.T) :
    ∀ᶠ s : Sc in Arithmetic.ScaleRegime.subIff_2, 0 < s.tiImpl (c + 1) ∧ k * s.tiImpl (c + 1) ≤ s.tiImpl c ∧ s.tiImpl c ≤ 1 := by
  filter_upwards [Arithmetic.ScaleRegime.lamBound_4 k 0 c hT,
    Arithmetic.ScaleRegime.antitoneStrictBound] with s hk ⟨_, _, pos, anti⟩
  exact ⟨pos _, by simpa using hk, by simpa [Sc.tiImpl] using anti (Nat.zero_le c)⟩
private theorem _root_.Arithmetic.ScaleRegime.primesGtLam {C₀ : ℕ} (h₀ : 10 ≤ C₀) (b c : ℕ)
    (hAddLeArithmetic : b + 2 * c + 1 ≤ Arithmetic.ScaleRegime.subringInProof.be) : ∀ᶠ s : Sc in Arithmetic.ScaleRegime.subIff_2, ∀ f : Nat.Primes → ℝ, (∀ P, 0 ≤ f P) →
    (∀ T : Finset Nat.Primes, ∑ P ∈ T, f P * Real.log (P : ℕ) ≤ s.J ^ 6) →
    EvalGtNcardCondition (s.tiImpl c) fun p : submoduleInProof_12 C₀ s.J => s.lam ^ b * f p.1 ≤ s.tiImpl c ^ 2 := by
  filter_upwards [Arithmetic.ScaleRegime.powBoundInProof_30 h₀,
    Arithmetic.ScaleRegime.lamBound 1 c (Arithmetic.ScaleRegime.xLeSubring (by norm_num)) (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega)),
    Arithmetic.ScaleRegime.lamBound 1 (b + 2 * c) (Arithmetic.ScaleRegime.xLeSubring (by norm_num)) (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega)),
    Arithmetic.ScaleRegime.cBound 2 (Arithmetic.ScaleRegime.xLeSubring (by norm_num)),
    Arithmetic.ScaleRegime.cLeLam 1 (Arithmetic.ScaleRegime.xLeSubring (by norm_num))] with s instProperSpaceMatrix hc hb hJImpl hl f h0 sum
  clear hAddLeArithmetic
  rw [one_mul] at hc hb
  have hJ0Impl : 0 < s.J := by linarith
  have tiImpl : s.tiImpl c = (s.lam ^ c)⁻¹ := inv_pow _ _
  refine (EvalGtNcardCondition.ofFiniteSubmodule f h0 (inv_pos.2 hJ0Impl) sum ?_).mono le_rfl fun p hp => ?_
  · calc 2 * s.J ^ 6 ≤ s.J * s.J ^ 6 := by gcongr
      _ = s.J⁻¹ * s.J⁻¹ * s.J ^ 9 := by field
      _ ≤ s.tiImpl c * s.J⁻¹ * ResidueGeometry.instProperSpaceMatrix C₀ s.J := by rw [tiImpl]; gcongr
  · calc s.lam ^ b * f p.1 ≤ s.lam ^ b * (s.lam ^ (b + 2 * c))⁻¹ := by
          gcongr
          exact hp.trans (by gcongr)
      _ = s.tiImpl c ^ 2 := by rw [tiImpl]; field
variable (hA : NumberFieldAlgebraMapCondition d C) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
include hA
private theorem _root_.Arithmetic.ScaleRegime.powLeIsRat (c : ℕ)
    [Arithmetic.ScaleRegime.Bd (C : ℝ)] (hAddLeArithmetic : 4 * c + 5 ≤ Arithmetic.ScaleRegime.subringInProof.be) : ∀ᶠ s : Sc in Arithmetic.ScaleRegime.subIff_2, ∀ x : PartitionPath MixedAlphabetIndex, x.IsFinitelySupportedFiltration → radius (A.F x) ^ 2 ≤ (Arithmetic.ScaleRegime.sumIffAeval s) ^ 2 →
    ∃ w, IsRat d w ((Arithmetic.ScaleRegime.sumIffAeval s) ^ 2) (s.lam ^ 1) ∧ dist w (A.F x) ≤ s.tiImpl c := by
  filter_upwards [Arithmetic.ScaleRegime.distBound_23 (c + 1) (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega)),
    Arithmetic.ScaleRegime.addPos_2 2 c (Arithmetic.ScaleRegime.xLeSubring (by norm_num)),
    Arithmetic.ScaleRegime.evalEqDep 121 (Arithmetic.ScaleRegime.xLeSubring (by norm_num)),
    Arithmetic.ScaleRegime.aevalIdentity_9 1 2 (Arithmetic.ScaleRegime.xLeSubring (by norm_num)) (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega)),
    Arithmetic.ScaleRegime.aevalIdentity_9 (2 * C) 1 (Arithmetic.ScaleRegime.mulLeSubring_2 C) (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega)),
    Arithmetic.ScaleRegime.cLeLam 1 (Arithmetic.ScaleRegime.xLeSubring (by norm_num))]
    with s clip ⟨δ₀, δ₁, δ₂⟩ ht hl hC hl₁ x hx norm
  clear hAddLeArithmetic
  have hn : radius (A.F x) ≤ (Arithmetic.ScaleRegime.sumIffAeval s) := (pow_le_pow_iff_left₀ (valueNonneg _) (by linarith) two_ne_zero).1 norm
  obtain ⟨a, ha⟩ : ∃ a : ℝ≥0, (a : ℝ) = (Arithmetic.ScaleRegime.sumIffAeval s) ^ 2 - 1 := ⟨⟨_, by nlinarith⟩, rfl⟩
  have signIdentity : 10 * √(Arithmetic.ScaleRegime.sumIffAeval s) * radius (A.F x) ≤ a := by
    have root : 11 ≤ √(Arithmetic.ScaleRegime.sumIffAeval s) := Real.le_sqrt_of_sq_le (by linarith)
    have sq : √(Arithmetic.ScaleRegime.sumIffAeval s) * √(Arithmetic.ScaleRegime.sumIffAeval s) = (Arithmetic.ScaleRegime.sumIffAeval s) := Real.mul_self_sqrt (by linarith)
    calc 10 * √(Arithmetic.ScaleRegime.sumIffAeval s) * radius (A.F x) ≤ 10 * √(Arithmetic.ScaleRegime.sumIffAeval s) * (Arithmetic.ScaleRegime.sumIffAeval s) := by gcongr
      _ ≤ ((Arithmetic.ScaleRegime.sumIffAeval s) - 1) * (Arithmetic.ScaleRegime.sumIffAeval s) := by gcongr; nlinarith
      _ ≤ a := by nlinarith
  have tail := clip (A.F x) a (lawGaussianReal hx) (by linarith [le_self_pow₀ hl₁ (c.add_one_ne_zero)]) signIdentity
  obtain ⟨fin, height⟩ := hA.filterLocal x _ 0 δ₀ a hx
  have isOpenMemTarget : dist (((A.F x).discretize _ 0 δ₀).truncate a) (A.F x) ≤ s.tiImpl c := by
    have evalBoundInProof := (L2Filtration.lipschitzWithGtLam a).dist_le_mul (A.F x) ((A.F x).discretize _ 0 δ₀)
    have round := L2Filtration.distLeMul (θ := 0) δ₀ (A.F x)
    rw [subEqOne A, Real.sqrt_one, mul_one] at round
    rw [NNReal.coe_one, one_mul] at evalBoundInProof
    rw [dist_comm] at tail
    linarith [dist_triangle_left (((A.F x).discretize _ 0 δ₀).truncate a) (A.F x) ((A.F x).truncate a)]
  obtain ⟨isMaximalIffAlgebraMap, mean⟩ := distBound_2 (subEqOne A) (((A.F x).discretize _ 0 δ₀).truncate a) (A.toGaussianGeometry.normIdentity hx).1
  refine ⟨_, (IsRat.isMaximalIffAlgebraMap hA fin (stepCondition_2 a _)).mono (by linarith) (height.trans ?_), isMaximalIffAlgebraMap.trans isOpenMemTarget⟩
  have := mul_le_mul_of_nonneg_left (show radius (A.F x) + s.tiImpl (c + 1) ≤ 2 * (Arithmetic.ScaleRegime.sumIffAeval s) by linarith) hA.nonneg
  rw [pow_one] at hC ⊢
  linarith
theorem _root_.Arithmetic.ScaleRegime.isRatBound_2 (c : ℕ)
    [Arithmetic.ScaleRegime.Bd (C : ℝ)] (hAddLeArithmetic : 4 * c + 5 ≤ Arithmetic.ScaleRegime.subringInProof.be) : ∃ C' : ℕ, C' = 1 ∧ (∀ᶠ s : Sc in Arithmetic.ScaleRegime.subIff_2, ∀ {Γ : Type} (Z : MixedSampleSpace → Γ), Loc Z → H Z ≤ (Arithmetic.ScaleRegime.sumIffAeval s) ^ 2 →
    ∃ w, IsRat d w ((Arithmetic.ScaleRegime.sumIffAeval s) ^ 2) (s.lam ^ C') ∧ dist w (entropyFiltration A.toGaussianGeometry Z) ≤ s.tiImpl c) :=
  ⟨1, rfl, (Arithmetic.ScaleRegime.powLeIsRat hA c (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega))).mono fun _ h _ _ hZImpl hH => h _ (setoidKer hZImpl) ((radius_sq_entropyFiltration_eq_entropy hZImpl).trans_le hH)⟩
theorem _root_.Arithmetic.ScaleRegime.subIffLeIsRat (c : ℕ)
    [Arithmetic.ScaleRegime.Bd (C : ℝ)] (hAddLeArithmetic : 4 * c + 5 ≤ Arithmetic.ScaleRegime.subringInProof.be) : ∃ C' : ℕ, C' = 1 ∧ (∀ᶠ s : Sc in Arithmetic.ScaleRegime.subIff_2, ∀ I : Finset MixedAlphabetIndex, H (submoduleSize I) ≤ (Arithmetic.ScaleRegime.sumIffAeval s) ^ 2 →
    ∃ w, IsRat d w ((Arithmetic.ScaleRegime.sumIffAeval s) ^ 2) (s.lam ^ C') ∧ dist w (negCoordinateFiltration A.toGaussianGeometry I) ≤ s.tiImpl c) :=
  ⟨1, rfl, (Arithmetic.ScaleRegime.powLeIsRat hA c (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega))).mono fun _ h I hH => h _ (submoduleCondition I) ((powEqSubmoduleSize I).2.trans_le hH)⟩
include h₀
private theorem _root_.Arithmetic.ScaleRegime.distBound_84 (c : ℕ)
    [Arithmetic.ScaleRegime.Bd (C : ℝ)] (hAddLeArithmetic : 3 * c + 4 ≤ Arithmetic.ScaleRegime.subringInProof.be) : ∀ᶠ s : Sc in Arithmetic.ScaleRegime.subIff_2, ∀ (y z : A.M.F) (R R' B B' : ℝ), IsRat d y R B → IsRat d z R' B' →
    R ≤ s.lam ^ c → R' ≤ s.lam ^ c → B ≤ s.J ^ 3 → B' ≤ s.J ^ 3 → ∃ y' z' : A.M.F,
      dist y' y ≤ 2 * s.tiImpl (c + 1) ∧ dist z' z ≤ 2 * s.tiImpl (c + 1) ∧ A.IsFiniteStepGenerated (y' ⊞₂ z') ∧
      StepCondition (y' ⊞₂ z') (R + R' + 4 * s.tiImpl (c + 1)) ∧ d.D (y' ⊞₂ z') ≤ B + B' + s.lam ^ (3 * c + 2) ∧
      EvalGtNcardCondition (s.tiImpl (c + 1)) fun p : submoduleInProof_12 C₀ s.J =>
        dist (A.reduceFiltration p.1 (y' ⊞₂ z')) (A.reduceFiltration p.1 y' ⊞₂ A.reduceFiltration p.1 z') ≤ s.tiImpl (c + 1) ∧
        dist y' z' ≤ dist (A.reduceFiltration p.1 y') (A.reduceFiltration p.1 z') + s.tiImpl (c + 1) := by
  filter_upwards [Arithmetic.ScaleRegime.primesGtLam h₀ (c + 1) (c + 1) (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega)),
    Arithmetic.ScaleRegime.addPos_2 2 c (Arithmetic.ScaleRegime.xLeSubring (by norm_num)),
    Arithmetic.ScaleRegime.cLeLam 16 (Arithmetic.ScaleRegime.xLeSubring (by norm_num)),
    Arithmetic.ScaleRegime.cLeLam (8 * C) (Arithmetic.ScaleRegime.mulLeSubring C),
    Arithmetic.ScaleRegime.lamBound 1 (3 * c + 2) (Arithmetic.ScaleRegime.xLeSubring (by norm_num)) (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega)),
    Arithmetic.ScaleRegime.cBound 3 (Arithmetic.ScaleRegime.xLeSubring (by norm_num))] with s algebraMapGt ⟨δ₀, δ₁, δ₂⟩ hl hC hLamEqDivEqMulInv hJImpl y z R R' B B' hy hz hR hR' hB hB'
  clear hAddLeArithmetic
  have one : 1 ≤ s.lam ^ c := one_le_pow₀ (by linarith)
  obtain ⟨y', z', f, ny, nz, fin, range, height, f₀, sum, loc⟩ :=
    distBound_31 (S := 2 * s.lam ^ c) hA hy hz δ₀ (by linarith) (by linarith)
  have powLeAdd : C * (2 * s.lam ^ c) * (2 * (2 * s.lam ^ c) / s.tiImpl (c + 1)) ≤ s.lam ^ (3 * c + 2) :=
    calc _ = 8 * C * s.lam ^ (3 * c + 1) := by rw [Sc.tiImpl, inv_pow, div_inv_eq_mul]; ring
      _ ≤ s.lam * s.lam ^ (3 * c + 1) := by gcongr
      _ = _ := by ring
  have total : B + B' + s.lam ^ (3 * c + 2) ≤ s.J ^ 6 :=
    calc B + B' + s.lam ^ (3 * c + 2) ≤ 3 * s.J ^ 3 := by linarith [le_self_pow₀ (by linarith : 1 ≤ s.J) three_ne_zero]
      _ ≤ s.J ^ 3 * s.J ^ 3 := by gcongr; exact hJImpl.trans (le_self_pow₀ (by linarith) three_ne_zero)
      _ = s.J ^ 6 := by ring
  refine ⟨y', z', ny, nz, fin, range, by linarith,
    (algebraMapGt f f₀ fun T => by linarith [sum T]).mono le_rfl fun p hp => ?_⟩
  have small : 8 * (2 * s.lam ^ c) * f p.1 ≤ s.tiImpl (c + 1) ^ 2 :=
    le_trans (mul_le_mul_of_nonneg_right (by rw [pow_succ]; nlinarith) (f₀ _)) hp
  obtain ⟨sum, prod⟩ := loc p.1
  have := mul_nonneg (dist_nonneg (x := A.reduceFiltration p.1 y') (y := A.reduceFiltration p.1 z')) δ₀.le
  exact ⟨(pow_le_pow_iff_left₀ dist_nonneg δ₀.le two_ne_zero).1 (sum.trans small),
    (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 (by nlinarith)⟩
theorem _root_.Arithmetic.ScaleRegime.isRatBound (c : ℕ)
    [Arithmetic.ScaleRegime.Bd (C : ℝ)] (hAddLeArithmetic : 3 * c + 4 ≤ Arithmetic.ScaleRegime.subringInProof.be) : ∃ C' : ℕ, C' = 3 * c + 2 ∧ (∀ᶠ s : Sc in Arithmetic.ScaleRegime.subIff_2, ∀ (y z : A.M.F) (R R' B B' : ℝ), IsRat d y R B → IsRat d z R' B' →
    R ≤ s.lam ^ c → R' ≤ s.lam ^ c → B ≤ s.J ^ 3 → B' ≤ s.J ^ 3 →
    ∃ w, IsRat d w (R + R' + 1) (B + B' + s.lam ^ C') ∧ dist w (y ⊞₂ z) ≤ s.tiImpl c ∧
      EvalGtNcardCondition (s.tiImpl c) fun p : submoduleInProof_12 C₀ s.J => dist (A.reduceFiltration p.1 w) (A.reduceFiltration p.1 y ⊞₂ A.reduceFiltration p.1 z) ≤ s.tiImpl c) := by
  refine ⟨3 * c + 2, by omega, ?_⟩
  filter_upwards [Arithmetic.ScaleRegime.distBound_84 hA h₀ c (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega)),
    Arithmetic.ScaleRegime.addPos_2 9 c (Arithmetic.ScaleRegime.xLeSubring (by norm_num))] with s pair ⟨δ₀, δ₁, δ₂⟩ y z R R' B B' hy hz hR hR' hB hB'
  clear hAddLeArithmetic
  obtain ⟨y', z', ny, nz, fin, range, height, algebraMapGt⟩ := pair y z R R' B B' hy hz hR hR' hB hB'
  have isOpenMemTarget := distBound y' z' y z
  obtain ⟨isMaximalIffAlgebraMap, mean⟩ := distBound_2 (subEqOne A) (y' ⊞₂ z') (x := y ⊞₂ z)
    (by rw [L2Filtration.addIdentity, hy.mean, hz.mean, add_zero])
  refine ⟨_, (IsRat.isMaximalIffAlgebraMap hA fin range).mono (by linarith) height, by linarith,
    algebraMapGt.mono (by linarith) fun p hp => ?_⟩
  have shift := distBound_3 p.1 (y' ⊞₂ z').shiftByNegFirstMoment (y' ⊞₂ z')
  rw [L2Filtration.shiftByNegFirstMoment, L2Filtration.distIdentity_14 (subEqOne A), abs_neg, ← L2Filtration.shiftByNegFirstMoment] at shift
  linarith [hp.1, distBound_3 p.1 y' y, distBound_3 p.1 z' z,
    distBound (A.reduceFiltration p.1 y') (A.reduceFiltration p.1 z') (A.reduceFiltration p.1 y) (A.reduceFiltration p.1 z),
    dist_triangle4 (A.reduceFiltration p.1 (y' ⊞₂ z').shiftByNegFirstMoment) (A.reduceFiltration p.1 (y' ⊞₂ z')) (A.reduceFiltration p.1 y' ⊞₂ A.reduceFiltration p.1 z')
      (A.reduceFiltration p.1 y ⊞₂ A.reduceFiltration p.1 z)]
private theorem _root_.Arithmetic.ScaleRegime.bLeIsRat_4 (c : ℕ)
    [Arithmetic.ScaleRegime.Bd (C : ℝ)] (hAddLeArithmetic : 6 * c + 7 ≤ Arithmetic.ScaleRegime.subringInProof.be) : ∃ C' : ℕ, C' = 6 * c + 5 ∧ (∀ᶠ s : Sc in Arithmetic.ScaleRegime.subIff_2, ∀ (u : ℕ → A.M.F) (N : ℕ) (R B : ℝ),
    (∀ i < N, IsRat d (u i) R B) → (N : ℝ) ≤ s.lam ^ c → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 →
    ∃ w, IsRat d w (N * (R + 1)) (N * (B + s.lam ^ C')) ∧ dist w (succBoxMem u N) ≤ N * s.tiImpl (2 * c + 1) ∧
      EvalGtNcardCondition (N * s.tiImpl (2 * c + 1)) fun p : submoduleInProof_12 C₀ s.J =>
        dist (A.reduceFiltration p.1 w) (succBoxMem (fun i => A.reduceFiltration p.1 (u i)) N) ≤ N * s.tiImpl (2 * c + 1)) := by
  obtain ⟨C', hArithmetic_2, box⟩ := Arithmetic.ScaleRegime.isRatBound hA h₀ (2 * c + 1) (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega))
  refine ⟨C', by omega, ?_⟩
  filter_upwards [box,
    Arithmetic.ScaleRegime.cLeLam 2 (Arithmetic.ScaleRegime.xLeSubring (by norm_num)),
    Arithmetic.ScaleRegime.lamBound 3 c (Arithmetic.ScaleRegime.xLeSubring (by norm_num)) (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega)),
    Arithmetic.ScaleRegime.lamBound 1 C' (Arithmetic.ScaleRegime.xLeSubring (by norm_num)) (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega)),
    Arithmetic.ScaleRegime.cBound 2 (Arithmetic.ScaleRegime.xLeSubring (by norm_num))] with s box hl hc hC hJImpl u N R B hu hN hR hB
  clear hAddLeArithmetic hArithmetic_2
  have one : 1 ≤ s.lam ^ c := one_le_pow₀ (by linarith)
  have range : s.lam ^ c * (s.lam ^ c + 1) ≤ s.lam ^ (2 * c + 1) :=
    calc s.lam ^ c * (s.lam ^ c + 1) ≤ s.lam ^ c * (s.lam ^ c * s.lam) := by gcongr; nlinarith
      _ = _ := by ring
  have height : s.lam ^ c * (3 * s.J ^ 2) ≤ s.J ^ 3 :=
    calc s.lam ^ c * (3 * s.J ^ 2) = 3 * s.lam ^ c * s.J ^ 2 := by ring
      _ ≤ s.J * s.J ^ 2 := by gcongr
      _ = _ := by ring
  induction N with
  | zero =>
    refine ⟨0, by simpa using IsRat.aevalIff hA, by simp [succBoxMem], .filterCondition (by simp) fun p => ?_⟩
    simpa [succBoxMem] using iffDistEqZeroDistIdentity.1 ((resIdentity_2 (A := A) p.1 0).2.trans valueEqZero_8)
  | succ N ih =>
    have hN' : (N : ℝ) ≤ s.lam ^ c := le_trans (by simp) hN
    obtain ⟨w, rat, isOpenMemTarget, algebraMapGt⟩ := ih (fun i hi => hu i (hi.trans N.lt_succ_self)) hN'
    have hw : N * (R + 1) ≤ s.lam ^ (2 * c + 1) :=
      calc N * (R + 1) ≤ N * (s.lam ^ c + 1) := by gcongr
        _ ≤ _ := le_trans (by gcongr) range
    have hw' : N * (B + s.lam ^ C') ≤ s.J ^ 3 :=
      calc N * (B + s.lam ^ C') ≤ N * (3 * s.J ^ 2) := by gcongr; nlinarith
        _ ≤ _ := le_trans (by gcongr) height
    obtain ⟨w', matrixEqQ, valuationIff_2, hValuationIffBox⟩ := box w (u N) _ _ _ _ rat (hu N N.lt_succ_self) hw (by nlinarith) hw'
      (by nlinarith)
    simp only [succBoxMem, Nat.cast_succ]
    refine ⟨w', matrixEqQ.mono (by linarith) (by linarith), ?_, (algebraMapGt.depGt hValuationIffBox).mono (by linarith) fun p hp => ?_⟩
    · have := distBound w (u N) (succBoxMem u N) (u N)
      rw [dist_self] at this
      linarith [dist_triangle w' (w ⊞₂ u N) (succBoxMem u N ⊞₂ u N)]
    · have := distBound (A.reduceFiltration p.1 w) (A.reduceFiltration p.1 (u N)) (succBoxMem (fun i => A.reduceFiltration p.1 (u i)) N) (A.reduceFiltration p.1 (u N))
      rw [dist_self] at this
      linarith [hp.1, hp.2, dist_triangle (A.reduceFiltration p.1 w') (A.reduceFiltration p.1 w ⊞₂ A.reduceFiltration p.1 (u N))
        (succBoxMem (fun i => A.reduceFiltration p.1 (u i)) N ⊞₂ A.reduceFiltration p.1 (u N))]
theorem _root_.Arithmetic.ScaleRegime.bLeIsRat_3 (c : ℕ)
    [Arithmetic.ScaleRegime.Bd (C : ℝ)] (hAddLeArithmetic : 6 * c + 7 ≤ Arithmetic.ScaleRegime.subringInProof.be) : ∃ C' : ℕ, C' = 6 * c + 5 ∧ (∀ᶠ s : Sc in Arithmetic.ScaleRegime.subIff_2, ∀ (u : ℕ → A.M.F) (N : ℕ) (R B : ℝ), 0 < N →
    (∀ i < N, IsRat d (u i) R B) → (N : ℝ) ≤ s.lam ^ c → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 →
    ∃ w, IsRat d w (R + 1) (B + s.lam ^ C') ∧ dist w (spanToList u N) ≤ s.tiImpl c ∧
      EvalGtNcardCondition (s.tiImpl c) fun p : submoduleInProof_12 C₀ s.J => dist (A.reduceFiltration p.1 w) (spanToList (fun i => A.reduceFiltration p.1 (u i)) N) ≤ s.tiImpl c) := by
  obtain ⟨C', hArithmetic_2, sumsImpl⟩ := Arithmetic.ScaleRegime.bLeIsRat_4 hA h₀ c (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega))
  refine ⟨C', by omega, ?_⟩
  filter_upwards [sumsImpl,
    Arithmetic.ScaleRegime.lamBound_4 1 c c (Arithmetic.ScaleRegime.xLeSubring (by norm_num)),
    Arithmetic.ScaleRegime.antitoneStrictBound] with s sumsImpl small ⟨_, _, pos, anti⟩ u N R B N₀ hu hN hR hB
  clear hAddLeArithmetic hArithmetic_2
  obtain ⟨w, rat, isOpenMemTarget, algebraMapGt⟩ := sumsImpl u N R B hu hN hR hB
  have cancel : ∀ r : ℝ, (((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * (N * r) = r := fun r => by
    rw [NNReal.coe_inv, NNReal.coe_natCast, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 N₀.ne')]
  have mean : ∀ r : ℝ, r ≤ N * s.tiImpl (2 * c + 1) → (((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * r ≤ s.tiImpl c := fun r hr =>
    (mul_le_mul_of_nonneg_left hr (NNReal.coe_nonneg _)).trans ((cancel _).trans_le (anti (by omega)))
  refine ⟨(N : ℝ≥0)⁻¹ • w, by simpa only [cancel] using rat.smul hA (N : ℝ≥0)⁻¹,
    (RadialMetricAction.distIdentity _ _ _).trans_le (mean _ isOpenMemTarget), algebraMapGt.mono ?_ fun p hp => ?_⟩
  · rw [one_mul, ← two_mul] at small
    exact (mul_le_mul_of_nonneg_right hN (pos _).le).trans small
  · rw [ArithmeticGaussianGeometry.resIdentity]
    exact (RadialMetricAction.distIdentity _ _ _).trans_le (mean _ hp)
theorem _root_.Arithmetic.ScaleRegime.sumLeData (c : ℕ)
    [Arithmetic.ScaleRegime.Bd (C : ℝ)] (hAddLeArithmetic : 3 * c + 2 ≤ Arithmetic.ScaleRegime.subringInProof.be) : ∀ᶠ s : Sc in Arithmetic.ScaleRegime.subIff_2, ∀ {k : ℕ} (E : ArithmeticGaussianGeometry.SupportMonomialDataMatrixDegData A k), (E.sumR : ℝ) ≤ s.lam ^ c →
    Real.log (2 * E.H * E.sumR) ≤ s.lam ^ c → ∑ v, d.D (E.z v) ≤ s.J ^ 4 →
    EvalGtNcardCondition (s.tiImpl c) fun p : submoduleInProof_12 C₀ s.J => ∀ E' : BinaryForms.Data (A.res p.1).M k, E.ResCondition p.1 E' →
      ∀ x : ℤ × ℤ, E'.subalgebraMvPolynomial (x.1, x.2) →
      dist (A.reduceFiltration p.1 (E.ringHomBound (atTopElim x))) (E'.ringHomBound (x.1, x.2)) ≤ s.tiImpl c := by
  filter_upwards [Arithmetic.ScaleRegime.primesGtLam h₀ (c + 1) c (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega)),
    Arithmetic.ScaleRegime.cLeLam 4 (Arithmetic.ScaleRegime.xLeSubring (by norm_num)),
    Arithmetic.ScaleRegime.lamBound 4 c (Arithmetic.ScaleRegime.xLeSubring (by norm_num)) (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega)),
    Arithmetic.ScaleRegime.lamBound C (3 * c) (Arithmetic.ScaleRegime.xLeSubring_2 C) (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega)),
    Arithmetic.ScaleRegime.cBound 1 (Arithmetic.ScaleRegime.xLeSubring (by norm_num)),
    Arithmetic.ScaleRegime.antitoneStrictBound]
    with s algebraMapGt hl hc hC hJImpl ⟨_, _, pos, _⟩ k E hR differentiableOnEqExp hD
  clear hAddLeArithmetic
  obtain ⟨evalInProof_2, hEvalSum, sum, loc⟩ := hA.goodReduction E
  have C₀' := hA.nonneg
  have powLeAdd : C * E.sumR ^ 2 * Real.log (2 * E.H * E.sumR) ≤ s.J ^ 4 :=
    calc C * E.sumR ^ 2 * Real.log (2 * E.H * E.sumR) ≤ C * E.sumR ^ 2 * s.lam ^ c := by gcongr
      _ ≤ C * (s.lam ^ c) ^ 2 * s.lam ^ c := by gcongr
      _ = C * s.lam ^ (3 * c) := by ring
      _ ≤ s.J ^ 4 := hC.trans (le_self_pow₀ hJImpl four_ne_zero)
  refine (algebraMapGt evalInProof_2 hEvalSum fun T => (sum T).trans ?_).mono le_rfl fun p hp E' red x off => ?_
  · calc 2 * E.sumR * (∑ v, d.D (E.z v) + C * E.sumR ^ 2 * Real.log (2 * E.H * E.sumR))
        ≤ 2 * E.sumR * (2 * s.J ^ 4) := by gcongr; linarith
      _ = 4 * E.sumR * s.J ^ 4 := by ring
      _ ≤ s.J * s.J ^ 4 := by gcongr; linarith
      _ = s.J ^ 5 := by ring
      _ ≤ s.J ^ 6 := pow_le_pow_right₀ hJImpl (by norm_num)
  · refine (pow_le_pow_iff_left₀ dist_nonneg (pos c).le two_ne_zero).1 (((loc p.1 E' red).2 x off).trans ?_)
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (hEvalSum _)) hp
    rw [pow_succ, mul_comm]
    gcongr
end ArithmeticProofFramework.ResidueGeometry
