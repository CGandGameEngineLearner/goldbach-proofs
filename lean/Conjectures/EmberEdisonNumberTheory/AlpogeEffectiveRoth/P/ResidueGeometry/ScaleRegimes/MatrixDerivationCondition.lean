import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ScaleRegimes.SubIffFamCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ScaleRegimes.DerivIdealSheafIteratePowLe
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.SubHI
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ScaleRegimes.SitesLam2
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ScaleRegimes.DerivIdealSheafIteratePowLe2
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ScaleRegimes.SubIffFamCondition2
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.MatrixDerivationCondition

section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.MvPolynomialReflMoveIntegerCases
variable [Arithmetic.ScaleRegime.subringInProof]
open RadialMetricAction
variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {C : ℝ} {n C₀ : ℕ}
namespace toAffinePoint_2
variable {s : Sc} (h : Arithmetic.ScaleRegime.toAffinePoint_2 s)
include h
theorem _root_.Arithmetic.ScaleRegime.toAffinePoint_2.lamIdentity : (s.lamIdentity : ℝ) = s.lam := Real.coe_toNNReal _ h.lamStrictBound.le
theorem _root_.Arithmetic.ScaleRegime.toAffinePoint_2.arithmeticPos : 0 < (Arithmetic.ScaleRegime.subringMembership s) ∧ (Arithmetic.ScaleRegime.subringMembership s) ≤ 1 := ⟨h.valuePos_4 2, h.powLePowOfLeOneInvPosLe (Nat.zero_le 2)⟩
theorem _root_.Arithmetic.ScaleRegime.toAffinePoint_2.expBound_2 : windowMass (Arithmetic.ScaleRegime.subringMembership s) ≤ (Arithmetic.ScaleRegime.subringMembership s) := by
  obtain ⟨h₀, h₁⟩ := h.arithmeticPos
  refine (Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))).trans ?_
  rw [sub_le_iff_le_add, div_le_iff₀ (by linarith)]
  nlinarith
end toAffinePoint_2
def _root_.Arithmetic.ScaleRegime.MatrixDerivationCondition (s : Sc) (q : ℕ) : Prop := 400 * Real.log q ≤ (Arithmetic.ScaleRegime.sumIffAeval s) ^ 2
theorem _root_.Arithmetic.ScaleRegime.coordBound (n : ℕ) (h₀ : 10 ≤ C₀)
    [Arithmetic.ScaleRegime.Bd (n : ℝ)] : ∀ᶠ s : Sc in Arithmetic.ScaleRegime.subIff_2, ∀ k l, 1 ≤ k →
    MatrixPosCardBitsData s n C₀ (lieLeNorm (coordVar (s.logHeightLeFinrank_2 n C₀ k) l)) := by
  filter_upwards [Arithmetic.ScaleRegime.arithmeticSubIff n (C₀ := C₀) (by omega),
    Arithmetic.ScaleRegime.oneBound_31 n (C₀ := C₀) (by omega)] with s elimSym_2 hb k l hk
  refine elimSym_2 _ _ (le_trans ?_ (prodLeDegree hb hk)) (coordInProof_3 (s.leAddLeftLamIdentityLe n C₀ k) l)
  simp [Sc.logHeightLeFinrank_2]
theorem _root_.Arithmetic.ScaleRegime.oneBound_15 (n : ℕ)
    [Arithmetic.ScaleRegime.Bd (n : ℝ)] : ∀ᶠ s : Sc in Arithmetic.ScaleRegime.subIff_2, ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p}
    (T : TowerConstantsImpl W n s.lam (Arithmetic.ScaleRegime.subringMembership s)), ∀ j ≤ n, ∀ E, IsUniformLocal E → radius (T.G j E) ≤ 1 := by
  filter_upwards [Arithmetic.ScaleRegime.subIff_6,
    Arithmetic.ScaleRegime.powBoundInProof_19 n 0 0 (Arithmetic.ScaleRegime.xLeSubring_2 (n : ℝ))] with s hs hn p _ _ W T j hj E hE
  rw [← sq_le_one_iff₀ (valueNonneg _), (T.hPowEqMul j hj E hE).1]
  have hj' : (j : ℝ) ≤ n := by exact_mod_cast hj
  calc (j : ℝ) * windowMass (Arithmetic.ScaleRegime.subringMembership s) ≤ j * (Arithmetic.ScaleRegime.erImpl s) 2 := mul_le_mul_of_nonneg_left hs.expBound_2 (Nat.cast_nonneg _)
    _ ≤ n * (Arithmetic.ScaleRegime.erImpl s) 1 := mul_le_mul hj' (hs.powLePowOfLeOneInvPosLe one_le_two) (hs.valuePos_4 _).le (Nat.cast_nonneg _)
    _ ≤ 1 := by simpa [Arithmetic.ScaleRegime.erImpl] using hn
variable (hA : NumberFieldAlgebraMapCondition d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem _root_.Arithmetic.ScaleRegime.dLeIsRat (c : ℕ)
    [Arithmetic.ScaleRegime.Bd (C : ℝ)] (hAddLeArithmetic : 3 * c + 10 ≤ Arithmetic.ScaleRegime.subringInProof.be) : ∃ C' : ℕ, C' = 3 * c + 11 ∧ (∀ᶠ s : Sc in Arithmetic.ScaleRegime.subIff_2, ∀ {q : ℕ} [NeZero q] (W : MixedSampleSpace → ZMod q) (u : A.M.F) (R D : ℝ),
    IsUniformLocal W → Arithmetic.ScaleRegime.MatrixDerivationCondition s q → IsRat d u R D → R ≤ s.lam ^ c → D ≤ s.J →
    ∃ v, IsRat d v (R + s.lam * (Arithmetic.ScaleRegime.sumIffAeval s) ^ 2 + 1) (D + s.lam ^ C') ∧ radius v ≤ radius u + s.lam * (Arithmetic.ScaleRegime.sumIffAeval s) / 20 + 2 ∧
      EvalGtNcardCondition (s.tiImpl 1) fun p : submoduleInProof_12 C₀ s.J => dist (A.reduceFiltration p.1 v) (A.reduceFiltration p.1 u ⊞₂ s.lamIdentity • entropyFiltration (A.res p.1) W) ≤ 2) := by
  obtain ⟨C₁, hArithmetic_2, hF⟩ := Arithmetic.ScaleRegime.isRatBound_2 hA 1 (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega))
  obtain ⟨C₂, hArithmeticLogBound, prodMulDistribHprod⟩ := Arithmetic.ScaleRegime.isRatBound hA h₀ (c + 2) (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega))
  refine ⟨C₁ + C₂ + 2, by omega, ?_⟩
  filter_upwards [Arithmetic.ScaleRegime.subIff_6,
    hF,
    prodMulDistribHprod,
    Arithmetic.ScaleRegime.lamBound 1 (C₁ + 1) (Arithmetic.ScaleRegime.xLeSubring (by norm_num)) (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega))] with s hs hF prodMulDistribHprod hJImpl q _ W u R D hW hq hu hR hD
  clear hAddLeArithmetic hArithmetic_2 hArithmeticLogBound
  have hH : 400 * H W ≤ (Arithmetic.ScaleRegime.sumIffAeval s) ^ 2 := by rwa [hW.H, ZMod.card]
  obtain ⟨F, hValueNonneg_176, hDifferentiableAt⟩ := hF W hW.1 (by linarith [valueNonneg_20 W])
  have hOutDistinct := hValueNonneg_176.smul hA s.lamIdentity
  rw [hs.lamIdentity, ← pow_succ'] at hOutDistinct
  have hl := hs.lamStrictBound
  have ht := hs.valuePos_5
  obtain ⟨v, hvImpl, isOpenMemTarget, red⟩ := prodMulDistribHprod u _ _ _ _ _ hu hOutDistinct (hR.trans (hs.derivIdealSheafIterate_pow_le (by omega)))
    (by linarith [hs.lamBound_10, hs.derivIdealSheafIterate_pow_le (show 2 ≤ c + 2 by omega), show 0 < s.lam * (Arithmetic.ScaleRegime.sumIffAeval s) ^ 2 by positivity])
    (hD.trans (hs.powBoundInProof_52)) (by linarith [hs.powBoundInProof_52])
  refine ⟨v, hvImpl.mono le_rfl ?_, ?_, red.mono (hs.powLePowOfLeOneInvPosLe_2 (by omega)) fun p hp => ?_⟩
  · linarith [hs.lamBound_8 (show C₁ + 1 < C₁ + C₂ + 2 by omega) (show C₂ < C₁ + C₂ + 2 by omega)]
  · have hFW : radius (entropyFiltration A.toGaussianGeometry W) ≤ (Arithmetic.ScaleRegime.sumIffAeval s) / 20 :=
      abs_le_of_sq_le_sq' (by rw [radius_sq_entropyFiltration_eq_entropy hW.1]; linarith) (by positivity) |>.2
    have hLamIdentityEqBy : radius (s.lamIdentity • F) ≤ s.lam * ((Arithmetic.ScaleRegime.sumIffAeval s) / 20 + s.tiImpl 1) := by
      rw [valuationIdentity_3, hs.lamIdentity]
      gcongr
      linarith [distBound_15 F (entropyFiltration A.toGaussianGeometry W)]
    linarith [distBound_15 v (u ⊞₂ s.lamIdentity • F), spanLeCard u (s.lamIdentity • F), hs.oneBound_14 (c + 2), hs.lamEqOne]
  · have hred : dist (A.reduceFiltration p.1 (s.lamIdentity • F)) (s.lamIdentity • entropyFiltration (A.res p.1) W) ≤ 1 := by
      rw [ArithmeticGaussianGeometry.resIdentity, RadialMetricAction.distIdentity, hs.lamIdentity, ← resIdentity_4 p.1 hW.1, ← hs.lamEqOne]
      gcongr
      exact (distBound_3 p.1 _ _).trans hDifferentiableAt
    have := distBound (A.reduceFiltration p.1 u) (A.reduceFiltration p.1 (s.lamIdentity • F)) (A.reduceFiltration p.1 u) (s.lamIdentity • entropyFiltration (A.res p.1) W)
    rw [dist_self] at this
    linarith [dist_triangle (A.reduceFiltration p.1 v) (A.reduceFiltration p.1 u ⊞₂ A.reduceFiltration p.1 (s.lamIdentity • F))
      (A.reduceFiltration p.1 u ⊞₂ s.lamIdentity • entropyFiltration (A.res p.1) W), hs.oneBound_14 (c + 2)]
end ArithmeticProofFramework.ResidueGeometry.MvPolynomialReflMoveIntegerCases
