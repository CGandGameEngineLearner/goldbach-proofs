module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ScaleRegimes.SubIffFamCondition
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ScaleRegimes.DerivIdealSheafIteratePowLe
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.SubHI

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.MvPolynomialReflMoveIntegerCases
open RadialMetricAction

variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {C : ℝ} {n C₀ : ℕ}

namespace toAffinePoint_2
variable {s : Sc} (h : toAffinePoint_2 s)
include h
theorem lamIdentity : (s.lamIdentity : ℝ) = s.lam := Real.coe_toNNReal _ h.lamStrictBound.le
theorem matrixZMod (r : ℕ) : (s.matrixZMod r : ℝ) = s.t ^ r := Real.coe_toNNReal _ (pow_pos h.valuePos_5 r).le
theorem arithmeticPos : 0 < s.subringMembership ∧ s.subringMembership ≤ 1 := ⟨h.valuePos_4 2, h.powLePowOfLeOneInvPosLe (Nat.zero_le 2)⟩
theorem arithmeticLeLam : (hiN s.subringMembership s.lam : ℝ) ≤ 2 * s.lam := by
  have := h.arithmeticPos
  have := h.lamStrictBound
  rw [hiN, hiEnd, Real.coe_toNNReal _ (by nlinarith)]
  nlinarith
theorem expBound_2 : windowMass s.subringMembership ≤ s.subringMembership := by
  obtain ⟨h₀, h₁⟩ := h.arithmeticPos
  refine (Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))).trans ?_
  rw [sub_le_iff_le_add, div_le_iff₀ (by linarith)]
  nlinarith
end toAffinePoint_2

def MatrixDerivationCondition (s : Sc) (q : ℕ) : Prop := 400 * Real.log q ≤ s.t ^ 2
theorem arithmeticBound_2 (n : ℕ) (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in subIff_2, ∀ k ≤ 2 * n + 51, MatrixDerivationCondition s (s.logHeightLeFinrank_2 n C₀ k) :=
  logBound_62 n (by omega) _
theorem sumLeCard (n j : ℕ) : ex n j + 1 ≤ 2 * n + 51 := by unfold ex; omega
theorem oneBound_19 (n j : ℕ) : 1 ≤ ex n j := by unfold ex; omega
theorem prodLeDegree {s : Sc} (h : 1 ≤ s.algebraMapIdentity n C₀) {k k' : ℕ} (hk : k ≤ k') : s.logHeightLeFinrank_2 n C₀ k ≤ s.logHeightLeFinrank_2 n C₀ k' :=
  Nat.add_le_add_right (Nat.pow_le_pow_right h hk) 2
theorem coordBound (n : ℕ) (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in subIff_2, ∀ k l, 1 ≤ k →
    MatrixPosCardBitsData s n C₀ (lieLeNorm (coordVar (s.logHeightLeFinrank_2 n C₀ k) l)) := by
  filter_upwards [arithmeticSubIff n (C₀ := C₀) (by omega), oneBound_58 n (C₀ := C₀) (by omega)] with s elimSym_2 hb k l hk
  refine elimSym_2 _ _ (le_trans ?_ (prodLeDegree hb hk)) (coordInProof_3 (s.leAddLeftLamIdentityLe n C₀ k) l)
  simp [Sc.logHeightLeFinrank_2]
theorem arithmeticSubIff_4 (n : ℕ) (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in subIff_2, ∀ k l, 1 ≤ k → ∀ p : submoduleInProof_12 C₀ s.J,
    ∃ E : MixedSampleSpace → ZMod ((p.1 : ℕ) ^ n), FilterPrimesPrimesCondition s E (lieLeNorm (coordVar (s.logHeightLeFinrank_2 n C₀ k) l)) := by
  filter_upwards [coordBound n h₀, MatrixPosCardBitsData.hat] with s elimSym_2 hat k l hk using hat (elimSym_2 k l hk)
theorem oneBound_15 (n : ℕ) : ∀ᶠ s : Sc in subIff_2, ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p}
    (T : TowerConstantsImpl W n s.lam s.subringMembership), ∀ j ≤ n, ∀ E, IsUniformLocal E → radius (T.G j E) ≤ 1 := by
  filter_upwards [subIff_6, powBoundInProof_19 n 0 0] with s hs hn p _ _ W T j hj E hE
  rw [← sq_le_one_iff₀ (valueNonneg _), (T.hPowEqMul j hj E hE).1]
  have hj' : (j : ℝ) ≤ n := by exact_mod_cast hj
  calc (j : ℝ) * windowMass s.subringMembership ≤ j * s.erImpl 2 := mul_le_mul_of_nonneg_left hs.expBound_2 (Nat.cast_nonneg _)
    _ ≤ n * s.erImpl 1 := mul_le_mul hj' (hs.powLePowOfLeOneInvPosLe one_le_two) (hs.valuePos_4 _).le (Nat.cast_nonneg _)
    _ ≤ 1 := by simpa [Sc.erImpl] using hn

section Cone
variable {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X]
omit [IsCompleteCAT0 X] in
theorem distBound_15 (x y : X) : radius x ≤ radius y + dist x y := (dist_triangle x y 0).trans_eq (add_comm _ _)
theorem spanLeCard (x y : X) : radius (x ⊞₂ y) ≤ radius x + radius y := by simpa [radius] using distBound x y 0 0
variable [MulAction mixedRenamingGroup X] [IsIsometricSMul mixedRenamingGroup X] [SMulCommClass mixedRenamingGroup ℝ≥0 X]
theorem submoduleMatrix_11 {Γ : Type} (Z : MixedSampleSpace → Γ) (u : X) : IsFixedByStabilizer Z (projFixedByStabilizer Z u) := (projIdentity (submoduleMatrixIsClosed Z).1 (submoduleMatrixIsClosed Z).2 u).1
theorem submoduleMatrix_12 {Γ : Type} (Z : MixedSampleSpace → Γ) : IsFixedByStabilizer Z (0 : X) := fun g _ => valueEqZero_4 g
end Cone

variable (hA : NumberFieldAlgebraMapCondition d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem dLeIsRat (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in subIff_2, ∀ {q : ℕ} [NeZero q] (W : MixedSampleSpace → ZMod q) (u : A.M.F) (R D : ℝ),
    IsUniformLocal W → MatrixDerivationCondition s q → IsRat d u R D → R ≤ s.lam ^ c → D ≤ s.J →
    ∃ v, IsRat d v (R + s.lam * s.t ^ 2 + 1) (D + s.lam ^ C') ∧ radius v ≤ radius u + s.lam * s.t / 20 + 2 ∧
      EvalGtNcardCondition (s.tiImpl 1) fun p : submoduleInProof_12 C₀ s.J => dist (A.reduceFiltration p.1 v) (A.reduceFiltration p.1 u ⊞₂ s.lamIdentity • entropyFiltration (A.res p.1) W) ≤ 2 := by
  obtain ⟨C₁, hF⟩ := isRatBound_2 hA 1
  obtain ⟨C₂, prodMulDistribHprod⟩ := isRatBound hA h₀ (c + 2)
  refine ⟨C₁ + C₂ + 2, ?_⟩
  filter_upwards [subIff_6, hF, prodMulDistribHprod, lamBound 1 (C₁ + 1)] with s hs hF prodMulDistribHprod hJImpl q _ W u R D hW hq hu hR hD
  have hH : 400 * H W ≤ s.t ^ 2 := by rwa [hW.H, ZMod.card]
  obtain ⟨F, hValueNonneg_176, hDifferentiableAt⟩ := hF W hW.1 (by linarith [valueNonneg_20 W])
  have hOutDistinct := hValueNonneg_176.smul hA s.lamIdentity
  rw [hs.lamIdentity, ← pow_succ'] at hOutDistinct
  have hl := hs.lamStrictBound
  have ht := hs.valuePos_5
  obtain ⟨v, hvImpl, isOpenMemTarget, red⟩ := prodMulDistribHprod u _ _ _ _ _ hu hOutDistinct (hR.trans (hs.derivIdealSheafIterate_pow_le (by omega)))
    (by linarith [hs.lamBound_10, hs.derivIdealSheafIterate_pow_le (show 2 ≤ c + 2 by omega), show 0 < s.lam * s.t ^ 2 by positivity])
    (hD.trans (hs.powBoundInProof_52)) (by linarith [hs.powBoundInProof_52])
  refine ⟨v, hvImpl.mono le_rfl ?_, ?_, red.mono (hs.powLePowOfLeOneInvPosLe_2 (by omega)) fun p hp => ?_⟩
  · linarith [hs.lamBound_8 (show C₁ + 1 < C₁ + C₂ + 2 by omega) (show C₂ < C₁ + C₂ + 2 by omega)]
  · have hFW : radius (entropyFiltration A.toGaussianGeometry W) ≤ s.t / 20 :=
      abs_le_of_sq_le_sq' (by rw [radius_sq_entropyFiltration_eq_entropy hW.1]; linarith) (by positivity) |>.2
    have hLamIdentityEqBy : radius (s.lamIdentity • F) ≤ s.lam * (s.t / 20 + s.tiImpl 1) := by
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

theorem isRatGtDist_2 (r k c : ℕ) (hk : 1 ≤ k) : ∃ C' : ℕ, ∀ᶠ s : Sc in subIff_2, ∀ (𝒮 : FamImpl A n C₀ s) {Γ : Type} (Z : MixedSampleSpace → Γ)
    {q : ℕ} [NeZero q] (W : MixedSampleSpace → ZMod q) (y : A.M.F) (yo : ∀ p, (𝒮 p).W.M.F), Loc Z → IsUniformLocal W → MatrixDerivationCondition s q →
    IsRat d y (s.lam ^ k) (s.lam ^ c) → ∃ w, IsRat d w (s.lam ^ (k + 1)) (s.lam ^ C') ∧ EvalGtNcardCondition (2 * s.tiImpl 1) fun p =>
      dist (A.reduceFiltration p.1 w) ((𝒮 p).evalEqZero_2 (projFixedByStabilizer Z (s.matrixZMod r • yo p ⊞₂ s.lamIdentity • entropyFiltration (𝒮 p).W W))) ≤
        s.t ^ r * dist (A.reduceFiltration p.1 y) ((𝒮 p).evalEqZero_2 (yo p)) + 3 := by
  obtain ⟨C₁, prodMulDistribHprod⟩ := dLeIsRat hA h₀ (k + 1)
  obtain ⟨C₂, hproj⟩ := bLeIsRat (n := n) hA h₀ (k + 1)
  refine ⟨c + C₁ + C₂ + 2, ?_⟩
  filter_upwards [subIff_6, prodMulDistribHprod, hproj, aevalIdentity_9 4 r, lamBound 1 (c + C₁ + 2)]
    with s hs prodMulDistribHprod hproj hr hJImpl 𝒮 Γ Z q _ W y yo hZImpl hW hq hy
  have aevalInProof_88 := hy.smul hA (s.matrixZMod r)
  rw [hs.matrixZMod] at aevalInProof_88
  have weight : ∀ m, 4 * (s.t ^ r * s.lam ^ m) ≤ s.lam ^ (m + 1) := fun m => by
    rw [pow_succ', ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hr (pow_pos hs.lamStrictBound m).le
  have hrange : s.t ^ r * s.lam ^ k + s.lam * s.t ^ 2 + 1 + 1 ≤ s.lam ^ (k + 1) := by
    linarith [weight k, hs.lamBound_10, hs.derivIdealSheafIterate_pow_le (show 2 ≤ k + 1 by omega), hs.lamBound_7 (show 0 < k + 1 by omega),
      pow_zero s.lam]
  have hFinrankIdentity : s.t ^ r * s.lam ^ c + s.lam ^ C₁ ≤ s.lam ^ (c + C₁ + 1) := by
    linarith [weight c, hs.derivIdealSheafIterate_pow_le (show c + 1 ≤ c + C₁ + 1 by omega), hs.lamBound_7 (show C₁ < c + C₁ + 1 by omega),
      hs.oneLeLam (c + C₁ + 1)]
  have hJ' : s.lam ^ (c + C₁ + 1) ≤ s.J := by linarith [hs.derivIdealSheafIterate_pow_le (show c + C₁ + 1 ≤ c + C₁ + 2 by omega)]
  have hlt : 0 < s.lam * s.t ^ 2 := mul_pos hs.lamStrictBound (pow_pos hs.valuePos_5 2)
  obtain ⟨v, hvImpl, -, hLam_23⟩ := prodMulDistribHprod W _ _ _ hW hq aevalInProof_88 (by linarith) (by linarith [hs.oneLeLam C₁])
  obtain ⟨w, hw, -, hSmall_7⟩ := hproj 𝒮 Z v _ _ (fun p => s.matrixZMod r • yo p ⊞₂ s.lamIdentity • entropyFiltration (𝒮 p).W W) hZImpl hvImpl (by linarith)
    (by linarith [hs.powBoundInProof_72])
  refine ⟨w, hw.mono hrange ?_, (hLam_23.depGt hSmall_7).mono ?_ fun p hp => ?_⟩
  · exact (add_le_add_left hFinrankIdentity _).trans (hs.lamBound_8 (by omega) (by omega))
  · linarith [hs.powLePowOfLeOneInvPosLe_2 (show 1 ≤ k + 1 by omega)]
  · have := distBound (A.reduceFiltration p.1 (s.matrixZMod r • y)) (s.lamIdentity • entropyFiltration (A.res p.1) W) (s.matrixZMod r • (𝒮 p).evalEqZero_2 (yo p))
      (s.lamIdentity • entropyFiltration (A.res p.1) W)
    rw [dist_self, ArithmeticGaussianGeometry.resIdentity, RadialMetricAction.distIdentity, hs.matrixZMod, ← ArithmeticGaussianGeometry.resIdentity] at this
    have hMvPolynomialEqK : (𝒮 p).evalEqZero_2 (s.matrixZMod r • yo p ⊞₂ s.lamIdentity • entropyFiltration (𝒮 p).W W) =
        s.matrixZMod r • (𝒮 p).evalEqZero_2 (yo p) ⊞₂ s.lamIdentity • entropyFiltration (A.res p.1) W := by
      rw [LamDenseIsDenseLamData.coneIdentityMatrixEq, LamDenseIsDenseLamData.isometryDistEqEq, LamDenseIsDenseLamData.isometryDistEqEq, LamDenseIsDenseLamData.rangeStepEq _ hW.1]
    have h₂ := hp.2
    rw [hMvPolynomialEqK] at h₂
    linarith [hp.1, hs.oneBound_14 (k + 1), dist_triangle (A.reduceFiltration p.1 v)
      (A.reduceFiltration p.1 (s.matrixZMod r • y) ⊞₂ s.lamIdentity • entropyFiltration (A.res p.1) W) (s.matrixZMod r • (𝒮 p).evalEqZero_2 (yo p) ⊞₂ s.lamIdentity • entropyFiltration (A.res p.1) W)]

end ArithmeticProofFramework.ResidueGeometry.MvPolynomialReflMoveIntegerCases
