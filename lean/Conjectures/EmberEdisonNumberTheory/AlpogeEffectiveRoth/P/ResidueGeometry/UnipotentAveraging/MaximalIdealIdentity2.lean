module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.UnipotentAveraging.AckMembership
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.TowerStepDistances.SubmoduleBound3
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.SubHI

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.MvPolynomialReflMoveIntegerCases
open RadialMetricAction

variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {C : ℝ} {n C₀ : ℕ} (hA : NumberFieldAlgebraMapCondition d C) (h₀ : 10 ≤ C₀)
include hA h₀

theorem aevalIdentity_8 {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, KeepKeepData d n C₀ j a c → SubIffFamCondition_2 d n C₀ j a' C' := by
  obtain ⟨r, a₁, hloc⟩ := existsSubIffIsDense n h₀ (a' + 1)
  refine ⟨a₁ + a' + 2 + r, fun c => ?_⟩
  obtain ⟨C', rangeInProof_117⟩ := isRatGtDist_2 (n := n) hA h₀ r 3 c (by omega)
  refine ⟨C', fun h => ?_⟩
  filter_upwards [subIff_6, h, hloc, rangeInProof_117, isRelPrimeBind (n := n) hA h₀ 4, arithmeticSubIff_13 n h₀, arithmeticBound_2 n h₀, lamBound 1 C',
    oneLeLam_2 (a₁ + a' + 2), mulBoundInProof_7 3 (a' + 1)] with s hs h hloc rangeInProof_117 hcop hper small hJImpl one tiImpl 𝒮
  obtain ⟨l, y, hy, shadow⟩ := h 𝒮
  obtain ⟨yo, shadow⟩ := existsEpsilonMono shadow
  have hl := hs.lamStrictBound
  obtain ⟨l', ne⟩ := mDistinct (s.logHeightLeFinrank_2 n C₀ (ex n (j + 1) + 1)) (coordIndex (s.logHeightLeFinrank_2 n C₀ (ex n j + 1)) l)
  obtain ⟨B, rfl, -⟩ := jStrictBound (s.leAddLeftLamIdentityLe n C₀ _) (s.leAddLeftLamIdentityLe n C₀ _) ne
  have hXY := B.valuationIdentity_2 (s.leAddLeftLamIdentityLe n C₀ _) (s.leAddLeftLamIdentityLe n C₀ _)
  obtain ⟨hX, hY, ind⟩ := indepIff.1 hXY
  have hW : IsUniformLocal (mvPolynomialPolynomial_2 B.X (lieLeNorm B.Y)) :=
    indepEquiv hX (ind.mono (fun _ _ e => e) fun _ _ e => congrArg (fun x => (x.val : ℤ)) e)
  obtain ⟨w, hw, hSmall_7⟩ := rangeInProof_117 𝒮 B.Y _ y (fun p => yo p B.X) hY.1 hW (small _ (sumLeCard n j)) hy
  have isRelPrimeBind := hcop 𝒮 w _ _ (fun p => projFixedByStabilizer B.Y (s.matrixZMod r • yo p B.X ⊞₂ s.lamIdentity • entropyFiltration (𝒮 p).W (mvPolynomialPolynomial_2 B.X (lieLeNorm B.Y)))) hw le_rfl
    (by linarith [hs.powBoundInProof_72])
  refine ⟨B.naturalInProof_2, w, hw, ((shadow.depGt hSmall_7).depGt isRelPrimeBind).mono ?_ ?_⟩
  · linarith [hs.addBound_26 a', hs.powLePowOfLeOneInvPosLe (show a' + 1 ≤ a₁ + a' + 2 + r by omega), hs.valuePos_4 (a' + 1),
      hs.powLePowOfLeOneInvPosLe_2 (show 1 ≤ 4 by omega)]
  rintro p ⟨⟨⟨sh, mapsToIdentity, isOpenMemTarget⟩, hp₁⟩, hp₂⟩
  have weight : s.t ^ r * dist (A.reduceFiltration p.1 y) ((𝒮 p).evalEqZero_2 (yo p B.X)) ≤ s.erImpl (a₁ + a' + 2) * s.lam := by
    rw [← hs.powIdentity_20 r, mul_assoc]
    exact mul_le_mul_of_nonneg_left isOpenMemTarget (pow_pos hs.valuePos_5 r).le
  have hMulLeMulOfNonnegRightIdentity_21 := mul_le_mul_of_nonneg_right (hs.powLePowOfLeOneInvPosLe (show a₁ + a' + 2 ≤ a₁ + a' + 2 + r by omega)) hl.le
  have hMulLeMulOfNonnegRightIdentity_4 := mul_le_mul_of_nonneg_right (hs.mulBoundInProof_8 (show a₁ < a₁ + a' + 2 by omega)) hl.le
  have hMulLeMulOfNonnegRightIdentity_3 := mul_le_mul_of_nonneg_right (hs.mulBoundInProof_8 (show a' + 1 < a₁ + a' + 2 by omega)) hl.le
  have hMulEqMulNonneg_7 := mul_le_mul_of_nonneg_right (hs.addBound_26 a') hl.le
  obtain ⟨yh, mid, hyh⟩ := hloc p (𝒮 p).W (𝒮 p).T j hj (yo p) B.X B.Y (sh.mono (by linarith))
    ((hper p (𝒮 p).W (𝒮 p).T j hj _ _ sh mapsToIdentity).mono (by linarith)) hXY (by linarith [hs.oneBound_14 4])
  refine ⟨yh, mid.mono (by linarith), fun E hE => (dist_triangle _ _ _).trans (le_trans (add_le_add hp₁ ?_)
    (show _ + s.erImpl (a' + 1) * s.lam ≤ _ by linarith))⟩
  rw [LamDenseIsDenseLamData.distIdentity_8]
  exact hyh E hE

theorem castAddEqV {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, SubIffFamCondition_2 d n C₀ j a c → SubIffFamCondition_3 d n C₀ j a c → SubIffFamCondition d n C₀ j a' C' := by
  obtain ⟨a₁, hloc⟩ := polynomialIffLeLam n h₀ (a' + 1)
  refine ⟨a₁ + a' + 2, fun c => ?_⟩
  obtain ⟨C₁, prodMulDistribHprod⟩ := isRatBound hA h₀ 4
  obtain ⟨C₂, hQ⟩ := submoduleMatrixLeLam_2 (n := n) hA h₀ 5 (c + C₁ + 2) (by omega)
  refine ⟨C₂, fun h h' => ?_⟩
  filter_upwards [subIff_6, h, h', hloc, prodMulDistribHprod, hQ, arithmeticBound_2 n h₀, coordBound n h₀, arithmeticSubIff_4 n h₀,
    oneBound_58 n (C₀ := C₀) (by omega), lamBound 1 (c + 1), oneLeLam_2 (a₁ + a' + 2), mulBoundInProof_7 1 (a' + 1)]
    with s hs h h' hloc prodMulDistribHprod hQ small mulEqCard hat base hJImpl one tiImpl 𝒮
  set δ := s.erImpl (a₁ + a' + 2) * s.lam
  obtain ⟨l, y, hy, shadow⟩ := h 𝒮
  obtain ⟨yh, shadow⟩ := existsEpsilonMono shadow
  have hl := hs.lamStrictBound
  have hq := s.leAddLeftLamIdentityLe n C₀ (ex n (j + 1) + 1)
  obtain ⟨l', ne⟩ := mDistinct (s.logHeightLeFinrank_2 n C₀ 1) (coordIndex (s.logHeightLeFinrank_2 n C₀ (ex n (j + 1) + 1)) l)
  obtain ⟨B, rfl, -⟩ := jStrictBound hq (s.leAddLeftLamIdentityLe n C₀ _) ne
  obtain ⟨G, hG, lift⟩ := h' 𝒮 (lieLeNorm B.Y) (mulEqCard 1 B.naturalInProof_2 le_rfl)
    fun ω => (qBound _ ω).trans (by exact_mod_cast prodLeDegree base (oneBound_19 n j))
  have hPowLeG_3 := hG.smul hA s.lamIdentity
  rw [hs.lamIdentity, ← pow_succ'] at hPowLeG_3
  have range : 4 * (s.lam * (s.t + 1)) ≤ s.lam ^ 4 := by
    have : s.lam * (s.t + 1) ≤ s.lam * s.t ^ 2 := by gcongr; linarith [hs.mulLePow_10, hs.t]
    linarith [hs.lamBound_10, hs.derivIdealSheafIterate_pow_le (show 2 ≤ 4 by omega), hs.oneLeLam 2]
  have hc := hs.derivIdealSheafIterate_pow_le (show c ≤ c + 1 by omega)
  obtain ⟨z, hz, -, hRedEqVerts⟩ := prodMulDistribHprod y _ _ _ _ _ hy hPowLeG_3 le_rfl (by linarith [hs.oneLeLam 4])
    (by linarith [hs.powBoundInProof_52]) (by linarith [hs.powBoundInProof_52])
  have height : s.lam ^ c + s.lam ^ (c + 1) + s.lam ^ C₁ ≤ s.lam ^ (c + C₁ + 2) := by
    linarith [hs.lamBound_7 (show c + 1 < c + C₁ + 2 by omega), hs.lamBound_7 (show C₁ < c + C₁ + 2 by omega),
      hs.oneLeLam (c + C₁ + 2)]
  have hValueNonposSubmoduleMatrix : ∀ p, ∃ valueNonpos : (𝒮 p).W.M.F, IsFixedByStabilizer (pairVariables B.X B.Y) valueNonpos ∧ (SubmoduleSubmoduleConditionCondition (𝒮 p).T j δ (yh p) →
      (∀ E₁ E₂, FilterPrimesPrimesCondition s E₁ (lieLeNorm B.X) → FilterPrimesPrimesCondition s E₂ (lieLeNorm B.Y) →
        dist valueNonpos (yh p E₁ ⊞₂ s.lamIdentity • (𝒮 p).T.G j E₂) ≤ 4 * δ + 1) ∧
      (δ ≤ s.erImpl a₁ * s.lam → radius (polynomialIff (countableAlgebraicNumbers (toNNRealSubmodule_3 s.subringMembership s.lam) B valueNonpos)) ≤ s.erImpl a₁ * s.lam →
        radius (polynomialIff (projFixedByStabilizer B.submoduleZMod_5 (countableAlgebraicNumbers (toNNRealSubmodule_3 s.subringMembership s.lam) B valueNonpos))) ≤ s.erImpl a₁ * s.lam → ∀ E, FilterPrimesPrimesCondition s E (lieLeNorm B.submoduleZMod_5) →
        dist (projFixedByStabilizer B.submoduleZMod_5 (countableAlgebraicNumbers (toNNRealSubmodule_3 s.subringMembership s.lam) B valueNonpos)) ((𝒮 p).T.q j E) ≤ s.erImpl (a' + 1) * s.lam)) := fun p => by
    by_cases mid : SubmoduleSubmoduleConditionCondition (𝒮 p).T j δ (yh p)
    · exact (hloc p (𝒮 p).W (𝒮 p).T j hj B δ _ mid).imp fun _ h => ⟨h.1, fun _ => h.2⟩
    · exact ⟨0, submoduleMatrix_12 _, fun h => absurd h mid⟩
  choose valueNonpos fix hzo using hValueNonposSubmoduleMatrix
  obtain ⟨w, hw, -, -, hSmall_7⟩ := hQ 𝒮 B z _ valueNonpos hq (s.leAddLeftLamIdentityLe n C₀ _) (small _ (sumLeCard n _)) (small _ (by omega))
    (hz.mono le_rfl height)
    (by linarith [hs.lamBound_7 (show 4 < 5 by omega), hs.oneLeLam 4]) fix
  refine ⟨B.naturalInProof_3, w, hw, EvalGtNcardCondition.mono (((shadow.depGt lift).depGt hRedEqVerts).depGt hSmall_7) ?_ ?_⟩
  · linarith [hs.addBound_26 a', hs.powLePowOfLeOneInvPosLe (show a' + 1 ≤ a₁ + a' + 2 by omega), hs.valuePos_4 (a' + 1),
      hs.powLePowOfLeOneInvPosLe_2 (show 1 ≤ 4 by omega)]
  rintro p ⟨⟨⟨⟨mid, isOpenMemTarget⟩, lift⟩, hp₁⟩, hp₂, hp₃, hp₄⟩ E hE
  obtain ⟨close, last⟩ := hzo p mid
  obtain ⟨E₁, hCoeffMemExpBound⟩ := hat _ B.naturalInProof_3 (Nat.le_add_left 1 _) p
  obtain ⟨E₂, monicInProof_35⟩ := hat 1 B.naturalInProof_2 le_rfl p
  have hz₀ : dist (A.reduceFiltration p.1 z) ((𝒮 p).evalEqZero_2 (valueNonpos p)) ≤ 8 * δ := by
    have h₁ := close E₁ E₂ hCoeffMemExpBound monicInProof_35
    rw [← (𝒮 p).distIdentity_8, LamDenseIsDenseLamData.coneIdentityMatrixEq, LamDenseIsDenseLamData.isometryDistEqEq, dist_comm] at h₁
    have h₂ := distBound (A.reduceFiltration p.1 y) (A.reduceFiltration p.1 (s.lamIdentity • G)) ((𝒮 p).evalEqZero_2 (yh p E₁))
      (s.lamIdentity • (𝒮 p).evalEqZero_2 ((𝒮 p).T.G j E₂))
    rw [ArithmeticGaussianGeometry.resIdentity, RadialMetricAction.distIdentity, hs.lamIdentity, ← ArithmeticGaussianGeometry.resIdentity] at h₂
    have h₃ := mul_le_mul_of_nonneg_left (lift E₂ monicInProof_35) hl.le
    linarith [isOpenMemTarget E₁ hCoeffMemExpBound, hs.oneBound_14 4, dist_triangle4 (A.reduceFiltration p.1 z) (A.reduceFiltration p.1 y ⊞₂ A.reduceFiltration p.1 (s.lamIdentity • G))
      ((𝒮 p).evalEqZero_2 (yh p E₁) ⊞₂ s.lamIdentity • (𝒮 p).evalEqZero_2 ((𝒮 p).T.G j E₂)) ((𝒮 p).evalEqZero_2 (valueNonpos p))]
  have hMulLeMulOfNonnegRightIdentity_4 := mul_le_mul_of_nonneg_right (hs.mulBoundInProof_8 (show a₁ < a₁ + a' + 2 by omega)) hl.le
  have hMulLeMulOfNonnegRightIdentity_3 := mul_le_mul_of_nonneg_right (hs.mulBoundInProof_8 (show a' + 1 < a₁ + a' + 2 by omega)) hl.le
  have hMulEqMulNonneg_7 := mul_le_mul_of_nonneg_right (hs.addBound_26 a') hl.le
  have := last (by linarith) (by linarith) (by linarith) _ (hE.locInProof (locInProof_13 (coordInProof_3 hq _).1) (B.g 6))
  rw [← ((𝒮 p).T.hLtInProof_2 j hj).eqv _ _ hE.1, ← (𝒮 p).distIdentity_8, LamDenseIsDenseLamData.appMapTopEq] at this
  rw [← dist_smul (B.g 6)]
  exact (dist_triangle _ _ _).trans ((add_le_add hp₂ this).trans (by linarith))

theorem maximalIdealIdentity_2 {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, SubIffFamCondition d n C₀ j a c → SubIffFamCondition_3 d n C₀ (j + 1) a' C' := by
  obtain ⟨r, hloc⟩ := distLeLam_4 n h₀ (a' + 1)
  refine ⟨a' + 1 + r, fun c => ?_⟩
  obtain ⟨C', rangeInProof_117⟩ := isRatGtDist_2 (n := n) hA h₀ r 5 c (by omega)
  refine ⟨C', fun h => ?_⟩
  filter_upwards [subIff_6, h, hloc, rangeInProof_117, arithmeticSubIff_3 (n := n) hA h₀ 1, arithmeticBound_2 n h₀, oneBound_15 n,
    oneLeLam_2 (a' + 1), mulBoundInProof_7 2 (a' + 1)] with s hs h hloc rangeInProof_117 hSupIdentity small hG one tiImpl 𝒮 V mulEqCard hV
  obtain ⟨l, y, hy, lift⟩ := h 𝒮
  have hl := hs.lamStrictBound
  have hq := s.leAddLeftLamIdentityLe n C₀ (ex n (j + 1) + 1)
  obtain ⟨I, hI⟩ := mulEqCard.1
  obtain ⟨g, l', indepFunGt, move⟩ := locEqCoord (s.logHeightLeFinrank_2 n C₀ (ex n (j + 1) + 1)) l I
  have lift' := lift.g (fun p => ((𝒮 p).T.hLtInProof_2 j hj).eqv) (locInProof_13 (coordInProof_3 hq l).1) g
  rw [show moveVar g (lieLeNorm (coordVar _ l)) = lieLeNorm (coordVar _ l') from congrArg lieLeNorm move] at lift'
  have hX := coordInProof_3 hq l'
  have ind := indepInProof (dependsOnCoord _ l') hI (Finset.disjoint_singleton_left.2 indepFunGt)
  choose E₀ distInProof_12 last using fun p => hloc p (𝒮 p).W (𝒮 p).T j hj _ V hX ind mulEqCard hV
  obtain ⟨w, hw, hSmall_7⟩ := rangeInProof_117 𝒮 V _ _ (fun p => (𝒮 p).T.q j (E₀ p)) mulEqCard.1 (indepEquiv hX ind) (small _ (sumLeCard n _))
    (hy.g hA g)
  have hGLeLamIdentity : s.lamIdentity ≠ 0 := fun e => hl.ne' (by rw [← hs.lamIdentity, e, NNReal.coe_zero])
  have leRfl_3 : RedAlgebraMapMapAlgebraMapOnFunData 𝒮 (2 * s.erImpl (a' + 1)) (5 * s.erImpl (a' + 1)) (s.lamIdentity⁻¹ • w) (fun p => (𝒮 p).T.G (j + 1)) V := by
    refine EvalGtNcardCondition.mono (EvalGtNcardCondition.depGt lift' hSmall_7) (by linarith [hs.powLePowOfLeOneInvPosLe (show a' + 1 ≤ a' + 1 + r by omega)]) ?_
    rintro p ⟨hp₁, hp₂⟩ E hE
    have weight : s.t ^ r * dist (A.reduceFiltration p.1 (g • y)) ((𝒮 p).evalEqZero_2 ((𝒮 p).T.q j (E₀ p))) ≤ s.erImpl (a' + 1) * s.lam := by
      rw [← hs.powIdentity_20 r, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hp₁ _ (distInProof_12 p)) (pow_pos hs.valuePos_5 r).le
    have h₁ := last p E hE
    rw [← (𝒮 p).distIdentity_8, LamDenseIsDenseLamData.isometryDistEqEq] at h₁
    have h₂ := (dist_triangle _ _ _).trans (add_le_add hp₂ h₁)
    have h₃ := RadialMetricAction.distIdentity s.lamIdentity (A.reduceFiltration p.1 (s.lamIdentity⁻¹ • w)) ((𝒮 p).evalEqZero_2 ((𝒮 p).T.G (j + 1) E))
    rw [ArithmeticGaussianGeometry.resIdentity, smul_smul, mul_inv_cancel₀ hGLeLamIdentity, one_smul, hs.lamIdentity, ← ArithmeticGaussianGeometry.resIdentity] at h₃
    exact le_of_mul_le_mul_left (h₃.ge.trans (by linarith)) hl
  have subfieldIdentity_2 := hs.mulLeOne_2 a'.succ_pos
  obtain ⟨G, hShadow, submoduleExpIdentity_7⟩ := hSupIdentity 𝒮 _ _ _ _ _ _ V (fun p E hE => ⟨((𝒮 p).T.hPowEqMul _ hj E hE).2,
    hG (𝒮 p).T _ hj E hE, (((𝒮 p).T.eqvReflSubmoduleMatrix _ hj).isCentered E hE).eNNRealLeBall⟩) mulEqCard (by linarith) (by linarith)
    (hw.smul hA s.lamIdentity⁻¹) leRfl_3
  refine ⟨G, hShadow.mono le_rfl ?_, submoduleExpIdentity_7.mono ?_ ?_⟩
  · rw [NNReal.coe_inv, hs.lamIdentity]
    exact mul_le_of_le_one_left (pow_pos hl _).le (inv_le_one_of_one_le₀ hs.logBound_2)
  all_goals linarith [hs.addBound_26 a', hs.valuePos_4 (a' + 1), hs.valuePos_21 1]

end ArithmeticProofFramework.ResidueGeometry.MvPolynomialReflMoveIntegerCases
