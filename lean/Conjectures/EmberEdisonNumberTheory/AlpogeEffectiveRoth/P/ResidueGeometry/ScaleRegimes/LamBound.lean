import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ResidueApproximation.NameIsRat
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.EquivariantRules.BinEntropyLogCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ScaleRegimes.DerivIdealSheafIteratePowLe
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.EquivariantRules.LocLeAdd
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.SubHI

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.DenseGeometryEstimates
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction
open Arithmetic.ScaleRegime (subringInProof sumIffAeval subringMembership erImpl valuationIdentity_5)

section Order
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {Γ : Type} [Fintype Γ] [AddCommGroup Γ]

private theorem mulGt_30 {δ : ℝ} {x y : (MixedSampleSpace → Γ) → W.M.F} (h : DistSubmoduleCondition δ x y) (c : ℝ≥0) :
    DistSubmoduleCondition (c * δ) (fun E => c • x E) fun E => c • y E := fun E E' hE => by
  rw [← boxIdentity, ← boxIdentity, RadialMetricAction.distIdentity]
  exact mul_le_mul_of_nonneg_left (h E E' hE) c.2

private theorem arithmeticInProof_175 {δ δ' : ℝ} {x y : (MixedSampleSpace → Γ) → W.M.F} (h : DistSubmoduleCondition δ x y) (hδ : δ ≤ δ') : DistSubmoduleCondition δ' x y :=
  fun E E' hE => (h E E' hE).trans hδ

omit [AddCommGroup Γ] in
private theorem eqvSmulEqvGt {x : (MixedSampleSpace → Γ) → W.M.F} (hx : IsCenteredEquivariant x) (c : ℝ≥0) : IsCenteredEquivariant fun E => c • x E :=
  ⟨ShareDistSmulTheory.eqvSmul hx.eqv c, fun E hE => (hx.isCentered E hE).smul c⟩

variable [NeZero p] [W.IsDense]

private theorem hEInProof_2 (hT : PrimeNeZeroCondition_26) {b : ℝ} {x y z : (MixedSampleSpace → Γ) → W.M.F} (hx : Eqv x) (hy : IsCenteredEquivariant y)
    (hz : Eqv z) (h : Le x y) (h' : DistSubmoduleCondition b y z) : DistSubmoduleCondition (2 * b) x z :=
  iffHEIndepIff.2 fun E' hEImpl => by
    simpa using hT hx hy (hz.aevalEqU hEImpl) (valuationIffComap.1 h) (iffHEIndepIff.1 h' E' hEImpl)

private theorem hEInProof (hT : PrimeNeZeroCondition_26) {b : ℝ} {x y z : (MixedSampleSpace → Γ) → W.M.F} (hx : Eqv x) (hy : IsCenteredEquivariant y)
    (hz : Eqv z) (h : DistSubmoduleCondition b x y) (h' : Le y z) : DistSubmoduleCondition (2 * b) x z :=
  iffHEIndepIff.2 fun E' hEImpl => by
    simpa using hT hx hy (hz.aevalEqU hEImpl) h (iffHEIndepIff.1 (valuationIffComap.1 h') E' hEImpl)

omit [NeZero p] in
private theorem logBound_243 {x : (MixedSampleSpace → Γ) → W.M.F} {R : ℝ≥0} (hR : 0 < R) (hx : IsCenteredEquivariant x)
    (h : Le x fun E => R • entropyFiltration W E) {E : MixedSampleSpace → Γ} (hE : IsUniformLocal E) :
    radius (x E) ≤ R * √(Real.log (Fintype.card Γ)) := by
  have h' : Le (fun E => R⁻¹ • x E) (entropyFiltration W) := by
    simpa [smul_smul, inv_mul_cancel₀ hR.ne'] using h.smul R⁻¹
  have key := ShareDistSmulTheory.logBound_37 (eqvSmulEqvGt hx R⁻¹) h' hE
  rw [valuationIdentity_3] at key
  have hR' : (0 : ℝ) < R := hR
  calc radius (x E) = R * (((R⁻¹ : ℝ≥0) : ℝ) * radius (x E)) := by push_cast; field_simp
    _ ≤ _ := by gcongr
end Order

section UltrafilterTendstoAtTopRepData
variable [subringInProof] {n a : ℕ} {s : Sc}

private theorem lamBound_14 (h : NatAbsMinCondition n a s) :
    (10 : ℝ) ^ 6 ≤ sumIffAeval s ∧ (2 : ℝ) ^ n ≤ s.J ∧ sumIffAeval s ^ 2 ≤ s.lam ∧ 1 ≤ s.lam ∧ s.lam ^ 530 ≤ s.J ∧
      sumIffAeval s ^ ((12 * a + 12) * (n + 1) + 9) ≤ s.lam := by
  obtain ⟨hT, halImpl, hbe, -⟩ := h.ok
  have ht : (10 : ℝ) ^ 6 ≤ sumIffAeval s := (Arithmetic.ScaleRegime.xLeSubring le_rfl).trans hT
  have ht1Impl : 1 ≤ sumIffAeval s := le_trans (by norm_num) ht
  have hE : sumIffAeval s ^ ((12 * a + 12) * (n + 1) + 9) ≤ s.lam :=
    (pow_le_pow_right₀ ht1Impl h.exponent).trans halImpl
  have hl1Impl : 1 ≤ s.lam := (one_le_pow₀ ht1Impl).trans hE
  have hLamEqDivEqMulInv : s.lam ^ 530 ≤ s.J := (pow_le_pow_right₀ hl1Impl subringInProof.hBeBound).trans hbe
  have hl : s.lam ≤ s.lam ^ 530 := le_self_pow₀ hl1Impl (by norm_num)
  have hbaseExponent : 12 * (n + 1) ≤ (12 * a + 12) * (n + 1) + 9 :=
    (Nat.mul_le_mul_right (n + 1) (show 12 ≤ 12 * a + 12 by omega)).trans (by omega)
  have hsqExponent : 2 ≤ (12 * a + 12) * (n + 1) + 9 :=
    (show 2 ≤ 12 * (n + 1) by omega).trans hbaseExponent
  have hnExponent : n ≤ (12 * a + 12) * (n + 1) + 9 :=
    (show n ≤ 12 * (n + 1) by omega).trans hbaseExponent
  refine ⟨ht, ?_, (pow_le_pow_right₀ ht1Impl hsqExponent).trans hE, hl1Impl, hLamEqDivEqMulInv, hE⟩
  calc (2 : ℝ) ^ n ≤ sumIffAeval s ^ n := pow_le_pow_left₀ (by norm_num) (by linarith) n
    _ ≤ sumIffAeval s ^ ((12 * a + 12) * (n + 1) + 9) := pow_le_pow_right₀ ht1Impl hnExponent
    _ ≤ s.J := hE.trans (hl.trans hLamEqDivEqMulInv)

private theorem lamBoundLeSelfPow (h : NatAbsMinCondition n a s) {q : ℕ} [NeZero q] {X : MixedSampleSpace → ZMod q} (hX : IsUniformLocal X)
    (hq : s.logHeightLeFinrank_2 n 10 1 ≤ q) : MatrixPosCardBitsData s n 10 (lieLeNorm X) := by
  obtain ⟨-, hZModIdentity_9, -, hl1Impl, hLamEqDivEqMulInv, -⟩ := lamBound_14 h
  have hJImpl : 1 ≤ s.J := hl1Impl.trans ((le_self_pow₀ hl1Impl (by norm_num)).trans hLamEqDivEqMulInv)
  refine ⟨hX.1.comp fun x => (x.val : ℤ), fun p => ?_⟩
  have : NeZero ((p.1 : ℕ) ^ n) := ⟨(pow_pos p.1.2.pos n).ne'⟩
  have hbase : s.J ^ (10 * n + 60) ≤ (q : ℝ) := by
    have h1 : (s.logHeightLeFinrank_2 n 10 1 : ℝ) ≤ q := by exact_mod_cast hq
    refine le_trans ?_ h1
    simp only [Sc.logHeightLeFinrank_2, Sc.algebraMapIdentity, pow_one]
    push_cast
    have := Nat.le_ceil (s.J ^ ((n + 4) * 10 + 20))
    rw [show (n + 4) * 10 + 20 = 10 * n + 60 by ring] at this ⊢
    linarith
  have hp : ((p.1 : ℕ) : ℝ) ≤ 2 * s.J ^ 10 := p.2.2
  have hpn : (((p.1 : ℕ) ^ n : ℕ) : ℝ) * s.J ^ 5 ≤ q := by
    push_cast
    calc ((p.1 : ℕ) : ℝ) ^ n * s.J ^ 5 ≤ (2 * s.J ^ 10) ^ n * s.J ^ 5 := by gcongr
      _ = 2 ^ n * s.J ^ (10 * n + 5) := by ring
      _ ≤ s.J * s.J ^ (10 * n + 5) := by gcongr
      _ = s.J ^ (10 * n + 6) := by ring
      _ ≤ s.J ^ (10 * n + 60) := pow_le_pow_right₀ hJImpl (by omega)
      _ ≤ q := hbase
  have hm : (p.1 : ℕ) ^ n ≤ q := by
    have : (((p.1 : ℕ) ^ n : ℕ) : ℝ) ≤ q :=
      (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ hJImpl)).trans hpn
    exact_mod_cast this
  obtain ⟨E, hE, -, hτ⟩ := AbsSubLeExpectEqSumDivCardTheory.subgroupEquivEqApp hm hX (AbsSubLeExpectEqSumDivCardTheory.indepGt hX.1)
  refine ⟨E, hE, ?_⟩
  have hrs : submoduleInProof_2 ((p.1 : ℕ) ^ n) (lieLeNorm X) = fun ω => ((X ω).val : ZMod ((p.1 : ℕ) ^ n)) :=
    funext fun ω => by simp [submoduleInProof_2, lieLeNorm]
  rw [hrs]
  refine hτ.trans ?_
  have hq0Impl : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have isCMCondition_4 : (0 : ℝ) < s.J ^ 5 := by positivity
  rw [div_le_iff₀ hq0Impl, inv_pow]
  have key : (((p.1 : ℕ) ^ n : ℕ) : ℝ) ≤ q / s.J ^ 5 := by rw [le_div_iff₀ isCMCondition_4]; exact hpn
  have hquot : (q : ℝ) / s.J ^ 5 ≤ 2 * (s.J ^ 5)⁻¹ * q := by
    rw [div_eq_inv_mul, mul_assoc]
    exact le_mul_of_one_le_left (mul_nonneg (inv_nonneg.mpr isCMCondition_4.le) hq0Impl.le) (by norm_num)
  simpa only [inv_pow] using key.trans hquot
end UltrafilterTendstoAtTopRepData

section NumberFieldLogHeightCondition

private theorem sqrtLeV {x c : ℝ} (hc : 0 ≤ c) (h : x ≤ c ^ 2) : √x ≤ c :=
  (Real.sqrt_le_sqrt h).trans (Real.sqrt_sq hc).le

private theorem addLePow_12 {P Θ ε ρ t l J σ e d : ℝ} (ht : 10 ^ 6 ≤ t) (hρ : 1 ≤ ρ) (hΘ : 202 * ρ ≤ Θ)
    (hε : 0 < ε) (h6Impl : t ^ 6 ≤ ε ^ 3 * l) (algebraMapInProof_146 : 0 ≤ σ) (hσ1 : σ ≤ 1) (hPowEqMul_4 : σ ^ 2 = t * ε) (hP : 1 ≤ P)
    (hl : 40 * ρ * P * t ^ 2 ≤ l) (hJImpl : l ^ 530 ≤ J) (he : e = P * ε * l) (hd : d = P * σ * l) :
    30 ≤ e ∧ 3 * (6 * P * l * t ^ 2) ≤ l ^ 2 ∧ 3 * (3 * P * l ^ 255) ≤ J ∧
    ρ * (6 * (6 * P * l * t ^ 2) + 4 * l * t ^ 2) ≤ l ^ 2 ∧
    ρ * (6 * (3 * P * l ^ 255) + 2 * l ^ 255) ≤ J ∧
    ρ * (6 * (6 * P * l * t ^ 2) + 4 * l * t ^ 2) + l * t ^ 2 + 2 ≤ 6 * (P * Θ) * l * t ^ 2 ∧
    ρ * (6 * (3 * P * l ^ 255) + 2 * l ^ 255) + l ^ 138 ≤ 3 * (P * Θ) * l ^ 255 ∧
    9 * P * ε + 9 * P * ε + (2 * (9 * P * ε) + l⁻¹ ^ 1) + (2 * (9 * P * ε) + l⁻¹ ^ 1 + 3 * l⁻¹ ^ 1) ≤
      9 * (P * Θ) * ε ∧
    2 * (9 * P * ε) + l⁻¹ ^ 1 + 2 * l⁻¹ ^ 1 ≤ 9 * (P * Θ) * ε ∧
    2 * (ρ * (6 * d + 2 * √(20 * l * t * (19 * e)))) + 2 * ρ * (12 * e) + 1 + 1 ≤ P * Θ * σ * l ∧
    2 * (ρ * (6 * d + 2 * √(20 * l * t * (19 * e)) + 2 * (12 * e)) + 1 +
      2 * √(6 * ρ * l * t * (ρ * (7 * e) + 2 * ρ * (12 * e) + 5))) ≤ P * Θ * σ * l ∧
    ρ * (7 * e) + 2 * ρ * (12 * e) + 5 ≤ 2 * (P * Θ * ε * l) ∧
    ρ * (7 * e) + 2 * ρ * (12 * e) + 4 ≤ P * Θ * ε * l := by
  have ht1Impl : 1 ≤ t := le_trans (by norm_num) ht
  have ht2Impl : 1 ≤ t ^ 2 := one_le_pow₀ ht1Impl
  have hP0 : 0 ≤ P := by linarith
  have kInProof : 0 ≤ ρ := by linarith
  have hFrameIdentity_4 : 0 ≤ Θ := by linarith
  have hLtOfLeOfLtIdentity : t * ε ≤ 1 := by rw [← hPowEqMul_4]; nlinarith
  have hSubMemPow : ε ≤ 1 := by nlinarith
  have hPowLePowIffLeftIdentity_2 : ε ≤ σ := (pow_le_pow_iff_left₀ hε.le algebraMapInProof_146 two_ne_zero).1 (by rw [hPowEqMul_4]; nlinarith)
  have hEvalGtElim : P * t ^ 2 ≤ ρ * P * t ^ 2 := by
    linarith [mul_le_mul_of_nonneg_right hρ (by positivity : 0 ≤ P * t ^ 2)]
  have hPowEqLeMulOfOneLeRight_2 : ρ * P ≤ ρ * P * t ^ 2 := le_mul_of_one_le_right (by positivity) ht2Impl
  have hA : 1 ≤ ρ * P := one_le_mul_of_one_le_of_one_le hρ hP
  have hl1Impl : 1 ≤ l := by linarith
  have hAlgebraMapNeZero : 0 ≤ l := by linarith
  have hPowEqMinLeRight : ε ^ 3 ≤ ε := by
    have : ε ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have hPresheafIdentity : t ^ 6 ≤ ε * l := h6Impl.trans (mul_le_mul_of_nonneg_right hPowEqMinLeRight hAlgebraMapNeZero)
  have hPowEqLeTrans_17 : 10 ^ 6 ≤ t ^ 6 := le_trans ht (le_self_pow₀ ht1Impl (by norm_num))
  have hMulEqLeMulOfOneLeLeft_13 : ε * l ≤ P * (ε * l) := le_mul_of_one_le_left (by linarith) hP
  subst he hd
  have hMulIdentity_25 : 30 ≤ P * ε * l := by linarith
  have hed : P * ε * l ≤ P * σ * l := by gcongr
  have hMulIdentity_120 : 30 ≤ P * σ * l := hMulIdentity_25.trans hed
  have hPadicValNatIdentity : l * t * (P * ε * l) ≤ (P * σ * l) ^ 2 := by
    have logHeightInProof_11 : P ≤ P ^ 2 := by nlinarith
    have : l * t * (P * ε * l) = P * (σ ^ 2 * l ^ 2) := by rw [hPowEqMul_4]; ring
    rw [this]
    linarith [mul_le_mul_of_nonneg_right logHeightInProof_11 (by positivity : 0 ≤ σ ^ 2 * l ^ 2)]
  have hlt : 30 * (l * t) ≤ (P * σ * l) ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left hMulIdentity_25 (by positivity : 0 ≤ l * t)]
  have hs1 : √(20 * l * t * (19 * (P * ε * l))) ≤ 20 * (P * σ * l) :=
    sqrtLeV (by positivity) (by linarith [sq_nonneg (P * σ * l)])
  have hs2Impl : √(6 * ρ * l * t * (ρ * (7 * (P * ε * l)) + 2 * ρ * (12 * (P * ε * l)) + 5)) ≤
      14 * (ρ * (P * σ * l)) := by
    refine sqrtLeV (by positivity) ?_
    have e1 : 6 * ρ * l * t * (ρ * (7 * (P * ε * l)) + 2 * ρ * (12 * (P * ε * l)) + 5) =
        186 * (ρ ^ 2 * (l * t * (P * ε * l))) + ρ * (30 * (l * t)) := by ring
    rw [e1]
    have f1 := mul_le_mul_of_nonneg_left hPadicValNatIdentity (sq_nonneg ρ)
    have f2 := mul_le_mul_of_nonneg_left hlt kInProof
    have f3Impl : ρ * (P * σ * l) ^ 2 ≤ ρ ^ 2 * (P * σ * l) ^ 2 := by
      have : ρ ≤ ρ ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
    linarith [mul_nonneg (sq_nonneg ρ) (sq_nonneg (P * σ * l))]
  have hNatDegreeStrictBound_2 : P * σ * l ≤ ρ * (P * σ * l) := le_mul_of_one_le_left (by positivity) hρ
  have hErrEqMulLeMulOfNonnegRight : ρ * (P * ε * l) ≤ ρ * (P * σ * l) := mul_le_mul_of_nonneg_left hed kInProof
  have hMulEqLeMulOfOneLeLeft_11 : 30 ≤ ρ * (P * ε * l) := hMulIdentity_25.trans (le_mul_of_one_le_left (by positivity) hρ)
  have hMulLeMulOfNonnegRightIdentity_6 := mul_le_mul_of_nonneg_right hΘ (by positivity : 0 ≤ P * σ * l)
  have hHasStrictFDerivAtEqCongrFderiv := mul_le_mul_of_nonneg_right hΘ (by positivity : 0 ≤ P * ε * l)
  have hMulLeMulOfNonnegLeftIdentity_22 := mul_le_mul_of_nonneg_left hs1 kInProof
  have hinv : l⁻¹ ^ 1 ≤ P * ε := by
    rw [pow_one, inv_le_iff_one_le_mul₀ (by linarith)]
    linarith
  have hPε : 0 ≤ P * ε := by positivity
  have hMulEqLeMulOfOneLeLeft_12 : P * ε ≤ ρ * (P * ε) := le_mul_of_one_le_left hPε hρ
  have hX := mul_le_mul_of_nonneg_left hP (by positivity : 0 ≤ ρ * (l * t ^ 2))
  have hY := mul_le_mul_of_nonneg_left hP (by positivity : 0 ≤ ρ * l ^ 255)
  have hlt2 : 1 ≤ l * t ^ 2 := one_le_mul_of_one_le_of_one_le hl1Impl ht2Impl
  have hPowEqOneLePow_44 : 1 ≤ l ^ 255 := one_le_pow₀ hl1Impl
  have hPowEqPowLePowRight_70 : l ^ 138 ≤ l ^ 255 := pow_le_pow_right₀ hl1Impl (by norm_num)
  have hPowEqBy_131 : l * l ^ 255 ≤ J := by
    calc l * l ^ 255 = l ^ 256 := by ring
      _ ≤ l ^ 530 := pow_le_pow_right₀ hl1Impl (by norm_num)
      _ ≤ J := hJImpl
  have hPowIdentity_178 : 0 ≤ ρ * P * t ^ 2 := by positivity
  have hPowEqLeMulOfOneLeRight_4 : P ≤ P * t ^ 2 := le_mul_of_one_le_right hP0 ht2Impl
  have memComplSingletonIff_4 : 18 * P * t ^ 2 ≤ l := by linarith
  have memComplSingletonIff : 20 * (ρ * P) ≤ l := by linarith
  have h9Impl : 9 * P ≤ l := by linarith
  have hMulLeMulOfNonnegRightIdentity_18 := mul_le_mul_of_nonneg_right memComplSingletonIff_4 hAlgebraMapNeZero
  have hOrderBound := mul_le_mul_of_nonneg_right hl hAlgebraMapNeZero
  have hMulLeMulOfNonnegRightIdentity_20 := mul_le_mul_of_nonneg_right memComplSingletonIff (by positivity : 0 ≤ l ^ 255)
  have hMulLeMulOfNonnegRightIdentity_19 := mul_le_mul_of_nonneg_right h9Impl (by positivity : 0 ≤ l ^ 255)
  have modInProof := mul_le_mul_of_nonneg_right hA (by positivity : 0 ≤ l * t ^ 2)
  have hMatrixEqRhs := mul_le_mul_of_nonneg_right hA (by positivity : 0 ≤ l ^ 255)
  have hSqrtBound_6 := mul_le_mul_of_nonneg_right hΘ (by positivity : 0 ≤ P * (l * t ^ 2))
  have hMulLeMulOfNonnegRightIdentity_17 := mul_le_mul_of_nonneg_right hΘ (by positivity : 0 ≤ P * l ^ 255)
  have hMulLeMulOfNonnegRightIdentity_22 := mul_le_mul_of_nonneg_right hΘ hPε
  refine ⟨hMulIdentity_25, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith, by linarith⟩
end NumberFieldLogHeightCondition

private theorem qBound_6 {q : ℕ} [NeZero q] (X : MixedSampleSpace → ZMod q) (ω : MixedSampleSpace) : |(lieLeNorm X ω : ℝ)| ≤ q := by
  simp only [lieLeNorm]
  push_cast
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast (ZMod.val_lt _).le

theorem lamBound_25 (resInProof_18 : SubringSubmoduleCondition) (resInProof_19 : SubringBMembershipCondition) (lamInProof_102 : SubringArithmeticCondition_8)
    (nameInProof : SubringArithmeticCondition_4) (lamInProof_107 : PrimeNeZeroCondition_37) (lamInProof_109 : PrimeNeZeroCondition_42) (lamInProof_108 : PrimeNeZeroCondition_31)
    (lamInProof_103 : PrimeNeZeroCondition_10) (lamInProof_105 : PrimeNeZeroCondition_26) (lamInProof_106 : PrimeNeZeroCondition_23)
    (nameInProof_4 : PrimeNeZeroCondition_12) (nameInProof_5 : PrimeNeZeroCondition_13) (lamInProof_104 : PrimeNeZeroCondition_46) : SubringArithmeticCondition_3 := by
  intro _ A d C n a s _ _ _ 𝒮 T hA hadm k j hkj hjn h1 h0
  obtain ⟨y, isAlgebraicInProof_148, toExtInProof_19, hyL⟩ := h1
  obtain ⟨y', hLam_22, hLam_25, hLam_20⟩ := h0
  have EmptyCarrier := resInProof_18 hadm
  obtain ⟨algebraMapInProof_148, hLam_29, h6Impl, hsq, -, -, hAlgOfSizeEqBy_4, differentiableOnEqExp⟩ := resInProof_19 hadm
  obtain ⟨ht, -, hLamBound_11, hl1Impl, hLamEqDivEqMulInv, hexpImpl⟩ := lamBound_14 hadm
  have ht1Impl : 1 ≤ sumIffAeval s := le_trans (by norm_num) ht
  have ht0Impl : 0 ≤ sumIffAeval s := by linarith
  have hBMembershipIdentity : (1 : ℝ) ≤ bMembership n a s := by exact_mod_cast algebraMapInProof_148
  have hε : 0 < inlEqOne n a s := pow_pos (inv_pos.2 (by linarith)) _
  have hOneStrictBound_2 : 1 ≤ mvPolynomialInProof_4 a s := by linarith
  have algebraMapInProof_146 := Real.sqrt_nonneg (sumIffAeval s * inlEqOne n a s)
  have hσ1 : √(sumIffAeval s * inlEqOne n a s) ≤ 1 :=
    (le_mul_of_one_le_left algebraMapInProof_146 (one_le_pow₀ hOneStrictBound_2)).trans_eq hsq
  have hPowEqMul_4 : √(sumIffAeval s * inlEqOne n a s) ^ 2 = sumIffAeval s * inlEqOne n a s := Real.sq_sqrt (by positivity)
  have hGLeLamIdentity : (s.lamIdentity : ℝ) = s.lam := Real.coe_toNNReal _ (by linarith)
  have hn : (n : ℝ) ≤ sumIffAeval s := (Arithmetic.ScaleRegime.xLeSubring_2 (n : ℝ)).trans hadm.ok.1
  have hbig : 40 * (bMembership n a s : ℝ) * mvPolynomialInProof_4 a s ^ k * sumIffAeval s ^ 2 ≤ s.lam := by
    have valuationInProof_90 : (bMembership n a s : ℝ) = 8 * n * sumIffAeval s ^ (2 * a) := Real.coe_toNNReal _ (by positivity)
    have hk : mvPolynomialInProof_4 a s ^ k ≤ sumIffAeval s ^ ((2 * a + 2) * n) := by
      rw [mvPolynomialInProof_4, ← pow_mul]
      exact pow_le_pow_right₀ ht1Impl (Nat.mul_le_mul_left _ (by omega))
    have hPowEqLeTrans_54 : (320 : ℝ) ≤ sumIffAeval s ^ 3 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) ht 3)
    rw [valuationInProof_90]
    calc 40 * (8 * n * sumIffAeval s ^ (2 * a)) * mvPolynomialInProof_4 a s ^ k * sumIffAeval s ^ 2
        ≤ 40 * (8 * sumIffAeval s * sumIffAeval s ^ (2 * a)) * sumIffAeval s ^ ((2 * a + 2) * n) * sumIffAeval s ^ 2 := by gcongr
      _ = 320 * sumIffAeval s ^ (2 * a + (2 * a + 2) * n + 3) := by ring
      _ ≤ sumIffAeval s ^ 3 * sumIffAeval s ^ (2 * a + (2 * a + 2) * n + 3) := by gcongr
      _ = sumIffAeval s ^ (2 * a + (2 * a + 2) * n + 6) := by ring
      _ ≤ sumIffAeval s ^ ((12 * a + 12) * (n + 1) + 9) := by
        apply pow_le_pow_right₀ ht1Impl
        nlinarith only [Nat.zero_le (a * n)]
      _ ≤ s.lam := hexpImpl
  obtain ⟨n1, n2Impl, toNNRealSubmodule, powBoundInProof_3, addLePow, mulLePow_4, coreInProof_4, hMulEqLeTrans, hDepthEqBy, hMulIdentityEqAckMonoRight, hPowBoundCore, hNeInProof_7, hP1Distinct⟩ :=
    addLePow_12 (e := mvPolynomialInProof_4 a s ^ k * inlEqOne n a s * s.lam) (d := mvPolynomialInProof_4 a s ^ k * √(sumIffAeval s * inlEqOne n a s) * s.lam) ht hBMembershipIdentity
      hLam_29 hε h6Impl algebraMapInProof_146 hσ1 hPowEqMul_4 (one_le_pow₀ hOneStrictBound_2) hbig hLamEqDivEqMulInv rfl rfl
  rw [← show s.tiImpl 1 = s.lam⁻¹ ^ 1 from rfl] at hMulEqLeTrans hDepthEqBy
  set θ := toNNRealSubmodule_3 (subringMembershipBMembership n a s) s.lamIdentity with eNNRealOfReal_14
  have h7 : ∀ p : submoduleInProof_12 10 s.J, 7 ≤ (p.1 : ℕ) := fun p => (EmptyCarrier p).1.idealLeOne
  choose y₄ lamInProof_117 using fun p => lamInProof_107 (W := (𝒮 p).W) θ (h7 p) (isAlgebraicInProof_148 p) (hLam_22 p)
  have hθ : (θ : ℝ) ≤ 2 * s.lam := by
    have hη : 0 ≤ subringMembershipBMembership n a s := add_nonneg (by unfold subringMembership; positivity) (by positivity)
    rw [eNNRealOfReal_14, toNNRealSubmodule_3, Real.coe_toNNReal', hGLeLamIdentity]
    have hm : s.lam * (2 - subringMembershipBMembership n a s / 2) ≤ s.lam * 2 :=
      mul_le_mul_of_nonneg_left (by linarith only [hη]) (zero_le_one.trans hl1Impl)
    rw [mul_comm s.lam 2] at hm
    exact max_le hm (mul_nonneg (by norm_num) (zero_le_one.trans hl1Impl))
  have hLam_12 : ∀ {i i' : ℕ}, i ≤ i' → s.logHeightLeFinrank_2 n 10 i ≤ s.logHeightLeFinrank_2 n 10 i' := fun h => by
    have hb : 1 ≤ s.algebraMapIdentity n 10 := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by
      have : (1 : ℝ) ≤ s.J := hl1Impl.trans ((le_self_pow₀ hl1Impl (by norm_num)).trans hLamEqDivEqMulInv)
      positivity)).ne'
    exact Nat.add_le_add_right (Nat.pow_le_pow_right hb h) 2
  have hPowEqLeTrans_40 := s.leAddLeftLamIdentityLe n 10 1
  have hAddIdentity_92 := s.leAddLeftLamIdentityLe n 10 (2 * n + 50 - k)
  have : NeZero (s.logHeightLeFinrank_2 n 10 1) := ⟨by omega⟩
  have : NeZero (s.logHeightLeFinrank_2 n 10 (2 * n + 50 - k)) := ⟨by omega⟩
  obtain ⟨B, -, -⟩ := jStrictBound hAddIdentity_92 hPowEqLeTrans_40 (naturalInProof_3 := 0) (naturalInProof_2 := 1) fun h => Nat.zero_ne_one (congrArg Prod.snd h)
  have hX : IsUniformLocal B.X := MvPolynomialReflMoveIntegerCases.coordInProof_3 hAddIdentity_92 B.naturalInProof_3
  have hY : IsUniformLocal B.Y := MvPolynomialReflMoveIntegerCases.coordInProof_3 hPowEqLeTrans_40 B.naturalInProof_2
  have hPowEqPowMul : IsUniformLocal B.submoduleZMod_5 := hX.locInProof _
  have h1K : s.logHeightLeFinrank_2 n 10 1 ≤ s.logHeightLeFinrank_2 n 10 (2 * n + 50 - k) := hLam_12 (by omega)
  obtain ⟨u1, hQBound_7, hQBound_8⟩ := hyL (lieLeNorm B.X) (lamBoundLeSelfPow hadm hX h1K) (qBound_6 B.X)
  obtain ⟨u0, hToSubringIdentity_2, hLeRfl_2⟩ := hLam_20 (lieLeNorm B.Y) (lamBoundLeSelfPow hadm hY le_rfl)
    fun ω => (qBound_6 B.Y ω).trans (by exact_mod_cast hLam_12 (by omega))
  obtain ⟨u, b, hu, hSubmoduleMatrixEqFix_3, hbMImpl⟩ := lamInProof_102 (𝒮 := 𝒮) (k := 2 * n + 50 - k) (j := j) B (θ := θ) (y := y) (y₄ := y₄)
    (y' := y') hA hadm (by omega) (by omega) hjn hθ hQBound_7 hToSubringIdentity_2 n2Impl toNNRealSubmodule n1 (fun p => ⟨isAlgebraicInProof_148 p, hLam_22 p⟩) lamInProof_117 hQBound_8 hLeRfl_2
  have hJ1 : (1 : ℝ) ≤ s.J := hl1Impl.trans ((le_self_pow₀ hl1Impl (by norm_num)).trans hLamEqDivEqMulInv)
  have hj1 : j + 1 ≤ n := hjn
  have hK' : 2 * n + 49 - k + 1 = 2 * n + 50 - k := by omega
  have hpn : ∀ p : submoduleInProof_12 10 s.J, ((p.1 : ℕ) : ℝ) ^ n ≤ 2 * (s.logHeightLeFinrank_2 n 10 (2 * n + 49 - k) : ℝ) := fun p =>
    (EmptyCarrier p).2.2.2.trans (by
      have : (s.logHeightLeFinrank_2 n 10 1 : ℝ) ≤ s.logHeightLeFinrank_2 n 10 (2 * n + 49 - k) := by exact_mod_cast hLam_12 (by omega)
      linarith only [this, (by positivity : (0 : ℝ) ≤ s.logHeightLeFinrank_2 n 10 1)])
  have hsize : ∀ p : submoduleInProof_12 10 s.J, 2 * ((p.1 : ℕ) : ℝ) ^ (j + 1) ≤ 2 * (s.logHeightLeFinrank_2 n 10 (2 * n + 49 - k) : ℝ) ∧
      2 * (s.logHeightLeFinrank_2 n 10 (2 * n + 49 - k) : ℝ) * s.J ^ 5 ≤ (s.logHeightLeFinrank_2 n 10 (2 * n + 50 - k) : ℕ) ∧
      Real.log (s.logHeightLeFinrank_2 n 10 (2 * n + 50 - k) : ℕ) ≤ s.J := fun p => by
    have hp1 : (1 : ℝ) ≤ (p.1 : ℕ) := by exact_mod_cast (p.1.2.one_lt).le
    refine ⟨?_, ?_, ?_⟩
    · have := (EmptyCarrier p).2.2.2
      have h2 : ((p.1 : ℕ) : ℝ) ^ (j + 1) ≤ ((p.1 : ℕ) : ℝ) ^ n := pow_le_pow_right₀ hp1 hj1
      have h3 : (s.logHeightLeFinrank_2 n 10 1 : ℝ) ≤ s.logHeightLeFinrank_2 n 10 (2 * n + 49 - k) := by exact_mod_cast hLam_12 (by omega)
      linarith only [this, h2, h3]
    · have := hAlgOfSizeEqBy_4 (2 * n + 49 - k)
      rw [hK'] at this
      calc 2 * (s.logHeightLeFinrank_2 n 10 (2 * n + 49 - k) : ℝ) * s.J ^ 5 ≤ 2 * (s.logHeightLeFinrank_2 n 10 (2 * n + 49 - k) : ℝ) * s.J ^ 45 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hJ1 (by norm_num)) (by positivity)
        _ ≤ _ := this
    · have hle : (s.logHeightLeFinrank_2 n 10 (2 * n + 50 - k) : ℝ) ≤ (size n s 0 : ℕ) := by exact_mod_cast hLam_12 (by omega)
      have hpos : (0 : ℝ) < s.logHeightLeFinrank_2 n 10 (2 * n + 50 - k) := by exact_mod_cast (by omega : 0 < s.logHeightLeFinrank_2 n 10 (2 * n + 50 - k))
      have hAlgebraMapNeZero : 0 ≤ Real.log (size n s 0 : ℕ) := Real.log_nonneg (by
        exact_mod_cast le_trans (by norm_num : 1 ≤ 2) (s.leAddLeftLamIdentityLe n 10 (3 *       n + 51 - 0)))
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hadm.order
      have hLamEqLeSelfPow_2 : s.lam ≤ s.J := (le_self_pow₀ hl1Impl (by norm_num)).trans hLamEqDivEqMulInv
      calc Real.log (s.logHeightLeFinrank_2 n 10 (2 * n + 50 - k) : ℕ) ≤ Real.log (size n s 0 : ℕ) := Real.log_le_log hpos hle
        _ ≤ 400 * n * Real.log (size n s 0 : ℕ) := le_mul_of_one_le_left hAlgebraMapNeZero (by linarith only [hn1])
        _ ≤ s.J := by linarith only [differentiableOnEqExp, hLamBound_11, hLamEqLeSelfPow_2]
  have hSubmoduleZModIdentity_8 : ∀ p, LocLocValuationIdentitySourceData B.submoduleZMod_5 id (b p) (j + 1) (2 * (s.logHeightLeFinrank_2 n 10 (2 * n + 49 - k) : ℝ)) s.J := fun p =>
    ⟨hPowEqPowMul.1, hPowEqPowMul, hSubmoduleMatrixEqFix_3 p, hsize p⟩
  have hSubmoduleZModIdentity_5 : ∀ p, LocLocValuationIdentitySourceData B.submoduleZMod_5 id (bMembership n a s • b p) (j + 1) (2 * (s.logHeightLeFinrank_2 n 10 (2 * n + 49 - k) : ℝ)) s.J := fun p =>
    ⟨hPowEqPowMul.1, hPowEqPowMul, ShareDistSmulTheory.submoduleMatrix_7 (hSubmoduleMatrixEqFix_3 p) _, hsize p⟩
  have hSubmoduleZMod_2 := fun p (hp : ∀ E : MixedSampleSpace → ZMod ((p.1 : ℕ) ^ n), IsUniformLocal E →
      eventProbability (fun ω => E ω ≠ submoduleInProof_2 _ (lieLeNorm B.submoduleZMod_5) ω) ≤ s.J⁻¹ ^ 4 / 2 →
      dist (b p) ((y₄ p).up n E) ≤ 12 * (mvPolynomialInProof_4 a s ^ k * inlEqOne n a s * s.lam)) =>
    lamInProof_106 (bMembership n a s) (EmptyCarrier p).1 hj1 (hSubmoduleZModIdentity_8 p) (lamInProof_117 p).1 (hpn p) hp
  choose Y hSubgroupZModEqSubmodule using fun p => nameInProof_4 (W := (𝒮 p).W) s.lamIdentity (hSubmoduleZModIdentity_5 p)
  have hDepGtIdentity : EvalGtNcardCondition (2 * (9 * mvPolynomialInProof_4 a s ^ k * inlEqOne n a s) + s.tiImpl 1) fun p =>
      dist (A.reduceFiltration p.1 (bMembership n a s • u)) ((𝒮 p).evalEqZero_2 (bMembership n a s • b p)) ≤
        bMembership n a s * (7 * (mvPolynomialInProof_4 a s ^ k * inlEqOne n a s * s.lam)) ∧
      PderivGtCondition B.submoduleZMod_5 id (bMembership n a s • b p) (j + 1) (2 * (s.logHeightLeFinrank_2 n 10 (2 * n + 49 - k) : ℝ)) s.J
        (2 * bMembership n a s * (12 * (mvPolynomialInProof_4 a s ^ k * inlEqOne n a s * s.lam))) :=
    hbMImpl.mono le_rfl fun p hp => ⟨by
      rw [ArithmeticGaussianGeometry.resIdentity, LamDenseIsDenseLamData.isometryDistEqEq, RadialMetricAction.distIdentity]
      exact mul_le_mul_of_nonneg_left hp.1 (bMembership n a s).2, (hSubmoduleZMod_2 p hp.2.2).1⟩
  obtain ⟨hLam_28, hLam_27⟩ := nameInProof (𝒮 := 𝒮) (k := 2 * n + 49 - k) (j := j + 1) (Q := s.logHeightLeFinrank_2 n 10 (2 * n + 50 - k))
    (Z := B.submoduleZMod_5) (x := id) (v := bMembership n a s • u) (b := fun p => bMembership n a s • b p) (Y := Y) hA hadm (by omega) (by omega)
    hj1 (hLam_12 (by omega)) (hu.smul hA _) powBoundInProof_3 addLePow hSubmoduleZModIdentity_5 hSubgroupZModEqSubmodule hDepGtIdentity
  refine ⟨Y, fun p => (hSubgroupZModEqSubmodule p).1, ?_, fun V hV hVbImpl => ?_⟩
  swap
  · rw [show 2 * n + 50 - (k + 1) = 2 * n + 49 - k by omega] at hVbImpl
    obtain ⟨w, hw, hValuePos_33⟩ := hLam_27 V hV hVbImpl
    rw [pow_succ (mvPolynomialInProof_4 a s) k]
    exact ⟨w, hw.mono mulLePow_4 coreInProof_4, hValuePos_33.mono hDepthEqBy hP1Distinct⟩
  rw [pow_succ (mvPolynomialInProof_4 a s) k, Nat.add_sub_add_right]
  refine (((toExtInProof_19.depGt hLam_25).depGt hbMImpl).depGt hLam_28).mono hMulEqLeTrans fun p ⟨⟨⟨H1, H0⟩, Hc⟩, Hp⟩ => ⟨?_, ?_, fun E hE => (Hp E hE).trans hNeInProof_7⟩
  ·
    obtain ⟨linearMapCompLeft, hqL, hLowEmptyCarrier⟩ := lamInProof_108 (L := T.low p) (EmptyCarrier p).1 (EmptyCarrier p).2.2.1 (EmptyCarrier p).2.1 algebraMapInProof_148 rfl hjn
    have hLam_14 := (lamInProof_109 (h7 p) hqL (isAlgebraicInProof_148 p) (hLam_22 p) (lamInProof_117 p) ht0Impl Hc.2.1).1 H1.1 H0.1
    have r := eqvSmulEqvGt hqL.eqvRefl.1 s.lamIdentity
    have mulEqZero_3 := hEInProof_2 lamInProof_105 r.eqv (eqvSmulEqvGt hqL.eqvRefl.2.2 _)
      (ShareDistSmulTheory.eqvSmul (lamInProof_117 p).1 _) hLowEmptyCarrier (mulGt_30 hLam_14 (bMembership n a s))
    have lm := nameInProof_5 (EmptyCarrier p).1 hj1 (hSubmoduleZModIdentity_5 p) (hSubgroupZModEqSubmodule p) r (hqL.le.1.smul s.lamIdentity)
      ((hSubmoduleZMod_2 p Hc.2.2).2.1 _ _ r.eqv (hqL.le.1.smul s.lamIdentity) mulEqZero_3)
    exact arithmeticInProof_175 lm (by rw [hGLeLamIdentity]; exact hMulIdentityEqAckMonoRight)
  ·
    obtain ⟨hLogBound_2, hLogLeU, hEmptyCarrier, hEmptyCarrier_2⟩ := lamInProof_103 (L := T.high p) (i := j - k) (j := j) (EmptyCarrier p).1 (EmptyCarrier p).2.2.1 algebraMapInProof_148
      (Nat.sub_le j k) hjn
    have hLam_10 := H1.2.1
    rw [show j + 1 - k = j - k + 1 by omega] at hLam_10
    have idealInlInr := (lamInProof_109 (h7 p) hLogLeU (isAlgebraicInProof_148 p) (hLam_22 p) (lamInProof_117 p) ht0Impl Hc.2.1).2 hLam_10 H0.2.1
    have hR : (0 : ℝ≥0) < hiN (subringMembershipBMembership n a s) s.lamIdentity :=
      lt_of_lt_of_le (by rw [← NNReal.coe_pos, hGLeLamIdentity]; linarith) (EmptyCarrier p).1.le.2.1
    have hcard : √(Real.log (Fintype.card (ZMod ((p.1 : ℕ) ^ (j + 1))))) ≤ sumIffAeval s := by
      refine sqrtLeV ht0Impl ?_
      rw [ZMod.card, Nat.cast_pow, Real.log_pow]
      have hp0 : 0 ≤ Real.log ((p.1 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (p.1.2.one_lt).le)
      have hJBound_2 : ((j + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hj1
      exact (mul_le_mul_of_nonneg_right hJBound_2 hp0).trans (EmptyCarrier p).1.existsNeZeroInjective.1
    have sqrtLog_7 : ∀ E : MixedSampleSpace → ZMod ((p.1 : ℕ) ^ (j + 1)), IsUniformLocal E →
        radius (bMembership n a s • hLogBound_2 E) ≤ 2 * bMembership n a s * s.lamIdentity * sumIffAeval s := fun E hE => by
      rw [valuationIdentity_3, hGLeLamIdentity]
      have h1 := logBound_243 hR hLogLeU.eqvRefl.2.2 hLogLeU.le.2.2 hE
      have h2 : (hiN (subringMembershipBMembership n a s) s.lamIdentity : ℝ) ≤ 2 * s.lam := by
        rw [← hGLeLamIdentity]; exact_mod_cast (EmptyCarrier p).1.le.2.2
      have h3 : radius (hLogBound_2 E) ≤ 2 * s.lam * sumIffAeval s :=
        h1.trans (mul_le_mul h2 hcard (Real.sqrt_nonneg _) (by linarith))
      calc (bMembership n a s : ℝ) * radius (hLogBound_2 E) ≤ bMembership n a s * (2 * s.lam * sumIffAeval s) :=
            mul_le_mul_of_nonneg_left h3 (bMembership n a s).2
        _ = _ := by ring
    have hMulEqMulLeMulOfNonnegLeft_5 := lamInProof_104 (EmptyCarrier p).1 hj1 (hSubmoduleZModIdentity_5 p) (hSubgroupZModEqSubmodule p) (eqvSmulEqvGt hLogLeU.eqvRefl.2.2 _) algebraMapInProof_148 sqrtLog_7 hEmptyCarrier
      ((hSubmoduleZMod_2 p Hc.2.2).2.2 hLogBound_2 _ idealInlInr) Hp
    have hz : IsCenteredEquivariant (logHeightLeFinrank_3 (T.high p) (j - k) (j + 1)) := by
      rcases Nat.eq_zero_or_pos (j - k) with h | h
      · rw [h]
        exact ((T.high p).good (j + 1)).isCenteredEquivariant
      · obtain ⟨i, hi⟩ : ∃ i, j - k = i + 1 := ⟨j - k - 1, by omega⟩
        rw [hi]
        exact (lamInProof_103 (L := T.high p) (i := i) (j := j) (EmptyCarrier p).1 (EmptyCarrier p).2.2.1 algebraMapInProof_148 (by omega) hjn).choose_spec.1.eqvRefl.1
    have valuationBound_25 := hEInProof lamInProof_105 (hSubgroupZModEqSubmodule p).1 hEmptyCarrier (ShareDistSmulTheory.eqvSmul hz.eqv _) hMulEqMulLeMulOfNonnegLeft_5 hEmptyCarrier_2
    exact arithmeticInProof_175 valuationBound_25 (by rw [hGLeLamIdentity]; exact hPowBoundCore)

end Arithmetic.E.DenseGeometryEstimates
