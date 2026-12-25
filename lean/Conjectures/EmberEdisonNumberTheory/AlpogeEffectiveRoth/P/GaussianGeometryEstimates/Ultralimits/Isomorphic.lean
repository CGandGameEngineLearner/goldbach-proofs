module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.Ultralimits.Dense
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.Ultralimits.DistLePow
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.Ultralimits.LamIdentity

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace ArithmeticProofFramework.Ultralimits

open RadialMetricAction
namespace IndepCondition
variable {R : UltrafilterFilterAtTopUniformOnData} (S : IndepCondition R)
abbrev TorCondition := ∀ p : ℕ × Nat.Primes, (S.A.res p.2).M.F
def CondSuccCondition (w w' : S.TorCondition) : Prop := (fun p => dist (w p) (w' p)) =o[R.filterPrimes] fun p => (S.lam p.1 : ℝ)
variable {S} {x z : S.X} {w w' w'' : S.TorCondition}

private theorem tendstoGtLam_33 : Tendsto (fun p => (S.lam p.1 : ℝ)) R.filterPrimes atTop := (TransIsBigOCeilLtAddOneTheory.tendstoGtLam_2 S).comp R.tendstoFilterPrimes
private theorem filterPrimesIdentity_3 (c : ℝ) : (fun _ => c) =o[R.filterPrimes] fun p => (S.lam p.1 : ℝ) :=
  isLittleO_const_left.2 (.inr (tendsto_norm_atTop_atTop.comp tendstoGtLam_33))
private theorem tendstoGtDist_6 {e : ℕ × Nat.Primes → ℝ} (he : e =o[R.filterPrimes] fun p => (S.lam p.1 : ℝ))
    (h : ∀ᶠ p in R.filterPrimes, dist (w p) (w' p) ≤ e p) : S.CondSuccCondition w w' :=
  IsBigO.trans_isLittleO (.of_bound' (h.mono fun _ hp =>
    (Real.norm_of_nonneg dist_nonneg).trans_le (hp.trans (le_abs_self _)))) he
private theorem tendstoGtLam_25 {a b e : ℕ × Nat.Primes → ℝ} {c : ℝ} (he : e =o[R.filterPrimes] fun p => (S.lam p.1 : ℝ))
    (h : ∀ p, |a p - b p| ≤ e p) (ha : Tendsto (fun p => a p / S.lam p.1) R.filterPrimes (𝓝 c)) :
    Tendsto (fun p => b p / S.lam p.1) R.filterPrimes (𝓝 c) := by
  refine ha.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun p => ?_) he.tendsto_div_nhds_zero)
  rw [Real.dist_eq, ← sub_div, abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right (h p) (Nat.cast_nonneg _)

theorem CondSuccCondition.symm (h : S.CondSuccCondition w w') : S.CondSuccCondition w' w := IsLittleO.congr_left h fun _ => dist_comm _ _
theorem CondSuccCondition.trans (h : S.CondSuccCondition w w') (h' : S.CondSuccCondition w' w'') : S.CondSuccCondition w w'' :=
  tendstoGtDist_6 (IsLittleO.add h h') (.of_forall fun _ => dist_triangle _ _ _)
theorem isLittleOZeroMono (h : ∀ᶠ p in R.filterPrimes, w p = w' p) : S.CondSuccCondition w w' :=
  tendstoGtDist_6 (isLittleO_zero _ _) (h.mono fun _ hp => (dist_eq_zero.2 hp).le)
theorem resGt {y} (h : S.InlCondition y x.1) : S.KillingFormToSubmoduleCondition x fun p => S.A.reduceFiltration p.2 (y p.1) :=
  ⟨y, h, isLittleOZeroMono (.of_forall fun _ => rfl)⟩
private theorem KillingFormToSubmoduleCondition.resGt_4 {y} (h : S.KillingFormToSubmoduleCondition x w) (hy : S.InlCondition y x.1) : S.CondSuccCondition (fun p => S.A.reduceFiltration p.2 (y p.1)) w := by
  obtain ⟨y', hy', e⟩ := h
  have close := TransIsBigOCeilLtAddOneTheory.fEqFilter S (dist_self x.1 ▸ InlCondition.tendstoGtDist hy hy')
  refine CondSuccCondition.trans (tendstoGtDist_6 (close.comp_tendsto R.tendstoFilterPrimes) (.of_forall fun p => ?_)) e
  simpa using (ArithmeticGaussianGeometry.distBound_3 p.2).dist_le_mul (y p.1) (y' p.1)
theorem KillingFormToSubmoduleCondition.isOpenMemTarget (h : S.KillingFormToSubmoduleCondition x w) (h' : S.KillingFormToSubmoduleCondition x w') : S.CondSuccCondition w w' :=
  (h.resGt_4 (S.inlConditionRep x)).symm.trans (h'.resGt_4 (S.inlConditionRep x))
theorem KillingFormToSubmoduleCondition.congr (h : S.KillingFormToSubmoduleCondition x w) (e : S.CondSuccCondition w w') : S.KillingFormToSubmoduleCondition x w' :=
  h.imp fun _ hy => ⟨hy.1, CondSuccCondition.trans hy.2 e⟩

private theorem rangeLeLogDet {y y' : S.A.M.F} {ρ : ℕ} (xEqZero : S.A.IsFiniteStepGenerated y) (closeInProof : S.A.IsFiniteStepGenerated y') (hy : BinaryForms.IsIntegerStepWithin y ρ)
    (hy' : BinaryForms.IsIntegerStepWithin y' ρ) (hρ : 1 ≤ ρ) (s : Finset Nat.Primes) :
    ∑ P ∈ s, S.A.scalarColumnImage P y y' * Real.log P ≤ S.d.D y + S.d.D y' + 2 * S.c₀ * (ρ : ℝ) ^ 2 := by
  have one : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have cellInProof := supportMonomialIff.2 hy
  have hHyIdentity_7 := supportMonomialIff.2 hy'
  have box := S.hA.box y y' 1 ρ one_pos one xEqZero closeInProof cellInProof hHyIdentity_7
  have part := (S.d.summableGtLog_2 one_pos xEqZero closeInProof cellInProof hHyIdentity_7).sum_le_tsum s fun ℓ _ =>
    mul_nonneg (Real.log_natCast_nonneg _) (ArithmeticGaussianGeometry.scalarColumnImageNonneg ℓ y y')
  have log : Real.log (2 * ρ) ≤ 2 * ρ := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have powLeAdd := mul_le_mul_of_nonneg_left log (mul_nonneg S.hA.nonneg (by linarith : (0 : ℝ) ≤ ρ))
  simp only [ArakelovDegree.primesLog, div_one] at box
  simp only [mul_comm _ (Real.log _)]
  linarith [S.d.valueNonneg_4 (xEqZero.box closeInProof)]
theorem scalarColumnImageLeDist {y y' : ℕ → S.A.M.F} {ρ : ℕ → ℕ}
    (h : ∀ᶠ i in (R.U : Filter ℕ), S.A.IsFiniteStepGenerated (y i) ∧ S.A.IsFiniteStepGenerated (y' i) ∧ BinaryForms.IsIntegerStepWithin (y i) (ρ i) ∧ BinaryForms.IsIntegerStepWithin (y' i) (ρ i) ∧
      1 ≤ ρ i ∧ (ρ i : ℝ) ≤ R.J i ∧ S.d.D (y i) ≤ R.J i ^ 3 ∧ S.d.D (y' i) ≤ R.J i ^ 3) :
    ∀ᶠ p in R.filterPrimes, S.A.scalarColumnImage p.2 (y p.1) (y' p.1) ≤ 1 / R.J p.1 ^ 2 ∧
      dist (S.A.reduceFiltration p.2 (y p.1 ⊞₂ y' p.1)) (S.A.reduceFiltration p.2 (y p.1) ⊞₂ S.A.reduceFiltration p.2 (y' p.1)) ≤ 1 := by
  have top := R.hJImpl.mono_left R.hU
  have small := R.powBoundInProof_58 (fun i P => S.A.scalarColumnImage P (y i) (y' i))
    (.of_forall fun i P => ArithmeticGaussianGeometry.scalarColumnImageNonneg P _ _) (by
      filter_upwards [h, top.eventually_ge_atTop 1, top.eventually_ge_atTop (2 + 2 * S.c₀)]
        with i ⟨xEqZero, closeInProof, hy, hy', one, range, hD, hD'⟩ h₁ h₂ s
      have sq : (ρ i : ℝ) ^ 2 ≤ R.J i ^ 3 :=
        (pow_le_pow_left₀ (Nat.cast_nonneg _) range 2).trans (pow_le_pow_right₀ h₁ (by norm_num))
      calc _ ≤ _ := rangeLeLogDet xEqZero closeInProof hy hy' one s
        _ ≤ (2 + 2 * S.c₀) * R.J i ^ 3 := by linarith [mul_le_mul_of_nonneg_left sq S.hA.nonneg]
        _ ≤ R.J i * R.J i ^ 3 := by gcongr
        _ = R.J i ^ 4 := by ring)
  filter_upwards [small, R.tendstoFilterPrimes.eventually h, R.tendstoFilterPrimes.eventually (top.eventually_ge_atTop 8)]
    with p hp ⟨xEqZero, closeInProof, hy, hy', _, range, _⟩ factorialBound
  refine ⟨hp, (sq_le_one_iff₀ dist_nonneg).1 ?_⟩
  calc _ ≤ _ := (S.d.distLeScalarColumnImage one_pos xEqZero closeInProof (supportMonomialIff.2 hy) (supportMonomialIff.2 hy') p.2).1
    _ ≤ R.J p.1 * R.J p.1 * (1 / R.J p.1 ^ 2) := by
      gcongr
      exact ArithmeticGaussianGeometry.scalarColumnImageNonneg _ _ _
    _ = 1 := by field_simp

private theorem filterInProof_37 {f : ℕ → ℝ} (h : f =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ)) :
    ∀ᶠ i in (R.U : Filter ℕ), f i ≤ R.J i := by
  obtain ⟨C, hC⟩ := h.bound
  have top := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 10 by norm_num)).comp (R.hJImpl.mono_left R.hU)
  filter_upwards [hC, top.eventually_ge_atTop C, TransIsBigOCeilLtAddOneTheory.oneBound_6 R] with i hi factorialBound one
  have pos : 0 ≤ R.J i ^ (1 / 10 : ℝ) := by positivity
  calc f i ≤ C * R.J i ^ (1 / 10 : ℝ) := (le_abs_self _).trans (Real.norm_of_nonneg pos ▸ hi)
    _ ≤ R.J i ^ (1 / 10 : ℝ) * R.J i ^ (1 / 10 : ℝ) := mul_le_mul_of_nonneg_right factorialBound pos
    _ ≤ R.J i ^ (1 : ℝ) := by
      rw [← Real.rpow_add (by linarith)]
      exact Real.rpow_le_rpow_of_exponent_le one (by norm_num)
    _ = R.J i := Real.rpow_one _
private theorem IntegralIdentityLogCondition.exceptionalLeLogHeight {y} (h : S.IntegralIdentityLogCondition y) : ∀ᶠ i in (R.U : Filter ℕ), S.d.D (y i) ≤ R.J i ^ 3 := by
  obtain ⟨C, hC⟩ := h.height.bound
  filter_upwards [hC, filterInProof_37 (TransIsBigOCeilLtAddOneTheory.lamEqFilter S), filterInProof_37 ((TransIsBigOCeilLtAddOneTheory.lamEqFilter S).const_mul_left C),
    TransIsBigOCeilLtAddOneTheory.oneBound_6 R] with i hi h₁ h₂ one
  calc S.d.D (y i) ≤ C * S.lam i * (S.lam i * R.J i) := by
        rw [Real.norm_of_nonneg (by positivity : 0 ≤ (S.lam i : ℝ) ^ 2 * R.J i)] at hi
        exact (le_abs_self _).trans (hi.trans_eq (by ring))
    _ ≤ R.J i * (R.J i * R.J i) := mul_le_mul h₂ (by gcongr) (by positivity) (by positivity)
    _ = R.J i ^ 3 := by ring
private theorem IntegralIdentityLogCondition.filterLePow {y y'} (h : S.IntegralIdentityLogCondition y) (h' : S.IntegralIdentityLogCondition y') : ∃ ρ : ℕ → ℕ,
    ∀ᶠ i in (R.U : Filter ℕ), S.A.IsFiniteStepGenerated (y i) ∧ S.A.IsFiniteStepGenerated (y' i) ∧ BinaryForms.IsIntegerStepWithin (y i) (ρ i) ∧ BinaryForms.IsIntegerStepWithin (y' i) (ρ i) ∧
      1 ≤ ρ i ∧ (ρ i : ℝ) ≤ R.J i ∧ S.d.D (y i) ≤ R.J i ^ 3 ∧ S.d.D (y' i) ≤ R.J i ^ 3 := by
  obtain ⟨ρ, lab, hρ⟩ := h.range
  obtain ⟨ρ', lab', hLamBound_4⟩ := h'.range
  refine ⟨fun i => ρ i + ρ' i + 1, ?_⟩
  filter_upwards [filterInProof_37 ((hρ.add hLamBound_4).add (TransIsBigOCeilLtAddOneTheory.filterIdentity_5 R 1)), h.exceptionalLeLogHeight, h'.exceptionalLeLogHeight] with i hi hD hD'
  exact ⟨h.fin i, h'.fin i, (lab i).mono (by omega), (lab' i).mono (by omega), by omega, by exact_mod_cast hi,
    hD, hD'⟩

theorem KillingFormToSubmoduleCondition.box (h : S.KillingFormToSubmoduleCondition x w) (h' : S.KillingFormToSubmoduleCondition z w') : S.KillingFormToSubmoduleCondition (x ⊞ z) fun p => w p ⊞₂ w' p := by
  obtain ⟨y, hy, e⟩ := h
  obtain ⟨y', hy', e'⟩ := h'
  obtain ⟨ρ, hρ⟩ := IntegralIdentityLogCondition.filterLePow hy.1 hy'.1
  refine ⟨_, (InlCondition.box hy hy').1, tendstoGtDist_6 ((filterPrimesIdentity_3 1).add (e.add e')) ?_⟩
  exact (scalarColumnImageLeDist hρ).mono fun p hp => (dist_triangle _ _ _).trans (add_le_add hp.2 (distBound _ _ _ _))
theorem KillingFormToSubmoduleCondition.smul (h : S.KillingFormToSubmoduleCondition x w) (t : ℝ≥0) : S.KillingFormToSubmoduleCondition (t • x) fun p => t • w p := by
  obtain ⟨y, hy, e⟩ := h
  obtain ⟨y', hy', -, close, -⟩ := InlCondition.smul hy t
  refine ⟨y', hy', tendstoGtDist_6 ((filterPrimesIdentity_3 2).add (e.const_mul_left t)) (.of_forall fun p => ?_)⟩
  have short := (ArithmeticGaussianGeometry.distBound_3 p.2).dist_le_mul (y' p.1) (t • y p.1)
  rw [NNReal.coe_one, one_mul, ArithmeticGaussianGeometry.resIdentity] at short
  exact (dist_triangle _ _ _).trans (add_le_add (short.trans (close p.1)) (RadialMetricAction.distIdentity t _ _).le)
theorem KillingFormToSubmoduleCondition.valuationStrictBound (h : S.KillingFormToSubmoduleCondition x w) (g : ProjectiveVarietiesImpl) : S.KillingFormToSubmoduleCondition (g • x) fun p => g p.1 • w p := by
  obtain ⟨y, hy, e⟩ := h
  refine ⟨_, (InlCondition.valuationStrictBound hy g).1, e.congr_left fun p => ?_⟩
  rw [GaussianGeometry.arithmeticActionLeftMulMatrix, ArithmeticGaussianGeometry.resIdentity_5]
  exact (((S.A.res p.2).isometryInProof_2 (g p.1)).dist_eq _ _).symm
theorem polynomialIdentityEqZero : S.KillingFormToSubmoduleCondition 0 fun _ => 0 :=
  (resGt (x := 0) repEqZero_2).congr (isLittleOZeroMono (.of_forall fun p =>
    iffDistEqZeroDistIdentity.1 ((ArithmeticGaussianGeometry.resIdentity_3 p.2 0).trans valueEqZero_8)))

private theorem InlCondition.tendstoGtMatrix_30 {y y'} (h : S.InlCondition y x.1) (h' : S.InlCondition y' z.1) : Tendsto (fun p =>
    RadialMetricAction.conePairing (S.A.reduceFiltration p.2 (y p.1)) (S.A.reduceFiltration p.2 (y' p.1)) / (S.lam p.1 : ℝ) ^ 2) R.filterPrimes (𝓝 (matrixInProof x z)) := by
  obtain ⟨ρ, hρ⟩ := IntegralIdentityLogCondition.filterLePow h.1 h'.1
  have low := (InlCondition.tendstoGtLim h h').comp R.tendstoFilterPrimes
  have top := (tendsto_pow_atTop two_ne_zero).comp (tendstoGtLam_33 (S := S))
  have high := low.add (tendsto_const_nhds (x := 4).div_atTop top)
  rw [add_zero] at high
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low high
    (.of_forall fun p => div_le_div_of_nonneg_right (ArithmeticGaussianGeometry.matrixBound_4 p.2 _ _) (sq_nonneg _)) ?_
  filter_upwards [scalarColumnImageLeDist hρ, R.tendstoFilterPrimes.eventually hρ, R.tendstoFilterPrimes.eventually (TransIsBigOCeilLtAddOneTheory.oneBound_6 R)]
    with p hp ⟨xEqZero, closeInProof, hy, hy', _, range, _⟩ one
  have gp := (S.d.distLeScalarColumnImage one_pos xEqZero closeInProof (supportMonomialIff.2 hy) (supportMonomialIff.2 hy') p.2).2
  have small : ρ p.1 * S.A.scalarColumnImage p.2 (y p.1) (y' p.1) ≤ 1 :=
    calc _ ≤ R.J p.1 ^ 2 * (1 / R.J p.1 ^ 2) :=
          mul_le_mul (range.trans (le_self_pow₀ one two_ne_zero)) hp.1 (ArithmeticGaussianGeometry.scalarColumnImageNonneg _ _ _) (sq_nonneg _)
      _ = 1 := by field_simp
  simp only [Function.comp_apply, ← add_div]
  exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
private theorem InlCondition.tendstoGtRes_3 {y} (h : S.InlCondition y x.1) :
    Tendsto (fun p => RadialMetricAction.radius (S.A.reduceFiltration p.2 (y p.1)) / S.lam p.1) R.filterPrimes (𝓝 (idealEqLog x)) :=
  ((InlCondition.tendstoGtLam h).1.comp R.tendstoFilterPrimes).congr fun p => by rw [ArithmeticGaussianGeometry.resIdentity_3]; rfl
private theorem InlCondition.tendstoGtDist_14 {y y'} (h : S.InlCondition y x.1) (h' : S.InlCondition y' z.1) : Tendsto (fun p =>
    dist (S.A.reduceFiltration p.2 (y p.1)) (S.A.reduceFiltration p.2 (y' p.1)) / S.lam p.1) R.filterPrimes (𝓝 (dist x z)) := by
  have sq := (((h.tendstoGtRes_3.pow 2).add (h'.tendstoGtRes_3.pow 2)).sub
    ((h.tendstoGtMatrix_30 h').const_mul 2)).sqrt
  rw [MetricSpaceZeroMulActionCombClass.powEqFinrank, MetricSpaceZeroMulActionCombClass.powEqFinrank, ← MetricSpaceZeroMulActionCombClass.distEqSubmodule, Real.sqrt_sq dist_nonneg] at sq
  refine sq.congr fun p => ?_
  rw [← Real.sqrt_sq (div_nonneg dist_nonneg (Nat.cast_nonneg _)), div_pow (dist _ _), integrableOnEqIoi]
  congr 1
  ring

theorem KillingFormToSubmoduleCondition.tendstoGtDist (h : S.KillingFormToSubmoduleCondition x w) (h' : S.KillingFormToSubmoduleCondition z w') :
    Tendsto (fun p => dist (w p) (w' p) / S.lam p.1) R.filterPrimes (𝓝 (dist x z)) := by
  obtain ⟨y, hy, e⟩ := h
  obtain ⟨y', hy', e'⟩ := h'
  exact tendstoGtLam_25 (e.add e') (fun p => dist_dist_dist_le _ _ _ _) (InlCondition.tendstoGtDist_14 hy hy')
theorem KillingFormToSubmoduleCondition.tendstoGtLam (h : S.KillingFormToSubmoduleCondition x w) : Tendsto (fun p => RadialMetricAction.radius (w p) / S.lam p.1) R.filterPrimes (𝓝 (idealEqLog x)) :=
  h.tendstoGtDist polynomialIdentityEqZero
theorem KillingFormToSubmoduleCondition.tendstoGtLim (h : S.KillingFormToSubmoduleCondition x w) (h' : S.KillingFormToSubmoduleCondition z w') :
    Tendsto (fun p => RadialMetricAction.conePairing (w p) (w' p) / (S.lam p.1 : ℝ) ^ 2) R.filterPrimes (𝓝 (matrixInProof x z)) := by
  rw [MetricSpaceZeroMulActionCombClass.lowIdentity]
  refine ((((h.tendstoGtLam.pow 2).add (h'.tendstoGtLam.pow 2)).sub ((h.tendstoGtDist h').pow 2)).div_const 2).congr
    fun p => ?_
  rw [RadialMetricAction.conePairing]
  ring
theorem KillingFormToSubmoduleCondition.isomorphicImpl (h : S.KillingFormToSubmoduleCondition x w) (h' : S.KillingFormToSubmoduleCondition z w) : x = z :=
  dist_eq_zero.1 (tendsto_nhds_unique (h.tendstoGtDist h') (by simp))
end IndepCondition

end ArithmeticProofFramework.Ultralimits
