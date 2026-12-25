module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.Ultralimits.ValuationLePow
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.Ultralimits.ZeroSmulLast
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.LogBound
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.Ultralimits.UpdateZMod
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.Ultralimits.TendstoGtLam

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace ArithmeticProofFramework.Ultralimits

open RadialMetricAction PrimesMassTheory
namespace IndepCondition
variable {R : UltrafilterFilterAtTopUniformOnData} (S : IndepCondition R)
structure ProjectiveVarietiesRealConditionData {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → submoduleProjectiveVarieties) (α γ : σ) (w : σ × Fin R.n → ℝ≥0) (k : ℕ)
    (N : Fin k → ℤ) (a : ℝ≥0) where
  g : Fin k → ProjectiveVarietiesImpl
  oneBound_33 : ∀ v, N v = 0 → g v = 1
  hRealConditionGt : ∀ v δ, R.RealCondition_2 (g v • Z δ) (Function.update Z α (Z α + (fun _ => N v : uniformOnInProof) • Z γ) δ)
  mvPolynomialInProof_7 : ℕ → S.A.M.F
  rep : S.InlCondition mvPolynomialInProof_7 (S.inlConditionLeDist a (S.K Z w)).1
  ht : S.ht mvPolynomialInProof_7 ≤ S.D (S.K Z w)
  E : ℕ → ArithmeticGaussianGeometry.SupportMonomialDataMatrixDegData S.A k
  existsIsUnitFactorial : ∀ i v, (E i).existsIsUnitFactorial v = !![1, -N v; 0, 1]
  z : ∀ i v, (E i).z v = g v i • mvPolynomialInProof_7 i
  range : ∀ i v, (E i).R v = ⌈((2 * a : ℝ≥0) : ℝ) * S.lam i⌉₊
  H : ℕ
  diteEqLeftConstEq : ∀ i, (E i).H = H

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → submoduleProjectiveVarieties} {z : σ → ℕ → ℝ} {α γ : σ} {w : σ × Fin R.n → ℝ≥0}
  {k : ℕ} {N : Fin k → ℤ} {a : ℝ≥0}

private theorem logBound_8 (hZImpl : R.LocMeasureCondition_2 Z z) (hNeInProof : α ≠ γ)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z α i) (u : ℤ) : ∃ g : ProjectiveVarietiesImpl, (u = 0 → g = 1) ∧
      ∀ δ, R.RealCondition_2 (g • Z δ) (Function.update Z α (Z α + (fun _ => u : uniformOnInProof) • Z γ) δ) := by
  by_cases hu : u = 0
  · refine ⟨1, fun _ => rfl, fun δ => ?_⟩
    have statement_eq_proof_type : Z α + (fun _ => u : uniformOnInProof) • Z γ = Z α := by
      funext i ω
      simp [hu]
    rw [statement_eq_proof_type, Function.update_eq_self, one_smul]
    exact .reflImpl _
  · have small : R.BelowInProof (fun i ω => u * Z γ i ω) fun i => |(u : ℝ)| * Real.exp (z α i) / R.J i := by
      refine (hZImpl.addGtLog γ).finitePlaceEqFinrank.mono' (.of_forall fun _ => measureReal_nonneg) ?_
      filter_upwards [hz, UltrafilterFilterAtTopUniformOnData.tendstoFilter.eventually_gt_atTop 0] with i hi hJImpl
      refine measureReal_mono fun ω (hω : _ < _) => lt_of_le_of_lt (b := Real.exp (z α i) / R.J i) ?_ ?_
      · rwa [le_div_iff₀ hJImpl, ← Real.exp_log hJImpl, ← Real.exp_add, Real.exp_le_exp]
      · rwa [Int.cast_mul, abs_mul, mul_div_assoc, mul_lt_mul_iff_right₀ (abs_pos.2 (Int.cast_ne_zero.2 hu))] at hω
    obtain ⟨hElimGt, law⟩ := UltrafilterFilterAtTopUniformOnData.updateGt_3 hZImpl α (fun _ x => u * x γ)
      (fun _ _ _ h => congrArg (u * ·) (h γ hNeInProof.symm)) ⟨_, small⟩
    obtain ⟨g, hg⟩ := UltrafilterFilterAtTopUniformOnData.existsProjectiveVarietiesReal hZImpl.1 hElimGt.1 law
    exact ⟨g, fun h => absurd h hu, hg⟩

theorem logBoundRep (hZImpl : R.LocMeasureCondition_2 Z z) (hNeInProof : α ≠ γ)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z α i) (w) (hN : Function.Injective N) (a) :
    Nonempty (S.ProjectiveVarietiesRealConditionData Z α γ w k N a) := by
  choose g oneBound_33 hRealConditionGt using fun v => logBound_8 hZImpl hNeInProof hz (N v)
  obtain ⟨y, rep, least⟩ := S.inlConditionIdentity (S.K Z w)
  obtain ⟨mvPolynomialInProof_7, coeffEqAeval, height, -, lab⟩ := rep.inlConditionLeDist a
  let D : ℕ → BinaryForms.Data S.A.M k := fun i =>
    { g := fun v => intMatrixCast ℚ (existsIdealMvPolynomial (N v))
      det := fun v => by simp [intMatrixCast, Matrix.det_fin_two]
      pairwise_point_ne := fun v v' h => by simpa [intMatrixCast] using hN.ne h.symm
      z := fun v => g v i • mvPolynomialInProof_7 i
      R := fun _ => ⌈((2 * a : ℝ≥0) : ℝ) * S.lam i⌉₊
      int := fun v => TransIsBigOCeilLtAddOneTheory.mapTopMapBot (lab i) (g v i) }
  let E : ℕ → ArithmeticGaussianGeometry.SupportMonomialDataMatrixDegData S.A k := fun i =>
    { D i with
      existsIsUnitFactorial := fun v => existsIdealMvPolynomial (N v)
      cast := fun _ => rfl
      one := fun v => by simp [Matrix.det_fin_two]
      fin := fun v => (coeffEqAeval.1.fin i).valuationStrictBound (g v i)
      H := Finset.univ.sup fun v => maxEntryNatAbs (existsIdealMvPolynomial (N v))
      bound := fun v => Finset.le_sup (f := fun v => maxEntryNatAbs (existsIdealMvPolynomial (N v))) (Finset.mem_univ v) }
  exact ⟨⟨g, oneBound_33, hRealConditionGt, mvPolynomialInProof_7, coeffEqAeval, height.trans_eq least, E, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, _,
    fun _ => rfl⟩⟩

namespace ProjectiveVarietiesRealConditionData
variable {S} (F : S.ProjectiveVarietiesRealConditionData Z α γ w k N a)

private theorem inlConditionGt_2 (v : Fin k) : S.InlCondition (fun i => (F.E i).z v) (F.g v • S.inlConditionLeDist a (S.K Z w)).1 := by
  simp only [F.z]
  exact (F.rep.valuationStrictBound (F.g v)).1

private theorem onePointInfinite : OnePointZModCondition S F.E N F.H (k * (2 * a + 1)) where
  existsIsUnitFactorial := F.existsIsUnitFactorial
  adm v := (F.inlConditionGt_2 v).1
  range := (lamBound_12 S (2 * a)).mono fun i hi => by
    simp only [BinaryForms.Data.sumR, F.range, Finset.sum_const, Finset.card_fin, smul_eq_mul, Nat.cast_mul, NNReal.coe_mul,
      NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one, mul_assoc (k : ℝ)] at hi ⊢
    exact mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg k)
  diteEqLeftConstEq := F.diteEqLeftConstEq

private theorem updateZMod_3 (hZImpl : R.LocMeasureCondition_2 Z z) (hNeInProof : α ≠ γ) {E} (hE : R.FilterPrimesPrimesCondition Z E) (v : Fin k) :
    S.KillingFormToSubmoduleCondition (F.g v • S.K Z w) (updateZMod_2 S E α γ w (N v)) := by
  rw [S.impSmulGt Z _ w fun δ => ⟨_, hZImpl.addGtLog δ⟩]
  exact S.overIdentityUnfoldGt (fun δ => ⟨_, (hZImpl.smul (F.g v)).addGtLog δ⟩)
    ((updateGt_5 hE hNeInProof (N v)).fIdentityIsBigO fun δ => (F.hRealConditionGt v δ).symm) w

private theorem tendstoGtDist_12 (hZImpl : R.LocMeasureCondition_2 Z z) (hNeInProof : α ≠ γ) {E} (hE : R.FilterPrimesPrimesCondition Z E) :
    Tendsto (fun p => (∑ v, dist (S.A.reduceFiltration p.2 ((F.E p.1).z v)) (updateZMod_2 S E α γ w (N v) p)) / S.lam p.1) R.filterPrimes
      (𝓝 (k * dist (S.K Z w) (S.inlConditionLeDist a (S.K Z w)))) := by
  have powNeZero : ∀ v, Tendsto (fun p => dist (S.A.reduceFiltration p.2 ((F.E p.1).z v)) (updateZMod_2 S E α γ w (N v) p) / S.lam p.1)
      R.filterPrimes (𝓝 (dist (S.K Z w) (S.inlConditionLeDist a (S.K Z w)))) := fun v =>
    ((S.valuationLePow_3.distIdentity_85 (F.g v) _ _).trans (dist_comm _ _)) ▸
      (resGt (F.inlConditionGt_2 v)).tendstoGtDist (F.updateZMod_3 hZImpl hNeInProof hE v)
  simpa only [← Finset.sum_div, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] using
    tendsto_finsetSum Finset.univ fun v _ => powNeZero v

private theorem tendstoGtRes_2 : Tendsto (fun p : ℕ × Nat.Primes =>
    (∑ v, RadialMetricAction.radius (S.A.reduceFiltration p.2 ((F.E p.1).z v))) / S.lam p.1) R.filterPrimes (𝓝 (k * idealEqLog (S.inlConditionLeDist a (S.K Z w)))) := by
  have powNeZero : ∀ v, Tendsto (fun p : ℕ × Nat.Primes => RadialMetricAction.radius (S.A.reduceFiltration p.2 ((F.E p.1).z v)) / S.lam p.1)
      R.filterPrimes (𝓝 (idealEqLog (S.inlConditionLeDist a (S.K Z w)))) := fun v => by
    rw [idealEqLog, ← S.valuationLePow_3.distIdentity_85 (F.g v), S.valuationLePow_3.valueEqZero_4]
    exact (resGt (F.inlConditionGt_2 v)).tendstoGtLam
  simpa only [← Finset.sum_div, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] using
    tendsto_finsetSum Finset.univ fun v _ => powNeZero v
end ProjectiveVarietiesRealConditionData

theorem distInlCondition (hn : 0 < R.n) (F : S.ProjectiveVarietiesRealConditionData Z α γ w k N a)
    (hZImpl : R.LocMeasureCondition_2 Z z) (hNeInProof : α ≠ γ) (hk : 0 < k) (hN : Function.Injective N)
    (hw : SubMembershipCondition (fun j => w (α, j)) fun j => w (γ, j)) (s₁ s₂ : uniformOnInProof) (h₁ : R.FilterExpCondition_2 s₁) (h₂ : R.FilterExpCondition_2 s₂)
    (hs : ∀ᶠ i in (R.U : Filter ℕ), s₂ i ≠ 0 ∧ IsCoprime (s₁ i) (s₂ i) ∧ ∀ v, s₁ i ≠ N v * s₂ i)
    (hL : ∃ lowOnePoint, R.MeasureUniformOnCondition (s₂ • Z α + s₁ • Z γ) lowOnePoint) :
    let z₀ := S.K Z w
    let tendstoGtCoeff := dist z₀ (S.inlConditionLeDist a z₀)
    let m := eNNRealLeMetric R.n S.κ (fun j => w (α, j)) - eNNRealLeMetric R.n S.κ fun j => w (γ, j)
    ∃ (x : S.X) (y : ℕ → S.A.M.F), S.InlCondition y x.1 ∧
      (∀ᶠ i in (R.U : Filter ℕ), y i = (F.E i).ringHomBound (atTopElim (s₁ i, s₂ i)) ∧ BinaryForms.IsIntegerStepWithin (y i) (F.E i).sumR) ∧
      k * idealEqLog z₀ ^ 2 - m - k * tendstoGtCoeff * idealEqLog z₀ ≤ idealEqLog x * idealEqLog z₀ ∧ idealEqLog x ≤ k * idealEqLog z₀ ∧
      dist ((k : ℝ≥0)⁻¹ • x) (S.K (Function.update Z α (s₂ • Z α + s₁ • Z γ)) w) ≤ tendstoGtCoeff + √(2 * m / k) := by
  intro z₀ tendstoGtCoeff m
  have unit := hs.mono fun _ hi => hi.1
  have evalEqZero_3 := ConeActMulActionDepthData.FamImpl.famInProof_2 hZImpl
  obtain ⟨E, hE⟩ := UltrafilterFilterAtTopUniformOnData.zModLePow hZImpl.1 evalEqZero_3.2
  obtain ⟨x, y, rep, fibre⟩ := F.onePointInfinite.filterIdentity_2 h₁ h₂ hs
  have hx := F.onePointInfinite.polynomialIdentity hN h₁ h₂ (hs.mono fun _ hi => ⟨hi.1, hi.2.2⟩) rep (fibre.mono fun _ hi => hi.1)
  have hz : S.KillingFormToSubmoduleCondition _ (updateZMod S E α γ w s₁ s₂) := S.overIdentityUnfoldGt (evalEqZero_3.mvPolynomialDvdAeval hNeInProof h₂ unit hL).1 (hE.mvPolynomialDvdAeval hNeInProof h₂ unit) w
  have norm : idealEqLog (S.K (Function.update Z α (s₂ • Z α + s₁ • Z γ)) w) = idealEqLog z₀ := by
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, MetricSpaceZeroMulActionCombClass.powEqFinrank, MetricSpaceZeroMulActionCombClass.powEqFinrank]
    exact (S.valuationLePow_3.matrixEqMin (evalEqZero_3.mvPolynomialDvdAeval hNeInProof h₂ unit hL) w w).trans (S.valuationLePow_3.matrixEqMin evalEqZero_3 w w).symm
  have evalBoundInProof := distBound_135 S hN (fun v p => S.A.reduceFiltration p.2 ((F.E p.1).z v)) (fun v => updateZMod_2 S E α γ w (N v)) s₁ s₂
  obtain ⟨lower, isOpenMemTarget⟩ := comapSubmoduleIdentity_7 hk hx hz (evalBoundInProof.mono fun _ hp => hp.1) (F.tendstoGtDist_12 hZImpl hNeInProof hE)
    (by simpa only [← sub_div] using (tendstoGtLam_4 S fun j => w (α, j)).sub (tendstoGtLam_4 S fun j => w (γ, j)))
    (univBound_2 S w hE hNeInProof hN h₂ unit) (updateZModBound S w hn hE hNeInProof hN hw h₂ unit)
  refine ⟨x, y, rep, fibre, ?_, ?_, isOpenMemTarget⟩
  · rw [← norm]
    exact lower.trans (le_of_abs_le (MetricSpaceZeroMulActionCombClass.matrixLeMul _ _))
  · refine le_trans (le_of_tendsto_of_tendsto hx.tendstoGtLam F.tendstoGtRes_2 (evalBoundInProof.mono fun p hp => ?_))
      (mul_le_mul_of_nonneg_left (S.shortLipschitzWithLe a z₀) (Nat.cast_nonneg k))
    exact div_le_div_of_nonneg_right hp.2 (Nat.cast_nonneg _)
end IndepCondition

end ArithmeticProofFramework.Ultralimits
