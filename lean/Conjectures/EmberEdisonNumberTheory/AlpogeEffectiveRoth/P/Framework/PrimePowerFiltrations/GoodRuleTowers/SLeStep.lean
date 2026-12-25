module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.GoodRuleTower
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.FinsuppEqAdd
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.ToFunInvFun
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.LiftEqLab
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.MatrixConditionEqLab
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.DropMaps
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.PrimeIcoLinearIndependentIndicator
import all Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.IsGoodRule

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.AddEquivToEquivTheory
open RadialMetricAction ResidueGeometry
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {D : PrimeDigitModel W} {η l η' l' : ℝ} {j : ℕ} [W.IsDense]
  {G G' : PrimePowerFiltrationRule W j} {O : LiftingModel D η l G} {O' : LiftingModel D η' l' G'}

private theorem liftGt_4 (O : LiftingModel D η l G) (h : ResidueGeometry.IsAdmissibleWindow p η l) (hG : IsGoodRule D η l j G) (c : ℝ≥0) :
    O.Lift c (Set.univ.indicator fun _ => c) fun E => c • lowDigitExtension G E := by
  convert (O.liftInProof_5 h hG).smul h hG c using 1
  · simp
  · funext μ
    simp

private theorem memLowLe (h' : ResidueGeometry.IsAdmissibleWindow p η' l') (sub : window η' l' ⊆ window η l) {μ : ℝ} (hμ : 1 ≤ μ) :
    windowTent η' l' μ ≤ (hiEndNNReal η' l' • windowIndicator η l) μ := by
  by_cases mem : μ ∈ window η l
  · have low : windowTent η' l' μ ≤ hiEndNNReal η' l' := Real.toNNReal_mono ((min_le_left _ _).trans (by linarith))
    simpa [windowIndicator, mem] using low
  · exact (not_lt.1 fun pos => mem (sub ((h'.memLowLe μ).2.1 pos))).trans zero_le

omit [Fact p.Prime] in
private theorem toNNRealBound_6 (h : ResidueGeometry.IsAdmissibleWindow p η l) : l.toNNReal ≤ hiEndNNReal η l :=
  Real.toNNReal_le_toNNReal (by rw [hiEnd]; nlinarith [h.eta_pos, h.two_le_l])

variable (h : ResidueGeometry.IsAdmissibleWindow p η l) (h' : ResidueGeometry.IsAdmissibleWindow p η' l') (hG : IsGoodRule D η l j G) (hG' : IsGoodRule D η' l' j G') (le : Le G' G)
include h h' hG hG' le

private theorem exists_liftImpl (O : LiftingModel D η l G) {q' : PrimePowerFiltrationRule W (j + 1)} (hq' : O'.Lift (hiEndNNReal η' l') (windowTent η' l') q') :
    ∃ q, O.Lift (hiEndNNReal η' l') (windowTent η' l') q ∧ Le q' q := by
  have hf := liftGt_4 O h hG l'.toNNReal
  have hf' := liftGt_4 O' h' hG' l'.toNNReal
  have hy := fun c => (O.liftGtAdd h hG c).isCenteredEquivariant
  have hy' := fun c => (O'.liftGtAdd h' hG' c).isCenteredEquivariant
  obtain ⟨q, hq, powEqDet⟩ := liftEqLab_2 O h hG h' MeasurableSet.univ (Set.subset_univ _) hf
  have valuationLeOne_2 : Le (lowDigitExtension G') (lowDigitExtension G) := addGtSubmodule hG'.isCenteredEquivariant.eqv (hG'.succHG h') hG.isCenteredEquivariant.eqv le
  have diffHj : Le (G'.up (j + 1)) (G.up (j + 1)) := PrimeCharPCondition_3.xLePow_3 j.le_succ le
  have eqv := eqvInProof_14 hf.isCenteredEquivariant.eqv (hy l'.toNNReal).eqv
  refine ⟨q, hq, indAllHx (s := (6 : ZMod p)) hq'.isCenteredEquivariant (hy' (hiEndNNReal η' l')) hq.isCenteredEquivariant.eqv (hy (hiEndNNReal η' l')) ?_⟩
  exact traceEqZero_2 (θ := aevalIdentity_4 η' l') (C := onePointZMod_5 p) (s := (6 : ZMod p)) (eqvInProof_14 hf'.isCenteredEquivariant.eqv (hy' l'.toNNReal).eqv) eqv
    (fun E E' hE => hf'.labIdentity h' hG' hE.computableGt _ hE.pEqZero _ (fun v _ => (eqv v).aevalEqU hE.snd) _)
    (fun E => matrixCondition_17 hq'.isCenteredEquivariant (hy' _) _) (fun E => matrixCondition_17 hq.isCenteredEquivariant (hy _) _)
    (fun E hE => PrimeCharPCondition_3.matrixConditionEqLab h' hG' hq' MeasurableSet.univ (Set.subset_univ _) hf' hE) (fun E hE => powEqDet _ _ hE)
    (starIdentityHx hf'.isCenteredEquivariant (hy' _) hf.isCenteredEquivariant.eqv (hy _).eqv (valuationLeOne_2.smul _) (diffHj.smul _))

theorem sLeStep (sub : window η' l' ⊆ window η l) {G₁ hScIdentity q q' : PrimePowerFiltrationRule W (j + 1)} (hG₁ : IsGoodRule D η l (j + 1) G₁)
    (step : IsGoodStep D η l G G₁ q) (stepIdentity_8 : IsGoodStep D η' l' G' hScIdentity q') : Le hScIdentity G₁ := by
  obtain ⟨O, lift, -⟩ := step
  obtain ⟨O', -, hq', isOpenMemTarget⟩ := stepIdentity_8
  obtain ⟨q'', hq'', le₁⟩ := exists_liftImpl h h' hG hG' le O hq'
  have factorialBound := lift.smul h hG (hiEndNNReal η' l')
  have le₂ : Le q' fun E => hiEndNNReal η' l' • G₁ E := le₁.trans hq'.isCenteredEquivariant.eqv hq''.isCenteredEquivariant factorialBound.isCenteredEquivariant.eqv
    (hq''.mono h hG factorialBound (mul_one _).ge fun μ hμ => memLowLe h' sub hμ.1)
  have hToNNRealIdentity : ∀ ρ : ℝ≥0, 1 ≤ ρ → Le (shiftProj W l'.toNNReal fun E => ρ • q' E) fun E => l'.toNNReal • G₁ E :=
    fun ρ hρ => by
      have top : ∀ E, IsUniformLocal E → shiftProj W l'.toNNReal (fun E => (ρ * hiEndNNReal η' l') • G₁ E) E = l'.toNNReal • G₁ E :=
        fun E hE => hG₁.indZModGt h ((toNNRealBound_6 h').trans (le_mul_of_one_le_left' hρ)) hE
      have eqvRefl := eqvSmulGt hG₁.isCenteredEquivariant (ρ * hiEndNNReal η' l')
      refine xInProof (indAllInProof_2 (eqvSmulGt hq'.isCenteredEquivariant ρ) eqvRefl _ (O'.liftGt h' hG' hq' hρ).isCenteredEquivariant
        ⟨eqvInProof_6 eqvRefl.eqv _, fun E hE => top E hE ▸ (hG₁.isCenteredEquivariant.isCentered E hE).smul _⟩ ?_) top
      simpa only [mul_smul] using le₂.smul ρ
  have one_le : ∀ n : ℕ, (1 : ℝ≥0) ≤ n + 1 := fun n => le_add_self
  refine invSmulSmulSmul (Real.toNNReal_pos.2 (by linarith [h'.two_le_l] : 0 < l')).ne'
    (limBound (fun n => hToNNRealIdentity _ (one_le n)) fun E hE => ?_)
  have lim : Tendsto (fun n : ℕ => l' ^ 2 / ((n + 1 : ℝ≥0) : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (l' ^ 2)
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
    (fun n => Real.le_sqrt_of_sq_le (isOpenMemTarget _ (one_le n) E hE)) ?_)
  simpa using lim.sqrt

end ArithmeticProofFramework.PrimePowerModules.AddEquivToEquivTheory
