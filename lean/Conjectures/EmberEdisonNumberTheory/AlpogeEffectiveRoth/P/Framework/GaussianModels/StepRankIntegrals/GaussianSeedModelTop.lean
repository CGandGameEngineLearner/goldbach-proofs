module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.StepsClosed
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.RepresentedGaussianModel
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PartitionPaths.ElimInr

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction FiniteMassSubmoduleSystem

theorem PartitionPath.IsFiltrationOn.wEqZero_5 {x : PartitionPath MixedAlphabetIndex} {I I' : Finset MixedAlphabetIndex} (h : x.IsFiltrationOn I) (h' : x.IsFiltrationOn I')
    (hd : Disjoint I I') : x = .zero := by
  have h₀ := h.aevalIdentity_24 h'
  rw [Finset.disjoint_iff_inter_eq_empty.1 hd] at h₀
  funext t
  rw [ElimCondition.aevalIffEqBot]
  split_ifs with ht
  · rw [h₀.neg t ht, ElimCondition.emptyEqBot_2, inf_bot_eq]
  · exact top_unique (ElimCondition.emptyEqTop.ge.trans (h₀.pos t (not_le.1 ht)))

theorem PartitionPath.valuationBoundNeAevalIff {I : Finset MixedAlphabetIndex} (hI : I.Nonempty) : PartitionPath.F (coordinatePartition I) ≠ .zero := fun e => by
  obtain ⟨n, hn⟩ := hI
  have h₁ : coordinatePartition I = ⊤ := by simpa [PartitionPath.F, PartitionPath.zero, zero_lt_one.not_ge] using congrFun e 1
  have h₂ : coordinatePartition I (fun _ => 0) fun k => ⟨1, CoordinateAlphabet.two_le k⟩ := h₁ ▸ trivial
  simpa [Fin.ext_iff] using ElimCondition.valuationBoundIff.1 h₂ n hn

namespace GaussianSeedModel
variable (m : GaussianSeedModel MixedAlphabetIndex)

abbrev uniformMordellCountSharpEqRoot (I : Finset MixedAlphabetIndex) (ι : Type) [Fintype ι] : Set (m.M.Sub ι) :=
  {S | SubmoduleSystem.GeneratedBy (stepSubspacesOn PartitionPath.IsNonnegativeFiltration m.F I) ι S}
abbrev top (I : Finset MixedAlphabetIndex) : m.M.F := m.F (.F (coordinatePartition I))

variable {I I' : Finset MixedAlphabetIndex} {x x' : PartitionPath MixedAlphabetIndex}
theorem stepCondition_19 (hx : x.IsNonnegativeFiltration) (h : x.IsFiltrationOn I) : StepCondition_5 (m.uniformMordellCountSharpEqRoot I) (m.F x) :=
  fun a => .gen ⟨x, a, hx, h, rfl⟩
theorem stepConditionTop (I : Finset MixedAlphabetIndex) : StepCondition_5 (m.uniformMordellCountSharpEqRoot I) (m.top I) :=
  m.stepCondition_19 (PartitionPath.iteEqLeftEvalIff le_rfl) (PartitionPath.zeroLeOneMove le_rfl)
theorem topEqZero_3 (I : Finset MixedAlphabetIndex) : (m.top I).firstMoment = 0 :=
  (m.rep.addEqRange leTopImpMap m.uniformMordellCountSharpIffRoot (PartitionPath.iteEqLeftEvalIff le_rfl)).1
theorem topEqZero_5 (hI : I.Nonempty) (a : ℝ) : (m.top I).rankMeasure {a} = 0 :=
  m.rep.valueEqZero_257 leTopImpMap m.uniformMordellCountSharpIffRoot (PartitionPath.iteEqLeftEvalIff le_rfl) (PartitionPath.valuationBoundNeAevalIff hI) a
theorem aevalIffEqTop (I : Finset MixedAlphabetIndex) (ϱ : ℝ≥0) : m.F (PartitionPath.zero.lift ϱ I) = ϱ • m.top I := by
  rw [m.liftEqValuationBound leTopImpMap.zero PartitionPath.aevalIff_6, m.rep.zero, boxEqTop]
theorem topEqLift (h : x.IsFiltrationOn I) {ϱ : ℝ} (hLamBound_3 : 0 ≤ ϱ) (hc : (x.lift ϱ I).IsNonnegativeFiltration) (τ : ℝ≥0) :
    τ • m.top I ⊞₂ m.F (x.lift ϱ I) = m.F (x.lift (ϱ + τ) I) := by
  rw [← h.liftIdentity_10, m.liftEqValuationBound hc (h.lift hLamBound_3)]

section System
variable {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (y y' : κ → PartitionPath MixedAlphabetIndex) (β : κ → ℝ)

def liftInProof_19 (I I' : Finset MixedAlphabetIndex) (ϱ realInProof_38 : ℝ) : ℝ :=
  jd v (fun i => m.F ((y i).lift ϱ I) ⊞₂ m.F ((y' i).lift realInProof_38 I')) β

omit [DecidableEq ρ] [Fintype κ] in
theorem liftIdentity_17 (ϱ realInProof_38 : ℝ) : m.liftInProof_19 v y y' β I I' ϱ realInProof_38 = m.liftInProof_19 v y' y β I' I realInProof_38 ϱ := by
  simp only [liftInProof_19, boxMidIdentityEq (m.F ((y _).lift ϱ I))]

variable {v y y'} (hvImpl : GaussianRealCondition v) (hd : Disjoint I I') (hy : ∀ i, (y i).IsFiltrationOn I) (hy' : ∀ i, (y' i).IsFiltrationOn I')
  {realInProof_75 : ℝ} (h₀ : 0 ≤ realInProof_75) (ch : ∀ ϱ ≥ realInProof_75, ∀ i, ((y i).lift ϱ I).IsNonnegativeFiltration) (ch' : ∀ ϱ ≥ realInProof_75, ∀ i, ((y' i).lift ϱ I').IsNonnegativeFiltration)
include hd hy hy' h₀ ch ch'

omit [DecidableEq ρ] in
theorem liftIdentity_22 {ϱ : ℝ} (hLamBound_3 : realInProof_75 ≤ ϱ) : m.liftInProof_19 v y y' β I I' ϱ ϱ =
    integratedColumnRank m.F ((⟨v, fun i => (y i).add (y' i), β⟩ : FilteredColumnSystem MixedAlphabetIndex ρ κ).mapLabels (PartitionPath.lift ϱ (I ∪ I'))) := by
  rw [diteEqLeftOfFintypeGt, liftInProof_19]
  congr 1
  funext i
  rw [← m.add I I' _ _ (ch ϱ hLamBound_3 i) (ch' ϱ hLamBound_3 i) ((hy i).lift (h₀.trans hLamBound_3)) ((hy' i).lift (h₀.trans hLamBound_3)) hd,
    ← PartitionPath.liftIdentity_9 (hy i) (hy' i) hd (h₀.trans hLamBound_3)]
  rfl

include hvImpl
theorem liftBound_10 {ϱ σ realInProof_38 : ℝ} (hLamBound_3 : realInProof_75 ≤ ϱ) (hσ : ϱ ≤ σ) (hValueNonneg_57 : realInProof_75 ≤ realInProof_38) :
    m.liftInProof_19 v y y' β I I' σ realInProof_38 ≤ m.liftInProof_19 v y y' β I I' ϱ realInProof_38 := by
  lift σ - ϱ to ℝ≥0 using sub_nonneg.2 hσ with τ hτ
  obtain rfl : σ = ϱ + τ := by rw [hτ]; ring
  have h := cardBound_27 m.mass hvImpl (τ • m.top I) (fun i => m.F ((y i).lift ϱ I) ⊞₂ m.F ((y' i).lift realInProof_38 I')) β
  rw [L2Filtration.mulIdentity_2, topEqZero_3, mul_zero, mul_zero, add_zero] at h
  refine le_of_eq_of_le ?_ h
  rw [liftInProof_19]
  congr 1
  funext i
  rw [← m.topEqLift (hy i) (h₀.trans hLamBound_3) (ch ϱ hLamBound_3 i)]
  exact Indep.elimShiftEq (m.prod.pEqZero hd) (SubmoduleSystem.submoduleSystemGt _) (SubmoduleSystem.submoduleSystemGt _)
    ((m.stepConditionTop I).smul (SubmoduleSystem.submoduleSystemGt _) τ) (m.stepCondition_19 (ch ϱ hLamBound_3 i) ((hy i).lift (h₀.trans hLamBound_3)))
    (m.stepCondition_19 (ch' realInProof_38 hValueNonneg_57 i) ((hy' i).lift (h₀.trans hValueNonneg_57)))

theorem lLeLift {L : ℝ} (lim : Tendsto (fun ϱ => m.liftInProof_19 v y y' β I I' ϱ ϱ) atTop (𝓝 L)) {ϱ realInProof_38 : ℝ}
    (hLamBound_3 : realInProof_75 ≤ ϱ) (hValueNonneg_57 : realInProof_75 ≤ realInProof_38) : L ≤ m.liftInProof_19 v y y' β I I' ϱ realInProof_38 := by
  refine le_of_tendsto lim ?_
  filter_upwards [eventually_ge_atTop ϱ, eventually_ge_atTop realInProof_38] with σ h h'
  refine (m.liftBound_10 β hvImpl hd hy hy' h₀ ch ch' hLamBound_3 h (hValueNonneg_57.trans h')).trans ?_
  rw [liftIdentity_17, m.liftIdentity_17 v y]
  exact m.liftBound_10 β hvImpl hd.symm hy' hy h₀ ch' ch hValueNonneg_57 h' hLamBound_3

theorem liftMemIcc {L : ℝ} (lim : Tendsto (fun ϱ => m.liftInProof_19 v y y' β I I' ϱ ϱ) atTop (𝓝 L)) {ϱ : ℝ≥0}
    (hLamBound_3 : realInProof_75 ≤ ϱ) {η : ℝ} (B : SubMassClosedStepsData (m.uniformMordellCountSharpEqRoot I) (m.uniformMordellCountSharpEqRoot I') (m.top I) (m.top I') ϱ η) :
    jd v (fun i => B.G (m.F ((y i).lift ϱ I)) ⊞₂ B.G' (m.F ((y' i).lift ϱ I'))) β ∈
      Set.Icc (L - 2 * (Fintype.card ρ * η)) (m.liftInProof_19 v y y' β I I' ϱ ϱ + 2 * (Fintype.card ρ * η)) := by
  have s := fun i => m.stepCondition_19 (ch ϱ hLamBound_3 i) ((hy i).lift ϱ.coe_nonneg)
  have s' := fun i => m.stepCondition_19 (ch' ϱ hLamBound_3 i) ((hy' i).lift ϱ.coe_nonneg)
  have up : ∀ σ : ℝ≥0, realInProof_75 ≤ ϱ + σ := fun σ => hLamBound_3.trans (le_add_of_nonneg_right σ.coe_nonneg)
  refine ⟨B.lower hvImpl _ _ β s s' (fun σ i => ?_) L fun τ σ => ?_, B.upper hvImpl _ _ β s s'⟩
  · rw [m.topEqLift (hy' i) ϱ.coe_nonneg (ch' ϱ hLamBound_3 i)]
    exact m.stepCondition_19 (ch' _ (up σ) i) ((hy' i).lift (h₀.trans (up σ)))
  · simp only [fun i => m.topEqLift (hy i) ϱ.coe_nonneg (ch ϱ hLamBound_3 i),
      fun i => m.topEqLift (hy' i) ϱ.coe_nonneg (ch' ϱ hLamBound_3 i)]
    exact m.lLeLift β hvImpl hd hy hy' h₀ ch ch' lim (up τ) (up σ)
end System

variable {m} {ϱ : ℝ≥0} {η : ℝ} (B : SubMassClosedStepsData (m.uniformMordellCountSharpEqRoot I) (m.uniformMordellCountSharpEqRoot I') (m.top I) (m.top I') ϱ η)

open Classical in
def approx (x : PartitionPath MixedAlphabetIndex) : B.N.F :=
  if x = .zero then 0 else if x.IsFiltrationOn I then B.G (m.F (x.lift ϱ I)) else B.G' (m.F (x.lift ϱ I'))

theorem approxEqZero : approx B .zero = 0 := ite_eq_left rfl

theorem stepConditionApprox_2 (h : x.IsFiltrationOn I) (hc : (x.lift ϱ I).IsNonnegativeFiltration) : StepCondition_5 B.𝒱 (approx B x) := by
  rw [approx, ite_eq_left h]
  split_ifs
  exacts [.aevalIff B.closed, B.steps _ (m.stepCondition_19 hc (h.lift ϱ.coe_nonneg))]

theorem stepConditionApprox (hd : Disjoint I I') (h : x.IsFiltrationOn I') (hc : (x.lift ϱ I').IsNonnegativeFiltration) :
    StepCondition_5 B.subInProof_60 (approx B x) := by
  rw [approx]
  split_ifs with h₀ h₁
  exacts [.aevalIff B.closed', absurd (h₁.wEqZero_5 h hd) h₀,
    B.steps' _ (m.stepCondition_19 hc (h.lift ϱ.coe_nonneg))]

open Classical in
theorem distLeMul_35 (x : PartitionPath MixedAlphabetIndex) :
    dist (approx B x) (B.G (m.F ((if x.IsFiltrationOn I then x else .zero).lift ϱ I)) ⊞₂
      B.G' (m.F ((if x.IsFiltrationOn I then .zero else x).lift ϱ I'))) ≤ 2 * η := by
  have h₁ := B.small
  have h₂ := B.qNeAeval
  have h₃ := (valueNonneg _).trans h₁
  rw [approx]
  split_ifs with h₀ h h
  · subst h₀
    have := distBound 0 0 (B.G (ϱ • m.top I)) (B.G' (ϱ • m.top I'))
    rw [boxEqTop, dist_comm 0 (B.G _), dist_comm 0 (B.G' _)] at this
    rw [aevalIffEqTop, aevalIffEqTop]
    exact this.trans (by rw [two_mul]; exact add_le_add h₁ h₂)
  · exact absurd (h₀ ▸ PartitionPath.aevalIff_6) h
  · rw [aevalIffEqTop, distIdentity_4]; linarith
  · rw [aevalIffEqTop, boxMidIdentityEq, distIdentity_4]; linarith

theorem IsAdmissibleSubringCondition.tendstoGtApprox {J : ColumnFunctional MixedAlphabetIndex} (hJImpl : m.IsAdmissibleSubringCondition J) (hd : Disjoint I I')
    (B : ∀ n : ℕ, SubMassClosedStepsData (m.uniformMordellCountSharpEqRoot I) (m.uniformMordellCountSharpEqRoot I') (m.top I) (m.top I') n (1 / (n + 1)))
    {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : FilteredColumnSystem MixedAlphabetIndex ρ κ)
    (hs : s.IsAdmissible fun x => x.IsFiltrationOn I ∨ x.IsFiltrationOn I') :
    Tendsto (fun n => integratedColumnRank (approx (B n)) s) atTop (𝓝 (J s)) := by
  classical
  obtain ⟨v, x, β⟩ := s
  have hvImpl : GaussianRealCondition v := hs.2
  set y : κ → PartitionPath MixedAlphabetIndex := fun i => if (x i).IsFiltrationOn I then x i else .zero with hy₀
  set y' : κ → PartitionPath MixedAlphabetIndex := fun i => if (x i).IsFiltrationOn I then .zero else x i with hDepIdentity_10
  have hy : ∀ i, (y i).IsFiltrationOn I := fun i => by
    simp only [hy₀]; split_ifs with h
    exacts [h, PartitionPath.aevalIff_6]
  have hy' : ∀ i, (y' i).IsFiltrationOn I' := fun i => by
    simp only [hDepIdentity_10]; split_ifs with h
    exacts [PartitionPath.aevalIff_6, (hs.1 i).resolve_left h]
  have sum : (fun i => (y i).add (y' i)) = x := funext fun i => by
    simp only [hy₀, hDepIdentity_10]; split_ifs
    exacts [PartitionPath.aevalIffEqX _, (PartitionPath.add_comm' _ _).trans (PartitionPath.aevalIffEqX _)]
  have on : FilteredColumnSystem.IsSupportedOn ⟨v, x, β⟩ (I ∪ I') := fun i => sum ▸ (hy i).add (hy' i) hd
  obtain ⟨realInProof_75, hEventuallyAtTop⟩ := eventually_atTop.1 ((eventually_ge_atTop (0 : ℝ)).and
    ((eventually_all.2 fun i => (hy i).atTopLift).and
      (eventually_all.2 fun i => (hy' i).atTopLift)))
  have h₀ := (hEventuallyAtTop realInProof_75 le_rfl).1
  have ch := fun ϱ h => (hEventuallyAtTop ϱ h).2.1
  have ch' := fun ϱ h => (hEventuallyAtTop ϱ h).2.2
  have lim : Tendsto (fun ϱ => m.liftInProof_19 v y y' β I I' ϱ ϱ) atTop (𝓝 (J ⟨v, x, β⟩)) := by
    refine (hJImpl ⟨v, x, β⟩ (I ∪ I') ⟨fun i => ⟨_, on i⟩, hvImpl⟩ on).congr' ?_
    filter_upwards [eventually_ge_atTop realInProof_75] with ϱ hLamBound_3
    rw [m.liftIdentity_22 β hd hy hy' h₀ ch ch' hLamBound_3, sum]
  have err : Tendsto (fun n : ℕ => 2 * (Fintype.card ρ + Fintype.card κ : ℝ) * (1 / (n + 1))) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 * (Fintype.card ρ + Fintype.card κ : ℝ))
  have isOpenMemTarget : ∀ n : ℕ, |integratedColumnRank (approx (B n)) ⟨v, x, β⟩ - jd v (fun i => (B n).G (m.F ((y i).lift (n : ℝ≥0) I)) ⊞₂
      (B n).G' (m.F ((y' i).lift (n : ℝ≥0) I'))) β| ≤ Fintype.card κ * (2 * (1 / (n + 1))) := fun n => by
    rw [diteEqLeftOfFintypeGt]
    refine (subLeDist_8 (B n).mass hvImpl _ _ β).trans ?_
    simpa using Finset.sum_le_card_nsmul Finset.univ _ _ fun i _ => distLeMul_35 (B n) (x i)
  have largeImpl : ∀ᶠ n : ℕ in atTop, realInProof_75 ≤ (n : ℝ≥0) := tendsto_natCast_atTop_atTop.eventually_ge_atTop realInProof_75
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using err.const_sub (J ⟨v, x, β⟩))
    (by simpa using (lim.comp tendsto_natCast_atTop_atTop).add err) ?_ ?_
  · filter_upwards [largeImpl] with n hn
    have h₁ := (m.liftMemIcc β hvImpl hd hy hy' h₀ ch ch' lim hn (B n)).1
    have h₂ := (abs_le.1 (isOpenMemTarget n)).1
    simp only [one_div] at h₁ h₂
    linarith
  · filter_upwards [largeImpl] with n hn
    have h₁ := (m.liftMemIcc β hvImpl hd hy hy' h₀ ch ch' lim hn (B n)).2
    have h₂ := (abs_le.1 (isOpenMemTarget n)).2
    simp only [one_div, NNReal.coe_natCast] at h₁ h₂
    linarith

end GaussianSeedModel
end ArithmeticProofFramework
