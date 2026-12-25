module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.CellFunctionalCalculus.FrobeniusLimitApproximation.CeilIntCastCoeffXAddOnePow
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Cone
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SL2Representations.DistBound
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.DetNeZeroOnePoint
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.IsClosed
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.SqEqSqValueNonnegLe

@[expose] public section

open Filter Topology
open scoped BigOperators NNReal
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.CeilSubOneCeilIntCastTheory
open BinaryForms FiniteMassSubmoduleSystem RadialMetricAction ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.SubAddChooseEqTheory

section Limits
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

theorem aLeStep {A : M.Sub Unit} {x : ℕ → M.F} {x₀ : M.F} (hx : Tendsto x atTop (𝓝 x₀)) {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0)) {a : ℝ} (h : ∀ᶠ n in atTop, RealValuedLattice.rel A ((x n).step a) ≤ ε n) : A ≤ x₀.step a := by
  rw [x₀.left a]
  refine le_iInf₂ fun c hc => RealValuedLattice.aLeB ?_
  obtain ⟨r, hr, rfl⟩ : ∃ r > 0, c = a - r := ⟨a - c, sub_pos.2 hc, by ring⟩
  have lim : Tendsto (fun n => ε n + dist (x n) x₀ ^ 2 / r ^ 2) atTop (𝓝 0) := by
    simpa using hε.add (((hx.dist (tendsto_const_nhds (x := x₀))).pow 2).div_const (r ^ 2))
  refine ge_of_tendsto lim (h.mono fun n hn => (RealValuedLattice.relBound_2 _ _ _).trans (add_le_add hn ?_))
  exact (le_div_iff₀' (by positivity)).2 (L2Filtration.relLeDist (x n) x₀ a hr)

theorem tendstoGtDist_7 {z : M.F} (hz : ∀ a, z.step a = z.step (⌈a⌉ : ℤ)) :
    Tendsto (fun R : ℕ => dist (roundedTruncation R z) z) atTop (𝓝 0) := by
  refine (L2Filtration.tendstoGtDist_2 z).congr fun R => ?_
  rw [dist_comm]
  congr 1
  refine L2Filtration.ext (funext fun a => ?_)
  rw [(rangeStepIdentity R z).1 a, stepIdentity_15, L2Filtration.stepIdentity, ← hz]
  simp only [Int.ceil_le, NNReal.coe_natCast, Int.cast_neg, Int.cast_natCast]

theorem tendstoGtIcc (G : SubalgebraEndIdemSupportIdentityData_2 M) :
    Tendsto (fun R : ℕ => FiniteMassSubmoduleSystem.finrankLeMinpoly (1 - G.degreeOfEqMinpoly (Set.Icc (-R : ℤ) R))) atTop (𝓝 0) := by
  have lim : Tendsto (fun R : ℕ => Finset.Icc (-R : ℤ) R) atTop atTop :=
    tendsto_atTop_finset_of_monotone (fun R R' h => Finset.Icc_subset_Icc (by omega) (by omega))
      fun i => ⟨i.natAbs, Finset.mem_Icc.2 (by omega)⟩
  refine (G.tendstoGtAtTop_14.comp lim).congr fun R => ?_
  refine congrArg (fun e => FiniteMassSubmoduleSystem.finrankLeMinpoly (1 - e)) (G.fEqG fun i => ?_)
  rw [sumIdentity_139, G.mulIdentity_88]
  simp only [Finset.mem_Icc, Set.mem_Icc]

theorem relLeSub {u e : M.toSubmoduleSystem.subalgebraEnd} {P B : M.Sub Unit} (h : ∀ v ∈ analyticAtIdentity P, e.1 v = v → u.1 v ∈ analyticAtIdentity B) :
    RealValuedLattice.rel (P.subInProof_3 u : M.Sub Unit) B ≤ FiniteMassSubmoduleSystem.finrankLeMinpoly (1 - e) := by
  have le : (P ⊓ SubmoduleSystem.Sub.subInProof_18 (1 - e) ⊥).subInProof_3 u ≤ B ⊔ ⊥ := by
    rintro _ ⟨x, hx, rfl⟩
    have : (1 - e).1 (x ()) = 0 := congrFun (SubmoduleSystem.Sub.subIff_3.1 hx.2) ()
    exact hALe le_sup_left (h _ hx.1 (sub_eq_zero.1 this).symm)
  have := relLeCard u inf_le_left le
  rw [FiniteMassSubmoduleSystem.rank_bot, subIdentity_6 (1 - e) P] at this
  linarith [powLePowLeftSuccLeSuccLe (submoduleSystemSubLe (1 - e) P), stabEq (1 - e)]
end Limits

variable {p : ℕ} [Fact p.Prime] {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)}

@[simp] theorem subfieldEqA (a b c : M.F) : onePointZMod_8 a b c ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) = a := by simp [onePointZMod_8]
@[simp] theorem subfieldEqB (a b c : M.F) : onePointZMod_8 a b c ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) = b := by simp [onePointZMod_8]
@[simp] theorem onePointEqC (a b c : M.F) : onePointZMod_8 a b c OnePoint.infty = c := by simp [onePointZMod_8]

theorem subfieldIff_5 {v : OnePoint (PrimeFieldClosure p)} :
    v ∈ onePointZMod_3 p ↔ v = (0 : PrimeFieldClosure p) ∨ v = (1 : PrimeFieldClosure p) ∨ v = OnePoint.infty := by simp [onePointZMod_3]

theorem sumEqIdealInclusion (f : OnePoint (PrimeFieldClosure p) → ℝ) :
    ∑ v ∈ onePointZMod_3 p, f v = f (0 : PrimeFieldClosure p) + f (1 : PrimeFieldClosure p) + f OnePoint.infty := by
  classical
  rw [onePointZMod_3, Finset.sum_insert (by simp), Finset.sum_pair (by simp), add_assoc]

theorem subfieldOnePointEq (T : ComplIsComplStepRevData M) (t : PrimeFieldClosure p) :
    frobeniusLimit p (onePointZMod_3 p) (onePointZMod_8 T.x₀ T.x₁ T.x') t = T.valuationLePow_3.saturatedFiltration.fiber (t, 1) := by
  refine singleLeSumZeroLeEq p _ _ _ T.valuationLePow_3 ![(0 : PrimeFieldClosure p), OnePoint.infty, (1 : PrimeFieldClosure p)] (fun v => ?_) (fun v => ?_) fun v => ?_
  · simp [subfieldIff_5]
    tauto
  · fin_cases v <;> simp [Data.natDegreeNeEval, ComplIsComplStepRevData.valuationLePow_3, ComplIsComplStepRevData.rangeBound, homogeneousCoords]
  · fin_cases v <;> simp [ComplIsComplStepRevData.valuationLePow_3]

theorem distBound_141 (a b c a' b' c' : M.F) (s : OnePoint (PrimeFieldClosure p)) :
    dist (frobeniusLimit p (onePointZMod_3 p) (onePointZMod_8 a b c) s) (frobeniusLimit p (onePointZMod_3 p) (onePointZMod_8 a' b' c') s) ≤
      dist a a' + dist b b' + dist c c' := by
  simpa [sumEqIdealInclusion] using distBound_8 p (onePointZMod_3 p) (onePointZMod_8 a b c) (onePointZMod_8 a' b' c') s

theorem stepBoundInProof_16 {a b c a' b' c' : M.F} {α β γ : ℝ} (ha : ∀ r, a.step r ≤ a'.step (r - α))
    (hb : ∀ r, b.step r ≤ b'.step (r - β)) (hc : ∀ r, c.step r ≤ c'.step (r - γ)) (s : OnePoint (PrimeFieldClosure p)) (r : ℝ) :
    (frobeniusLimit p (onePointZMod_3 p) (onePointZMod_8 a b c) s).step r ≤ (frobeniusLimit p (onePointZMod_3 p) (onePointZMod_8 a' b' c') s).step (r - (α + β + γ)) := by
  classical
  let k : OnePoint (PrimeFieldClosure p) → ℝ := fun v => if v = (0 : PrimeFieldClosure p) then α else if v = (1 : PrimeFieldClosure p) then β else γ
  have sum : ∑ v ∈ onePointZMod_3 p, k v = α + β + γ := by simp [sumEqIdealInclusion, k]
  rw [← L2Filtration.natAbsEqStep, ← sum, ← natAbsIdentity_7]
  refine stepBoundInProof_9 p _ _ _ s (fun v hvImpl => ?_) r
  rcases subfieldIff_5.1 hvImpl with rfl | rfl | rfl <;> simpa [k]

theorem powEqSubfield (a b c : M.F) (e : ℕ) (t : PrimeFieldClosure p) :
    frobeniusLimit p (onePointZMod_3 p) (onePointZMod_8 ((p : ℝ≥0) ^ e • a) ((p : ℝ≥0) ^ e • b) ((p : ℝ≥0) ^ e • c)) t =
      (p : ℝ≥0) ^ e • frobeniusLimit p (onePointZMod_3 p) (onePointZMod_8 a b c) (t ^ p ^ e : PrimeFieldClosure p) := by
  classical
  have nodes : ({((0 : ZMod p) : OnePoint (ZMod p)), ((1 : ZMod p) : OnePoint (ZMod p)), OnePoint.infty} :
      Finset (OnePoint (ZMod p))).map (onePointEmbedding p) = onePointZMod_3 p := by
    rw [Finset.map_insert, Finset.map_insert, Finset.map_singleton, zModEqOnePoint, evalIdentity_34, onePointIdentity_4, onePointZMod_3]
  have h := powIdentity_16 p (onePointZMod_8 a b c) ((Frobenius.ofPerfectRing (PrimeFieldClosure p) p).up e t)
    {((0 : ZMod p) : OnePoint (ZMod p)), ((1 : ZMod p) : OnePoint (ZMod p)), OnePoint.infty} e
  rw [pNeNatDegree, Frobenius.sIdentity_7, nodes, PerfectRingInfiniteTheory_2.valuationBoundEqOnePoint] at h
  rw [← h]
  refine rangeConditionOnePointEq p _ _ _ _ fun v hvImpl => ?_
  rcases subfieldIff_5.1 hvImpl with rfl | rfl | rfl <;> simp

variable (G : SubalgebraEndIdemSupportIdentityData_2 M) {b : M.F} (int : ∀ a, b.step a = b.step (⌈a⌉ : ℤ))
include int

theorem tendstoGtLab_3 (t : PrimeFieldClosure p) :
    Tendsto (fun R => (lab G b R).valuationLePow_3.saturatedFiltration.fiber (t, 1)) atTop (𝓝 (frobeniusLimit p (onePointZMod_3 p) (onePointZMod_8 (mvPolynomialInProof_3 G) b (natAbsInProof_2 G)) t)) := by
  have lim := ((tendstoGtDist_7 (z := mvPolynomialInProof_3 G) fun a => by rw [mvPolynomialIdentity_53, mvPolynomialIdentity_53, Int.ceil_intCast]).add
    (tendstoGtDist_7 int)).add (tendstoGtDist_7 (z := natAbsInProof_2 G) fun a => by rw [natAbsEqSub, natAbsEqSub, Int.ceil_intCast])
  rw [add_zero, add_zero] at lim
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun R => ?_) lim)
  rw [← subfieldOnePointEq]
  exact distBound_141 ..

theorem mvPolynomialIdentity_81 (low : ∀ n, AntiCondition (fun l : ℤ => b.step l) n (G.instMulIdentityCard (stabInProof_2 (PrimeFieldClosure p) (-1) (-1) n))) {t : PrimeFieldClosure p}
    (h₀ : t ≠ 0) (h₁ : t ≠ 1) {u : M.toSubmoduleSystem.subalgebraEndˣ} (hu : u.1 = G.instMulIdentityCard fun H => t⁻¹ ^ H) :
    frobeniusLimit p (onePointZMod_3 p) (onePointZMod_8 (mvPolynomialInProof_3 G) b (natAbsInProof_2 G)) t = subalgebraEndStep u b := by
  have natAbsIsNonarchimedean : ∀ l : ℤ, (b.step l).subInProof_3 u.1 ≤ (frobeniusLimit p (onePointZMod_3 p) (onePointZMod_8 (mvPolynomialInProof_3 G) b (natAbsInProof_2 G)) t).step l := fun l => by
    refine aLeStep (tendstoGtLab_3 G int t) (tendstoGtIcc G) ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop l] with R hR
    exact relLeSub fun v hb hvImpl => hu ▸ powMemLab G low hvImpl hR hb h₀ h₁
  refine (L2Filtration.xEqY_5 (fun a => ?_) (le_of_eq ?_)).symm
  · rw [stepIdentity_6, int]
    exact (natAbsIsNonarchimedean _).trans (L2Filtration.anti _ (Int.le_ceil a))
  · rw [sumIdentity_12, sumEqIdealInclusion, subfieldEqA, subfieldEqB, onePointEqC, add_right_comm, mvPolynomialEqZero_20, zero_add]
    rw [subalgebraEndStep, FiniteMassSubmoduleSystem.mapFiltration, L2Filtration.measurableSndEq]

end ArithmeticProofFramework.PrimePowerModules.CeilSubOneCeilIntCastTheory
