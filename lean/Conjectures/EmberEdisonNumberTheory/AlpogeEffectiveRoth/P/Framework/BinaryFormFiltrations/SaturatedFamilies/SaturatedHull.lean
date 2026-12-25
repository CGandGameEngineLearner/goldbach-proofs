module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.Data
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.ExistsIdealMvPolynomial
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.IsUnitGtElim

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace BinaryForms
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

namespace Data
variable {k : ℕ} (D : Data M k)

private theorem monotoneGtStep (v : Fin k) : Monotone fun j : ℕ => (D.z v).step (D.R v - j) :=
  fun _ _ h => (D.z v).anti (sub_le_sub_left (Nat.cast_le.2 h) _)

private theorem stepIdentity_68 (e : ℕ) :
    D.sections e = ⨅ v, DetFinTwoValSuccTheory.existsIdealMvPolynomial (D.g v) (fun j : ℕ => (D.z v).step (D.R v - j)) e := rfl

private theorem mulEqSum_14 : 2 * D.sumR = ∑ v, 2 * D.R v := Finset.mul_sum _ _ _

theorem comapSubmoduleIdentity_11 (e : ℕ) : D.sections e = ⨅ v, (mulEqPrime (D.z v) (D.R v)).comap (matrixInProof_66 (D.g v) (2 * D.R v) e) :=
  iInf_congr fun v => DetFinTwoValSuccTheory.comapSubmoduleIdentity_28 (D.det v) (D.monotoneGtStep v) (q := 2 * D.R v)
    (by rw [← (D.int v).2.1]; congr 1; push_cast; ring) e

theorem famInProof_28 : GradedFamily.FamIsSaturatedCondition D.sections := fun α β e => le_iInf fun v =>
  (SubmoduleSystem.Sub.monoIdentity _ (iInf_le _ v)).trans (DetFinTwoValSuccTheory.hIdentityMatrixIdentity (D.det v) (D.monotoneGtStep v) α β e)

theorem comapSubmoduleIdentity_5 {α β : K} (h : D.subalgebraMvPolynomial (β, -α)) (e : ℕ) : (D.sections (e + 1)).comap (linearMulMatrix α β e) = D.sections e := by
  rw [stepIdentity_68, stepIdentity_68, FiniteMassSubmoduleSystem.comap_iInfImpl]
  exact iInf_congr fun v => DetFinTwoValSuccTheory.comapSubmoduleIdentity_23 (D.det v) (D.monotoneGtStep v)
    (by simpa [natDegreeNeEval, sub_eq_add_neg] using h.2 v) e

private theorem comapSubmoduleIdentity_72 {p : K × K} (hp : D.subalgebraMvPolynomial p) (e : ℕ) :
    (D.sections (e + 1)).comap (linearMulMatrix p.2 (-p.1) e) = D.sections e := by
  have h := D.comapSubmoduleIdentity_5 (α := -p.2) (β := p.1) (by simpa using hp) e
  have neg : linearMulMatrix p.2 (-p.1) e = (-1 : K) • linearMulMatrix (-p.2) p.1 e := by
    ext i j
    simp only [linearMulMatrix, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> ring
  rw [neg, SubmoduleSystem.Sub.comapSubmoduleIdentity_6 isUnit_one.neg, h]

private theorem natDegreeLeMul_2 : D.vanishingPoly.natDegree ≤ 2 * D.sumR := by
  rw [mulEqSum_14]
  exact (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun v _ => ValInjValAddNatTheory.natDegreeLeN _ _ _)

private theorem submoduleSystemSub_21 (e : ℕ) : SubmoduleSystem.Sub.comap (M := M.toSubmoduleSystem) (polyMulMatrix D.vanishingPoly e (e + 2 * D.sumR)) ⊥ = ⊥ :=
  submoduleSystemSub_5 (ComapEqTruncTheory.prodNeZero _ D.det) e _ D.natDegreeLeMul_2

private theorem submoduleSystemSub_23 (e : ℕ) :
    SubmoduleSystem.Sub.map (M := M.toSubmoduleSystem) (ComapEqTruncTheory.matrixInProof_389 D.g (fun v => 2 * D.R v) (e + 2 * D.sumR)) ⊤ = ⊤ ∧
      SubmoduleSystem.Sub.comap (M := M.toSubmoduleSystem) (ComapEqTruncTheory.matrixInProof_389 D.g (fun v => 2 * D.R v) (e + 2 * D.sumR)) ⊥ =
        SubmoduleSystem.Sub.map (polyMulMatrix D.vanishingPoly e (e + 2 * D.sumR)) ⊤ := by
  rw [mulEqSum_14]
  exact matrixInProof_160 D.g D.det D.pairwise_point_ne (fun v => 2 * D.R v) e

private theorem lamIdentity_21 (e : ℕ) : D.sections e = (ComapEqTruncTheory.subInProof_132 (fun v => 2 * D.R v) fun v =>
    mulEqPrime (D.z v) (D.R v)).comap (ComapEqTruncTheory.matrixInProof_389 D.g (fun v => 2 * D.R v) e) := by
  rw [ComapEqTruncTheory.comapSubmoduleIdentity_36, comapSubmoduleIdentity_11]

theorem submoduleSystemSub_25 (e : ℕ) :
    SubmoduleSystem.Sub.map (M := M.toSubmoduleSystem) (polyMulMatrix D.vanishingPoly e (e + 2 * D.sumR)) ⊤ ≤ D.sections (e + 2 * D.sumR) := by
  rw [← (D.submoduleSystemSub_23 e).2, lamIdentity_21]
  exact SubmoduleSystem.Sub.monotoneSetoid _ bot_le

private theorem comapSubmoduleEqTop_3 (e : ℕ) : (D.sections (e + 2 * D.sumR)).comap (polyMulMatrix D.vanishingPoly e (e + 2 * D.sumR)) = ⊤ :=
  top_unique (SubmoduleSystem.Sub.comapSubmoduleIff.1 (D.submoduleSystemSub_25 e))

private theorem depEqConstantCoeff (p : K × K) (A : M.Sub (Fin 0)) : A.map (monomialRow p 0) = ⊥ := by
  rw [SubmoduleSystem.Sub.sIdentity_2 A ⊥, SubmoduleSystem.Sub.subEqBot_2]

theorem matrixZModIdentity_5 {p : K × K} (hp : D.subalgebraMvPolynomial p) (e : ℕ) :
    FiniteMassSubmoduleSystem.rank (M := M) ((D.sections e).map (monomialRow p e)) = D.matrixZMod e := by
  rcases e with _ | e
  · rw [depEqConstantCoeff, FiniteMassSubmoduleSystem.rank_bot, matrixZMod, sub_self]
  · rw [matrixZMod, ValCastSuccValSuccTheory.comapSubmoduleEq hp.1 (D.sections (e + 1)), D.comapSubmoduleIdentity_72 hp, Nat.add_sub_cancel, add_sub_cancel_right]

theorem monotoneGt_2 {p : K × K} (hp : p ≠ 0) : Monotone fun e => (D.sections e).map (monomialRow p e) :=
  ValCastSuccValSuccTheory.depMemFinsupp_2 D.famInProof_28 hp

private theorem addEqSum_23 (e : ℕ) :
    FiniteMassSubmoduleSystem.rank (D.sections (e + 2 * D.sumR)) = e * M.mass + ∑ v, ((D.z v).firstMoment + D.R v * M.mass) := by
  obtain ⟨gEqInl, ker⟩ := D.submoduleSystemSub_23 e
  rw [ComapEqTruncTheory.comapSubmoduleInfCommEq (D.submoduleSystemSub_21 e) ker, comapSubmoduleEqTop_3, lamIdentity_21, SubmoduleSystem.Sub.comapSubmoduleEqSub, gEqInl,
    top_inf_eq, ComapEqTruncTheory.sumIdentity_140, FiniteMassSubmoduleSystem.rank_top_eq_card_mul_mass, Fintype.card_fin, add_comm]
  refine congrArg _ (Finset.sum_congr rfl fun v _ => ?_)
  rw [(D.int v).addEqRange, mulEqPrime, sumIdentity_7, Finset.sum_range]

private theorem matrixZModIdentity_40 {e : ℕ} (he : 2 * D.sumR < e) : D.matrixZMod e = M.mass := by
  obtain ⟨d, rfl⟩ : ∃ d, e = d + 1 + 2 * D.sumR := ⟨e - 1 - 2 * D.sumR, by omega⟩
  rw [matrixZMod, show d + 1 + 2 * D.sumR - 1 = d + 2 * D.sumR by omega, addEqSum_23, addEqSum_23]
  push_cast
  ring

theorem topIdentity_12 {p : K × K} (hp : D.subalgebraMvPolynomial p) {e : ℕ} (he : 2 * D.sumR < e) : (D.sections e).map (monomialRow p e) = ⊤ :=
  ComapEqTruncTheory.aEqB_9 le_top ((D.matrixZModIdentity_5 hp e).trans (D.matrixZModIdentity_40 he)).ge

theorem addEqSum_2 (e : ℕ) :
    FiniteMassSubmoduleSystem.rank (D.sections (e + 2 * D.sumR)) = e * M.mass + ∑ v, ((D.z v).firstMoment + D.R v * M.mass) := D.addEqSum_23 e

private theorem antitoneComapDistinct : Antitone D.sectionCoeffCountAt := fun _ _ h =>
  Int.toNat_le_toNat (by have := Int.ceil_mono h; omega)

private theorem iocEqComapDistinct (a : ℝ) : ∃ ε > 0, ∀ s ∈ Set.Ioc (a - ε) a, D.sectionCoeffCountAt s = D.sectionCoeffCountAt a := by
  refine ⟨a - (⌈a⌉ - 1), by linarith [Int.ceil_lt_add_one a], fun s hs => ?_⟩
  rw [sectionCoeffCountAt, sectionCoeffCountAt, Int.ceil_eq_iff.2 ⟨by simpa using hs.1, hs.2.trans (Int.le_ceil a)⟩]

private theorem mulLtComapDistinct : 2 * D.sumR < D.sectionCoeffCountAt (-D.sumR) := by
  rw [sectionCoeffCountAt, Int.ceil_neg, Int.floor_natCast]
  omega

private theorem comapDistinctEqZero_3 : D.sectionCoeffCountAt (D.sumR + 1) = 0 := by
  rw [sectionCoeffCountAt, Int.ceil_add_one, Int.ceil_natCast]
  omega

theorem stepGt_2 (p : K × K) (hp : D.subalgebraMvPolynomial p) : IsL2Filtration fun a => (D.sections (D.sectionCoeffCountAt a)).map (monomialRow p _) := by
  refine IsL2Filtration.lowInt (fun a b h => D.monotoneGt_2 hp.1 (D.antitoneComapDistinct h)) (fun a => ?_)
    ⟨_, D.topIdentity_12 hp D.mulLtComapDistinct⟩ ⟨D.sumR + 1, by rw [comapDistinctEqZero_3, depEqConstantCoeff]⟩
  obtain ⟨ε, hε, h⟩ := D.iocEqComapDistinct a
  exact ⟨ε, hε, fun s hs => by rw [h s hs]⟩
open Classical in
def ringHomBound (p : K × K) : M.F := if hp : D.subalgebraMvPolynomial p then (D.stepGt_2 p hp).toL2Filtration else 0
theorem stepEqComapDistinct {p : K × K} (hp : D.subalgebraMvPolynomial p) (a : ℝ) : (D.ringHomBound p).step a = (D.sections (D.sectionCoeffCountAt a)).map (monomialRow p _) := by
  simp [ringHomBound, hp]

theorem aIdentityFamEq (e : ℕ) : D.generatedSections e e = D.sections e := DetFinTwoValSuccTheory.aIdentity_22 _
theorem famLe {e e' : ℕ} (h : e ≤ e') : D.generatedSections e e' ≤ D.sections e' := DetFinTwoValSuccTheory.atomBoundNatDegreeXPowLe D.famInProof_28 h

private theorem matrixIdentity_837 {p : K × K} (hp : p ≠ 0) {e e' : ℕ} (h : e ≤ e') :
    (D.generatedSections e e').map (monomialRow p e') = (D.sections e).map (monomialRow p e) := DetFinTwoValSuccTheory.existsEqAddOfLeLeAntisymmEq hp h

private theorem eBoundFamLeLe {e e' E : ℕ} (h : e ≤ e') (h' : e' ≤ E) : D.generatedSections e E ≤ D.generatedSections e' E :=
  (DetFinTwoValSuccTheory.eBound_4 h h').trans (DetFinTwoValSuccTheory.iSupMonoLe (D.famLe h) E)

variable [Infinite K]

private theorem evalNeZero_10 {α β : K} (h : (α, β) ≠ 0) : ∃ p, D.subalgebraMvPolynomial p ∧ α * p.1 + β * p.2 ≠ 0 := by
  have : Infinite (OnePoint K) := .of_injective _ OnePoint.coe_injective
  have nodes : ∀ᶠ s : OnePoint K in cofinite, ∀ v, D.natDegreeNeEval v (homogeneousCoords s) ≠ 0 :=
    eventually_all.2 fun v => ValCastSuccValSuccTheory.addNeZero_2 fun h => D.det v (by
      obtain ⟨h₀, h₁⟩ := Prod.mk_eq_zero.1 h
      simp [Matrix.det_fin_two, h₀, h₁])
  obtain ⟨s, hs, hl⟩ := (nodes.and (ValCastSuccValSuccTheory.addNeZero_2 h)).exists
  exact ⟨homogeneousCoords s, ⟨valueNeZero_4 s, hs⟩, hl⟩

private theorem existsImp_2 : ∃ p, D.subalgebraMvPolynomial p := (D.evalNeZero_10 (α := 1) (β := 0) (by simp)).imp fun _ h => h.1

theorem addIdentity_271 {α β : K} (h : (α, β) ≠ 0) {e e' : ℕ} (he : e ≤ e') :
    D.generatedSections e (e' + 1) ⊓ (D.sections e').map (linearMulMatrix α β e') = (D.generatedSections e e').map (linearMulMatrix α β e') := by
  refine le_antisymm ?_ (le_inf ?_ (SubmoduleSystem.Sub.monoIdentity _ (D.famLe he)))
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le he
    obtain ⟨p, hp, hl⟩ := D.evalNeZero_10 h
    refine DetFinTwoValSuccTheory.addBound_175 (g := !![α, β; p.2, -p.1]) (fun h₀ => hl ?_) D.famInProof_28
      ⟨ValInjValAddNatTheory.natDegreeLeOne_2 _ _, ?_⟩ e j
    · rw [Matrix.det_fin_two_of] at h₀
      linear_combination -h₀
    · rintro d _ rfl
      exact (congrArg (SubmoduleSystem.Sub.comap · _) (matrixIdentity_30 p.2 (-p.1) d).symm).trans (D.comapSubmoduleIdentity_72 hp d)
  · rw [matrixIdentity_30]
    exact DetFinTwoValSuccTheory.eBound_3 he (by have := ComapEqTruncTheory.natDegreeLeOne α β; omega)

private theorem comapSubmoduleIdentity_58 {α β : K} (h : (α, β) ≠ 0) {e e' : ℕ} (he : e ≤ e') :
    (D.generatedSections e (e' + 1)).comap (linearMulMatrix α β e') ⊓ D.sections e' = D.generatedSections e e' := by
  have := congrArg (SubmoduleSystem.Sub.comap (linearMulMatrix α β e')) (D.addIdentity_271 h he)
  rwa [SubmoduleSystem.Sub.comapSubmoduleIdentity_3, SubmoduleSystem.Sub.algebraMapEqI, SubmoduleSystem.Sub.algebraMapEqI, ValCastSuccValSuccTheory.comapSubmoduleEqBot_3 h, sup_bot_eq, sup_bot_eq] at this

private theorem comapSubmoduleIdentity_52 {p : K × K} (hp : D.subalgebraMvPolynomial p) {e e' : ℕ} (he : e ≤ e') :
    (D.generatedSections e (e' + 1)).comap (linearMulMatrix p.2 (-p.1) e') = D.generatedSections e e' := by
  rw [← D.comapSubmoduleIdentity_58 (ValCastSuccValSuccTheory.valueNeZero_37 hp.1) he, left_eq_inf, ← D.comapSubmoduleIdentity_72 hp]
  exact SubmoduleSystem.Sub.monotoneSetoid _ (D.famLe (he.trans e'.le_succ))

theorem addEqMatrixZMod (e j : ℕ) : FiniteMassSubmoduleSystem.rank (D.generatedSections e (e + j)) = FiniteMassSubmoduleSystem.rank (D.sections e) + j * D.matrixZMod e := by
  obtain ⟨p, hp⟩ := D.existsImp_2
  induction j with
  | zero => simpa using congrArg FiniteMassSubmoduleSystem.rank (D.aIdentityFamEq e)
  | succ j ih =>
    rw [← add_assoc, ValCastSuccValSuccTheory.comapSubmoduleEq hp.1 (D.generatedSections e (e + j + 1)), D.comapSubmoduleIdentity_52 hp (Nat.le_add_right e j), ih,
      D.matrixIdentity_837 hp.1 (by omega), D.matrixZModIdentity_5 hp]
    push_cast
    ring

private theorem famLeLeOfEqEq {e e' : ℕ} (he : 2 * D.sumR < e) (h : e ≤ e') : D.generatedSections e e' = D.sections e' := by
  refine ComapEqTruncTheory.aEqB_9 (D.famLe h) (le_of_eq ?_)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [addEqMatrixZMod, D.matrixZModIdentity_40 he]
  obtain ⟨d, rfl⟩ : ∃ d, e = d + 2 * D.sumR := ⟨e - 2 * D.sumR, by omega⟩
  rw [add_right_comm, addEqSum_2, addEqSum_2]
  push_cast
  ring

omit [Infinite K] in
private theorem minLeAdd_3 (e : ℕ) {e' : ℕ} (h : e' ≠ 0) : min e (2 * D.sumR + 1) ≤ e' + 2 * D.sumR := by omega

theorem isSaturated_3 (e : ℕ) : (D.saturatedHullFamily e).IsSaturated := fun α β e' h => by
  rcases eq_or_ne e' 0 with rfl | heImpl
  · exact SubmoduleSystem.Sub.sIdentity_2 _ _
  have deg := D.natDegreeLeMul_2
  have lin := ComapEqTruncTheory.natDegreeLeOne α β
  have comm : polyMulMatrix D.vanishingPoly (e' + 1) (e' + 2 * D.sumR + 1) * linearMulMatrix α β e' =
      linearMulMatrix α β (e' + 2 * D.sumR) * polyMulMatrix D.vanishingPoly e' (e' + 2 * D.sumR) := by
    rw [matrixIdentity_30, matrixIdentity_30, ComapEqTruncTheory.eIdentity_2 _ (by omega), ComapEqTruncTheory.eIdentity_2 _ (by omega),
      mul_comm D.vanishingPoly]
  rw [saturatedHullFamily, saturatedHullFamily, add_right_comm e' 1, SubmoduleSystem.Sub.comapEqV, comm, ← SubmoduleSystem.Sub.comapEqV,
    ← D.comapSubmoduleIdentity_58 h (D.minLeAdd_3 e heImpl), SubmoduleSystem.Sub.comapSubmoduleIdentity_3, comapSubmoduleEqTop_3, inf_top_eq]

set_option linter.unusedSectionVars false in
theorem monotoneInProof_18 : Monotone D.saturatedHullFamily := fun e₁ e₂ h e' => by
  rcases eq_or_ne e' 0 with rfl | heImpl
  · exact (SubmoduleSystem.Sub.sIdentity_2 _ _).le
  · exact SubmoduleSystem.Sub.monotoneSetoid _ (D.eBoundFamLeLe (min_le_min_right _ h) (D.minLeAdd_3 e₂ heImpl))

set_option linter.unusedSectionVars false in
theorem botIdentity_3 (e' : ℕ) : D.saturatedHullFamily 0 e' = ⊥ := by
  have bot : D.generatedSections 0 (e' + 2 * D.sumR) = ⊥ :=
    (congrArg (DetFinTwoValSuccTheory.isUnitGtElim · _) (SubmoduleSystem.Sub.sIdentity_2 (D.sections 0) ⊥)).trans (DetFinTwoValSuccTheory.subEqBot_17 _ _)
  rw [saturatedHullFamily, Nat.zero_min, bot, submoduleSystemSub_21]

theorem topIdentity_5 {e : ℕ} (he : 2 * D.sumR < e) (e' : ℕ) : D.saturatedHullFamily e e' = ⊤ := by
  rcases eq_or_ne e' 0 with rfl | heImpl
  · exact SubmoduleSystem.Sub.sIdentity_2 _ _
  · rw [saturatedHullFamily, D.famLeLeOfEqEq (by omega) (D.minLeAdd_3 e heImpl), comapSubmoduleEqTop_3]

theorem ltOrGeLeTopLe {e e' : ℕ} (h : e ≤ e') : D.generatedSections e e' ≤ D.saturatedHullFamily e e' := by
  rcases lt_or_ge (2 * D.sumR) e with he | he
  · exact le_top.trans_eq (D.topIdentity_5 he e').symm
  · rw [saturatedHullFamily, min_eq_left (he.trans (Nat.le_succ _))]
    exact SubmoduleSystem.Sub.comapSubmoduleIff.1 (DetFinTwoValSuccTheory.eBound_3 h (by have := D.natDegreeLeMul_2; omega))

theorem leRflMonotoneLe {e e' : ℕ} (h : e' ≤ e) : D.sections e' ≤ D.saturatedHullFamily e e' :=
  (D.aIdentityFamEq e').ge.trans ((D.ltOrGeLeTopLe le_rfl).trans (D.monotoneInProof_18 h e'))

omit [Infinite K] in
private theorem mulNeZero_9 {p : K × K} (hp : D.subalgebraMvPolynomial p) : ValInjValAddNatTheory.val p (2 * D.sumR) D.vanishingPoly ≠ 0 := by
  have prod : ∀ s : Finset (Fin k), ValInjValAddNatTheory.val p (∑ v ∈ s, 2 * D.R v) (∏ v ∈ s, rowPolynomial (D.g v) 0 ^ (2 * D.R v)) ≠ 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [ValInjValAddNatTheory.rangeIdentity_11]
    | insert v s hvImpl ih =>
      rw [Finset.sum_insert hvImpl, Finset.prod_insert hvImpl, ValInjValAddNatTheory.algebraMapInProof_2 p (ValInjValAddNatTheory.natDegreeLeN _ _ _)
        ((natDegree_prod_le _ _).trans (Finset.sum_le_sum fun v _ => ValInjValAddNatTheory.natDegreeLeN _ _ _)),
        ValInjValAddNatTheory.matrixMatrixEqPow]
      exact mul_ne_zero (pow_ne_zero _ (hp.2 v)) ih
  rw [mulEqSum_14]
  exact prod _

omit [Infinite K] in
private theorem eqOrNeHeLe {p : K × K} (hp : D.subalgebraMvPolynomial p) (e e' : ℕ) :
    (D.saturatedHullFamily e e').map (monomialRow p e') ≤ (D.sections e).map (monomialRow p e) := by
  rcases eq_or_ne e' 0 with rfl | heImpl
  · exact (depEqConstantCoeff p _).trans_le bot_le
  rw [← SubmoduleSystem.Sub.smulMemMapSmulEq (D.mulNeZero_9 hp).isUnit, ← DetFinTwoValSuccTheory.mulEqEval_2 p D.natDegreeLeMul_2 rfl,
    ← SubmoduleSystem.Sub.hIdentity]
  refine (SubmoduleSystem.Sub.monoIdentity _ (SubmoduleSystem.Sub.comapSubmoduleLeB _ _)).trans ?_
  rw [D.matrixIdentity_837 hp.1 (D.minLeAdd_3 e heImpl)]
  exact D.monotoneGt_2 hp.1 (min_le_left _ _)

private theorem antisymmSubmoduleSystemEq {p : K × K} (hp : D.subalgebraMvPolynomial p) (e : ℕ) :
    (D.saturatedHullFamily e e).map (monomialRow p e) = (D.sections e).map (monomialRow p e) :=
  (D.eqOrNeHeLe hp e e).antisymm (SubmoduleSystem.Sub.monoIdentity _ (D.leRflMonotoneLe le_rfl))

def saturatedHull (e : ℕ) : SaturatedFamily M := ⟨D.saturatedHullFamily e, D.isSaturated_3 e⟩

private theorem isSaturatedIdentity_6 (e : ℕ) {p : K × K} (hp : D.subalgebraMvPolynomial p) : (D.saturatedHull e).fiber p = (D.sections e).map (monomialRow p e) :=
  le_antisymm (iSup_le (D.eqOrNeHeLe hp e)) (le_iSup_of_le (α := M.Sub Unit) e (D.antisymmSubmoduleSystemEq hp e).ge)

theorem isSaturatedEqMatrixZMod (e : ℕ) : (D.saturatedHull e).rank = D.matrixZMod e := by
  obtain ⟨p, hp⟩ := D.existsImp_2
  rw [← SaturatedFamily.tendstoNhdsUniqueEq _ hp.1, D.isSaturatedIdentity_6 e hp, D.matrixZModIdentity_5 hp]

theorem isSaturated_2 (e : ℕ) : (D.saturatedHull e).HasFiniteDegree := by
  refine ⟨e * D.matrixZMod e - FiniteMassSubmoduleSystem.rank (D.sections e), Set.forall_mem_range.2 fun j => ?_⟩
  refine ((D.saturatedHull e).monotoneGtMul (Nat.le_add_left j e)).trans ?_
  have low : FiniteMassSubmoduleSystem.rank (D.generatedSections e (e + j)) ≤ FiniteMassSubmoduleSystem.rank ((D.saturatedHull e).b (e + j)) :=
    FiniteMassSubmoduleSystem.powLePowLeftSuccLeSuccLe (D.ltOrGeLeTopLe (Nat.le_add_right e j))
  rw [addEqMatrixZMod] at low
  simp only [isSaturatedEqMatrixZMod, Nat.cast_add]
  linarith

theorem isSaturatedIdentity (e : ℕ) {p : K × K} (hp : p ≠ 0) : (D.saturatedHull e).fiber p = (D.saturatedHullFamily e e).map (monomialRow p e) := by
  refine (ComapEqTruncTheory.aEqB_9 (le_iSup (α := M.Sub Unit) (fun e' => ((D.saturatedHull e).b e').map (monomialRow p e')) e)
    (le_of_eq ?_)).symm
  obtain ⟨p', hp'⟩ := D.existsImp_2
  rw [show (⨆ e', _) = (D.saturatedHull e).fiber p from rfl, SaturatedFamily.tendstoNhdsUniqueEq _ hp, isSaturatedEqMatrixZMod, ← D.matrixZModIdentity_5 hp', ← D.antisymmSubmoduleSystemEq hp']
  rcases e with _ | e
  · rw [depEqConstantCoeff, depEqConstantCoeff]
  · exact ((D.saturatedHull _).satAddSubCancelRight hp'.1 e).trans ((D.saturatedHull _).satAddSubCancelRight hp e).symm

theorem isSaturatedIdentity_2 (e : ℕ) {p : K × K} (hp : D.subalgebraMvPolynomial p) : (D.saturatedHull e).fiber p = (D.sections e).map (monomialRow p e) :=
  D.isSaturatedIdentity_6 e hp

private theorem comapSubmoduleIdentity_75 {g : Matrix (Fin 2) (Fin 2) K} (hoff : D.subalgebraMvPolynomial (onePointMatrix g)) {e e' : ℕ} (he : e ≤ e')
    (q : ℕ) : (D.generatedSections e (e' + q)).comap (polyMulMatrix (rowPolynomial g 0 ^ q) e' (e' + q)) = D.generatedSections e e' := by
  induction q with
  | zero => exact (congrArg (SubmoduleSystem.Sub.comap · _) (ComapEqTruncTheory.oneIdentity_11 e')).trans (SubmoduleSystem.Sub.comapIffValuation_4 _)
  | succ q ih =>
    have step := D.comapSubmoduleIdentity_52 hoff (he.trans (Nat.le_add_right e' q))
    rw [onePointMatrix, neg_neg, matrixIdentity_30] at step
    rw [pow_succ', ← ComapEqTruncTheory.eIdentity_2 _ (e' := e' + q) (by have := ValInjValAddNatTheory.natDegreeLeN g 0 q; omega),
      ← SubmoduleSystem.Sub.comapEqV, ← ih]
    exact congrArg _ step

theorem addEqIsSaturated {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (hoff : D.subalgebraMvPolynomial (onePointMatrix g)) (e q j : ℕ) (hj : q ≤ j) :
    (D.generatedSections e (e + j)).map (matrixInProof_66 g q _) = (D.saturatedHull e).supportMemIdeal g q := by
  refine ComapEqTruncTheory.aEqB_9 ?_ (le_of_eq ?_)
  · refine (SubmoduleSystem.Sub.monoIdentity _ (D.ltOrGeLeTopLe (Nat.le_add_right e j))).trans ?_
    rw [ComapEqTruncTheory.comapSubmoduleIdentity_19 hg]
    exact le_iSup (α := M.Sub _) (fun n => (((D.saturatedHull e).b n).comap (symPowMatrix g n)).map (trunc K q n)) (e + j)
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj
    have count := ComapEqTruncTheory.comapSubmoduleInfCommEq (submoduleSystemSub_5 (pow_ne_zero q (ValInjValAddNatTheory.matrixMatrixNeZero hg)) (e + i) q
      (ValInjValAddNatTheory.natDegreeLeN g 0 q)) (DetFinTwoValSuccTheory.comapSubmoduleEqSub_4 hg q (e + i)) (D.generatedSections e (e + i + q))
    rw [D.comapSubmoduleIdentity_75 hoff (Nat.le_add_right e i), add_assoc, addEqMatrixZMod, addEqMatrixZMod, Nat.cast_add] at count
    rw [SaturatedFamily.mulIdentity_17 _ hg, isSaturatedEqMatrixZMod]
    linarith

theorem isSaturatedBound {e : ℕ} {𝔟 : SaturatedFamily M} (h : D.sections e ≤ 𝔟.b e) : D.saturatedHull e ≤ 𝔟 := by
  obtain ⟨p, hp⟩ := D.existsImp_2
  have below : ∀ d ≤ e, D.sections d ≤ 𝔟.b d := fun d hd => Nat.decreasingInduction (fun d _ ih => by
    rw [← D.comapSubmoduleIdentity_72 hp, ← 𝔟.sat _ _ d (ValCastSuccValSuccTheory.valueNeZero_37 hp.1)]
    exact SubmoduleSystem.Sub.monotoneSetoid _ ih) h hd
  refine SaturatedFamily.iffIffConst.2 fun e' => ?_
  rcases eq_or_ne e' 0 with rfl | heImpl
  · exact (SubmoduleSystem.Sub.sIdentity_2 _ _).le
  rw [← (ComapEqTruncTheory.satMkEqZero 𝔟 (fun v => 2 * D.R v) D.det).comap_eq e' (e' + 2 * D.sumR) (by rw [mulEqSum_14])]
  exact SubmoduleSystem.Sub.monotoneSetoid _ ((DetFinTwoValSuccTheory.iSupMonoLe (below _ (min_le_left _ _)) _).trans
    (DetFinTwoValSuccTheory.atomBoundNatDegreeXPowLe 𝔟.sat.mul (D.minLeAdd_3 e heImpl)))

set_option linter.unusedSectionVars false in
theorem submoduleSystem_2 {𝒰 : Set (M.Sub Unit)} (h : ∀ v a, SubmoduleSystem.GeneratedBy 𝒰 Unit ((D.z v).step a)) (e e' : ℕ) :
    SubmoduleSystem.GeneratedBy 𝒰 (Fin e') (D.saturatedHullFamily e e') ∧ SubmoduleSystem.GeneratedBy 𝒰 (Fin e') (D.sections e') := by
  have word : ∀ n, SubmoduleSystem.GeneratedBy 𝒰 (Fin n) (D.sections n) := fun n =>
    DetFinTwoValSuccTheory.submoduleSystemSub fun v => (DetFinTwoValSuccTheory.submoduleSystemSub fun j => (h v _).comap _).map _
  exact ⟨(DetFinTwoValSuccTheory.submoduleSystemSub_12 fun i => (word _).map _).comap _, word e'⟩

theorem rangeGtIsSaturated : (Set.range fun a => D.saturatedHull (D.sectionCoeffCountAt a)).Finite := by
  refine ((Set.finite_Iic (2 * D.sumR + 1)).image D.saturatedHull).subset (Set.range_subset_iff.2 fun a => ?_)
  refine ⟨min (D.sectionCoeffCountAt a) (2 * D.sumR + 1), Set.mem_Iic.2 (min_le_right _ _), SaturatedFamily.ext (funext fun e' => ?_)⟩
  simp only [saturatedHull, saturatedHullFamily]
  rw [min_assoc, min_self]
theorem antitoneGtIsSaturated : Antitone fun a => D.saturatedHull (D.sectionCoeffCountAt a) := fun _ _ h => D.monotoneInProof_18 (D.antitoneComapDistinct h)
theorem iocEqIsSaturated (a : ℝ) : ∃ ε > 0, ∀ s ∈ Set.Ioc (a - ε) a, D.saturatedHull (D.sectionCoeffCountAt s) = D.saturatedHull (D.sectionCoeffCountAt a) :=
  (D.iocEqComapDistinct a).imp fun _ h => ⟨h.1, fun s hs => by rw [h.2 s hs]⟩
theorem isSaturatedEqConst_4 : ∃ a, D.saturatedHull (D.sectionCoeffCountAt a) = SaturatedFamily.const ⊤ :=
  ⟨-D.sumR, SaturatedFamily.ext (funext fun e => (D.topIdentity_5 D.mulLtComapDistinct e).trans (SaturatedFamily.constEqTop e).symm)⟩
theorem isSaturatedEqConst_3 : ∃ a, D.saturatedHull (D.sectionCoeffCountAt a) = SaturatedFamily.const ⊥ :=
  ⟨D.sumR + 1, SaturatedFamily.ext (funext fun e => (D.comapDistinctEqZero_3 ▸ D.botIdentity_3 e).trans (SaturatedFamily.constEqBot_2 e).symm)⟩
def saturatedFiltration : SaturatedFiltration M :=
  ⟨fun a => D.saturatedHull (D.sectionCoeffCountAt a), D.rangeGtIsSaturated, fun _ => D.isSaturated_2 _, D.antitoneGtIsSaturated, D.iocEqIsSaturated, D.isSaturatedEqConst_4, D.isSaturatedEqConst_3⟩
abbrev h (D : Data M k) (hOneIdentity_23 : M.mass = 1) : SaturatedFiltration M := D.saturatedFiltration
end Data
end BinaryForms
end ArithmeticProofFramework
