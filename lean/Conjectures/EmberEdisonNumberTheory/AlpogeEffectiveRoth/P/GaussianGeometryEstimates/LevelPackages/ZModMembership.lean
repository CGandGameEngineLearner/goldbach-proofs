import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.LevelPackages.DegLogLeMatrix
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.LevelPackages.SLeStep
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.IndependenceAndRenaming.LogLeLevel
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.LevelPackages.LevelConditionIff
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.LevelPackages.LevelHZ
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.LevelPackages.UnivEqInl
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.LevelPackages.LevelDep

open scoped NNReal BigOperators
noncomputable section

set_option maxRecDepth 100000
namespace ExplicitBounds.PrimeLevels
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic
open Arithmetic.G (FamElimInrDepNilData matrixInProof_2)
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6)
open ArithmeticProofFramework.PrimePowerModules.WittCellGeometry (subalgebraMvPolynomial_2)

private theorem relNonneg_4 (A : ArithmeticGaussianGeometry) (q : Nat.Primes) (S T : A.M.Sub Unit) :
    0 ≤ RealValuedLattice.rel S T ∧ RealValuedLattice.rel S T ≤ 1 :=
  ⟨sub_nonneg.2 (RealValuedLattice.strict.monotone inf_le_left),
    (sub_le_self _ (L2Filtration.padicValRatNonneg _)).trans ((L2Filtration.leTopOrdNonnegLe _).trans_eq (A.pl q).totalRank_eq_one)⟩

private theorem oneBound_65 (A : ArithmeticGaussianGeometry) (q : Nat.Primes) (T : A.M.Sub Unit) :
    radius (L2Filtration.ofLatticeElement T).shiftByNegFirstMoment ≤ 1 := by
  have hm := (A.pl q).totalRank_eq_one
  have hsq : radius (L2Filtration.ofLatticeElement T) ^ 2 ≤ 1 :=
    (L2Filtration.powIdentity_5 T).trans_le ((L2Filtration.leTopOrdNonnegLe T).trans_eq hm)
  exact (L2Filtration.rBound_2 hm (L2Filtration.ofLatticeElement T)).trans ((sq_le_one_iff₀ (valueNonneg _)).1 hsq)

namespace DepPrimesMatrixDepData.IterateClass
variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : LevelLevelData d n} {dep : ι → ℕ} {τ : ι → ℝ≥0} {a : DepPrimesMatrixDepData K dep τ}
  (V : a.IterateClass)

private theorem addLeMul_13 (h : K.AddBoundPowBoundLevelLamLevelData) :
    4 + 2 * (K.logFinrank_3 3 * K.J) + 2 * (K.logFinrank_3 10 * K.J) + K.logFinrank_3 10 * K.J +
      K.J * (2 * K.logFinrank_3 60 + 1 + 2 * K.logFinrank_3 10) + 2 * K.logFinrank_3 4 * K.J ≤
        K.logFinrank_3 2 * K.J := by
  have hJImpl := h.oneBound_6
  have relIndexInProof_2 := h.oneLeLogFinrank (i := 60) le_rfl
  have h₁ := h.logFinrankBound (i := 2) (j := 3) (by norm_num)
  have h₂ := h.logFinrankBound (i := 3) (j := 4) (by norm_num)
  have h₃ := h.logFinrankBound (i := 4) (j := 10) (by norm_num)
  have h₄ := h.logFinrankBound (i := 10) (j := 60) (by norm_num)
  have hsum : 2 * K.logFinrank_3 3 + 2 * K.logFinrank_3 4 + 5 * K.logFinrank_3 10 + 7 * K.logFinrank_3 60 ≤
      K.logFinrank_3 2 := by
    linarith [h.logFinrankPos 60]
  nlinarith [mul_le_mul_of_nonneg_right hsum (zero_le_one.trans hJImpl),
    mul_nonneg (sub_nonneg.2 relIndexInProof_2) (zero_le_one.trans hJImpl)]

theorem logLeLevel (h : K.AddBoundPowBoundLevelLamLevelData) (hs : DepCardDepData K dep τ) (z : ι → ℤ) (ω : ι → ℝ≥0)
    (γ : ℝ) (x x' : submoduleInProof_6 (G.DepTightData dep (ι → ℤ))) (hz : a.NatAbsMinCondition z) (rulesInProof_11 : a.IntegralIdentityFrameCondition ω)
    (hω : ∀ l, ω l ≤ 1) (hValueEqZero_44 : ∀ l, ω l ≠ τ l → z l = 0) (hx : x.ForAllDataInProof a.DepConditionCondition_24)
    (hx' : x'.ForAllDataInProof a.DepConditionCondition_24) (hw : subalgebraMvPolynomial_2 x + subalgebraMvPolynomial_2 x' ≤ K.Q)
    (hEvalLeSingle : ∀ β, x.eval V.subInProof_29 ≤ V.subInProof_29 ⟨0, 0, Pi.single β 1, 0⟩)
    (rangeInProof_117 : (x.eval V.subInProof_29 ⊔ x'.eval V.subInProof_29) ⊓
      V.subInProof_29 ⟨0, 0, fun β => ω (G.FamElimInrDepNilData.submatrixIdentity β), γ⟩ ≤ x'.eval V.subInProof_29) :
    PrimesStepTheory.logInProof_60 A a.q (x.eval V.subInProof_29) (x'.eval V.subInProof_29) ≤
      γ * K.levelInProof_5 * K.J * RealValuedLattice.rel (x.eval V.subInProof_29) (x'.eval V.subInProof_29) -
        a.degLog z (x.eval V.subInProof_29) - a.degLog 0 (x'.eval V.subInProof_29) +
        K.logFinrank_3 2 * K.J := by
  obtain ⟨p, hTwist, hLevel_7, hLevel_9⟩ := rulesInProof_11
  set S := x.eval V.subInProof_29
  set T := x'.eval V.subInProof_29
  set c : FamElimInrDepNilData dep → ℝ≥0 := fun β => ω (G.FamElimInrDepNilData.submatrixIdentity β)
  have hJImpl : 0 ≤ K.J := h.valuePos_3.le
  have hc : ∀ β, c β ≤ 1 := fun β => hω _
  obtain ⟨y', hyy', hsub⟩ := V.sLeStep_6 h hs c hc
  have hrep := (V.rep_spec 0 c fun β => ⟨zero_le, hc β⟩).2.1
  set y := V.rep 0 c
  have hS : A.IsStepGenerated S := (V.evalLeLevel h hs x hx (le_of_add_le_left hw)).1
  have hT : A.IsStepGenerated T := (V.evalLeLevel h hs x' hx' (le_of_add_le_right hw)).1
  have hlowImpl : ∀ U, PrimesStepTheory.degLog d a.q a.Λ U + K.J * conePairing (L2Filtration.ofLatticeElement U).shiftByNegFirstMoment y.shiftByNegFirstMoment - K.logFinrank_3
      10 * K.J ≤
      PrimesStepTheory.degLog d a.q p U := by
    intro U
    have logInProof_154 := (hLevel_7 _ (hrep.mono h (h.logFinrankBound_2 (by norm_num)) (by norm_num)
      (h.oneLePow_3 10))).2 (L2Filtration.ofLatticeElement U)
    have hΛ := (PrimesStepTheory.sumCongrMatrixBound.succBoxMem A d a.q a.Λ a.integralIdentity).1 U 1
    have hp := (PrimesStepTheory.sumCongrMatrixBound.succBoxMem A d a.q p hTwist).1 U 1
    simp only [PrimesStepTheory.logInProof_34, one_smul, NNReal.coe_one, one_mul] at hΛ hp
    have hn := mul_le_mul_of_nonneg_left (oneBound_65 A a.q U)
      (mul_nonneg (h.logFinrankPos 10).le hJImpl)
    linarith
  have hupImpl : ∀ U, U = S ⊔ T ∨ U = S ⊓ T →
      PrimesStepTheory.degLog d a.q p U ≤ K.J * conePairing (L2Filtration.ofLatticeElement U).shiftByNegFirstMoment y.shiftByNegFirstMoment + K.logFinrank_3 3 * K.J := by
    rintro U (rfl | rfl)
    · exact V.degLogLeMatrix h hs ω p (x ⊔ x') hω hTwist hLevel_7 ⟨hx, hx'⟩ hw
    · exact V.degLogLeMatrix h hs ω p (x ⊓ x') hω hTwist hLevel_7 ⟨hx, hx'⟩ hw
  have hgy : dist (a.move z • y) y ≤ 2 * K.logFinrank_3 60 + 1 := by
    have hSmulIdentity := (hrep.smul h (a.move z) a.hElimGt.1).valEMembership h (a.imageIdentity_2 z hz)
    have hframe : K.LevelCondition a.frame (G.wt dep 0 c) (a.move z • y) (K.logFinrank_3 60) 99 1 := by
      have := (LevelLevelData.levelConditionIff (K := K) a.frame z 0 c 1 (a.move z • y)
        (K.logFinrank_3 60) 99 1 fun β => Or.inl zero_le).1
        (by rwa [one_smul])
      rwa [one_smul] at this
    have hfam := (LevelLevelData.levelInProof_3 h (Z' := a.frame) 1 a.hElimGt (fun α => (a.size α).2)
      (cardBound_13 h hs).2.2).2.1
    have hQ : 1 + 1 ≤ K.Q ^ 59 := by
      have := h.powBoundInProof_56 (i := 0) (j := 59) (by norm_num)
      rw [pow_zero] at this
      omega
    have hd := hframe.distLevel h hfam hrep (by norm_num) (by norm_num) hQ
    rw [hd.2.2.2.2, sub_zero] at hd
    linarith [(abs_le.1 hd.1).2]
  have hStepEqBy : (S ⊔ T) ⊓ y.step (V.level 0 c γ) ≤ T := by
    have e : V.subInProof_29 ⟨0, 0, c, γ⟩ = y.step (V.level 0 c γ) := by
      simp only [subInProof_29, a.aevalIffIdentity_2]
      exact A.act.one Unit _
    rw [← e]
    exact rangeInProof_117
  have hIB := ExplicitBounds.PrimeLevels.logLeLevel d hS hT hTwist hJImpl hStepEqBy (hsub _ hEvalLeSingle) hupImpl hlowImpl
    (hLevel_9 z hz hValueEqZero_44)
  obtain ⟨hr0, hr1⟩ := relNonneg_4 A a.q S T
  have hXIdentity_4 : a.degLog 0 T = PrimesStepTheory.degLog d a.q a.Λ T :=
      by simp [degLog, a.aevalIffIdentity_2]
  have hEvalEqPolynomial : a.degLog z S = PrimesStepTheory.degLog d a.q (a.move z • a.Λ) S := rfl
  have hlev := (V.hLevelBound 0 c γ).2
  have hA : K.J * (V.level 0 c γ : ℝ) * RealValuedLattice.rel S T ≤
      γ * K.levelInProof_5 * K.J * RealValuedLattice.rel S T + 2 * K.logFinrank_3 4 * K.J := by
    have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlev hJImpl) hr0
    have h₂ := mul_le_of_le_one_right
      (mul_nonneg (mul_nonneg zero_le_two (h.logFinrankPos 4).le) hJImpl) hr1
    nlinarith
  have hB := mul_le_mul_of_nonneg_left
    (add_le_add hgy (mul_le_mul_of_nonneg_left hyy' zero_le_two)) hJImpl
  rw [hXIdentity_4, hEvalEqPolynomial]
  linarith [addLeMul_13 h, hIB]

private theorem sumGt_18 (S : RootAckPrimesLogSizesData d n) {α : Type} (sz : α → ℕ) (c : ℝ)
    (r : α → Nat.Primes → Prop) :
    ∀ l : List α, (∀ x ∈ l, S.PrimesCardCondition_2 (sz x * c) (r x)) →
      S.PrimesCardCondition_2 ((l.map sz).sum * c) fun P => ∀ x ∈ l, r x P := by
  obtain ⟨-, -, -, -, -, -, -, hmono, hand, -, -, hallImpl, -⟩ := maxConditionCardCondition
  intro l
  induction l with
  | nil =>
    intro _
    refine hmono S 0 _ _ _ (hallImpl S (fun _ => True) fun _ _ => trivial) (by simp) ?_
    simp
  | cons x l ih =>
    intro hl
    refine hmono S _ _ _ _ (hand S _ _ _ _ (hl x List.mem_cons_self)
      (ih fun y hy => hl y (List.mem_cons_of_mem _ hy))) (by simp [add_mul]) ?_
    rintro P - ⟨hx, hl⟩ y hy
    rcases List.mem_cons.1 hy with rfl | hy
    exacts [hx, hl y hy]

theorem zModMembership_8 (h : K.AddBoundPowBoundLevelLamLevelData) (hs : DepCardDepData K dep τ)
    (𝒲 : List (submoduleInProof_6 (G.DepTightData dep (ι → ℤ)))) (M : ℤ) (hallImpl : ∀ x ∈ 𝒲, x.ForAllDataInProof a.DepConditionCondition_24)
    (hw : (𝒲.map subalgebraMvPolynomial_2).sum ≤ K.Q) (hM : M ≠ 0) (hMle : |(M : ℝ)| ≤ Real.exp (K.Q * K.J)) :
    ∃ P ∈ K.level.idealNeZero, P ≠ a.q ∧ ¬ ((P : ℕ) : ℤ) ∣ M ∧
      ∃ E : matrixInProof_2 dep → MixedSampleSpace → ZMod ((P : ℕ) ^ n), IsUniformLocal (fun ω α => E α ω) ∧ ∀ x ∈ 𝒲,
        |RealValuedLattice.val (x.eval V.subInProof_29) -
          RealValuedLattice.val (x.eval fun i => a.primesSubmoduleMatrix i.y i.s i.t (i.β * K.levelInProof_5) P E)| ≤
            subalgebraMvPolynomial_2 x * (6 / (K.Q : ℝ) ^ 4) := by
  obtain ⟨-, -, -, -, -, -, -, hmono, hand, -, hex, -, -, hdvd, -⟩ := maxConditionCardCondition
  have hμ : 0 ≤ K.μ := h.valueNonneg_10
  have injectiveWord : ∀ x ∈ 𝒲, K.level.PrimesCardCondition_2 (subalgebraMvPolynomial_2 x * (4 * K.μ)) fun P => P ≠ a.q ∧
      ∀ E, ZModCondition_2 ((P : ℕ) ^ n) a.frame E (90 * K.π) →
        RealValuedLattice.rankDistance (A.red P (x.eval V.subInProof_29))
          (x.eval fun i => a.primesSubmoduleMatrix i.y i.s i.t (i.β * K.levelInProof_5) P E) ≤
            subalgebraMvPolynomial_2 x * (5 / (K.Q : ℝ) ^ 4 + 1 / (K.Q : ℝ) ^ 60) := by
    intro x hx
    have hle : subalgebraMvPolynomial_2 x ≤ K.Q :=
      (List.le_sum_of_mem (List.mem_map_of_mem hx)).trans hw
    have h9Impl := h.powBoundInProof_56 (i := 1) (j := 9) (by norm_num)
    have heightLeFinrank : subalgebraMvPolynomial_2 x * (3 + 1) ≤ K.Q ^ 9 := by rw [pow_one] at h9Impl; omega
    have htrImpl := DepPrimesMatrixDepData.HasFDerivAtFderivCondition.eval h hs V.subInProof_29
      (fun i => a.primesSubmoduleMatrix i.y i.s i.t (i.β * K.levelInProof_5)) (5 / (K.Q : ℝ) ^ 4) 3 x
      ((hallImpl x hx).mono fun i hi => (V.levelInProof_8 h hs i hi).2) heightLeFinrank
    exact hmono K.level _ _ _ _ htrImpl.2.2 (le_of_eq (by push_cast; ring)) fun P _ hP => hP
  have hfam := (LevelLevelData.levelInProof_3 h (Z' := a.frame) 1 a.hElimGt (fun α => (a.size α).2)
    (cardBound_13 h hs).2.2).1
  have hNeInProof : K.level.PrimesCardCondition_2 1
      fun P => P ≠ a.q := ⟨{a.q}, by simp, fun P _ hP => by simpa using hP⟩
  have hcard : ((𝒲.map subalgebraMvPolynomial_2).sum : ℝ) * (4 * K.μ) + 2 * (K.Q * K.J) + 1 + 0 <
      K.level.idealNeZero.card := by
    refine h.xLtLevel ?_
    have h₁ : ((𝒲.map subalgebraMvPolynomial_2).sum : ℝ) * (4 * K.μ) ≤ K.Q * (4 * K.μ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hw) (by linarith)
    have h₂ : (K.Q : ℝ) * K.J ≤ K.μ := by
      have := mul_le_mul_of_nonneg_right (h.powBoundInProof_81 (i := 1) (j := 20) (by norm_num))
        h.valuePos_3.le
      rw [pow_one] at this
      exact this.trans h.powBoundInProof_403
    have h₃ := h.powBoundInProof_37 (i := 1) (j := 60) (by norm_num)
    rw [pow_one] at h₃
    have h₄ : (4 * (K.Q : ℝ) + 3) * K.μ ≤ (K.Q : ℝ) ^ 60 * K.μ :=
      mul_le_mul_of_nonneg_right (by linarith [h.starPosAddBoundLe]) hμ
    linarith [h.oneBound_22]
  obtain ⟨P, hPW, ⟨⟨hMemCons, hPowBound_76⟩, realInProof_31⟩, E, hE⟩ := hex K.level _ _
    (hand K.level _ _ _ _ (hand K.level _ _ _ _
      (hand K.level _ _ _ _ (sumGt_18 K.level subalgebraMvPolynomial_2 (4 * K.μ) _ 𝒲 injectiveWord)
        (hdvd K.level M (K.Q * K.J) hM hMle)) hNeInProof) hfam) hcard
  refine ⟨P, hPW, realInProof_31, hPowBound_76.1, E, hE.1, fun x hx => ?_⟩
  have hd := (hMemCons x hx).2 E ⟨hE.1, hE.2.trans (by linarith [h.arithmeticOrder.1])⟩
  have hQ : 1 / (K.Q : ℝ) ^ 60 ≤ 1 / (K.Q : ℝ) ^ 4 :=
    one_div_le_one_div_of_le (h.powStrictBound_3 4) (h.powBoundInProof_81 (by norm_num))
  have hvalImpl : RealValuedLattice.val (A.red P (x.eval V.subInProof_29)) = RealValuedLattice.val (x.eval V.subInProof_29) :=
    A.rank_red P _
  rw [← hvalImpl]
  refine (RealValuedLattice.subBound _ _).trans (hd.trans ?_)
  have h6Impl : (6 : ℝ) / (K.Q : ℝ) ^ 4 = 5 / (K.Q : ℝ) ^ 4 + 1 / (K.Q : ℝ) ^ 4 := by ring
  exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)

end DepPrimesMatrixDepData.IterateClass

end ExplicitBounds.PrimeLevels
