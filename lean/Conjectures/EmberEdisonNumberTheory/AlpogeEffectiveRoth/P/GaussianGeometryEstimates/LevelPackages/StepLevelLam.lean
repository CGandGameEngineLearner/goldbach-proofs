import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.LevelPackages.DepLeLam
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.LevelPackages.LevelNonpos
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.LevelPackages.EvalGt
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.RationalPointApproximation.Ultralimits.DepFrames
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.LocalDegreesAtPrimes.LipschitzStepBounds.AtomExpExpNonpos

open scoped NNReal BigOperators
noncomputable section

set_option maxRecDepth 100000
namespace ExplicitBounds.PrimeLevels
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic
open Arithmetic.G (FamElimInrDepNilData matrixInProof_2)
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6)
open ArithmeticProofFramework.PrimePowerModules.WittCellGeometry (subalgebraMvPolynomial_2)

private theorem unitIdentity {ι : Type} {dep : ι → ℕ} {N q : ℕ}
    (hq : IsUnit (q : ZMod N)) (PrimrecConstCondition : ι → ℕ) (z : ι → ℤ) (E : matrixInProof_2 dep → MixedSampleSpace → ZMod N) :
    matrixDep_9 q PrimrecConstCondition z E = fun α ω =>
      ((if α.2 then hq.unit ^ PrimrecConstCondition (G.FamElimInrDepNilData.submatrixIdentity α.1) else 1 : (ZMod N)ˣ) : ZMod N) *
        G.matrixDep_7 (dep := dep) (fun l => (z l : ZMod N)) (fun α => E α ω) α := by
  funext ⟨β, b⟩ ω
  cases b <;> simp [matrixDep_9, G.matrixDep_7, G.finrankIdentity]

private theorem stepBoundInProof_17 {L : Type*} [CompleteRankLattice L] (w : L2Filtration L) (x x' : ℝ) :
    RealValuedLattice.rankDistance (w.step x) (w.step x') ≤ |RealValuedLattice.val (w.step x) - RealValuedLattice.val (w.step x')| := by
  rcases le_total x x' with h | h
  · rw [RealValuedLattice.supCommInfCommEq, RealValuedLattice.subIdentity_3 (w.anti h)]
    exact le_abs_self _
  · rw [RealValuedLattice.subIdentity_3 (w.anti h), abs_sub_comm]
    exact le_abs_self _

private theorem powBoundInProof_1143 (Q : ℝ) (hQ : 100 ≤ Q) :
    8 / Q ^ 34 + 4 / Q ^ 35 ≤ 1 / Q ^ 32 := by
  have h0 : 0 < Q := by linarith
  have hPowBound_80 : 8 * Q + 4 ≤ Q ^ 3 := by nlinarith [mul_le_mul hQ hQ (by norm_num) h0.le]
  rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
    (by positivity)]
  calc (8 * Q ^ 35 + Q ^ 34 * 4) * Q ^ 32 = (8 * Q + 4) * Q ^ 66 := by ring
    _ ≤ Q ^ 3 * Q ^ 66 := by gcongr
    _ = 1 * (Q ^ 34 * Q ^ 35) := by ring

namespace DepPrimesMatrixDepData
variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : LevelLevelData d n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (a : DepPrimesMatrixDepData K dep τ)

private theorem sumBound_64 (hs : DepCardDepData K dep τ) {κ : ℝ} (hκ : 0 ≤ κ)
    {s t : FamElimInrDepNilData dep → ℝ≥0} (hw : DepCondition_13 s t) :
    κ / 4 ≤ ∑ x, ∑ y, (G.wt (n := n) dep s t x : ℝ) * cardEqT (matrixInProof_2 dep) n κ x y * G.wt dep s t y := by
  have hnn : ∀ x y, 0 ≤ (G.wt (n := n) dep s t x : ℝ) * cardEqT (matrixInProof_2 dep) n κ x y * G.wt dep s t y :=
    fun x y => by
      have : 0 ≤ cardEqT (matrixInProof_2 dep) n κ x y := by unfold cardEqT; split_ifs <;> positivity
      positivity
  obtain ⟨β, hβ⟩ := hw.2
  have hj := G.nStrictBound_2 (fun l => (hs.hDepPos_2 l).2) β
  obtain ⟨x₀, hx₀, hg⟩ : ∃ x₀ : matrixInProof_2 dep × Fin n, 1 / 2 ≤ G.wt (n := n) dep s t x₀ ∧
      κ ≤ cardEqT (matrixInProof_2 dep) n κ x₀ x₀ := by
    have hg : ∀ b, κ ≤ cardEqT (matrixInProof_2 dep) n κ ((β, b), ⟨_, hj⟩) ((β, b), ⟨_, hj⟩) := fun b => by
      simp [cardEqT]; nlinarith
    rcases hβ with hβ | hβ
    exacts [⟨((β, false), ⟨_, hj⟩), by simpa [G.wt] using hβ, hg _⟩,
      ⟨((β, true), ⟨_, hj⟩), by simpa [G.wt] using hβ, hg _⟩]
  have hdiag := (Finset.single_le_sum (fun y _ => hnn x₀ y) (Finset.mem_univ x₀)).trans
    (Finset.single_le_sum (f := fun x => ∑ y, _) (fun x _ => Finset.sum_nonneg fun y _ => hnn x y)
      (Finset.mem_univ x₀))
  have hx : (1 / 2 : ℝ) ≤ G.wt (n := n) dep s t x₀ := by exact_mod_cast hx₀
  nlinarith [mul_le_mul hx hx (by norm_num) (by linarith)]

theorem stepLevelLam (h : K.AddBoundPowBoundLevelLamLevelData) (hs : DepCardDepData K dep τ) (N c : ℕ) (z : ι → ℤ)
    (s t : FamElimInrDepNilData dep → ℝ≥0) (y : A.M.F) (l : ℤ) (b δ : ℝ) (hN : 0 < N) (hw : DepCondition_13 s t)
    (hy : K.LevelCondition (G.finrankIdentity dep z a.frame) ((N : ℝ≥0) • G.wt dep s t) y (N * K.logFinrank_3 52) 90 c)
    (hl : |(l : ℝ) / N - b| ≤ δ) :
    a.HasFDerivAtFderivCondition (y.step l) (a.primesSubmoduleMatrix z s t b) (1 / (K.Q : ℝ) ^ 32 + 2 * δ / K.levelLam)
      (c + 2) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hH, -⟩ := submoduleConditionLocMeasure
  obtain ⟨-, -, -, -, -, -, -, -, -, -, cardInProof_125, hNV, -, realInProof_33⟩ := AtomToRealNonnegTheory.atomExpExpNonpos
  obtain ⟨hyInProof_3, B, hB, hT⟩ := hy
  obtain ⟨hWEqPolynomial, hdegImpl⟩ := hyInProof_3.polynomialIdentity_2 h l
  have hlam := h.levelLamPos
  refine ⟨hWEqPolynomial, ?_, insert a.q B, ?_, fun P hP logHeightInProof_8 => ?_⟩
  · have hmarkedImpl : (100 : ℝ) ≤ K.D₀ := by
      have := h.powBoundInProof_37 (i := 0) (j := 60) (by norm_num)
      rw [pow_zero, mul_one] at this
      exact this.trans (h.powBoundInProof_9.trans h.low.2.2.1)
    push_cast
    linarith
  · calc ((insert a.q B).card : ℝ) ≤ B.card + 1 := by exact_mod_cast Finset.card_insert_le _ _
      _ ≤ c * K.μ + 1 := by linarith
      _ ≤ ((c + 2 : ℕ) : ℝ) * K.μ := by push_cast; nlinarith [h.oneBound_22]
  rw [Finset.mem_insert, not_or] at logHeightInProof_8
  refine ⟨logHeightInProof_8.1, fun E hE => ?_⟩
  set E' : matrixInProof_2 dep → MixedSampleSpace → ZMod ((P : ℕ) ^ n) :=
    fun α ω => G.matrixDep_7 (dep := dep) (fun l => (z l : ZMod ((P : ℕ) ^ n))) (fun α => E α ω) α
  have hEImpl : ZModCondition_2 ((P : ℕ) ^ n) (G.finrankIdentity dep z a.frame) E' (90 * K.π) :=
    hH _ a.frame E _ (G.finrankIdentity dep z a.frame) (G.matrixDep_7 fun l => (z l : ZMod ((P : ℕ) ^ n))) hE
      (G.surjectiveDep _) fun ω => by
        funext ⟨β, b⟩
        cases b <;> simp [G.matrixDep_7, G.finrankIdentity]
  have hdy :
      dist (A.reduceFiltration P y) (K.level.matrixNeZero P E' ((N : ℝ≥0) • G.wt dep s t)) ≤ N * K.logFinrank_3 52 :=
    hT P hP logHeightInProof_8.2 E' (by exact_mod_cast hEImpl)
  have hq : IsUnit ((a.q : ℕ) : ZMod ((P : ℕ) ^ n)) :=
    (ZMod.isUnit_iff_coprime _ _).2 <| Nat.Coprime.pow_right _ <|
      (Nat.coprime_primes a.q.2 P.2).2 fun e => logHeightInProof_8.1 (Subtype.ext e.symm)
  have hDifferentiableAtIdentity : IsUniformLocal fun ω α => matrixDep_9 (a.q : ℕ) a.naturalInProof_13 z E α ω :=
    depZModGt _ z E hq hE.1
  have hunit : K.level.matrixNeZero P (matrixDep_9 (a.q : ℕ) a.naturalInProof_13 z E) (G.wt dep s t) =
      K.level.matrixNeZero P E' (G.wt dep s t) := by
    rw [unitIdentity hq]
    exact K.level.carrierInProof_11 P hP E' _ _ hEImpl.1
  set w := K.level.hResIdentity P (matrixDep_9 (a.q : ℕ) a.naturalInProof_13 z E) (G.wt dep s t)
  have valuationAlgebraMap_5 : dist w (K.level.matrixNeZero P E' (G.wt dep s t)) ≤
      K.level.subringMembershipScale * ∑ x, (G.wt (n := n) dep s t x : ℝ) := by
    rw [← hunit]
    exact K.level.carrierInProof_10 P hP _ _ hDifferentiableAtIdentity
  have inlInr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hNpos : (0 : ℝ≥0) < N := by exact_mod_cast hN
  set y' : A.M.F := (N : ℝ≥0)⁻¹ • y with depInProof_148
  have hzs : K.level.matrixNeZero P E' (G.wt dep s t) =
      (N : ℝ≥0)⁻¹ • K.level.matrixNeZero P E' ((N : ℝ≥0) • G.wt dep s t) := by
    rw [← (K.level.lamInProof_16 P hP).smul E' _ _ hEImpl.1, inv_smul_smul₀ hNpos.ne']
  have hd1Impl : dist (A.reduceFiltration P y') (K.level.matrixNeZero P E' (G.wt dep s t)) ≤ K.logFinrank_3 52 := by
    rw [hzs, depInProof_148, ArithmeticGaussianGeometry.resIdentity, RadialMetricAction.distIdentity]
    calc (((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * dist (A.reduceFiltration P y) (K.level.matrixNeZero P E' ((N : ℝ≥0) • G.wt dep s
        t))
        ≤ (((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * (N * K.logFinrank_3 52) :=
          mul_le_mul_of_nonneg_left hdy (by positivity)
      _ = K.logFinrank_3 52 := by push_cast; field_simp
  set e := K.logFinrank_3 52 + K.level.subringMembershipScale * ∑ x, (G.wt (n := n) dep s t x : ℝ) with hedef
  have hd2Impl : dist (A.reduceFiltration P y') w ≤ e := by
    linarith [dist_triangle (A.reduceFiltration P y') (K.level.matrixNeZero P E' (G.wt dep s t)) w, dist_comm w
      (K.level.matrixNeZero P E' (G.wt dep s t))]
  have hex := K.level.isExact P hP
  have hnorm : w.rankMeasure = ProbabilityTheory.gaussianReal 0 (radius w ^ 2).toNNReal :=
    hex.normal _ _ hDifferentiableAtIdentity
  set v : ℝ≥0 := (radius w ^ 2).toNNReal with hvdef
  obtain ⟨hκ₁, hκ₂, -⟩ := h.toFunToLex
  have hvImpl : K.levelLam ^ 2 / 12 ≤ (v : ℝ) := by
    obtain ⟨κ₁, l₁, hz⟩ := hex.zeta
    have transvectionInProof_6 : radius w ^ 2 = ∑ x, ∑ y, (G.wt (n := n) dep s t x : ℝ) *
        cardEqT (matrixInProof_2 dep) n K.level.κ' x y * G.wt dep s t y := by
      rw [← RadialMetricAction.matrixEqPow]
      exact hz.gram _ _ _ hDifferentiableAtIdentity
    rw [hvdef, Real.coe_toNNReal _ (sq_nonneg _), transvectionInProof_6]
    linarith [sumBound_64 hs (K.level.hValueNonneg_3.trans hκ₂) hw]
  have hv0Impl : (0 : ℝ) < v := lt_of_lt_of_le (by positivity) hvImpl
  have hValuationEqZeroLtIff_3 : 0 < v := by exact_mod_cast hv0Impl
  have hsq : K.levelLam / 2 ≤ Real.sqrt v * Real.sqrt (2 * Real.pi) := by
    rw [← Real.sqrt_mul hv0Impl.le]
    exact Real.le_sqrt_of_sq_le (by nlinarith [Real.pi_gt_three])
  have hSqrtEqSqrtNonneg : K.levelLam / 2 ≤ Real.sqrt (2 * Real.pi * v) := by
    rwa [mul_comm (2 * Real.pi), Real.sqrt_mul hv0Impl.le]
  have hstepImpl : y'.step ((l : ℝ) / N) = y.step l := by
    rw [depInProof_148, L2Filtration.stepBoundInProof (inv_ne_zero hNpos.ne')]
    congr 1
    push_cast
    field_simp
  have hr := h.logFinrankPos 35
  have hR := realInProof_33 A P y' w v e (K.logFinrank_3 35) ((l : ℝ) / N) hValuationEqZeroLtIff_3 hr hnorm hd2Impl
  rw [hstepImpl] at hR
  have hshift : RealValuedLattice.rankDistance (w.step ((l : ℝ) / N)) (w.step b) ≤ 2 * δ / K.levelLam := by
    refine (stepBoundInProof_17 w _ _).trans ?_
    rw [hNV _ w v hValuationEqZeroLtIff_3 hnorm, hNV _ w v hValuationEqZeroLtIff_3 hnorm]
    refine (cardInProof_125 _ _ _ (Real.sqrt_pos.2 hv0Impl)).trans ?_
    have hδ : 0 ≤ δ := (abs_nonneg _).trans hl
    rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hsq) hlam]
    nlinarith [mul_le_mul_of_nonneg_left hsq hδ, mul_le_mul_of_nonneg_right hl hlam.le]
  have he : e ≤ 2 * K.logFinrank_3 52 := by
    have hENNRealGt := (depLeLam h hs 1 s t hw.1).2
    have relIndexInProof_2 : 100 * K.logFinrank_3 60 ≤ K.logFinrank_3 52 := h.logFinrankBound (by norm_num)
    have hX : K.level.subringMembershipScale * (K.Q : ℝ) ≤ K.logFinrank_3 60 :=
      le_trans (mul_le_mul_of_nonneg_left (by nlinarith [h.leTransOnePosLe_2]) h.hLevelNonneg.1) h.hLevelNonneg.2
    have := mul_le_mul_of_nonneg_left hENNRealGt h.hLevelNonneg.1
    rw [hedef]
    linarith [(h.logFinrankPos 60).le]
  have infinitePlaceInProof_41 : e / K.logFinrank_3 35 ≤ 2 / (K.Q : ℝ) ^ 17 := by
    rw [div_le_div_iff₀ hr (h.powStrictBound_3 17)]
    have := h.logFinrankIdentity (a := 17) (i := 35) (j := 52) rfl
    linarith [mul_le_mul_of_nonneg_right he (h.powStrictBound_3 17).le]
  have hsq2 : 2 * (e / K.logFinrank_3 35) ^ 2 ≤ 8 / (K.Q : ℝ) ^ 34 := by
    have he0 : 0 ≤ e / K.logFinrank_3 35 := div_nonneg (dist_nonneg.trans hd2Impl) hr.le
    have h1 := pow_le_pow_left₀ he0 infinitePlaceInProof_41 2
    rw [show (2 / (K.Q : ℝ) ^ 17) ^ 2 = 4 / (K.Q : ℝ) ^ 34 by rw [div_pow, ← pow_mul]; norm_num]
      at h1
    rw [show 8 / (K.Q : ℝ) ^ 34 = 2 * (4 / (K.Q : ℝ) ^ 34) by ring]
    linarith
  have hradImpl : 2 * K.logFinrank_3 35 / Real.sqrt (2 * Real.pi * v) ≤ 4 / (K.Q : ℝ) ^ 35 := by
    rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hSqrtEqSqrtNonneg) (h.powStrictBound_3 35)]
    have := h.logFinrankIdentity (a := 35) (i := 0) (j := 35) rfl
    rw [LevelLevelData.logFinrankEqLevelLam_2] at this
    linarith
  have finsuppSingle_53 := powBoundInProof_1143 (K.Q : ℝ) h.starPosAddBoundLe
  calc RealValuedLattice.rankDistance (A.red P (y.step l)) (w.step b)
      ≤ RealValuedLattice.rankDistance (A.red P (y.step l)) (w.step ((l : ℝ) / N)) +
          RealValuedLattice.rankDistance (w.step ((l : ℝ) / N)) (w.step b) := RealValuedLattice.relBound_4 _ _ _
    _ ≤ 1 / (K.Q : ℝ) ^ 32 + 2 * δ / K.levelLam := by linarith

end DepPrimesMatrixDepData

end ExplicitBounds.PrimeLevels
