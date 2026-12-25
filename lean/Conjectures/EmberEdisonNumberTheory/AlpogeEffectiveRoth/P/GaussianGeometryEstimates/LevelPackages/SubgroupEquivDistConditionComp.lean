import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.LevelPackages.LevelHZ
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryMethod.RandomIntegerVariables.SubmoduleExpCondition

open scoped NNReal
noncomputable section

set_option maxRecDepth 100000
namespace ExplicitBounds.PrimeLevels
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction

section
variable {A : ArithmeticGaussianGeometry} {q : Nat.Primes} {σ : Type} [Fintype σ] {Z : σ → ExplicitBounds.submoduleInProof_63} {pt : A.X q}

theorem explicitBounds_82 : SubgroupEquivDistCondition Z pt id 0 0 :=
  ⟨1, (by simp [ExplicitBounds.ExplicitBoundsCondition, ResidueGeometry.eventProbability] : ExplicitBoundsCondition Z Z 0), by simp⟩

theorem SubgroupEquivDistCondition.mono {φ : (σ → ℤ) → σ → ℤ} {p δ p' δ' : ℝ}
    (hφ : SubgroupEquivDistCondition Z pt φ p δ) (hp : p ≤ p') (hδ : δ ≤ δ') : SubgroupEquivDistCondition Z pt φ p' δ' :=
  let ⟨g, hg, hd⟩ := hφ
  ⟨g, hg.trans hp, hd.trans hδ⟩

theorem SubgroupEquivDistCondition.comp (hZImpl : ∀ α, Loc (Z α)) {φ φ' : (σ → ℤ) → σ → ℤ} {p δ p' δ' : ℝ}
    (hφ : SubgroupEquivDistCondition Z pt φ p δ) (hφ' : SubgroupEquivDistCondition Z pt φ' p' δ') :
    SubgroupEquivDistCondition Z pt (φ' ∘ φ) (p + p') (δ + δ') := by
  obtain ⟨g, hg, hd⟩ := hφ
  obtain ⟨g', hg', hd'⟩ := hφ'
  refine ⟨g * g', ?_, ?_⟩
  · have hloc : ∀ β, Loc (submoduleInProof_211 φ' Z β) := fun β =>
      (ResidueGeometry.Loc.productSubmodules hZImpl).comp fun v => φ' v β
    rw [explicitBounds_63, add_comm]
    exact zSubmoduleCondition _ _ _ _ _ (submoduleLeOfEqOfLe _ _ _ g (fun α => (hZImpl α).locInProof g') hloc hg')
      (submoduleCondition_11 _ _ _ hg fun β v => φ' v β)
  · calc dist ((g * g') • pt) pt ≤ dist (g • g' • pt) (g • pt) + dist (g • pt) pt := by
          rw [mul_smul]; exact dist_triangle _ _ _
      _ ≤ δ + δ' := by rw [_root_.dist_smul]; linarith

theorem SubgroupEquivDistCondition.isTranscendenceBasisInProof {φ : (σ → ℤ) → σ → ℤ} {p δ : ℝ} (pt' : A.X q)
    (hφ : SubgroupEquivDistCondition Z pt φ p δ) : SubgroupEquivDistCondition Z pt' φ p (δ + 2 * dist pt pt') := by
  obtain ⟨g, hg, hd⟩ := hφ
  refine ⟨g, hg, ?_⟩
  calc dist (g • pt') pt' ≤ dist (g • pt') (g • pt) + dist (g • pt) pt + dist pt pt' :=
        dist_triangle4 _ _ _ _
    _ ≤ δ + 2 * dist pt pt' := by rw [_root_.dist_smul, dist_comm pt']; linarith

end

section
variable {A : ArithmeticGaussianGeometry}

private theorem distBound_98 (q : Nat.Primes) (m : ℕ) (x y : A.M.F) :
    dist ((A.pl q).isUnitIffEval ((m : ℝ≥0) • x)) ((A.pl q).isUnitIffEval ((m : ℝ≥0) • y)) ≤ m * dist x y := by
  refine ((A.pl q).integralIdentityIdentity _ _).1.trans ?_
  rw [L2Filtration.eqOrNeFieldSimpEq, L2Filtration.eqOrNeFieldSimpEq, RadialMetricAction.distIdentity, NNReal.coe_natCast]
  exact mul_le_mul_of_nonneg_left (L2Filtration.distBound_2 (A.pl q).totalRank_eq_one x y) (Nat.cast_nonneg m)

private theorem distLeMul_26 {k : ℕ} (hk : 1 ≤ k) {e : ℝ} (he : 1 ≤ e) {x z : A.M.F}
    (h : dist ((k : ℝ≥0) • x) z ≤ k * e + k * (2 * e) + 1) :
    dist x ((k : ℝ≥0)⁻¹ • z) ≤ 4 * e := by
  have hk' : (k : ℝ≥0) ≠ 0 := by positivity
  have hk1Impl : (1 : ℝ) ≤ k := by exact_mod_cast hk
  conv_lhs => rw [← one_smul ℝ≥0 x, ← inv_mul_cancel₀ hk', mul_smul]
  rw [RadialMetricAction.distIdentity, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ (by linarith)]
  nlinarith [mul_le_mul hk1Impl he zero_le_one (by linarith : (0 : ℝ) ≤ k)]

end

namespace LevelLevelData
variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} {K : LevelLevelData d n}

theorem BaseAlgebraMapCondition.levelLog (h : K.BaseAlgebraMapCondition) {σ : Type} [Fintype σ]
    [DecidableEq σ] {Z : σ → ExplicitBounds.submoduleInProof_63} {z : σ → ℝ} {α γ : σ} {a : σ × Fin n → ℝ≥0}
    {y : A.M.F}
    (hc : K.FactorialBoundCardCompletionData Z z α γ a y) :
    K.level.PrimesCardCondition_2 K.μ fun q => ∀ m : ℕ, m * Real.log (q : ℕ) + z γ + K.realInProof_15 ≤ z α →
      m * Real.log (q : ℕ) ≤ K.J → SubgroupEquivDistCondition (A := A) (q := q) Z
        ((A.pl q).isUnitIffEval ((m : ℝ≥0) • y)) (fun v => Function.update v α (v α + ((q : ℕ) : ℤ) ^ m * v γ))
        (K.π / (K.Q : ℝ) ^ 20) (m * K.logFinrank_3 59) := by
  have hb := h.levelInProof_4
  obtain ⟨f, hf, B, hB, hstepImpl⟩ := h.levelInProof_9 Z z α γ a y hc
  refine ⟨B, hB, fun q hqW coeffInProof_55 m hMatrixBound hJImpl => ?_⟩
  have hstepImpl := hstepImpl q hqW coeffInProof_55 m
  have hq : (1 : ℝ) < ((q : ℕ) : ℝ) := by exact_mod_cast q.2.one_lt
  have hPowEqExp_3 : (((q : ℕ) ^ m : ℕ) : ℝ) = Real.exp (m * Real.log (q : ℕ)) := by
    rw [Real.exp_nat_mul, Real.exp_log (by linarith), Nat.cast_pow]
  set u : ℕ := (q : ℕ) ^ m with hu
  have finsuppSingle_53 : 2 * |((u : ℤ) : ℝ)| * Real.exp (z γ - z α) ≤ K.π / (K.Q : ℝ) ^ 20 := by
    have h1 : |((u : ℤ) : ℝ)| * Real.exp (z γ - z α) ≤ Real.exp (-K.realInProof_15) := by
      rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _), hPowEqExp_3, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    have h2 : Real.exp (-K.realInProof_15) ≤ K.π / (K.Q : ℝ) ^ 60 := by
      rw [le_div_iff₀ (hb.powStrictBound_3 60), mul_comm]
      exact hb.arithmeticOrder.2.1
    have h3 := hb.powBoundInProof_113 hb.arithmeticOrder.1.le (show 20 < 60 by norm_num)
    have h4 : 0 ≤ K.π / (K.Q : ℝ) ^ 60 := div_nonneg hb.arithmeticOrder.1.le (hb.powStrictBound_3 60).le
    rw [mul_assoc]
    linarith
  obtain ⟨g, hg⟩ := hZAddBound Z (submoduleInProof_131 Z α γ 1 (u : ℤ))
    z 0 _ hc.hElimGt
    (keyMemComplSingletonIff Z z 0 hc.hElimGt α γ hc.ne (u : ℤ))
  have onePointInfty_2 : ExplicitBounds.ExplicitBoundsCondition (submoduleInProof_91 g Z) (submoduleInProof_131 Z α γ 1 (u : ℤ)) (K.π / (K.Q : ℝ) ^ 20) :=
    le_trans hg (by linarith)
  have hSubmoduleEqBy_23 : ExplicitBounds.ExplicitBoundsCondition (submoduleInProof_91 g Z) (submoduleInProof_131 Z α γ 1 (u : ℤ)) K.π :=
    le_trans onePointInfty_2 (div_le_self hb.arithmeticOrder.1.le (hb.powBoundInProof_51 20))
  have happ : submoduleInProof_211 (fun v => Function.update v α (v α + ((q : ℕ) : ℤ) ^ m * v γ)) Z =
      submoduleInProof_131 Z α γ 1 (u : ℤ) := by
    funext β ω
    by_cases hβ : β = α
    · subst hβ
      simp [submoduleInProof_211, submoduleInProof_131, hu]
    · simp [submoduleInProof_211, submoduleInProof_131, hβ]
  refine ⟨g, happ ▸ onePointInfty_2, ?_⟩
  have hk1Impl : 1 ≤ K.k := le_trans (by norm_num) hb.nodes.1
  have he1 : 1 ≤ K.logFinrank_3 60 := hb.oneLeLogFinrank le_rfl
  have finInfLeD := levelInProof_3 hb (Z' := submoduleInProof_131 Z α γ 1 (u : ℤ)) g hc.hElimGt hc.factorialBound hc.card
  have hcc : 1 + 2 ≤ K.Q ^ 59 :=
    le_trans (by norm_num) (hb.powBoundInProof_56 (show 0 < 59 by norm_num))
  have hy := LevelCondition.levelConditionGeMul hb hc.cardGt_2 hc.rep
  have hSubmoduleIdentity_64 : submoduleInProof_131 Z α γ 1 ((0 : ℕ) : ℤ) = Z := by simp [submoduleInProof_131]
  have h0 := hf 0 (by simpa using (Real.exp_pos K.J).le)
  rw [hSubmoduleIdentity_64] at h0
  have d0 := LevelCondition.distLevel hb finInfLeD.2.1 hy h0 (by norm_num) (by norm_num) hcc
  have A0Impl : dist y ((K.k : ℝ≥0)⁻¹ • f 0) ≤ 4 * K.logFinrank_3 60 :=
    distLeMul_26 hk1Impl he1 ((le_abs_self _).trans (by simpa [d0.2.2.2.2] using d0.1))
  have hgy : K.LevelCondition (submoduleInProof_131 Z α γ 1 (u : ℤ)) ((K.k : ℝ≥0) • a) (g • ((K.k : ℝ≥0) • y))
      (K.k * K.logFinrank_3 60) 99 1 :=
    LevelCondition.valEMembership hb hSubmoduleEqBy_23 (LevelCondition.smul hb g hc.hElimGt.1 hy)
  have hU := hf u (by rw [hPowEqExp_3]; exact Real.exp_le_exp.2 hJImpl)
  have d1 := LevelCondition.distLevel hb (finInfLeD.2.2 hSubmoduleEqBy_23) hgy hU (by norm_num) (by norm_num) hcc
  have hcomm : g • ((K.k : ℝ≥0) • y) = (K.k : ℝ≥0) • (g • y) := A.subgroupEquivNatAbsEq g _ y
  have A1 : dist (g • y) ((K.k : ℝ≥0)⁻¹ • f u) ≤ 4 * K.logFinrank_3 60 :=
    distLeMul_26 hk1Impl he1 (hcomm ▸ (le_abs_self _).trans (by simpa [d1.2.2.2.2] using d1.1))
  have hnuImpl : g • (A.pl q).isUnitIffEval ((m : ℝ≥0) • y) = (A.pl q).isUnitIffEval ((m : ℝ≥0) • (g • y)) := by
    rw [← (A.placeEq q g ((m : ℝ≥0) • y) 0 ((A.pl q).isUnitIffEval 0)).1]
    exact congrArg _ (A.subgroupEquivNatAbsEq g _ y)
  have e1 := (distBound_98 q m (g • y) ((K.k : ℝ≥0)⁻¹ • f u)).trans
    (mul_le_mul_of_nonneg_left A1 (Nat.cast_nonneg m))
  have e3Impl := (distBound_98 q m y ((K.k : ℝ≥0)⁻¹ • f 0)).trans
    (mul_le_mul_of_nonneg_left A0Impl (Nat.cast_nonneg m))
  rw [dist_comm] at e3Impl hstepImpl
  have hMulLeMulOfNonnegLeftIdentity_5 := mul_le_mul_of_nonneg_left (hb.logFinrankBound (show 59 < 60 by norm_num))
    (Nat.cast_nonneg (α := ℝ) m)
  have hme : 0 ≤ (m : ℝ) * K.logFinrank_3 60 :=
    mul_nonneg (Nat.cast_nonneg m) (hb.logFinrankPos 60).le
  rw [hnuImpl]
  calc _ ≤ _ := dist_triangle4 _ ((A.pl q).isUnitIffEval ((m : ℝ≥0) • (K.k : ℝ≥0)⁻¹ • f u))
        ((A.pl q).isUnitIffEval ((m : ℝ≥0) • (K.k : ℝ≥0)⁻¹ • f 0)) _
    _ ≤ m * (4 * K.logFinrank_3 60) + m * K.logFinrank_3 60 + m * (4 * K.logFinrank_3 60) := by gcongr
    _ ≤ m * K.logFinrank_3 59 := by linarith

end LevelLevelData

end ExplicitBounds.PrimeLevels
