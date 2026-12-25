import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.LevelPackages.LevelNonpos
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.LevelPackages.LawLocSubMass

open scoped NNReal
noncomputable section
namespace ExplicitBounds.PrimeLevels
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction

namespace LevelLevelData
variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} {K : LevelLevelData d n}
  {σ : Type} [Fintype σ] [DecidableEq σ]


private theorem levelInProof_18 : SubalgebraDifferentiableOnCondition.SubmodulePrimesSubmoduleCondition_2 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h, -⟩ := SubalgebraDifferentiableOnCondition.leRflHyPrimes; exact h

private theorem levelInProof_14 : SubalgebraDifferentiableOnCondition.SubgroupEquivLocCondition_3 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ :=
      SubalgebraDifferentiableOnCondition.leRflHyPrimes; exact h

private theorem levelInProof_13 : SubalgebraDifferentiableOnCondition.SubmodulePrimesSubmoduleCondition := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ :=
      SubalgebraDifferentiableOnCondition.leRflHyPrimes; exact h

private theorem levelInProof_17 : SubalgebraDifferentiableOnCondition.ExplicitBoundsCondition_10 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, h, -⟩ := SubalgebraDifferentiableOnCondition.leRflHyPrimes; exact h

private theorem levelInProof_19 : SubalgebraDifferentiableOnCondition.SubmoduleRangeCondition_2 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ :=
      SubalgebraDifferentiableOnCondition.leRflHyPrimes
  exact h

private theorem submoduleCondition_59 : SubalgebraDifferentiableOnCondition.SubmoduleCondition_64 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ :=
    SubalgebraDifferentiableOnCondition.leRflHyPrimes
  exact h

private theorem submoduleCondition_44 : SubalgebraDifferentiableOnCondition.SubmoduleCondition_63 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ :=
    SubalgebraDifferentiableOnCondition.leRflHyPrimes
  exact h

private theorem submoduleMCondition_6 : SubalgebraDifferentiableOnCondition.SubmoduleMCondition_5 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ :=
    SubalgebraDifferentiableOnCondition.leRflHyPrimes
  exact h

private theorem submoduleMCondition_4 : SubalgebraDifferentiableOnCondition.SubmoduleMCondition_6 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ :=
    SubalgebraDifferentiableOnCondition.leRflHyPrimes
  exact h

private theorem submoduleMCondition_5 : SubalgebraDifferentiableOnCondition.SubmoduleMCondition_7 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    h, -⟩ := SubalgebraDifferentiableOnCondition.leRflHyPrimes
  exact h

private theorem levelInProof_15 : SubalgebraDifferentiableOnCondition.SubmoduleExpCondition_6 :=
    SubalgebraDifferentiableOnCondition.leRflHyPrimes.1

private theorem levelInProof_16 : DependsOnRenamingTheory.PrimesSubmodulePrimesCondition := by
  obtain ⟨-, -, -, -, -, -, -, -, h, -⟩ := DependsOnRenamingTheory.lawLocSubMass submoduleConditionLocMeasure maxConditionCardCondition
      SubalgebraDifferentiableOnCondition.leRflHyPrimes; exact h

private theorem famInProof_5 {S : RootAckPrimesLogSizesData d n} {Z : σ → submoduleInProof_63} {p p' m : ℝ} (hZImpl :
    SubalgebraDifferentiableOnCondition.AddSubmonoidIsOpenIsOpenAnalyticOn S Z p m)
    (hp : p ≤ p') : SubalgebraDifferentiableOnCondition.AddSubmonoidIsOpenIsOpenAnalyticOn S Z p' m := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, primesCondition_5, -⟩ :=
    submoduleConditionLocMeasure
  obtain ⟨B, hB, hW⟩ := hZImpl
  exact ⟨B, hB, fun P hP logHeightInProof_8 => (hW P hP logHeightInProof_8).imp fun E hE => primesCondition_5 _ Z E p p' hE hp⟩

private theorem elimInProof_147 {S : RootAckPrimesLogSizesData d n} {Z : σ → submoduleInProof_63} {p m : ℝ} (hZImpl :
    SubalgebraDifferentiableOnCondition.AddSubmonoidIsOpenIsOpenAnalyticOn S Z p m)
    (hL : ∀ α, Loc (Z α)) (g : subgroupEquiv) : SubalgebraDifferentiableOnCondition.AddSubmonoidIsOpenIsOpenAnalyticOn S (submoduleInProof_91 g Z) p m := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hZInProof, -⟩ := submoduleConditionLocMeasure
  obtain ⟨B, hB, hW⟩ := hZImpl
  exact ⟨B, hB, fun P hP logHeightInProof_8 => (hW P hP logHeightInProof_8).elim fun E hE => ⟨_, hZInProof _ Z E p hE hL g⟩⟩

private theorem impHZ {S : RootAckPrimesLogSizesData d n} {Z Z' : σ → submoduleInProof_63} {p m π : ℝ} (hZImpl :
    SubalgebraDifferentiableOnCondition.AddSubmonoidIsOpenIsOpenAnalyticOn S Z p m)
    (hZ' : ExplicitBoundsCondition Z Z' π) : SubalgebraDifferentiableOnCondition.AddSubmonoidIsOpenIsOpenAnalyticOn S Z' (p + π) m := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, onePointInfty_2, -⟩ := submoduleConditionLocMeasure
  obtain ⟨B, hB, hW⟩ := hZImpl
  exact ⟨B, hB, fun P hP logHeightInProof_8 => (hW P hP logHeightInProof_8).imp fun E hE => onePointInfty_2 _ Z Z' E p π hE hZ'⟩

private theorem lamSmul (S : RootAckPrimesLogSizesData d n) (Z : σ → submoduleInProof_63) (p m : ℝ) (hm : 0 ≤ m) :
    SubalgebraDifferentiableOnCondition.ExplicitBoundsCondition_2 S Z 0 0 0 p m := by
  refine ⟨∅, by simpa using hm, fun P hP _ E hE => ?_⟩
  have hζ := (S.lamInProof_16 P hP).smul E 0 0 hE.1
  simp only [_root_.smul_zero, RadialMetricAction.zero_smul'] at hζ
  have hr := ArithmeticGaussianGeometry.resIdentity P (0 : ℝ≥0) (0 : A.M.F)
  simp only [RadialMetricAction.zero_smul'] at hr
  simp [hζ, hr]

theorem LevelCondition.mono (h : K.AddBoundPowBoundLevelLamLevelData) {Z : σ → submoduleInProof_63} {a : σ × Fin n → ℝ≥0} {y : A.M.F}
    {e e' : ℝ} {i i' c c' : ℕ} (hy : K.LevelCondition Z a y e i c) (he : e ≤ e') (hi : i' ≤ i)
    (hc : c ≤ c') : K.LevelCondition Z a y e' i' c' :=
  ⟨hy.1.mono h hc, levelInProof_18 _ _ _ _ _ _ _ _ _ _ hy.2 he
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) h.arithmeticOrder.1.le)
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) h.valueNonneg_10)⟩

theorem LevelCondition.smul (h : K.AddBoundPowBoundLevelLamLevelData) {Z : σ → submoduleInProof_63} {a : σ × Fin n → ℝ≥0} {y : A.M.F}
    {e : ℝ} {i c : ℕ} (g : subgroupEquiv) (hZImpl : ∀ α, Loc (Z α)) (hy : K.LevelCondition Z a y e i c) :
    K.LevelCondition (submoduleInProof_91 g Z) a (g • y) e i c :=
  ⟨hy.1.smul h g, levelInProof_14 _ _ _ _ _ _ _ g hy.2 (levelInProof_17 K.level a).1 hZImpl⟩

theorem LevelCondition.valEMembership (h : K.AddBoundPowBoundLevelLamLevelData) {Z Z' : σ → submoduleInProof_63} {a : σ × Fin n → ℝ≥0}
    {y : A.M.F} {e : ℝ} {i c : ℕ} (hZImpl : ExplicitBoundsCondition Z Z' K.π) (hy : K.LevelCondition Z a y e (i + 1) c) :
    K.LevelCondition Z' a y e i c := by
  refine ⟨hy.1, ?_⟩
  have h' := levelInProof_13 _ _ _ _ _ _ _ Z' K.π hy.2 hZImpl
  rwa [Nat.cast_succ, add_one_mul, add_sub_cancel_right] at h'

theorem LevelCondition.succBoxMem (h : K.AddBoundPowBoundLevelLamLevelData) {Z : σ → submoduleInProof_63} {a b : σ × Fin n → ℝ≥0}
    {y y' : A.M.F} {e e' : ℝ} {i c c' : ℕ} (hy : K.LevelCondition Z a y e i c)
    (hy' : K.LevelCondition Z b y' e' i c') (hc : c + c' ≤ K.Q ^ 60) :
    K.LevelCondition Z (a + b) (y ⊞₂ y') (e + e' + 1) i (c + c' + 1) := by
  have hlowImpl := hy.1.low h ((Nat.le_add_right c c').trans hc)
  have hLowIdentity_3 := hy'.1.low h ((Nat.le_add_left c' c).trans hc)
  refine ⟨hy.1.succBoxMem h hy'.1 hc, levelInProof_18 _ _ _ _ _ _ _ _ _ _
    (submoduleCondition_59 _ _ _ _ _ _ _ _ _ _ _ hy.2 hy'.2 hlowImpl hLowIdentity_3) ?_ le_rfl ?_⟩
  · linarith [h.levelLeOne_2]
  · push_cast
    linarith [h.lamBinEntropy_2.2.1]

theorem LevelCondition.valuationLeSize (h : K.AddBoundPowBoundLevelLamLevelData) {Z : σ → submoduleInProof_63} {a : σ × Fin n → ℝ≥0} {y : A.M.F}
    {e : ℝ} {i c : ℕ} (N : ℕ) (hy : K.LevelCondition Z a y e i c) :
    K.LevelCondition Z ((N : ℝ≥0) • a) ((N : ℝ≥0) • y) (N * e) i ((N + 1) * c) := by
  have hrep := submoduleCondition_44 _ _ _ _ _ _ _ (N : ℝ≥0) hy.2
  rw [NNReal.coe_natCast] at hrep
  refine ⟨(hy.1.valuationLeSize h N).mono h (Nat.mul_le_mul_right c N.le_succ),
    levelInProof_18 _ _ _ _ _ _ _ _ _ _ hrep le_rfl le_rfl ?_⟩
  have := mul_nonneg (mul_nonneg N.cast_nonneg c.cast_nonneg) h.valueNonneg_10
  push_cast
  linarith

theorem LevelCondition.levelConditionGeMul (h : K.AddBoundPowBoundLevelLamLevelData) {Z : σ → submoduleInProof_63} {a : σ × Fin n → ℝ≥0}
    {y : A.M.F} {e : ℝ} {i : ℕ} (hs : K.SupportMonomialCondition_5 y) (hy : K.LevelCondition Z a y e i 1) :
    K.LevelCondition Z ((K.k : ℝ≥0) • a) ((K.k : ℝ≥0) • y) (K.k * e) i 1 := by
  have hrep := submoduleCondition_44 _ _ _ _ _ _ _ (K.k : ℝ≥0) hy.2
  rw [NNReal.coe_natCast] at hrep
  exact ⟨hs.smulMonoGe h hy.1.1, hrep⟩

theorem levelCondition (h : K.AddBoundPowBoundLevelLamLevelData) (Z : σ → submoduleInProof_63) (i : ℕ) : K.LevelCondition Z 0 0 0 i 0 :=
  ⟨aevalIffZeroMul h, lamSmul _ _ _ _ (by simp)⟩

theorem LevelCondition.renameToRingHom (h : K.AddBoundPowBoundLevelLamLevelData) {τ : Type} [Fintype τ] [DecidableEq τ] {f : τ → σ}
    {Z : σ → submoduleInProof_63} {a : σ × Fin n → ℝ≥0} {b : τ × Fin n → ℝ≥0} {y : A.M.F} {e : ℝ} {i c : ℕ}
    (hf : Function.Injective f) (hab : ∀ β j, a (f β, j) = b (β, j))
    (ha : ∀ x, x.1 ∉ Set.range f → a x = 0) (hy : K.LevelCondition (Z ∘ f) b y e i c) :
    K.LevelCondition Z a y e i c := by
  have hb : (fun x : τ × Fin n => a (f x.1, x.2)) = b := funext fun x => hab x.1 x.2
  refine ⟨hy.1, levelInProof_19 _ ⟨f, hf⟩ _ _ _ _ _ _ ?_ ha⟩
  change SubalgebraDifferentiableOnCondition.ExplicitBoundsCondition_2 K.level (Z ∘ f)
      (fun x : τ × Fin n => a (f x.1, x.2)) y e _ _
  rw [hb]
  exact hy.2

theorem LevelCondition.levelInProof (h : K.AddBoundPowBoundLevelLamLevelData) {Z : σ → submoduleInProof_63} {a : σ × Fin n → ℝ≥0} {y : A.M.F}
    {e : ℝ} {i c : ℕ} (hy : K.LevelCondition Z a y e i c) :
    DependsOnRenamingTheory.NatDegreeBoundedDegreeCondition_2 K.level Z y e (i * K.π) (c * K.μ) := by
  have hs := levelInProof_16 K.level Z Z _ y e _ _ 0 (fun _ => AddMonoidHom.id _) hy.2
    (levelInProof_17 K.level a).1 ⟨∅, by simp, fun _ _ _ => ⟨fun x => ⟨x, rfl⟩, fun _ => rfl⟩⟩
  rwa [add_zero] at hs

theorem levelInProof_3 (h : K.AddBoundPowBoundLevelLamLevelData) {Z Z' : σ → submoduleInProof_63} {z : σ → ℝ} (g : subgroupEquiv)
    (hZImpl : LocMeasureCondition_4 Z z 0) (hz : ∀ α, K.realInProof_15 ≤ z α) (hcard : Fintype.card σ ≤ K.Q ^ 15) :
    SubalgebraDifferentiableOnCondition.AddSubmonoidIsOpenIsOpenAnalyticOn K.level Z K.π 0 ∧ SubalgebraDifferentiableOnCondition.AddSubmonoidIsOpenIsOpenAnalyticOn K.level Z (10 * K.π) 0 ∧
      (ExplicitBoundsCondition (submoduleInProof_91 g Z) Z' K.π → SubalgebraDifferentiableOnCondition.AddSubmonoidIsOpenIsOpenAnalyticOn K.level Z' (10 * K.π) 0) := by
  have hsum : ∑ α, 2 * Real.exp (n * K.level.realInProof_18 - z α) ≤ K.π := calc
    _ ≤ ∑ _α : σ, 2 * Real.exp (n * K.level.realInProof_18 - K.realInProof_15) :=
        Finset.sum_le_sum fun α _ => by have := hz α; gcongr
    _ = Fintype.card σ * (2 * Real.exp (n * K.level.realInProof_18 - K.realInProof_15)) := by simp
    _ ≤ 100 * (K.Q : ℝ) ^ 15 * Real.exp (n * K.level.realInProof_18 - K.realInProof_15) := by
        have hc : (Fintype.card σ : ℝ) ≤ (K.Q : ℝ) ^ 15 := by exact_mod_cast hcard
        nlinarith [Real.exp_pos (n * K.level.realInProof_18 - K.realInProof_15), h.powStrictBound_3 15]
    _ ≤ (K.Q : ℝ) ^ 60 * Real.exp (n * K.level.realInProof_18 - K.realInProof_15) := by
        gcongr; exact h.powBoundInProof_37 (by norm_num)
    _ ≤ K.π := h.arithmeticOrder.2.2
  have hπ := h.arithmeticOrder.1
  have h₁ : SubalgebraDifferentiableOnCondition.AddSubmonoidIsOpenIsOpenAnalyticOn K.level Z K.π 0 := famInProof_5 (levelInProof_15 K.level Z z 0
      hZImpl) (by linarith)
  exact ⟨h₁, famInProof_5 h₁ (by linarith),
    fun hZ' => famInProof_5 (impHZ (elimInProof_147 h₁ hZImpl.1 g) hZ') (by linarith)⟩

set_option maxRecDepth 100000 in
theorem LevelCondition.distLevel (h : K.AddBoundPowBoundLevelLamLevelData) {Z : σ → submoduleInProof_63} {a b : σ × Fin n → ℝ≥0}
    {y y' : A.M.F} {e e' : ℝ} {i i' c c' : ℕ} (hZImpl : SubalgebraDifferentiableOnCondition.AddSubmonoidIsOpenIsOpenAnalyticOn K.level Z (10 * K.π) 0)
    (hy : K.LevelCondition Z a y e i c) (hy' : K.LevelCondition Z b y' e' i' c') (hi : 10 ≤ i)
    (hi' : 10 ≤ i') (hc : c + c' ≤ K.Q ^ 59) :
    |dist y y' - SubalgebraDifferentiableOnCondition.extIffInProof K.level a b| ≤ e + e' + 1 ∧
      |conePairing y.shiftByNegFirstMoment y'.shiftByNegFirstMoment - SubalgebraDifferentiableOnCondition.extIffInProof_2 K.level (fun x => (a x : ℝ)) fun x => (b x : ℝ)| ≤
        e * SubalgebraDifferentiableOnCondition.extIffInProof K.level b 0 + e' * (SubalgebraDifferentiableOnCondition.extIffInProof K.level a 0 + 2 *
            e) + 1 ∧
      |radius y.shiftByNegFirstMoment - SubalgebraDifferentiableOnCondition.extIffInProof K.level a 0| ≤ e ∧ |y.firstMoment| ≤ e ∧
          SubalgebraDifferentiableOnCondition.extIffInProof K.level a a = 0 := by
  have hμ := h.valueNonneg_10
  have hPowEqLeTrans_18 : c + c' ≤ K.Q ^ 60 :=
    hc.trans (Nat.pow_le_pow_right (by linarith [h.hLe_4]) (by norm_num))
  have hAddLeFoldl : (c : ℝ) * K.μ + c' * K.μ + 0 + K.level.rootAck_2 < K.level.idealNeZero.card := by
    refine h.xLtLevel ?_
    have hcrImpl : ((c + c' : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 59 := by exact_mod_cast hc
    have hQ := h.powBoundInProof_37 (i := 59) (j := 60) (by norm_num)
    push_cast at hcrImpl
    nlinarith [h.lamBinEntropy_2.2.1, h.powBoundInProof_51 59]
  have hLevelEqBy_4 : (c : ℝ) * K.μ + 0 < K.level.idealNeZero.card := by
    nlinarith [h.lamBinEntropy_2.1, c'.cast_nonneg (α := ℝ)]
  have hLevelEqBy_3 : (c' : ℝ) * K.μ + 0 < K.level.idealNeZero.card := by
    nlinarith [h.lamBinEntropy_2.1, c.cast_nonneg (α := ℝ)]
  have hlowImpl := hy.1.low h ((Nat.le_add_right c c').trans hPowEqLeTrans_18)
  have hLowIdentity_3 := hy'.1.low h ((Nat.le_add_left c' c).trans hPowEqLeTrans_18)
  have hp : ∀ j : ℕ, 10 ≤ j → 10 * K.π ≤ j * K.π := fun j hj =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast hj) h.arithmeticOrder.1.le
  have r : SubalgebraDifferentiableOnCondition.ExplicitBoundsCondition_2 K.level Z a y e (10 * K.π) (c * K.μ) :=
    levelInProof_18 _ _ _ _ _ _ _ _ _ _ hy.2 le_rfl (hp i hi) le_rfl
  have r' : SubalgebraDifferentiableOnCondition.ExplicitBoundsCondition_2 K.level Z b y' e' (10 * K.π) (c' * K.μ) :=
    levelInProof_18 _ _ _ _ _ _ _ _ _ _ hy'.2 le_rfl (hp i' hi') le_rfl
  have hD := submoduleMCondition_6 _ _ _ _ _ _ _ _ _ _ _ _ r r' hlowImpl hLowIdentity_3 hZImpl hAddLeFoldl
  have hI := submoduleMCondition_5 _ _ _ _ _ _ _ _ _ _ _ _ r r' hlowImpl hLowIdentity_3 hZImpl hAddLeFoldl
  have hN := submoduleMCondition_4 _ _ _ _ _ _ _ _ r hZImpl hLevelEqBy_4
  have hN' := submoduleMCondition_4 _ _ _ _ _ _ _ _ r' hZImpl hLevelEqBy_3
  have htrImpl := h.levelLeOne_2
  have hLevelEqSqrtNonneg : 0 ≤ K.level.dimCondition_2 := Real.sqrt_nonneg _
  have heImpl : 0 ≤ e' := (abs_nonneg _).trans hN'.2.2
  have hny : radius y ≤ SubalgebraDifferentiableOnCondition.extIffInProof K.level a 0 + e := by linarith [(abs_le.1 hN.1).2]
  refine ⟨hD.1.trans
      (by linarith), hI.trans ?_, hN.2.1, hN.2.2,
      by simp [SubalgebraDifferentiableOnCondition.extIffInProof, SubalgebraDifferentiableOnCondition.extIffInProof_2]⟩
  nlinarith [mul_le_mul_of_nonneg_left hny heImpl]

end LevelLevelData

end ExplicitBounds.PrimeLevels
