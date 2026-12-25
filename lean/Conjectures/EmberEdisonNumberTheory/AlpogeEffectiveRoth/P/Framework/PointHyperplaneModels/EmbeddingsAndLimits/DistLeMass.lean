module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.NormLeN
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.SFiniteConvComm
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.GenEqUniv

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal BigOperators Measure
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.DiracSFiniteTheory
open RadialMetricAction BinaryForms SubmoduleSystem FiniteMassSubmoduleSystem
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]

def coneZMod_4 (L : OnePoint K → OneCoordFiltration M) (c : ℝ≥0) (s : OnePoint K) : OneCoordFiltration (finsuppEqAdd M) :=
  mapFiltration (zMod_33 M) zModApp (L s) ⊞₂ c • normLeN M s

section One
variable (hM : M.mass = 1) {L : OnePoint K → OneCoordFiltration M} {c : ℝ≥0} {s s' : OnePoint K}
include hM
omit [IsAlgClosed K]

theorem coneZMod_3 (h : s ≠ s') (c : ℝ≥0) (x : OneCoordFiltration M) :
    IdealIndRenameBindData (c • normLeN M s) (c • normLeN M s') (mapFiltration (zMod_33 M) zModApp x) :=
  IdealIndRenameBindData.stepCondition (((valBotOneIdentity hM h).sEqStep _).1 (zMod_98 hM s s' x)) c

theorem coneZMod_2 (h : s ≠ s') (o : L2Filtration.IsOpposite (L s) (L s')) : L2Filtration.IsOpposite (coneZMod_4 L c s) (coneZMod_4 L c s') :=
  (matrixIdentityHnEq (valueEqZero_12 (valBotOneIdentity hM h) c) ((coneIff _ _).2 o) (coneZMod_3 hM h c _) (coneZMod_3 hM h c _)).1

theorem coneZModCone (h : s ≠ s') (o : L2Filtration.IsOpposite (L s) (L s')) {y : OneCoordFiltration M} (k : L2Filtration.PairingsCancelOnSteps (L s) (L s') y) :
    L2Filtration.PairingsCancelOnSteps (coneZMod_4 L c s) (coneZMod_4 L c s') (mapFiltration (zMod_33 M) zModApp y) :=
  ((coneZMod_2 hM h o).sEqStep _).2 <|
    (matrixIdentityHnEq (valueEqZero_12 (valBotOneIdentity hM h) c) ((coneIff _ _).2 o) (coneZMod_3 hM h c _) (coneZMod_3 hM h c _)).2 _
      (coneZMod_3 hM h c y) ((((coneIff _ _).2 o).sEqStep _).1 (coneInProof_4 _ _ o k))

theorem coneZModEqMul (hc : c ≠ 0) (s : OnePoint K) : (coneZMod_4 L c s).rankMeasure = (L s).rankMeasure ∗ measureInProof_8 (c * (1 / 2)) := by
  have prod := L2Filtration.prodIdentity_14 (x := mapFiltration (zMod_33 M) zModApp (L s)) (y := c • normLeN M s) fun a b =>
    mulIdentity_194 (indepEqStep hM) ⟨_, rfl⟩ ⟨s, _, L2Filtration.stepBoundInProof hc _ b⟩
  rw [coneZMod_4, L2Filtration.measureIdentity_9, prod, mapFiltration, L2Filtration.stepIdentityEq,
    measureIdentity_27 (x := normLeN M s) (subEqStep (L := OneCoordSub (finsuppEqAdd M)) (oneIdentity_43 hM) (flatSubEq hM s)) hc]
  rfl

theorem distEqMul_10 (s : OnePoint K) : dist (mapFiltration (zMod_33 M) zModApp (L s)) (coneZMod_4 L c s) = c * (1 / 2) := by
  rw [coneZMod_4, distIdentity_4, valuationIdentity_3, normLeN, sqEqSqValueNonnegEq_3 (L := OneCoordSub (finsuppEqAdd M)) (oneIdentity_43 hM) (flatSubEq hM s)]
end One

omit [CharP K p] [IsAlgClosed K] in
theorem zModIff_7 {L : OnePoint K → OneCoordFiltration M} {y : OneCoordFiltration M} : OnePointInftyCondition L y ↔
    L2Filtration.PairingsCancelOnSteps (L (onePointEmbedding p (0 : ZMod p))) (L (onePointEmbedding p (1 : ZMod p))) y ∧
      L2Filtration.PairingsCancelOnSteps (L (onePointEmbedding p (0 : ZMod p))) (L (onePointEmbedding p .infty)) y ∧
        L2Filtration.PairingsCancelOnSteps (L (onePointEmbedding p (1 : ZMod p))) (L (onePointEmbedding p .infty)) y := by
  rw [zModEqOnePoint, evalIdentity_34, onePointIdentity_4, OnePointInftyCondition]

omit [CharP K p] [IsAlgClosed K] in
theorem impInProof_3 {M' : FiniteMassSubmoduleSystem.{0} K} {L : OnePoint K → OneCoordFiltration M} {L' : OnePoint K → OneCoordFiltration M'} {y : OneCoordFiltration M} {y' : OneCoordFiltration M'}
    (h : ∀ s s', s ≠ s' → L2Filtration.PairingsCancelOnSteps (L (onePointEmbedding p s)) (L (onePointEmbedding p s')) y → L2Filtration.PairingsCancelOnSteps (L' (onePointEmbedding p s)) (L' (onePointEmbedding p s')) y')
    (k : OnePointInftyCondition L y) : OnePointInftyCondition L' y' :=
  (zModIff_7 p).2 (((zModIff_7 p).1 k).imp (h _ _ (by simp)) (And.imp (h _ _ (by simp)) (h _ _ (by simp))))

theorem coneZModGePow (hM : M.mass = 1) {L : OnePoint K → OneCoordFiltration M} (hL : OnePointTopPlaceData p L) (i : ℕ) :
    OnePointTopPlaceData p (coneZMod_4 L ((p : ℝ≥0) ^ i)⁻¹) where
  topInProof s s' h := coneZMod_2 hM ((onePointEmbedding p).injective.ne h) (hL.topInProof s s' h)
  placeInProof s := by
    have ne : ((p : ℝ≥0) ^ i)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))
    refine (tendstoNhdsUniqueHEGt p (rangeBound K) (fun v => mapFiltration (zMod_33 M) zModApp (L v)) (fun v => ((p : ℝ≥0) ^ i)⁻¹ • normLeN M v)
      (onePointEmbedding p s) (indepEqStep hM) (fun v _ a => .gen ⟨_, rfl⟩) fun v _ a => .gen ⟨v, _, L2Filtration.stepBoundInProof ne _ a⟩).trans ?_
    rw [appRangeCondition, hL.placeInProof s, (powGt_12 p (topInjective p hM) i).placeInProof s, coneZMod_4]

omit [IsAlgClosed K] in
theorem appSub_6 {N P : FiniteMassSubmoduleSystem.{0} K} {φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem} (hφ : ∀ A, rank (M := N) (φ.app Unit A) = rank A)
    {ψ : N.toSubmoduleSystem.Hom P.toSubmoduleSystem} (hψ : ∀ A, rank (M := P) (ψ.app Unit A) = rank A) (A : M.Sub Unit) :
    rank (M := P) ((ψ.comp φ).app Unit A) = rank A := (hψ _).trans (hφ A)

omit [IsAlgClosed K] in
theorem coneIdentity_43 {N P : FiniteMassSubmoduleSystem.{0} K} (φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem) (hφ) (ψ : N.toSubmoduleSystem.Hom P.toSubmoduleSystem) (hψ) (x : OneCoordFiltration M) :
    mapFiltration (ψ.comp φ) (appSub_6 hφ hψ) x = mapFiltration ψ hψ (mapFiltration φ hφ x) := L2Filtration.ext rfl

structure MetricSpaceCountablePolynomialDep (L : OnePoint K → OneCoordFiltration M) (r : ℝ) (ν : Measure ℝ) where
  N : FiniteMassSubmoduleSystem.{0} K
  mass : N.mass = 1
  φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem
  hAppIdentity_2 : ∀ A : M.Sub Unit, rank (M := N) (φ.app Unit A) = rank A
  T : OnePoint K → OneCoordFiltration N
  setoidGt : OnePointTopPlaceData p T
  comapBound : ∀ s s' y, s ≠ s' → L2Filtration.PairingsCancelOnSteps (L (onePointEmbedding p s)) (L (onePointEmbedding p s')) y →
    L2Filtration.PairingsCancelOnSteps (T (onePointEmbedding p s)) (T (onePointEmbedding p s')) (mapFiltration φ hAppIdentity_2 y)
  dist_le : ∀ s, dist (T s) (mapFiltration φ hAppIdentity_2 (L s)) ≤ r
  tail : ∀ s (A : ℝ≥0), ∃ y, L2Filtration.LowStepFtopData y (A + r) ∧ dist (T s) y ≤ dist (L s) ((L s).truncate A)
  law : ∀ s, (T s).rankMeasure = (L s).rankMeasure ∗ ν

variable {p} {L : OnePoint K → OneCoordFiltration M} {r r' : ℝ} {ν : Measure ℝ}

def MetricSpaceCountablePolynomialDep.aevalIff (hM : M.mass = 1) (hL : OnePointTopPlaceData p L) : MetricSpaceCountablePolynomialDep p L 0 (Measure.dirac 0) where
  N := M
  mass := hM
  φ := Hom.idImpl _
  hAppIdentity_2 _ := rfl
  T := L
  setoidGt := hL
  comapBound _ _ _ _ k := k
  dist_le s := (dist_self (L s)).le
  tail s A := ⟨_, (add_zero (A : ℝ)).symm ▸ L2Filtration.lowIteEqLeft (L s) A, le_rfl⟩
  law _ := (Measure.conv_dirac_zero _).symm

def MetricSpaceCountablePolynomialDep.succImpl [SFinite ν] (S : MetricSpaceCountablePolynomialDep p L r ν) (i : ℕ) (h : r + (((p : ℝ≥0) ^ i)⁻¹ : ℝ≥0) * (1 / 2) ≤ r') :
    MetricSpaceCountablePolynomialDep p L r' (ν ∗ measureInProof_8 ((((p : ℝ≥0) ^ i)⁻¹ : ℝ≥0) * (1 / 2))) where
  N := finsuppEqAdd S.N
  mass := oneIdentity_43 S.mass
  φ := (zMod_33 S.N).comp S.φ
  hAppIdentity_2 := appSub_6 S.hAppIdentity_2 zModApp
  T := coneZMod_4 S.T ((p : ℝ≥0) ^ i)⁻¹
  setoidGt := coneZModGePow p S.mass S.setoidGt i
  comapBound s s' y ne k := by
    rw [coneIdentity_43 S.φ S.hAppIdentity_2 _ zModApp]
    exact coneZModCone S.mass ((onePointEmbedding p).injective.ne ne) (S.setoidGt.topInProof s s' ne) (S.comapBound s s' y ne k)
  dist_le s := by
    rw [coneIdentity_43 S.φ S.hAppIdentity_2 _ zModApp]
    refine (dist_triangle_left _ _ (mapFiltration (zMod_33 S.N) zModApp (S.T s))).trans ?_
    have := (isometryCone (zMod_33 S.N) zModApp).dist_eq (S.T s) (mapFiltration S.φ S.hAppIdentity_2 (L s))
    exact (add_le_add (distEqMul_10 S.mass s).le (this.trans_le (S.dist_le s))).trans (by linarith)
  tail s A := by
    obtain ⟨y, hy, isOpenMemTarget⟩ := S.tail s A
    refine ⟨mapFiltration (zMod_33 S.N) zModApp y ⊞₂ ((p : ℝ≥0) ^ i)⁻¹ • normLeN S.N s,
      (LowStepFtopData.box (LowStepFtopData.isometryOfDistEq _ _ _ hy) ((lowIteEqLeft_2 _).smul _)).mono (by linarith), (distBound ..).trans ?_⟩
    rwa [dist_self, add_zero, (isometryCone _ _).dist_eq]
  law s := by
    rw [coneZModEqMul S.mass (inv_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))), S.law,
      Measure.conv_assoc]

variable (p) in
def subalgebraGt (i₀ n : ℕ) : ℝ := (((p : ℝ≥0) ^ (i₀ + n))⁻¹ : ℝ≥0)

theorem subalgebraGtPos (i₀ n : ℕ) : 0 < subalgebraGt p i₀ n := by
  have := (Fact.out : p.Prime).pos
  unfold subalgebraGt
  positivity

theorem subalgebraGtBound (i₀ n : ℕ) : 2 * subalgebraGt p i₀ (n + 1) ≤ subalgebraGt p i₀ n := by
  have two : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have e : subalgebraGt p i₀ n = p * subalgebraGt p i₀ (n + 1) := by
    simp only [subalgebraGt, ← add_assoc, pow_succ]
    push_cast
    field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_right two (subalgebraGtPos _ _).le

theorem subalgebraGt_3 (hM : M.mass = 1) (hL : OnePointTopPlaceData p L) (i₀ n : ℕ) :
    Nonempty (MetricSpaceCountablePolynomialDep p L (subalgebraGt p i₀ 0 - subalgebraGt p i₀ n) (measureInProof_15 (subalgebraGt p i₀) n)) := by
  induction n with
  | zero => rw [sub_self]; exact ⟨MetricSpaceCountablePolynomialDep.aevalIff hM hL⟩
  | succ n ih =>
    refine ⟨ih.some.succImpl (i₀ + n) ?_⟩
    change _ + subalgebraGt p i₀ n * _ ≤ _
    linarith [subalgebraGtBound (p := p) i₀ n]
end ArithmeticProofFramework.ResidueGeometry.DiracSFiniteTheory
