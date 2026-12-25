module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.InlIdentity
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.GenEqUniv

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.DiracSFiniteTheory
open RadialMetricAction BinaryForms SubmoduleSystem FiniteMassSubmoduleSystem
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]

omit [CharP K p] [IsAlgClosed K] in
theorem onePointZMod_33 (a : ZMod p) : onePointEmbedding (K := K) p (a : OnePoint (ZMod p)) = (algebraMap (ZMod p) K a : K) := rfl
omit [CharP K p] [IsAlgClosed K] in
theorem zModEqOnePoint : onePointEmbedding (K := K) p ((0 : ZMod p) : OnePoint (ZMod p)) = (0 : K) := by rw [onePointZMod_33, map_zero]
omit [CharP K p] [IsAlgClosed K] in
theorem evalIdentity_34 : onePointEmbedding (K := K) p ((1 : ZMod p) : OnePoint (ZMod p)) = (1 : K) := by rw [onePointZMod_33, map_one]
omit [CharP K p] [IsAlgClosed K] in
theorem onePointIdentity_4 : onePointEmbedding (K := K) p OnePoint.infty = OnePoint.infty := rfl

open Classical in
abbrev rangeBound (K : Type) [Field K] : Finset (OnePoint K) := {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), .infty}

omit [CharP K p] [IsAlgClosed K] in
theorem rangeBoundIdentity_9 : rangeBound K = (rangeBound (ZMod p)).map (onePointEmbedding p) := by
  classical
  rw [rangeBound, rangeBound, Finset.map_insert, Finset.map_insert, Finset.map_singleton, zModEqOnePoint, evalIdentity_34, onePointIdentity_4]

theorem onePointIdentity (K : Type) [Field K] : (rangeBound K).card = 3 := by
  classical
  exact Finset.card_eq_three.2 ⟨_, _, _, by simp, by simp, by simp, rfl⟩

theorem powGt_12 {L : OnePoint K → OneCoordFiltration M} (hL : OnePointTopPlaceData p L) (i : ℕ) :
    OnePointTopPlaceData p fun s => ((p : ℝ≥0) ^ i)⁻¹ • L s where
  topInProof s s' h := valueEqZero_12 (hL.topInProof s s' h) _
  placeInProof s := by
    have ne : (p : ℝ≥0) ^ i ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
    have h := powIdentity_16 p (fun v => ((p : ℝ≥0) ^ i)⁻¹ • L v) (onePointEmbedding p s) (rangeBound (ZMod p)) i
    simp only [← mul_smul, mul_inv_cancel₀ ne, one_smul, (inftyMapPow p i s).1, ← rangeBoundIdentity_9] at h
    rw [← hL.placeInProof s, h, ← mul_smul, inv_mul_cancel₀ ne, one_smul]

omit [Algebra (ZMod p) K] in
theorem rangeBoundEqTop {Λ : OnePoint K → M.Sub Unit} (h : Λ (0 : K) ⊔ Λ .infty = ⊤) (s : OnePoint K) :
    (frobeniusLimit p (rangeBound K) (fun v => L2Filtration.ofLatticeElement (Λ v)) s).step 1 = ⊤ := by
  classical
  let z : OnePoint K → OneCoordFiltration M := fun v => if v = (1 : K) then 0 else L2Filtration.ofLatticeElement (Λ v)
  have drop : frobeniusLimit p (rangeBound K) z s = z (0 : K) ⊞₂ z .infty := by
    rw [← injInjectiveEq p z s (by simp)]
    exact offRangeConditionEq p z s (by simp [Finset.subset_iff]) (by simp [z])
  refine top_unique (le_trans ?_ (stepBoundInProof_9 p (rangeBound K) z _ s (fun v _ a => ?_) 1))
  · rw [drop, ← h]
    refine sup_le ?_ ?_
    · simpa [z, L2Filtration.stepEqS_2, L2Filtration.stepEqTop] using L2Filtration.stepBoundInProof_3 (z (0 : K)) (z .infty) 1 0
    · simpa [z, L2Filtration.stepEqS_2, L2Filtration.stepEqTop] using L2Filtration.stepBoundInProof_3 (z (0 : K)) (z .infty) 0 1
  · by_cases hvImpl : v = (1 : K)
    · simp only [z, hvImpl, ite_true, L2Filtration.stepEqBot, L2Filtration.stepEqBot_2]
      split_ifs <;> simp
    · simp [z, hvImpl]

variable (hM : M.mass = 1)
include hM

omit [Algebra (ZMod p) K] in
theorem rangeBoundEqNatAbs (s : OnePoint K) :
    frobeniusLimit p (rangeBound K) (fun v => L2Filtration.ofLatticeElement (aevalNeIdeal M v)) s = (L2Filtration.ofLatticeElement (aevalNeIdeal M s)).shift 1 := by
  have sup : aevalNeIdeal M (0 : K) ⊔ aevalNeIdeal M .infty = ⊤ := CompleteRankLattice.aEqTop <| by
    have := rank_sup_add_rank_inf (aevalNeIdeal M (0 : K)) (aevalNeIdeal M .infty)
    rw [botIdentity_20 (by simp), FiniteMassSubmoduleSystem.rank_bot, flatSubEq hM, flatSubEq hM] at this
    change (finsuppEqAdd M).mass ≤ rank _
    rw [oneIdentity_43 hM]
    linarith
  refine (L2Filtration.xEqY_5 (fun a => ?_) ?_).symm
  · rw [L2Filtration.natAbsEqStep, L2Filtration.stepEqBot_2]
    split_ifs with h₁ h₂
    · exact (rangeBoundEqTop p sup s).ge.trans (L2Filtration.anti _ (by linarith))
    · refine (stepBoundInProof_25 p (rangeBound K) (aevalNeIdeal M) (fun _ _ => le_rfl) s).trans (L2Filtration.anti _ ?_)
      rw [onePointIdentity]
      push_cast
      linarith
    · exact bot_le
  · have : ArithmeticProofFramework.totalRank ((finsuppEqAdd M).Sub Unit) = 1 := oneIdentity_43 hM
    simp only [sumIdentity_12, L2Filtration.natAbsEqAdd, L2Filtration.matrixIdentityEq, subCardEq, flatSubEq hM, this, Finset.sum_const, onePointIdentity]
    norm_num

omit hM in
def normLeN (M : FiniteMassSubmoduleSystem.{0} K) (s : OnePoint K) : OneCoordFiltration (finsuppEqAdd M) := mulMemOfReal (aevalNeIdeal M s)

omit [IsAlgClosed K] in
theorem valBotOneIdentity {s s' : OnePoint K} (h : s ≠ s') : L2Filtration.IsOpposite (normLeN M s) (normLeN M s') :=
  valBot (L := OneCoordSub (finsuppEqAdd M)) (oneIdentity_43 hM) (flatSubEq hM s) (flatSubEq hM s') (botIdentity_20 h)

theorem topInjective : OnePointTopPlaceData p (normLeN M) where
  topInProof s s' h := valBotOneIdentity hM ((onePointEmbedding p).injective.ne h)
  placeInProof s := by
    refine (natAbsIdentity_7 p (rangeBound K) (fun v => L2Filtration.ofLatticeElement (aevalNeIdeal M v)) (onePointEmbedding p s) fun _ => -(1 / 2)).trans ?_
    rw [rangeBoundEqNatAbs p hM, L2Filtration.natAbsIdentity, Finset.sum_const, onePointIdentity, normLeN, mulMemOfReal]
    norm_num

omit [IsAlgClosed K] in
theorem indepEqStep : Indep (Set.range ((zMod_33 M).app Unit)) {U | ∃ s a, U = (normLeN M s).step a} := by
  refine indepRange hM ?_
  rintro f _ ⟨s, a, rfl⟩
  rw [normLeN, stepEqBot_8]
  split_ifs
  · exact fun _ _ => trivial
  · exact compLeftInProof f s
  · exact (GeneratedBy.bot (𝒰 := ∅) Unit).intermediateFieldAlgebraicNumbers (by simp)

omit [IsAlgClosed K] in
theorem zMod_98 (s s' : OnePoint K) (x : OneCoordFiltration M) :
    L2Filtration.PairingsCancelOnSteps (normLeN M s) (normLeN M s') (mapFiltration (zMod_33 M) zModApp x) := fun a => by
  have meet : ∀ s, val (L := (finsuppEqAdd M).Sub Unit) ((zMod_33 M).app Unit (x.step a) ⊓ aevalNeIdeal M s) =
      val (L := (finsuppEqAdd M).Sub Unit) ((zMod_33 M).app Unit (x.step a)) / 2 := fun s => by
    have := mulIdentity_194 (indepEqStep hM) ⟨x.step a, rfl⟩ (T := aevalNeIdeal M s) ⟨s, 0, by simp [normLeN, stepEqBot_8]⟩
    rw [subCardEq, subCardEq, this, flatSubEq hM]
    ring
  exact matrixIdentity_286 (meet s) (meet s')
end ArithmeticProofFramework.ResidueGeometry.DiracSFiniteTheory
