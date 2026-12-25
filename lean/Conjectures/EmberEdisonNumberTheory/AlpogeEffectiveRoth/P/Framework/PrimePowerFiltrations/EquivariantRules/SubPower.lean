module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.MatrixIdentity
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.RelBound
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.FiniteMassSystems.GenClosure

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction FiniteMassSubmoduleSystem SubmoduleSystem SubmoduleSystem.Sub
variable {R : Type} [CommRing R] {M : FiniteMassSubmoduleSystem.{0} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem subEqCard_2 (X : M.Sub Unit) : rank (M := M) (X.pow ι) = Fintype.card ι * rank X := by
  rw [rank, ← subEqBot_8 (ι := ι), M.relEqCard, ENNReal.toReal_mul, ENNReal.toReal_natCast, rank]

theorem comapSubmoduleInfLeInfLeft (X : M.Sub Unit) (t : Matrix κ ι R) (A : M.Sub ι) :
    rank (M := M) (A ⊓ X.pow ι) ≤ rank (M := M) (A ⊓ comap t ⊥ ⊓ X.pow ι) + rank (M := M) (A.map t ⊓ X.pow κ) := by
  have h : rank (M := M) ((A ⊓ X.pow ι).map t) ≤ rank (M := M) (A.map t ⊓ X.pow κ) :=
    powLePowLeftSuccLeSuccLe ((leInfInfLeLeftLe t _ _).trans (inf_le_inf_left _ (arithmeticActionSumMemLe t X)))
  rw [rank_eq_rank_map_add_rank_inf_ker t, inf_right_comm]
  linarith

theorem comapSubmoduleEqSub_2 (t : Matrix κ ι R) (B : M.Sub κ) :
    rank (M := M) (⊤ : M.Sub ι) + rank (M := M) (B ⊓ map t ⊤) = rank (M := M) (B.comap t) + rank (M := M) (map t ⊤) := by
  rw [rank_eq_rank_map_add_rank_inf_ker t (B.comap t), rank_eq_rank_map_add_rank_inf_ker t ⊤, comapSubmoduleEqSub, ← comapSubmoduleIdentity_3, inf_bot_eq, top_inf_eq, inf_comm B]
  ring

theorem comapSubmoduleLeInf (X : M.Sub Unit) (t : Matrix κ ι R) (B : M.Sub κ) :
    rank (M := M) (⊤ ⊓ X.pow ι) + rank (M := M) (B ⊓ map t ⊤ ⊓ X.pow κ) ≤
      rank (M := M) (B.comap t ⊓ X.pow ι) + rank (M := M) (map t ⊤ ⊓ X.pow κ) := by
  have le : (X.pow ι).map t ≤ map t ⊤ ⊓ X.pow κ := le_inf (monoIdentity t le_top) (arithmeticActionSumMemLe t X)
  have h₁ := RealValuedLattice.subLeAdd (L := M.Sub κ) B le
  have h₂ := rank_eq_rank_map_add_rank_inf_ker (M := M) t (X.pow ι)
  have h₃ := rank_eq_rank_map_add_rank_inf_ker (M := M) t (X.pow ι ⊓ B.comap t)
  rw [comapSubmoduleIdentity_2, inf_assoc, ← comapSubmoduleIdentity_3, inf_bot_eq, inf_comm _ B] at h₃
  simp only [subCardEq] at h₁
  rw [top_inf_eq, inf_assoc, inf_comm (B.comap t)]
  linarith

def stepSub_3 (x : M.F) (S : M.Sub ι) (a : ℝ) : ℝ :=
  rank (M := M) (S ⊓ (x.step a).pow ι) - if a ≤ 0 then rank S else 0
def stepSub (x : M.F) (S : M.Sub ι) : ℝ := ∫ a, stepSub_3 x S a

theorem matrixIdentity_250 (x : M.F) (S : M.Sub Unit) : stepSub x S = conePairing (L2Filtration.ofLatticeElement S) x := by
  simp only [stepSub, stepSub_3, nIdentity, L2Filtration.stepIdentity_3, subCardEq]

theorem stepSubEqZero [IsEmpty ι] (x : M.F) (S : M.Sub ι) : stepSub_3 x S = 0 := by
  funext a
  simp [stepSub_3, sIdentity_2 S ⊥, FiniteMassSubmoduleSystem.rank_bot]

section Power
variable (M ι) [Nonempty ι]
theorem cardNeZero_9 : (Fintype.card ι : ℝ≥0)⁻¹ ≠ 0 := by simp
abbrev TendstoDistinctSubCarrier : Type := (M.tendstoDistinct _ (cardNeZero_9 ι)).Sub ι
variable {M ι}
def subCard_2 (S : M.Sub ι) : TendstoDistinctSubCarrier M ι := S
theorem subCardEqCard (S : M.Sub ι) : val (subCard_2 S) = rank S / Fintype.card ι := by
  change ((((Fintype.card ι : ℝ≥0)⁻¹ : ℝ≥0) : ENNReal) * M.rel S ⊥).toReal = _
  rw [ENNReal.toReal_mul, rank, div_eq_inv_mul]
  simp
variable (ι)
def subInProof_147 : M.Sub Unit →o TendstoDistinctSubCarrier M ι := ⟨fun U => U.pow ι, fun _ _ h => spanBound_2 h⟩
theorem cardMulDivCancelLeftEq (U : M.Sub Unit) : val (subInProof_147 ι U) = val U := by
  have : (Fintype.card ι : ℝ) ≠ 0 := by simp
  rw [subCardEq U, ← mul_div_cancel_left₀ (rank U) this, ← subEqCard_2, ← subCardEqCard]
  rfl
theorem subEqTop_18 : subInProof_147 ι (⊤ : M.Sub Unit) = ⊤ := subEqTop_3
def subInProof_49 (x : M.F) : L2Filtration (TendstoDistinctSubCarrier M ι) := L2Filtration.mapRankPreserving (subInProof_147 ι) (cardMulDivCancelLeftEq ι) (subEqTop_18 ι) x
theorem distIdentity_133 (x y : M.F) : dist (subInProof_49 ι x) (subInProof_49 ι y) = dist x y :=
  L2Filtration.distIdentity_30 _ _ _ (fun U V => subSubmoduleEq U V) x y
theorem matrixIdentityMatrixEq_5 (x : M.F) : radius (subInProof_49 ι x) = radius x := (L2Filtration.matrixIdentity_18 _ _ _ x x).2
theorem lawCardIdentityEq (x y : M.F) : subInProof_49 ι (x ⊞₂ y) = subInProof_49 ι x ⊞₂ subInProof_49 ι y :=
  L2Filtration.distIdentityEq _ _ _ x y (by
    rw [conePairing, conePairing, ← matrixIdentityMatrixEq_5 ι x, ← matrixIdentityMatrixEq_5 ι y, ← distIdentity_133 ι x y]; rfl)
variable {ι}
theorem stepSubEqCard (x : M.F) (S : M.Sub ι) (a : ℝ) : stepSub_3 x S a = Fintype.card ι *
    (val (subCard_2 S ⊓ (subInProof_49 ι x).step a) - if a ≤ 0 then val (subCard_2 S) else 0) := by
  have : (Fintype.card ι : ℝ) ≠ 0 := by simp
  have e : val (subCard_2 S ⊓ (subInProof_49 ι x).step a) = rank (M := M) (S ⊓ (x.step a).pow ι) / Fintype.card ι :=
    subCardEqCard (M := M) (S ⊓ (x.step a).pow ι)
  rw [e, subCardEqCard, stepSub_3, mul_sub, mul_ite, mul_div_cancel₀ _ this, mul_div_cancel₀ _ this, mul_zero]
theorem cardIdentity_72 (x : M.F) (S : M.Sub ι) : stepSub x S = Fintype.card ι * conePairing (L2Filtration.ofLatticeElement (subCard_2 S)) (subInProof_49 ι x) := by
  simp only [stepSub, stepSubEqCard, integral_const_mul, L2Filtration.stepIdentity_3]
end Power

theorem integrableStepSub (x : M.F) (S : M.Sub ι) : Integrable (stepSub_3 x S) := by
  cases isEmpty_or_nonempty ι
  · rw [stepSubEqZero]; exact integrable_zero _ _ _
  · exact funext (stepSubEqCard x S) ▸ (L2Filtration.integrableGtStep _ _).const_mul _

theorem addBound_190 (x y : M.F) (S : M.Sub ι) : stepSub x S + stepSub y S ≤ stepSub (x ⊞₂ y) S := by
  cases isEmpty_or_nonempty ι
  · simp [stepSub, stepSubEqZero]
  · rw [cardIdentity_72, cardIdentity_72, cardIdentity_72, lawCardIdentityEq, ← mul_add]
    exact mul_le_mul_of_nonneg_left (matrixBound _ _ _) (Nat.cast_nonneg _)

theorem mulNonneg (S : M.Sub ι) : ∃ C, 0 ≤ C ∧ ∀ x : M.F, stepSub x S ≤ C * radius x := by
  cases isEmpty_or_nonempty ι
  · exact ⟨0, le_rfl, fun x => by simp [stepSub, stepSubEqZero]⟩
  · refine ⟨Fintype.card ι * radius (L2Filtration.ofLatticeElement (subCard_2 S)), mul_nonneg (Nat.cast_nonneg _) (valueNonneg _),
      fun x => ?_⟩
    rw [cardIdentity_72, mul_assoc, ← matrixIdentityMatrixEq_5 ι x]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (matrixLeMul _ _)) (Nat.cast_nonneg _)

theorem natAbsIdentity_19 (U : M.Sub Unit) (c : ℝ) (S : M.Sub ι) :
    stepSub ((L2Filtration.ofLatticeElement U).shift c) S = rank (M := M) (S ⊓ U.pow ι) + c * rank S := by
  cases isEmpty_or_nonempty ι
  · simp [stepSub, stepSubEqZero, sIdentity_2 S ⊥, FiniteMassSubmoduleSystem.rank_bot]
  · have : (Fintype.card ι : ℝ) ≠ 0 := by simp
    have e : subInProof_49 ι ((L2Filtration.ofLatticeElement U).shift c) = (L2Filtration.ofLatticeElement (subInProof_147 ι U)).shift c := by
      rw [← L2Filtration.stepIdentityApplyIteEq _ (cardMulDivCancelLeftEq ι)  (subEqTop_18 ι)]; rfl
    have e' : val (subCard_2 S ⊓ subInProof_147 ι U) = rank (M := M) (S ⊓ U.pow ι) / Fintype.card ι :=
      subCardEqCard (M := M) (S ⊓ U.pow ι)
    rw [cardIdentity_72, e, L2Filtration.matrixIdentity_26, L2Filtration.matrixIdentity_29, L2Filtration.matrixIdentityEq, e', subCardEqCard]
    field_simp

theorem subEqCard_5 (x : M.F) : stepSub x (⊤ : M.Sub ι) = Fintype.card ι * x.firstMoment := by
  have e : ∀ a, stepSub_3 x (⊤ : M.Sub ι) a = Fintype.card ι * stepSub_3 x (⊤ : M.Sub Unit) a := fun a => by
    simp only [stepSub_3, top_inf_eq, subEqCard_2, rank_top_eq_card_mul_mass, Fintype.card_unit]
    split_ifs <;> ring
  rw [stepSub, funext e, integral_const_mul, ← stepSub, matrixIdentity_250, L2Filtration.topEqConst, L2Filtration.matrixEqMul, one_mul]

theorem subEqZero_17 (x : M.F) : stepSub x (⊥ : M.Sub ι) = 0 := by simp [stepSub, stepSub_3, FiniteMassSubmoduleSystem.rank_bot]

theorem integralAdd {ι₁ ι₂ ι₃ ι₄ : Type} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] [Fintype ι₄] {x : M.F}
    {A : M.Sub ι₁} {B : M.Sub ι₂} {C : M.Sub ι₃} {D : M.Sub ι₄}
    (h : ∀ X : M.Sub Unit, rank (M := M) (A ⊓ X.pow _) + rank (M := M) (B ⊓ X.pow _) ≤
      rank (M := M) (C ⊓ X.pow _) + rank (M := M) (D ⊓ X.pow _)) (e : rank A + rank B = rank C + rank D) :
    stepSub x A + stepSub x B ≤ stepSub x C + stepSub x D := by
  rw [stepSub, stepSub, stepSub, stepSub, ← integral_add (integrableStepSub _ _) (integrableStepSub _ _),
    ← integral_add (integrableStepSub _ _) (integrableStepSub _ _)]
  refine integral_mono ((integrableStepSub _ _).add (integrableStepSub _ _))
    ((integrableStepSub _ _).add (integrableStepSub _ _)) fun a => ?_
  have := h (x.step a)
  simp only [stepSub_3]
  split_ifs <;> linarith

theorem addBound_281 (x : M.F) (A B : M.Sub ι) : stepSub x A + stepSub x B ≤ stepSub x (A ⊔ B) + stepSub x (A ⊓ B) :=
  integralAdd (fun X => by
    simpa only [inf_comm (X.pow ι), subCardEq] using RealValuedLattice.addBound_41 (L := M.Sub ι) (X.pow ι) A B)
    (rank_sup_add_rank_inf A B).symm

theorem comapSubmoduleBound_8 (x : M.F) (t : Matrix κ ι R) (A : M.Sub ι) :
    stepSub x A ≤ stepSub x (A ⊓ comap t ⊥ : M.Sub ι) + stepSub x (A.map t : M.Sub κ) := by
  have := integralAdd (x := x) (A := A) (B := (⊥ : M.Sub ι)) (C := A ⊓ comap t ⊥) (D := A.map t)
    (fun X => by simpa [FiniteMassSubmoduleSystem.rank_bot] using comapSubmoduleInfLeInfLeft X t A) (by rw [FiniteMassSubmoduleSystem.rank_bot, rank_eq_rank_map_add_rank_inf_ker t A]; ring)
  rwa [subEqZero_17, add_zero] at this

theorem subLeComapSubmodule (x : M.F) (t : Matrix κ ι R) (B : M.Sub κ) : stepSub x (⊤ : M.Sub ι) + stepSub x (B ⊓ map t ⊤ : M.Sub κ) ≤
    stepSub x (B.comap t : M.Sub ι) + stepSub x (map t ⊤ : M.Sub κ) :=
  integralAdd (fun X => comapSubmoduleLeInf X t B) (comapSubmoduleEqSub_2 t B)

theorem valueEqZero_301 {𝒰 : Set (M.Sub Unit)} {x : M.F} (hm : x.firstMoment = 0)
    (le : ∀ (ι : Type) [Fintype ι] (S : M.Sub ι), GeneratedBy 𝒰 ι S → stepSub x S ≤ 0) (gen : ∀ U ∈ 𝒰, stepSub x U = 0)
    {S : M.Sub ι} (hS : GeneratedBy 𝒰 ι S) : stepSub x S = 0 := by
  have top : ∀ (ι : Type) [Fintype ι], stepSub x (⊤ : M.Sub ι) = 0 := fun ι _ => by rw [subEqCard_5, hm, mul_zero]
  have weierstrassPIdentity : ∀ (ι : Type) [Fintype ι] (A B : M.Sub ι), GeneratedBy 𝒰 ι A → GeneratedBy 𝒰 ι B → stepSub x A = 0 → stepSub x B = 0 →
      stepSub x (A ⊔ B) = 0 ∧ stepSub x (A ⊓ B) = 0 := fun ι _ A B a b ha hb => by
    have h₁ := addBound_281 x A B
    have h₂ := le _ _ (a.sup b)
    have h₃ := le _ _ (a.inf b)
    constructor <;> linarith
  have evalDistinct : ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : M.Sub ι), GeneratedBy 𝒰 ι A → stepSub x A = 0 →
      stepSub x (A.map t : M.Sub κ) = 0 := fun ι κ _ _ t A a ha => by
    have h₁ := comapSubmoduleBound_8 x t A
    have h₂ := le _ _ (a.inf ((GeneratedBy.bot κ).comap t))
    have h₃ := le _ _ (a.map t)
    linarith
  induction hS with
  | gen h => exact gen _ h
  | bot => exact subEqZero_17 x
  | inf a b ha hb => exact (weierstrassPIdentity _ _ _ a b ha hb).2
  | sup a b ha hb => exact (weierstrassPIdentity _ _ _ a b ha hb).1
  | map t a ha => exact evalDistinct _ _ t _ a ha
  | @comap ι κ _ _ t B b hb =>
    have h₀ := evalDistinct _ _ t ⊤ (.top ι) (top ι)
    have h₁ := subLeComapSubmodule x t B
    have h₂ := (weierstrassPIdentity _ _ _ b ((GeneratedBy.top ι).map t) hb h₀).2
    have h₃ := le _ _ (b.comap t)
    have h₄ := top ι
    linarith

theorem matrixEqZero_56 {𝒰 : Set (M.Sub Unit)} {x : M.F} (hm : x.firstMoment = 0)
    (h : ∀ S, GeneratedBy 𝒰 Unit S → stepSub x S = 0) {y : M.F} (hy : ∀ a, y.step a ∈ M.genClosure 𝒰 Unit) : conePairing x y = 0 := by
  have step : ∀ a, conePairing (L2Filtration.ofLatticeElement (y.step a)) x = 0 := fun a => by
    refine abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_)
    have hn : 0 < radius x + 1 := by linarith [valueNonneg x]
    obtain ⟨S, hS, isOpenMemTarget⟩ := hy a ((ε / (radius x + 1)) ^ 2) (by positivity)
    have h₁ := matrixLeDist_2 x (L2Filtration.ofLatticeElement (y.step a)) (L2Filtration.ofLatticeElement S)
    rw [matrixIdentity x (L2Filtration.ofLatticeElement S), ← matrixIdentity_250, h S hS, sub_zero, matrixIdentity] at h₁
    rw [← L2Filtration.distIdentity_19] at isOpenMemTarget
    have h₂ := (lt_div_iff₀ hn).1 (lt_of_pow_lt_pow_left₀ 2 (by positivity) isOpenMemTarget)
    nlinarith [dist_nonneg (x := L2Filtration.ofLatticeElement (y.step a)) (y := L2Filtration.ofLatticeElement S)]
  simp [matrixIdentity x, L2Filtration.integrableEqStep y, step, hm]

end ArithmeticProofFramework.ResidueGeometry
