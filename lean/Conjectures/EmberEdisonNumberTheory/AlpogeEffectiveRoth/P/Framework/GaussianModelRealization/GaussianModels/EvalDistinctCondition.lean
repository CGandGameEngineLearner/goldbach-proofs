module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.GaussianModels.ComapSubmodule
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.GaussianModels.TagLeSupOfLeLeft
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.GaussianModels.GramRead

@[expose] public section

open Finset (univ mem_univ)
open scoped NNReal ENNReal Kronecker
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.TagReadTheory
open SubmoduleSystem.Sub

variable {r₀ : CardMonoCondition (PartitionPath BinaryIndex) (PartitionPath BinaryIndex)} {I : Finset BinaryIndex} (F : InjectiveIdentityMatrixAgreeTagData r₀ I)
  {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

def PullAddSubmonoidCondition (u : F.C) : Prop := u = F.pc PartitionPath.zero ∨ ∃ x b, TagCondition I x ∧ 0 < valuationBound_22 I x ∧ u = F.injectiveIdentity x b
def AevalIffCondition (τ : F.R) : Prop := τ = F.pr PartitionPath.zero ∨ ∃ x b, TagCondition I x ∧ 0 < valuationBound_22 I x ∧ τ = F.sτ x b

theorem filterLeMul_2 (μ : Type) [Fintype μ] [DecidableEq μ] :
    (F.r.N (subMembership 0 fun _ => F.pr PartitionPath.zero) (subMembership 0 fun _ => F.pc PartitionPath.zero) (1 : Matrix μ μ ℚ) : ℝ) =
      Fintype.card μ := by
  have h := F.extendCondEqExp (ρ := μ) (Empty.elim : Empty → F.C) 0 0 le_rfl fun i => i.elim
  rw [Real.exp_zero, sub_self, zero_mul, zero_add,
    ← F.r.reindexImpl _ _ _ (Equiv.emptySum Empty μ).symm (Equiv.refl μ)] at h
  exact h

theorem extendCondEqExp [DecidableEq μ] {a : ι → F.C} (ha : ∀ i, PullAddSubmonoidCondition F (a i)) (v : Matrix μ ι ℚ) :
    ElimMatrixCondition_3 F.r (F.pc PartitionPath.zero) (F.pr PartitionPath.zero) a v := fun c hc => F.extendCondEqExp a v c hc ha

theorem aevalIff_20 [DecidableEq μ] {b : κ → F.R} (hb : ∀ k, AevalIffCondition F (b k)) (v : Matrix κ μ ℚ) :
    ElimMatrixCondition_2 F.r (F.pc PartitionPath.zero) (F.pr PartitionPath.zero) b v := fun c hc => F.aevalIff_20 b v c hc hb

structure RankMatrixCondition {C R : Type} (r : CardMonoCondition C R) (traceEqZero : F.C → C) (fr : F.R → R) : Prop where
  matrixInProof_95 : r.LocSubmoduleCondition_2
  powIdentity_26 : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag F.R) (a : ι → Tag F.C) (m : Matrix κ ι ℚ),
    r.N (Tag.map fr ∘ b) (Tag.map traceEqZero ∘ a) m = F.r.N b a m
  inrExtendCond_3 : ∀ u, PullAddSubmonoidCondition F u → r.TagMatrixCondition (traceEqZero u) (traceEqZero (F.pc PartitionPath.zero))
  inrExtendCond : ∀ τ, AevalIffCondition F τ → r.TagMatrixCondition_2 (fr τ) (fr (F.pr PartitionPath.zero))

variable {F} {C R : Type} {r : CardMonoCondition C R} {traceEqZero : F.C → C} {fr : F.R → R} {ρ : PreorderSubMonotoneTagData r}

def EvalDistinctCondition (traceEqZero : F.C → C) (fr : F.R → R) {c₀ : C} {t₀ : R} (W : AddMonoidAlgebraCondition ρ c₀ t₀) (U : W.N.Sub Unit) : Prop :=
  U = ⊥ ∨ U = ⊤ ∨ ∃ u τ, PullAddSubmonoidCondition F u ∧ AevalIffCondition F τ ∧ U = evalDistinct W (traceEqZero u) ∧ U = cardEqLinearMap W (fr τ)

theorem unfoldEqInProof_3 (b : ℝ) : gaussianRealReal_2 0 b = 0 ∨ gaussianRealReal_2 0 b = 1 := by
  unfold gaussianRealReal_2
  by_cases hb : b ≤ 0
  · right; simp [hb]
  · left; simp [hb]

namespace RankMatrixCondition
variable (E : RankMatrixCondition F r traceEqZero fr) (W : AddMonoidAlgebraCondition ρ (traceEqZero (F.pc PartitionPath.zero)) (fr (F.pr PartitionPath.zero)))
include E

theorem ackMembershipEqExp (b : Tag F.R) (a : Tag F.C) : r.ackMembership (b.map fr) (a.map traceEqZero) = F.r.ackMembership b a :=
  congrArg NNReal.toReal (E.powIdentity_26 (fun _ : Unit => b) (fun _ : Unit => a) 1)

theorem evalDistinctSubMembership {a : ι → F.C} (ha : ∀ i, PullAddSubmonoidCondition F (a i)) (q : Matrix μ ι ℚ) :
    FiniteMassSubmoduleSystem.rank (M := W.N) (detNeZero_2 q fun i => evalDistinct W (traceEqZero (a i))) = F.r.N (subMembership 0 fun _ => F.pr PartitionPath.zero) (subMembership 0 a) q := by
  rw [TagReadTheory.evalDistinctSubMembership (fun i => E.inrExtendCond_3 _ (ha i)), ← E.powIdentity_26]
  rfl

theorem subMembershipMatrix [DecidableEq μ] {b : κ → F.R} (hb : ∀ k, AevalIffCondition F (b k)) (p : Matrix κ μ ℚ) :
    FiniteMassSubmoduleSystem.rank (M := W.N) (mvPolynomialIffEval p fun k => cardEqLinearMap W (fr (b k))) =
      Fintype.card μ - F.r.N (subMembership 0 b) (subMembership 0 fun _ => F.pc PartitionPath.zero) p := by
  rw [TagReadTheory.subMembershipMatrix (fun k => E.inrExtendCond _ (hb k)), ← filterLeMul_2 F μ, ← E.powIdentity_26, ← E.powIdentity_26]
  rfl

theorem subEqCard : FiniteMassSubmoduleSystem.rank (⊤ : W.N.Sub Unit) = 1 := by
  have h := E.subMembershipMatrix W (μ := Unit) (b := (Empty.elim : Empty → F.R)) (fun k => k.elim) 0
  simpa [topIdentity_7, F.r.zero] using h

theorem arithmeticActionAevalIdentity (h : MatrixMoveTagData r₀) {x : PartitionPath BinaryIndex} (hx : TagCondition I x) :
    EuclideanSpaceInnerCondition r (fun (_ : Bool) y => traceEqZero (F.pc (aevalIffEvalIff x y))) (fun _ y => fr (F.pr (aevalIffEvalIff x y)))
      fun _ _ => PartitionPath.entropyProfilePairing I x x := by
  obtain ⟨q, ξ, r', hf, hG, hN⟩ := h.chain I (fun _ => x) (fun _ => hx.1) hx.valueNonnegMatrix
  refine ⟨q, ξ, r', hf, hG, fun b a m => ?_⟩
  rw [← hN, ← F.agree _ _ _ (fun _ => hx.aevalIffEvalIff _) fun _ => hx.aevalIffEvalIff _, ← E.powIdentity_26]
  rfl

theorem readGt_3 (h : MatrixMoveTagData r₀) {x : PartitionPath BinaryIndex} (hx : TagCondition I x) (b : ℝ) :
    EvalDistinctCondition traceEqZero fr W (W.read Unit (ρ.aevalEqRange ⟨fr (F.pr PartitionPath.zero), 0⟩ (fun y => traceEqZero (F.pc (aevalIffEvalIff x y))) 0 b)) := by
  have h0 : aevalIffEvalIff x 0 = PartitionPath.zero := ite_eq_left le_rfl
  have hF := E.arithmeticActionAevalIdentity h hx
  have hc : ∀ _ : Bool, traceEqZero (F.pc (aevalIffEvalIff x 0)) = traceEqZero (F.pc PartitionPath.zero) := fun _ => by rw [h0]
  have hr : ∀ _ : Bool, fr (F.pr (aevalIffEvalIff x 0)) = fr (F.pr PartitionPath.zero) := fun _ => by rw [h0]
  rcases (Real.sqrt_nonneg (PartitionPath.entropyProfilePairing I x x)).eq_or_lt with hσ | hσ
  · have hb := leSupRightLeRflLe ρ ⟨fr (F.pr PartitionPath.zero), 0⟩ (fun y => traceEqZero (F.pc (aevalIffEvalIff x y))) 0 b
    rw [h0] at hb
    have hl := readEqRel_3 W le_sup_right ((nIdentity _).le.trans hb.1) (hb.2.trans (nIdentity _).ge)
    rw [nIdentity, hF.relEqENNReal_8 hc hr ρ true, ← hσ, Real.exp_zero, one_mul] at hl
    rcases unfoldEqInProof_3 b with e | e <;> rw [e] at hl
    · exact .inl (FiniteMassSubmoduleSystem.aEqB_4 bot_le (by simp [hl, FiniteMassSubmoduleSystem.rank_bot])).symm
    · exact .inr (.inl (FiniteMassSubmoduleSystem.aEqB_4 le_top (by simp [hl, E.subEqCard W])))
  · have hu : PullAddSubmonoidCondition F (F.injectiveIdentity x b) := .inr ⟨x, b, hx, hσ, rfl⟩
    have hτ : AevalIffCondition F (F.sτ x b) := .inr ⟨x, b, hx, hσ, rfl⟩
    have hs := F.source x b hx hσ
    have ht := F.target x b hx hσ
    refine .inr (.inr ⟨_, _, hu, hτ, congrArg _ (Eq.symm ?_), congrArg _ (Eq.symm ?_)⟩)
    · exact hF.supLeBelowEq hc hr ρ E.matrixInProof_95 true (Real.sqrt_pos.1 hσ)
        ⟨E.inrExtendCond_3 _ hu, fun y hy => (E.ackMembershipEqExp ⟨_, 0⟩ ⟨_, 0⟩).trans_le (hs.kill y hy),
          hs.mass.trans_eq (E.ackMembershipEqExp ⟨_, 0⟩ ⟨_, 0⟩).symm⟩ 0
    · exact hF.aboveBelowEq hc hr ρ E.matrixInProof_95 true (Real.sqrt_pos.1 hσ)
        ⟨E.inrExtendCond _ hτ, fun y hy => (E.ackMembershipEqExp ⟨_, 0⟩ ⟨_, 0⟩).trans_le (ht.kill y hy),
          ht.mass.trans_eq (E.ackMembershipEqExp ⟨_, 0⟩ ⟨_, 0⟩).symm⟩ 0
end RankMatrixCondition

variable {W : AddMonoidAlgebraCondition ρ (traceEqZero (F.pc PartitionPath.zero)) (fr (F.pr PartitionPath.zero))}

theorem matrixEqEvalDistinct_3 {U : ι → W.N.Sub Unit} (hU : ∀ i, EvalDistinctCondition traceEqZero fr W (U i)) (q : Matrix μ ι ℚ) :
    ∃ (a : ι → F.C) (q' : Matrix μ ι ℚ), (∀ i, PullAddSubmonoidCondition F (a i)) ∧ detNeZero_2 q U = detNeZero_2 q' fun i => evalDistinct W (traceEqZero (a i)) := by
  have : ∀ i, ∃ (u : F.C) (v : μ → ℚ), PullAddSubmonoidCondition F u ∧ columnImage (fun m => q m i) (U i) = columnImage v (evalDistinct W (traceEqZero u)) := fun i => by
    rcases hU i with h | h | ⟨u, τ, hu, -, h, -⟩
    · refine ⟨_, 0, .inl rfl, ?_⟩
      rw [h]
      exact (SubmoduleSystem.Sub.subEqBot_2 _).trans (le_bot_iff.1 (comapSubmoduleIff_3.2 (le_top.trans (comapSubmoduleEqTop _).ge))).symm
    · exact ⟨_, _, .inl rfl, by rw [h, evalDistinctEqTop]⟩
    · exact ⟨u, _, hu, by rw [h]⟩
  choose a v ha hvImpl using this
  exact ⟨a, fun m i => v i m, ha, Finset.sup_congr rfl fun i _ => hvImpl i⟩

theorem matrixIdentity_365 {K : κ → W.N.Sub Unit} (hK : ∀ k, EvalDistinctCondition traceEqZero fr W (K k)) (p : Matrix κ μ ℚ) :
    ∃ (b : κ → F.R) (p' : Matrix κ μ ℚ), (∀ k, AevalIffCondition F (b k)) ∧ mvPolynomialIffEval p K = mvPolynomialIffEval p' fun k => cardEqLinearMap W (fr (b k)) := by
  have : ∀ k, ∃ (τ : F.R) (v : μ → ℚ), AevalIffCondition F τ ∧
      (K k).comap (fun _ m => p k m) = (cardEqLinearMap W (fr τ)).comap fun _ m => v m := fun k => by
    rcases hK k with h | h | ⟨u, τ, -, hτ, -, h⟩
    · exact ⟨_, _, .inl rfl, by rw [h, botIdentity_18]⟩
    · refine ⟨_, 0, .inl rfl, ?_⟩
      rw [h]
      exact (subEqTop_2 _).trans (comapSubmoduleEqTop _).symm
    · exact ⟨τ, _, hτ, by rw [h]⟩
  choose b v hb hvImpl using this
  exact ⟨b, v, hb, Finset.inf_congr rfl fun k _ => hvImpl k⟩

end ArithmeticProofFramework.FlatRealization.TagReadTheory
