module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.ParameterChoices.ValFrameCondition2
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.ParameterChoices.CardSubmodule

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LtMulDivSuccLogMonoRightTheory

def bkImpl (K E Y : ℕ) : AddBoxData := ⟨E, K * Y, K * Y, 0, Y⟩

section boxFrame_2
variable (p q : AddBoxData)
@[simp] lemma addIdentity_91 : (p + q).epImpl = p.epImpl + q.epImpl := rfl
@[simp] lemma addIdentity_92 : (p + q).cm = p.cm + q.cm := rfl
@[simp] lemma addIdentity_95 : (p + q).s = p.s + q.s := rfl
@[simp] lemma addIdentity_114 : (p + q).α = p.α + q.α := rfl
@[simp] lemma addIdentity_103 : (p + q).S = p.S + q.S := rfl
end boxFrame_2

lemma frameFlat {frameInProof : Frame} {i₀ i₁ i e h : ℕ} (H : frameInProof.Flat i₀ i₁ h) (a : i₀ ≤ i) (b : i + e ≤ i₁) :
    frameInProof.Flat i (i + e) h := H.intermediateFieldGt a ((Nat.le_add_right i e).trans b) b

lemma powLePowLeftSuccLeSuccLe {a b : ℕ} (h : a ≤ b) : logLeNatAbs a ≤ logLeNatAbs b :=
  Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.log_mono_right h)) 3

lemma oneBound_45 (a : ℕ) : 1 ≤ logLeNatAbs a := Nat.one_le_pow _ _ (Nat.succ_pos _)

variable [V : Val] {frameInProof : Frame} {T h i W W' N N' τ τ' v v' b b' k : ℕ} {p q : AddBoxData}

lemma HFCondition.mono (H : HFCondition frameInProof T h i p W N τ v) (e : p.Le q) (hF : frameInProof.Flat i (i + q.epImpl) h) (h1 : W' ≤ W) (h2 : N' ≤ N)
    (h3 : τ' ≤ τ) (h4 : v' ≤ v) : HFCondition frameInProof T h i q W' N' τ' v' := fun Q J submoduleSubmonoidEnd Kv _ _ _ _ a b c d =>
  (H Q J submoduleSubmonoidEnd Kv (a.trans h1) (b.trans h2) (c.trans h3) (d.trans h4)).mono e hF

lemma CardBoxCondition.mono (H : CardBoxCondition frameInProof T h i p W N b) (e : p.Le q) (hF : frameInProof.Flat i (i + q.epImpl) h) (h1 : W' ≤ W) (h2 : N' ≤ N)
    (h3 : b' ≤ b) : CardBoxCondition frameInProof T h i q W' N' b' := fun Q J submoduleSubmonoidEnd Kv _ _ _ _ a b c =>
  (H Q J submoduleSubmonoidEnd Kv (a.trans h1) (b.trans h2) (c.trans h3)).mono e hF

lemma CardBoxCondition.subInProof_9 (hN : N ≤ 2 ^ k) : CardBoxCondition frameInProof T h i ⟨0, 0, W * (1000 * N * (b + 1) * (k + 1) ^ 2), 0, 0⟩ W N b := by
  intro Q J submoduleSubmonoidEnd Kv _ _ _ _ hQ hJImpl hb
  have hp : SubmoduleValCondition (W * (1000 * N * (b + 1) * (k + 1) ^ 2)) fun x : Q × J × (submoduleSubmonoidEnd ⊕ Kv) → F =>
      ∏ q, DeductionImpl fun p => x (q, p) := by
    let := Val.aevalEqZero_2
    refine submoduleInProof_27 (submoduleGtProd fun q => submoduleGt_5 (submoduleCard_8 (hJImpl.trans hN)) fun p => (q, p)) ?_
    gcongr
  exact Box.subringLinearMap (@StarCastGtCondition.detLog Val.aevalEqZero_2 _ _ _ _ _ hp) fun x => SignTypeExactsCondition.inlMemInr fun g => SignTypeExactsCondition.inlMemInr fun q => SignTypeExactsCondition.adjoinEqTop _

lemma CardBoxCondition.isPullbackSpec (H : CardBoxCondition frameInProof T h i p W N b) (hN : N ≤ 2 ^ k) (hb : τ + v + 2 * k + 3 ≤ b) :
    HFCondition frameInProof T h i (p + ⟨0, W * N * b, W * N * b + W * N * b, 0, 0⟩) W N τ v := by
  intro Q J submoduleSubmonoidEnd Kv _ _ _ _ hQ hJImpl ht hvImpl
  refine Box.use ((cardSubmodule_5 T k Q J submoduleSubmonoidEnd Kv (hJImpl.trans hN)).mono ?_ le_rfl ?_) (H _ _ _ _ hQ hJImpl ?_)
  · gcongr; omega
  · gcongr; omega
  · simp; omega

lemma frameInProof_60 {G β L B n d τ₁ τ₂ s a : ℕ} (EvalEvalCondition : 0 < G) (hValuePos_27 : 0 < β) (constantZeroImpl : 0 < B) (hN : N ≤ G * B * β)
    (hvImpl : b' + 1 ≤ L * d) (hb : L * d + b' + 1 ≤ b) (hn : B + L * 2 ^ d ≤ n) (h1 : n * β ≤ 2 ^ τ₁)
    (h2 : G * n ≤ 2 ^ τ₂) (hs : 10 ^ 8 * (L + 1) * W * (G * n * β) * (b + τ₁ + τ₂) ≤ s)
    (ha : 10 * L * W * (G * n * β) * (b + τ₁ + τ₂) ≤ a)
    (H : HFCondition frameInProof T h i p (W * (L * G)) (2 * (n * β)) τ₁ b)
    (H' : HFCondition frameInProof T h (i + p.epImpl) q (W * L) (2 * (G * n)) τ₂ (β * b)) (hF : frameInProof.Flat i (i + (p.epImpl + q.epImpl)) h) :
    CardBoxCondition frameInProof T h i (p + q + ⟨0, a, s + a, 0, 0⟩) W N b' := by
  intro Q J submoduleSubmonoidEnd Kv _ _ _ _ hQ hJImpl ht
  have R := cardSubmodule_6 (T := T) (b := b) Q J submoduleSubmonoidEnd Kv EvalEvalCondition hValuePos_27 constantZeroImpl (hJImpl.trans hN) (le_trans (by omega) hvImpl)
    (le_trans (by omega) hb) hn h1 h2
  refine Box.use (R.mono (le_trans (by gcongr) hs) le_rfl (le_trans (by gcongr) ha)) (Box.both (H _ _ _ _ ?_ ?_ ?_ ?_)
    (H' _ _ _ _ ?_ ?_ ?_ ?_) (fun x => SignTypeExactsCondition.inlMemInr fun g => SignTypeExactsCondition.inlMemInr fun q => SignTypeExactsCondition.adjoinEqTop _)
    (fun x => SignTypeExactsCondition.inlMemInr fun g => SignTypeExactsCondition.inlMemInr fun q => SignTypeExactsCondition.adjoinEqTop _) hF)
  all_goals simp only [Fintype.card_prod, Fintype.card_fin, le_refl]
  all_goals gcongr

end LtMulDivSuccLogMonoRightTheory
end
end ArithmeticProofFramework.DyadicCycleBound
