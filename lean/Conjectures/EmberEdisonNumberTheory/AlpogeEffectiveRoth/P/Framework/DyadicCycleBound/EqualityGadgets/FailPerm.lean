module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.EqualityGadgets.CondFail

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.FailCompTheory
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {H G Bl matrixInProof_2 L Y P : Type} [Fintype H] [Fintype G] [Fintype Bl] [Fintype matrixInProof_2] [Fintype L] [Fintype Y]
  [Fintype P] {κ : ℕ}

def evalEqZero_2 (fl : G → Equiv.Perm H) (v : H) (p : Bool × G) : H × G := (cond p.1 ((fl p.2)⁻¹ v) v, p.2)

structure MatrixSubmoduleGoodFailData (H G matrixInProof_2 L Y : Type) where
  TotalDegreeValuationSubringCondition_2 : ((dualNumber ⊕ matrixInProof_2) ⊕ H × L → F) → submoduleInProof_3
  artinLSeriesFilter : H → ((dualNumber ⊕ matrixInProof_2) ⊕ L ⊕ (Bool × G) × Y → F) → submoduleInProof_3
  good : ∀ c y, c fail ≠ 1 → TotalDegreeValuationSubringCondition_2 (Sum.elim c y) = 1

variable (T : MatrixSubmoduleGoodFailData H G matrixInProof_2 L Y) (fl : G → Equiv.Perm H)

def MatrixSubmoduleGoodFailData.detEqFromCols (c : dualNumber ⊕ matrixInProof_2 → F) (x : H × L → F) (u : (H × G) × Y → F) : submoduleInProof_3 :=
  T.TotalDegreeValuationSubringCondition_2 (Sum.elim c x) * ∏ v, T.artinLSeriesFilter v (Sum.elim c (Sum.elim (fun l => x (v, l)) fun p => u (evalEqZero_2 fl v p.1, p.2)))
def MatrixSubmoduleGoodFailData.inlGt (κ : ℕ) (s : addMonoidAlgebra) (X : Bl → H × L → F) : submoduleInProof_3 :=
  ∑ c : Bl → dualNumber ⊕ matrixInProof_2 → F, adjoinEqTop (ElimCondCardCondition κ s c) * ∏ b, ∑ u, T.detEqFromCols fl (c b) (X b) u

def MatrixSubmoduleGoodFailData.zMod_3 (c : Bl → dualNumber ⊕ matrixInProof_2 → F) (sl : Fin (2 * κ) → H × L → F) : submoduleInProof_3 :=
  ∑ y : Bl × H × L → F, adjoinEqTop ((∀ q : Bl × H × L, c q.1 fail ≠ 1 → y q = 0) ∧
    ∀ i : Fin (2 * κ), sl i = submoduleGtAct (fun b => c b fail = 1) (fun b p => y (b, p)) i) *
      ∏ b, T.TotalDegreeValuationSubringCondition_2 (Sum.elim (c b) fun p => y (b, p))

lemma MatrixSubmoduleGoodFailData.zMod_171 {c : Bl → dualNumber ⊕ matrixInProof_2 → F} (h : ElimCondCardCondition κ none c) (X : Bl → H × L → F) :
    T.zMod_3 (κ := κ) c (fun i => submoduleGtAct (fun b => c b fail = 1) X i) = ∏ b, T.TotalDegreeValuationSubringCondition_2 (Sum.elim (c b) (X b)) := by
  let := Val.aevalEqZero_2
  let y₀ : Bl × H × L → F := fun q => if c q.1 fail = 1 then X q.1 q.2 else 0
  have key : ∀ y : Bl × H × L → F, ((∀ q : Bl × H × L, c q.1 fail ≠ 1 → y q = 0) ∧ ∀ i : Fin (2 * κ),
      submoduleGtAct (fun b => c b fail = 1) X i = submoduleGtAct (fun b => c b fail = 1) (fun b p => y (b, p)) i) ↔ y = y₀ := by
    refine fun y => ⟨fun ⟨h1, h2⟩ => funext fun q => ?_, ?_⟩
    · by_cases hq : c q.1 fail = 1
      · have hlt : finrankLeMinpoly (fun b => c b fail = 1) q.1 < 2 * κ :=
          (cardLtCardEquivFinLt (S := fun b => c b fail = 1) hq).trans_le (by convert h.failLeMul)
        have := h2 ⟨_, hlt⟩
        rw [difPosDifNegEq (S := fun b => c b fail = 1) hq, difPosDifNegEq (S := fun b => c b fail = 1) hq] at this
        simp only [y₀, hq, ite_true, this]
      · simp only [y₀, hq, ite_false, h1 q hq]
    · rintro rfl
      refine ⟨fun q hq => ite_eq_right hq, fun i => ?_⟩
      unfold submoduleGtAct
      split_ifs with q
      · exact funext fun p => (ite_eq_left q.choose_spec.1).symm
      · rfl
  simp only [MatrixSubmoduleGoodFailData.zMod_3, key, sumIdentity_4]
  refine prod_congr rfl fun b _ => ?_
  by_cases hb : c b fail = 1
  · simp only [y₀, hb, ite_true]
  · rw [T.good _ _ hb, T.good _ _ hb]

abbrev MatrixSubmoduleSrcData (κ : ℕ) (H Bl matrixInProof_2 L P : Type) := Bl × (dualNumber ⊕ matrixInProof_2) ⊕ Fin (2 * κ) × H × L ↪ P

variable (e : MatrixSubmoduleSrcData κ H Bl matrixInProof_2 L P)
def MatrixSubmoduleGoodFailData.pNeNatDegree (Θ : P → F) : submoduleInProof_3 :=
  adjoinEqTop (∀ p, (¬ ∃ a, e a = p) → Θ p = 0) * (adjoinEqTop (ElimCondCardCondition κ none fun b k => Θ (e (.inl (b, k)))) *
    T.zMod_3 (fun b k => Θ (e (.inl (b, k)))) fun i p => Θ (e (.inr (i, p))))
def MatrixSubmoduleGoodFailData.existsIdealMvPolynomial (v : H) (Θ : P → F) (x : Bl → L → F) (w : Bl → (Bool × G) × Y → F) : submoduleInProof_3 :=
  adjoinEqTop (∀ i : Fin (2 * κ), (fun l => Θ (e (.inr (i, v, l)))) = submoduleGtAct (fun b => Θ (e (.inl (b, fail))) = 1) x i) *
    ∏ b, T.artinLSeriesFilter v (Sum.elim (fun k => Θ (e (.inl (b, k)))) (Sum.elim (x b) (w b)))

lemma MatrixSubmoduleGoodFailData.ring (X : Bl → H × L → F) :
    ∑ u : Bl → (H × G) × Y → F, ∑ Θ : P → F, T.pNeNatDegree e Θ *
      ∏ v, T.existsIdealMvPolynomial e v Θ (fun b l => X b (v, l)) (fun b p => u b (evalEqZero_2 fl v p.1, p.2)) = T.inlGt fl κ none X := by
  rw [sum_comm]
  let Φ : (Bl × (dualNumber ⊕ matrixInProof_2) ⊕ Fin (2 * κ) × H × L → F) → submoduleInProof_3 := fun a =>
    adjoinEqTop (∀ i : Fin (2 * κ), (fun p => a (.inr (i, p))) = submoduleGtAct (fun b => a (.inl (b, fail)) = 1) X i) *
      (adjoinEqTop (ElimCondCardCondition κ none fun b k => a (.inl (b, k))) * T.zMod_3 (fun b k => a (.inl (b, k))) (fun i p => a (.inr (i, p))) *
        ∑ u : Bl → (H × G) × Y → F, ∏ b, ∏ v, T.artinLSeriesFilter v (Sum.elim (fun k => a (.inl (b, k)))
          (Sum.elim (fun l => X b (v, l)) fun p => u b (evalEqZero_2 fl v p.1, p.2))))
  have h1 : ∀ Θ : P → F, ∑ u : Bl → (H × G) × Y → F, T.pNeNatDegree e Θ *
      ∏ v, T.existsIdealMvPolynomial e v Θ (fun b l => X b (v, l)) (fun b p => u b (evalEqZero_2 fl v p.1, p.2)) =
      adjoinEqTop (∀ p, (¬ ∃ a, e a = p) → Θ p = 0) * Φ fun a => Θ (e a) := fun Θ => by
    simp only [MatrixSubmoduleGoodFailData.pNeNatDegree, MatrixSubmoduleGoodFailData.existsIdealMvPolynomial, Φ, prod_mul_distrib, prodIdentity, mul_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [prod_comm, propextExactsEq (p := ∀ (v : H) (i : Fin (2 * κ)), _) (q := ∀ i : Fin (2 * κ),
      (fun p => Θ (e (.inr (i, p)))) = submoduleGtAct (fun b => Θ (e (.inl (b, fail))) = 1) X i)]
    · ring
    · have pa : ∀ (S : Bl → Prop) i v l, submoduleGtAct S (fun b l => X b (v, l)) i l = submoduleGtAct S X i (v, l) := fun S i v l => by
        unfold submoduleGtAct; split_ifs <;> rfl
      simp only [funext_iff, Prod.forall, pa]
      exact forall_comm
  simp only [h1]
  rw [rangeIdentity_6 0 e e.injective Φ, inlEqSum, MatrixSubmoduleGoodFailData.inlGt, ← sumIdentity_10]
  refine sum_congr rfl fun c _ => ?_
  simp only [Φ, Sum.elim_inl, Sum.elim_inr]
  rw [sumIdentity_10 fun sl : Fin (2 * κ) → H × L → F => adjoinEqTop (∀ i : Fin (2 * κ), sl i =
    submoduleGtAct (fun b => c (b, fail) = 1) X i) * (adjoinEqTop (ElimCondCardCondition κ none fun b k => c (b, k)) * T.zMod_3 (fun b k => c (b, k)) sl * _)]
  simp only [← funext_iff (g := fun i : Fin (2 * κ) => submoduleGtAct (fun b => c (b, fail) = 1) X i), sumIdentity_4]
  by_cases hc : ElimCondCardCondition κ none fun b k => c (b, k)
  · rw [T.zMod_171 hc, mul_assoc, sumIdentity_8 fun b (u : (H × G) × Y → F) => ∏ v, T.artinLSeriesFilter v
      (Sum.elim (fun k => c (b, k)) (Sum.elim (fun l => X b (v, l)) fun p => u (evalEqZero_2 fl v p.1, p.2))),
      ← prod_mul_distrib]
    simp only [MatrixSubmoduleGoodFailData.detEqFromCols, mul_sum]
  · simp only [valueEqZero_9 hc, zero_mul]

def submonoidMatrix (fl : G → Equiv.Perm H) : Prop := ∀ Q : H → Prop, (∀ v i, Q (fl i v) ↔ Q v) → ∀ v v', Q v → Q v'

lemma prodEqSum_5 {Z : Type} [Fintype Z] [Nonempty H] {fl : G → Equiv.Perm H} (h : submonoidMatrix fl) (i₀ : G) (f : H → Z → submoduleInProof_3) :
    ∑ θ : H × G → Z, ∏ v, (adjoinEqTop (∀ p, θ (evalEqZero_2 fl v p) = θ (evalEqZero_2 fl v (false, i₀))) * f v (θ (evalEqZero_2 fl v (false, i₀)))) =
      ∑ y, ∏ v, f v y := by
  obtain ⟨v₀⟩ := ‹Nonempty H›
  refine (Fintype.sum_of_injective (fun (y : Z) (_ : H × G) => y) (fun a b e => congrFun e (v₀, i₀)) _ _
    (fun θ hθ => ?_) fun y => by simp).symm
  by_contra hNeInProof
  have h1 : ∀ v p, θ (evalEqZero_2 fl v p) = θ (v, i₀) := fun v =>
    prodIdentityIndep (left_ne_zero_of_mul fun h0 => hNeInProof (prod_eq_zero (mem_univ v) h0))
  have h2 : ∀ v, θ (v, i₀) = θ (v₀, i₀) := fun v => by
    refine h (fun v => θ (v, i₀) = θ (v₀, i₀)) (fun v i => ?_) v₀ v rfl
    have := h1 (fl i v) (true, i)
    simp only [evalEqZero_2, cond, Equiv.Perm.coe_inv, Equiv.symm_apply_apply] at this
    rw [← this, ← h1 v (false, i)]; rfl
  exact hθ ⟨θ (v₀, i₀), funext fun q => ((h1 q.1 (false, q.2)).trans (h2 q.1)).symm⟩

end
end ArithmeticProofFramework.DyadicCycleBound.FailCompTheory
