module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.EqualityGadgets.FailPerm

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

variable [Val] {H G Bl matrixInProof_2 L Y P ι : Type} [Fintype H] [Fintype G] [Fintype Bl] [Fintype matrixInProof_2] [Fintype L] [Fintype Y]
  [Fintype P] [Nonempty ι] {κ σ R : ℕ}

structure MatrixPosCardBitsData (H G Bl matrixInProof_2 L Y : Type) [Fintype H] [Fintype G] [Fintype Bl] [Fintype matrixInProof_2] [Fintype L] [Fintype Y]
    (κ σ R : ℕ) : Prop where
  pos : 0 < card Bl
  slots : 2 * κ ≤ card Bl
  log : 2 * card Bl ≤ 2 ^ σ
  bits : card (dualNumber ⊕ matrixInProof_2) + card (H × L) + card L + card ((H × G) × Y) + card H + 1 ≤ R

def mvPolynomialIdentity (m R σ : ℕ) : ℕ := m * (R + σ + 1) * (σ + 1) ^ 2

omit [Val] in
lemma addBound_567 (m R σ : ℕ) : m * R + m * (σ + 1) ≤ mvPolynomialIdentity m R σ := by
  rw [mvPolynomialIdentity, ← mul_add, add_assoc]
  exact Nat.le_mul_of_pos_right _ (by positivity)

variable {T : MatrixSubmoduleGoodFailData H G matrixInProof_2 L Y} (hd : submoduleInProof_14 1 T.TotalDegreeValuationSubringCondition_2) (hvImpl : ∀ v, submoduleInProof_14 1 (T.artinLSeriesFilter v)) (hF : MatrixPosCardBitsData H G Bl matrixInProof_2 L Y κ σ R)
include hF

lemma submoduleGt_112 {c : (ι → F) → Bl → dualNumber ⊕ matrixInProof_2 → F} (hc : ∀ j k, CompCondition (c · j k)) (s : addMonoidAlgebra) :
    submoduleInProof_14 (400 * mvPolynomialIdentity (card Bl) R σ) fun x => adjoinEqTop (ElimCondCardCondition κ s (c x)) := by
  refine submoduleInProof_27 (submoduleGt_43 (w := σ) hc (by have := hF.log; have := hF.pos; omega) s) ?_
  have := addBound_567 (card Bl) R σ
  have := Nat.mul_le_mul_right (σ + 1) (show card Bl + 1 ≤ 2 * card Bl by have := hF.pos; omega)
  nlinarith [Nat.zero_le (card Bl * R)]

lemma submoduleGtOut_2 {K : Type} [Fintype K] (hK : card K ≤ R) {act : (ι → F) → Bl → F} {val : (ι → F) → Bl → K → F}
    {out : (ι → F) → Fin (2 * κ) → K → F} (ha : ∀ j, CompCondition (act · j)) (h1 : ∀ j k, CompCondition (val · j k))
    (h2 : ∀ j k, CompCondition (out · j k)) : submoduleInProof_14 (200000 * mvPolynomialIdentity (card Bl) R σ) fun x =>
      adjoinEqTop (∀ i : Fin (2 * κ), out x i = submoduleGtAct (act x · = 1) (val x) i) := by
  have := hF.slots
  refine submoduleInProof_27 (actOutMatrix_2 ι Bl K σ (2 * κ) act val out (by have := hF.log; omega) ha h1 h2) ?_
  calc _ ≤ 10 ^ 5 * (2 * card Bl) * (R + σ + 1) * (σ + 1) ^ 2 := by gcongr; omega
    _ = _ := by rw [mvPolynomialIdentity]; ring

include hd in
lemma submoduleGtZMod {c : (ι → F) → Bl → dualNumber ⊕ matrixInProof_2 → F} {sl : (ι → F) → Fin (2 * κ) → H × L → F} (hc : ∀ j k, CompCondition (c · j k))
    (hs : ∀ j k, CompCondition (sl · j k)) : submoduleInProof_14 (200003 * mvPolynomialIdentity (card Bl) R σ) fun x => T.zMod_3 (c x) (sl x) := by
  have hb := hF.bits
  have w : ∀ t, CompCondition fun x : ι ⊕ Bl × H × L → F => x (.inr t) := fun t => CompCondition.existsArithmeticAbelianHeights _
  refine submoduleInProof_27 (submoduleCard (B := Bl × H × L) ((submoduleGt_3
    (submoduleGt fun q : Bl × H × L => submoduleGt_2 ((hc q.1 fail).supportEqAlgebraMap Sum.inl) (w q) (w q) fun a b _ => a ≠ 1 → b = 0)
    (submoduleGtOut_2 hF (K := H × L) (by omega) (fun j => (hc j fail).supportEqAlgebraMap Sum.inl) (fun j k => w (j, k))
      fun j k => (hs j k).supportEqAlgebraMap Sum.inl)).mul (submoduleGtProd fun b : Bl => hd.comp
        (g := fun x => Sum.elim (c (fun i => x (.inl i)) b) fun p => x (.inr (b, p))) ?_))) ?_
  · rintro (k | k); exacts [(hc b k).supportEqAlgebraMap Sum.inl, w _]
  · have := addBound_567 (card Bl) R σ
    have := Nat.mul_le_mul_left (card Bl) (show card (H × L) ≤ R by omega)
    have := Nat.mul_le_mul_left (card Bl) (show 1 ≤ R by omega)
    rw [Fintype.card_prod Bl]
    omega

include hd in
lemma submoduleGt_39 (e : MatrixSubmoduleSrcData κ H Bl matrixInProof_2 L P) {Θ : (ι → F) → P → F} (hΘ : ∀ p, CompCondition (Θ · p)) :
    submoduleInProof_14 (card P + 200403 * mvPolynomialIdentity (card Bl) R σ) fun x => T.pNeNatDegree e (Θ x) :=
  submoduleInProof_27 ((submoduleGt fun p : P => submoduleGt_2 (hΘ p) (hΘ p) (hΘ p) fun a _ _ => (¬ ∃ a, e a = p) → a = 0).mul
    ((submoduleGt_112 hF (fun _ _ => hΘ _) none).mul (submoduleGtZMod hd hF (fun _ _ => hΘ _) fun _ _ => hΘ _))) (by omega)

include hvImpl in
lemma submoduleCard_5 (e : MatrixSubmoduleSrcData κ H Bl matrixInProof_2 L P) (v : H) {Θ : (ι → F) → P → F} {x : (ι → F) → Bl → L → F}
    {w : (ι → F) → Bl → (Bool × G) × Y → F} (hΘ : ∀ p, CompCondition (Θ · p)) (hx : ∀ b l, CompCondition (x · b l))
    (hw : ∀ b l, CompCondition (w · b l)) : submoduleInProof_14 (200001 * mvPolynomialIdentity (card Bl) R σ) fun a => T.existsIdealMvPolynomial e v (Θ a) (x a) (w a) := by
  have hb := hF.bits
  refine submoduleInProof_27 ((submoduleGtOut_2 hF (K := L) (by omega) (fun j => hΘ _) hx fun j k => hΘ _).mul
    (submoduleGtProd fun b : Bl => (hvImpl v).comp
      (g := fun a => Sum.elim (fun k => Θ a (e (.inl (b, k)))) (Sum.elim (x a b) (w a b))) ?_)) ?_
  · rintro (k | k | k); exacts [hΘ _, hx _ _, hw _ _]
  · have := addBound_567 (card Bl) R σ
    have := Nat.mul_le_mul_left (card Bl) (show 1 ≤ R by omega)
    omega

omit hF in
include hd hvImpl in
lemma submoduleGtSum_9 (fl : G → Equiv.Perm H) {c : (ι → F) → dualNumber ⊕ matrixInProof_2 → F} {x : (ι → F) → H × L → F} (hc : ∀ k, CompCondition (c · k))
    (hx : ∀ k, CompCondition (x · k)) : submoduleInProof_14 (card ((H × G) × Y) + (1 + card H * 1)) fun a => ∑ u, T.detEqFromCols fl (c a) (x a) u := by
  refine submoduleCard (B := (H × G) × Y) ((hd.comp
    (g := fun a => Sum.elim (c fun i => a (.inl i)) (x fun i => a (.inl i))) ?_).mul (submoduleGtProd fun v : H => (hvImpl v).comp
      (g := fun a => Sum.elim (c fun i => a (.inl i)) (Sum.elim (fun l => x (fun i => a (.inl i)) (v, l))
        fun p => a (.inr (evalEqZero_2 fl v p.1, p.2)))) ?_))
  · rintro (k | k); exacts [(hc k).supportEqAlgebraMap Sum.inl, (hx k).supportEqAlgebraMap Sum.inl]
  · rintro (k | k | k); exacts [(hc k).supportEqAlgebraMap Sum.inl, (hx _).supportEqAlgebraMap Sum.inl, CompCondition.existsArithmeticAbelianHeights _]

include hd hvImpl in
lemma submoduleGtInlGt (fl : G → Equiv.Perm H) (s : addMonoidAlgebra) {X : (ι → F) → Bl → H × L → F} (hX : ∀ b k, CompCondition (X · b k)) :
    submoduleInProof_14 (402 * mvPolynomialIdentity (card Bl) R σ) fun a => T.inlGt fl κ s (X a) := by
  have hb := hF.bits
  have w : ∀ t, CompCondition fun x : ι ⊕ Bl × (dualNumber ⊕ matrixInProof_2) → F => x (.inr t) := fun t => CompCondition.existsArithmeticAbelianHeights _
  refine (submoduleCard (B := Bl × (dualNumber ⊕ matrixInProof_2)) ((submoduleGt_112 hF (fun j k => w (j, k)) s).mul
    (submoduleGtProd fun b : Bl => submoduleGtSum_9 hd hvImpl fl (fun k => w (b, k)) fun k => (hX b k).supportEqAlgebraMap Sum.inl))).mono ?_ fun a => ?_
  · have := addBound_567 (card Bl) R σ
    have := Nat.mul_le_mul_left (card Bl) (show card (dualNumber ⊕ matrixInProof_2) ≤ R by omega)
    have := Nat.mul_le_mul_left (card Bl) (show card ((H × G) × Y) + (1 + card H * 1) ≤ R by omega)
    rw [Fintype.card_prod Bl]
    omega
  · rw [MatrixSubmoduleGoodFailData.inlGt, ← sumIdentity_10]; rfl

end
end ArithmeticProofFramework.DyadicCycleBound.FailCompTheory
