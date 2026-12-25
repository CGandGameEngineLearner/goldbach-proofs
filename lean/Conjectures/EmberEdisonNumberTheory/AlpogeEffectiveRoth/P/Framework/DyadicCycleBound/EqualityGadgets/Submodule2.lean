module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.EqualityGadgets.MvPolynomialIdentity
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.EqualityGadgets.OrderReductionHypotheses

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

variable {H G Bl matrixInProof_2 N : Type} [Fintype H] [Fintype G] [Fintype Bl] [Fintype matrixInProof_2] [Fintype N] {κ σ R l β ld r : ℕ}
  (T : MatrixSubmoduleGoodFailData H G matrixInProof_2 ((Bool × Fin β) × N) (Fin ld × N)) (fl : G → Equiv.Perm H) (ε : Bl × N ≃ zMod l) (v₀ : H) (i₀ : G)
  (e : MatrixSubmoduleSrcData κ H Bl matrixInProof_2 ((Bool × Fin β) × N) (zMod l)) (e' : H × Bool × Fin β ≃ Fin r)

def expIntegral (x : H → Bool × Fin β → submoduleInProof_6 l) (b : Bl) (p : H × (Bool × Fin β) × N) : F := x p.1 p.2.1 (ε (b, p.2.2))

def rowCond (v : H) (a : Bool × Fin β ⊕ (Bool × G) × Fin (ld + 1) → submoduleInProof_6 l) : submoduleInProof_3 :=
  adjoinEqTop (∀ p, a (.inr (p, 0)) = a (.inr ((false, i₀), 0))) *
    ((if v = v₀ then T.pNeNatDegree e (a (.inr ((false, i₀), 0))) else 1) * T.existsIdealMvPolynomial e v (a (.inr ((false, i₀), 0)))
      (fun b p => a (.inl p.1) (ε (b, p.2))) fun b p => a (.inr (p.1, p.2.1.succ)) (ε (b, p.2.2)))

def inlInProof_11 (κ : ℕ) (s : addMonoidAlgebra) (v : H) (a : Bool × Fin β ⊕ (Bool × G) × Fin r → submoduleInProof_6 l) : submoduleInProof_3 :=
  adjoinEqTop (∀ p, (fun t => a (.inr (p, t))) = fun t => a (.inr ((false, i₀), t))) *
    (adjoinEqTop (∀ t, a (.inr ((false, i₀), e' (v, t))) = a (.inl t)) *
      if v = v₀ then T.inlGt fl κ s (expIntegral ε fun u t => a (.inr ((false, i₀), e' (u, t)))) else 1)

def submoduleInProof_506 : ((Bl → (H × G) × Fin ld × N → F) × (H × G → submoduleInProof_6 l)) ≃ (H × G → Fin (ld + 1) → submoduleInProof_6 l) where
  toFun u q := Fin.cons (u.2 q) fun t p => u.1 (ε.symm p).1 (q, t, (ε.symm p).2)
  invFun θ := (fun b p => θ p.1 p.2.1.succ (ε (b, p.2.2)), fun q => θ q 0)
  left_inv u := by simp
  right_inv θ := by
    funext q t
    induction t using Fin.cases <;> simp

variable {fl} in
lemma submoduleEqInlGt_2 (h : submonoidMatrix fl) (x : H → Bool × Fin β → submoduleInProof_6 l) :
    ∑ θ : H × G → Fin (ld + 1) → submoduleInProof_6 l, ∏ v, rowCond T ε v₀ i₀ e v (Sum.elim (x v) fun q => θ (evalEqZero_2 fl v q.1) q.2) =
      T.inlGt fl κ none (expIntegral ε x) := by
  have : Nonempty H := ⟨v₀⟩
  rw [← (submoduleInProof_506 ε).sum_comp, Fintype.sum_prod_type, ← T.ring fl e]
  refine sum_congr rfl fun u _ => ?_
  simp only [rowCond, submoduleInProof_506, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, Fin.cons_zero, Fin.cons_succ,
    Equiv.symm_apply_apply]
  rw [prodEqSum_5 h i₀ fun v Θ => (if v = v₀ then T.pNeNatDegree e Θ else 1) * T.existsIdealMvPolynomial e v Θ
    (fun b p => x v p.1 (ε (b, p.2))) fun b p => u b (evalEqZero_2 fl v p.1, p.2)]
  refine sum_congr rfl fun Θ _ => ?_
  rw [prod_mul_distrib, prod_ite_eq', ite_eq_left (mem_univ _)]
  rfl

variable {fl} in
lemma submoduleEqInlGt_3 (h : submonoidMatrix fl) (s : addMonoidAlgebra) (x : H → Bool × Fin β → submoduleInProof_6 l) :
    ∑ θ : H × G → Fin r → submoduleInProof_6 l, ∏ v, inlInProof_11 T fl ε v₀ i₀ e' κ s v (Sum.elim (x v) fun q => θ (evalEqZero_2 fl v q.1) q.2) =
      T.inlGt fl κ s (expIntegral ε x) := by
  have : Nonempty H := ⟨v₀⟩
  simp only [inlInProof_11, Sum.elim_inl, Sum.elim_inr]
  rw [prodEqSum_5 h i₀ fun v (Θ : Fin r → submoduleInProof_6 l) => adjoinEqTop (∀ t, Θ (e' (v, t)) = x v t) *
    if v = v₀ then T.inlGt fl κ s (expIntegral ε fun u t => Θ (e' (u, t))) else 1]
  have key : ∀ Θ : Fin r → submoduleInProof_6 l, (∀ v t, Θ (e' (v, t)) = x v t) ↔ Θ = fun k => x (e'.symm k).1 (e'.symm k).2 :=
    fun Θ => ⟨fun H => funext fun k => by rw [← H]; simp, fun H v t => by simp [H]⟩
  simp only [prod_mul_distrib, prodIdentity, prod_ite_eq', mem_univ, ite_true, key, sumIdentity_4, Equiv.symm_apply_apply]

variable [Val] {T} (hd : submoduleInProof_14 1 T.TotalDegreeValuationSubringCondition_2) (hvImpl : ∀ v, submoduleInProof_14 1 (T.artinLSeriesFilter v))
  (hF : MatrixPosCardBitsData H G Bl matrixInProof_2 ((Bool × Fin β) × N) (Fin ld × N) κ σ R)

lemma submoduleGt_91 {ι : Type} {s : ℕ} {Φ : (ι → F) → submoduleInProof_3} (h : submoduleInProof_14 s Φ) (p : Prop) [Decidable p] :
    submoduleInProof_14 s fun x => if p then Φ x else 1 := by
  by_cases hp : p <;> simp only [hp, ite_true, ite_false]
  exacts [h, oneGt]

include hd hvImpl hF
lemma cardRowCond (v : H) :
    submoduleBinaryPolynomial ((2 * card G + 1) * 2 ^ l + 400404 * mvPolynomialIdentity (card Bl) R σ) (rowCond T ε v₀ i₀ e v) := by
  have : Nonempty ((Bool × Fin β ⊕ (Bool × G) × Fin (ld + 1)) × zMod l) := ⟨(.inr ((false, i₀), 0), 0)⟩
  refine submoduleInProof_27 ((submoduleGt fun p : Bool × G => submoduleGt_8 (K := zMod l) (fun _ => CompCondition.existsArithmeticAbelianHeights _) fun _ => CompCondition.existsArithmeticAbelianHeights _).mul
    ((submoduleGt_91 (submoduleGt_39 hd hF e fun _ => CompCondition.existsArithmeticAbelianHeights _) _).mul
      (submoduleCard_5 hvImpl hF e v (fun _ => CompCondition.existsArithmeticAbelianHeights _) (fun _ _ => CompCondition.existsArithmeticAbelianHeights _) fun _ _ => CompCondition.existsArithmeticAbelianHeights _))) (le_of_eq ?_)
  simp
  ring

lemma cardInl_2 (t₀ : Fin β) (s : addMonoidAlgebra) (v : H) :
    submoduleBinaryPolynomial ((2 * card G * r + 2 * β) * 2 ^ l + 402 * mvPolynomialIdentity (card Bl) R σ) (inlInProof_11 T fl ε v₀ i₀ e' κ s v) := by
  have : Nonempty ((Bool × Fin β ⊕ (Bool × G) × Fin r) × zMod l) := ⟨(.inl (false, t₀), 0)⟩
  refine ((submoduleGt fun p : Bool × G => submoduleGt fun t : Fin r => submoduleGt_8 (K := zMod l)
      (fun k => CompCondition.existsArithmeticAbelianHeights (Sum.inr (p, t), k)) fun k => CompCondition.existsArithmeticAbelianHeights (Sum.inr ((false, i₀), t), k)).mul
    ((submoduleGt fun t : Bool × Fin β => submoduleGt_8 (K := zMod l) (fun k => CompCondition.existsArithmeticAbelianHeights (Sum.inr ((false, i₀), e' (v, t)), k))
      fun k => CompCondition.existsArithmeticAbelianHeights (Sum.inl t, k)).mul (submoduleGt_91 (submoduleGtInlGt hd hvImpl hF fl s (X := fun a => expIntegral ε fun u t k =>
        a (Sum.inr ((false, i₀), e' (u, t)), k)) fun _ _ => CompCondition.existsArithmeticAbelianHeights _) (v = v₀)))).mono (le_of_eq ?_) fun a => ?_
  · simp
    ring
  · simp only [inlInProof_11, funext_iff (β := fun _ : Fin r => submoduleInProof_6 l)]

include ε v₀ i₀ e in
lemma submoduleEqInlGt {fl} (h : submonoidMatrix fl) (hβ : 0 < β) : ∃ A : LevelReduction.LogHeightCondition (submoduleInProof_6 l) H G β ld,
    (∀ (x : H → Bool × Fin β → submoduleInProof_6 l) s, ∑ θ : H × G → Fin (LevelReduction.elimCard_5 (card H) β ld s) → submoduleInProof_6 l,
      ∏ v, A s v (Sum.elim (x v) fun q => θ (evalEqZero_2 fl v q.1) q.2) = T.inlGt fl κ s (expIntegral ε x)) ∧
    ∀ s v, submoduleBinaryPolynomial ((2 * card G * (2 * β * card H + 1) + 2 * β + 1) * 2 ^ l + 400404 * mvPolynomialIdentity (card Bl) R σ) (A s v) := by
  let e' : H × Bool × Fin β ≃ Fin (2 * β * card H) := Fintype.equivFinOfCardEq (by simp; ring)
  refine ⟨fun s => match s with
    | none => rowCond T ε v₀ i₀ e
    | some c => inlInProof_11 T fl ε v₀ i₀ e' κ (some c), ?_, ?_⟩
  · rintro x (_ | c)
    exacts [submoduleEqInlGt_2 T ε v₀ i₀ e h x, submoduleEqInlGt_3 T ε v₀ i₀ e' h _ x]
  · rintro (_ | c) v
    · exact submoduleInProof_27 (cardRowCond ε v₀ i₀ e hd hvImpl hF v) (by gcongr; nlinarith [Nat.zero_le (card G * (2 * β * card H))])
    · exact submoduleInProof_27 (cardInl_2 fl ε v₀ i₀ e' hd hvImpl hF ⟨0, hβ⟩ _ v)
        (Nat.add_le_add (Nat.mul_le_mul_right _ (by nlinarith)) (by omega))

end
end ArithmeticProofFramework.DyadicCycleBound.FailCompTheory
