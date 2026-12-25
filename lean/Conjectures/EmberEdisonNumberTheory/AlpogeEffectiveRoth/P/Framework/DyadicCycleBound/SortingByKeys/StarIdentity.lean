module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SortingByKeys.CharTwoMid
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SortingByKeys.Extend

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.MinInfDistCondition
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.aevalEqZero_2

variable {T η : ℕ} {ι submoduleSubmonoidEnd Kv : Type}

lemma cardEqPow_10 : card (encodeBoundElim_2 T η) = 2 ^ T * 2 ^ η := by simp
lemma cardEqPow_16 : card (encodeBoundElim T η) = 2 * (2 ^ T * 2 ^ η) := by
  simp only [Fintype.card_prod, ZMod.card, Fintype.card_fun, Fintype.card_fin]
  ring

namespace MatrixMvPolynomialMatrixZeroLocus
variable (G : MatrixMvPolynomialMatrixZeroLocus T η) {m : (ι → F) → encodeBoundElim_2 T η → zMod η}
lemma elimBindGt (hm : ∀ i t, CompCondition (m · i t)) (s i t) : CompCondition fun x => G.elimBind s (m x) i t :=
  (hm i t).map (· + G.zMemRange s i.1 t)
lemma midGt [Nonempty ι] (hm : ∀ i t, CompCondition (m · i t)) (i t) : CompCondition fun x => G.mid (m x) i t := by
  simp only [midIdentity_7]
  exact CompCondition.diteTrueDiteFalseGt (fun _ => hm i _) fun _ => .const _

def starIdentity (col : (encodeBoundElim_2 T η → zMod T) → encodeBoundElim_2 T η → zMod η) (s : Bool) : encodeBoundElim_2 T η → zMod η :=
  cond s (col (G.mid (col Prod.fst))) (col Prod.fst)

lemma submoduleGtValuationBound (hc : CardColCondition) (submoduleSubmonoidEnd : Type) [Fintype submoduleSubmonoidEnd] (hT : 5 ≤ T) (hη : η ≤ T) :
    ∃ m : (encodeBoundElim_2 T η → Bool ⊕ submoduleSubmonoidEnd → F) → Bool → encodeBoundElim_2 T η → zMod η, (∀ c, rangeRenaming c → G.SubringLamCondition c (m c)) ∧
    ∀ (ι : Type) (c : (ι → F) → encodeBoundElim_2 T η → Bool ⊕ submoduleSubmonoidEnd → F) (o : (ι → F) → Bool → encodeBoundElim T η → Option (Bool × Fin η) → F),
      (∀ j t, CompCondition (c · j t)) → (∀ s p t, CompCondition (o · s p t)) →
      submoduleInProof_14 (10 ^ 16 * (2 ^ T * 2 ^ η) * (card submoduleSubmonoidEnd + T) ^ 5) fun x => adjoinEqTop (o x = G.valuationBound_20 (c x) (m (c x)) ∧ rangeRenaming (c x)) := by
  have hJImpl : 2 ^ T * 2 ^ η ≤ 2 ^ (2 * T) := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right two_pos (by omega)
  obtain ⟨col, h1, h2⟩ := existsColSubmodule hc (encodeBoundElim_2 T η) submoduleSubmonoidEnd (Fin T) (σ := 2 * T) (η := η) (cardEqPow_10.trans_le hJImpl) (by omega)
  have ok : ∀ c, rangeRenaming c → G.SubringLamCondition c (G.starIdentity (col c)) := fun c h => by
    have n0 := (h2 c Prod.fst h).2 Prod.snd fun i j _ _ e _ e' => Prod.ext e e'
    refine ⟨?_, ?_⟩ <;> rintro (_ | _)
    exacts [(h2 c _ h).1, (h2 c _ h).1, n0, (h2 c _ h).2 _ (midElimBind n0)]
  refine ⟨fun c => G.starIdentity (col c), ok, fun ι c o lc lo => ?_⟩
  have : Nonempty ι := ⟨(lo true (0, 0, 0) none).choose⟩
  let B := Option Bool × encodeBoundElim_2 T η × Fin η
  have lb : ∀ b j t, CompCondition fun x : ι ⊕ B → F => x (.inr (b, j, t)) := fun _ _ _ => .existsArithmeticAbelianHeights _
  have hInlIdentity_10 : ∀ j t, CompCondition fun x : ι ⊕ B → F => c (fun i => x (.inl i)) j t := fun j t => (lc j t).supportEqAlgebraMap Sum.inl
  let m : (ι ⊕ B → F) → Bool → encodeBoundElim_2 T η → zMod η := fun x s j t => x (.inr (some s, j, t))
  have leCiSupBddAboveRangeLe : ∀ s j t, CompCondition fun x => G.numMemSpan (m x) s j t := by
    rintro (_ | _) j t
    exacts [.const _, G.midGt (lb _) j t]
  have lp : ∀ (s : Bool) (j : encodeBoundElim_2 T η) t, CompCondition fun x => cond s (G.elimBind false (m x false) j) j.2 t := by
    rintro (_ | _) j t
    exacts [.const _, G.elimBindGt (lb _) _ j t]
  have hM : 3 * (2 ^ T * 2 ^ η) ≤ 2 ^ (2 * T + 2) := by rw [pow_add]; omega
  refine submoduleInProof_27 (submoduleGt_6 (submoduleGt_3 (submoduleGt_3
    (submoduleGt fun s : Bool => h1 _ _ (fun x => G.numMemSpan (m x) s) (fun x => m x s) hInlIdentity_10 (leCiSupBddAboveRangeLe s) (lb (some s)))
    (submoduleGtLab (b := 10 * (card submoduleSubmonoidEnd + T)) (lab := fun x => G.elimBind true (m x true)) hInlIdentity_10 (G.elimBindGt (lb _) _)
      (lb none) (cardEqPow_10.le.trans (by omega)) hM (by simp; omega)))
    (submoduleGt fun s : Bool => submoduleGtAct_2 (b := 10 * (card submoduleSubmonoidEnd + T)) (ν := fun x => G.evalEqUniv (c fun i => x (.inl i)) (m x) s)
      (val := fun x i => condExacts (cond s (G.elimBind false (m x false) i) i.2) fun t => x (.inr (none, i, t))) elimInjective
      (fun j => hInlIdentity_10 j (.inl true)) (fun j => elimInjectiveGt (leCiSupBddAboveRangeLe s j) (hInlIdentity_10 j _) (G.elimBindGt (lb _) s j))
      (fun j => condExactsGt (lp s j) (lb none j)) (fun p t => (lo s p t).supportEqAlgebraMap Sum.inl)
      ((congrArg₂ (· + ·) cardEqPow_10 cardEqPow_16).le.trans (by omega)) hM (by simp; omega)))
    (fun x p => p.1.elim (lead (c x) (G.elimBind true (G.starIdentity (col (c x)) true)) p.2.1 p.2.2)
      fun s => G.starIdentity (col (c x)) s p.2.1 p.2.2) fun x b => ?_) ?_
  · simp only [Sum.elim_inl, Sum.elim_inr, reprIdentity_2]
    constructor
    · rintro ⟨⟨e1, e2, h⟩, e3Impl⟩
      have e : m (Sum.elim x b) = G.starIdentity (col (c x)) := by
        have e0 : m (Sum.elim x b) false = col (c x) Prod.fst := e1 false
        funext s
        cases s
        · exact e0
        · exact (e1 true).trans (congrArg (fun y => col (c x) (G.mid y)) e0)
      rw [e] at e2 e3Impl
      refine ⟨funext ?_, funext fun s => ?_, h⟩
      · rintro ⟨_ | s, j, t⟩
        exacts [congrFun₂ e2 j t, congrFun₃ e s j t]
      · simpa only [valuationBound_20, ← e2] using (actIffOut injectiveElimInjective ((ok _ h).rowInjective s)).1 (e3Impl s)
    · rintro ⟨rfl, e, h⟩
      refine ⟨⟨?_, rfl, h⟩, fun s => (actIffOut injectiveElimInjective ((ok _ h).rowInjective s)).2 (congrFun e s)⟩
      rintro (_ | _) <;> rfl
  · simp only [B, Fintype.card_prod (Option Bool), Fintype.card_prod (encodeBoundElim_2 T η), cardEqPow_10, Fintype.card_bool,
      Fintype.card_fin, Fintype.card_option]
    have a1 : (card submoduleSubmonoidEnd + T + 2 * T + 1) ^ 5 ≤ (4 * (card submoduleSubmonoidEnd + T)) ^ 5 := Nat.pow_le_pow_left (by omega) 5
    have a2 : (card submoduleSubmonoidEnd + T) ^ 3 ≤ (card submoduleSubmonoidEnd + T) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
    have a3 : η ≤ (card submoduleSubmonoidEnd + T) ^ 5 := le_trans (by omega) (Nat.le_self_pow (by omega) _)
    rw [mul_pow] at a1
    rw [mul_pow]
    generalize (card submoduleSubmonoidEnd + T) ^ 5 = y, (card submoduleSubmonoidEnd + T) ^ 3 = z, (card submoduleSubmonoidEnd + T + 2 * T + 1) ^ 5 = w,
      2 ^ T * 2 ^ η = n at *
    nlinarith [Nat.mul_le_mul_left n a1, Nat.mul_le_mul_left n a2, Nat.mul_le_mul_left n a3]
end MatrixMvPolynomialMatrixZeroLocus

end
end ArithmeticProofFramework.DyadicCycleBound.MinInfDistCondition
