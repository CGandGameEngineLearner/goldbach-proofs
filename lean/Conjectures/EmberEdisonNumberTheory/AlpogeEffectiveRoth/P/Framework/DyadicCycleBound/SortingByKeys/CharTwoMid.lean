module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SortingByKeys.CondExacts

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

structure MatrixMvPolynomialMatrixZeroLocus (T η : ℕ) where
  H : Fin T → Bool
  φ : Fin T → Fin η
  inj : ∀ t t', H t = H t' → φ t = φ t' → t = t'

lemma decideEqDecideInjEq {T η : ℕ} (h : T / 2 + 1 ≤ η) : Nonempty (MatrixMvPolynomialMatrixZeroLocus T η) := by
  refine ⟨⟨fun t => decide (T / 2 ≤ t), fun t => ⟨if T / 2 ≤ t then t - T / 2 else t, ?_⟩, fun t t' e e' => ?_⟩⟩
  · split_ifs <;> omega
  · simp only [decide_eq_decide, Fin.mk.injEq] at e e'
    apply Fin.ext
    split_ifs at e' <;> omega

abbrev encodeBoundElim_2 (T η : ℕ) := zMod T × zMod η
abbrev encodeBoundElim (T η : ℕ) := zMod T × F × zMod η
def encodeBound_2 {η : ℕ} (n : F × zMod η) (o : Option (Fin η)) : F := o.elim n.1 n.2
lemma injectiveEncodeBound {η : ℕ} : Function.Injective (encodeBound_2 (η := η)) := fun n n' e =>
  Prod.ext (congrFun e none) (funext fun t => congrFun e (some t))
lemma addEqA_3 {T : ℕ} (a b : zMod T) : a + b + b = a := by
  ext t
  simp [add_assoc, CharTwo.add_self_eq_zero]

namespace MatrixMvPolynomialMatrixZeroLocus
variable {T η : ℕ} {submoduleSubmonoidEnd : Type} (G : MatrixMvPolynomialMatrixZeroLocus T η)

def mvPolynomialPolynomial_2 (s : Bool) (d : zMod η) : zMod T := fun t => if G.H t = s then d (G.φ t) else 0
def zMemRange (s : Bool) (g : zMod T) : zMod η := valuationStrictBound (G.H · = s) G.φ g
def elimBind (s : Bool) (m : encodeBoundElim_2 T η → zMod η) (i : encodeBoundElim_2 T η) : zMod η := m i + G.zMemRange s i.1
def mid (m : encodeBoundElim_2 T η → zMod η) (i : encodeBoundElim_2 T η) : zMod T := i.1 + G.mvPolynomialPolynomial_2 false (G.elimBind false m i)
def numMemSpan (m : Bool → encodeBoundElim_2 T η → zMod η) (s : Bool) (i : encodeBoundElim_2 T η) : zMod T := cond s (G.mid (m false) i) i.1
def instIntermediateFieldDist (m : Bool → encodeBoundElim_2 T η → zMod η) (s : Bool) (i : encodeBoundElim_2 T η) : zMod T := G.numMemSpan m s i + G.mvPolynomialPolynomial_2 s (G.elimBind s (m s) i)
def evalEqUniv (c : encodeBoundElim_2 T η → Bool ⊕ submoduleSubmonoidEnd → F) (m : Bool → encodeBoundElim_2 T η → zMod η) (s : Bool) (i : encodeBoundElim_2 T η) : encodeBoundElim T η :=
  (G.numMemSpan m s i, inlSubDep c i, G.elimBind s (m s) i)
def valuationBound_20 (c : encodeBoundElim_2 T η → Bool ⊕ submoduleSubmonoidEnd → F) (m : Bool → encodeBoundElim_2 T η → zMod η) (s : Bool) : encodeBoundElim T η → Option (Bool × Fin η) → F :=
  valuationStrictBound (ClosedAppSubAppData c) (G.evalEqUniv c m s) fun i =>
    elimInProof_40 (condExacts (cond s (G.elimBind false (m false) i) i.2) (lead c (G.elimBind true (m true)) i))
def charTwo {V : Type} (s : Bool) (u : encodeBoundElim T η → V) (g : zMod T) (n : F × zMod η) : V := u (g + G.mvPolynomialPolynomial_2 s n.2, n)

variable {G} {c : encodeBoundElim_2 T η → Bool ⊕ submoduleSubmonoidEnd → F} {m : Bool → encodeBoundElim_2 T η → zMod η}

lemma injUnfoldEq {s : Bool} {t : Fin T} (h : G.H t = s) (g : zMod T) : G.zMemRange s g (G.φ t) = g t :=
  diteEqLeftDiteEqRightEq (ac := (G.H · = s)) (fun a b ha hb => G.inj a b (ha.trans hb.symm)) h
lemma unfoldExactsEq_3 {s : Bool} {g g' : zMod T} (h : ∀ t, G.H t = s → g t = g' t) : G.zMemRange s g = G.zMemRange s g' := by
  funext r
  unfold zMemRange valuationStrictBound
  split_ifs with e
  exacts [h _ e.choose_spec.1, rfl]
lemma midIdentity_7 (m : encodeBoundElim_2 T η → zMod η) (i : encodeBoundElim_2 T η) (t : Fin T) :
    G.mid m i t = if G.H t = false then m i (G.φ t) else i.1 t := by
  simp only [mid, mvPolynomialPolynomial_2, elimBind, Pi.add_apply]
  split_ifs with h
  · rw [injUnfoldEq h, add_comm, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  · exact add_zero _
lemma condTrueAddApplyEq (i : encodeBoundElim_2 T η) (t : Fin T) : G.instIntermediateFieldDist m true i t = m (G.H t) i (G.φ t) := by
  simp only [instIntermediateFieldDist, numMemSpan, Bool.cond_true, Pi.add_apply, midIdentity_7, mvPolynomialPolynomial_2, elimBind]
  cases h : G.H t
  · simp
  · simp [injUnfoldEq h, add_comm, ← add_assoc, CharTwo.add_self_eq_zero]
lemma elimBindIdentity {V : Type} (s : Bool) (u : encodeBoundElim T η → V) (i : encodeBoundElim_2 T η) :
    G.charTwo s u (G.instIntermediateFieldDist m s i) (inlSubDep c i, G.elimBind s (m s) i) = u (G.evalEqUniv c m s i) := by
  rw [charTwo, instIntermediateFieldDist, addEqA_3, evalEqUniv]
lemma addIffElimBind (s : Bool) (i : encodeBoundElim_2 T η) (g : zMod T) (n : F × zMod η) : G.evalEqUniv c m s i = (g + G.mvPolynomialPolynomial_2 s n.2, n) ↔
    G.instIntermediateFieldDist m s i = g ∧ (inlSubDep c i, G.elimBind s (m s) i) = n := by
  rw [evalEqUniv, Prod.mk.injEq]
  refine and_congr_left ?_
  rintro rfl
  exact ⟨fun e => by rw [instIntermediateFieldDist, e, addEqA_3], by rintro rfl; rw [instIntermediateFieldDist, addEqA_3]⟩

lemma midElimBind {m : encodeBoundElim_2 T η → zMod η} (h : NameSpanChartKindData c Prod.fst m) : NameSpanChartKindData c (G.mid m) (G.elimBind false m) := by
  intro i j a b e r d
  rw [mid, mid, d, add_left_inj] at e
  rw [elimBind, elimBind, e, add_left_inj] at d
  exact h i j a b e r d

structure SubringLamCondition (G : MatrixMvPolynomialMatrixZeroLocus T η) (c : encodeBoundElim_2 T η → Bool ⊕ submoduleSubmonoidEnd → F) (m : Bool → encodeBoundElim_2 T η → zMod η) : Prop where
  fderivIdentityInl : ∀ s i, ClosedAppSubAppData c i → m s (subDep c i) = m s i
  names : ∀ s, NameSpanChartKindData c (G.numMemSpan m s) (m s)

lemma SubringLamCondition.rowInjective (h : G.SubringLamCondition c m) (s : Bool) (i j : encodeBoundElim_2 T η) (a : ClosedAppSubAppData c i) (b : ClosedAppSubAppData c j)
    (e : G.evalEqUniv c m s i = G.evalEqUniv c m s j) : i = j := by
  simp only [evalEqUniv, Prod.mk.injEq] at e
  refine h.names s i j a b e.1 e.2.1 ?_
  have : G.zMemRange s i.1 = G.zMemRange s j.1 := unfoldExactsEq_3 fun t ht => by
    have := congrFun e.1 t
    cases s
    · exact this
    · simpa [numMemSpan, midIdentity_7, ht] using this
  simpa only [elimBind, this, add_left_inj] using e.2.2

lemma elimIdentity_19 {V : Type} [Zero V] (h : rangeRenaming c) (ok : G.SubringLamCondition c m) (v : encodeBoundElim_2 T η → V) (u : Bool → encodeBoundElim T η → V) :
    ((∀ s p, G.valuationBound_20 c m s p none ≠ 1 → u s p = 0) ∧
      (∀ g, InlIdentityInlCondition (fun n => Sum.elim (fun n : F × zMod η => if n.1 = 0 then c (g, n.2) (.inl true) else 0)
          (fun n => G.valuationBound_20 c m false (g, n) none) n = 1) (Sum.elim (fun _ => 0) fun _ => 1)
        (Sum.elim encodeBound_2 fun n => encodeBound_2 (0, fun t => G.valuationBound_20 c m false (g, n) (some (false, t))))
        (Sum.elim (fun n => v (g, n.2)) fun n => u false (g, n))) ∧
      (∀ g, InlIdentityInlCondition (fun n => Sum.elim (fun n => G.charTwo false (G.valuationBound_20 c m false) g n none)
          (fun n => G.valuationBound_20 c m true (g, n) none) n = 1) (Sum.elim (fun _ => 0) fun _ => 1)
        (Sum.elim encodeBound_2 fun n => encodeBound_2 (n.1, fun t => G.valuationBound_20 c m true (g, n) (some (false, t))))
        (Sum.elim (G.charTwo false (u false) g) fun n => u true (g, n))) ∧
      ∀ g, InlIdentityInlCondition (fun n : (F × zMod η) ⊕ F × zMod η =>
          Sum.elim (fun _ => 0) (fun n => G.charTwo true (G.valuationBound_20 c m true) g n none) n = 1)
        (Sum.elim (fun _ => 0) Prod.fst)
        (Sum.elim encodeBound_2 fun n => encodeBound_2 (0, fun t => G.charTwo true (G.valuationBound_20 c m true) g n (some (true, t))))
        (Sum.elim (fun _ => 0) (G.charTwo true (u true) g))) ↔
    (∀ s, u s = valuationStrictBound (ClosedAppSubAppData c) (G.evalEqUniv c m s) v) ∧ ∀ i, ClosedAppSubAppData c i → v i = v (subDep c i) := by
  have fl : ∀ s p, G.valuationBound_20 c m s p none = 1 ↔ ∃ i, ClosedAppSubAppData c i ∧ G.evalEqUniv c m s i = p :=
    fun s => iffUnfold (r := none) fun _ => rfl
  have fr : ∀ s g n, G.charTwo s (G.valuationBound_20 c m s) g n none = 1 ↔
      ∃ i, ClosedAppSubAppData c i ∧ G.instIntermediateFieldDist m s i = g ∧ (inlSubDep c i, G.elimBind s (m s) i) = n :=
    fun s g n => (fl _ _).trans (by simp only [addIffElimBind])
  have fs : ∀ s g n, G.valuationBound_20 c m s (g, n) none = 1 ↔ ∃ i, ClosedAppSubAppData c i ∧ G.numMemSpan m s i = g ∧ (inlSubDep c i, G.elimBind s (m s) i) = n :=
    fun s g n => (fl _ _).trans (by simp only [evalEqUniv, Prod.mk.injEq])
  have polynomialInProof : ∀ s i, ClosedAppSubAppData c i → G.valuationBound_20 c m s (G.evalEqUniv c m s i) = _ := fun s i a => diteEqLeftDiteEqRightEq (ok.rowInjective s) a
  have nm : ∀ s i j, ClosedAppSubAppData c i → ClosedAppSubAppData c j → G.instIntermediateFieldDist m s i = G.instIntermediateFieldDist m s j →
      (inlSubDep c i, G.elimBind s (m s) i) = (inlSubDep c j, G.elimBind s (m s) j) → i = j := fun s i j a b e e' =>
    ok.rowInjective s i j a b (((addIffElimBind s i _ _).2 ⟨e, e'⟩).trans ((addIffElimBind s j _ _).2 ⟨rfl, rfl⟩).symm)
  rw [subDepIdentity h (G.instIntermediateFieldDist m true) (G.elimBind true (m true)) (fun i => encodeBound_2 (0, G.elimBind true (m true) i)) (fr true),
    cardFactorialIdentity (ac := ClosedAppSubAppData c) (G.instIntermediateFieldDist m false) (fun i => (inlSubDep c i, G.elimBind false (m false) i))
      (fun i => (inlSubDep c i, G.elimBind true (m true) i)) (fr false) (fs true),
    cardFactorialIdentity (ac := ClosedAppSubAppData c) Prod.fst (fun i => (0, i.2)) (fun i => (inlSubDep c i, G.elimBind false (m false) i)) ?_ (fs false)]
  · simp only [ne_eq, fl, elimBindIdentity, valueEqZero_74 (ok.rowInjective _), forall_and]
    constructor
    · rintro ⟨z, e1, e2, e3Impl⟩
      have k : ∀ i, ClosedAppSubAppData c i → u true (G.evalEqUniv c m true i) = v i := fun i a => ((e1 i a).trans (e2 i a)).symm
      refine ⟨⟨?_, z⟩, fun i a => (k i a).symm.trans ((e3Impl i a).trans (k _ (subDep_4 h a)))⟩
      rintro (_ | _) i a
      exacts [(e1 i a).symm, k i a]
    · rintro ⟨⟨k, z⟩, e⟩
      exact ⟨z, fun i a => (k false i a).symm, fun i a => (k false i a).trans (k true i a).symm,
        fun i a => (k true i a).trans ((e i a).trans (k true _ (subDep_4 h a)).symm)⟩
  · exact fun i a => congrArg (fun w => encodeBound_2 (0, w)) (funext fun t => congrFun (polynomialInProof false i a) (some (false, t)))
  · exact fun i j _ _ e e' => Prod.ext e (Prod.mk.inj (injectiveEncodeBound e')).2
  · rintro g ⟨ρ, n⟩
    refine ⟨fun a => ?_, by rintro ⟨i, a, rfl, ⟨⟩⟩; simpa using a⟩
    by_cases r : ρ = 0
    · exact ⟨(g, n), by simpa [r] using a, rfl, by rw [r]⟩
    · simp [r] at a
  · exact fun i a => congrArg (fun w => encodeBound_2 (inlSubDep c i, w)) (funext fun t => congrFun (polynomialInProof true i a) (some (false, t)))
  · exact fun i j a b e e' => nm false i j a b e (injectiveEncodeBound e')
  · exact fun i a => funext fun t => by rw [condTrueAddApplyEq, condTrueAddApplyEq, ok.fderivIdentityInl _ i a]
  · intro i a
    rw [elimBindIdentity, polynomialInProof true i a]
    simp only [lead, ite_eq_left a]
    rfl
  · exact fun i j a b e r d => nm true i j a b e (Prod.ext r (Prod.mk.inj (injectiveEncodeBound d)).2)

end MatrixMvPolynomialMatrixZeroLocus

end
end ArithmeticProofFramework.DyadicCycleBound.MinInfDistCondition
