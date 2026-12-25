module
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.Q.WittVectorsAndTensors.TensorValuationMetrics.LinearOrderKeyCondition
public import Mathlib.Algebra.CharP.Two

@[expose] public section

namespace MulUnusedSectionVarsTheory.submoduleInProof_134
open hPowIdentity_7
set_option linter.unusedSectionVars false

abbrev integralBoundZMod (u : ℕ) := List (zMod u × Fin u)
def integralBound {u} (b : ZMod 2) (p : zMod u) : zMod (u + 1) := Fin.cons b p
def lift {u} (L : integralBoundZMod u) : integralBoundZMod (u + 1) := L.map fun l => (integralBound 0 l.1, l.2.succ)
def toRingHomEqFinrank : ∀ u, integralBoundZMod u
  | 0 => []
  | u + 1 => (integralBound 1 0, 0) :: lift (toRingHomEqFinrank u)
def submoduleBound_20 : ∀ u, integralBoundZMod u
  | 0 => []
  | u + 1 => lift (submoduleBound_20 u) ++ (integralBound 1 1, 0) :: lift (toRingHomEqFinrank u)
def integralBoundLift : ∀ u, integralBoundZMod u
  | 0 => []
  | u + 1 => (integralBound 1 1, 0) :: lift (integralBoundLift u)
def val : ∀ {u}, zMod u → ℕ
  | 0, _ => 0
  | u + 1, p => (p 0).val * 2 ^ u + val (Fin.tail p)

variable {u : ℕ} {α β : Type} [LinearOrder α] [LinearOrder β] {key : α → β}
lemma integralBoundIdentity_4 (a b) (p q : zMod u) : integralBound a p + integralBound b q = integralBound (a + b) (p + q) := by
  ext i; cases i using Fin.cases <;> rfl
lemma zModConsSelfTail {P : zMod (u + 1) → Prop} (h0 : ∀ p, P (integralBound 0 p)) (h1 : ∀ p, P (integralBound 1 p)) (p) : P p := by
  have : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rw [← Fin.cons_self_tail p]
  rcases this (p 0) with e | e <;> rw [e]; exacts [h0 _, h1 _]
lemma fMemTop_2 (p : zMod u) : val (integralBound 0 p) = val p := by simp [val, integralBound]
lemma maximalIdealEqOne (p : zMod u) : val (integralBound 1 p) = 2 ^ u + val p := by simp [val, integralBound, ZMod.val_one]
lemma zModEqZero_17 : (1 + 1 : ZMod 2) = 0 := by decide
lemma valuationEqOne (p : zMod u) : val (p + 1) + val p + 1 = 2 ^ u := by
  induction u with
  | zero => rfl
  | succ u ih =>
    have e : (1 : zMod (u + 1)) = integralBound 1 1 := by ext i; cases i using Fin.cases <;> rfl
    induction p using zModConsSelfTail <;> simp only [e, integralBoundIdentity_4, zModEqZero_17, zero_add, fMemTop_2, maximalIdealEqOne, pow_succ] <;>
      grind
lemma valueEqZero_2 : val (0 : zMod u) = 0 := by
  induction u with
  | zero => rfl
  | succ u ih => simp only [val, Pi.zero_apply, ZMod.val_zero, zero_mul, zero_add]; exact ih

noncomputable def pairIdentity_3 : integralBoundZMod u → (zMod u → α) → zMod u → α
  | [], it => it
  | l :: L, it => pairIdentity_3 L (minMax_3 l it)
lemma pairIdentityIdentity_9 (L L' : integralBoundZMod u) (it : zMod u → α) : pairIdentity_3 (L ++ L') it = pairIdentity_3 L' (pairIdentity_3 L it) := by
  induction L generalizing it <;> simp [pairIdentity_3, *]
lemma keyPairIdentity (L L' : integralBoundZMod u) (it : zMod u → α) (h : ValuationSubringEquivPermToLexData key (L ++ L') it) :
    ValuationSubringEquivPermToLexData key L' (pairIdentity_3 L it) := by
  induction L generalizing it with
  | nil => exact h
  | cons l L ih => exact ih _ h.2
lemma minMaxIdentity (l : zMod u × Fin u) (it : zMod (u + 1) → α) (b) :
    (fun p => minMax_3 (integralBound 0 l.1, l.2.succ) it (integralBound b p)) = minMax_3 l fun p => it (integralBound b p) := by
  ext p; simp only [minMax_3, integralBoundIdentity_4, add_zero]; rfl
lemma pairIdentityIdentity_8 (L : integralBoundZMod u) (it : zMod (u + 1) → α) (b p) :
    pairIdentity_3 (lift L) it (integralBound b p) = pairIdentity_3 L (fun p => it (integralBound b p)) p := by
  induction L generalizing it with
  | nil => rfl
  | cons l L ih => rw [pairIdentity_3, ← minMaxIdentity]; exact ih _
lemma keyGtIntegralBound (L : integralBoundZMod u) (it : zMod (u + 1) → α) (b) (h : ValuationSubringEquivPermToLexData key (lift L) it) :
    ValuationSubringEquivPermToLexData key L fun p => it (integralBound b p) := by
  induction L generalizing it with
  | nil => trivial
  | cons l L ih =>
    exact ⟨fun p => by simpa only [integralBoundIdentity_4, add_zero] using h.1 (integralBound b p), minMaxIdentity l it b ▸ ih _ h.2⟩
lemma integralBoundEqMin (x p : zMod u) (it : zMod (u + 1) → α) :
    minMax_3 (integralBound 1 x, 0) it (integralBound 0 p) = min (it (integralBound 0 p)) (it (integralBound 1 (p + x))) := by
  simp only [minMax_3, integralBoundIdentity_4, zero_add]; exact if_pos rfl
lemma step1Impl (x p : zMod u) (it : zMod (u + 1) → α) :
    minMax_3 (integralBound 1 x, 0) it (integralBound 1 p) = max (it (integralBound 1 p)) (it (integralBound 0 (p + x))) := by
  simp only [minMax_3, integralBoundIdentity_4, zModEqZero_17]; exact if_neg (one_ne_zero (α := ZMod 2))

lemma maxNonneg_2 (l) (it : zMod u → α) (p) : ∃ q, minMax_3 l it p = it q := by
  unfold minMax_3; split_ifs
  exacts [(min_choice ..).elim (⟨_, ·⟩) (⟨_, ·⟩), (max_choice ..).elim (⟨_, ·⟩) (⟨_, ·⟩)]
lemma pairIdentityIdentity_6 (L : integralBoundZMod u) (it : zMod u → α) (p) : ∃ q, pairIdentity_3 L it p = it q := by
  induction L generalizing it with
  | nil => exact ⟨p, rfl⟩
  | cons l L ih => obtain ⟨q, e⟩ := ih (minMax_3 l it); exact (maxNonneg_2 l it q).imp fun _ => e.trans
lemma pairIdentityIdentity_7 (L : integralBoundZMod u) (hL : ∀ l ∈ L, l.1 l.2 = 1) (it : zMod u → α) (p) :
    ∃ q, it p = pairIdentity_3 L it q := by
  induction L generalizing it p with
  | nil => exact ⟨p, rfl⟩
  | cons l L ih =>
    obtain ⟨q, e⟩ : ∃ q, it p = minMax_3 l it q := by
      have e : p + l.1 + l.1 = p := by ext; simp [add_assoc, CharTwo.add_self_eq_zero]
      have : ∀ a : ZMod 2, a + 1 = 0 ↔ ¬ a = 0 := by decide
      by_contra hc
      have h1 := not_exists.1 hc p; have h2 := not_exists.1 hc (p + l.1)
      simp only [minMax_3, e, Pi.add_apply, hL l (by simp), this] at h1 h2
      grind
    exact e ▸ ih (fun l h => hL l (by simp [h])) _ q

def MatrixZModCondition_6 (it : zMod u → α) : Prop := ∀ p q, val p ≤ val q → it p ≤ it q
def matrixInProof_28 (it : zMod u → α) : Prop := ∀ t, ∃ a b, (∀ p, t ≤ it p ↔ a ≤ val p ∧ val p < b) ∨
  ∀ p, t ≤ it p ↔ ¬ (a ≤ val p ∧ val p < b)

lemma algebraicIndependentAlgebraic {L : integralBoundZMod u} (ih : ∀ it : zMod u → α, matrixInProof_28 it → MatrixZModCondition_6 (pairIdentity_3 L it)) (it : zMod (u + 1) → α)
    (h0 : matrixInProof_28 fun p => it (integralBound 0 p)) (h1 : matrixInProof_28 fun p => it (integralBound 1 p))
    (h : ∀ t p q, t ≤ it (integralBound 0 p) → t ≤ it (integralBound 1 q)) : MatrixZModCondition_6 (pairIdentity_3 (lift L) it) := by
  intro p q
  induction p using zModConsSelfTail with
  | h0 p =>
    induction q using zModConsSelfTail with
    | h0 q => simpa only [fMemTop_2, pairIdentityIdentity_8] using ih _ h0 p q
    | h1 q =>
      obtain ⟨_, e⟩ := pairIdentityIdentity_6 L (fun p => it (integralBound 0 p)) p
      obtain ⟨_, e'⟩ := pairIdentityIdentity_6 L (fun p => it (integralBound 1 p)) q
      rw [pairIdentityIdentity_8, pairIdentityIdentity_8, e, e']; exact fun _ => h _ _ _ le_rfl
  | h1 p =>
    induction q using zModConsSelfTail with
    | h0 q => rw [fMemTop_2, maximalIdealEqOne]; have := valuationEqOne q; omega
    | h1 q => simpa only [maximalIdealEqOne, pairIdentityIdentity_8, add_le_add_iff_left] using ih _ h1 p q

lemma zModMatrix_8 (u) : ∀ it : zMod u → α, matrixInProof_28 it → MatrixZModCondition_6 (pairIdentity_3 (toRingHomEqFinrank u) it) := by
  induction u with
  | zero => exact fun it _ p q _ => by rw [Subsingleton.elim p q]
  | succ u ih =>
    intro it h
    have key : ∀ a b, ∃ a' b', (∀ v < 2 ^ u, (a ≤ v ∧ v < b ∨ a ≤ 2 ^ u + v ∧ 2 ^ u + v < b) ↔
        a' ≤ v ∧ v < b') ∨ ∀ v < 2 ^ u, (a ≤ v ∧ v < b ∨ a ≤ 2 ^ u + v ∧ 2 ^ u + v < b) ↔
        ¬ (a' ≤ v ∧ v < b') := fun a b => by
      by_cases 2 ^ u ≤ a
      · exact ⟨a - 2 ^ u, b - 2 ^ u, Or.inl (by omega)⟩
      by_cases b ≤ 2 ^ u
      · exact ⟨a, b, Or.inl (by omega)⟩
      · exact ⟨b - 2 ^ u, a, Or.inr (by omega)⟩
    have lt : ∀ p : zMod u, val p < 2 ^ u := fun p => by have := valuationEqOne p; omega
    refine algebraicIndependentAlgebraic ih _ (fun t => ?_) (fun t => ?_) fun t p q => ?_ <;>
      obtain ⟨a, b, H | H⟩ := h t <;>
      simp only [integralBoundEqMin, step1Impl, add_zero, le_min_iff, le_max_iff, H, fMemTop_2, maximalIdealEqOne]
    · exact ⟨a, b - 2 ^ u, Or.inl fun p => by have := lt p; omega⟩
    · obtain ⟨a', b', e⟩ := key a b
      exact ⟨a', b', e.symm.imp (fun e p => by have := e _ (lt p); omega)
        fun e p => by have := e _ (lt p); omega⟩
    · obtain ⟨a', b', e⟩ := key a b
      exact ⟨a', b', e.imp (fun e p => by have := e _ (lt p); omega)
        fun e p => by have := e _ (lt p); omega⟩
    · exact ⟨a, b - 2 ^ u, Or.inr fun p => by have := lt p; omega⟩
    all_goals have := lt p; have := lt q; omega

lemma MatrixZModCondition_6.finrankBound_3 {it : zMod u → α} (h : MatrixZModCondition_6 it) (t : α) : ∃ a, ∀ p, t ≤ it p ↔ a ≤ val p := by
  classical
  by_cases e : ∃ n p, val p = n ∧ t ≤ it p
  · obtain ⟨q, e1, e2⟩ := Nat.find_spec e
    exact ⟨_, fun p => ⟨fun h => Nat.find_min' e ⟨p, rfl, h⟩, fun H => e2.trans (h _ _ (e1 ▸ H))⟩⟩
  · exact ⟨2 ^ u, fun p => iff_of_false (fun h => e ⟨_, p, rfl, h⟩) (by have := valuationEqOne p; omega)⟩

lemma zModPairIdentity (u) : ∀ it : zMod u → α, MatrixZModCondition_6 (pairIdentity_3 (submoduleBound_20 u) it) := by
  induction u with
  | zero => exact fun it p q _ => by rw [Subsingleton.elim p q]
  | succ u ih =>
    intro it
    rw [submoduleBound_20, pairIdentityIdentity_9]
    refine algebraicIndependentAlgebraic (zModMatrix_8 u) _ (fun t => ?_) (fun t => ?_) fun t p q => ?_ <;>
      obtain ⟨a, A⟩ := (ih fun p => it (integralBound 0 p)).finrankBound_3 t <;>
      obtain ⟨b, B⟩ := (ih fun p => it (integralBound 1 p)).finrankBound_3 t <;>
      simp only [integralBoundEqMin, step1Impl, le_min_iff, le_max_iff, pairIdentityIdentity_8, A, B]
    · exact ⟨a, 2 ^ u - b, Or.inl fun p => by have := valuationEqOne p; omega⟩
    · exact ⟨2 ^ u - a, b, Or.inr fun p => by have := valuationEqOne p; omega⟩
    · have := valuationEqOne p; have := valuationEqOne q; omega

lemma zModKey (hk : Monotone key) (u) : ∀ it : zMod u → α, MatrixZModCondition_6 it → ValuationSubringEquivPermToLexData key (integralBoundLift u) it →
    ∀ p q, key (it p) = key (it q) → it p = it q := by
  induction u with
  | zero => exact fun it _ _ p q _ => by rw [Subsingleton.elim p q]
  | succ u ih =>
    rintro it h ⟨h1, h2⟩
    have le : ∀ p q, it (integralBound 0 p) ≤ it (integralBound 1 q) := fun p q => h _ _ (by
      rw [fMemTop_2, maximalIdealEqOne]; have := valuationEqOne p; omega)
    rw [show minMax_3 (integralBound 1 1, 0) it = it from funext (zModConsSelfTail (fun p => by rw [integralBoundEqMin, min_eq_left (le ..)])
      fun p => by rw [step1Impl, max_eq_left (le ..)])] at h2
    have g0Impl := ih _ (fun p q e => h _ _ (by rwa [fMemTop_2, fMemTop_2])) (keyGtIntegralBound _ _ 0 h2)
    have g1 := ih _ (fun p q e => h _ _ (by rw [maximalIdealEqOne, maximalIdealEqOne]; omega)) (keyGtIntegralBound _ _ 1 h2)
    have cr : ∀ p q, key (it (integralBound 0 p)) = key (it (integralBound 1 q)) → it (integralBound 0 p) = it (integralBound 1 q) :=
      fun p q e => by
        have a := hk (h (integralBound 0 p) (integralBound 0 (0 + 1)) (by
          rw [fMemTop_2, fMemTop_2]; have := valuationEqOne p; have := valuationEqOne (0 : zMod u); rw [valueEqZero_2] at this
          omega))
        have b := hk (le (0 + 1) 0)
        have c := hk (h (integralBound 1 0) (integralBound 1 q) (by rw [maximalIdealEqOne, maximalIdealEqOne, valueEqZero_2]; omega))
        have d := h1 (integralBound 1 0)
        simp only [integralBoundIdentity_4, zModEqZero_17] at d
        exact (g0Impl _ _ (by order)).trans ((d (by order)).symm.trans (g1 _ _ (by order)))
    exact zModConsSelfTail (fun p => zModConsSelfTail (g0Impl p) (cr p)) fun p =>
      zModConsSelfTail (fun q e => (cr q p e.symm).symm) (g1 p)

theorem existsSConditionSubmodule : hPowIdentity_7.LinearOrderKeyCondition := by
  intro u
  have lm : ∀ u, (toRingHomEqFinrank u).length = u := fun u => by induction u <;> simp [toRingHomEqFinrank, lift, *]
  have natDegreeEqQ : ∀ u, (integralBoundLift u).length = u := fun u => by induction u <;> simp [integralBoundLift, lift, *]
  have leCiSupBddAboveRangeLe : ∀ u, (submoduleBound_20 u).length ≤ u ^ 2 := fun u => by
    induction u <;> simp [submoduleBound_20, lift, lm]; nlinarith
  have polynomialMvPolynomial_3 : ∀ {u} {L : integralBoundZMod u}, (∀ l ∈ L, l.1 l.2 = 1) → ∀ l ∈ lift L, l.1 l.2 = 1 := fun h l hl => by
    obtain ⟨l, h2, rfl⟩ := List.mem_map.1 hl; exact h l h2
  have zModMatrix : ∀ u, ∀ l ∈ toRingHomEqFinrank u, l.1 l.2 = 1 := fun u => by
    induction u with
    | zero => simp [toRingHomEqFinrank]
    | succ u ih => exact List.forall_mem_cons.2 ⟨rfl, polynomialMvPolynomial_3 ih⟩
  have sumLeIsNonarchimedean : ∀ u, ∀ l ∈ submoduleBound_20 u, l.1 l.2 = 1 := fun u => by
    induction u with
    | zero => simp [submoduleBound_20]
    | succ u ih => exact List.forall_mem_append.2 ⟨polynomialMvPolynomial_3 ih, List.forall_mem_cons.2 ⟨rfl, polynomialMvPolynomial_3 (zModMatrix u)⟩⟩
  refine ⟨submoduleBound_20 u ++ integralBoundLift u, by rw [List.length_append, natDegreeEqQ]; nlinarith [leCiSupBddAboveRangeLe u],
    fun α β _ _ key hk it => ⟨fun h p q => ?_, ?_⟩⟩
  · obtain ⟨p, e⟩ := pairIdentityIdentity_7 _ (sumLeIsNonarchimedean u) it p; obtain ⟨q, e'⟩ := pairIdentityIdentity_7 _ (sumLeIsNonarchimedean u) it q
    rw [e, e']; exact zModKey hk u _ (zModPairIdentity u it) (keyPairIdentity _ _ _ h) p q
  · induction submoduleBound_20 u ++ integralBoundLift u generalizing it with
    | nil => exact fun _ => trivial
    | cons l L ih =>
      refine fun h => ⟨fun p => h _ _, ih _ fun p q => ?_⟩
      obtain ⟨p, e⟩ := maxNonneg_2 l it p; obtain ⟨q, e'⟩ := maxNonneg_2 l it q
      rw [e, e']; exact h p q

end MulUnusedSectionVarsTheory.submoduleInProof_134
