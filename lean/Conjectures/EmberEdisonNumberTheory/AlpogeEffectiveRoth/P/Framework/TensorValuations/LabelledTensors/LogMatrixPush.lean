module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.TensorValuations.LabelledTensors.OneNeZero
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.Q.WittVectorsAndTensors.TensorValuationMetrics.SubMove

@[expose] public section

open Finset

namespace ArithmeticProofFramework.PointImpl

set_option linter.unusedSectionVars false

variable {P V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [Fintype P] [DecidableEq P] [Inhabited P] {φ : MulUnusedSectionVarsTheory.DerivationConstLinOrdCases ℚ P → ℝ}

def matrixPush (φ : MulUnusedSectionVarsTheory.DerivationConstLinOrdCases ℚ P → ℝ) (y : V → P) (T : (∀ v, X v) → ℚ) : ℝ := φ (MulUnusedSectionVarsTheory.matrixInProof_26 (push y T))

variable (h : MulUnusedSectionVarsTheory.submoduleAddSubmonoid φ) (y : V → P)
include h

theorem matrixPushNonneg (T : (∀ v, X v) → ℚ) : 0 ≤ matrixPush φ y T := h.valueNonneg_3 _

theorem valueEqZero_567 : matrixPush φ y (0 : (∀ v, X v) → ℚ) = 0 := h.zero _

theorem oneLeMatrixPush {T : (∀ v, X v) → ℚ} (hT : T ≠ 0) : 1 ≤ matrixPush φ y T := by
  obtain ⟨t, ht⟩ := Function.ne_iff.1 hT
  exact h.logBound_2 _ (fun _ => t) ht

theorem matrixPushBound {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (H : IsRationalTensorRestriction S T) : matrixPush φ y S ≤ matrixPush φ y T :=
  h.finrankBound (H.push y)

theorem matrixPushIdentity_2 (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) :
    matrixPush φ y (tensorKroneckerProduct S T) = matrixPush φ y S * matrixPush φ y T := by
  refine Eq.trans (le_antisymm ?_ ?_) (h.mul' (push y S) (push y T))
  · exact h.intermediateFieldGt (fun _ x => (fun v => (x v).1, fun v => (x v).2)) fun _ => rfl
  · exact h.intermediateFieldGt (fun _ x v => (x.1 v, x.2 v)) fun _ => rfl

theorem matrixPushIdentity (T : (∀ v, X v) → ℚ) (n : ℕ) : matrixPush φ y (tensorPower n T) = matrixPush φ y T ^ n := by
  refine Eq.trans (le_antisymm ?_ ?_) (h.pow (push y T) n)
  · exact h.intermediateFieldGt (fun _ x i v => x v i) fun _ => rfl
  · exact h.intermediateFieldGt (fun _ x v i => x i v) fun _ => rfl

theorem matrixPushBound_2 {ι : Type} (s : Finset ι) (W : ι → (∀ v, X v) → ℚ) :
    matrixPush φ y (∑ i ∈ s, W i) ≤ ∑ i ∈ s, matrixPush φ y (W i) := by
  have : push y (∑ i ∈ s, W i) = ∑ i ∈ s, push y (W i) := funext fun z => by simp [push]
  rw [matrixPush, this]
  exact h.mprInProof s _

omit y in
theorem matrixPushIdentity_3 {V' : Type} [Fintype V'] [DecidableEq V'] (f : V → V') (T : (∀ v, X v) → ℚ) (y : V' → P) :
    matrixPush φ y (push f T) = matrixPush φ (y ∘ f) T :=
  le_antisymm (h.intermediateFieldGt (fun _ x v => x (f v) v) fun _ => rfl) (h.intermediateFieldGt (fun _ x _ => x) fun _ => rfl)

theorem matrixPushLeOne (T : (∀ v, X v) → ℚ) (hy : ∀ u v, y u = y v) : matrixPush φ y T ≤ 1 := by
  obtain ⟨p, hp⟩ : ∃ p, ∀ v, y v = p := by
    rcases isEmpty_or_nonempty V with hV | ⟨⟨v₀⟩⟩
    · exact ⟨default, fun v => hV.elim v⟩
    · exact ⟨y v₀, fun v => hy v v₀⟩
  have : push y T = fun z => T (z p) := funext fun z => by simp only [push, hp]
  rw [matrixPush, this]
  exact h.logHeightLeFinrank_4 p T

theorem matrixPushLeMax [Nonempty V] {S T : (∀ v, X v) → ℚ} (hS : S ≠ 0) :
    matrixPush φ y (S + T) ≤
      max (matrixPush φ y S) (matrixPush φ y T) * matrixPush φ y (equalityTensor (A := Bool) (univ : Finset V)) := by
  set u := matrixPush φ y (equalityTensor (A := Bool) (univ : Finset V)) with hu
  set m := max (matrixPush φ y S) (matrixPush φ y T) with hm
  have hu1 : 1 ≤ u := oneLeMatrixPush h y (neIffArbitrary _)
  have hm1 : 1 ≤ m := (oneLeMatrixPush h y hS).trans (le_max_left ..)
  refine MulUnusedSectionVarsTheory.aNonpos (C := 1) 1 (by positivity) fun n => ?_
  obtain ⟨W, hW, hres⟩ := addEqRange_3 S T n
  rw [← matrixPushIdentity h, hW]
  refine (matrixPushBound_2 h y _ _).trans ((sum_le_card_nsmul _ _ ((m * u) ^ n) fun k hk => ?_).trans (by simp))
  have hk' : k + (n - k) = n := by have := mem_range.1 hk; omega
  have hunit : matrixPush φ y (equalityTensor (A := powersetCard k (univ : Finset (Fin n))) univ) ≤ u ^ n := by
    rw [hu, ← matrixPushIdentity h]
    refine matrixPushBound h y ((embeddingNonemptyOfCardLe (B := Fin n → Bool) _ ?_).trans (ofIsomorphicEquiv_3 _ n).2).finrankBound
    simpa using Nat.choose_le_two_pow n k
  refine (matrixPushBound h y (hres k)).trans ?_
  rw [matrixPushIdentity_2 h, matrixPushIdentity_2 h, matrixPushIdentity h, matrixPushIdentity h, mul_pow, mul_comm (m ^ n)]
  have hS0 := matrixPushNonneg h y S
  have hT0Impl := matrixPushNonneg h y T
  calc _ ≤ u ^ n * (m ^ k * m ^ (n - k)) := by gcongr; exacts [le_max_left .., le_max_right ..]
    _ = u ^ n * m ^ n := by rw [← pow_add, hk']

theorem logEqZero_9 (T : (∀ v, X v) → ℚ) (hy : ∀ u v, y u = y v) : Real.log (matrixPush φ y T) = 0 := by
  by_cases hT : T = 0
  · rw [hT, valueEqZero_567 h, Real.log_zero]
  · rw [le_antisymm (matrixPushLeOne h y T hy) (oneLeMatrixPush h y hT), Real.log_one]

omit y in
noncomputable def logMatrixPush : TensorValuation P where
  val x := Real.log (matrixPush φ x.y x.T)
  zero y := by rw [valueEqZero_567 h, Real.log_zero]
  mono S T y H hS := Real.log_le_log (one_pos.trans_le (oneLeMatrixPush h y hS)) (matrixPushBound h y H)
  mul S T y hS hT := by
    rw [matrixPushIdentity_2 h, Real.log_mul (one_pos.trans_le (oneLeMatrixPush h y hS)).ne'
      (one_pos.trans_le (oneLeMatrixPush h y hT)).ne']
  push f T y _ := by rw [matrixPushIdentity_3 h]
  add := fun {V X} _ _ _ S T y hS hT hST => by
    rcases isEmpty_or_nonempty V with hV | hV
    · simp only [logEqZero_9 h y _ fun u => hV.elim u, max_self, add_zero, le_refl]
    have h1 := one_pos.trans_le (oneLeMatrixPush h y hS)
    have h2 := one_pos.trans_le (oneLeMatrixPush h y hT)
    have h3 := one_pos.trans_le (oneLeMatrixPush h y (neIffArbitrary (A := Bool) (univ : Finset V)))
    refine (Real.log_le_log (one_pos.trans_le (oneLeMatrixPush h y hST)) (matrixPushLeMax h y hS)).trans ?_
    rw [Real.log_mul (lt_max_of_lt_left h1).ne' h3.ne']
    gcongr
    rcases max_choice (matrixPush φ y S) (matrixPush φ y T) with H | H <;> rw [H]
    exacts [le_max_left .., le_max_right ..]
  const T y hy := logEqZero_9 h y T hy

end ArithmeticProofFramework.PointImpl
