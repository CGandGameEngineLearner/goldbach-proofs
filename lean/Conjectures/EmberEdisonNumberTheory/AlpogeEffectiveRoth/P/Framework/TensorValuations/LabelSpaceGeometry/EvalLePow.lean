module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.TensorValuations.LabelSpaceGeometry.TensorValuationSpec
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.TensorValuations.LabelSpaceGeometry.SubProtected
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.TensorValuations.LabelSpaceGeometry.ComapComapSubmoduleInlToRightData

@[expose] public section

open Finset Filter Topology

namespace ArithmeticProofFramework

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

theorem IsRationalTensorRestriction.expBound_12 [Nonempty V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h0 : T ≠ 0)
    (h : ∀ F : TensorValuation V, F.val (labelledTensor S id) ≤ F.val (labelledTensor T id)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∃ J : ℕ, (J : ℝ) ≤ Real.exp (η * n) ∧
      IsRationalTensorRestriction (tensorPower n S) (tensorKroneckerProduct (equalityTensor (A := Fin J) univ) (tensorPower n T)) :=
  SpaceAnalyticAtCondition.expBound_57 h0 h hη

namespace TensorValuation
variable {P : Type} (F : TensorValuation P)

theorem comapSubmoduleIdentity_31 {Z Ω : Type} [Fintype Ω] (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (σ : Ω → Z → P) :
    ∃ G : TensorValuation (P ⊕ Z), G.comapSubmodule Sum.inl = F ∧
      ∀ x : LabelledTensor (P ⊕ Z), G.val x ≤ ∑ ω, w ω * (F.comapSubmodule (Sum.elim id (σ ω))).val x := by
  rcases isEmpty_or_nonempty P with hP | hP
  exacts [SpaceAnalyticAtCondition.comapSubmoduleIdentity_32 F σ hw1, SpaceAnalyticAtCondition.comapSubmoduleIdentity_44 F σ hw hw1]

theorem evalLePow (T : (∀ v, X v) → ℚ) (y y' m : V → P) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (h : ∀ v, F.d (y v) (m v) = r * F.d (y v) (y' v) ∧ F.d (m v) (y' v) = (1 - r) * F.d (y v) (y' v)) :
    F.val (labelledTensor T m) ≤ (1 - r) * F.val (labelledTensor T y) + r * F.val (labelledTensor T y') := by
  obtain ⟨G, hG, hle⟩ := F.comapSubmoduleIdentity_31 (Z := V) (fun b : Bool => cond b r (1 - r))
    (fun b => by cases b <;> simp [hr.1, hr.2]) (by simp) fun b => cond b y' y
  have elimPos : ∀ p q, G.d (.inl p) (.inl q) = F.d p q := fun p q => by rw [← hG, comapSubmoduleIdentity_4]
  have hd : ∀ a b, G.d a b ≤ r * F.d (Sum.elim id y' a) (Sum.elim id y' b) +
      (1 - r) * F.d (Sum.elim id y a) (Sum.elim id y b) := fun a b => by
    have := div_le_div_of_nonneg_right (hle (labelledTensor (equalityTensor (A := Bool) univ) ![a, b])) (Real.log_nonneg one_le_two)
    rw [Fintype.sum_bool, add_div, mul_div_assoc, mul_div_assoc] at this
    rw [← F.comapSubmoduleIdentity_4, ← F.comapSubmoduleIdentity_4]
    exact this
  have hz : ∀ v, G.d (.inr v) (.inl (m v)) = 0 := fun v => by
    have h₁ : G.d (.inl (y v)) (.inr v) ≤ r * F.d (y v) (y' v) := by simpa [F.valueEqZero_35] using hd (.inl (y v)) (.inr v)
    have h₂ : G.d (.inr v) (.inl (y' v)) ≤ (1 - r) * F.d (y v) (y' v) := by
      simpa [F.valueEqZero_35] using hd (.inr v) (.inl (y' v))
    have triImpl := G.addBound_12 (.inl (y v)) (.inr v) (.inl (y' v))
    rw [elimPos] at triImpl
    have cn := G.distBound_5 (x := .inl (y v)) (v := .inl (y' v)) (c := .inr v) hr (by rw [elimPos]; linarith)
      (by rw [elimPos]; linarith) (.inl (m v))
    rw [elimPos, elimPos, elimPos, (h v).1, F.orCommEq (y' v), (h v).2] at cn
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _))
  have homogeneousComponentMemMove := G.logBound_48 T Sum.inr (Sum.inl ∘ m) (fun _ => univ) fun _ _ _ => mem_univ _
  have hvalImpl := hle (labelledTensor T Sum.inr)
  rw [Fintype.sum_bool] at hvalImpl
  simp only [Function.comp, hz, mul_zero, sum_const_zero, add_zero] at homogeneousComponentMemMove
  calc F.val (labelledTensor T m) = G.val (labelledTensor T (Sum.inl ∘ m)) := by rw [← hG]; rfl
    _ ≤ G.val (labelledTensor T Sum.inr) := homogeneousComponentMemMove
    _ ≤ r * F.val (labelledTensor T y') + (1 - r) * F.val (labelledTensor T y) := hvalImpl
    _ = _ := add_comm ..

end TensorValuation

end ArithmeticProofFramework
