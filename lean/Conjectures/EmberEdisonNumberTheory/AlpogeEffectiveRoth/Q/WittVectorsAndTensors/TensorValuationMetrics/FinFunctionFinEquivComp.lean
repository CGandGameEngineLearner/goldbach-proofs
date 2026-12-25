module
public import Mathlib.Computability.TuringMachine.Computable
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.List.Sort
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Data.Nat.Count
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Tactic.FunProp
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Size
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.Q.WittVectorsAndTensors.TensorValuationMetrics.ZMod
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Real.Basic

@[expose] public section

set_option linter.unusedSectionVars false
namespace Comp
open Finset Classical
open W (F)

noncomputable def adjoinEqTop (p : Prop) : F := if p then 1 else 0
lemma indepInProof_5 (a : F) : adjoinEqTop (a = 1) = a := by
  have : ∀ a : F, a ≠ 1 → 0 = a := by decide
  unfold adjoinEqTop; split_ifs with h
  exacts [h.symm, this a h]

def CompCondition {ι : Type} (f : (ι → F) → F) : Prop := ∃ i φ, ∀ x, f x = (φ : F → F) (x i)

variable {ι κ : Type} {s s' : ℕ} {Φ Ψ : (ι → F) → F}
lemma CompCondition.existsArithmeticAbelianHeights (i : ι) : CompCondition fun x => x i := ⟨i, id, fun _ => rfl⟩
lemma CompCondition.const [Nonempty ι] (c : F) : CompCondition fun _ : ι → F => c := ⟨Classical.arbitrary ι, fun _ => c, fun _ => rfl⟩
lemma CompCondition.map (h : CompCondition Φ) (ψ : F → F) : CompCondition fun x => ψ (Φ x) :=
  let ⟨i, φ, e⟩ := h; ⟨i, ψ ∘ φ, fun x => congrArg ψ (e x)⟩
lemma CompCondition.supportEqAlgebraMap (h : CompCondition Φ) (r : ι → κ) : CompCondition fun x : κ → F => Φ fun i => x (r i) :=
  let ⟨i, φ, e⟩ := h; ⟨r i, φ, fun _ => e _⟩
lemma CompCondition.diteTrueDiteFalseGt {p : Prop} {dp : Decidable p} {f : p → (ι → F) → F} {g : ¬ p → (ι → F) → F} (hf : ∀ h, CompCondition (f h))
    (hg : ∀ h, CompCondition (g h)) : CompCondition fun x => if h : p then f h x else g h x := by
  by_cases h : p <;> simp only [h, dite_true, dite_false]
  exacts [hf _, hg _]

def normedFieldEqNorm {n : ℕ} (a : Fin n → F) : ℕ := finFunctionFinEquiv (m := 2) a
lemma powStrictBound {n} (a : Fin n → F) : normedFieldEqNorm a < 2 ^ n := Fin.is_lt _
lemma sumIdentity {n} (a : Fin n → F) : normedFieldEqNorm a = ∑ i, (a i).val * 2 ^ (i : ℕ) := rfl
lemma injectiveInProof {n} : Function.Injective (normedFieldEqNorm (n := n)) := fun _ _ h => finFunctionFinEquiv.injective (Fin.ext h)

end Comp
