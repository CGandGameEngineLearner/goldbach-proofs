import Mathlib.Order.Filter.Basic

/- Ported from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0)
   Original file: lean/OAI/NumberTheory/BSD/RADCOM/DepChoice.lean
   Original module: OAI.NumberTheory.BSD.RADCOM.DepChoice -/
section
namespace Filter.Eventually

variable {α : Type*} {β : α → Sort*} {p : ∀ i, β i → Prop} {l : Filter α}

 
theorem depChoice' (b : ∀ i, β i) (h : ∀ᶠ i in l, ∃ x, p i x) :
    ∃ f : ∀ i, β i, ∀ᶠ i in l, p i (f i) := by
  classical
  refine ⟨fun i => if e : ∃ x, p i x then e.choose else b i, ?_⟩
  filter_upwards [h] with i hi
  rw [dite_eq_left hi]
  exact hi.choose_spec

 
theorem depChoice [∀ i, Nonempty (β i)] (h : ∀ᶠ i in l, ∃ x, p i x) :
    ∃ f : ∀ i, β i, ∀ᶠ i in l, p i (f i) :=
  h.depChoice' (fun _ => Classical.ofNonempty)

end Filter.Eventually
