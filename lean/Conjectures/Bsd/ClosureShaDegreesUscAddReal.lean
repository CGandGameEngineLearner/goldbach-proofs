import Mathlib
import Conjectures.Bsd.ClosureShaSeed01

theorem Conjectures.Bsd.ClosureShaDegreesUscAddReal : (∀ {V : Type} {wt : V → ℝ} {X : Type*} [TopologicalSpace X] {d : X → WithBot ℝ} (hd : ∀ r : ℝ, IsClosed {x | ↑r ≤ d x}) {f : X → ℝ} (hf : Continuous f) (r : ℝ), IsClosed {x | ↑r ≤ d x + ↑(f x)}) := by
  intro _ _ X _ d hd f hf r
  apply isOpen_compl_iff.mp
  refine isOpen_iff_forall_mem_open.mpr ?_
  intro x hx
  have lt := lt_of_not_ge (show ¬ (r : WithBot ℝ) ≤ d x + ↑(f x) from hx)
  obtain ⟨a,u,v⟩ : ∃ a : ℝ,d x < ↑a ∧ a + f x < r := by
    cases e : d x using WithBot.recBotCoe with
    | bot => exact ⟨r-f x-1, WithBot.bot_lt_coe _, by linarith⟩
    | coe b =>
      rw [e, ← WithBot.coe_add, WithBot.coe_lt_coe] at lt
      exact ⟨(b+r-f x)/2, WithBot.coe_lt_coe.mpr (by linarith), by linarith⟩
  refine ⟨_,?_,(hd a).isOpen_compl.inter (isOpen_lt ((continuous_const (y:=a)).add hf) (continuous_const (y:=r))),?_⟩
  · intro y hy
    have h : d y < ↑a := lt_of_not_ge hy.1
    have e : a + f y < r := hy.2
    change ¬ (r : WithBot ℝ) ≤ d y + ↑(f y)
    apply not_le.mpr
    apply (WithBot.add_lt_add_right (show (↑(f y) : WithBot ℝ) ≠ ⊥ from WithBot.coe_ne_bot) h).trans
    rwa [← WithBot.coe_add,WithBot.coe_lt_coe]
  exact ⟨u.not_ge,v⟩
