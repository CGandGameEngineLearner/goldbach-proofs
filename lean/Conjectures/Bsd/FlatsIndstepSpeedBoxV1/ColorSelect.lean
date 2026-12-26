import Conjectures.Bsd.FlatsIndstepSpeedBoxV1.Orders

/- Shared selector circuit for a finite palette. Compute the index once, then
   use one equality test and one bus multiplexer per color. -/
noncomputable section
namespace Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Box.Data
open scoped Classical
variable {c : Scale} (g : Data c)

lemma Color.select {X Y : Type} [Bus X] [Bus Y] [Finite (Bus.Pin Y)]
    {a : X → g.Color} {b : g.Color → X → Y} {k l : ℕ}
    (h : Gates a k) (t : ∀ i, Gates (b i) l) :
    Gates (fun x => b (a x) x)
      (k + Nat.card g.Color * (l + 2 * width g.Color + 4 * width Y)) := by
  rcases isEmpty_or_nonempty X with hempty | ⟨⟨x₀⟩⟩
  · apply Makes.free
    intro f _
    exact .inr ⟨false, funext fun x => isEmptyElim x⟩
  let D := (Deck.own X).add a
  let y := b (a x₀) x₀
  let rate := l + 2 * width g.Color + 4 * width Y
  have run (s : Finset g.Color) :
      Cost D (fun x => if a x ∈ s then b (a x) x else y) (s.card * rate) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, ite_false, Finset.card_empty, zero_mul]
      exact Cost.const D y
    | @insert i s hi ih =>
      have eq := ((Cost.last (Deck.own X) a).pair (Cost.const D i)).map Gates.eq_pin
      refine ((eq.itePin ((t i).weaken a) ih).congr ?_).le ?_
      · intro x
        by_cases he : a x = i <;> simp [he]
      · rw [Finset.card_insert_of_notMem hi, add_mul, one_mul]
        unfold rate
        omega
  apply h.bind
  simpa only [Finset.mem_univ, ite_true, Finset.card_univ, Nat.card_eq_fintype_card]
    using run Finset.univ

end Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Box.Data
