import Mathlib.Computability.RE

namespace Conjectures.CenterManuscripts.PlaneHighAux

variable {α : Type} [Primcodable α]

theorem searchBoth (base : α → Bool) (yes no : α × ℕ → Bool) (p : α → Prop)
    (hb : Computable base) (hy : Computable yes) (hn : Computable no)
    (hbase : ∀ a, p a → base a = true)
    (hySpec : ∀ a, base a = true → ((∃ i, yes (a, i) = true) ↔ p a))
    (hnSpec : ∀ a, base a = true → ((∃ i, no (a, i) = true) ↔ ¬ p a)) :
    ∃ f : α → Bool, Computable f ∧ ∀ a, (f a = true ↔ p a) := by
  let stop : α × ℕ → Bool :=
    fun u => cond (base u.1) (yes u || no u) true
  have hc : Computable stop :=
    (hb.comp Computable.fst).cond (Primrec.or.to_comp.comp hy hn) (Computable.const true)
  have hp : ComputablePred (fun u : α × ℕ => stop (u.1, u.2) = true) :=
    ComputablePred.computable_iff.mpr ⟨stop, hc, rfl⟩
  have ht : ∀ a, ∃ i, stop (a, i) = true := by
    intro a
    cases h : base a with
    | false => exact ⟨0, by simp [stop, h]⟩
    | true =>
      by_cases hpa : p a
      · obtain ⟨i, hi⟩ := (hySpec a h).mpr hpa
        exact ⟨i, by simp [stop, h, hi]⟩
      · obtain ⟨i, hi⟩ := (hnSpec a h).mpr hpa
        exact ⟨i, by simp [stop, h, hi]⟩
  let time := fun a => Nat.find (ht a)
  have htime : Computable time :=
    Computable.find (P := fun a i => stop (a, i) = true) hp ht
  refine ⟨fun a => cond (base a) (yes (a, time a)) false,
    hb.cond (hy.comp (Computable.id.pair htime)) (Computable.const false), ?_⟩
  intro a
  cases h : base a with
  | false =>
    have hnp : ¬p a := fun hpa => by simpa [h] using hbase a hpa
    simp [h, hnp]
  | true =>
    simp only [h, Bool.cond_true]
    refine ⟨fun hi => (hySpec a h).mp ⟨_, hi⟩, fun hpa => ?_⟩
    have hi : stop (a, time a) = true := Nat.find_spec (ht a)
    simp only [stop, h, Bool.cond_true, Bool.or_eq_true] at hi
    exact hi.resolve_right fun hno => (hnSpec a h).mp ⟨_, hno⟩ hpa

end Conjectures.CenterManuscripts.PlaneHighAux
