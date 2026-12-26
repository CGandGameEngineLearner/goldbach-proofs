import Conjectures.TriangleLogSaving.Os02.Conflicts

namespace OS02
open Finset
open scoped Classical

namespace Push

/- Traverse the sublists of A. Once a branch contains every test of
   a forbidden group, it cannot be the set of hits of the current row. -/
def scan (bad : List (List Trial)) (m n : ℕ) : List Trial → List Trial → Bool
  | [], v =>
    let S := v.toFinset
    decide ((T ∩ S).card + (W ∩ S).card ≤ m ∧ (T' ∩ S).card + (W' ∩ S).card ≤ n)
  | t :: ts, v =>
    scan bad m n ts v &&
    ((bad.any fun g => g.all (fun u => (t :: v).contains u)) || scan bad m n ts (t :: v))

private lemma all_sub : W ⊆ T ∧ T' ⊆ T ∧ W' ⊆ T := by decide +kernel

private lemma sound {C : Finset ℕ} {m n : ℕ} {bad : List (List Trial)}
    (forbidden : ∀ g ∈ bad, (∀ u ∈ g, hit C u) → False)
    (ts v : List Trial) (pass : scan bad m n ts v = true)
    (known : ∀ u ∈ v, hit C u)
    (left : ∀ u ∈ T, hit C u → u ∈ ts ∨ u ∈ v) :
    (T.filter (hit C)).card + (W.filter (hit C)).card ≤ m ∧
    (T'.filter (hit C)).card + (W'.filter (hit C)).card ≤ n := by
  induction ts generalizing v with
  | nil =>
    have subset {U : Finset Trial} (sub : U ⊆ T) :
        (U.filter (hit C)).card ≤ (U ∩ v.toFinset).card := by
      apply card_le_card
      intro u hu
      obtain ⟨a,b⟩ := mem_filter.mp hu
      exact mem_inter.mpr ⟨a,List.mem_toFinset.mpr ((left u (sub a) b).resolve_left
        (List.not_mem_nil))⟩
    rw [scan] at pass
    have q := of_decide_eq_true pass
    obtain ⟨a,b,c⟩ := all_sub
    exact ⟨(Nat.add_le_add (subset (Finset.Subset.refl T)) (subset a)).trans q.1,
      (Nat.add_le_add (subset b) (subset c)).trans q.2⟩
  | cons t ts ih =>
    rw [scan,Bool.and_eq_true,Bool.or_eq_true] at pass
    by_cases h : hit C t
    · have known' : ∀ u ∈ t :: v, hit C u := by
        intro u hu
        rcases List.mem_cons.mp hu with rfl|hu
        · exact h
        · exact known u hu
      rcases pass.2 with denied|good
      · obtain ⟨g,hg,all⟩ := List.any_eq_true.mp denied
        exact False.elim (forbidden g hg fun u hu =>
          known' u (List.contains_iff_mem.mp (List.all_eq_true.mp all u hu)))
      · refine ih (t :: v) good known' ?_
        intro u hu hitu
        rcases left u hu hitu with a|a
        · rcases List.mem_cons.mp a with rfl|a
          · exact Or.inr List.mem_cons_self
          · exact Or.inl a
        · exact Or.inr (List.mem_cons_of_mem t a)
    · refine ih v pass.1 known ?_
      intro u hu hitu
      exact (left u hu hitu).imp_left fun a =>
        (List.mem_cons.mp a).resolve_left (fun e : u = t => h (e ▸ hitu))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private lemma bare_bound : scan ordinary 3 4 A [] = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private lemma parity_bound : scan (ordinary ++ parity) 2 2 A [] = true := by
  decide +kernel

end Push

open Push in
theorem caps {C : Finset ℕ} (s : small C) (f : free (insert C B)) :
    (T.filter (hit C)).card + (W.filter (hit C)).card ≤ (if ok C then 2 else 3) ∧
    (T'.filter (hit C)).card + (W'.filter (hit C)).card ≤ (if ok C then 2 else 4) := by
  have left : ∀ u ∈ T, hit C u → u ∈ A ∨ u ∈ ([] : List Trial) :=
    fun _ hu _ => Or.inl (List.mem_toFinset.mp hu)
  by_cases u : ok C
  · simp only [ite_eq_left u]
    refine sound ?_ A [] parity_bound (by simp) left
    intro g hg
    rcases List.mem_append.mp hg with a|a
    · exact ordinary_free s f g a
    · exact parity_free s f u g a
  · simp only [ite_eq_right u]
    exact sound (ordinary_free s f) A [] bare_bound (by simp) left

end OS02
