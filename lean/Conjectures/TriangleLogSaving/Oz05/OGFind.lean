import Conjectures.TriangleLogSaving.Oz05.OGProto

namespace OZG
open Finset

def touches (b : ℕ) (l : List ℕ) :=
  ∀ i ∈ l, ∀ j ∈ l, touch (onRow b i) (onRow b j) = true

private lemma restrict_to {i b : ℕ} {l c : List ℕ}
    (pw : (i::l).Pairwise (· < ·)) (mt : touches b (i::l))
    (hc : ∀ j ∈ l, j ∈ c) : ∀ j ∈ l, j ∈ next b i c := by
  intro j hj
  refine List.mem_filter.mpr ⟨hc _ hj,?_⟩
  rw [Bool.and_eq_true]
  constructor
  · exact decide_eq_true (List.pairwise_cons.mp pw |>.1 _ hj)
  · exact mt i (by simp) j (List.mem_cons_of_mem _ hj)

private lemma visit_hits (b : ℕ) (test : List ℕ → Bool) (n : ℕ) (l s c : List ℕ)
    (pw : l.Pairwise (· < ·)) (mt : touches b l) (sub : ∀ i ∈ l, i ∈ c)
    (yes : test s = true) (ok : visit b test n s c = true) :
    test (l.reverse ++ s) = true := by
  induction n generalizing l s c with
  | zero =>
    rw [visit,List.isEmpty_iff] at ok
    cases l with
    | nil => exact yes
    | cons i l =>
      have := sub i (by simp)
      simp [ok] at this
  | succ n ih =>
    cases l with
    | nil => exact yes
    | cons i l =>
      rw [visit] at ok
      have h := List.all_eq_true.mp ok i (sub i (by simp))
      rw [Bool.and_eq_true] at h
      obtain ⟨hi,hr⟩ := h
      have sub' := restrict_to pw mt (c := c) fun j hj => sub _ (List.mem_cons_of_mem _ hj)
      have nextmt : touches b l := fun x hx y hy =>
        mt x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)
      simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using
        ih l (i::s) _ (List.pairwise_cons.mp pw).2 nextmt sub' hi hr

theorem cover_test {b : ℕ} {test : List ℕ → Bool}
    (root : ∀ i < 183, rootTest b test i = true)
    (S : Finset ℕ) (bound : ∀ i ∈ S, i < 183) (hn : S.Nonempty)
    (ht : ∀ i ∈ S, ∀ j ∈ S, touch (onRow b i) (onRow b j) = true) :
    ∃ s : List ℕ, s.Nodup ∧ (∀ i, i ∈ s ↔ i ∈ S) ∧ test s = true := by
  let l := S.sort (· ≤ ·)
  have ml : ∀ i, i ∈ l ↔ i ∈ S := fun _ => mem_sort _
  have mt : touches b l := fun i hi j hj => ht i ((ml i).mp hi) j ((ml j).mp hj)
  have pw : l.Pairwise (· < ·) := S.sortedLT_sort.pairwise
  have nd : l.Nodup := S.sort_nodup _
  refine ⟨l.reverse,List.nodup_reverse.mpr nd,fun i => List.mem_reverse.trans (ml i),?_⟩
  clear nd
  revert ml mt pw
  cases l with
  | nil =>
    intro ml _ _
    obtain ⟨j,hj⟩ := hn
    have := (ml _).mpr hj
    simp at this
  | cons i t =>
    intro ml mt pw
    have hi := bound i ((ml i).mp (by simp))
    have sub := restrict_to pw mt (c := List.range 183) fun j hj =>
      List.mem_range.mpr (bound j ((ml j).mp (List.mem_cons_of_mem _ hj)))
    have mt' : touches b t := fun x hx y hy =>
      mt x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)
    have h := root i hi
    rw [rootTest,Bool.and_eq_true] at h
    obtain ⟨a,v⟩ := h
    rw [List.reverse_cons]
    exact visit_hits b test 10 t [i] _ (List.pairwise_cons.mp pw).2 mt' sub a v

end OZG
