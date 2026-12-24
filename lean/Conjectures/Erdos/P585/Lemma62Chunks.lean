import Mathlib
import Conjectures.Erdos.P585.K44
import Conjectures.Erdos.P585.Spec
import Conjectures.Erdos.P585.ProbFoundations
import Conjectures.Erdos.P585.Lemma62Base

/-!
# Section 6 Lemma 6.2 Helpers: Orbit Chunking and Optional Cuts

Splits permutation orbits and segments into pairwise disjoint chunks of size in `[L, 2L)`
(`chunkList`, `chunkNonForced`, `perm_chunks_of_forced`) and proves simultaneous optional-cut
selection (`exists_optional_cuts`) via independent exponential Markov bound (6.4).
-/

namespace Conjectures.Erdos.P585

open scoped BigOperators

/-! ## Section 1: Permutation Orbit Chunking and Window-Hit Invariant -/

/-- Partition a list into contiguous chunks of lengths in `[L, 2 * L)` (or `[]` if `< L`). -/
def chunkList {α : Type*} (L : ℕ) (hL : 1 ≤ L) (xs : List α) : List (List α) :=
  if _h1 : xs.length < L then []
  else if _h2 : xs.length < 2 * L then [xs]
  else xs.take L :: chunkList L hL (xs.drop L)
termination_by xs.length
decreasing_by
  simp only [List.length_drop]
  omega

lemma chunkList_length_bounds {α : Type*} (L : ℕ) (hL : 1 ≤ L) :
    ∀ (xs : List α) (C : List α), C ∈ chunkList L hL xs → L ≤ C.length ∧ C.length < 2 * L := by
  have hmain : ∀ (n : ℕ) (xs : List α), xs.length = n →
      ∀ C ∈ chunkList L hL xs, L ≤ C.length ∧ C.length < 2 * L := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro xs hn C hC
      rw [chunkList] at hC
      split_ifs at hC with h1 h2
      · simp at hC
      · simp only [List.mem_singleton] at hC
        subst hC; omega
      · simp only [List.mem_cons] at hC
        rcases hC with rfl | hmem
        · simp only [List.length_take]; omega
        · exact ih (xs.drop L).length (by simp only [List.length_drop]; omega) (xs.drop L) rfl C hmem
  intro xs C hC
  exact hmain xs.length xs rfl C hC

lemma chunkList_flatten_sublist {α : Type*} (L : ℕ) (hL : 1 ≤ L) :
    ∀ xs : List α, List.Sublist (chunkList L hL xs).flatten xs := by
  have hmain : ∀ (n : ℕ) (xs : List α), xs.length = n →
      List.Sublist (chunkList L hL xs).flatten xs := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro xs hn
      rw [chunkList]
      split_ifs with h1 h2
      · exact List.nil_sublist xs
      · simp
      · rw [List.flatten_cons]
        have hsub := ih (xs.drop L).length (by simp only [List.length_drop]; omega) (xs.drop L) rfl
        have hcat : xs.take L ++ xs.drop L = xs := List.take_append_drop L xs
        simpa only [hcat] using List.Sublist.append (List.Sublist.refl (xs.take L)) hsub
  intro xs
  exact hmain xs.length xs rfl

lemma chunkList_head_take {α : Type*} (L : ℕ) (hL : 1 ≤ L) {xs : List α} (h2L : 2 * L ≤ xs.length) :
    xs.take L ∈ chunkList L hL xs := by
  rw [chunkList]
  have h1 : ¬ xs.length < L := by omega
  have h2 : ¬ xs.length < 2 * L := by omega
  simp [h1, h2]

/-- Window-hit lemma for `chunkList`: if every chunk contains an element of `Cut`, then from
any index `i < xs.length` (with `L ≤ xs.length`), either `xs.length - i < 2 * L` or some
index `j ∈ [i, i + 4 * L)` has `xs[j] ∈ Cut`. -/
lemma chunkList_next_hit {α : Type*} [DecidableEq α] (L : ℕ) (hL : 1 ≤ L) (Cut : Finset α) :
    ∀ (xs : List α), L ≤ xs.length →
      (∀ C ∈ chunkList L hL xs, ∃ y ∈ C, y ∈ Cut) →
      ∀ (i : ℕ), i < xs.length →
        xs.length - i < 2 * L ∨
        ∃ (j : ℕ) (hj : j < xs.length), i ≤ j ∧ j - i < 4 * L ∧ xs[j] ∈ Cut := by
  have hmain : ∀ (n : ℕ) (xs : List α), xs.length = n →
      L ≤ xs.length →
      (∀ C ∈ chunkList L hL xs, ∃ y ∈ C, y ∈ Cut) →
      ∀ (i : ℕ), i < xs.length →
        xs.length - i < 2 * L ∨
        ∃ (j : ℕ) (hj : j < xs.length), i ≤ j ∧ j - i < 4 * L ∧ xs[j] ∈ Cut := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro xs hn hlen hcut i hi
      by_cases h2L : xs.length < 2 * L
      · left; omega
      · have hchunks : chunkList L hL xs = xs.take L :: chunkList L hL (xs.drop L) := by
          rw [chunkList]
          have h1 : ¬ xs.length < L := by omega
          simp [h1, h2L]
        have hdrop_len : L ≤ (xs.drop L).length := by simp only [List.length_drop]; omega
        by_cases hiL : i < L
        · have hhead_mem :
              (if (xs.drop L).length < 2 * L then xs.drop L else (xs.drop L).take L) ∈
                chunkList L hL (xs.drop L) := by
            rw [chunkList]
            have h1 : ¬ (xs.drop L).length < L := by omega
            simp only [h1, ↓reduceDIte]
            split_ifs <;> simp
          have hhead_in : (if (xs.drop L).length < 2 * L then xs.drop L else (xs.drop L).take L) ∈
              chunkList L hL xs := by
            rw [hchunks]
            exact List.mem_cons_of_mem _ hhead_mem
          rcases hcut _ hhead_in with ⟨y, hyC, hyCut⟩
          rcases List.mem_iff_getElem.mp hyC with ⟨r, hr, rfl⟩
          have hr_lt_2L : r < 2 * L := by
            split_ifs at hr with hlt
            · omega
            · simp only [List.length_take] at hr; omega
          have hj_lt : L + r < xs.length := by
            split_ifs at hr with hlt
            · simp only [List.length_drop] at hr; omega
            · simp only [List.length_take, List.length_drop] at hr; omega
          have hget : xs[L + r] =
              (if (xs.drop L).length < 2 * L then xs.drop L else (xs.drop L).take L)[r] := by
            split_ifs with hlt
            · simp [List.getElem_drop]
            · simp [List.getElem_take, List.getElem_drop]
          right
          exact ⟨L + r, hj_lt, by omega, by omega, by rwa [hget]⟩
        · have hcut_drop : ∀ C ∈ chunkList L hL (xs.drop L), ∃ y ∈ C, y ∈ Cut := by
            intro C hC
            exact hcut C (by rw [hchunks]; exact List.mem_cons_of_mem _ hC)
          have hih := ih (xs.drop L).length (by simp only [List.length_drop]; omega)
            (xs.drop L) rfl hdrop_len hcut_drop (i - L) (by simp only [List.length_drop]; omega)
          rcases hih with hnear | ⟨j', hj', hle', hdiff', hjCut⟩
          · left; simp only [List.length_drop] at hnear; omega
          · right
            have hj_lt : L + j' < xs.length := by simp only [List.length_drop] at hj'; omega
            refine ⟨L + j', hj_lt, by omega, by omega, ?_⟩
            simpa [List.getElem_drop] using hjCut
  intro xs
  exact hmain xs.length xs rfl

/-- Recursively split `xs` at elements satisfying `P` and apply `chunkList L` to each non-`P` run. -/
def chunkNonForced {α : Type*} (L : ℕ) (hL : 1 ≤ L) (P : α → Bool) : List α → List (List α)
  | [] => []
  | x :: xs =>
    if _hP : P x = true then chunkNonForced L hL P xs
    else
      let run := (x :: xs).takeWhile (fun y => !P y)
      let rem := (x :: xs).dropWhile (fun y => !P y)
      chunkList L hL run ++ chunkNonForced L hL P rem
termination_by xs => xs.length
decreasing_by
  · simp
  · have hfalse : P x = false := Bool.eq_false_iff.mpr _hP
    have hsplit : (x :: xs).takeWhile (fun y => !P y) ++
        (x :: xs).dropWhile (fun y => !P y) = x :: xs :=
      List.takeWhile_append_dropWhile
    have hlen_eq : ((x :: xs).takeWhile (fun y => !P y)).length +
        ((x :: xs).dropWhile (fun y => !P y)).length = (x :: xs).length := by
      rw [← List.length_append, hsplit]
    have hrun_pos : 0 < ((x :: xs).takeWhile (fun y => !P y)).length := by
      rw [List.takeWhile_cons]
      simp [hfalse]
    omega

lemma chunkNonForced_length_bounds {α : Type*} (L : ℕ) (hL : 1 ≤ L) (P : α → Bool) :
    ∀ (xs C : List α), C ∈ chunkNonForced L hL P xs → L ≤ C.length ∧ C.length < 2 * L := by
  have hmain : ∀ (n : ℕ) (xs : List α), xs.length = n →
      ∀ C ∈ chunkNonForced L hL P xs, L ≤ C.length ∧ C.length < 2 * L := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro xs hn C hC
      cases xs with
      | nil => simp [chunkNonForced] at hC
      | cons x xs =>
        rw [chunkNonForced] at hC
        split_ifs at hC with hP
        · exact ih xs.length (by simp at hn; omega) xs rfl C hC
        · simp only [List.mem_append] at hC
          rcases hC with h1 | h2
          · exact chunkList_length_bounds L hL _ C h1
          · have hfalse : P x = false := Bool.eq_false_iff.mpr hP
            have hsplit : (x :: xs).takeWhile (fun y => !P y) ++
                (x :: xs).dropWhile (fun y => !P y) = x :: xs := List.takeWhile_append_dropWhile
            have hlen_eq : ((x :: xs).takeWhile (fun y => !P y)).length +
                ((x :: xs).dropWhile (fun y => !P y)).length = (x :: xs).length := by
              rw [← List.length_append, hsplit]
            have hrun_pos : 0 < ((x :: xs).takeWhile (fun y => !P y)).length := by
              rw [List.takeWhile_cons]; simp [hfalse]
            exact ih ((x :: xs).dropWhile (fun y => !P y)).length (by omega) _ rfl C h2
  intro xs C hC
  exact hmain xs.length xs rfl C hC

lemma chunkNonForced_flatten_sublist {α : Type*} (L : ℕ) (hL : 1 ≤ L) (P : α → Bool) :
    ∀ xs : List α, List.Sublist (chunkNonForced L hL P xs).flatten xs := by
  have hmain : ∀ (n : ℕ) (xs : List α), xs.length = n →
      List.Sublist (chunkNonForced L hL P xs).flatten xs := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro xs hn
      cases xs with
      | nil => simp [chunkNonForced]
      | cons x xs =>
        rw [chunkNonForced]
        split_ifs with hP
        · exact (ih xs.length (by simp at hn; omega) xs rfl).trans (List.sublist_cons_self x xs)
        · rw [List.flatten_append]
          have hfalse : P x = false := Bool.eq_false_iff.mpr hP
          have hsplit : (x :: xs).takeWhile (fun y => !P y) ++
              (x :: xs).dropWhile (fun y => !P y) = x :: xs := List.takeWhile_append_dropWhile
          have hlen_eq : ((x :: xs).takeWhile (fun y => !P y)).length +
              ((x :: xs).dropWhile (fun y => !P y)).length = (x :: xs).length := by
            rw [← List.length_append, hsplit]
          have hrun_pos : 0 < ((x :: xs).takeWhile (fun y => !P y)).length := by
            rw [List.takeWhile_cons]; simp [hfalse]
          have h1 := chunkList_flatten_sublist L hL ((x :: xs).takeWhile (fun y => !P y))
          have h2 := ih ((x :: xs).dropWhile (fun y => !P y)).length (by omega) _ rfl
          simpa only [hsplit] using List.Sublist.append h1 h2
  intro xs
  exact hmain xs.length xs rfl

lemma chunkNonForced_eq_chunkList_of_all_false {α : Type*} (L : ℕ) (hL : 1 ≤ L) (P : α → Bool)
    {xs : List α} (hall : ∀ x ∈ xs, P x = false) :
    chunkNonForced L hL P xs = chunkList L hL xs := by
  cases xs with
  | nil =>
    rw [chunkNonForced, chunkList]
    have hlt : (0 : ℕ) < L := by omega
    simp [hlt]
  | cons x xs =>
    have hx : P x = false := hall x List.mem_cons_self
    have htw : (x :: xs).takeWhile (fun y => !P y) = x :: xs :=
      List.takeWhile_eq_self_iff.mpr (fun y hy => by simp [hall y hy])
    have hdw : (x :: xs).dropWhile (fun y => !P y) = [] := by
      have hsplit : (x :: xs).takeWhile (fun y => !P y) ++
          (x :: xs).dropWhile (fun y => !P y) = x :: xs := List.takeWhile_append_dropWhile
      rw [htw] at hsplit
      exact List.append_right_eq_self.mp hsplit
    rw [chunkNonForced]
    simp [hx, htw, hdw, chunkNonForced]

private lemma head_dropWhile_eq_false {α : Type*} (q : α → Bool) :
    ∀ (l : List α) (y : α) (rest : List α), l.dropWhile q = y :: rest → q y = false
  | [], _, _, h => by simp at h
  | a :: as, y, rest, h => by
    rw [List.dropWhile_cons] at h
    cases hqa : q a
    · rw [hqa] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases h
      exact hqa
    · rw [hqa] at h
      simp only [↓reduceIte] at h
      exact head_dropWhile_eq_false q as y rest h

/-- Window-hit lemma for `chunkNonForced`: if `Cut` contains all `P`-true elements of `xs` and
at least one element from every chunk of `chunkNonForced L hL P xs`, then from any index `i`,
either `xs.length - i < 2 * L` or some `j ∈ [i, i + 4 * L)` has `xs[j] ∈ Cut`. -/
lemma chunkNonForced_hit {α : Type*} [DecidableEq α] (L : ℕ) (hL : 1 ≤ L) (P : α → Bool)
    (Cut : Finset α) :
    ∀ (xs : List α),
      (∀ x ∈ xs, P x = true → x ∈ Cut) →
      (∀ C ∈ chunkNonForced L hL P xs, ∃ y ∈ C, y ∈ Cut) →
      ∀ (i : ℕ), i < xs.length →
        xs.length - i < 2 * L ∨
        ∃ (j : ℕ) (hj : j < xs.length), i ≤ j ∧ j - i < 4 * L ∧ xs[j] ∈ Cut := by
  have hmain : ∀ (n : ℕ) (xs : List α), xs.length = n →
      (∀ x ∈ xs, P x = true → x ∈ Cut) →
      (∀ C ∈ chunkNonForced L hL P xs, ∃ y ∈ C, y ∈ Cut) →
      ∀ (i : ℕ), i < xs.length →
        xs.length - i < 2 * L ∨
        ∃ (j : ℕ) (hj : j < xs.length), i ≤ j ∧ j - i < 4 * L ∧ xs[j] ∈ Cut := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro xs hn hPcut hCcut i hi
      cases xs with
      | nil => simp at hi
      | cons x xs =>
        by_cases hP : P x = true
        · cases i with
          | zero =>
            right
            exact ⟨0, hi, le_rfl, by omega, hPcut x List.mem_cons_self hP⟩
          | succ i' =>
            have hC' : ∀ C ∈ chunkNonForced L hL P xs, ∃ y ∈ C, y ∈ Cut := by
              intro C hC
              apply hCcut C
              rw [chunkNonForced]; simp [hP, hC]
            have hih := ih xs.length (by simp at hn; omega) xs rfl
              (fun y hy => hPcut y (List.mem_cons_of_mem _ hy)) hC' i' (by simp at hi; omega)
            rcases hih with hnear | ⟨j', hj', hle', hdiff', hjCut⟩
            · left; simp only [List.length_cons]; omega
            · right
              exact ⟨j' + 1, by simp only [List.length_cons]; omega, by omega, by omega,
                by simpa using hjCut⟩
        · have hfalse : P x = false := Bool.eq_false_iff.mpr hP
          let run := (x :: xs).takeWhile (fun y => !P y)
          let rem := (x :: xs).dropWhile (fun y => !P y)
          have hsplit : run ++ rem = x :: xs := List.takeWhile_append_dropWhile
          have hlen_eq : run.length + rem.length = (x :: xs).length := by
            rw [← List.length_append, hsplit]
          have hrun_pos : 0 < run.length := by
            dsimp only [run]; rw [List.takeWhile_cons]; simp [hfalse]
          have hchunks_eq : chunkNonForced L hL P (x :: xs) =
              chunkList L hL run ++ chunkNonForced L hL P rem := by
            rw [chunkNonForced]; simp [hP, run, rem]
          by_cases hirun : i < run.length
          · by_cases hnear_run : run.length - i < 2 * L
            · cases hrem : rem with
              | nil =>
                left
                rw [hrem, List.length_nil] at hlen_eq
                omega
              | cons y rem' =>
                have hy_true : P y = true := by
                  have hhd : (!P y) = false :=
                    head_dropWhile_eq_false (fun z => !P z) (x :: xs) y rem' hrem
                  simpa using hhd
                have hy_mem : y ∈ x :: xs := by
                  rw [← hsplit, hrem]
                  exact List.mem_append_right _ List.mem_cons_self
                have hget_y : (x :: xs)[run.length]'(by rw [← hlen_eq, hrem]; simp) = y := by
                  have h1 : (run ++ rem)[run.length]'(by rw [hrem]; simp) =
                      rem[0]'(by rw [hrem]; simp) := by
                    rw [List.getElem_append_right (le_refl _)]
                    simp
                  have h2 : rem[0]'(by rw [hrem]; simp) = y := by simp [hrem]
                  simpa [hsplit] using h1.trans h2
                right
                refine ⟨run.length, by rw [← hlen_eq, hrem]; simp, by omega, by omega, ?_⟩
                rw [hget_y]
                exact hPcut y hy_mem hy_true
            · have hrun_ge : L ≤ run.length := by omega
              have hrun_cut : ∀ C ∈ chunkList L hL run, ∃ y ∈ C, y ∈ Cut := by
                intro C hC
                exact hCcut C (by rw [hchunks_eq]; exact List.mem_append_left _ hC)
              have hhit := chunkList_next_hit L hL Cut run hrun_ge hrun_cut i hirun
              rcases hhit with hbad | ⟨j, hj, hle, hdiff, hjCut⟩
              · exact (hnear_run hbad).elim
              · right
                have hj_lt : j < (x :: xs).length := by omega
                have hget_j : (x :: xs)[j]'hj_lt = run[j]'hj := by
                  have h1 : (run ++ rem)[j]'(by rw [List.length_append]; omega) = run[j]'hj :=
                    List.getElem_append_left hj
                  simpa [hsplit] using h1
                exact ⟨j, hj_lt, hle, hdiff, by rw [hget_j]; exact hjCut⟩
          · have hrem_cut : ∀ C ∈ chunkNonForced L hL P rem, ∃ y ∈ C, y ∈ Cut := by
              intro C hC
              exact hCcut C (by rw [hchunks_eq]; exact List.mem_append_right _ hC)
            have hrem_P : ∀ y ∈ rem, P y = true → y ∈ Cut := by
              intro y hy
              exact hPcut y (by rw [← hsplit]; exact List.mem_append_right _ hy)
            have hih := ih rem.length (by omega) rem rfl hrem_P hrem_cut (i - run.length) (by omega)
            rcases hih with hnear | ⟨j', hj', hle', hdiff', hjCut⟩
            · left; omega
            · right
              have hj_lt : run.length + j' < (x :: xs).length := by omega
              have hget_j : (x :: xs)[run.length + j']'hj_lt = rem[j']'hj' := by
                have h1 : (run ++ rem)[run.length + j']'(by rw [List.length_append]; omega) = rem[j']'hj' := by
                  rw [List.getElem_append_right (Nat.le_add_right _ _)]
                  simp
                simpa [hsplit] using h1
              exact ⟨run.length + j', hj_lt, by omega, by omega, by rw [hget_j]; exact hjCut⟩
  intro xs
  exact hmain xs.length xs rfl

/-- If `L.flatten.Nodup`, then every `C ∈ L` is `Nodup` and any two distinct `C₁, C₂ ∈ L` are disjoint. -/
private lemma nodup_and_disjoint_of_flatten_nodup {α : Type*} [DecidableEq α] :
    ∀ (L : List (List α)), L.flatten.Nodup →
      (∀ C ∈ L, C.Nodup) ∧
      (∀ C₁ ∈ L, ∀ C₂ ∈ L, C₁.toFinset ≠ C₂.toFinset → Disjoint C₁.toFinset C₂.toFinset) := by
  intro L
  induction L with
  | nil => intro _; exact ⟨by simp, by simp⟩
  | cons A rest ih =>
    intro hnd
    rw [List.flatten_cons, List.nodup_append] at hnd
    rcases hnd with ⟨hA, hrest, hdisj⟩
    rcases ih hrest with ⟨ih_nd, ih_disj⟩
    refine ⟨?_, ?_⟩
    · intro C hC
      rcases List.mem_cons.mp hC with rfl | hC'
      · exact hA
      · exact ih_nd C hC'
    · intro C₁ hC₁ C₂ hC₂ hne
      rcases List.mem_cons.mp hC₁ with rfl | hC₁' <;>
        rcases List.mem_cons.mp hC₂ with rfl | hC₂'
      · exact (hne rfl).elim
      · rw [Finset.disjoint_left]
        intro x hx1 hx2
        exact hdisj x (List.mem_toFinset.mp hx1) x
          (List.mem_flatten.mpr ⟨C₂, hC₂', List.mem_toFinset.mp hx2⟩) rfl
      · rw [Finset.disjoint_left]
        intro x hx1 hx2
        exact hdisj x (List.mem_toFinset.mp hx2) x
          (List.mem_flatten.mpr ⟨C₁, hC₁', List.mem_toFinset.mp hx1⟩) rfl
      · exact ih_disj C₁ hC₁' C₂ hC₂' hne

/-- Permutation chunking theorem: given a finite permutation `σ` and a forced-cut set `Forced`
containing every element on an orbit of length `≤ 4 * L`, there exists a family `Chunks` of
pairwise disjoint subsets of size `≥ L` such that choosing ANY 1 element per chunk yields a cut
set hitting every forward window of length `4 * L`. -/
theorem perm_chunks_of_forced {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (Forced : Finset α) {L : ℕ} (hL : 1 ≤ L)
    (hnoshort : ∀ p : α, ∀ k : ℕ, 0 < k → k ≤ 4 * L → σ^[k] p = p → p ∈ Forced) :
    ∃ (Chunks : Finset (Finset α)),
      (∀ B ∈ Chunks, L ≤ B.card) ∧
      (Chunks : Set (Finset α)).PairwiseDisjoint id ∧
      (∀ choice : (B : {B // B ∈ Chunks}) → {x : α // x ∈ B.1},
        let Cut : Finset α := Forced ∪ Finset.univ.image (fun B => (choice B).1)
        ∀ p : α, ∃ t < 4 * L, σ^[t] p ∈ Cut) := by
  classical
  -- Step 1: Minimal positive period `per p` and orbit `orbitSet p`.
  have hper_ex : ∀ p : α, ∃ k, 0 < k ∧ σ^[k] p = p := by
    intro p
    have hcard : Fintype.card α < Fintype.card (Fin (Fintype.card α + 1)) := by simp
    obtain ⟨i, j, hne, heq⟩ :=
      Fintype.exists_ne_map_eq_of_card_lt (fun r : Fin (Fintype.card α + 1) => σ^[r.1] p) hcard
    have haux : ∀ a b : Fin (Fintype.card α + 1), a.1 < b.1 → σ^[a.1] p = σ^[b.1] p →
        ∃ k, 0 < k ∧ σ^[k] p = p := by
      intro a b hlt hab
      refine ⟨b.1 - a.1, by omega, ?_⟩
      have hsplit : a.1 + (b.1 - a.1) = b.1 := by omega
      have h1 : σ^[a.1] (σ^[b.1 - a.1] p) = σ^[a.1] p := by
        rw [← Function.iterate_add_apply, hsplit, hab]
      exact Function.Injective.iterate σ.injective a.1 h1
    rcases lt_trichotomy i.1 j.1 with hlt | heq' | hgt
    · exact haux i j hlt heq
    · exact (hne (Fin.ext heq')).elim
    · exact haux j i hgt heq.symm
  let per : α → ℕ := fun p => Nat.find (hper_ex p)
  have hper_pos : ∀ p, 0 < per p := fun p => (Nat.find_spec (hper_ex p)).1
  have hper_ret : ∀ p, σ^[per p] p = p := fun p => (Nat.find_spec (hper_ex p)).2
  have hper_min : ∀ p k, 0 < k → k < per p → σ^[k] p ≠ p := by
    intro p k hk0 hklt hret
    exact Nat.find_min (hper_ex p) hklt ⟨hk0, hret⟩
  have hiter_mod : ∀ p n, σ^[n] p = σ^[n % per p] p := by
    intro p n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hlt : n < per p
      · rw [Nat.mod_eq_of_lt hlt]
      · have hpos := hper_pos p
        have hstep : σ^[n] p = σ^[n - per p] p := by
          have h1 : n = (n - per p) + per p := by omega
          conv_lhs => rw [h1, Function.iterate_add_apply, hper_ret p]
        rw [hstep, ih (n - per p) (by omega)]
        congr 1
        exact (Nat.mod_eq_sub_mod (by omega)).symm
  have hper_inj : ∀ p t₁ t₂, t₁ < per p → t₂ < per p → σ^[t₁] p = σ^[t₂] p → t₁ = t₂ := by
    intro p t₁ t₂ h1 h2 heq
    by_contra hne
    have haux : ∀ a b, a < b → b < per p → σ^[a] p = σ^[b] p → False := by
      intro a b hab hb heq'
      have hret : σ^[b - a] p = p := by
        have hsplit : a + (b - a) = b := by omega
        have h3 : σ^[a] (σ^[b - a] p) = σ^[a] p := by
          rw [← Function.iterate_add_apply, hsplit, heq']
        exact Function.Injective.iterate σ.injective a h3
      exact hper_min p (b - a) (by omega) (by omega) hret
    rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
    · exact haux t₁ t₂ hlt h2 heq
    · exact hne rfl
    · exact haux t₂ t₁ hgt h1 heq.symm
  let orbitSet : α → Finset α := fun p => (Finset.range (per p)).image (fun t => σ^[t] p)
  have hmem_orbit : ∀ p q, q ∈ orbitSet p ↔ ∃ t : ℕ, σ^[t] p = q := by
    intro p q
    simp only [orbitSet, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨t, _, rfl⟩; exact ⟨t, rfl⟩
    · rintro ⟨t, rfl⟩
      exact ⟨t % per p, Nat.mod_lt t (hper_pos p), (hiter_mod p t).symm⟩
  have horbit_self : ∀ p, p ∈ orbitSet p := fun p => (hmem_orbit p p).mpr ⟨0, rfl⟩
  have horbit_eq : ∀ p q, q ∈ orbitSet p → orbitSet q = orbitSet p := by
    intro p q hq
    rcases (hmem_orbit p q).mp hq with ⟨r, rfl⟩
    ext z
    rw [hmem_orbit, hmem_orbit]
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨t + r, by rw [Function.iterate_add_apply]⟩
    · rintro ⟨t, rfl⟩
      have hpos := hper_pos p
      let r' := r % per p
      have hr' : σ^[r] p = σ^[r'] p := hiter_mod p r
      have hback : σ^[per p - r'] (σ^[r] p) = p := by
        rw [hr', ← Function.iterate_add_apply]
        have hsum : per p - r' + r' = per p := by
          have := Nat.mod_lt r hpos; omega
        rw [hsum, hper_ret p]
      exact ⟨t + (per p - r'), by rw [Function.iterate_add_apply, hback]⟩
  -- Step 2: Pick a canonical base element for each orbit `O ∈ Orbits` (in `O ∩ Forced` if nonempty).
  let Orbits : Finset (Finset α) := Finset.univ.image orbitSet
  have horbit_disj : ∀ O₁ ∈ Orbits, ∀ O₂ ∈ Orbits, O₁ ≠ O₂ → Disjoint O₁ O₂ := by
    intro O₁ h1 O₂ h2 hne
    rcases Finset.mem_image.mp h1 with ⟨p₁, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨p₂, _, rfl⟩
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    exact hne ((horbit_eq p₁ z hz1).symm.trans (horbit_eq p₂ z hz2))
  let baseOf (O : Finset α) (hO : O ∈ Orbits) : α :=
    if hF : (O ∩ Forced).Nonempty then hF.choose
    else ((Finset.mem_image.mp hO).choose)
  have hbase_mem : ∀ (O : Finset α) (hO : O ∈ Orbits), baseOf O hO ∈ O := by
    intro O hO
    dsimp only [baseOf]
    split_ifs with hF
    · exact (Finset.mem_inter.mp hF.choose_spec).1
    · have hspec : orbitSet (Finset.mem_image.mp hO).choose = O :=
        (Finset.mem_image.mp hO).choose_spec.2
      have hself := horbit_self (Finset.mem_image.mp hO).choose
      rw [hspec] at hself
      exact hself
  have hbase_orbit : ∀ (O : Finset α) (hO : O ∈ Orbits), orbitSet (baseOf O hO) = O := by
    intro O hO
    rcases Finset.mem_image.mp hO with ⟨p, _, rfl⟩
    exact horbit_eq p _ (hbase_mem _ hO)
  -- Step 3: For each orbit `O ∈ Orbits`, build the orbit list `xsOf O` and its chunks `chunksOf O`.
  let P : α → Bool := fun x => decide (x ∈ Forced)
  let xsOf (O : Finset α) (hO : O ∈ Orbits) : List α :=
    List.ofFn (fun r : Fin (per (baseOf O hO)) => σ^[r.1] (baseOf O hO))
  have hxs_nodup : ∀ O hO, (xsOf O hO).Nodup := by
    intro O hO
    rw [List.nodup_ofFn]
    intro r₁ r₂ heq
    exact Fin.ext (hper_inj _ r₁.1 r₂.1 r₁.isLt r₂.isLt heq)
  have hxs_toFinset : ∀ O hO, (xsOf O hO).toFinset = O := by
    intro O hO
    conv_rhs => rw [← hbase_orbit O hO]
    ext z
    simp only [xsOf, orbitSet, List.mem_toFinset, List.mem_ofFn, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨r, rfl⟩; exact ⟨r.1, r.isLt, rfl⟩
    · rintro ⟨t, ht, rfl⟩; exact ⟨⟨t, ht⟩, rfl⟩
  let chunksListOf (O : Finset α) (hO : O ∈ Orbits) : List (List α) :=
    chunkNonForced L hL P (xsOf O hO)
  let chunksFinOf (O : Finset α) : Finset (Finset α) :=
    if hO : O ∈ Orbits then ((chunksListOf O hO).map List.toFinset).toFinset else ∅
  let Chunks : Finset (Finset α) := Orbits.biUnion chunksFinOf
  have hchunk_sub_orbit : ∀ (O : Finset α) (_ : O ∈ Orbits) (B : Finset α),
      B ∈ chunksFinOf O → B ⊆ O := by
    intro O hO B hB
    simp only [chunksFinOf, hO, ↓reduceDIte, List.mem_toFinset, List.mem_map] at hB
    rcases hB with ⟨C, hC, rfl⟩
    intro x hx
    rw [← hxs_toFinset O hO, List.mem_toFinset]
    have hsub := chunkNonForced_flatten_sublist L hL P (xsOf O hO)
    exact hsub.subset (List.mem_flatten.mpr ⟨C, hC, List.mem_toFinset.mp hx⟩)
  -- Verify all 3 properties of `Chunks`:
  refine ⟨Chunks, ?_, ?_, ?_⟩
  · -- (1) Every chunk has cardinality ≥ L.
    intro B hB
    rcases Finset.mem_biUnion.mp hB with ⟨O, hO, hBO⟩
    simp only [chunksFinOf, hO, ↓reduceDIte, List.mem_toFinset, List.mem_map] at hBO
    rcases hBO with ⟨C, hC, rfl⟩
    have hflat_nd : (chunksListOf O hO).flatten.Nodup :=
      List.Nodup.sublist (chunkNonForced_flatten_sublist L hL P (xsOf O hO)) (hxs_nodup O hO)
    have hC_nd : C.Nodup := (nodup_and_disjoint_of_flatten_nodup _ hflat_nd).1 C hC
    rw [List.toFinset_card_of_nodup hC_nd]
    exact (chunkNonForced_length_bounds L hL P (xsOf O hO) C hC).1
  · -- (2) Chunks are pairwise disjoint.
    intro B₁ hB₁ B₂ hB₂ hne
    change Disjoint B₁ B₂
    rcases Finset.mem_biUnion.mp hB₁ with ⟨O₁, hO₁, hB₁O⟩
    rcases Finset.mem_biUnion.mp hB₂ with ⟨O₂, hO₂, hB₂O⟩
    by_cases hOeq : O₁ = O₂
    · subst hOeq
      simp only [chunksFinOf, hO₁, ↓reduceDIte, List.mem_toFinset, List.mem_map] at hB₁O hB₂O
      rcases hB₁O with ⟨C₁, hC₁, rfl⟩
      rcases hB₂O with ⟨C₂, hC₂, rfl⟩
      have hflat_nd : (chunksListOf O₁ hO₁).flatten.Nodup :=
        List.Nodup.sublist (chunkNonForced_flatten_sublist L hL P (xsOf O₁ hO₁)) (hxs_nodup O₁ hO₁)
      exact (nodup_and_disjoint_of_flatten_nodup _ hflat_nd).2 C₁ hC₁ C₂ hC₂ hne
    · exact Disjoint.mono (hchunk_sub_orbit O₁ hO₁ B₁ hB₁O) (hchunk_sub_orbit O₂ hO₂ B₂ hB₂O)
        (horbit_disj O₁ hO₁ O₂ hO₂ hOeq)
  · -- (3) Window-hit property for any choice of 1 element per chunk!
    intro choice Cut p
    let O := orbitSet p
    have hO : O ∈ Orbits := Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩
    have hp_mem : p ∈ (xsOf O hO).toFinset := by
      rw [hxs_toFinset O hO]; exact horbit_self p
    rcases List.mem_iff_getElem.mp (List.mem_toFinset.mp hp_mem) with ⟨i, hi, hget_i⟩
    have hi_lt : i < per (baseOf O hO) := by simpa [xsOf] using hi
    have hp_eq : σ^[i] (baseOf O hO) = p := by simpa [xsOf] using hget_i
    have hPcut : ∀ x ∈ xsOf O hO, P x = true → x ∈ Cut := by
      intro x _ hx
      exact Finset.mem_union_left _ (of_decide_eq_true hx)
    have hCcut : ∀ C ∈ chunksListOf O hO, ∃ y ∈ C, y ∈ Cut := by
      intro C hC
      have hBin : C.toFinset ∈ Chunks := by
        refine Finset.mem_biUnion.mpr ⟨O, hO, ?_⟩
        simp only [chunksFinOf, hO, ↓reduceDIte, List.mem_toFinset, List.mem_map]
        exact ⟨C, hC, rfl⟩
      let y := (choice ⟨C.toFinset, hBin⟩).1
      have hyC : y ∈ C := List.mem_toFinset.mp (choice ⟨C.toFinset, hBin⟩).2
      have hyCut : y ∈ Cut :=
        Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨C.toFinset, hBin⟩, Finset.mem_univ _, rfl⟩)
      exact ⟨y, hyC, hyCut⟩
    have hhit := chunkNonForced_hit L hL P Cut (xsOf O hO) hPcut hCcut i hi
    rcases hhit with hnear | ⟨j, hj, hij, hdiff, hjCut⟩
    · -- Near the end of the orbit list: `per (baseOf O hO) - i < 2 * L`.
      have hnear' : per (baseOf O hO) - i < 2 * L := by simpa [xsOf] using hnear
      by_cases hF : (O ∩ Forced).Nonempty
      · -- `baseOf O hO ∈ Forced ⊆ Cut`, reached in `per (baseOf O hO) - i < 2 * L < 4 * L` steps!
        have hbase_F : baseOf O hO ∈ Forced := by
          dsimp only [baseOf]; simp only [hF, ↓reduceDIte]
          exact (Finset.mem_inter.mp hF.choose_spec).2
        refine ⟨per (baseOf O hO) - i, by omega, ?_⟩
        rw [← hp_eq, ← Function.iterate_add_apply,
          show per (baseOf O hO) - i + i = per (baseOf O hO) by omega,
          hper_ret]
        exact Finset.mem_union_left _ hbase_F
      · -- Pure cycle avoiding `Forced`: `per (baseOf O hO) > 4 * L ≥ 2 * L`,
        -- so the first chunk `(xsOf O hO).take L` is in `chunksListOf O hO`!
        have hall_false : ∀ x ∈ xsOf O hO, P x = false := by
          intro x hx
          have hxO : x ∈ O := by rw [← hxs_toFinset O hO]; exact List.mem_toFinset.mpr hx
          have hxNF : x ∉ Forced := fun hmem => hF ⟨x, Finset.mem_inter.mpr ⟨hxO, hmem⟩⟩
          simp [P, hxNF]
        have hbase_NF : baseOf O hO ∉ Forced := fun hmem =>
          hF ⟨baseOf O hO, Finset.mem_inter.mpr ⟨hbase_mem O hO, hmem⟩⟩
        have hper_gt : 4 * L < per (baseOf O hO) :=
          Nat.lt_of_not_le (fun hle =>
            hbase_NF (hnoshort (baseOf O hO) (per (baseOf O hO)) (hper_pos _) hle (hper_ret _)))
        have htake_in : (xsOf O hO).take L ∈ chunksListOf O hO := by
          dsimp only [chunksListOf]
          rw [chunkNonForced_eq_chunkList_of_all_false L hL P hall_false]
          exact chunkList_head_take L hL (by simp only [xsOf, List.length_ofFn]; omega)
        rcases hCcut _ htake_in with ⟨y, hy_take, hyCut⟩
        rcases List.mem_iff_getElem.mp hy_take with ⟨r, hr, rfl⟩
        have hr_lt : r < L := by simp only [List.length_take] at hr; omega
        have hget_r : ((xsOf O hO).take L)[r]'hr = σ^[r] (baseOf O hO) := by
          simp [List.getElem_take, xsOf]
        refine ⟨(per (baseOf O hO) - i) + r, by omega, ?_⟩
        rw [← hp_eq, ← Function.iterate_add_apply,
          show (per (baseOf O hO) - i) + r + i = r + per (baseOf O hO) by omega,
          Function.iterate_add_apply, hper_ret]
        rwa [← hget_r]
    · -- Direct hit at index `j ≥ i` inside `xsOf O hO`.
      refine ⟨j - i, hdiff, ?_⟩
      have hget_j : (xsOf O hO)[j]'hj = σ^[j] (baseOf O hO) := by simp [xsOf]
      rw [← hp_eq, ← Function.iterate_add_apply, show j - i + i = j by omega, ← hget_j]
      exact hjCut

/-! ## Section 2: Optional Cuts via Independent Exponential Markov (6.4) -/

/-- The two vertices in `V` exposed as endpoints when cutting the outgoing `F`-edge of pair `p`. -/
noncomputable def cutEdgeVerts {V : Type} [DecidableEq V] {H : SimpleGraph V} {L R : Set V}
    (hbip : BipartiteParts H L R) {U : Finset V}
    (M F : SimpleGraph U) [DecidableRel M.Adj] [DecidableRel F.Adj]
    (hMsub : M ≤ Spec.induceFinset H U) (hFsub : F ≤ Spec.induceFinset H U)
    (hM : Spec.IsPerfectMatching M) (hF : Spec.IsPerfectMatching F)
    (p : LPair L U) : Finset V :=
  {(partnerOf M hM p.1).1, (nextPerm hbip hMsub hFsub hM hF p).1.1}

/-- Sum of `ω` over the two endpoints of the outgoing `F`-edge of pair `p`. -/
noncomputable def cutEdgeWeight {V : Type} [DecidableEq V] {H : SimpleGraph V} {L R : Set V}
    (hbip : BipartiteParts H L R) {U : Finset V}
    (M F : SimpleGraph U) [DecidableRel M.Adj] [DecidableRel F.Adj]
    (hMsub : M ≤ Spec.induceFinset H U) (hFsub : F ≤ Spec.induceFinset H U)
    (hM : Spec.IsPerfectMatching M) (hF : Spec.IsPerfectMatching F)
    (ω : V → ℝ) (p : LPair L U) : ℝ :=
  ω (partnerOf M hM p.1).1 + ω (nextPerm hbip hMsub hFsub hM hF p).1.1

lemma sum_cutEdgeWeight_le {V : Type} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} {L R : Set V} [DecidablePred (· ∈ L)]
    (hbip : BipartiteParts H L R) {U : Finset V}
    (M F : SimpleGraph U) [DecidableRel M.Adj] [DecidableRel F.Adj]
    (hMsub : M ≤ Spec.induceFinset H U) (hFsub : F ≤ Spec.induceFinset H U)
    (hM : Spec.IsPerfectMatching M) (hF : Spec.IsPerfectMatching F)
    {ω : V → ℝ} (hω : ∀ v, 0 ≤ ω v) :
    ∑ p : LPair L U, cutEdgeWeight hbip M F hMsub hFsub hM hF ω p ≤ ∑ v : V, ω v := by
  let σ := nextPerm hbip hMsub hFsub hM hF
  let fR : LPair L U → V := fun p => (partnerOf M hM p.1).1
  let fL : LPair L U → V := fun p => (σ p).1.1
  have hfR_inj : Function.Injective fR := fun p q h =>
    Subtype.ext (partnerOf_injective M hM (Subtype.ext h))
  have hfL_inj : Function.Injective fL := fun p q h =>
    σ.injective (Subtype.ext (Subtype.ext h))
  let SR : Finset V := Finset.univ.image fR
  let SL : Finset V := Finset.univ.image fL
  have hdisj : Disjoint SR SL := by
    rw [Finset.disjoint_left]
    intro v hvR hvL
    rcases Finset.mem_image.mp hvR with ⟨p, _, rfl⟩
    rcases Finset.mem_image.mp hvL with ⟨q, _, hq⟩
    have hnotL := partnerOf_not_mem_left hbip hMsub hM p.2
    dsimp only [fL, fR] at hq
    exact hnotL (by rw [← hq]; exact (σ q).2)
  have h1 : ∑ p : LPair L U, ω (fR p) = ∑ v ∈ SR, ω v :=
    (Finset.sum_image (fun p _ q _ h => hfR_inj h)).symm
  have h2 : ∑ p : LPair L U, ω (fL p) = ∑ v ∈ SL, ω v :=
    (Finset.sum_image (fun p _ q _ h => hfL_inj h)).symm
  calc
    ∑ p : LPair L U, cutEdgeWeight hbip M F hMsub hFsub hM hF ω p
        = (∑ p : LPair L U, ω (fR p)) + (∑ p : LPair L U, ω (fL p)) := Finset.sum_add_distrib
    _ = (∑ v ∈ SR, ω v) + (∑ v ∈ SL, ω v) := by rw [h1, h2]
    _ = ∑ v ∈ SR ∪ SL, ω v := (Finset.sum_union hdisj).symm
    _ ≤ ∑ v : V, ω v := Finset.sum_le_univ_sum_of_nonneg hω

lemma sum_cutEdgeVerts_le {V : Type} [DecidableEq V] {H : SimpleGraph V} {L R : Set V}
    (hbip : BipartiteParts H L R) {U : Finset V}
    (M F : SimpleGraph U) [DecidableRel M.Adj] [DecidableRel F.Adj]
    (hMsub : M ≤ Spec.induceFinset H U) (hFsub : F ≤ Spec.induceFinset H U)
    (hM : Spec.IsPerfectMatching M) (hF : Spec.IsPerfectMatching F)
    {ω : V → ℝ} (hω : ∀ v, 0 ≤ ω v) (S : Finset (LPair L U)) :
    ∑ v ∈ S.biUnion (cutEdgeVerts hbip M F hMsub hFsub hM hF), ω v ≤
      ∑ p ∈ S, cutEdgeWeight hbip M F hMsub hFsub hM hF ω p := by
  classical
  have hbi : ∀ (T : Finset (LPair L U)),
      ∑ v ∈ T.biUnion (cutEdgeVerts hbip M F hMsub hFsub hM hF), ω v ≤
        ∑ p ∈ T, ∑ v ∈ cutEdgeVerts hbip M F hMsub hFsub hM hF p, ω v := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | @insert a T ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      have h1 : ∑ v ∈ cutEdgeVerts hbip M F hMsub hFsub hM hF a ∪
            T.biUnion (cutEdgeVerts hbip M F hMsub hFsub hM hF), ω v ≤
          ∑ v ∈ cutEdgeVerts hbip M F hMsub hFsub hM hF a, ω v +
            ∑ v ∈ T.biUnion (cutEdgeVerts hbip M F hMsub hFsub hM hF), ω v := by
        rw [← Finset.sum_union_inter]
        have hnn : 0 ≤ ∑ v ∈ cutEdgeVerts hbip M F hMsub hFsub hM hF a ∩
            T.biUnion (cutEdgeVerts hbip M F hMsub hFsub hM hF), ω v :=
          Finset.sum_nonneg (fun v _ => hω v)
        linarith
      linarith
  refine le_trans (hbi S) (Finset.sum_le_sum (fun p _ => ?_))
  unfold cutEdgeVerts cutEdgeWeight
  by_cases heq : (partnerOf M hM p.1).1 = (nextPerm hbip hMsub hFsub hM hF p).1.1
  · rw [heq, Finset.pair_eq_singleton, Finset.sum_singleton]
    linarith [hω (nextPerm hbip hMsub hFsub hM hF p).1.1]
  · rw [Finset.sum_pair heq]

lemma cutEdgeVerts_subset_pairNeighborhood {V : Type} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {L R : Set V}
    (hbip : BipartiteParts H L R) {U : Finset V}
    (M F : SimpleGraph U) [DecidableRel M.Adj] [DecidableRel F.Adj]
    (hMsub : M ≤ Spec.induceFinset H U) (hFsub : F ≤ Spec.induceFinset H U)
    (hM : Spec.IsPerfectMatching M) (hF : Spec.IsPerfectMatching F)
    (p : LPair L U) :
    cutEdgeVerts hbip M F hMsub hFsub hM hF p ⊆ pairNeighborhood H M hM p := by
  intro v hv
  unfold cutEdgeVerts at hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl
  · simp [pairNeighborhood, pairVerts]
  · have hadj : H.Adj (partnerOf M hM p.1).1 (nextPerm hbip hMsub hFsub hM hF p).1.1 :=
      hFsub (adj_partnerOf F hF (partnerOf M hM p.1))
    unfold pairNeighborhood
    exact Finset.mem_union_right _ ((SimpleGraph.mem_neighborFinset H _ _).mpr hadj)

/-- Simultaneous optional-cut selection using independent uniform random choices per chunk
and exponential Markov bound (6.4). -/
theorem exists_optional_cuts {V : Type} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} {L R : Set V} [DecidablePred (· ∈ L)]
    (hbip : BipartiteParts H L R) {U : Finset V}
    (M F : SimpleGraph U) [DecidableRel M.Adj] [DecidableRel F.Adj]
    (hMsub : M ≤ Spec.induceFinset H U) (hFsub : F ≤ Spec.induceFinset H U)
    (hM : Spec.IsPerfectMatching M) (hF : Spec.IsPerfectMatching F)
    (Chunks : Finset (Finset (LPair L U))) {L_len : ℕ} (hL : 1 ≤ L_len)
    (hchunk_card : ∀ B ∈ Chunks, L_len ≤ B.card)
    (hchunk_disj : (Chunks : Set (Finset (LPair L U))).PairwiseDisjoint id)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (ω : ι → V → ℝ) (W1 Winf : ι → ℝ) {T : ℝ}
    (hω_nn : ∀ i v, 0 ≤ ω i v)
    (hW1 : ∀ i, ∑ v : V, ω i v ≤ W1 i)
    (hWinf_nn : ∀ i, 0 ≤ Winf i)
    (hWinf : ∀ i v, ω i v ≤ Winf i)
    (hunion : (Fintype.card ι : ℝ) * Real.exp (- T ^ 2) < 1) :
    ∃ choice : (B : {B // B ∈ Chunks}) → {p : LPair L U // p ∈ B.1},
      ∀ i : ι,
        ∑ B : {B // B ∈ Chunks}, cutEdgeWeight hbip M F hMsub hFsub hM hF (ω i) (choice B).1 ≤
          2 * W1 i / (L_len : ℝ) + 2 * T ^ 2 * Winf i := by
  classical
  let Idx := {B : Finset (LPair L U) // B ∈ Chunks}
  let ΩC (B : Idx) := {p : LPair L U // p ∈ B.1}
  have : ∀ B : Idx, Nonempty (ΩC B) := fun B => by
    have hpos : 0 < B.1.card := lt_of_lt_of_le (by omega) (hchunk_card B.1 B.2)
    rcases Finset.card_pos.mp hpos with ⟨p, hp⟩
    exact ⟨⟨p, hp⟩⟩
  let Q : ∀ B : Idx, FinProbSpace (ΩC B) := fun B =>
    @FinProbSpace.uniform (ΩC B) _ _ (this B)
  let P : FinProbSpace (∀ B : Idx, ΩC B) := FinProbSpace.pi Q
  let Fail (i : ι) : Finset (∀ B : Idx, ΩC B) :=
    Finset.univ.filter (fun choice =>
      2 * W1 i / (L_len : ℝ) + 2 * T ^ 2 * Winf i <
        ∑ B : Idx, cutEdgeWeight hbip M F hMsub hFsub hM hF (ω i) (choice B).1)
  have hL_pos : (0 : ℝ) < (L_len : ℝ) := Nat.cast_pos.mpr (by omega)
  have hFail_le : ∀ i : ι, P.prob (Fail i) ≤ Real.exp (- T ^ 2) := by
    intro i
    rcases eq_or_lt_of_le (hWinf_nn i) with hW0 | hWpos
    · have hω0 : ∀ v, ω i v = 0 := fun v =>
        le_antisymm (hW0 ▸ hWinf i v) (hω_nn i v)
      have hemp : Fail i = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro choice _
        have hsum0 : ∑ B : Idx, cutEdgeWeight hbip M F hMsub hFsub hM hF (ω i) (choice B).1 = 0 :=
          Finset.sum_eq_zero (fun B _ => by simp [cutEdgeWeight, hω0])
        rw [hsum0, not_lt]
        have hW1_nn : 0 ≤ W1 i :=
          le_trans (Finset.sum_nonneg (fun v _ => hω_nn i v)) (hW1 i)
        positivity
      rw [hemp, P.prob_empty]
      exact le_of_lt (Real.exp_pos _)
    · let Z : ∀ B : Idx, ΩC B → ℝ := fun _ p =>
        cutEdgeWeight hbip M F hMsub hFsub hM hF (ω i) p.1 / (2 * Winf i)
      let X : (∀ B : Idx, ΩC B) → ℝ := fun choice => ∑ B : Idx, Z B (choice B)
      let thr : ℝ := W1 i / (Winf i * (L_len : ℝ)) + T ^ 2
      have hZ_bounds : ∀ (B : Idx) (p : ΩC B), 0 ≤ Z B p ∧ Z B p ≤ 1 := by
        intro B p
        dsimp only [Z, cutEdgeWeight]
        constructor
        · exact div_nonneg (add_nonneg (hω_nn i _) (hω_nn i _)) (by positivity)
        · rw [div_le_one (by positivity)]
          linarith [hWinf i (partnerOf M hM p.1.1).1,
            hWinf i (nextPerm hbip hMsub hFsub hM hF p.1).1.1]
      have hEZ_le : ∀ B : Idx,
          (Q B).expect (Z B) ≤
            (∑ p ∈ B.1, cutEdgeWeight hbip M F hMsub hFsub hM hF (ω i) p) /
              (2 * Winf i * (L_len : ℝ)) := by
        intro B
        have hcard_ge : (L_len : ℝ) ≤ (Fintype.card (ΩC B) : ℝ) := by
          rw [Fintype.card_coe]
          exact_mod_cast hchunk_card B.1 B.2
        have hcard_pos : (0 : ℝ) < (Fintype.card (ΩC B) : ℝ) := lt_of_lt_of_le hL_pos hcard_ge
        have hEq : (Q B).expect (Z B) =
            (∑ p ∈ B.1, cutEdgeWeight hbip M F hMsub hFsub hM hF (ω i) p) /
              (2 * Winf i * (Fintype.card (ΩC B) : ℝ)) := by
          unfold FinProbSpace.expect Q FinProbSpace.uniform Z
          simp only [← Finset.mul_sum, ← Finset.sum_div]
          rw [Finset.sum_coe_sort B.1 (fun p => cutEdgeWeight hbip M F hMsub hFsub hM hF (ω i) p)]
          ring
        rw [hEq]
        refine div_le_div_of_nonneg_left
          (Finset.sum_nonneg (fun p _ => add_nonneg (hω_nn i _) (hω_nn i _)))
          (by positivity) ?_
        exact mul_le_mul_of_nonneg_left hcard_ge (by positivity)
      have hsum_c : ∑ B : Idx,
            (∑ p ∈ B.1, cutEdgeWeight hbip M F hMsub hFsub hM hF (ω i) p) /
              (2 * Winf i * (L_len : ℝ)) ≤
            W1 i / (2 * Winf i * (L_len : ℝ)) := by
        rw [← Finset.sum_div]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have hsum_chunks : ∑ B : Idx,
              ∑ p ∈ B.1, cutEdgeWeight hbip M F hMsub hFsub hM hF (ω i) p =
            ∑ p ∈ Chunks.biUnion id, cutEdgeWeight hbip M F hMsub hFsub hM hF (ω i) p := by
          rw [Finset.sum_biUnion hchunk_disj]
          exact Finset.sum_coe_sort Chunks (fun B =>
            ∑ p ∈ B, cutEdgeWeight hbip M F hMsub hFsub hM hF (ω i) p)
        rw [hsum_chunks]
        calc
          ∑ p ∈ Chunks.biUnion id, cutEdgeWeight hbip M F hMsub hFsub hM hF (ω i) p
              ≤ ∑ p : LPair L U, cutEdgeWeight hbip M F hMsub hFsub hM hF (ω i) p :=
                Finset.sum_le_univ_sum_of_nonneg (fun p => add_nonneg (hω_nn i _) (hω_nn i _))
          _ ≤ ∑ v : V, ω i v := sum_cutEdgeWeight_le hbip M F hMsub hFsub hM hF (hω_nn i)
          _ ≤ W1 i := hW1 i
      have hmgf_one : ∀ B : Idx,
          (Q B).expect (fun p => Real.exp (Z B p)) ≤
            Real.exp (2 * ((∑ p ∈ B.1, cutEdgeWeight hbip M F hMsub hFsub hM hF (ω i) p) /
              (2 * Winf i * (L_len : ℝ)))) := by
        intro B
        have h1 : (Q B).expect (fun p => Real.exp (Z B p)) ≤
            (Q B).expect (fun p => 1 + 2 * Z B p) :=
          (Q B).expect_mono (fun p => exp_le_one_add_two_mul (hZ_bounds B p).1 (hZ_bounds B p).2)
        have h2 : (Q B).expect (fun p => 1 + 2 * Z B p) = 1 + 2 * (Q B).expect (Z B) := by
          rw [(Q B).expect_add, (Q B).expect_const, (Q B).expect_smul]
        calc
          (Q B).expect (fun p => Real.exp (Z B p)) ≤ 1 + 2 * (Q B).expect (Z B) := h2 ▸ h1
          _ ≤ 1 + 2 * ((∑ p ∈ B.1, cutEdgeWeight hbip M F hMsub hFsub hM hF (ω i) p) /
                (2 * Winf i * (L_len : ℝ))) := by linarith [hEZ_le B]
          _ ≤ Real.exp (2 * ((∑ p ∈ B.1, cutEdgeWeight hbip M F hMsub hFsub hM hF (ω i) p) /
                (2 * Winf i * (L_len : ℝ)))) := one_add_two_mul_le_exp _
      have hmgf_all : P.expect (fun choice => Real.exp (1 * X choice)) ≤
          Real.exp (W1 i / (Winf i * (L_len : ℝ))) := by
        have hexp_prod : ∀ choice : ∀ B : Idx, ΩC B,
            Real.exp (1 * X choice) = ∏ B : Idx, Real.exp (Z B (choice B)) := by
          intro choice
          simp only [one_mul, X, Real.exp_sum]
        simp_rw [hexp_prod]
        rw [FinProbSpace.pi_expect_prod Q (fun B p => Real.exp (Z B p))]
        calc
          ∏ B : Idx, (Q B).expect (fun p => Real.exp (Z B p))
              ≤ ∏ B : Idx, Real.exp (2 * ((∑ p ∈ B.1, cutEdgeWeight hbip M F hMsub hFsub hM hF (ω i) p) /
                  (2 * Winf i * (L_len : ℝ)))) :=
                Finset.prod_le_prod₀ (fun B _ => (Q B).expect_nonneg (fun p => le_of_lt (Real.exp_pos _)))
                  (fun B _ => hmgf_one B)
          _ = Real.exp (∑ B : Idx, 2 * ((∑ p ∈ B.1, cutEdgeWeight hbip M F hMsub hFsub hM hF (ω i) p) /
                  (2 * Winf i * (L_len : ℝ)))) := (Real.exp_sum _ _).symm
          _ = Real.exp (2 * ∑ B : Idx, (∑ p ∈ B.1, cutEdgeWeight hbip M F hMsub hFsub hM hF (ω i) p) /
                  (2 * Winf i * (L_len : ℝ))) := by rw [← Finset.mul_sum]
          _ ≤ Real.exp (W1 i / (Winf i * (L_len : ℝ))) := by
                refine Real.exp_le_exp.mpr ?_
                have h2 := mul_le_mul_of_nonneg_left hsum_c (by norm_num : (0 : ℝ) ≤ 2)
                have hrew : 2 * (W1 i / (2 * Winf i * (L_len : ℝ))) = W1 i / (Winf i * (L_len : ℝ)) := by
                  field_simp [ne_of_gt hWpos, ne_of_gt hL_pos]
                linarith
      have hsub : Fail i ⊆ Finset.univ.filter (fun choice => thr ≤ X choice) := by
        intro choice hch
        have hgt := (Finset.mem_filter.mp hch).2
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have hX_eq : X choice =
            (∑ B : Idx, cutEdgeWeight hbip M F hMsub hFsub hM hF (ω i) (choice B).1) / (2 * Winf i) := by
          simp [X, Z, Finset.sum_div]
        rw [hX_eq, le_div_iff₀ (by positivity)]
        have hthr_mul : thr * (2 * Winf i) = 2 * W1 i / (L_len : ℝ) + 2 * T ^ 2 * Winf i := by
          dsimp only [thr]
          field_simp [ne_of_gt hWpos, ne_of_gt hL_pos]
        linarith
      have hmark := P.exp_markov_ineq (X := X) (lam := 1) (t := thr) (by norm_num)
      calc
        P.prob (Fail i) ≤ P.prob (Finset.univ.filter (fun choice => thr ≤ X choice)) := P.prob_mono hsub
        _ ≤ Real.exp (-1 * thr) * P.expect (fun choice => Real.exp (1 * X choice)) := hmark
        _ ≤ Real.exp (-1 * thr) * Real.exp (W1 i / (Winf i * (L_len : ℝ))) :=
              mul_le_mul_of_nonneg_left hmgf_all (le_of_lt (Real.exp_pos _))
        _ = Real.exp (- T ^ 2) := by
              rw [← Real.exp_add]
              congr 1
              dsimp only [thr]
              ring
  have hunion_prob : P.prob (Finset.univ.biUnion Fail) < 1 := by
    calc
      P.prob (Finset.univ.biUnion Fail)
          ≤ ∑ i : ι, P.prob (Fail i) := P.prob_biUnion_le Finset.univ Fail
      _ ≤ ∑ _i : ι, Real.exp (- T ^ 2) := Finset.sum_le_sum (fun i _ => hFail_le i)
      _ = (Fintype.card ι : ℝ) * Real.exp (- T ^ 2) := by simp
      _ < 1 := hunion
  have hcomp_pos : 0 < P.prob (Finset.univ \ Finset.univ.biUnion Fail) := by
    rw [P.prob_compl]; linarith
  obtain ⟨choice, hch_mem, _⟩ := P.exists_pos_of_prob_pos hcomp_pos
  refine ⟨choice, fun i => ?_⟩
  have hnot_fail : choice ∉ Fail i := fun hFi =>
    (Finset.mem_sdiff.mp hch_mem).2 (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hFi⟩)
  simp only [Fail, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot_fail
  exact hnot_fail

end Conjectures.Erdos.P585
