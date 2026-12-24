import Conjectures.TriangleLogSaving.Nx08.Rank

/- SPDX-License-Identifier: Apache-2.0
A change in at most two readings is constrained by two equations in
the left kernel. A pair supporting a nonzero change must therefore
have zero minor. Positivity rules out simultaneous sign reversals on
the remaining pairs. -/
namespace NX08Cert
open Finset

lemma score_diff (w v : ℕ → ℝ) (i : ℕ) :
    score (w - v) i = score w i - score v i := by
  simp only [score, Pi.sub_apply, sum_sub_distrib]
  ring

lemma score_sum (w v : ℕ → ℝ) (i : ℕ) :
    score (w + v) i = score w i + score v i := by
  simp only [score, Pi.add_apply, sum_add_distrib]
  ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma positive_pair (s : ℕ → ℝ) (hs : ∀ x ∈ D, 0 < s x)
    (i j : ℕ) (dis : Disjoint (r i) (r j))
    (outside : ∃ x ∈ D, x ∉ r i ∧ x ∉ r j) :
    0 < score s i + score s j := by
  rw [← lin_score, ← lin_score, ← sum_add_distrib]
  apply sum_pos'
  · intro x hx
    have pos := hs x hx
    by_cases a : x ∈ r i
    · have b : x ∉ r j := disjoint_left.mp dis a
      simp only [a, b, ite_true, ite_false]
      linarith
    · by_cases b : x ∈ r j <;> simp only [a, b, ite_true, ite_false] <;> linarith
  · obtain ⟨x,hx,a,b⟩ := outside
    exact ⟨x, hx, by simp only [a, b, ite_false]; exact add_pos (hs x hx) (hs x hx)⟩

lemma one_left (d : ℕ → ℝ) (i : ℕ) (hi : i ∈ I)
    (h : ∀ k ∈ I, k ≠ i → score d k = 0) : score d i = 0 := by
  obtain ⟨l, hl⟩ := cover ⟨i, mem_range.mp hi⟩
  have nz : (vec i l : ℝ) ≠ 0 := by
    have hh : vec i l ≠ 0 := hl
    exact_mod_cast hh
  have eq := annihilate d l
  rw [sum_eq_single_of_mem i hi (fun k hk ne => by rw [h k hk ne, mul_zero])] at eq
  exact (mul_eq_zero.mp eq).resolve_left nz

lemma two_left (d : ℕ → ℝ) (i j : ℕ) (hi : i ∈ I) (hj : j ∈ I) (ne : i ≠ j)
    (hn : score d i ≠ 0)
    (h : ∀ k ∈ I, k ∉ ({i,j} : Finset ℕ) → score d k = 0) :
    vec i 0 * vec j 1 = vec i 1 * vec j 0 := by
  have sub : ({i,j} : Finset ℕ) ⊆ I := by
    simpa only [insert_subset_iff, singleton_subset_iff] using And.intro hi hj
  have eq (l : Fin 4) :
      (vec i l : ℝ) * score d i + (vec j l : ℝ) * score d j = 0 := by
    have e := annihilate d l
    rw [← sum_subset sub (fun k hk hn' => by rw [h k hk hn', mul_zero]),
        sum_pair ne] at e
    exact e
  have det : ((vec i 0 : ℝ) * vec j 1 - (vec i 1 : ℝ) * vec j 0) * score d i = 0 := by
    linear_combination (vec j 1 : ℝ) * eq 0 - (vec j 0 : ℝ) * eq 1
  have ez := sub_eq_zero.mp ((mul_eq_zero.mp det).resolve_right hn)
  exact_mod_cast ez

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma unique_signal (pair_test : ∀ i j, i ∈ I → j ∈ I → i ≠ j →
      vec i 0 * vec j 1 ≠ vec i 1 * vec j 0 ∨
        (Disjoint (r i) (r j) ∧ ∃ x ∈ D, x ∉ r i ∧ x ∉ r j))
    (w v : ℕ → ℝ)
    (pos : ∀ x ∈ D, 0 < w x ∧ 0 < v x)
    (sq : ∀ i ∈ I, score w i ^ 2 = score v i ^ 2)
    (few : (I.filter fun i => score w i ≠ score v i).card ≤ 2) :
    ∀ x ∈ D, w x = v x := by
  let T := I.filter fun i => score w i ≠ score v i
  have changed (i : ℕ) (hi : i ∈ I) :
      i ∈ T ↔ score (w - v) i ≠ 0 := by
    simp only [T, mem_filter, hi, true_and, score_diff, ne_eq, sub_eq_zero]
  have rev (i : ℕ) (hi : i ∈ I) (hn : score (w - v) i ≠ 0) :
      score (w + v) i = 0 := by
    rw [score_sum]
    rw [score_diff] at hn
    have e : (score w i - score v i) * (score w i + score v i) = 0 := by
      nlinarith only [sq i hi]
    exact (mul_eq_zero.mp e).resolve_left hn
  have van (i : ℕ) (hi : i ∈ I) : score (w - v) i = 0 := by
    by_contra hni
    have ex : ∃ j ∈ I, j ≠ i ∧ score (w - v) j ≠ 0 := by
      by_contra! no
      exact hni (one_left (w - v) i hi no)
    obtain ⟨j, hj, hji, hnj⟩ := ex
    have mi := (changed i hi).mpr hni
    have mj := (changed j hj).mpr hnj
    have sub : ({i,j} : Finset ℕ) ⊆ T := by
      simpa only [insert_subset_iff, singleton_subset_iff] using And.intro mi mj
    have same : ({i,j} : Finset ℕ) = T := eq_of_subset_of_card_le sub (by
      rw [card_pair hji.symm]
      exact few)
    have only : ∀ k ∈ I, k ∉ ({i,j} : Finset ℕ) → score (w - v) k = 0 := by
      intro k hk
      rw [same, changed k hk]
      exact not_not.mp
    have det := two_left (w - v) i j hi hj hji.symm hni only
    obtain ⟨dis, out⟩ := (pair_test i j hi hj hji.symm).resolve_left (not_not.mpr det)
    have hp := positive_pair (w + v) (fun x hx => add_pos (pos x hx).1 (pos x hx).2)
      i j dis out
    rw [rev i hi hni, rev j hj hnj, add_zero] at hp
    exact (lt_irrefl _) hp
  intro x hx
  exact sub_eq_zero.mp (from_zero (w - v) van x hx)

lemma recovery (pair_test : ∀ i j, i ∈ I → j ∈ I → i ≠ j →
      vec i 0 * vec j 1 ≠ vec i 1 * vec j 0 ∨
        (Disjoint (r i) (r j) ∧ ∃ x ∈ D, x ∉ r i ∧ x ∉ r j))
    (w v : ℕ → ℝ)
    (pos : ∀ x ∈ D, 0 < w x ∧ 0 < v x)
    (sq : ∀ i ∈ I, (∑ x ∈ D, if x ∈ r i then -w x else w x)^2 =
      (∑ x ∈ D, if x ∈ r i then -v x else v x)^2)
    (few : (I.filter fun i => (∑ x ∈ D, if x ∈ r i then -w x else w x) ≠
      (∑ x ∈ D, if x ∈ r i then -v x else v x)).card ≤ 2) :
    ∀ x ∈ D, w x = v x := by
  simp only [lin_score] at sq few
  exact unique_signal pair_test w v pos sq few

end NX08Cert
