import Conjectures.CenterManuscripts.SurfaceSpecializationDensity.SurfaceCore.ReflMat
import Conjectures.CenterManuscripts.SurfaceSpecializationDensity.SurfaceCore.Basic

/-!
Word combinatorics for the density part of Thm 2.1 (Good.long_words).

* `reduced_iff_chain` : `Reduced` is `List.IsChain (. != .)`.
* `red` : free reduction (cancel adjacent equal letters), same matrix, reduced.
* `wrap c u = [c] ++ u ++ [c]` : conjugation by one letter.
* `ends_one` : a nonempty reduced word in the congruence subgroup can be conjugated to a
  reduced word beginning and ending with the second letter (index 1).
* `alt i j n` : the alternating word of length `2 n`.
-/

namespace SurfaceCore

open Matrix

noncomputable section

theorem reduced_iff_chain (w : List (Fin 3)) : Reduced w ↔ List.IsChain (· ≠ ·) w := by
  unfold Reduced
  exact List.isChain_iff_getElem.symm

/-- Free reduction. -/
def red : List (Fin 3) → List (Fin 3)
  | [] => []
  | a :: w =>
    match red w with
    | [] => [a]
    | b :: w' => if a = b then w' else a :: b :: w'

theorem red_chain (w : List (Fin 3)) : List.IsChain (· ≠ ·) (red w) := by
  induction w with
  | nil => simp [red]
  | cons a w ih =>
    cases h : red w with
    | nil => simp [red, h]
    | cons b w' =>
      rw [h] at ih
      by_cases hab : a = b
      · simp only [red, h, if_pos hab]
        exact ih.tail
      · simp only [red, h, if_neg hab]
        exact List.isChain_cons_cons.mpr ⟨hab, ih⟩

theorem wmat_red (w : List (Fin 3)) : wmat (red w) = wmat w := by
  induction w with
  | nil => simp [red]
  | cons a w ih =>
    cases h : red w with
    | nil =>
      rw [h] at ih
      simp [red, h, ← ih]
    | cons b w' =>
      rw [h] at ih
      by_cases hab : a = b
      · simp only [red, h, if_pos hab]
        subst hab
        rw [wmat_cons, ← ih, wmat_cons, ← mul_assoc, Smat_sq, one_mul]
      · simp only [red, h, if_neg hab]
        rw [wmat_cons, wmat_cons a w, ← ih]

/-- Conjugation by one letter. -/
def wrap (c : Fin 3) (u : List (Fin 3)) : List (Fin 3) := [c] ++ u ++ [c]

theorem wrap_chain {c : Fin 3} {u : List (Fin 3)} (hu : List.IsChain (· ≠ ·) u) (hne : u ≠ [])
    (h1 : ∀ x ∈ u.head?, c ≠ x) (h2 : ∀ x ∈ u.getLast?, x ≠ c) :
    List.IsChain (· ≠ ·) (wrap c u) := by
  unfold wrap
  refine List.IsChain.append (List.IsChain.append (List.isChain_singleton c) hu ?_)
    (List.isChain_singleton c) ?_
  · intro x hx y hy
    simp at hx; subst hx
    exact h1 y hy
  · intro x hx y hy
    simp at hy; subst hy
    rcases u.eq_nil_or_concat with h | ⟨L, b, h⟩
    · exact absurd h hne
    · subst h
      rw [show [c] ++ L.concat b = (c :: L) ++ [b] by simp, List.getLast?_concat] at hx
      simp at hx; subst hx
      exact h2 b (by rw [List.concat_eq_append, List.getLast?_concat]; simp)

theorem wrap_head (c : Fin 3) (u : List (Fin 3)) : (wrap c u).head? = some c := by
  simp [wrap]

theorem wrap_last (c : Fin 3) (u : List (Fin 3)) : (wrap c u).getLast? = some c := by
  rw [show wrap c u = (c :: u) ++ [c] by simp [wrap], List.getLast?_concat]

theorem wmat_wrap (c : Fin 3) (u : List (Fin 3)) :
    wmat (wrap c u) = Smat c * wmat u * Smat c := by
  simp [wrap, wmat_append, mul_assoc]

/-- Conjugation preserves the congruence subgroup. -/
theorem mlow_conj {m : ℕ} {G G' M : M3} (hGG : G * G' = 1) (hM : mlow m (M - 1)) :
    mlow m (G * M * G' - 1) := by
  have e : G * M * G' - 1 = G * (M - 1) * G' := by
    rw [mul_sub, sub_mul, mul_one, hGG]
  rw [e]
  have := mlow_mul (mlow_mul (mlow_zero_left G) hM) (mlow_zero_left G')
  simpa using this

theorem mlow_wrap {m : ℕ} (c : Fin 3) {u : List (Fin 3)} (hu : mlow m (wmat u - 1)) :
    mlow m (wmat (wrap c u) - 1) := by
  rw [wmat_wrap]; exact mlow_conj (Smat_sq c) hu

/-- A nonempty reduced word in the congruence subgroup, conjugated to begin and end with `1`. -/
theorem ends_one {m : ℕ} (u : List (Fin 3)) (hu : List.IsChain (· ≠ ·) u) (hne : u ≠ [])
    (hm : mlow m (wmat u - 1)) :
    ∃ h : List (Fin 3), List.IsChain (· ≠ ·) h ∧ h.head? = some 1 ∧ h.getLast? = some 1 ∧
      mlow m (wmat h - 1) := by
  obtain ⟨x, hx⟩ : ∃ x, u.head? = some x := by
    cases u with
    | nil => exact absurd rfl hne
    | cons a _ => exact ⟨a, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, u.getLast? = some y := by
    rcases u.eq_nil_or_concat with h | ⟨L, b, h⟩
    · exact absurd h hne
    · exact ⟨b, by rw [h]; simp⟩
  -- wrapping by a letter different from both ends
  have wr : ∀ c : Fin 3, c ≠ x → c ≠ y → List.IsChain (· ≠ ·) (wrap c u) := by
    intro c hcx hcy
    refine wrap_chain hu hne ?_ ?_
    · intro z hz; rw [hx] at hz; simp at hz; subst hz; exact hcx
    · intro z hz; rw [hy] at hz; simp at hz; subst hz; exact fun h => hcy h.symm
  by_cases h1 : x = 1 ∧ y = 1
  · exact ⟨u, hu, by rw [hx, h1.1], by rw [hy, h1.2], hm⟩
  by_cases h2 : x ≠ 1 ∧ y ≠ 1
  · exact ⟨wrap 1 u, wr 1 (Ne.symm h2.1) (Ne.symm h2.2), wrap_head _ _, wrap_last _ _,
      mlow_wrap 1 hm⟩
  -- exactly one end is `1`; pick the remaining letter
  obtain ⟨c, hc1, hcx, hcy⟩ : ∃ c : Fin 3, c ≠ 1 ∧ c ≠ x ∧ c ≠ y := by
    have hxy : x = 1 ∨ y = 1 := by
      by_contra h; exact h2 ⟨fun h' => h (Or.inl h'), fun h' => h (Or.inr h')⟩
    rcases hxy with hx1 | hy1
    · subst hx1
      fin_cases y
      · exact ⟨2, by decide, by decide, by decide⟩
      · exact absurd ⟨rfl, rfl⟩ h1
      · exact ⟨0, by decide, by decide, by decide⟩
    · subst hy1
      fin_cases x
      · exact ⟨2, by decide, by decide, by decide⟩
      · exact absurd ⟨rfl, rfl⟩ h1
      · exact ⟨0, by decide, by decide, by decide⟩
  have hv := wr c hcx hcy
  refine ⟨wrap 1 (wrap c u), wrap_chain hv (by simp [wrap]) ?_ ?_, wrap_head _ _, wrap_last _ _,
    mlow_wrap 1 (mlow_wrap c hm)⟩
  · intro z hz; rw [wrap_head] at hz; simp at hz; subst hz; exact Ne.symm hc1
  · intro z hz; rw [wrap_last] at hz; simp at hz; subst hz; exact hc1

/-- The alternating word `i j i j ...` of length `2 n`. -/
def alt (i j : Fin 3) : ℕ → List (Fin 3)
  | 0 => []
  | n + 1 => i :: j :: alt i j n

theorem alt_length (i j : Fin 3) (n : ℕ) : (alt i j n).length = 2 * n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [alt, ih]; ring

theorem alt_chain {i j : Fin 3} (hij : i ≠ j) (n : ℕ) : List.IsChain (· ≠ ·) (alt i j n) := by
  induction n with
  | zero => simp [alt]
  | succ n ih =>
    simp only [alt]
    refine List.isChain_cons_cons.mpr ⟨hij, ?_⟩
    cases n with
    | zero => simp [alt]
    | succ n =>
      simp only [alt] at ih ⊢
      exact List.isChain_cons_cons.mpr ⟨Ne.symm hij, ih⟩

theorem alt_head (i j : Fin 3) (n : ℕ) : ∀ x ∈ (alt i j n).head?, x = i := by
  cases n with
  | zero => simp [alt]
  | succ n => simp [alt]

theorem alt_last (i j : Fin 3) (n : ℕ) : ∀ x ∈ (alt i j n).getLast?, x = j := by
  induction n with
  | zero => simp [alt]
  | succ n ih =>
    intro x hx
    cases n with
    | zero => simp [alt] at hx; exact hx.symm
    | succ n =>
      apply ih x
      have e : alt i j (n + 1 + 1) = [i, j] ++ alt i j (n + 1) := rfl
      rw [e, List.getLast?_append] at hx
      have hne : (alt i j (n + 1)).getLast? ≠ none := by simp [alt]
      obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.mp hne
      rw [hz] at hx ⊢
      simpa using hx

end

end SurfaceCore
