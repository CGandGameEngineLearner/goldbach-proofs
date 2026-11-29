import Mathlib

/-!
Reflecting a packing of seventeen unit squares in the box `[0, L]²` across either midline
(`L = 467553/100000`) produces another packing: the mirror map is an isometry, so the box
constraints (symmetric in `x` and `L - x`) and the separating-axis non-overlap condition are
preserved, the latter because the reflected frame is `(a, b) ↦ (-a, b)` resp. `(a, -b)` and the
second axis changes sign only.  Reflecting in the first coordinate when `x 0 > L/2` and in the
second when `y 0 > L/2` puts the centre of square `0` in the lower-left quadrant.
-/

namespace Conjectures.Cuts.Task9c8a345ad3b3949fbcbc4f30_aux

noncomputable abbrev L : ℝ := 467553 / 100000

/-- Pointwise box constraints of a packing of seventeen unit squares in `[0, L]²`. -/
def Boxes (x y a b : Fin (17 : ℕ) → ℝ) : Prop :=
  ∀ i : Fin (17 : ℕ), a i ^ (2 : ℕ) + b i ^ (2 : ℕ) = (1 : ℝ) ∧
    |a i| + |b i| ≤ (2 : ℝ) * x i ∧
    |a i| + |b i| ≤ (2 : ℝ) * (L - x i) ∧
    |a i| + |b i| ≤ (2 : ℝ) * y i ∧
    |a i| + |b i| ≤ (2 : ℝ) * (L - y i)

/-- Non-overlap of the open tiles, in the separating-axis form. -/
def Sep (x y a b : Fin (17 : ℕ) → ℝ) : Prop :=
  ∀ i j : Fin (17 : ℕ), i ≠ j → ∀ p q : ℝ,
    (|a i * (p - x i) + b i * (q - y i)| < (1 / 2 : ℝ) ∧
      |-b i * (p - x i) + a i * (q - y i)| < (1 / 2 : ℝ)) →
    ¬(|a j * (p - x j) + b j * (q - y j)| < (1 / 2 : ℝ) ∧
      |-b j * (p - x j) + a j * (q - y j)| < (1 / 2 : ℝ))

lemma boxes_reflX {x y a b : Fin (17 : ℕ) → ℝ} (h : Boxes x y a b) :
    Boxes (fun i => L - x i) y (fun i => -a i) b := by
  intro i
  obtain ⟨h1, h2, h3, h4, h5⟩ := h i
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp only; linear_combination h1
  · dsimp only; rw [abs_neg]; exact h3
  · dsimp only
    rw [abs_neg]
    have hL : L - (L - x i) = x i := by ring
    rw [hL]; exact h2
  · dsimp only; rw [abs_neg]; exact h4
  · dsimp only; rw [abs_neg]; exact h5

lemma boxes_reflY {x y a b : Fin (17 : ℕ) → ℝ} (h : Boxes x y a b) :
    Boxes x (fun i => L - y i) a (fun i => -b i) := by
  intro i
  obtain ⟨h1, h2, h3, h4, h5⟩ := h i
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp only; linear_combination h1
  · dsimp only; rw [abs_neg]; exact h2
  · dsimp only; rw [abs_neg]; exact h3
  · dsimp only; rw [abs_neg]; exact h5
  · dsimp only
    rw [abs_neg]
    have hL : L - (L - y i) = y i := by ring
    rw [hL]; exact h4

lemma sep_reflX {x y a b : Fin (17 : ℕ) → ℝ} (h : Sep x y a b) :
    Sep (fun i => L - x i) y (fun i => -a i) b := by
  intro i j hij p q ⟨hp1, hp2⟩
  have e1 : -a i * (p - (L - x i)) + b i * (q - y i) =
      a i * (L - p - x i) + b i * (q - y i) := by ring
  have e2 : -b i * (p - (L - x i)) + -a i * (q - y i) =
      -(-b i * (L - p - x i) + a i * (q - y i)) := by ring
  rw [e1] at hp1
  rw [e2, abs_neg] at hp2
  have hneg := h i j hij (L - p) q ⟨hp1, hp2⟩
  rintro ⟨hq1, hq2⟩
  apply hneg
  have f1 : -a j * (p - (L - x j)) + b j * (q - y j) =
      a j * (L - p - x j) + b j * (q - y j) := by ring
  have f2 : -b j * (p - (L - x j)) + -a j * (q - y j) =
      -(-b j * (L - p - x j) + a j * (q - y j)) := by ring
  rw [f1] at hq1
  rw [f2, abs_neg] at hq2
  exact ⟨hq1, hq2⟩

lemma sep_reflY {x y a b : Fin (17 : ℕ) → ℝ} (h : Sep x y a b) :
    Sep x (fun i => L - y i) a (fun i => -b i) := by
  intro i j hij p q ⟨hp1, hp2⟩
  have e1 : a i * (p - x i) + -b i * (q - (L - y i)) =
      a i * (p - x i) + b i * (L - q - y i) := by ring
  have e2 : - -b i * (p - x i) + a i * (q - (L - y i)) =
      -(-b i * (p - x i) + a i * (L - q - y i)) := by ring
  rw [e1] at hp1
  rw [e2, abs_neg] at hp2
  have hneg := h i j hij p (L - q) ⟨hp1, hp2⟩
  rintro ⟨hq1, hq2⟩
  apply hneg
  have f1 : a j * (p - x j) + -b j * (q - (L - y j)) =
      a j * (p - x j) + b j * (L - q - y j) := by ring
  have f2 : - -b j * (p - x j) + a j * (q - (L - y j)) =
      -(-b j * (p - x j) + a j * (L - q - y j)) := by ring
  rw [f1] at hq1
  rw [f2, abs_neg] at hq2
  exact ⟨hq1, hq2⟩

end Conjectures.Cuts.Task9c8a345ad3b3949fbcbc4f30_aux

open Conjectures.Cuts.Task9c8a345ad3b3949fbcbc4f30_aux

theorem Conjectures.Cuts.Task9c8a345ad3b3949fbcbc4f30 :
    (∃ (x1 : Fin (17 : ℕ) → ℝ) (x2 : Fin (17 : ℕ) → ℝ) (x3 : Fin (17 : ℕ) → ℝ) (x4 : Fin (17 : ℕ) → ℝ), (∀ (x5 : Fin (17 : ℕ)), x3 x5 ^ (2 : ℕ) + x4 x5 ^ (2 : ℕ) = (1 : ℝ) ∧ |x3 x5| + |x4 x5| ≤ (2 : ℝ) * x1 x5 ∧ |x3 x5| + |x4 x5| ≤ (2 : ℝ) * ((467553 / 100000 : ℝ) - x1 x5) ∧ |x3 x5| + |x4 x5| ≤ (2 : ℝ) * x2 x5 ∧ |x3 x5| + |x4 x5| ≤ (2 : ℝ) * ((467553 / 100000 : ℝ) - x2 x5)) ∧ ∀ (x5 x6 : Fin (17 : ℕ)), x5 ≠ x6 → ∀ (x8 x9 : ℝ), |x3 x5 * (x8 - x1 x5) + x4 x5 * (x9 - x2 x5)| < (1 / 2 : ℝ) ∧ |-x4 x5 * (x8 - x1 x5) + x3 x5 * (x9 - x2 x5)| < (1 / 2 : ℝ) → ¬(|x3 x6 * (x8 - x1 x6) + x4 x6 * (x9 - x2 x6)| < (1 / 2 : ℝ) ∧ |-x4 x6 * (x8 - x1 x6) + x3 x6 * (x9 - x2 x6)| < (1 / 2 : ℝ))) → ∃ (x2 : Fin (17 : ℕ) → ℝ) (x3 : Fin (17 : ℕ) → ℝ) (x4 : Fin (17 : ℕ) → ℝ) (x5 : Fin (17 : ℕ) → ℝ), ((2 : ℝ) * x2 (0 : Fin (17 : ℕ)) ≤ (467553 / 100000 : ℝ) ∧ (2 : ℝ) * x3 (0 : Fin (17 : ℕ)) ≤ (467553 / 100000 : ℝ)) ∧ (∀ (x6 : Fin (17 : ℕ)), x4 x6 ^ (2 : ℕ) + x5 x6 ^ (2 : ℕ) = (1 : ℝ) ∧ |x4 x6| + |x5 x6| ≤ (2 : ℝ) * x2 x6 ∧ |x4 x6| + |x5 x6| ≤ (2 : ℝ) * ((467553 / 100000 : ℝ) - x2 x6) ∧ |x4 x6| + |x5 x6| ≤ (2 : ℝ) * x3 x6 ∧ |x4 x6| + |x5 x6| ≤ (2 : ℝ) * ((467553 / 100000 : ℝ) - x3 x6)) ∧ ∀ (x6 x7 : Fin (17 : ℕ)), x6 ≠ x7 → ∀ (x9 x10 : ℝ), |x4 x6 * (x9 - x2 x6) + x5 x6 * (x10 - x3 x6)| < (1 / 2 : ℝ) ∧ |-x5 x6 * (x9 - x2 x6) + x4 x6 * (x10 - x3 x6)| < (1 / 2 : ℝ) → ¬(|x4 x7 * (x9 - x2 x7) + x5 x7 * (x10 - x3 x7)| < (1 / 2 : ℝ) ∧ |-x5 x7 * (x9 - x2 x7) + x4 x7 * (x10 - x3 x7)| < (1 / 2 : ℝ)) := by
  intro h
  obtain ⟨x, y, a, b, hbox, hdisj⟩ := h
  have hb : Boxes x y a b := hbox
  have hd : Sep x y a b := hdisj
  by_cases hx : (2 : ℝ) * x 0 ≤ L
  · by_cases hy : (2 : ℝ) * y 0 ≤ L
    · exact ⟨x, y, a, b, ⟨hx, hy⟩, hb, hd⟩
    · refine ⟨x, fun i => L - y i, a, fun i => -b i, ⟨hx, ?_⟩, boxes_reflY hb, sep_reflY hd⟩
      have hy' : (467553 / 100000 : ℝ) < 2 * y 0 := lt_of_not_ge hy
      dsimp only
      linarith
  · by_cases hy : (2 : ℝ) * y 0 ≤ L
    · refine ⟨fun i => L - x i, y, fun i => -a i, b, ⟨?_, hy⟩, boxes_reflX hb, sep_reflX hd⟩
      have hx' : (467553 / 100000 : ℝ) < 2 * x 0 := lt_of_not_ge hx
      dsimp only
      linarith
    · refine ⟨fun i => L - x i, fun i => L - y i, fun i => -a i, fun i => -b i,
        ⟨?_, ?_⟩, boxes_reflY (boxes_reflX hb), sep_reflY (sep_reflX hd)⟩
      · have hx' : (467553 / 100000 : ℝ) < 2 * x 0 := lt_of_not_ge hx
        dsimp only
        linarith
      · have hy' : (467553 / 100000 : ℝ) < 2 * y 0 := lt_of_not_ge hy
        dsimp only
        linarith
