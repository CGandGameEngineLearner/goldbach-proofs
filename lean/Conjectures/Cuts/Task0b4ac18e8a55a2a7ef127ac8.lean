import Mathlib

/-!
Moving the centre of square zero into the fundamental eighth triangle.

The configuration is a packing of seventeen unit squares in the container
`[0, L]²` with `L = 467553/100000`: `x` and `y` are the centres, `(a, b)` the
unit orientation vector of each square, `fits` the packing constraints and
`disj` the interior-disjointness of the squares.  The hypothesis additionally
imposes the sector condition `a i ≥ |b i|` on every orientation vector.

Three symmetries of the square container are used:

* reflection in the vertical midline, `(x, y, a, b) ↦ (L - x, y, a, -b)`;
* reflection in the horizontal midline, `(x, y, a, b) ↦ (x, L - y, a, -b)`;
* reflection in the main diagonal, `(x, y, a, b) ↦ (y, x, a, -b)`.

Geometrically the reflected square has the mirrored orientation vector; since
a square is determined by its orientation vector only up to a rotation by a
multiple of `90°`, the mirrored vector can be replaced by a rotation of it, and
the choice above is exactly the representative that keeps `a ≥ |b|`.  Each of
the three maps preserves `fits`, `disj` and the sector condition, so composing
them moves the centre of square zero into `x 0 ≤ y 0` and `2 * y 0 ≤ L`.

Adapted from the symmetry lemmas of `Conjectures.Cuts.Taskf3ec29a20bce14b66f65545f`.
-/

namespace Conjectures.Cuts.Task0b4ac18e8a55a2a7ef127ac8_aux

/-- Side length of the container. -/
noncomputable def L : ℝ := 467553 / 100000

/-- The point `(X, Y)` lies in the open square of centre `(x, y)` and unit
orientation `(a, b)`. -/
def inSq (x y a b X Y : ℝ) : Prop :=
  |a * (X - x) + b * (Y - y)| < (1 / 2 : ℝ) ∧ |-b * (X - x) + a * (Y - y)| < (1 / 2 : ℝ)

/-- Packing constraints: unit orientation and containment in `[0, L]²`. -/
def fits (x y a b : Fin 17 → ℝ) : Prop :=
  ∀ i, a i ^ (2 : ℕ) + b i ^ (2 : ℕ) = (1 : ℝ) ∧
    |a i| + |b i| ≤ (2 : ℝ) * x i ∧
    |a i| + |b i| ≤ (2 : ℝ) * (L - x i) ∧
    |a i| + |b i| ≤ (2 : ℝ) * y i ∧
    |a i| + |b i| ≤ (2 : ℝ) * (L - y i)

/-- Interior disjointness of the seventeen squares. -/
def disj (x y a b : Fin 17 → ℝ) : Prop :=
  ∀ i j, i ≠ j → ∀ X Y : ℝ, inSq (x i) (y i) (a i) (b i) X Y → ¬ inSq (x j) (y j) (a j) (b j) X Y

/-- The sector condition on the orientation vectors. -/
def orient (a b : Fin 17 → ℝ) : Prop := ∀ i, a i ≥ |b i|

/-! ### The three symmetries on single squares -/

lemma inSq_T1 (x y a b X Y : ℝ) :
    inSq (L - x) y a (-b) X Y ↔ inSq x y a b (L - X) Y := by
  unfold inSq
  have h1 : a * (X - (L - x)) + (-b) * (Y - y) = -(a * ((L - X) - x) + b * (Y - y)) := by ring
  have h2 : -(-b) * (X - (L - x)) + a * (Y - y) = -b * ((L - X) - x) + a * (Y - y) := by ring
  rw [h1, h2]
  simp only [abs_neg]

lemma inSq_T2 (x y a b X Y : ℝ) :
    inSq x (L - y) a (-b) X Y ↔ inSq x y a b X (L - Y) := by
  unfold inSq
  have h1 : a * (X - x) + (-b) * (Y - (L - y)) = a * (X - x) + b * ((L - Y) - y) := by ring
  have h2 : -(-b) * (X - x) + a * (Y - (L - y)) = -(-b * (X - x) + a * ((L - Y) - y)) := by ring
  rw [h1, h2]
  simp only [abs_neg]

lemma inSq_T3 (x y a b X Y : ℝ) :
    inSq y x a (-b) X Y ↔ inSq x y a b Y X := by
  unfold inSq
  have h1 : a * (X - y) + (-b) * (Y - x) = -b * (Y - x) + a * (X - y) := by ring
  have h2 : -(-b) * (X - y) + a * (Y - x) = a * (Y - x) + b * (X - y) := by ring
  rw [h1, h2]
  exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩

/-! ### The three symmetries preserve the sector condition -/

lemma orient_T {a b : Fin 17 → ℝ} (h : orient a b) : orient a (fun i => -b i) := by
  intro i
  simpa only [abs_neg] using h i

/-! ### The three symmetries preserve the packing constraints -/

lemma fits_T1 {x y a b : Fin 17 → ℝ} (h : fits x y a b) :
    fits (fun i => L - x i) y a (fun i => -b i) := by
  intro i
  dsimp only
  obtain ⟨h1, h2, h3, h4, h5⟩ := h i
  have e : L - (L - x i) = x i := by ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [neg_sq]; exact h1
  · simpa only [abs_neg] using h3
  · rw [abs_neg, e]; exact h2
  · simpa only [abs_neg] using h4
  · simpa only [abs_neg] using h5

lemma fits_T2 {x y a b : Fin 17 → ℝ} (h : fits x y a b) :
    fits x (fun i => L - y i) a (fun i => -b i) := by
  intro i
  dsimp only
  obtain ⟨h1, h2, h3, h4, h5⟩ := h i
  have e : L - (L - y i) = y i := by ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [neg_sq]; exact h1
  · simpa only [abs_neg] using h2
  · simpa only [abs_neg] using h3
  · simpa only [abs_neg] using h5
  · rw [abs_neg, e]; exact h4

lemma fits_T3 {x y a b : Fin 17 → ℝ} (h : fits x y a b) :
    fits y x a (fun i => -b i) := by
  intro i
  dsimp only
  obtain ⟨h1, h2, h3, h4, h5⟩ := h i
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [neg_sq]; exact h1
  · simpa only [abs_neg, add_comm] using h4
  · simpa only [abs_neg, add_comm] using h5
  · simpa only [abs_neg, add_comm] using h2
  · simpa only [abs_neg, add_comm] using h3

/-! ### The three symmetries preserve interior disjointness -/

lemma disj_T1 {x y a b : Fin 17 → ℝ} (h : disj x y a b) :
    disj (fun i => L - x i) y a (fun i => -b i) := by
  intro i j hij X Y hi hn
  exact h i j hij (L - X) Y
    ((inSq_T1 (x i) (y i) (a i) (b i) X Y).mp hi)
    ((inSq_T1 (x j) (y j) (a j) (b j) X Y).mp hn)

lemma disj_T2 {x y a b : Fin 17 → ℝ} (h : disj x y a b) :
    disj x (fun i => L - y i) a (fun i => -b i) := by
  intro i j hij X Y hi hn
  exact h i j hij X (L - Y)
    ((inSq_T2 (x i) (y i) (a i) (b i) X Y).mp hi)
    ((inSq_T2 (x j) (y j) (a j) (b j) X Y).mp hn)

lemma disj_T3 {x y a b : Fin 17 → ℝ} (h : disj x y a b) :
    disj y x a (fun i => -b i) := by
  intro i j hij X Y hi hn
  exact h i j hij Y X
    ((inSq_T3 (x i) (y i) (a i) (b i) X Y).mp hi)
    ((inSq_T3 (x j) (y j) (a j) (b j) X Y).mp hn)

end Conjectures.Cuts.Task0b4ac18e8a55a2a7ef127ac8_aux

open Conjectures.Cuts.Task0b4ac18e8a55a2a7ef127ac8_aux

theorem Conjectures.Cuts.Task0b4ac18e8a55a2a7ef127ac8 :
    (∃ (x1 : Fin (17 : ℕ) → ℝ) (x2 : Fin (17 : ℕ) → ℝ) (x3 : Fin (17 : ℕ) → ℝ) (x4 : Fin (17 : ℕ) → ℝ), (∀ (x5 : Fin (17 : ℕ)), x3 x5 ≥ |x4 x5|) ∧ (∀ (x5 : Fin (17 : ℕ)), x3 x5 ^ (2 : ℕ) + x4 x5 ^ (2 : ℕ) = (1 : ℝ) ∧ |x3 x5| + |x4 x5| ≤ (2 : ℝ) * x1 x5 ∧ |x3 x5| + |x4 x5| ≤ (2 : ℝ) * ((467553 / 100000 : ℝ) - x1 x5) ∧ |x3 x5| + |x4 x5| ≤ (2 : ℝ) * x2 x5 ∧ |x3 x5| + |x4 x5| ≤ (2 : ℝ) * ((467553 / 100000 : ℝ) - x2 x5)) ∧ ∀ (x5 x6 : Fin (17 : ℕ)), x5 ≠ x6 → ∀ (x8 x9 : ℝ), |x3 x5 * (x8 - x1 x5) + x4 x5 * (x9 - x2 x5)| < (1 / 2 : ℝ) ∧ |-x4 x5 * (x8 - x1 x5) + x3 x5 * (x9 - x2 x5)| < (1 / 2 : ℝ) → ¬(|x3 x6 * (x8 - x1 x6) + x4 x6 * (x9 - x2 x6)| < (1 / 2 : ℝ) ∧ |-x4 x6 * (x8 - x1 x6) + x3 x6 * (x9 - x2 x6)| < (1 / 2 : ℝ))) → ∃ (x2 : Fin (17 : ℕ) → ℝ) (x3 : Fin (17 : ℕ) → ℝ) (x4 : Fin (17 : ℕ) → ℝ) (x5 : Fin (17 : ℕ) → ℝ), (x2 (0 : Fin (17 : ℕ)) ≤ x3 (0 : Fin (17 : ℕ)) ∧ (2 : ℝ) * x3 (0 : Fin (17 : ℕ)) ≤ (467553 / 100000 : ℝ)) ∧ (∀ (x6 : Fin (17 : ℕ)), x4 x6 ≥ |x5 x6|) ∧ (∀ (x6 : Fin (17 : ℕ)), x4 x6 ^ (2 : ℕ) + x5 x6 ^ (2 : ℕ) = (1 : ℝ) ∧ |x4 x6| + |x5 x6| ≤ (2 : ℝ) * x2 x6 ∧ |x4 x6| + |x5 x6| ≤ (2 : ℝ) * ((467553 / 100000 : ℝ) - x2 x6) ∧ |x4 x6| + |x5 x6| ≤ (2 : ℝ) * x3 x6 ∧ |x4 x6| + |x5 x6| ≤ (2 : ℝ) * ((467553 / 100000 : ℝ) - x3 x6)) ∧ ∀ (x6 x7 : Fin (17 : ℕ)), x6 ≠ x7 → ∀ (x9 x10 : ℝ), |x4 x6 * (x9 - x2 x6) + x5 x6 * (x10 - x3 x6)| < (1 / 2 : ℝ) ∧ |-x5 x6 * (x9 - x2 x6) + x4 x6 * (x10 - x3 x6)| < (1 / 2 : ℝ) → ¬(|x4 x7 * (x9 - x2 x7) + x5 x7 * (x10 - x3 x7)| < (1 / 2 : ℝ) ∧ |-x5 x7 * (x9 - x2 x7) + x4 x7 * (x10 - x3 x7)| < (1 / 2 : ℝ)) := by
  rintro ⟨x1, x2, x3, x4, hor, hfits, hdisj⟩
  change orient x3 x4 at hor
  change fits x1 x2 x3 x4 at hfits
  change disj x1 x2 x3 x4 at hdisj
  -- Stage 1: make the first centre coordinate at most `L / 2`.
  obtain ⟨X, Y, A, B, hX, hor1, hfits1, hdisj1⟩ :
      ∃ (X Y A B : Fin 17 → ℝ), X 0 ≤ L / 2 ∧ orient A B ∧ fits X Y A B ∧ disj X Y A B := by
    by_cases hx : x1 0 ≤ L / 2
    · exact ⟨x1, x2, x3, x4, hx, hor, hfits, hdisj⟩
    · refine ⟨fun i => L - x1 i, x2, x3, fun i => -x4 i, by linarith, orient_T hor,
        fits_T1 hfits, disj_T1 hdisj⟩
  -- Stage 2: make the second centre coordinate at most `L / 2` as well.
  obtain ⟨X', Y', A', B', hX', hY', hor2, hfits2, hdisj2⟩ :
      ∃ (X' Y' A' B' : Fin 17 → ℝ), X' 0 ≤ L / 2 ∧ Y' 0 ≤ L / 2 ∧
        orient A' B' ∧ fits X' Y' A' B' ∧ disj X' Y' A' B' := by
    by_cases hy : Y 0 ≤ L / 2
    · exact ⟨X, Y, A, B, hX, hy, hor1, hfits1, hdisj1⟩
    · refine ⟨X, fun i => L - Y i, A, fun i => -B i, hX, by linarith, orient_T hor1,
        fits_T2 hfits1, disj_T2 hdisj1⟩
  -- Stage 3: swap the two coordinates if they are out of order.
  have hY2 : 2 * Y' 0 ≤ L := by linarith
  have hX2 : 2 * X' 0 ≤ L := by linarith
  by_cases hxy : X' 0 ≤ Y' 0
  · exact ⟨X', Y', A', B', ⟨hxy, hY2⟩, hor2, hfits2, hdisj2⟩
  · exact ⟨Y', X', A', fun i => -B' i, ⟨le_of_lt (lt_of_not_ge hxy), hX2⟩,
      orient_T hor2, fits_T3 hfits2, disj_T3 hdisj2⟩
