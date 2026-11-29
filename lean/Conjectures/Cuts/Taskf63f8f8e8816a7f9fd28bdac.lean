import Mathlib

/-!
Premise 1/2 of the cut of `L-square-packing-cut-1d8ecf60af75bcf6d8d03bd6`.

The hypothesis hands us seventeen tiles: unit frames `(x3 i, x4 i)` with `|x4 i| ≤ x3 i`
(hence `0 ≤ x3 i`), centres `(x1 i, x2 i)` inside the square of side `4661/1000`, and, for
each pair of indices, the separating-axis disjunction: one of the four edge normals of the two
unit squares separates the two closed tiles.  That is exactly the hypothesis of the separating
axis criterion for rectangles, so the very same seventeen tiles already form a packing: if a
point were inside two open tiles, then along each of the four normals the gap of the centres
would be strictly below `(1 + |dot| + |cross|)/2`, contradicting every branch of the
disjunction.  So the witnesses of the conclusion are the given data themselves.
-/

namespace Conjectures.Cuts.Taskf63f8f8e8816a7f9fd28bdac_aux

/-- Triangle bound for the three-term expansion of an axis projection. -/
lemma tri (p q r D C : ℝ) (hp : |p| < 1 / 2) (hq : |q| < 1 / 2) (hr : |r| < 1 / 2) :
    |p + D * q + C * r| < (1 + |D| + |C|) / 2 := by
  have h1 : |p + D * q + C * r| ≤ |p| + |D * q| + |C * r| := by
    calc |p + D * q + C * r| = |(p + D * q) + C * r| := rfl
      _ ≤ |p + D * q| + |C * r| := abs_add_le _ _
      _ ≤ |p| + |D * q| + |C * r| := by linarith [abs_add_le p (D * q)]
  rw [abs_mul, abs_mul] at h1
  have hq' : |D| * |q| ≤ |D| * (1 / 2) :=
    mul_le_mul_of_nonneg_left (le_of_lt hq) (abs_nonneg D)
  have hr' : |C| * |r| ≤ |C| * (1 / 2) :=
    mul_le_mul_of_nonneg_left (le_of_lt hr) (abs_nonneg C)
  linarith

/-- Separating-axis arithmetic: with two unit frames and a point inside both open tiles, the
gap of the centres along each of the four edge normals is strictly below the threshold. -/
lemma sep (a b c d dx1 dy1 dx2 dy2 : ℝ)
    (hab : a ^ 2 + b ^ 2 = 1) (hcd : c ^ 2 + d ^ 2 = 1)
    (hs1 : |a * dx1 + b * dy1| < 1 / 2) (ht1 : |-b * dx1 + a * dy1| < 1 / 2)
    (hs2 : |c * dx2 + d * dy2| < 1 / 2) (ht2 : |-d * dx2 + c * dy2| < 1 / 2) :
    |a * (dx1 - dx2) + b * (dy1 - dy2)| < (1 + |a * c + b * d| + |a * d - b * c|) / 2 ∧
    |-b * (dx1 - dx2) + a * (dy1 - dy2)| < (1 + |a * c + b * d| + |a * d - b * c|) / 2 ∧
    |c * (dx1 - dx2) + d * (dy1 - dy2)| < (1 + |a * c + b * d| + |a * d - b * c|) / 2 ∧
    |-d * (dx1 - dx2) + c * (dy1 - dy2)| < (1 + |a * c + b * d| + |a * d - b * c|) / 2 := by
  have hA : (a * c + b * d) * (c * dx2 + d * dy2) - (a * d - b * c) * (-d * dx2 + c * dy2) =
      (c ^ 2 + d ^ 2) * (a * dx2 + b * dy2) := by ring
  rw [hcd, one_mul] at hA
  have hB : (a * d - b * c) * (c * dx2 + d * dy2) + (a * c + b * d) * (-d * dx2 + c * dy2) =
      (c ^ 2 + d ^ 2) * (-b * dx2 + a * dy2) := by ring
  rw [hcd, one_mul] at hB
  have hC : (a * c + b * d) * (a * dx1 + b * dy1) + (a * d - b * c) * (-b * dx1 + a * dy1) =
      (a ^ 2 + b ^ 2) * (c * dx1 + d * dy1) := by ring
  rw [hab, one_mul] at hC
  have hD : -(a * d - b * c) * (a * dx1 + b * dy1) + (a * c + b * d) * (-b * dx1 + a * dy1) =
      (a ^ 2 + b ^ 2) * (-d * dx1 + c * dy1) := by ring
  rw [hab, one_mul] at hD
  have nD : |(-(a * c + b * d))| = |a * c + b * d| := abs_neg _
  have nC : |(-(a * d - b * c))| = |a * d - b * c| := abs_neg _
  refine ⟨?_, ?_, ?_, ?_⟩
  · have e : a * (dx1 - dx2) + b * (dy1 - dy2) =
        (a * dx1 + b * dy1) - (a * dx2 + b * dy2) := by ring
    rw [e, ← hA]
    have heq : (a * dx1 + b * dy1) -
        ((a * c + b * d) * (c * dx2 + d * dy2) - (a * d - b * c) * (-d * dx2 + c * dy2)) =
        (a * dx1 + b * dy1) + (-(a * c + b * d)) * (c * dx2 + d * dy2) +
          (a * d - b * c) * (-d * dx2 + c * dy2) := by ring
    rw [heq]
    have h := tri (a * dx1 + b * dy1) (c * dx2 + d * dy2) (-d * dx2 + c * dy2)
      (-(a * c + b * d)) (a * d - b * c) hs1 hs2 ht2
    rw [nD] at h
    linarith
  · have e : -b * (dx1 - dx2) + a * (dy1 - dy2) =
        (-b * dx1 + a * dy1) - (-b * dx2 + a * dy2) := by ring
    rw [e, ← hB]
    have heq : (-b * dx1 + a * dy1) -
        ((a * d - b * c) * (c * dx2 + d * dy2) + (a * c + b * d) * (-d * dx2 + c * dy2)) =
        (-b * dx1 + a * dy1) + (-(a * d - b * c)) * (c * dx2 + d * dy2) +
          (-(a * c + b * d)) * (-d * dx2 + c * dy2) := by ring
    rw [heq]
    have h := tri (-b * dx1 + a * dy1) (c * dx2 + d * dy2) (-d * dx2 + c * dy2)
      (-(a * d - b * c)) (-(a * c + b * d)) ht1 hs2 ht2
    rw [nC, nD] at h
    linarith
  · have e : c * (dx1 - dx2) + d * (dy1 - dy2) =
        (c * dx1 + d * dy1) - (c * dx2 + d * dy2) := by ring
    rw [e, ← hC]
    have heq : (a * c + b * d) * (a * dx1 + b * dy1) + (a * d - b * c) * (-b * dx1 + a * dy1) -
        (c * dx2 + d * dy2) =
        -((c * dx2 + d * dy2) + (-(a * c + b * d)) * (a * dx1 + b * dy1) +
          (-(a * d - b * c)) * (-b * dx1 + a * dy1)) := by ring
    rw [heq, abs_neg]
    have h := tri (c * dx2 + d * dy2) (a * dx1 + b * dy1) (-b * dx1 + a * dy1)
      (-(a * c + b * d)) (-(a * d - b * c)) hs2 hs1 ht1
    rw [nD, nC] at h
    exact h
  · have e : -d * (dx1 - dx2) + c * (dy1 - dy2) =
        (-d * dx1 + c * dy1) - (-d * dx2 + c * dy2) := by ring
    rw [e, ← hD]
    have heq : -(a * d - b * c) * (a * dx1 + b * dy1) + (a * c + b * d) * (-b * dx1 + a * dy1) -
        (-d * dx2 + c * dy2) =
        -((-d * dx2 + c * dy2) + (a * d - b * c) * (a * dx1 + b * dy1) +
          (-(a * c + b * d)) * (-b * dx1 + a * dy1)) := by ring
    rw [heq, abs_neg]
    have h := tri (-d * dx2 + c * dy2) (a * dx1 + b * dy1) (-b * dx1 + a * dy1)
      (a * d - b * c) (-(a * c + b * d)) ht2 hs1 ht1
    rw [nD] at h
    linarith

end Conjectures.Cuts.Taskf63f8f8e8816a7f9fd28bdac_aux

theorem Conjectures.Cuts.Taskf63f8f8e8816a7f9fd28bdac :
    ∀ (x1 x2 x3 x4 : Fin (17 : ℕ) → ℝ), (∀ (x5 : Fin (17 : ℕ)), x3 x5 ^ (2 : ℕ) + x4 x5 ^ (2 : ℕ) = (1 : ℝ) ∧ |x4 x5| ≤ x3 x5 ∧ x3 x5 + |x4 x5| ≤ (2 : ℝ) * x1 x5 ∧ x3 x5 + |x4 x5| ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - x1 x5) ∧ x3 x5 + |x4 x5| ≤ (2 : ℝ) * x2 x5 ∧ x3 x5 + |x4 x5| ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - x2 x5)) → (∀ (x6 x7 : Fin (17 : ℕ)), x6 ≠ x7 → ((1 : ℝ) + |x3 x6 * x3 x7 + x4 x6 * x4 x7| + |x3 x6 * x4 x7 - x4 x6 * x3 x7|) / (2 : ℝ) ≤ |x3 x6 * (x1 x7 - x1 x6) + x4 x6 * (x2 x7 - x2 x6)| ∨ ((1 : ℝ) + |x3 x6 * x3 x7 + x4 x6 * x4 x7| + |x3 x6 * x4 x7 - x4 x6 * x3 x7|) / (2 : ℝ) ≤ |-x4 x6 * (x1 x7 - x1 x6) + x3 x6 * (x2 x7 - x2 x6)| ∨ ((1 : ℝ) + |x3 x6 * x3 x7 + x4 x6 * x4 x7| + |x3 x6 * x4 x7 - x4 x6 * x3 x7|) / (2 : ℝ) ≤ |x3 x7 * (x1 x7 - x1 x6) + x4 x7 * (x2 x7 - x2 x6)| ∨ ((1 : ℝ) + |x3 x6 * x3 x7 + x4 x6 * x4 x7| + |x3 x6 * x4 x7 - x4 x6 * x3 x7|) / (2 : ℝ) ≤ |-x4 x7 * (x1 x7 - x1 x6) + x3 x7 * (x2 x7 - x2 x6)|) → (0 : ℝ) ≤ (4661 / 1000 : ℝ) ∧ ∃ (x7 : Fin (17 : ℕ) → ℝ) (x8 : Fin (17 : ℕ) → ℝ) (x9 : Fin (17 : ℕ) → ℝ) (x10 : Fin (17 : ℕ) → ℝ), (∀ (x11 : Fin (17 : ℕ)), x9 x11 ^ (2 : ℕ) + x10 x11 ^ (2 : ℕ) = (1 : ℝ) ∧ |x9 x11| + |x10 x11| ≤ (2 : ℝ) * x7 x11 ∧ |x9 x11| + |x10 x11| ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - x7 x11) ∧ |x9 x11| + |x10 x11| ≤ (2 : ℝ) * x8 x11 ∧ |x9 x11| + |x10 x11| ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - x8 x11)) ∧ ∀ (x11 x12 : Fin (17 : ℕ)), x11 ≠ x12 → ∀ (x14 x15 : ℝ), |x9 x11 * (x14 - x7 x11) + x10 x11 * (x15 - x8 x11)| < (1 / 2 : ℝ) ∧ |-x10 x11 * (x14 - x7 x11) + x9 x11 * (x15 - x8 x11)| < (1 / 2 : ℝ) → ¬(|x9 x12 * (x14 - x7 x12) + x10 x12 * (x15 - x8 x12)| < (1 / 2 : ℝ) ∧ |-x10 x12 * (x14 - x7 x12) + x9 x12 * (x15 - x8 x12)| < (1 / 2 : ℝ)) := by
  intro x1 x2 x3 x4 hbox hsep
  refine ⟨by norm_num, x1, x2, x3, x4, ?_, ?_⟩
  · intro i
    obtain ⟨hu, hv0, hv1, hv2, hv3, hv4⟩ := hbox i
    have ha : 0 ≤ x3 i := le_trans (abs_nonneg (x4 i)) hv0
    rw [abs_of_nonneg ha]
    exact ⟨hu, hv1, hv2, hv3, hv4⟩
  · intro i j hij X Y hXY hZ
    obtain ⟨b1, b2, b3, b4⟩ :=
      Conjectures.Cuts.Taskf63f8f8e8816a7f9fd28bdac_aux.sep (x3 i) (x4 i) (x3 j) (x4 j)
        (X - x1 i) (Y - x2 i) (X - x1 j) (Y - x2 j) (hbox i).1 (hbox j).1 hXY.1 hXY.2 hZ.1 hZ.2
    have eX : X - x1 i - (X - x1 j) = x1 j - x1 i := by ring
    have eY : Y - x2 i - (Y - x2 j) = x2 j - x2 i := by ring
    rw [eX, eY] at b1 b2 b3 b4
    rcases hsep i j hij with h | h | h | h
    · linarith
    · linarith
    · linarith
    · linarith
