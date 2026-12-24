import Conjectures.CenterManuscripts.GoelRationalQuotients.G20Relative

/-
SPDX-License-Identifier: Apache-2.0
Original proof using the effective subspace theorem in lsernau/abc-lean
at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Copyright 2026 Anthropic, PBC
https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16
Proof of the subspace theorem by Alpöge et al. with Claude, rewritten by
Luke Sernau with Claude. See the root file for the full Apache 2.0 license,
attribution and notices.
-/

open NumberField Finset
namespace SparseRat
variable {B : ℕ} {f g : ℕ → ℚ}

def geom (q : ℚ) : ℕ → ℚ
  | 0 => 0
  | j+1 => 1 + q * geom q j

def geomCost (A : ℕ) : ℕ → ℕ
  | 0 => 1
  | j+1 => 1 + productCost A (geomCost A j)

theorem geometric (q : ℚ) (m : ℕ) : (1-q) * geom q m = 1 - q^m := by
  induction m with
  | zero => simp [geom]
  | succ n ih =>
    rw [geom,pow_succ]
    linear_combination q * ih

theorem Series.geoSeries (hf : Series B f) (d : ℕ) :
    Series (geomCost B d) (fun n ↦ SparseRat.geom (f n) d) := by
  induction d with
  | zero => exact series_const (box_zero (le_refl 1))
  | succ m ih => exact (series_const (box_one (le_refl 1))).add (hf.mul ih)

def quotientHeight (B : ℕ) := valCost B + valCost B
def accuracy (B : ℕ) := 3^(quotientHeight B+1)
def approximationCost (B : ℕ) :=
  let T := productCost B (3^collectCost B)
  productCost T (geomCost (1+T) (prec (collectCost B) (accuracy B)))

theorem quotient_height (hf : Series B f) (hg : Series B g) {n : ℕ} (hn : 1 ≤ n) :
    absLogHeight₁ (f n / g n) ≤ n * (quotientHeight B : ℝ) := by
  rw [quotientHeight, Nat.cast_add, mul_add]
  exact (absLogHeight₁_div_le ..).trans (add_le_add (hf.height hn) (hg.height hn))

theorem Series.approx (hf : Series B f) (hg : Series B g) (h : g ≠ 0) :
    ∃ v : ℕ → ℚ, Series (approximationCost B) v ∧
      ∀ n, errStart (collectCost B) ≤ n → g n ≠ 0 →
        |f n / g n - v n| * (accuracy B : ℚ)^n ≤ |f n / g n| := by
  obtain ⟨t,ht,hq⟩ := hg.normalizer h
  have hs := (series_const (box_one (le_refl 1))).sub (hg.mul ht)
  let q (n : ℕ) := 1 - g n * t n
  let d := prec (collectCost B) (accuracy B)
  refine ⟨fun n ↦ f n * t n * geom (q n) d, (hf.mul ht).mul (hs.geoSeries d), ?_⟩
  intro n hn hg'
  have h₁ : f n / g n * (1 - q n) = f n * t n := by
    dsimp [q]
    field_simp
    ring
  have h₂ : f n / g n - f n * t n * geom (q n) d = f n / g n * q n ^ d := by
    rw [← h₁, mul_assoc, geometric]
    ring
  rw [h₂, abs_mul, abs_pow, mul_assoc]
  exact mul_le_of_le_one_right (abs_nonneg _) (hq _ n hn)
end SparseRat
