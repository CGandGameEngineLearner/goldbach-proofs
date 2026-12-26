import Conjectures.Goldbach.GouFunctionFieldSignedLongDivisor.LongDivisor.FrozenDefs

/-!
# Exact Three-Region Grid Decomposition and Unconditional Region 1 Bound

Decomposes `GFGStep.selectedTail n N (frozenK n)` (which equals `-frozenSum F (n + 1) N`)
into three exact sub-grids with zero dependence on `Huge(q)` or `outerCut`:
- **Region 1** (`0 ≤ k ≤ rayCut n`, `γ ≤ 527/1150 ≈ 0.45826`): Grid 1 (`grid n N j k false`).
  Unconditionally bounded by `C(F) * target (q F) n` for ALL odd `q ≥ 4` (hence `q ≥ 10^12`)
  directly via `GFGStep.first_block` (`DPart5.lean`).
- **Region 2** (`rayCut n < k ≤ midCut`, `0.458 < γ ≤ mid`): Grid 1 reflected to `grid n N j (n - k) true`
  for `maskedMix` / `mixed_grid`.
- **Region 3** (`midCut < k ≤ n`, `mid < γ ≤ 1`): Grid 2 (`grid n N j (n - k) true`) for
  two-point affine Möbius sums.
-/

noncomputable section
open scoped Classical BigOperators
open Polynomial Finset GFG GFGStep

namespace LongDivisor

variable {F : Type} [Field F] [Fintype F]

/-- Region 1 (`0 ≤ k ≤ rayCut n`): coincides with `GFGStep.firstBlock`. -/
def region1Sum (n : ℕ) (N : F[X]) (K : ℕ) : ℝ :=
  GFGStep.firstBlock n N K

/-- Region 2 (`rayCut n < k ≤ m`): intermediate range for `maskedMix` / `mixed_grid`. -/
def region2Sum (n : ℕ) (N : F[X]) (K m : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc (K + 1) (n + 1),
    ∑ k ∈ Finset.Icc (GFGStep.rayCut n + 1) m,
      (j : ℝ) * (k : ℝ) * GFG.grid n N j (n - k) true

/-- Region 3 (`m < k ≤ n`): high-`k` range for Grid 2 (`TwoPoint`). -/
def region3Sum (n : ℕ) (N : F[X]) (K m : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc (K + 1) (n + 1),
    ∑ k ∈ Finset.Icc (m + 1) n,
      (j : ℝ) * (k : ℝ) * GFG.grid n N j (n - k) true

theorem secondBlock_split (n : ℕ) (N : F[X]) (K m : ℕ)
    (hm1 : GFGStep.rayCut n ≤ m) (hm2 : m ≤ n) :
    GFGStep.secondBlock n N K = region2Sum n N K m + region3Sum n N K m := by
  unfold GFGStep.secondBlock region2Sum region3Sum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hdisj : Disjoint (Finset.Icc (GFGStep.rayCut n + 1) m) (Finset.Icc (m + 1) n) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have h1 := (Finset.mem_Icc.mp hx1).2
    have h2 := (Finset.mem_Icc.mp hx2).1
    omega
  have hunion : Finset.Icc (GFGStep.rayCut n + 1) n =
      Finset.Icc (GFGStep.rayCut n + 1) m ∪ Finset.Icc (m + 1) n := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  rw [hunion, Finset.sum_union hdisj]

/-- Exact identity splitting the frozen long-divisor sum into Regions 1, 2, and 3. -/
theorem selectedTail_eq_three_regions {n : ℕ} {N : F[X]} (hN : N ∈ GFG.M F (n + 1))
    (K m : ℕ) (hm1 : GFGStep.rayCut n ≤ m) (hm2 : m ≤ n) :
    GFGStep.selectedTail n N K =
      region1Sum n N K + region2Sum n N K m + region3Sum n N K m := by
  rw [GFGStep.selected_blocks hN K, secondBlock_split n N K m hm1 hm2]
  unfold region1Sum
  ring

theorem highCut_le_frozenK (n : ℕ) : GFGStep.highCut n ≤ frozenK n := by
  unfold GFGStep.highCut frozenK
  omega

/-- **Region 1** (`0 ≤ k ≤ rayCut n`) is unconditionally bounded by `C(F) * q^(23d/24)`
for EVERY finite field `F` with `4 ≤ q` (in particular all odd `q ≥ 10^12`). -/
theorem region1_uniform_bound (hr : 4 ≤ GFG.q F) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ N ∈ GFG.M F (n + 1),
      |region1Sum n N (frozenK n)| ≤ C * GFG.target (GFG.q F) n := by
  obtain ⟨C, hC, h⟩ := GFGStep.first_block (F := F) hr
  exact ⟨C, hC, fun n hn N hN => h n hn N hN (frozenK n) (highCut_le_frozenK n)⟩

/-- Combining Region 1, Region 2, and Region 3 uniform bounds for `n ≥ n₀` with the
trivial finite initial-segment bound `3 ≤ d ≤ n₀` yields the full uniform bound for all `d ≥ 3`. -/
theorem combine_three_regions (F : Type) [Field F] [Fintype F]
    (n₀ : ℕ) (_hn₀ : 2 ≤ n₀) (m : ℕ → ℕ)
    (hm : ∀ n, n₀ ≤ n → GFGStep.rayCut n ≤ m n ∧ m n ≤ n)
    {C₁ C₂ C₃ : ℝ} (_hC₁ : 0 < C₁) (_hC₂ : 0 < C₂) (_hC₃ : 0 < C₃)
    (h1 : ∀ n, n₀ ≤ n → ∀ N ∈ GFG.M F (n + 1),
      |region1Sum n N (frozenK n)| ≤ C₁ * GFG.target (GFG.q F) n)
    (h2 : ∀ n, n₀ ≤ n → ∀ N ∈ GFG.M F (n + 1),
      |region2Sum n N (frozenK n) (m n)| ≤ C₂ * GFG.target (GFG.q F) n)
    (h3 : ∀ n, n₀ ≤ n → ∀ N ∈ GFG.M F (n + 1),
      |region3Sum n N (frozenK n) (m n)| ≤ C₃ * GFG.target (GFG.q F) n) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 3 ≤ d → ∀ N ∈ frozenM F d,
      |frozenSum F d N| ≤ C * (Fintype.card F : ℝ) ^ ((23 : ℝ) * d / 24) := by
  obtain ⟨C₀, hC₀, hsmall⟩ := small_d_uniform_bound F n₀
  refine ⟨max C₀ (C₁ + C₂ + C₃), lt_of_lt_of_le hC₀ (le_max_left _ _), fun d hd N hN => ?_⟩
  by_cases hle : d ≤ n₀
  · refine (hsmall d hd hle N hN).trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · have hn : n₀ ≤ d - 1 := by omega
    have hd1 : d - 1 + 1 = d := by omega
    have hN' : N ∈ GFG.M F (d - 1 + 1) := by
      rw [hd1, ← frozenM_eq]; exact hN
    obtain ⟨hm1, hm2⟩ := hm (d - 1) hn
    rw [abs_frozenSum_eq_selectedTail F (by omega : 1 ≤ d) N,
      selectedTail_eq_three_regions hN' (frozenK (d - 1)) (m (d - 1)) hm1 hm2,
      ← target_eq_frozen_rpow F (by omega : 1 ≤ d)]
    have hb1 := h1 (d - 1) hn N hN'
    have hb2 := h2 (d - 1) hn N hN'
    have hb3 := h3 (d - 1) hn N hN'
    set a := region1Sum (d - 1) N (frozenK (d - 1))
    set b := region2Sum (d - 1) N (frozenK (d - 1)) (m (d - 1))
    set c := region3Sum (d - 1) N (frozenK (d - 1)) (m (d - 1))
    have htri : |a + b + c| ≤ (C₁ + C₂ + C₃) * GFG.target (GFG.q F) (d - 1) := by
      have h_ab := abs_add_le a b
      have h_abc := abs_add_le (a + b) c
      linarith
    have ht_nn : 0 ≤ GFG.target (GFG.q F) (d - 1) := by
      unfold GFG.target GFG.q; positivity
    exact htri.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) ht_nn)

end LongDivisor
