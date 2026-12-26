import Mathlib
import Conjectures.Bsd.ClosureShaInitialV2.W4AnchorMap

/-!
p619 W4 Part 2 (`W1`-only ready, zero `★`, zero custom grammar, pure Mathlib + `W1`).

Verbatim pure-signature port of:
1. `OAI.NumberTheory.RankCircuits.Square.RowHt`
2. `OAI.NumberTheory.RankCircuits.Square.RowPrice`
3. `OAI.NumberTheory.RankCircuits.Square.Kit` (anchored onto `W1.{Arch,rdLog,hart}`)

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaInitialV2.W4

open Real NumberField Module
open Conjectures.Bsd.ShaInitialV2.W1

/-! ## 1. `RankCircuits.Square.RowHt` (verbatim) -/

section RowHtSec
variable {K α ι κ ρ : Type*} [Field K]

def logMax (f : α → ℝ) : ℝ := log (max 1 (⨆ a, f a))

theorem logMax_nonneg (f : α → ℝ) : 0 ≤ logMax f :=
  log_nonneg (le_max_left ..)

theorem logMax_le [Finite α] {f : α → ℝ} {r : ℝ} :
    logMax f ≤ r ↔ 0 ≤ r ∧ ∀ a, f a ≤ exp r := by
  rw [logMax, log_le_iff_le_exp (by positivity), max_le_iff, one_le_exp_iff]
  rcases isEmpty_or_nonempty α with h | h
  · simp [(exp_pos r).le]
  · rw [ciSup_le_iff (Set.finite_range f).bddAbove]

def house (x : K) : ℝ := logMax (fun σ : Arch K => ‖σ x‖)

def Integral (A : Matrix ι κ K) : Prop := ∀ i j, IsIntegral ℤ (A i j)

def rowHt (A : Matrix ι κ K) : ℝ :=
  logMax fun z : Arch K × ι => ∑' j, ‖z.1 (A z.2 j)‖

theorem house_nonneg (x : K) : 0 ≤ house x := logMax_nonneg _
theorem rowHt_nonneg (A : Matrix ι κ K) : 0 ≤ rowHt A := logMax_nonneg _

theorem integral_zero : Integral (0 : Matrix ι κ K) := fun _ _ => isIntegral_zero

theorem Integral.add {A B : Matrix ι κ K} (ha : Integral A) (hb : Integral B) :
    Integral (A + B) := fun i j => (ha i j).add (hb i j)

theorem Integral.neg {A : Matrix ι κ K} (ha : Integral A) :
    Integral (-A) := fun i j => (ha i j).neg

theorem Integral.smul {A : Matrix ι κ K} (ha : Integral A) {x : K} (hx : IsIntegral ℤ x) :
    Integral (x • A) := fun i j => hx.mul (ha i j)

theorem Integral.mul [Fintype κ] {A : Matrix ι κ K} {B : Matrix κ ρ K}
    (ha : Integral A) (hb : Integral B) : Integral (A * B) := by
  intro i j; rw [Matrix.mul_apply]
  exact IsIntegral.sum _ (fun l _ => (ha i l).mul (hb l j))

theorem integral_one [DecidableEq ι] : Integral (1 : Matrix ι ι K) := by
  intro i j; rw [Matrix.one_apply]
  by_cases h : i = j
  · simp [h, isIntegral_one]
  · simp [h, isIntegral_zero]

variable [NumberField K]

theorem house_le {x : K} {r : ℝ} :
    house x ≤ r ↔ 0 ≤ r ∧ ∀ σ : Arch K, ‖σ x‖ ≤ exp r := logMax_le

theorem le_house (σ : Arch K) (x : K) : ‖σ x‖ ≤ exp (house x) :=
  (house_le.mp le_rfl).2 σ

theorem house_zero : house (0 : K) = 0 :=
  le_antisymm (by simp [house_le]) (house_nonneg _)

theorem house_one : house (1 : K) = 0 :=
  le_antisymm (by simp [house_le]) (house_nonneg _)

theorem house_mul (x y : K) : house (x * y) ≤ house x + house y := by
  refine house_le.mpr ⟨add_nonneg (house_nonneg _) (house_nonneg _), fun σ => ?_⟩
  rw [map_mul, norm_mul, exp_add]
  exact mul_le_mul (le_house ..) (le_house ..) (norm_nonneg _) (exp_pos _).le

variable [Finite ι]

theorem rowHt_le [Fintype κ] {A : Matrix ι κ K} {r : ℝ} :
    rowHt A ≤ r ↔ 0 ≤ r ∧ ∀ (σ : Arch K) i, ∑ j, ‖σ (A i j)‖ ≤ exp r := by
  simp only [rowHt, logMax_le, tsum_fintype, Prod.forall]

theorem le_rowHt [Fintype κ] (A : Matrix ι κ K) (σ : Arch K) (i : ι) :
    ∑ j, ‖σ (A i j)‖ ≤ exp (rowHt A) := (rowHt_le.mp le_rfl).2 σ i

theorem rowHt_mul [Fintype κ] [Finite ρ] (A : Matrix ι κ K) (B : Matrix κ ρ K) :
    rowHt (A * B) ≤ rowHt A + rowHt B := by
  cases nonempty_fintype ρ
  refine rowHt_le.mpr ⟨add_nonneg (rowHt_nonneg _) (rowHt_nonneg _), fun σ i => ?_⟩
  simp only [Matrix.mul_apply, map_sum, map_mul, exp_add]
  apply (Finset.sum_le_sum fun j _ => norm_sum_le ..).trans
  rw [Finset.sum_comm]
  simp only [norm_mul, ← Finset.mul_sum]
  apply (Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (le_rowHt ..) (norm_nonneg _)).trans
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (le_rowHt ..) (exp_pos _).le

theorem rowHt_one [DecidableEq ι] : rowHt (1 : Matrix ι ι K) = 0 := by
  cases nonempty_fintype ι
  apply le_antisymm _ (rowHt_nonneg _)
  simp [rowHt_le, Matrix.one_apply, apply_ite]

theorem rowHt_zero [Finite κ] : rowHt (0 : Matrix ι κ K) = 0 := by
  cases nonempty_fintype κ
  exact le_antisymm (by simp [rowHt_le]) (rowHt_nonneg _)

theorem rowHt_neg [Finite κ] (A : Matrix ι κ K) : rowHt (-A) = rowHt A := by
  cases nonempty_fintype κ
  simp only [rowHt, Matrix.neg_apply, map_neg, norm_neg]

end RowHtSec

/-! ## 2. `RankCircuits.Square.RowPrice` (verbatim) -/

section RowPriceSec
variable {K α ι κ : Type*} [Field K]

structure Clear (A : Matrix ι κ K) (b : K) (r : ℝ) : Prop where
  ne : b ≠ 0
  whole : IsIntegral ℤ b
  integral : Integral (b • A)
  house : ShaInitialV2.W4.house b ≤ r
  row : rowHt (b • A) ≤ r

def commonPrice (A : α → Matrix ι κ K) : ℝ :=
  sInf {r | ∃ b, ∀ i, Clear (A i) b r}

def rowPrice (A : Matrix ι κ K) : ℝ :=
  commonPrice (fun (_ : Unit) => A)

theorem Clear.nonneg {A : Matrix ι κ K} {b : K} {r : ℝ} (h : Clear A b r) : 0 ≤ r :=
  (house_nonneg _).trans h.house

theorem Clear.mono {A : Matrix ι κ K} {b : K} {r s : ℝ} (h : Clear A b r) (hrs : r ≤ s) :
    Clear A b s :=
  { h with house := h.house.trans hrs, row := h.row.trans hrs }

theorem commonPrice_le [Nonempty α] {F : α → Matrix ι κ K} {b : K} {r : ℝ}
    (h : ∀ i, Clear (F i) b r) : commonPrice F ≤ r :=
  csInf_le ⟨0, fun _ ⟨_, e⟩ => (e (Classical.arbitrary α)).nonneg⟩ ⟨b, h⟩

theorem Clear.rowPrice_le {A : Matrix ι κ K} {b : K} {r : ℝ} (h : Clear A b r) :
    rowPrice A ≤ r := commonPrice_le fun _ => h

end RowPriceSec

/-! ## 3. `RankCircuits.Square.Kit` (verbatim, anchored onto `W1.{Arch,rdLog,hart}`) -/

section KitSec
open scoped NumberField Classical

def scaleCost (K : Type) [Field K] [NumberField K] : ℝ :=
  2 + log (finrank ℚ K) + rdLog K

def harMat {K : Type} [Field K] [NumberField K]
    (b : Module.Basis (Arch K) ℤ (𝓞 K)) : Matrix (Arch K) (Arch K) ℝ :=
  Matrix.of fun i j => hart i ((b j : 𝓞 K) : K)

structure Kit (K : Type) [Field K] [NumberField K] where
  b : Module.Basis (Arch K) ℤ (𝓞 K)
  inv : Matrix (Arch K) (Arch K) ℝ
  inv_mul : inv * harMat b = 1
  cost : ℝ
  nonneg : 0 ≤ cost
  forward (i j : Arch K) : |harMat b i j| ≤ exp cost
  back (i j : Arch K) : |inv i j| ≤ exp cost

def Calibrates : Prop :=
  ∃ d : ℕ, ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K],
    ∃ k : Kit K, k.cost ≤ scaleCost K ^ d

end KitSec

end Conjectures.Bsd.ShaInitialV2.W4
