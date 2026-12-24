import Conjectures.CenterManuscripts.GoelRationalQuotients.G26Arch
import Conjectures.CenterManuscripts.GoelRationalQuotients.G25PrimeCut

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

variable {ι : Type} [Fintype ι] {a b : ι → ℚ} {B M n : ℕ} {s : List ℕ} {x : ℚ}
def augmented (x : ℚ) (b : ι → ℚ) (n : ℕ) : Option ι → ℚ
  | none => x
  | some i => b i ^ n
def equation (a : ι → ℚ) : Option ι → ℚ
  | none => 1
  | some i => -a i

def formCost (M : ℕ) := (M+1) * (M+1)
def vectorCost (B M : ℕ) := (M+1) * (quotientHeight B + M)
def normalBound (M : ℕ) := formCost M + relSize (M+1) (formCost M)
def archCut (B M : ℕ) := relAt (M+1) (formCost M) (B+M) (vectorCost B M)

theorem equation_value (x : ℚ) (a b : ι → ℚ) (n : ℕ) :
    equation a ⬝ᵥ augmented x b n = x - ∑ i, a i * b i ^ n := by
  simp [dotProduct,Fintype.sum_option,equation,augmented,neg_mul,sum_neg_distrib,sub_eq_add_neg]

theorem form_height (size : Fintype.card ι ≤ M) (ha : ∀ i, Box M (a i)) :
    affineAbsLogHeight (equation a) ≤ (formCost M:ℝ) := by
  apply box_vec (by simpa using size : Fintype.card (Option ι) ≤ M+1)
  rintro (_|i)
  · exact box_one (by omega)
  · exact (ha i).neg.mono (by omega)

theorem point_height (size : Fintype.card ι ≤ M) (hb : ∀ i, Box M (b i))
    (hx : absLogHeight₁ x ≤ n * (quotientHeight B:ℝ)) :
    absLogHeight (augmented x b n) ≤ n * (vectorCost B M:ℝ) := by
  have h (i : Option ι) : absLogHeight₁ (augmented x b n i) ≤
      n * ((quotientHeight B:ℝ) + M) := by
    cases i with
    | none => exact hx.trans (by gcongr; simp)
    | some j =>
      rw [augmented,absLogHeight₁_pow]
      exact mul_le_mul_of_nonneg_left ((hb j).height.trans
        (le_add_of_nonneg_left (by positivity))) (by positivity)
  have sz : Fintype.card (Option ι) ≤ M+1 := by simpa using size
  refine (absLogHeight_le_affineAbsLogHeight _).trans ((affineAbsLogHeight_le_mul sz h).trans_eq ?_)
  unfold vectorCost
  push_cast
  ring

theorem arch_relation (size : Fintype.card ι ≤ M) (ha : ∀ i, Box M (a i))
    (hb : ∀ i, Box M (b i)) (hp : ∀ i, 0 < b i)
    (hs : ∀ p ∈ s, p ≤ B) (good : GoodDen s x) (hn : archCut B M ≤ n)
    (hx : absLogHeight₁ x ≤ n * (quotientHeight B:ℝ))
    (close : |x - ∑ i, a i * b i ^ n| * (accuracy B:ℚ)^n ≤ |x|) :
    ∃ z ≠ 0, z ⬝ᵥ augmented x b n = 0 ∧ absLogHeight z ≤ normalBound M := by
  classical
  let L := equation a
  let u := augmented x b n
  have form := form_height size ha
  by_cases he : L ⬝ᵥ u = 0
  · refine ⟨L,fun hl ↦ ?_,he,(absLogHeight_le_affineAbsLogHeight _).trans
      (form.trans (Nat.cast_le.mpr (Nat.le_add_right ..)))⟩
    exact one_ne_zero (congrFun hl none : (1:ℚ) = 0)
  obtain ⟨S,hS⟩ := exists_smallPrimes (B+M)
  have unit (w : Place ℚ) (hw : w ∉ S) (i : Option ι) (hi : i ≠ none) :
      w.abs (u i) = 1 := by
    cases i with
    | none => exact False.elim (hi rfl)
    | some j =>
      have hu := hS.unit hw ((hb j).mono (Nat.le_add_left M B)) (hp j).ne'
      rw [show u (some j) = b j ^ n from rfl,map_pow,hu,one_pow]
  have loc := arch_close hS he hx (by simpa only [L,u,equation_value] using close)
  have small (w : Place ℚ) (hw : w ∉ S) : w.abs (u none) ≤ 1 :=
    hS.integral hw (fun p h ↦ (hs p h).trans (Nat.le_add_right ..)) good
  have sz : Fintype.card (Option ι) ≤ M+1 := by simpa using size
  obtain ⟨z,hz,eq,ht⟩ := small_relation hS (show L none ≠ 0 from one_ne_zero) unit
    sz form (point_height size hb hx) hn (Or.inl ⟨small,loc⟩)
  exact ⟨z,hz,eq,ht.trans (Nat.cast_le.mpr (Nat.le_add_left ..))⟩
end SparseRat
