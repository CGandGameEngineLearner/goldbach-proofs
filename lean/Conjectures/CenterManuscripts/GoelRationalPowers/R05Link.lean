import Conjectures.CenterManuscripts.GoelRationalPowers.R04Approx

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
namespace SparseRat.Power

open Module Real
variable {K : IntermediateField ℚ ℝ} [NumberField K]
  {ι : Type} [Fintype ι] {u : K} {x : ℚ} {a b : ι → ℚ}
  {B d M n : ℕ} {f : ℕ → ℚ}

noncomputable def rootForm (u : K) (a : ι → ℚ) : Option ι → K
  | none => 1
  | some i => -(u * (a i:K))

def rootCost (B M : ℕ) := (M+1) * (B+M)
def linkSize (B M d : ℕ) :=
  traceCost (M+1) d (rootCost B M) +
    traceCost (M+1) d (relSize (M+1) (rootCost B M))
def linkAt (B M d : ℕ) :=
  fieldAt (M+1) d (rootCost B M) B (B+M) (vectorCost B M)

theorem form_bound (size : Fintype.card ι ≤ M) (ha : ∀ i, Box M (a i))
    (hu : absLogHeight₁ u ≤ B) :
    affineAbsLogHeight (rootForm u a) ≤ rootCost B M := by
  have h (i) : absLogHeight₁ (rootForm u a i) ≤ (B:ℝ)+M := by
    cases i with
    | none => simp [rootForm]; positivity
    | some i =>
      rw [rootForm,absLogHeight₁_neg]
      refine (absLogHeight₁_mul_le _ _).trans (add_le_add hu ?_)
      rw [← eq_ratCast (algebraMap ℚ K),absLogHeight₁_map]
      exact (ha i).height
  have sz : Fintype.card (Option ι) ≤ M+1 := by simpa using size
  exact (affineAbsLogHeight_le_mul sz h).trans_eq (by simp [rootCost])

omit [NumberField K] in
theorem root_value (u : K) (x : ℚ) (a b : ι → ℚ) (n : ℕ) :
    K.val (rootForm u a ⬝ᵥ (fun i ↦ (augmented x b n i:K))) =
      (x:ℝ) - (u:ℝ) * (↑(∑ i, a i * b i ^ n):ℝ) := by
  simp only [dotProduct,Fintype.sum_option,rootForm,augmented,one_mul,map_add,
    map_sum,map_ratCast,map_mul,map_neg,Rat.cast_sum,Rat.cast_mul,Rat.cast_pow]
  rw [mul_sum,sub_eq_add_neg,← sum_neg_distrib]
  refine congrArg (_ + ·) (sum_congr rfl fun i _ ↦ ?_)
  rw [neg_mul,mul_assoc]
  rfl

theorem link (size : Fintype.card ι ≤ M) (ha : ∀ i, Box M (a i))
    (hb : ∀ i, Box M (b i)) (hp : ∀ i, 0 < b i)
    (hf : Series B f) (hd : 0 < d) (hx : f n = x^d) (hn : 1 ≤ n)
    (hu : absLogHeight₁ u ≤ B) (hdeg : finrank ℚ K ≤ d)
    (disc : log |(discr K : ℝ)| ≤ discrBound d B)
    (large : linkAt B M d ≤ n)
    (close : |(↑|x|:ℝ) - (u:ℝ) * (↑(∑ i, a i * b i ^ n):ℝ)| *
      (powAcc d B:ℝ)^n ≤ |(↑|x|:ℝ)|) :
    ∃ z ≠ 0, z ⬝ᵥ augmented |x| b n = 0 ∧ absLogHeight z ≤ linkSize B M d := by
  classical
  let L := rootForm u a
  let p := augmented |x| b n
  have form : affineAbsLogHeight L ≤ rootCost B M := form_bound size ha hu
  have sz : Fintype.card (Option ι) ≤ M+1 := by simpa using size
  have nz : L none ≠ 0 := one_ne_zero
  by_cases he : L ⬝ᵥ (fun i ↦ (p i:K)) = 0
  · have ne : L ≠ 0 := fun e ↦ nz (congrFun e none)
    obtain ⟨z,hz,eq,ht⟩ := descend sz hdeg ne he
      ((absLogHeight_le_affineAbsLogHeight _).trans form)
    exact ⟨z,hz,eq,ht.trans (Nat.cast_le.mpr (Nat.le_add_right ..))⟩
  obtain ⟨S,hS⟩ := cover_exists (K := K) (B+M)
  have unit (w : Place K) (hw : w ∉ S) (i : Option ι) (hi : i ≠ none) :
      w.abs (p i:K) = 1 := by
    cases i with
    | none => exact False.elim (hi rfl)
    | some j =>
      have h := hS.unit hw ((hb j).mono (Nat.le_add_left M B)) (hp j).ne'
      rw [show p (some j) = b j ^ n from rfl,Rat.cast_pow,map_pow,h,one_pow]
  have hheight := power_height hf hd hn hx
  have hclose := arch_estimate hS.1 he hdeg hheight (by
    change |K.val _| * _ ≤ _
    unfold L p
    rw [root_value]
    exact close)
  have small (w : Place K) (hw : w ∉ S) : w.abs (p none:K) ≤ 1 := by
    have h := hS.integral_root hw (hf.mono (Nat.le_add_right ..)) hd hx
    change w.abs (↑|x|:K) ≤ _
    rcases le_total 0 x with h'|h'
    · rwa [abs_of_nonneg h']
    · rwa [abs_of_nonpos h',Rat.cast_neg,AbsoluteValue.map_neg]
  obtain ⟨z,hz,eq,ht⟩ := field_relation hS nz unit sz form hdeg disc
    (point_height size hb hheight) large small hclose
  exact ⟨z,hz,eq,ht.trans (Nat.cast_le.mpr (Nat.le_add_left ..))⟩

end SparseRat.Power
