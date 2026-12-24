import Conjectures.Cuts.Refute6c680ab9592b8aa72db0d867.Part016
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Int.Interval
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-
Adapted from the Mikhail Ivanov formal Baillie–PSW proof.
MIT License

Copyright (c) 2026 Mikhail Ivanov

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

/- Adapted from BPSW.MarkColor in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators
open BPSW.MarkEuler BPSW.PrimeModel BPSW.ShortPair

namespace BPSW.MarkColor

set_option maxHeartbeats 650000 in
def part (x y c : ℕ) : Finset ℕ :=
  (band x y).filter (fun p => p % 10 = c)

set_option maxHeartbeats 650000 in
theorem mem_part {x y c p : ℕ} : p ∈ part x y c ↔ p ∈ band x y ∧ p % 10 = c :=
  Finset.mem_filter

set_option maxHeartbeats 650000 in
private theorem residue {p : ℕ} (hp : p.Prime) (hlarge : 7 ≤ p) :
    p % 10 = 1 ∨ p % 10 = 3 ∨ p % 10 = 7 ∨ p % 10 = 9 := by
  have hn2 : ¬ 2 ∣ p := fun h => by
    rcases (Nat.dvd_prime hp).mp h with h | h <;> omega
  have hn5 : ¬ 5 ∣ p := fun h => by
    rcases (Nat.dvd_prime hp).mp h with h | h <;> omega
  rw [Nat.dvd_iff_mod_eq_zero] at hn2 hn5
  omega

set_option maxHeartbeats 650000 in
private theorem large {x y p : ℕ} (hx : 8 ≤ x) (hp : p ∈ band x y) : 7 ≤ p := by
  have hpx := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
  omega

set_option maxHeartbeats 650000 in
private theorem disj_part {x y a b : ℕ} (hab : a ≠ b) :
    Disjoint (part x y a) (part x y b) := by
  apply Finset.disjoint_left.mpr
  intro p ha hb
  exact hab ((mem_part.mp ha).2.symm.trans (mem_part.mp hb).2)

set_option maxHeartbeats 650000 in
private theorem model_limits {S : Finset ℕ} (hS : ∀ p ∈ S, 5 ≤ p) :
    0 ≤ model S inv ∧ model S inv ≤ 1 := by
  have h (p : ℕ) (hp : p ∈ S) : (0:ℝ) ≤ 1 - inv p ∧ 1 - inv p ≤ 1 := by
    have hp5 : (5:ℝ) ≤ p := by exact_mod_cast hS p hp
    have hp0 : (0:ℝ) ≤ p := by linarith
    unfold inv
    exact ⟨sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) hp0),
      sub_le_self _ (div_nonneg zero_le_one hp0)⟩
  unfold model
  refine ⟨Finset.prod_nonneg (fun p hp => (h p hp).1), ?_⟩
  calc
    _ ≤ ∏ _p ∈ S, (1:ℝ) :=
      Finset.prod_le_prod₀ (fun p hp => (h p hp).1) (fun p hp => (h p hp).2)
    _ = 1 := Finset.prod_const_one

set_option maxHeartbeats 650000 in
theorem choose {x y : ℕ} (hx : 8 ≤ x) (hxy : x ≤ y) :
    ∃ c : ℕ, (c = 1 ∨ c = 3 ∨ c = 7 ∨ c = 9) ∧
      let S := part x y c
      S ⊆ band x y ∧ (∀ p ∈ S, p % 10 = c) ∧
      MassClass.V y / MassClass.V x ≤ model S inv ∧
      (model S inv)^4 ≤ MassClass.V y / MassClass.V x ∧
      (MarkModel.E S)^4 ≤ MassClass.V y / MassClass.V x := by
  let S1 := part x y 1
  let S3 := part x y 3
  let S7 := part x y 7
  let S9 := part x y 9
  have hu : (S1 ∪ S3) ∪ (S7 ∪ S9) = band x y := by
    ext p
    simp only [Finset.mem_union, S1, S3, S7, S9, mem_part]
    constructor
    · rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | (⟨hp, _⟩ | ⟨hp, _⟩)) <;> exact hp
    · intro hp
      rcases residue (Finset.mem_filter.mp hp).2 (large hx hp) with h | h | h | h
      · exact Or.inl (Or.inl ⟨hp, h⟩)
      · exact Or.inl (Or.inr ⟨hp, h⟩)
      · exact Or.inr (Or.inl ⟨hp, h⟩)
      · exact Or.inr (Or.inr ⟨hp, h⟩)
  have hd13 : Disjoint S1 S3 := disj_part (by decide)
  have hd79 : Disjoint S7 S9 := disj_part (by decide)
  have hd12 : Disjoint (S1 ∪ S3) (S7 ∪ S9) :=
    Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_right.mpr ⟨disj_part (by decide), disj_part (by decide)⟩,
       Finset.disjoint_union_right.mpr ⟨disj_part (by decide), disj_part (by decide)⟩⟩
  let R := MassClass.V y / MassClass.V x
  let A1 := model S1 inv
  let A3 := model S3 inv
  let A7 := model S7 inv
  let A9 := model S9 inv
  have hR : R = (A1 * A3) * (A7 * A9) := calc
    _ = model (band x y) inv := (ratio (by omega : 2 ≤ x) hxy).symm
    _ = model ((S1 ∪ S3) ∪ (S7 ∪ S9)) inv := congrArg (fun S => model S inv) hu.symm
    _ = model (S1 ∪ S3) inv * model (S7 ∪ S9) inv := by unfold model; exact Finset.prod_union hd12
    _ = (A1 * A3) * (A7 * A9) := by
      unfold A1 A3 A7 A9 model
      rw [Finset.prod_union hd13, Finset.prod_union hd79]
  have hlarge (c : ℕ) : ∀ p ∈ part x y c, 5 ≤ p :=
    fun p hp => (show 5 ≤ 7 by decide).trans (large hx (mem_part.mp hp).1)
  have h1 := model_limits (hlarge 1)
  have h3 := model_limits (hlarge 3)
  have h7 := model_limits (hlarge 7)
  have h9 := model_limits (hlarge 9)
  have finish (c : ℕ) (hc : c = 1 ∨ c = 3 ∨ c = 7 ∨ c = 9)
      (hl : R ≤ model (part x y c) inv) (hh : (model (part x y c) inv)^4 ≤ R) :
      ∃ c : ℕ, (c = 1 ∨ c = 3 ∨ c = 7 ∨ c = 9) ∧
        let S := part x y c
        S ⊆ band x y ∧ (∀ p ∈ S, p % 10 = c) ∧ R ≤ model S inv ∧
        (model S inv)^4 ≤ R ∧ (MarkModel.E S)^4 ≤ R := by
    refine ⟨c, hc, fun p hp => (mem_part.mp hp).1, fun p hp => (mem_part.mp hp).2, hl, hh, ?_⟩
    have he := E_le (S := part x y c) (fun p hp => (show 2 ≤ 5 by decide).trans (hlarge c p hp))
    exact (pow_le_pow_left₀ (MarkModel.E_nonneg (hlarge c)) he 4).trans hh
  have pick (u v w z : ℝ) (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1)
      (hw : 0 ≤ w ∧ w ≤ 1) (hz : 0 ≤ z ∧ z ≤ 1)
      (huv : u ≤ v) (huw : u ≤ w) (huz : u ≤ z) :
      u * v * w * z ≤ u ∧ u ^ 4 ≤ u * v * w * z := by
    constructor
    · have hvw : v * w ≤ 1 := mul_le_one₀ hv.2 hw.1 hw.2
      have hvwz : v * w * z ≤ 1 := mul_le_one₀ hvw hz.1 hz.2
      have : u * v * w * z = u * (v * w * z) := by ring
      rw [this]
      exact mul_le_of_le_one_right hu.1 hvwz
    · have h1' : u * u ≤ u * v := mul_le_mul_of_nonneg_left huv hu.1
      have h2' : u * u * u ≤ u * v * w := mul_le_mul h1' huw hu.1 (mul_nonneg hu.1 hv.1)
      have h3' : u * u * u * u ≤ u * v * w * z :=
        mul_le_mul h2' huz hu.1 (mul_nonneg (mul_nonneg hu.1 hv.1) hw.1)
      simpa only [show u ^ 4 = u * u * u * u by ring] using h3'
  by_cases h13 : A1 ≤ A3
  · by_cases h17 : A1 ≤ A7
    · by_cases h19 : A1 ≤ A9
      · obtain ⟨hl, hh⟩ := pick A1 A3 A7 A9 h1 h3 h7 h9 h13 h17 h19
        exact finish 1 (Or.inl rfl) (by rw [hR]; linarith) (by rw [hR]; linarith)
      · have h91 : A9 ≤ A1 := le_of_not_ge h19
        obtain ⟨hl, hh⟩ := pick A9 A1 A3 A7 h9 h1 h3 h7 h91 (h91.trans h13) (h91.trans h17)
        exact finish 9 (Or.inr (Or.inr (Or.inr rfl))) (by rw [hR]; linarith) (by rw [hR]; linarith)
    · have h71 : A7 ≤ A1 := le_of_not_ge h17
      by_cases h79 : A7 ≤ A9
      · obtain ⟨hl, hh⟩ := pick A7 A1 A3 A9 h7 h1 h3 h9 h71 (h71.trans h13) h79
        exact finish 7 (Or.inr (Or.inr (Or.inl rfl))) (by rw [hR]; linarith) (by rw [hR]; linarith)
      · have h97 : A9 ≤ A7 := le_of_not_ge h79
        obtain ⟨hl, hh⟩ := pick A9 A1 A3 A7 h9 h1 h3 h7 (h97.trans h71) ((h97.trans h71).trans h13) h97
        exact finish 9 (Or.inr (Or.inr (Or.inr rfl))) (by rw [hR]; linarith) (by rw [hR]; linarith)
  · have h31 : A3 ≤ A1 := le_of_not_ge h13
    by_cases h37 : A3 ≤ A7
    · by_cases h39 : A3 ≤ A9
      · obtain ⟨hl, hh⟩ := pick A3 A1 A7 A9 h3 h1 h7 h9 h31 h37 h39
        exact finish 3 (Or.inr (Or.inl rfl)) (by rw [hR]; linarith) (by rw [hR]; linarith)
      · have h93 : A9 ≤ A3 := le_of_not_ge h39
        obtain ⟨hl, hh⟩ := pick A9 A1 A3 A7 h9 h1 h3 h7 (h93.trans h31) h93 (h93.trans h37)
        exact finish 9 (Or.inr (Or.inr (Or.inr rfl))) (by rw [hR]; linarith) (by rw [hR]; linarith)
    · have h73 : A7 ≤ A3 := le_of_not_ge h37
      by_cases h79 : A7 ≤ A9
      · obtain ⟨hl, hh⟩ := pick A7 A1 A3 A9 h7 h1 h3 h9 (h73.trans h31) h73 h79
        exact finish 7 (Or.inr (Or.inr (Or.inl rfl))) (by rw [hR]; linarith) (by rw [hR]; linarith)
      · have h97 : A9 ≤ A7 := le_of_not_ge h79
        obtain ⟨hl, hh⟩ := pick A9 A1 A3 A7 h9 h1 h3 h7 ((h97.trans h73).trans h31) (h97.trans h73) h97
        exact finish 9 (Or.inr (Or.inr (Or.inr rfl))) (by rw [hR]; linarith) (by rw [hR]; linarith)

end BPSW.MarkColor
end

/- Adapted from BPSW.BandColors in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter

namespace BPSW.BandColors

variable {S : Finset ℕ} {f c : ℕ → ℕ} {K : ℕ}

set_option maxHeartbeats 850000 in
theorem congr (hf : ∀ i ∈ S, f i ≡ c i [MOD 10]) :
    (∏ i ∈ S, f i) ≡ ∏ i ∈ S, c i [MOD 10] := by
  induction S using Finset.induction_on with
  | empty => exact Nat.ModEq.refl _
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).mul
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private def dlog (x : ℕ) : ZMod 4 :=
  if x = 3 then 1 else if x = 9 then 2 else if x = 7 then 3 else 0

private theorem pow_three_dlog {x : ℕ} (hx : x = 1 ∨ x = 3 ∨ x = 7 ∨ x = 9) :
    3 ^ (dlog x).val ≡ x [MOD 10] := by
  rcases hx with rfl | rfl | rfl | rfl <;> decide

private theorem prod_eq_one_of_sum_zero {I : Finset ℕ} (hc : ∀ i ∈ I, c i = 1 ∨ c i = 3 ∨ c i = 7 ∨ c i = 9)
    (hsum : (∑ i ∈ I, dlog (c i)) = 0) : (∏ i ∈ I, c i) ≡ 1 [MOD 10] := by
  have h1 : (∏ i ∈ I, 3 ^ (dlog (c i)).val) ≡ ∏ i ∈ I, c i [MOD 10] :=
    congr fun i hi => pow_three_dlog (hc i hi)
  have hdiv : 4 ∣ ∑ i ∈ I, (dlog (c i)).val := by
    have hcast : ((∑ i ∈ I, (dlog (c i)).val : ℕ) : ZMod 4) = 0 := by
      simpa only [Nat.cast_sum, ZMod.natCast_zmod_val] using hsum
    exact (ZMod.natCast_eq_zero_iff _ _).mp hcast
  have h3 : 3 ^ (∑ i ∈ I, (dlog (c i)).val) ≡ 1 [MOD 10] := by
    obtain ⟨t, ht⟩ := hdiv
    rw [ht, pow_mul]
    simpa only [one_pow] using (show (3 : ℕ) ^ 4 ≡ 1 [MOD 10] by decide).pow t
  rw [Finset.prod_pow_eq_pow_sum] at h1
  exact h1.symm.trans h3

private theorem pair_even (A : Finset ℕ) (hA : 3 ≤ A.card) (g : ℕ → ZMod 4) :
    ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ (g x + g y = 0 ∨ g x + g y = 2) := by
  obtain ⟨B, hBA, hBc⟩ := Finset.exists_subset_card_eq hA
  obtain ⟨x, y, z, hxy, hxz, hyz, hB⟩ := Finset.card_eq_three.mp hBc
  have hx : x ∈ A := hBA (hB ▸ by simp)
  have hy : y ∈ A := hBA (hB ▸ by simp)
  have hz : z ∈ A := hBA (hB ▸ by simp)
  have check : ∀ a b c : ZMod 4,
      (a + b = 0 ∨ a + b = 2) ∨ (a + c = 0 ∨ a + c = 2) ∨ (b + c = 0 ∨ b + c = 2) := by
    decide
  rcases check (g x) (g y) (g z) with h | h | h
  · exact ⟨x, hx, y, hy, hxy, h⟩
  · exact ⟨x, hx, z, hz, hxz, h⟩
  · exact ⟨y, hy, z, hz, hyz, h⟩

private theorem egz_four (A : Finset ℕ) (hA : 7 ≤ A.card) (g : ℕ → ZMod 4) :
    ∃ U ⊆ A, U.card = 4 ∧ (∑ i ∈ U, g i) = 0 := by
  obtain ⟨x1, hx1, y1, hy1, hxy1, h1⟩ := pair_even A (by omega) g
  let P1 : Finset ℕ := {x1, y1}
  have hP1A : P1 ⊆ A := by intro w hw; simp only [P1, Finset.mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl | rfl <;> assumption
  have hP1c : P1.card = 2 := Finset.card_pair hxy1
  have hA1c : 5 ≤ (A \ P1).card := by rw [Finset.card_sdiff_of_subset hP1A, hP1c]; omega
  obtain ⟨x2, hx2, y2, hy2, hxy2, h2⟩ := pair_even (A \ P1) (by omega) g
  let P2 : Finset ℕ := {x2, y2}
  have hP2sub : P2 ⊆ A \ P1 := by intro w hw; simp only [P2, Finset.mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl | rfl <;> assumption
  have hP2c : P2.card = 2 := Finset.card_pair hxy2
  have hA2c : 3 ≤ ((A \ P1) \ P2).card := by rw [Finset.card_sdiff_of_subset hP2sub, hP2c]; omega
  obtain ⟨x3, hx3, y3, hy3, hxy3, h3⟩ := pair_even ((A \ P1) \ P2) hA2c g
  let P3 : Finset ℕ := {x3, y3}
  have hP3sub : P3 ⊆ (A \ P1) \ P2 := by intro w hw; simp only [P3, Finset.mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl | rfl <;> assumption
  have hP3c : P3.card = 2 := Finset.card_pair hxy3
  have hP2A : P2 ⊆ A := hP2sub.trans Finset.sdiff_subset
  have hP3A : P3 ⊆ A := (hP3sub.trans Finset.sdiff_subset).trans Finset.sdiff_subset
  have hd12 : Disjoint P1 P2 := Finset.disjoint_left.mpr fun w hw1 hw2 => (Finset.mem_sdiff.mp (hP2sub hw2)).2 hw1
  have hd13 : Disjoint P1 P3 := Finset.disjoint_left.mpr fun w hw1 hw3 => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hP3sub hw3)).1).2 hw1
  have hd23 : Disjoint P2 P3 := Finset.disjoint_left.mpr fun w hw2 hw3 => (Finset.mem_sdiff.mp (hP3sub hw3)).2 hw2
  have hs1 : (∑ i ∈ P1, g i) = g x1 + g y1 := Finset.sum_pair hxy1
  have hs2 : (∑ i ∈ P2, g i) = g x2 + g y2 := Finset.sum_pair hxy2
  have hs3 : (∑ i ∈ P3, g i) = g x3 + g y3 := Finset.sum_pair hxy3
  have hzero (P Q : Finset ℕ) (hPA : P ⊆ A) (hQA : Q ⊆ A) (hPc : P.card = 2) (hQc : Q.card = 2)
      (hdisj : Disjoint P Q) (hsum : (∑ i ∈ P, g i) + (∑ i ∈ Q, g i) = 0) :
      ∃ U ⊆ A, U.card = 4 ∧ (∑ i ∈ U, g i) = 0 :=
    ⟨P ∪ Q, Finset.union_subset hPA hQA,
      by rw [Finset.card_union_of_disjoint hdisj, hPc, hQc],
      by rw [Finset.sum_union hdisj, hsum]⟩
  have hz0 : (0 : ZMod 4) + 0 = 0 := by decide
  have hz2 : (2 : ZMod 4) + 2 = 0 := by decide
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact hzero P1 P2 hP1A hP2A hP1c hP2c hd12 (by rw [hs1, hs2, h1, h2, hz0])
  · rcases h3 with h3 | h3
    · exact hzero P1 P3 hP1A hP3A hP1c hP3c hd13 (by rw [hs1, hs3, h1, h3, hz0])
    · exact hzero P2 P3 hP2A hP3A hP2c hP3c hd23 (by rw [hs2, hs3, h2, h3, hz2])
  · rcases h3 with h3 | h3
    · exact hzero P2 P3 hP2A hP3A hP2c hP3c hd23 (by rw [hs2, hs3, h2, h3, hz0])
    · exact hzero P1 P3 hP1A hP3A hP1c hP3c hd13 (by rw [hs1, hs3, h1, h3, hz2])
  · exact hzero P1 P2 hP1A hP2A hP1c hP2c hd12 (by rw [hs1, hs2, h1, h2, hz2])

private theorem choose_sum (t : ℕ) (A : Finset ℕ) (hA : A.card = 4 * t + 3) (g : ℕ → ZMod 4) :
    ∃ I ⊆ A, I.card = 4 * t ∧ (∑ i ∈ I, g i) = 0 := by
  induction t generalizing A with
  | zero => exact ⟨∅, Finset.empty_subset _, by simp, by simp⟩
  | succ t ih =>
    obtain ⟨U, hUA, hUc, hUs⟩ := egz_four A (by omega) g
    have hcard : (A \ U).card = 4 * t + 3 := by rw [Finset.card_sdiff_of_subset hUA, hUc, hA]; omega
    obtain ⟨I, hIsub, hIc, hIs⟩ := ih (A \ U) hcard
    have hdisj : Disjoint I U :=
      Finset.disjoint_left.mpr fun w hwI hwU => (Finset.mem_sdiff.mp (hIsub hwI)).2 hwU
    refine ⟨I ∪ U, Finset.union_subset (hIsub.trans Finset.sdiff_subset) hUA, ?_, ?_⟩
    · rw [Finset.card_union_of_disjoint hdisj, hIc, hUc]; ring
    · rw [Finset.sum_union hdisj, hIs, hUs, add_zero]

set_option maxHeartbeats 850000 in
theorem choose (hK : 4 ∣ K) (hc : ∀ i < K + 3, c i = 1 ∨ c i = 3 ∨ c i = 7 ∨ c i = 9) :
    ∃ I : Finset ℕ, I ⊆ Finset.range (K + 3) ∧ I.card = K ∧
      (∏ i ∈ I, c i) ≡ 1 [MOD 10] := by
  obtain ⟨t, rfl⟩ := hK
  obtain ⟨I, hIsub, hIc, hIs⟩ := choose_sum t (Finset.range (4 * t + 3)) (Finset.card_range _) (fun i => dlog (c i))
  exact ⟨I, hIsub, hIc, prod_eq_one_of_sum_zero (fun i hi => hc i (Finset.mem_range.mp (hIsub hi))) hIs⟩

end BPSW.BandColors
end

/- Adapted from BPSW.MarkRatio in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
namespace BPSW.MarkRatio

set_option maxHeartbeats 650000 in
theorem log_two_limits : (1 / 2 : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ 1 := by
  have h₁ := Real.log_le_sub_one_of_pos (show 0 < (2 : ℝ)⁻¹ by positivity)
  have h₂ := Real.log_le_sub_one_of_pos (show 0 < (2 : ℝ) by norm_num)
  rw [Real.log_inv] at h₁
  norm_num at h₁ h₂ ⊢
  exact ⟨by linarith only [h₁], h₂⟩

set_option maxHeartbeats 650000 in
theorem bounds {l u g : ℕ} (hl : 2 ≤ l) (hu : u = 2^g * l) :
    1 / (200 * (2 : ℝ)^g) ≤ MassClass.V (2^u) / MassClass.V (2^l) ∧
      MassClass.V (2^u) / MassClass.V (2^l) ≤ 200 / (2 : ℝ)^g := by
  have hlu : l ≤ u := by
    rw [hu]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have hx : 2 ≤ (2:ℕ)^l := by
    calc
      2 = (2:ℕ)^1 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have hxy : (2:ℕ)^l ≤ 2^u := Nat.pow_le_pow_right (by decide) hlu
  let G := (2 : ℝ)^g
  let L := (l : ℝ) * Real.log 2
  have hG : 0 < G := by dsimp [G]; positivity
  have hl' : (2:ℝ) ≤ l := by exact_mod_cast hl
  have hL : 1 ≤ L := calc
    1 = (2:ℝ) * (1/2) := by norm_num
    _ ≤ L := mul_le_mul hl' log_two_limits.1 (by norm_num) (by positivity)
  have hGL : 1 ≤ G*L := by
    have hG1 : 1 ≤ G := one_le_pow₀ (by norm_num)
    simpa only [one_mul] using mul_le_mul hG1 hL zero_le_one hG.le
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hlogl : Real.log (↑((2:ℕ)^l) : ℝ) = L := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hlogu : Real.log (↑((2:ℕ)^u) : ℝ) = G * L := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, hu]
    simp only [G, L, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc]
  obtain ⟨hlo, hhi⟩ := MarkEuler.ratio_bounds hx hxy
  rw [hlogl, hlogu] at hlo hhi
  constructor
  · calc
      _ = L / (200 * (G*L)) := by
        field_simp [hG.ne', hL0.ne']
        ring
      _ ≤ L / (4 * (1 + 48 * (G*L))) := by
        apply div_le_div_of_nonneg_left hL0.le (by positivity)
        linarith only [hGL]
      _ ≤ _ := hlo
  · calc
      _ ≤ 4 * (1 + 48 * L) / (G*L) := hhi
      _ ≤ (200 * L) / (G*L) := div_le_div_of_nonneg_right
        (by linarith only [hL]) (mul_pos hG hL0).le
      _ = _ := by
        field_simp [hG.ne', hL0.ne']
        ring

end BPSW.MarkRatio
end

/- Adapted from BPSW.MarkHarmonic in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators
open BPSW.PrimeModel BPSW.ShortPair

namespace BPSW.MarkHarmonic

set_option maxHeartbeats 650000 in
noncomputable def mass (S : Finset ℕ) : ℝ :=
  ∑ p ∈ S, 1 / (p : ℝ)

set_option maxHeartbeats 650000 in
private theorem factor_pos {r : ℝ} (hr : 1 < r) : 0 < 1 - 1 / r := by
  have hr0 : 0 < r := by linarith
  exact sub_pos.mpr ((div_lt_iff₀ hr0).mpr (by simpa only [one_mul] using hr))

set_option maxHeartbeats 650000 in
private theorem log_factor {r : ℝ} (hr : 1 < r) :
    1 / r ≤ -Real.log (1 - 1 / r) ∧ -Real.log (1 - 1 / r) ≤ 1 / (r - 1) := by
  have hr0 : 0 < r := by linarith
  have hr1 : 0 < r - 1 := by linarith
  have hp := factor_pos hr
  have hl := Real.log_le_sub_one_of_pos hp
  have hu := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at hu
  refine ⟨by linarith only [hl], hu.trans_eq ?_⟩
  have he : 1 - 1 / r = (r - 1) / r := by rw [sub_div, div_self hr0.ne']
  rw [he, inv_div]
  field_simp [hr1.ne']
  ring

set_option maxHeartbeats 650000 in
private theorem scale {p c : ℝ} (hp : 5 ≤ p) (hc : c ≤ 2) :
    1 / (p - c) ≤ 2 / p := by
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  linarith

set_option maxHeartbeats 650000 in
theorem positive {S : Finset ℕ} (hS : ∀ p ∈ S, 5 ≤ p) :
    0 < model S inv ∧ 0 < MarkModel.E S := by
  have h (p : ℕ) (hp : p ∈ S) : (5:ℝ) ≤ p := by exact_mod_cast hS p hp
  unfold model inv MarkModel.E
  exact ⟨Finset.prod_pos (fun p hp => factor_pos (by linarith only [h p hp])),
    Finset.prod_pos (fun p hp => factor_pos (by linarith only [h p hp]))⟩

set_option maxHeartbeats 650000 in
theorem bound {S : Finset ℕ} (hS : ∀ p ∈ S, 5 ≤ p) :
    mass S ≤ -Real.log (model S inv) ∧ -Real.log (model S inv) ≤ 2 * mass S := by
  have hp' (p : ℕ) (hp : p ∈ S) : (5:ℝ) ≤ p := by exact_mod_cast hS p hp
  have hnz (p : ℕ) (hp : p ∈ S) : 1 - 1 / (p : ℝ) ≠ 0 :=
    (factor_pos (by linarith only [hp' p hp])).ne'
  unfold model inv mass
  rw [Real.log_prod hnz, ← Finset.sum_neg_distrib, Finset.mul_sum]
  constructor
  · exact Finset.sum_le_sum fun p hp => (log_factor (r := (p : ℝ)) (by linarith only [hp' p hp])).1
  · refine Finset.sum_le_sum fun p hp => (log_factor (r := (p : ℝ)) (by linarith only [hp' p hp])).2.trans ?_
    simpa only [mul_one_div, mul_one] using scale (hp' p hp) (show (1:ℝ) ≤ 2 by norm_num)

set_option maxHeartbeats 650000 in
theorem E_bound {S : Finset ℕ} (hS : ∀ p ∈ S, 5 ≤ p) :
    -Real.log (MarkModel.E S) ≤ 2 * mass S := by
  have hp' (p : ℕ) (hp : p ∈ S) : (5:ℝ) ≤ p := by exact_mod_cast hS p hp
  have hnz (p : ℕ) (hp : p ∈ S) : 1 - 1 / ((p : ℝ) - 1) ≠ 0 :=
    (factor_pos (by linarith only [hp' p hp])).ne'
  unfold MarkModel.E mass
  rw [Real.log_prod hnz, ← Finset.sum_neg_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp => (log_factor (r := (p : ℝ) - 1) (by linarith only [hp' p hp])).2.trans ?_
  simpa only [sub_sub, one_add_one_eq_two, mul_one_div, mul_one] using
    scale (hp' p hp) (show (2:ℝ) ≤ 2 by exact le_rfl)

end BPSW.MarkHarmonic
end

/- Adapted from BPSW.MarkChoose in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open BPSW.PrimeModel BPSW.ShortPair

namespace BPSW.MarkChoose

set_option maxHeartbeats 650000 in
private theorem log_200 : Real.log 200 ≤ 8 := calc
  _ ≤ Real.log ((2:ℝ)^8) := Real.log_le_log (by norm_num) (by norm_num)
  _ = (8:ℝ) * Real.log 2 := by simpa only [Nat.cast_ofNat] using Real.log_pow (2:ℝ) 8
  _ ≤ 8 := by linarith only [MarkRatio.log_two_limits.2]

set_option maxHeartbeats 650000 in
theorem choose {l u g : ℕ} (hl : 3 ≤ l) (hu : u = 2^g * l) (hg : 32 ≤ g) :
    ∃ c : ℕ, (c = 1 ∨ c = 3 ∨ c = 7 ∨ c = 9) ∧
      let S := MarkColor.part (2^l) (2^u) c
      S ⊆ MarkEuler.band (2^l) (2^u) ∧ (∀ p ∈ S, p % 10 = c) ∧
      (MarkModel.E S)^4 ≤ 200 / (2:ℝ)^g ∧
      1 ≤ MarkHarmonic.mass S ∧ MarkHarmonic.mass S ≤ (g:ℝ)+8 := by
  let x : ℕ := 2^l
  let y : ℕ := 2^u
  let R := MassClass.V y / MassClass.V x
  let G := (2 : ℝ)^g
  have hG : 0 < G := by dsimp [G]; positivity
  have hx : 8 ≤ x := calc
    8 = (2:ℕ)^3 := by norm_num
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hl
  have hlu : l ≤ u := by
    rw [hu]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have hxy : x ≤ y := Nat.pow_le_pow_right (by decide) hlu
  obtain ⟨c, hc, hS, hcolor, hR, hM, hE⟩ := MarkColor.choose hx hxy
  let S := MarkColor.part x y c
  change S ⊆ MarkEuler.band x y at hS
  have hp (p : ℕ) (h : p ∈ S) : 5 ≤ p := by
    have hpx := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (hS h)).1).1
    omega
  have hpos := (MarkHarmonic.positive hp).1
  obtain ⟨h₁, h₂⟩ := MarkHarmonic.bound hp
  obtain ⟨hlo, hhi⟩ := MarkRatio.bounds (by omega : 2 ≤ l) hu
  have hlo' : 1 / (200 * G) ≤ model S inv := hlo.trans hR
  have hhi' : (model S inv)^4 ≤ 200 / G := hM.trans hhi
  have hlogG : Real.log G = (g:ℝ) * Real.log 2 := by
    dsimp only [G]
    rw [Real.log_pow]
  have hg1 : (g:ℝ)/2 ≤ Real.log G := by
    rw [hlogG]
    have h := mul_le_mul_of_nonneg_left MarkRatio.log_two_limits.1 (Nat.cast_nonneg g)
    linarith only [h]
  have hg2 : Real.log G ≤ (g:ℝ) := by
    rw [hlogG]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) MarkRatio.log_two_limits.2
  have hLower := Real.log_le_log (by positivity : 0 < 1 / (200 * G)) hlo'
  rw [one_div, Real.log_inv, Real.log_mul (by norm_num) hG.ne'] at hLower
  have hUpper := Real.log_le_log (pow_pos hpos 4) hhi'
  rw [Real.log_pow, Nat.cast_ofNat, Real.log_div (by norm_num) hG.ne'] at hUpper
  have hg' : (32:ℝ) ≤ g := by exact_mod_cast hg
  refine ⟨c, hc, hS, hcolor, hE.trans hhi, ?_, ?_⟩
  · change 1 ≤ MarkHarmonic.mass S
    linarith only [h₂, hUpper, hg1, hg', log_200]
  · change MarkHarmonic.mass S ≤ (g : ℝ) + 8
    linarith only [h₁, hLower, hg2, log_200]

end BPSW.MarkChoose
end

/- Adapted from BPSW.BandFamily in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter

namespace BPSW.BandFamily

open BPSW.BandGrid BPSW.BandSize BPSW.MarkHarmonic

set_option maxHeartbeats 850000 in
structure Family (K b : ℕ) (I : Finset ℕ) (P : ℕ → Finset ℕ) : Prop where
  small : I ⊆ Finset.range (K+3)
  card : I.card = K
  band : ∀ i ∈ I, P i ⊆ MarkEuler.band (2^lo K b i) (2^hi K b i)
  price : ∀ i ∈ I, (MarkModel.E (P i))^4 ≤ 200 / (2:ℝ)^g K b
  size : ∀ i ∈ I, 1 ≤ mass (P i) ∧ mass (P i) ≤ (g K b:ℝ)+8
  sign : ∀ f : ℕ → ℕ, (∀ i ∈ I, f i ∈ P i) → (∏ i ∈ I, f i) ≡ 1 [MOD 10]

variable {K b : ℕ} {I : Finset ℕ} {P : ℕ → Finset ℕ}

set_option maxHeartbeats 850000 in
theorem exists_family (hK : 4 ∣ K) (hg : 32 ≤ g K b) :
    ∃ I P, Family K b I P := by
  have hl (i : ℕ) : 3 ≤ lo K b i := by
    have hmul : g K b ≤ (2 * i + 1) * g K b := Nat.le_mul_of_pos_left _ (by omega)
    have ha3 : 3 ≤ BandGrid.a K b i := by unfold BandGrid.a; omega
    exact (by decide : 3 ≤ 2 ^ 3).trans (Nat.pow_le_pow_right (by decide) ha3)
  choose c hc h using (fun i => MarkChoose.choose (hl i) (step K b i) hg)
  let P (i : ℕ) := MarkColor.part (2^lo K b i) (2^hi K b i) (c i)
  obtain ⟨I,hs,hi,he⟩ := BandColors.choose hK (fun i _ => hc i)
  refine ⟨I,P,hs,hi,fun i _ => (h i).1,fun i _ => (h i).2.2.1,fun i _ => (h i).2.2.2,?_⟩
  intro f hf
  refine Nat.ModEq.trans (BandColors.congr ?_) he
  intro i hi'
  have hv := (h i).2.1 _ (hf i hi')
  exact hv.trans (Nat.mod_eq_of_lt (by rcases hc i with h'|h'|h'|h' <;> omega)).symm

set_option maxHeartbeats 850000 in
theorem disjoint (h : Family K b I P) (hg : 1 ≤ g K b) :
    Set.PairwiseDisjoint (I : Set ℕ) P := by
  have he (i j : ℕ) (hi' : i ∈ I) (hj : j ∈ I) (hij : i < j) : Disjoint (P i) (P j) := by
    refine Finset.disjoint_left.mpr fun p hp hp' => ?_
    have ht := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (h.band i hi' hp)).1).2
    have hu := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (h.band j hj hp')).1).1
    exact (not_le_of_gt hu) (ht.trans (Nat.pow_le_pow_right (by decide) (separated hg hij).le))
  intro i hi' j hj hij
  rcases lt_or_gt_of_ne hij with h'|h'
  · exact he i j hi' hj h'
  · exact (he j i hj hi' h').symm

end BPSW.BandFamily
end

/- Adapted from BPSW.MinorProb in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.BandFamily BPSW.TagChoice BPSW.MinorArray

namespace BPSW.MinorProb

set_option maxHeartbeats 850000 in
noncomputable def V (I : Finset ℕ) (P : ℕ → Finset ℕ) :=
  ∏ i ∈ I, MarkHarmonic.mass (P i)

variable {I : Finset ℕ} {P : ℕ → Finset ℕ} {m : ℕ}

set_option maxHeartbeats 850000 in
noncomputable def prob (X : Arr I P m) := (1 : ℝ) / ((V I P)^m * (total X : ℝ))

set_option maxHeartbeats 850000 in
def Valid (X : Arr I P m) (f g : Tags I P) : Prop :=
  MinorArray.Unique X ∧ (∀ i j, X j i ≠ f i) ∧ (∀ i j, X j i ≠ g i)

set_option maxHeartbeats 850000 in
private noncomputable def coin (i : ↥I) (p : ↥(P i.val)) : ℝ :=
  (1 / (p.val : ℝ)) / MarkHarmonic.mass (P i.val)

set_option maxHeartbeats 850000 in
private def coordinates :
    Arr I P m ≃ ((s : Fin m × ↥I) → ↥(P s.2.val)) where
  toFun X s := X s.1 s.2
  invFun x j i := x (j, i)
  left_inv X := rfl
  right_inv x := by funext s; cases s; rfl

set_option maxHeartbeats 850000 in
private theorem prob_eq_prod (X : Arr I P m) :
    prob X = ∏ s : Fin m × ↥I, coin s.2 (X s.1 s.2) := by
  rw [Fintype.prod_prod_type]
  simp only [coin, div_div, Finset.prod_div_distrib, Finset.prod_const_one,
    Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, prob, V, total, TagChoice.product, Nat.cast_prod, mul_comm]
  rw [Finset.prod_coe_sort I (fun i : ℕ => MarkHarmonic.mass (P i))]

set_option maxHeartbeats 850000 in
private theorem coin_nonneg {J b : ℕ} (h : Family J b I P) (i : ↥I) (p : ↥(P i.val)) :
    0 ≤ coin i p := by
  have hm := (h.size i i.property).1
  exact div_nonneg (by positivity) (zero_le_one.trans hm)

set_option maxHeartbeats 850000 in
private theorem coin_sum {J b : ℕ} (h : Family J b I P) (i : ↥I) : (∑ p : ↥(P i.val), coin (P := P) i p) = 1 := by
  have hm := (h.size i i.property).1
  unfold coin
  rw [← Finset.sum_div, Finset.sum_coe_sort (P i.val) (fun p : ℕ => 1 / (p : ℝ))]
  exact div_self (ne_of_gt (zero_lt_one.trans_le hm))

set_option maxHeartbeats 850000 in
private theorem coin_le {J b Q : ℕ} (h : Family J b I P) (hQ : 1 ≤ Q)
    (hmin : ∀ i ∈ I, ∀ p ∈ P i, Q ≤ p) (i : ↥I) (p : ↥(P i.val)) :
    coin i p ≤ 1 / (Q : ℝ) := by
  have hQpos : (0 : ℝ) < Q := by exact_mod_cast (show 0 < Q by omega)
  have hp : (Q : ℝ) ≤ p.val := by exact_mod_cast hmin i i.property p p.property
  have hm := (h.size i i.property).1
  unfold coin
  calc
    _ ≤ 1 / (p.val : ℝ) := div_le_self (by positivity) hm
    _ ≤ _ := one_div_le_one_div_of_le hQpos hp

set_option maxHeartbeats 850000 in
private theorem pi_mass {α : Type*} [Fintype α] [DecidableEq α] {β : α → Type*} [∀ i, Fintype (β i)]
    (w : ∀ i, β i → ℝ) (hw : ∀ i, ∑ x, w i x = 1) :
    (∑ z : ∀ i, β i, ∏ i, w i (z i)) = 1 := by
  calc
    _ = ∑ z ∈ Fintype.piFinset (fun i => (Finset.univ : Finset (β i))), ∏ i, w i (z i) := by
      rw [Fintype.piFinset_univ]
    _ = ∏ i, ∑ x, w i x := (Finset.prod_univ_sum _ _).symm
    _ = 1 := by simp only [hw, Finset.prod_const_one]

set_option maxHeartbeats 850000 in
private theorem fibre_le {α : Type*} [Fintype α] [DecidableEq α] {β : α → Type*}
    [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]
    (w : ∀ i, β i → ℝ) (hw : ∀ i x, 0 ≤ w i x) (hmass : ∀ i, ∑ x, w i x = 1)
    (c : α) (F : (∀ j : {i // i ≠ c}, β j.val) → β c) {C : ℝ} (hC : ∀ x, w c x ≤ C) :
    (∑ z : ∀ i, β i, if z c = F (fun j => z j.val) then ∏ i, w i (z i) else 0) ≤ C := by
  let R := ∀ j : {i : α // i ≠ c}, β j.val
  let tail (Y : R) := ∏ j : {i : α // i ≠ c}, w j.val (Y j)
  let score (z : β c × R) := if z.1 = F z.2 then w c z.1 * tail z.2 else 0
  have hs (z : ∀ i, β i) :
      (∏ i, w i (z i)) = w c (z c) * tail (fun i => z i.val) := by
    change _ = _ * ∏ j : {i : α // i ≠ c}, w j.val (z j.val)
    rw [← Finset.prod_subtype (Finset.univ.erase c) (by simp) (fun i => w i (z i))]
    exact (Finset.mul_prod_erase Finset.univ (fun i => w i (z i)) (Finset.mem_univ c)).symm
  calc
    _ = ∑ z : β c × R, score z := by
      apply Fintype.sum_equiv (Equiv.piSplitAt c β)
      intro z
      rw [hs z]
      rfl
    _ = ∑ Y : R, w c (F Y) * tail Y := by
      rw [Fintype.sum_prod_type_right]
      apply Finset.sum_congr rfl
      intro Y _
      simp [score]
    _ ≤ ∑ Y : R, C * tail Y :=
      Finset.sum_le_sum fun Y _ => mul_le_mul_of_nonneg_right (hC _) (Finset.prod_nonneg fun i _ => hw _ _)
    _ = C := by
      have htail : (∑ Y : R, tail Y) = 1 :=
        pi_mass (α := {i : α // i ≠ c}) (β := fun i => β i.val)
          (fun i x => w i.val x) (fun i => hmass i.val)
      rw [← Finset.mul_sum, htail, mul_one]

set_option maxHeartbeats 850000 in
theorem mass {J b : ℕ} (h : Family J b I P) (m : ℕ) : (∑ X : Arr I P m, prob X) = 1 := by
  calc
    _ = ∑ z : (s : Fin m × ↥I) → ↥(P s.2.val), ∏ s, coin s.2 (z s) :=
      Fintype.sum_equiv (coordinates (I := I) (P := P) (m := m)) (fun X => prob X)
        (fun z => ∏ s : Fin m × ↥I, coin (P := P) s.2 (z s)) (fun X => prob_eq_prod X)
    _ = _ := pi_mass (α := Fin m × ↥I) (β := fun s => ↥(P s.2.val))
          (fun s => coin (P := P) s.2) (fun s => coin_sum h s.2)

set_option maxHeartbeats 850000 in
private theorem event_le {J b Q : ℕ} (h : Family J b I P) (hQ : 1 ≤ Q)
    (hmin : ∀ i ∈ I, ∀ p ∈ P i, Q ≤ p) (s : Fin m × ↥I)
    (F : (∀ t : {x : Fin m × ↥I // x ≠ s}, ↥(P t.val.2.val)) → ↥(P s.2.val)) :
    (∑ X : Arr I P m, if X s.1 s.2 = F (fun t => X t.val.1 t.val.2) then prob X else 0)
      ≤ 1 / (Q : ℝ) := by
  calc
    _ = ∑ z : (t : Fin m × ↥I) → ↥(P t.2.val),
        if z s = F (fun t => z t.val) then ∏ t, coin t.2 (z t) else 0 := by
      apply Fintype.sum_equiv coordinates
      intro X
      rw [prob_eq_prod]
      rfl
    _ ≤ _ := fibre_le (α := Fin m × ↥I) (β := fun t => ↥(P t.2.val))
      (fun t => coin (P := P) t.2) (fun t => coin_nonneg h t.2)
      (fun t => coin_sum h t.2) s F (coin_le h hQ hmin s.2)

set_option maxHeartbeats 850000 in
private abbrev BadIndex (I : Finset ℕ) (m : ℕ) :=
  (↥I × Fin m × Fin m) ⊕ ((↥I × Fin m) ⊕ (↥I × Fin m))

set_option maxHeartbeats 850000 in
private def Bad (f g : Tags I P) : BadIndex I m → Arr I P m → Prop
  | .inl (i, j, k), X => j ≠ k ∧ X j i = X k i
  | .inr (.inl (i, j)), X => X j i = f i
  | .inr (.inr (i, j)), X => X j i = g i

set_option maxHeartbeats 850000 in
private theorem exists_bad (X : Arr I P m) (f g : Tags I P) (hv : ¬ Valid X f g) :
    ∃ t, Bad f g t X := by
  by_contra h
  have hn (t : BadIndex I m) : ¬ Bad f g t X := fun he => h ⟨t, he⟩
  apply hv
  refine ⟨?_, ?_, ?_⟩
  · intro i j k he
    by_contra hjk
    exact hn (.inl (i, j, k)) ⟨hjk, he⟩
  · intro i j he
    exact hn (.inr (.inl (i, j))) he
  · intro i j he
    exact hn (.inr (.inr (i, j))) he

set_option maxHeartbeats 850000 in
private theorem bad_le {J b Q : ℕ} (h : Family J b I P) (hQ : 1 ≤ Q)
    (hmin : ∀ i ∈ I, ∀ p ∈ P i, Q ≤ p) (f g : Tags I P) (t : BadIndex I m) :
    (∑ X : Arr I P m, if Bad f g t X then prob X else 0) ≤ 1 / (Q : ℝ) := by
  rcases t with ⟨i, j, k⟩ | (⟨i, j⟩ | ⟨i, j⟩)
  · by_cases hjk : j = k
    · simp [Bad, hjk]
    · have hkj : (k, i) ≠ (j, i) := fun he => hjk (congrArg Prod.fst he).symm
      simpa only [Bad, ne_eq, not_false_eq_true, hjk, true_and] using
        (event_le h hQ hmin (j, i) (fun U => U ⟨(k, i), hkj⟩))
  · calc
      _ = ∑ X : Arr I P m, if X j i = f i then prob X else 0 := by
        exact Finset.sum_congr rfl fun X _ => by by_cases he : X j i = f i <;> simp [Bad, he]
      _ ≤ _ := event_le h hQ hmin (j, i) (fun _ => f i)
  · calc
      _ = ∑ X : Arr I P m, if X j i = g i then prob X else 0 := by
        exact Finset.sum_congr rfl fun X _ => by by_cases he : X j i = g i <;> simp [Bad, he]
      _ ≤ _ := event_le h hQ hmin (j, i) (fun _ => g i)

set_option maxHeartbeats 850000 in
theorem loss {J b Q : ℕ} (h : Family J b I P) (hQ : 1 ≤ Q)
    (hmin : ∀ i ∈ I, ∀ p ∈ P i, Q ≤ p) (f g : Tags I P) :
    (∑ X : Arr I P m, if Valid X f g then 0 else prob X) ≤
      (J : ℝ) * ((m : ℝ)^2 + 2*m) / Q := by
  have nonneg (X : Arr I P m) : 0 ≤ prob X := by
    rw [prob_eq_prod]
    exact Finset.prod_nonneg fun s _ => coin_nonneg h s.2 _
  have hn (X : Arr I P m) (t : BadIndex I m) : 0 ≤ (if Bad f g t X then prob X else 0) := by
    split <;> first | exact nonneg X | exact le_rfl
  calc
    _ ≤ ∑ X : Arr I P m, ∑ t : BadIndex I m, if Bad f g t X then prob X else 0 := by
      apply Finset.sum_le_sum
      intro X _
      by_cases hv : Valid X f g
      · rw [if_pos hv]
        exact Finset.sum_nonneg fun t _ => hn X t
      · obtain ⟨t, ht⟩ := exists_bad X f g hv
        rw [if_neg hv]
        simpa only [if_pos ht] using
          (Finset.single_le_sum (fun t _ => hn X t) (Finset.mem_univ t))
    _ = ∑ t : BadIndex I m, ∑ X : Arr I P m, if Bad f g t X then prob X else 0 := Finset.sum_comm
    _ ≤ ∑ _t : BadIndex I m, 1 / (Q : ℝ) :=
      Finset.sum_le_sum fun t _ => bad_le h hQ hmin f g t
    _ = _ := by
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, BadIndex, Fintype.card_sum,
        Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, h.card, Nat.cast_add, Nat.cast_mul]
      ring

end BPSW.MinorProb
end

/- Adapted from BPSW.ArcCauchy in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators

namespace BPSW.ArcCauchy

set_option maxHeartbeats 650000 in
theorem single {α : Type*} (E : Finset α) (f : α → ℂ) :
    ‖∑ x ∈ E, f x‖^2 ≤ (E.card:ℝ) * ∑ x ∈ E, ‖f x‖^2 := by
  calc
    _ ≤ (∑ x ∈ E, ‖f x‖)^2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le E f) 2
    _ ≤ _ := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq E (fun _ => (1:ℝ)) (fun x => ‖f x‖)

set_option maxHeartbeats 650000 in
theorem bound {α β : Type*} (E : Finset α) (K : Finset β) (F : α → β → ℂ)
    {C : ℝ} (h : ∀ x ∈ E, (∑ k ∈ K, ‖F x k‖^2) ≤ C) :
    (∑ k ∈ K, ‖∑ x ∈ E, F x k‖^2) ≤ (E.card:ℝ)^2 * C := by
  calc
    _ ≤ ∑ k ∈ K, (E.card:ℝ) * ∑ x ∈ E, ‖F x k‖^2 :=
      Finset.sum_le_sum fun k _ => single E (fun x => F x k)
    _ = (E.card:ℝ) * ∑ x ∈ E, ∑ k ∈ K, ‖F x k‖^2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (E.card:ℝ) * ∑ _x ∈ E, C :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum h) (Nat.cast_nonneg _)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, pow_two, mul_assoc]

end BPSW.ArcCauchy
end

/- Adapted from BPSW.MinorAction in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MinorAction

open scoped ComplexConjugate
variable {α : Type}

set_option maxHeartbeats 850000 in
noncomputable def form (E : Finset α) (w : ℝ) (f g : α → ℂ) : ℂ :=
  w * ∑ x ∈ E, conj (f x) * g x

set_option maxHeartbeats 850000 in
noncomputable def energy (E : Finset α) (w : ℝ) (f : α → ℂ) : ℝ :=
  w * ∑ x ∈ E, ‖f x‖^2

set_option maxHeartbeats 850000 in
noncomputable def act (E : Finset α) (K : α → α → ℂ) (f : α → ℂ) (x : α) : ℂ :=
  ∑ y ∈ E, K x y * f y

set_option maxHeartbeats 850000 in
def Symm (E : Finset α) (K : α → α → ℂ) :=
  ∀ x ∈ E, ∀ y ∈ E, conj (K x y) = K y x

variable {E : Finset α} {K : α → α → ℂ} {w : ℝ}

set_option maxHeartbeats 850000 in
theorem nonneg (hw : 0 ≤ w) (E : Finset α) (f : α → ℂ) : 0 ≤ energy E w f :=
  mul_nonneg hw (Finset.sum_nonneg fun _ _ => sq_nonneg _)

set_option maxHeartbeats 850000 in
theorem diagonal (E : Finset α) (w : ℝ) (f : α → ℂ) :
    form E w f f = (energy E w f : ℂ) := by
  simp only [form,energy,Complex.ofReal_mul,Complex.ofReal_sum,Complex.ofReal_pow,
    Complex.conj_mul']

set_option maxHeartbeats 850000 in
theorem cs (hw : 0 ≤ w) (E : Finset α) (f g : α → ℂ) :
    ‖form E w f g‖^2 ≤ energy E w f * energy E w g := by
  rw [form,norm_mul,Complex.norm_real,Real.norm_of_nonneg hw,mul_pow,energy,energy,
    mul_mul_mul_comm w _ w,← sq]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp only [norm_mul,Complex.norm_conj]
  exact Finset.sum_mul_sq_le_sq_mul_sq E (fun x => ‖f x‖) (fun x => ‖g x‖)

set_option maxHeartbeats 850000 in
theorem move (h : Symm E K) (w : ℝ) (f g : α → ℂ) :
    form E w (act E K f) g = form E w f (act E K g) := by
  simp only [form,act,map_sum,map_mul,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
  rw [h _ hy _ hx]
  ring

set_option maxHeartbeats 850000 in
theorem iterate_move (h : Symm E K) (w : ℝ) (f g : α → ℂ) (n : ℕ) :
    form E w ((act E K)^[n] f) g = form E w f ((act E K)^[n] g) := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',move h,ih,Function.iterate_succ_apply]

set_option maxHeartbeats 850000 in
theorem double (h : Symm E K) (hw : 0 ≤ w) (f : α → ℂ) (n : ℕ) :
    energy E w ((act E K)^[n] f)^2 ≤ energy E w f * energy E w ((act E K)^[2*n] f) := by
  have he := iterate_move h w f ((act E K)^[n] f) n
  rw [diagonal,← Function.iterate_add_apply,← two_mul] at he
  have hc := cs hw E f ((act E K)^[2*n] f)
  rwa [← he,Complex.norm_real,Real.norm_of_nonneg (nonneg hw _ _)] at hc

end BPSW.MinorAction
end

/- Adapted from BPSW.MinorVertex in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.BandFamily BPSW.MinorArray

namespace BPSW.MinorVertex

set_option maxHeartbeats 850000 in
abbrev Vertex (I : Finset ℕ) (P : ℕ → Finset ℕ) (m : ℕ) :=
  Arr I P m × ℕ × ℕ

variable {I : Finset ℕ} {P : ℕ → Finset ℕ} {m : ℕ}

set_option maxHeartbeats 850000 in
def pos (x : Vertex I P m) := (total x.1 * x.2.1, x.2.2)

set_option maxHeartbeats 850000 in
noncomputable def vertices (I : Finset ℕ) (P : ℕ → Finset ℕ) (m U L V : ℕ) : Finset (Vertex I P m) :=
  (Finset.univ ×ˢ (Finset.Ioc L (2*L) ×ˢ Finset.Ioc V (2*V))).filter fun x =>
    MinorArray.Unique x.1 ∧ (pos x).1.Coprime (pos x).2 ∧ U ≤ (pos x).1 ∧ (pos x).1 ≤ 16*U

set_option maxHeartbeats 850000 in
theorem one_le {J b : ℕ} (hf : Family J b I P) : 1 ≤ MinorProb.V I P := by
  exact Finset.one_le_prod₀ fun i hi => (hf.size i hi).1

set_option maxHeartbeats 850000 in
private theorem total_pos {J b : ℕ} (hf : Family J b I P) (A : Arr I P m) : 0 < total A := by
  exact Finset.prod_pos fun j _ =>
    TagChoice.positive (fun i hi p hp => (Finset.mem_filter.mp (hf.band i hi hp)).2) (A j)

set_option maxHeartbeats 850000 in
theorem energy {J b U L V : ℕ} (hf : Family J b I P) (f : Vertex I P m → ℂ)
    (h : ∀ x ∈ vertices I P m U L V, ‖f x‖ ≤ (b:ℝ)^4) :
    MinorAction.energy (vertices I P m U L V) (1/(MinorProb.V I P)^m) f ≤
      16*(U:ℝ)*V*(b:ℝ)^8 := by
  let box := Finset.Ioc L (2*L) ×ˢ Finset.Ioc V (2*V)
  let row (A : Arr I P m) := box.filter fun p =>
    MinorArray.Unique A ∧ (pos (A,p)).1.Coprime (pos (A,p)).2 ∧
      U ≤ (pos (A,p)).1 ∧ (pos (A,p)).1 ≤ 16*U
  let w : ℝ := 1/(MinorProb.V I P)^m
  let K : ℝ := 16*(U:ℝ)*V*(b:ℝ)^8
  have hw : 0 ≤ w := div_nonneg zero_le_one (pow_nonneg (zero_le_one.trans (one_le hf)) _)
  have hmem (A : Arr I P m) (p : ℕ × ℕ) (hp : p ∈ row A) : (A,p) ∈ vertices I P m U L V := by
    obtain ⟨hb, hg⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, hb⟩, hg⟩
  have hcard (A : Arr I P m) : (row A).card ≤ (16*U/total A)*V := by
    have hsub : row A ⊆ Finset.Icc 1 (16*U/total A) ×ˢ Finset.Ioc V (2*V) := by
      intro p hp
      obtain ⟨hb, hg⟩ := Finset.mem_filter.mp hp
      obtain ⟨hu, hv⟩ := Finset.mem_product.mp hb
      have hl := (Finset.mem_Ioc.mp hu).1
      have hlo : 1 ≤ p.1 := by omega
      have hhi : total A * p.1 ≤ 16*U := hg.2.2.2
      have hdiv : p.1 ≤ 16*U/total A :=
        (Nat.le_div_iff_mul_le (total_pos hf A)).mpr (by rwa [Nat.mul_comm])
      exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hlo, hdiv⟩, hv⟩
    calc
      _ ≤ (Finset.Icc 1 (16*U/total A) ×ˢ Finset.Ioc V (2*V)).card :=
        Finset.card_le_card hsub
      _ = _ := by rw [Finset.card_product, Nat.card_Icc, Nat.card_Ioc, Nat.add_sub_cancel,
        show 2*V-V = V by omega]
  have hreal (A : Arr I P m) : ((row A).card : ℝ) ≤ 16*(U:ℝ)*V/(total A:ℝ) := by
    have hcount : (row A).card * total A ≤ 16*U*V := calc
      _ ≤ (16*U/total A)*V*total A := Nat.mul_le_mul_right _ (hcard A)
      _ = (16*U/total A)*total A*V := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
    have hpos : (0 : ℝ) < (total A : ℝ) := by exact_mod_cast (total_pos hf A)
    exact (le_div_iff₀ hpos).mpr (by exact_mod_cast hcount)
  have hrow (A : Arr I P m) :
      (∑ p ∈ row A, ‖f (A,p)‖^2) ≤ (16*(U:ℝ)*V/(total A:ℝ))*(b:ℝ)^8 := by
    calc
      _ ≤ ∑ _p ∈ row A, (b:ℝ)^8 := by
        apply Finset.sum_le_sum
        intro p hp
        exact (pow_le_pow_left₀ (norm_nonneg _) (h _ (hmem A p hp)) 2).trans_eq
          (pow_mul (b:ℝ) 4 2).symm
      _ = ((row A).card : ℝ)*(b:ℝ)^8 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hreal A) (by positivity)
  have hsum : (∑ x ∈ vertices I P m U L V, ‖f x‖^2) =
      ∑ A : Arr I P m, ∑ p ∈ row A, ‖f (A,p)‖^2 := by
    simp only [vertices, row, box, Finset.sum_filter, Finset.sum_product]
  calc
    _ = w * ∑ A : Arr I P m, ∑ p ∈ row A, ‖f (A,p)‖^2 := congrArg (w * ·) hsum
    _ ≤ w * ∑ A : Arr I P m, (16*(U:ℝ)*V/(total A:ℝ))*(b:ℝ)^8 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun A _ => hrow A) hw
    _ = ∑ A : Arr I P m, K * MinorProb.prob A := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro A _
      dsimp only [w, K, MinorProb.prob]
      rw [← div_div]
      simp only [div_eq_mul_inv, one_mul]
      ac_rfl
    _ = _ := by rw [← Finset.mul_sum, MinorProb.mass hf m, mul_one]

end BPSW.MinorVertex
end

/- Adapted from BPSW.MinorTag in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.BandFamily BPSW.TagChoice

namespace BPSW.MinorTag

variable {J b : ℕ} {I : Finset ℕ} {P : ℕ → Finset ℕ}

set_option maxHeartbeats 850000 in
theorem is_prime (h : Family J b I P) (f : Tags I P) (i : ↥I) :
    Nat.Prime (f i).val :=
  (Finset.mem_filter.mp (h.band i i.property (f i).property)).2

set_option maxHeartbeats 850000 in
theorem product_dvd_iff (h : Family J b I P) (f : Tags I P) (p : ℕ)
    (hp : p.Prime) : p ∣ product f ↔ ∃ i, p = (f i).val := by
  constructor
  · intro hd
    obtain ⟨i, _, hi⟩ := (hp.prime.dvd_finsetProd_iff (fun i => (f i).val)).mp hd
    exact ⟨i, ((Nat.dvd_prime (is_prime h f i)).mp hi).resolve_left hp.ne_one⟩
  · rintro ⟨i, rfl⟩
    exact Finset.dvd_prod_of_mem (fun j => (f j).val) (Finset.mem_univ i)

set_option maxHeartbeats 850000 in
theorem coprime_iff (h : Family J b I P) (hg : 1 ≤ BandGrid.g J b) (f g : Tags I P) :
    (product f).Coprime (product g) ↔ ∀ i, f i ≠ g i := by
  constructor
  · intro hc i he
    have hv : (f i).val = (g i).val := congrArg Subtype.val he
    apply (Nat.Prime.not_coprime_iff_dvd.mpr ?_) hc
    exact ⟨(f i).val, is_prime h f i,
      (product_dvd_iff h f _ (is_prime h f i)).mpr ⟨i, rfl⟩,
      (product_dvd_iff h g _ (is_prime h f i)).mpr ⟨i, hv⟩⟩
  · intro hn
    by_contra hc
    obtain ⟨q, hq, hf, hg'⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    obtain ⟨i, hi⟩ := (product_dvd_iff h f q hq).mp hf
    obtain ⟨j, hj⟩ := (product_dvd_iff h g q hq).mp hg'
    have he : (f i).val = (g j).val := hi.symm.trans hj
    have hij : i = j := by
      apply Subtype.ext
      by_contra hne
      exact Finset.disjoint_left.mp (BandFamily.disjoint h hg i.property j.property hne)
        (f i).property (he.symm ▸ (g j).property)
    subst j
    exact hn i (Subtype.ext he)

end BPSW.MinorTag
end

/- Adapted from BPSW.ArcOrtho in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators

namespace BPSW.ArcOrtho

variable {G : ℕ} [NeZero G]

set_option maxHeartbeats 650000 in
noncomputable def kernel (U : Finset (ZMod G)) (p : ZMod G) : ℂ :=
  (∑ j ∈ U, ZMod.stdAddChar (j*p)) / (G:ℂ)

set_option maxHeartbeats 650000 in
theorem norm_char (q : ZMod G) : ‖ZMod.stdAddChar q‖ = 1 := by
  rw [ZMod.stdAddChar_apply]
  exact (ZMod.toCircle q).norm_coe

set_option maxHeartbeats 650000 in
theorem full (p : ZMod G) :
    kernel Finset.univ p = if p = 0 then 1 else 0 := by
  have hs : (∑ j : ZMod G, ZMod.stdAddChar (j*p)) = if p = 0 then (G:ℂ) else 0 := by
    simpa only [ZMod.card, Nat.cast_ite, Nat.cast_zero] using
      AddChar.sum_mulShift p (ZMod.isPrimitive_stdAddChar G)
  have hG : (G:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne G
  unfold kernel
  rw [hs]
  by_cases hp : p = 0
  · simp only [if_pos hp, div_self hG]
  · simp only [if_neg hp, zero_div]

set_option maxHeartbeats 650000 in
theorem norm_bound (U : Finset (ZMod G)) (p : ZMod G) :
    ‖kernel U p‖ ≤ (U.card : ℝ) / (G : ℝ) := by
  rw [kernel, norm_div, Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg G)
  calc
    _ ≤ ∑ j ∈ U, ‖ZMod.stdAddChar (j*p)‖ := norm_sum_le _ _
    _ = _ := by simp only [norm_char, Finset.sum_const, nsmul_eq_mul, mul_one]

set_option maxHeartbeats 650000 in
theorem split (U : Finset (ZMod G)) (p : ZMod G) :
    kernel U p + kernel (Finset.univ \ U) p = if p = 0 then 1 else 0 := by
  rw [← full p]
  unfold kernel
  rw [← add_div, add_comm, Finset.sum_sdiff (Finset.subset_univ U)]

end BPSW.ArcOrtho
end

/- Adapted from BPSW.SieveDivisor in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.SieveDivisor

set_option maxHeartbeats 600000 in
private abbrev DivisorPair := Σ _ : ℕ, ℕ × ℕ
set_option maxHeartbeats 600000 in
private abbrev Quadruple := ℕ × ℕ × ℕ × ℕ

set_option maxHeartbeats 600000 in
private def encode (a : DivisorPair) : Quadruple :=
  let d := a.2.1
  let e := a.2.2
  let g := d.gcd e
  (g, d / g, e / g, a.1 / d.lcm e)

set_option maxHeartbeats 600000 in
private def quadProduct (v : Quadruple) : ℕ :=
  v.1 * (v.2.1 * (v.2.2.1 * v.2.2.2))

set_option maxHeartbeats 600000 in
private theorem encode_product {n d e : ℕ} (hn : 0 < n) (hd : d ∣ n) (he : e ∣ n) :
    quadProduct (encode ⟨n, d, e⟩) = n := by
  let g := d.gcd e
  let m := d.lcm e
  have hg : 0 < g := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left d e) (Nat.pos_of_dvd_of_pos hd hn)
  have hdg : g * (d / g) = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left d e)
  have heg : g * (e / g) = e := Nat.mul_div_cancel' (Nat.gcd_dvd_right d e)
  have hgm : g * (d / g * (e / g)) = m := by
    apply Nat.eq_of_mul_eq_mul_left hg
    calc
      _ = (g * (d / g)) * (g * (e / g)) := by ac_rfl
      _ = d * e := by rw [hdg, heg]
      _ = g * m := (Nat.gcd_mul_lcm d e).symm
  change g * (d / g * (e / g * (n / m))) = n
  rw [← Nat.mul_assoc (d / g), ← Nat.mul_assoc g, hgm, Nat.mul_div_cancel' (Nat.lcm_dvd hd he)]

set_option maxHeartbeats 600000 in
private theorem quad_mem {Y : ℕ} (v : Quadruple) (hv : quadProduct v ∈ Finset.Ioc 0 Y) :
    v ∈ (Finset.Ioc 0 Y) ×ˢ ((Finset.Ioc 0 Y) ×ˢ ((Finset.Ioc 0 Y) ×ˢ (Finset.Ioc 0 Y))) := by
  rcases v with ⟨a, b, c, d⟩
  have h (x : ℕ) (hx : x ∣ a * (b * (c * d))) : x ∈ Finset.Ioc 0 Y := by
    obtain ⟨hp, hY⟩ := Finset.mem_Ioc.mp hv
    exact Finset.mem_Ioc.mpr ⟨Nat.pos_of_dvd_of_pos hx hp, (Nat.le_of_dvd hp hx).trans hY⟩
  simp only [Finset.mem_product]
  exact ⟨h a ⟨b * (c * d), rfl⟩, h b ⟨a * (c * d), by ac_rfl⟩,
    h c ⟨a * (b * d), by ac_rfl⟩, h d ⟨a * (b * c), by ac_rfl⟩⟩

set_option maxHeartbeats 600000 in
theorem bound (Y : ℕ) :
    (∑ n ∈ Finset.Ioc 0 Y, (n : ℝ)⁻¹ * (n.divisors.card : ℝ)^2) ≤ (1 + Real.log Y)^4 := by
  let X := Finset.Ioc 0 Y
  let A := X.sigma fun n => n.divisors ×ˢ n.divisors
  let Q := X ×ˢ (X ×ˢ (X ×ˢ X))
  have hPair (a : DivisorPair) (ha : a ∈ A) : a.1 ∈ X ∧ a.2.1 ∣ a.1 ∧ a.2.2 ∣ a.1 := by
    obtain ⟨hn, hd⟩ := Finset.mem_sigma.mp ha
    obtain ⟨hd, he⟩ := Finset.mem_product.mp hd
    exact ⟨hn, Nat.dvd_of_mem_divisors hd, Nat.dvd_of_mem_divisors he⟩
  have hprod (a : DivisorPair) (ha : a ∈ A) : quadProduct (encode a) = a.1 := by
    obtain ⟨hn, hd, he⟩ := hPair a ha
    exact encode_product (Finset.mem_Ioc.mp hn).1 hd he
  let decode (v : Quadruple) : DivisorPair :=
    ⟨quadProduct v, v.1 * v.2.1, v.1 * v.2.2.1⟩
  have hDecode (a : DivisorPair) (ha : a ∈ A) : decode (encode a) = a := by
    rcases a with ⟨n, d, e⟩
    change (⟨quadProduct (encode ⟨n, d, e⟩), d.gcd e * (d / d.gcd e),
      d.gcd e * (e / d.gcd e)⟩ : DivisorPair) = ⟨n, d, e⟩
    rw [hprod _ ha, Nat.mul_div_cancel' (Nat.gcd_dvd_left d e),
      Nat.mul_div_cancel' (Nat.gcd_dvd_right d e)]
  have hinj : Set.InjOn encode A := by
    intro a ha b hb he
    exact (hDecode a ha).symm.trans ((congrArg decode he).trans (hDecode b hb))
  have hsub : A.image encode ⊆ Q := by
    intro v hv
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv
    apply quad_mem
    rw [hprod a ha]
    exact (hPair a ha).1
  have hHarmonic : (∑ i ∈ X, (i : ℝ)⁻¹) = (harmonic Y : ℝ) := by
    have hX : X = Finset.Icc 1 Y := by
      ext i
      simp only [X, Finset.mem_Ioc, Finset.mem_Icc, Nat.succ_le_iff]
    rw [hX, harmonic_eq_sum_Icc, Rat.cast_sum]
    simp only [Rat.cast_inv, Rat.cast_natCast]
  change (∑ n ∈ X, (n : ℝ)⁻¹ * (n.divisors.card : ℝ)^2) ≤ _
  calc
    _ = ∑ a ∈ A, (a.1 : ℝ)⁻¹ := by
      dsimp only [A]
      rw [Finset.sum_sigma]
      apply Finset.sum_congr rfl
      intro n _
      change (n : ℝ)⁻¹ * (n.divisors.card : ℝ)^2 =
        ∑ _ ∈ n.divisors ×ˢ n.divisors, (n : ℝ)⁻¹
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_product, Nat.cast_mul]
      ring
    _ = ∑ v ∈ A.image encode, (quadProduct v : ℝ)⁻¹ := by
      rw [Finset.sum_image hinj]
      exact Finset.sum_congr rfl fun a ha => by rw [hprod a ha]
    _ ≤ ∑ v ∈ Q, (quadProduct v : ℝ)⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = (∑ i ∈ X, (i : ℝ)⁻¹)^4 := by
      have hinv (a b : ℝ) : (a * b)⁻¹ = a⁻¹ * b⁻¹ := by rw [mul_inv_rev, mul_comm]
      simp only [Q, Finset.sum_product, quadProduct, Nat.cast_mul, hinv, ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    _ ≤ (1 + Real.log Y)^4 := by
      apply pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity)
      rw [hHarmonic]
      exact harmonic_le_one_add_log Y

end BPSW.SieveDivisor
end

/- Adapted from BPSW.PairLcm in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.PairLcm

variable {S : Finset ℕ} {R J u v : ℕ}

set_option maxHeartbeats 850000 in
theorem range (hr : R^2 ≤ J) (hu : u ∈ Finset.Icc 1 R) (hv : v ∈ Finset.Icc 1 R) :
    u.lcm v ∈ Finset.Ioc 0 J := by
  obtain ⟨hl,hu'⟩ := Finset.mem_Icc.mp hu
  obtain ⟨hl',hv'⟩ := Finset.mem_Icc.mp hv
  refine Finset.mem_Ioc.mpr ⟨Nat.lcm_pos hl hl',?_⟩
  have ht := Nat.lcm_dvd (dvd_mul_right u v) (dvd_mul_left v u)
  rw [sq] at hr
  exact (Nat.le_of_dvd (Nat.mul_pos hl hl') ht).trans ((Nat.mul_le_mul hu' hv').trans hr)

set_option maxHeartbeats 850000 in
theorem bound (hr : R^2 ≤ J) (hs : S ⊆ Finset.Icc 1 R) :
    (∑ u ∈ S, ∑ v ∈ S, ((u.lcm v:ℕ):ℝ)⁻¹) ≤ (1+Real.log J)^4 := by
  let X := Finset.Ioc 0 J
  let A := X.sigma fun n => n.divisors ×ˢ n.divisors
  let f (t : ℕ × ℕ) : Σ _ : ℕ, ℕ × ℕ := ⟨t.1.lcm t.2,t⟩
  have hi : Set.InjOn f (↑(S ×ˢ S) : Set (ℕ × ℕ)) := by
    intro t _ t' _ h
    exact congrArg (fun x : Σ _ : ℕ, ℕ × ℕ => x.2) h
  have ha : (S ×ˢ S).image f ⊆ A := by
    intro a h
    obtain ⟨⟨u,v⟩,ht,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hu,hv⟩ := Finset.mem_product.mp ht
    have hx := range hr (hs hu) (hs hv)
    have hn := (Finset.mem_Ioc.mp hx).1.ne'
    exact Finset.mem_sigma.mpr ⟨hx,Finset.mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨Nat.dvd_lcm_left u v,hn⟩,Nat.mem_divisors.mpr ⟨Nat.dvd_lcm_right u v,hn⟩⟩⟩
  calc
    _ = ∑ a ∈ (S ×ˢ S).image f, (a.1:ℝ)⁻¹ := by rw [Finset.sum_image hi,Finset.sum_product]
    _ ≤ ∑ a ∈ A, (a.1:ℝ)⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg ha fun _ _ _ => by positivity
    _ = ∑ n ∈ X, (n:ℝ)⁻¹ * (n.divisors.card:ℝ)^2 := by
      unfold A
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun n _ => ?_
      change (∑ _ ∈ n.divisors ×ˢ n.divisors, (n : ℝ)⁻¹) = _
      rw [Finset.sum_const,nsmul_eq_mul,Finset.card_product,Nat.cast_mul]
      ring
    _ ≤ _ := SieveDivisor.bound J

end BPSW.PairLcm
end

/- Adapted from BPSW.PairClass in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.PairClass

set_option maxHeartbeats 850000 in
theorem bound {a d J : ℕ} (hd : 0 < d) (hj : d ≤ J) :
    (∑ l ∈ Finset.Icc 1 J, if d ∣ 1+a*l then (1:ℝ) else 0) ≤ 2*J*(d:ℝ)⁻¹ := by
  by_cases hx : ∃ t, d ∣ 1+a*t
  swap
  · rw [Finset.sum_eq_zero fun l _ => if_neg (fun h => hx ⟨l,h⟩)]
    positivity
  obtain ⟨t,ht⟩ := hx
  have hc : d.Coprime a := by
    have hg : d.gcd a ∣ 1+a*t := (Nat.gcd_dvd_left d a).trans ht
    have hg' := dvd_mul_of_dvd_left (Nat.gcd_dvd_right d a) t
    exact Nat.dvd_one.mp ((Nat.dvd_add_left hg').mp hg)
  have he (l : ℕ) (hl : d ∣ 1+a*l) : l ≡ t [MOD d] := by
    have h1 := (Nat.modEq_zero_iff_dvd.mpr hl).trans (Nat.modEq_zero_iff_dvd.mpr ht).symm
    exact Nat.ModEq.cancel_left_of_coprime hc (Nat.ModEq.add_left_cancel' 1 h1)
  have hcount := (abs_le.mp (PrimeInterval.count t (Nat.zero_le J) hd)).2
  have h1 : (1:ℝ) ≤ (J:ℝ)/d := (le_div_iff₀ (by positivity)).mpr
    (by simpa using (Nat.cast_le.mpr hj : (d:ℝ) ≤ J))
  have hs : (Finset.Icc 1 J).filter (fun l => d ∣ 1+a*l) ⊆
      (Finset.Ioc 0 J).filter (fun l => l ≡ t [MOD d]) := by
    intro l hl
    obtain ⟨h,h'⟩ := Finset.mem_filter.mp hl
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr (Finset.mem_Icc.mp h),he l h'⟩
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  refine (Nat.cast_le.mpr (Finset.card_le_card hs)).trans ?_
  rw [Nat.cast_zero,sub_zero] at hcount
  rw [div_eq_mul_inv] at h1 hcount
  linarith only [h1,hcount]

end BPSW.PairClass
end

/- Adapted from BPSW.PairDivisors in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.PairDivisors

set_option maxHeartbeats 850000 in
noncomputable def hits (S : Finset ℕ) (a l : ℕ) : ℝ :=
  ∑ u ∈ S, if u ∣ 1+a*l then (1:ℝ) else 0

variable {S : Finset ℕ} {R J : ℕ}

set_option maxHeartbeats 850000 in
theorem bound (hr : R^2 ≤ J) (hs : S ⊆ Finset.Icc 1 R) (a : ℕ) :
    (∑ l ∈ Finset.Icc 1 J, hits S a l ^ 2) ≤ 2*J*(1+Real.log J)^4 := by
  let F (u v l : ℕ) := if u.lcm v ∣ 1+a*l then (1:ℝ) else 0
  have he (l : ℕ) : hits S a l ^ 2 = ∑ u ∈ S, ∑ v ∈ S, F u v l := by
    rw [sq,hits,Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases h : u ∣ 1+a*l <;> by_cases h' : v ∣ 1+a*l <;> simp [F,Nat.lcm_dvd_iff,h,h']
  simp_rw [he]
  rw [Finset.sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (PairLcm.bound hr hs) (by positivity))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun u hu => ?_
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_le_sum fun v hv => ?_
  obtain ⟨hl,hh⟩ := Finset.mem_Ioc.mp (PairLcm.range hr (hs hu) (hs hv))
  exact PairClass.bound hl hh

end BPSW.PairDivisors
end

/- Adapted from BPSW.PairFiber in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.PairFiber

open BPSW.PairDivisors

set_option maxHeartbeats 850000 in
noncomputable def F (S T : Finset ℕ) (D B : ℕ → ℝ) (a l : ℕ) :=
  ∑ u ∈ S, ∑ v ∈ T, if u*v = 1+a*l then D u * B v else 0

variable {S T : Finset ℕ} {D B : ℕ → ℝ} {a l u J R : ℕ} {C : ℝ}

set_option maxHeartbeats 850000 in
theorem swap (S T : Finset ℕ) (D B : ℕ → ℝ) (a l : ℕ) :
    F S T D B a l = F T S B D a l := by
  rw [F,F,Finset.sum_comm]
  exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ =>
    by rw [mul_comm u v,mul_comm (D u)]

set_option maxHeartbeats 850000 in
private theorem row (h : ∀ v ∈ T, |D u * B v| ≤ C) (hu : 1 ≤ u) (hc : 0 ≤ C) (a l : ℕ) :
    |∑ v ∈ T, if u*v = 1+a*l then D u * B v else 0| ≤
      C * (if u ∣ 1+a*l then 1 else 0) := by
  by_cases hx : ∃ v ∈ T, u*v = 1+a*l
  · obtain ⟨v,hv,he⟩ := hx
    rw [Finset.sum_eq_single_of_mem v hv,if_pos he,if_pos (show u ∣ 1+a*l from ⟨v,he.symm⟩),mul_one]
    · exact h v hv
    · exact fun w _ hn => if_neg fun h' => hn (Nat.eq_of_mul_eq_mul_left hu (h'.trans he.symm))
  rw [Finset.sum_eq_zero fun v hv => if_neg fun he => hx ⟨v,hv,he⟩,abs_zero]
  split <;> simp [hc]

set_option maxHeartbeats 850000 in
theorem point (h : ∀ u ∈ S, ∀ v ∈ T, |D u * B v| ≤ C)
    (hs : S ⊆ Finset.Icc 1 R) (hc : 0 ≤ C) (a l : ℕ) :
    |F S T D B a l| ≤ C * hits S a l := by
  rw [F,hits,Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u hu =>
    row (h u hu) (Finset.mem_Icc.mp (hs hu)).1 hc a l)

set_option maxHeartbeats 850000 in
theorem bound (h : ∀ u ∈ S, ∀ v ∈ T, |D u * B v| ≤ C)
    (hs : S ⊆ Finset.Icc 1 R) (hc : 0 ≤ C) (hr : R^2 ≤ J) (a : ℕ) :
    (∑ l ∈ Finset.Icc 1 J, (F S T D B a l)^2) ≤ C^2 * (2*J*(1+Real.log J)^4) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (PairDivisors.bound hr hs a) (sq_nonneg _))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [← mul_pow,← sq_abs (F S T D B a l)]
  exact pow_le_pow_left₀ (abs_nonneg _) (point h hs hc a l) _

end BPSW.PairFiber
end

/- Adapted from BPSW.PairExact in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators

namespace BPSW.PairExact

theorem exists_iff {a b M N J : ℕ} (ha : 0 < a) (_hb : 0 < b) (hc : a.Coprime b)
    (hM : 1 < M) (hN : 1 < N) (hJ : M-1 < a*(J+1)) :
    (∃ l ∈ Finset.Icc 1 J, M = 1+a*l ∧ N = 1+b*l) ↔ b*(M-1) = a*(N-1) := by
  constructor
  · rintro ⟨l, _, hm, hn⟩
    have hm' : M-1 = a*l := by omega
    have hn' : N-1 = b*l := by omega
    rw [hm', hn']
    ring
  · intro he
    have hd : a ∣ b*(M-1) := by
      rw [he]
      exact dvd_mul_right _ _
    obtain ⟨l, hl⟩ := hc.dvd_of_dvd_mul_left hd
    have hn : N-1 = b*l := by
      apply Nat.eq_of_mul_eq_mul_left ha
      calc
        _ = b*(M-1) := he.symm
        _ = _ := by rw [hl]; ring
    have hmul : 0 < a*l := by rw [← hl]; omega
    have hpos : 1 ≤ l := Nat.pos_of_mul_pos_left hmul
    have hlt : a*l < a*(J+1) := hl ▸ hJ
    have hle : l ≤ J := Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_left hlt)
    exact ⟨l, Finset.mem_Icc.mpr ⟨hpos, hle⟩, by omega, by omega⟩

theorem sum {a b M N J : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b)
    (hM : 1 < M) (hN : 1 < N) (hJ : M-1 < a*(J+1)) :
    (∑ l ∈ Finset.Icc 1 J, if M = 1+a*l ∧ N = 1+b*l then (1:ℝ) else 0) =
      if b*(M-1) = a*(N-1) then 1 else 0 := by
  have hh := exists_iff ha hb hc hM hN hJ
  by_cases he : b*(M-1) = a*(N-1)
  · obtain ⟨l, hl, hm, hn⟩ := hh.mpr he
    rw [if_pos he, Finset.sum_eq_single_of_mem l hl, if_pos ⟨hm, hn⟩]
    intro t _ hne
    apply if_neg
    intro ht
    exact hne (Nat.eq_of_mul_eq_mul_left ha (Nat.add_left_cancel (ht.1.symm.trans hm)))
  · rw [if_neg he]
    exact Finset.sum_eq_zero fun l hl => if_neg fun h => he (hh.mp ⟨l, hl, h⟩)

end BPSW.PairExact
end

/- Adapted from BPSW.PairDet in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators

namespace BPSW.PairDet

set_option maxHeartbeats 650000 in
noncomputable def value (S T : Finset ℕ) (D B : ℕ → ℝ) (a b : ℕ) : ℝ :=
  ∑ u ∈ S, ∑ v ∈ T, ∑ r ∈ S, ∑ s ∈ T,
    if b*(u*v-1) = a*(r*s-1) then (D u*B v)*(D r*B s) else 0

set_option maxHeartbeats 650000 in
theorem sum {S T : Finset ℕ} {D B : ℕ → ℝ} {a b J : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b)
    (h : ∀ u ∈ S, ∀ v ∈ T, 1 < u*v ∧ u*v-1 < a*(J+1)) :
    (∑ l ∈ Finset.Icc 1 J, PairFiber.F S T D B a l * PairFiber.F S T D B b l) =
      value S T D B a b := by
  let I := Finset.Icc 1 J
  let A := S ×ˢ T
  let M (x : ℕ × ℕ) := x.1*x.2
  let C (x : ℕ × ℕ) := D x.1*B x.2
  let K (a l : ℕ) (x : ℕ × ℕ) := if M x = 1+a*l then C x else 0
  have hF (d l : ℕ) : PairFiber.F S T D B d l = ∑ x ∈ A, K d l x := by
    simp only [PairFiber.F, A, K, M, C, Finset.sum_product]
  have hA (x : ℕ × ℕ) (hx : x ∈ A) : 1 < M x ∧ M x - 1 < a*(J+1) := by
    obtain ⟨hu, hv⟩ := Finset.mem_product.mp hx
    exact h x.1 hu x.2 hv
  have hpoint (x y : ℕ × ℕ) (hx : x ∈ A) (hy : y ∈ A) :
      (∑ l ∈ I, K a l x * K b l y) =
        if b*(M x - 1) = a*(M y - 1) then C x*C y else 0 := by
    calc
      _ = ∑ l ∈ I, (if M x = 1+a*l ∧ M y = 1+b*l then (1:ℝ) else 0) * (C x*C y) := by
        apply Finset.sum_congr rfl
        intro l _
        by_cases hx' : M x = 1+a*l <;> by_cases hy' : M y = 1+b*l <;> simp [K, hx', hy']
      _ = (∑ l ∈ I, if M x = 1+a*l ∧ M y = 1+b*l then (1:ℝ) else 0) * (C x*C y) :=
        (Finset.sum_mul ..).symm
      _ = _ := by
        rw [show (∑ l ∈ I, if M x = 1+a*l ∧ M y = 1+b*l then (1:ℝ) else 0) =
          if b*(M x - 1) = a*(M y - 1) then 1 else 0 from
          PairExact.sum ha hb hc (hA x hx).1 (hA y hy).1 (hA x hx).2]
        by_cases he : b*(M x - 1) = a*(M y - 1) <;> simp [he]
  calc
    _ = ∑ l ∈ I, ∑ z ∈ A ×ˢ A, K a l z.1 * K b l z.2 := by
      apply Finset.sum_congr rfl
      intro l _
      rw [hF a l, hF b l, Finset.sum_product' A A (fun x y => K a l x * K b l y), Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ => by rw [Finset.mul_sum]
    _ = ∑ z ∈ A ×ˢ A, ∑ l ∈ I, K a l z.1 * K b l z.2 := Finset.sum_comm
    _ = ∑ z ∈ A ×ˢ A, if b*(M z.1 - 1) = a*(M z.2 - 1) then C z.1*C z.2 else 0 := by
      apply Finset.sum_congr rfl
      intro z hz
      obtain ⟨hx, hy⟩ := Finset.mem_product.mp hz
      exact hpoint z.1 z.2 hx hy
    _ = _ := by simp only [value, A, M, C, Finset.sum_product]

end BPSW.PairDet
end

/- Adapted from BPSW.ArcSplit in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.ArcSplit

open BPSW.ArcGate BPSW.ArcOrtho
variable {G : ℕ} [NeZero G] {a b M N Y : ℕ}

set_option maxHeartbeats 850000 in
noncomputable def entry (U : Finset (ZMod G)) (Y a b M N : ℕ) :=
  if |t a b M N| ≤ (Y:ℤ) then kernel U (phase a b M N : ZMod G) else 0

set_option maxHeartbeats 850000 in
theorem entry_eq (U : Finset (ZMod G)) (ha : Y ≤ a ∧ a < 2*Y) (hb : Y ≤ b ∧ b < 2*Y)
    (hM : 1 ≤ M) (hN : 1 ≤ N) (hG : 2*Y < G) :
    entry U Y a b M N + entry (Finset.univ \ U) Y a b M N =
      if b*(M-1) = a*(N-1) then 1 else 0 := by
  simp only [entry,determinant_iff ha hb hM hN hG]
  by_cases ht : |t a b M N| ≤ (Y:ℤ)
  · simp only [ht,true_and,ite_true,ArcOrtho.split]
  simp [ht]

set_option maxHeartbeats 850000 in
theorem norm_entry (U : Finset (ZMod G)) (Y a b M N : ℕ) :
    ‖entry U Y a b M N‖ ≤ (U.card:ℝ)/G := by
  unfold entry
  split
  · exact norm_bound _ _
  rw [norm_zero]
  positivity

set_option maxHeartbeats 850000 in
noncomputable def value (U : Finset (ZMod G)) (Y : ℕ) (S T : Finset ℕ) (D B : ℕ → ℝ)
    (a b : ℕ) : ℂ :=
  ∑ u ∈ S, ∑ v ∈ T, ∑ r ∈ S, ∑ s ∈ T,
    entry U Y a b (u*v) (r*s) * (↑((D u*B v)*(D r*B s)):ℂ)

set_option maxHeartbeats 850000 in
theorem split {S T : Finset ℕ} (U : Finset (ZMod G)) (D B : ℕ → ℝ)
    (ha : Y ≤ a ∧ a < 2*Y) (hb : Y ≤ b ∧ b < 2*Y)
    (h : ∀ u ∈ S, ∀ v ∈ T, 1 ≤ u*v) (hG : 2*Y < G) :
    value U Y S T D B a b + value (Finset.univ \ U) Y S T D B a b =
      (PairDet.value S T D B a b : ℂ) := by
  simp only [value,PairDet.value,Complex.ofReal_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv =>
    Finset.sum_congr rfl fun r hr => Finset.sum_congr rfl fun s hs => ?_
  rw [← add_mul,entry_eq U ha hb (h u hu v hv) (h r hr s hs) hG]
  split <;> simp

end BPSW.ArcSplit
end

/- Adapted from BPSW.MarkTail in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators

namespace BPSW.MarkTail

theorem bound {S : Finset ℕ} {a : ℕ} (ha : 1 ≤ a) (hS : ∀ p ∈ S, a < p) :
    (∑ p ∈ S, (1 : ℝ) / (p : ℝ)^2) ≤ 1 / (a : ℝ) := by
  have hw (p : ℕ) (hp : p ∈ S) (_ : (1 : ℝ) / (p : ℝ) ≠ 0) :
      a < p ∧ |(1 : ℝ) / (p : ℝ)| ≤ 1 / (p : ℝ) := by
    refine ⟨hS p hp, ?_⟩
    rw [abs_of_nonneg (by positivity : 0 ≤ (1 : ℝ) / (p : ℝ))]
  have hh := SieveWindowNorm.bound S (fun p => (1 : ℝ) / (p : ℝ)) a ha 1 hw
  simpa only [div_pow, one_pow] using hh

end BPSW.MarkTail
end

/- Adapted from BPSW.PairCount in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators

namespace BPSW.PairCount

set_option maxHeartbeats 650000 in
private theorem multiples {A : Finset ℕ} {M p : ℕ} (hp : 0 < p)
    (hA : ∀ a ∈ A, 0 < a ∧ a ≤ M) :
    (A.filter (fun a => p ∣ a)).card ≤ M/p := by
  have hc : (A.filter (fun a => p ∣ a)).card ≤ (Finset.Icc 1 (M/p)).card := by
    apply Finset.card_le_card_of_injOn (fun a => a/p)
    · intro a ha
      obtain ⟨ha', hd⟩ := Finset.mem_filter.mp ha
      obtain ⟨ha0, haM⟩ := hA a ha'
      exact Finset.mem_Icc.mpr
        ⟨Nat.div_pos (Nat.le_of_dvd ha0 hd) hp, Nat.div_le_div_right haM⟩
    · intro a ha b hb he
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      have he' := congrArg (fun x : ℕ => x*p) he
      simpa only [Nat.div_mul_cancel ha', Nat.div_mul_cancel hb'] using he'
  simpa only [Nat.card_Icc, Nat.add_sub_cancel] using hc

set_option maxHeartbeats 650000 in
theorem bound {A : Finset ℕ} {Y L : ℕ} (hL : 1 ≤ L)
    (hA : ∀ a ∈ A, 0 < a ∧ a ≤ 2*Y ∧ ∀ p : ℕ, p.Prime → p ∣ a → L < p) :
    (((A ×ˢ A).filter (fun x => ¬ x.1.Coprime x.2)).card : ℝ) ≤ 4*(Y:ℝ)^2/L := by
  let S := (Finset.Ioc L (2*Y)).filter Nat.Prime
  let F (p : ℕ) := A.filter (fun a => p ∣ a)
  let Bad := (A ×ˢ A).filter (fun x => ¬ x.1.Coprime x.2)
  change (Bad.card : ℝ) ≤ 4*(Y:ℝ)^2/L
  have hl (p : ℕ) (hp : p ∈ S) : L < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
  have hp (p : ℕ) (hp : p ∈ S) : p.Prime := (Finset.mem_filter.mp hp).2
  have hCover : Bad ⊆ S.biUnion (fun p => F p ×ˢ F p) := by
    intro x hx
    obtain ⟨hxx, hnc⟩ := Finset.mem_filter.mp hx
    obtain ⟨hxa, hxb⟩ := Finset.mem_product.mp hxx
    obtain ⟨p, hprime, hd⟩ := Nat.exists_prime_and_dvd
      (show Nat.gcd x.1 x.2 ≠ 1 from hnc)
    have hpa := hd.trans (Nat.gcd_dvd_left _ _)
    have hpb := hd.trans (Nat.gcd_dvd_right _ _)
    obtain ⟨ha0, haY, haL⟩ := hA x.1 hxa
    have hps : p ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_Ioc.mpr ⟨haL p hprime hpa, (Nat.le_of_dvd ha0 hpa).trans haY⟩, hprime⟩
    exact Finset.mem_biUnion.mpr ⟨p, hps, Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨hxa, hpa⟩, Finset.mem_filter.mpr ⟨hxb, hpb⟩⟩⟩
  have hCard : Bad.card ≤ ∑ p ∈ S, (F p).card^2 := calc
    Bad.card ≤ (S.biUnion (fun p => F p ×ˢ F p)).card := Finset.card_le_card hCover
    _ ≤ ∑ p ∈ S, (F p ×ˢ F p).card := Finset.card_biUnion_le
    _ = _ := by simp only [Finset.card_product, pow_two]
  have hEach (p : ℕ) (hps : p ∈ S) : ((F p).card : ℝ) ≤ 2*(Y:ℝ)/(p:ℝ) := by
    have hp0 := (hp p hps).pos
    have hm : (F p).card ≤ 2*Y/p := multiples hp0 (fun a ha => ⟨(hA a ha).1, (hA a ha).2.1⟩)
    apply (le_div_iff₀ (Nat.cast_pos.mpr hp0)).mpr
    exact_mod_cast ((Nat.le_div_iff_mul_le hp0).mp hm)
  calc
    _ ≤ ∑ p ∈ S, ((F p).card : ℝ)^2 := by exact_mod_cast hCard
    _ ≤ ∑ p ∈ S, (2*(Y:ℝ)/(p:ℝ))^2 :=
      Finset.sum_le_sum (fun p hps => pow_le_pow_left₀ (Nat.cast_nonneg _) (hEach p hps) 2)
    _ = (4*(Y:ℝ)^2) * ∑ p ∈ S, (1:ℝ)/(p:ℝ)^2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      rw [div_pow]
      ring
    _ ≤ (4*(Y:ℝ)^2) * (1/(L:ℝ)) :=
      mul_le_mul_of_nonneg_left (MarkTail.bound hL hl) (by positivity)
    _ = _ := by ring

end BPSW.PairCount
end

/- Adapted from BPSW.PairOverlap in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.PairOverlap

open BPSW.PairFiber

set_option maxHeartbeats 850000 in
def good (A : Finset ℕ) := (A ×ˢ A).filter fun x => x.1.Coprime x.2

set_option maxHeartbeats 850000 in
noncomputable def off (A : Finset ℕ) (J : ℕ) (U : ℕ → ℕ → ℝ) :=
  ∑ x ∈ good A, ∑ l ∈ Finset.Icc 1 J, U x.1 l * U x.2 l

variable {A : Finset ℕ} {Y L J : ℕ} {U : ℕ → ℕ → ℝ} {M : ℝ}

set_option maxHeartbeats 850000 in
theorem bound (hL : 1 ≤ L)
    (hA : ∀ a ∈ A, 0 < a ∧ a ≤ 2*Y ∧ ∀ p : ℕ, p.Prime → p ∣ a → L < p)
    (hM : 0 ≤ M) (hu : ∀ a ∈ A, (∑ l ∈ Finset.Icc 1 J, (U a l)^2) ≤ M) :
    |(∑ l ∈ Finset.Icc 1 J, (∑ a ∈ A, U a l)^2) - off A J U| ≤ 4*(Y:ℝ)^2/L * M := by
  let V (x : ℕ × ℕ) := ∑ l ∈ Finset.Icc 1 J, U x.1 l * U x.2 l
  let bad := (A ×ˢ A).filter (fun x => ¬ x.1.Coprime x.2)
  have he : (∑ l ∈ Finset.Icc 1 J, (∑ a ∈ A, U a l)^2) = ∑ x ∈ A ×ˢ A, V x := by
    unfold V
    rw [Finset.sum_comm (s := A ×ˢ A)]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [sq,Finset.sum_product,Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => Finset.mul_sum _ _ _
  have hx : (∑ x ∈ good A, V x) + (∑ x ∈ bad, V x) = ∑ x ∈ A ×ˢ A, V x :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  have hv (x : ℕ × ℕ) (h : x ∈ bad) : |V x| ≤ M := by
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp (Finset.mem_filter.mp h).1
    have hh (l : ℕ) : |U x.1 l * U x.2 l| ≤ ((U x.1 l)^2 + (U x.2 l)^2)/2 := by
      exact abs_le.mpr ⟨by linarith only [sq_nonneg (U x.1 l + U x.2 l)],
        by linarith only [sq_nonneg (U x.1 l - U x.2 l)]⟩
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun l _ => hh l).trans ?_)
    rw [← Finset.sum_div,Finset.sum_add_distrib]
    linarith only [hu _ ha,hu _ hb]
  rw [he,← hx,show off A J U = ∑ x ∈ good A, V x from rfl,add_sub_cancel_left]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hv).trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (PairCount.bound hL hA) hM

end BPSW.PairOverlap
end

/- Adapted from BPSW.TagDyad in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.MasterCrt

namespace BPSW.TagDyad

variable {a b z : ℕ}

set_option maxHeartbeats 850000 in
theorem address (ha : 0 < a) (hz : 1 ≤ z) (hu : z < 2^b) (hd : a ∣ z) :
    Nat.log 2 a ∈ Finset.range b ∧ z/a ∈ Finset.Icc 1 (2^b/2^(Nat.log 2 a)) := by
  have hh := Nat.le_of_dvd hz hd
  have hl := Nat.pow_log_le_self 2 ha.ne'
  refine ⟨Finset.mem_range.mpr ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    (hl.trans_lt (hh.trans_lt hu))), Finset.mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le ha).mpr
      (by simpa using hh),?_⟩⟩
  exact (Nat.div_le_div_right hu.le).trans (Nat.div_le_div_left hl (by positivity))

set_option maxHeartbeats 850000 in
def matchAt (a z y l : ℕ) := Nat.log 2 a = y ∧ a*l = z

set_option maxHeartbeats 850000 in
theorem sum (ha : 0 < a) (hz : 1 ≤ z) (hu : z < 2^b) (G : ℕ → ℝ) :
    (if a ∣ z then G (z/a) else 0) =
      ∑ y ∈ Finset.range b, ∑ l ∈ Finset.Icc 1 (2^b/2^y), if matchAt a z y l then G l else 0 := by
  by_cases hd : a ∣ z
  · obtain ⟨hy,hl⟩ := address ha hz hu hd
    rw [if_pos hd,Finset.sum_eq_single_of_mem _ hy]
    · rw [Finset.sum_eq_single_of_mem _ hl]
      · exact (if_pos (show matchAt a z (Nat.log 2 a) (z/a) from ⟨rfl,Nat.mul_div_cancel' hd⟩)).symm
      intro l _ hn
      exact if_neg fun h => hn (Nat.eq_of_mul_eq_mul_left ha (h.2.trans (Nat.mul_div_cancel' hd).symm))
    intro y _ hn
    exact Finset.sum_eq_zero fun l _ => if_neg fun h => hn h.1.symm
  rw [if_neg hd]
  exact (Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun l _ =>
    if_neg fun h => hd ⟨l,h.2.symm⟩).symm

end BPSW.TagDyad
end

/- Adapted from BPSW.TagRemoval in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.MasterCrt

namespace BPSW.TagRemoval

open BPSW.TagChoice BPSW.MarkPoint

variable {I : Finset ℕ} {P : ℕ → Finset ℕ} {z : ℕ}

set_option maxHeartbeats 850000 in
theorem marks_eq (hp : ∀ i ∈ I, Primes (P i)) (hd : Set.PairwiseDisjoint (I : Set ℕ) P)
    (f : Tags I P) (i : ↥I) (hz : product f ∣ z) :
    marks (P i) (z / (f i).val) = marks (P i) (z / product f) := by
  let T := (Finset.univ : Finset ↥I).erase i
  let r := ∏ j ∈ T, (f j).val
  have he : product f = (f i).val * r :=
    (Finset.mul_prod_erase Finset.univ (fun j => (f j).val) (Finset.mem_univ i)).symm
  have ht := hp _ i.property _ (f i).property
  have hdiv : z / (f i).val = r * (z / product f) := by
    have hh := Nat.mul_div_cancel' hz
    conv_lhs => lhs; rw [← hh]
    rw [he,mul_assoc,Nat.mul_div_cancel_left _ ht.pos]
  rw [hdiv]
  ext q
  simp only [marks,Finset.mem_filter]
  refine ⟨fun ⟨hq,h⟩ => ⟨hq,?_⟩,fun ⟨hq,h⟩ => ⟨hq,dvd_mul_of_dvd_right h r⟩⟩
  have hq' := hp _ i.property q hq
  refine (hq'.dvd_mul.mp h).resolve_left ?_
  intro h'
  obtain ⟨j,hj,hqj⟩ := (hq'.prime.dvd_finsetProd_iff (fun j => (f j).val)).mp h'
  have hn := (Finset.mem_erase.mp hj).1
  have hj' := hp _ j.property _ (f j).property
  have he' := ((Nat.dvd_prime hj').mp hqj).resolve_left hq'.ne_one
  exact Finset.disjoint_left.mp (hd j.property i.property (fun e => hn (Subtype.ext e)))
    (f j).property (he' ▸ hq)

set_option maxHeartbeats 850000 in
noncomputable def L (I : Finset ℕ) (P : ℕ → Finset ℕ) (x : ℕ) : ℝ :=
  ∏ i : ↥I, (1 + (ω (P i) x : ℝ))

set_option maxHeartbeats 850000 in
theorem one_le (I : Finset ℕ) (P : ℕ → Finset ℕ) (x : ℕ) : 1 ≤ L I P x :=
  Finset.one_le_prod₀ (fun _ _ => le_add_of_nonneg_right (Nat.cast_nonneg _))

set_option maxHeartbeats 850000 in
noncomputable def piece (S : Finset ℕ) (z q : ℕ) : ℝ :=
  if q ∣ z then 1 / (1 + (ω S (z/q) : ℝ)) else 0

set_option maxHeartbeats 850000 in
theorem term_eq (hp : ∀ i ∈ I, Primes (P i)) (hd : Set.PairwiseDisjoint (I : Set ℕ) P)
    (f : Tags I P) (z : ℕ) :
    (∏ i : ↥I, piece (P i) z (f i).val) =
      if product f ∣ z then 1 / L I P (z / product f) else 0 := by
  by_cases hz : product f ∣ z
  · rw [if_pos hz,L,one_div,← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [piece,if_pos ((TagChoice.dvd_iff hp hd f).mp hz i),one_div,ω,ω,marks_eq hp hd f i hz]
  rw [if_neg hz]
  obtain ⟨i,hi⟩ := not_forall.mp (mt (TagChoice.dvd_iff hp hd f).mpr hz)
  exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

end BPSW.TagRemoval
end

/- Adapted from BPSW.TagExpand in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.MasterCrt

namespace BPSW.TagExpand

open BPSW.TagChoice BPSW.TagRemoval BPSW.MarkPoint BPSW.MarkLoss

variable {I : Finset ℕ} {P : ℕ → Finset ℕ}

set_option maxHeartbeats 850000 in
theorem formula (hp : ∀ i ∈ I, Primes (P i)) (hd : Set.PairwiseDisjoint (I : Set ℕ) P)
    (z : ℕ) :
    Z I P z = ∑ f : Tags I P, if product f ∣ z then 1 / L I P (z / product f) else 0 := by
  have he (S : Finset ℕ) : localZ S z = ∑ p : ↥S, piece S z p.val := by
    rw [localZ,marks,Finset.sum_filter]
    exact (Finset.sum_attach S (piece S z)).symm
  rw [Z,← Finset.prod_attach]
  simp only [he]
  refine (Fintype.prod_sum (κ := fun i : ↥I => ↥(P i)) (fun i p => piece (P i) z p.val)).trans ?_
  exact Finset.sum_congr rfl fun f _ => term_eq hp hd f z

end BPSW.TagExpand
end

/- Adapted from BPSW.TagPoint in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.MasterCrt

namespace BPSW.TagPoint

open BPSW.TagChoice BPSW.TagRemoval BPSW.TagDyad BPSW.MarkLoss

variable {I : Finset ℕ} {P : ℕ → Finset ℕ} {b z : ℕ} {G : ℕ → ℝ}

set_option maxHeartbeats 850000 in
theorem identity (hp : ∀ i ∈ I, Primes (P i)) (hd : Set.PairwiseDisjoint (I : Set ℕ) P)
    (hg : ∀ f : Tags I P, ∀ l, G (product f * l) = G l) (hz : 1 ≤ z) (hu : z < 2^b)
    (D B : ℝ) :
    G z * Z I P z * D * B =
      ∑ y ∈ Finset.range b, ∑ l ∈ Finset.Icc 1 (2^b/2^y), G l / L I P l *
        ∑ f : Tags I P, if matchAt (product f) z y l then D*B else 0 := by
  rw [TagExpand.formula hp hd,Finset.mul_sum,Finset.sum_mul,Finset.sum_mul]
  simp only [Finset.mul_sum]
  conv_rhs =>
    arg 2; ext y; rw [Finset.sum_comm]
  rw [Finset.sum_comm (s := Finset.range b)]
  refine Finset.sum_congr rfl fun f _ => ?_
  refine Eq.trans ?_ ((TagDyad.sum (TagChoice.positive hp f) hz hu
    (fun l => G l / L I P l * (D*B))).trans ?_)
  · by_cases hf : product f ∣ z
    · rw [if_pos hf,if_pos hf]
      have he := hg f (z / product f)
      rw [Nat.mul_div_cancel' hf] at he
      rw [he]
      ring
    simp [hf]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun l _ => ?_
  rw [mul_ite,mul_zero]

end BPSW.TagPoint
end

/- Adapted from BPSW.TagRect in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.MasterCrt

namespace BPSW.TagRect

open BPSW.TagChoice BPSW.TagRemoval BPSW.TagDyad BPSW.MarkLoss

set_option maxHeartbeats 850000 in
noncomputable def vector (I : Finset ℕ) (P : ℕ → Finset ℕ) (S T : Finset ℕ)
    (D B : ℕ → ℝ) (y l : ℕ) : ℝ :=
  ∑ u ∈ S, ∑ v ∈ T, ∑ f : Tags I P,
    if matchAt (product f) (u*v-1) y l then D u * B v else 0

variable {I S T : Finset ℕ} {P : ℕ → Finset ℕ} {b y l : ℕ} {G D B : ℕ → ℝ} {A : ℝ}

set_option maxHeartbeats 850000 in
private theorem swap (U V : Finset ℕ) (W : ℕ → Finset ℕ) (f : ℕ → ℕ → ℕ → ℝ) :
    (∑ u ∈ U, ∑ v ∈ V, ∑ w ∈ W v, f u v w) =
      ∑ v ∈ V, ∑ w ∈ W v, ∑ u ∈ U, f u v w := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun v _ => Finset.sum_comm

set_option maxHeartbeats 850000 in
theorem identity (hp : ∀ i ∈ I, Primes (P i)) (hd : Set.PairwiseDisjoint (I : Set ℕ) P)
    (hg : ∀ f : Tags I P, ∀ l, G (product f * l) = G l)
    (hu : ∀ u ∈ S, ∀ v ∈ T, 1 ≤ u*v-1 ∧ u*v-1 < 2^b) (D B : ℕ → ℝ) :
    (∑ u ∈ S, ∑ v ∈ T, G (u*v-1) * Z I P (u*v-1) * D u * B v) =
      ∑ y ∈ Finset.range b, ∑ l ∈ Finset.Icc 1 (2^b/2^y), G l / L I P l *
        vector I P S T D B y l := by
  let F (u v y l : ℕ) := G l / L I P l *
    ∑ f : Tags I P, if matchAt (product f) (u*v-1) y l then D u * B v else 0
  let W (y : ℕ) := Finset.Icc 1 (2^b/2^y)
  have he (u : ℕ) (hu' : u ∈ S) :
      (∑ v ∈ T, G (u*v-1) * Z I P (u*v-1) * D u * B v) =
        ∑ y ∈ Finset.range b, ∑ l ∈ W y, ∑ v ∈ T, F u v y l := by
    refine Eq.trans ?_ (swap T (Finset.range b) W (F u))
    exact Finset.sum_congr rfl fun v hv =>
      TagPoint.identity hp hd hg (hu u hu' v hv).1 (hu u hu' v hv).2 _ _
  rw [Finset.sum_congr rfl he,swap S (Finset.range b) W (fun u y l => ∑ v ∈ T, F u v y l)]
  simp only [F,W,vector,Finset.mul_sum]

set_option maxHeartbeats 850000 in
theorem support (hg : ∀ f : Tags I P, ∀ l, G (product f * l) = G l)
    (hu : ∀ u ∈ S, ∀ v ∈ T, |G (u*v-1)| ≤ A)
    (hv : vector I P S T D B y l ≠ 0) : |G l / L I P l| ≤ A := by
  have hh : |G l| ≤ A := by
    by_contra hn
    refine hv (Finset.sum_eq_zero fun u h => Finset.sum_eq_zero fun v h' =>
      Finset.sum_eq_zero fun f _ => if_neg ?_)
    intro hx
    apply hn
    rw [← hg f l,hx.2]
    exact hu u h v h'
  have hl := TagRemoval.one_le I P l
  rw [abs_div,abs_of_nonneg (zero_le_one.trans hl)]
  exact (div_le_self (abs_nonneg _) hl).trans hh

end BPSW.TagRect
end

/- Adapted from BPSW.PairTags in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.PairTags

open BPSW.BandGrid BPSW.BandFamily BPSW.TagChoice BPSW.TagDyad BPSW.MasterCrt

set_option maxHeartbeats 850000 in
def tags (I : Finset ℕ) (P : ℕ → Finset ℕ) (y : ℕ) :=
  (Finset.univ.filter fun f : Tags I P => Nat.log 2 (product f) = y).image product

variable {K b y : ℕ} {I S T : Finset ℕ} {P : ℕ → Finset ℕ}

set_option maxHeartbeats 850000 in
theorem bounds (h : Family K b I P) (hg : 244 ≤ g K b) (y : ℕ) :
    ∀ a ∈ tags I P y, 0 < a ∧ 2^y ≤ a ∧ a < 2*2^y ∧
      ∀ p : ℕ, p.Prime → p ∣ a → b^24 < p := by
  intro a ha
  obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp ha
  have hp : ∀ i ∈ I, Primes (P i) := fun i hi q h' => (Finset.mem_filter.mp (h.band i hi h')).2
  have hpos := TagChoice.positive hp f
  rw [← (Finset.mem_filter.mp hf).2,← pow_succ']
  refine ⟨hpos,Nat.pow_log_le_self _ hpos.ne',Nat.lt_pow_succ_log_self (by decide) _,?_⟩
  intro p hprime hd
  obtain ⟨i,_,hi⟩ := (hprime.prime.dvd_finsetProd_iff (fun j => (f j).val)).mp hd
  have he := ((Nat.dvd_prime (hp _ i.property _ (f i).property)).mp hi).resolve_left hprime.ne_one
  rw [he]
  exact (BandSize.lower (K := K) (b := b) (C := 24) hg i).2.trans_lt
    (Finset.mem_Ioc.mp (Finset.mem_filter.mp (h.band _ i.property (f i).property)).1).1

set_option maxHeartbeats 850000 in
theorem vector (h : Family K b I P) (hg : 1 ≤ g K b) (D B : ℕ → ℝ)
    (hu : ∀ u ∈ S, ∀ v ∈ T, 1 ≤ u*v) (y l : ℕ) :
    TagRect.vector I P S T D B y l =
      ∑ a ∈ tags I P y, PairFiber.F S T D B a l := by
  have hp : ∀ i ∈ I, Primes (P i) := fun i hi q h' => (Finset.mem_filter.mp (h.band i hi h')).2
  have ht := TagChoice.injective hp (BandFamily.disjoint h hg)
  rw [tags,Finset.sum_image ht.injOn,TagRect.vector]
  unfold PairFiber.F
  rw [Finset.sum_comm (s := Finset.univ.filter _)]
  refine Finset.sum_congr rfl fun u h1 => ?_
  rw [Finset.sum_comm (s := Finset.univ.filter _)]
  refine Finset.sum_congr rfl fun v h2 => ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun f _ => ?_
  have he : product f * l = u*v-1 ↔ u*v = 1+product f*l := by
    have := hu u h1 v h2
    omega
  simp only [matchAt,he,ite_and]

end BPSW.PairTags
end

/- Adapted from BPSW.PairPrice in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.PairPrice

variable {N Y J b : ℕ}

set_option maxHeartbeats 850000 in
theorem price (hb : 32 ≤ b) (hY : 0 < Y) (hj : J = 2*N/Y) (hh : Real.log J ≤ b) :
    4*(Y:ℝ)^2/↑(b^24:ℕ) * (((b:ℝ)^4)^2 * (2*J*(1+Real.log J)^4)) ≤
      (N:ℝ)*Y/(b:ℝ)^10 / 2 := by
  have hb' : (32:ℝ) ≤ b := by exact_mod_cast hb
  have hb0 : (0:ℝ) < b := by linarith
  have hu : (J:ℝ) * Y ≤ 2*(N:ℝ) := by
    exact_mod_cast (show J*Y ≤ 2*N by rw [hj]; exact Nat.div_mul_le_self _ _)
  have hc : 0 ≤ Real.log J := by
    by_cases h : J = 0
    · simp [h]
    exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ J by omega))
  have hl := pow_le_pow_left₀ (by positivity : 0 ≤ 1+Real.log J)
    (show 1+Real.log J ≤ 2*(b:ℝ) by linarith) 4
  have hx : (512:ℝ) ≤ (b:ℝ)^2 := by nlinarith only [hb']
  rw [Nat.cast_pow]
  calc
    _ ≤ 4*(Y:ℝ)^2/(b:ℝ)^24 * (((b:ℝ)^4)^2 * (2*J*(2*(b:ℝ))^4)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hl (by positivity)) (by positivity)) (by positivity)
    _ = (J* (Y:ℝ)) * (128*Y/(b:ℝ)^12) := by field_simp; ring
    _ ≤ (2*(N:ℝ)) * (128*Y/(b:ℝ)^12) := mul_le_mul_of_nonneg_right hu (by positivity)
    _ = 512 * ((N:ℝ)*Y/(2*(b:ℝ)^12)) := by ring
    _ ≤ (b:ℝ)^2 * ((N:ℝ)*Y/(2*(b:ℝ)^12)) := mul_le_mul_of_nonneg_right hx (by positivity)
    _ = _ := by field_simp

end BPSW.PairPrice
end

/- Adapted from BPSW.PairShort in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
namespace BPSW.PairShort

private theorem axis_mul {H V N k Y : ℕ} (hY : Y ≤ 2^k) (hk : 2 ≤ k)
    (hN : H*V ≤ N) (hs : 2^(2*k)*H ≤ V) :
    (2*H)^2 * Y ≤ 2*N := by
  have hp : 2*Y ≤ (2:ℕ)^(2*k) := calc
    _ ≤ 2*2^k := Nat.mul_le_mul_left 2 hY
    _ = (2:ℕ)^(k+1) := (pow_succ' _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  calc
    _ = 2 * ((2*Y)*(H*H)) := by ring
    _ ≤ 2 * (2^(2*k)*(H*H)) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hp)
    _ = 2 * (H*(2^(2*k)*H)) := by ring
    _ ≤ 2 * (H*V) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left H hs)
    _ ≤ _ := Nat.mul_le_mul_left 2 hN

theorem min_mul {H V N k Y : ℕ} (hY : Y ≤ 2^k) (hk : 2 ≤ k)
    (hN : H*V ≤ N) (hs : 2^(2*k)*H ≤ V ∨ 2^(2*k)*V ≤ H) :
    (2*min H V)^2 * Y ≤ 2*N := by
  rcases hs with hs | hs
  · exact (Nat.mul_le_mul_right Y (Nat.pow_le_pow_left
      (Nat.mul_le_mul_left 2 (min_le_left H V)) 2)).trans (axis_mul hY hk hN hs)
  · have hN' : V*H ≤ N := by simpa only [mul_comm V H] using hN
    exact (Nat.mul_le_mul_right Y (Nat.pow_le_pow_left
      (Nat.mul_le_mul_left 2 (min_le_right H V)) 2)).trans (axis_mul hY hk hN' hs)

theorem bound {H V N k Y : ℕ} (hY0 : 0 < Y) (hY : Y ≤ 2^k) (hk : 2 ≤ k)
    (hN : H*V ≤ N) (hs : 2^(2*k)*H ≤ V ∨ 2^(2*k)*V ≤ H) :
    (2*H)^2 ≤ 2*N/Y ∨ (2*V)^2 ≤ 2*N/Y := by
  have hh := (Nat.le_div_iff_mul_le hY0).mpr (min_mul hY hk hN hs)
  rcases le_total H V with h | h
  · exact Or.inl (by simpa only [min_eq_left h] using hh)
  · exact Or.inr (by simpa only [min_eq_right h] using hh)

end BPSW.PairShort
end

/- Adapted from BPSW.PairCost in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.PairCost

open BPSW.BandFamily BPSW.BandGrid BPSW.PairTags BPSW.PairOverlap BPSW.PairFiber

variable {I S T : Finset ℕ} {P : ℕ → Finset ℕ} {D B : ℕ → ℝ} {K b k y H V N : ℕ}

set_option maxHeartbeats 850000 in
theorem bound (hb : 32 ≤ b) (hN : 2*N = 2^b)
    (h : Family K b I P) (hg : 244 ≤ g K b) (hk : 2 ≤ k) (hy : y ≤ k)
    (hs : S ⊆ Finset.Icc 1 (2*H)) (ht : T ⊆ Finset.Icc 1 (2*V))
    (hv : H*V ≤ N) (hx : 2^(2*k)*H ≤ V ∨ 2^(2*k)*V ≤ H)
    (hd : ∀ u ∈ S, ∀ v ∈ T, |D u * B v| ≤ (b:ℝ)^4) :
    |(∑ l ∈ Finset.Icc 1 (2*N/2^y), (TagRect.vector I P S T D B y l)^2) -
      off (tags I P y) (2*N/2^y) (F S T D B)| ≤
        (N:ℝ)*(↑(2^y:ℕ):ℝ)/(b:ℝ)^10 / 2 := by
  let J := 2*N/2^y
  have hh : Real.log J ≤ b := by
    by_cases h0 : J = 0
    · simp [h0]
    have hj : J ≤ 2^b := (Nat.div_le_self _ _).trans_eq hN
    have hu := Real.log_le_log (by positivity : 0 < (J:ℝ)) (Nat.cast_le.mpr hj)
    rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow] at hu
    exact hu.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) MarkRatio.log_two_limits.2)
  have he (l : ℕ) := PairTags.vector h (by omega : 1 ≤ g K b) D B (S := S) (T := T)
    (fun u hu v hv' => Nat.mul_pos (Finset.mem_Icc.mp (hs hu)).1 (Finset.mem_Icc.mp (ht hv')).1) y l
  simp_rw [he]
  have ha (a : ℕ) (ha : a ∈ tags I P y) :
      0 < a ∧ a ≤ 2*2^y ∧ ∀ p : ℕ, p.Prime → p ∣ a → b^24 < p := by
    obtain ⟨hl,_,hu,hp⟩ := PairTags.bounds h hg y a ha
    exact ⟨hl,hu.le,hp⟩
  refine le_trans ?_ (PairPrice.price hb (by positivity : 0 < (2:ℕ)^y) rfl hh)
  refine PairOverlap.bound (Nat.one_le_pow _ _ (by omega)) ha
    (mul_nonneg (sq_nonneg _) (mul_nonneg (by positivity) (by positivity))) ?_
  intro a _
  rcases PairShort.bound (by positivity : 0 < (2:ℕ)^y)
    (Nat.pow_le_pow_right (by decide) hy) hk hv hx with hu|hu
  · exact PairFiber.bound hd hs (by positivity) hu a
  · simp_rw [PairFiber.swap S T D B a]
    exact PairFiber.bound (fun v hv' u hu' => by rw [mul_comm]; exact hd u hu' v hv')
      ht (by positivity) hu a

end BPSW.PairCost
end

/- Adapted from BPSW.TagCauchy in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators

namespace BPSW.TagCauchy

theorem bound (J : Finset ℕ) (G U : ℕ → ℝ) {A C : ℝ} (hA : 0 ≤ A)
    (hG : ∀ l ∈ J, U l ≠ 0 → |G l| ≤ A) (hU : (∑ l ∈ J, (U l)^2) ≤ C) :
    (∑ l ∈ J, G l * U l)^2 ≤ (J.card : ℝ) * A^2 * C := by
  have hpoint (l : ℕ) (hl : l ∈ J) : (G l * U l)^2 ≤ A^2 * (U l)^2 := by
    by_cases hz : U l = 0
    · simp [hz]
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg (G l)) hA).mpr (hG l hl hz)
  calc
    _ ≤ (J.card : ℝ) * ∑ l ∈ J, (G l * U l)^2 := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq J (fun _ => (1 : ℝ)) (fun l => G l * U l)
    _ ≤ (J.card : ℝ) * ∑ l ∈ J, A^2 * (U l)^2 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpoint) (Nat.cast_nonneg _)
    _ = (J.card : ℝ) * A^2 * ∑ l ∈ J, (U l)^2 := by rw [← Finset.mul_sum, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left hU (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))

end BPSW.TagCauchy
end

/- Adapted from BPSW.TagPrice in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators

namespace BPSW.TagPrice

theorem bound {N Y b : ℕ} (G U : ℕ → ℝ) {A : ℝ} (hb : 0 < b) (hY : 0 < Y) (hA : 0 ≤ A)
    (hG : ∀ l ∈ Finset.Icc 1 (2*N/Y), U l ≠ 0 → |G l| ≤ A)
    (hU : (∑ l ∈ Finset.Icc 1 (2*N/Y), (U l)^2) ≤ (N:ℝ)*Y/(b:ℝ)^10) :
    |∑ l ∈ Finset.Icc 1 (2*N/Y), G l*U l| ≤ 2*(N:ℝ)*A/(b:ℝ)^5 := by
  let J := Finset.Icc 1 (2*N/Y)
  have hc : J.card = 2*N/Y := by simp only [J, Nat.card_Icc, Nat.add_sub_cancel]
  have hc' : (J.card : ℝ) * (Y : ℝ) ≤ 2 * (N : ℝ) := by
    exact_mod_cast ((Nat.le_div_iff_mul_le hY).mp hc.le)
  have hb' : (0:ℝ) < b := Nat.cast_pos.mpr hb
  have hC := TagCauchy.bound J G U hA hG hU
  have hR : 0 ≤ 2*(N:ℝ)*A/(b:ℝ)^5 := by positivity
  apply (sq_le_sq₀ (abs_nonneg _) hR).mp
  rw [sq_abs]
  calc
    _ ≤ (J.card:ℝ) * A^2 * ((N:ℝ)*Y/(b:ℝ)^10) := hC
    _ = ((J.card:ℝ) * (Y:ℝ)) * ((N:ℝ)*A^2/(b:ℝ)^10) := by ring
    _ ≤ (2 * (N:ℝ)) * ((N:ℝ)*A^2/(b:ℝ)^10) :=
      mul_le_mul_of_nonneg_right hc' (by positivity)
    _ = 2 * (((N:ℝ)*A/(b:ℝ)^5)^2) := by
      rw [div_pow, ← pow_mul, show 5*2 = 10 by decide]
      ring
    _ ≤ 4 * (((N:ℝ)*A/(b:ℝ)^5)^2) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (show (2:ℕ) ≤ 4 by decide) : (2:ℝ) ≤ 4) (sq_nonneg _)
    _ = _ := by ring

end BPSW.TagPrice
end

/- Adapted from BPSW.TagBound in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Filter BPSW.MasterCrt

namespace BPSW.TagBound

open BPSW.TagChoice BPSW.TagRemoval BPSW.TagRect BPSW.MarkLoss

set_option maxHeartbeats 850000 in
def Energy (N b : ℕ) (I : Finset ℕ) (P : ℕ → Finset ℕ) (S T : Finset ℕ)
    (D B : ℕ → ℝ) : Prop :=
  ∀ y ∈ Finset.range b,
    (∑ l ∈ Finset.Icc 1 (2*N/2^y), (vector I P S T D B y l)^2) ≤
      (N:ℝ)*(↑(2^y:ℕ):ℝ)/(b:ℝ)^10

variable {I S T : Finset ℕ} {P : ℕ → Finset ℕ} {N b : ℕ} {G D B : ℕ → ℝ} {A : ℝ}

set_option maxHeartbeats 850000 in
theorem bound (hb : 0 < b) (hN : 2*N = 2^b) (ha : 0 ≤ A)
    (hp : ∀ i ∈ I, Primes (P i)) (hd : Set.PairwiseDisjoint (I : Set ℕ) P)
    (hg : ∀ f : Tags I P, ∀ l, G (product f * l) = G l)
    (hu : ∀ u ∈ S, ∀ v ∈ T, 1 ≤ u*v-1 ∧ u*v-1 < 2^b)
    (hf : ∀ u ∈ S, ∀ v ∈ T, |G (u*v-1)| ≤ A)
    (he : Energy N b I P S T D B) :
    |∑ u ∈ S, ∑ v ∈ T, G (u*v-1) * Z I P (u*v-1) * D u * B v| ≤
      (b:ℝ)*(2*(N:ℝ)*A/(b:ℝ)^5) := by
  rw [TagRect.identity hp hd hg hu,← hN]
  have hv (y : ℕ) (hy : y ∈ Finset.range b) :=
    TagPrice.bound (fun l => G l / L I P l) (vector I P S T D B y) hb
      (by positivity : 0 < (2:ℕ)^y) ha (fun _ _ h => TagRect.support hg hf h) (he y hy)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hv).trans_eq ?_)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]

end BPSW.TagBound
end

/- Adapted from BPSW.PairEnergy in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.PairEnergy

open BPSW.BandFamily BPSW.BandGrid BPSW.PairTags BPSW.PairOverlap BPSW.PairFiber

set_option maxHeartbeats 850000 in
noncomputable def main (A S T : Finset ℕ) (D B : ℕ → ℝ) :=
  ∑ x ∈ good A, PairDet.value S T D B x.1 x.2

variable {I S T : Finset ℕ} {P : ℕ → Finset ℕ} {D B : ℕ → ℝ} {K b k H V N : ℕ}

set_option maxHeartbeats 850000 in
theorem bound (hb : 32 ≤ b) (hN : 2*N = 2^b)
    (h : Family K b I P) (hg : 244 ≤ g K b) (hk : 2 ≤ k)
    (hs : S ⊆ Finset.Icc 1 (2*H)) (ht : T ⊆ Finset.Icc 1 (2*V))
    (hv : H*V ≤ N) (hx : 2^(2*k)*H ≤ V ∨ 2^(2*k)*V ≤ H)
    (hd : ∀ u ∈ S, ∀ v ∈ T, |D u * B v| ≤ (b:ℝ)^4)
    (hu : ∀ u ∈ S, ∀ v ∈ T, 1 < u*v ∧ u*v ≤ 2*N)
    (hy : ∀ y, (tags I P y).Nonempty → y ≤ k)
    (he : ∀ y ∈ Finset.range b, (tags I P y).Nonempty →
      main (tags I P y) S T D B ≤ (N:ℝ)*(↑(2^y:ℕ):ℝ)/(b:ℝ)^10 / 2) :
    TagBound.Energy N b I P S T D B := by
  intro y hby
  by_cases hA : (tags I P y).Nonempty
  swap
  · have hh (l : ℕ) : TagRect.vector I P S T D B y l = 0 := by
      rw [PairTags.vector h (by omega) D B (fun u h1 v h2 => (hu u h1 v h2).1.le),
        Finset.not_nonempty_iff_eq_empty.mp hA,Finset.sum_empty]
    simp only [hh,zero_pow (by decide : 2 ≠ 0),Finset.sum_const_zero]
    positivity
  have hoff : off (tags I P y) (2*N/2^y) (F S T D B) = main (tags I P y) S T D B := by
    refine Finset.sum_congr rfl fun x h' => ?_
    obtain ⟨hp,hc⟩ := Finset.mem_filter.mp h'
    obtain ⟨ha,hb'⟩ := Finset.mem_product.mp hp
    obtain ⟨ha',hl,_,_⟩ := PairTags.bounds h hg y x.1 ha
    refine PairDet.sum ha' (PairTags.bounds h hg y x.2 hb').1 hc ?_
    intro u h1 v h2
    obtain ⟨h3,h4⟩ := hu u h1 v h2
    refine ⟨h3,lt_of_le_of_lt ((Nat.sub_le _ _).trans h4) ?_⟩
    refine lt_of_lt_of_le ?_ (Nat.mul_le_mul_right _ hl)
    rw [mul_comm (2^y)]
    exact (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self _)
  have hc := (abs_le.mp (PairCost.bound hb hN h hg hk (hy y hA) hs ht hv hx hd)).2
  rw [hoff] at hc
  linarith only [hc,he y hby hA]

end BPSW.PairEnergy
end

/- Adapted from BPSW.ArcSums in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.ArcSums

open BPSW.ArcSplit BPSW.PairOverlap
variable {G : ℕ} [NeZero G] {Y : ℕ} {A S T : Finset ℕ} {D B : ℕ → ℝ}

set_option maxHeartbeats 850000 in
noncomputable def total (U : Finset (ZMod G)) (Y : ℕ) (E : Finset (ℕ × ℕ))
    (S T : Finset ℕ) (D B : ℕ → ℝ) :=
  ∑ x ∈ E, value U Y S T D B x.1 x.2

set_option maxHeartbeats 850000 in
def bad (A : Finset ℕ) := (A ×ˢ A).filter fun x => ¬ x.1.Coprime x.2

set_option maxHeartbeats 850000 in
theorem split (U : Finset (ZMod G)) (D B : ℕ → ℝ) (ha : ∀ a ∈ A, Y ≤ a ∧ a < 2*Y)
    (h : ∀ u ∈ S, ∀ v ∈ T, 1 ≤ u*v) (hG : 2*Y < G) :
    (PairEnergy.main A S T D B : ℂ) =
      total U Y (A ×ˢ A) S T D B - total U Y (bad A) S T D B +
        total (Finset.univ \ U) Y (good A) S T D B := by
  have he : total U Y (good A) S T D B + total U Y (bad A) S T D B =
      total U Y (A ×ˢ A) S T D B := Finset.sum_filter_add_sum_filter_not _ _ _
  rw [← he,add_sub_cancel_right,total,total,← Finset.sum_add_distrib,PairEnergy.main,
    Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  obtain ⟨hl,hr⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hx).1
  exact (ArcSplit.split U D B (ha _ hl) (ha _ hr) h hG).symm

set_option maxHeartbeats 850000 in
theorem bound (U : Finset (ZMod G)) (ha : ∀ a ∈ A, Y ≤ a ∧ a < 2*Y)
    (h : ∀ u ∈ S, ∀ v ∈ T, 1 ≤ u*v) (hG : 2*Y < G) :
    PairEnergy.main A S T D B ≤
      ‖total U Y (A ×ˢ A) S T D B‖ + ‖total U Y (bad A) S T D B‖ +
      ‖total (Finset.univ \ U) Y (good A) S T D B‖ := by
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs,← Complex.norm_real,split U D B ha h hG]
  exact (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)

end BPSW.ArcSums
end

/- Adapted from BPSW.ArcNodes in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
namespace BPSW.ArcNodes

set_option maxHeartbeats 650000 in
def width (G Z Y : ℕ) : ℕ :=
  2*G*Z/Y

set_option maxHeartbeats 650000 in
def centers (Q : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 Q) ×ˢ Finset.range Q).filter (fun z => z.2 < z.1 ∧ z.2.Coprime z.1)

set_option maxHeartbeats 650000 in
def offsets (R : ℕ) : Finset ℤ :=
  Finset.Icc (-(R:ℤ)) (R:ℤ)

set_option maxHeartbeats 650000 in
def major (Q Z Y G : ℕ) : Finset (ZMod G) :=
  (centers Q ×ˢ offsets (width G Z Y)).image
    (fun z => (↑(G/z.1.1*z.1.2:ℕ) : ZMod G) + (z.2 : ZMod G))

set_option maxHeartbeats 650000 in
theorem mem_major {Q Z Y G : ℕ} {j : ZMod G} :
    j ∈ major Q Z Y G ↔
      ∃ (q c : ℕ) (r : ℤ), 1 ≤ q ∧ q ≤ Q ∧ c < q ∧ c.Coprime q ∧
        |r| ≤ (width G Z Y : ℤ) ∧ j = (↑(G/q*c:ℕ) : ZMod G) + (r : ZMod G) := by
  constructor
  · intro hj
    obtain ⟨⟨⟨q, c⟩, r⟩, hs, he⟩ := Finset.mem_image.mp hj
    obtain ⟨hc, hr⟩ := Finset.mem_product.mp hs
    obtain ⟨hqc, hlt, hcop⟩ := Finset.mem_filter.mp hc
    obtain ⟨hq, _⟩ := Finset.mem_product.mp hqc
    obtain ⟨hq1, hqQ⟩ := Finset.mem_Icc.mp hq
    exact ⟨q, c, r, hq1, hqQ, hlt, hcop, abs_le.mpr (Finset.mem_Icc.mp hr), he.symm⟩
  · rintro ⟨q, c, r, hq1, hqQ, hlt, hcop, hr, he⟩
    refine Finset.mem_image.mpr ⟨((q,c),r), Finset.mem_product.mpr ⟨?_, ?_⟩, he.symm⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨hq1,hqQ⟩, Finset.mem_range.mpr (hlt.trans_le hqQ)⟩, hlt, hcop⟩
    · exact Finset.mem_Icc.mpr (abs_le.mp hr)

set_option maxHeartbeats 650000 in
private theorem card_centers (Q : ℕ) : (centers Q).card ≤ Q^2 := by
  unfold centers
  refine (Finset.card_filter_le _ _).trans_eq ?_
  simp only [Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel, Finset.card_range, pow_two]

set_option maxHeartbeats 650000 in
private theorem card_offsets (R : ℕ) : (offsets R).card = 2*R+1 := by
  rw [offsets, Int.card_Icc]
  omega

set_option maxHeartbeats 650000 in
theorem card_bound (Q Z Y G : ℕ) : (major Q Z Y G).card ≤ Q^2*(2*width G Z Y+1) := by
  unfold major
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product, card_offsets]
  exact Nat.mul_le_mul_right _ (card_centers Q)

set_option maxHeartbeats 650000 in
theorem bound {G Q Z Y : ℕ} (hY : 0 < Y) (_hQ : 1 ≤ Q) (hZ : 1 ≤ Z) (hYG : Y ≤ G) :
    ((major Q Z Y G).card : ℝ) / (G:ℝ) ≤ 5*(Q:ℝ)^2*(Z:ℝ)/(Y:ℝ) := by
  let R := width G Z Y
  have hc : ((major Q Z Y G).card : ℝ) ≤ (Q:ℝ)^2*(2*(R:ℝ)+1) := by
    exact_mod_cast card_bound Q Z Y G
  have hR : (R:ℝ)*(Y:ℝ) ≤ 2*(G:ℝ)*(Z:ℝ) := by
    exact_mod_cast (show R*Y ≤ 2*G*Z from Nat.div_mul_le_self (2*G*Z) Y)
  have hYZ : (Y:ℝ) ≤ (G:ℝ)*(Z:ℝ) := by
    exact_mod_cast (hYG.trans (Nat.le_mul_of_pos_right G hZ))
  have hWidth : (2*(R:ℝ)+1)*(Y:ℝ) ≤ 5*(G:ℝ)*(Z:ℝ) := by
    nlinarith only [hR, hYZ]
  apply (div_le_div_iff₀ (Nat.cast_pos.mpr (hY.trans_le hYG)) (Nat.cast_pos.mpr hY)).mpr
  calc
    _ ≤ ((Q:ℝ)^2*(2*(R:ℝ)+1))*(Y:ℝ) := mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)
    _ = (Q:ℝ)^2*((2*(R:ℝ)+1)*(Y:ℝ)) := by ring
    _ ≤ (Q:ℝ)^2*(5*(G:ℝ)*(Z:ℝ)) := mul_le_mul_of_nonneg_left hWidth (sq_nonneg _)
    _ = _ := by ring

end BPSW.ArcNodes
end

/- Adapted from BPSW.ArcLift in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
namespace BPSW.ArcLift

set_option maxHeartbeats 850000 in
def addr (G : ℕ) (z : (ℕ × ℕ) × ℤ) : ZMod G :=
  (↑(G/z.1.1*z.1.2:ℕ) : ZMod G) + (z.2 : ZMod G)

set_option maxHeartbeats 850000 in
private theorem center_mul {G q c : ℕ} (hqG : q ∣ G) :
    (↑(G/q*c:ℕ) : ZMod G) * (q:ZMod G) = 0 := by
  have he : (G/q*c)*q = G*c := calc
    _ = (G/q*q)*c := by ring
    _ = _ := by rw [Nat.div_mul_cancel hqG]
  rw [← Nat.cast_mul, he, Nat.cast_mul, ZMod.natCast_self, zero_mul]

set_option maxHeartbeats 850000 in
private theorem width_small {G Q Z Y q q' : ℕ} (hG : 0 < G)
    (hcut : 4*Q^2*Z < Y) (hq : q ≤ Q) (hq' : q' ≤ Q) :
    2*ArcNodes.width G Z Y*(q*q') < G := by
  let R := ArcNodes.width G Z Y
  have hR : R*Y ≤ 2*G*Z := Nat.div_mul_le_self _ _
  have hqq' : q*q' ≤ Q*Q := Nat.mul_le_mul hq hq'
  have he : (2*R*(q*q'))*Y < G*Y := calc
    _ = (2*(R*Y))*(q*q') := by ring
    _ ≤ (2*(2*G*Z))*(q*q') := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hR)
    _ ≤ (2*(2*G*Z))*(Q*Q) := Nat.mul_le_mul_left _ hqq'
    _ = G*(4*Q^2*Z) := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_left hcut hG
  by_contra hn
  exact (not_le_of_gt he) (Nat.mul_le_mul_right Y (le_of_not_gt hn))

set_option maxHeartbeats 850000 in
private theorem zero_of_small_multiple {G : ℕ} {u : ℤ}
    (hu : |u| < (G:ℤ)) (hd : (u : ZMod G) = 0) : u = 0 := by
  by_contra hn
  have hD := (ZMod.intCast_zmod_eq_zero_iff_dvd u G).mp hd
  have hNat := Nat.le_of_dvd (Int.natAbs_pos.mpr hn) (Int.natCast_dvd.mp hD)
  have hlo : (G:ℤ) ≤ |u| := by simpa only [Int.natCast_natAbs] using Int.ofNat_le.mpr hNat
  exact (not_le_of_gt hu) hlo

set_option maxHeartbeats 850000 in
theorem coordinates {G Q Z Y q q' c c' : ℕ} {r r' : ℤ}
    (hG : 0 < G) (hfac : Q.factorial ∣ G) (hcut : 4*Q^2*Z < Y)
    (hq0 : 1 ≤ q) (hqQ : q ≤ Q) (hcq : c < q) (hred : c.Coprime q)
    (hq0' : 1 ≤ q') (hqQ' : q' ≤ Q) (hcq' : c' < q') (hred' : c'.Coprime q')
    (hr : |r| ≤ (ArcNodes.width G Z Y:ℤ)) (hr' : |r'| ≤ (ArcNodes.width G Z Y:ℤ))
    (he : addr G ((q,c),r) = addr G ((q',c'),r')) :
    q = q' ∧ c = c' ∧ r = r' := by
  letI : NeZero G := ⟨hG.ne'⟩
  let R := ArcNodes.width G Z Y
  have hqG := (Nat.dvd_factorial hq0 hqQ).trans hfac
  have hqG' := (Nat.dvd_factorial hq0' hqQ').trans hfac
  change (↑(G/q*c:ℕ) : ZMod G) + (r : ZMod G) =
    (↑(G/q'*c':ℕ) : ZMod G) + (r' : ZMod G) at he
  have hL : (↑(G/q*c:ℕ) : ZMod G) * ((q:ZMod G)*(q':ZMod G)) = 0 := by
    rw [← mul_assoc, center_mul hqG, zero_mul]
  have hR : (↑(G/q'*c':ℕ) : ZMod G) * ((q:ZMod G)*(q':ZMod G)) = 0 := by
    rw [mul_comm (q:ZMod G) (q':ZMod G), ← mul_assoc, center_mul hqG', zero_mul]
  have hmul := congrArg (fun x : ZMod G => x*((q:ZMod G)*(q':ZMod G))) he
  simp only [add_mul, hL, hR, zero_add] at hmul
  have hz : ((↑((r-r')*((q:ℤ)*(q':ℤ))) : ZMod G)) = 0 := by
    push_cast
    rw [sub_mul, sub_eq_zero]
    exact hmul
  have hqq' : 0 ≤ (q:ℤ)*(q':ℤ) := mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have hrDiff : |r-r'| ≤ 2*(R:ℤ) := by
    rw [abs_le] at hr hr' ⊢
    change -(R:ℤ) ≤ r ∧ r ≤ (R:ℤ) at hr
    change -(R:ℤ) ≤ r' ∧ r' ≤ (R:ℤ) at hr'
    omega
  have hsmall : |(r-r')*((q:ℤ)*(q':ℤ))| < (G:ℤ) := calc
    _ = |r-r'| * ((q:ℤ)*(q':ℤ)) := by rw [abs_mul, abs_of_nonneg hqq']
    _ ≤ 2*(R:ℤ)*((q:ℤ)*(q':ℤ)) := mul_le_mul_of_nonneg_right hrDiff hqq'
    _ < _ := by exact_mod_cast width_small hG hcut hqQ hqQ'
  have hqq0 : (q:ℤ)*(q':ℤ) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast (show q ≠ 0 by omega)) (by exact_mod_cast (show q' ≠ 0 by omega))
  have hre : r = r' := sub_eq_zero.mp
    ((mul_eq_zero.mp (zero_of_small_multiple hsmall hz)).resolve_right hqq0)
  have hce : (↑(G/q*c:ℕ) : ZMod G) = (↑(G/q'*c':ℕ) : ZMod G) := add_right_cancel (by simpa only [hre] using he)
  have hlt : G/q*c < G := calc
    _ < G/q*q := Nat.mul_lt_mul_of_pos_left hcq (Nat.div_pos (Nat.le_of_dvd hG hqG) hq0)
    _ = _ := Nat.div_mul_cancel hqG
  have hlt' : G/q'*c' < G := calc
    _ < G/q'*q' := Nat.mul_lt_mul_of_pos_left hcq' (Nat.div_pos (Nat.le_of_dvd hG hqG') hq0')
    _ = _ := Nat.div_mul_cancel hqG'
  have hNat : G/q*c = G/q'*c' := by
    simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hlt'] using congrArg ZMod.val hce
  have hcross : c*q' = c'*q := by
    apply Nat.eq_of_mul_eq_mul_left hG
    calc
      _ = (G/q*q)*(c*q') := by rw [Nat.div_mul_cancel hqG]
      _ = (G/q*c)*(q*q') := by ring
      _ = (G/q'*c')*(q*q') := congrArg (fun x => x*(q*q')) hNat
      _ = (G/q'*q')*(c'*q) := by ring
      _ = _ := by rw [Nat.div_mul_cancel hqG']
  have hqd : q ∣ q' := hred.symm.dvd_of_dvd_mul_left (by rw [hcross]; exact dvd_mul_left _ _)
  have hqd' : q' ∣ q := hred'.symm.dvd_of_dvd_mul_left (by rw [← hcross]; exact dvd_mul_left _ _)
  have hqe : q = q' := Nat.dvd_antisymm hqd hqd'
  refine ⟨hqe, Nat.eq_of_mul_eq_mul_right hq0 ?_, hre⟩
  simpa only [← hqe] using hcross

set_option maxHeartbeats 850000 in
theorem injOn {G Q Z Y : ℕ} (hG : 0 < G) (hfac : Q.factorial ∣ G)
    (hcut : 4*Q^2*Z < Y) :
    Set.InjOn (addr G)
      (↑(ArcNodes.centers Q ×ˢ ArcNodes.offsets (ArcNodes.width G Z Y)) : Set ((ℕ × ℕ) × ℤ)) := by
  rintro ⟨⟨q,c⟩,r⟩ hx ⟨⟨q',c'⟩,r'⟩ hy he
  obtain ⟨hqc, hr⟩ := Finset.mem_product.mp hx
  obtain ⟨hqc', hr'⟩ := Finset.mem_product.mp hy
  obtain ⟨hQ, hlt, hcop⟩ := Finset.mem_filter.mp hqc
  obtain ⟨hQ', hlt', hcop'⟩ := Finset.mem_filter.mp hqc'
  obtain ⟨hq0,hqQ⟩ := Finset.mem_Icc.mp (Finset.mem_product.mp hQ).1
  obtain ⟨hq0',hqQ'⟩ := Finset.mem_Icc.mp (Finset.mem_product.mp hQ').1
  obtain ⟨rfl,rfl,rfl⟩ := coordinates hG hfac hcut hq0 hqQ hlt hcop hq0' hqQ' hlt' hcop'
    (abs_le.mpr (Finset.mem_Icc.mp hr)) (abs_le.mpr (Finset.mem_Icc.mp hr')) he
  rfl

end BPSW.ArcLift
end

/- Adapted from BPSW.ArcBox in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.ArcBox

open BPSW.ArcGate BPSW.ArcSums BPSW.ArcNodes

set_option maxHeartbeats 850000 in
abbrev Triple := ℕ × ℕ × ℕ

set_option maxHeartbeats 850000 in
def box (A S T : Finset ℕ) := A ×ˢ (S ×ˢ T)
set_option maxHeartbeats 850000 in
def base (x : Triple) := x.2.1 * x.2.2
set_option maxHeartbeats 850000 in
def num (x : Triple) := x.1 * base x
set_option maxHeartbeats 850000 in
def val (x : Triple) : ℤ := (num x:ℤ) - x.1
set_option maxHeartbeats 850000 in
noncomputable def wt (D B : ℕ → ℝ) (x : Triple) : ℂ := ↑(D x.2.1 * B x.2.2)

variable {G : ℕ} [NeZero G]

set_option maxHeartbeats 850000 in
noncomputable def node (Y : ℕ) (E : Finset Triple) (D B : ℕ → ℝ) (j : ZMod G) : ℂ :=
  ∑ x ∈ E, ∑ y ∈ E, if |(num x:ℤ) - num y| ≤ (Y:ℤ) then
    ZMod.stdAddChar (j * ((val x - val y:ℤ) : ZMod G)) * (wt D B x * wt D B y) else 0

set_option maxHeartbeats 850000 in
theorem swap (A S T : Finset ℕ) (f : Triple → Triple → ℂ) :
    (∑ p ∈ A ×ˢ A, ∑ u ∈ S, ∑ v ∈ T, ∑ r ∈ S, ∑ s ∈ T,
      f (p.2,u,v) (p.1,r,s)) = ∑ x ∈ box A S T, ∑ y ∈ box A S T, f x y := by
  simp only [box,Finset.sum_product]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]

set_option maxHeartbeats 850000 in
theorem grid (A S T : Finset ℕ) (Y : ℕ) (D B : ℕ → ℝ) (U : Finset (ZMod G)) :
    total U Y (A ×ˢ A) S T D B = (∑ j ∈ U, node Y (box A S T) D B j) / (G:ℂ) := by
  let f (x y : Triple) (j : ZMod G) :=
    if |(num x:ℤ) - num y| ≤ (Y:ℤ) then
      ZMod.stdAddChar (j * ((val x - val y:ℤ) : ZMod G)) * (wt D B x * wt D B y) else 0
  change _ = (∑ j ∈ U, ∑ x ∈ box A S T, ∑ y ∈ box A S T, f x y j) / (G:ℂ)
  have he : (∑ j ∈ U, ∑ x ∈ box A S T, ∑ y ∈ box A S T, f x y j) =
      ∑ x ∈ box A S T, ∑ y ∈ box A S T, ∑ j ∈ U, f x y j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [he,← swap A S T (fun x y => ∑ j ∈ U, f x y j)]
  simp only [total,ArcSplit.value,Finset.sum_div]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun u _ =>
    Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun r _ =>
    Finset.sum_congr rfl fun s _ => ?_
  have hp : phase p.1 p.2 (u*v) (r*s) = val (p.2,u,v) - val (p.1,r,s) := by
    simp only [phase,t,val,num,base,Nat.cast_mul]
    ring
  simp only [ArcSplit.entry, hp, t, f, num, base, Nat.cast_mul, wt, Complex.ofReal_mul]
  split
  · simp only [ArcOrtho.kernel,div_mul_eq_mul_div,Finset.sum_mul,Finset.sum_div]
  · simp

set_option maxHeartbeats 850000 in
theorem rational {Q Z Y : ℕ} (hfac : Q.factorial ∣ G) (hcut : 4*Q^2*Z < Y)
    (A S T : Finset ℕ) (D B : ℕ → ℝ) :
    total (major Q Z Y G) Y (A ×ˢ A) S T D B =
    (∑ z ∈ centers Q, ∑ r ∈ offsets (width G Z Y),
      node Y (box A S T) D B (ArcLift.addr G (z,r))) / (G:ℂ) := by
  rw [grid]
  change (∑ j ∈ (centers Q ×ˢ offsets (width G Z Y)).image (ArcLift.addr G), node Y (box A S T) D B j) / (G:ℂ) = _
  rw [Finset.sum_image (ArcLift.injOn (NeZero.pos G) hfac hcut), Finset.sum_product]

end BPSW.ArcBox
end

/- Adapted from BPSW.ArcCenter in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
namespace BPSW.ArcCenter

set_option maxHeartbeats 650000 in
theorem center {G q c : ℕ} [NeZero G] [NeZero q] (hqG : q ∣ G) (t : ℤ) :
    ZMod.stdAddChar ((↑(G/q*c:ℕ) : ZMod G) * (t : ZMod G)) =
      ZMod.stdAddChar ((c : ZMod q) * (t : ZMod q)) := by
  have hcastG : (↑(G/q*c:ℕ) : ZMod G) * (t : ZMod G) =
      (↑((↑(G/q*c:ℕ):ℤ) * t) : ZMod G) := by
    simp only [Int.cast_mul, Int.cast_natCast]
  have hcastq : (c : ZMod q) * (t : ZMod q) = (↑((c:ℤ)*t) : ZMod q) := by
    simp only [Int.cast_mul, Int.cast_natCast]
  rw [hcastG, hcastq, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
  congr 1
  simp only [Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
  have hq0 : (q:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hG0 : (G:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne G
  have hEq : (↑(G/q:ℕ):ℂ)*(q:ℂ) = (G:ℂ) := by exact_mod_cast Nat.div_mul_cancel hqG
  have hdiv : (↑(G/q:ℕ):ℂ) ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hEq
    exact hG0 hEq.symm
  rw [← hEq]
  field_simp [hdiv, hq0]

set_option maxHeartbeats 650000 in
theorem shift {G q c : ℕ} [NeZero G] [NeZero q] (hqG : q ∣ G) (r t : ℤ) :
    ZMod.stdAddChar (((↑(G/q*c:ℕ) : ZMod G) + (r : ZMod G)) * (t : ZMod G)) =
      ZMod.stdAddChar ((c : ZMod q) * (t : ZMod q)) *
        ZMod.stdAddChar ((r : ZMod G) * (t : ZMod G)) := by
  rw [add_mul, AddChar.map_add_eq_mul, center hqG t]

set_option maxHeartbeats 650000 in
theorem address {G q c : ℕ} [NeZero G] [NeZero q] (hqG : q ∣ G) (r t : ℤ) :
    ZMod.stdAddChar ((ArcLift.addr G ((q,c),r)) * (t : ZMod G)) =
      ZMod.stdAddChar ((c : ZMod q) * (t : ZMod q)) *
        ZMod.stdAddChar ((r : ZMod G) * (t : ZMod G)) :=
  shift hqG r t

end BPSW.ArcCenter
end

/- Adapted from BPSW.ArcWave in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
namespace BPSW.ArcWave

theorem eq_exp {G : ℕ} [NeZero G] (r t : ℤ) :
    ZMod.stdAddChar ((r : ZMod G) * (t : ZMod G)) =
      Complex.exp (2*(Real.pi:ℂ)*Complex.I*(r:ℂ)*(t:ℂ)/(G:ℂ)) := by
  rw [← Int.cast_mul, ZMod.stdAddChar_coe, Int.cast_mul]
  congr 1
  ring

end BPSW.ArcWave
end

/- Adapted from BPSW.ArcNode in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.ArcNode

open BPSW.ArcBox
open scoped ComplexConjugate

set_option maxHeartbeats 850000 in
noncomputable def e (z : ℝ) := Complex.exp (2 * (Real.pi:ℂ) * Complex.I * (z:ℂ))
set_option maxHeartbeats 850000 in
noncomputable def K (lam w : ℝ) := if |w| ≤ 1 then e (lam*w) else 0
set_option maxHeartbeats 850000 in
noncomputable def form {α : Type} (E : Finset α) (f : α → ℂ) (z : α → ℝ)
    (X lam : ℝ) :=
  ∑ x ∈ E, ∑ y ∈ E, f x * conj (f y) * K lam (X * (Real.exp (z x) - Real.exp (z y)))

set_option maxHeartbeats 850000 in
noncomputable def logPt (Y X : ℕ) (x : Triple) := Real.log ((num x:ℝ) / (Y * (X:ℝ)))

variable {G q : ℕ} [NeZero G] [NeZero q]

set_option maxHeartbeats 850000 in
noncomputable def coeff (G q : ℕ) [NeZero G] [NeZero q] (c : ℕ) (r : ℤ)
    (D B : ℕ → ℝ) (x : Triple) :=
  wt D B x * ZMod.stdAddChar ((c:ZMod q) * (val x:ZMod q)) *
    ZMod.stdAddChar ((r:ZMod G) * (-(x.1:ZMod G)))

set_option maxHeartbeats 850000 in
theorem norm_coeff (c : ℕ) (r : ℤ) (D B : ℕ → ℝ) (x : Triple) :
    ‖coeff G q c r D B x‖ = |D x.2.1 * B x.2.2| := by
  simp only [coeff,wt,norm_mul,ArcOrtho.norm_char,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_mul]

set_option maxHeartbeats 850000 in
private theorem diff {M : ℕ} [NeZero M] (a b : ZMod M) :
    ZMod.stdAddChar (a-b) = ZMod.stdAddChar a * conj (ZMod.stdAddChar b) := by
  rw [sub_eq_add_neg,AddChar.map_add_eq_mul,AddChar.map_neg_eq_inv,AddChar.inv_apply_eq_conj]

set_option maxHeartbeats 850000 in
theorem factor (hq : q ∣ G) (c : ℕ) (r : ℤ) (D B : ℕ → ℝ) (x y : Triple) :
    ZMod.stdAddChar (ArcLift.addr G ((q,c),r) * ((val x - val y:ℤ):ZMod G)) *
      (wt D B x * wt D B y) =
      coeff G q c r D B x * conj (coeff G q c r D B y) *
      ZMod.stdAddChar ((r:ZMod G) * (((num x:ℤ) - num y:ℤ):ZMod G)) := by
  rw [ArcCenter.address hq,Int.cast_sub,mul_sub,diff]
  have hr : (r:ZMod G) * ((val x - val y:ℤ):ZMod G) =
      ((r:ZMod G) * (-(x.1:ZMod G)) - (r:ZMod G) * (-(y.1:ZMod G))) +
        (r:ZMod G) * (((num x:ℤ) - num y:ℤ):ZMod G) := by
    unfold val
    push_cast
    ring
  rw [hr,AddChar.map_add_eq_mul,diff]
  simp only [coeff,wt,map_mul,Complex.conj_ofReal]
  ring

set_option maxHeartbeats 850000 in
theorem identity {Y X : ℕ} (hY : 0 < Y) (hX : 0 < X) (hq : q ∣ G)
    (c : ℕ) (r : ℤ) (D B : ℕ → ℝ) (E : Finset Triple) (hp : ∀ x ∈ E, 0 < num x) :
    node Y E D B (ArcLift.addr G ((q,c),r)) =
      form E (coeff G q c r D B) (logPt Y X) X ((Y:ℝ)*r/G) := by
  have he (x : Triple) (hx : x ∈ E) :
      Real.exp (logPt Y X x) = (num x:ℝ) / (Y * (X:ℝ)) :=
    Real.exp_log (by have := hp x hx; positivity)
  unfold node form
  refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
  have hxy : (X:ℝ) * ((num x:ℝ) / (Y * (X:ℝ)) - (num y:ℝ) / (Y * (X:ℝ))) =
      ((num x:ℝ) - num y) / Y := by field_simp
  have htest : |((num x:ℝ) - num y) / Y| ≤ 1 ↔ |(num x:ℤ) - num y| ≤ (Y:ℤ) := by
    rw [abs_div,abs_of_pos (Nat.cast_pos.mpr hY : (0:ℝ) < Y),div_le_iff₀ (Nat.cast_pos.mpr hY : (0:ℝ) < Y),one_mul]
    norm_cast
  simp only [he x hx,he y hy,hxy,K,htest]
  split
  · rw [factor hq,ArcWave.eq_exp,e]
    congr 2
    push_cast
    have hn : (Y:ℂ) ≠ 0 := by exact_mod_cast hY.ne'
    field_simp [hn]
  · rw [mul_zero]

end BPSW.ArcNode
end

/- Adapted from BPSW.ArcGrid in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.ArcGrid

open scoped ComplexConjugate
variable {M m : ℕ} [NeZero M]

set_option maxHeartbeats 850000 in
noncomputable def freq (m : ℕ) := Finset.Icc (-(m:ℤ)) (m:ℤ)
set_option maxHeartbeats 850000 in
noncomputable def wave (k : ℤ) (j : ZMod M) :=
  ZMod.stdAddChar (j * (-(k:ZMod M)))
set_option maxHeartbeats 850000 in
noncomputable def poly (m : ℕ) (a : ℤ → ℂ) (j : ZMod M) :=
  ∑ k ∈ freq m, a k * wave k j

set_option maxHeartbeats 850000 in
private theorem mean {k : ℤ} (h : |k| < (M:ℤ)) :
    (∑ j : ZMod M, wave k j) / (M:ℂ) = if k = 0 then 1 else 0 := by
  have he : -(k:ZMod M) = 0 ↔ k = 0 := by
    rw [neg_eq_zero,ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · intro hd
      by_contra hn
      have hh := Nat.le_of_dvd (Int.natAbs_pos.mpr hn) (Int.natCast_dvd.mp hd)
      have hh' : (M:ℤ) ≤ |k| := by simpa using Int.ofNat_le.mpr hh
      omega
    · rintro rfl
      exact dvd_zero _
  change ArcOrtho.kernel Finset.univ (-(k:ZMod M)) = _
  rw [ArcOrtho.full]
  simp only [he]

set_option maxHeartbeats 850000 in
theorem average (h : 2*m < M) (a : ℤ → ℂ) :
    (∑ j : ZMod M, poly m a j) / (M:ℂ) = a 0 := by
  unfold poly
  rw [Finset.sum_comm,Finset.sum_div]
  have h0 : (0:ℤ) ∈ freq m := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  have he (k : ℤ) (hk : k ∈ freq m) : |k| < (M:ℤ) := by
    have := Finset.mem_Icc.mp hk
    rw [abs_lt]
    omega
  rw [Finset.sum_eq_single_of_mem 0 h0]
  · rw [← Finset.mul_sum,mul_div_assoc,mean (he _ h0),if_pos rfl,mul_one]
  intro k hk hn
  rw [← Finset.mul_sum,mul_div_assoc,mean (he _ hk),if_neg hn,mul_zero]

set_option maxHeartbeats 850000 in
theorem inner (h : 2*m < M) (a : ℤ → ℂ) {l : ℤ} (hl : l ∈ freq m) :
    (∑ j : ZMod M, poly m a j * conj (wave l j)) / (M:ℂ) = a l := by
  have he (k : ℤ) (hk : k ∈ freq m) : |k-l| < (M:ℤ) := by
    have := Finset.mem_Icc.mp hk
    have := Finset.mem_Icc.mp hl
    rw [abs_lt]
    omega
  have hu (j : ZMod M) (k : ℤ) : a k * wave k j * conj (wave l j) = a k * wave (k-l) j := by
    rw [mul_assoc]
    unfold wave
    rw [← AddChar.inv_apply_eq_conj,← AddChar.map_neg_eq_inv,← AddChar.map_add_eq_mul,
      Int.cast_sub]
    congr 2
    ring
  simp only [poly,Finset.sum_mul,hu]
  rw [Finset.sum_comm,Finset.sum_div,Finset.sum_eq_single_of_mem l hl]
  · rw [← Finset.mul_sum,mul_div_assoc,mean (he _ hl),if_pos (sub_self l),mul_one]
  intro k hk hn
  rw [← Finset.mul_sum,mul_div_assoc,mean (he _ hk),if_neg (sub_ne_zero.mpr hn),mul_zero]

set_option maxHeartbeats 850000 in
theorem parseval (h : 2*m < M) (a : ℤ → ℂ) :
    (∑ j : ZMod M, ‖poly m a j‖ ^ 2) / (M:ℝ) = ∑ k ∈ freq m, ‖a k‖ ^ 2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_pow,Complex.ofReal_natCast,
    ← Complex.mul_conj']
  have he (j : ZMod M) : poly m a j * conj (poly m a j) =
      ∑ k ∈ freq m, (poly m a j * conj (wave k j)) * conj (a k) := by
    conv_lhs => rhs; rw [poly]
    rw [map_sum,Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [map_mul]; ring
  simp only [he]
  rw [Finset.sum_comm,Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [← Finset.sum_mul,← div_mul_eq_mul_div,inner h a hk]

end BPSW.ArcGrid
end

/- Adapted from BPSW.ArcSin in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators

namespace BPSW.ArcSin

set_option maxHeartbeats 650000 in
private noncomputable def base (θ : ℝ) : ℂ :=
  Complex.exp (Complex.I * (↑(2*Real.pi*θ : ℝ) : ℂ))

set_option maxHeartbeats 650000 in
private theorem base_norm (θ : ℝ) : ‖base θ‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal _

set_option maxHeartbeats 650000 in
private theorem eq_pow (θ : ℝ) (j : ℕ) :
    Complex.exp (2*(Real.pi:ℂ)*Complex.I*(θ:ℂ)*(j:ℂ)) = base θ ^ j := by
  rw [base, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

set_option maxHeartbeats 650000 in
private theorem distance {θ : ℝ} (hθ : |θ| ≤ 1/2) : 4*|θ| ≤ ‖base θ - 1‖ := by
  have he : |2*Real.pi*θ/2| = Real.pi*|θ| := by
    rw [show 2*Real.pi*θ/2 = Real.pi*θ by ring, abs_mul, abs_of_pos Real.pi_pos]
  have hpi : |2*Real.pi*θ/2| ≤ Real.pi / 2 := by
    rw [he, show Real.pi/2 = Real.pi*(1/2) by ring]
    exact mul_le_mul_of_nonneg_left hθ Real.pi_pos.le
  have hs : 2*|θ| ≤ |Real.sin (2*Real.pi*θ/2)| := calc
    _ = 2/Real.pi * |2*Real.pi*θ/2| := by
      rw [he, ← mul_assoc, div_mul_cancel₀ _ Real.pi_pos.ne']
    _ ≤ _ := Real.mul_abs_le_abs_sin hpi
  rw [base, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_of_nonneg
    (by norm_num : (0:ℝ) ≤ 2)]
  calc
    _ = 2*(2*|θ|) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (by norm_num)

set_option maxHeartbeats 650000 in
theorem length (θ : ℝ) (L : ℕ) :
    ‖∑ j ∈ Finset.range L, Complex.exp (2*(Real.pi:ℂ)*Complex.I*(θ:ℂ)*(j:ℂ))‖ ≤ (L:ℝ) := by
  simp_rw [eq_pow]
  calc
    _ ≤ ∑ j ∈ Finset.range L, ‖base θ ^ j‖ := norm_sum_le _ _
    _ = _ := by simp only [norm_pow, base_norm, one_pow, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one]

set_option maxHeartbeats 650000 in
theorem weighted {θ : ℝ} (hθ : |θ| ≤ 1/2) (L : ℕ) :
    2*|θ| * ‖∑ j ∈ Finset.range L, Complex.exp (2*(Real.pi:ℂ)*Complex.I*(θ:ℂ)*(j:ℂ))‖ ≤ 1 := by
  simp_rw [eq_pow]
  let S : ℂ := ∑ j ∈ Finset.range L, base θ ^ j
  change 2*|θ| * ‖S‖ ≤ 1
  have hg := congrArg norm (geom_sum_mul (base θ) L)
  change ‖S * (base θ - 1)‖ = ‖base θ ^ L - 1‖ at hg
  rw [norm_mul] at hg
  have htwo : ‖base θ ^ L - 1‖ ≤ 2 := by
    have hh := norm_sub_le (base θ ^ L) (1:ℂ)
    simpa only [norm_pow, base_norm, one_pow, norm_one, one_add_one_eq_two] using hh
  have hbound : ‖S‖ * (4*|θ|) ≤ 2 :=
    (mul_le_mul_of_nonneg_left (distance hθ) (norm_nonneg _)).trans (hg.le.trans htwo)
  calc
    _ = (‖S‖ * (4*|θ|))/2 := by ring
    _ ≤ _ := by
      apply (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
      simpa only [one_mul] using hbound

end BPSW.ArcSin
end

/- Adapted from BPSW.ArcFejer in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators ComplexConjugate

namespace BPSW.ArcFejer

set_option maxHeartbeats 650000 in
noncomputable def L (m : ℕ) (θ : ℝ) : ℝ :=
  ‖∑ j ∈ Finset.range m, Complex.exp (2*(Real.pi:ℂ)*Complex.I*(θ:ℂ)*(j:ℂ))‖^2 / (m:ℝ)

set_option maxHeartbeats 650000 in
theorem nonneg (m : ℕ) (θ : ℝ) : 0 ≤ L m θ :=
  div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)

set_option maxHeartbeats 650000 in
theorem le_length (m : ℕ) (θ : ℝ) : L m θ ≤ (m : ℝ) := by
  by_cases hm : m = 0
  · subst m
    simp [L]
  unfold L
  apply (div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm))).mpr
  rw [← pow_two]
  exact pow_le_pow_left₀ (norm_nonneg _) (ArcSin.length θ m) 2

set_option maxHeartbeats 650000 in
theorem weighted (m : ℕ) {θ : ℝ} (hθ : |θ| ≤ 1/2) :
    4*|θ|^2 * L m θ ≤ 1/(m:ℝ) := by
  let S := ∑ j ∈ Finset.range m, Complex.exp (2*(Real.pi:ℂ)*Complex.I*(θ:ℂ)*(j:ℂ))
  change 4*|θ|^2*(‖S‖^2/(m:ℝ)) ≤ 1/(m:ℝ)
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  calc
    _ = (2*|θ| * ‖S‖)^2 := by ring
    _ ≤ (1:ℝ)^2 := pow_le_pow_left₀ (by positivity) (ArcSin.weighted hθ m) 2
    _ = 1 := one_pow 2

set_option maxHeartbeats 650000 in
theorem expand (m : ℕ) (θ : ℝ) :
    (L m θ : ℂ) = (∑ j ∈ Finset.range m, ∑ j' ∈ Finset.range m,
      Complex.exp (2*(Real.pi:ℂ)*Complex.I*(θ:ℂ)*((j:ℂ)-(j':ℂ)))) / (m:ℂ) := by
  let k := 2*(Real.pi:ℂ)*Complex.I*(θ:ℂ)
  let f (j : ℕ) := Complex.exp (k*(j:ℂ))
  change (↑(‖∑ j ∈ Finset.range m, f j‖^2 / (m:ℝ)) : ℂ) =
    (∑ j ∈ Finset.range m, ∑ j' ∈ Finset.range m, Complex.exp (k*((j:ℂ)-(j':ℂ)))) / (m:ℂ)
  have hc (j : ℕ) : conj (f j) = Complex.exp (-(k*(j:ℂ))) := by
    unfold f
    rw [← Complex.exp_conj]
    congr 1
    unfold k
    simp only [map_mul, Complex.conj_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.conj_natCast]
    ring
  rw [Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_pow, ← Complex.mul_conj',
    map_sum, Finset.sum_mul]
  apply congrArg (fun z : ℂ => z/(m:ℂ))
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j' _ => ?_
  rw [hc]
  change Complex.exp (k*(j:ℂ)) * Complex.exp (-(k*(j':ℂ))) = _
  rw [← Complex.exp_add]
  congr 1
  ring

end BPSW.ArcFejer
end

