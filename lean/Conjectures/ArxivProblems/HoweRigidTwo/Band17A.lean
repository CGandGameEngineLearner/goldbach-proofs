import Conjectures.ArxivProblems.HoweRigidTwo.Band16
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
Analytic number theory adapted from Mikhail Ivanov, DOI 10.5281/zenodo.25456332,
via Conjectures.ArxivProblems.HoweOrderTwo (commit 1f412fae2d).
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


/- Upstream section MarkColor. -/
section
open scoped BigOperators
open RigidTwo.MarkEuler RigidTwo.PrimeModel RigidTwo.ShortPair

namespace RigidTwo.MarkColor

set_option maxHeartbeats 650000 in
def part (x y c : ℕ) : Finset ℕ :=
  (band x y).filter (fun p => p % 6 = c)

set_option maxHeartbeats 650000 in
theorem mem_part {x y c p : ℕ} : p ∈ part x y c ↔ p ∈ band x y ∧ p % 6 = c :=
  Finset.mem_filter

set_option maxHeartbeats 650000 in
private theorem residue {p : ℕ} (hp : p.Prime) (hlarge : 5 ≤ p) :
    p % 6 = 1 ∨ p % 6 = 5 := by
  have hn2 : ¬ 2 ∣ p := fun h => by
    rcases (Nat.dvd_prime hp).mp h with h | h
    · omega
    · omega
  have hn3 : ¬ 3 ∣ p := fun h => by
    rcases (Nat.dvd_prime hp).mp h with h | h
    · omega
    · omega
  rw [Nat.dvd_iff_mod_eq_zero] at hn2 hn3
  omega

set_option maxHeartbeats 650000 in
private theorem large {x y p : ℕ} (hx : 4 ≤ x) (hp : p ∈ band x y) : 5 ≤ p := by
  have hpx := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
  omega

set_option maxHeartbeats 650000 in
theorem split {x y : ℕ} (hx : 4 ≤ x) :
    Disjoint (part x y 1) (part x y 5) ∧ part x y 1 ∪ part x y 5 = band x y := by
  constructor
  · apply Finset.disjoint_left.mpr
    intro p h1 h5
    have h1' := (mem_part.mp h1).2
    have h5' := (mem_part.mp h5).2
    omega
  · ext p
    rw [Finset.mem_union, mem_part, mem_part]
    constructor
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩)
      · exact hp
      · exact hp
    · intro hp
      rcases residue (Finset.mem_filter.mp hp).2 (large hx hp) with h1 | h5
      · exact Or.inl ⟨hp, h1⟩
      · exact Or.inr ⟨hp, h5⟩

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
theorem choose {x y : ℕ} (hx : 4 ≤ x) (hxy : x ≤ y) :
    ∃ c : ℕ, (c = 1 ∨ c = 5) ∧
      let S := part x y c
      S ⊆ band x y ∧ (∀ p ∈ S, p % 6 = c) ∧
      MassClass.V y / MassClass.V x ≤ model S inv ∧
      (model S inv)^2 ≤ MassClass.V y / MassClass.V x ∧
      (MarkModel.E S)^2 ≤ MassClass.V y / MassClass.V x := by
  obtain ⟨hd, hu⟩ := split (y := y) hx
  let R := MassClass.V y / MassClass.V x
  let A := model (part x y 1) inv
  let B := model (part x y 5) inv
  have hR : R = A * B := calc
    _ = model (band x y) inv := (ratio (by omega : 2 ≤ x) hxy).symm
    _ = model (part x y 1 ∪ part x y 5) inv :=
      congrArg (fun S => model S inv) hu.symm
    _ = _ := by
      unfold A B model
      exact Finset.prod_union hd
  have hlarge (c : ℕ) : ∀ p ∈ part x y c, 5 ≤ p := fun p hp => large hx (mem_part.mp hp).1
  have hA := model_limits (hlarge 1)
  have hB := model_limits (hlarge 5)
  have finish (c : ℕ) (hc : c = 1 ∨ c = 5)
      (hl : R ≤ model (part x y c) inv) (hh : (model (part x y c) inv)^2 ≤ R) :
      ∃ c : ℕ, (c = 1 ∨ c = 5) ∧
        let S := part x y c
        S ⊆ band x y ∧ (∀ p ∈ S, p % 6 = c) ∧ R ≤ model S inv ∧
        (model S inv)^2 ≤ R ∧ (MarkModel.E S)^2 ≤ R := by
    refine ⟨c, hc, fun p hp => (mem_part.mp hp).1, fun p hp => (mem_part.mp hp).2, hl, hh, ?_⟩
    have he := E_le (S := part x y c) (fun p hp => (show 2 ≤ 5 by decide).trans (hlarge c p hp))
    exact (pow_le_pow_left₀ (MarkModel.E_nonneg (hlarge c)) he 2).trans hh
  by_cases hab : A ≤ B
  · refine finish 1 (Or.inl rfl) ?_ ?_
    · rw [hR]
      exact mul_le_of_le_one_right hA.1 hB.2
    · rw [hR, pow_two]
      exact mul_le_mul_of_nonneg_left hab hA.1
  · refine finish 5 (Or.inr rfl) ?_ ?_
    · rw [hR]
      exact mul_le_of_le_one_left hB.1 hA.2
    · rw [hR, pow_two]
      exact mul_le_mul_of_nonneg_right (le_of_not_ge hab) hB.1

end RigidTwo.MarkColor
end

/- Upstream section BandColors. -/
section
open scoped BigOperators Classical
open Filter

namespace RigidTwo.BandColors

variable {S : Finset ℕ} {f c : ℕ → ℕ} {K : ℕ}

set_option maxHeartbeats 850000 in
theorem congr (hf : ∀ i ∈ S, f i ≡ c i [MOD 6]) :
    (∏ i ∈ S, f i) ≡ ∏ i ∈ S, c i [MOD 6] := by
  induction S using Finset.induction_on with
  | empty => exact Nat.ModEq.refl _
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).mul
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

set_option maxHeartbeats 850000 in
private theorem signs (hc : ∀ i ∈ S, c i = 1 ∨ c i = 5) :
    (∏ i ∈ S, c i) ≡ 1 [MOD 6] ∨ (∏ i ∈ S, c i) ≡ 5 [MOD 6] := by
  induction S using Finset.induction_on with
  | empty => exact Or.inl (Nat.ModEq.refl _)
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi]
    have hh := ih fun j hj => hc j (Finset.mem_insert_of_mem hj)
    rcases hc i (Finset.mem_insert_self _ _) with h|h
    · rwa [h,one_mul]
    rw [h]
    rcases hh with hh|hh
    · exact Or.inr ((hh.mul_left 5).trans (by decide))
    · exact Or.inl ((hh.mul_left 5).trans (by decide))

set_option maxHeartbeats 850000 in
theorem choose (hK : Even K) (hc : ∀ i ≤ K, c i = 1 ∨ c i = 5) :
    ∃ I : Finset ℕ, I ⊆ Finset.range (K+1) ∧ I.card = K ∧
      (∏ i ∈ I, c i) ≡ 1 [MOD 6] := by
  let S := Finset.range (K+1)
  have hc' (i : ℕ) (hi : i ∈ S) := hc i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  have hh : ∃ i ∈ S, (∏ j ∈ S, c j) ≡ c i [MOD 6] := by
    by_contra hn
    rcases signs hc' with he|he
    · have h5 (i : ℕ) (hi : i ∈ S) : c i = 5 :=
        (hc' i hi).resolve_left fun h => hn ⟨i,hi,by rw [h]; exact he⟩
      have ht : (∏ j ∈ S, c j) = 5^(K+1) := by
        rw [Finset.prod_congr rfl (show ∀ j ∈ S, c j = (fun _ : ℕ => 5) j from h5),Finset.prod_const,Finset.card_range]
      rw [ht,pow_succ] at he
      obtain ⟨t,ht'⟩ := hK
      rw [ht',← two_mul, pow_mul] at he
      have h := ((show (5:ℕ)^2 ≡ 1 [MOD 6] by decide).pow t).mul_right 5
      rw [one_pow,one_mul] at h
      exact (by decide : ¬ (5:ℕ) ≡ 1 [MOD 6]) (h.symm.trans he)
    · have h1 (i : ℕ) (hi : i ∈ S) : c i = 1 :=
        (hc' i hi).resolve_right fun h => hn ⟨i,hi,by rw [h]; exact he⟩
      rw [Finset.prod_eq_one h1] at he
      exact (by decide : ¬ (1:ℕ) ≡ 5 [MOD 6]) he
  obtain ⟨i,hi,he⟩ := hh
  refine ⟨S.erase i,Finset.erase_subset _ _,?_,?_⟩
  · rw [Finset.card_erase_of_mem hi,Finset.card_range,Nat.add_sub_cancel]
  rw [← Finset.mul_prod_erase S c hi] at he
  have ht : Nat.Coprime 6 (c i) := by
    rcases hc' i hi with h|h <;> rw [h] <;> decide
  exact Nat.ModEq.cancel_left_of_coprime ht (he.trans (by rw [mul_one]))

end RigidTwo.BandColors
end

/- Upstream section MarkRatio. -/
section
namespace RigidTwo.MarkRatio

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

end RigidTwo.MarkRatio
end

/- Upstream section MarkHarmonic. -/
section
open scoped BigOperators
open RigidTwo.PrimeModel RigidTwo.ShortPair

namespace RigidTwo.MarkHarmonic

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

end RigidTwo.MarkHarmonic
end

/- Upstream section MarkChoose. -/
section
open RigidTwo.PrimeModel RigidTwo.ShortPair

namespace RigidTwo.MarkChoose

set_option maxHeartbeats 650000 in
private theorem log_200 : Real.log 200 ≤ 8 := calc
  _ ≤ Real.log ((2:ℝ)^8) := Real.log_le_log (by norm_num) (by norm_num)
  _ = (8:ℝ) * Real.log 2 := by simpa only [Nat.cast_ofNat] using Real.log_pow (2:ℝ) 8
  _ ≤ 8 := by linarith only [MarkRatio.log_two_limits.2]

set_option maxHeartbeats 650000 in
theorem choose {l u g : ℕ} (hl : 2 ≤ l) (hu : u = 2^g * l) (hg : 32 ≤ g) :
    ∃ c : ℕ, (c = 1 ∨ c = 5) ∧
      let S := MarkColor.part (2^l) (2^u) c
      S ⊆ MarkEuler.band (2^l) (2^u) ∧ (∀ p ∈ S, p % 6 = c) ∧
      (MarkModel.E S)^2 ≤ 200 / (2:ℝ)^g ∧
      1 ≤ MarkHarmonic.mass S ∧ MarkHarmonic.mass S ≤ (g:ℝ)+8 := by
  let x : ℕ := 2^l
  let y : ℕ := 2^u
  let R := MassClass.V y / MassClass.V x
  let G := (2 : ℝ)^g
  have hG : 0 < G := by dsimp [G]; positivity
  have hx : 4 ≤ x := calc
    4 = (2:ℕ)^2 := by norm_num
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
  obtain ⟨hlo, hhi⟩ := MarkRatio.bounds hl hu
  have hlo' : 1 / (200 * G) ≤ model S inv := hlo.trans hR
  have hhi' : (model S inv)^2 ≤ 200 / G := hM.trans hhi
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
  have hUpper := Real.log_le_log (pow_pos hpos 2) hhi'
  rw [Real.log_pow, Nat.cast_ofNat, Real.log_div (by norm_num) hG.ne'] at hUpper
  have hg' : (32:ℝ) ≤ g := by exact_mod_cast hg
  refine ⟨c, hc, hS, hcolor, hE.trans hhi, ?_, ?_⟩
  · change 1 ≤ MarkHarmonic.mass S
    linarith only [h₂, hUpper, hg1, hg', log_200]
  · change MarkHarmonic.mass S ≤ (g : ℝ) + 8
    linarith only [h₁, hLower, hg2, log_200]

end RigidTwo.MarkChoose
end

/- Upstream section BandFamily. -/
section
open scoped BigOperators Classical
open Filter

namespace RigidTwo.BandFamily

open RigidTwo.BandGrid RigidTwo.BandSize RigidTwo.MarkHarmonic

set_option maxHeartbeats 850000 in
structure Family (K b : ℕ) (I : Finset ℕ) (P : ℕ → Finset ℕ) : Prop where
  small : I ⊆ Finset.range (K+1)
  card : I.card = K
  band : ∀ i ∈ I, P i ⊆ MarkEuler.band (2^lo K b i) (2^hi K b i)
  price : ∀ i ∈ I, (MarkModel.E (P i))^2 ≤ 200 / (2:ℝ)^g K b
  size : ∀ i ∈ I, 1 ≤ mass (P i) ∧ mass (P i) ≤ (g K b:ℝ)+8
  sign : ∀ f : ℕ → ℕ, (∀ i ∈ I, f i ∈ P i) → (∏ i ∈ I, f i) ≡ 1 [MOD 6]

variable {K b : ℕ} {I : Finset ℕ} {P : ℕ → Finset ℕ}

set_option maxHeartbeats 850000 in
theorem exists_family (hK : Even K) (hg : 32 ≤ g K b) :
    ∃ I P, Family K b I P := by
  have hl (i : ℕ) : 2 ≤ lo K b i := by
    have hh := (lower (C := 2) (by omega : 10*2+4 ≤ g K b) i).1
    omega
  choose c hc h using (fun i => MarkChoose.choose (hl i) (step K b i) hg)
  let P (i : ℕ) := MarkColor.part (2^lo K b i) (2^hi K b i) (c i)
  obtain ⟨I,hs,hi,he⟩ := BandColors.choose hK (fun i _ => hc i)
  refine ⟨I,P,hs,hi,fun i _ => (h i).1,fun i _ => (h i).2.2.1,fun i _ => (h i).2.2.2,?_⟩
  intro f hf
  refine Nat.ModEq.trans (BandColors.congr ?_) he
  intro i hi'
  have hv := (h i).2.1 _ (hf i hi')
  exact hv.trans (Nat.mod_eq_of_lt (by rcases hc i with h'|h' <;> omega)).symm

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

end RigidTwo.BandFamily
end

/- Upstream section MinorProb. -/
section
open scoped BigOperators Classical
open RigidTwo.BandFamily RigidTwo.TagChoice RigidTwo.MinorArray

namespace RigidTwo.MinorProb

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

end RigidTwo.MinorProb
end

/- Upstream section ArcCauchy. -/
section
open scoped BigOperators

namespace RigidTwo.ArcCauchy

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

end RigidTwo.ArcCauchy
end

/- Upstream section MinorAction. -/
section
open scoped BigOperators Classical

namespace RigidTwo.MinorAction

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

end RigidTwo.MinorAction
end

/- Upstream section MinorVertex. -/
section
open scoped BigOperators Classical
open RigidTwo.BandFamily RigidTwo.MinorArray

namespace RigidTwo.MinorVertex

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

end RigidTwo.MinorVertex
end

/- Upstream section MinorTag. -/
section
open scoped BigOperators Classical
open RigidTwo.BandFamily RigidTwo.TagChoice

namespace RigidTwo.MinorTag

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

end RigidTwo.MinorTag
end

/- Upstream section ArcOrtho. -/
section
open scoped BigOperators

namespace RigidTwo.ArcOrtho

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

end RigidTwo.ArcOrtho
end

/- Upstream section SieveDivisor. -/
section
open scoped BigOperators Classical

namespace RigidTwo.SieveDivisor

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

end RigidTwo.SieveDivisor
end

/- Upstream section PairLcm. -/
section
open scoped BigOperators Classical

namespace RigidTwo.PairLcm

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

end RigidTwo.PairLcm
end

/- Upstream section PairClass. -/
section
open scoped BigOperators Classical

namespace RigidTwo.PairClass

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

end RigidTwo.PairClass
end

/- Upstream section PairDivisors. -/
section
open scoped BigOperators Classical

namespace RigidTwo.PairDivisors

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

end RigidTwo.PairDivisors
end

/- Upstream section PairFiber. -/
section
open scoped BigOperators Classical

namespace RigidTwo.PairFiber

open RigidTwo.PairDivisors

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

end RigidTwo.PairFiber
end

/- Upstream section PairExact. -/
section
open scoped BigOperators

namespace RigidTwo.PairExact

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

end RigidTwo.PairExact
end

/- Upstream section PairDet. -/
section
open scoped BigOperators

namespace RigidTwo.PairDet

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

end RigidTwo.PairDet
end

/- Upstream section ArcSplit. -/
section
open scoped BigOperators Classical

namespace RigidTwo.ArcSplit

open RigidTwo.ArcGate RigidTwo.ArcOrtho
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

end RigidTwo.ArcSplit
end
