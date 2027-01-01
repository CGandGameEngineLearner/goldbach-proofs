import Conjectures.TriangleLogSaving.Mv04.Base

-- SPDX-License-Identifier: Apache-2.0
-- Uses the distribution transfer from TriangleLogSaving.Mv08.Moments.
open Finset Filter MvPairEight MvPairEight.Distribution MvPairEight.ModelTransfer
open scoped Classical
noncomputable section
namespace MVFour.Outer

def err (n R m : ℕ) := (n:ℝ) / (m:ℝ) / (2:ℝ)^(8*R)

lemma harmonic_upper (n : ℕ) :
    (∑ k ∈ Icc 1 n, 1/(k:ℝ)) ≤ 1 + Real.log n := by
  have hm := harmonic_le_one_add_log n
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at hm
  simpa only [one_div] using hm

lemma small_mod {h W n m : ℕ} (hw : (h^2*W)^4 ≤ n^3) (hm : m ≤ h^2*W) :
    m ≤ n := by
  apply (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp
  refine (Nat.pow_le_pow_left hm 4).trans (hw.trans ?_)
  rcases n with _ | n
  · decide
  exact Nat.pow_le_pow_right (by omega) (by decide)

lemma used_harmonic {P : Finset ℕ} {R h Y j e b W n : ℕ}
    (hp : ∀ p ∈ P, p.Prime) (ho : ∀ p ∈ P, Odd p)
    (hW : ∀ A ∈ pieces R P, base A ≤ W)
    (hW1 : 1 ≤ W) (he : e ∈ estrip h Y) (hb : b ∈ bRange P h)
    (hw : (h^2*W)^4 ≤ n^3) :
    (∑ A ∈ factors P R h Y j e b, 1/(base A:ℝ)) ≤ 1 + Real.log n := by
  let s := factors P R h Y j e b
  have hprime {A : Finset ℕ} (hA : A ∈ s) : ∀ p ∈ A, Nat.Prime p :=
    fun p hx => hp p (used_sub hA hx)
  have hi : Set.InjOn base s := by
    intro a ha b hb heq
    calc
      _ = (base a).primeFactors := (Nat.primeFactors_prod (hprime ha)).symm
      _ = (base b).primeFactors := by rw [heq]
      _ = _ := Nat.primeFactors_prod (hprime hb)
  have hsub : s.image base ⊆ Icc 1 n := by
    intro m hm
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hm
    have ha := (factor_size hp ho hW hW1 he hb (j:=j) hA).2.2
    have hpos : 0 < e*b :=
      Nat.mul_pos (mem_Icc.mp (mem_filter.mp he).1).1 (mem_Icc.mp (mem_filter.mp hb).1).1
    exact mem_Icc.mpr ⟨base_pos (hprime hA),
      (Nat.le_mul_of_pos_left _ hpos).trans (small_mod hw ha)⟩
  have hs := sum_le_sum_of_subset_of_nonneg (f:=fun k : ℕ => 1/(k:ℝ)) hsub
    (fun _ _ _ => by positivity)
  rw [sum_image hi] at hs
  exact hs.trans (harmonic_upper n)

lemma sample_error {P : Finset ℕ} {R h Y j e b W n : ℕ}
    (hp : ∀ p ∈ P, p.Prime) (ho : ∀ p ∈ P, Odd p)
    (hW : ∀ A ∈ pieces R P, base A ≤ W)
    (hW1 : 1 ≤ W) (he : e ∈ estrip h Y) (hb : b ∈ bRange P h)
    (hw : (h^2*W)^4 ≤ n^3) (hl : 1 + Real.log n ≤ (2:ℝ)^(5*R)) :
    3 * (4:ℝ)^R * (∑ A ∈ factors P R h Y j e b, err n R (e*b*base A)) ≤
      8 * ((n:ℝ) / ((e*b:ℕ):ℝ)) * (Real.exp (8 * ∑ p ∈ P, 1/(p:ℝ)) / 2^R) := by
  have hh := (used_harmonic (j:=j) hp ho hW hW1 he hb hw).trans hl
  let a := (n:ℝ) / ((e*b:ℕ):ℝ)
  have heq : (∑ A ∈ factors P R h Y j e b, err n R (e*b*base A)) =
      a / 2^(8*R) * ∑ A ∈ factors P R h Y j e b, 1/(base A:ℝ) := by
    rw [mul_sum]
    refine sum_congr rfl fun A _ => ?_
    rw [err, Nat.cast_mul]
    unfold a
    simp only [div_eq_mul_inv,mul_inv]
    ring
  rw [heq]
  have ha : 0 ≤ a := by unfold a; positivity
  have hy : (1:ℝ) ≤ Real.exp (8 * ∑ p ∈ P, 1/(p:ℝ)) :=
    Real.one_le_exp_iff.mpr (by positivity)
  calc
    _ ≤ 3 * (4:ℝ)^R * (a / 2^(8*R) * 2^(5*R)) := by gcongr
    _ = 3*a*(1/2^R) := by
      rw [show (4:ℝ) = 2^2 by norm_num, ← pow_mul, mul_comm 2 R, mul_comm 8 R,
        mul_comm 5 R, pow_mul, pow_mul, pow_mul]
      field_simp
    _ ≤ 8*a*(Real.exp (8 * ∑ p ∈ P, 1/(p:ℝ)) / 2^R) := by gcongr; norm_num

end MVFour.Outer
