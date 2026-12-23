import Conjectures.CenterManuscripts.FujiiCriticalExponent.Scan0
import Conjectures.CenterManuscripts.FujiiCriticalExponent.Scan1
import Conjectures.CenterManuscripts.FujiiCriticalExponent.Bins
import Conjectures.CenterManuscripts.FujiiOriginalFailure.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-
Adapted from GFRIEND-Eunha-Yuju/fujii-conjectures-lean
https://github.com/GFRIEND-Eunha-Yuju/fujii-conjectures-lean
Revision 8bbc4a8a765f08fa74e2c6d929ef8b6f70507e15
Ziyu Neroli, On the Fujii conjectures, formalization hosted by Taoyu Zhu.
SPDX-License-Identifier: Apache-2.0
https://www.apache.org/licenses/LICENSE-2.0
Modified for the Goldbach statement and the verified FujiiOriginalFailure library.
Sources: CountBoundsSmall, MiddleLower, SmallScale
-/

section
namespace Fujii.FiniteRace

theorem before_three : before 3 = 0 := (part_0_0 before_zero).1
theorem before_five : before 5 = 1 := (part_1_0 before_three).1
theorem before_463 : before 463 = 0 := (part_2_0 before_five).1
theorem before_26833 : before 26833 = 1 := (part_3_0 before_463).1
theorem before_26861 : before 26861 = 0 := (part_4_0 before_26833).1
theorem before_26862 : before 26862 = -1 := (part_5_0 before_26861).1

theorem delta_three_five {n : ℕ} (h1 : 3 ≤ n) (h2 : n < 5) : 1 ≤ delta n :=
  (part_1_0 before_three).2.1 n h1 h2

theorem delta_nonneg_to_first {n : ℕ} (hn : n < 26861) : 0 ≤ delta n := by
  by_cases h0 : n < 3
  · exact (part_0_0 before_zero).2.1 n (by omega) h0
  by_cases h1 : n < 5
  · exact le_trans (by decide : (0:ℤ) ≤ 1) (delta_three_five (by omega) h1)
  by_cases h2 : n < 463
  · exact (part_2_0 before_five).2.1 n (by omega) h2
  by_cases h3 : n < 26833
  · exact le_trans (by decide : (0:ℤ) ≤ 1) ((part_3_0 before_463).2.1 n (by omega) h3)
  exact (part_4_0 before_26833).2.1 n (by omega) hn

theorem delta_first_negative : delta 26861 = -1 := before_26862

end Fujii.FiniteRace

end

noncomputable section
namespace Fujii
open FiniteRace

private lemma exp_neg_one_le_half : Real.exp (-1:ℝ) ≤ 1/2 := by
  rw [Real.exp_neg, ← one_div]
  apply one_div_le_one_div_of_le (by norm_num)
  linarith [Real.add_one_le_exp (1:ℝ)]

private theorem bin_three_to_five {a X : ℝ} (ha : 10 ≤ a) (ha' : a ≤ 45)
    (hl : 29 ≤ X) (hh : X ≤ 600) :
    (1/5:ℝ)*(1/120:ℝ)^45 ≤ expWeight a X 3 - expWeight a X 5 := by
  have hX : 0 < X := by linarith
  have hpos : 0 < 5/X := by positivity
  have hx : 5/X ≤ 1/2 := (div_le_iff₀ hX).mpr (by linarith)
  have hy : (1:ℝ)/120 ≤ 5/X := (le_div_iff₀ hX).mpr (by linarith)
  have hlow : (1/120:ℝ)^45 ≤ (5/X)^a := by
    calc
      _ = (1/120:ℝ)^(45:ℝ) := by norm_num
      _ ≤ (1/120:ℝ)^a := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) ha'
      _ ≤ _ := Real.rpow_le_rpow (by norm_num) hy (by linarith)
  have hupper : (5/X)^a ≤ 1/2 := by
    have h := Real.rpow_le_rpow_of_exponent_ge hpos (by linarith : 5/X ≤ 1) (by linarith : 1 ≤ a)
    simpa only [Real.rpow_one] using h.trans (by simpa only [Real.rpow_one] using hx)
  have hw5 : 1/2 ≤ expWeight a X 5 := by
    change 1/2 ≤ Real.exp (-((5:ℝ)/X)^a)
    linarith [Real.add_one_le_exp (-((5/X)^a))]
  have h35 : (3/5:ℝ)^a ≤ 3/5 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge (by norm_num : 0 < (3/5:ℝ))
      (by norm_num) (by linarith : 1 ≤ a)
  have hg : (2/5:ℝ) * (1/120:ℝ)^45 ≤ (5/X)^a - (3/X)^a := by
    have hfactor : 3/X = (3/5:ℝ)*(5/X) := by ring
    rw [hfactor, Real.mul_rpow (by norm_num) hpos.le]
    linarith only [hlow, mul_le_mul_of_nonneg_right h35 (Real.rpow_nonneg hpos.le a)]
  have hmul : expWeight a X 3 = expWeight a X 5 * Real.exp ((5/X)^a - (3/X)^a) := by
    unfold expWeight expKernel; norm_num only [Nat.cast_ofNat]; rw [← Real.exp_add]; congr 1; ring
  have he : (2/5:ℝ) * (1/120:ℝ)^45 ≤ Real.exp ((5/X)^a-(3/X)^a) - 1 := by
    linarith [Real.add_one_le_exp ((5/X)^a-(3/X)^a)]
  have hm := mul_le_mul hw5 he (by positivity) (expWeight_pos a X 5).le
  rw [hmul]
  linarith only [hm]

private lemma middle_lower_margin {s m w u v : ℝ} (hs : s ≤ -(m+w)+w/(1-1/2))
    (hw : w ≤ u) (hu : u < v) (hv : v ≤ m) : s < 0 := by
  have heq : w / (1-1/2:ℝ) = 2*w := by ring
  rw [heq] at hs
  linarith only [hs,hw,hu,hv]

set_option maxRecDepth 8192 in
theorem expRace_middle_lower {a X : ℝ} (ha : 10 ≤ a) (ha' : a ≤ 45)
    (hl : 29 ≤ X) (hh : X ≤ 600) : expRace a X < 0 := by
  let w := expWeight a X
  have hX : 0 < X := by linarith
  have hw := expWeight_bin_nonneg (by linarith : 0 ≤ a) hX
  have h3 := mass_segment w (l:=0) (h:=3) (d:=0) (by decide) hw
    (fun n _ hn => by exact_mod_cast delta_nonneg_to_first (show n < 26861 by omega))
  have h5 := mass_segment w (l:=3) (h:=5) (d:=1) (by decide) hw
    (fun n hl hn => by exact_mod_cast delta_three_five hl hn)
  have hend := mass_segment w (l:=5) (h:=26833) (d:=0) (by decide) hw
    (fun n _ hn => by exact_mod_cast delta_nonneg_to_first (show n < 26861 by omega))
  simp only [massBefore, Finset.range_zero, Finset.sum_empty, zero_mul, add_zero] at h3
  have h0 : 0 ≤ massBefore w 3 := h3
  have harea : (1/5:ℝ)*(1/120:ℝ)^45 ≤ massBefore w 26833 := by
    have hdiff : (1/5:ℝ)*(1/120:ℝ)^45 ≤ w 3-w 5 := bin_three_to_five ha ha' hl hh
    linarith only [h0,h5,hend,hdiff]
  have hbase : (40:ℝ) ≤ 26833/X := (le_div_iff₀ hX).mpr (by linarith)
  have hpow : (40:ℝ)^(10:ℕ) ≤ (26833/X)^a := by
    calc
      _ = (40:ℝ)^(10:ℝ) := by norm_num
      _ ≤ (40:ℝ)^a := Real.rpow_le_rpow_of_exponent_le (by norm_num) ha
      _ ≤ _ := Real.rpow_le_rpow (by norm_num) hbase (by linarith)
  have ht (k : ℕ) : w (k+26833) ≤ w 26833 * (1/2:ℝ)^k := by
    have hslope : (1:ℝ) * (26833:ℕ) ≤ a * ((26833:ℕ)/X)^a := by
      norm_num only [Nat.cast_ofNat, one_mul]
      nlinarith only [hpow,ha,mul_nonneg (sub_nonneg.mpr ha) (Real.rpow_nonneg (by positivity : 0 ≤ 26833/X) a)]
    exact (expWeight_tail_le (by linarith : 1 ≤ a) hX (N:=26833) (by decide) hslope k).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_one_le_half k) (expWeight_pos ..).le)
  have htail : w 26833 ≤ (1/2:ℝ)^512 := by
    change Real.exp (-((26833:ℝ)/X)^a) ≤ _
    calc
      _ ≤ Real.exp (512 * (-1:ℝ)) := Real.exp_le_exp.mpr (by norm_num at hpow; linarith)
      _ = Real.exp (-1:ℝ)^(512:ℕ) := by exact Real.exp_nat_mul (-1) 512
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_one_le_half _
  have hs := expRace_le_of_tail (by norm_num : (0:ℝ)≤1/2) (by norm_num) ht
  change expRace a X ≤ -(massBefore w 26833 + (before 26833:ℝ)*w 26833) + w 26833/(1-1/2) at hs
  rw [before_26833] at hs
  have hgap : (1/2:ℝ)^512 < (1/5:ℝ)*(1/120:ℝ)^45 := by
    rw [show 512 = 256 + 256 by decide, pow_add]
    norm_num
  simp only [Int.cast_one, one_mul] at hs
  exact middle_lower_margin (m := massBefore w 26833) (w := w 26833)
    (u := (1/2:ℝ)^512) (v := (1/5:ℝ)*(1/120:ℝ)^45) hs htail hgap harea

end Fujii

end

noncomputable section
open Finset
namespace Fujii

private theorem scaled_gap {a X : ℝ} (ha : 10 ≤ a) (hX : 0 < X) (hX' : X ≤ 29) (k : ℕ) :
    4 + (k:ℝ) / 4 ≤ (((k:ℝ)+41)/X)^a - (19/X)^a := by
  let z : ℝ := ((k:ℝ)+12)/29
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hB := one_add_mul_self_le_rpow_one_add (by linarith : -1 ≤ z) (by linarith : 1 ≤ a)
  have hA : 10*z ≤ a*z := mul_le_mul_of_nonneg_right ha hz
  have hS : (19/29 : ℝ)^a ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) (by linarith)
  have hfactor : 1 ≤ (29/X)^a := Real.one_le_rpow ((le_div_iff₀ hX).mpr (by linarith)) (by linarith)
  have hlow : 4 + (k:ℝ)/4 ≤ (1+z)^a - (19/29:ℝ)^a := by
    dsimp [z] at hB hA ⊢
    linarith [Nat.cast_nonneg (α:=ℝ) k]
  have hdiff : 0 ≤ (1+z)^a - (19/29:ℝ)^a := le_trans (by positivity) hlow
  have h1 : ((k:ℝ)+41)/X = (1+z)*(29/X) := by dsimp [z]; ring
  have h2 : (19:ℝ)/X = (19/29)*(29/X) := by ring
  rw [h1, h2, Real.mul_rpow (by linarith : 0 ≤ 1+z) (by positivity),
    Real.mul_rpow (by norm_num : (0:ℝ) ≤ 19/29) (by positivity), ← sub_mul]
  exact hlow.trans (le_mul_of_one_le_right hdiff hfactor)

private lemma exp_neg_four_bound : Real.exp (-4) ≤ (1:ℝ)/16 := by
  have h : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
  have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h 4
  rw [← Real.exp_nat_mul] at hp
  norm_num at hp
  rw [Real.exp_neg]
  simpa only [one_div] using (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<16) hp)

private theorem tail_weight {a X : ℝ} (ha : 10 ≤ a) (hX : 0 < X) (hX' : X ≤ 29) (k : ℕ) :
    expKernel a ((k+41:ℕ)/X) ≤ expKernel a (19/X) / 16 * (4/5:ℝ)^k := by
  have he : Real.exp (-(1/4 : ℝ)) ≤ 4/5 := by
    rw [Real.exp_neg]
    have h : (5/4 : ℝ) ≤ Real.exp (1/4) := by linarith [Real.add_one_le_exp (1/4:ℝ)]
    convert (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<5/4) h) using 1 <;> norm_num [one_div]
  have hp := pow_le_pow_left₀ (Real.exp_pos _).le he k
  unfold expKernel
  push_cast
  calc
    _ ≤ Real.exp (-((19 / X)^a) + -4 + ((k:ℝ) * -(1/4))) :=
      Real.exp_le_exp.mpr (by linarith [scaled_gap ha hX hX' k])
    _ = Real.exp (-((19/X)^a)) * Real.exp (-4) * Real.exp (-(1/4))^k := by
      rw [Real.exp_add, Real.exp_add, Real.exp_nat_mul]
    _ ≤ _ := by
      have hc := mul_le_mul_of_nonneg_left exp_neg_four_bound (Real.exp_pos (-((19/X)^a))).le
      have hd : Real.exp (-((19/X)^a)) * (1 / 16) = Real.exp (-((19/X)^a)) / 16 := by ring
      rw [hd] at hc
      exact mul_le_mul hc hp (pow_nonneg (Real.exp_pos _).le _) (by positivity)

private theorem weight_antitone {a X : ℝ} (ha : 0 ≤ a) (hX : 0 < X)
    {m n : ℝ} (hm : 0 ≤ m) (hmn : m ≤ n) : expKernel a (n/X) ≤ expKernel a (m/X) :=
  Real.exp_le_exp.mpr (neg_le_neg (Real.rpow_le_rpow (div_nonneg hm hX.le) (by gcongr) ha))

theorem expRace_small_scale {a X : ℝ} (ha : 10 ≤ a) (hX : 0 < X) (hX' : X ≤ 29) :
    expRace a X < -(1/2:ℝ) * Real.exp (-((19/X)^a)) := by
  let w : ℕ → ℝ := fun n => expKernel a (n/X)
  let f : ℕ → ℝ := fun n => primeCoeff n * w n
  let major : ℕ → ℝ := fun k => w 19 / 16 * (4/5:ℝ)^k
  have hw (n : ℕ) : 0 < w n := Real.exp_pos _
  have hm : Summable major := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 4/5) (by norm_num)).mul_left _
  have hb (k : ℕ) : ‖f (k+41)‖ ≤ major k := by
    have hk : w (k+41) ≤ major k := tail_weight ha hX hX' k
    dsimp only [f]; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hw _)]
    exact (mul_le_of_le_one_left (hw _).le (abs_primeCoeff_le _)).trans hk
  have ht := hm.of_norm_bounded hb
  have hf : Summable f := (summable_nat_add_iff 41).mp ht
  have htail := ht.tsum_le_tsum (fun k => (le_abs_self _).trans (hb k)) hm
  have hval : ∑' k, major k = w 19 * (5/16) := by
    dsimp only [major]; rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
  rw [hval] at htail
  have monot (m n : ℕ) (hmn : m ≤ n) : w n ≤ w m :=
    weight_antitone (by linarith : 0 ≤ a) hX (Nat.cast_nonneg _) (by exact_mod_cast hmn)
  have hhead : ∑ n ∈ range 41, f n ≤ - w 19 := by
    norm_num [f, sum_range_succ, primeCoeff, ZMod.χ₄_nat_eq_if_mod_four, Nat.reduceMod]
    linarith [monot 3 5 (by decide), monot 7 13 (by decide), monot 11 17 (by decide),
      monot 23 29 (by decide), monot 31 37 (by decide)]
  change ∑' n, f n < -(1/2:ℝ) * w 19
  rw [← hf.sum_add_tsum_nat_add 41]
  linarith [hw 19]

end Fujii

end
