import Conjectures.CenterManuscripts.FujiiCriticalExponent.Scan0
import Conjectures.CenterManuscripts.FujiiCriticalExponent.Scan1
import Conjectures.CenterManuscripts.FujiiCriticalExponent.Scan2
import Conjectures.CenterManuscripts.FujiiCriticalExponent.Scan3
import Conjectures.CenterManuscripts.FujiiCriticalExponent.Scan4
import Conjectures.CenterManuscripts.FujiiCriticalExponent.Scan5
import Conjectures.CenterManuscripts.FujiiCriticalExponent.Scan6
import Conjectures.CenterManuscripts.FujiiCriticalExponent.Scan7
import Conjectures.CenterManuscripts.FujiiCriticalExponent.Scan8
import Conjectures.CenterManuscripts.FujiiCriticalExponent.Scan9
import Conjectures.CenterManuscripts.FujiiCriticalExponent.Small
import Conjectures.CenterManuscripts.FujiiCriticalExponent.Bins

/-
Adapted from GFRIEND-Eunha-Yuju/fujii-conjectures-lean
https://github.com/GFRIEND-Eunha-Yuju/fujii-conjectures-lean
Revision 8bbc4a8a765f08fa74e2c6d929ef8b6f70507e15
Ziyu Neroli, On the Fujii conjectures, formalization hosted by Taoyu Zhu.
SPDX-License-Identifier: Apache-2.0
https://www.apache.org/licenses/LICENSE-2.0
Modified for the Goldbach statement and the verified FujiiOriginalFailure library.
Sources: Regions, CountBounds, MiddleUpperCore, FiniteScales
-/

section
namespace Fujii.FiniteRace

theorem region_0 : Segment 0 3 0 0 0 3 :=
  part_0_0

theorem region_1 : Segment 3 5 0 1 1 0 :=
  part_1_0

theorem region_2 : Segment 5 463 1 0 0 8 :=
  part_2_0

theorem region_3 : Segment 463 26833 0 1 1 0 :=
  part_3_0

theorem region_4 : Segment 26833 26861 1 0 0 18 :=
  part_4_0

theorem region_5 : Segment 26861 26862 0 (-1) (-1) 2 :=
  part_5_0

theorem region_6 : Segment 26862 26927 (-1) 0 (-1) 44 :=
  part_6_0

theorem region_7 : Segment 26927 616769 0 1 1 0 :=
  (@segment_join 26927 321839 616769 0 70 1 1 0 0 (@segment_join 26927 125231 321839 0 53 70 1 0 0 part_7_0 (@segment_join 125231 223535 321839 53 48 70 1 0 0 part_7_1 part_7_2)) (@segment_join 321839 518447 616769 70 73 1 1 0 0 (@segment_join 321839 420143 518447 70 79 73 1 0 0 part_7_3 part_7_4) (@segment_join 518447 616751 616769 73 2 1 1 0 0 part_7_5 part_7_6)))

theorem region_8 : Segment 616769 633883 1 0 (-8) 11612 :=
  part_8_0

theorem region_9 : Segment 633883 3000001 0 249 1 0 :=
  (@segment_join 633883 1813531 3000001 0 63 249 1 0 0 (@segment_join 633883 1223707 1813531 0 82 63 1 0 0 (@segment_join 633883 928795 1223707 0 116 82 1 0 0 (@segment_join 633883 732187 928795 0 69 116 1 0 0 part_9_0 (@segment_join 732187 830491 928795 69 94 116 1 0 0 part_9_1 part_9_2)) (@segment_join 928795 1027099 1223707 116 104 82 1 0 0 part_9_3 (@segment_join 1027099 1125403 1223707 104 63 82 1 0 0 part_9_4 part_9_5))) (@segment_join 1223707 1518619 1813531 82 122 63 1 0 0 (@segment_join 1223707 1322011 1518619 82 106 122 1 0 0 part_9_6 (@segment_join 1322011 1420315 1518619 106 105 122 1 0 0 part_9_7 part_9_8)) (@segment_join 1518619 1616923 1813531 122 55 63 1 0 0 part_9_9 (@segment_join 1616923 1715227 1813531 55 67 63 1 0 0 part_9_10 part_9_11)))) (@segment_join 1813531 2403355 3000001 63 184 249 1 0 0 (@segment_join 1813531 2108443 2403355 63 42 184 1 0 0 (@segment_join 1813531 1911835 2108443 63 59 42 1 0 0 part_9_12 (@segment_join 1911835 2010139 2108443 59 101 42 1 0 0 part_9_13 part_9_14)) (@segment_join 2108443 2206747 2403355 42 98 184 1 0 0 part_9_15 (@segment_join 2206747 2305051 2403355 98 158 184 1 0 0 part_9_16 part_9_17))) (@segment_join 2403355 2698267 3000001 184 158 249 1 0 0 (@segment_join 2403355 2501659 2698267 184 211 158 1 0 0 part_9_18 (@segment_join 2501659 2599963 2698267 211 125 158 1 0 0 part_9_19 part_9_20)) (@segment_join 2698267 2894875 3000001 158 148 249 1 0 0 (@segment_join 2698267 2796571 2894875 158 154 148 1 0 0 part_9_21 part_9_22) (@segment_join 2894875 2993179 3000001 148 224 249 1 0 0 part_9_23 part_9_24)))))

end Fujii.FiniteRace

end

section
namespace Fujii.FiniteRace

theorem before_26927 : before 26927 = 0 := (region_6 before_26862).1
theorem before_616769 : before 616769 = 1 := (region_7 before_26927).1
theorem before_633883 : before 633883 = 0 := (region_8 before_616769).1
theorem before_3000001 : before 3000001 = 249 := (region_9 before_633883).1

theorem deficit_first : debtBefore 26927 = debtBefore 26833 + 64 := by
  have h₁ := (region_4 before_26833).2.2
  have h₂ := (region_5 before_26861).2.2
  have h₃ := (region_6 before_26862).2.2
  omega

theorem deficit_second : debtBefore 633883 = debtBefore 616769 + 11612 :=
  (region_8 before_616769).2.2

theorem delta_regular {n : ℕ} (hl : 463 ≤ n) (hr : n ≤ 3000000)
    (h₁ : n < 26833 ∨ 26927 ≤ n) (h₂ : n < 616769 ∨ 633883 ≤ n) : 1 ≤ delta n := by
  rcases h₁ with h₁ | h₁
  · exact (region_3 before_463).2.1 n hl h₁
  rcases h₂ with h₂ | h₂
  · exact (region_7 before_26927).2.1 n h₁ h₂
  exact (region_9 before_633883).2.1 n h₂ (by omega)

end Fujii.FiniteRace

end

noncomputable section
namespace Fujii
open FiniteRace

private theorem start_weight {a X : ℝ} (ha : 10 ≤ a) (hX : 600 ≤ X) :
    1/2 ≤ expWeight a X 463 := by
  have hp : 0 < X := by linarith
  have hsmall : (463:ℝ)/X ≤ 4/5 := (div_le_iff₀ hp).mpr (by linarith)
  have h : (463/X)^a ≤ (1/2:ℝ) := calc
    (463/X)^a ≤ (4/5:ℝ)^a := Real.rpow_le_rpow (by positivity) hsmall (by linarith)
    _ ≤ (4/5:ℝ)^(4:ℝ) := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
    _ ≤ _ := by norm_num
  change 1/2 ≤ Real.exp (-((463:ℝ)/X)^a)
  linarith only [Real.add_one_le_exp (-((463/X)^a)),h]

private theorem tail_ratio : Real.exp (-(1/10:ℝ)) ≤ 10/11 := by
  rw [Real.exp_neg, ← one_div, show (10/11:ℝ) = 1/(1+1/10) by norm_num]
  apply one_div_le_one_div_of_le (by norm_num)
  linarith only [Real.add_one_le_exp (1/10:ℝ)]

private theorem terminal_tail {a X : ℝ} (ha : 10 ≤ a) (hl : 600 ≤ X) (hr : X ≤ 1000000)
    (k : ℕ) : expWeight a X (k+3000001) ≤ expWeight a X 3000001 * (10/11:ℝ)^k := by
  have hX : 0 < X := by linarith
  have hbase : (3:ℝ) ≤ 3000001/X := (le_div_iff₀ hX).mpr (by linarith)
  have hpow : (59049:ℝ) ≤ (3000001/X)^a := calc
    _ = (3:ℝ)^(10:ℝ) := by norm_num
    _ ≤ (3:ℝ)^a := Real.rpow_le_rpow_of_exponent_le (by norm_num) ha
    _ ≤ _ := Real.rpow_le_rpow (by norm_num) hbase (by linarith)
  have hslope : (1/10:ℝ) * (3000001:ℕ) ≤ a * ((3000001:ℕ)/X)^a := by
    have hm := mul_le_mul ha hpow (by norm_num) (by linarith : 0 ≤ a)
    norm_num only [Nat.cast_ofNat]; linarith only [hm]
  exact (expWeight_tail_le (by linarith : 1 ≤ a) hX (N:=3000001) (by decide) hslope k).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le tail_ratio k) (expWeight_pos ..).le)

private lemma upper_margin {s m w v : ℝ} (hs : s ≤ -(m+249*w)+w/(1-10/11))
    (hm : v-w-64*(45/(2*26833))-11612*(45/(2*616769)) ≤ m)
    (hv : 1/2 ≤ v) (hw : 0 ≤ w) : s < 0 := by
  rw [show w/(1-10/11) = 11*w by ring] at hs
  linarith only [hs,hm,hv,hw]

theorem expRace_of_finite_counts {a X : ℝ} (ha : 10 ≤ a) (ha' : a ≤ 45)
    (hl : 600 ≤ X) (hr : X ≤ 1000000)
    (hsmall : ∀ n < 463, 0 ≤ delta n)
    (hreg : ∀ n, 463 ≤ n → n ≤ 3000000 → (n < 26833 ∨ 26927 ≤ n) →
      (n < 616769 ∨ 633883 ≤ n) → 1 ≤ delta n)
    (hfirst : debtBefore 26927 = debtBefore 26833 + 64)
    (hsecond : debtBefore 633883 = debtBefore 616769 + 11612)
    (hend : before 3000001 = 249) : expRace a X < 0 := by
  let w := expWeight a X
  have hX : 0 < X := by linarith
  have hp : 0 ≤ a := by linarith
  have hw : ∀ n, 0 ≤ binMass w n := expWeight_bin_nonneg hp hX
  have hbin (l : ℕ) (hl' : 0 < l) (n : ℕ) (hn : l ≤ n) : binMass w n ≤ 45/(2*l) := by
    have hlr : (0:ℝ) < l := by exact_mod_cast hl'
    have hnr : (l:ℝ) ≤ n := by exact_mod_cast hn
    calc
      _ ≤ a/(2*n) := expWeight_bin_le hp hX n (lt_of_lt_of_le hl' hn)
      _ ≤ a/(2*l) := div_le_div_of_nonneg_left hp (by positivity) (by linarith)
      _ ≤ _ := div_le_div_of_nonneg_right ha' (by positivity)
  have h0 := mass_segment w (l:=0) (h:=463) (d:=0) (by decide) hw
    (fun n _ hn => by exact_mod_cast hsmall n hn)
  simp only [massBefore, Finset.range_zero, Finset.sum_empty, zero_mul, add_zero] at h0
  have hstart : 0 ≤ massBefore w 463 := h0
  have hA := mass_segment w (l:=463) (h:=26833) (d:=1) (by decide) hw
    (fun n h hn => by exact_mod_cast hreg n h (by omega) (Or.inl hn) (Or.inl (by omega)))
  have hB := mass_segment_debt w (l:=26833) (h:=26927) (B:=45/(2*26833)) (by decide) hw
    (fun n hn _ => hbin 26833 (by decide) n hn)
  have hC := mass_segment w (l:=26927) (h:=616769) (d:=1) (by decide) hw
    (fun n h hn => by exact_mod_cast hreg n (by omega) (by omega) (Or.inr h) (Or.inl hn))
  have hD := mass_segment_debt w (l:=616769) (h:=633883) (B:=45/(2*616769)) (by decide) hw
    (fun n hn _ => hbin 616769 (by decide) n hn)
  have hE := mass_segment w (l:=633883) (h:=3000001) (d:=1) (by decide) hw
    (fun n h hn => by exact_mod_cast hreg n (by omega) (by omega) (Or.inr (by omega)) (Or.inr h))
  rw [hfirst, Nat.cast_add, add_sub_cancel_left] at hB
  rw [hsecond, Nat.cast_add, add_sub_cancel_left] at hD
  simp only [Nat.cast_ofNat] at hB hD
  have hm : w 463-w 3000001-64*(45/(2*26833))-11612*(45/(2*616769)) ≤ massBefore w 3000001 := by
    linarith only [hstart,hA,hB,hC,hD,hE]
  have hs := expRace_le_of_tail (by norm_num : (0:ℝ) ≤ 10/11) (by norm_num) (terminal_tail ha hl hr)
  rw [hend, Int.cast_ofNat] at hs
  exact upper_margin (m := massBefore w 3000001) (w := w 3000001) (v := w 463)
    hs hm (start_weight ha hl) (expWeight_pos ..).le

end Fujii

end

noncomputable section
namespace Fujii
open FiniteRace

theorem expRace_middle_upper {a X : ℝ} (ha : 10 ≤ a) (ha' : a ≤ 45)
    (hl : 600 ≤ X) (hr : X ≤ 1000000) : expRace a X < 0 :=
  expRace_of_finite_counts ha ha' hl hr (fun _ h => delta_nonneg_to_first (by omega))
    (fun _ hl hr h₁ h₂ => delta_regular hl hr h₁ h₂) deficit_first deficit_second before_3000001

theorem expRace_finite_scales {a X : ℝ} (ha : 10 ≤ a) (ha' : a ≤ 45)
    (hX : 0 < X) (hX' : X ≤ 1000000) : expRace a X < 0 := by
  rcases le_or_gt X 29 with h | h
  · exact (expRace_small_scale ha hX h).trans (by exact mul_neg_of_neg_of_pos (by norm_num) (Real.exp_pos _))
  rcases le_or_gt X 600 with h' | h'
  · exact expRace_middle_lower ha ha' h.le h'
  · exact expRace_middle_upper ha ha' h'.le hX'

end Fujii

end
