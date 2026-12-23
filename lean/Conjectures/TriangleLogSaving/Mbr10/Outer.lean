import Conjectures.TriangleLogSaving.Pc04.ZeroBlocks

/-
SPDX-License-Identifier: Apache-2.0
Proof development for Triangle Log Saving MBR10, December 2026.
Adaptations of Goldbach community proofs are identified at point of use.
Reference lsernau/abc-lean, commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16,
Apache License version 2.0. Complete attribution and license in the entry file.
-/

/-
Adapted from Goldbach community TriangleLogSaving/Pc04/ZeroBlocks.lean,
licensed under the Apache License version 2.0. We start the far range
at the square of the height, improving the term needed after summing over
frequencies. All unit-block estimates are unchanged.
-/
namespace MBR
open Conjectures.TriangleLogSaving.Pc04.ZeroBlocks
open MeasureTheory Set Filter Finset AM110Seed AnalyticNumberTheory.RiemannZeta
open scoped Topology

noncomputable section

private lemma sum_union_le_nonneg {α : Type*} [DecidableEq α] {s t : Finset α} {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s ∪ t, f x ≤ (∑ x ∈ s, f x) + ∑ x ∈ t, f x := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have hnn : 0 ≤ ∑ x ∈ s ∩ t, f x := Finset.sum_nonneg fun x _ => hf x
  linarith

set_option maxHeartbeats 3000000 in
theorem tail_est (Z : ZetaZeroEnumeration) (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T → ∀ s ∈ Set.Icc (0 : ℝ) T,
      (∑' n : ℕ, if 0 < (Z.zero n).im ∧ (Z.zero n).im ≤ T then (0 : ℝ)
          else 4 / (4 + ((Z.zero n).im - s) ^ 2)) ≤
        C * (Real.log (T + 3) / (1 + s) + Real.log (T + 3) / (1 + (T - s)) + 1 / T) := by
  obtain ⟨Cb, hCb, hblk⟩ := unitBlock_card_le Z hRH
  refine ⟨1000 * Cb + 100 * (AM110Seed.ord 0 : ℝ) + 1, by positivity, fun T hT s hs => ?_⟩
  have hs0 : 0 ≤ s := hs.1
  have hsT : s ≤ T := hs.2
  have hlogT_ge : 1 ≤ Real.log (T + 3) := by
    linarith [Real.log_three_gt_d9, Real.log_le_log (by norm_num : (0 : ℝ) < 3) (by linarith : (3 : ℝ) ≤ T + 3)]
  have hfin : ∀ F : Finset ℕ,
      ∑ n ∈ F, (if 0 < (Z.zero n).im ∧ (Z.zero n).im ≤ T then (0 : ℝ)
        else 4 / (4 + ((Z.zero n).im - s) ^ 2)) ≤
      (1000 * Cb + 100 * (AM110Seed.ord 0 : ℝ) + 1) *
        (Real.log (T + 3) / (1 + s) + Real.log (T + 3) / (1 + (T - s)) + 1 / T) := by
    intro F
    let F0 := F.filter (fun n => (Z.zero n).im = 0)
    let Fneg := F.filter (fun n => (Z.zero n).im < 0)
    let Fhi := F.filter (fun n => T < (Z.zero n).im)
    have hsplit : ∑ n ∈ F, (if 0 < (Z.zero n).im ∧ (Z.zero n).im ≤ T then (0 : ℝ)
          else 4 / (4 + ((Z.zero n).im - s) ^ 2)) ≤
        (∑ n ∈ F0, 4 / (4 + ((Z.zero n).im - s) ^ 2)) +
        (∑ n ∈ Fneg, 4 / (4 + ((Z.zero n).im - s) ^ 2)) +
        (∑ n ∈ Fhi, 4 / (4 + ((Z.zero n).im - s) ^ 2)) := by
      have hsub : F.filter (fun n => ¬ (0 < (Z.zero n).im ∧ (Z.zero n).im ≤ T)) ⊆
          (F0 ∪ Fneg) ∪ Fhi := by
        intro n hn
        obtain ⟨hnF, hnot⟩ := Finset.mem_filter.mp hn
        rw [Finset.mem_union, Finset.mem_union]
        rcases lt_trichotomy (Z.zero n).im 0 with hlt | heq | hgt
        · left; right; exact Finset.mem_filter.mpr ⟨hnF, hlt⟩
        · left; left; exact Finset.mem_filter.mpr ⟨hnF, heq⟩
        · right
          exact Finset.mem_filter.mpr ⟨hnF, lt_of_not_ge fun hle => hnot ⟨hgt, hle⟩⟩
      calc
        ∑ n ∈ F, (if 0 < (Z.zero n).im ∧ (Z.zero n).im ≤ T then (0 : ℝ)
            else 4 / (4 + ((Z.zero n).im - s) ^ 2))
          = ∑ n ∈ F.filter (fun n => ¬ (0 < (Z.zero n).im ∧ (Z.zero n).im ≤ T)),
              4 / (4 + ((Z.zero n).im - s) ^ 2) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun n _ => by split_ifs <;> rfl
        _ ≤ ∑ n ∈ (F0 ∪ Fneg) ∪ Fhi, 4 / (4 + ((Z.zero n).im - s) ^ 2) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ ≤ (∑ n ∈ F0 ∪ Fneg, 4 / (4 + ((Z.zero n).im - s) ^ 2)) +
            (∑ n ∈ Fhi, 4 / (4 + ((Z.zero n).im - s) ^ 2)) :=
            sum_union_le_nonneg (fun _ => by positivity)
        _ ≤ (∑ n ∈ F0, 4 / (4 + ((Z.zero n).im - s) ^ 2)) +
            (∑ n ∈ Fneg, 4 / (4 + ((Z.zero n).im - s) ^ 2)) +
            (∑ n ∈ Fhi, 4 / (4 + ((Z.zero n).im - s) ^ 2)) := by
            exact add_le_add (sum_union_le_nonneg (fun _ => by positivity)) le_rfl
    have hF0 : ∑ n ∈ F0, 4 / (4 + ((Z.zero n).im - s) ^ 2) ≤
        8 * (AM110Seed.ord 0 : ℝ) * (Real.log (T + 3) / (1 + s)) := by
      have hsub : F0 ⊆ (finite_num_window Z 0).toFinset.filter (fun n => (Z.zero n).im = 0) := by
        intro n hn
        have h0 := (Finset.mem_filter.mp hn).2
        exact Finset.mem_filter.mpr ⟨(finite_num_window Z 0).mem_toFinset.mpr (by simp [h0]), h0⟩
      have hpt : ∀ n ∈ F0, 4 / (4 + ((Z.zero n).im - s) ^ 2) ≤ 8 / (1 + s) := by
        intro n hn
        rw [(Finset.mem_filter.mp hn).2, zero_sub, neg_sq, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_nonneg (s - 1)]
      have hcard_f0 : (F0.card : ℝ) ≤ (AM110Seed.ord 0 : ℝ) :=
        (by exact_mod_cast Finset.card_le_card hsub :
          (F0.card : ℝ) ≤ (((finite_num_window Z 0).toFinset.filter (fun n => (Z.zero n).im = 0)).card : ℝ)).trans
          (num_zero_im_card Z hRH)
      have h8le : (8 : ℝ) / (1 + s) ≤ 8 * (Real.log (T + 3) / (1 + s)) := by
        have : 8 * (Real.log (T + 3) / (1 + s)) = (8 * Real.log (T + 3)) / (1 + s) := by ring
        rw [this]
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      calc
        ∑ n ∈ F0, 4 / (4 + ((Z.zero n).im - s) ^ 2)
          ≤ ∑ _n ∈ F0, (8 / (1 + s)) := Finset.sum_le_sum hpt
        _ = (F0.card : ℝ) * (8 / (1 + s)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (AM110Seed.ord 0 : ℝ) * (8 / (1 + s)) := mul_le_mul_of_nonneg_right hcard_f0 (by positivity)
        _ ≤ (AM110Seed.ord 0 : ℝ) * (8 * (Real.log (T + 3) / (1 + s))) :=
            mul_le_mul_of_nonneg_left h8le (Nat.cast_nonneg _)
        _ = 8 * (AM110Seed.ord 0 : ℝ) * (Real.log (T + 3) / (1 + s)) := by ring
    have hblock_sum : ∀ (u : ℝ) (M : ℕ), 0 ≤ u →
        ∑ k ∈ Finset.range M, Real.log (T + (k : ℝ) + 4) / (1 + u + (k : ℝ)) ^ 2 ≤
          4 * Real.log (T + 3) / (1 + u) + 32 / T := by
      intro u M hu
      let Kcut : ℕ := ⌈T^2⌉₊
      have hKcut_ge : T^2 ≤ (Kcut : ℝ) := Nat.le_ceil _
      have hpart : ∑ k ∈ Finset.range M, Real.log (T + (k : ℝ) + 4) / (1 + u + (k : ℝ)) ^ 2 =
          (∑ k ∈ (Finset.range M).filter (fun k => k < Kcut),
            Real.log (T + (k : ℝ) + 4) / (1 + u + (k : ℝ)) ^ 2) +
          (∑ k ∈ (Finset.range M).filter (fun k => Kcut ≤ k),
            Real.log (T + (k : ℝ) + 4) / (1 + u + (k : ℝ)) ^ 2) := by
        simpa [not_lt] using (Finset.sum_filter_add_sum_filter_not (Finset.range M) (fun k => k < Kcut)
          (fun k => Real.log (T + (k : ℝ) + 4) / (1 + u + (k : ℝ)) ^ 2)).symm
      rw [hpart]
      have hlo : ∑ k ∈ (Finset.range M).filter (fun k => k < Kcut),
            Real.log (T + (k : ℝ) + 4) / (1 + u + (k : ℝ)) ^ 2 ≤
          4 * Real.log (T + 3) / (1 + u) := by
        have hpt : ∀ k ∈ (Finset.range M).filter (fun k => k < Kcut),
            Real.log (T + (k : ℝ) + 4) / (1 + u + (k : ℝ)) ^ 2 ≤
            2 * Real.log (T + 3) * ((1 : ℝ) / (1 + u + (k : ℝ)) ^ 2) := by
          intro k hk
          have hklt : (k : ℝ) < (Kcut : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hk).2
          have hKlt : (Kcut : ℝ) < T^2 + 1 := Nat.ceil_lt_add_one (by positivity)
          have harg : T + (k : ℝ) + 4 ≤ (T + 3) ^ 2 := by nlinarith
          have hlog : Real.log (T + (k : ℝ) + 4) ≤ 2 * Real.log (T + 3) := by
            calc
              Real.log (T + (k : ℝ) + 4) ≤ Real.log ((T + 3) ^ 2) :=
                Real.log_le_log (by positivity) harg
              _ = 2 * Real.log (T + 3) := by rw [Real.log_pow]; norm_num
          rw [mul_one_div]
          exact div_le_div_of_nonneg_right hlog (by positivity)
        calc
          _ ≤ ∑ k ∈ (Finset.range M).filter (fun k => k < Kcut),
                2 * Real.log (T + 3) * ((1 : ℝ) / (1 + u + (k : ℝ)) ^ 2) :=
              Finset.sum_le_sum hpt
          _ ≤ ∑ k ∈ Finset.range M, 2 * Real.log (T + 3) * ((1 : ℝ) / (1 + u + (k : ℝ)) ^ 2) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
          _ = 2 * Real.log (T + 3) * ∑ k ∈ Finset.range M, (1 : ℝ) / (1 + u + (k : ℝ)) ^ 2 := by
              rw [Finset.mul_sum]
          _ ≤ 2 * Real.log (T + 3) * (2 / (1 + u)) :=
              mul_le_mul_of_nonneg_left (sum_inv_sq_shift_le u hu M) (by positivity)
          _ = 4 * Real.log (T + 3) / (1 + u) := by ring
      have hhi : ∑ k ∈ (Finset.range M).filter (fun k => Kcut ≤ k),
            Real.log (T + (k : ℝ) + 4) / (1 + u + (k : ℝ)) ^ 2 ≤ 32 / T := by
        let g : ℕ → ℝ := fun k => 16 / Real.sqrt (k : ℝ)
        have hsub : (Finset.range M).filter (fun k => Kcut ≤ k) ⊆ Finset.Ico Kcut (max Kcut M) := by
          intro k hk
          obtain ⟨hm, hge⟩ := Finset.mem_filter.mp hk
          exact Finset.mem_Ico.mpr ⟨hge, lt_of_lt_of_le (Finset.mem_range.mp hm) (le_max_right _ _)⟩
        have hpt : ∀ k ∈ Finset.Ico Kcut (max Kcut M),
            Real.log (T + (k : ℝ) + 4) / (1 + u + (k : ℝ)) ^ 2 ≤ g k - g (k + 1) := by
          intro k hk
          have hkge : Kcut ≤ k := (Finset.mem_Ico.mp hk).1
          have hkr : T ≤ (k : ℝ) := (show T ≤ T^2 by nlinarith).trans (hKcut_ge.trans (by exact_mod_cast hkge))
          have hlog : Real.log (T + (k : ℝ) + 4) ≤ 8 * Real.sqrt (k : ℝ) := by
            have h1 : Real.log (Real.sqrt (T + (k : ℝ) + 4)) ≤ Real.sqrt (T + (k : ℝ) + 4) - 1 :=
              Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by linarith))
            rw [Real.log_sqrt (by linarith)] at h1
            have h2 : Real.sqrt (T + (k : ℝ) + 4) ≤ 4 * Real.sqrt (k : ℝ) := by
              calc
                Real.sqrt (T + (k : ℝ) + 4) ≤ Real.sqrt (16 * (k : ℝ)) := Real.sqrt_le_sqrt (by linarith)
                _ = Real.sqrt 16 * Real.sqrt (k : ℝ) := Real.sqrt_mul (by norm_num) _
                _ = 4 * Real.sqrt (k : ℝ) := by norm_num
            linarith
          have hden : ((k : ℝ) + 1) ^ 2 ≤ (1 + u + (k : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (by linarith) 2
          have h1 : Real.log (T + (k : ℝ) + 4) / (1 + u + (k : ℝ)) ^ 2 ≤
              8 * Real.sqrt (k : ℝ) / ((k : ℝ) + 1) ^ 2 := by
            calc
              _ ≤ 8 * Real.sqrt (k : ℝ) / (1 + u + (k : ℝ)) ^ 2 :=
                div_le_div_of_nonneg_right hlog (by positivity)
              _ ≤ 8 * Real.sqrt (k : ℝ) / ((k : ℝ) + 1) ^ 2 :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) hden
          refine h1.trans ?_
          dsimp only [g]
          push_cast
          have hsqk : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr (by linarith)
          have hsqk1 : 0 < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.mpr (by linarith)
          rw [div_sub_div _ _ hsqk.ne' hsqk1.ne', div_le_div_iff₀ (by positivity) (by positivity)]
          have hdiff : 1 = (Real.sqrt ((k : ℝ) + 1) - Real.sqrt (k : ℝ)) *
              (Real.sqrt ((k : ℝ) + 1) + Real.sqrt (k : ℝ)) := by
            have : (Real.sqrt ((k : ℝ) + 1) - Real.sqrt (k : ℝ)) *
                (Real.sqrt ((k : ℝ) + 1) + Real.sqrt (k : ℝ)) =
                Real.sqrt ((k : ℝ) + 1) ^ 2 - Real.sqrt (k : ℝ) ^ 2 := by ring
            rw [this, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]; ring
          have hsum_sq : Real.sqrt ((k : ℝ) + 1) + Real.sqrt (k : ℝ) ≤ 2 * Real.sqrt ((k : ℝ) + 1) := by
            linarith [Real.sqrt_le_sqrt (by linarith : (k : ℝ) ≤ (k : ℝ) + 1)]
          have hsub_nn : 0 ≤ Real.sqrt ((k : ℝ) + 1) - Real.sqrt (k : ℝ) :=
            sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith))
          have hgap : 1 ≤ 2 * Real.sqrt ((k : ℝ) + 1) * (Real.sqrt ((k : ℝ) + 1) - Real.sqrt (k : ℝ)) := by
            nlinarith
          have hsq_sq : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) := Real.mul_self_sqrt (by linarith)
          have hsq1_sq : Real.sqrt ((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1) = (k : ℝ) + 1 :=
            Real.mul_self_sqrt (by linarith)
          have hmul : 8 * (k : ℝ) * Real.sqrt ((k : ℝ) + 1) ≤
              16 * ((k : ℝ) + 1) ^ 2 * (Real.sqrt ((k : ℝ) + 1) - Real.sqrt (k : ℝ)) := by
            have hstep1 : 8 * (k : ℝ) * Real.sqrt ((k : ℝ) + 1) ≤
                8 * ((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1) := by nlinarith
            have hstep2 : 8 * ((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1) ≤
                8 * ((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1) *
                  (2 * Real.sqrt ((k : ℝ) + 1) * (Real.sqrt ((k : ℝ) + 1) - Real.sqrt (k : ℝ))) :=
              le_mul_of_one_le_right (by positivity) hgap
            have hstep3 : 8 * ((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1) *
                  (2 * Real.sqrt ((k : ℝ) + 1) * (Real.sqrt ((k : ℝ) + 1) - Real.sqrt (k : ℝ))) =
                16 * ((k : ℝ) + 1) ^ 2 * (Real.sqrt ((k : ℝ) + 1) - Real.sqrt (k : ℝ)) := by
              calc
                _ = 16 * ((k : ℝ) + 1) * (Real.sqrt ((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1)) *
                      (Real.sqrt ((k : ℝ) + 1) - Real.sqrt (k : ℝ)) := by ring
                _ = _ := by rw [hsq1_sq]; ring
            linarith
          calc
            8 * Real.sqrt (k : ℝ) * (Real.sqrt (k : ℝ) * Real.sqrt ((k : ℝ) + 1))
              = 8 * (Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ)) * Real.sqrt ((k : ℝ) + 1) := by ring
            _ = 8 * (k : ℝ) * Real.sqrt ((k : ℝ) + 1) := by rw [hsq_sq]
            _ ≤ 16 * ((k : ℝ) + 1) ^ 2 * (Real.sqrt ((k : ℝ) + 1) - Real.sqrt (k : ℝ)) := hmul
            _ = (16 * Real.sqrt ((k : ℝ) + 1) - Real.sqrt (k : ℝ) * 16) * ((k : ℝ) + 1) ^ 2 := by ring
        have htel_eq : ∑ k ∈ Finset.Ico Kcut (max Kcut M), (g k - g (k + 1)) = g Kcut - g (max Kcut M) := by
          have h := Finset.sum_Ico_sub (fun k => -g k) (le_max_left Kcut M)
          simp only [neg_sub_neg] at h
          exact h
        calc
          _ ≤ ∑ k ∈ Finset.Ico Kcut (max Kcut M),
                Real.log (T + (k : ℝ) + 4) / (1 + u + (k : ℝ)) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ =>
                div_nonneg (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k])) (by positivity))
          _ ≤ ∑ k ∈ Finset.Ico Kcut (max Kcut M), (g k - g (k + 1)) := Finset.sum_le_sum hpt
          _ = g Kcut - g (max Kcut M) := htel_eq
          _ ≤ g Kcut := sub_le_self _ (by dsimp [g]; positivity)
          _ = 16 / Real.sqrt (Kcut : ℝ) := rfl
          _ ≤ 16 / T :=
              div_le_div_of_nonneg_left (by norm_num) (by linarith)
                (by simpa only [Real.sqrt_sq (by linarith : 0 ≤ T)] using Real.sqrt_le_sqrt hKcut_ge)
          _ ≤ 32 / T := by
              have : 0 ≤ 1 / T := by positivity
              linarith [show (16 : ℝ) / T = 16 * (1 / T) by ring,
                        show (32 : ℝ) / T = 32 * (1 / T) by ring]
      linarith
    have hFneg : ∑ n ∈ Fneg, 4 / (4 + ((Z.zero n).im - s) ^ 2) ≤
        8 * Cb * (4 * Real.log (T + 3) / (1 + s) + 32 / T) := by
      let key : ℕ → ℕ := fun n => (-⌊(Z.zero n).im⌋ - 1).toNat
      let M : ℕ := Fneg.sup key + 1
      calc
        ∑ n ∈ Fneg, 4 / (4 + ((Z.zero n).im - s) ^ 2)
          = ∑ k ∈ Finset.range M, ∑ n ∈ Fneg.filter (fun n => key n = k),
              4 / (4 + ((Z.zero n).im - s) ^ 2) :=
            (Finset.sum_fiberwise_of_maps_to (fun n hn =>
              Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := key) hn))) _).symm
        _ ≤ ∑ k ∈ Finset.range M,
              (8 * Cb) * (Real.log (T + (k : ℝ) + 4) / (1 + s + (k : ℝ)) ^ 2) := by
            refine Finset.sum_le_sum fun k _ => ?_
            have hsub : Fneg.filter (fun n => key n = k) ⊆ unitBlock Z (-((k : ℤ) + 1)) := by
              intro n hn
              obtain ⟨hn_neg, hkn⟩ := Finset.mem_filter.mp hn
              have hlt0 : (Z.zero n).im < 0 := (Finset.mem_filter.mp hn_neg).2
              have hfl : ⌊(Z.zero n).im⌋ ≤ -1 := Int.floor_le_iff.mpr (by norm_num; linarith)
              have hfl_eq : ⌊(Z.zero n).im⌋ = -((k : ℤ) + 1) := by dsimp [key] at hkn; omega
              rw [mem_unitBlock_iff]
              exact ⟨hfl_eq ▸ Int.floor_le _, hfl_eq ▸ Int.lt_floor_add_one _⟩
            have hpt : ∀ n ∈ Fneg.filter (fun n => key n = k),
                4 / (4 + ((Z.zero n).im - s) ^ 2) ≤ 8 / (1 + s + (k : ℝ)) ^ 2 := by
              intro n hn
              have hmem := (mem_unitBlock_iff Z (-((k : ℤ) + 1)) n).mp (hsub hn)
              have hym : (Z.zero n).im < -(k : ℝ) := by push_cast at hmem; linarith [hmem.2]
              have hgap : s + (k : ℝ) ≤ s - (Z.zero n).im := by linarith
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              have hsq : (s + (k : ℝ)) ^ 2 ≤ ((Z.zero n).im - s) ^ 2 := by
                have := pow_le_pow_left₀ (by positivity) hgap 2
                linarith [show (s - (Z.zero n).im) ^ 2 = ((Z.zero n).im - s) ^ 2 by ring]
              nlinarith [sq_nonneg (s + (k : ℝ) - 1)]
            have hc := (by exact_mod_cast Finset.card_le_card hsub :
                ((Fneg.filter (fun n => key n = k)).card : ℝ) ≤
                ((unitBlock Z (-((k : ℤ) + 1))).card : ℝ)).trans (hblk (-((k : ℤ) + 1)))
            have habs : |((-((k : ℤ) + 1) : ℤ) : ℝ)| = (k : ℝ) + 1 := by
              push_cast; rw [abs_neg, abs_of_pos (by positivity)]
            rw [habs] at hc
            have hlog : Real.log ((k : ℝ) + 1 + 2) ≤ Real.log (T + (k : ℝ) + 4) :=
              Real.log_le_log (by positivity) (by linarith)
            calc
              ∑ n ∈ Fneg.filter (fun n => key n = k), 4 / (4 + ((Z.zero n).im - s) ^ 2)
                ≤ ∑ _n ∈ Fneg.filter (fun n => key n = k), (8 / (1 + s + (k : ℝ)) ^ 2) :=
                  Finset.sum_le_sum hpt
              _ = ((Fneg.filter (fun n => key n = k)).card : ℝ) * (8 / (1 + s + (k : ℝ)) ^ 2) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (Cb * Real.log (T + (k : ℝ) + 4)) * (8 / (1 + s + (k : ℝ)) ^ 2) :=
                  mul_le_mul_of_nonneg_right (hc.trans (mul_le_mul_of_nonneg_left hlog hCb.le))
                    (by positivity)
              _ = (8 * Cb) * (Real.log (T + (k : ℝ) + 4) / (1 + s + (k : ℝ)) ^ 2) := by ring
        _ = (8 * Cb) * ∑ k ∈ Finset.range M, Real.log (T + (k : ℝ) + 4) / (1 + s + (k : ℝ)) ^ 2 := by
            rw [Finset.mul_sum]
        _ ≤ (8 * Cb) * (4 * Real.log (T + 3) / (1 + s) + 32 / T) :=
            mul_le_mul_of_nonneg_left (hblock_sum s M hs0) (by positivity)
    have hFhi : ∑ n ∈ Fhi, 4 / (4 + ((Z.zero n).im - s) ^ 2) ≤
        16 * Cb * (4 * Real.log (T + 3) / (1 + (T - s)) + 32 / T) := by
      let key : ℕ → ℕ := fun n => ⌊(Z.zero n).im - T⌋₊
      let M : ℕ := Fhi.sup key + 1
      calc
        ∑ n ∈ Fhi, 4 / (4 + ((Z.zero n).im - s) ^ 2)
          = ∑ k ∈ Finset.range M, ∑ n ∈ Fhi.filter (fun n => key n = k),
              4 / (4 + ((Z.zero n).im - s) ^ 2) :=
            (Finset.sum_fiberwise_of_maps_to (fun n hn =>
              Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := key) hn))) _).symm
        _ ≤ ∑ k ∈ Finset.range M,
              (16 * Cb) * (Real.log (T + (k : ℝ) + 4) / (1 + (T - s) + (k : ℝ)) ^ 2) := by
            refine Finset.sum_le_sum fun k _ => ?_
            let m1 : ℤ := ⌊T + (k : ℝ)⌋
            have hsub : Fhi.filter (fun n => key n = k) ⊆ unitBlock Z m1 ∪ unitBlock Z (m1 + 1) := by
              intro n hn
              obtain ⟨hn_hi, hkn⟩ := Finset.mem_filter.mp hn
              have hgt : T < (Z.zero n).im := (Finset.mem_filter.mp hn_hi).2
              dsimp [key] at hkn
              have hk1 : (k : ℝ) ≤ (Z.zero n).im - T := by rw [← hkn]; exact Nat.floor_le (by linarith)
              have hk2 : (Z.zero n).im - T < (k : ℝ) + 1 := by rw [← hkn]; exact Nat.lt_floor_add_one _
              have hm1_le : (m1 : ℝ) ≤ T + (k : ℝ) := Int.floor_le _
              have hm1_lt : T + (k : ℝ) < (m1 : ℝ) + 1 := Int.lt_floor_add_one _
              rw [Finset.mem_union, mem_unitBlock_iff, mem_unitBlock_iff]
              by_cases hlt : (Z.zero n).im < (m1 : ℝ) + 1
              · left; exact ⟨by linarith, hlt⟩
              · right; push_cast; exact ⟨by linarith, by linarith⟩
            have hpt : ∀ n ∈ Fhi.filter (fun n => key n = k),
                4 / (4 + ((Z.zero n).im - s) ^ 2) ≤ 8 / (1 + (T - s) + (k : ℝ)) ^ 2 := by
              intro n hn
              obtain ⟨hn_hi, hkn⟩ := Finset.mem_filter.mp hn
              have hgt : T < (Z.zero n).im := (Finset.mem_filter.mp hn_hi).2
              dsimp [key] at hkn
              have hk1 : (k : ℝ) ≤ (Z.zero n).im - T := by rw [← hkn]; exact Nat.floor_le (by linarith)
              have hgap : (T - s) + (k : ℝ) ≤ (Z.zero n).im - s := by linarith
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              have hsq : ((T - s) + (k : ℝ)) ^ 2 ≤ ((Z.zero n).im - s) ^ 2 :=
                pow_le_pow_left₀ (by linarith) hgap 2
              nlinarith [sq_nonneg ((T - s) + (k : ℝ) - 1)]
            have hm1_nn : (0 : ℝ) ≤ (m1 : ℝ) := by
              have : (0 : ℤ) ≤ m1 := Int.floor_nonneg.mpr (by positivity)
              exact_mod_cast this
            have hm1_le : (m1 : ℝ) ≤ T + (k : ℝ) := Int.floor_le _
            have hcard_u : ((unitBlock Z m1 ∪ unitBlock Z (m1 + 1)).card : ℝ) ≤
                2 * Cb * Real.log (T + (k : ℝ) + 4) := by
              have hu : ((unitBlock Z m1 ∪ unitBlock Z (m1 + 1)).card : ℝ) ≤
                  ((unitBlock Z m1).card : ℝ) + ((unitBlock Z (m1 + 1)).card : ℝ) := by
                exact_mod_cast Finset.card_union_le _ _
              have hb1 := hblk m1
              have hb2 := hblk (m1 + 1)
              have ha1 : |(m1 : ℝ)| = (m1 : ℝ) := abs_of_nonneg hm1_nn
              have ha2 : |((m1 + 1 : ℤ) : ℝ)| = (m1 : ℝ) + 1 := by
                push_cast; exact abs_of_nonneg (by linarith)
              rw [ha1] at hb1
              rw [ha2] at hb2
              have hl1 : Real.log ((m1 : ℝ) + 2) ≤ Real.log (T + (k : ℝ) + 4) :=
                Real.log_le_log (by linarith) (by linarith)
              have hl2 : Real.log ((m1 : ℝ) + 1 + 2) ≤ Real.log (T + (k : ℝ) + 4) :=
                Real.log_le_log (by linarith) (by linarith)
              nlinarith
            have hcard_flt : ((Fhi.filter (fun n => key n = k)).card : ℝ) ≤
                2 * Cb * Real.log (T + (k : ℝ) + 4) :=
              (by exact_mod_cast Finset.card_le_card hsub :
                ((Fhi.filter (fun n => key n = k)).card : ℝ) ≤
                ((unitBlock Z m1 ∪ unitBlock Z (m1 + 1)).card : ℝ)).trans hcard_u
            calc
              ∑ n ∈ Fhi.filter (fun n => key n = k), 4 / (4 + ((Z.zero n).im - s) ^ 2)
                ≤ ∑ _n ∈ Fhi.filter (fun n => key n = k), (8 / (1 + (T - s) + (k : ℝ)) ^ 2) :=
                  Finset.sum_le_sum hpt
              _ = ((Fhi.filter (fun n => key n = k)).card : ℝ) * (8 / (1 + (T - s) + (k : ℝ)) ^ 2) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (2 * Cb * Real.log (T + (k : ℝ) + 4)) * (8 / (1 + (T - s) + (k : ℝ)) ^ 2) :=
                  mul_le_mul_of_nonneg_right hcard_flt (by positivity)
              _ = (16 * Cb) * (Real.log (T + (k : ℝ) + 4) / (1 + (T - s) + (k : ℝ)) ^ 2) := by ring
        _ = (16 * Cb) * ∑ k ∈ Finset.range M,
              Real.log (T + (k : ℝ) + 4) / (1 + (T - s) + (k : ℝ)) ^ 2 := by
            rw [Finset.mul_sum]
        _ ≤ (16 * Cb) * (4 * Real.log (T + 3) / (1 + (T - s)) + 32 / T) :=
            mul_le_mul_of_nonneg_left (hblock_sum (T - s) M (by linarith)) (by positivity)
    have hnn1 : 0 ≤ Real.log (T + 3) / (1 + s) := by positivity
    have hnn2 : 0 ≤ Real.log (T + 3) / (1 + (T - s)) :=
      div_nonneg (by linarith) (by linarith)
    have hnn3 : 0 ≤ 1 / T := by positivity
    have h4a : 4 * Real.log (T + 3) / (1 + s) = 4 * (Real.log (T + 3) / (1 + s)) := by ring
    have h4b : 4 * Real.log (T + 3) / (1 + (T - s)) = 4 * (Real.log (T + 3) / (1 + (T - s))) := by ring
    have h32 : (32 : ℝ) / T = 32 * (1 / T) := by ring
    rw [h4a, h32] at hFneg
    rw [h4b, h32] at hFhi
    nlinarith
  exact Real.tsum_le_of_sum_le (fun _ => by split_ifs <;> positivity) hfin

end
end MBR
