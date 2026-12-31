import Mathlib
import Conjectures.TriangleLogSaving.Cp01.Combinatorics

namespace Conjectures.TriangleLogSaving.Cp01

open Filter Topology
open scoped Classical

/-- Nested `Finset` of prime triples `(p, q, r)` counted by `triRegion n A1 A2 g1 g2`. -/
private noncomputable def triRegionFinset (n : ℕ) (A1 A2 : ℝ) (g1 g2 : ℝ → ℝ) : Finset (ℕ × ℕ × ℕ) :=
  ((primesIn ((n : ℝ) ^ A1) ((n : ℝ) ^ A2)).sigma fun p =>
    (primesIn ((n : ℝ) ^ (g1 (Real.log (p : ℝ) / Real.log (n : ℝ))))
              ((n : ℝ) ^ (g2 (Real.log (p : ℝ) / Real.log (n : ℝ))))).sigma fun q =>
      (Finset.range n).filter (fun r => r.Prime ∧ n ≤ 4 * (p * q * r) ∧ 2 * (p * q * r) < n)).map
    ⟨fun s => (s.1, s.2.1, s.2.2),
      fun ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩ h => by simp at h; rcases h with ⟨rfl, rfl, rfl⟩; rfl⟩

private lemma card_triRegionFinset (n : ℕ) (A1 A2 : ℝ) (g1 g2 : ℝ → ℝ) :
    ((triRegionFinset n A1 A2 g1 g2).card : ℝ) = triRegion n A1 A2 g1 g2 := by
  unfold triRegionFinset triRegion
  rw [Finset.card_map, Finset.card_sigma]
  simp only [Finset.card_sigma, Nat.cast_sum]
  rfl

private lemma mem_triRegionFinset {n : ℕ} (hn : 2 ≤ n) {A1 A2 : ℝ} {g1 g2 : ℝ → ℝ} {p q r : ℕ} :
    (p, q, r) ∈ triRegionFinset n A1 A2 g1 g2 ↔
      p.Prime ∧ (n : ℝ) ^ A1 < (p : ℝ) ∧ (p : ℝ) ≤ (n : ℝ) ^ A2 ∧
      q.Prime ∧ (n : ℝ) ^ (g1 (Real.log (p : ℝ) / Real.log (n : ℝ))) < (q : ℝ) ∧
        (q : ℝ) ≤ (n : ℝ) ^ (g2 (Real.log (p : ℝ) / Real.log (n : ℝ))) ∧
      r < n ∧ r.Prime ∧ n ≤ 4 * (p * q * r) ∧ 2 * (p * q * r) < n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  unfold triRegionFinset
  simp only [Finset.mem_map, Finset.mem_sigma, Finset.mem_filter, Finset.mem_range, Sigma.exists,
    mem_primesIn (Real.rpow_nonneg hn_pos.le _) (Real.rpow_nonneg hn_pos.le _)]
  constructor
  · rintro ⟨a, b, c, ⟨hp, hq, hr⟩, heq⟩
    cases heq
    exact ⟨hp.1, hp.2.1, hp.2.2, hq.1, hq.2.1, hq.2.2, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2⟩
  · rintro ⟨hp, hp1, hp2, hq, hq1, hq2, hr1, hr2, hr3, hr4⟩
    exact ⟨p, q, r, ⟨⟨hp, hp1, hp2⟩, ⟨hq, hq1, hq2⟩, ⟨hr1, hr2, hr3, hr4⟩⟩, rfl⟩

private lemma rpow_log_div_eq {n p : ℕ} (hn : 2 ≤ n) (hp : 1 ≤ p) :
    (n : ℝ) ^ (Real.log (p : ℝ) / Real.log (n : ℝ)) = (p : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogn : Real.log (n : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
  rw [Real.rpow_def_of_pos hn_pos, mul_div_cancel₀ _ hlogn, Real.exp_log hp_pos]

private lemma rpow_fifth_lt_iff {n p : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ^ (1 / 5 : ℝ) < (p : ℝ) ↔ n < p ^ 5 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  constructor
  · intro h
    have h5 := Real.rpow_lt_rpow (Real.rpow_nonneg hn_pos.le _) h (by norm_num : (0 : ℝ) < 5)
    rw [← Real.rpow_mul hn_pos.le, show (1 / 5 : ℝ) * 5 = 1 by norm_num, Real.rpow_one,
      show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h5
    exact_mod_cast h5
  · intro h
    have h' : (n : ℝ) < (p : ℝ) ^ (5 : ℝ) := by
      rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; exact_mod_cast h
    have h5 := Real.rpow_lt_rpow hn_pos.le h' (by norm_num : (0 : ℝ) < 1 / 5)
    rwa [← Real.rpow_mul (Nat.cast_nonneg p), show (5 : ℝ) * (1 / 5) = 1 by norm_num, Real.rpow_one] at h5

private lemma log_pert_quarter {u v : ℝ} (hu : 1 / 4 ≤ u) (hv : 1 / 4 ≤ v) :
    |Real.log u - Real.log v| ≤ 4 * |u - v| := by
  wlog hvu : v ≤ u generalizing u v
  · rw [abs_sub_comm, abs_sub_comm u v]; exact this hv hu (le_of_not_ge hvu)
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (by linarith) hvu)), abs_of_nonneg (sub_nonneg.mpr hvu),
    ← Real.log_div (by linarith) (by linarith)]
  have h1 := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < u) (by linarith : 0 < v))
  have h2 : u / v - 1 = (u - v) / v := by field_simp [(by linarith : v ≠ 0)]
  have h3 : (u - v) / v ≤ (u - v) / (1 / 4) := div_le_div_of_nonneg_left (sub_nonneg.mpr hvu) (by norm_num) hv
  linarith

private lemma S3_all_integral_gap {ε δ : ℝ} (hε : 0 < ε) (hδ_pos : 0 < δ)
    (hδ_le1 : δ ≤ 1 / 100) (hδ_le2 : δ ≤ ε / 200) :
    (∫ a in (1 / 5 : ℝ)..(1 / 3 : ℝ), (-Real.log (a / (1 - 2 * a))) / (a * (1 - a))) -
    (∫ a in (1 / 5 : ℝ)..(1 / 3 - 2 * δ),
      (Real.log ((1 / 2 - δ + -(1 / 2) * a) / (1 - a - (1 / 2 - δ + -(1 / 2) * a))) -
       Real.log ((0 + 1 * a) / (1 - a - (0 + 1 * a)))) / (a * (1 - a))) < ε / 2 := by
  let H_all : ℝ → ℝ := fun a => (-Real.log (a / (1 - 2 * a))) / (a * (1 - a))
  let H_lo : ℝ → ℝ := fun a =>
    (Real.log ((1 / 2 - δ + -(1 / 2) * a) / (1 - a - (1 / 2 - δ + -(1 / 2) * a))) -
     Real.log ((0 + 1 * a) / (1 - a - (0 + 1 * a)))) / (a * (1 - a))
  have hden : Continuous (fun a : ℝ => a * (1 - a)) := continuous_id.mul (continuous_const.sub continuous_id)
  have h12 : Continuous (fun a : ℝ => 1 - 2 * a) := continuous_const.sub (continuous_const.mul continuous_id)
  have hH_cont : ContinuousOn H_all (Set.Icc (1 / 5 : ℝ) (1 / 3 : ℝ)) := by
    refine ContinuousOn.div (ContinuousOn.neg (ContinuousOn.log (ContinuousOn.div continuousOn_id h12.continuousOn
      fun a ha => by show 1 - 2 * a ≠ 0; linarith [ha.2]) fun a ha =>
        (div_pos (by linarith [ha.1]) (by linarith [ha.2])).ne'))
      hden.continuousOn fun a ha => by show a * (1 - a) ≠ 0; exact (mul_pos (by linarith [ha.1]) (by linarith [ha.2])).ne'
  have hHlo_cont : ContinuousOn H_lo (Set.Icc (1 / 5 : ℝ) (1 / 3 - 2 * δ)) := by
    have h1 : Continuous (fun a : ℝ => 1 / 2 - δ + -(1 / 2) * a) := continuous_const.add (continuous_const.mul continuous_id)
    have h2 : Continuous (fun a : ℝ => 1 - a - (1 / 2 - δ + -(1 / 2) * a)) := (continuous_const.sub continuous_id).sub h1
    have h3 : Continuous (fun a : ℝ => 0 + 1 * a) := continuous_const.add (continuous_const.mul continuous_id)
    have h4 : Continuous (fun a : ℝ => 1 - a - (0 + 1 * a)) := (continuous_const.sub continuous_id).sub h3
    refine ContinuousOn.div (ContinuousOn.sub
      (ContinuousOn.log (ContinuousOn.div h1.continuousOn h2.continuousOn fun a ha => by
          show 1 - a - (1 / 2 - δ + -(1 / 2) * a) ≠ 0; linarith [ha.2, hδ_pos]) fun a ha =>
        (div_pos (by linarith [ha.2, hδ_le1]) (by linarith [ha.2, hδ_pos])).ne')
      (ContinuousOn.log (ContinuousOn.div h3.continuousOn h4.continuousOn fun a ha => by
          show 1 - a - (0 + 1 * a) ≠ 0; linarith [ha.2, hδ_pos]) fun a ha =>
        (div_pos (by linarith [ha.1]) (by linarith [ha.2, hδ_pos])).ne'))
      hden.continuousOn fun a ha => by show a * (1 - a) ≠ 0; exact (mul_pos (by linarith [ha.1]) (by linarith [ha.2, hδ_pos])).ne'
  have hsplit : ∫ a in (1 / 5 : ℝ)..(1 / 3 : ℝ), H_all a =
      (∫ a in (1 / 5 : ℝ)..(1 / 3 - 2 * δ), H_all a) + (∫ a in (1 / 3 - 2 * δ)..(1 / 3 : ℝ), H_all a) := by
    refine (intervalIntegral.integral_add_adjacent_intervals ?_ ?_).symm
    · exact (hH_cont.mono (by rw [Set.uIcc_of_le (by linarith)]; exact Set.Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable
    · exact (hH_cont.mono (by rw [Set.uIcc_of_le (by linarith)]; exact Set.Icc_subset_Icc (by linarith) le_rfl)).intervalIntegrable
  have htail_le : ∫ a in (1 / 3 - 2 * δ)..(1 / 3 : ℝ), H_all a ≤ 40 * δ := by
    have hpt : ∀ a ∈ Set.Icc (1 / 3 - 2 * δ) (1 / 3 : ℝ), H_all a ≤ 20 := by
      intro a ha
      have h1 : 1 / 3 ≤ a / (1 - 2 * a) := by rw [div_le_div_iff₀ (by norm_num) (by linarith [ha.2])]; linarith [ha.1, hδ_le1]
      have h2 : Real.log (1 / 3 : ℝ) ≤ Real.log (a / (1 - 2 * a)) := Real.log_le_log (by norm_num) h1
      have h3 : -Real.log (1 / 3 : ℝ) ≤ 2 := by
        rw [← Real.log_inv, inv_div, div_one]; linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
      have hden_ge : (1 / 10 : ℝ) ≤ a * (1 - a) := by nlinarith [ha.1, ha.2, hδ_le1]
      calc H_all a ≤ 2 / (a * (1 - a)) := div_le_div_of_nonneg_right (by linarith) (by linarith)
        _ ≤ 2 / (1 / 10) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden_ge
        _ = 20 := by norm_num
    have h1 := intervalIntegral.integral_mono_on (by linarith)
      (hH_cont.mono (by rw [Set.uIcc_of_le (by linarith)]; exact Set.Icc_subset_Icc (by linarith) le_rfl)).intervalIntegrable
      (intervalIntegrable_const (μ := MeasureTheory.volume)) hpt
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    linarith
  have hbody_le : (∫ a in (1 / 5 : ℝ)..(1 / 3 - 2 * δ), H_all a) -
      (∫ a in (1 / 5 : ℝ)..(1 / 3 - 2 * δ), H_lo a) ≤ 16 * δ := by
    rw [← intervalIntegral.integral_sub
      (hH_cont.mono (by rw [Set.uIcc_of_le (by linarith)]; exact Set.Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable
      (hHlo_cont.mono (by rw [Set.uIcc_of_le (by linarith)])).intervalIntegrable]
    have hpt : ∀ a ∈ Set.Icc (1 / 5 : ℝ) (1 / 3 - 2 * δ), H_all a - H_lo a ≤ 80 * δ := by
      intro a ha
      have hrew : H_all a - H_lo a = Real.log ((1 - a + 2 * δ) / (1 - a - 2 * δ)) / (a * (1 - a)) := by
        dsimp only [H_all, H_lo]
        rw [← sub_div, show (0 + 1 * a) / (1 - a - (0 + 1 * a)) = a / (1 - 2 * a) by ring]
        have hlog_inv : -Real.log ((1 / 2 - δ + -(1 / 2) * a) / (1 - a - (1 / 2 - δ + -(1 / 2) * a))) =
            Real.log ((1 - a + 2 * δ) / (1 - a - 2 * δ)) := by
          rw [← Real.log_inv, inv_div]
          have e1 : 1 - a - (1 / 2 - δ + -(1 / 2) * a) = (1 - a + 2 * δ) / 2 := by ring
          have e2 : 1 / 2 - δ + -(1 / 2) * a = (1 - a - 2 * δ) / 2 := by ring
          rw [e1, e2, div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0)]
        congr 1; linarith
      rw [hrew]
      have hd : 1 / 2 ≤ 1 - a - 2 * δ := by linarith [ha.2, hδ_le1]
      have hnum_le : Real.log ((1 - a + 2 * δ) / (1 - a - 2 * δ)) ≤ 8 * δ := by
        have h1 := Real.log_le_sub_one_of_pos (div_pos (by linarith [ha.2, hδ_pos] : 0 < 1 - a + 2 * δ) (by linarith : 0 < 1 - a - 2 * δ))
        have h2 : (1 - a + 2 * δ) / (1 - a - 2 * δ) - 1 = (4 * δ) / (1 - a - 2 * δ) := by
          field_simp [(by linarith : 1 - a - 2 * δ ≠ 0)]; ring
        have h3 : (4 * δ) / (1 - a - 2 * δ) ≤ (4 * δ) / (1 / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) hd
        linarith
      have hden_ge : (1 / 10 : ℝ) ≤ a * (1 - a) := by nlinarith [ha.1, ha.2, hδ_pos]
      calc Real.log ((1 - a + 2 * δ) / (1 - a - 2 * δ)) / (a * (1 - a))
          ≤ (8 * δ) / (a * (1 - a)) := div_le_div_of_nonneg_right hnum_le (by linarith)
        _ ≤ (8 * δ) / (1 / 10) := div_le_div_of_nonneg_left (by positivity) (by norm_num) hden_ge
        _ = 80 * δ := by ring
    have h1 := intervalIntegral.integral_mono_on (by linarith)
      ((hH_cont.mono (by rw [Set.uIcc_of_le (by linarith)]; exact Set.Icc_subset_Icc le_rfl (by linarith))).sub
       (hHlo_cont.mono (by rw [Set.uIcc_of_le (by linarith)]))).intervalIntegrable
      (intervalIntegrable_const (μ := MeasureTheory.volume)) hpt
    dsimp only [Pi.sub_apply] at h1
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    nlinarith [h1, hδ_pos]
  linarith [hsplit, htail_le, hbody_le, hδ_le2, hε]

private lemma S3_all_finset_sandwich {n : ℕ} (hn : 1024 ≤ n) {δ : ℝ} (h4lt_n : (4 : ℝ) < (n : ℝ) ^ (2 * δ)) :
    triRegionFinset n (1 / 5) (1 / 3 - 2 * δ) (fun a => 0 + 1 * a) (fun a => 1 / 2 - δ + -(1 / 2) * a) ⊆ S3_all n ∧
    S3_all n ⊆ triRegionFinset n (1 / 5) (1 / 3) (fun a => 0 + 1 * a) (fun a => 1 / 2 + -(1 / 2) * a) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  constructor
  · rintro ⟨p, q, r⟩ ht
    rw [mem_triRegionFinset (by omega)] at ht
    rcases ht with ⟨hp, hp_lo, _, hq, hq_lo, hq_hi, hr_lt, hr, h4, h2⟩
    have hpq : p < q := by
      rw [zero_add, one_mul, rpow_log_div_eq (by omega) hp.one_le] at hq_lo; exact_mod_cast hq_lo
    have hqr : q < r := by
      have hq2 : (q : ℝ) ^ 2 ≤ (n : ℝ) ^ (1 - 2 * δ - Real.log (p : ℝ) / Real.log (n : ℝ)) := by
        have hsq := pow_le_pow_left₀ (Nat.cast_nonneg q) hq_hi 2
        rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / 2 - δ + -(1 / 2) * (Real.log (p : ℝ) / Real.log (n : ℝ)))) 2,
          ← Real.rpow_mul hn_pos.le,
          show (1 / 2 - δ + -(1 / 2) * (Real.log (p : ℝ) / Real.log (n : ℝ))) * ((2 : ℕ) : ℝ) =
            1 - 2 * δ - Real.log (p : ℝ) / Real.log (n : ℝ) by push_cast; ring] at hsq
        exact hsq
      have hpq2 : (p : ℝ) * (q : ℝ) ^ 2 ≤ (n : ℝ) ^ (1 - 2 * δ) := by
        have h1 := mul_le_mul_of_nonneg_left hq2 (Nat.cast_nonneg p)
        rw [Real.rpow_sub hn_pos, rpow_log_div_eq (by omega) hp.one_le,
          mul_div_cancel₀ _ (Nat.cast_pos.mpr hp.pos).ne'] at h1
        exact h1
      have h4pq2 : (4 : ℝ) * ((p : ℝ) * (q : ℝ) ^ 2) < (n : ℝ) := by
        have hm := mul_lt_mul_of_pos_right h4lt_n (Real.rpow_pos_of_pos hn_pos (1 - 2 * δ))
        rw [← Real.rpow_add hn_pos, show 2 * δ + (1 - 2 * δ) = 1 by ring, Real.rpow_one] at hm
        nlinarith only [hpq2, hm]
      have h4pq2_nat : 4 * (p * q ^ 2) < n := by exact_mod_cast h4pq2
      have h1 : 4 * (p * q ^ 2) < 4 * (p * q * r) := lt_of_lt_of_le h4pq2_nat h4
      have h2' : (4 * p * q) * q < (4 * p * q) * r := by
        linarith only [h1, show 4 * (p * q ^ 2) = (4 * p * q) * q by ring, show 4 * (p * q * r) = (4 * p * q) * r by ring]
      exact lt_of_mul_lt_mul_left h2' (Nat.zero_le _)
    have hpqr_pos : 0 < p * q * r := Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos
    have hpqr_lt : p * q * r < n := by omega
    have hp_lt : p < n := lt_of_le_of_lt (Nat.le_of_dvd hpqr_pos ⟨q * r, by ring⟩) hpqr_lt
    have hq_lt : q < n := lt_of_le_of_lt (Nat.le_of_dvd hpqr_pos ⟨p * r, by ring⟩) hpqr_lt
    simp only [S3_all, Finset.mem_filter, Finset.mem_map, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨((p, q), r), ⟨⟨hp_lt, hq_lt⟩, hr_lt⟩, rfl⟩,
      hp, hq, hr, hpq, hqr, (rpow_fifth_lt_iff (by omega)).mp hp_lo, h4, h2⟩
  · rintro ⟨p, q, r⟩ ht
    simp only [S3_all, Finset.mem_filter, Finset.mem_map, Finset.mem_product, Finset.mem_range] at ht
    rcases ht.2 with ⟨hp, hq, hr, hpq, hqr, hp5, h4, h2⟩
    rw [mem_triRegionFinset (by omega)]
    have hp_lo : (n : ℝ) ^ (1 / 5 : ℝ) < (p : ℝ) := (rpow_fifth_lt_iff (by omega)).mpr hp5
    have hp_hi : (p : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
      have hp2 : p ^ 2 ≤ p * q := by nlinarith only [hpq, hp.pos]
      have hp3 : p ^ 3 ≤ n := by
        have : p ^ 3 ≤ p * q * r := by nlinarith only [hp2, hpq, hqr, hp.pos]
        omega
      have h' : (p : ℝ) ^ (3 : ℝ) ≤ (n : ℝ) := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; exact_mod_cast hp3
      have h3 := Real.rpow_le_rpow (by positivity) h' (by norm_num : (0 : ℝ) ≤ 1 / 3)
      rwa [← Real.rpow_mul (Nat.cast_nonneg p), show (3 : ℝ) * (1 / 3) = 1 by norm_num, Real.rpow_one] at h3
    have hq_lo : (n : ℝ) ^ (0 + 1 * (Real.log (p : ℝ) / Real.log (n : ℝ))) < (q : ℝ) := by
      rw [zero_add, one_mul, rpow_log_div_eq (by omega) hp.one_le]; exact_mod_cast hpq
    have hq_hi : (q : ℝ) ≤ (n : ℝ) ^ (1 / 2 + -(1 / 2) * (Real.log (p : ℝ) / Real.log (n : ℝ))) := by
      have hpq2 : p * q ^ 2 ≤ n := by
        have hq2 : q ^ 2 ≤ q * r := by nlinarith only [hqr, hq.pos]
        have : p * q ^ 2 ≤ p * q * r := by
          have := Nat.mul_le_mul_left p hq2
          rwa [← mul_assoc] at this
        omega
      have hpq2' : (p : ℝ) * (q : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hpq2
      have hq2_le : (q : ℝ) ^ 2 ≤ (n : ℝ) / (p : ℝ) := (le_div_iff₀ (Nat.cast_pos.mpr hp.pos)).mpr (by linarith)
      have hnp_eq : (n : ℝ) / (p : ℝ) = (n : ℝ) ^ (1 - Real.log (p : ℝ) / Real.log (n : ℝ)) := by
        rw [Real.rpow_sub hn_pos, Real.rpow_one, rpow_log_div_eq (by omega) hp.one_le]
      rw [hnp_eq] at hq2_le
      have hq2_le' : (q : ℝ) ^ ((2 : ℕ) : ℝ) ≤ (n : ℝ) ^ (1 - Real.log (p : ℝ) / Real.log (n : ℝ)) := by
        rwa [Real.rpow_natCast]
      have h2' := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg q) _) hq2_le' (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [← Real.rpow_mul (Nat.cast_nonneg q), ← Real.rpow_mul hn_pos.le,
        show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one,
        show (1 - Real.log (p : ℝ) / Real.log (n : ℝ)) * (1 / 2) =
          1 / 2 + -(1 / 2) * (Real.log (p : ℝ) / Real.log (n : ℝ)) by ring] at h2'
      exact h2'
    have hpqr_pos : 0 < p * q * r := Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos
    have hpqr_lt : p * q * r < n := by omega
    have hr_lt : r < n := lt_of_le_of_lt (Nat.le_of_dvd hpqr_pos ⟨p * q, by ring⟩) hpqr_lt
    exact ⟨hp, hp_lo, hp_hi, hq, hq_lo, hq_hi, hr_lt, hr, h4, h2⟩

/-- Limit of `(S3_all n).card / (n / (4 log n))`. -/
private lemma S3_all_tendsto :
    Tendsto (fun n : ℕ => ((S3_all n).card : ℝ) / ((n : ℝ) / (4 * Real.log (n : ℝ))))
      atTop (nhds (∫ a in (1 / 5 : ℝ)..(1 / 3 : ℝ), (-Real.log (a / (1 - 2 * a))) / (a * (1 - a)))) := by
  let H_all : ℝ → ℝ := fun a => (-Real.log (a / (1 - 2 * a))) / (a * (1 - a))
  have hhi_t := triRegion_affine_tendsto (A1 := 1 / 5) (A2 := 1 / 3) (c1 := 0) (m1 := 1) (c2 := 1 / 2) (m2 := -(1 / 2))
    (by norm_num) (by norm_num) (by norm_num)
    (fun a ha => by linarith [ha.1]) (fun a ha => by linarith [ha.2]) (fun a ha => by linarith [ha.2])
  have hint_eq : (∫ a in (1 / 5 : ℝ)..(1 / 3 : ℝ),
      (Real.log ((1 / 2 + -(1 / 2) * a) / (1 - a - (1 / 2 + -(1 / 2) * a))) -
       Real.log ((0 + 1 * a) / (1 - a - (0 + 1 * a)))) / (a * (1 - a))) =
      ∫ a in (1 / 5 : ℝ)..(1 / 3 : ℝ), H_all a := by
    refine intervalIntegral.integral_congr fun a ha => ?_
    rw [Set.uIcc_of_le (by norm_num)] at ha
    have h1 : (1 / 2 + -(1 / 2) * a) / (1 - a - (1 / 2 + -(1 / 2) * a)) = 1 := by
      rw [show 1 - a - (1 / 2 + -(1 / 2) * a) = 1 / 2 + -(1 / 2) * a by ring]
      exact div_self (by linarith [ha.2])
    have h2 : (0 + 1 * a) / (1 - a - (0 + 1 * a)) = a / (1 - 2 * a) := by ring
    dsimp only [H_all]; rw [h1, Real.log_one, zero_sub, h2]
  rw [hint_eq] at hhi_t
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := min (1 / 100) (ε / 200)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hlo_t := triRegion_affine_tendsto (A1 := 1 / 5) (A2 := 1 / 3 - 2 * δ) (c1 := 0) (m1 := 1) (c2 := 1 / 2 - δ) (m2 := -(1 / 2))
    (by norm_num) (by linarith [min_le_left (1 / 100 : ℝ) (ε / 200)]) (by linarith)
    (fun a ha => by linarith [ha.1]) (fun a ha => by linarith [ha.2]) (fun a ha => by linarith [ha.2])
  have hint_gap := S3_all_integral_gap hε hδ_pos (min_le_left _ _) (min_le_right _ _)
  have h4lt : ∀ᶠ n : ℕ in atTop, (4 : ℝ) < (n : ℝ) ^ (2 * δ) :=
    ((tendsto_rpow_atTop (by positivity : 0 < 2 * δ)).comp tendsto_natCast_atTop_atTop).eventually_gt_atTop 4
  have hall := (eventually_ge_atTop 1024).and (h4lt.and
    ((hhi_t.eventually (Metric.ball_mem_nhds _ (by positivity : 0 < ε / 2))).and
     (hlo_t.eventually (Metric.ball_mem_nhds _ (by positivity : 0 < ε / 2)))))
  rw [Filter.eventually_atTop] at hall
  obtain ⟨N0, hN0⟩ := hall
  refine ⟨N0, fun n hn => ?_⟩
  obtain ⟨hn1024, h4lt_n, hhi_n, hlo_n⟩ := hN0 n hn
  rw [Real.dist_eq, abs_lt] at hhi_n hlo_n
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hscale_pos : 0 < (n : ℝ) / (4 * Real.log (n : ℝ)) := by positivity
  obtain ⟨hsub_lo, hsub_hi⟩ := S3_all_finset_sandwich hn1024 h4lt_n
  have hle_hi : ((S3_all n).card : ℝ) / ((n : ℝ) / (4 * Real.log (n : ℝ))) ≤
      triRegion n (1 / 5) (1 / 3) (fun a => 0 + 1 * a) (fun a => 1 / 2 + -(1 / 2) * a) /
        ((n : ℝ) / (4 * Real.log (n : ℝ))) := by
    rw [← card_triRegionFinset]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub_hi)) hscale_pos.le
  have hge_lo :
      triRegion n (1 / 5) (1 / 3 - 2 * δ) (fun a => 0 + 1 * a) (fun a => 1 / 2 - δ + -(1 / 2) * a) /
        ((n : ℝ) / (4 * Real.log (n : ℝ))) ≤
      ((S3_all n).card : ℝ) / ((n : ℝ) / (4 * Real.log (n : ℝ))) := by
    rw [← card_triRegionFinset]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub_lo)) hscale_pos.le
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith only [hge_lo, hlo_n.1, hint_gap], by linarith only [hle_hi, hhi_n.2, hε]⟩

private lemma S3_extra_U1_gap {ε δ : ℝ} (hε : 0 < ε) (hδ_pos : 0 < δ)
    (hδ_le1 : δ ≤ 1 / 200) (hδ_le2 : δ ≤ ε / 2000) :
    (∫ a in (1 / 5 : ℝ)..(1 / 4 : ℝ),
      (Real.log ((1 / 3 + 0 * a) / (1 - a - (1 / 3 + 0 * a))) -
       Real.log ((1 / 2 - δ + -1 * a) / (1 - a - (1 / 2 - δ + -1 * a)))) / (a * (1 - a))) -
    (∫ a in (1 / 5 : ℝ)..(1 / 4 : ℝ),
      (Real.log (1 / (2 - 3 * a)) - Real.log (1 - 2 * a)) / (a * (1 - a))) < ε / 4 := by
  let E1 : ℝ → ℝ := fun a => (Real.log (1 / (2 - 3 * a)) - Real.log (1 - 2 * a)) / (a * (1 - a))
  have hden : Continuous (fun a : ℝ => a * (1 - a)) := continuous_id.mul (continuous_const.sub continuous_id)
  have h23 : Continuous (fun a : ℝ => 2 - 3 * a) := continuous_const.sub (continuous_const.mul continuous_id)
  have h12 : Continuous (fun a : ℝ => 1 - 2 * a) := continuous_const.sub (continuous_const.mul continuous_id)
  have hE1_cont : ContinuousOn E1 (Set.Icc (1 / 5 : ℝ) (1 / 4 : ℝ)) := by
    refine ContinuousOn.div (ContinuousOn.sub
      (ContinuousOn.log (ContinuousOn.div continuousOn_const h23.continuousOn fun a ha => by show 2 - 3 * a ≠ 0; linarith [ha.2])
        fun a ha => (div_pos zero_lt_one (by linarith [ha.2])).ne')
      (ContinuousOn.log h12.continuousOn fun a ha => by show 1 - 2 * a ≠ 0; linarith [ha.2]))
      hden.continuousOn fun a ha => by show a * (1 - a) ≠ 0; exact (mul_pos (by linarith [ha.1]) (by linarith [ha.2])).ne'
  have hc_u : ContinuousOn (fun a : ℝ =>
      (Real.log ((1 / 3 + 0 * a) / (1 - a - (1 / 3 + 0 * a))) -
       Real.log ((1 / 2 - δ + -1 * a) / (1 - a - (1 / 2 - δ + -1 * a)))) / (a * (1 - a))) (Set.Icc (1 / 5 : ℝ) (1 / 4 : ℝ)) := by
    have h1 : Continuous (fun a : ℝ => 1 / 3 + 0 * a) := continuous_const.add (continuous_const.mul continuous_id)
    have h2 : Continuous (fun a : ℝ => 1 - a - (1 / 3 + 0 * a)) := (continuous_const.sub continuous_id).sub h1
    have h3 : Continuous (fun a : ℝ => 1 / 2 - δ + -1 * a) := continuous_const.add (continuous_const.mul continuous_id)
    have h4 : Continuous (fun a : ℝ => 1 - a - (1 / 2 - δ + -1 * a)) := (continuous_const.sub continuous_id).sub h3
    refine ContinuousOn.div (ContinuousOn.sub
      (ContinuousOn.log (ContinuousOn.div h1.continuousOn h2.continuousOn fun a ha => by show 1 - a - (1 / 3 + 0 * a) ≠ 0; linarith [ha.2])
        fun a ha => (div_pos (by linarith) (by linarith [ha.2])).ne')
      (ContinuousOn.log (ContinuousOn.div h3.continuousOn h4.continuousOn fun a ha => by show 1 - a - (1 / 2 - δ + -1 * a) ≠ 0; linarith [ha.2, hδ_pos])
        fun a ha => (div_pos (by linarith [ha.2, hδ_le1]) (by linarith [ha.2, hδ_pos])).ne'))
      hden.continuousOn fun a ha => by show a * (1 - a) ≠ 0; exact (mul_pos (by linarith [ha.1]) (by linarith [ha.2])).ne'
  rw [← intervalIntegral.integral_sub (hc_u.mono (by rw [Set.uIcc_of_le (by norm_num)])).intervalIntegrable
    (hE1_cont.mono (by rw [Set.uIcc_of_le (by norm_num)])).intervalIntegrable]
  have hpt : ∀ a ∈ Set.Icc (1 / 5 : ℝ) (1 / 4 : ℝ),
      (Real.log ((1 / 3 + 0 * a) / (1 - a - (1 / 3 + 0 * a))) -
       Real.log ((1 / 2 - δ + -1 * a) / (1 - a - (1 / 2 - δ + -1 * a)))) / (a * (1 - a)) - E1 a ≤ 400 * δ := by
    intro a ha
    dsimp only [E1]
    have h1 : (1 / 3 + 0 * a) / (1 - a - (1 / 3 + 0 * a)) = 1 / (2 - 3 * a) := by
      rw [show 1 / 3 + 0 * a = (1 : ℝ) / 3 by ring, show 1 - a - (1 : ℝ) / 3 = (2 - 3 * a) / 3 by ring,
        div_div_div_cancel_right₀ (by norm_num : (3 : ℝ) ≠ 0)]
    rw [h1, ← sub_div]
    have hsub : (Real.log (1 / (2 - 3 * a)) - Real.log ((1 / 2 - δ + -1 * a) / (1 - a - (1 / 2 - δ + -1 * a)))) -
        (Real.log (1 / (2 - 3 * a)) - Real.log (1 - 2 * a)) =
        Real.log (1 - 2 * a) - Real.log ((1 / 2 - δ + -1 * a) / (1 / 2 + δ)) := by
      rw [show 1 - a - (1 / 2 - δ + -1 * a) = 1 / 2 + δ by ring]; ring
    rw [hsub]
    have hu1 : 1 / 4 ≤ 1 - 2 * a := by linarith [ha.2]
    have hv1 : 1 / 4 ≤ (1 / 2 - δ + -1 * a) / (1 / 2 + δ) := by
      rw [le_div_iff₀ (by positivity)]; linarith [ha.2, hδ_le1]
    have hdiff : |(1 - 2 * a) - (1 / 2 - δ + -1 * a) / (1 / 2 + δ)| ≤ 10 * δ := by
      have heq : (1 - 2 * a) - (1 / 2 - δ + -1 * a) / (1 / 2 + δ) = ((2 - 2 * a) * δ) / (1 / 2 + δ) := by
        field_simp [(by positivity : (1 / 2 + δ : ℝ) ≠ 0)]; ring
      rw [heq, abs_of_nonneg (div_nonneg (by nlinarith [ha.2, hδ_pos]) (by positivity)),
        div_le_iff₀ (by positivity)]; nlinarith [ha.1, ha.2, hδ_pos]
    have hlp := (le_abs_self _).trans ((log_pert_quarter hu1 hv1).trans (mul_le_mul_of_nonneg_left hdiff (by norm_num)))
    have hden_ge : (1 / 10 : ℝ) ≤ a * (1 - a) := by nlinarith [ha.1, ha.2]
    calc (Real.log (1 - 2 * a) - Real.log ((1 / 2 - δ + -1 * a) / (1 / 2 + δ))) / (a * (1 - a))
        ≤ (40 * δ) / (a * (1 - a)) := div_le_div_of_nonneg_right (by linarith) (by linarith)
      _ ≤ (40 * δ) / (1 / 10) := div_le_div_of_nonneg_left (by positivity) (by norm_num) hden_ge
      _ = 400 * δ := by ring
  have h1 := intervalIntegral.integral_mono_on (by norm_num)
    ((hc_u.mono (by rw [Set.uIcc_of_le (by norm_num)])).sub (hE1_cont.mono (by rw [Set.uIcc_of_le (by norm_num)]))).intervalIntegrable
    (intervalIntegrable_const (μ := MeasureTheory.volume)) hpt
  dsimp only [Pi.sub_apply] at h1
  rw [intervalIntegral.integral_const, smul_eq_mul] at h1
  linarith [h1, hδ_le2, hε]

private lemma S3_extra_L1_gap {ε δ : ℝ} (hε : 0 < ε) (hδ_pos : 0 < δ)
    (hδ_le1 : δ ≤ 1 / 200) (hδ_le2 : δ ≤ ε / 2000) :
    (∫ a in (1 / 5 : ℝ)..(1 / 4 : ℝ),
      (Real.log (1 / (2 - 3 * a)) - Real.log (1 - 2 * a)) / (a * (1 - a))) -
    (∫ a in (1 / 5 : ℝ)..(1 / 4 : ℝ),
      (Real.log ((1 / 3 - δ + 0 * a) / (1 - a - (1 / 3 - δ + 0 * a))) -
       Real.log ((1 / 2 + δ + -1 * a) / (1 - a - (1 / 2 + δ + -1 * a)))) / (a * (1 - a))) < ε / 8 := by
  let E1 : ℝ → ℝ := fun a => (Real.log (1 / (2 - 3 * a)) - Real.log (1 - 2 * a)) / (a * (1 - a))
  have hden : Continuous (fun a : ℝ => a * (1 - a)) := continuous_id.mul (continuous_const.sub continuous_id)
  have h23 : Continuous (fun a : ℝ => 2 - 3 * a) := continuous_const.sub (continuous_const.mul continuous_id)
  have h12 : Continuous (fun a : ℝ => 1 - 2 * a) := continuous_const.sub (continuous_const.mul continuous_id)
  have hE1_cont : ContinuousOn E1 (Set.Icc (1 / 5 : ℝ) (1 / 4 : ℝ)) := by
    refine ContinuousOn.div (ContinuousOn.sub
      (ContinuousOn.log (ContinuousOn.div continuousOn_const h23.continuousOn fun a ha => by show 2 - 3 * a ≠ 0; linarith [ha.2])
        fun a ha => (div_pos zero_lt_one (by linarith [ha.2])).ne')
      (ContinuousOn.log h12.continuousOn fun a ha => by show 1 - 2 * a ≠ 0; linarith [ha.2]))
      hden.continuousOn fun a ha => by show a * (1 - a) ≠ 0; exact (mul_pos (by linarith [ha.1]) (by linarith [ha.2])).ne'
  have hc_l : ContinuousOn (fun a : ℝ =>
      (Real.log ((1 / 3 - δ + 0 * a) / (1 - a - (1 / 3 - δ + 0 * a))) -
       Real.log ((1 / 2 + δ + -1 * a) / (1 - a - (1 / 2 + δ + -1 * a)))) / (a * (1 - a))) (Set.Icc (1 / 5 : ℝ) (1 / 4 : ℝ)) := by
    have h1 : Continuous (fun a : ℝ => 1 / 3 - δ + 0 * a) := continuous_const.add (continuous_const.mul continuous_id)
    have h2 : Continuous (fun a : ℝ => 1 - a - (1 / 3 - δ + 0 * a)) := (continuous_const.sub continuous_id).sub h1
    have h3 : Continuous (fun a : ℝ => 1 / 2 + δ + -1 * a) := continuous_const.add (continuous_const.mul continuous_id)
    have h4 : Continuous (fun a : ℝ => 1 - a - (1 / 2 + δ + -1 * a)) := (continuous_const.sub continuous_id).sub h3
    refine ContinuousOn.div (ContinuousOn.sub
      (ContinuousOn.log (ContinuousOn.div h1.continuousOn h2.continuousOn fun a ha => by show 1 - a - (1 / 3 - δ + 0 * a) ≠ 0; linarith [ha.2, hδ_pos])
        fun a ha => (div_pos (by linarith [hδ_le1]) (by linarith [ha.2, hδ_pos])).ne')
      (ContinuousOn.log (ContinuousOn.div h3.continuousOn h4.continuousOn fun a ha => by show 1 - a - (1 / 2 + δ + -1 * a) ≠ 0; linarith [ha.2, hδ_le1])
        fun a ha => (div_pos (by linarith [ha.2, hδ_pos]) (by linarith [ha.2, hδ_le1])).ne'))
      hden.continuousOn fun a ha => by show a * (1 - a) ≠ 0; exact (mul_pos (by linarith [ha.1]) (by linarith [ha.2])).ne'
  rw [← intervalIntegral.integral_sub (hE1_cont.mono (by rw [Set.uIcc_of_le (by norm_num)])).intervalIntegrable
    (hc_l.mono (by rw [Set.uIcc_of_le (by norm_num)])).intervalIntegrable]
  have hpt : ∀ a ∈ Set.Icc (1 / 5 : ℝ) (1 / 4 : ℝ),
      E1 a - (Real.log ((1 / 3 - δ + 0 * a) / (1 - a - (1 / 3 - δ + 0 * a))) -
       Real.log ((1 / 2 + δ + -1 * a) / (1 - a - (1 / 2 + δ + -1 * a)))) / (a * (1 - a)) ≤ 800 * δ := by
    intro a ha
    dsimp only [E1]; rw [← sub_div]
    have h1 : 1 / 4 ≤ 1 / (2 - 3 * a) := by rw [div_le_div_iff₀ (by norm_num) (by linarith [ha.2])]; linarith [ha.1]
    have h2 : 1 / 4 ≤ (1 / 3 - δ + 0 * a) / (1 - a - (1 / 3 - δ + 0 * a)) := by
      rw [le_div_iff₀ (by linarith [ha.2, hδ_pos])]; linarith [ha.1, ha.2, hδ_le1]
    have hd1 : |1 / (2 - 3 * a) - (1 / 3 - δ + 0 * a) / (1 - a - (1 / 3 - δ + 0 * a))| ≤ 10 * δ := by
      have hnum : 1 / (2 - 3 * a) - (1 / 3 - δ + 0 * a) / (1 - a - (1 / 3 - δ + 0 * a)) =
          (9 * (1 - a) * δ) / ((2 - 3 * a) * (2 - 3 * a + 3 * δ)) := by
        have e1 : (1 / 3 - δ + 0 * a) / (1 - a - (1 / 3 - δ + 0 * a)) = (1 - 3 * δ) / (2 - 3 * a + 3 * δ) := by
          rw [show 1 / 3 - δ + 0 * a = (1 - 3 * δ) / 3 by ring,
            show 1 - a - (1 - 3 * δ) / 3 = (2 - 3 * a + 3 * δ) / 3 by ring,
            div_div_div_cancel_right₀ (by norm_num : (3 : ℝ) ≠ 0)]
        rw [e1]; field_simp [(by linarith [ha.2] : 2 - 3 * a ≠ 0), (by linarith [ha.2, hδ_pos] : 2 - 3 * a + 3 * δ ≠ 0)]; ring
      rw [hnum, abs_of_nonneg (div_nonneg (by nlinarith [ha.2, hδ_pos]) (mul_nonneg (by linarith [ha.2]) (by linarith [ha.2, hδ_pos]))),
        div_le_iff₀ (mul_pos (by linarith [ha.2]) (by linarith [ha.2, hδ_pos]))]
      have hden1 : 1 ≤ (2 - 3 * a) * (2 - 3 * a + 3 * δ) := by nlinarith [ha.2, hδ_pos]
      nlinarith [hden1, ha.1, hδ_pos]
    have h3 : 1 / 4 ≤ 1 - 2 * a := by linarith [ha.2]
    have h4 : 1 / 4 ≤ (1 / 2 + δ + -1 * a) / (1 - a - (1 / 2 + δ + -1 * a)) := by
      rw [le_div_iff₀ (by linarith [hδ_le1])]; linarith [ha.2, hδ_le1]
    have hd2 : |(1 / 2 + δ + -1 * a) / (1 - a - (1 / 2 + δ + -1 * a)) - (1 - 2 * a)| ≤ 10 * δ := by
      have hnum : (1 / 2 + δ + -1 * a) / (1 - a - (1 / 2 + δ + -1 * a)) - (1 - 2 * a) =
          (4 * (1 - a) * δ) / (1 - 2 * δ) := by
        have e1 : (1 / 2 + δ + -1 * a) / (1 - a - (1 / 2 + δ + -1 * a)) = (1 + 2 * δ - 2 * a) / (1 - 2 * δ) := by
          rw [show 1 / 2 + δ + -1 * a = (1 + 2 * δ - 2 * a) / 2 by ring,
            show 1 - a - (1 + 2 * δ - 2 * a) / 2 = (1 - 2 * δ) / 2 by ring,
            div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0)]
        rw [e1]; field_simp [(by linarith [hδ_le1] : 1 - 2 * δ ≠ 0)]; ring
      rw [hnum, abs_of_nonneg (div_nonneg (by nlinarith [ha.2, hδ_pos]) (by linarith [hδ_le1])),
        div_le_iff₀ (by linarith [hδ_le1])]
      nlinarith [ha.1, ha.2, hδ_pos, hδ_le1]
    have hl1 := (le_abs_self _).trans ((log_pert_quarter h1 h2).trans (mul_le_mul_of_nonneg_left hd1 (by norm_num)))
    have hl2 := (le_abs_self _).trans ((log_pert_quarter h4 h3).trans (mul_le_mul_of_nonneg_left hd2 (by norm_num)))
    have hden_ge : (1 / 10 : ℝ) ≤ a * (1 - a) := by nlinarith [ha.1, ha.2]
    calc ((Real.log (1 / (2 - 3 * a)) - Real.log (1 - 2 * a)) -
          (Real.log ((1 / 3 - δ + 0 * a) / (1 - a - (1 / 3 - δ + 0 * a))) -
           Real.log ((1 / 2 + δ + -1 * a) / (1 - a - (1 / 2 + δ + -1 * a))))) / (a * (1 - a))
        ≤ (80 * δ) / (a * (1 - a)) := div_le_div_of_nonneg_right (by linarith) (by linarith)
      _ ≤ (80 * δ) / (1 / 10) := div_le_div_of_nonneg_left (by positivity) (by norm_num) hden_ge
      _ = 800 * δ := by ring
  have h1 := intervalIntegral.integral_mono_on (by norm_num)
    ((hE1_cont.mono (by rw [Set.uIcc_of_le (by norm_num)])).sub (hc_l.mono (by rw [Set.uIcc_of_le (by norm_num)]))).intervalIntegrable
    (intervalIntegrable_const (μ := MeasureTheory.volume)) hpt
  dsimp only [Pi.sub_apply] at h1
  rw [intervalIntegral.integral_const, smul_eq_mul] at h1
  linarith [h1, hδ_le2, hε]

private lemma S3_extra_L2_gap {ε δ : ℝ} (hε : 0 < ε) (hδ_pos : 0 < δ)
    (hδ_le1 : δ ≤ 1 / 200) (hδ_le2 : δ ≤ ε / 2000) :
    (∫ a in (1 / 4 : ℝ)..(1 / 3 : ℝ),
      (Real.log (1 / (2 - 3 * a)) - Real.log (a / (1 - 2 * a))) / (a * (1 - a))) -
    (∫ a in (1 / 4 + δ)..(1 / 3 - 2 * δ),
      (Real.log ((1 / 3 - δ + 0 * a) / (1 - a - (1 / 3 - δ + 0 * a))) -
       Real.log ((0 + 1 * a) / (1 - a - (0 + 1 * a)))) / (a * (1 - a))) < ε / 8 := by
  let E2 : ℝ → ℝ := fun a => (Real.log (1 / (2 - 3 * a)) - Real.log (a / (1 - 2 * a))) / (a * (1 - a))
  have hden : Continuous (fun a : ℝ => a * (1 - a)) := continuous_id.mul (continuous_const.sub continuous_id)
  have h23 : Continuous (fun a : ℝ => 2 - 3 * a) := continuous_const.sub (continuous_const.mul continuous_id)
  have h12 : Continuous (fun a : ℝ => 1 - 2 * a) := continuous_const.sub (continuous_const.mul continuous_id)
  have hE2_cont : ContinuousOn E2 (Set.Icc (1 / 4 : ℝ) (1 / 3 : ℝ)) := by
    refine ContinuousOn.div (ContinuousOn.sub
      (ContinuousOn.log (ContinuousOn.div continuousOn_const h23.continuousOn fun a ha => by show 2 - 3 * a ≠ 0; linarith [ha.2])
        fun a ha => (div_pos zero_lt_one (by linarith [ha.2])).ne')
      (ContinuousOn.log (ContinuousOn.div continuousOn_id h12.continuousOn fun a ha => by show 1 - 2 * a ≠ 0; linarith [ha.2])
        fun a ha => (div_pos (by linarith [ha.1]) (by linarith [ha.2])).ne'))
      hden.continuousOn fun a ha => by show a * (1 - a) ≠ 0; exact (mul_pos (by linarith [ha.1]) (by linarith [ha.2])).ne'
  have hsplit1 : ∫ a in (1 / 4 : ℝ)..(1 / 3 : ℝ), E2 a =
      (∫ a in (1 / 4 : ℝ)..(1 / 4 + δ), E2 a) + (∫ a in (1 / 4 + δ)..(1 / 3 - 2 * δ), E2 a) +
      (∫ a in (1 / 3 - 2 * δ)..(1 / 3 : ℝ), E2 a) := by
    have ha1 := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (hE2_cont.mono (by rw [Set.uIcc_of_le (by linarith : (1 / 4 : ℝ) ≤ 1 / 4 + δ)]; exact Set.Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable
      (hE2_cont.mono (by rw [Set.uIcc_of_le (by linarith : 1 / 4 + δ ≤ 1 / 3 - 2 * δ)]; exact Set.Icc_subset_Icc (by linarith) (by linarith))).intervalIntegrable
    have ha2 := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (hE2_cont.mono (by rw [Set.uIcc_of_le (by linarith : (1 / 4 : ℝ) ≤ 1 / 3 - 2 * δ)]; exact Set.Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable
      (hE2_cont.mono (by rw [Set.uIcc_of_le (by linarith : 1 / 3 - 2 * δ ≤ (1 / 3 : ℝ))]; exact Set.Icc_subset_Icc (by linarith) le_rfl)).intervalIntegrable
    linarith
  have hE2_le20 : ∀ a ∈ Set.Icc (1 / 4 : ℝ) (1 / 3 : ℝ), E2 a ≤ 20 := by
    intro a ha; dsimp only [E2]
    have h1 : Real.log (1 / (2 - 3 * a)) ≤ 0 :=
      Real.log_nonpos (div_nonneg zero_le_one (by linarith [ha.2])) (by rw [div_le_one (by linarith [ha.2])]; linarith [ha.2])
    have h2 : 1 / 2 ≤ a / (1 - 2 * a) := by rw [div_le_div_iff₀ (by norm_num) (by linarith [ha.2])]; linarith [ha.1]
    have h3 : -Real.log (a / (1 - 2 * a)) ≤ 2 := by
      have := Real.log_le_log (by norm_num) h2
      have h4 : -Real.log (1 / 2 : ℝ) ≤ 2 := by
        rw [← Real.log_inv, inv_div, div_one]; linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hden_ge : (1 / 10 : ℝ) ≤ a * (1 - a) := by nlinarith [ha.1, ha.2]
    calc (Real.log (1 / (2 - 3 * a)) - Real.log (a / (1 - 2 * a))) / (a * (1 - a))
        ≤ 2 / (a * (1 - a)) := div_le_div_of_nonneg_right (by linarith) (by linarith)
      _ ≤ 2 / (1 / 10) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden_ge
      _ = 20 := by norm_num
  have htail1 : ∫ a in (1 / 4 : ℝ)..(1 / 4 + δ), E2 a ≤ 20 * δ := by
    have h1 := intervalIntegral.integral_mono_on (by linarith : (1 / 4 : ℝ) ≤ 1 / 4 + δ)
      (hE2_cont.mono (by rw [Set.uIcc_of_le (by linarith : (1 / 4 : ℝ) ≤ 1 / 4 + δ)]; exact Set.Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable
      (intervalIntegrable_const (μ := MeasureTheory.volume)) fun a ha => hE2_le20 a ⟨ha.1, by linarith [ha.2, hδ_le1]⟩
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1; linarith
  have htail2 : ∫ a in (1 / 3 - 2 * δ)..(1 / 3 : ℝ), E2 a ≤ 40 * δ := by
    have h1 := intervalIntegral.integral_mono_on (by linarith : 1 / 3 - 2 * δ ≤ (1 / 3 : ℝ))
      (hE2_cont.mono (by rw [Set.uIcc_of_le (by linarith : 1 / 3 - 2 * δ ≤ (1 / 3 : ℝ))]; exact Set.Icc_subset_Icc (by linarith) le_rfl)).intervalIntegrable
      (intervalIntegrable_const (μ := MeasureTheory.volume)) fun a ha => hE2_le20 a ⟨by linarith [ha.1, hδ_le1], ha.2⟩
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1; linarith
  have hc_l2 : ContinuousOn (fun a : ℝ =>
      (Real.log ((1 / 3 - δ + 0 * a) / (1 - a - (1 / 3 - δ + 0 * a))) -
       Real.log ((0 + 1 * a) / (1 - a - (0 + 1 * a)))) / (a * (1 - a))) (Set.Icc (1 / 4 + δ) (1 / 3 - 2 * δ)) := by
    have h1 : Continuous (fun a : ℝ => 1 / 3 - δ + 0 * a) := continuous_const.add (continuous_const.mul continuous_id)
    have h2 : Continuous (fun a : ℝ => 1 - a - (1 / 3 - δ + 0 * a)) := (continuous_const.sub continuous_id).sub h1
    have h3 : Continuous (fun a : ℝ => 0 + 1 * a) := continuous_const.add (continuous_const.mul continuous_id)
    have h4 : Continuous (fun a : ℝ => 1 - a - (0 + 1 * a)) := (continuous_const.sub continuous_id).sub h3
    refine ContinuousOn.div (ContinuousOn.sub
      (ContinuousOn.log (ContinuousOn.div h1.continuousOn h2.continuousOn fun a ha => by show 1 - a - (1 / 3 - δ + 0 * a) ≠ 0; linarith [ha.2, hδ_pos])
        fun a ha => (div_pos (by linarith [hδ_le1]) (by linarith [ha.2, hδ_pos])).ne')
      (ContinuousOn.log (ContinuousOn.div h3.continuousOn h4.continuousOn fun a ha => by show 1 - a - (0 + 1 * a) ≠ 0; linarith [ha.2, hδ_pos])
        fun a ha => (div_pos (by linarith [ha.1, hδ_pos]) (by linarith [ha.2, hδ_pos])).ne'))
      hden.continuousOn fun a ha => by show a * (1 - a) ≠ 0; exact (mul_pos (by linarith [ha.1, hδ_pos]) (by linarith [ha.2, hδ_pos])).ne'
  have hbody : (∫ a in (1 / 4 + δ)..(1 / 3 - 2 * δ), E2 a) -
      (∫ a in (1 / 4 + δ)..(1 / 3 - 2 * δ),
        (Real.log ((1 / 3 - δ + 0 * a) / (1 - a - (1 / 3 - δ + 0 * a))) -
         Real.log ((0 + 1 * a) / (1 - a - (0 + 1 * a)))) / (a * (1 - a))) ≤ 40 * δ := by
    rw [← intervalIntegral.integral_sub
      (hE2_cont.mono (by rw [Set.uIcc_of_le (by linarith)]; exact Set.Icc_subset_Icc (by linarith) (by linarith))).intervalIntegrable
      (hc_l2.mono (by rw [Set.uIcc_of_le (by linarith)])).intervalIntegrable]
    have hpt : ∀ a ∈ Set.Icc (1 / 4 + δ) (1 / 3 - 2 * δ),
        E2 a - (Real.log ((1 / 3 - δ + 0 * a) / (1 - a - (1 / 3 - δ + 0 * a))) -
         Real.log ((0 + 1 * a) / (1 - a - (0 + 1 * a)))) / (a * (1 - a)) ≤ 400 * δ := by
      intro a ha; dsimp only [E2]
      rw [← sub_div, show (0 + 1 * a) / (1 - a - (0 + 1 * a)) = a / (1 - 2 * a) by ring]
      have h1 : 1 / 4 ≤ 1 / (2 - 3 * a) := by rw [div_le_div_iff₀ (by norm_num) (by linarith [ha.2, hδ_pos])]; linarith [ha.1, hδ_pos]
      have h2 : 1 / 4 ≤ (1 / 3 - δ + 0 * a) / (1 - a - (1 / 3 - δ + 0 * a)) := by
        rw [le_div_iff₀ (by linarith [ha.2, hδ_pos])]; linarith [ha.1, ha.2, hδ_le1]
      have hd1 : |1 / (2 - 3 * a) - (1 / 3 - δ + 0 * a) / (1 - a - (1 / 3 - δ + 0 * a))| ≤ 10 * δ := by
        have hnum : 1 / (2 - 3 * a) - (1 / 3 - δ + 0 * a) / (1 - a - (1 / 3 - δ + 0 * a)) =
            (9 * (1 - a) * δ) / ((2 - 3 * a) * (2 - 3 * a + 3 * δ)) := by
          have e1 : (1 / 3 - δ + 0 * a) / (1 - a - (1 / 3 - δ + 0 * a)) = (1 - 3 * δ) / (2 - 3 * a + 3 * δ) := by
            rw [show 1 / 3 - δ + 0 * a = (1 - 3 * δ) / 3 by ring,
              show 1 - a - (1 - 3 * δ) / 3 = (2 - 3 * a + 3 * δ) / 3 by ring,
              div_div_div_cancel_right₀ (by norm_num : (3 : ℝ) ≠ 0)]
          rw [e1]; field_simp [(by linarith [ha.2, hδ_pos] : 2 - 3 * a ≠ 0), (by linarith [ha.2, hδ_pos] : 2 - 3 * a + 3 * δ ≠ 0)]; ring
        rw [hnum, abs_of_nonneg (div_nonneg (by nlinarith [ha.2, hδ_pos]) (mul_nonneg (by linarith [ha.2, hδ_pos]) (by linarith [ha.2, hδ_pos]))),
          div_le_iff₀ (mul_pos (by linarith [ha.2, hδ_pos]) (by linarith [ha.2, hδ_pos]))]
        have hden1 : 1 ≤ (2 - 3 * a) * (2 - 3 * a + 3 * δ) := by nlinarith [ha.2, hδ_pos]
        nlinarith [hden1, ha.1, hδ_pos]
      have hl1 := (le_abs_self _).trans ((log_pert_quarter h1 h2).trans (mul_le_mul_of_nonneg_left hd1 (by norm_num)))
      have hden_ge : (1 / 10 : ℝ) ≤ a * (1 - a) := by nlinarith [ha.1, ha.2, hδ_pos]
      calc ((Real.log (1 / (2 - 3 * a)) - Real.log (a / (1 - 2 * a))) -
            (Real.log ((1 / 3 - δ + 0 * a) / (1 - a - (1 / 3 - δ + 0 * a))) - Real.log (a / (1 - 2 * a)))) / (a * (1 - a))
          ≤ (40 * δ) / (a * (1 - a)) := div_le_div_of_nonneg_right (by linarith) (by linarith)
        _ ≤ (40 * δ) / (1 / 10) := div_le_div_of_nonneg_left (by positivity) (by norm_num) hden_ge
        _ = 400 * δ := by ring
    have h1 := intervalIntegral.integral_mono_on (by linarith)
      ((hE2_cont.mono (by rw [Set.uIcc_of_le (by linarith)]; exact Set.Icc_subset_Icc (by linarith) (by linarith))).sub
       (hc_l2.mono (by rw [Set.uIcc_of_le (by linarith)]))).intervalIntegrable
      (intervalIntegrable_const (μ := MeasureTheory.volume)) hpt
    dsimp only [Pi.sub_apply] at h1
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    nlinarith [h1, hδ_pos]
  linarith [hsplit1, htail1, htail2, hbody, hδ_le2, hε]

private lemma S3_extra_finset_sandwich {n : ℕ} (hn : 1024 ≤ n) {δ : ℝ} (hδ_pos : 0 < δ)
    (h4lt_n : (4 : ℝ) < (n : ℝ) ^ δ) :
    let FU1 := triRegionFinset n (1 / 5) (1 / 4) (fun a => 1 / 2 - δ + -1 * a) (fun a => 1 / 3 + 0 * a)
    let FU2 := triRegionFinset n (1 / 4) (1 / 3) (fun a => 0 + 1 * a) (fun a => 1 / 3 + 0 * a)
    let FL1 := triRegionFinset n (1 / 5) (1 / 4) (fun a => 1 / 2 + δ + -1 * a) (fun a => 1 / 3 - δ + 0 * a)
    let FL2 := triRegionFinset n (1 / 4 + δ) (1 / 3 - 2 * δ) (fun a => 0 + 1 * a) (fun a => 1 / 3 - δ + 0 * a)
    (FL1.card : ℝ) + (FL2.card : ℝ) ≤ ((S3_extra n).card : ℝ) ∧
    ((S3_extra n).card : ℝ) ≤ (FU1.card : ℝ) + (FU2.card : ℝ) := by
  intro FU1 FU2 FL1 FL2
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hq3_of_hi : ∀ {q : ℕ}, (q : ℝ) ≤ (n : ℝ) ^ (1 / 3 - δ) → 4 * q ^ 3 < n := by
    intro q hq_hi
    have hq3 : (q : ℝ) ^ 3 ≤ (n : ℝ) ^ (1 - 3 * δ) := by
      have h := pow_le_pow_left₀ (Nat.cast_nonneg q) hq_hi 3
      rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / 3 - δ)) 3, ← Real.rpow_mul hn_pos.le,
        show (1 / 3 - δ) * ((3 : ℕ) : ℝ) = 1 - 3 * δ by push_cast; ring] at h
      exact h
    have h4le : (4 : ℝ) < (n : ℝ) ^ (3 * δ) :=
      h4lt_n.trans_le (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith))
    have hm := mul_lt_mul_of_pos_right h4le (Real.rpow_pos_of_pos hn_pos (1 - 3 * δ))
    rw [← Real.rpow_add hn_pos, show 3 * δ + (1 - 3 * δ) = 1 by ring, Real.rpow_one] at hm
    exact_mod_cast (by nlinarith only [hq3, hm] : (4 : ℝ) * (q : ℝ) ^ 3 < (n : ℝ))
  have hsub_U : S3_extra n ⊆ FU1 ∪ FU2 := by
    rintro ⟨p, q, r⟩ ht
    simp only [S3_extra, S3_all, Finset.mem_filter, Finset.mem_map, Finset.mem_product, Finset.mem_range] at ht
    rcases ht with ⟨⟨_, hp, hq, hr, hpq, hqr, hp5, h4, h2⟩, hlt_pq, hq3⟩
    have hp_lo : (n : ℝ) ^ (1 / 5 : ℝ) < (p : ℝ) := (rpow_fifth_lt_iff (by omega)).mpr hp5
    have hq_hi : (q : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
      have hq3_n : q ^ 3 ≤ n := by omega
      have h' : (q : ℝ) ^ (3 : ℝ) ≤ (n : ℝ) := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; exact_mod_cast hq3_n
      have h3 := Real.rpow_le_rpow (by positivity) h' (by norm_num : (0 : ℝ) ≤ 1 / 3)
      rwa [← Real.rpow_mul (Nat.cast_nonneg q), show (3 : ℝ) * (1 / 3) = 1 by norm_num, Real.rpow_one] at h3
    have hp_hi : (p : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := (Nat.cast_le.mpr hpq.le).trans hq_hi
    have hpqr_pos : 0 < p * q * r := Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos
    have hpqr_lt : p * q * r < n := by omega
    have hr_lt : r < n := lt_of_le_of_lt (Nat.le_of_dvd hpqr_pos ⟨p * q, by ring⟩) hpqr_lt
    rw [Finset.mem_union]
    by_cases hp14 : (p : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ)
    · left; rw [mem_triRegionFinset (by omega)]
      have hq_lo : (n : ℝ) ^ (1 / 2 - δ + -1 * (Real.log (p : ℝ) / Real.log (n : ℝ))) < (q : ℝ) := by
        have h4pq2 : n < 4 * (p * q) ^ 2 := by omega
        have h4pq2' : (n : ℝ) < 4 * ((p : ℝ) * (q : ℝ)) ^ 2 := by exact_mod_cast h4pq2
        have hpq_gt : (n : ℝ) ^ (1 / 2 - δ) < (p : ℝ) * (q : ℝ) := by
          have h1 : (n : ℝ) ^ (1 - 2 * δ) < ((p : ℝ) * (q : ℝ)) ^ 2 := by
            have h4le : (4 : ℝ) < (n : ℝ) ^ (2 * δ) :=
              h4lt_n.trans_le (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith))
            have hm := mul_lt_mul_of_pos_right h4le (Real.rpow_pos_of_pos hn_pos (1 - 2 * δ))
            rw [← Real.rpow_add hn_pos, show 2 * δ + (1 - 2 * δ) = 1 by ring, Real.rpow_one] at hm
            nlinarith only [h4pq2', hm]
          have h1' : (n : ℝ) ^ (1 - 2 * δ) < ((p : ℝ) * (q : ℝ)) ^ ((2 : ℕ) : ℝ) := by rwa [Real.rpow_natCast]
          have h2' := Real.rpow_lt_rpow (Real.rpow_nonneg hn_pos.le _) h1' (by norm_num : (0 : ℝ) < 1 / 2)
          rw [← Real.rpow_mul hn_pos.le, ← Real.rpow_mul (by positivity),
            show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one,
            show (1 - 2 * δ) * (1 / 2) = 1 / 2 - δ by ring] at h2'
          exact h2'
        have hrew : (n : ℝ) ^ (1 / 2 - δ + -1 * (Real.log (p : ℝ) / Real.log (n : ℝ))) = (n : ℝ) ^ (1 / 2 - δ) / (p : ℝ) := by
          rw [show 1 / 2 - δ + -1 * (Real.log (p : ℝ) / Real.log (n : ℝ)) = (1 / 2 - δ) - Real.log (p : ℝ) / Real.log (n : ℝ) by ring,
            Real.rpow_sub hn_pos, rpow_log_div_eq (by omega) hp.one_le]
        rw [hrew, div_lt_iff₀ (Nat.cast_pos.mpr hp.pos)]; linarith
      exact ⟨hp, hp_lo, hp14, hq, hq_lo, by simpa using hq_hi, hr_lt, hr, h4, h2⟩
    · right; rw [mem_triRegionFinset (by omega)]
      have hp_gt : (n : ℝ) ^ (1 / 4 : ℝ) < (p : ℝ) := lt_of_not_ge hp14
      have hq_lo : (n : ℝ) ^ (0 + 1 * (Real.log (p : ℝ) / Real.log (n : ℝ))) < (q : ℝ) := by
        rw [zero_add, one_mul, rpow_log_div_eq (by omega) hp.one_le]; exact_mod_cast hpq
      exact ⟨hp, hp_gt, hp_hi, hq, hq_lo, by simpa using hq_hi, hr_lt, hr, h4, h2⟩
  have hdisj_L : Disjoint FL1 FL2 := by
    rw [Finset.disjoint_left]
    rintro ⟨p, q, r⟩ h1 h2
    rw [mem_triRegionFinset (by omega)] at h1 h2
    have hpow : (n : ℝ) ^ (1 / 4 : ℝ) ≤ (n : ℝ) ^ (1 / 4 + δ) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    linarith [h1.2.2.1, h2.2.1, hpow]
  have hsub_L1 : FL1 ⊆ S3_extra n := by
    rintro ⟨p, q, r⟩ ht
    rw [mem_triRegionFinset (by omega)] at ht
    rcases ht with ⟨hp, hp_lo, hp_hi, hq, hq_lo, hq_hi, hr_lt, hr, h4, h2⟩
    have hpq : p < q := by
      have ha_le : Real.log (p : ℝ) / Real.log (n : ℝ) ≤ 1 / 4 := by
        rw [div_le_iff₀ hlogn_pos]
        have := Real.log_le_log (Nat.cast_pos.mpr hp.pos) hp_hi; rwa [Real.log_rpow hn_pos] at this
      have hexp : Real.log (p : ℝ) / Real.log (n : ℝ) ≤ 1 / 2 + δ + -1 * (Real.log (p : ℝ) / Real.log (n : ℝ)) := by linarith
      have hle := Real.rpow_le_rpow_of_exponent_le hn1 hexp
      rw [rpow_log_div_eq (by omega) hp.one_le] at hle
      exact_mod_cast lt_of_le_of_lt hle hq_lo
    have hq3_lt : 4 * q ^ 3 < n := hq3_of_hi (by simpa using hq_hi)
    have hq3_le : q ^ 3 ≤ p * q * r := by omega
    have hqr : q < r := by
      have hpq2 : p * q ^ 2 < q ^ 3 := by
        have := Nat.mul_lt_mul_of_pos_right hpq (sq_pos_of_pos hq.pos)
        rwa [show q * q ^ 2 = q ^ 3 by ring] at this
      have h1 : 4 * (p * q ^ 2) < 4 * (p * q * r) := by omega
      have h2' : (4 * p * q) * q < (4 * p * q) * r := by
        linarith only [h1, show 4 * (p * q ^ 2) = (4 * p * q) * q by ring, show 4 * (p * q * r) = (4 * p * q) * r by ring]
      exact lt_of_mul_lt_mul_left h2' (Nat.zero_le _)
    have hlt_pq : p * q * r < (p * q) ^ 2 := by
      have hpq_gt : (n : ℝ) ^ (1 / 2 + δ) < (p : ℝ) * (q : ℝ) := by
        have hrew : (n : ℝ) ^ (1 / 2 + δ + -1 * (Real.log (p : ℝ) / Real.log (n : ℝ))) = (n : ℝ) ^ (1 / 2 + δ) / (p : ℝ) := by
          rw [show 1 / 2 + δ + -1 * (Real.log (p : ℝ) / Real.log (n : ℝ)) = (1 / 2 + δ) - Real.log (p : ℝ) / Real.log (n : ℝ) by ring,
            Real.rpow_sub hn_pos, rpow_log_div_eq (by omega) hp.one_le]
        rw [hrew, div_lt_iff₀ (Nat.cast_pos.mpr hp.pos)] at hq_lo; linarith
      have hsq : (n : ℝ) < ((p : ℝ) * (q : ℝ)) ^ 2 := by
        have h1 := pow_lt_pow_left₀ hpq_gt (Real.rpow_nonneg hn_pos.le _) (by norm_num : 2 ≠ 0)
        rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / 2 + δ)) 2, ← Real.rpow_mul hn_pos.le] at h1
        have hle : (n : ℝ) ≤ (n : ℝ) ^ ((1 / 2 + δ) * ((2 : ℕ) : ℝ)) :=
          (Real.rpow_one (n : ℝ)).symm.le.trans (Real.rpow_le_rpow_of_exponent_le hn1 (by push_cast; linarith))
        exact lt_of_le_of_lt hle h1
      have hsq_nat : n < (p * q) ^ 2 := by exact_mod_cast hsq
      omega
    have hpqr_pos : 0 < p * q * r := Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos
    have hpqr_lt : p * q * r < n := by omega
    have hp_lt : p < n := lt_of_le_of_lt (Nat.le_of_dvd hpqr_pos ⟨q * r, by ring⟩) hpqr_lt
    have hq_lt : q < n := lt_of_le_of_lt (Nat.le_of_dvd hpqr_pos ⟨p * r, by ring⟩) hpqr_lt
    simp only [S3_extra, S3_all, Finset.mem_filter, Finset.mem_map, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨⟨((p, q), r), ⟨⟨hp_lt, hq_lt⟩, hr_lt⟩, rfl⟩,
      hp, hq, hr, hpq, hqr, (rpow_fifth_lt_iff (by omega)).mp hp_lo, h4, h2⟩, hlt_pq, hq3_le⟩
  have hsub_L2 : FL2 ⊆ S3_extra n := by
    rintro ⟨p, q, r⟩ ht
    rw [mem_triRegionFinset (by omega)] at ht
    rcases ht with ⟨hp, hp_lo, _, hq, hq_lo, hq_hi, hr_lt, hr, h4, h2⟩
    have hpq : p < q := by
      rw [zero_add, one_mul, rpow_log_div_eq (by omega) hp.one_le] at hq_lo; exact_mod_cast hq_lo
    have hp5 : n < p ^ 5 := (rpow_fifth_lt_iff (by omega)).mp
      (lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)) hp_lo)
    have hq3_lt : 4 * q ^ 3 < n := hq3_of_hi (by simpa using hq_hi)
    have hq3_le : q ^ 3 ≤ p * q * r := by omega
    have hqr : q < r := by
      have hpq2 : p * q ^ 2 < q ^ 3 := by
        have := Nat.mul_lt_mul_of_pos_right hpq (sq_pos_of_pos hq.pos)
        rwa [show q * q ^ 2 = q ^ 3 by ring] at this
      have h1 : 4 * (p * q ^ 2) < 4 * (p * q * r) := by omega
      have h2' : (4 * p * q) * q < (4 * p * q) * r := by
        linarith only [h1, show 4 * (p * q ^ 2) = (4 * p * q) * q by ring, show 4 * (p * q * r) = (4 * p * q) * r by ring]
      exact lt_of_mul_lt_mul_left h2' (Nat.zero_le _)
    have hlt_pq : p * q * r < (p * q) ^ 2 := by
      have hp_gt : (n : ℝ) ^ (1 / 4 : ℝ) < (p : ℝ) :=
        lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)) hp_lo
      have hq_gt : (n : ℝ) ^ (1 / 4 : ℝ) < (q : ℝ) := hp_gt.trans (Nat.cast_lt.mpr hpq)
      have hpq_gt : (n : ℝ) ^ (1 / 2 : ℝ) < (p : ℝ) * (q : ℝ) := by
        have hm := mul_lt_mul'' hp_gt hq_gt (Real.rpow_nonneg hn_pos.le _) (Real.rpow_nonneg hn_pos.le _)
        rwa [← Real.rpow_add hn_pos, show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num] at hm
      have hsq : (n : ℝ) < ((p : ℝ) * (q : ℝ)) ^ 2 := by
        have h1 := pow_lt_pow_left₀ hpq_gt (Real.rpow_nonneg hn_pos.le _) (by norm_num : 2 ≠ 0)
        rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hn_pos.le,
          show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one] at h1
        exact h1
      have hsq_nat : n < (p * q) ^ 2 := by exact_mod_cast hsq
      omega
    have hpqr_pos : 0 < p * q * r := Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos
    have hpqr_lt : p * q * r < n := by omega
    have hp_lt : p < n := lt_of_le_of_lt (Nat.le_of_dvd hpqr_pos ⟨q * r, by ring⟩) hpqr_lt
    have hq_lt : q < n := lt_of_le_of_lt (Nat.le_of_dvd hpqr_pos ⟨p * r, by ring⟩) hpqr_lt
    simp only [S3_extra, S3_all, Finset.mem_filter, Finset.mem_map, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨⟨((p, q), r), ⟨⟨hp_lt, hq_lt⟩, hr_lt⟩, rfl⟩,
      hp, hq, hr, hpq, hqr, hp5, h4, h2⟩, hlt_pq, hq3_le⟩
  constructor
  · have h1 := Finset.card_le_card (Finset.union_subset hsub_L1 hsub_L2)
    rw [Finset.card_union_of_disjoint hdisj_L] at h1
    exact_mod_cast h1
  · exact_mod_cast (Finset.card_le_card hsub_U).trans (Finset.card_union_le FU1 FU2)

/-- Limit of `(S3_extra n).card / (n / (4 log n))`. -/
private lemma S3_extra_tendsto :
    Tendsto (fun n : ℕ => ((S3_extra n).card : ℝ) / ((n : ℝ) / (4 * Real.log (n : ℝ))))
      atTop (nhds (
        (∫ a in (1 / 5 : ℝ)..(1 / 4 : ℝ), (Real.log (1 / (2 - 3 * a)) - Real.log (1 - 2 * a)) / (a * (1 - a))) +
        (∫ a in (1 / 4 : ℝ)..(1 / 3 : ℝ), (Real.log (1 / (2 - 3 * a)) - Real.log (a / (1 - 2 * a))) / (a * (1 - a))))) := by
  let E2 : ℝ → ℝ := fun a => (Real.log (1 / (2 - 3 * a)) - Real.log (a / (1 - 2 * a))) / (a * (1 - a))
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := min (1 / 200) (ε / 2000)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le1 : δ ≤ 1 / 200 := min_le_left _ _
  have hδ_le2 : δ ≤ ε / 2000 := min_le_right _ _
  have hU1_t := triRegion_affine_tendsto (A1 := 1 / 5) (A2 := 1 / 4) (c1 := 1 / 2 - δ) (m1 := -1) (c2 := 1 / 3) (m2 := 0)
    (by norm_num) (by norm_num) (by norm_num)
    (fun a ha => by linarith [ha.2, hδ_le1]) (fun a ha => by linarith [ha.1, hδ_pos]) (fun a ha => by linarith [ha.2])
  have hU2_t := triRegion_affine_tendsto (A1 := 1 / 4) (A2 := 1 / 3) (c1 := 0) (m1 := 1) (c2 := 1 / 3) (m2 := 0)
    (by norm_num) (by norm_num) (by norm_num)
    (fun a ha => by linarith [ha.1]) (fun a ha => by linarith [ha.2]) (fun a ha => by linarith [ha.2])
  have hL1_t := triRegion_affine_tendsto (A1 := 1 / 5) (A2 := 1 / 4) (c1 := 1 / 2 + δ) (m1 := -1) (c2 := 1 / 3 - δ) (m2 := 0)
    (by norm_num) (by norm_num) (by norm_num)
    (fun a ha => by linarith [ha.2, hδ_pos]) (fun a ha => by linarith [ha.1, hδ_le1]) (fun a ha => by linarith [ha.2, hδ_pos])
  have hL2_t := triRegion_affine_tendsto (A1 := 1 / 4 + δ) (A2 := 1 / 3 - 2 * δ) (c1 := 0) (m1 := 1) (c2 := 1 / 3 - δ) (m2 := 0)
    (by linarith) (by linarith) (by linarith)
    (fun a ha => by linarith [ha.1]) (fun a ha => by linarith [ha.2]) (fun a ha => by linarith [ha.2])
  have hU2_int_eq : (∫ a in (1 / 4 : ℝ)..(1 / 3 : ℝ),
      (Real.log ((1 / 3 + 0 * a) / (1 - a - (1 / 3 + 0 * a))) -
       Real.log ((0 + 1 * a) / (1 - a - (0 + 1 * a)))) / (a * (1 - a))) =
      ∫ a in (1 / 4 : ℝ)..(1 / 3 : ℝ), E2 a := by
    refine intervalIntegral.integral_congr fun a ha => ?_
    rw [Set.uIcc_of_le (by norm_num)] at ha
    dsimp only [E2]
    have h1 : (1 / 3 + 0 * a) / (1 - a - (1 / 3 + 0 * a)) = 1 / (2 - 3 * a) := by
      rw [show 1 / 3 + 0 * a = (1 : ℝ) / 3 by ring, show 1 - a - (1 : ℝ) / 3 = (2 - 3 * a) / 3 by ring,
        div_div_div_cancel_right₀ (by norm_num : (3 : ℝ) ≠ 0)]
    have h2 : (0 + 1 * a) / (1 - a - (0 + 1 * a)) = a / (1 - 2 * a) := by ring
    rw [h1, h2]
  rw [hU2_int_eq] at hU2_t
  have hU1_gap := S3_extra_U1_gap hε hδ_pos hδ_le1 hδ_le2
  have hL1_gap := S3_extra_L1_gap hε hδ_pos hδ_le1 hδ_le2
  have hL2_gap := S3_extra_L2_gap hε hδ_pos hδ_le1 hδ_le2
  have h4lt : ∀ᶠ n : ℕ in atTop, (4 : ℝ) < (n : ℝ) ^ δ :=
    ((tendsto_rpow_atTop hδ_pos).comp tendsto_natCast_atTop_atTop).eventually_gt_atTop 4
  have hall := (eventually_ge_atTop 1024).and (h4lt.and
    (((hU1_t.eventually (Metric.ball_mem_nhds _ (by positivity : 0 < ε / 4))).and
      (hU2_t.eventually (Metric.ball_mem_nhds _ (by positivity : 0 < ε / 4)))).and
     ((hL1_t.eventually (Metric.ball_mem_nhds _ (by positivity : 0 < ε / 4))).and
      (hL2_t.eventually (Metric.ball_mem_nhds _ (by positivity : 0 < ε / 4))))))
  rw [Filter.eventually_atTop] at hall
  obtain ⟨N0, hN0⟩ := hall
  refine ⟨N0, fun n hn => ?_⟩
  obtain ⟨hn1024, h4lt_n, ⟨hU1_n, hU2_n⟩, ⟨hL1_n, hL2_n⟩⟩ := hN0 n hn
  rw [Real.dist_eq, abs_lt] at hU1_n hU2_n hL1_n hL2_n
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hscale_pos : 0 < (n : ℝ) / (4 * Real.log (n : ℝ)) := by positivity
  obtain ⟨hcard_lo, hcard_hi⟩ := S3_extra_finset_sandwich hn1024 hδ_pos h4lt_n
  rw [card_triRegionFinset, card_triRegionFinset] at hcard_hi hcard_lo
  have hdiv_hi : ((S3_extra n).card : ℝ) / ((n : ℝ) / (4 * Real.log (n : ℝ))) ≤
      triRegion n (1 / 5) (1 / 4) (fun a => 1 / 2 - δ + -1 * a) (fun a => 1 / 3 + 0 * a) / ((n : ℝ) / (4 * Real.log (n : ℝ))) +
      triRegion n (1 / 4) (1 / 3) (fun a => 0 + 1 * a) (fun a => 1 / 3 + 0 * a) / ((n : ℝ) / (4 * Real.log (n : ℝ))) := by
    rw [← add_div]; exact div_le_div_of_nonneg_right hcard_hi hscale_pos.le
  have hdiv_lo :
      triRegion n (1 / 5) (1 / 4) (fun a => 1 / 2 + δ + -1 * a) (fun a => 1 / 3 - δ + 0 * a) / ((n : ℝ) / (4 * Real.log (n : ℝ))) +
      triRegion n (1 / 4 + δ) (1 / 3 - 2 * δ) (fun a => 0 + 1 * a) (fun a => 1 / 3 - δ + 0 * a) / ((n : ℝ) / (4 * Real.log (n : ℝ))) ≤
      ((S3_extra n).card : ℝ) / ((n : ℝ) / (4 * Real.log (n : ℝ))) := by
    rw [← add_div]; exact div_le_div_of_nonneg_right hcard_lo hscale_pos.le
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith only [hdiv_lo, hL1_n.1, hL2_n.1, hL1_gap, hL2_gap, hε],
    by linarith only [hdiv_hi, hU1_n.2, hU2_n.2, hU1_gap, hε]⟩

/-- Asymptotic limit of `cpK n`: `cpK n / (n / (4 log n)) → K_const`. -/
theorem cpK_tendsto :
    Tendsto (fun n : ℕ => (cpK n : ℝ) / ((n : ℝ) / (4 * Real.log (n : ℝ))))
      atTop (nhds K_const) := by
  have hlim_eq :
      2 * (∫ a in (1 / 5 : ℝ)..(1 / 3 : ℝ), (-Real.log (a / (1 - 2 * a))) / (a * (1 - a))) +
      2 * ((∫ a in (1 / 5 : ℝ)..(1 / 4 : ℝ), (Real.log (1 / (2 - 3 * a)) - Real.log (1 - 2 * a)) / (a * (1 - a))) +
           (∫ a in (1 / 4 : ℝ)..(1 / 3 : ℝ), (Real.log (1 / (2 - 3 * a)) - Real.log (a / (1 - 2 * a))) / (a * (1 - a)))) + 0 =
      K_const := by
    have hden : Continuous (fun a : ℝ => a * (1 - a)) := continuous_id.mul (continuous_const.sub continuous_id)
    have h12 : Continuous (fun a : ℝ => 1 - 2 * a) := continuous_const.sub (continuous_const.mul continuous_id)
    have h23 : Continuous (fun a : ℝ => 2 - 3 * a) := continuous_const.sub (continuous_const.mul continuous_id)
    have hc_all : ContinuousOn (fun a : ℝ => (-Real.log (a / (1 - 2 * a))) / (a * (1 - a))) (Set.Icc (1 / 5 : ℝ) (1 / 3 : ℝ)) := by
      refine ContinuousOn.div (ContinuousOn.neg (ContinuousOn.log (ContinuousOn.div continuousOn_id h12.continuousOn
        fun a ha => by show 1 - 2 * a ≠ 0; linarith [ha.2]) fun a ha => (div_pos (by linarith [ha.1]) (by linarith [ha.2])).ne'))
        hden.continuousOn fun a ha => by show a * (1 - a) ≠ 0; exact (mul_pos (by linarith [ha.1]) (by linarith [ha.2])).ne'
    have hc_e1 : ContinuousOn (fun a : ℝ => (Real.log (1 / (2 - 3 * a)) - Real.log (1 - 2 * a)) / (a * (1 - a))) (Set.Icc (1 / 5 : ℝ) (1 / 4 : ℝ)) := by
      refine ContinuousOn.div (ContinuousOn.sub
        (ContinuousOn.log (ContinuousOn.div continuousOn_const h23.continuousOn fun a ha => by show 2 - 3 * a ≠ 0; linarith [ha.2])
          fun a ha => (div_pos zero_lt_one (by linarith [ha.2])).ne')
        (ContinuousOn.log h12.continuousOn fun a ha => by show 1 - 2 * a ≠ 0; linarith [ha.2]))
        hden.continuousOn fun a ha => by show a * (1 - a) ≠ 0; exact (mul_pos (by linarith [ha.1]) (by linarith [ha.2])).ne'
    have hc_e2 : ContinuousOn (fun a : ℝ => (Real.log (1 / (2 - 3 * a)) - Real.log (a / (1 - 2 * a))) / (a * (1 - a))) (Set.Icc (1 / 4 : ℝ) (1 / 3 : ℝ)) := by
      refine ContinuousOn.div (ContinuousOn.sub
        (ContinuousOn.log (ContinuousOn.div continuousOn_const h23.continuousOn fun a ha => by show 2 - 3 * a ≠ 0; linarith [ha.2])
          fun a ha => (div_pos zero_lt_one (by linarith [ha.2])).ne')
        (ContinuousOn.log (ContinuousOn.div continuousOn_id h12.continuousOn fun a ha => by show 1 - 2 * a ≠ 0; linarith [ha.2])
          fun a ha => (div_pos (by linarith [ha.1]) (by linarith [ha.2])).ne'))
        hden.continuousOn fun a ha => by show a * (1 - a) ≠ 0; exact (mul_pos (by linarith [ha.1]) (by linarith [ha.2])).ne'
    have hsplit : (∫ a in (1 / 5 : ℝ)..(1 / 3 : ℝ), (-Real.log (a / (1 - 2 * a))) / (a * (1 - a))) =
        (∫ a in (1 / 5 : ℝ)..(1 / 4 : ℝ), (-Real.log (a / (1 - 2 * a))) / (a * (1 - a))) +
        (∫ a in (1 / 4 : ℝ)..(1 / 3 : ℝ), (-Real.log (a / (1 - 2 * a))) / (a * (1 - a))) := by
      refine (intervalIntegral.integral_add_adjacent_intervals ?_ ?_).symm
      · exact (hc_all.mono (by rw [Set.uIcc_of_le (by norm_num)]; exact Set.Icc_subset_Icc le_rfl (by norm_num))).intervalIntegrable
      · exact (hc_all.mono (by rw [Set.uIcc_of_le (by norm_num)]; exact Set.Icc_subset_Icc (by norm_num) le_rfl)).intervalIntegrable
    have hsum1 : (∫ a in (1 / 5 : ℝ)..(1 / 4 : ℝ), (-Real.log (a / (1 - 2 * a))) / (a * (1 - a))) +
        (∫ a in (1 / 5 : ℝ)..(1 / 4 : ℝ), (Real.log (1 / (2 - 3 * a)) - Real.log (1 - 2 * a)) / (a * (1 - a))) =
        ∫ a in (1 / 5 : ℝ)..(1 / 4 : ℝ), I1_fn a := by
      rw [← intervalIntegral.integral_add
        (hc_all.mono (by rw [Set.uIcc_of_le (by norm_num)]; exact Set.Icc_subset_Icc le_rfl (by norm_num))).intervalIntegrable
        (hc_e1.mono (by rw [Set.uIcc_of_le (by norm_num)])).intervalIntegrable]
      refine intervalIntegral.integral_congr fun a ha => ?_
      rw [Set.uIcc_of_le (by norm_num)] at ha
      dsimp only [I1_fn]
      rw [Real.log_div (by linarith [ha.1]) (by linarith [ha.2]),
        Real.log_div (by norm_num) (by linarith [ha.2]), Real.log_one]
      ring
    have hsum2 : (∫ a in (1 / 4 : ℝ)..(1 / 3 : ℝ), (-Real.log (a / (1 - 2 * a))) / (a * (1 - a))) +
        (∫ a in (1 / 4 : ℝ)..(1 / 3 : ℝ), (Real.log (1 / (2 - 3 * a)) - Real.log (a / (1 - 2 * a))) / (a * (1 - a))) =
        ∫ a in (1 / 4 : ℝ)..(1 / 3 : ℝ), I2_fn a := by
      rw [← intervalIntegral.integral_add
        (hc_all.mono (by rw [Set.uIcc_of_le (by norm_num)]; exact Set.Icc_subset_Icc (by norm_num) le_rfl)).intervalIntegrable
        (hc_e2.mono (by rw [Set.uIcc_of_le (by norm_num)])).intervalIntegrable]
      refine intervalIntegral.integral_congr fun a ha => ?_
      rw [Set.uIcc_of_le (by norm_num)] at ha
      dsimp only [I2_fn]
      rw [Real.log_div (by linarith [ha.1]) (by linarith [ha.2]),
        Real.log_div (by norm_num) (by linarith [ha.2]), Real.log_one]
      ring
    unfold K_const
    linarith [hsplit, hsum1, hsum2]
  have hcomb := ((S3_all_tendsto.const_mul 2).add (S3_extra_tendsto.const_mul 2)).add nonSquarefree_rough_tendsto_zero
  rw [hlim_eq] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop 1024] with n hn
  have hK_split : (cpK n : ℝ) =
      2 * ((S3_all n).card : ℝ) + 2 * ((S3_extra n).card : ℝ) +
      ∑ x ∈ (cpI n).filter (fun x => ¬ x.Prime ∧ n < x.minFac ^ 5 ∧ ¬ Squarefree x), (cpCost n x : ℝ) := by
    unfold cpK
    have h1 : ∑ x ∈ cpI n, cpCost n x =
        ∑ x ∈ (cpI n).filter (fun x => ¬ x.Prime ∧ n < x.minFac ^ 5), cpCost n x := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx hnot => ?_
      simp only [Finset.mem_filter] at hnot
      unfold cpCost; split_ifs with h
      · exact absurd ⟨hx, h⟩ hnot
      · rfl
    have h2 : ∑ x ∈ (cpI n).filter (fun x => ¬ x.Prime ∧ n < x.minFac ^ 5), cpCost n x =
        (∑ x ∈ (cpI n).filter (fun x => ¬ x.Prime ∧ n < x.minFac ^ 5 ∧ Squarefree x), cpCost n x) +
        (∑ x ∈ (cpI n).filter (fun x => ¬ x.Prime ∧ n < x.minFac ^ 5 ∧ ¬ Squarefree x), cpCost n x) := by
      rw [← Finset.sum_filter_add_sum_filter_not ((cpI n).filter (fun x => ¬ x.Prime ∧ n < x.minFac ^ 5)) Squarefree]
      simp only [Finset.filter_filter, and_assoc]
    rw [h1, h2, cpK_sqf_eq hn]
    push_cast; ring
  rw [hK_split]
  ring

end Conjectures.TriangleLogSaving.Cp01
