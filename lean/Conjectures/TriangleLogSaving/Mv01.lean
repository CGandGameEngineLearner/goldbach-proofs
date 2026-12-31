import Mathlib
import Main
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.TriangleLogSaving.Mv01.Mobius
import Conjectures.TriangleLogSaving.Mv01.T3
import Conjectures.TriangleLogSaving.Mv01.Primes
import Conjectures.TriangleLogSaving.Mv01.Psum
import Conjectures.TriangleLogSaving.Mv01.Sum1

open Filter Topology Finset MeasureTheory
open scoped BigOperators Classical

namespace Mv01Main

open Mv01Sum1

private lemma inner_ap_err {Cp : ℝ} (hCp : 0 < Cp)
    (hpa : ∀ q a l u : ℕ, 1 ≤ q → Nat.Coprime a q → 2 ≤ l → l ≤ u →
      |(∑ _p ∈ (Finset.Ioc l u).filter (fun p => p.Prime ∧ p % q = a % q), (1 : ℝ)) -
        (∫ t in (l : ℝ)..(u : ℝ), 1 / Real.log t) / (q.totient : ℝ)| ≤
        Cp * Real.sqrt (u : ℝ) * (Real.log (2 * (q : ℝ) * (u : ℝ))) ^ 2)
    {n m p : ℕ} (hn : 4 ^ 12 ≤ n) (hm1 : 1 ≤ m) (hmn_r : (m : ℝ) < (n : ℝ) ^ (1 / 3 : ℝ))
    (hp : p ∈ Pall n) (logWt : Bool) :
    let g : ℝ → ℝ := if logWt then fun t => 1 / Real.log ((n : ℝ) - (p : ℝ) * t) else fun _ => 1
    let M : ℝ := if logWt then 2 / Real.log (n : ℝ) else 1
    |(∑ t ∈ Tset n p, if m ∣ n - p * t then g t else 0) -
      (if m.Coprime n then (1 : ℝ) / (m.totient : ℝ) else 0) * ∑ t ∈ Tset n p, g t| ≤
      4 * M * (Cp * Real.sqrt (upf n p : ℝ) * (Real.log (2 * (m : ℝ) * (n : ℝ))) ^ 2 + 4) +
        2 * M := by
  intro g M
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hln10 : (10 : ℝ) ≤ Real.log (n : ℝ) := Mv01Psum.log_n_ge_10 hn
  have hM_nn : 0 ≤ M := by dsimp only [M]; split_ifs <;> positivity
  have hpf := Finset.mem_filter.mp hp
  have hpr := hpf.2
  have hp_gt : ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ < p := (Finset.mem_Ioc.mp hpf.1).1
  have hp_sq : p ≤ Nat.sqrt (n / 2) := (Finset.mem_Ioc.mp hpf.1).2
  have hmp : m < p := by
    have : (m : ℝ) < (p : ℝ) := lt_of_lt_of_le hmn_r (by
      have := (Nat.floor_lt (by positivity)).mp hp_gt; exact this.le)
    exact_mod_cast this
  have h2p2 : 2 * p * p ≤ n := by
    have h1 : Nat.sqrt (n / 2) * Nat.sqrt (n / 2) ≤ n / 2 := Nat.sqrt_le (n / 2)
    have h2 : p * p ≤ n / 2 := (Nat.mul_le_mul hp_sq hp_sq).trans h1
    have h3 : 2 * (p * p) ≤ 2 * (n / 2) := Nat.mul_le_mul_left 2 h2
    have h4 : n / 2 * 2 ≤ n := Nat.div_mul_le_self n 2
    linarith
  have hl2 : 2 ≤ lpf n p := by
    have h256 : (256 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
      have : (256 : ℝ) ^ 3 ≤ (n : ℝ) := by exact_mod_cast (show 256 ^ 3 ≤ n by omega)
      have h := Real.rpow_le_rpow (by positivity) this (by norm_num : (0 : ℝ) ≤ 1 / 3)
      rw [show ((256 : ℝ) ^ 3) ^ (1 / 3 : ℝ) = 256 by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num] at h
      exact h
    have : 2 ≤ ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ := Nat.le_floor (by norm_num; linarith)
    unfold lpf; omega
  have hlu : lpf n p ≤ upf n p := by
    unfold lpf upf
    refine max_le ?_ ?_
    · exact (Nat.le_div_iff_mul_le (by have := hpr.pos; omega)).mpr (by linarith)
    · exact Nat.div_le_div_left (by omega) (by have := hpr.pos; omega)
  have hu_le_n : upf n p ≤ n := Nat.div_le_self n _
  have hpt_le : ∀ t ∈ Set.Icc (lpf n p : ℝ) (upf n p : ℝ), (n : ℝ) / 2 ≤ (n : ℝ) - (p : ℝ) * t := by
    intro t ht
    have hu_r : (p : ℝ) * (upf n p : ℝ) ≤ (n : ℝ) / 2 := by
      have h1 : upf n p * (2 * p) ≤ n := Nat.div_mul_le_self n (2 * p)
      have h1r : 2 * ((p : ℝ) * (upf n p : ℝ)) ≤ (n : ℝ) := by exact_mod_cast (by linarith : 2 * (p * upf n p) ≤ n)
      linarith
    have hp_nn : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
    have := mul_le_mul_of_nonneg_left ht.2 hp_nn
    linarith
  have hg_bd : ∀ t ∈ Set.Icc (lpf n p : ℝ) (upf n p : ℝ), 0 ≤ g t ∧ g t ≤ M := by
    intro t ht
    dsimp only [g, M]
    cases logWt
    · simp
    · simp only [↓reduceIte]
      have hlo := hpt_le t ht
      have hlog_ge : (1 / 2 : ℝ) * Real.log (n : ℝ) ≤ Real.log ((n : ℝ) - (p : ℝ) * t) := by
        have h1 : Real.log ((n : ℝ) / 2) ≤ Real.log ((n : ℝ) - (p : ℝ) * t) :=
          Real.log_le_log (by linarith) hlo
        rw [Real.log_div (by linarith) (by norm_num)] at h1
        linarith [Mv01Psum.log_two_le_one]
      refine ⟨div_nonneg zero_le_one (by linarith), ?_⟩
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
  by_cases hcn : m.Coprime n
  · simp only [ite_eq_left hcn]
    have hpm : m.Coprime p := (hpr.coprime_iff_not_dvd.mpr fun h => by
      have := Nat.le_of_dvd (by omega) h; omega).symm
    let rZ : ZMod m := (p : ZMod m)⁻¹ * (n : ZMod m)
    let r : ℕ := rZ.val
    have hrcop : r.Coprime m := by
      have hu_p : IsUnit (p : ZMod m) := (ZMod.isUnit_iff_coprime p m).mpr hpm.symm
      have hu_n : IsUnit (n : ZMod m) := (ZMod.isUnit_iff_coprime n m).mpr hcn.symm
      have hu_inv : IsUnit ((p : ZMod m)⁻¹) :=
        ⟨⟨(p : ZMod m)⁻¹, (p : ZMod m), ZMod.inv_mul_of_unit _ hu_p, ZMod.mul_inv_of_unit _ hu_p⟩, rfl⟩
      have hu_r : IsUnit rZ := hu_inv.mul hu_n
      have : NeZero m := ⟨by omega⟩
      have heq : (r : ZMod m) = rZ := ZMod.natCast_zmod_val rZ
      exact (ZMod.isUnit_iff_coprime r m).mp (heq ▸ hu_r)
    have hiff (t : ℕ) (ht : t ≤ upf n p) : m ∣ n - p * t ↔ t % m = r % m := by
      have : NeZero m := ⟨by omega⟩
      have hle : p * t ≤ n := by
        have h1 := (Nat.le_div_iff_mul_le (Nat.mul_pos (by decide : 0 < 2) hpr.pos)).mp ht; linarith only [h1]
      have hup : IsUnit (p : ZMod m) := (ZMod.isUnit_iff_coprime p m).mpr hpm.symm
      calc m ∣ n - p * t
          ↔ ((n - p * t : ℕ) : ZMod m) = 0 := (ZMod.natCast_eq_zero_iff _ _).symm
        _ ↔ (p : ZMod m) * (t : ZMod m) = (n : ZMod m) := by
            rw [Nat.cast_sub hle, sub_eq_zero, eq_comm, Nat.cast_mul]
        _ ↔ (t : ZMod m) = rZ := by
            constructor
            · intro h
              have := congrArg (fun x : ZMod m => (p : ZMod m)⁻¹ * x) h
              rwa [← mul_assoc, ZMod.inv_mul_of_unit _ hup, one_mul] at this
            · intro h
              rw [h]; dsimp only [rZ]
              rw [← mul_assoc, ZMod.mul_inv_of_unit _ hup, one_mul]
        _ ↔ (t : ZMod m) = (r : ZMod m) := by rw [ZMod.natCast_zmod_val]
        _ ↔ t % m = r % m := ZMod.natCast_eq_natCast_iff' t r m
    have hsum_m : (∑ t ∈ Tset n p, if m ∣ n - p * t then g t else 0) =
        ∑ t ∈ (Finset.Ioc (lpf n p) (upf n p)).filter (fun t => t.Prime ∧ t % m = r % m), g t := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext t; simp only [Tset, Finset.mem_filter]
      constructor
      · rintro ⟨⟨htI, htp⟩, hd⟩; exact ⟨htI, htp, (hiff t (Finset.mem_Ioc.mp htI).2).mp hd⟩
      · rintro ⟨htI, htp, hm⟩; exact ⟨⟨htI, htp⟩, (hiff t (Finset.mem_Ioc.mp htI).2).mpr hm⟩
    rw [hsum_m]
    have hlog_mono : Real.log (2 * (upf n p : ℝ)) ≤ Real.log (2 * (m : ℝ) * (n : ℝ)) :=
      Real.log_le_log (by
        have : (2 : ℝ) ≤ (upf n p : ℝ) := by exact_mod_cast (hl2.trans hlu)
        positivity)
        (calc 2 * (upf n p : ℝ) ≤ 2 * (n : ℝ) :=
              mul_le_mul_of_nonneg_left (by exact_mod_cast hu_le_n) (by norm_num)
          _ = 2 * 1 * (n : ℝ) := by ring
          _ ≤ 2 * (m : ℝ) * (n : ℝ) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (by exact_mod_cast hm1) (by norm_num)) (by positivity))
    have hlog_qm : Real.log (2 * (m : ℝ) * (upf n p : ℝ)) ≤ Real.log (2 * (m : ℝ) * (n : ℝ)) :=
      Real.log_le_log (by
        have : (2 : ℝ) ≤ (upf n p : ℝ) := by exact_mod_cast (hl2.trans hlu)
        have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
        positivity)
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hu_le_n) (by positivity))
    have hup_ge2 : (2 : ℝ) ≤ (upf n p : ℝ) := by exact_mod_cast (hl2.trans hlu)
    have hm1_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    have hlog_nn1 : 0 ≤ Real.log (2 * (upf n p : ℝ)) := Real.log_nonneg (by linarith)
    have hlog_nn2 : 0 ≤ Real.log (2 * (m : ℝ) * (upf n p : ℝ)) := Real.log_nonneg (by
      have hm := mul_le_mul hm1_r hup_ge2 (by norm_num) (by linarith only [hm1_r])
      linarith only [hm])
    have hn_half_ge2 : (2 : ℝ) ≤ (n : ℝ) / 2 := by
      have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 4 ≤ n by omega)
      linarith
    have hpair_bd (q a : ℕ) (hq : 1 ≤ q) (hcop : a.Coprime q)
        (hle_log : Real.log (2 * (q : ℝ) * (upf n p : ℝ)) ≤ Real.log (2 * (m : ℝ) * (n : ℝ)))
        (hnn_log : 0 ≤ Real.log (2 * (q : ℝ) * (upf n p : ℝ))) :
        |(∑ t ∈ (Finset.Ioc (lpf n p) (upf n p)).filter (fun t => t.Prime ∧ t % q = a % q), g t) -
          (∫ t in (lpf n p : ℝ)..(upf n p : ℝ), g t / Real.log t) / (q.totient : ℝ)| ≤
          2 * M * (Cp * Real.sqrt (upf n p : ℝ) * (Real.log (2 * (m : ℝ) * (n : ℝ))) ^ 2 + 4) := by
      have hsq : (Real.log (2 * (q : ℝ) * (upf n p : ℝ))) ^ 2 ≤
          (Real.log (2 * (m : ℝ) * (n : ℝ))) ^ 2 := pow_le_pow_left₀ hnn_log hle_log 2
      cases logWt
      · dsimp only [g, M]; simp only [Bool.false_eq_true, ↓reduceIte, one_div]
        have h := hpa q a (lpf n p) (upf n p) hq hcop hl2 hlu
        have h1 : Cp * Real.sqrt (upf n p : ℝ) * (Real.log (2 * (q : ℝ) * (upf n p : ℝ))) ^ 2 ≤
            Cp * Real.sqrt (upf n p : ℝ) * (Real.log (2 * (m : ℝ) * (n : ℝ))) ^ 2 := by gcongr
        have h' : |(∑ _t ∈ (Finset.Ioc (lpf n p) (upf n p)).filter (fun t => t.Prime ∧ t % q = a % q), (1 : ℝ)) -
            (∫ t in (lpf n p : ℝ)..(upf n p : ℝ), (Real.log t)⁻¹) / (q.totient : ℝ)| ≤
            Cp * Real.sqrt (upf n p : ℝ) * (Real.log (2 * (q : ℝ) * (upf n p : ℝ))) ^ 2 := by
          simpa [one_div] using h
        have hnn0 : 0 ≤ Cp * Real.sqrt (upf n p : ℝ) * (Real.log (2 * (m : ℝ) * (n : ℝ))) ^ 2 := by positivity
        exact h'.trans (by linarith [h1, hnn0])
      · have h := Mv01Primes.prime_ap_monotone hCp hpa hq hcop hl2 hlu hM_nn (g := g)
          (fun t ht s hs hts => by
            dsimp only [g]; simp only [↓reduceIte]
            have h1 := hpt_le t ht; have h2 := hpt_le s hs
            have hlog_s : 0 < Real.log ((n : ℝ) - (p : ℝ) * s) :=
              Real.log_pos (by linarith)
            exact one_div_le_one_div_of_le hlog_s
              (Real.log_le_log (by linarith only [h2, hn_half_ge2])
                (by linarith only [mul_le_mul_of_nonneg_left hts (Nat.cast_nonneg (α := ℝ) p)])))
          (fun t ht => (hg_bd t ht).1)
          (fun t ht => (hg_bd t ht).2)
          (fun t ht => by
            dsimp only [g]; simp only [↓reduceIte]
            have h1 := hpt_le t ht
            have hlog_ne : Real.log ((n : ℝ) - (p : ℝ) * t) ≠ 0 :=
              (Real.log_pos (by linarith)).ne'
            have hd_arg : DifferentiableAt ℝ (fun x : ℝ => (n : ℝ) - (p : ℝ) * x) t :=
              (differentiableAt_const _).sub ((differentiableAt_const _).mul differentiableAt_id)
            exact (differentiableAt_const 1).div
              (hd_arg.log (by linarith)) hlog_ne)
          (by
            apply IntegrableOn.congr_fun
              (f := fun t : ℝ => (p : ℝ) / (((n : ℝ) - (p : ℝ) * t) * (Real.log ((n : ℝ) - (p : ℝ) * t)) ^ 2))
              _ _ measurableSet_Icc
            · apply ContinuousOn.integrableOn_compact isCompact_Icc
              have ha_c : ContinuousOn (fun t : ℝ => (n : ℝ) - (p : ℝ) * t) (Set.Icc (lpf n p : ℝ) (upf n p : ℝ)) :=
                continuousOn_const.sub (continuousOn_const.mul continuousOn_id)
              have hl_c : ContinuousOn (fun t : ℝ => Real.log ((n : ℝ) - (p : ℝ) * t))
                  (Set.Icc (lpf n p : ℝ) (upf n p : ℝ)) :=
                Real.continuousOn_log.comp ha_c fun t ht => by
                  show (n : ℝ) - (p : ℝ) * t ≠ 0; linarith [hpt_le t ht]
              refine continuousOn_const.div (ha_c.mul (hl_c.pow 2)) fun t ht => ?_
              have h1 := hpt_le t ht
              exact mul_ne_zero (by change (n : ℝ) - (p : ℝ) * t ≠ 0; linarith [h1, hn_half_ge2])
                (pow_ne_zero 2 (Real.log_pos (by linarith [h1, hn_half_ge2])).ne')
            · intro t ht
              have h1 := hpt_le t ht
              have hpos_a : 0 < (n : ℝ) - (p : ℝ) * t := by linarith
              have hlog_ne : Real.log ((n : ℝ) - (p : ℝ) * t) ≠ 0 :=
                (Real.log_pos (by linarith)).ne'
              have hd_a : HasDerivAt (fun x : ℝ => (n : ℝ) - (p : ℝ) * x) (-(p : ℝ)) t := by
                have := (hasDerivAt_const t (n : ℝ)).fun_sub ((hasDerivAt_id t).const_mul (p : ℝ))
                simpa using this
              have hd_l := hd_a.log hpos_a.ne'
              have hd_i := hd_l.fun_inv hlog_ne
              have heq_d : -(-(p : ℝ) / ((n : ℝ) - (p : ℝ) * t)) /
                  (Real.log ((n : ℝ) - (p : ℝ) * t)) ^ 2 =
                  (p : ℝ) / (((n : ℝ) - (p : ℝ) * t) * (Real.log ((n : ℝ) - (p : ℝ) * t)) ^ 2) := by
                field_simp [hpos_a.ne', hlog_ne]
              have hd_g : HasDerivAt g
                  ((p : ℝ) / (((n : ℝ) - (p : ℝ) * t) * (Real.log ((n : ℝ) - (p : ℝ) * t)) ^ 2)) t := by
                dsimp only [g]; simp only [↓reduceIte, one_div]; exact heq_d ▸ hd_i
              exact hd_g.deriv.symm)
        have h1 : Cp * Real.sqrt (upf n p : ℝ) * (Real.log (2 * (q : ℝ) * (upf n p : ℝ))) ^ 2 ≤
            Cp * Real.sqrt (upf n p : ℝ) * (Real.log (2 * (m : ℝ) * (n : ℝ))) ^ 2 := by gcongr
        have hstep := mul_le_mul_of_nonneg_left (show Cp * Real.sqrt (upf n p : ℝ) * (Real.log (2 * (q : ℝ) * (upf n p : ℝ))) ^ 2 + 4 ≤
            Cp * Real.sqrt (upf n p : ℝ) * (Real.log (2 * (m : ℝ) * (n : ℝ))) ^ 2 + 4 by linarith only [h1])
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hM_nn)
        exact h.trans hstep
    have h1 := hpair_bd m r hm1 hrcop hlog_qm hlog_nn2
    have h2 := hpair_bd 1 1 (by decide) (by decide) (by simpa using hlog_mono) (by simpa using hlog_nn1)
    simp only [Nat.mod_one, and_true, Nat.totient_one, Nat.cast_one, div_one] at h2
    have hphi1 : (1 : ℝ) ≤ (m.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hm1
    have h2' : |(∫ t in (lpf n p : ℝ)..(upf n p : ℝ), g t / Real.log t) / (m.totient : ℝ) -
        (1 / (m.totient : ℝ)) * ∑ t ∈ Tset n p, g t| ≤
        2 * M * (Cp * Real.sqrt (upf n p : ℝ) * (Real.log (2 * (m : ℝ) * (n : ℝ))) ^ 2 + 4) := by
      rw [show (∫ t in (lpf n p : ℝ)..(upf n p : ℝ), g t / Real.log t) / (m.totient : ℝ) -
          (1 / (m.totient : ℝ)) * ∑ t ∈ Tset n p, g t =
        ((∫ t in (lpf n p : ℝ)..(upf n p : ℝ), g t / Real.log t) - ∑ t ∈ Tset n p, g t) /
          (m.totient : ℝ) by ring, abs_div,
        abs_of_pos (show (0 : ℝ) < (m.totient : ℝ) by linarith), abs_sub_comm]
      exact (div_le_self (abs_nonneg _) hphi1).trans h2
    have htri := abs_sub_le
      (∑ t ∈ (Finset.Ioc (lpf n p) (upf n p)).filter (fun t => t.Prime ∧ t % m = r % m), g t)
      ((∫ t in (lpf n p : ℝ)..(upf n p : ℝ), g t / Real.log t) / (m.totient : ℝ))
      ((1 / (m.totient : ℝ)) * ∑ t ∈ Tset n p, g t)
    linarith
  · simp only [ite_eq_right hcn, zero_mul, sub_zero]
    have hzero : ∀ t ∈ Tset n p, 2 * (p * t) < n → ¬ m ∣ n - p * t := by
      intro t ht hlt hd
      have htf := Finset.mem_filter.mp ht
      have hpt_le' : p ≤ t := (le_max_left _ _).trans (Finset.mem_Ioc.mp htf.1).1.le
      exact hcn (coprime_of_dvd_q hpr htf.2 hm1 hmp hpt_le' (by omega) hd)
    have hcard1 : ((Tset n p).filter (fun t => m ∣ n - p * t)).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun t1 h1 t2 h2 => ?_
      have hf1 := Finset.mem_filter.mp h1; have hf2 := Finset.mem_filter.mp h2
      have hge1 : n ≤ 2 * (p * t1) := by
        by_contra hlt; exact hzero t1 hf1.1 (by omega) hf1.2
      have hge2 : n ≤ 2 * (p * t2) := by
        by_contra hlt; exact hzero t2 hf2.1 (by omega) hf2.2
      have hle1 : 2 * (p * t1) ≤ n := by
        have := (Nat.le_div_iff_mul_le (Nat.mul_pos (by decide : 0 < 2) hpr.pos)).mp
          (Finset.mem_Ioc.mp (Finset.mem_filter.mp hf1.1).1).2; linarith
      have hle2 : 2 * (p * t2) ≤ n := by
        have := (Nat.le_div_iff_mul_le (Nat.mul_pos (by decide : 0 < 2) hpr.pos)).mp
          (Finset.mem_Ioc.mp (Finset.mem_filter.mp hf2.1).1).2; linarith
      have heq1 : 2 * (p * t1) = n := le_antisymm hle1 hge1
      have heq2 : 2 * (p * t2) = n := le_antisymm hle2 hge2
      exact Nat.eq_of_mul_eq_mul_left hpr.pos (by omega)
    rw [← Finset.sum_filter]
    have hleM : |∑ t ∈ (Tset n p).filter (fun t => m ∣ n - p * t), g t| ≤ M := by
      calc |∑ t ∈ (Tset n p).filter (fun t => m ∣ n - p * t), g t|
          ≤ ∑ t ∈ (Tset n p).filter (fun t => m ∣ n - p * t), |g t| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _t ∈ (Tset n p).filter (fun t => m ∣ n - p * t), M := Finset.sum_le_sum fun t ht => by
            have htI := Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1
            have hbd := hg_bd t ⟨by exact_mod_cast htI.1.le, by exact_mod_cast htI.2⟩
            rw [abs_of_nonneg hbd.1]; exact hbd.2
        _ = (((Tset n p).filter (fun t => m ∣ n - p * t)).card : ℝ) * M := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 1 * M := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard1) hM_nn
        _ = M := one_mul M
    have hnn : 0 ≤ 4 * M * (Cp * Real.sqrt (upf n p : ℝ) * (Real.log (2 * (m : ℝ) * (n : ℝ))) ^ 2 + 4) :=
      mul_nonneg (mul_nonneg (by norm_num) hM_nn)
        (add_nonneg (mul_nonneg (mul_nonneg hCp.le (Real.sqrt_nonneg _)) (sq_nonneg _)) (by norm_num))
    linarith


private lemma sum_ap_err {Cp : ℝ} (hCp : 0 < Cp)
    (hpa : ∀ q a l u : ℕ, 1 ≤ q → Nat.Coprime a q → 2 ≤ l → l ≤ u →
      |(∑ _p ∈ (Finset.Ioc l u).filter (fun p => p.Prime ∧ p % q = a % q), (1 : ℝ)) -
        (∫ t in (l : ℝ)..(u : ℝ), 1 / Real.log t) / (q.totient : ℝ)| ≤
        Cp * Real.sqrt (u : ℝ) * (Real.log (2 * (q : ℝ) * (u : ℝ))) ^ 2)
    {n Mmax : ℕ} (hn : 4 ^ 12 ≤ n) (hMr : (Mmax : ℝ) < (n : ℝ) ^ (1 / 3 : ℝ))
    (f : ℕ → ℝ) (logWt : Bool) :
    let gq : ℕ → ℝ := if logWt then fun q => 1 / Real.log (q : ℝ) else fun _ => 1
    let M : ℝ := if logWt then 2 / Real.log (n : ℝ) else 1
    |(∑ q ∈ Qset n, wfn n q * (∑ m ∈ Finset.Icc 1 Mmax, f m * (if m ∣ q then gq q else 0))) -
      (∑ m ∈ Finset.Icc 1 Mmax, if m.Coprime n then f m / (m.totient : ℝ) else 0) *
        (∑ q ∈ Qset n, wfn n q * gq q)| ≤
      (224 * Cp + 170) * M * (∑ m ∈ Finset.Icc 1 Mmax, |f m|) *
        (n : ℝ) ^ (3 / 4 : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
  intro gq M
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hln10 : (10 : ℝ) ≤ Real.log (n : ℝ) := Mv01Psum.log_n_ge_10 hn
  have hM_nn : 0 ≤ M := by dsimp only [M]; split_ifs <;> positivity
  have hgq_bd_Q : ∀ q ∈ Qset n, |gq q| ≤ M := fun q hq => by
    obtain ⟨_, _, _, _, _, _, _, _, _, hqlo, _⟩ := q_decomp hn hq
    dsimp only [gq, M]; cases logWt
    · simp
    · simp only [↓reduceIte]
      have hqr : (n : ℝ) / 2 ≤ (q : ℝ) := by
        have : n < 2 * q := (Finset.mem_filter.mp hq).2.1
        have : (n : ℝ) ≤ 2 * (q : ℝ) := by exact_mod_cast this.le
        linarith
      have hlg : (1 / 2 : ℝ) * Real.log (n : ℝ) ≤ Real.log (q : ℝ) := by
        have h1 := Real.log_le_log (by linarith) hqr
        rw [Real.log_div hn0.ne' (by norm_num)] at h1
        linarith [Mv01Psum.log_two_le_one]
      rw [abs_of_nonneg (div_nonneg zero_le_one (by linarith)), div_le_div_iff₀ (by linarith) (by linarith)]
      linarith
  have hgq_bd_T : ∀ p ∈ Pall n, ∀ t ∈ Tset n p, |gq (n - p * t)| ≤ M := fun p hp t ht => by
    dsimp only [gq, M]; cases logWt
    · simp
    · simp only [↓reduceIte]
      have hpr := (Finset.mem_filter.mp hp).2
      have hle : 2 * p * t ≤ n := by
        have := (Nat.le_div_iff_mul_le (by have := hpr.pos; omega)).mp (Finset.mem_Ioc.mp (Finset.mem_filter.mp ht).1).2
        linarith
      have hqr : (n : ℝ) / 2 ≤ ((n - p * t : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by linarith : p * t ≤ n), Nat.cast_mul]
        have : 2 * ((p : ℝ) * (t : ℝ)) ≤ (n : ℝ) := by exact_mod_cast (by linarith : 2 * (p * t) ≤ n)
        linarith
      have hlg : (1 / 2 : ℝ) * Real.log (n : ℝ) ≤ Real.log ((n - p * t : ℕ) : ℝ) := by
        have h1 := Real.log_le_log (by linarith) hqr
        rw [Real.log_div hn0.ne' (by norm_num)] at h1
        linarith [Mv01Psum.log_two_le_one]
      rw [abs_of_nonneg (div_nonneg zero_le_one (by linarith)), div_le_div_iff₀ (by linarith) (by linarith)]
      linarith
  have hsqrt_sum : ∑ p ∈ Pall n, Real.sqrt (upf n p : ℝ) ≤ 2 * (n : ℝ) ^ (3 / 4 : ℝ) :=
    sqrt_upf_sum_le hn
  have hsingle (m : ℕ) (hm : m ∈ Finset.Icc 1 Mmax) :
      |(∑ q ∈ Qset n, wfn n q * (if m ∣ q then gq q else 0)) -
        (if m.Coprime n then (1 : ℝ) / (m.totient : ℝ) else 0) * (∑ q ∈ Qset n, wfn n q * gq q)| ≤
        (224 * Cp + 170) * M * (n : ℝ) ^ (3 / 4 : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmn_r : (m : ℝ) < (n : ℝ) ^ (1 / 3 : ℝ) :=
      lt_of_le_of_lt (by exact_mod_cast (Finset.mem_Icc.mp hm).2) hMr
    have hqr1 := q_rect_decomp hn (fun q => if m ∣ q then gq q else 0) hM_nn
      (fun q hq => by split_ifs; exact hgq_bd_Q q hq; simpa using hM_nn)
      (fun p hp t ht => by split_ifs; exact hgq_bd_T p hp t ht; simpa using hM_nn)
    have hqr2 := q_rect_decomp hn gq hM_nn hgq_bd_Q hgq_bd_T
    let α := if m.Coprime n then (1 : ℝ) / (m.totient : ℝ) else 0
    have hα_bd : 0 ≤ α ∧ α ≤ 1 := by
      dsimp only [α]; split_ifs
      · have h1 : (1 : ℝ) ≤ (m.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hm1
        exact ⟨by positivity, by rw [div_le_one (by linarith)]; exact h1⟩
      · exact ⟨le_rfl, by norm_num⟩
    have hrect : |(∑ p ∈ Pall n, wpfn n p * ∑ t ∈ Tset n p, if m ∣ n - p * t then gq (n - p * t) else 0) -
        α * ∑ p ∈ Pall n, wpfn n p * ∑ t ∈ Tset n p, gq (n - p * t)| ≤
        7 * ∑ p ∈ Pall n,
          (4 * M * (Cp * Real.sqrt (upf n p : ℝ) * (Real.log (2 * (m : ℝ) * (n : ℝ))) ^ 2 + 4) + 2 * M) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp => ?_
      have heq_p : wpfn n p * (∑ t ∈ Tset n p, if m ∣ n - p * t then gq (n - p * t) else 0) -
          α * (wpfn n p * ∑ t ∈ Tset n p, gq (n - p * t)) =
          wpfn n p * ((∑ t ∈ Tset n p, if m ∣ n - p * t then gq (n - p * t) else 0) -
            α * ∑ t ∈ Tset n p, gq (n - p * t)) := by ring
      rw [heq_p, abs_mul]
      refine mul_le_mul (wpfn_abs_le n p) ?_ (abs_nonneg _) (by norm_num)
      have hin := inner_ap_err hCp hpa hn hm1 hmn_r hp logWt
      dsimp only at hin
      have hg_eq : ∀ t ∈ Tset n p,
          (if logWt then fun x => 1 / Real.log ((n : ℝ) - (p : ℝ) * x) else fun _ => 1) t =
          gq (n - p * t) := fun t ht => by
        dsimp only [gq]; cases logWt
        · rfl
        · simp only [↓reduceIte]
          have hpr := (Finset.mem_filter.mp hp).2
          have hle : p * t ≤ n := by
            have := (Nat.le_div_iff_mul_le (Nat.mul_pos (by decide : 0 < 2) hpr.pos)).mp
              (Finset.mem_Ioc.mp (Finset.mem_filter.mp ht).1).2
            linarith only [this]
          rw [Nat.cast_sub hle, Nat.cast_mul]
      have hs1 : (∑ t ∈ Tset n p, if m ∣ n - p * t then
          (if logWt then fun x => 1 / Real.log ((n : ℝ) - (p : ℝ) * x) else fun _ => 1) t else 0) =
          ∑ t ∈ Tset n p, if m ∣ n - p * t then gq (n - p * t) else 0 :=
        Finset.sum_congr rfl fun t ht => by
          by_cases hd : m ∣ n - p * t
          · rw [ite_eq_left hd, ite_eq_left hd]; exact hg_eq t ht
          · rw [ite_eq_right hd, ite_eq_right hd]
      have hs2 : (∑ t ∈ Tset n p,
          (if logWt then fun x => 1 / Real.log ((n : ℝ) - (p : ℝ) * x) else fun _ => 1) t) =
          ∑ t ∈ Tset n p, gq (n - p * t) := Finset.sum_congr rfl hg_eq
      rw [hs1, hs2] at hin; exact hin
    have hlog2mn : (Real.log (2 * (m : ℝ) * (n : ℝ))) ^ 2 ≤ 4 * (Real.log (n : ℝ)) ^ 2 := by
      have h1 : 2 * (m : ℝ) * (n : ℝ) ≤ (n : ℝ) ^ 2 := by
        have h2 : (2 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
          have : (2 : ℝ) ^ 3 ≤ (n : ℝ) := by exact_mod_cast (show 8 ≤ n by omega)
          have h := Real.rpow_le_rpow (by norm_num) this (by norm_num : (0 : ℝ) ≤ 1 / 3)
          rw [show ((2 : ℝ) ^ 3) ^ (1 / 3 : ℝ) = 2 by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num] at h
          exact h
        have h3 : 2 * (m : ℝ) ≤ (n : ℝ) := by
          have h4 : (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ) := by
            rw [← Real.rpow_add hn0]; exact Real.rpow_le_self_of_one_le hn1 (by norm_num)
          exact (mul_le_mul h2 hmn_r.le (Nat.cast_nonneg m) (by positivity)).trans h4
        rw [sq]; exact mul_le_mul_of_nonneg_right h3 hn0.le
      have hm1r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_pow, Nat.cast_two] at h2
      have hnn : 0 ≤ Real.log (2 * (m : ℝ) * (n : ℝ)) := Real.log_nonneg (by
        have hm := mul_le_mul hm1r hn1 (by norm_num) (by linarith only [hm1r])
        linarith only [hm])
      calc (Real.log (2 * (m : ℝ) * (n : ℝ))) ^ 2 ≤ (2 * Real.log (n : ℝ)) ^ 2 := pow_le_pow_left₀ hnn h2 2
        _ = 4 * (Real.log (n : ℝ)) ^ 2 := by ring
    have hcard_P : ((Pall n).card : ℝ) ≤ (n : ℝ) ^ (3 / 4 : ℝ) := by
      have hsub : Pall n ⊆ Finset.Icc 1 (Nat.sqrt n) := fun p hp =>
        Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hp).2.pos,
          (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2.trans (Nat.sqrt_le_sqrt (by omega))⟩
      calc ((Pall n).card : ℝ) ≤ ((Finset.Icc 1 (Nat.sqrt n)).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hsub
        _ = (Nat.sqrt n : ℝ) := by simp
        _ ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
            rw [← Real.sqrt_eq_rpow, Real.le_sqrt (Nat.cast_nonneg _) hn0.le]
            exact_mod_cast Nat.sqrt_le' n
        _ ≤ (n : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
    have hsqrt_le : Real.sqrt (n : ℝ) ≤ (n : ℝ) ^ (3 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
    have hsum_bd : 7 * ∑ p ∈ Pall n,
          (4 * M * (Cp * Real.sqrt (upf n p : ℝ) * (Real.log (2 * (m : ℝ) * (n : ℝ))) ^ 2 + 4) + 2 * M) ≤
        (224 * Cp + 126) * M * (n : ℝ) ^ (3 / 4 : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
      calc 7 * ∑ p ∈ Pall n,
            (4 * M * (Cp * Real.sqrt (upf n p : ℝ) * (Real.log (2 * (m : ℝ) * (n : ℝ))) ^ 2 + 4) + 2 * M)
          ≤ 7 * ∑ p ∈ Pall n,
              (16 * Cp * M * (Real.log (n : ℝ)) ^ 2 * Real.sqrt (upf n p : ℝ) + 18 * M) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => ?_) (by norm_num)
            have hA : 4 * M * Cp * Real.sqrt (upf n p : ℝ) * (Real.log (2 * (m : ℝ) * (n : ℝ))) ^ 2 ≤
                16 * Cp * M * (Real.log (n : ℝ)) ^ 2 * Real.sqrt (upf n p : ℝ) := by
              have := mul_le_mul_of_nonneg_left hlog2mn (by positivity : 0 ≤ 4 * M * Cp * Real.sqrt (upf n p : ℝ))
              linarith
            linarith
        _ = 112 * Cp * M * (Real.log (n : ℝ)) ^ 2 * (∑ p ∈ Pall n, Real.sqrt (upf n p : ℝ)) +
            126 * M * ((Pall n).card : ℝ) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ 112 * Cp * M * (Real.log (n : ℝ)) ^ 2 * (2 * (n : ℝ) ^ (3 / 4 : ℝ)) +
            126 * M * (n : ℝ) ^ (3 / 4 : ℝ) := by
            linarith [mul_le_mul_of_nonneg_left hsqrt_sum (by positivity : 0 ≤ 112 * Cp * M * (Real.log (n : ℝ)) ^ 2),
              mul_le_mul_of_nonneg_left hcard_P (by positivity : 0 ≤ 126 * M)]
        _ ≤ (224 * Cp + 126) * M * (n : ℝ) ^ (3 / 4 : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
            have hlog1 : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := one_le_pow₀ (by linarith only [hln10])
            have h126 := mul_le_mul_of_nonneg_left hlog1 (by positivity : 0 ≤ 126 * M * (n : ℝ) ^ (3 / 4 : ℝ))
            linarith
    have htri1 := abs_sub_le
      (∑ q ∈ Qset n, wfn n q * (if m ∣ q then gq q else 0))
      (∑ p ∈ Pall n, wpfn n p * ∑ t ∈ Tset n p, if m ∣ n - p * t then gq (n - p * t) else 0)
      (α * ∑ q ∈ Qset n, wfn n q * gq q)
    have htri2 := abs_sub_le
      (∑ p ∈ Pall n, wpfn n p * ∑ t ∈ Tset n p, if m ∣ n - p * t then gq (n - p * t) else 0)
      (α * ∑ p ∈ Pall n, wpfn n p * ∑ t ∈ Tset n p, gq (n - p * t))
      (α * ∑ q ∈ Qset n, wfn n q * gq q)
    have hqr2' : |α * ∑ p ∈ Pall n, wpfn n p * ∑ t ∈ Tset n p, gq (n - p * t) -
        α * ∑ q ∈ Qset n, wfn n q * gq q| ≤ 21 * M * Real.sqrt (n : ℝ) := by
      rw [← mul_sub, abs_mul, abs_of_nonneg hα_bd.1, abs_sub_comm]
      exact (mul_le_of_le_one_left (abs_nonneg _) hα_bd.2).trans hqr2
    have h42 : 42 * M * Real.sqrt (n : ℝ) ≤ 42 * M * (n : ℝ) ^ (3 / 4 : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
      have : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := one_le_pow₀ (by linarith only [hln10])
      calc 42 * M * Real.sqrt (n : ℝ) ≤ 42 * M * (n : ℝ) ^ (3 / 4 : ℝ) := by gcongr
        _ ≤ 42 * M * (n : ℝ) ^ (3 / 4 : ℝ) * (Real.log (n : ℝ)) ^ 2 :=
          le_mul_of_one_le_right (by positivity) this
    have h2nn : 0 ≤ M * (n : ℝ) ^ (3 / 4 : ℝ) * (Real.log (n : ℝ)) ^ 2 := by positivity
    dsimp only [α] at htri1 htri2 hqr2' hrect
    linarith [htri1, htri2, hqr1, hqr2', hrect, hsum_bd, h42, h2nn]
  have hswap : (∑ q ∈ Qset n, wfn n q * (∑ m ∈ Finset.Icc 1 Mmax, f m * (if m ∣ q then gq q else 0))) -
      (∑ m ∈ Finset.Icc 1 Mmax, if m.Coprime n then f m / (m.totient : ℝ) else 0) *
        (∑ q ∈ Qset n, wfn n q * gq q) =
      ∑ m ∈ Finset.Icc 1 Mmax, f m *
        ((∑ q ∈ Qset n, wfn n q * (if m ∣ q then gq q else 0)) -
          (if m.Coprime n then (1 : ℝ) / (m.totient : ℝ) else 0) * (∑ q ∈ Qset n, wfn n q * gq q)) := by
    have h1 : (∑ q ∈ Qset n, wfn n q * (∑ m ∈ Finset.Icc 1 Mmax, f m * (if m ∣ q then gq q else 0))) =
        ∑ m ∈ Finset.Icc 1 Mmax, f m * (∑ q ∈ Qset n, wfn n q * (if m ∣ q then gq q else 0)) := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun q _ => by ring
    rw [h1, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    split_ifs <;> ring
  rw [hswap]
  calc |∑ m ∈ Finset.Icc 1 Mmax, f m * _|
      ≤ ∑ m ∈ Finset.Icc 1 Mmax, |f m| * |_| :=
        (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun _ _ => abs_mul _ _)
    _ ≤ ∑ m ∈ Finset.Icc 1 Mmax, |f m| * ((224 * Cp + 170) * M * (n : ℝ) ^ (3 / 4 : ℝ) * (Real.log (n : ℝ)) ^ 2) :=
        Finset.sum_le_sum fun m hm => mul_le_mul_of_nonneg_left (hsingle m hm) (abs_nonneg _)
    _ = _ := by rw [← Finset.sum_mul]; ring



private lemma ordinary_tprod_le_one :
    (∏' p : Nat.Primes, if 2 < p.1 then 1 - 1 / ((p.1 : ℝ) - 1) ^ 2 else 1) ≤ 1 := by
  let f : Nat.Primes → ℝ := fun p => if 2 < p.1 then 1 - 1 / ((p.1 : ℝ) - 1) ^ 2 else 1
  have hf_bd : ∀ p : Nat.Primes, 0 ≤ f p ∧ f p ≤ 1 := fun p => by
    dsimp only [f]; split_ifs with h
    · have h3 : (3 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast h
      have hsq : (4 : ℝ) ≤ ((p.1 : ℝ) - 1) ^ 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num]
        exact pow_le_pow_left₀ (by norm_num) (by linarith only [h3]) 2
      exact ⟨by linarith [div_le_one_of_le₀ (by linarith : (1 : ℝ) ≤ ((p.1 : ℝ) - 1) ^ 2) (by positivity)],
        by linarith [show 0 ≤ 1 / ((p.1 : ℝ) - 1) ^ 2 by positivity]⟩
    · exact ⟨by norm_num, le_rfl⟩
  have hf_sum : Summable (fun p : Nat.Primes => f p - 1) := by
    have hdom : Summable (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) := Real.summable_nat_pow_inv.mpr (by decide)
    have hdom' : Summable (fun p : Nat.Primes => (((p.1 - 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
      hdom.comp_injective fun p q h => by
        have hp := p.2.two_le; have hq := q.2.two_le
        exact Subtype.ext (by omega)
    refine Summable.of_norm_bounded hdom' fun p => ?_
    dsimp only [f]; split_ifs with h
    · rw [sub_sub_cancel_left, norm_neg, Real.norm_of_nonneg (by positivity), one_div,
        Nat.cast_sub (by omega : 1 ≤ p.1), Nat.cast_one]
    · simp
  have hm : Multipliable f := by
    have := Real.multipliable_one_add_of_summable hf_sum
    simpa [add_sub_cancel] using this
  exact le_of_tendsto hm.hasProd (Eventually.of_forall fun s =>
    (Finset.prod_induction f (fun x => 0 ≤ x ∧ x ≤ 1)
      (fun a b ha hb => ⟨mul_nonneg ha.1 hb.1, (mul_le_of_le_one_left hb.1 ha.2).trans hb.2⟩)
      ⟨zero_le_one, le_rfl⟩ (fun p _ => hf_bd p)).2)

end Mv01Main

theorem Conjectures.TriangleLogSaving.Mv01 : (open scoped Classical in
let Q := fun n : ℕ => (Finset.range n).filter fun q =>
  n < 2*q ∧ 4*q ≤ 3*n ∧ ¬ (n-q).Prime ∧ n < (n-q).minFac^3
let w := fun (n q : ℕ) =>
  if (n-q).minFac^5 ≤ n^2 then (-7:ℝ) else 3
let B := fun n : ℕ => ((n:ℝ) / (Real.log n)^2) *
  ∏ p ∈ n.primeFactors.filter (2 < ·), ((p:ℝ)-1)/((p:ℝ)-2)
let mu := fun k : ℕ => (ArithmeticFunction.moebius k : ℝ)
let vm := fun e : ℕ => ArithmeticFunction.vonMangoldt e
let S := fun (c q : ℕ) => ∑ k ∈ q.divisors.filter (· ≤ c),
  mu k * (Real.log ((q/k : ℕ) : ℝ) - ∑ e ∈ (q/k).divisors.filter (· ≤ c), vm e)
let A := fun (n c : ℕ) => ∑ q ∈ Q n, w n q * S c q / Real.log q
∃ n₀ : ℕ, 1025 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → Even n →
∀ c : ℕ, n ≤ c^12 → c^10 ≤ n → A n c ≤ -(B n)/6) := by
  classical
  dsimp only
  obtain ⟨Cp, hCp, hpa⟩ := Mv01Primes.prime_ap_interval
  obtain ⟨Ct, hCt, hmob⟩ := Mv01Mobius.mobius_totient_zero_bound (1 / 200) (by norm_num)
  obtain ⟨Ca, hCa, hhinge⟩ := Mv01Mobius.hinge_power_saving (1 / 120) (by norm_num)
  obtain ⟨C3, hC3, ht3⟩ := Mv01T3.t3_bound
  obtain ⟨K1, hK1, hsum1⟩ := Mv01Sum1.sum1_bounds hCp hpa
  let R : ℝ :=
    7 * (224 * Cp + 170) * 100 ^ 4 + 7 * Ct * 80 ^ 2 + (40 * Ct + Ca + C3) * (2 + K1)
  have hR_pos : 0 < R := by positivity
  let n₀ : ℕ := max (4 ^ 12) (max ⌈Real.exp (200 * K1)⌉₊ ⌈(100 * R) ^ (200 : ℕ)⌉₊)
  refine ⟨n₀, (by decide : 1025 ≤ 4 ^ 12).trans (le_max_left _ _), fun n hn_ge hEven c hnc_lo hnc_hi => ?_⟩
  have hn : 4 ^ 12 ≤ n := (le_max_left _ _).trans hn_ge
  have hn_exp : Real.exp (200 * K1) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_left _ _).trans (le_max_right _ _)).trans hn_ge)
  have hn_R : (100 * R) ^ (200 : ℕ) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_right _ _).trans (le_max_right _ _)).trans hn_ge)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith only [hn1]
  have hln10 : (10 : ℝ) ≤ Real.log (n : ℝ) := Mv01Psum.log_n_ge_10 hn
  have hln_pos : 0 < Real.log (n : ℝ) := by linarith only [hln10]
  have hc4 : 4 ≤ c := by
    by_contra hlt
    have : c ^ 12 ≤ 3 ^ 12 := Nat.pow_le_pow_left (by omega) 12
    have : 3 ^ 12 < 4 ^ 12 := by decide
    omega
  have hc1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast (show 1 ≤ c by omega)
  have hc0 : (0 : ℝ) < (c : ℝ) := by linarith only [hc1]
  have hc_lo_r : (n : ℝ) ^ (1 / 12 : ℝ) ≤ (c : ℝ) := by
    have h1 : (n : ℝ) ≤ (c : ℝ) ^ (12 : ℝ) := by exact_mod_cast hnc_lo
    have h2 := Real.rpow_le_rpow hn0.le h1 (by norm_num : (0 : ℝ) ≤ 1 / 12)
    rwa [← Real.rpow_mul hc0.le, show (12 : ℝ) * (1 / 12) = 1 by norm_num, Real.rpow_one] at h2
  have hc_hi_r : (c : ℝ) ≤ (n : ℝ) ^ (1 / 10 : ℝ) := by
    have h1 : (c : ℝ) ^ (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnc_hi
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 10)
    rwa [← Real.rpow_mul hc0.le, show (10 : ℝ) * (1 / 10) = 1 by norm_num, Real.rpow_one] at h2
  have hlogc_le : Real.log (c : ℝ) ≤ Real.log (n : ℝ) :=
    Real.log_le_log hc0 (hc_hi_r.trans (Real.rpow_le_self_of_one_le hn1 (by norm_num)))
  have hlogc_nn : 0 ≤ Real.log (c : ℝ) := Real.log_nonneg hc1
  have hc_lt_cbrt : (c : ℝ) < (n : ℝ) ^ (1 / 3 : ℝ) :=
    lt_of_le_of_lt hc_hi_r (Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast (show 1 < n by omega)) (by norm_num))
  have hc2_lt_cbrt : ((c ^ 2 : ℕ) : ℝ) < (n : ℝ) ^ (1 / 3 : ℝ) := by
    have h1 : ((c ^ 2 : ℕ) : ℝ) ≤ (n : ℝ) ^ (1 / 5 : ℝ) := by
      rw [Nat.cast_pow]
      calc (c : ℝ) ^ 2 ≤ ((n : ℝ) ^ (1 / 10 : ℝ)) ^ (2 : ℕ) := pow_le_pow_left₀ hc0.le hc_hi_r 2
        _ = (n : ℝ) ^ (1 / 5 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
    exact lt_of_le_of_lt h1 (Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast (show 1 < n by omega)) (by norm_num))
  set P_n : ℝ := ∏ p ∈ n.primeFactors.filter (2 < ·), ((p : ℝ) - 1) / ((p : ℝ) - 2)
  have hPn_ge1 : 1 ≤ P_n := by
    refine Finset.prod_induction _ (fun x : ℝ => 1 ≤ x)
      (fun a b ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl fun p hp => ?_
    have h3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
    exact (one_le_div (by linarith only [h3])).mpr (by linarith only [h3])
  set B_n : ℝ := ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) * P_n
  have hBn_ge : (n : ℝ) / (Real.log (n : ℝ)) ^ 2 ≤ B_n :=
    le_mul_of_one_le_right (by positivity) hPn_ge1
  have hBn_pos : 0 < B_n := lt_of_lt_of_le (by positivity) hBn_ge
  set S_n : ℝ := 2 * (∏' p : Nat.Primes, if 2 < p.1 then 1 - 1 / ((p.1 : ℝ) - 1) ^ 2 else 1) * P_n
  have hSn_lo : (5 / 4 : ℝ) * P_n ≤ S_n := Mv01Mobius.singular_lower n
  have hSn_hi : S_n ≤ 2 * P_n := by
    have h := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left Mv01Main.ordinary_tprod_le_one (by norm_num : (0 : ℝ) ≤ 2))
      (by linarith only [hPn_ge1] : 0 ≤ P_n)
    linarith only [h]
  set sum1 : ℝ := ∑ q ∈ Mv01Sum1.Qset n, Mv01Sum1.wfn n q / Real.log (q : ℝ)
  have ⟨hsum1_ub, hsum1_abs⟩ := hsum1 n hn
  have hsum1_abs_B : |sum1| ≤ (2 + K1) * B_n := by
    have h1 : K1 * (n : ℝ) / (Real.log (n : ℝ)) ^ 3 ≤ K1 * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 := by
      have hpow : (Real.log (n : ℝ)) ^ 2 ≤ (Real.log (n : ℝ)) ^ 3 := by
        calc (Real.log (n : ℝ)) ^ 2 = (Real.log (n : ℝ)) ^ 2 * 1 := (mul_one _).symm
          _ ≤ (Real.log (n : ℝ)) ^ 2 * Real.log (n : ℝ) :=
              mul_le_mul_of_nonneg_left (by linarith only [hln10]) (sq_nonneg _)
          _ = (Real.log (n : ℝ)) ^ 3 := by ring
      have hinv : 1 / (Real.log (n : ℝ)) ^ 3 ≤ 1 / (Real.log (n : ℝ)) ^ 2 :=
        one_div_le_one_div_of_le (by positivity) hpow
      have hmul := mul_le_mul_of_nonneg_left hinv (by positivity : 0 ≤ K1 * (n : ℝ))
      rwa [show K1 * (n : ℝ) * (1 / (Real.log (n : ℝ)) ^ 3) = K1 * (n : ℝ) / (Real.log (n : ℝ)) ^ 3 by ring,
        show K1 * (n : ℝ) * (1 / (Real.log (n : ℝ)) ^ 2) = K1 * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 by ring] at hmul
    have h2 : 2 * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 + K1 * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 =
        (2 + K1) * ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) := by ring
    have h3 := mul_le_mul_of_nonneg_left hBn_ge (by positivity : 0 ≤ 2 + K1)
    exact hsum1_abs.trans (by linarith only [h1, h2, h3])
  have hmu_abs : ∀ k : ℕ, |(ArithmeticFunction.moebius k : ℝ)| ≤ 1 := fun k => by
    rw [← Int.cast_abs]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  let f1 : ℕ → ℝ := fun k => (ArithmeticFunction.moebius k : ℝ)
  let f2 : ℕ → ℝ := fun k => (ArithmeticFunction.moebius k : ℝ) * (Real.log (c : ℝ) - Real.log (k : ℝ))
  let f3 : ℕ → ℝ := fun m => ∑ k ∈ Finset.Icc 1 c, ∑ e ∈ Finset.Icc 1 c,
    if k * e = m then (ArithmeticFunction.moebius k : ℝ) * ArithmeticFunction.vonMangoldt e else 0
  let T0 : ℝ := ∑ q ∈ Mv01Sum1.Qset n, Mv01Sum1.wfn n q *
    ∑ k ∈ Finset.Icc 1 c, f1 k * (if k ∣ q then (1 : ℝ) else 0)
  let T1 : ℝ := ∑ q ∈ Mv01Sum1.Qset n, Mv01Sum1.wfn n q *
    ∑ k ∈ Finset.Icc 1 c, f1 k * (if k ∣ q then (1 : ℝ) / Real.log (q : ℝ) else 0)
  let T2 : ℝ := ∑ q ∈ Mv01Sum1.Qset n, Mv01Sum1.wfn n q *
    ∑ k ∈ Finset.Icc 1 c, f2 k * (if k ∣ q then (1 : ℝ) / Real.log (q : ℝ) else 0)
  let T3 : ℝ := ∑ q ∈ Mv01Sum1.Qset n, Mv01Sum1.wfn n q *
    ∑ m ∈ Finset.Icc 1 (c ^ 2), f3 m * (if m ∣ q then (1 : ℝ) / Real.log (q : ℝ) else 0)
  have hA_eq : (∑ q ∈ (Finset.range n).filter (fun q =>
        n < 2 * q ∧ 4 * q ≤ 3 * n ∧ ¬ (n - q).Prime ∧ n < (n - q).minFac ^ 3),
        (if (n - q).minFac ^ 5 ≤ n ^ 2 then (-7 : ℝ) else 3) *
          (∑ k ∈ q.divisors.filter (· ≤ c), (ArithmeticFunction.moebius k : ℝ) *
            (Real.log ((q / k : ℕ) : ℝ) - ∑ e ∈ (q / k).divisors.filter (· ≤ c), ArithmeticFunction.vonMangoldt e)) /
          Real.log (q : ℝ)) = T0 - Real.log (c : ℝ) * T1 + T2 - T3 := by
    change ∑ q ∈ Mv01Sum1.Qset n, Mv01Sum1.wfn n q * _ / Real.log (q : ℝ) = _
    dsimp only [T0, T1, T2, T3]
    rw [Finset.mul_sum]
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hq2 : 2 ≤ q := by
      have := (Mv01Sum1.q_decomp hn hq).2.2.2.2.2.2.2.2.2.1; omega
    have hSq := Mv01Sum1.S_expand_div_ge2 c q hq2
    have hT3_q : (∑ m ∈ Finset.Icc 1 (c ^ 2), f3 m * (if m ∣ q then (1 : ℝ) / Real.log (q : ℝ) else 0)) =
        ∑ k ∈ Finset.Icc 1 c, ∑ e ∈ Finset.Icc 1 c,
          (ArithmeticFunction.moebius k : ℝ) * ArithmeticFunction.vonMangoldt e *
            (if k * e ∣ q then (1 : ℝ) / Real.log (q : ℝ) else 0) := by
      simp_rw [f3, Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e he => ?_
      have hmem : k * e ∈ Finset.Icc 1 (c ^ 2) := by
        have hkI := Finset.mem_Icc.mp hk; have heI := Finset.mem_Icc.mp he
        exact Finset.mem_Icc.mpr ⟨Nat.mul_pos hkI.1 heI.1, by rw [sq]; exact Nat.mul_le_mul hkI.2 heI.2⟩
      rw [Finset.sum_eq_single (k * e)]
      · simp
      · intro x _ hx; simp [Ne.symm hx]
      · intro h; exact absurd hmem h
    rw [mul_div_assoc, hSq, ← hT3_q]
    dsimp only [f1, f2]
    ring
  -- Apply sum_ap_err 4 times
  have hE0 := Mv01Main.sum_ap_err hCp hpa hn hc_lt_cbrt f1 false
  have hE1 := Mv01Main.sum_ap_err hCp hpa hn hc_lt_cbrt f1 true
  have hE2 := Mv01Main.sum_ap_err hCp hpa hn hc_lt_cbrt f2 true
  have hE3 := Mv01Main.sum_ap_err hCp hpa hn hc2_lt_cbrt f3 true
  simp only [Bool.false_eq_true, ↓reduceIte, mul_one] at hE0
  simp only [↓reduceIte] at hE1 hE2 hE3
  have hsum_f1 : ∑ k ∈ Finset.Icc 1 c, |f1 k| ≤ (n : ℝ) ^ (1 / 10 : ℝ) := by
    calc ∑ k ∈ Finset.Icc 1 c, |f1 k| ≤ ∑ _k ∈ Finset.Icc 1 c, (1 : ℝ) := Finset.sum_le_sum fun k _ => hmu_abs k
      _ = (c : ℝ) := by simp
      _ ≤ (n : ℝ) ^ (1 / 10 : ℝ) := hc_hi_r
  have hsum_f2 : ∑ k ∈ Finset.Icc 1 c, |f2 k| ≤ (n : ℝ) ^ (1 / 10 : ℝ) * Real.log (n : ℝ) := by
    calc ∑ k ∈ Finset.Icc 1 c, |f2 k| ≤ ∑ _k ∈ Finset.Icc 1 c, Real.log (n : ℝ) :=
          Finset.sum_le_sum fun k hk => by
            dsimp only [f2]; rw [abs_mul]
            have hkl : 0 ≤ Real.log (c : ℝ) - Real.log (k : ℝ) := by
              have hl := Real.log_le_log (by exact_mod_cast (Finset.mem_Icc.mp hk).1 : (0 : ℝ) < k)
                (by exact_mod_cast (Finset.mem_Icc.mp hk).2 : (k : ℝ) ≤ c)
              linarith only [hl]
            have hku : Real.log (c : ℝ) - Real.log (k : ℝ) ≤ Real.log (n : ℝ) := by
              linarith only [hlogc_le, Real.log_nonneg (by exact_mod_cast (Finset.mem_Icc.mp hk).1 : (1 : ℝ) ≤ k)]
            rw [abs_of_nonneg hkl]
            exact (mul_le_mul_of_nonneg_right (hmu_abs k) hkl).trans (by linarith only [hku])
      _ = (c : ℝ) * Real.log (n : ℝ) := by simp
      _ ≤ (n : ℝ) ^ (1 / 10 : ℝ) * Real.log (n : ℝ) := mul_le_mul_of_nonneg_right hc_hi_r hln_pos.le
  have hsum_f3 : ∑ m ∈ Finset.Icc 1 (c ^ 2), |f3 m| ≤ (n : ℝ) ^ (1 / 5 : ℝ) * Real.log (n : ℝ) := by
    calc ∑ m ∈ Finset.Icc 1 (c ^ 2), |f3 m|
        ≤ ∑ m ∈ Finset.Icc 1 (c ^ 2), ∑ k ∈ Finset.Icc 1 c, ∑ e ∈ Finset.Icc 1 c,
            if k * e = m then |(ArithmeticFunction.moebius k : ℝ) * ArithmeticFunction.vonMangoldt e| else 0 :=
          Finset.sum_le_sum fun m _ => (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun k _ => (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun e _ => by split_ifs <;> simp))
      _ = ∑ k ∈ Finset.Icc 1 c, ∑ e ∈ Finset.Icc 1 c,
            |(ArithmeticFunction.moebius k : ℝ) * ArithmeticFunction.vonMangoldt e| := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun e he => ?_
          have hmem : k * e ∈ Finset.Icc 1 (c ^ 2) := by
            have hkI := Finset.mem_Icc.mp hk; have heI := Finset.mem_Icc.mp he
            exact Finset.mem_Icc.mpr ⟨Nat.mul_pos hkI.1 heI.1, by rw [sq]; exact Nat.mul_le_mul hkI.2 heI.2⟩
          simp [hmem]
      _ ≤ ∑ _k ∈ Finset.Icc 1 c, ∑ _e ∈ Finset.Icc 1 c, Real.log (n : ℝ) :=
          Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun e he => by
            rw [abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
            have hvm : ArithmeticFunction.vonMangoldt e ≤ Real.log (n : ℝ) :=
              ArithmeticFunction.vonMangoldt_le_log.trans
                ((Real.log_le_log (by exact_mod_cast (Finset.mem_Icc.mp he).1 : (0 : ℝ) < e)
                  (by exact_mod_cast (Finset.mem_Icc.mp he).2 : (e : ℝ) ≤ c)).trans hlogc_le)
            exact (mul_le_mul_of_nonneg_right (hmu_abs k) ArithmeticFunction.vonMangoldt_nonneg).trans (by linarith only [hvm])
      _ = (c : ℝ) ^ 2 * Real.log (n : ℝ) := by simp [sq, mul_assoc]
      _ ≤ (n : ℝ) ^ (1 / 5 : ℝ) * Real.log (n : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ hln_pos.le
          calc (c : ℝ) ^ 2 ≤ ((n : ℝ) ^ (1 / 10 : ℝ)) ^ (2 : ℕ) := pow_le_pow_left₀ hc0.le hc_hi_r 2
            _ = (n : ℝ) ^ (1 / 5 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  have hM1_eq : (∑ q ∈ Mv01Sum1.Qset n, Mv01Sum1.wfn n q * (1 / Real.log (q : ℝ))) = sum1 :=
    Finset.sum_congr rfl fun _ _ => (div_eq_mul_one_div _ _).symm
  rw [hM1_eq] at hE1 hE2 hE3
  set M0 : ℝ := ∑ k ∈ Finset.Icc 1 c, if k.Coprime n then f1 k / (k.totient : ℝ) else 0
  set M2 : ℝ := ∑ k ∈ Finset.Icc 1 c, if k.Coprime n then f2 k / (k.totient : ℝ) else 0
  set M3 : ℝ := ∑ m ∈ Finset.Icc 1 (c ^ 2), if m.Coprime n then f3 m / (m.totient : ℝ) else 0
  have hM0_bd : |M0| ≤ Ct * (n : ℝ) ^ (-(1 / 30 : ℝ)) := by
    have h := hmob n c (by omega) (by omega)
    rw [Finset.sum_filter] at h
    have hM0_eq : M0 = ∑ k ∈ Finset.Icc 1 c, if k.Coprime n then (ArithmeticFunction.moebius k : ℝ) / (k.totient : ℝ) else 0 := rfl
    rw [← hM0_eq] at h
    have hexp : (n : ℝ) ^ (1 / 200 : ℝ) * (c : ℝ) ^ (-(1 / 2 : ℝ) + 1 / 200) ≤ (n : ℝ) ^ (-(1 / 30 : ℝ)) := by
      have hc_pow : (c : ℝ) ^ (-(1 / 2 : ℝ) + 1 / 200) ≤ ((n : ℝ) ^ (1 / 12 : ℝ)) ^ (-(1 / 2 : ℝ) + 1 / 200) :=
        Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hn0 _) hc_lo_r (by norm_num)
      calc (n : ℝ) ^ (1 / 200 : ℝ) * (c : ℝ) ^ (-(1 / 2 : ℝ) + 1 / 200)
          ≤ (n : ℝ) ^ (1 / 200 : ℝ) * ((n : ℝ) ^ (1 / 12 : ℝ)) ^ (-(1 / 2 : ℝ) + 1 / 200) := by gcongr
        _ = (n : ℝ) ^ (-(29 / 800 : ℝ)) := by
            rw [← Real.rpow_mul hn0.le, ← Real.rpow_add hn0]; norm_num
        _ ≤ (n : ℝ) ^ (-(1 / 30 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
    exact h.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hexp hCt.le)
  have hM2_bd : |M2 - S_n| ≤ Ca * (n : ℝ) ^ (-(1 / 30 : ℝ)) := by
    let z : ℝ := Real.log (c : ℝ) / Real.log (n : ℝ)
    have hz_lo : (1 / 100 : ℝ) ≤ z := by
      dsimp only [z]; rw [le_div_iff₀ hln_pos]
      have hl : (1 / 12 : ℝ) * Real.log (n : ℝ) ≤ Real.log (c : ℝ) := by
        have := Real.log_le_log (Real.rpow_pos_of_pos hn0 _) hc_lo_r
        rwa [Real.log_rpow hn0] at this
      linarith only [hl, hln_pos]
    have hz_hi : z ≤ (4999 / 10000 : ℝ) := by
      dsimp only [z]; rw [div_le_iff₀ hln_pos]
      have hl : Real.log (c : ℝ) ≤ (1 / 10 : ℝ) * Real.log (n : ℝ) := by
        have := Real.log_le_log hc0 hc_hi_r
        rwa [Real.log_rpow hn0] at this
      linarith only [hl, hln_pos]
    have hnz : (n : ℝ) ^ z = (c : ℝ) := by
      rw [Real.rpow_def_of_pos hn0]; dsimp only [z]
      rw [mul_div_cancel₀ _ hln_pos.ne', Real.exp_log hc0]
    have h := hhinge n z (by omega) hEven hz_lo hz_hi
    rw [hnz, Nat.floor_natCast, show z * Real.log (n : ℝ) = Real.log (c : ℝ) from div_mul_cancel₀ _ hln_pos.ne'] at h
    have hM2_eq : M2 = ∑ k ∈ (Finset.Icc 1 c).filter (fun k => k.Coprime n),
        (ArithmeticFunction.moebius k : ℝ) / (k.totient : ℝ) * (Real.log (c : ℝ) - Real.log (k : ℝ)) := by
      dsimp only [M2, f2]; rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
    rw [hM2_eq]
    refine h.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 ?_) hCa.le)
    have hl : (1 / 12 : ℝ) ≤ z := by
      dsimp only [z]; rw [le_div_iff₀ hln_pos]
      have := Real.log_le_log (Real.rpow_pos_of_pos hn0 _) hc_lo_r
      rwa [Real.log_rpow hn0] at this
    linarith only [hl]
  have hM3_bd : |M3| ≤ C3 * (n : ℝ) ^ (-(1 / 200 : ℝ)) := by
    have hM3_eq : M3 = ∑ k ∈ Finset.Icc 1 c, ∑ e ∈ Finset.Icc 1 c,
        if (k * e).Coprime n then
          (ArithmeticFunction.moebius k : ℝ) * ArithmeticFunction.vonMangoldt e / ((k * e).totient : ℝ)
        else 0 := by
      dsimp only [M3, f3]; simp_rw [Finset.sum_div]
      trans (∑ m ∈ Finset.Icc 1 (c ^ 2), ∑ k ∈ Finset.Icc 1 c, ∑ e ∈ Finset.Icc 1 c,
        if k * e = m then
          (if (k * e).Coprime n then (ArithmeticFunction.moebius k : ℝ) * ArithmeticFunction.vonMangoldt e / ((k * e).totient : ℝ) else 0)
        else 0)
      · refine Finset.sum_congr rfl fun m _ => ?_
        by_cases hcm : m.Coprime n
        · rw [ite_eq_left hcm]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun e _ => ?_
          split_ifs with heq hc
          · subst heq; rfl
          · exfalso; subst heq; exact hc hcm
          · simp
        · rw [ite_eq_right hcm]; symm
          exact Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun e _ => by
            split_ifs with heq hc
            · exfalso; subst heq; exact hcm hc
            · rfl
            · rfl
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e he => ?_
        have hmem : k * e ∈ Finset.Icc 1 (c ^ 2) := by
          have hkI := Finset.mem_Icc.mp hk; have heI := Finset.mem_Icc.mp he
          exact Finset.mem_Icc.mpr ⟨Nat.mul_pos hkI.1 heI.1, by rw [sq]; exact Nat.mul_le_mul hkI.2 heI.2⟩
        simp [hmem]
    rw [hM3_eq]; exact ht3 n c hn hEven hnc_lo hnc_hi
  -- Combine all 4 error bounds + 4 main terms
  have herr_sum : (224 * Cp + 170) * (∑ k ∈ Finset.Icc 1 c, |f1 k|) * (n : ℝ) ^ (3 / 4 : ℝ) * (Real.log (n : ℝ)) ^ 2 +
      Real.log (c : ℝ) * ((224 * Cp + 170) * (2 / Real.log (n : ℝ)) * (∑ k ∈ Finset.Icc 1 c, |f1 k|) * (n : ℝ) ^ (3 / 4 : ℝ) * (Real.log (n : ℝ)) ^ 2) +
      (224 * Cp + 170) * (2 / Real.log (n : ℝ)) * (∑ k ∈ Finset.Icc 1 c, |f2 k|) * (n : ℝ) ^ (3 / 4 : ℝ) * (Real.log (n : ℝ)) ^ 2 +
      (224 * Cp + 170) * (2 / Real.log (n : ℝ)) * (∑ m ∈ Finset.Icc 1 (c ^ 2), |f3 m|) * (n : ℝ) ^ (3 / 4 : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤
      7 * (224 * Cp + 170) * 100 ^ 4 * (n : ℝ) ^ (-(1 / 200 : ℝ)) * B_n := by
    have h17_19 : (n : ℝ) ^ (1 / 10 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ) ≤ (n : ℝ) ^ (19 / 20 : ℝ) := by
      rw [← Real.rpow_add hn0]; exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
    have h19 : (n : ℝ) ^ (1 / 5 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ) = (n : ℝ) ^ (19 / 20 : ℝ) := by
      rw [← Real.rpow_add hn0]; norm_num
    have hA : (224 * Cp + 170) * (∑ k ∈ Finset.Icc 1 c, |f1 k|) * (n : ℝ) ^ (3 / 4 : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤
        (224 * Cp + 170) * (n : ℝ) ^ (19 / 20 : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_right hsum_f1 (Real.rpow_nonneg hn0.le (3 / 4 : ℝ))
      have h2 := mul_le_mul_of_nonneg_left (h1.trans h17_19) (by positivity : 0 ≤ 224 * Cp + 170)
      rw [← mul_assoc] at h2
      exact mul_le_mul_of_nonneg_right h2 (by positivity)
    have hB : Real.log (c : ℝ) * ((224 * Cp + 170) * (2 / Real.log (n : ℝ)) * (∑ k ∈ Finset.Icc 1 c, |f1 k|) *
        (n : ℝ) ^ (3 / 4 : ℝ) * (Real.log (n : ℝ)) ^ 2) ≤
        2 * (224 * Cp + 170) * (n : ℝ) ^ (19 / 20 : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
      have h1 : Real.log (c : ℝ) * (2 / Real.log (n : ℝ)) ≤ 2 := by
        rw [mul_div_assoc', div_le_iff₀ hln_pos]; linarith only [hlogc_le]
      have h2 : (224 * Cp + 170) * (∑ k ∈ Finset.Icc 1 c, |f1 k|) * (n : ℝ) ^ (3 / 4 : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤
          (224 * Cp + 170) * (n : ℝ) ^ (19 / 20 : ℝ) * (Real.log (n : ℝ)) ^ 2 := hA
      calc _ = (Real.log (c : ℝ) * (2 / Real.log (n : ℝ))) *
            ((224 * Cp + 170) * (∑ k ∈ Finset.Icc 1 c, |f1 k|) * (n : ℝ) ^ (3 / 4 : ℝ) * (Real.log (n : ℝ)) ^ 2) := by ring
        _ ≤ 2 * ((224 * Cp + 170) * (n : ℝ) ^ (19 / 20 : ℝ) * (Real.log (n : ℝ)) ^ 2) :=
            mul_le_mul h1 h2 (by positivity) (by norm_num)
        _ = _ := by ring
    have hC : (224 * Cp + 170) * (2 / Real.log (n : ℝ)) * (∑ k ∈ Finset.Icc 1 c, |f2 k|) *
        (n : ℝ) ^ (3 / 4 : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤
        2 * (224 * Cp + 170) * (n : ℝ) ^ (19 / 20 : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_right hsum_f2 (Real.rpow_nonneg hn0.le (3 / 4 : ℝ))
      have h2 : (2 / Real.log (n : ℝ)) * ((n : ℝ) ^ (1 / 10 : ℝ) * Real.log (n : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ)) ≤
          2 * (n : ℝ) ^ (19 / 20 : ℝ) := by
        rw [show (2 / Real.log (n : ℝ)) * ((n : ℝ) ^ (1 / 10 : ℝ) * Real.log (n : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ)) =
          2 * ((n : ℝ) ^ (1 / 10 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ)) by field_simp [hln_pos.ne']]
        linarith only [h17_19]
      calc _ = (224 * Cp + 170) * ((2 / Real.log (n : ℝ)) * ((∑ k ∈ Finset.Icc 1 c, |f2 k|) * (n : ℝ) ^ (3 / 4 : ℝ))) *
            (Real.log (n : ℝ)) ^ 2 := by ring
        _ ≤ (224 * Cp + 170) * (2 * (n : ℝ) ^ (19 / 20 : ℝ)) * (Real.log (n : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              ((mul_le_mul_of_nonneg_left h1 (by positivity)).trans h2) (by positivity)) (by positivity)
        _ = _ := by ring
    have hD : (224 * Cp + 170) * (2 / Real.log (n : ℝ)) * (∑ m ∈ Finset.Icc 1 (c ^ 2), |f3 m|) *
        (n : ℝ) ^ (3 / 4 : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤
        2 * (224 * Cp + 170) * (n : ℝ) ^ (19 / 20 : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_right hsum_f3 (Real.rpow_nonneg hn0.le (3 / 4 : ℝ))
      have h2 : (2 / Real.log (n : ℝ)) * ((n : ℝ) ^ (1 / 5 : ℝ) * Real.log (n : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ)) =
          2 * (n : ℝ) ^ (19 / 20 : ℝ) := by
        rw [← h19]; field_simp [hln_pos.ne']
      calc _ = (224 * Cp + 170) * ((2 / Real.log (n : ℝ)) * ((∑ m ∈ Finset.Icc 1 (c ^ 2), |f3 m|) * (n : ℝ) ^ (3 / 4 : ℝ))) *
            (Real.log (n : ℝ)) ^ 2 := by ring
        _ ≤ (224 * Cp + 170) * (2 * (n : ℝ) ^ (19 / 20 : ℝ)) * (Real.log (n : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              ((mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq h2) (by positivity)) (by positivity)
        _ = _ := by ring
    have hlog4 : (n : ℝ) ^ (-(1 / 25 : ℝ)) * (Real.log (n : ℝ)) ^ 4 ≤ 100 ^ 4 := by
      have h := Mv01Sum1.rpow_mul_log_pow_le hn1 (by norm_num : (0 : ℝ) < 1 / 25) (by decide : 0 < 4)
      norm_num at h ⊢; exact h
    have hconv : (n : ℝ) ^ (19 / 20 : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤
        100 ^ 4 * (n : ℝ) ^ (-(1 / 200 : ℝ)) * ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) := by
      have heq : (n : ℝ) ^ (19 / 20 : ℝ) * (Real.log (n : ℝ)) ^ 2 =
          ((n : ℝ) ^ (-(1 / 25 : ℝ)) * (Real.log (n : ℝ)) ^ 4) *
            (n : ℝ) ^ (-(1 / 100 : ℝ)) * ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) := by
        have hp : (n : ℝ) ^ (-(1 / 25 : ℝ)) * (n : ℝ) ^ (-(1 / 100 : ℝ)) * (n : ℝ) = (n : ℝ) ^ (19 / 20 : ℝ) := by
          rw [← Real.rpow_add hn0, ← Real.rpow_add_one hn0.ne']; norm_num
        rw [show ((n : ℝ) ^ (-(1 / 25 : ℝ)) * (Real.log (n : ℝ)) ^ 4) *
            (n : ℝ) ^ (-(1 / 100 : ℝ)) * ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) =
          ((n : ℝ) ^ (-(1 / 25 : ℝ)) * (n : ℝ) ^ (-(1 / 100 : ℝ)) * (n : ℝ)) *
            ((Real.log (n : ℝ)) ^ 4 / (Real.log (n : ℝ)) ^ 2) by ring, hp]
        field_simp [hln_pos.ne']
      rw [heq]
      have h1 : (n : ℝ) ^ (-(1 / 100 : ℝ)) ≤ (n : ℝ) ^ (-(1 / 200 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
      exact mul_le_mul_of_nonneg_right (mul_le_mul hlog4 h1 (by positivity) (by norm_num)) (by positivity)
    have hconvB := hconv.trans (mul_le_mul_of_nonneg_left hBn_ge (by positivity))
    have hmul7 := mul_le_mul_of_nonneg_left hconvB (by positivity : 0 ≤ 7 * (224 * Cp + 170))
    linarith only [hA, hB, hC, hD, hmul7]
  have hM0_tot : |M0 * (∑ q ∈ Mv01Sum1.Qset n, Mv01Sum1.wfn n q)| ≤
      7 * Ct * 80 ^ 2 * (n : ℝ) ^ (-(1 / 200 : ℝ)) * B_n := by
    have hw_sum : |∑ q ∈ Mv01Sum1.Qset n, Mv01Sum1.wfn n q| ≤ 7 * (n : ℝ) := by
      calc |∑ q ∈ Mv01Sum1.Qset n, Mv01Sum1.wfn n q|
          ≤ ∑ q ∈ Mv01Sum1.Qset n, |Mv01Sum1.wfn n q| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _q ∈ Mv01Sum1.Qset n, (7 : ℝ) := Finset.sum_le_sum fun q _ => Mv01Sum1.wfn_abs_le n q
        _ = ((Mv01Sum1.Qset n).card : ℝ) * 7 := by simp
        _ ≤ (n : ℝ) * 7 := by
            gcongr; exact_mod_cast (Finset.card_filter_le (Finset.range n) _).trans_eq (Finset.card_range n)
        _ = 7 * (n : ℝ) := by ring
    have hlog2 : (n : ℝ) ^ (-(1 / 40 : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ 80 ^ 2 := by
      have h := Mv01Sum1.rpow_mul_log_pow_le hn1 (by norm_num : (0 : ℝ) < 1 / 40) (by decide : 0 < 2)
      norm_num at h ⊢; exact h
    have hconv : (n : ℝ) ^ (-(1 / 30 : ℝ)) * (n : ℝ) ≤
        80 ^ 2 * (n : ℝ) ^ (-(1 / 200 : ℝ)) * ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) := by
      have heq : (n : ℝ) ^ (-(1 / 30 : ℝ)) * (n : ℝ) =
          ((n : ℝ) ^ (-(1 / 40 : ℝ)) * (Real.log (n : ℝ)) ^ 2) *
            (n : ℝ) ^ (-(1 / 120 : ℝ)) * ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) := by
        have hp : (n : ℝ) ^ (-(1 / 40 : ℝ)) * (n : ℝ) ^ (-(1 / 120 : ℝ)) = (n : ℝ) ^ (-(1 / 30 : ℝ)) := by
          rw [← Real.rpow_add hn0]; norm_num
        rw [show ((n : ℝ) ^ (-(1 / 40 : ℝ)) * (Real.log (n : ℝ)) ^ 2) *
            (n : ℝ) ^ (-(1 / 120 : ℝ)) * ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) =
          ((n : ℝ) ^ (-(1 / 40 : ℝ)) * (n : ℝ) ^ (-(1 / 120 : ℝ))) * (n : ℝ) *
            ((Real.log (n : ℝ)) ^ 2 / (Real.log (n : ℝ)) ^ 2) by ring, hp]
        field_simp [hln_pos.ne']
      rw [heq]
      have h1 : (n : ℝ) ^ (-(1 / 120 : ℝ)) ≤ (n : ℝ) ^ (-(1 / 200 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
      exact mul_le_mul_of_nonneg_right (mul_le_mul hlog2 h1 (by positivity) (by norm_num)) (by positivity)
    calc |M0 * _| = |M0| * |_| := abs_mul _ _
      _ ≤ (Ct * (n : ℝ) ^ (-(1 / 30 : ℝ))) * (7 * (n : ℝ)) :=
          mul_le_mul hM0_bd hw_sum (abs_nonneg _) (by positivity)
      _ = 7 * Ct * ((n : ℝ) ^ (-(1 / 30 : ℝ)) * (n : ℝ)) := by ring
      _ ≤ 7 * Ct * (80 ^ 2 * (n : ℝ) ^ (-(1 / 200 : ℝ)) * B_n) :=
          mul_le_mul_of_nonneg_left (hconv.trans (mul_le_mul_of_nonneg_left hBn_ge (by positivity))) (by positivity)
      _ = _ := by ring
  have hmain_err : (Real.log (c : ℝ) * |M0| + |M2 - S_n| + |M3|) * |sum1| ≤
      (40 * Ct + Ca + C3) * (2 + K1) * (n : ℝ) ^ (-(1 / 200 : ℝ)) * B_n := by
    have hlog1 : (n : ℝ) ^ (-(1 / 40 : ℝ)) * Real.log (n : ℝ) ≤ 40 := by
      have h := Mv01Sum1.rpow_mul_log_pow_le hn1 (by norm_num : (0 : ℝ) < 1 / 40) (by decide : 0 < 1)
      norm_num at h ⊢; exact h
    have ht1 : Real.log (c : ℝ) * |M0| ≤ 40 * Ct * (n : ℝ) ^ (-(1 / 200 : ℝ)) := by
      have h1 : Real.log (n : ℝ) * (n : ℝ) ^ (-(1 / 30 : ℝ)) ≤ 40 * (n : ℝ) ^ (-(1 / 200 : ℝ)) := by
        calc Real.log (n : ℝ) * (n : ℝ) ^ (-(1 / 30 : ℝ))
            = ((n : ℝ) ^ (-(1 / 40 : ℝ)) * Real.log (n : ℝ)) * (n : ℝ) ^ (-(1 / 120 : ℝ)) := by
              rw [show ((n : ℝ) ^ (-(1 / 40 : ℝ)) * Real.log (n : ℝ)) * (n : ℝ) ^ (-(1 / 120 : ℝ)) =
                Real.log (n : ℝ) * ((n : ℝ) ^ (-(1 / 40 : ℝ)) * (n : ℝ) ^ (-(1 / 120 : ℝ))) by ring,
                ← Real.rpow_add hn0]; norm_num
          _ ≤ 40 * (n : ℝ) ^ (-(1 / 200 : ℝ)) :=
              mul_le_mul hlog1 (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)) (by positivity) (by norm_num)
      calc Real.log (c : ℝ) * |M0| ≤ Real.log (n : ℝ) * (Ct * (n : ℝ) ^ (-(1 / 30 : ℝ))) :=
            mul_le_mul hlogc_le hM0_bd (abs_nonneg _) hln_pos.le
        _ = Ct * (Real.log (n : ℝ) * (n : ℝ) ^ (-(1 / 30 : ℝ))) := by ring
        _ ≤ Ct * (40 * (n : ℝ) ^ (-(1 / 200 : ℝ))) := mul_le_mul_of_nonneg_left h1 hCt.le
        _ = _ := by ring
    have ht2 : |M2 - S_n| ≤ Ca * (n : ℝ) ^ (-(1 / 200 : ℝ)) :=
      hM2_bd.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)) hCa.le)
    calc (Real.log (c : ℝ) * |M0| + |M2 - S_n| + |M3|) * |sum1|
        ≤ ((40 * Ct + Ca + C3) * (n : ℝ) ^ (-(1 / 200 : ℝ))) * ((2 + K1) * B_n) :=
          mul_le_mul (by linarith only [ht1, ht2, hM3_bd]) hsum1_abs_B (abs_nonneg _) (by positivity)
      _ = _ := by ring
  -- Bound |A - S_n * sum1|
  have hdiff : |(T0 - Real.log (c : ℝ) * T1 + T2 - T3) - S_n * sum1| ≤
      R * (n : ℝ) ^ (-(1 / 200 : ℝ)) * B_n := by
    have heq : (T0 - Real.log (c : ℝ) * T1 + T2 - T3) - S_n * sum1 =
        (T0 - M0 * (∑ q ∈ Mv01Sum1.Qset n, Mv01Sum1.wfn n q)) +
        M0 * (∑ q ∈ Mv01Sum1.Qset n, Mv01Sum1.wfn n q) -
        Real.log (c : ℝ) * (T1 - M0 * sum1) - Real.log (c : ℝ) * (M0 * sum1) +
        (T2 - M2 * sum1) + (M2 - S_n) * sum1 -
        (T3 - M3 * sum1) - M3 * sum1 := by ring
    rw [heq]
    have hE1' : |Real.log (c : ℝ) * (T1 - M0 * sum1)| ≤
        Real.log (c : ℝ) * ((224 * Cp + 170) * (2 / Real.log (n : ℝ)) *
          (∑ k ∈ Finset.Icc 1 c, |f1 k|) * (n : ℝ) ^ (3 / 4 : ℝ) * (Real.log (n : ℝ)) ^ 2) := by
      rw [abs_mul, abs_of_nonneg hlogc_nn]; exact mul_le_mul_of_nonneg_left hE1 hlogc_nn
    have hM1' : |Real.log (c : ℝ) * (M0 * sum1)| = Real.log (c : ℝ) * |M0| * |sum1| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hlogc_nn]; ring
    have hM2' : |(M2 - S_n) * sum1| = |M2 - S_n| * |sum1| := abs_mul _ _
    have hM3' : |M3 * sum1| = |M3| * |sum1| := abs_mul _ _
    have htri : |(T0 - M0 * (∑ q ∈ Mv01Sum1.Qset n, Mv01Sum1.wfn n q)) +
          M0 * (∑ q ∈ Mv01Sum1.Qset n, Mv01Sum1.wfn n q) -
          Real.log (c : ℝ) * (T1 - M0 * sum1) - Real.log (c : ℝ) * (M0 * sum1) +
          (T2 - M2 * sum1) + (M2 - S_n) * sum1 - (T3 - M3 * sum1) - M3 * sum1| ≤
        |T0 - M0 * (∑ q ∈ Mv01Sum1.Qset n, Mv01Sum1.wfn n q)| +
        |M0 * (∑ q ∈ Mv01Sum1.Qset n, Mv01Sum1.wfn n q)| +
        |Real.log (c : ℝ) * (T1 - M0 * sum1)| + |Real.log (c : ℝ) * (M0 * sum1)| +
        |T2 - M2 * sum1| + |(M2 - S_n) * sum1| + |T3 - M3 * sum1| + |M3 * sum1| := by
      have s1 := abs_sub ((T0 - M0 * (∑ q ∈ Mv01Sum1.Qset n, Mv01Sum1.wfn n q)) +
          M0 * (∑ q ∈ Mv01Sum1.Qset n, Mv01Sum1.wfn n q) -
          Real.log (c : ℝ) * (T1 - M0 * sum1) - Real.log (c : ℝ) * (M0 * sum1) +
          (T2 - M2 * sum1) + (M2 - S_n) * sum1 - (T3 - M3 * sum1)) (M3 * sum1)
      have s2 := abs_sub ((T0 - M0 * (∑ q ∈ Mv01Sum1.Qset n, Mv01Sum1.wfn n q)) +
          M0 * (∑ q ∈ Mv01Sum1.Qset n, Mv01Sum1.wfn n q) -
          Real.log (c : ℝ) * (T1 - M0 * sum1) - Real.log (c : ℝ) * (M0 * sum1) +
          (T2 - M2 * sum1) + (M2 - S_n) * sum1) (T3 - M3 * sum1)
      have s3 := abs_add_le ((T0 - M0 * (∑ q ∈ Mv01Sum1.Qset n, Mv01Sum1.wfn n q)) +
          M0 * (∑ q ∈ Mv01Sum1.Qset n, Mv01Sum1.wfn n q) -
          Real.log (c : ℝ) * (T1 - M0 * sum1) - Real.log (c : ℝ) * (M0 * sum1) +
          (T2 - M2 * sum1)) ((M2 - S_n) * sum1)
      have s4 := abs_add_le ((T0 - M0 * (∑ q ∈ Mv01Sum1.Qset n, Mv01Sum1.wfn n q)) +
          M0 * (∑ q ∈ Mv01Sum1.Qset n, Mv01Sum1.wfn n q) -
          Real.log (c : ℝ) * (T1 - M0 * sum1) - Real.log (c : ℝ) * (M0 * sum1)) (T2 - M2 * sum1)
      have s5 := abs_sub ((T0 - M0 * (∑ q ∈ Mv01Sum1.Qset n, Mv01Sum1.wfn n q)) +
          M0 * (∑ q ∈ Mv01Sum1.Qset n, Mv01Sum1.wfn n q) -
          Real.log (c : ℝ) * (T1 - M0 * sum1)) (Real.log (c : ℝ) * (M0 * sum1))
      have s6 := abs_sub ((T0 - M0 * (∑ q ∈ Mv01Sum1.Qset n, Mv01Sum1.wfn n q)) +
          M0 * (∑ q ∈ Mv01Sum1.Qset n, Mv01Sum1.wfn n q)) (Real.log (c : ℝ) * (T1 - M0 * sum1))
      have s7 := abs_add_le (T0 - M0 * (∑ q ∈ Mv01Sum1.Qset n, Mv01Sum1.wfn n q))
          (M0 * (∑ q ∈ Mv01Sum1.Qset n, Mv01Sum1.wfn n q))
      linarith only [s1, s2, s3, s4, s5, s6, s7]
    dsimp only [R]
    linarith only [htri, hE0, hE1', hE2, hE3, hM0_tot, hM1', hM2', hM3', hmain_err, herr_sum]
  -- Final sign closure
  have hS_sum1 : S_n * sum1 ≤ -(115 / 512 : ℝ) * B_n + (2 * K1 / Real.log (n : ℝ)) * B_n := by
    have h1 := mul_le_mul_of_nonneg_left hsum1_ub (by linarith only [hPn_ge1, hSn_lo] : 0 ≤ S_n)
    have h2 : S_n * (-((23 / 128 : ℝ) * (n : ℝ) / (Real.log (n : ℝ)) ^ 2)) ≤ -(115 / 512 : ℝ) * B_n := by
      have hm := mul_le_mul_of_nonpos_right hSn_lo
        (show -((23 / 128 : ℝ) * (n : ℝ) / (Real.log (n : ℝ)) ^ 2) ≤ 0 by
          exact neg_nonpos.mpr (by positivity))
      have he : (5 / 4 : ℝ) * P_n * (-((23 / 128 : ℝ) * (n : ℝ) / (Real.log (n : ℝ)) ^ 2)) =
        -(115 / 512 : ℝ) * B_n := by dsimp only [B_n]; ring
      linarith only [hm, he]
    have h3 : S_n * (K1 * (n : ℝ) / (Real.log (n : ℝ)) ^ 3) ≤ (2 * K1 / Real.log (n : ℝ)) * B_n := by
      have hm := mul_le_mul_of_nonneg_right hSn_hi (by positivity : 0 ≤ K1 * (n : ℝ) / (Real.log (n : ℝ)) ^ 3)
      have he : 2 * P_n * (K1 * (n : ℝ) / (Real.log (n : ℝ)) ^ 3) =
        (2 * K1 / Real.log (n : ℝ)) * B_n := by dsimp only [B_n]; field_simp [hln_pos.ne']
      linarith only [hm, he]
    linarith only [h1, h2, h3]
  have hsmall1 : 2 * K1 / Real.log (n : ℝ) ≤ 1 / 100 := by
    have : 200 * K1 ≤ Real.log (n : ℝ) := (Real.le_log_iff_exp_le hn0).mpr hn_exp
    rw [div_le_iff₀ hln_pos]; linarith only [this]
  have hsmall2 : R * (n : ℝ) ^ (-(1 / 200 : ℝ)) ≤ 1 / 100 := by
    have h1 : 100 * R ≤ (n : ℝ) ^ (1 / 200 : ℝ) := by
      have := Real.rpow_le_rpow (by positivity) hn_R (by norm_num : (0 : ℝ) ≤ 1 / 200)
      rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ 100 * R),
        show ((200 : ℕ) : ℝ) * (1 / 200) = 1 by norm_num, Real.rpow_one] at this
    rw [Real.rpow_neg hn0.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hn0 _)]
    linarith only [h1]
  rw [hA_eq]
  have hsm1 := mul_le_mul_of_nonneg_right hsmall1 hBn_pos.le
  have hsm2 := mul_le_mul_of_nonneg_right hsmall2 hBn_pos.le
  linarith only [(abs_le.mp hdiff).2, hS_sum1, hsm1, hsm2, hBn_pos]
