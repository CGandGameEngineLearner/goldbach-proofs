import Mathlib
import Conjectures.EdgePublic.FerroThermalHelixAdditivity.SmoothLowerB1d

open scoped BigOperators Real Matrix Classical
open Filter Topology
open Conjectures.EdgePublic.FerroSingleDeficitEntropy
open FerroSpinGap hiding R X tip V card_X R_pos V_eq_R_pow

/-!
Window lower bound Case B1 (`η * V ≤ p ≤ V / 2`, `β ≤ R^{3/5}`), Part 2:
assembly of `window_lower_B1` from `mkSlabPart`, `poly_hopf_bounds`,
`block_proj_energy_bound`, and `cube_eInt_dB_eq_form`, following Chapter 31
of LUOLINGc325/EDGE-Public papers/quantum-ferromagnets-cycles-diffusion/V08/paper.md.
-/

namespace FerroHelix

section LowerB1e

private lemma b1_limits {β : ℕ → ℝ} (hp : ∀ l, 0 < β l)
    (hβ : Tendsto β atTop atTop) (hh : Tendsto (fun l => β l / R l ^ 2) atTop (𝓝 0))
    {F u v t0 ε0 : ℝ} {a b : ℕ} (hF : 0 < F) (_hba_pos : (0 : ℝ) < (b : ℝ) - (a : ℝ))
    (ht0_pos : 0 < t0) (ht0_lt1 : t0 < 1) (ht0_eq : (a : ℝ) + t0 * ((b : ℝ) - (a : ℝ)) = xc * F ^ 3)
    (hε0 : 0 < ε0) (hy_line : pressure 0 - ε0 / 2 < u / F ^ 3 + v * xc) :
    let m : ℕ → ℕ := fun l => Nat.floor (F * Real.sqrt (β l))
    let z : ℕ → ℕ := fun l => (l + 3) / m l
    let qb : ℕ → ℕ := fun l => min (z l ^ 2) (Nat.floor (t0 * (z l : ℝ) ^ 2))
    Tendsto m atTop atTop ∧
    Tendsto (fun l => (m l : ℝ) / Real.sqrt (β l)) atTop (𝓝 F) ∧
    Tendsto (fun l => (z l : ℝ)) atTop atTop ∧
    (∀ᶠ l in atTop, pressure 0 - ε0 / 2 <
      ((z l : ℝ) ^ 3 * u + v * (((z l : ℝ) ^ 3 - (z l : ℝ) * (qb l : ℝ)) * (a : ℝ) +
        (z l : ℝ) * (qb l : ℝ) * (b : ℝ))) / Q β l) ∧
    (∀ᶠ l in atTop, 160 * Real.pi ^ 2 * F * R l ^ (-(1 : ℝ) / 5) < ε0 / 4) ∧
    (∀ᶠ l in atTop, Real.log (200 * R l ^ 5) / R l ^ (2 : ℝ) < ε0 / 4) := by
  intro m z qb
  have hsqrt_β : Tendsto (fun l => Real.sqrt (β l)) atTop atTop := Real.tendsto_sqrt_atTop.comp hβ
  have hFsqrt : Tendsto (fun l => F * Real.sqrt (β l)) atTop atTop := hsqrt_β.const_mul_atTop hF
  have hm_top : Tendsto m atTop atTop := tendsto_nat_floor_atTop.comp hFsqrt
  have hratio_m : Tendsto (fun l => (m l : ℝ) / Real.sqrt (β l)) atTop (𝓝 F) := by
    have hlo : Tendsto (fun l => F - 1 / Real.sqrt (β l)) atTop (𝓝 F) := by
      have h1 : Tendsto (fun l => F - 1 / Real.sqrt (β l)) atTop (𝓝 (F - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hsqrt_β)
      rwa [sub_zero] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
    · exact Eventually.of_forall fun l => by
        have hs : 0 < Real.sqrt (β l) := Real.sqrt_pos.mpr (hp l)
        have hf := Nat.sub_one_lt_floor (F * Real.sqrt (β l))
        rw [show F - 1 / Real.sqrt (β l) = (F * Real.sqrt (β l) - 1) / Real.sqrt (β l) by field_simp [hs.ne']]
        exact div_le_div_of_nonneg_right hf.le hs.le
    · exact Eventually.of_forall fun l => by
        have hs : 0 < Real.sqrt (β l) := Real.sqrt_pos.mpr (hp l)
        exact (div_le_iff₀ hs).mpr (Nat.floor_le (by positivity))
  have hz_top : Tendsto (fun l => (z l : ℝ)) atTop atTop := by
    have hRr : Tendsto (fun l => R l / (F * Real.sqrt (β l))) atTop atTop := by
      have hsq : Tendsto (fun l => R l ^ 2 / (F ^ 2 * β l)) atTop atTop := by
        have h1 : Tendsto (fun l => (β l / R l ^ 2)⁻¹ / F ^ 2) atTop atTop :=
          (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hh
            (Eventually.of_forall fun l => div_pos (hp l) (sq_pos_of_pos (R_pos l))))).atTop_div_const (pow_pos hF 2)
        exact h1.congr fun l => by rw [inv_div]; field_simp
      refine (Real.tendsto_sqrt_atTop.comp hsq).congr fun l => ?_
      have hR := Conjectures.EdgePublic.FerroSingleDeficitEntropy.R_pos l
      change Real.sqrt (R l ^ 2 / (F ^ 2 * β l)) = R l / (F * Real.sqrt (β l))
      rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hR.le, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hF.le]
    refine tendsto_atTop_mono' atTop ?_ (hRr.atTop_add (tendsto_const_nhds (x := (-1 : ℝ))))
    filter_upwards [hm_top.eventually_ge_atTop 1] with l hm1
    have hmp : (0 : ℝ) < m l := by exact_mod_cast hm1
    have hm_le : (m l : ℝ) ≤ F * Real.sqrt (β l) := Nat.floor_le (by positivity)
    have hdiv : (l + 3 : ℕ) < (z l + 1) * m l := by
      have h1 := Nat.div_add_mod (l + 3) (m l)
      have h2 := Nat.mod_lt (l + 3) hm1
      dsimp [z]; nlinarith
    have hdiv_r : R l < ((z l : ℝ) + 1) * (m l : ℝ) := by
      rw [show R l = ((l + 3 : ℕ) : ℝ) by unfold R; push_cast; ring]; exact_mod_cast hdiv
    have h1 : R l / (F * Real.sqrt (β l)) ≤ R l / (m l : ℝ) :=
      div_le_div_of_nonneg_left (Conjectures.EdgePublic.FerroSingleDeficitEntropy.R_pos l).le hmp hm_le
    have h2 : R l / (m l : ℝ) < (z l : ℝ) + 1 := (div_lt_iff₀ hmp).mpr hdiv_r
    linarith
  have hlim_z3 : Tendsto (fun l => (z l : ℝ) ^ 3 / Q β l) atTop (𝓝 (1 / F ^ 3)) := by
    have hzm_lim : Tendsto (fun l => ((z l : ℝ) * (m l : ℝ)) / R l) atTop (𝓝 1) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (by
          have h1 : Tendsto (fun l => 1 - 1 / (z l : ℝ)) atTop (𝓝 (1 - 0)) :=
            tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hz_top)
          rwa [sub_zero] at h1)
        tendsto_const_nhds ?_ ?_
      · filter_upwards [hz_top.eventually_ge_atTop 1, hm_top.eventually_ge_atTop 1] with l hz1 hm1
        have hdm := Nat.div_add_mod (l + 3) (m l)
        have hml := Nat.mod_lt (l + 3) hm1
        have hzmp : (l + 3 : ℝ) ≤ ((z l : ℝ) + 1) * (m l : ℝ) := by
          have : l + 3 ≤ (z l + 1) * m l := by dsimp [z]; nlinarith
          rw [show (l + 3 : ℝ) = ((l + 3 : ℕ) : ℝ) by push_cast; ring]; exact_mod_cast this
        have hR : R l = (l : ℝ) + 3 := rfl
        have hzp : (0 : ℝ) < z l := by linarith
        have hmp : (0 : ℝ) < m l := by exact_mod_cast hm1
        have hle : (z l : ℝ) * (m l : ℝ) ≤ R l := by
          have : z l * m l ≤ l + 3 := by dsimp [z]; exact Nat.div_mul_le_self _ _
          have : ((z l * m l : ℕ) : ℝ) ≤ ((l + 3 : ℕ) : ℝ) := by exact_mod_cast this
          push_cast at this; linarith
        have h1 : 1 - 1 / (z l : ℝ) ≤ (z l : ℝ) / ((z l : ℝ) + 1) := by
          rw [one_sub_div hzp.ne', div_le_div_iff₀ hzp (by linarith)]
          nlinarith
        have h2 : (z l : ℝ) / ((z l : ℝ) + 1) ≤ (z l : ℝ) * (m l : ℝ) / R l := by
          rw [div_le_div_iff₀ (by linarith) (R_pos l)]
          nlinarith [hzmp, hzp]
        linarith
      · exact Eventually.of_forall fun l => (div_le_one (R_pos l)).mpr (by
          have : z l * m l ≤ l + 3 := Nat.div_mul_le_self _ _
          have : ((z l * m l : ℕ) : ℝ) ≤ ((l + 3 : ℕ) : ℝ) := by exact_mod_cast this
          push_cast at this; exact this)
    have h1 : Tendsto (fun l => ((z l : ℝ) * (m l : ℝ) / R l) ^ 3 / ((m l : ℝ) / Real.sqrt (β l)) ^ 3)
        atTop (𝓝 (1 / F ^ 3)) := by
      have ht := (hzm_lim.pow 3).div (hratio_m.pow 3) (by positivity)
      rwa [one_pow] at ht
    refine h1.congr fun l => ?_
    have hV : (V (torus l) : ℝ) = R l ^ 3 := V_eq_R_pow l
    have hQp : Q β l = R l ^ 3 * (β l) ^ (-(3 : ℝ) / 2) := by unfold Q; rw [hV]
    have hβ_p : (β l) ^ (-(3 : ℝ) / 2) = (Real.sqrt (β l) ^ 3)⁻¹ := by
      rw [show (-(3 : ℝ) / 2) = -((3 : ℝ) / 2) by ring, Real.rpow_neg (hp l).le,
        Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (hp l).le]; norm_num
    have hms : (m l : ℝ) ≠ 0 ∨ (z l : ℝ) = 0 := by
      by_cases h : m l = 0
      · right; simp [z, h]
      · left; exact_mod_cast h
    rcases hms with hm0 | hz0
    · rw [hQp, hβ_p, div_pow, div_pow]; field_simp [hm0, (R_pos l).ne', (Real.sqrt_pos.mpr (hp l)).ne']
    · simp [hz0]
  have hlim_val : Tendsto (fun l =>
      ((z l : ℝ) ^ 3 * u + v * (((z l : ℝ) ^ 3 - (z l : ℝ) * (qb l : ℝ)) * (a : ℝ) + (z l : ℝ) * (qb l : ℝ) * (b : ℝ))) / Q β l)
      atTop (𝓝 (u / F ^ 3 + v * xc)) := by
    have hqb_lim : Tendsto (fun l => (qb l : ℝ) / (z l : ℝ) ^ 2) atTop (𝓝 t0) := by
      have hlo : Tendsto (fun l => t0 - 1 / (z l : ℝ) ^ 2) atTop (𝓝 t0) := by
        have h1 : Tendsto (fun l => t0 - 1 / (z l : ℝ) ^ 2) atTop (𝓝 (t0 - 0)) :=
          tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hz_top))
        rwa [sub_zero] at h1
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
      · filter_upwards [hz_top.eventually_ge_atTop 1] with l hz1
        have hzp : (0 : ℝ) < z l := by linarith
        have hfl_le : Nat.floor (t0 * (z l : ℝ) ^ 2) ≤ z l ^ 2 :=
          Nat.floor_le_of_le (by have := mul_le_mul_of_nonneg_right ht0_lt1.le (sq_nonneg (z l : ℝ)); simpa using this)
        have hqb_eq : qb l = Nat.floor (t0 * (z l : ℝ) ^ 2) := min_eq_right hfl_le
        rw [hqb_eq]
        have hf := Nat.sub_one_lt_floor (t0 * (z l : ℝ) ^ 2)
        rw [show t0 - 1 / (z l : ℝ) ^ 2 = (t0 * (z l : ℝ) ^ 2 - 1) / (z l : ℝ) ^ 2 by field_simp [hzp.ne']]
        exact div_le_div_of_nonneg_right hf.le (sq_nonneg _)
      · filter_upwards [hz_top.eventually_ge_atTop 1] with l hz1
        have hzp : (0 : ℝ) < z l := by linarith
        have hfl_le : Nat.floor (t0 * (z l : ℝ) ^ 2) ≤ z l ^ 2 :=
          Nat.floor_le_of_le (by have := mul_le_mul_of_nonneg_right ht0_lt1.le (sq_nonneg (z l : ℝ)); simpa using this)
        have hqb_eq : qb l = Nat.floor (t0 * (z l : ℝ) ^ 2) := min_eq_right hfl_le
        rw [hqb_eq]
        exact (div_le_iff₀ (sq_pos_of_pos hzp)).mpr (Nat.floor_le (mul_nonneg ht0_pos.le (sq_nonneg _)))
    have hcoeff : Tendsto (fun l => u + v * ((a : ℝ) + ((qb l : ℝ) / (z l : ℝ) ^ 2) * ((b : ℝ) - (a : ℝ))))
        atTop (𝓝 (u + v * (xc * F ^ 3))) := by
      have ht : Tendsto (fun l => u + v * ((a : ℝ) + ((qb l : ℝ) / (z l : ℝ) ^ 2) * ((b : ℝ) - (a : ℝ))))
          atTop (𝓝 (u + v * ((a : ℝ) + t0 * ((b : ℝ) - (a : ℝ))))) :=
        ((hqb_lim.mul_const ((b : ℝ) - (a : ℝ))).const_add (a : ℝ)).const_mul v |>.const_add u
      rwa [ht0_eq] at ht
    have hprod := hlim_z3.mul hcoeff
    rw [show (1 / F ^ 3) * (u + v * (xc * F ^ 3)) = u / F ^ 3 + v * xc by field_simp [hF.ne']] at hprod
    refine hprod.congr' ?_
    filter_upwards [hz_top.eventually_ge_atTop 1] with l hz1
    have hzp : (0 : ℝ) < z l := by linarith
    field_simp [hzp.ne']; ring
  -- Main eventual bounds: `m`, `z`, `M`, `twist`, `val`.
  have hval_ev := hlim_val.eventually (lt_mem_nhds (hy_line :
      pressure 0 - ε0 / 2 < u / F ^ 3 + v * xc))
  have hgap_z : Tendsto (fun l => 160 * Real.pi ^ 2 * F * R l ^ (-(1 : ℝ) / 5)) atTop (𝓝 0) := by
    have hRtop : Tendsto R atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (3 : ℝ)))
    have hrp : Tendsto (fun l => (R l ^ ((1 : ℝ) / 5))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 5)).comp hRtop)
    have ht := hrp.const_mul (160 * Real.pi ^ 2 * F)
    rw [mul_zero] at ht
    refine ht.congr fun l => ?_
    rw [show (-(1 : ℝ) / 5) = -((1 : ℝ) / 5) by ring, Real.rpow_neg (R_pos l).le]
  have hlog_ev : Tendsto (fun l => Real.log (200 * R l ^ 5) / R l ^ ((2 : ℝ))) atTop (𝓝 0) := by
    have hRtop : Tendsto R atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (3 : ℝ)))
    have h1 : Tendsto (fun x : ℝ => Real.log (200 * x ^ 5) / x ^ (2 : ℝ)) atTop (𝓝 0) := by
      have hl : Tendsto (fun x : ℝ => Real.log x / x ^ (2 : ℝ)) atTop (𝓝 0) :=
        (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 2)).tendsto_div_nhds_zero
      have hc : Tendsto (fun x : ℝ => Real.log 200 / x ^ (2 : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2))
      have ht := hc.add (hl.const_mul 5)
      rw [mul_zero, add_zero] at ht
      refine ht.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [Real.log_mul (by norm_num) (pow_pos hx 5).ne', Real.log_pow]; ring
    exact h1.comp hRtop
  exact ⟨hm_top, hratio_m, hz_top, hval_ev,
    hgap_z.eventually (gt_mem_nhds (show 0 < ε0 / 4 by linarith)),
    hlog_ev.eventually (gt_mem_nhds (show 0 < ε0 / 4 by linarith))⟩

private lemma b1_twist_le {l m z r qb a b : ℕ}
    (hml1 : 1 ≤ m) (hzl2 : 2 ≤ z) (hzm_eq : z * m + r = l + 3)
    (hma3 : 2 * a + 1 ≤ m ^ 3) (hmb3 : 2 * b + 1 ≤ m ^ 3)
    {x : ℝ} (ω : Fin (z + r) → ℂ)
    (hω_adj : ∀ s : Fin (z + r), ‖ω ⟨(s.val + 1) % (z + r), Nat.mod_lt _ (by omega)⟩ - ω s‖ ≤
      8 * Real.pi / ((z + r : ℕ) : ℝ)) :
    let P := mkSlabPart l m z r qb a b hml1 hzl2 hzm_eq hma3 hmb3
    let Ecr := Finset.univ.filter fun e : E (torus l) => (P.equiv.symm e.1).1 ≠ (P.equiv.symm (tip e)).1
    (∑ e ∈ Ecr, 5 * x * (1 - x) *
        ‖ω (P.slab (P.equiv.symm (tip e)).1) - ω (P.slab (P.equiv.symm e.1).1)‖ ^ 2) ≤
      80 * Real.pi ^ 2 * R l ^ 2 / ((z + r : ℕ) : ℝ) := by
  intro P Ecr
  have htwist_le : (∑ e ∈ Ecr, 5 * x * (1 - x) *
        ‖ω (P.slab (P.equiv.symm (tip e)).1) - ω (P.slab (P.equiv.symm e.1).1)‖ ^ 2) ≤
      80 * Real.pi ^ 2 * R l ^ 2 / ((z + r : ℕ) : ℝ) := by
    have hslab_of_x : ∀ y : X (torus l), P.slab (P.equiv.symm y).1 =
        if h : (y 0).val < z * m then
          ⟨(y 0).val / m, by have := Nat.div_lt_of_lt_mul (show (y 0).val < m * z by nlinarith); omega⟩
        else
          ⟨z + ((y 0).val - z * m), by have := (y 0).val_lt; omega⟩ := fun y => by
      by_cases hrem : ∃ t : Fin 3, z * m ≤ (y t).val
      · have : (P.equiv.symm y).1 = Sum.inr ⟨y, hrem⟩ := by
          have h0 : P.equiv.symm y = ⟨Sum.inr ⟨y, hrem⟩, ()⟩ := by
            change (if h : ∃ t : Fin 3, z * m ≤ (y t).val then _ else _) = _
            exact dite_eq_left hrem
          exact congrArg Sigma.fst h0
        rw [this]; rfl
      · push Not at hrem
        have hno : ¬ ∃ t : Fin 3, z * m ≤ (y t).val := not_exists.mpr fun t ht => not_lt.mpr ht (hrem t)
        have : (P.equiv.symm y).1 = Sum.inl (⟨(y 0).val / m, Nat.div_lt_of_lt_mul (by nlinarith [hrem 0])⟩,
            ⟨(y 1).val / m, Nat.div_lt_of_lt_mul (by nlinarith [hrem 1])⟩,
            ⟨(y 2).val / m, Nat.div_lt_of_lt_mul (by nlinarith [hrem 2])⟩) := by
          have h0 : P.equiv.symm y = ⟨Sum.inl (⟨(y 0).val / m, Nat.div_lt_of_lt_mul (by nlinarith [hrem 0])⟩,
              ⟨(y 1).val / m, Nat.div_lt_of_lt_mul (by nlinarith [hrem 1])⟩,
              ⟨(y 2).val / m, Nat.div_lt_of_lt_mul (by nlinarith [hrem 2])⟩),
              fun t => ⟨(y t).val % m, Nat.mod_lt _ hml1⟩⟩ := by
            change (if h : ∃ t : Fin 3, z * m ≤ (y t).val then _ else _) = _
            exact dite_eq_right hno
          exact congrArg Sigma.fst h0
        rw [this]
        change (⟨(y 0).val / m, _⟩ : Fin (z + r)) = _
        rw [dite_eq_left (hrem 0)]
    let Esl := Finset.univ.filter fun e : E (torus l) =>
      e.2 = 0 ∧ (((e.1 0).val + 1) % m = 0 ∨ z * m ≤ (e.1 0).val)
    have hpt : ∀ e ∈ Ecr, 5 * x * (1 - x) *
          ‖ω (P.slab (P.equiv.symm (tip e)).1) - ω (P.slab (P.equiv.symm e.1).1)‖ ^ 2 ≤
        if e ∈ Esl then 80 * Real.pi ^ 2 / ((z + r : ℕ) : ℝ) ^ 2 else 0 := fun e _ => by
      by_cases hsame : P.slab (P.equiv.symm (tip e)).1 = P.slab (P.equiv.symm e.1).1
      · rw [hsame, sub_self, norm_zero, zero_pow (by decide), mul_zero]
        split_ifs <;> positivity
      · have he0 : e.2 = 0 := by
          by_contra hne; apply hsame
          rw [hslab_of_x, hslab_of_x]
          have h0 : (tip e 0) = e.1 0 := by change e.1 0 + (if (0 : Fin 3) = e.2 then 1 else 0) = e.1 0; simp [Ne.symm hne]
          simp [h0]
        have hstep_x0 : (tip e 0).val = ((e.1 0).val + 1) % (l + 3) := by
          have : tip e 0 = e.1 0 + 1 := by change e.1 0 + (if (0 : Fin 3) = e.2 then 1 else 0) = e.1 0 + 1; simp [he0]
          rw [this, ZMod.val_add, ZMod.val_one'' (by omega)]
        have hmem_sl : e ∈ Esl := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he0, by
          by_contra hno; push Not at hno
          obtain ⟨hmod, hlt⟩ := hno
          have hlt' : (e.1 0).val + 1 < z * m := by
            have hd := Nat.div_add_mod ((e.1 0).val) (m)
            have hrem_lt : (e.1 0).val % m + 1 < m := by
              have h1 := Nat.mod_lt (e.1 0).val hml1
              by_contra hge; push Not at hge
              have heq_m : (e.1 0).val % m + 1 = m := by omega
              have hdiv_m : ((e.1 0).val + 1) % m = 0 := by
                rw [show (e.1 0).val + 1 = m * ((e.1 0).val / m) + ((e.1 0).val % m + 1) by omega,
                  heq_m, show m * ((e.1 0).val / m) + m = m * ((e.1 0).val / m + 1) by ring,
                  Nat.mul_mod_right]
              exact hmod hdiv_m
            have hq_lt : (e.1 0).val / m < z := Nat.div_lt_of_lt_mul (by linarith)
            nlinarith
          have htip_val : (tip e 0).val = (e.1 0).val + 1 := by rw [hstep_x0, Nat.mod_eq_of_lt (by omega)]
          apply hsame; rw [hslab_of_x, hslab_of_x, dite_eq_left (by omega), dite_eq_left hlt]
          apply Fin.ext; change (tip e 0).val / m = (e.1 0).val / m; rw [htip_val]
          rw [show (e.1 0).val + 1 = (e.1 0).val % m + 1 + ((e.1 0).val / m) * m by
            have := Nat.div_add_mod (e.1 0).val m; linarith]
          have hrem_lt : (e.1 0).val % m + 1 < m := by
            have h1 := Nat.mod_lt (e.1 0).val hml1
            by_contra hge; push Not at hge
            have heq_m : (e.1 0).val % m + 1 = m := by omega
            have hdiv_m : ((e.1 0).val + 1) % m = 0 := by
              have hda := Nat.div_add_mod (e.1 0).val m
              rw [show (e.1 0).val + 1 = m * ((e.1 0).val / m) + ((e.1 0).val % m + 1) by linarith,
                heq_m, show m * ((e.1 0).val / m) + m = m * ((e.1 0).val / m + 1) by ring,
                Nat.mul_mod_right]
            exact hmod hdiv_m
          rw [Nat.add_mul_div_right _ _ hml1, Nat.div_eq_of_lt hrem_lt, zero_add]⟩
        rw [ite_eq_left hmem_sl]
        have hsucc_sl : P.slab (P.equiv.symm (tip e)).1 =
            ⟨((P.slab (P.equiv.symm e.1).1).val + 1) % (z + r), Nat.mod_lt _ (by omega)⟩ := by
          rw [hslab_of_x, hslab_of_x]
          obtain ⟨_, hcond⟩ := (Finset.mem_filter.mp hmem_sl).2
          by_cases h0 : (e.1 0).val < z * m
          · have hmod0 : ((e.1 0).val + 1) % m = 0 := hcond.resolve_right (by omega)
            rw [dite_eq_left h0]
            have hq_eq : (e.1 0).val + 1 = ((e.1 0).val / m + 1) * m := by
              have hdm := Nat.div_add_mod (e.1 0).val m
              have h2 : (e.1 0).val % m + 1 = m := by
                have hlt_m := Nat.mod_lt (e.1 0).val hml1
                by_contra hne
                have hsm : ((e.1 0).val + 1) % m = (e.1 0).val % m + 1 := by
                  rw [show (e.1 0).val + 1 = m * ((e.1 0).val / m) + ((e.1 0).val % m + 1) by linarith,
                    Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
                omega
              nlinarith
            by_cases hlast : (e.1 0).val + 1 < z * m
            · have htv : (tip e 0).val = (e.1 0).val + 1 := by rw [hstep_x0, Nat.mod_eq_of_lt (by omega)]
              rw [dite_eq_left (by omega)]; apply Fin.ext
              change (tip e 0).val / m = ((e.1 0).val / m + 1) % (z + r)
              rw [htv, hq_eq, Nat.mul_div_cancel _ hml1, Nat.mod_eq_of_lt (by nlinarith)]
            · have hzm_eq1 : (e.1 0).val + 1 = z * m := by nlinarith
              by_cases hr0 : r = 0
              · have htv : (tip e 0).val = 0 := by rw [hstep_x0, hzm_eq1, show l + 3 = z * m by omega, Nat.mod_self]
                rw [dite_eq_left (by omega)]; apply Fin.ext
                change (tip e 0).val / m = ((e.1 0).val / m + 1) % (z + r)
                rw [htv, Nat.zero_div, hr0, add_zero]
                have hq : (e.1 0).val / m + 1 = z := by nlinarith
                rw [hq, Nat.mod_self]
              · have htv : (tip e 0).val = z * m := by rw [hstep_x0, hzm_eq1, Nat.mod_eq_of_lt (by omega)]
                rw [dite_eq_right (by omega)]; apply Fin.ext
                change z + ((tip e 0).val - z * m) = ((e.1 0).val / m + 1) % (z + r)
                rw [htv, Nat.sub_self, add_zero]
                have hq : (e.1 0).val / m + 1 = z := by nlinarith
                rw [hq, Nat.mod_eq_of_lt (by omega)]
          · rw [dite_eq_right h0]
            by_cases hlast : (e.1 0).val + 1 < l + 3
            · have htv : (tip e 0).val = (e.1 0).val + 1 := by rw [hstep_x0, Nat.mod_eq_of_lt hlast]
              rw [dite_eq_right (by omega)]; apply Fin.ext
              change z + ((tip e 0).val - z * m) = (z + ((e.1 0).val - z * m) + 1) % (z + r)
              rw [htv, Nat.mod_eq_of_lt (by omega)]; omega
            · have htv : (tip e 0).val = 0 := by
                have : (e.1 0).val + 1 = l + 3 := by have := (e.1 0).val_lt; omega
                rw [hstep_x0, this, Nat.mod_self]
              have hlt0 : (tip e 0).val < z * m := by rw [htv]; exact Nat.mul_pos (by omega) hml1
              rw [dite_eq_left hlt0]; apply Fin.ext
              change (tip e 0).val / m = (z + ((e.1 0).val - z * m) + 1) % (z + r)
              rw [htv, Nat.zero_div]
              have : z + ((e.1 0).val - z * m) + 1 = z + r := by have := (e.1 0).val_lt; omega
              rw [this, Nat.mod_self]
        rw [hsucc_sl]
        have hstep := pow_le_pow_left₀ (norm_nonneg _) (hω_adj (P.slab (P.equiv.symm e.1).1)) 2
        have h54 : 5 * x * (1 - x) ≤ 5 / 4 := by nlinarith [sq_nonneg (x - 1 / 2)]
        have hsq : (8 * Real.pi / ((z + r : ℕ) : ℝ)) ^ 2 = 64 * Real.pi ^ 2 / ((z + r : ℕ) : ℝ) ^ 2 := by ring
        calc 5 * x * (1 - x) * ‖ω ⟨((P.slab (P.equiv.symm e.1).1).val + 1) % (z + r), _⟩ - ω _‖ ^ 2
            ≤ (5 / 4) * (64 * Real.pi ^ 2 / ((z + r : ℕ) : ℝ) ^ 2) :=
                mul_le_mul h54 (hstep.trans_eq hsq) (sq_nonneg _) (by norm_num)
          _ = 80 * Real.pi ^ 2 / ((z + r : ℕ) : ℝ) ^ 2 := by ring
    have hEsl_card : Esl.card ≤ (z + r) * (l + 3) ^ 2 := by
      let Sx := Finset.univ.filter fun u : ZMod (l + 3) => (u.val + 1) % m = 0 ∨ z * m ≤ u.val
      have hSx_le : Sx.card ≤ (z + r) := by
        let S1 := (Finset.range (z)).image fun j : ℕ => ((j * m + (m - 1) : ℕ) : ZMod (l + 3))
        let S2 := (Finset.range (r)).image fun j : ℕ => ((z * m + j : ℕ) : ZMod (l + 3))
        have hsub : Sx ⊆ S1 ∪ S2 := fun u hu => by
          rcases (Finset.mem_filter.mp hu).2 with hmod | hge
          · by_cases h0 : u.val < z * m
            · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u.val / m,
                Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (by linarith)), ?_⟩)
              have hrem : u.val % m = m - 1 := by
                have hd := Nat.div_add_mod u.val (m)
                have hlt := Nat.mod_lt u.val hml1
                by_contra hne
                have : (u.val + 1) % m = u.val % m + 1 := by
                  rw [show u.val + 1 = m * (u.val / m) + (u.val % m + 1) by omega,
                    Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
                omega
              have heq_u : u.val / m * m + (m - 1) = u.val := by
                have hd2 := Nat.div_add_mod u.val m; rw [Nat.mul_comm] at hd2; omega
              rw [heq_u, ZMod.natCast_zmod_val]
            · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u.val - z * m,
                Finset.mem_range.mpr (by have := u.val_lt; omega), ?_⟩)
              rw [show z * m + (u.val - z * m) = u.val by omega, ZMod.natCast_zmod_val]
          · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u.val - z * m,
              Finset.mem_range.mpr (by have := u.val_lt; omega), ?_⟩)
            rw [show z * m + (u.val - z * m) = u.val by omega, ZMod.natCast_zmod_val]
        calc Sx.card ≤ (S1 ∪ S2).card := Finset.card_le_card hsub
          _ ≤ S1.card + S2.card := Finset.card_union_le _ _
          _ ≤ z + r := Nat.add_le_add (Finset.card_image_le.trans_eq (Finset.card_range _))
                (Finset.card_image_le.trans_eq (Finset.card_range _))
      have hemb : Esl.card ≤ (Sx ×ˢ (Finset.univ : Finset (ZMod (l + 3) × ZMod (l + 3)))).card :=
        Finset.card_le_card_of_injOn (fun e => (e.1 0, e.1 1, e.1 2))
          (fun e he => Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2.2⟩, Finset.mem_univ _⟩)
          (fun e1 h1 e2 h2 he => Prod.ext (funext fun t => by
            fin_cases t
            · exact congrArg Prod.fst he
            · exact congrArg (fun p => p.2.1) he
            · exact congrArg (fun p => p.2.2) he)
            ((Finset.mem_filter.mp h1).2.1.trans (Finset.mem_filter.mp h2).2.1.symm))
      calc Esl.card ≤ Sx.card * (l + 3) ^ 2 := by simpa [Finset.card_product, ZMod.card, sq] using hemb
        _ ≤ (z + r) * (l + 3) ^ 2 := Nat.mul_le_mul_right _ hSx_le
    calc ∑ e ∈ Ecr, _ ≤ ∑ e ∈ Ecr, (if e ∈ Esl then 80 * Real.pi ^ 2 / ((z + r : ℕ) : ℝ) ^ 2 else 0) := Finset.sum_le_sum hpt
      _ ≤ ∑ e ∈ Esl, (80 * Real.pi ^ 2 / ((z + r : ℕ) : ℝ) ^ 2) := by
          rw [← Finset.sum_filter]
          exact Finset.sum_le_sum_of_subset_of_nonneg (fun e he => (Finset.mem_filter.mp he).2) fun _ _ _ => by positivity
      _ = (Esl.card : ℝ) * (80 * Real.pi ^ 2 / ((z + r : ℕ) : ℝ) ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (((z + r : ℕ) : ℝ) * R l ^ 2) * (80 * Real.pi ^ 2 / ((z + r : ℕ) : ℝ) ^ 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hcast : (Esl.card : ℝ) ≤ (((z + r) * (l + 3) ^ 2 : ℕ) : ℝ) := by exact_mod_cast hEsl_card
          rw [Nat.cast_mul, Nat.cast_pow] at hcast
          rw [show R l = ((l + 3 : ℕ) : ℝ) by unfold R; push_cast; ring]; exact hcast
      _ = 80 * Real.pi ^ 2 * R l ^ 2 / ((z + r : ℕ) : ℝ) := by
          have hz'p : (0 : ℝ) < ((z + r : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < z + r)
          field_simp [hz'p.ne']
  -- Lower bound each term in `hW_lb` via `block_proj_energy_bound` + `cube_eInt_dB_eq_form`!
  exact htwist_le

private lemma mkSlabPart_cube_en {l ml zl rl qbl a b : ℕ}
    (hml1 : 1 ≤ ml) (hzl2 : 2 ≤ zl) (hzm_eq : zl * ml + rl = l + 3)
    (hma3 : 2 * a + 1 ≤ ml ^ 3) (hmb3 : 2 * b + 1 ≤ ml ^ 3)
    (j : Fin zl × Fin zl × Fin zl)
    (φ : ∀ i : (mkSlabPart l ml zl rl qbl a b hml1 hzl2 hzm_eq hma3 hmb3).Idx,
      Finset ((mkSlabPart l ml zl rl qbl a b hml1 hzl2 hzm_eq hma3 hmb3).site i) → ℝ) :
    let P := mkSlabPart l ml zl rl qbl a b hml1 hzl2 hzm_eq hma3 hmb3
    letI : Fintype (P.site (Sum.inl j)) := P.fintypeSite (Sum.inl j)
    letI : DecidableEq (P.site (Sum.inl j)) := P.decEqSite (Sum.inl j)
    let Ecr := Finset.univ.filter fun e : E (torus l) => (P.equiv.symm e.1).1 ≠ (P.equiv.symm (tip e)).1
    ((1 / 4 : ℝ) * ∑ e : E (torus l), P.edgeIntEnergy φ (Sum.inl j) e +
      (1 / 2 : ℝ) * ∑ e ∈ Ecr, ∑ S ∈ Finset.univ.filter (fun S : Finset (P.site (Sum.inl j)) =>
        (∃ x, P.equiv ⟨Sum.inl j, x⟩ = e.1 ∧ x ∈ S) ∨ (∃ x, P.equiv ⟨Sum.inl j, x⟩ = tip e ∧ x ∈ S)),
        φ (Sum.inl j) S ^ 2) =
    (1 / 4 : ℝ) * ∑ e : E (rectBox (fun _ => ml)),
      ∑ A : Config (rectBox (fun _ => ml)), (φ (Sum.inl j) (exchange e A) - φ (Sum.inl j) A) ^ 2 +
    ∑ A : Config (rectBox (fun _ => ml)), deficitWall (rectBox (fun _ => ml)) A * φ (Sum.inl j) A ^ 2 := by
  intro P Ecr
  have hto : ∀ (u' : X (rectBox (fun _ => ml))) (t : Fin 3),
      P.equiv ⟨Sum.inl j, u'⟩ t =
        (((if t = 0 then j.1.val else if t = 1 then j.2.1.val else j.2.2.val) * ml + (u' t).val : ℕ) : ZMod (l + 3)) :=
    fun _ _ => rfl
  have hmap : ∀ (u : X (rectBox (fun _ => ml))) (d : Fin 3) (h : (u d).val + 1 < ml),
      P.equiv ⟨Sum.inl j, Function.update u d ⟨(u d).val + 1, h⟩⟩ = tip (P.equiv ⟨Sum.inl j, u⟩, d) := fun u d h => by
    funext t
    have h1 := hto (Function.update u d ⟨(u d).val + 1, h⟩) t
    have h2 := hto u t
    have htip : tip (P.equiv ⟨Sum.inl j, u⟩, d) t = P.equiv ⟨Sum.inl j, u⟩ t + if t = d then 1 else 0 := rfl
    refine Eq.trans h1 (Eq.trans ?_ (by rw [htip, h2]))
    by_cases ht : t = d
    · subst ht
      have hfu : Function.update u t ⟨(u t).val + 1, h⟩ t = ⟨(u t).val + 1, h⟩ := Function.update_self t _ u
      rw [hfu, ite_eq_left rfl]
      change (((if t = 0 then j.1.val else if t = 1 then j.2.1.val else j.2.2.val) * ml + ((u t).val + 1) : ℕ) : ZMod (l + 3)) =
        (((if t = 0 then j.1.val else if t = 1 then j.2.1.val else j.2.2.val) * ml + (u t).val : ℕ) : ZMod (l + 3)) + 1
      push_cast; ring
    · have hfu : Function.update u d ⟨(u d).val + 1, h⟩ t = u t := Function.update_of_ne ht _ u
      rw [hfu, ite_eq_right ht, add_zero]
  have hq_lt : ∀ d : Fin 3, (if d = 0 then j.1.val else if d = 1 then j.2.1.val else j.2.2.val) < zl := fun d => by
    cases d with | mk n hn => interval_cases n <;> simp [j.1.isLt, j.2.1.isLt, j.2.2.isLt]
  have hcoord : ∀ (u : X (rectBox (fun _ => ml))) (d : Fin 3),
      (P.equiv ⟨Sum.inl j, u⟩ d).val =
        (if d = 0 then j.1.val else if d = 1 then j.2.1.val else j.2.2.val) * ml + (u d).val := fun u d => by
    set q := if d = 0 then j.1.val else if d = 1 then j.2.1.val else j.2.2.val
    have hql : q < zl := hq_lt d
    have hlt : q * ml + (u d).val < l + 3 := by
      have h1 := (slabIdx_cube hml1 (⟨q, hql⟩ : Fin zl) (u d)).1; dsimp only at h1; omega
    rw [hto]; exact ZMod.val_natCast_of_lt hlt
  have hbdry : ∀ (u : X (rectBox (fun _ => ml))) (d : Fin 3), (u d).val + 1 = ml →
      (P.equiv.symm (tip (P.equiv ⟨Sum.inl j, u⟩, d))).1 ≠ Sum.inl j := fun u d heq he => by
    set q := if d = 0 then j.1.val else if d = 1 then j.2.1.val else j.2.2.val
    have hql : q < zl := hq_lt d
    have htv : (tip (P.equiv ⟨Sum.inl j, u⟩, d) d).val = (q + 1) * ml % (l + 3) := by
      have htd : tip (P.equiv ⟨Sum.inl j, u⟩, d) d = P.equiv ⟨Sum.inl j, u⟩ d + 1 := by
        unfold tip; change (P.equiv ⟨Sum.inl j, u⟩ d) + (if d = d then 1 else 0) = _; simp
      rw [htd, ZMod.val_add, ZMod.val_one'' (by omega), hcoord u d]
      congr 1; nlinarith [show q = if d = 0 then j.1.val else if d = 1 then j.2.1.val else j.2.2.val from rfl]
    cases hs : P.equiv.symm (tip (P.equiv ⟨Sum.inl j, u⟩, d)) with | mk i' s' =>
    have hi' : i' = Sum.inl j := by simpa [hs] using he
    subst hi'
    have hback : P.equiv ⟨Sum.inl j, s'⟩ = tip (P.equiv ⟨Sum.inl j, u⟩, d) := by
      have h0 := P.equiv.apply_symm_apply (tip (P.equiv ⟨Sum.inl j, u⟩, d)); rwa [hs] at h0
    have hcon := congrArg ZMod.val (congrFun hback d)
    rw [hcoord s' d, htv] at hcon
    have hcs : q * ml + (s' d).val = (q + 1) * ml % (l + 3) := hcon
    have hslt : (s' d).val < ml := (s' d).isLt
    by_cases hlast : q + 1 < zl
    · rw [Nat.mod_eq_of_lt (by nlinarith)] at hcs; nlinarith
    · have hqeq : q + 1 = zl := by omega
      by_cases hr0 : rl = 0
      · rw [show (q + 1) * ml = l + 3 by nlinarith, Nat.mod_self] at hcs; nlinarith
      · have hrl_pos : 0 < rl := Nat.pos_of_ne_zero hr0
        rw [Nat.mod_eq_of_lt (by nlinarith)] at hcs; nlinarith
  have hbdry_in : ∀ (u : X (rectBox (fun _ => ml))) (d : Fin 3), (u d).val = 0 →
      (P.equiv.symm (fun t : Fin 3 => P.equiv ⟨Sum.inl j, u⟩ t - if t = d then 1 else 0)).1 ≠ Sum.inl j := fun u d h0 he => by
    set q := if d = 0 then j.1.val else if d = 1 then j.2.1.val else j.2.2.val
    have hql : q < zl := hq_lt d
    let prev : X (torus l) := fun t : Fin 3 => P.equiv ⟨Sum.inl j, u⟩ t - if t = d then 1 else 0
    cases hs : P.equiv.symm prev with | mk i' s' =>
    have hi' : i' = Sum.inl j := by simpa [hs, prev] using he
    subst hi'
    have hback : P.equiv ⟨Sum.inl j, s'⟩ = prev := by
      have h0 := P.equiv.apply_symm_apply prev; rwa [hs] at h0
    have hadd := congrArg (fun x : ZMod (l + 3) => x + 1) (congrFun hback d)
    simp only [prev, ite_true, sub_add_cancel] at hadd
    have hcon := congrArg ZMod.val hadd
    rw [ZMod.val_add, ZMod.val_one'' (by omega), hcoord s' d, hcoord u d, h0, add_zero] at hcon
    have hcs : (q * ml + (s' d).val + 1) % (l + 3) = q * ml := hcon
    have hslt : (s' d).val < ml := (s' d).isLt
    by_cases hlast : q * ml + (s' d).val + 1 < l + 3
    · rw [Nat.mod_eq_of_lt hlast] at hcs; omega
    · rw [show q * ml + (s' d).val + 1 = l + 3 by nlinarith, Nat.mod_self] at hcs; nlinarith
  have hform := cube_eInt_dB_eq_form P (Sum.inl j) (Equiv.refl (X (rectBox (fun _ => ml)))) hmap hbdry hbdry_in φ
  have hform' :
      letI : Fintype (P.site (Sum.inl j)) := P.fintypeSite (Sum.inl j)
      letI : DecidableEq (P.site (Sum.inl j)) := P.decEqSite (Sum.inl j)
      (1 / 4 : ℝ) * ∑ e : E (torus l), P.edgeIntEnergy φ (Sum.inl j) e +
      (1 / 2 : ℝ) * ∑ e ∈ Ecr, ∑ S ∈ Finset.univ.filter (fun S : Finset (P.site (Sum.inl j)) =>
        (∃ a, P.equiv ⟨Sum.inl j, a⟩ = e.1 ∧ a ∈ S) ∨ (∃ a, P.equiv ⟨Sum.inl j, a⟩ = tip e ∧ a ∈ S)),
        φ (Sum.inl j) S ^ 2 =
      (1 / 4 : ℝ) * ∑ e : E (rectBox (fun _ => ml)),
        ∑ A : Config (rectBox (fun _ => ml)), (φ (Sum.inl j) (exchange e A) - φ (Sum.inl j) A) ^ 2 +
      ∑ A : Config (rectBox (fun _ => ml)), deficitWall (rectBox (fun _ => ml)) A * φ (Sum.inl j) A ^ 2 := by
    have hs := hform.symm
    refine hs.trans ?_
    have h_img_eq : ∀ {α : Type} (inst : DecidableEq α) (S : Finset α),
        @Finset.image α α inst (⇑(Equiv.refl α)) S = S := fun inst S =>
      Finset.ext fun y => by
        rw [@Finset.mem_image _ _ inst]
        exact ⟨fun ⟨a, ha, he⟩ => by cases he; exact ha, fun hy => ⟨y, hy, rfl⟩⟩
    congr 1
    · congr 1; exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun A _ =>
        congrArg (· ^ 2) (congrArg₂ (· - ·)
          (congrArg (φ (Sum.inl j)) (h_img_eq (P.decEqSite (Sum.inl j)) (exchange e A)))
          (congrArg (φ (Sum.inl j)) (h_img_eq (P.decEqSite (Sum.inl j)) A)))
    · exact Finset.sum_congr rfl fun A _ =>
        congrArg (deficitWall (rectBox (fun _ => ml)) A * ·)
          (congrArg (· ^ 2) (congrArg (φ (Sum.inl j)) (h_img_eq (P.decEqSite (Sum.inl j)) A)))
  exact hform'

private lemma b1_K_ge {l ml zl rl qbl a b p : ℕ} {x : ℝ} {ω : Fin (zl + rl) → ℂ}
    (h2p : 2 * p ≤ V (torus l))
    (hml1 : 1 ≤ ml) (hzl2 : 2 ≤ zl) (hzm_eq : zl * ml + rl = l + 3)
    (hma3 : 2 * a + 1 ≤ ml ^ 3) (hmb3 : 2 * b + 1 ≤ ml ^ 3)
    (hM_pos : 0 < ((mkSlabPart l ml zl rl qbl a b hml1 hzl2 hzm_eq hma3 hmb3).totalM : ℝ))
    (hM_sum_eq : (∑ s : Fin (zl + rl), (mkSlabPart l ml zl rl qbl a b hml1 hzl2 hzm_eq hma3 hmb3).slabM s : ℝ) =
      ((mkSlabPart l ml zl rl qbl a b hml1 hzl2 hzm_eq hma3 hmb3).totalM : ℝ))
    (hIg_lo : 1 / (200 * (∑ s : Fin (zl + rl), (mkSlabPart l ml zl rl qbl a b hml1 hzl2 hzm_eq hma3 hmb3).slabM s : ℝ) *
        Real.sqrt (∑ s : Fin (zl + rl), (mkSlabPart l ml zl rl qbl a b hml1 hzl2 hzm_eq hma3 hmb3).slabM s : ℝ)) ≤
      (hopfInt (fun α β γ => (star (su2 α β γ 0 0)) ^ (V (torus l) - 2 * p) *
        ∏ s : Fin (zl + rl), (polyF x (ω s) α β γ) ^ (mkSlabPart l ml zl rl qbl a b hml1 hzl2 hzm_eq hma3 hmb3).slabM s)).re)
    (hIg_pos : 0 < (hopfInt (fun α β γ => (star (su2 α β γ 0 0)) ^ (V (torus l) - 2 * p) *
        ∏ s : Fin (zl + rl), (polyF x (ω s) α β γ) ^ (mkSlabPart l ml zl rl qbl a b hml1 hzl2 hzm_eq hma3 hmb3).slabM s)).re) :
    (200 * R l ^ 5)⁻¹ ≤ ((V (torus l) - 2 * p + 1 : ℕ) : ℝ) *
      (hopfInt (fun α' β' γ' => (star (su2 α' β' γ' 0 0)) ^ (V (torus l) - 2 * p) *
        ∏ s : Fin (zl + rl), (polyF x (ω s) α' β' γ') ^ (mkSlabPart l ml zl rl qbl a b hml1 hzl2 hzm_eq hma3 hmb3).slabM s)).re := by
  let P := mkSlabPart l ml zl rl qbl a b hml1 hzl2 hzm_eq hma3 hmb3
  have hM_le_V : (P.totalM : ℝ) ≤ R l ^ 3 := by
    have h1 : P.totalM ≤ V (torus l) := by rw [P.totalM_eq]; omega
    rw [← V_eq_R_pow l]; exact_mod_cast h1
  have hM_le_r : (∑ s : Fin (zl + rl), P.slabM s : ℝ) ≤ R l ^ 3 := by rw [hM_sum_eq]; exact hM_le_V
  have hsqrt_le : Real.sqrt (∑ s : Fin (zl + rl), P.slabM s : ℝ) ≤ R l ^ 2 := by
    have hR1 : (1 : ℝ) ≤ R l := by unfold R; linarith [Nat.cast_nonneg (α := ℝ) l]
    calc _ ≤ Real.sqrt (R l ^ 3) := Real.sqrt_le_sqrt hM_le_r
      _ ≤ Real.sqrt (R l ^ 4) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (R l)])
      _ = R l ^ 2 := by rw [show R l ^ 4 = (R l ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _)]
  have hden_le : 200 * (∑ s : Fin (zl + rl), P.slabM s : ℝ) * Real.sqrt (∑ s : Fin (zl + rl), P.slabM s : ℝ) ≤ 200 * R l ^ 5 := by
    have h1 := mul_le_mul hM_le_r hsqrt_le (Real.sqrt_nonneg _) (pow_nonneg (R_pos l).le 3)
    linarith only [h1, show R l ^ 3 * R l ^ 2 = R l ^ 5 by ring]
  have h1_le : (1 : ℝ) ≤ ((V (torus l) - 2 * p + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos _)
  have hinv_le : (200 * R l ^ 5)⁻¹ ≤ 1 / (200 * (∑ s : Fin (zl + rl), P.slabM s : ℝ) * Real.sqrt (∑ s : Fin (zl + rl), P.slabM s : ℝ)) := by
    rw [one_div]; refine inv_anti₀ ?_ hden_le
    have hsp : (0 : ℝ) < (∑ s : Fin (zl + rl), P.slabM s : ℝ) := by rwa [hM_sum_eq]
    exact mul_pos (mul_pos (by norm_num) hsp) (Real.sqrt_pos.mpr hsp)
  calc (200 * R l ^ 5)⁻¹
      ≤ 1 / (200 * (∑ s : Fin (zl + rl), P.slabM s : ℝ) * Real.sqrt (∑ s : Fin (zl + rl), P.slabM s : ℝ)) := hinv_le
    _ ≤ (hopfInt _).re := hIg_lo
    _ = 1 * (hopfInt _).re := (one_mul _).symm
    _ ≤ ((V (torus l) - 2 * p + 1 : ℕ) : ℝ) * (hopfInt _).re := mul_le_mul_of_nonneg_right h1_le hIg_pos.le

private lemma b1_assemble {l ml zl rl qbl a b p : ℕ} {t u v x : ℝ} {Ca Cb : ℝ}
    (ht : 0 < t) (h2p : 2 * p ≤ V (torus l))
    (hml1 : 1 ≤ ml) (hzl2 : 2 ≤ zl) (hzm_eq : zl * ml + rl = l + 3)
    (hma3 : 2 * a + 1 ≤ ml ^ 3) (hmb3 : 2 * b + 1 ≤ ml ^ 3)
    (hEa : EarnB (rectBox (fun _ => ml)) t a (u + v * (a : ℝ)) Ca)
    (hEb : EarnB (rectBox (fun _ => ml)) t b (u + v * (b : ℝ)) Cb)
    (hx_lo : 0 ≤ x) (hx_hi : x ≤ 1 / 2)
    (ω : Fin (zl + rl) → ℂ) (hω_n : ∀ s, ‖ω s‖ = 1)
    (hM_pos : 0 < ((mkSlabPart l ml zl rl qbl a b hml1 hzl2 hzm_eq hma3 hmb3).totalM : ℝ))
    (hM_sum_eq : (∑ s : Fin (zl + rl), (mkSlabPart l ml zl rl qbl a b hml1 hzl2 hzm_eq hma3 hmb3).slabM s : ℝ) =
      ((mkSlabPart l ml zl rl qbl a b hml1 hzl2 hzm_eq hma3 hmb3).totalM : ℝ))
    (htotalD_eq : (mkSlabPart l ml zl rl qbl a b hml1 hzl2 hzm_eq hma3 hmb3).totalD = zl * (qbl * b + (zl ^ 2 - qbl) * a))
    (hqbl_le : qbl ≤ zl ^ 2)
    (h2d_le_p : 2 * (mkSlabPart l ml zl rl qbl a b hml1 hzl2 hzm_eq hma3 hmb3).totalD ≤ p)
    (hIg_lo : 1 / (200 * (∑ s : Fin (zl + rl), (mkSlabPart l ml zl rl qbl a b hml1 hzl2 hzm_eq hma3 hmb3).slabM s : ℝ) *
        Real.sqrt (∑ s : Fin (zl + rl), (mkSlabPart l ml zl rl qbl a b hml1 hzl2 hzm_eq hma3 hmb3).slabM s : ℝ)) ≤
      (hopfInt (fun α β γ => (star (su2 α β γ 0 0)) ^ (V (torus l) - 2 * p) *
        ∏ s : Fin (zl + rl), (polyF x (ω s) α β γ) ^ (mkSlabPart l ml zl rl qbl a b hml1 hzl2 hzm_eq hma3 hmb3).slabM s)).re)
    (hdel_bd : ∀ s1 s2 : Fin (zl + rl),
      ‖hopfInt (fun α β γ => (star (su2 α β γ 0 0)) ^ (V (torus l) - 2 * p) *
        ∏ s : Fin (zl + rl), (polyF x (ω s) α β γ) ^
          ((mkSlabPart l ml zl rl qbl a b hml1 hzl2 hzm_eq hma3 hmb3).slabM s -
            (if s = s1 then 1 else 0) - (if s = s2 then 1 else 0)))‖ ≤
      10 * (hopfInt (fun α β γ => (star (su2 α β γ 0 0)) ^ (V (torus l) - 2 * p) *
        ∏ s : Fin (zl + rl), (polyF x (ω s) α β γ) ^ (mkSlabPart l ml zl rl qbl a b hml1 hzl2 hzm_eq hma3 hmb3).slabM s)).re)
    (hIg_pos : 0 < (hopfInt (fun α β γ => (star (su2 α β γ 0 0)) ^ (V (torus l) - 2 * p) *
        ∏ s : Fin (zl + rl), (polyF x (ω s) α β γ) ^ (mkSlabPart l ml zl rl qbl a b hml1 hzl2 hzm_eq hma3 hmb3).slabM s)).re)
    (htwist_le : (∑ e ∈ Finset.univ.filter (fun e : E (torus l) =>
          ((mkSlabPart l ml zl rl qbl a b hml1 hzl2 hzm_eq hma3 hmb3).equiv.symm e.1).1 ≠
          ((mkSlabPart l ml zl rl qbl a b hml1 hzl2 hzm_eq hma3 hmb3).equiv.symm (tip e)).1),
        5 * x * (1 - x) * ‖ω ((mkSlabPart l ml zl rl qbl a b hml1 hzl2 hzm_eq hma3 hmb3).slab
          ((mkSlabPart l ml zl rl qbl a b hml1 hzl2 hzm_eq hma3 hmb3).equiv.symm (tip e)).1) -
          ω ((mkSlabPart l ml zl rl qbl a b hml1 hzl2 hzm_eq hma3 hmb3).slab
          ((mkSlabPart l ml zl rl qbl a b hml1 hzl2 hzm_eq hma3 hmb3).equiv.symm e.1).1)‖ ^ 2) ≤
      80 * Real.pi ^ 2 * R l ^ 2 / ((zl + rl : ℕ) : ℝ)) :
    (200 * R l ^ 5)⁻¹ * Real.exp ((zl : ℝ) ^ 3 * u + v * (((zl : ℝ) ^ 3 - (zl : ℝ) * (qbl : ℝ)) * (a : ℝ) +
        (zl : ℝ) * (qbl : ℝ) * (b : ℝ)) - t * (80 * Real.pi ^ 2 * R l ^ 2 / ((zl + rl : ℕ) : ℝ))) ≤
      W (torus l) t p := by
  let P := mkSlabPart l ml zl rl qbl a b hml1 hzl2 hzm_eq hma3 hmb3
  let Ecr := Finset.univ.filter fun e : E (torus l) => (P.equiv.symm e.1).1 ≠ (P.equiv.symm (tip e)).1
  obtain ⟨Ia, _, fa, ca, hta0, hba0, hca0, hfa0, hsum_a0⟩ := hEa
  obtain ⟨Ib, _, fb, cb, htb0, hbb0, hcb0, hfb0, hsum_b0⟩ := hEb
  let Ia' := {i : Ia // 0 < mass (fa i)}
  let Ib' := {i : Ib // 0 < mass (fb i)}
  let J0 : Bool → Type := fun | true => Ib' | false => Ia'
  let instJ0 : ∀ b0 : Bool, Fintype (J0 b0) := fun | true => inferInstance | false => inferInstance
  let bIdx : Fin (zl) × Fin (zl) × Fin (zl) → Bool := fun j => decide (j.2.1.val * zl + j.2.2.val < qbl)
  let f0 : ∀ b0 : Bool, J0 b0 → Config (rectBox (fun _ => ml)) → ℝ := fun | true, ji => fb ji.1 | false, ji => fa ji.1
  let c0 : ∀ b0 : Bool, J0 b0 → ℝ := fun | true, ji => cb ji.1 | false, ji => ca ji.1
  let J : P.Idx → Type := fun | Sum.inl j => J0 (bIdx j) | Sum.inr _ => Unit
  letI : ∀ i : P.Idx, Fintype (J i) := fun | Sum.inl j => instJ0 (bIdx j) | Sum.inr _ => inferInstanceAs (Fintype Unit)
  let φR_all : ∀ i : P.Idx, J i → Finset (P.site i) → ℝ := fun | Sum.inl j, ji => f0 (bIdx j) ji | Sum.inr _, _ => fun S => if S = ∅ then 1 else 0
  let c_all : ∀ i : P.Idx, J i → ℝ := fun | Sum.inl j, ji => c0 (bIdx j) ji | Sum.inr _, _ => 0
  have hrot_u : ∀ s, (rotMat x (ω s))ᴴ * rotMat x (ω s) = 1 :=
    fun s => rotMat_unitary hx_lo (by linarith) (hω_n s)
  let ψ_blk : ∀ i : P.Idx, J i → Finset (P.site i) → ℂ :=
    fun i ji => actAllB (rotMat x (ω (P.slab i))) (fun S => (φR_all i ji S : ℂ))
  have hb_blk : ∀ i (v : Finset (P.site i) → ℂ),
      ∑ ji : J i, ‖cinnerB v (ψ_blk i ji)‖ ^ 2 ≤ (cinnerB v v).re := fun i v => by
    refine bessel_real_to_complex_unitary (rotMat x (ω (P.slab i))) (hrot_u (P.slab i)) (φR_all i) ?_ v
    intro w; cases i with
    | inl j =>
      have hbb_bool : ∀ (b0 : Bool) (w0 : Finset (X (rectBox (fun _ => ml))) → ℝ),
          ∑ ji : J0 b0, (∑ S, w0 S * f0 b0 ji S) ^ 2 ≤ ∑ S, w0 S * w0 S := fun b0 w0 => by
        cases b0 with
        | true =>
          have he1 : ∑ ji : Ib', (∑ S, w0 S * fb ji.1 S) ^ 2 ≤ ∑ ji : Ib, dotProduct w0 (fb ji) ^ 2 := by
            rw [show (∑ ji : Ib', (∑ S, w0 S * fb ji.1 S) ^ 2) =
                ∑ ji ∈ Finset.univ.filter (fun ji : Ib => 0 < mass (fb ji)), dotProduct w0 (fb ji) ^ 2 from
              Finset.sum_bij (fun ji _ => ji.1) (fun ji _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ji.2⟩)
                (fun _ _ _ _ he => Subtype.ext he) (fun ji hj => ⟨⟨ji, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
          exact he1.trans (hbb0 w0)
        | false =>
          have he1 : ∑ ji : Ia', (∑ S, w0 S * fa ji.1 S) ^ 2 ≤ ∑ ji : Ia, dotProduct w0 (fa ji) ^ 2 := by
            rw [show (∑ ji : Ia', (∑ S, w0 S * fa ji.1 S) ^ 2) =
                ∑ ji ∈ Finset.univ.filter (fun ji : Ia => 0 < mass (fa ji)), dotProduct w0 (fa ji) ^ 2 from
              Finset.sum_bij (fun ji _ => ji.1) (fun ji _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ji.2⟩)
                (fun _ _ _ _ he => Subtype.ext he) (fun ji hj => ⟨⟨ji, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
          exact he1.trans (hba0 w0)
      exact hbb_bool (bIdx j) w
    | inr _ =>
      have hru : ∀ (w0 : Finset Unit → ℝ),
          ∑ _ji : Unit, (∑ S : Finset Unit, w0 S * if S = ∅ then (1 : ℝ) else 0) ^ 2 ≤ ∑ S : Finset Unit, w0 S * w0 S := fun w0 => by
        rw [Fintype.sum_unique]
        have h1 : (∑ S : Finset Unit, w0 S * if S = ∅ then (1 : ℝ) else 0) = w0 ∅ := by simp
        rw [h1, sq]
        exact Finset.single_le_sum (fun S _ => mul_self_nonneg (w0 S)) (Finset.mem_univ ∅)
      exact hru w
  let ψ_fam : (∀ i : P.Idx, J i) → CState l := fun α => P.prodState (fun i => ψ_blk i (α i))
  have hb_fam := P.prodState_bessel ψ_blk hb_blk
  have hW_lb := projS_W_lower h2p ht.le ψ_fam hb_fam
  -- Bound `twist` on all cross-slab edges (passed in as `htwist_le`)!
  let Ecr := Finset.univ.filter fun e : E (torus l) => (P.equiv.symm e.1).1 ≠ (P.equiv.symm (tip e)).1
  have hterm_ge : ∀ α : (∀ i : P.Idx, J i),
      ((V (torus l) - 2 * p + 1 : ℕ) : ℝ) * (hopfInt (fun α' β' γ' => (star (su2 α' β' γ' 0 0)) ^ (V (torus l) - 2 * p) *
        ∏ s : Fin ((zl + rl)), (polyF x (ω s) α' β' γ') ^ P.slabM s)).re *
      (∏ i : P.Idx, ∑ S : Finset (P.site i), φR_all i (α i) S ^ 2) *
      Real.exp (-∑ i : P.Idx, c_all i (α i) - t * (80 * Real.pi ^ 2 * R l ^ 2 / ((zl + rl : ℕ) : ℝ))) ≤
      if cnormSq (projS l p (ψ_fam α)) = 0 then (0 : ℝ) else
        cnormSq (projS l p (ψ_fam α)) * Real.exp (-t * (hFormC (projS l p (ψ_fam α)) / cnormSq (projS l p (ψ_fam α)))) :=
    fun α => by
      have hsupp_α : ∀ i (S : Finset (P.site i)), S.card ≠ P.deg i → φR_all i (α i) S = 0 := fun i S hS => by
        cases i with
        | inl j =>
          have hs_bool : ∀ (b0 : Bool) (ji : J0 b0) (S0 : Finset (X (rectBox (fun _ => ml)))),
              S0.card ≠ (if b0 = true then b else a) → f0 b0 ji S0 = 0 := fun b0 ji S0 hS0 => by
            cases b0 with
            | true => exact (htb0 ji.1).1 S0 hS0
            | false => exact (hta0 ji.1).1 S0 hS0
          refine hs_bool (bIdx j) (α (Sum.inl j)) S ?_
          rw [show (if bIdx j = true then b else a) = if j.2.1.val * zl + j.2.2.val < qbl then b else a by
            dsimp [bIdx]; by_cases hc : j.2.1.val * zl + j.2.2.val < qbl <;> simp [hc]]
          exact hS
        | inr _ =>
          change (if S = ∅ then (1 : ℝ) else 0) = 0
          have hne : S ≠ ∅ := fun e => hS (by rw [e]; exact Finset.card_empty)
          rw [ite_eq_right hne]
      have htop_α : ∀ i, LpB (fun S => (φR_all i (α i) S : ℂ)) = 0 := fun i => by
        cases i with
        | inl j =>
          have ht_bool : ∀ (b0 : Bool) (ji : J0 b0), LpB (fun S => (f0 b0 ji S : ℂ)) = 0 := fun b0 ji => by
            cases b0 with
            | true => exact top_to_LpB (htb0 ji.1)
            | false => exact top_to_LpB (hta0 ji.1)
          exact ht_bool (bIdx j) (α (Sum.inl j))
        | inr xr =>
          have htop_unit : ∀ (g : Finset Unit → ℂ), (∀ S, S ≠ ∅ → g S = 0) → LpB g = 0 := fun g hg => by
            funext S; unfold LpB
            exact Finset.sum_eq_zero fun u _ => by rw [hg (insert u S) (Finset.insert_ne_empty u S)]; simp
          exact htop_unit (fun S => (φR_all (Sum.inr xr) (α (Sum.inr xr)) S : ℂ)) fun S hS => by
            dsimp only [φR_all]
            split_ifs with he
            · exact absurd he hS
            · exact Complex.ofReal_zero
      have hmp_α : ∀ i, 0 < ∑ S : Finset (P.site i), φR_all i (α i) S ^ 2 := fun i => by
        cases i with
        | inl j =>
          have hm_bool : ∀ (b0 : Bool) (ji : J0 b0), 0 < ∑ S, f0 b0 ji S ^ 2 := fun b0 ji => by
            cases b0 with
            | true => simpa only [f0, mass, dotProduct, sq] using ji.2
            | false => simpa only [f0, mass, dotProduct, sq] using ji.2
          exact hm_bool (bIdx j) (α (Sum.inl j))
        | inr _ => dsimp [φR_all]; simp
      obtain ⟨hnorm, hen⟩ := P.block_proj_energy_bound ω hω_n hx_lo (by linarith)
        (fun i => φR_all i (α i)) hsupp_α htop_α hmp_α p h2p hIg_pos hdel_bd
      have hnorm_pos : 0 < cnormSq (projS l p (ψ_fam α)) := by
        rw [hnorm]; exact mul_pos (mul_pos (by exact_mod_cast (Nat.succ_pos (V (torus l) - 2 * p))) hIg_pos)
          (Finset.prod_pos fun i _ => hmp_α i)
      rw [ite_eq_right hnorm_pos.ne', hnorm]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hnorm ▸ hnorm_pos).le
      have hsum_en : t * ∑ i : P.Idx, ((1 / 4 : ℝ) * ∑ e : E (torus l), P.edgeIntEnergy (fun i => φR_all i (α i)) i e +
          (1 / 2 : ℝ) * ∑ e ∈ Ecr, ∑ S ∈ Finset.univ.filter (fun S : Finset (P.site i) =>
            (∃ a, P.equiv ⟨i, a⟩ = e.1 ∧ a ∈ S) ∨ (∃ a, P.equiv ⟨i, a⟩ = tip e ∧ a ∈ S)), φR_all i (α i) S ^ 2) /
          (∑ S : Finset (P.site i), φR_all i (α i) S ^ 2) ≤ ∑ i : P.Idx, c_all i (α i) := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ => ?_
        letI : Fintype (P.site i) := P.fintypeSite i
        letI : DecidableEq (P.site i) := P.decEqSite i
        cases i with
        | inr xr =>
          dsimp [c_all]
          have h0_int : ∑ e : E (torus l), P.edgeIntEnergy (fun j => φR_all j (α j)) (Sum.inr xr) e = 0 :=
            Finset.sum_eq_zero fun e _ => by
              cases h1 : P.equiv.symm e.1 with | mk i1 a1 =>
              cases h2 : P.equiv.symm (tip e) with | mk i2 a2 =>
              by_cases hi1 : i1 = Sum.inr xr
              · subst hi1; by_cases hi2 : i2 = Sum.inr xr
                · subst hi2; rw [P.edgeIntEnergy_eq _ _ e a1 a2 h1 h2]
                  refine Finset.sum_eq_zero fun S _ => ?_
                  have heq_a : a1 = a2 := @Subsingleton.elim Unit _ a1 a2
                  subst heq_a
                  have hid : S.image (Equiv.swap a1 a1) = S := by
                    ext y; simp only [Finset.mem_image, Equiv.swap_self, Equiv.refl_apply, exists_eq_right]
                  rw [hid, sub_self, zero_pow (by decide)]
                · exact P.edgeIntEnergy_ne _ _ e (by simp [h1, h2, hi2])
              · exact P.edgeIntEnergy_ne _ _ e (by simp [h1, hi1])
          have h0_d : ∑ e ∈ Ecr, ∑ S ∈ Finset.univ.filter (fun S : Finset (P.site (Sum.inr xr)) =>
              (∃ a, P.equiv ⟨Sum.inr xr, a⟩ = e.1 ∧ a ∈ S) ∨ (∃ a, P.equiv ⟨Sum.inr xr, a⟩ = tip e ∧ a ∈ S)),
              φR_all (Sum.inr xr) (α (Sum.inr xr)) S ^ 2 = 0 :=
            Finset.sum_eq_zero fun e _ => Finset.sum_eq_zero fun S hS => by
              have hne : S ≠ ∅ := by rcases (Finset.mem_filter.mp hS).2 with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> exact Finset.ne_empty_of_mem h
              have hφ0 : φR_all (Sum.inr xr) (α (Sum.inr xr)) S = 0 := by
                dsimp only [φR_all]; split_ifs with he
                · exact absurd he hne
                · rfl
              rw [hφ0, zero_pow (by decide)]
          rw [← mul_div_assoc]
          calc t * ((1 / 4 : ℝ) * ∑ e : E (torus l), P.edgeIntEnergy (fun j => φR_all j (α j)) (Sum.inr xr) e +
                  (1 / 2 : ℝ) * ∑ e ∈ Ecr, ∑ S ∈ Finset.univ.filter (fun S : Finset (P.site (Sum.inr xr)) =>
                    (∃ a, P.equiv ⟨Sum.inr xr, a⟩ = e.1 ∧ a ∈ S) ∨ (∃ a, P.equiv ⟨Sum.inr xr, a⟩ = tip e ∧ a ∈ S)),
                    φR_all (Sum.inr xr) (α (Sum.inr xr)) S ^ 2) /
                (∑ S : Finset (P.site (Sum.inr xr)), φR_all (Sum.inr xr) (α (Sum.inr xr)) S ^ 2)
              = t * ((1 / 4 : ℝ) * 0 + (1 / 2 : ℝ) * 0) /
                  (∑ S : Finset (P.site (Sum.inr xr)), φR_all (Sum.inr xr) (α (Sum.inr xr)) S ^ 2) := by rw [h0_int, h0_d]
            _ = 0 := by simp only [mul_zero, add_zero, zero_div]
            _ ≤ 0 := le_refl 0
        | inl j =>
          have hform_eq : t * ((1 / 4 : ℝ) * ∑ e : E (torus l), P.edgeIntEnergy (fun i => φR_all i (α i)) (Sum.inl j) e +
              (1 / 2 : ℝ) * ∑ e ∈ Ecr, ∑ S ∈ Finset.univ.filter (fun S : Finset (P.site (Sum.inl j)) =>
                (∃ a, P.equiv ⟨Sum.inl j, a⟩ = e.1 ∧ a ∈ S) ∨ (∃ a, P.equiv ⟨Sum.inl j, a⟩ = tip e ∧ a ∈ S)),
                φR_all (Sum.inl j) (α (Sum.inl j)) S ^ 2) =
              form (rectBox (fun _ => ml)) (deficitWall (rectBox (fun _ => ml))) t 0 (φR_all (Sum.inl j) (α (Sum.inl j))) := by
            have hce := mkSlabPart_cube_en hml1 hzl2 hzm_eq hma3 hmb3 j (fun i => φR_all i (α i))
            dsimp only at hce
            rw [hce]; unfold form; simp only [zero_mul, zero_add]
            rw [mul_add, add_comm, Finset.mul_sum]
            congr 1
            · exact Finset.sum_congr rfl fun _ _ => by ring
            · ring
          have hstep1 : t * (((1 / 4 : ℝ) * ∑ e : E (torus l), P.edgeIntEnergy (fun i => φR_all i (α i)) (Sum.inl j) e +
              (1 / 2 : ℝ) * ∑ e ∈ Ecr, ∑ S ∈ Finset.univ.filter (fun S : Finset (P.site (Sum.inl j)) =>
                (∃ a, P.equiv ⟨Sum.inl j, a⟩ = e.1 ∧ a ∈ S) ∨ (∃ a, P.equiv ⟨Sum.inl j, a⟩ = tip e ∧ a ∈ S)),
                φR_all (Sum.inl j) (α (Sum.inl j)) S ^ 2) /
              (∑ S : Finset (P.site (Sum.inl j)), φR_all (Sum.inl j) (α (Sum.inl j)) S ^ 2)) =
              form (rectBox (fun _ => ml)) (deficitWall (rectBox (fun _ => ml))) t 0 (φR_all (Sum.inl j) (α (Sum.inl j))) /
              (∑ S : Finset (P.site (Sum.inl j)), φR_all (Sum.inl j) (α (Sum.inl j)) S ^ 2) := by
            rw [← mul_div_assoc, hform_eq]
          rw [hstep1, div_le_iff₀ (hmp_α (Sum.inl j))]
          change form (rectBox (fun _ => ml)) (deficitWall (rectBox (fun _ => ml))) t 0 (f0 (bIdx j) (α (Sum.inl j))) ≤
            c0 (bIdx j) (α (Sum.inl j)) * ∑ S, f0 (bIdx j) (α (Sum.inl j)) S ^ 2
          have hfb_bool : ∀ (b0 : Bool) (ji : J0 b0),
              form (rectBox (fun _ => ml)) (deficitWall (rectBox (fun _ => ml))) t 0 (f0 b0 ji) ≤
              c0 b0 ji * ∑ S, f0 b0 ji S ^ 2 := fun b0 ji => by
            cases b0 with
            | true => simpa only [f0, c0, mass, dotProduct, sq] using hfb0 ji.1
            | false => simpa only [f0, c0, mass, dotProduct, sq] using hfa0 ji.1
          exact hfb_bool (bIdx j) (α (Sum.inl j))
      have htw := mul_le_mul_of_nonneg_left htwist_le ht.le
      have hmul := mul_le_mul_of_nonneg_left hen ht.le
      rw [mul_add] at hmul
      have hsum_en' : t * ∑ i : P.Idx, ((1 / 4 : ℝ) * ∑ e : E (torus l), P.edgeIntEnergy (fun i => φR_all i (α i)) i e +
          (1 / 2 : ℝ) * ∑ e ∈ Finset.univ.filter (fun e : E (torus l) => (P.equiv.symm e.1).1 ≠ (P.equiv.symm (tip e)).1),
            ∑ S ∈ Finset.univ.filter (fun S : Finset (P.site i) =>
              (∃ a, P.equiv ⟨i, a⟩ = e.1 ∧ a ∈ S) ∨ (∃ a, P.equiv ⟨i, a⟩ = tip e ∧ a ∈ S)),
              φR_all i (α i) S ^ 2) / (∑ S : Finset (P.site i), φR_all i (α i) S ^ 2) ≤ ∑ i : P.Idx, c_all i (α i) := hsum_en
      have hcomb : t * (hFormC (projS l p (ψ_fam α)) / cnormSq (projS l p (ψ_fam α))) ≤
          (∑ i : P.Idx, c_all i (α i)) + t * (80 * Real.pi ^ 2 * R l ^ 2 / ((zl + rl : ℕ) : ℝ)) :=
        hmul.trans (add_le_add hsum_en' htw)
      rw [hnorm] at hcomb
      linarith only [hcomb]
  -- Sum over `α` and take `log`!
  have hprod_sum : (∑ α : (∀ i : P.Idx, J i),
        (∏ i : P.Idx, ∑ S : Finset (P.site i), φR_all i (α i) S ^ 2) * Real.exp (-∑ i : P.Idx, c_all i (α i))) =
      ∏ i : P.Idx, ∑ ji : J i, (∑ S : Finset (P.site i), φR_all i ji S ^ 2) * Real.exp (-c_all i ji) := by
    have hstep : ∀ α : (∀ i : P.Idx, J i),
        (∏ i : P.Idx, ∑ S : Finset (P.site i), φR_all i (α i) S ^ 2) * Real.exp (-∑ i : P.Idx, c_all i (α i)) =
        ∏ i : P.Idx, (∑ S : Finset (P.site i), φR_all i (α i) S ^ 2) * Real.exp (-c_all i (α i)) := fun α => by
      rw [← Finset.sum_neg_distrib, Real.exp_sum, ← Finset.prod_mul_distrib]
    have h1 := Finset.sum_congr rfl fun α (_ : α ∈ Finset.univ) => hstep α
    exact h1.trans (Fintype.prod_sum (fun i ji => (∑ S : Finset (P.site i), φR_all i ji S ^ 2) * Real.exp (-c_all i ji))).symm
  have hdrop : ∀ (K : Type) [Fintype K] (f : K → Config (rectBox (fun _ => ml)) → ℝ) (c : K → ℝ),
      ∑ i : K, mass (f i) * Real.exp (-c i) =
      ∑ i : {i : K // 0 < mass (f i)}, mass (f i.1) * Real.exp (-c i.1) := fun K _ f c => by
    have h1 : ∑ i : K, mass (f i) * Real.exp (-c i) =
        ∑ i ∈ Finset.univ.filter (fun i : K => 0 < mass (f i)), mass (f i) * Real.exp (-c i) := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hni => ?_).symm
      have hle : mass (f i) ≤ 0 := not_lt.mp fun hpos => hni (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩)
      have hnn : 0 ≤ mass (f i) := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
      rw [le_antisymm hle hnn, zero_mul]
    rw [h1]
    exact (Finset.sum_bij (fun i _ => i.1) (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
      (fun _ _ _ _ he => Subtype.ext he) (fun i hi => ⟨⟨i, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)).symm
  have hprod_ge : Real.exp ((zl : ℝ) ^ 3 * u + v * (((zl : ℝ) ^ 3 - (zl : ℝ) * (qbl : ℝ)) * (a : ℝ) + (zl : ℝ) * (qbl : ℝ) * (b : ℝ))) ≤
      ∏ i : P.Idx, ∑ ji : J i, (∑ S : Finset (P.site i), φR_all i ji S ^ 2) * Real.exp (-c_all i ji) := by
    have hfac : ∀ i : P.Idx, Real.exp (if i matches Sum.inl _ then u + v * (P.deg i : ℝ) else 0) ≤
        ∑ ji : J i, (∑ S : Finset (P.site i), φR_all i ji S ^ 2) * Real.exp (-c_all i ji) := fun i => by
      cases i with
      | inr _ => dsimp [J, φR_all, c_all]; simp
      | inl j =>
        change Real.exp (u + v * ((if j.2.1.val * zl + j.2.2.val < qbl then b else a : ℕ) : ℝ)) ≤
          ∑ ji : J0 (bIdx j), (∑ S, f0 (bIdx j) ji S ^ 2) * Real.exp (-c0 (bIdx j) ji)
        have hif : (if j.2.1.val * zl + j.2.2.val < qbl then b else a) = if bIdx j = true then b else a := by simp [bIdx]
        rw [hif]
        cases hb0 : bIdx j with
        | true =>
          change Real.exp (u + v * (b : ℝ)) ≤ ∑ ji : Ib', (∑ S, fb ji.1 S ^ 2) * Real.exp (-cb ji.1)
          exact hsum_b0.trans_eq ((hdrop Ib fb cb).trans (Finset.sum_congr rfl fun ji _ => by simp [mass, dotProduct, sq]))
        | false =>
          change Real.exp (u + v * (a : ℝ)) ≤ ∑ ji : Ia', (∑ S, fa ji.1 S ^ 2) * Real.exp (-ca ji.1)
          exact hsum_a0.trans_eq ((hdrop Ia fa ca).trans (Finset.sum_congr rfl fun ji _ => by simp [mass, dotProduct, sq]))
    have hpr : ∏ i : P.Idx, Real.exp (if i matches Sum.inl _ then u + v * (P.deg i : ℝ) else 0) ≤
        ∏ i : P.Idx, ∑ ji : J i, (∑ S : Finset (P.site i), φR_all i ji S ^ 2) * Real.exp (-c_all i ji) := by
      have hpl : ∀ (s : Finset P.Idx),
          ∏ i ∈ s, Real.exp (if i matches Sum.inl _ then u + v * (P.deg i : ℝ) else 0) ≤
          ∏ i ∈ s, ∑ ji : J i, (∑ S : Finset (P.site i), φR_all i ji S ^ 2) * Real.exp (-c_all i ji) := fun s => by
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a t ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          exact mul_le_mul (hfac a) ih (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
            (le_trans (Real.exp_pos _).le (hfac a))
      exact hpl Finset.univ
    refine le_trans (le_of_eq ?_) hpr
    rw [← Real.exp_sum]; congr 1
    have hsum_idx : (∑ i : P.Idx, if i matches Sum.inl _ then u + v * (P.deg i : ℝ) else 0) =
        ∑ j : Fin zl × Fin zl × Fin zl, (u + v * ((if j.2.1.val * zl + j.2.2.val < qbl then b else a : ℕ) : ℝ)) := by
      exact (Fintype.sum_sum_type _).trans (by
        have h0 : (∑ _xr : {x : X (torus l) // ∃ t : Fin 3, zl * ml ≤ (x t).val}, (0 : ℝ)) = 0 := Finset.sum_const_zero
        exact congrArg _ h0 |>.trans (add_zero _))
    rw [hsum_idx, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hcz : (∑ _j : Fin (zl) × Fin (zl) × Fin (zl), u) = (zl : ℝ) ^ 3 * u := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring
    have hd_r : (∑ j : Fin (zl) × Fin (zl) × Fin (zl), ((if j.2.1.val * zl + j.2.2.val < qbl then b else a : ℕ) : ℝ)) =
        ((zl : ℝ) ^ 3 - (zl : ℝ) * (qbl : ℝ)) * (a : ℝ) + (zl : ℝ) * (qbl : ℝ) * (b : ℝ) := by
      have h1 : (∑ j : Fin (zl) × Fin (zl) × Fin (zl), (if j.2.1.val * zl + j.2.2.val < qbl then b else a)) = P.totalD := by
        unfold BlockPart.totalD
        exact ((Fintype.sum_sum_type _).trans (congrArg _ Finset.sum_const_zero |>.trans (add_zero _))).symm
      have hcast : (∑ j : Fin (zl) × Fin (zl) × Fin (zl), ((if j.2.1.val * zl + j.2.2.val < qbl then b else a : ℕ) : ℝ)) =
          (P.totalD : ℝ) := by rw [← h1]; push_cast; rfl
      rw [hcast, htotalD_eq]; push_cast [Nat.cast_sub hqbl_le]; ring
    rw [hcz, hd_r]
  have hK_ge := b1_K_ge h2p hml1 hzl2 hzm_eq hma3 hmb3 hM_pos hM_sum_eq hIg_lo hIg_pos
  have hW_ge := (Finset.sum_le_sum fun α _ => hterm_ge α).trans hW_lb
  set K0 : ℝ := ((V (torus l) - 2 * p + 1 : ℕ) : ℝ) *
      (hopfInt (fun α' β' γ' => (star (su2 α' β' γ' 0 0)) ^ (V (torus l) - 2 * p) *
        ∏ s : Fin (zl + rl), (polyF x (ω s) α' β' γ') ^ P.slabM s)).re
  set tw0 : ℝ := t * (80 * Real.pi ^ 2 * R l ^ 2 / ((zl + rl : ℕ) : ℝ))
  have hrw_s : (∑ α : (∀ i : P.Idx, J i),
        (K0 * ∏ i : P.Idx, ∑ S : Finset (P.site i), φR_all i (α i) S ^ 2) *
        Real.exp (-∑ i : P.Idx, c_all i (α i) - tw0)) =
      K0 * (∏ i : P.Idx, ∑ ji : J i, (∑ S : Finset (P.site i), φR_all i ji S ^ 2) * Real.exp (-c_all i ji)) *
        Real.exp (-tw0) := by
    rw [← hprod_sum, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun α _ => by rw [sub_eq_add_neg, Real.exp_add]; ring
  rw [hrw_s] at hW_ge
  have hK_nn : 0 ≤ K0 := le_trans (inv_nonneg.mpr (mul_nonneg (by norm_num) (pow_nonneg (R_pos l).le 5))) hK_ge
  have h1 := mul_le_mul_of_nonneg_right (mul_le_mul hK_ge hprod_ge (Real.exp_pos _).le hK_nn) (Real.exp_pos (-tw0)).le
  refine (le_trans (le_of_eq ?_) h1).trans hW_ge
  rw [sub_eq_add_neg, Real.exp_add]; ring

private lemma b1_tw_Q {l ml zl rl : ℕ} {t F ε0 : ℝ} {β : ℕ → ℝ}
    (ht : β l = t) (hp : ∀ l, 0 < β l) (hF : 0 < F)
    (_hml1 : 1 ≤ ml) (_hzl2 : 2 ≤ zl) (hm_le : (ml : ℝ) ≤ F * Real.sqrt t)
    (hz_big : (1600 : ℝ) ≤ (zl : ℝ)) (hzm_eq : zl * ml + rl = l + 3) (hrl_lt : rl < ml)
    (hβ_hi : t ≤ R l ^ ((3 : ℝ) / 5))
    (htw_l : 160 * Real.pi ^ 2 * F * R l ^ (-(1 : ℝ) / 5) < ε0 / 4) :
    t * (80 * Real.pi ^ 2 * R l ^ 2 / ((zl + rl : ℕ) : ℝ)) ≤ (ε0 / 4) * Q β l := by
  have hz_lo : R l / (2 * F * Real.sqrt t) ≤ ((zl + rl : ℕ) : ℝ) := by
    have hβpos : 0 < t := ht ▸ hp l
    have h1 : R l < ((zl : ℝ) + 1) * (ml : ℝ) := by
      have : l + 3 < (zl + 1) * ml := by nlinarith [hzm_eq, hrl_lt]
      rw [show R l = ((l + 3 : ℕ) : ℝ) by unfold R; push_cast; ring]; exact_mod_cast this
    have h3 : (zl : ℝ) + 1 ≤ 2 * (zl : ℝ) := by linarith
    have h4 : (zl : ℝ) ≤ ((zl + rl : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right zl rl
    rw [div_le_iff₀ (by positivity)]
    calc R l ≤ ((zl : ℝ) + 1) * (ml : ℝ) := h1.le
      _ ≤ (2 * (zl : ℝ)) * (F * Real.sqrt t) := mul_le_mul h3 hm_le (Nat.cast_nonneg _) (by linarith)
      _ ≤ ((zl + rl : ℕ) : ℝ) * (2 * F * Real.sqrt t) := by
          nlinarith [h4, mul_pos hF (Real.sqrt_pos.mpr hβpos)]
  have hβpos : 0 < t := ht ▸ hp l
  have h1 : t * (80 * Real.pi ^ 2 * R l ^ 2 / ((zl + rl : ℕ) : ℝ)) ≤ 160 * Real.pi ^ 2 * F * t * Real.sqrt t * R l := by
    have hden_pos : 0 < R l / (2 * F * Real.sqrt t) :=
      div_pos (R_pos l) (mul_pos (mul_pos two_pos hF) (Real.sqrt_pos.mpr hβpos))
    have hdiv := div_le_div_of_nonneg_left (show 0 ≤ 80 * Real.pi ^ 2 * R l ^ 2 by positivity) hden_pos hz_lo
    have hsimp : 80 * Real.pi ^ 2 * R l ^ 2 / (R l / (2 * F * Real.sqrt t)) =
        160 * Real.pi ^ 2 * F * Real.sqrt t * R l := by field_simp [(R_pos l).ne']; ring
    have hm := mul_le_mul_of_nonneg_left (hdiv.trans_eq hsimp) hβpos.le
    linarith only [hm, show t * (160 * Real.pi ^ 2 * F * Real.sqrt t * R l) =
      160 * Real.pi ^ 2 * F * t * Real.sqrt t * R l by ring]
  have hratio : 160 * Real.pi ^ 2 * F * t * Real.sqrt t * R l ≤
      (160 * Real.pi ^ 2 * F * R l ^ (-(1 : ℝ) / 5)) * Q β l := by
    have hQeq : Q β l = R l ^ 3 * t ^ (-(3 : ℝ) / 2) := by unfold Q; rw [V_eq_R_pow, ht]
    have hβ3 : t ^ 3 ≤ R l ^ ((9 : ℝ) / 5) := by
      have := pow_le_pow_left₀ hβpos.le hβ_hi 3
      rw [← Real.rpow_natCast (R l ^ ((3 : ℝ) / 5)) 3, ← Real.rpow_mul (R_pos l).le] at this
      norm_num at this; exact this
    have hpow_mul : t * Real.sqrt t * R l = (t ^ 3 / R l ^ 2) * Q β l := by
      rw [hQeq, Real.sqrt_eq_rpow]
      have ha1 : t * t ^ ((1 : ℝ) / 2) = t ^ ((3 : ℝ) / 2) := by
        conv_lhs => enter [1]; rw [← Real.rpow_one t]
        rw [← Real.rpow_add hβpos]; norm_num
      have ha2 : t ^ 3 * t ^ (-(3 : ℝ) / 2) = t ^ ((3 : ℝ) / 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hβpos]; norm_num
      rw [ha1]; field_simp [(R_pos l).ne']; linarith [ha2]
    have hdiv_r : t ^ 3 / R l ^ 2 ≤ R l ^ (-(1 : ℝ) / 5) := by
      rw [div_le_iff₀ (sq_pos_of_pos (R_pos l))]
      refine hβ3.trans_eq ?_
      rw [← Real.rpow_natCast, ← Real.rpow_add (R_pos l)]; norm_num
    rw [show 160 * Real.pi ^ 2 * F * t * Real.sqrt t * R l = 160 * Real.pi ^ 2 * F * (t * Real.sqrt t * R l) by ring, hpow_mul]
    have := mul_le_mul_of_nonneg_right hdiv_r (Q_pos hp l).le
    have := mul_le_mul_of_nonneg_left this (show 0 ≤ 160 * Real.pi ^ 2 * F by positivity)
    linarith only [this]
  exact (h1.trans hratio).trans (mul_le_mul_of_nonneg_right htw_l.le (Q_pos hp l).le)

private lemma b1_window_finish {β : ℕ → ℝ} {l ml zl rl qbl a b p : ℕ} {F u v η ε ε0 Ca Cb : ℝ}
    (hp : ∀ l, 0 < β l) (hF : 0 < F) (hε0 : 0 < ε0) (hε0_le : ε0 ≤ ε) (hη : 0 < η)
    (hml1 : 1 ≤ ml) (hzl2 : 2 ≤ zl) (hzm_eq : zl * ml + rl = l + 3) (hrl_lt : rl < ml)
    (hma3 : 2 * a + 1 ≤ ml ^ 3) (hmb3 : 2 * b + 1 ≤ ml ^ 3)
    (hEl_a : EarnB (rectBox (fun _ => ml)) (β l) a (u + v * (a : ℝ)) Ca)
    (hEl_b : EarnB (rectBox (fun _ => ml)) (β l) b (u + v * (b : ℝ)) Cb)
    (h2p : 2 * p ≤ V (torus l)) (hm_le : (ml : ℝ) ≤ F * Real.sqrt (β l))
    (hz_big : (1600 : ℝ) ≤ (zl : ℝ)) (hzl1600 : 1600 ≤ zl + rl)
    (hβ_hi : β l ≤ R l ^ ((3 : ℝ) / 5))
    (htw_l : 160 * Real.pi ^ 2 * F * R l ^ (-(1 : ℝ) / 5) < ε0 / 4)
    (hlog_l : Real.log (200 * R l ^ 5) / R l ^ (2 : ℝ) < ε0 / 4)
    (hval_l : pressure 0 - ε0 / 2 < ((zl : ℝ) ^ 3 * u + v * (((zl : ℝ) ^ 3 - (zl : ℝ) * (qbl : ℝ)) * (a : ℝ) +
      (zl : ℝ) * (qbl : ℝ) * (b : ℝ))) / Q β l)
    (htotalD_eq : (mkSlabPart l ml zl rl qbl a b hml1 hzl2 hzm_eq hma3 hmb3).totalD = zl * (qbl * b + (zl ^ 2 - qbl) * a))
    (hqbl_le : qbl ≤ zl ^ 2)
    (h2d_le_p : 2 * (mkSlabPart l ml zl rl qbl a b hml1 hzl2 hzm_eq hma3 hmb3).totalD ≤ p)
    (hM_pos : 0 < ((mkSlabPart l ml zl rl qbl a b hml1 hzl2 hzm_eq hma3 hmb3).totalM : ℝ))
    (hM_big : (10 ^ 24 : ℝ) / (η / 2) ^ 12 ≤ ((mkSlabPart l ml zl rl qbl a b hml1 hzl2 hzm_eq hma3 hmb3).totalM : ℝ))
    (hx_lo : η / 2 ≤ ((p : ℝ) - ((mkSlabPart l ml zl rl qbl a b hml1 hzl2 hzm_eq hma3 hmb3).totalD : ℝ)) /
      ((mkSlabPart l ml zl rl qbl a b hml1 hzl2 hzm_eq hma3 hmb3).totalM : ℝ))
    (hx_hi : ((p : ℝ) - ((mkSlabPart l ml zl rl qbl a b hml1 hzl2 hzm_eq hma3 hmb3).totalD : ℝ)) /
      ((mkSlabPart l ml zl rl qbl a b hml1 hzl2 hzm_eq hma3 hmb3).totalM : ℝ) ≤ 1 / 2)
    (hk_eq : ((V (torus l) - 2 * p : ℕ) : ℝ) = ((mkSlabPart l ml zl rl qbl a b hml1 hzl2 hzm_eq hma3 hmb3).totalM : ℝ) *
      (1 - 2 * (((p : ℝ) - ((mkSlabPart l ml zl rl qbl a b hml1 hzl2 hzm_eq hma3 hmb3).totalD : ℝ)) /
        ((mkSlabPart l ml zl rl qbl a b hml1 hzl2 hzm_eq hma3 hmb3).totalM : ℝ))))
    (heven : Even ((V (torus l) - 2 * p) + (mkSlabPart l ml zl rl qbl a b hml1 hzl2 hzm_eq hma3 hmb3).totalM))
    (hslab_lo : ∀ s : Fin (zl + rl), 4 ≤ (mkSlabPart l ml zl rl qbl a b hml1 hzl2 hzm_eq hma3 hmb3).slabM s)
    (hw_pos : ∀ s : Fin (zl + rl), 0 < ((mkSlabPart l ml zl rl qbl a b hml1 hzl2 hzm_eq hma3 hmb3).slabM s : ℝ) /
      ((mkSlabPart l ml zl rl qbl a b hml1 hzl2 hzm_eq hma3 hmb3).totalM : ℝ))
    (hw_sum : ∑ s : Fin (zl + rl), ((mkSlabPart l ml zl rl qbl a b hml1 hzl2 hzm_eq hma3 hmb3).slabM s : ℝ) /
      ((mkSlabPart l ml zl rl qbl a b hml1 hzl2 hzm_eq hma3 hmb3).totalM : ℝ) = 1)
    (hw_hi : ∀ s : Fin (zl + rl), ((mkSlabPart l ml zl rl qbl a b hml1 hzl2 hzm_eq hma3 hmb3).slabM s : ℝ) /
      ((mkSlabPart l ml zl rl qbl a b hml1 hzl2 hzm_eq hma3 hmb3).totalM : ℝ) ≤ 2 / ((zl + rl : ℕ) : ℝ)) :
    Q β l * (pressure 0 - ε) - (1 + ε) * Bval l (β l) p ≤ Real.log (W (torus l) (β l) p) := by
  let P := mkSlabPart l ml zl rl qbl a b hml1 hzl2 hzm_eq hma3 hmb3
  let x : ℝ := ((p : ℝ) - (P.totalD : ℝ)) / (P.totalM : ℝ)
  let k : ℕ := V (torus l) - 2 * p
  let w : Fin (zl + rl) → ℝ := fun s => (P.slabM s : ℝ) / (P.totalM : ℝ)
  obtain ⟨ω, hω_n, hω_sum0, hω_adj, hre2, him2, hreim⟩ := closed_polygon (by omega : 8 ≤ zl + rl) w hw_pos hw_sum hw_hi
  have hM_sum_eq : (∑ s : Fin (zl + rl), P.slabM s : ℝ) = (P.totalM : ℝ) := by unfold BlockPart.totalM; push_cast; rfl
  have hω_sum0' : ∑ s : Fin (zl + rl), (P.slabM s : ℂ) * ω s = 0 := by
    have h1 := congrArg (fun c : ℂ => (P.totalM : ℂ) * c) hω_sum0
    rw [mul_zero, Finset.mul_sum] at h1
    refine (Finset.sum_congr rfl fun s _ => ?_).trans h1
    dsimp [w]; push_cast; rw [← mul_assoc, mul_div_cancel₀ _ (by exact_mod_cast hM_pos.ne')]
  have ⟨hIg_lo, hdel_bd⟩ := poly_hopf_bounds hzl1600 P.slabM hslab_lo ω hω_n hω_sum0'
    (by simpa [w, hM_sum_eq] using hre2)
    (by simpa [w, hM_sum_eq] using him2)
    (by simpa [w, hM_sum_eq] using hreim)
    (show 0 < η / 2 by linarith) hx_lo hx_hi
    (by rw [hM_sum_eq]; exact hk_eq) (show Even (k + ∑ r_1, P.slabM r_1) from heven) (by rw [hM_sum_eq]; exact hM_big)
  have hIg_pos : 0 < (hopfInt (fun α β γ => (star (su2 α β γ 0 0)) ^ k *
      ∏ s : Fin (zl + rl), (polyF x (ω s) α β γ) ^ P.slabM s)).re :=
    lt_of_lt_of_le (div_pos one_pos (by
      have hsp : (0 : ℝ) < ((∑ r_1 : Fin (zl + rl), P.slabM r_1 : ℕ) : ℝ) := hM_pos
      positivity)) hIg_lo
  have htw_Q : β l * (80 * Real.pi ^ 2 * R l ^ 2 / ((zl + rl : ℕ) : ℝ)) ≤ (ε0 / 4) * Q β l :=
    b1_tw_Q rfl hp hF hml1 hzl2 hm_le hz_big hzm_eq hrl_lt hβ_hi htw_l
  have htwist_le := b1_twist_le (qb := qbl) hml1 hzl2 hzm_eq hma3 hmb3 (x := x) ω hω_adj
  have hW_exp := b1_assemble (hp l) h2p hml1 hzl2 hzm_eq hma3 hmb3 hEl_a hEl_b (by linarith) hx_hi ω hω_n
    hM_pos hM_sum_eq htotalD_eq hqbl_le h2d_le_p (by simpa only [P, k, Nat.cast_sum] using hIg_lo) (by simpa only [P, k] using hdel_bd)
    (by simpa only [P, k] using hIg_pos) (by simpa only [P] using htwist_le)
  have hinv_pos : (0 : ℝ) < (200 * R l ^ 5)⁻¹ := inv_pos.mpr (mul_pos (by norm_num) (pow_pos (R_pos l) 5))
  have hlog := Real.log_le_log (mul_pos hinv_pos (Real.exp_pos _)) hW_exp
  rw [Real.log_mul hinv_pos.ne' (Real.exp_pos _).ne', Real.log_inv, Real.log_exp] at hlog
  have hQ_ge_R2 : R l ^ (2 : ℝ) ≤ Q β l := by
    have hV : (V (torus l) : ℝ) = R l ^ 3 := V_eq_R_pow l
    have hQeq : Q β l = R l ^ 3 * (β l) ^ (-(3 : ℝ) / 2) := by unfold Q; rw [hV]
    have hβ_le : (β l) ^ ((3 : ℝ) / 2) ≤ R l := by
      have := Real.rpow_le_rpow (hp l).le hβ_hi (show (0 : ℝ) ≤ 3 / 2 by norm_num)
      rw [← Real.rpow_mul (R_pos l).le] at this
      have h9 : R l ^ ((9 : ℝ) / 10) ≤ R l := by
        have hR1 : (1 : ℝ) ≤ R l := by unfold R; linarith [Nat.cast_nonneg (α := ℝ) l]
        have hrp := Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num : (9 : ℝ) / 10 ≤ 1)
        rwa [Real.rpow_one] at hrp
      norm_num at this; exact this.trans h9
    rw [hQeq, show (-(3 : ℝ) / 2) = -((3 : ℝ) / 2) by ring, Real.rpow_neg (hp l).le, ← div_eq_mul_inv,
      le_div_iff₀ (Real.rpow_pos_of_pos (hp l) _)]
    rw [Real.rpow_two]; nlinarith only [hβ_le, sq_nonneg (R l), R_pos l]
  have hlog_Q : Real.log (200 * R l ^ 5) ≤ (ε0 / 4) * Q β l := by
    have h1 := (div_le_iff₀ (Real.rpow_pos_of_pos (R_pos l) 2)).mp hlog_l.le
    exact h1.trans (mul_le_mul_of_nonneg_left hQ_ge_R2 (by linarith only [hε0]))
  have hval_ge : (pressure 0 - ε0 / 2) * Q β l ≤
      (zl : ℝ) ^ 3 * u + v * (((zl : ℝ) ^ 3 - (zl : ℝ) * (qbl : ℝ)) * (a : ℝ) + (zl : ℝ) * (qbl : ℝ) * (b : ℝ)) :=
    (lt_div_iff₀ (Q_pos hp l)).mp hval_l |>.le
  have hBp_nn : 0 ≤ Bval l (β l) p := Bval_nonneg (hp l).le h2p
  nlinarith only [hlog, hval_ge, htw_Q, hlog_Q, hε0_le, hBp_nn, hε0, Q_pos hp l]

/-- Case B1 window lower bound: `η * V ≤ p ≤ V / 2 ∧ β ≤ R^{3/5}`. -/
theorem window_lower_B1 {β : ℕ → ℝ} (hp : ∀ l, 0 < β l)
    (hβ : Tendsto β atTop atTop) (hh : Tendsto (fun l => β l / R l ^ 2) atTop (𝓝 0))
    {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    ∀ᶠ l in atTop, ∀ p : ℕ, 2 * p ≤ V (torus l) →
      η * (V (torus l) : ℝ) ≤ (p : ℝ) → β l ≤ R l ^ ((3 : ℝ) / 5) →
      Q β l * (pressure 0 - ε) - (1 + ε) * Bval l (β l) p ≤ Real.log (W (torus l) (β l) p) := by
  set ε0 : ℝ := min ε (1 / 2)
  have hε0 : 0 < ε0 := lt_min hε (by norm_num)
  have hε0_le : ε0 ≤ ε := min_le_left _ _
  have hy : pressure 0 - ε0 / 2 < entropy xc := by rw [entropy_eq_pressure_zero le_rfl]; linarith
  obtain ⟨F, a, b, u, v, hF, ha_lt, hb_gt, hab, hy_line, hAv_a, hAv_b⟩ := choose_line xc_pos.le hy
  have ha_lt' : (a : ℝ) < xc * F ^ 3 := by
    rcases ha_lt with rfl | h
    · push_cast; exact mul_pos xc_pos (pow_pos hF 3)
    · exact h
  have hba_pos : (0 : ℝ) < (b : ℝ) - (a : ℝ) := by linarith
  let t0 : ℝ := (xc * F ^ 3 - (a : ℝ)) / ((b : ℝ) - (a : ℝ))
  have ht0_pos : 0 < t0 := div_pos (by linarith) hba_pos
  have ht0_lt1 : t0 < 1 := (div_lt_one hba_pos).mpr (by linarith)
  let m : ℕ → ℕ := fun l => Nat.floor (F * Real.sqrt (β l))
  let z : ℕ → ℕ := fun l => (l + 3) / m l
  let r : ℕ → ℕ := fun l => (l + 3) % m l
  let z' : ℕ → ℕ := fun l => z l + r l
  let qb : ℕ → ℕ := fun l => min (z l ^ 2) (Nat.floor (t0 * (z l : ℝ) ^ 2))
  have ht0_eq : (a : ℝ) + t0 * ((b : ℝ) - (a : ℝ)) = xc * F ^ 3 := by
    dsimp [t0]; field_simp [hba_pos.ne']; ring
  obtain ⟨hm_top, hratio_m, hz_top, hval_ev, htw_ev, hlog_ev⟩ :=
    b1_limits hp hβ hh hF hba_pos ht0_pos ht0_lt1 ht0_eq hε0 (by rw [one_div_mul_eq_div] at hy_line; exact hy_line)
  obtain ⟨Ca, hCa, hEa⟩ := box_available_bd hp hβ hm_top hF hratio_m hAv_a
  obtain ⟨Cb, hCb, hEb⟩ := box_available_bd hp hβ hm_top hF hratio_m hAv_b
  filter_upwards [hEa, hEb, hval_ev,
    hm_top.eventually_ge_atTop (max 2 (Nat.ceil ((8 * ((b : ℝ) + 1) / min (1 / 4) (η / 2)) ^ ((1 : ℝ) / 3)) + 1)),
    hz_top.eventually_ge_atTop 1600,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
      (max (max 10 ((4 * (10 ^ 24 : ℝ) / (η / 2) ^ 12) ^ ((1 : ℝ) / 3) + 1))
        ((2 * F ^ 2) ^ ((5 : ℝ) / 2) + 1)),
    htw_ev,
    hlog_ev,
    hratio_m.eventually (gt_mem_nhds (show F < 2 * F by linarith))] with
    l hEl_a hEl_b hval_l hm_big hz_big hR_big htw_l hlog_l hmr_hi
  intro p h2p hp_lo hβ_hi
  have hml1 : 1 ≤ m l := le_trans (by decide : 1 ≤ 2) ((le_max_left 2 _).trans hm_big)
  have hzl2 : 2 ≤ z l := by
    have : (1600 : ℝ) ≤ (z l : ℝ) := hz_big
    exact_mod_cast (by linarith : (2 : ℝ) ≤ (z l : ℝ))
  have hzl1600 : 1600 ≤ z' l := by
    have h1 : 1600 ≤ z l := by exact_mod_cast hz_big
    exact le_trans h1 (Nat.le_add_right _ _)
  have hzm_eq : z l * m l + r l = l + 3 := by dsimp [z, r]; rw [mul_comm]; exact Nat.div_add_mod (l + 3) (m l)
  have hR_big1 : max 10 ((4 * (10 ^ 24 : ℝ) / (η / 2) ^ 12) ^ ((1 : ℝ) / 3) + 1) ≤ (l : ℝ) :=
    (le_max_left _ _).trans hR_big
  have hR_big2 : (2 * F ^ 2) ^ ((5 : ℝ) / 2) ≤ R l := by
    have := (le_max_right _ _).trans hR_big; unfold R; linarith
  have hm3_ge : 8 * ((b : ℝ) + 1) / min (1 / 4) (η / 2) ≤ (m l : ℝ) ^ 3 := by
    have hm_ge : (8 * ((b : ℝ) + 1) / min (1 / 4) (η / 2)) ^ ((1 : ℝ) / 3) ≤ (m l : ℝ) := by
      have h1 : Nat.ceil ((8 * ((b : ℝ) + 1) / min (1 / 4) (η / 2)) ^ ((1 : ℝ) / 3)) ≤ m l :=
        Nat.le_of_succ_le ((le_max_right 2 _).trans hm_big)
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    have hpow := pow_le_pow_left₀ (by positivity) hm_ge 3
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at hpow
    norm_num at hpow; exact hpow
  have hmb3 : 2 * b + 1 ≤ (m l) ^ 3 := by
    have hle1 : min (1 / 4 : ℝ) (η / 2) ≤ 1 := (min_le_left _ _).trans (by norm_num)
    have hge : 2 * (b : ℝ) + 1 ≤ 8 * ((b : ℝ) + 1) / min (1 / 4) (η / 2) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith [Nat.cast_nonneg (α := ℝ) b]
    exact_mod_cast (hge.trans hm3_ge)
  have hma3 : 2 * a + 1 ≤ (m l) ^ 3 := by omega
  let P := mkSlabPart l (m l) (z l) (r l) (qb l) a b hml1 hzl2 hzm_eq hma3 hmb3
  -- Bound `totalD`, `totalM`, `x`, `c0 := η / 2`.
  have htotalD_eq : P.totalD = z l * (qb l * b + (z l ^ 2 - qb l) * a) := by
    have hqb_le : qb l ≤ z l ^ 2 := min_le_left _ _
    have hcard_b := card_pair_lt_sq (z l) (qb l) hqb_le
    have hsum_sl :
        ∑ p : Fin (z l) × Fin (z l), (if p.1.val * z l + p.2.val < qb l then b else a) =
        qb l * b + (z l ^ 2 - qb l) * a := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : Fin (z l) × Fin (z l) => p.1.val * z l + p.2.val < qb l)]
      have hc2 : (Finset.univ.filter fun p : Fin (z l) × Fin (z l) => ¬ p.1.val * z l + p.2.val < qb l).card = z l ^ 2 - qb l := by
        have htot := Finset.card_filter_add_card_filter_not (s := Finset.univ)
          (fun p : Fin (z l) × Fin (z l) => p.1.val * z l + p.2.val < qb l)
        rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, ← sq, hcard_b] at htot; omega
      rw [Finset.sum_congr rfl (fun p hp => ite_eq_left (Finset.mem_filter.mp hp).2),
        Finset.sum_congr rfl (fun p hp => ite_eq_right (Finset.mem_filter.mp hp).2),
        Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, hcard_b, hc2]
    unfold BlockPart.totalD
    rw [show (∑ i : P.Idx, P.deg i) = (∑ j : Fin (z l) × Fin (z l) × Fin (z l), if j.2.1.val * z l + j.2.2.val < qb l then b else a) + 0 by
      exact (Fintype.sum_sum_type _).trans (congrArg _ Finset.sum_const_zero)]
    rw [Nat.add_zero, Fintype.sum_prod_type]; simp_rw [hsum_sl, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have htotalD_le : P.totalD ≤ b * (z l) ^ 3 := by
    rw [htotalD_eq]
    have hqb_le : qb l ≤ z l ^ 2 := min_le_left _ _
    have h1 : qb l * b + (z l ^ 2 - qb l) * a ≤ z l ^ 2 * b := by
      have : a ≤ b := hab
      calc qb l * b + (z l ^ 2 - qb l) * a ≤ qb l * b + (z l ^ 2 - qb l) * b :=
            Nat.add_le_add_left (Nat.mul_le_mul_left _ this) _
        _ = (qb l + (z l ^ 2 - qb l)) * b := by ring
        _ = z l ^ 2 * b := by rw [Nat.add_sub_of_le hqb_le]
    calc z l * (qb l * b + (z l ^ 2 - qb l) * a) ≤ z l * (z l ^ 2 * b) := Nat.mul_le_mul_left _ h1
      _ = b * z l ^ 3 := by ring
  have h2d_le_ηV : 2 * (P.totalD : ℝ) ≤ min (1 / 4) (η / 2) * (V (torus l) : ℝ) := by
    have hzl_le : (z l : ℝ) ^ 3 * (m l : ℝ) ^ 3 ≤ (V (torus l) : ℝ) := by
      have h1 : z l * m l ≤ l + 3 := by omega
      have h2 : (z l * m l) ^ 3 ≤ (l + 3) ^ 3 := Nat.pow_le_pow_left h1 3
      rw [show V (torus l) = (l + 3) ^ 3 by rfl]
      exact_mod_cast (by rwa [mul_pow] at h2 : z l ^ 3 * m l ^ 3 ≤ (l + 3) ^ 3)
    have hd_r : (P.totalD : ℝ) ≤ (b : ℝ) * (z l : ℝ) ^ 3 := by exact_mod_cast htotalD_le
    have hm_gt : 8 * ((b : ℝ) + 1) / min (1 / 4) (η / 2) ≤ (m l : ℝ) ^ 3 := hm3_ge
    have h1 : 2 * (b : ℝ) ≤ min (1 / 4) (η / 2) * (m l : ℝ) ^ 3 := by
      have hmp : 0 < min (1 / 4) (η / 2) := by positivity
      have := mul_le_mul_of_nonneg_left hm_gt hmp.le
      rw [mul_div_cancel₀ _ hmp.ne'] at this; linarith
    calc 2 * (P.totalD : ℝ) ≤ 2 * (b : ℝ) * (z l : ℝ) ^ 3 := by linarith
      _ ≤ min (1 / 4) (η / 2) * (m l : ℝ) ^ 3 * (z l : ℝ) ^ 3 := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = min (1 / 4) (η / 2) * ((z l : ℝ) ^ 3 * (m l : ℝ) ^ 3) := by ring
      _ ≤ min (1 / 4) (η / 2) * (V (torus l) : ℝ) := mul_le_mul_of_nonneg_left hzl_le (by positivity)
  have hM_eq : P.totalM = V (torus l) - 2 * P.totalD := P.totalM_eq
  have h2d_le_p : 2 * P.totalD ≤ p := by
    have h1 : 2 * (P.totalD : ℝ) ≤ (η / 2) * (V (torus l) : ℝ) :=
      h2d_le_ηV.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _))
    have : 2 * (P.totalD : ℝ) ≤ (p : ℝ) := by linarith
    exact_mod_cast this
  have hM_lo : (3 / 4 : ℝ) * (V (torus l) : ℝ) ≤ (P.totalM : ℝ) := by
    have h1 : 2 * (P.totalD : ℝ) ≤ (1 / 4) * (V (torus l) : ℝ) :=
      h2d_le_ηV.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _))
    rw [hM_eq, Nat.cast_sub (by omega)]; push_cast; linarith
  have hM_pos : (0 : ℝ) < P.totalM :=
    lt_of_lt_of_le (by have hRp : 0 < R l := R_pos l; rw [V_eq_R_pow]; exact mul_pos (by norm_num) (pow_pos hRp 3)) hM_lo
  have hM_big : (10 ^ 24 : ℝ) / (η / 2) ^ 12 ≤ (P.totalM : ℝ) := by
    have hV_ge : 4 * (10 ^ 24 : ℝ) / (η / 2) ^ 12 ≤ (V (torus l) : ℝ) := by
      have hRge : (4 * (10 ^ 24 : ℝ) / (η / 2) ^ 12) ^ ((1 : ℝ) / 3) ≤ R l := by
        have h1 : (4 * (10 ^ 24 : ℝ) / (η / 2) ^ 12) ^ ((1 : ℝ) / 3) ≤ (l : ℝ) := by
          have := (le_max_right 10 _).trans hR_big1; linarith
        unfold R; linarith
      have hpow := pow_le_pow_left₀ (by positivity) hRge 3
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at hpow
      rw [V_eq_R_pow]; exact (by norm_num at hpow ⊢; exact hpow)
    rw [mul_div_assoc] at hV_ge
    have h1 : 0 ≤ (10 ^ 24 : ℝ) / (η / 2) ^ 12 := div_nonneg (by norm_num) (pow_nonneg (by linarith only [hη]) 12)
    linarith only [hM_lo, hV_ge, h1]
  -- Set `x := (p - totalD) / totalM`, `k := V - 2 * p`.
  let x : ℝ := ((p : ℝ) - (P.totalD : ℝ)) / (P.totalM : ℝ)
  let k : ℕ := V (torus l) - 2 * p
  have hx_lo : η / 2 ≤ x := by
    dsimp [x]; rw [le_div_iff₀ hM_pos]
    have hM_le : (P.totalM : ℝ) ≤ (V (torus l) : ℝ) := by exact_mod_cast (by omega : P.totalM ≤ V (torus l))
    have h2d : 2 * (P.totalD : ℝ) ≤ (η / 2) * (V (torus l) : ℝ) :=
      h2d_le_ηV.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _))
    have hd_nn : (0 : ℝ) ≤ (P.totalD : ℝ) := Nat.cast_nonneg _
    have hmul : (η / 2) * (P.totalM : ℝ) ≤ (η / 2) * (V (torus l) : ℝ) :=
      mul_le_mul_of_nonneg_left hM_le (by positivity)
    linarith only [hp_lo, h2d, hd_nn, hmul]
  have h2d_le_V : 2 * P.totalD ≤ V (torus l) := le_trans h2d_le_p (le_trans (Nat.le_mul_of_pos_left p (by decide : 0 < 2)) h2p)
  have hx_hi : x ≤ 1 / 2 := by
    dsimp [x]; rw [div_le_iff₀ hM_pos, hM_eq, Nat.cast_sub h2d_le_V]; push_cast
    have h2pr : 2 * (p : ℝ) ≤ (V (torus l) : ℝ) := by exact_mod_cast h2p
    linarith only [h2pr]
  have hk_eq : (k : ℝ) = (P.totalM : ℝ) * (1 - 2 * x) := by
    have hMnz : (V (torus l) : ℝ) - 2 * (P.totalD : ℝ) ≠ 0 := by
      have hMeqR : (P.totalM : ℝ) = (V (torus l) : ℝ) - 2 * (P.totalD : ℝ) := by
        rw [hM_eq, Nat.cast_sub h2d_le_V]; push_cast; rfl
      linarith only [hM_pos, hMeqR]
    dsimp [k, x]; rw [Nat.cast_sub h2p, hM_eq, Nat.cast_sub h2d_le_V]; push_cast
    field_simp [hMnz]; ring
  have heven : Even (k + P.totalM) := by
    refine ⟨V (torus l) - p - P.totalD, ?_⟩
    dsimp [k]; rw [hM_eq]; omega
  -- Apply `closed_polygon` to `w s := slabM s / totalM`.
  let w : Fin (z' l) → ℝ := fun s => (P.slabM s : ℝ) / (P.totalM : ℝ)
  have hslab_lo : ∀ s : Fin (z' l), 4 ≤ P.slabM s := fun s => by
    have hR10 : 10 ≤ l + 3 := by
      have : (10 : ℝ) ≤ (l : ℝ) := (le_max_left 10 _).trans hR_big1
      have : 10 ≤ l := by exact_mod_cast this
      omega
    have hblk4 : 4 ≤ m l ^ 3 - 2 * max a b := by
      have hge : 8 * ((b : ℝ) + 1) ≤ (m l : ℝ) ^ 3 := by
        have hle1 : min (1 / 4 : ℝ) (η / 2) ≤ 1 := (min_le_left _ _).trans (by norm_num)
        have hmp : 0 < min (1 / 4 : ℝ) (η / 2) := lt_min (by norm_num) (half_pos hη)
        have hnum : 0 ≤ 8 * ((b : ℝ) + 1) := by positivity
        have h1 : 8 * ((b : ℝ) + 1) ≤ 8 * ((b : ℝ) + 1) / min (1 / 4 : ℝ) (η / 2) := by
          rw [le_div_iff₀ hmp]
          exact mul_le_of_le_one_right hnum hle1
        exact h1.trans hm3_ge
      have hnat : 8 * (b + 1) ≤ m l ^ 3 := by
        have : ((8 * (b + 1) : ℕ) : ℝ) ≤ ((m l ^ 3 : ℕ) : ℝ) := by push_cast; exact hge
        exact_mod_cast this
      have hmax : max a b = b := max_eq_right hab
      rw [hmax]; omega
    exact mkSlabPart_slabM_lo hml1 hzl2 hzm_eq hma3 hmb3 hR10 hblk4 s
  have hslab_hi : ∀ s : Fin (z' l), P.slabM s ≤ m l * (l + 3) ^ 2 := fun s =>
    mkSlabPart_slabM_hi hml1 hzl2 hzm_eq hma3 hmb3 s
  have hw_pos : ∀ s, 0 < w s := fun s => div_pos (Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 4) (hslab_lo s))) hM_pos
  have hw_sum : ∑ s, w s = 1 := by
    dsimp [w]; rw [← Finset.sum_div]
    have : ∑ s : Fin (z' l), (P.slabM s : ℝ) = (P.totalM : ℝ) := by unfold BlockPart.totalM; push_cast; rfl
    rw [this, div_self hM_pos.ne']
  have hw_hi : ∀ s, w s ≤ 2 / (z' l : ℝ) := fun s => by
    have hz'p : (0 : ℝ) < z' l := by exact_mod_cast (by omega : 0 < z' l)
    have hhi_s : (P.slabM s : ℝ) ≤ (m l : ℝ) * R l ^ 2 := by
      have : (P.slabM s : ℝ) ≤ ((m l * (l + 3) ^ 2 : ℕ) : ℝ) := by exact_mod_cast hslab_hi s
      push_cast at this; unfold R; linarith
    have hm2_le : (m l : ℝ) ^ 2 ≤ (1 / 2 : ℝ) * R l := by
      have hml_le : (m l : ℝ) ≤ F * Real.sqrt (β l) := Nat.floor_le (by positivity)
      have hm2 : (m l : ℝ) ^ 2 ≤ F ^ 2 * β l := by
        have := pow_le_pow_left₀ (Nat.cast_nonneg _) hml_le 2; rwa [mul_pow, Real.sq_sqrt (hp l).le] at this
      have h3 : (m l : ℝ) ^ 2 ≤ F ^ 2 * R l ^ ((3 : ℝ) / 5) :=
        hm2.trans (mul_le_mul_of_nonneg_left hβ_hi (sq_nonneg F))
      have hR25 : 2 * F ^ 2 ≤ R l ^ ((2 : ℝ) / 5) := by
        have := Real.rpow_le_rpow (by positivity) hR_big2 (show (0 : ℝ) ≤ 2 / 5 by norm_num)
        rw [← Real.rpow_mul (by positivity)] at this
        norm_num at this; exact this
      have hmul := mul_le_mul_of_nonneg_right hR25 (Real.rpow_nonneg (R_pos l).le ((3 : ℝ) / 5))
      rw [← Real.rpow_add (R_pos l)] at hmul
      norm_num at hmul; linarith only [h3, hmul]
    have hz'_le : (z' l : ℝ) * (m l : ℝ) ≤ (3 / 2 : ℝ) * R l := by
      have h1 : (z l * m l : ℕ) ≤ l + 3 := by omega
      have h2 : (r l : ℕ) ≤ m l := (Nat.mod_lt (l + 3) hml1).le
      have h1r : (z l : ℝ) * (m l : ℝ) ≤ R l := by
        have : ((z l * m l : ℕ) : ℝ) ≤ ((l + 3 : ℕ) : ℝ) := by exact_mod_cast h1
        push_cast at this; unfold R; linarith
      have h2r : (r l : ℝ) ≤ (m l : ℝ) := by exact_mod_cast h2
      dsimp [z']; push_cast; linarith [mul_le_mul_of_nonneg_right h2r (Nat.cast_nonneg (α := ℝ) (m l)), hm2_le]
    dsimp [w]; rw [div_le_div_iff₀ hM_pos hz'p]
    have hV : (V (torus l) : ℝ) = R l ^ 3 := V_eq_R_pow l
    rw [hV] at hM_lo
    calc (P.slabM s : ℝ) * (z' l : ℝ) ≤ ((m l : ℝ) * R l ^ 2) * (z' l : ℝ) := mul_le_mul_of_nonneg_right hhi_s hz'p.le
      _ = ((z' l : ℝ) * (m l : ℝ)) * R l ^ 2 := by ring
      _ ≤ ((3 / 2 : ℝ) * R l) * R l ^ 2 := mul_le_mul_of_nonneg_right hz'_le (sq_nonneg _)
      _ = 2 * ((3 / 4 : ℝ) * R l ^ 3) := by ring
      _ ≤ 2 * (P.totalM : ℝ) := by linarith only [hM_lo]
  exact b1_window_finish hp hF hε0 hε0_le hη hml1 hzl2 hzm_eq (Nat.mod_lt (l + 3) hml1) hma3 hmb3
    hEl_a hEl_b h2p (Nat.floor_le (by positivity)) hz_big hzl1600 hβ_hi htw_l hlog_l hval_l
    htotalD_eq (min_le_left _ _) h2d_le_p hM_pos hM_big hx_lo hx_hi hk_eq heven hslab_lo hw_pos hw_sum hw_hi

end LowerB1e

end FerroHelix
