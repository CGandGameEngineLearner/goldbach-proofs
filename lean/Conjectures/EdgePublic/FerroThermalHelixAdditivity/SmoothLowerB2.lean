import Mathlib
import Conjectures.EdgePublic.FerroThermalHelixAdditivity.SmoothLowerB2g2

open scoped BigOperators Real Matrix Classical
open Filter Topology
open Conjectures.EdgePublic.FerroSingleDeficitEntropy
open FerroSpinGap hiding R X tip V card_X R_pos V_eq_R_pow

/-!
Window lower bound Case B2 (`η * V ≤ p ≤ V / 2`, `R^{3/5} ≤ β`, `B ≤ C * Q`):
uses `mkSlabPartGen`, `bessel_real_to_complex_site`, `site_block_proj_W_lower`,
`cube_eInt_dB_eq_form`, and the uniform `(1 + δ)` constant-bound trick on `EarnB`
to deduce `window_lower_B2`, following Chapter 31 of
LUOLINGc325/EDGE-Public papers/quantum-ferromagnets-cycles-diffusion/V08/paper.md.
-/

namespace FerroHelix

section LowerB2

private lemma b2_inv_le {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 16) :
    (1 + t) ^ 4 / (1 - t) ^ 4 ≤ 1 + 12 * t := by
  have hd : 0 < (1 - t) ^ 4 := pow_pos (by linarith) 4
  rw [div_le_iff₀ hd]
  have hfac : (1 + 12 * t) * (1 - t) ^ 4 - (1 + t) ^ 4 =
      4 * t * (1 - 12 * t + 16 * t ^ 2 - 12 * t ^ 3 + 3 * t ^ 4) := by ring
  have hnn : 0 ≤ 1 - 12 * t + 16 * t ^ 2 - 12 * t ^ 3 + 3 * t ^ 4 := by
    have h1 : 0 ≤ 1 - 12 * t := by linarith
    have h2 : 0 ≤ t ^ 2 * (16 - 12 * t) := mul_nonneg (sq_nonneg t) (by linarith)
    have h3 : 0 ≤ 3 * t ^ 4 := by positivity
    linarith
  linarith [mul_nonneg (by linarith : 0 ≤ 4 * t) hnn]

private lemma b2_tendsto_rpow_neg {c : ℝ} (hc : 0 < c) :
    Tendsto (fun l : ℕ => R l ^ (-c)) atTop (𝓝 0) := by
  have hRtop : Tendsto R atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (3 : ℝ)))
  have h1 : Tendsto (fun l : ℕ => (R l ^ c)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop hc).comp hRtop)
  exact h1.congr fun l => (Real.rpow_neg (R_pos l).le c).symm

private lemma b2_tendsto_log_rpow_neg {c : ℝ} (hc : 0 < c) :
    Tendsto (fun l : ℕ => Real.log (R l) / R l ^ c) atTop (𝓝 0) := by
  have hRtop : Tendsto R atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (3 : ℝ)))
  exact (isLittleO_log_rpow_atTop hc).tendsto_div_nhds_zero.comp hRtop

private lemma b2_limits {β : ℕ → ℝ} (hp : ∀ l, 0 < β l)
    (hβ : Tendsto β atTop atTop) (hh : Tendsto (fun l => β l / R l ^ 2) atTop (𝓝 0))
    {F u v t0 ε0 : ℝ} {a b : ℕ} (hF : 0 < F) (ht0_pos : 0 < t0) (ht0_lt1 : t0 < 1)
    (ht0_eq : (a : ℝ) + t0 * ((b : ℝ) - (a : ℝ)) = xc * F ^ 3)
    (hε0 : 0 < ε0) (hy_line : pressure 0 - ε0 / 2 < u / F ^ 3 + v * xc) :
    let m : ℕ → ℕ := fun l => Nat.floor (F * Real.sqrt (β l))
    let z : ℕ → ℕ := fun l => (l + 3) / m l
    let qb : ℕ → ℕ := fun l => min (z l ^ 2) (Nat.floor (t0 * (z l : ℝ) ^ 2))
    Tendsto m atTop atTop ∧
    Tendsto (fun l => (m l : ℝ) / Real.sqrt (β l)) atTop (𝓝 F) ∧
    Tendsto (fun l => (z l : ℝ)) atTop atTop ∧
    Tendsto (fun l => (z l : ℝ) ^ 3 / Q β l) atTop (𝓝 (1 / F ^ 3)) ∧
    (∀ᶠ l in atTop, pressure 0 - ε0 / 2 <
      ((z l : ℝ) ^ 3 * u + v * (((z l : ℝ) ^ 3 - (z l : ℝ) * (qb l : ℝ)) * (a : ℝ) +
        (z l : ℝ) * (qb l : ℝ) * (b : ℝ))) / Q β l) := by
  intro m z qb
  have hsqrt_β : Tendsto (fun l => Real.sqrt (β l)) atTop atTop := Real.tendsto_sqrt_atTop.comp hβ
  have hm_top : Tendsto m atTop atTop := tendsto_nat_floor_atTop.comp (hsqrt_β.const_mul_atTop hF)
  have hratio_m : Tendsto (fun l => (m l : ℝ) / Real.sqrt (β l)) atTop (𝓝 F) := by
    have hlo : Tendsto (fun l => F - 1 / Real.sqrt (β l)) atTop (𝓝 F) := by
      have h1 : Tendsto (fun l => F - 1 / Real.sqrt (β l)) atTop (𝓝 (F - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hsqrt_β)
      rwa [sub_zero] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
    · exact Eventually.of_forall fun l => by
        have hs : 0 < Real.sqrt (β l) := Real.sqrt_pos.mpr (hp l)
        rw [show F - 1 / Real.sqrt (β l) = (F * Real.sqrt (β l) - 1) / Real.sqrt (β l) by field_simp [hs.ne']]
        exact div_le_div_of_nonneg_right (Nat.sub_one_lt_floor _).le hs.le
    · exact Eventually.of_forall fun l =>
        (div_le_iff₀ (Real.sqrt_pos.mpr (hp l))).mpr (Nat.floor_le (by positivity))
  have hz_top : Tendsto (fun l => (z l : ℝ)) atTop atTop := by
    have hRr : Tendsto (fun l => R l / (F * Real.sqrt (β l))) atTop atTop := by
      have hsq : Tendsto (fun l => R l ^ 2 / (F ^ 2 * β l)) atTop atTop := by
        have h1 : Tendsto (fun l => (β l / R l ^ 2)⁻¹ / F ^ 2) atTop atTop :=
          (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hh
            (Eventually.of_forall fun l => div_pos (hp l) (sq_pos_of_pos (R_pos l))))).atTop_div_const (pow_pos hF 2)
        exact h1.congr fun l => by rw [inv_div]; field_simp
      refine (Real.tendsto_sqrt_atTop.comp hsq).congr fun l => ?_
      change Real.sqrt (R l ^ 2 / (F ^ 2 * β l)) = R l / (F * Real.sqrt (β l))
      rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (R_pos l).le, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hF.le]
    refine tendsto_atTop_mono' atTop ?_ (hRr.atTop_add (tendsto_const_nhds (x := (-1 : ℝ))))
    filter_upwards [hm_top.eventually_ge_atTop 1] with l hm1
    have hmp : (0 : ℝ) < m l := by exact_mod_cast hm1
    have hdiv : l + 3 < (z l + 1) * m l := by
      have h1 := Nat.div_add_mod (l + 3) (m l)
      have h2 := Nat.mod_lt (l + 3) hm1
      dsimp [z]; nlinarith
    have hdiv_r : R l < ((z l : ℝ) + 1) * (m l : ℝ) := by
      rw [show R l = ((l + 3 : ℕ) : ℝ) by unfold R; push_cast; ring]; exact_mod_cast hdiv
    have h1 := div_le_div_of_nonneg_left (R_pos l).le hmp (Nat.floor_le (by positivity) : (m l : ℝ) ≤ F * Real.sqrt (β l))
    have h2 : R l / (m l : ℝ) < (z l : ℝ) + 1 := (div_lt_iff₀ hmp).mpr hdiv_r
    linarith
  have hlim_z3 : Tendsto (fun l => (z l : ℝ) ^ 3 / Q β l) atTop (𝓝 (1 / F ^ 3)) := by
    have hzm_lim : Tendsto (fun l => ((z l : ℝ) * (m l : ℝ)) / R l) atTop (𝓝 1) := by
      have hlo : Tendsto (fun l => 1 - 1 / (z l : ℝ)) atTop (𝓝 1) := by
        have h1 : Tendsto (fun l => 1 - 1 / (z l : ℝ)) atTop (𝓝 (1 - 0)) :=
          tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hz_top)
        rwa [sub_zero] at h1
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
      · filter_upwards [hz_top.eventually_ge_atTop 1, hm_top.eventually_ge_atTop 1] with l hz1 hm1
        have hzp : (0 : ℝ) < z l := by linarith
        have hdm := Nat.div_add_mod (l + 3) (m l)
        have hml := Nat.mod_lt (l + 3) hm1
        have hzmp : R l ≤ ((z l : ℝ) + 1) * (m l : ℝ) := by
          have : l + 3 ≤ (z l + 1) * m l := by dsimp [z]; nlinarith
          rw [show R l = ((l + 3 : ℕ) : ℝ) by unfold R; push_cast; ring]; exact_mod_cast this
        have h1 : 1 - 1 / (z l : ℝ) ≤ (z l : ℝ) / ((z l : ℝ) + 1) := by
          rw [one_sub_div hzp.ne', div_le_div_iff₀ hzp (by linarith)]; nlinarith
        have h2 : (z l : ℝ) / ((z l : ℝ) + 1) ≤ (z l : ℝ) * (m l : ℝ) / R l := by
          rw [div_le_div_iff₀ (by linarith) (R_pos l)]; nlinarith [hzmp, hzp]
        linarith
      · exact Eventually.of_forall fun l => (div_le_one (R_pos l)).mpr (by
          have : z l * m l ≤ l + 3 := Nat.div_mul_le_self _ _
          rw [show R l = ((l + 3 : ℕ) : ℝ) by unfold R; push_cast; ring]; exact_mod_cast this)
    have h1 : Tendsto (fun l => ((z l : ℝ) * (m l : ℝ) / R l) ^ 3 / ((m l : ℝ) / Real.sqrt (β l)) ^ 3)
        atTop (𝓝 (1 / F ^ 3)) := by
      have ht := (hzm_lim.pow 3).div (hratio_m.pow 3) (by positivity)
      rwa [one_pow] at ht
    refine h1.congr fun l => ?_
    have hQp : Q β l = R l ^ 3 * (β l) ^ (-(3 : ℝ) / 2) := by unfold Q; rw [V_eq_R_pow]
    have hβ_p : (β l) ^ (-(3 : ℝ) / 2) = (Real.sqrt (β l) ^ 3)⁻¹ := by
      rw [show (-(3 : ℝ) / 2) = -((3 : ℝ) / 2) by ring, Real.rpow_neg (hp l).le,
        Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (hp l).le]; norm_num
    by_cases hm0 : m l = 0
    · simp [z, hm0]
    · have hmr : (m l : ℝ) ≠ 0 := by exact_mod_cast hm0
      rw [hQp, hβ_p, div_pow, div_pow]; field_simp [hmr, (R_pos l).ne', (Real.sqrt_pos.mpr (hp l)).ne']
  have hqb_lim : Tendsto (fun l => (qb l : ℝ) / (z l : ℝ) ^ 2) atTop (𝓝 t0) := by
    have hlo : Tendsto (fun l => t0 - 1 / (z l : ℝ) ^ 2) atTop (𝓝 t0) := by
      have h1 : Tendsto (fun l => t0 - 1 / (z l : ℝ) ^ 2) atTop (𝓝 (t0 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hz_top))
      rwa [sub_zero] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
    · filter_upwards [hz_top.eventually_ge_atTop 1] with l hz1
      have hzp : (0 : ℝ) < z l := by linarith
      have hqb_eq : qb l = Nat.floor (t0 * (z l : ℝ) ^ 2) :=
        min_eq_right (Nat.floor_le_of_le (by have := mul_le_mul_of_nonneg_right ht0_lt1.le (sq_nonneg (z l : ℝ)); simpa using this))
      rw [hqb_eq, show t0 - 1 / (z l : ℝ) ^ 2 = (t0 * (z l : ℝ) ^ 2 - 1) / (z l : ℝ) ^ 2 by field_simp [hzp.ne']]
      exact div_le_div_of_nonneg_right (Nat.sub_one_lt_floor _).le (sq_nonneg _)
    · filter_upwards [hz_top.eventually_ge_atTop 1] with l hz1
      have hzp : (0 : ℝ) < z l := by linarith
      have hqb_eq : qb l = Nat.floor (t0 * (z l : ℝ) ^ 2) :=
        min_eq_right (Nat.floor_le_of_le (by have := mul_le_mul_of_nonneg_right ht0_lt1.le (sq_nonneg (z l : ℝ)); simpa using this))
      rw [hqb_eq]
      exact (div_le_iff₀ (sq_pos_of_pos hzp)).mpr (Nat.floor_le (mul_nonneg ht0_pos.le (sq_nonneg _)))
  have hcoeff : Tendsto (fun l => u + v * ((a : ℝ) + ((qb l : ℝ) / (z l : ℝ) ^ 2) * ((b : ℝ) - (a : ℝ))))
      atTop (𝓝 (u + v * (xc * F ^ 3))) := by
    have ht : Tendsto (fun l => u + v * ((a : ℝ) + ((qb l : ℝ) / (z l : ℝ) ^ 2) * ((b : ℝ) - (a : ℝ))))
        atTop (𝓝 (u + v * ((a : ℝ) + t0 * ((b : ℝ) - (a : ℝ))))) :=
      ((hqb_lim.mul_const ((b : ℝ) - (a : ℝ))).const_add (a : ℝ)).const_mul v |>.const_add u
    rwa [ht0_eq] at ht
  have hlim_val : Tendsto (fun l =>
      ((z l : ℝ) ^ 3 * u + v * (((z l : ℝ) ^ 3 - (z l : ℝ) * (qb l : ℝ)) * (a : ℝ) + (z l : ℝ) * (qb l : ℝ) * (b : ℝ))) / Q β l)
      atTop (𝓝 (u / F ^ 3 + v * xc)) := by
    have hprod := hlim_z3.mul hcoeff
    rw [show (1 / F ^ 3) * (u + v * (xc * F ^ 3)) = u / F ^ 3 + v * xc by field_simp [hF.ne']] at hprod
    refine hprod.congr' ?_
    filter_upwards [hz_top.eventually_ge_atTop 1] with l hz1
    have hzp : (0 : ℝ) < z l := by linarith
    field_simp [hzp.ne']; ring
  exact ⟨hm_top, hratio_m, hz_top, hlim_z3, hlim_val.eventually (lt_mem_nhds hy_line)⟩

private lemma b2_cube_en_le {l m z r : ℕ} (hzm : z * m + r = l + 3) (hm1 : 1 ≤ m) (hz2 : 2 ≤ z)
    (deg : Fin z × Fin z × Fin z → ℕ) (hdeg_fit : ∀ j, 2 * deg j + 1 ≤ m ^ 3)
    (j : Fin z × Fin z × Fin z)
    (φ_all : ∀ i : (mkSlabPartGen l m z r hzm hm1 hz2 deg hdeg_fit).Idx,
      Finset ((mkSlabPartGen l m z r hzm hm1 hz2 deg hdeg_fit).site i) → ℝ) :
    let P := mkSlabPartGen l m z r hzm hm1 hz2 deg hdeg_fit
    let Ecr := Finset.univ.filter fun e : E (torus l) => (P.equiv.symm e.1).1 ≠ (P.equiv.symm (tip e)).1
    let toX : Fin z × Fin z × Fin z → X (rectBox (fun _ => m)) → X (torus l) :=
      fun ⟨j0, j1, j2⟩ u t =>
        (((if t = 0 then j0.val else if t = 1 then j1.val else j2.val) * m + (u t).val : ℕ) : ZMod (l + 3))
    let dB : ℝ := (1 / 2 : ℝ) * ∑ e ∈ Ecr,
      ∑ S ∈ Finset.univ.filter (fun S : Finset (X (rectBox (fun _ => m))) =>
        (∃ a, toX j a = e.1 ∧ a ∈ S) ∨ (∃ a, toX j a = tip e ∧ a ∈ S)),
        φ_all (Sum.inl j) S ^ 2
    ((1 / 4 : ℝ) * ∑ e : E (torus l), P.edgeIntEnergy φ_all (Sum.inl j) e + dB) =
      (1 / 4 : ℝ) * ∑ e : E (rectBox (fun _ => m)),
        ∑ A : Config (rectBox (fun _ => m)), (φ_all (Sum.inl j) (exchange e A) - φ_all (Sum.inl j) A) ^ 2 +
      ∑ A : Config (rectBox (fun _ => m)), deficitWall (rectBox (fun _ => m)) A * φ_all (Sum.inl j) A ^ 2 := by
  intro P Ecr toX dB
  have hmap : ∀ (u : X (rectBox (fun _ => m))) (d : Fin 3) (h : (u d).val + 1 < m),
      P.equiv ⟨Sum.inl j, Function.update u d ⟨(u d).val + 1, h⟩⟩ = tip (P.equiv ⟨Sum.inl j, u⟩, d) := fun u d h => by
    funext t
    have htip_t : tip (P.equiv ⟨Sum.inl j, u⟩, d) t = P.equiv ⟨Sum.inl j, u⟩ t + if t = d then 1 else 0 := by
      rfl
    rw [htip_t]
    change (((if t = 0 then j.1.val else if t = 1 then j.2.1.val else j.2.2.val) * m +
        (Function.update u d ⟨(u d).val + 1, h⟩ t).val : ℕ) : ZMod (l + 3)) =
      (((if t = 0 then j.1.val else if t = 1 then j.2.1.val else j.2.2.val) * m + (u t).val : ℕ) : ZMod (l + 3)) +
        (if t = d then 1 else 0)
    by_cases ht : t = d
    · subst ht
      have hu1 : (Function.update u t ⟨(u t).val + 1, h⟩ t).val = (u t).val + 1 := by
        change ((Function.update (fun a => u a) t ⟨(u t).val + 1, h⟩ t) : Fin m).val = (u t).val + 1
        rw [Function.update_self]
      rw [ite_eq_left rfl, hu1]; push_cast; ring
    · have hu1 : (Function.update u d ⟨(u d).val + 1, h⟩ t).val = (u t).val := by
        change ((Function.update (fun a => u a) d ⟨(u d).val + 1, h⟩ t) : Fin m).val = (u t).val
        rw [Function.update_of_ne ht]
      rw [ite_eq_right ht, hu1, add_zero]
  have hval_toFun : ∀ (u : X (rectBox (fun _ => m))) (d : Fin 3),
      (P.equiv ⟨Sum.inl j, u⟩ d).val =
        (if d = 0 then j.1.val else if d = 1 then j.2.1.val else j.2.2.val) * m + (u d).val := fun u d => by
    have hj_lt : (if d = 0 then j.1.val else if d = 1 then j.2.1.val else j.2.2.val) < z := by
      fin_cases d <;> simp [j.1.isLt, j.2.1.isLt, j.2.2.isLt]
    have hu_lt : (u d).val < m := (u d).isLt
    have hcast : P.equiv ⟨Sum.inl j, u⟩ d =
        (((if d = 0 then j.1.val else if d = 1 then j.2.1.val else j.2.2.val) * m + (u d).val : ℕ) : ZMod (l + 3)) := by
      dsimp only [P, mkSlabPartGen, Equiv.coe_fn_mk]
      fin_cases d <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ite_true, ite_false, Fin.reduceEq] <;> push_cast <;> rfl
    rw [hcast]
    exact ZMod.val_natCast_of_lt (by nlinarith)
  have hbdry : ∀ (u : X (rectBox (fun _ => m))) (d : Fin 3), (u d).val + 1 = m →
      (P.equiv.symm (tip (P.equiv ⟨Sum.inl j, u⟩, d))).1 ≠ Sum.inl j := fun u d heq he => by
    have hj_lt : (if d = 0 then j.1.val else if d = 1 then j.2.1.val else j.2.2.val) < z := by
      fin_cases d <;> simp [j.1.isLt, j.2.1.isLt, j.2.2.isLt]
    have hval := hval_toFun u d
    have htv : (tip (P.equiv ⟨Sum.inl j, u⟩, d) d).val =
        ((if d = 0 then j.1.val else if d = 1 then j.2.1.val else j.2.2.val) + 1) * m % (l + 3) := by
      have ht1 : tip (P.equiv ⟨Sum.inl j, u⟩, d) d = P.equiv ⟨Sum.inl j, u⟩ d + 1 := by
        change P.equiv ⟨Sum.inl j, u⟩ d + (if d = d then 1 else 0) = _; simp
      rw [ht1, ZMod.val_add, ZMod.val_one'' (by omega), hval]; congr 1; nlinarith
    cases hs : P.equiv.symm (tip (P.equiv ⟨Sum.inl j, u⟩, d)) with | mk i' s' =>
    have hi' : i' = Sum.inl j := by simpa [hs] using he
    subst hi'
    have hback : P.equiv ⟨Sum.inl j, s'⟩ = tip (P.equiv ⟨Sum.inl j, u⟩, d) := by rw [← hs, Equiv.apply_symm_apply]
    have hsv := hval_toFun s' d
    have hcon := congrArg ZMod.val (congrFun hback d)
    rw [hsv, htv] at hcon
    have hslt : (s' d).val < m := (s' d).isLt
    by_cases hlast : (if d = 0 then j.1.val else if d = 1 then j.2.1.val else j.2.2.val) + 1 < z
    · rw [Nat.mod_eq_of_lt (by nlinarith)] at hcon; nlinarith
    · by_cases hr0 : r = 0
      · rw [show ((if d = 0 then j.1.val else if d = 1 then j.2.1.val else j.2.2.val) + 1) * m = l + 3 by nlinarith,
          Nat.mod_self] at hcon
        have hpos : 0 < (if d = 0 then j.1.val else if d = 1 then j.2.1.val else j.2.2.val) * m := by nlinarith
        omega
      · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
        rw [Nat.mod_eq_of_lt (by nlinarith)] at hcon; nlinarith
  have hbdry_in : ∀ (u : X (rectBox (fun _ => m))) (d : Fin 3), (u d).val = 0 →
      (P.equiv.symm (fun t : Fin 3 => P.equiv ⟨Sum.inl j, u⟩ t - if t = d then 1 else 0)).1 ≠ Sum.inl j := fun u d h0 he => by
    have hj_lt : (if d = 0 then j.1.val else if d = 1 then j.2.1.val else j.2.2.val) < z := by
      fin_cases d <;> simp [j.1.isLt, j.2.1.isLt, j.2.2.isLt]
    cases hs : P.equiv.symm (fun t : Fin 3 => P.equiv ⟨Sum.inl j, u⟩ t - if t = d then 1 else 0) with | mk i' s' =>
    have hi' : i' = Sum.inl j := by simpa [hs] using he
    subst hi'
    have hback : P.equiv ⟨Sum.inl j, s'⟩ = fun t : Fin 3 => P.equiv ⟨Sum.inl j, u⟩ t - if t = d then 1 else 0 := by
      rw [← hs]; exact Equiv.apply_symm_apply P.equiv _
    have hadd := congrArg (fun x : ZMod (l + 3) => x + 1) (congrFun hback d)
    simp only [ite_true, sub_add_cancel] at hadd
    have hsv := hval_toFun s' d
    have huv : (P.equiv ⟨Sum.inl j, u⟩ d).val =
        (if d = 0 then j.1.val else if d = 1 then j.2.1.val else j.2.2.val) * m := by
      rw [hval_toFun u d, h0, add_zero]
    have hcon := congrArg ZMod.val hadd
    rw [ZMod.val_add, ZMod.val_one'' (by omega), hsv, huv] at hcon
    have hslt : (s' d).val < m := (s' d).isLt
    by_cases hlast : (if d = 0 then j.1.val else if d = 1 then j.2.1.val else j.2.2.val) * m + (s' d).val + 1 < l + 3
    · rw [Nat.mod_eq_of_lt hlast] at hcon; omega
    · have heq_l : (if d = 0 then j.1.val else if d = 1 then j.2.1.val else j.2.2.val) * m + (s' d).val + 1 = l + 3 := by nlinarith
      rw [heq_l, Nat.mod_self] at hcon; nlinarith
  have hform := cube_eInt_dB_eq_form P (Sum.inl j) (Equiv.refl _) hmap hbdry hbdry_in φ_all
  have hid : ∀ s : Finset (X (rectBox (fun _ => m))), s.image (⇑(Equiv.refl (X (rectBox (fun _ => m))))) = s :=
    fun s => by ext a; simp only [Finset.mem_image, Equiv.refl_apply, exists_eq_right]
  refine hform.symm.trans ?_
  refine congrArg₂ (fun a b : ℝ => a + b) ?_ ?_
  · refine congrArg (fun s : ℝ => (1 / 4 : ℝ) * s) (Finset.sum_congr rfl fun e _ =>
      Finset.sum_congr rfl fun A _ => by
        refine congrArg (fun z : ℝ => z ^ 2) (congrArg₂ (fun a b : ℝ => a - b) ?_ ?_)
        · exact congrArg (φ_all (Sum.inl j)) (hid (exchange e A))
        · exact congrArg (φ_all (Sum.inl j)) (hid A))
  · exact Finset.sum_congr rfl fun A _ =>
      congrArg (fun z : ℝ => deficitWall (rectBox fun x => m) A * z ^ 2) (congrArg (φ_all (Sum.inl j)) (hid A))

private lemma b2_hB_cmp {l b : ℕ} {η δ x βl : ℝ} {p sumD : ℕ}
    (hδ : 0 < δ) (hδ_le1 : δ ≤ 1) (hβp : 0 < βl) (h2p : 2 * p ≤ V (torus l))
    (h2d_le_p : sumD ≤ p) (h2d_le_V : 2 * sumD ≤ V (torus l))
    (h2d_sm : 2 * (sumD : ℝ) ≤ (δ / 200) * (V (torus l) : ℝ))
    (hx_def : x = ((p : ℝ) - (sumD : ℝ)) / ((V (torus l) - 2 * sumD : ℕ) : ℝ))
    (hM_pos : 0 < ((V (torus l) - 2 * sumD : ℕ) : ℝ)) :
    βl * (x * (1 - x) * FerroSpinGap.gap l * (V (torus l) : ℝ)) ≤ (1 + δ / 25) * Bval l βl p := by
  have hV_pos : 0 < (V (torus l) : ℝ) := by rw [V_eq_R_pow]; exact pow_pos (R_pos l) 3
  have hM_eq : ((V (torus l) - 2 * sumD : ℕ) : ℝ) = (V (torus l) : ℝ) - 2 * (sumD : ℝ) := by
    rw [Nat.cast_sub h2d_le_V, Nat.cast_mul, Nat.cast_ofNat]
  have hrat : (V (torus l) : ℝ) / ((V (torus l) - 2 * sumD : ℕ) : ℝ) ≤ 1 + δ / 100 := by
    rw [div_le_iff₀ hM_pos, hM_eq]
    have hmul : (1 + δ / 100) * (2 * (sumD : ℝ)) ≤ (1 + δ / 100) * ((δ / 200) * (V (torus l) : ℝ)) :=
      mul_le_mul_of_nonneg_left h2d_sm (by linarith only [hδ])
    have h1d : (1 + δ / 100) * (δ / 200) ≤ δ / 100 := by nlinarith only [hδ, hδ_le1]
    have hmul2 := mul_le_mul_of_nonneg_right h1d hV_pos.le
    linarith only [hmul, hmul2]
  have hrat2 : ((V (torus l) : ℝ) / ((V (torus l) - 2 * sumD : ℕ) : ℝ)) ^ 2 ≤ 1 + δ / 25 := by
    have h1 := pow_le_pow_left₀ (div_nonneg hV_pos.le hM_pos.le) hrat 2
    nlinarith only [h1, hδ, hδ_le1]
  have hx_prod : x * (1 - x) * (V (torus l) : ℝ) ≤
      ((V (torus l) : ℝ) / ((V (torus l) - 2 * sumD : ℕ) : ℝ)) ^ 2 *
      ((p : ℝ) * (1 - (p : ℝ) / (V (torus l) : ℝ))) := by
    have h1x : 1 - x = ((V (torus l) : ℝ) - (p : ℝ) - (sumD : ℝ)) / ((V (torus l) - 2 * sumD : ℕ) : ℝ) := by
      rw [hx_def, one_sub_div hM_pos.ne', hM_eq]; congr 1; ring
    have hnum : ((p : ℝ) - (sumD : ℝ)) * ((V (torus l) : ℝ) - (p : ℝ) - (sumD : ℝ)) ≤
        (p : ℝ) * ((V (torus l) : ℝ) - (p : ℝ)) := by
      have hd_nn : (0 : ℝ) ≤ (sumD : ℝ) := Nat.cast_nonneg _
      have hpd : 0 ≤ (p : ℝ) - (sumD : ℝ) := by
        have : (sumD : ℝ) ≤ (p : ℝ) := by exact_mod_cast h2d_le_p
        linarith only [this]
      have hVd : 0 ≤ (V (torus l) : ℝ) - (p : ℝ) - (sumD : ℝ) := by
        have h2pr : 2 * (p : ℝ) ≤ (V (torus l) : ℝ) := by exact_mod_cast h2p
        linarith only [h2pr, hpd, hd_nn]
      nlinarith only [hd_nn, hpd, hVd]
    rw [h1x, hx_def]
    have hVp : (p : ℝ) * (1 - (p : ℝ) / (V (torus l) : ℝ)) * (V (torus l) : ℝ) = (p : ℝ) * ((V (torus l) : ℝ) - (p : ℝ)) := by
      field_simp [hV_pos.ne']
    calc ((p : ℝ) - (sumD : ℝ)) / ((V (torus l) - 2 * sumD : ℕ) : ℝ) *
          (((V (torus l) : ℝ) - (p : ℝ) - (sumD : ℝ)) / ((V (torus l) - 2 * sumD : ℕ) : ℝ)) * (V (torus l) : ℝ)
        = (((p : ℝ) - (sumD : ℝ)) * ((V (torus l) : ℝ) - (p : ℝ) - (sumD : ℝ))) *
            ((V (torus l) : ℝ) / ((V (torus l) - 2 * sumD : ℕ) : ℝ) ^ 2) := by ring
      _ ≤ ((p : ℝ) * ((V (torus l) : ℝ) - (p : ℝ))) *
            ((V (torus l) : ℝ) / ((V (torus l) - 2 * sumD : ℕ) : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hnum (div_nonneg hV_pos.le (sq_nonneg _))
      _ = ((V (torus l) : ℝ) / ((V (torus l) - 2 * sumD : ℕ) : ℝ)) ^ 2 *
            ((p : ℝ) * (1 - (p : ℝ) / (V (torus l) : ℝ))) := by
          rw [← hVp]; field_simp [hV_pos.ne', hM_pos.ne']
  have hgap_nn := (FerroSpinGap.gap_pos l).le
  have hB_nn : 0 ≤ (p : ℝ) * (1 - (p : ℝ) / (V (torus l) : ℝ)) := by
    have h1 : (p : ℝ) / (V (torus l) : ℝ) ≤ 1 := by
      rw [div_le_one hV_pos]
      have h2pr : 2 * (p : ℝ) ≤ (V (torus l) : ℝ) := by exact_mod_cast h2p
      linarith only [h2pr, Nat.cast_nonneg (α := ℝ) p]
    exact mul_nonneg (Nat.cast_nonneg _) (by linarith only [h1])
  calc βl * (x * (1 - x) * FerroSpinGap.gap l * (V (torus l) : ℝ))
      = βl * FerroSpinGap.gap l * (x * (1 - x) * (V (torus l) : ℝ)) := by ring
    _ ≤ βl * FerroSpinGap.gap l * ((1 + δ / 25) * ((p : ℝ) * (1 - (p : ℝ) / (V (torus l) : ℝ)))) :=
        mul_le_mul_of_nonneg_left (hx_prod.trans (mul_le_mul_of_nonneg_right hrat2 hB_nn)) (mul_nonneg hβp.le hgap_nn)
    _ = (1 + δ / 25) * Bval l βl p := by unfold Bval; ring

private lemma b2_hC0_def {l b ml zl : ℕ} {F c0 εh K_mr hK_m3 A1 C1 : ℝ}
    (hF : 0 < F) (hc0 : 0 < c0) (hεh : 0 < εh) (hC1_ge1 : 1 ≤ C1) (hK_m3_nn : 0 ≤ hK_m3)
    (hA1_nn : 0 ≤ A1) (hK_mr_nn : 0 ≤ K_mr)
    (hRp : 0 < R l) (hR1 : 1 ≤ R l)
    (hmr_bd : (ml : ℝ) / R l ≤ K_mr * R l ^ (-(3 : ℝ) / 5))
    (hm3_hi : (ml : ℝ) ^ 3 ≤ hK_m3 * R l ^ ((6 : ℝ) / 5))
    (hm2_lo : (F / 2) ^ 2 * R l ^ ((3 : ℝ) / 5) ≤ (ml : ℝ) ^ 2)
    (hzm_le : (zl : ℝ) * (ml : ℝ) ≤ R l)
    (hz2_le' : (zl : ℝ) ^ 2 ≤ (2 / F) ^ 2 * R l ^ ((7 : ℝ) / 5))
    (hC0_sV : R l ^ ((1 : ℝ) / 20) / Real.sqrt (V (torus l) : ℝ) = R l ^ (-(29 : ℝ) / 20))
    (hm3_sV2 : (ml : ℝ) ^ 3 * (R l ^ ((1 : ℝ) / 20) / Real.sqrt (V (torus l) : ℝ)) ^ 2 ≤ hK_m3 * R l ^ (-(17 : ℝ) / 10))
    (hr120 : R l ^ (-(1 : ℝ) / 20) < min (εh / (8 * (4 * Real.pi * A1 * (2 / F) ^ 2 + 1))) (εh / (16 * (8 * (b : ℝ) * (2 / F) ^ 2 + 1))))
    (hr35 : R l ^ (-(3 : ℝ) / 5) < min (1 / (32 * Real.pi * (K_mr + 1))) (c0 / (1024 * (2 * Real.pi * A1 * K_mr + 1))))
    (hr14 : R l ^ (-(1 : ℝ) / 4) < 1 / (hK_m3 + 1))
    (hr320 : R l ^ (-(3 : ℝ) / 20) < (c0 / 1024) * (F / 2) ^ 2 / (2 * Real.pi * A1 + 1))
    (hr2720 : R l ^ (-(27 : ℝ) / 20) < εh / (16 * 64))
    (hr2920 : R l ^ (-(29 : ℝ) / 20) < εh / 16)
    (h17_1_sm : R l ^ (-(17 : ℝ) / 10) ≤ 1 / (hK_m3 + 1))
    (hr45 : R l ^ (-(4 : ℝ) / 5) < εh * (F / 2) ^ 3 / (16 * ((b : ℝ) + 1)))
    (hA1_eq : A1 = 8 * (b : ℝ) * (1 + 4 * (b : ℝ) * (1 + 4 * C1) ^ b))
    (hC1_eq : C1 = max 1 ((256 * ((b : ℝ) + 1) / c0) ^ 2)) :
    let C0 : ℝ := R l ^ ((1 : ℝ) / 20)
    ∀ A1' C1' : ℝ,
      C1' = max 1 ((256 * ((b : ℝ) + 1) / c0) ^ 2) →
      A1' = 8 * (b : ℝ) * (1 + 4 * (b : ℝ) * (1 + 4 * C1') ^ b) →
      (zl : ℝ) ^ 3 * A1' * (2 * Real.pi * (ml : ℝ) / R l) *
        (C0 / Real.sqrt (V (torus l) : ℝ) + (ml : ℝ) ^ 3 * (C0 / Real.sqrt (V (torus l) : ℝ)) ^ 2) ≤ εh / 8 ∧
      2 * Real.pi * A1' ≤ (c0 / 1024) * (ml : ℝ) ^ 2 * R l * (C0 / Real.sqrt (V (torus l) : ℝ)) ∧
      2 * Real.pi * A1' * ((ml : ℝ) / R l) ≤ c0 / 1024 ∧
      8 * (b : ℝ) * (zl : ℝ) ^ 2 * (C0 / Real.sqrt (V (torus l) : ℝ)) ≤ εh / 16 ∧
      2 * (V (torus l) : ℝ) * (4 * C0 / Real.sqrt (V (torus l) : ℝ)) ^ 3 / 3 ≤ εh / 16 ∧
      C0 / Real.sqrt (V (torus l) : ℝ) ≤ εh / 16 ∧
      1 / (2 * Real.sqrt (V (torus l) : ℝ)) ≤ C0 / Real.sqrt (V (torus l) : ℝ) ∧
      (ml : ℝ) ^ 3 * (C0 / Real.sqrt (V (torus l) : ℝ)) ^ 2 ≤ C1' ∧
      16 * (b : ℝ) * C0 ^ 2 / (ml : ℝ) ^ 3 ≤ εh := by
  intro C0 A1' C1' hC1' hA1'
  have hC1_r : C1' = C1 := hC1'.trans hC1_eq.symm
  have hA1_r : A1' = A1 := by rw [hA1', hC1', ← hC1_eq, ← hA1_eq]
  rw [hC1_r, hA1_r]
  have hzm_d : (zl : ℝ) ^ 3 * ((ml : ℝ) / R l) ≤ (zl : ℝ) ^ 2 := by
    rw [show (zl : ℝ) ^ 3 * ((ml : ℝ) / R l) = (zl : ℝ) ^ 2 * (((zl : ℝ) * (ml : ℝ)) / R l) by ring]
    exact mul_le_of_le_one_right (sq_nonneg _) ((div_le_one hRp).mpr hzm_le)
  have hm3_sV : (ml : ℝ) ^ 3 * (C0 / Real.sqrt (V (torus l) : ℝ)) ≤ 1 := by
    rw [show C0 / Real.sqrt (V (torus l) : ℝ) = R l ^ (-(29 : ℝ) / 20) from hC0_sV]
    have h1 : (ml : ℝ) ^ 3 * R l ^ (-(29 : ℝ) / 20) ≤ hK_m3 * R l ^ (-(1 : ℝ) / 4) := by
      calc _ ≤ (hK_m3 * R l ^ ((6 : ℝ) / 5)) * R l ^ (-(29 : ℝ) / 20) :=
              mul_le_mul_of_nonneg_right hm3_hi (Real.rpow_nonneg hRp.le _)
        _ = hK_m3 * R l ^ (-(1 : ℝ) / 4) := by rw [mul_assoc, ← Real.rpow_add hRp]; norm_num
    have h2 := mul_le_mul_of_nonneg_left hr14.le hK_m3_nn
    exact h1.trans (h2.trans (by rw [mul_div_assoc']; exact (div_le_one (by linarith only [hK_m3_nn])).mpr (by linarith only [hK_m3_nn])))
  have h17_1 : (ml : ℝ) ^ 3 * (C0 / Real.sqrt (V (torus l) : ℝ)) ^ 2 ≤ 1 :=
    hm3_sV2.trans ((mul_le_mul_of_nonneg_left h17_1_sm hK_m3_nn).trans
      (by rw [mul_one_div]; exact (div_le_one (by linarith only [hK_m3_nn])).mpr (by linarith only [hK_m3_nn])))
  have hz2_sV : (zl : ℝ) ^ 2 * (C0 / Real.sqrt (V (torus l) : ℝ)) ≤ (2 / F) ^ 2 * R l ^ (-(1 : ℝ) / 20) := by
    rw [show C0 / Real.sqrt (V (torus l) : ℝ) = R l ^ (-(29 : ℝ) / 20) from hC0_sV]
    calc _ ≤ ((2 / F) ^ 2 * R l ^ ((7 : ℝ) / 5)) * R l ^ (-(29 : ℝ) / 20) :=
            mul_le_mul_of_nonneg_right hz2_le' (Real.rpow_nonneg hRp.le _)
      _ = (2 / F) ^ 2 * R l ^ (-(1 : ℝ) / 20) := by rw [mul_assoc, ← Real.rpow_add hRp]; norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, h17_1.trans hC1_ge1, ?_⟩
  · have hcomb : C0 / Real.sqrt (V (torus l) : ℝ) + (ml : ℝ) ^ 3 * (C0 / Real.sqrt (V (torus l) : ℝ)) ^ 2 ≤
        2 * (C0 / Real.sqrt (V (torus l) : ℝ)) := by
      rw [sq, ← mul_assoc]
      have hnn : 0 ≤ C0 / Real.sqrt (V (torus l) : ℝ) := by positivity
      have := mul_le_mul_of_nonneg_right hm3_sV hnn
      linarith only [this]
    have hsm := hr120.le.trans (min_le_left _ _)
    calc (zl : ℝ) ^ 3 * A1 * (2 * Real.pi * (ml : ℝ) / R l) *
            (C0 / Real.sqrt (V (torus l) : ℝ) + (ml : ℝ) ^ 3 * (C0 / Real.sqrt (V (torus l) : ℝ)) ^ 2)
        ≤ (zl : ℝ) ^ 3 * A1 * (2 * Real.pi * (ml : ℝ) / R l) * (2 * (C0 / Real.sqrt (V (torus l) : ℝ))) :=
            mul_le_mul_of_nonneg_left hcomb (by positivity)
      _ = (4 * Real.pi * A1) * ((zl : ℝ) ^ 3 * ((ml : ℝ) / R l) * (C0 / Real.sqrt (V (torus l) : ℝ))) := by ring
      _ ≤ (4 * Real.pi * A1) * ((zl : ℝ) ^ 2 * (C0 / Real.sqrt (V (torus l) : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hzm_d (by positivity)) (by positivity)
      _ ≤ (4 * Real.pi * A1 * (2 / F) ^ 2) * R l ^ (-(1 : ℝ) / 20) := by
            have := mul_le_mul_of_nonneg_left hz2_sV (show 0 ≤ 4 * Real.pi * A1 by positivity); linarith only [this]
      _ ≤ (4 * Real.pi * A1 * (2 / F) ^ 2 + 1) * (εh / (8 * (4 * Real.pi * A1 * (2 / F) ^ 2 + 1))) :=
            mul_le_mul (by linarith only []) hsm (Real.rpow_nonneg hRp.le _) (by positivity)
      _ = εh / 8 := by field_simp [(by positivity : 4 * Real.pi * A1 * (2 / F) ^ 2 + 1 ≠ 0)]
  · rw [show C0 / Real.sqrt (V (torus l) : ℝ) = R l ^ (-(29 : ℝ) / 20) from hC0_sV]
    have hlow : (c0 / 1024) * (F / 2) ^ 2 * R l ^ ((3 : ℝ) / 20) ≤
        (c0 / 1024) * (ml : ℝ) ^ 2 * R l * R l ^ (-(29 : ℝ) / 20) := by
      calc (c0 / 1024) * (F / 2) ^ 2 * R l ^ ((3 : ℝ) / 20)
          = (c0 / 1024) * ((F / 2) ^ 2 * R l ^ ((3 : ℝ) / 5)) * R l * R l ^ (-(29 : ℝ) / 20) := by
              have hp1 : R l ^ ((3 : ℝ) / 5) * R l * R l ^ (-(29 : ℝ) / 20) = R l ^ ((3 : ℝ) / 20) := by
                conv_lhs => enter [1, 2]; rw [← Real.rpow_one (R l)]
                rw [← Real.rpow_add hRp, ← Real.rpow_add hRp]; norm_num
              linarith only [congrArg (fun t => (c0 / 1024) * (F / 2) ^ 2 * t) hp1]
        _ ≤ (c0 / 1024) * (ml : ℝ) ^ 2 * R l * R l ^ (-(29 : ℝ) / 20) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hm2_lo (by positivity)) hRp.le) (Real.rpow_nonneg hRp.le _)
    have h1 : R l ^ (-(3 : ℝ) / 20) ≤ (c0 / 1024) * (F / 2) ^ 2 / (2 * Real.pi * A1 + 1) := hr320.le
    rw [show (-(3 : ℝ) / 20) = -((3 : ℝ) / 20) by ring, Real.rpow_neg hRp.le] at h1
    have hR320 : 2 * Real.pi * A1 + 1 ≤ (c0 / 1024) * (F / 2) ^ 2 * R l ^ ((3 : ℝ) / 20) := by
      have hm := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hRp.le ((3 : ℝ) / 20))
      rw [inv_mul_cancel₀ (Real.rpow_pos_of_pos hRp _).ne'] at hm
      have hm2 := mul_le_mul_of_nonneg_left hm (show 0 ≤ 2 * Real.pi * A1 + 1 by positivity)
      rw [mul_one, ← mul_assoc, mul_div_cancel₀ _ (by positivity)] at hm2
      linarith only [hm2]
    linarith only [hlow, hR320]
  · have hsm := hr35.le.trans (min_le_right _ _)
    calc 2 * Real.pi * A1 * ((ml : ℝ) / R l) ≤ (2 * Real.pi * A1 * K_mr) * R l ^ (-(3 : ℝ) / 5) := by
            have := mul_le_mul_of_nonneg_left hmr_bd (show 0 ≤ 2 * Real.pi * A1 by positivity); linarith only [this]
      _ ≤ (2 * Real.pi * A1 * K_mr + 1) * (c0 / (1024 * (2 * Real.pi * A1 * K_mr + 1))) :=
          mul_le_mul (by linarith only []) hsm (Real.rpow_nonneg hRp.le _) (by positivity)
      _ = c0 / 1024 := by field_simp [(by positivity : 2 * Real.pi * A1 * K_mr + 1 ≠ 0)]
  · have hsm := hr120.le.trans (min_le_right _ _)
    calc 8 * (b : ℝ) * (zl : ℝ) ^ 2 * (C0 / Real.sqrt (V (torus l) : ℝ))
        = 8 * (b : ℝ) * ((zl : ℝ) ^ 2 * (C0 / Real.sqrt (V (torus l) : ℝ))) := by ring
      _ ≤ (8 * (b : ℝ) * (2 / F) ^ 2) * R l ^ (-(1 : ℝ) / 20) := by
            have := mul_le_mul_of_nonneg_left hz2_sV (by positivity : 0 ≤ 8 * (b : ℝ)); linarith only [this]
      _ ≤ (8 * (b : ℝ) * (2 / F) ^ 2 + 1) * (εh / (16 * (8 * (b : ℝ) * (2 / F) ^ 2 + 1))) :=
            mul_le_mul (by linarith only []) hsm (Real.rpow_nonneg hRp.le _) (by positivity)
      _ = εh / 16 := by field_simp [(by positivity : 8 * (b : ℝ) * (2 / F) ^ 2 + 1 ≠ 0)]
  · have hsimp : 2 * (V (torus l) : ℝ) * (4 * C0 / Real.sqrt (V (torus l) : ℝ)) ^ 3 / 3 =
        (128 / 3) * R l ^ (-(27 : ℝ) / 20) := by
      rw [show 4 * C0 / Real.sqrt (V (torus l) : ℝ) = 4 * (C0 / Real.sqrt (V (torus l) : ℝ)) by ring,
        mul_pow, show C0 / Real.sqrt (V (torus l) : ℝ) = R l ^ (-(29 : ℝ) / 20) from hC0_sV,
        V_eq_R_pow, ← Real.rpow_natCast (R l ^ _), ← Real.rpow_mul hRp.le,
        ← Real.rpow_natCast (R l) 3]
      have : R l ^ (3 : ℝ) * R l ^ (-(29 : ℝ) / 20 * 3) = R l ^ (-(27 : ℝ) / 20) := by
        rw [← Real.rpow_add hRp]; norm_num
      linarith only [congrArg (fun t => (128 / 3) * t) this]
    rw [hsimp]
    have h1 := mul_le_mul_of_nonneg_left hr2720.le (show 0 ≤ (128 / 3 : ℝ) by norm_num)
    linarith only [h1, hεh]
  · rw [show C0 / Real.sqrt (V (torus l) : ℝ) = R l ^ (-(29 : ℝ) / 20) from hC0_sV]
    exact hr2920.le
  · rw [show 1 / (2 * Real.sqrt (V (torus l) : ℝ)) = (1 / 2) / Real.sqrt (V (torus l) : ℝ) by ring]
    refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    have : (1 : ℝ) ≤ C0 := Real.one_le_rpow hR1 (by norm_num)
    linarith only [this]
  · have hC2 : C0 ^ 2 = R l ^ ((1 : ℝ) / 10) := by
      dsimp [C0]; rw [← Real.rpow_natCast, ← Real.rpow_mul hRp.le]; norm_num
    have hm3_lo : (F / 2) ^ 3 * R l ^ ((9 : ℝ) / 10) ≤ (ml : ℝ) ^ 3 := by
      have hm_lo' : (F / 2) * R l ^ ((3 : ℝ) / 10) ≤ (ml : ℝ) := by
        have hsq : ((F / 2) * R l ^ ((3 : ℝ) / 10)) ^ 2 = (F / 2) ^ 2 * R l ^ ((3 : ℝ) / 5) := by
          rw [mul_pow, ← Real.rpow_natCast (R l ^ _), ← Real.rpow_mul hRp.le]; norm_num
        nlinarith only [hm2_lo, hsq, Nat.cast_nonneg (α := ℝ) ml,
          show 0 ≤ (F / 2) * R l ^ ((3 : ℝ) / 10) by positivity]
      have hp := pow_le_pow_left₀ (by positivity) hm_lo' 3
      rw [mul_pow, ← Real.rpow_natCast (R l ^ _), ← Real.rpow_mul hRp.le] at hp
      convert hp using 2; norm_num
    have hpow : R l ^ ((1 : ℝ) / 10) / R l ^ ((9 : ℝ) / 10) = R l ^ (-(4 : ℝ) / 5) := by
      rw [← Real.rpow_sub hRp]; norm_num
    have hmp3 : (0 : ℝ) < (ml : ℝ) ^ 3 := lt_of_lt_of_le (by positivity) hm3_lo
    rw [hC2, div_le_iff₀ hmp3]
    calc 16 * (b : ℝ) * R l ^ ((1 : ℝ) / 10)
        = (16 * (b : ℝ) / (F / 2) ^ 3) * (R l ^ (-(4 : ℝ) / 5)) * ((F / 2) ^ 3 * R l ^ ((9 : ℝ) / 10)) := by
            rw [← hpow]; field_simp [(by positivity : (F / 2) ^ 3 ≠ 0), (Real.rpow_pos_of_pos hRp ((9 : ℝ) / 10)).ne']
      _ ≤ (16 * ((b : ℝ) + 1) / (F / 2) ^ 3) * (εh * (F / 2) ^ 3 / (16 * ((b : ℝ) + 1))) *
            ((F / 2) ^ 3 * R l ^ ((9 : ℝ) / 10)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul
              (div_le_div_of_nonneg_right (by linarith only []) (by positivity)) hr45.le
              (Real.rpow_nonneg hRp.le _) (by positivity)) (by positivity)
      _ = εh * ((F / 2) ^ 3 * R l ^ ((9 : ℝ) / 10)) := by
            field_simp [(by positivity : (F / 2) ^ 3 ≠ 0), (by positivity : 16 * ((b : ℝ) + 1) ≠ 0)]
      _ ≤ εh * (ml : ℝ) ^ 3 := mul_le_mul_of_nonneg_left hm3_lo hεh.le

private lemma b2_hlog_Q_ev {ε0 Cβ : ℝ} (hε0 : 0 < ε0) (hCβ_pos : 0 < Cβ) :
    ∀ᶠ l in atTop, Real.log (400 * R l ^ 3 * Real.sqrt (R l ^ 3)) ≤ (ε0 / 8) * R l ^ ((9 : ℝ) / 5) / Cβ ^ ((3 : ℝ) / 2) := by
  have h1 := b2_tendsto_log_rpow_neg (by norm_num : (0 : ℝ) < 9 / 5)
  have h2 := b2_tendsto_rpow_neg (by norm_num : (0 : ℝ) < 9 / 5)
  have ht : Tendsto (fun l => (Real.log 400 * R l ^ (-((9 : ℝ) / 5)) + 5 * (Real.log (R l) / R l ^ ((9 : ℝ) / 5))) * Cβ ^ ((3 : ℝ) / 2))
      atTop (𝓝 0) := by
    have h1' := ((h2.const_mul (Real.log 400)).add (h1.const_mul 5)).mul_const (Cβ ^ ((3 : ℝ) / 2))
    rw [mul_zero, mul_zero, add_zero, zero_mul] at h1'
    exact h1'
  filter_upwards [ht.eventually (gt_mem_nhds (by positivity : 0 < ε0 / 8))] with l hl
  have hRp := R_pos l
  have hR1 : 1 ≤ R l := by unfold R; linarith [Nat.cast_nonneg (α := ℝ) l]
  have hsq : Real.sqrt (R l ^ 3) ≤ R l ^ 2 := by
    calc _ ≤ Real.sqrt (R l ^ 4) := Real.sqrt_le_sqrt (by
          have := mul_le_mul_of_nonneg_left hR1 (pow_nonneg hRp.le 3)
          linarith only [this, show R l ^ 3 * R l = R l ^ 4 by ring])
      _ = R l ^ 2 := by rw [show R l ^ 4 = (R l ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _)]
  have hlg : Real.log (400 * R l ^ 3 * Real.sqrt (R l ^ 3)) ≤ Real.log 400 + 5 * Real.log (R l) := by
    have hle : 400 * R l ^ 3 * Real.sqrt (R l ^ 3) ≤ 400 * R l ^ 5 := by
      have := mul_le_mul_of_nonneg_left hsq (show 0 ≤ 400 * R l ^ 3 by positivity)
      linarith only [this, show 400 * R l ^ 3 * R l ^ 2 = 400 * R l ^ 5 by ring]
    exact (Real.log_le_log (by positivity) hle).trans_eq (by
      rw [Real.log_mul (by norm_num) (pow_pos hRp 5).ne', Real.log_pow]; ring)
  have hmul : (Real.log 400 + 5 * Real.log (R l)) / R l ^ ((9 : ℝ) / 5) * Cβ ^ ((3 : ℝ) / 2) ≤ ε0 / 8 := by
    refine le_trans (le_of_eq ?_) hl.le
    rw [add_div, mul_div_assoc, div_eq_mul_inv (Real.log 400), ← Real.rpow_neg hRp.le]
  have hdiv : (Real.log 400 + 5 * Real.log (R l)) ≤ (ε0 / 8) * R l ^ ((9 : ℝ) / 5) / Cβ ^ ((3 : ℝ) / 2) := by
    rw [le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right hmul (Real.rpow_nonneg hRp.le ((9 : ℝ) / 5))
    field_simp [(Real.rpow_pos_of_pos hRp ((9 : ℝ) / 5)).ne'] at this
    linarith only [this]
  exact hlg.trans hdiv

private lemma b2_hm_log_ev {b : ℕ} {c0 : ℝ} {m : ℕ → ℕ} (hm_top : Tendsto m atTop atTop) :
    ∀ᶠ l in atTop, 4 * (b : ℝ) + 4096 * (b : ℝ) / c0 + (16 / c0) * ((b : ℝ) * Real.log ((m l : ℝ) ^ 3) + 1) ≤ (m l : ℝ) ^ 3 := by
  have h1 := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero.comp
    ((tendsto_pow_atTop (by decide : 3 ≠ 0)).comp (tendsto_natCast_atTop_atTop.comp hm_top))
  have h2 : Tendsto (fun l => (4 * (b : ℝ) + 4096 * (b : ℝ) / c0 + 16 / c0) / (m l : ℝ) ^ 3 + (16 / c0 * (b : ℝ)) * (Real.log ((m l : ℝ) ^ 3) / (m l : ℝ) ^ 3))
      atTop (𝓝 0) := by
    have ha := (tendsto_const_nhds (x := (4 * (b : ℝ) + 4096 * (b : ℝ) / c0 + 16 / c0))).div_atTop
      ((tendsto_pow_atTop (by decide : 3 ≠ 0)).comp (tendsto_natCast_atTop_atTop.comp hm_top))
    have hb := h1.const_mul (16 / c0 * (b : ℝ))
    simpa [Real.rpow_one] using ha.add hb
  filter_upwards [h2.eventually (gt_mem_nhds zero_lt_one), hm_top.eventually_ge_atTop 1] with l hl hm1
  have hmp : (0 : ℝ) < (m l : ℝ) ^ 3 := pow_pos (by exact_mod_cast hm1) 3
  have := mul_le_mul_of_nonneg_right hl.le hmp.le
  rw [one_mul, add_mul, div_mul_cancel₀ _ hmp.ne', mul_assoc, div_mul_cancel₀ _ hmp.ne'] at this
  linarith only [this]

private lemma b2_hβ_hi {l p : ℕ} {βl η C Cβ : ℝ}
    (hβp : 0 < βl) (hη : 0 < η) (hC : 0 < C)
    (hCβ_def : Cβ = (2 * C / (η * Real.pi ^ 2)) ^ ((2 : ℝ) / 5))
    (h2p : 2 * p ≤ V (torus l)) (hp_lo : η * (V (torus l) : ℝ) ≤ (p : ℝ))
    (hB_hi : Bval l βl p ≤ C * (V (torus l) : ℝ) * βl ^ (-(3 : ℝ) / 2)) :
    βl ≤ Cβ * R l ^ ((4 : ℝ) / 5) := by
  have hRp : 0 < R l := R_pos l
  have hV : (V (torus l) : ℝ) = R l ^ 3 := V_eq_R_pow l
  have hp_hi : (p : ℝ) ≤ (V (torus l) : ℝ) / 2 := by
    have : 2 * (p : ℝ) ≤ (V (torus l) : ℝ) := by exact_mod_cast h2p
    linarith only [this]
  have h1mp : (1 : ℝ) / 2 ≤ 1 - (p : ℝ) / (V (torus l) : ℝ) := by
    have : (p : ℝ) / (V (torus l) : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by rw [hV]; exact pow_pos hRp 3)]; linarith only [hp_hi]
    linarith only [this]
  have hB_lo : βl * (Real.pi ^ 2 / R l ^ 2) * (η * R l ^ 3 / 2) ≤ Bval l βl p := by
    unfold Bval
    have hg := (gap_bounds l).1
    rw [hV] at hp_lo
    have h1mp' : (1 : ℝ) / 2 ≤ 1 - (p : ℝ) / R l ^ 3 := by rwa [hV] at h1mp
    have hprod : η * R l ^ 3 / 2 ≤ (p : ℝ) * (1 - (p : ℝ) / (V (torus l) : ℝ)) := by
      rw [hV]
      have h1 : η * R l ^ 3 / 2 ≤ η * R l ^ 3 * (1 - (p : ℝ) / R l ^ 3) := by
        have := mul_le_mul_of_nonneg_left h1mp' (mul_nonneg hη.le (pow_nonneg hRp.le 3))
        linarith only [this]
      have h2 : η * R l ^ 3 * (1 - (p : ℝ) / R l ^ 3) ≤ (p : ℝ) * (1 - (p : ℝ) / R l ^ 3) :=
        mul_le_mul_of_nonneg_right hp_lo (by linarith only [h1mp'])
      exact h1.trans h2
    calc βl * (Real.pi ^ 2 / R l ^ 2) * (η * R l ^ 3 / 2)
        ≤ βl * FerroSpinGap.gap l * ((p : ℝ) * (1 - (p : ℝ) / (V (torus l) : ℝ))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hg hβp.le) hprod (by positivity)
              (mul_nonneg hβp.le (le_trans (by positivity) hg))
      _ = _ := by ring
  have h52 : βl ^ ((5 : ℝ) / 2) ≤ (2 * C / (η * Real.pi ^ 2)) * R l ^ 2 := by
    have hineq := hB_lo.trans hB_hi
    rw [hV, show (-(3 : ℝ) / 2) = -((3 : ℝ) / 2) by ring, Real.rpow_neg hβp.le] at hineq
    have hpos32 : 0 < βl ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hβp _
    have hm := mul_le_mul_of_nonneg_right hineq hpos32.le
    have hRhs : C * R l ^ 3 * (βl ^ ((3 : ℝ) / 2))⁻¹ * βl ^ ((3 : ℝ) / 2) = C * R l ^ 3 := by
      field_simp [hpos32.ne']
    rw [hRhs] at hm
    have hpow : βl * βl ^ ((3 : ℝ) / 2) = βl ^ ((5 : ℝ) / 2) := by
      conv_lhs => enter [1]; rw [← Real.rpow_one βl]
      rw [← Real.rpow_add hβp]; norm_num
    have hR3 : 0 < R l ^ 3 := pow_pos hRp 3
    have hηp : 0 < η * Real.pi ^ 2 := by positivity
    have hm' : βl ^ ((5 : ℝ) / 2) * (η * Real.pi ^ 2) * R l ^ 3 ≤ 2 * C * R l ^ 2 * R l ^ 3 := by
      have h1 : βl * (Real.pi ^ 2 / R l ^ 2) * (η * R l ^ 3 / 2) * βl ^ ((3 : ℝ) / 2) =
          βl ^ ((5 : ℝ) / 2) * (η * Real.pi ^ 2) * R l / 2 := by
        rw [← hpow]; field_simp [hRp.ne']
      rw [h1] at hm
      have := mul_le_mul_of_nonneg_right hm (show 0 ≤ 2 * R l ^ 2 by positivity)
      linarith only [this]
    have hcanc : βl ^ ((5 : ℝ) / 2) * (η * Real.pi ^ 2) ≤ 2 * C * R l ^ 2 :=
      le_of_mul_le_mul_right hm' hR3
    rw [show (2 * C / (η * Real.pi ^ 2)) * R l ^ 2 = (2 * C * R l ^ 2) / (η * Real.pi ^ 2) by ring, le_div_iff₀ hηp]
    exact hcanc
  have hr := Real.rpow_le_rpow (Real.rpow_nonneg hβp.le _) h52 (show (0 : ℝ) ≤ 2 / 5 by norm_num)
  rw [← Real.rpow_mul hβp.le, Real.mul_rpow (by positivity) (sq_nonneg _),
    ← Real.rpow_natCast (R l) 2, ← Real.rpow_mul hRp.le] at hr
  norm_num at hr; rwa [hCβ_def]

private lemma b2_small_hyps {l b ml zl rl p : ℕ} {βl F η c0 δ εh δct Cβ K_mr hK_m3 A1 C1 x : ℝ}
    (hF : 0 < F) (hη : 0 < η) (hc0 : 0 < c0) (hεh : 0 < εh) (hδct : 0 < δct) (hβp : 0 < βl)
    (hCβ_pos : 0 < Cβ) (hK_mr_nn : 0 ≤ K_mr) (hK_m3_nn : 0 ≤ hK_m3) (hC1_ge1 : 1 ≤ C1) (hA1_nn : 0 ≤ A1)
    (hK_mr_eq : K_mr = 2 * F * Real.sqrt Cβ)
    (hK_m3_eq : hK_m3 = (2 * F) ^ 3 * Cβ ^ ((3 : ℝ) / 2))
    (hC1_eq : C1 = max 1 ((256 * ((b : ℝ) + 1) / c0) ^ 2))
    (hA1_eq : A1 = 8 * (b : ℝ) * (1 + 4 * (b : ℝ) * (1 + 4 * C1) ^ b))
    (hml1 : 1 ≤ ml) (hzl64 : 64 ≤ zl) (hzm_eq : zl * ml + rl = l + 3) (hrm' : rl < ml)
    (hβ_lo : R l ^ ((3 : ℝ) / 5) ≤ βl) (hβ_hi : βl ≤ Cβ * R l ^ ((4 : ℝ) / 5))
    (hmr_hi : (ml : ℝ) / Real.sqrt βl < 2 * F) (hmr_lo : F / 2 < (ml : ℝ) / Real.sqrt βl)
    (hR10 : 10 ≤ R l) (hR_big : max (max 10 ((10 ^ 16 : ℝ) / c0 ^ 4 + 1)) (max (2 * Real.pi) (2 / εh + 1)) ≤ (l : ℝ))
    (hm_big : max 2 (max (Nat.ceil ((800 * ((b : ℝ) + 1) / (min (1 / 4) (η / 2) * δ)) ^ ((1 : ℝ) / 3)) + 1)
      (Nat.ceil (((b : ℝ) + 1) / δct ^ 2) + 1)) ≤ ml)
    (hx_lo : c0 ≤ x) (hx_hi : x ≤ 1 / 2)
    (hr120 : R l ^ (-(1 : ℝ) / 20) < min (εh / (8 * (4 * Real.pi * A1 * (2 / F) ^ 2 + 1))) (εh / (16 * (8 * (b : ℝ) * (2 / F) ^ 2 + 1))))
    (hrC0 : R l ^ (-(1 : ℝ) / 20) < c0 / (2048 * 1000))
    (hr35 : R l ^ (-(3 : ℝ) / 5) < min (1 / (32 * Real.pi * (K_mr + 1))) (c0 / (1024 * (2 * Real.pi * A1 * K_mr + 1))))
    (hr14 : R l ^ (-(1 : ℝ) / 4) < 1 / (hK_m3 + 1))
    (hr320 : R l ^ (-(3 : ℝ) / 20) < (c0 / 1024) * (F / 2) ^ 2 / (2 * Real.pi * A1 + 1))
    (hr2720 : R l ^ (-(27 : ℝ) / 20) < εh / (16 * 64))
    (hr2920 : R l ^ (-(29 : ℝ) / 20) < εh / 16)
    (hr1710 : R l ^ (-(17 : ℝ) / 10) < min (δct ^ 2 / (4 * (b : ℝ) * hK_m3 + 1)) (min (1 / (hK_m3 + 1)) (Real.log (1 + εh) / (8 * ((b : ℝ) + 1) * hK_m3 + 1))))
    (hlog110 : Real.log (R l) / R l ^ ((1 : ℝ) / 10) < (c0 / 2048) / 96)
    (hr1 : R l ^ (-(1 : ℝ)) < min (c0 / 2) (1 / (4 * Real.pi ^ 2)))
    (hr45 : R l ^ (-(4 : ℝ) / 5) < εh * (F / 2) ^ 3 / (16 * ((b : ℝ) + 1))) :
    let C0 : ℝ := R l ^ ((1 : ℝ) / 20)
    (2 * Real.pi * (ml : ℝ) / (l + 3 : ℝ) ≤ 1 / 16) ∧
    ((V (torus l) : ℝ) ≤ 2 * (zl : ℝ) ^ 3 * (ml : ℝ) ^ 3) ∧
    (1000 / (c0 / 2048) ≤ C0) ∧
    (32 * Real.log (V (torus l) : ℝ) ≤ (c0 / 2048) * C0 ^ 2) ∧
    (∀ A1' C1' : ℝ,
      C1' = max 1 ((256 * ((b : ℝ) + 1) / c0) ^ 2) →
      A1' = 8 * (b : ℝ) * (1 + 4 * (b : ℝ) * (1 + 4 * C1') ^ b) →
      (zl : ℝ) ^ 3 * A1' * (2 * Real.pi * (ml : ℝ) / R l) *
        (C0 / Real.sqrt (V (torus l) : ℝ) + (ml : ℝ) ^ 3 * (C0 / Real.sqrt (V (torus l) : ℝ)) ^ 2) ≤ εh / 8 ∧
      2 * Real.pi * A1' ≤ (c0 / 1024) * (ml : ℝ) ^ 2 * R l * (C0 / Real.sqrt (V (torus l) : ℝ)) ∧
      2 * Real.pi * A1' * ((ml : ℝ) / R l) ≤ c0 / 1024 ∧
      8 * (b : ℝ) * (zl : ℝ) ^ 2 * (C0 / Real.sqrt (V (torus l) : ℝ)) ≤ εh / 16 ∧
      2 * (V (torus l) : ℝ) * (4 * C0 / Real.sqrt (V (torus l) : ℝ)) ^ 3 / 3 ≤ εh / 16 ∧
      C0 / Real.sqrt (V (torus l) : ℝ) ≤ εh / 16 ∧
      1 / (2 * Real.sqrt (V (torus l) : ℝ)) ≤ C0 / Real.sqrt (V (torus l) : ℝ) ∧
      (ml : ℝ) ^ 3 * (C0 / Real.sqrt (V (torus l) : ℝ)) ^ 2 ≤ C1' ∧
      16 * (b : ℝ) * C0 ^ 2 / (ml : ℝ) ^ 3 ≤ εh) ∧
    ((10 ^ 16 : ℝ) / c0 ^ 4 ≤ (V (torus l) : ℝ)) ∧
    (4 * (b : ℝ) * (ml : ℝ) ^ 3 * (C0 / Real.sqrt (V (torus l) : ℝ)) ^ 2 ≤ δct ^ 2) ∧
    (((b : ℝ) + 1) / (ml : ℝ) ^ 3 ≤ δct ^ 2) ∧
    ((1 + 4 * (ml : ℝ) ^ 3 * (C0 / Real.sqrt (V (torus l) : ℝ)) ^ 2) ^ (2 * b) ≤ 1 + εh) ∧
    (16 * (V (torus l) : ℝ) ^ 2 * (1 / (4000 * (V (torus l) : ℝ) ^ 4 * Real.sqrt (V (torus l) : ℝ))) ≤
      εh * (1 / (400 * (V (torus l) : ℝ) * Real.sqrt (V (torus l) : ℝ)))) ∧
    (FerroSpinGap.gap l ≤ 1 / 2) ∧
    (1 ≤ x * (1 - x) * FerroSpinGap.gap l * (V (torus l) : ℝ)) := by
  intro C0
  have hRp : 0 < R l := R_pos l
  have hR1 : 1 ≤ R l := by linarith only [hR10]
  have hmr_bd : (ml : ℝ) / R l ≤ K_mr * R l ^ (-(3 : ℝ) / 5) := by
    have hml_le : (ml : ℝ) ≤ 2 * F * Real.sqrt βl :=
      ((div_lt_iff₀ (Real.sqrt_pos.mpr hβp)).mp hmr_hi).le
    have hsq_β : Real.sqrt βl ≤ Real.sqrt Cβ * R l ^ ((2 : ℝ) / 5) := by
      calc _ ≤ Real.sqrt (Cβ * R l ^ ((4 : ℝ) / 5)) := Real.sqrt_le_sqrt hβ_hi
        _ = Real.sqrt Cβ * Real.sqrt (R l ^ ((4 : ℝ) / 5)) := Real.sqrt_mul hCβ_pos.le _
        _ = Real.sqrt Cβ * R l ^ ((2 : ℝ) / 5) := by
            congr 1; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hRp.le]; norm_num
    rw [div_le_iff₀ hRp]
    calc (ml : ℝ) ≤ 2 * F * (Real.sqrt Cβ * R l ^ ((2 : ℝ) / 5)) :=
            hml_le.trans (mul_le_mul_of_nonneg_left hsq_β (by positivity))
      _ = K_mr * R l ^ (-(3 : ℝ) / 5) * R l := by
          rw [hK_mr_eq]
          have h25 : R l ^ (-(3 : ℝ) / 5) * R l = R l ^ ((2 : ℝ) / 5) := by
            conv_lhs => enter [2]; rw [← Real.rpow_one (R l)]
            rw [← Real.rpow_add hRp]; norm_num
          rw [mul_assoc, mul_assoc, h25]; ring
  have hm3_hi : (ml : ℝ) ^ 3 ≤ hK_m3 * R l ^ ((6 : ℝ) / 5) := by
    have hml_le : (ml : ℝ) ≤ 2 * F * Real.sqrt βl :=
      ((div_lt_iff₀ (Real.sqrt_pos.mpr hβp)).mp hmr_hi).le
    have h1 : (ml : ℝ) ^ 3 ≤ (2 * F) ^ 3 * βl ^ ((3 : ℝ) / 2) := by
      have := pow_le_pow_left₀ (Nat.cast_nonneg _) hml_le 3
      rw [mul_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast (βl ^ ((1 : ℝ) / 2)) 3, ← Real.rpow_mul hβp.le] at this
      norm_num at this; exact this
    have h2 : βl ^ ((3 : ℝ) / 2) ≤ Cβ ^ ((3 : ℝ) / 2) * R l ^ ((6 : ℝ) / 5) := by
      have := Real.rpow_le_rpow hβp.le hβ_hi (show (0 : ℝ) ≤ 3 / 2 by norm_num)
      rw [Real.mul_rpow hCβ_pos.le (Real.rpow_nonneg hRp.le _), ← Real.rpow_mul hRp.le] at this
      norm_num at this; exact this
    exact h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (by rw [hK_m3_eq]; ring))
  have hm2_lo : (F / 2) ^ 2 * R l ^ ((3 : ℝ) / 5) ≤ (ml : ℝ) ^ 2 := by
    have h1 : (F / 2) * Real.sqrt βl ≤ (ml : ℝ) := ((lt_div_iff₀ (Real.sqrt_pos.mpr hβp)).mp hmr_lo).le
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    rw [mul_pow, Real.sq_sqrt hβp.le] at h2
    exact (mul_le_mul_of_nonneg_left hβ_lo (sq_nonneg _)).trans h2
  have hzm_le : (zl : ℝ) * (ml : ℝ) ≤ R l := by
    have : zl * ml ≤ l + 3 := by omega
    rw [show R l = ((l + 3 : ℕ) : ℝ) by unfold R; push_cast; ring]; exact_mod_cast this
  have hstep : 2 * Real.pi * (ml : ℝ) / (l + 3 : ℝ) ≤ 1 / 16 := by
    have hR_eq : (l + 3 : ℝ) = R l := rfl
    rw [hR_eq, mul_div_assoc]
    have h1 : (ml : ℝ) / R l ≤ 1 / (32 * Real.pi) := by
      have hsm : R l ^ (-(3 : ℝ) / 5) ≤ 1 / (32 * Real.pi * (K_mr + 1)) := hr35.le.trans (min_le_left _ _)
      calc _ ≤ K_mr * R l ^ (-(3 : ℝ) / 5) := hmr_bd
        _ ≤ (K_mr + 1) * (1 / (32 * Real.pi * (K_mr + 1))) :=
            mul_le_mul (by linarith only []) hsm (Real.rpow_nonneg hRp.le _) (by linarith only [hK_mr_nn])
        _ = 1 / (32 * Real.pi) := by field_simp [(by linarith only [hK_mr_nn] : K_mr + 1 ≠ 0), Real.pi_ne_zero]
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) Real.pi_pos.le)
    have h3 : 2 * Real.pi * (1 / (32 * Real.pi)) = 1 / 16 := by field_simp [Real.pi_ne_zero]; norm_num
    linarith only [h2, h3]
  have hvol_half : (V (torus l) : ℝ) ≤ 2 * (zl : ℝ) ^ 3 * (ml : ℝ) ^ 3 := by
    rw [V_eq_R_pow]
    have h1 : R l ≤ ((zl : ℝ) + 1) * (ml : ℝ) := by
      have : l + 3 < (zl + 1) * ml := by nlinarith only [hzm_eq, hrm']
      rw [show R l = ((l + 3 : ℕ) : ℝ) by unfold R; push_cast; ring]; exact_mod_cast this.le
    have hz1 : ((zl : ℝ) + 1) / (zl : ℝ) ≤ 65 / 64 := by
      have hzp : (64 : ℝ) ≤ zl := by exact_mod_cast hzl64
      rw [div_le_iff₀ (by linarith only [hzp])]; linarith only [hzp]
    have h2 : R l ≤ (65 / 64) * ((zl : ℝ) * (ml : ℝ)) := by
      calc R l ≤ ((zl : ℝ) + 1) * (ml : ℝ) := h1
        _ = (((zl : ℝ) + 1) / (zl : ℝ)) * ((zl : ℝ) * (ml : ℝ)) := by
            have hzp : (0 : ℝ) < zl := by exact_mod_cast (by omega : 0 < zl)
            field_simp [hzp.ne']
        _ ≤ (65 / 64) * ((zl : ℝ) * (ml : ℝ)) := mul_le_mul_of_nonneg_right hz1 (by positivity)
    have h3 := pow_le_pow_left₀ hRp.le h2 3
    have hzm3 : 0 ≤ ((zl : ℝ) * (ml : ℝ)) ^ 3 := pow_nonneg (by positivity) 3
    have hmul : ((65 / 64 : ℝ) * ((zl : ℝ) * (ml : ℝ))) ^ 3 ≤ 2 * ((zl : ℝ) * (ml : ℝ)) ^ 3 := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by norm_num) hzm3
    linarith only [h3, hmul, show ((zl : ℝ) * (ml : ℝ)) ^ 3 = (zl : ℝ) ^ 3 * (ml : ℝ) ^ 3 by ring]
  have hsqrtV : Real.sqrt (V (torus l) : ℝ) = R l ^ ((3 : ℝ) / 2) := by
    rw [V_eq_R_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hRp.le]; norm_num
  have hC0_sV : C0 / Real.sqrt (V (torus l) : ℝ) = R l ^ (-(29 : ℝ) / 20) := by
    rw [hsqrtV]; dsimp [C0]; rw [← Real.rpow_sub hRp]; norm_num
  have hz2_le' : (zl : ℝ) ^ 2 ≤ (2 / F) ^ 2 * R l ^ ((7 : ℝ) / 5) := by
    have h3 : (zl : ℝ) ^ 2 * ((F / 2) ^ 2 * R l ^ ((3 : ℝ) / 5)) ≤ R l ^ 2 := by
      calc _ ≤ (zl : ℝ) ^ 2 * (ml : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hm2_lo (sq_nonneg _)
        _ = ((zl : ℝ) * (ml : ℝ)) ^ 2 := by ring
        _ ≤ R l ^ 2 := pow_le_pow_left₀ (by positivity) hzm_le 2
    have h4 : (zl : ℝ) ^ 2 ≤ R l ^ 2 / ((F / 2) ^ 2 * R l ^ ((3 : ℝ) / 5)) :=
      (le_div_iff₀ (by positivity)).mpr h3
    refine h4.trans_eq ?_
    rw [show R l ^ 2 / ((F / 2) ^ 2 * R l ^ ((3 : ℝ) / 5)) = (2 / F) ^ 2 * (R l ^ (2 : ℝ) / R l ^ ((3 : ℝ) / 5)) by
      rw [Real.rpow_two]; field_simp [hF.ne'], ← Real.rpow_sub hRp]; norm_num
  have hC0_lo : 1000 / (c0 / 2048) ≤ C0 := by
    have h1 : R l ^ (-(1 : ℝ) / 20) ≤ c0 / (2048 * 1000) := hrC0.le
    rw [show (-(1 : ℝ) / 20) = -((1 : ℝ) / 20) by ring, Real.rpow_neg hRp.le] at h1
    have hCp : 0 < C0 := Real.rpow_pos_of_pos hRp _
    rw [div_le_iff₀ (by positivity)]
    have hm := mul_le_mul_of_nonneg_right h1 hCp.le
    rw [inv_mul_cancel₀ hCp.ne'] at hm
    have hm2 := mul_le_mul_of_nonneg_left hm (show 0 ≤ 2048 * 1000 / c0 by positivity)
    field_simp [hc0.ne'] at hm2 ⊢; linarith only [hm2]
  have hC0_log : 32 * Real.log (V (torus l) : ℝ) ≤ (c0 / 2048) * C0 ^ 2 := by
    have hV : Real.log (V (torus l) : ℝ) = 3 * Real.log (R l) := by
      rw [V_eq_R_pow, Real.log_pow]; ring
    have hC2 : C0 ^ 2 = R l ^ ((1 : ℝ) / 10) := by
      dsimp [C0]; rw [← Real.rpow_natCast, ← Real.rpow_mul hRp.le]; norm_num
    rw [hV, hC2]
    have h1 := mul_le_mul_of_nonneg_right hlog110.le (Real.rpow_nonneg hRp.le ((1 : ℝ) / 10))
    rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos hRp _).ne'] at h1
    linarith only [h1]
  have hm3_sV2 : (ml : ℝ) ^ 3 * (C0 / Real.sqrt (V (torus l) : ℝ)) ^ 2 ≤ hK_m3 * R l ^ (-(17 : ℝ) / 10) := by
    rw [hC0_sV, ← Real.rpow_natCast (R l ^ _), ← Real.rpow_mul hRp.le]
    calc _ ≤ (hK_m3 * R l ^ ((6 : ℝ) / 5)) * R l ^ (-(29 : ℝ) / 10) := by
            refine mul_le_mul_of_nonneg_right hm3_hi (Real.rpow_nonneg hRp.le _) |> fun h => by
              convert h using 2; norm_num
      _ = hK_m3 * R l ^ (-(17 : ℝ) / 10) := by rw [mul_assoc, ← Real.rpow_add hRp]; norm_num
  have hC0_def := b2_hC0_def (b := b) hF hc0 hεh hC1_ge1 hK_m3_nn hA1_nn hK_mr_nn hRp hR1
    hmr_bd hm3_hi hm2_lo hzm_le hz2_le' hC0_sV hm3_sV2 hr120 hr35 hr14 hr320 hr2720 hr2920
    (hr1710.le.trans ((min_le_right _ _).trans (min_le_left _ _))) hr45 hA1_eq hC1_eq
  have hV_big : (10 ^ 16 : ℝ) / c0 ^ 4 ≤ (V (torus l) : ℝ) := by
    have h1 : (10 ^ 16 : ℝ) / c0 ^ 4 ≤ R l := by
      have := (le_max_right 10 _).trans ((le_max_left _ _).trans hR_big); unfold R; linarith only [this]
    rw [V_eq_R_pow]
    have hle : R l ≤ R l ^ 3 := by
      have := mul_le_mul_of_nonneg_left (mul_le_mul hR1 hR1 zero_le_one hRp.le) hRp.le
      linarith only [this, show R l * (R l * R l) = R l ^ 3 by ring]
    linarith only [h1, hle]
  have hsmall_schur : 4 * (b : ℝ) * (ml : ℝ) ^ 3 * (C0 / Real.sqrt (V (torus l) : ℝ)) ^ 2 ≤ δct ^ 2 := by
    have hsm : R l ^ (-(17 : ℝ) / 10) ≤ δct ^ 2 / (4 * (b : ℝ) * hK_m3 + 1) := hr1710.le.trans (min_le_left _ _)
    calc _ = 4 * (b : ℝ) * ((ml : ℝ) ^ 3 * (C0 / Real.sqrt (V (torus l) : ℝ)) ^ 2) := by ring
      _ ≤ (4 * (b : ℝ) * hK_m3) * R l ^ (-(17 : ℝ) / 10) := by
          have := mul_le_mul_of_nonneg_left hm3_sV2 (by positivity : 0 ≤ 4 * (b : ℝ)); linarith only [this]
      _ ≤ (4 * (b : ℝ) * hK_m3 + 1) * (δct ^ 2 / (4 * (b : ℝ) * hK_m3 + 1)) :=
          mul_le_mul (by linarith only []) hsm (Real.rpow_nonneg hRp.le _) (by positivity)
      _ = δct ^ 2 := by field_simp [(by positivity : 4 * (b : ℝ) * hK_m3 + 1 ≠ 0)]
  have hsmall_K_m3 : ((b : ℝ) + 1) / (ml : ℝ) ^ 3 ≤ δct ^ 2 := by
    have h1 : Nat.ceil (((b : ℝ) + 1) / δct ^ 2) ≤ ml :=
      Nat.le_of_succ_le ((le_max_right _ _).trans ((le_max_right 2 _).trans hm_big))
    have hge : ((b : ℝ) + 1) / δct ^ 2 ≤ (ml : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast h1)
    have hm1 : (1 : ℝ) ≤ ml := by exact_mod_cast hml1
    have hle : (ml : ℝ) ≤ (ml : ℝ) ^ 3 := by
      have := mul_le_mul_of_nonneg_left (mul_le_mul hm1 hm1 zero_le_one (Nat.cast_nonneg _)) (Nat.cast_nonneg ml)
      linarith only [this, show (ml : ℝ) * ((ml : ℝ) * (ml : ℝ)) = (ml : ℝ) ^ 3 by ring]
    rw [div_le_iff₀ (by positivity)]
    have := (div_le_iff₀ (sq_pos_of_pos hδct)).mp (hge.trans hle)
    linarith only [this]
  have hsmall_P1 : (1 + 4 * (ml : ℝ) ^ 3 * (C0 / Real.sqrt (V (torus l) : ℝ)) ^ 2) ^ (2 * b) ≤ 1 + εh := by
    have hsm : R l ^ (-(17 : ℝ) / 10) ≤ Real.log (1 + εh) / (8 * ((b : ℝ) + 1) * hK_m3 + 1) :=
      hr1710.le.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hbase : 1 + 4 * (ml : ℝ) ^ 3 * (C0 / Real.sqrt (V (torus l) : ℝ)) ^ 2 ≤
        Real.exp (4 * hK_m3 * R l ^ (-(17 : ℝ) / 10)) := by
      have := Real.add_one_le_exp (4 * hK_m3 * R l ^ (-(17 : ℝ) / 10))
      linarith only [this, hm3_sV2]
    calc _ ≤ (Real.exp (4 * hK_m3 * R l ^ (-(17 : ℝ) / 10))) ^ (2 * b) :=
            pow_le_pow_left₀ (by positivity) hbase (2 * b)
      _ = Real.exp ((8 * (b : ℝ) * hK_m3) * R l ^ (-(17 : ℝ) / 10)) := by
            rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      _ ≤ Real.exp (Real.log (1 + εh)) := Real.exp_le_exp.mpr (by
            have hcoef_le : 8 * (b : ℝ) * hK_m3 ≤ 8 * ((b : ℝ) + 1) * hK_m3 + 1 := by
              have := mul_nonneg (show (0 : ℝ) ≤ 8 by norm_num) hK_m3_nn
              linarith only [this]
            have h1 : (8 * (b : ℝ) * hK_m3) * R l ^ (-(17 : ℝ) / 10) ≤
                (8 * ((b : ℝ) + 1) * hK_m3 + 1) * (Real.log (1 + εh) / (8 * ((b : ℝ) + 1) * hK_m3 + 1)) :=
              mul_le_mul hcoef_le hsm (Real.rpow_nonneg hRp.le _) (by positivity)
            rwa [mul_div_cancel₀ _ (by positivity)] at h1)
      _ = 1 + εh := Real.exp_log (by linarith only [hεh])
  have hsmall_tail : 16 * (V (torus l) : ℝ) ^ 2 * (1 / (4000 * (V (torus l) : ℝ) ^ 4 * Real.sqrt (V (torus l) : ℝ))) ≤
      εh * (1 / (400 * (V (torus l) : ℝ) * Real.sqrt (V (torus l) : ℝ))) := by
    have hVge : 2 / εh ≤ (V (torus l) : ℝ) := by
      have h1 : 2 / εh ≤ R l := by
        have := (le_max_right _ _).trans ((le_max_right _ _).trans hR_big); unfold R; linarith only [this]
      rw [V_eq_R_pow]
      have hle : R l ≤ R l ^ 3 := by
        have := mul_le_mul_of_nonneg_left (mul_le_mul hR1 hR1 zero_le_one hRp.le) hRp.le
        linarith only [this, show R l * (R l * R l) = R l ^ 3 by ring]
      linarith only [h1, hle]
    have hVp : 0 < (V (torus l) : ℝ) := by rw [V_eq_R_pow]; exact pow_pos hRp 3
    have hsVp : 0 < Real.sqrt (V (torus l) : ℝ) := Real.sqrt_pos.mpr hVp
    have h1 : (8 / 5 : ℝ) ≤ εh * (V (torus l) : ℝ) := by
      have := (div_le_iff₀ hεh).mp hVge; linarith only [this]
    have heq : 16 * (V (torus l) : ℝ) ^ 2 * (1 / (4000 * (V (torus l) : ℝ) ^ 4 * Real.sqrt (V (torus l) : ℝ))) =
        (8 / 5 : ℝ) / (400 * (V (torus l) : ℝ) ^ 2 * Real.sqrt (V (torus l) : ℝ)) := by
      field_simp [hVp.ne', hsVp.ne']; ring
    rw [heq]
    calc _ ≤ (εh * (V (torus l) : ℝ)) / (400 * (V (torus l) : ℝ) ^ 2 * Real.sqrt (V (torus l) : ℝ)) :=
            div_le_div_of_nonneg_right h1 (by positivity)
      _ = _ := by field_simp [hVp.ne', hsVp.ne']
  have hsmall_gap : FerroSpinGap.gap l ≤ 1 / 2 := by
    have hsm : R l ^ (-(1 : ℝ)) ≤ 1 / (4 * Real.pi ^ 2) := hr1.le.trans (min_le_right _ _)
    rw [Real.rpow_neg_one] at hsm
    have hR2 : 4 * Real.pi ^ 2 ≤ R l := by
      have := mul_le_mul_of_nonneg_left hsm (show 0 ≤ 4 * Real.pi ^ 2 * R l by positivity)
      field_simp [hRp.ne', Real.pi_ne_zero] at this; linarith only [this]
    have h4pi : 4 * Real.pi ^ 2 ≤ R l ^ 2 := by
      have := mul_le_mul_of_nonneg_left hR1 (show 0 ≤ R l by linarith only [hRp])
      linarith only [hR2, this, show R l * R l = R l ^ 2 by ring]
    exact (gap_bounds l).2.trans ((div_le_iff₀ (sq_pos_of_pos hRp)).mpr (by linarith only [h4pi]))
  have hsmall_BV : 1 ≤ x * (1 - x) * FerroSpinGap.gap l * (V (torus l) : ℝ) := by
    have h1x : 1 / 2 ≤ 1 - x := by linarith only [hx_hi]
    have hV : (V (torus l) : ℝ) = R l ^ 3 := V_eq_R_pow l
    have hsm : R l ^ (-(1 : ℝ)) ≤ c0 / 2 := hr1.le.trans (min_le_left _ _)
    rw [Real.rpow_neg_one] at hsm
    have hRc : 2 ≤ c0 * R l := by
      have := mul_le_mul_of_nonneg_left hsm (show 0 ≤ 2 * R l by positivity)
      field_simp [hRp.ne'] at this; linarith only [this]
    have h1_le : (1 : ℝ) ≤ (c0 / 2) * (Real.pi ^ 2 * R l) := by
      have hpi2 : (1 : ℝ) ≤ Real.pi ^ 2 := by have := Real.two_le_pi; nlinarith only [this]
      have hmul := mul_le_mul_of_nonneg_right hRc (sq_nonneg Real.pi)
      linarith only [hmul, hpi2]
    calc (1 : ℝ) ≤ (c0 / 2) * (Real.pi ^ 2 * R l) := h1_le
      _ = (c0 * (1 / 2)) * (Real.pi ^ 2 / R l ^ 2) * R l ^ 3 := by field_simp [hRp.ne']
      _ ≤ (x * (1 - x)) * FerroSpinGap.gap l * (V (torus l) : ℝ) := by
          rw [hV]; exact mul_le_mul_of_nonneg_right
            (mul_le_mul (mul_le_mul hx_lo h1x (by norm_num) (by linarith only [hc0, hx_lo])) (gap_bounds l).1
              (by positivity) (mul_nonneg (by linarith only [hc0, hx_lo]) (by linarith only [h1x])))
            (pow_nonneg hRp.le 3)
  exact ⟨hstep, hvol_half, hC0_lo, hC0_log, hC0_def, hV_big, hsmall_schur, hsmall_K_m3,
    hsmall_P1, hsmall_tail, hsmall_gap, hsmall_BV⟩

private lemma b2_prodState_congr {l z : ℕ} (P : BlockPart l z)
    {f g : ∀ i : P.Idx, Finset (P.site i) → ℂ} (h : ∀ i S, f i S = g i S) :
    P.prodState f = P.prodState g := by
  have heq : f = g := funext fun i => funext fun S => h i S
  rw [heq]

private lemma b2_sum_inl {α β : Type} [Fintype α] [Fintype β] (inst : Fintype (α ⊕ β))
    (f : α ⊕ β → ℝ) (h : ∀ y : β, f (Sum.inr y) = 0) :
    @Finset.sum (α ⊕ β) ℝ _ (@Finset.univ (α ⊕ β) inst) f = ∑ a : α, f (Sum.inl a) := by
  have hi : inst = instFintypeSum α β := Subsingleton.elim _ _
  subst hi; rw [Fintype.sum_sum_type]; simp [h]

private lemma b2_prod_inl {α β : Type} [Fintype α] [Fintype β] (inst : Fintype (α ⊕ β))
    (f : α ⊕ β → ℝ) (h : ∀ y : β, f (Sum.inr y) = 1) :
    @Finset.prod (α ⊕ β) ℝ _ (@Finset.univ (α ⊕ β) inst) f = ∏ a : α, f (Sum.inl a) := by
  have hi : inst = instFintypeSum α β := Subsingleton.elim _ _
  subst hi; rw [Fintype.prod_sum_type]; simp [h]

private lemma b2_sum_j_props {l m z r : ℕ} (hzm : z * m + r = l + 3) (hm1 : 1 ≤ m) (hz2 : 2 ≤ z)
    (deg : Fin z × Fin z × Fin z → ℕ) (hdeg_fit : ∀ j, 2 * deg j + 1 ≤ m ^ 3)
    {βl : ℝ}
    (φ_inl : Fin z × Fin z × Fin z → Finset (X (rectBox (fun _ => m))) → ℝ)
    (c_inl : Fin z × Fin z × Fin z → ℝ)
    (hmp : ∀ j, 0 < ∑ S, φ_inl j S ^ 2)
    (hform_le : ∀ j, form (rectBox (fun _ => m)) (deficitWall (rectBox (fun _ => m))) βl 0 (φ_inl j) ≤
      c_inl j * ∑ S, φ_inl j S ^ 2) :
    let P := mkSlabPartGen l m z r hzm hm1 hz2 deg hdeg_fit
    let φ_all : ∀ i : P.Idx, Finset (P.site i) → ℝ := fun i =>
      match (motive := (i : P.Idx) → Finset (P.site i) → ℝ) i with
      | Sum.inl j => φ_inl j
      | Sum.inr _ => fun S => if S = ∅ then 1 else 0
    let Ecr := Finset.univ.filter fun e : E (torus l) => (P.equiv.symm e.1).1 ≠ (P.equiv.symm (tip e)).1
    let toX : Fin z × Fin z × Fin z → X (rectBox (fun _ => m)) → X (torus l) :=
      fun ⟨j0, j1, j2⟩ u t =>
        (((if t = 0 then j0.val else if t = 1 then j1.val else j2.val) * m + (u t).val : ℕ) : ZMod (l + 3))
    let dB : Fin z × Fin z × Fin z → ℝ := fun j =>
      (1 / 2 : ℝ) * ∑ e ∈ Ecr,
        ∑ S ∈ Finset.univ.filter (fun S : Finset (X (rectBox (fun _ => m))) =>
          (∃ a, toX j a = e.1 ∧ a ∈ S) ∨ (∃ a, toX j a = tip e ∧ a ∈ S)), φ_inl j S ^ 2
    let mB : Fin z × Fin z × Fin z → ℝ := fun j => ∑ S, φ_inl j S ^ 2
    let Sen := ∑ j, ((1 / 4 : ℝ) * ∑ e : E (torus l), P.edgeIntEnergy φ_all (Sum.inl j) e + dB j) / mB j
    0 ≤ Sen ∧ βl * Sen ≤ ∑ j, c_inl j := by
  intro P φ_all Ecr toX dB mB Sen
  constructor
  · refine Finset.sum_nonneg fun j _ => div_nonneg (add_nonneg (mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun e _ => by
        cases h1 : P.equiv.symm e.1 with | mk a1 b1 =>
        cases h2 : P.equiv.symm (tip e) with | mk a2 b2 =>
        by_cases hj : a1 = Sum.inl j ∧ a2 = Sum.inl j
        · rcases hj with ⟨rfl, rfl⟩; rw [P.edgeIntEnergy_eq _ _ e b1 b2 h1 h2]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
        · rw [P.edgeIntEnergy_ne _ (Sum.inl j) e (by rw [h1, h2]; exact hj)]))
      (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))) (hmp j).le
  · rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ => ?_
    have hform := b2_cube_en_le hzm hm1 hz2 deg hdeg_fit j φ_all
    dsimp only at hform
    have hfeq : βl * ((1 / 4 : ℝ) * ∑ e : E (rectBox (fun _ => m)),
          ∑ A, (φ_inl j (exchange e A) - φ_inl j A) ^ 2 +
        ∑ A, deficitWall (rectBox (fun _ => m)) A * φ_inl j A ^ 2) =
        form (rectBox (fun _ => m)) (deficitWall (rectBox (fun _ => m))) βl 0 (φ_inl j) := by
      unfold form; simp only [zero_mul, zero_add]
      rw [mul_add, add_comm]
      congr 1
      · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      · ring
    have hmp_j : 0 < mB j := hmp j
    rw [mul_div_assoc', div_le_iff₀ hmp_j]
    exact (congrArg (βl * ·) hform).le.trans (by rw [hfeq]; exact hform_le j)

private lemma b2_term_abstract {l p : ℕ} {βl x Ce εh δct δ den mTot Sen cSum zv3 : ℝ}
    (ψ : CState l)
    (hβp : 0 < βl) (hδ : 0 < δ) (h20_100 : 20 * εh + 100 * δct ≤ δ)
    (hden : 0 < den) (hmTot : 0 < mTot)
    (hBV_nn : 0 ≤ x * (1 - x) * FerroSpinGap.gap l * (V (torus l) : ℝ))
    (hS_nn : 0 ≤ Sen) (hS_le : βl * Sen ≤ cSum) (hc_le : cSum ≤ Ce * zv3)
    (h1 : mTot / den ≤ cnormSq (projS l p ψ))
    (h2 : hFormC (projS l p ψ) / cnormSq (projS l p ψ) ≤
      (1 + 20 * εh + 100 * δct) * (Sen + x * (1 - x) * FerroSpinGap.gap l * (V (torus l) : ℝ))) :
    den⁻¹ * mTot * Real.exp (-cSum - δ * Ce * zv3 -
      (1 + δ) * (βl * (x * (1 - x) * FerroSpinGap.gap l * (V (torus l) : ℝ)))) ≤
    if cnormSq (projS l p ψ) = 0 then (0 : ℝ) else
      cnormSq (projS l p ψ) * Real.exp (-βl * (hFormC (projS l p ψ) / cnormSq (projS l p ψ))) := by
  have hnorm_pos : 0 < cnormSq (projS l p ψ) := lt_of_lt_of_le (div_pos hmTot hden) h1
  rw [ite_eq_right hnorm_pos.ne']
  refine mul_le_mul (by rw [← div_eq_inv_mul]; exact h1) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le hnorm_pos.le
  have h1d : (1 + 20 * εh + 100 * δct) * (Sen + x * (1 - x) * FerroSpinGap.gap l * (V (torus l) : ℝ)) ≤
      (1 + δ) * (Sen + x * (1 - x) * FerroSpinGap.gap l * (V (torus l) : ℝ)) :=
    mul_le_mul_of_nonneg_right (by linarith only [h20_100]) (add_nonneg hS_nn hBV_nn)
  have hmul_β := mul_le_mul_of_nonneg_left (h2.trans h1d) hβp.le
  have hδs := mul_le_mul_of_nonneg_left hS_le hδ.le
  have hδc := mul_le_mul_of_nonneg_left hc_le hδ.le
  linarith only [hmul_β, hS_le, hδs, hδc]

private lemma b2_term_from_eq {l p : ℕ} {ψ ψ' : CState l} {βl x Ce εh δct δ den mTot Sen cSum zv3 : ℝ}
    (hβp : 0 < βl) (hδ : 0 < δ) (h20_100 : 20 * εh + 100 * δct ≤ δ)
    (hden : 0 < den) (hmTot : 0 < mTot)
    (hBV_nn : 0 ≤ x * (1 - x) * FerroSpinGap.gap l * (V (torus l) : ℝ))
    (hS_nn : 0 ≤ Sen) (hS_le : βl * Sen ≤ cSum) (hc_le : cSum ≤ Ce * zv3)
    (h1 : mTot / den ≤ cnormSq (projS l p ψ))
    (h2 : hFormC (projS l p ψ) / cnormSq (projS l p ψ) ≤
      (1 + 20 * εh + 100 * δct) * (Sen + x * (1 - x) * FerroSpinGap.gap l * (V (torus l) : ℝ)))
    (hψ : ψ = ψ') :
    den⁻¹ * mTot * Real.exp (-cSum - δ * Ce * zv3 -
      (1 + δ) * (βl * (x * (1 - x) * FerroSpinGap.gap l * (V (torus l) : ℝ)))) ≤
    if cnormSq (projS l p ψ') = 0 then (0 : ℝ) else
      cnormSq (projS l p ψ') * Real.exp (-βl * (hFormC (projS l p ψ') / cnormSq (projS l p ψ'))) := by
  subst hψ; exact b2_term_abstract ψ hβp hδ h20_100 hden hmTot hBV_nn hS_nn hS_le hc_le h1 h2

private lemma b2_drop_zero {m : ℕ} (K : Type) [Fintype K]
    (f : K → Config (rectBox (fun _ => m)) → ℝ) (c : K → ℝ) :
    ∑ i : K, mass (f i) * Real.exp (-c i) =
    ∑ i : {i : K // 0 < mass (f i)}, (∑ S, f i.1 S ^ 2) * Real.exp (-c i.1) := by
  have h1 : ∑ i : K, mass (f i) * Real.exp (-c i) =
      ∑ i ∈ Finset.univ.filter (fun i : K => 0 < mass (f i)), mass (f i) * Real.exp (-c i) := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hni => ?_).symm
    have hle : mass (f i) ≤ 0 := not_lt.mp fun hpos => hni (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩)
    have hnn : 0 ≤ mass (f i) := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    rw [le_antisymm hle hnn, zero_mul]
  rw [h1]
  exact (Finset.sum_bij (fun i _ => i.1) (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
    (fun _ _ _ _ he => Subtype.ext he) (fun i hi => ⟨⟨i, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ => by simp [mass, dotProduct, sq])).symm

private lemma b2_prod_sum_eq {ι : Type} [Fintype ι] (J : ι → Type) [∀ i, Fintype (J i)]
    (M : ∀ i, J i → ℝ) (c : ∀ i, J i → ℝ) :
    (∑ α : (∀ i, J i), (∏ i, M i (α i)) * Real.exp (-∑ i, c i (α i))) =
      ∏ i, ∑ ji : J i, M i ji * Real.exp (-c i ji) := by
  have hstep' : ∀ α : (∀ i, J i),
      (∏ i, M i (α i)) * Real.exp (-∑ i, c i (α i)) = ∏ i, M i (α i) * Real.exp (-c i (α i)) := fun α => by
    rw [← Finset.sum_neg_distrib, Real.exp_sum, ← Finset.prod_mul_distrib]
  simp_rw [hstep']; exact (Fintype.prod_sum (fun i ji => M i ji * Real.exp (-c i ji))).symm

private lemma b2_log_finish {ε ε0 δ F Ce Cβ βl Wv Vv Qv zv3 qbv ar br uv vv Bv : ℝ}
    {l p : ℕ} (hRp : 0 < R l) (hβp : 0 < βl) (hF : 0 < F) (hCβ : 0 < Cβ)
    (hCe : 0 ≤ Ce) (hε0 : 0 < ε0) (hε0_le : ε0 ≤ ε) (hδ : 0 < δ) (hδ_le1 : δ ≤ 1)
    (hδ_e : δ ≤ ε0 / 4) (hδ_C : δ ≤ ε0 * F ^ 3 / (16 * (Ce + 1)))
    (hβ_hi : βl ≤ Cβ * R l ^ ((4 : ℝ) / 5)) (hQv : Qv = R l ^ 3 * βl ^ (-(3 : ℝ) / 2))
    (hQp : 0 < Qv) (hVv : Vv = R l ^ 3)
    (hlogQ : Real.log (400 * R l ^ 3 * Real.sqrt (R l ^ 3)) ≤ (ε0 / 8) * R l ^ ((9 : ℝ) / 5) / Cβ ^ ((3 : ℝ) / 2))
    (hz3_hi : zv3 / Qv < 2 / F ^ 3)
    (hval_l : pressure 0 - ε0 / 2 < (zv3 * uv + vv * ((zv3 - qbv) * ar + qbv * br)) / Qv)
    (hBv_nn : 0 ≤ Bv) (hB_cmp : βl * (Wv) ≤ (1 + δ / 25) * Bv)
    (hW_exp : (400 * Vv * Real.sqrt Vv)⁻¹ *
      Real.exp (zv3 * uv + vv * ((zv3 - qbv) * ar + qbv * br) - δ * Ce * zv3 - (1 + δ) * (βl * Wv)) ≤
      W (torus l) βl p) :
    Qv * (pressure 0 - ε) - (1 + ε) * Bv ≤ Real.log (W (torus l) βl p) := by
  have hVp : 0 < Vv := by rw [hVv]; positivity
  have hlog := Real.log_le_log (by positivity) hW_exp
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_inv, Real.log_exp] at hlog
  have hQ_lo : R l ^ ((9 : ℝ) / 5) / Cβ ^ ((3 : ℝ) / 2) ≤ Qv := by
    rw [hQv, show (-(3 : ℝ) / 2) = -((3 : ℝ) / 2) by ring, Real.rpow_neg hβp.le, ← div_eq_mul_inv,
      div_le_div_iff₀ (by positivity) (Real.rpow_pos_of_pos hβp _)]
    have hβ32 : βl ^ ((3 : ℝ) / 2) ≤ Cβ ^ ((3 : ℝ) / 2) * R l ^ ((6 : ℝ) / 5) := by
      have := Real.rpow_le_rpow hβp.le hβ_hi (show (0 : ℝ) ≤ 3 / 2 by norm_num)
      rw [Real.mul_rpow hCβ.le (Real.rpow_nonneg hRp.le _), ← Real.rpow_mul hRp.le] at this
      norm_num at this; exact this
    have hpR : R l ^ ((9 : ℝ) / 5) * R l ^ ((6 : ℝ) / 5) = R l ^ 3 := by
      rw [← Real.rpow_add hRp, ← Real.rpow_natCast (R l) 3]; norm_num
    have hmul := mul_le_mul_of_nonneg_left hβ32 (Real.rpow_nonneg hRp.le ((9 : ℝ) / 5))
    have heq1 : R l ^ ((9 : ℝ) / 5) * (Cβ ^ ((3 : ℝ) / 2) * R l ^ ((6 : ℝ) / 5)) = R l ^ 3 * Cβ ^ ((3 : ℝ) / 2) := by
      rw [← hpR]; ring
    linarith only [hmul, heq1]
  have hlog_Q : Real.log (400 * Vv * Real.sqrt Vv) ≤ (ε0 / 8) * Qv := by
    rw [hVv]
    exact hlogQ.trans (by
      have := mul_le_mul_of_nonneg_left hQ_lo (show 0 ≤ ε0 / 8 by positivity)
      linarith only [this, show (ε0 / 8) * (R l ^ ((9 : ℝ) / 5) / Cβ ^ ((3 : ℝ) / 2)) =
        (ε0 / 8) * R l ^ ((9 : ℝ) / 5) / Cβ ^ ((3 : ℝ) / 2) by ring])
  have hδC_Q : δ * Ce * zv3 ≤ (ε0 / 8) * Qv := by
    have hz3_le : zv3 ≤ (2 / F ^ 3) * Qv := (div_le_iff₀ hQp).mp hz3_hi.le
    have h1 : δ * Ce * (2 / F ^ 3) ≤ ε0 / 8 := by
      calc _ ≤ (ε0 * F ^ 3 / (16 * (Ce + 1))) * Ce * (2 / F ^ 3) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hδ_C hCe) (by positivity)
        _ = (ε0 / 8) * (Ce / (Ce + 1)) := by field_simp [hF.ne', (by linarith only [hCe] : Ce + 1 ≠ 0)]; ring
        _ ≤ ε0 / 8 := mul_le_of_le_one_right (by positivity) ((div_le_one (by linarith only [hCe])).mpr (by linarith only []))
    calc δ * Ce * zv3 ≤ δ * Ce * ((2 / F ^ 3) * Qv) := mul_le_mul_of_nonneg_left hz3_le (by positivity)
      _ = (δ * Ce * (2 / F ^ 3)) * Qv := by ring
      _ ≤ (ε0 / 8) * Qv := mul_le_mul_of_nonneg_right h1 hQp.le
  have hval_ge : (pressure 0 - ε0 / 2) * Qv ≤ zv3 * uv + vv * ((zv3 - qbv) * ar + qbv * br) :=
    ((lt_div_iff₀ hQp).mp hval_l).le
  have hB_tot : (1 + δ) * (βl * Wv) ≤ (1 + ε) * Bv := by
    have h1 := mul_le_mul_of_nonneg_left hB_cmp (by linarith only [hδ] : 0 ≤ 1 + δ)
    have h2 : (1 + δ) * (1 + δ / 25) ≤ 1 + ε := by nlinarith only [hδ, hδ_le1, hδ_e, hε0_le]
    exact h1.trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h2 hBv_nn)
  nlinarith only [hlog, hval_ge, hlog_Q, hδC_Q, hB_tot, hε0_le, hε0, hQp]

/-- Case B2 window lower bound: `η * V ≤ p ≤ V / 2 ∧ R^{3/5} ≤ β ∧ B ≤ C * Q`. -/
theorem window_lower_B2 {β : ℕ → ℝ} (hp : ∀ l, 0 < β l)
    (hβ : Tendsto β atTop atTop) (hh : Tendsto (fun l => β l / R l ^ 2) atTop (𝓝 0))
    {η ε C : ℝ} (hη : 0 < η) (hε : 0 < ε) (hC : 0 < C) :
    ∀ᶠ l in atTop, ∀ p : ℕ, 2 * p ≤ V (torus l) →
      η * (V (torus l) : ℝ) ≤ (p : ℝ) → R l ^ ((3 : ℝ) / 5) ≤ β l →
      Bval l (β l) p ≤ C * Q β l →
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
  have ht0_eq : (a : ℝ) + t0 * ((b : ℝ) - (a : ℝ)) = xc * F ^ 3 := by
    dsimp [t0]; field_simp [hba_pos.ne']; ring
  obtain ⟨hm_top, hratio_m, hz_top, hlim_z3, hval_ev⟩ :=
    b2_limits hp hβ hh hF ht0_pos ht0_lt1 ht0_eq hε0 (by rw [one_div_mul_eq_div] at hy_line; exact hy_line)
  let m : ℕ → ℕ := fun l => Nat.floor (F * Real.sqrt (β l))
  let z : ℕ → ℕ := fun l => (l + 3) / m l
  let r : ℕ → ℕ := fun l => (l + 3) % m l
  let qb : ℕ → ℕ := fun l => min (z l ^ 2) (Nat.floor (t0 * (z l : ℝ) ^ 2))
  obtain ⟨Ca, hCa, hEa⟩ := box_available_bd hp hβ hm_top hF hratio_m hAv_a
  obtain ⟨Cb, hCb, hEb⟩ := box_available_bd hp hβ hm_top hF hratio_m hAv_b
  set Ce : ℝ := max Ca Cb
  have hCe_nn : 0 ≤ Ce := le_trans hCa (le_max_left _ _)
  set c0 : ℝ := η / 2
  have hc0 : 0 < c0 := half_pos hη
  set δ : ℝ := min (ε0 / 4) (ε0 * F ^ 3 / (16 * (Ce + 1)))
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_le1 : δ ≤ 1 := (min_le_left _ _).trans (by have := min_le_right ε (1 / 2); linarith)
  set εh : ℝ := min (δ / 40) (1 / 16)
  have hεh : 0 < εh := lt_min (by positivity) (by norm_num)
  have hεh_16 : εh ≤ 1 / 16 := min_le_right _ _
  have hεh_4 : εh ≤ 1 / 4 := hεh_16.trans (by norm_num)
  set δct : ℝ := min (δ / 200) (1 / 4)
  have hδct : 0 < δct := lt_min (by positivity) (by norm_num)
  have hδct_4 : δct ≤ 1 / 4 := min_le_right _ _
  have h20_100 : 20 * εh + 100 * δct ≤ δ := by
    have h1 : εh ≤ δ / 40 := min_le_left _ _
    have h2 : δct ≤ δ / 200 := min_le_left _ _
    linarith
  set C1 : ℝ := max 1 ((256 * ((b : ℝ) + 1) / c0) ^ 2)
  set A1 : ℝ := 8 * (b : ℝ) * (1 + 4 * (b : ℝ) * (1 + 4 * C1) ^ b)
  have hC1_ge1 : 1 ≤ C1 := le_max_left _ _
  have hA1_nn : 0 ≤ A1 := by positivity
  -- Constant upper bound on `β / R^{4/5}` implied by `Bval ≤ C * Q`.
  set Cβ : ℝ := (2 * C / (η * Real.pi ^ 2)) ^ ((2 : ℝ) / 5)
  have hCβ_pos : 0 < Cβ := Real.rpow_pos_of_pos (by positivity) _
  -- Polynomial decay constants for all `site_block_proj_W_lower` hypotheses.
  set K_mr : ℝ := 2 * F * Real.sqrt Cβ
  have hK_mr_nn : 0 ≤ K_mr := by positivity
  set hK_m3 : ℝ := (2 * F) ^ 3 * Cβ ^ ((3 : ℝ) / 2)
  have hK_m3_nn : 0 ≤ hK_m3 := by positivity
  have hlog_Q_ev := b2_hlog_Q_ev hε0 hCβ_pos
  have hm_log_ev := b2_hm_log_ev (b := b) (c0 := c0) hm_top
  filter_upwards [hEa, hEb, hval_ev, hlog_Q_ev, hm_log_ev,
    hlim_z3.eventually (gt_mem_nhds (show 1 / F ^ 3 < 2 / F ^ 3 by have hpos := div_pos zero_lt_one (pow_pos hF 3); rw [show (2 : ℝ) / F ^ 3 = 2 * (1 / F ^ 3) by ring]; linarith only [hpos])),
    hratio_m.eventually (gt_mem_nhds (show F < 2 * F by linarith)),
    hratio_m.eventually (lt_mem_nhds (show F / 2 < F by linarith)),
    hm_top.eventually_ge_atTop (max 2 (max (Nat.ceil ((800 * ((b : ℝ) + 1) / (min (1 / 4) (η / 2) * δ)) ^ ((1 : ℝ) / 3)) + 1)
      (Nat.ceil (((b : ℝ) + 1) / δct ^ 2) + 1))),
    hz_top.eventually_ge_atTop 64,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
      (max (max 10 ((10 ^ 16 : ℝ) / c0 ^ 4 + 1)) (max (2 * Real.pi) (2 / εh + 1))),
    (b2_tendsto_rpow_neg (by norm_num : (0 : ℝ) < 1 / 20)).eventually (gt_mem_nhds (show 0 < min (εh / (8 * (4 * Real.pi * A1 * (2 / F) ^ 2 + 1))) (εh / (16 * (8 * (b : ℝ) * (2 / F) ^ 2 + 1))) by positivity)),
    (b2_tendsto_rpow_neg (by norm_num : (0 : ℝ) < 1 / 20)).eventually (gt_mem_nhds (show 0 < c0 / (2048 * 1000) by positivity)),
    (b2_tendsto_rpow_neg (by norm_num : (0 : ℝ) < 3 / 5)).eventually (gt_mem_nhds (show 0 < min (1 / (32 * Real.pi * (K_mr + 1))) (c0 / (1024 * (2 * Real.pi * A1 * K_mr + 1))) by positivity)),
    (b2_tendsto_rpow_neg (by norm_num : (0 : ℝ) < 1 / 4)).eventually (gt_mem_nhds (show 0 < 1 / (hK_m3 + 1) by positivity)),
    (b2_tendsto_rpow_neg (by norm_num : (0 : ℝ) < 3 / 20)).eventually (gt_mem_nhds (show 0 < (c0 / 1024) * (F / 2) ^ 2 / (2 * Real.pi * A1 + 1) by positivity)),
    (b2_tendsto_rpow_neg (by norm_num : (0 : ℝ) < 27 / 20)).eventually (gt_mem_nhds (show 0 < εh / (16 * 64) by positivity)),
    (b2_tendsto_rpow_neg (by norm_num : (0 : ℝ) < 29 / 20)).eventually (gt_mem_nhds (show 0 < εh / 16 by positivity)),
    (b2_tendsto_rpow_neg (by norm_num : (0 : ℝ) < 17 / 10)).eventually (gt_mem_nhds (show 0 < min (δct ^ 2 / (4 * (b : ℝ) * hK_m3 + 1)) (min (1 / (hK_m3 + 1)) (Real.log (1 + εh) / (8 * ((b : ℝ) + 1) * hK_m3 + 1))) by
      have hlogp : 0 < Real.log (1 + εh) := Real.log_pos (by linarith)
      positivity)),
    (b2_tendsto_log_rpow_neg (by norm_num : (0 : ℝ) < 1 / 10)).eventually (gt_mem_nhds (show 0 < (c0 / 2048) / 96 by positivity)),
    (b2_tendsto_rpow_neg (by norm_num : (0 : ℝ) < 1)).eventually (gt_mem_nhds (show 0 < min (c0 / 2) (1 / (4 * Real.pi ^ 2)) by positivity)),
    (b2_tendsto_rpow_neg (by norm_num : (0 : ℝ) < 4 / 5)).eventually (gt_mem_nhds (show 0 < εh * (F / 2) ^ 3 / (16 * ((b : ℝ) + 1)) by positivity))] with
    l hEl_a hEl_b hval_l hlogQ_l hmlog_l hz3_hi hmr_hi hmr_lo hm_big hz_big hR_big
    hr120 hrC0 hr35 hr14 hr320 hr2720 hr2920 hr1710 hlog110 hr1 hr45
  intro p h2p hp_lo hβ_lo hB_hi
  have hRp : 0 < R l := R_pos l
  have hR1 : 1 ≤ R l := by unfold R; linarith [Nat.cast_nonneg (α := ℝ) l]
  have hR10 : 10 ≤ R l := by
    have := (le_max_left 10 _).trans ((le_max_left _ _).trans hR_big); unfold R; linarith
  -- Deduce `β l ≤ Cβ * R l ^ (4/5)` from `Bval ≤ C * Q`!
  have hβ_hi : β l ≤ Cβ * R l ^ ((4 : ℝ) / 5) :=
    b2_hβ_hi (hp l) hη hC rfl h2p hp_lo (by unfold Q at hB_hi; linarith only [hB_hi])
  -- Set basic block quantities.
  have hml1 : 1 ≤ m l := le_trans (by decide : 1 ≤ 2) ((le_max_left 2 _).trans hm_big)
  have hzl64 : 64 ≤ z l := by exact_mod_cast hz_big
  have hzm_eq : z l * m l + r l = l + 3 := by dsimp [z, r]; rw [mul_comm]; exact Nat.div_add_mod (l + 3) (m l)
  have hrm : r l ≤ m l := (Nat.mod_lt (l + 3) hml1).le
  have hm3_ge : 800 * ((b : ℝ) + 1) / (min (1 / 4) (η / 2) * δ) ≤ (m l : ℝ) ^ 3 := by
    let cM : ℝ := 800 * ((b : ℝ) + 1) / (min (1 / 4) (η / 2) * δ)
    have hcM_nn : 0 ≤ cM := by dsimp [cM]; positivity
    have h1 : Nat.ceil (cM ^ ((1 : ℝ) / 3)) ≤ m l :=
      Nat.le_of_succ_le ((le_max_left _ _).trans ((le_max_right 2 _).trans hm_big))
    have hge : cM ^ ((1 : ℝ) / 3) ≤ (m l : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast h1)
    have hpow : (cM ^ ((1 : ℝ) / 3)) ^ 3 ≤ (m l : ℝ) ^ 3 :=
      pow_le_pow_left₀ (Real.rpow_nonneg hcM_nn _) hge 3
    rw [← Real.rpow_natCast, ← Real.rpow_mul hcM_nn] at hpow
    have h13 : (1 : ℝ) / 3 * (3 : ℕ) = 1 := by norm_num
    rw [h13, Real.rpow_one] at hpow
    exact hpow
  have hmb3 : 2 * b + 1 ≤ (m l) ^ 3 := by
    have hmin_pos : 0 < min (1 / 4 : ℝ) (η / 2) := lt_min (by norm_num) (half_pos hη)
    have hle1 : min (1 / 4 : ℝ) (η / 2) * δ ≤ 1 := by
      have hm1 : min (1 / 4 : ℝ) (η / 2) ≤ 1 := (min_le_left (1 / 4 : ℝ) (η / 2)).trans (by norm_num)
      exact (mul_le_mul hm1 hδ_le1 hδ.le zero_le_one).trans_eq (one_mul 1)
    have hge : 2 * (b : ℝ) + 1 ≤ 800 * ((b : ℝ) + 1) / (min (1 / 4) (η / 2) * δ) := by
      rw [le_div_iff₀ (mul_pos hmin_pos hδ)]
      exact (mul_le_of_le_one_right (by positivity) hle1).trans (by linarith [Nat.cast_nonneg (α := ℝ) b])
    have : ((2 * b + 1 : ℕ) : ℝ) ≤ ((m l ^ 3 : ℕ) : ℝ) := by push_cast; exact hge.trans hm3_ge
    exact_mod_cast this
  have hma3 : 2 * a + 1 ≤ (m l) ^ 3 := by omega
  let deg : Fin (z l) × Fin (z l) × Fin (z l) → ℕ :=
    fun j => if j.2.1.val * z l + j.2.2.val < qb l then b else a
  have hdeg_le : ∀ j, deg j ≤ b := fun j => by dsimp [deg]; split_ifs <;> omega
  have hdeg_fit : ∀ j, 2 * deg j + 1 ≤ m l ^ 3 := fun j => by have := hdeg_le j; omega
  let P := mkSlabPartGen l (m l) (z l) (r l) hzm_eq hml1 (by omega) deg hdeg_fit
  have htotalD_eq : (∑ j, deg j) = z l * (qb l * b + (z l ^ 2 - qb l) * a) := by
    have hqb_le : qb l ≤ z l ^ 2 := min_le_left _ _
    have hcard_b := card_pair_lt_sq (z l) (qb l) hqb_le
    have hsum_sl : ∑ q : Fin (z l) × Fin (z l), (if q.1.val * z l + q.2.val < qb l then b else a) =
        qb l * b + (z l ^ 2 - qb l) * a := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun q : Fin (z l) × Fin (z l) => q.1.val * z l + q.2.val < qb l)]
      have hc2 : (Finset.univ.filter fun q : Fin (z l) × Fin (z l) => ¬ q.1.val * z l + q.2.val < qb l).card = z l ^ 2 - qb l := by
        have htot := Finset.card_filter_add_card_filter_not (s := Finset.univ)
          (fun q : Fin (z l) × Fin (z l) => q.1.val * z l + q.2.val < qb l)
        rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, ← sq, hcard_b] at htot; omega
      rw [Finset.sum_congr rfl (fun q hq => ite_eq_left (Finset.mem_filter.mp hq).2),
        Finset.sum_congr rfl (fun q hq => ite_eq_right (Finset.mem_filter.mp hq).2),
        Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, hcard_b, hc2]
    rw [Fintype.sum_prod_type]; simp_rw [show ∀ j0 : Fin (z l), ∑ q : Fin (z l) × Fin (z l), deg (j0, q) =
      qb l * b + (z l ^ 2 - qb l) * a from fun _ => hsum_sl, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have htotalD_le : ∑ j, deg j ≤ b * z l ^ 3 := by
    rw [htotalD_eq]
    have hqb_le : qb l ≤ z l ^ 2 := min_le_left _ _
    have h1 : qb l * b + (z l ^ 2 - qb l) * a ≤ z l ^ 2 * b := by
      calc qb l * b + (z l ^ 2 - qb l) * a ≤ qb l * b + (z l ^ 2 - qb l) * b :=
            Nat.add_le_add_left (Nat.mul_le_mul_left _ hab) _
        _ = (qb l + (z l ^ 2 - qb l)) * b := by ring
        _ = z l ^ 2 * b := by rw [Nat.add_sub_of_le hqb_le]
    calc z l * (qb l * b + (z l ^ 2 - qb l) * a) ≤ z l * (z l ^ 2 * b) := Nat.mul_le_mul_left _ h1
      _ = b * z l ^ 3 := by ring
  have h2d_le_δV : 2 * ((∑ j, deg j : ℕ) : ℝ) ≤ (min (1 / 4) (η / 2) * δ) * (V (torus l) : ℝ) := by
    have hzl_le : (z l : ℝ) ^ 3 * (m l : ℝ) ^ 3 ≤ (V (torus l) : ℝ) := by
      have h1 : z l * m l ≤ l + 3 := by omega
      have h2 : (z l * m l) ^ 3 ≤ (l + 3) ^ 3 := Nat.pow_le_pow_left h1 3
      rw [show V (torus l) = (l + 3) ^ 3 by rfl]
      exact_mod_cast (by rwa [mul_pow] at h2 : z l ^ 3 * m l ^ 3 ≤ (l + 3) ^ 3)
    have hd_r : ((∑ j, deg j : ℕ) : ℝ) ≤ (b : ℝ) * (z l : ℝ) ^ 3 := by exact_mod_cast htotalD_le
    have hmp : 0 < min (1 / 4) (η / 2) * δ := by positivity
    have h1 : 2 * (b : ℝ) ≤ (min (1 / 4) (η / 2) * δ) * (m l : ℝ) ^ 3 := by
      have := mul_le_mul_of_nonneg_left hm3_ge hmp.le
      rw [mul_div_cancel₀ _ hmp.ne'] at this; linarith
    calc 2 * ((∑ j, deg j : ℕ) : ℝ) ≤ 2 * (b : ℝ) * (z l : ℝ) ^ 3 := by linarith
      _ ≤ (min (1 / 4) (η / 2) * δ) * (m l : ℝ) ^ 3 * (z l : ℝ) ^ 3 := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (min (1 / 4) (η / 2) * δ) * ((z l : ℝ) ^ 3 * (m l : ℝ) ^ 3) := by ring
      _ ≤ (min (1 / 4) (η / 2) * δ) * (V (torus l) : ℝ) := mul_le_mul_of_nonneg_left hzl_le hmp.le
  have h2d_le_p : ∑ j, deg j ≤ p := by
    have h1 : 2 * ((∑ j, deg j : ℕ) : ℝ) ≤ (η / 2) * (V (torus l) : ℝ) :=
      h2d_le_δV.trans (mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (by positivity) hδ_le1 |>.trans (min_le_right _ _)) (Nat.cast_nonneg _))
    have : ((∑ j, deg j : ℕ) : ℝ) ≤ (p : ℝ) := by linarith
    exact_mod_cast this
  have h2d_le_V : 2 * ∑ j, deg j ≤ V (torus l) := by
    have h1 : 2 * ((∑ j, deg j : ℕ) : ℝ) ≤ (1 / 4) * (V (torus l) : ℝ) :=
      h2d_le_δV.trans (mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (by positivity) hδ_le1 |>.trans (min_le_left _ _)) (Nat.cast_nonneg _))
    have : ((2 * ∑ j, deg j : ℕ) : ℝ) ≤ (V (torus l) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat]; linarith
    exact_mod_cast this
  let x : ℝ := ((p : ℝ) - ((∑ j, deg j : ℕ) : ℝ)) / ((V (torus l) - 2 * ∑ j, deg j : ℕ) : ℝ)
  have hM_lo : (3 / 4 : ℝ) * (V (torus l) : ℝ) ≤ ((V (torus l) - 2 * ∑ j, deg j : ℕ) : ℝ) := by
    have h1 : 2 * ((∑ j, deg j : ℕ) : ℝ) ≤ (1 / 4) * (V (torus l) : ℝ) :=
      h2d_le_δV.trans (mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (by positivity) hδ_le1 |>.trans (min_le_left _ _)) (Nat.cast_nonneg _))
    rw [Nat.cast_sub h2d_le_V, Nat.cast_mul, Nat.cast_ofNat]; linarith
  have hM_pos : 0 < ((V (torus l) - 2 * ∑ j, deg j : ℕ) : ℝ) :=
    lt_of_lt_of_le (by rw [V_eq_R_pow]; positivity) hM_lo
  have hx_lo : c0 ≤ x := by
    dsimp [x, c0]; rw [le_div_iff₀ hM_pos]
    have h2d : 2 * ((∑ j, deg j : ℕ) : ℝ) ≤ (η / 2) * (V (torus l) : ℝ) :=
      h2d_le_δV.trans (mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (by positivity) hδ_le1 |>.trans (min_le_right _ _)) (Nat.cast_nonneg _))
    have hM_le : ((V (torus l) - 2 * ∑ j, deg j : ℕ) : ℝ) ≤ (V (torus l) : ℝ) := by exact_mod_cast Nat.sub_le _ _
    have hmul := mul_le_mul_of_nonneg_left hM_le (half_pos hη).le
    linarith only [hp_lo, h2d, hmul, Nat.cast_nonneg (α := ℝ) (∑ j, deg j)]
  have hx_hi : x ≤ 1 / 2 := by
    dsimp [x]; rw [div_le_iff₀ hM_pos, Nat.cast_sub h2d_le_V, Nat.cast_mul, Nat.cast_ofNat]
    have h2p_r : 2 * (p : ℝ) ≤ (V (torus l) : ℝ) := by exact_mod_cast h2p
    linarith only [h2p_r]
  have hk_eq : ((V (torus l) - 2 * p : ℕ) : ℝ) = ((V (torus l) - 2 * ∑ j, deg j : ℕ) : ℝ) * (1 - 2 * x) := by
    dsimp [x]; rw [Nat.cast_sub h2p, Nat.cast_sub h2d_le_V, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_ofNat]
    have hne : (V (torus l) : ℝ) - 2 * ((∑ j, deg j : ℕ) : ℝ) ≠ 0 := by
      have : ((V (torus l) - 2 * ∑ j, deg j : ℕ) : ℝ) = (V (torus l) : ℝ) - 2 * ((∑ j, deg j : ℕ) : ℝ) := by
        rw [Nat.cast_sub h2d_le_V, Nat.cast_mul, Nat.cast_ofNat]
      linarith
    field_simp [hne]; ring
  -- Bound `x * (1 - x) * V ≤ (1 + δ/25) * p * (1 - p / V)`!
  have hB_cmp : β l * (x * (1 - x) * FerroSpinGap.gap l * (V (torus l) : ℝ)) ≤ (1 + δ / 25) * Bval l (β l) p := by
    have h2d_sm : 2 * ((∑ j, deg j : ℕ) : ℝ) ≤ (δ / 200) * (V (torus l) : ℝ) := by
      have hd_r : ((∑ j, deg j : ℕ) : ℝ) ≤ (b : ℝ) * (z l : ℝ) ^ 3 := by exact_mod_cast htotalD_le
      have hzl_le : (z l : ℝ) ^ 3 * (m l : ℝ) ^ 3 ≤ (V (torus l) : ℝ) := by
        have h1' : z l * m l ≤ l + 3 := by omega
        have h2' : (z l * m l) ^ 3 ≤ (l + 3) ^ 3 := Nat.pow_le_pow_left h1' 3
        rw [show V (torus l) = (l + 3) ^ 3 by rfl]
        exact_mod_cast (by rwa [mul_pow] at h2' : z l ^ 3 * m l ^ 3 ≤ (l + 3) ^ 3)
      have hmp : 0 < min (1 / 4 : ℝ) (η / 2) * δ := mul_pos (lt_min (by norm_num) (half_pos hη)) hδ
      have h2b : 2 * (b : ℝ) ≤ (δ / 400) * (m l : ℝ) ^ 3 := by
        have hle1 : min (1 / 4 : ℝ) (η / 2) ≤ 1 := (min_le_left _ _).trans (by norm_num)
        have hmul1 : 800 * ((b : ℝ) + 1) ≤ (min (1 / 4 : ℝ) (η / 2) * δ) * (m l : ℝ) ^ 3 := by
          have := mul_le_mul_of_nonneg_left hm3_ge hmp.le
          rwa [mul_div_cancel₀ _ hmp.ne'] at this
        have hmul2 : (min (1 / 4 : ℝ) (η / 2) * δ) * (m l : ℝ) ^ 3 ≤ δ * (m l : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hδ.le hle1) (pow_nonneg (Nat.cast_nonneg _) 3)
        linarith only [hmul1, hmul2, Nat.cast_nonneg (α := ℝ) b]
      calc 2 * ((∑ j, deg j : ℕ) : ℝ) ≤ 2 * (b : ℝ) * (z l : ℝ) ^ 3 := by linarith only [hd_r]
        _ ≤ (δ / 400) * (m l : ℝ) ^ 3 * (z l : ℝ) ^ 3 := mul_le_mul_of_nonneg_right h2b (pow_nonneg (Nat.cast_nonneg _) 3)
        _ ≤ (δ / 200) * (V (torus l) : ℝ) := by
            have := mul_le_mul_of_nonneg_left hzl_le (by linarith only [hδ] : 0 ≤ δ / 400)
            linarith only [this, mul_nonneg hδ.le (Nat.cast_nonneg (α := ℝ) (V (torus l)))]
    exact b2_hB_cmp (b := b) (η := η) hδ hδ_le1 (hp l) h2p h2d_le_p h2d_le_V h2d_sm rfl hM_pos
  -- Verify `m / R`, `m^3`, `z`, `C0 := R^{1/20}` bounds!
  set C0 : ℝ := R l ^ ((1 : ℝ) / 20)
  obtain ⟨hstep, hvol_half, hC0_lo, hC0_log, hC0_def, hV_big, hsmall_schur, hsmall_K_m3,
      hsmall_P1, hsmall_tail, hsmall_gap, hsmall_BV⟩ :=
    b2_small_hyps (l := l) (b := b) (ml := m l) (zl := z l) (rl := r l) (p := p)
      hF hη hc0 hεh hδct (hp l) hCβ_pos hK_mr_nn hK_m3_nn hC1_ge1 hA1_nn rfl rfl rfl rfl
      hml1 hzl64 hzm_eq (Nat.mod_lt (l + 3) hml1) hβ_lo hβ_hi hmr_hi hmr_lo hR10 hR_big hm_big hx_lo hx_hi
      (by rw [neg_div]; exact hr120)
      (by rw [neg_div]; exact hrC0)
      (by rw [neg_div]; exact hr35)
      (by rw [neg_div]; exact hr14)
      (by rw [neg_div]; exact hr320)
      (by rw [neg_div]; exact hr2720)
      (by rw [neg_div]; exact hr2920)
      (by rw [neg_div]; exact hr1710)
      hlog110 hr1
      (by rw [neg_div]; exact hr45)
  -- Extract `EarnB` families and assemble `projS_W_lower` + `site_block_proj_W_lower`!
  obtain ⟨Ia, _, fa, ca, hta0, hba0, hca0, hfa0, hsum_a0⟩ := hEl_a
  obtain ⟨Ib, _, fb, cb, htb0, hbb0, hcb0, hfb0, hsum_b0⟩ := hEl_b
  let Ia' := {i : Ia // 0 < mass (fa i)}
  let Ib' := {i : Ib // 0 < mass (fb i)}
  let J0 : Bool → Type := fun | true => Ib' | false => Ia'
  letI : ∀ b0 : Bool, Fintype (J0 b0) := fun | true => inferInstance | false => inferInstance
  let bIdx : Fin (z l) × Fin (z l) × Fin (z l) → Bool := fun j => decide (j.2.1.val * z l + j.2.2.val < qb l)
  let f0 : ∀ b0 : Bool, J0 b0 → Config (rectBox (fun _ => m l)) → ℝ := fun | true, ji => fb ji.1 | false, ji => fa ji.1
  let c0 : ∀ b0 : Bool, J0 b0 → ℝ := fun | true, ji => cb ji.1 | false, ji => ca ji.1
  let J : P.Idx → Type := fun | Sum.inl j => J0 (bIdx j) | Sum.inr _ => Unit
  letI : ∀ i : P.Idx, Fintype (J i) := fun | Sum.inl j => inferInstanceAs (Fintype (J0 (bIdx j))) | Sum.inr _ => inferInstanceAs (Fintype Unit)
  let φR_all : ∀ i : P.Idx, J i → Finset (P.site i) → ℝ := fun | Sum.inl j, ji => f0 (bIdx j) ji | Sum.inr _, _ => fun S => if S = ∅ then 1 else 0
  let c_all : ∀ i : P.Idx, J i → ℝ := fun | Sum.inl j, ji => c0 (bIdx j) ji | Sum.inr _, _ => 0
  let ψ_blk : ∀ i : P.Idx, J i → Finset (P.site i) → ℂ := fun i ji =>
    actSiteAll (fun u => rotMat x (ωSite l (P.equiv ⟨i, u⟩))) (fun S => (φR_all i ji S : ℂ))
  have hB_case : ∀ (b0 : Bool) (w1 : Config (rectBox (fun _ => m l)) → ℝ),
      ∑ ji : J0 b0, (∑ S, w1 S * f0 b0 ji S) ^ 2 ≤ ∑ S, w1 S * w1 S := fun b0 w1 => by
    cases b0 with
    | true =>
      have he1 : ∑ ji : Ib', (∑ S, w1 S * fb ji.1 S) ^ 2 ≤ ∑ ji : Ib, dotProduct w1 (fb ji) ^ 2 := by
        rw [show (∑ ji : Ib', (∑ S, w1 S * fb ji.1 S) ^ 2) =
            ∑ ji ∈ Finset.univ.filter (fun ji : Ib => 0 < mass (fb ji)), dotProduct w1 (fb ji) ^ 2 from
          Finset.sum_bij (fun ji _ => ji.1) (fun ji _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ji.2⟩)
            (fun _ _ _ _ he => Subtype.ext he) (fun ji hj => ⟨⟨ji, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
      exact he1.trans (hbb0 w1)
    | false =>
      have he1 : ∑ ji : Ia', (∑ S, w1 S * fa ji.1 S) ^ 2 ≤ ∑ ji : Ia, dotProduct w1 (fa ji) ^ 2 := by
        rw [show (∑ ji : Ia', (∑ S, w1 S * fa ji.1 S) ^ 2) =
            ∑ ji ∈ Finset.univ.filter (fun ji : Ia => 0 < mass (fa ji)), dotProduct w1 (fa ji) ^ 2 from
          Finset.sum_bij (fun ji _ => ji.1) (fun ji _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ji.2⟩)
            (fun _ _ _ _ he => Subtype.ext he) (fun ji hj => ⟨⟨ji, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
      exact he1.trans (hba0 w1)
  have hb_blk : ∀ i (w0 : Finset (P.site i) → ℂ),
      ∑ ji : J i, ‖cinnerB w0 (ψ_blk i ji)‖ ^ 2 ≤ (cinnerB w0 w0).re := fun i w0 => by
    refine bessel_real_to_complex_site (fun u => rotMat x (ωSite l (P.equiv ⟨i, u⟩)))
      (fun u => rotMat_unitary (by linarith only [hc0, hx_lo]) (by linarith only [hx_hi]) (ωSite_norm l _)) (φR_all i) ?_ w0
    intro w1; cases i with
    | inl j => exact hB_case (bIdx j) w1
    | inr y =>
      change ∑ _ji : Unit, (∑ S : Finset Unit, w1 S * if S = ∅ then (1 : ℝ) else 0) ^ 2 ≤ ∑ S : Finset Unit, w1 S * w1 S
      have hS1 : (∑ S : Finset Unit, w1 S * if S = ∅ then (1 : ℝ) else 0) = w1 ∅ := by
        rw [Finset.sum_eq_single (∅ : Finset Unit)]
        · simp only [ite_true, mul_one]; congr 1
        · intro S _ hS; simp only [hS, ite_false, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [Fintype.sum_unique, hS1, sq]
      exact Finset.single_le_sum (fun S _ => mul_self_nonneg (w1 S)) (Finset.mem_univ (∅ : Finset Unit))
  let ψ_fam : (∀ i : P.Idx, J i) → CState l := fun α => P.prodState (fun i => ψ_blk i (α i))
  have hW_lb := projS_W_lower h2p (hp l).le ψ_fam (P.prodState_bessel ψ_blk hb_blk)
  have hden_pos : 0 < 400 * (V (torus l) : ℝ) * Real.sqrt (V (torus l) : ℝ) := by rw [V_eq_R_pow]; positivity
  have hsupp_b : ∀ (b0 : Bool) (ji : J0 b0) S, S.card ≠ (if b0 = true then b else a) → f0 b0 ji S = 0 :=
    fun b0 ji S hS => by cases b0 <;> [exact (hta0 ji.1).1 S (by simpa using hS); exact (htb0 ji.1).1 S (by simpa using hS)]
  have htop_b : ∀ (b0 : Bool) (ji : J0 b0), LpB (fun S => (f0 b0 ji S : ℂ)) = 0 :=
    fun b0 ji => by cases b0 <;> [exact top_to_LpB (hta0 ji.1); exact top_to_LpB (htb0 ji.1)]
  have hmp_b : ∀ (b0 : Bool) (ji : J0 b0), 0 < ∑ S, f0 b0 ji S ^ 2 :=
    fun b0 ji => by cases b0 <;> simpa only [f0, mass, dotProduct, sq] using ji.2
  have hform_b : ∀ (b0 : Bool) (ji : J0 b0),
      form (rectBox (fun _ => m l)) (deficitWall (rectBox (fun _ => m l))) (β l) 0 (f0 b0 ji) ≤
        c0 b0 ji * ∑ S, f0 b0 ji S ^ 2 :=
    fun b0 ji => by cases b0 <;> simpa only [f0, c0, mass, dotProduct, sq] using (by first | exact hfb0 ji.1 | exact hfa0 ji.1)
  have hc_b : ∀ (b0 : Bool) (ji : J0 b0), c0 b0 ji ≤ Ce :=
    fun b0 ji => by cases b0 <;> [exact (hca0 ji.1).2.trans (le_max_left _ _); exact (hcb0 ji.1).2.trans (le_max_right _ _)]
  have hterm_ge : ∀ α : (∀ i : P.Idx, J i),
      (400 * (V (torus l) : ℝ) * Real.sqrt (V (torus l) : ℝ))⁻¹ *
      (∏ i : P.Idx, ∑ S : Finset (P.site i), φR_all i (α i) S ^ 2) *
      Real.exp (-(∑ i : P.Idx, c_all i (α i)) - δ * Ce * (z l : ℝ) ^ 3 -
        (1 + δ) * (β l * (x * (1 - x) * FerroSpinGap.gap l * (V (torus l) : ℝ)))) ≤
      if cnormSq (projS l p (ψ_fam α)) = 0 then (0 : ℝ) else
        cnormSq (projS l p (ψ_fam α)) * Real.exp (-β l * (hFormC (projS l p (ψ_fam α)) / cnormSq (projS l p (ψ_fam α)))) :=
    fun α => by
      have hsupp_α : ∀ j S, S.card ≠ deg j → φR_all (Sum.inl j) (α (Sum.inl j)) S = 0 := fun j S hS =>
        hsupp_b (bIdx j) (α (Sum.inl j)) S (by
          dsimp only [deg, bIdx] at hS ⊢
          by_cases hc : j.2.1.val * z l + j.2.2.val < qb l
          · simp only [hc, decide_true, ite_true] at hS ⊢; exact hS
          · simp only [hc, decide_false, Bool.false_eq_true, ite_false] at hS ⊢; exact hS)
      have htop_α : ∀ j, LpB (fun S : Finset (X (rectBox (fun _ => m l))) => (φR_all (Sum.inl j) (α (Sum.inl j)) S : ℂ)) = 0 := fun j =>
        htop_b (bIdx j) (α (Sum.inl j))
      have hmp_α : ∀ j, 0 < ∑ S : Finset (X (rectBox (fun _ => m l))), φR_all (Sum.inl j) (α (Sum.inl j)) S ^ 2 := fun j =>
        hmp_b (bIdx j) (α (Sum.inl j))
      have hres := site_block_proj_W_lower hzm_eq hml1 hzl64 hrm hstep hvol_half deg hdeg_le (fun _ _ _ => rfl)
        hmb3 hc0 hx_lo hx_hi h2p hk_eq h2d_le_V h2d_le_p hεh hεh_4 hδct hδct_4 hC0_lo hC0_log hmlog_l hC0_def
        hV_big hsmall_schur hsmall_K_m3 hsmall_P1 hsmall_tail (b2_inv_le hεh hεh_16) hsmall_gap hsmall_BV
        (fun j => φR_all (Sum.inl j) (α (Sum.inl j))) hsupp_α htop_α hmp_α
      dsimp only at hres
      have hprod_eq : (∏ i : P.Idx, ∑ S : Finset (P.site i), φR_all i (α i) S ^ 2) =
          ∏ j : Fin (z l) × Fin (z l) × Fin (z l), ∑ S : Finset (X (rectBox (fun _ => m l))), φR_all (Sum.inl j) (α (Sum.inl j)) S ^ 2 :=
        b2_prod_inl P.fintypeIdx (fun i : P.Idx => ∑ S : Finset (P.site i), φR_all i (α i) S ^ 2) (fun _ => by
          change (∑ S : Finset Unit, (if S = ∅ then (1 : ℝ) else 0) ^ 2) = 1
          rw [Finset.sum_eq_single (∅ : Finset Unit)]
          · simp
          · intro S _ hS; simp [hS]
          · intro h; exact absurd (Finset.mem_univ _) h)
      have hsr_eq : ∑ i : P.Idx, c_all i (α i) = ∑ j : Fin (z l) × Fin (z l) × Fin (z l), c_all (Sum.inl j) (α (Sum.inl j)) :=
        b2_sum_inl P.fintypeIdx (fun i : P.Idx => c_all i (α i)) (fun _ => rfl)
      obtain ⟨hS_nn, hS_le⟩ := b2_sum_j_props hzm_eq hml1 (by omega) deg hdeg_fit
        (fun j => φR_all (Sum.inl j) (α (Sum.inl j)))
        (fun j => c_all (Sum.inl j) (α (Sum.inl j)))
        hmp_α (fun j => hform_b (bIdx j) (α (Sum.inl j)))
      dsimp only at hS_nn hS_le
      have hc_sum_le : ∑ j : Fin (z l) × Fin (z l) × Fin (z l), c_all (Sum.inl j) (α (Sum.inl j)) ≤ Ce * (z l : ℝ) ^ 3 := by
        calc _ ≤ ∑ _j : Fin (z l) × Fin (z l) × Fin (z l), Ce := Finset.sum_le_sum fun j _ => hc_b (bIdx j) (α (Sum.inl j))
          _ = Ce * (z l : ℝ) ^ 3 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
              push_cast; ring
      rw [hprod_eq, hsr_eq]
      exact b2_term_from_eq (hp l) hδ h20_100 hden_pos (Finset.prod_pos fun j _ => hmp_α j)
        (by linarith only [hsmall_BV]) hS_nn hS_le hc_sum_le hres.1 hres.2
        (b2_prodState_congr _ fun i S => by cases i <;> rfl)
  -- Sum over `α` and take `log`!
  have hprod_sum := b2_prod_sum_eq J (fun i ji => ∑ S : Finset (P.site i), φR_all i ji S ^ 2) c_all
  have hprod_ge : Real.exp ((z l : ℝ) ^ 3 * u + v * (((z l : ℝ) ^ 3 - (z l : ℝ) * (qb l : ℝ)) * (a : ℝ) + (z l : ℝ) * (qb l : ℝ) * (b : ℝ))) ≤
      ∏ i : P.Idx, ∑ ji : J i, (∑ S : Finset (P.site i), φR_all i ji S ^ 2) * Real.exp (-c_all i ji) := by
    have hfac : ∀ i : P.Idx, Real.exp (if i matches Sum.inl _ then u + v * (P.deg i : ℝ) else 0) ≤
        ∑ ji : J i, (∑ S : Finset (P.site i), φR_all i ji S ^ 2) * Real.exp (-c_all i ji) := fun i => by
      cases i with
      | inr _ => dsimp [J, φR_all, c_all]; simp
      | inl j =>
        change Real.exp (u + v * ((if j.2.1.val * z l + j.2.2.val < qb l then b else a : ℕ) : ℝ)) ≤
          ∑ ji : J0 (bIdx j), (∑ S, f0 (bIdx j) ji S ^ 2) * Real.exp (-c0 (bIdx j) ji)
        have hif : (if j.2.1.val * z l + j.2.2.val < qb l then b else a) = if bIdx j = true then b else a := by simp [bIdx]
        rw [hif]
        cases hb0 : bIdx j with
        | true =>
          change Real.exp (u + v * (b : ℝ)) ≤ ∑ ji : Ib', (∑ S, fb ji.1 S ^ 2) * Real.exp (-cb ji.1)
          exact hsum_b0.trans_eq (b2_drop_zero Ib fb cb)
        | false =>
          change Real.exp (u + v * (a : ℝ)) ≤ ∑ ji : Ia', (∑ S, fa ji.1 S ^ 2) * Real.exp (-ca ji.1)
          exact hsum_a0.trans_eq (b2_drop_zero Ia fa ca)
    have hpr : (∏ i : P.Idx, Real.exp (if i matches Sum.inl _ then u + v * (P.deg i : ℝ) else 0)) ≤
        ∏ i : P.Idx, ∑ ji : J i, (∑ S : Finset (P.site i), φR_all i ji S ^ 2) * Real.exp (-c_all i ji) := by
      gcongr with i _; exact hfac i
    refine le_trans (le_of_eq ?_) hpr
    rw [← Real.exp_sum]; congr 1
    symm
    refine (b2_sum_inl P.fintypeIdx (fun i : P.Idx => if i matches Sum.inl _ then u + v * (P.deg i : ℝ) else 0) (fun _ => rfl)).trans ?_
    dsimp only [P, mkSlabPartGen]
    simp only [ite_true]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hcz : (∑ _j : Fin (z l) × Fin (z l) × Fin (z l), u) = (z l : ℝ) ^ 3 * u := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring
    have hd_r : (∑ j : Fin (z l) × Fin (z l) × Fin (z l), (deg j : ℝ)) =
        ((z l : ℝ) ^ 3 - (z l : ℝ) * (qb l : ℝ)) * (a : ℝ) + (z l : ℝ) * (qb l : ℝ) * (b : ℝ) := by
      have : (∑ j, (deg j : ℝ)) = ((∑ j, deg j : ℕ) : ℝ) := by push_cast; rfl
      rw [this, htotalD_eq]; push_cast; rw [Nat.cast_sub (min_le_left (z l ^ 2) _), Nat.cast_pow]; ring
    rw [hcz, hd_r]
  have hW_ge := (Finset.sum_le_sum fun α _ => hterm_ge α).trans hW_lb
  have hW_ge' : (400 * (V (torus l) : ℝ) * Real.sqrt (V (torus l) : ℝ))⁻¹ *
      ((∑ α : (∀ i : P.Idx, J i),
          (∏ i : P.Idx, ∑ S : Finset (P.site i), φR_all i (α i) S ^ 2) * Real.exp (-∑ i : P.Idx, c_all i (α i))) *
        Real.exp (-δ * Ce * (z l : ℝ) ^ 3 - (1 + δ) * (β l * (x * (1 - x) * FerroSpinGap.gap l * (V (torus l) : ℝ))))) ≤
      W (torus l) (β l) p := by
    refine le_trans (le_of_eq ?_) hW_ge
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [show -∑ i : P.Idx, c_all i (α i) - δ * Ce * (z l : ℝ) ^ 3 -
        (1 + δ) * (β l * (x * (1 - x) * FerroSpinGap.gap l * (V (torus l) : ℝ))) =
      (-∑ i : P.Idx, c_all i (α i)) + (-δ * Ce * (z l : ℝ) ^ 3 -
        (1 + δ) * (β l * (x * (1 - x) * FerroSpinGap.gap l * (V (torus l) : ℝ)))) by ring, Real.exp_add]
    ring
  have hps : (∑ α : (∀ i : P.Idx, J i),
        (∏ i : P.Idx, ∑ S : Finset (P.site i), φR_all i (α i) S ^ 2) * Real.exp (-∑ i : P.Idx, c_all i (α i))) =
      ∏ i : P.Idx, ∑ ji : J i, (∑ S : Finset (P.site i), φR_all i ji S ^ 2) * Real.exp (-c_all i ji) := by
    convert hprod_sum
  rw [hps] at hW_ge'
  have hW_exp : (400 * (V (torus l) : ℝ) * Real.sqrt (V (torus l) : ℝ))⁻¹ *
      Real.exp ((z l : ℝ) ^ 3 * u + v * (((z l : ℝ) ^ 3 - (z l : ℝ) * (qb l : ℝ)) * (a : ℝ) +
          (z l : ℝ) * (qb l : ℝ) * (b : ℝ)) - δ * Ce * (z l : ℝ) ^ 3 -
        (1 + δ) * (β l * (x * (1 - x) * FerroSpinGap.gap l * (V (torus l) : ℝ)))) ≤
      W (torus l) (β l) p := by
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hprod_ge (Real.exp_pos _).le)
      (by rw [V_eq_R_pow]; positivity)).trans hW_ge')
    rw [← Real.exp_add]; congr 2; ring
  exact b2_log_finish hRp (hp l) hF hCβ_pos hCe_nn hε0 hε0_le hδ hδ_le1 (min_le_left _ _) (min_le_right _ _)
    hβ_hi (by unfold Q; rw [V_eq_R_pow]) (Q_pos hp l) (V_eq_R_pow l) hlogQ_l hz3_hi hval_l
    (Bval_nonneg (hp l).le h2p) hB_cmp hW_exp

end LowerB2

end FerroHelix
