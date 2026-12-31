import Mathlib
import Conjectures.EdgePublic.FerroThermalHelixAdditivity.SmoothLowerB2b

open scoped BigOperators Real Matrix Classical
open Filter Topology
open Conjectures.EdgePublic.FerroSingleDeficitEntropy
open FerroSpinGap hiding R X tip V card_X R_pos

/-!
Window lower bound Case B2, Part 3:
`site_hopf_bounds` for a `mkSlabPart` block partition twisted by the smooth
site-by-site spiral `ωSite l`, giving:
1. uniform Gaussian decay `‖∏_i F_i(g)‖ ≤ exp(-c_tail V vNorm²) * ∏ m_i` on `{vNorm ≥ R0}`,
2. main-ball lower bound `Ig ≥ m_tot / (400 V √V)`,
3. cross-block `dB`/twist 2-site-deleted ratio `‖hopfInt G_del‖ ≤ (1 + ε) * Ig`!
-/

namespace FerroHelix

section LowerB2c

/-! ### 1. Elementary product perturbation and `|a_u - 1|` helpers -/

lemma prod_one_add_sub_one_le {ι : Type*} (s : Finset ι) (η : ι → ℂ)
    (hsum : ∑ i ∈ s, ‖η i‖ ≤ 1 / 2) :
    ‖(∏ i ∈ s, (1 + η i)) - 1‖ ≤ 2 * ∑ i ∈ s, ‖η i‖ := by
  have h1 : ∀ (t : Finset ι), ‖(∏ i ∈ t, (1 + η i)) - 1‖ ≤ Real.exp (∑ i ∈ t, ‖η i‖) - 1 := by
    intro t; induction t using Finset.induction_on with
    | empty => simp
    | @insert a u ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      have hsp : (1 + η a) * (∏ i ∈ u, (1 + η i)) - 1 =
          (1 + η a) * ((∏ i ∈ u, (1 + η i)) - 1) + η a := by ring
      rw [hsp]; refine (norm_add_le _ _).trans ?_
      rw [norm_mul]
      have ha1 : ‖1 + η a‖ ≤ Real.exp ‖η a‖ :=
        (norm_add_le 1 (η a)).trans (by simpa [add_comm] using Real.add_one_le_exp ‖η a‖)
      have heu : 0 ≤ Real.exp (∑ i ∈ u, ‖η i‖) - 1 :=
        by linarith [Real.one_le_exp (show (0 : ℝ) ≤ ∑ i ∈ u, ‖η i‖ from Finset.sum_nonneg fun i _ => norm_nonneg (η i))]
      have hae : ‖η a‖ ≤ Real.exp ‖η a‖ - 1 := by linarith [Real.add_one_le_exp ‖η a‖]
      calc ‖1 + η a‖ * ‖(∏ i ∈ u, (1 + η i)) - 1‖ + ‖η a‖
          ≤ Real.exp ‖η a‖ * (Real.exp (∑ i ∈ u, ‖η i‖) - 1) + (Real.exp ‖η a‖ - 1) :=
              by linarith [mul_le_mul ha1 ih (norm_nonneg _) (Real.exp_pos _).le, hae]
        _ = Real.exp (‖η a‖ + ∑ i ∈ u, ‖η i‖) - 1 := by rw [Real.exp_add]; ring
  have h2 : ∀ x : ℝ, 0 ≤ x → x ≤ 1 / 2 → Real.exp x - 1 ≤ 2 * x := by
    intro x hx0 hx1
    have hneg : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
    have hmul : (1 - x) * Real.exp x ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hneg (Real.exp_pos x).le
      rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at this
    nlinarith [Real.exp_pos x]
  exact (h1 s).trans (h2 _ (Finset.sum_nonneg fun _ _ => norm_nonneg _) hsum)

lemma polyF_sub_one_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) {ω : ℂ} (hω : ‖ω‖ = 1)
    {α β : ℝ} (hca : 0 ≤ Real.cos α) (hcb : 0 ≤ Real.cos β) (γ : ℝ) :
    ‖polyF x ω α β γ - 1‖ ≤ 2 * vNorm α β := by
  have hsq : ‖polyF x ω α β γ - 1‖ ^ 2 ≤ (2 * vNorm α β) ^ 2 := by
    rw [polyF_eq x hx0 hx1 ω hω]
    have hre : ((Real.cos α * Real.cos β : ℂ) +
        Complex.I * (((1 - 2 * x) * Real.cos α * Real.sin β -
          2 * Real.sqrt (x * (1 - x)) * Real.sin α * (ω.im * Real.cos γ - ω.re * Real.sin γ) : ℝ) : ℂ) - 1).re =
        Real.cos α * Real.cos β - 1 := by
      rw [show (Real.cos α * Real.cos β : ℂ) = ((Real.cos α * Real.cos β : ℝ) : ℂ) by push_cast; rfl]
      rw [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.one_re]; ring
    have him : ((Real.cos α * Real.cos β : ℂ) +
        Complex.I * (((1 - 2 * x) * Real.cos α * Real.sin β -
          2 * Real.sqrt (x * (1 - x)) * Real.sin α * (ω.im * Real.cos γ - ω.re * Real.sin γ) : ℝ) : ℂ) - 1).im =
        (1 - 2 * x) * Real.cos α * Real.sin β -
          2 * Real.sqrt (x * (1 - x)) * Real.sin α * (ω.im * Real.cos γ - ω.re * Real.sin γ) := by
      rw [show (Real.cos α * Real.cos β : ℂ) = ((Real.cos α * Real.cos β : ℝ) : ℂ) by push_cast; rfl]
      rw [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.one_im]; ring
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
    have hnorm := polyF_norm_sq x hx0 hx1 ω hω α β γ
    have hle1 := polyF_norm_le_one x hx0 hx1 ω hω α β γ
    have hcs1 : ((Real.cos α * Real.cos β) ^ 2 +
        ((1 - 2 * x) * Real.cos α * Real.sin β -
          2 * Real.sqrt (x * (1 - x)) * Real.sin α * (ω.im * Real.cos γ - ω.re * Real.sin γ)) ^ 2) ≤ 1 := by
      rw [← hnorm]; nlinarith [norm_nonneg (polyF x ω α β γ)]
    have hsq1 : (Real.cos α * Real.cos β - 1) ^ 2 ≤ vNorm α β ^ 2 := by
      have hv := vNorm_sq_eq α β
      have hlo : 0 ≤ Real.cos α * Real.cos β := mul_nonneg hca hcb
      have hhi : Real.cos α * Real.cos β ≤ 1 := by
        nlinarith [Real.cos_le_one α, Real.cos_le_one β, hca, hcb]
      nlinarith [sq_nonneg (1 - Real.cos α * Real.cos β)]
    have hsq2 : ((1 - 2 * x) * Real.cos α * Real.sin β -
        2 * Real.sqrt (x * (1 - x)) * Real.sin α * (ω.im * Real.cos γ - ω.re * Real.sin γ)) ^ 2 ≤ vNorm α β ^ 2 := by
      have hv := vNorm_sq_eq α β; nlinarith [hcs1]
    nlinarith
  nlinarith [norm_nonneg (polyF x ω α β γ - 1), vNorm_nonneg α β]

/-- Good-cube product decay helper for `site_hopf_bounds`. -/
lemma prod_cube_decay_ge {l m z r : ℕ} (hm1 : 1 ≤ m) (hz64 : 64 ≤ z)
    (hzm : z * m + r = l + 3) (hrm : r ≤ m)
    (hstep : 2 * Real.pi * (m : ℝ) / (l + 3 : ℝ) ≤ 1 / 16)
    (hvol_half : (V (torus l) : ℝ) ≤ 2 * (z : ℝ) ^ 3 * (m : ℝ) ^ 3)
    {x c0 : ℝ} (hc0 : 0 < c0) (hx_lo : c0 ≤ x) (hx_hi : x ≤ 1 / 2)
    (α β γ : ℝ) :
    let good : Finset (Fin z) := Finset.univ.filter fun j0 : Fin z =>
      ∀ a0 : Fin m,
        |Real.sin (2 * Real.pi * ((j0.val * m + a0.val : ℕ) : ℝ) / (l + 3 : ℝ) - γ)| ≤ 1 / 4
    (z ≤ 64 * good.card) ∧
    (∀ (j0 : Fin z), j0 ∈ good → ∀ (j1 j2 : Fin z) (u : X (rectBox (fun _ => m))),
      let y : X (torus l) := fun t =>
        (((if t = 0 then j0.val else if t = 1 then j1.val else j2.val) * m + (u t).val : ℕ) : ZMod (l + 3))
      c0 * vNorm α β ^ 2 ≤ 1 - ‖polyF x (ωSite l y) α β γ‖ ^ 2) := by
  intro good
  refine ⟨good_slabs_card hm1 hz64 hzm hstep hrm γ, fun j0 hj0 j1 j2 u => ?_⟩
  intro y
  have hlt : j0.val * m + (u 0).val < l + 3 := by
    have : j0.val * m + (u 0).val < j0.val * m + m := Nat.add_lt_add_left (u 0).isLt _
    have : (j0.val + 1) * m ≤ z * m := Nat.mul_le_mul_right m j0.isLt
    nlinarith
  have hv0 : (y 0).val = j0.val * m + (u 0).val := ZMod.val_natCast_of_lt hlt
  have hreim := ωSite_re_im l y
  have hsin_eq : (ωSite l y).im * Real.cos γ - (ωSite l y).re * Real.sin γ =
      Real.sin (2 * Real.pi * ((j0.val * m + (u 0).val : ℕ) : ℝ) / (l + 3 : ℝ) - γ) := by
    rw [hreim.1, hreim.2, hv0, Real.sin_sub]
  refine polyF_deficit_good hc0 hx_lo hx_hi (ωSite_norm l y) α β γ ?_
  rw [hsin_eq]; exact (Finset.mem_filter.mp hj0).2 (u 0)

/-! ### 2. `site_hopf_bounds`: tail decay, main-ball lower bound, and 2-site-deleted ratio -/

/-- Exact Hopf-integral estimates for the site-by-site twisted `mkSlabPart` family. -/

lemma prod_le_prod_nn {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self _ _))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self _ _)).trans (hfg a (Finset.mem_insert_self _ _)))

lemma prod_le_one_nn {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h0 := Finset.prod_nonneg fun i hi => hf0 i (Finset.mem_insert_of_mem hi)
    have h1 := ih (fun i hi => hf0 i (Finset.mem_insert_of_mem hi)) (fun i hi => hf1 i (Finset.mem_insert_of_mem hi))
    nlinarith [hf0 a (Finset.mem_insert_self _ _), hf1 a (Finset.mem_insert_self _ _)]

lemma ph_inv_bd {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) {ω : ℂ} (hω : ‖ω‖ = 1) (d : ℕ)
    {α β γ : ℝ} (hv : vNorm α β ≤ 1 / 2) :
    1 ≤ ‖(((polyF x ω α β γ) ^ 2)⁻¹) ^ d‖ ∧
    ‖(((polyF x ω α β γ) ^ 2)⁻¹) ^ d‖ ≤ Real.exp (2 * (d : ℝ) * vNorm α β ^ 2) := by
  have hinv_exp2 : ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 2 → (1 - t)⁻¹ ≤ Real.exp (2 * t) := fun t ht0 ht1 =>
    calc (1 - t)⁻¹ ≤ 1 + 2 * t := (inv_le_iff_one_le_mul₀ (by linarith)).mpr (by nlinarith)
      _ ≤ Real.exp (2 * t) := by linarith [Real.add_one_le_exp (2 * t)]
  have hlo : 1 - vNorm α β ^ 2 ≤ ‖polyF x ω α β γ‖ ^ 2 := by
    have h1 : (Real.cos α * Real.cos β) ^ 2 ≤ ‖polyF x ω α β γ‖ ^ 2 := by
      rw [polyF_norm_sq x hx0 hx1 ω hω]
      linarith [sq_nonneg ((1 - 2 * x) * Real.cos α * Real.sin β -
        2 * Real.sqrt (x * (1 - x)) * Real.sin α * (ω.im * Real.cos γ - ω.re * Real.sin γ))]
    linarith [vNorm_sq_eq α β, h1]
  have hhi : ‖polyF x ω α β γ‖ ^ 2 ≤ 1 := by
    have := polyF_norm_le_one x hx0 hx1 ω hω α β γ
    nlinarith [norm_nonneg (polyF x ω α β γ)]
  have hpos : 0 < ‖polyF x ω α β γ‖ ^ 2 := by nlinarith [vNorm_nonneg α β, hv, hlo]
  have hnorm_eq : ‖(((polyF x ω α β γ) ^ 2)⁻¹) ^ d‖ = (‖polyF x ω α β γ‖ ^ 2)⁻¹ ^ d := by
    rw [norm_pow, norm_inv, norm_pow]
  rw [hnorm_eq]; constructor
  · exact one_le_pow₀ ((one_le_inv₀ hpos).mpr hhi)
  · have hb : (‖polyF x ω α β γ‖ ^ 2)⁻¹ ≤ Real.exp (2 * vNorm α β ^ 2) :=
      (inv_anti₀ (by nlinarith [vNorm_nonneg α β, hv]) hlo).trans
        (hinv_exp2 _ (sq_nonneg _) (by nlinarith [vNorm_nonneg α β, hv]))
    exact (pow_le_pow_left₀ (inv_nonneg.mpr hpos.le) hb d).trans_eq (by rw [← Real.exp_nat_mul]; congr 1; ring)

private lemma b2_decay_r2_fac {K d : ℕ} {c0 t : ℝ} (hc0 : 0 < c0) (hdk : d ≤ K)
    (ht_big : max 1 ((256 * ((K : ℝ) + 1) / c0) ^ 2) ≤ t) :
    (1 + 4 * t) ^ d ≤ Real.exp ((c0 / 4) * t) := by
  have ht_pos : 0 < t := lt_of_lt_of_le (by norm_num) ((le_max_left (1 : ℝ) _).trans ht_big)
  have hst : 256 * ((K : ℝ) + 1) / c0 ≤ Real.sqrt t := by
    have h2 := (le_max_right (1 : ℝ) _).trans ht_big
    exact (Real.sqrt_sq (by positivity)).symm.le.trans (Real.sqrt_le_sqrt h2)
  have hlog1 : Real.log (1 + 4 * t) ≤ 4 * Real.sqrt t := by
    have h1' : 1 + 4 * t ≤ (1 + 2 * Real.sqrt t) ^ 2 := by
      nlinarith only [Real.sq_sqrt ht_pos.le, Real.sqrt_nonneg t]
    have h2' : Real.log (1 + 2 * Real.sqrt t) ≤ 2 * Real.sqrt t := by
      linarith only [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 2 * Real.sqrt t)]
    have hl := Real.log_le_log (by positivity) h1'
    rw [Real.log_pow] at hl; push_cast at hl; linarith only [hl, h2']
  rw [← Real.exp_log (by positivity : 0 < (1 + 4 * t) ^ d), Real.log_pow]
  refine Real.exp_le_exp.mpr ?_
  have hdkr : (d : ℝ) ≤ K := Nat.cast_le.mpr hdk
  have hmul : (K : ℝ) * (4 * Real.sqrt t) ≤ (c0 / 4) * t := by
    have hsq := Real.sq_sqrt ht_pos.le
    have hm := mul_le_mul_of_nonneg_left hst (show 0 ≤ c0 / 64 by positivity)
    have hc : c0 / 64 * (256 * ((K : ℝ) + 1) / c0) = 4 * ((K : ℝ) + 1) := by field_simp [hc0.ne']; ring
    rw [hc] at hm
    have hm2 := mul_le_mul_of_nonneg_right hm (Real.sqrt_nonneg t)
    nlinarith only [hm2, hsq, Real.sqrt_nonneg t, hc0]
  nlinarith only [hlog1, hdkr, hmul, Real.log_nonneg (show (1 : ℝ) ≤ 1 + 4 * t by linarith only [ht_pos])]

private lemma b2_decay_r3_err {l m z K : ℕ} {c0 C0 Vn A1 δB v : ℝ}
    (hm1 : 1 ≤ m) (hzml : z * m ≤ l + 3) (hR_eq : R l = ((l + 3 : ℕ) : ℝ))
    (hV_eq : Vn = R l ^ 3) (hc0 : 0 < c0) (_hVp : 0 < Vn)
    (hv_nn : 0 ≤ v) (hv_lo : C0 / Real.sqrt Vn ≤ v)
    (hδB : δB = 2 * Real.pi * (m : ℝ) / R l)
    (hm3_big : 4 * (K : ℝ) + 4096 * (K : ℝ) / c0 + (16 / c0) * ((K : ℝ) * Real.log ((m : ℝ) ^ 3) + 1) ≤ (m : ℝ) ^ 3)
    (hR3_t1 : 2 * Real.pi * A1 ≤ (c0 / 1024) * (m : ℝ) ^ 2 * R l * (C0 / Real.sqrt Vn))
    (hR3_t2 : 2 * Real.pi * A1 * ((m : ℝ) / R l) ≤ c0 / 1024)
    (hA1_nn : 0 ≤ A1) (c : ℝ) (hc_le : c ≤ (z : ℝ) ^ 3) :
    let Erel := A1 * δB * (v + (m : ℝ) ^ 3 * v ^ 2)
    c * (2 * (K : ℝ) * v ^ 2 + Erel) ≤ (c0 / 2048 + c0 / 512) * Vn * v ^ 2 := by
  intro Erel
  have hRp : 0 < R l := R_pos l
  have hmp : (0 : ℝ) < m := by exact_mod_cast hm1
  have hδB_nn : 0 ≤ δB := by rw [hδB]; positivity
  have hErel_nn : 0 ≤ Erel := by dsimp [Erel]; positivity
  have hzm_r : (z : ℝ) * (m : ℝ) ≤ R l := by
    have hzm'' : ((z * m : ℕ) : ℝ) ≤ ((l + 3 : ℕ) : ℝ) := Nat.cast_le.mpr hzml
    rw [hR_eq]; exact_mod_cast hzm''
  have hz3m3 : (z : ℝ) ^ 3 * (m : ℝ) ^ 3 ≤ Vn := by
    rw [hV_eq]; have := pow_le_pow_left₀ (by positivity) hzm_r 3; rwa [mul_pow] at this
  have hE_tot : c * Erel ≤ (c0 / 512) * Vn * v ^ 2 := by
    have hz3_d : (z : ℝ) ^ 3 * δB ≤ 2 * Real.pi * R l ^ 2 / (m : ℝ) ^ 2 := by
      rw [hδB, mul_div_assoc', div_le_div_iff₀ hRp (sq_pos_of_pos hmp)]
      nlinarith only [hz3m3, hV_eq, Real.pi_pos]
    have hterm1 : (2 * Real.pi * R l ^ 2 / (m : ℝ) ^ 2) * A1 * v ≤ (c0 / 1024) * Vn * v ^ 2 := by
      rw [hV_eq]
      have h3 : 2 * Real.pi * A1 ≤ (c0 / 1024) * (m : ℝ) ^ 2 * R l * v :=
        hR3_t1.trans (mul_le_mul_of_nonneg_left hv_lo (by positivity))
      have h3v : (2 * Real.pi * A1) * v ≤ (c0 / 1024) * (m : ℝ) ^ 2 * R l * v ^ 2 := by
        have := mul_le_mul_of_nonneg_right h3 hv_nn; linarith only [this]
      rw [show (2 * Real.pi * R l ^ 2 / (m : ℝ) ^ 2) * A1 * v = (2 * Real.pi * A1 * v) * (R l ^ 2 / (m : ℝ) ^ 2) by ring]
      have h4 := mul_le_mul_of_nonneg_right h3v (show 0 ≤ R l ^ 2 / (m : ℝ) ^ 2 by positivity)
      refine h4.trans_eq ?_; field_simp [hmp.ne']
    have hterm2 : (2 * Real.pi * R l ^ 2 / (m : ℝ) ^ 2) * A1 * ((m : ℝ) ^ 3 * v ^ 2) ≤ (c0 / 1024) * Vn * v ^ 2 := by
      rw [hV_eq]
      have heq : (2 * Real.pi * R l ^ 2 / (m : ℝ) ^ 2) * A1 * ((m : ℝ) ^ 3 * v ^ 2) =
          (2 * Real.pi * A1 * ((m : ℝ) / R l)) * R l ^ 3 * v ^ 2 := by field_simp [hmp.ne', hRp.ne']
      rw [heq]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hR3_t2 (pow_nonneg hRp.le 3)) (sq_nonneg v)
    calc c * Erel ≤ (z : ℝ) ^ 3 * Erel := mul_le_mul_of_nonneg_right hc_le hErel_nn
      _ = ((z : ℝ) ^ 3 * δB) * A1 * (v + (m : ℝ) ^ 3 * v ^ 2) := by dsimp [Erel]; ring
      _ ≤ (2 * Real.pi * R l ^ 2 / (m : ℝ) ^ 2) * A1 * (v + (m : ℝ) ^ 3 * v ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hz3_d hA1_nn) (by positivity)
      _ = (2 * Real.pi * R l ^ 2 / (m : ℝ) ^ 2) * A1 * v +
          (2 * Real.pi * R l ^ 2 / (m : ℝ) ^ 2) * A1 * ((m : ℝ) ^ 3 * v ^ 2) := by ring
      _ ≤ _ := by linarith only [hterm1, hterm2]
  have hph_tot : c * (2 * (K : ℝ) * v ^ 2) ≤ (c0 / 2048) * Vn * v ^ 2 := by
    have h2K : 4096 * (K : ℝ) ≤ c0 * (m : ℝ) ^ 3 := by
      have hm := mul_le_mul_of_nonneg_left hm3_big hc0.le
      have hsimp : c0 * (4096 * (K : ℝ) / c0) = 4096 * (K : ℝ) := by field_simp [hc0.ne']
      have hnn1 : 0 ≤ 4 * (K : ℝ) := by positivity
      have hm1_r : (1 : ℝ) ≤ (m : ℝ) ^ 3 := by exact_mod_cast (Nat.one_le_pow 3 m hm1)
      have hln : 0 ≤ Real.log ((m : ℝ) ^ 3) := Real.log_nonneg hm1_r
      have hKn : 0 ≤ (K : ℝ) := Nat.cast_nonneg K
      have hnn2 : 0 ≤ (16 / c0) * ((K : ℝ) * Real.log ((m : ℝ) ^ 3) + 1) :=
        mul_nonneg (div_nonneg (by norm_num) hc0.le) (by nlinarith only [hKn, hln])
      nlinarith only [hm, hsimp, hnn1, hnn2, hc0]
    have hstep : (z : ℝ) ^ 3 * (2 * (K : ℝ)) ≤ (c0 / 2048) * Vn := by
      nlinarith only [mul_le_mul_of_nonneg_left h2K (pow_nonneg (Nat.cast_nonneg (α := ℝ) z) 3), hz3m3, hc0]
    have hm' := mul_le_mul_of_nonneg_right hstep (sq_nonneg v)
    have hcl := mul_le_mul_of_nonneg_right hc_le (show 0 ≤ 2 * (K : ℝ) * v ^ 2 by positivity)
    linarith only [hm', hcl]
  linarith only [hE_tot, hph_tot]

private lemma b2_decay_r3_split {α : Type*} [DecidableEq α] (T G : Finset α) (hsub : G ⊆ T)
    (F mB : α → ℝ) (hF0 : ∀ j, 0 ≤ F j) (hm0 : ∀ j, 0 ≤ mB j) (a E2 : ℝ)
    (hG : ∀ j ∈ G, F j ≤ Real.exp (-a + E2) * mB j)
    (hB : ∀ j ∈ T \ G, F j ≤ Real.exp E2 * mB j) :
    ∏ j ∈ T, F j ≤ Real.exp (-(G.card : ℝ) * a + (T.card : ℝ) * E2) * ∏ j ∈ T, mB j := by
  calc ∏ j ∈ T, F j
      = (∏ j ∈ G, F j) * ∏ j ∈ T \ G, F j := by rw [← Finset.prod_sdiff hsub, mul_comm]
    _ ≤ (∏ j ∈ G, (Real.exp (-a + E2) * mB j)) * ∏ j ∈ T \ G, (Real.exp E2 * mB j) :=
        mul_le_mul (prod_le_prod_nn G F _ (fun j _ => hF0 j) hG)
          (prod_le_prod_nn (T \ G) F _ (fun j _ => hF0 j) hB)
          (Finset.prod_nonneg fun j _ => hF0 j)
          (Finset.prod_nonneg fun j _ => mul_nonneg (Real.exp_pos _).le (hm0 j))
    _ = _ := by
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
          ← Real.exp_nat_mul, ← Real.exp_nat_mul]
        have hc_add : (G.card : ℝ) + ((T \ G).card : ℝ) = (T.card : ℝ) := by
          have h := congrArg (Nat.cast (R := ℝ)) (Finset.card_sdiff_add_card_eq_card hsub)
          rw [Nat.cast_add] at h; linarith only [h]
        calc _ = (Real.exp ((G.card : ℝ) * (-a + E2)) * Real.exp (((T \ G).card : ℝ) * E2)) *
                    ((∏ j ∈ T \ G, mB j) * ∏ j ∈ G, mB j) := by ring
          _ = _ := by
                rw [← Real.exp_add, Finset.prod_sdiff hsub]
                congr 2; linarith only [congrArg (· * E2) hc_add]

lemma b2_cube_F_bd {l m z K : ℕ} {x c0 δB : ℝ}
    (hzm : z * m ≤ l + 3) (hm1 : 1 ≤ m) (hc0 : 0 < c0) (hx_lo : c0 ≤ x) (hx_hi : x ≤ 1 / 2)
    (hδB_def : δB = 2 * Real.pi * (m : ℝ) / R l)
    {deg : ℕ} (hdk : deg ≤ K) (hk_fit : 2 * K + 1 ≤ m ^ 3)
    (j : Fin z × Fin z × Fin z)
    (φ : Finset (X (rectBox (fun _ => m))) → ℝ)
    (hsupp : ∀ S, S.card ≠ deg → φ S = 0)
    (htop : LpB (fun S => (φ S : ℂ)) = 0)
    (hm_pos : 0 < ∑ S, φ S ^ 2)
    (α β γ : ℝ) :
    let toX : X (rectBox (fun _ => m)) → X (torus l) := fun u t =>
      (((if t = 0 then j.1.val else if t = 1 then j.2.1.val else j.2.2.val) * m + (u t).val : ℕ) : ZMod (l + 3))
    let ωB : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((j.1.val * m : ℕ) : ℂ) / ((l + 3 : ℕ) : ℂ))
    let φR := actSiteAll (fun u => rotMat x (ωSite l (toX u))) (fun S => (φ S : ℂ))
    let F := cinnerB φR (actAllB (su2 α β γ) φR)
    let mB := ∑ S, φ S ^ 2
    let v := vNorm α β
    (‖F‖ ≤ mB) ∧
    (∀ Ma : ℝ, 0 ≤ Ma → (∀ u, ‖polyF x (ωSite l (toX u)) α β γ‖ ≤ Ma) →
      ‖F‖ ≤ ((m : ℝ) ^ 3) ^ deg * Ma ^ (m ^ 3 - 2 * deg) * mB) ∧
    (v ≤ 1 / 2 →
      ‖F‖ ≤ (∏ u, ‖polyF x (ωSite l (toX u)) α β γ‖) * (1 + 4 * (m : ℝ) ^ 3 * v ^ 2) ^ deg * mB ∧
      ‖F - (∏ u, polyF x (ωSite l (toX u)) α β γ) * (((polyF x ωB α β γ) ^ 2)⁻¹) ^ deg * (mB : ℂ)‖ ≤
        (∏ u, ‖polyF x (ωSite l (toX u)) α β γ‖) *
          (8 * (K : ℝ) * δB * (v + (K : ℝ) * (4 * (m : ℝ) ^ 3 * v ^ 2) *
            (1 + 4 * (m : ℝ) ^ 3 * v ^ 2) ^ K)) * mB) := by
  intro toX ωB φR F mB v
  have hRp : 0 < R l := R_pos l
  have hδB_nn : 0 ≤ δB := by rw [hδB_def]; positivity
  have hm_card : Fintype.card (X (rectBox (fun _ => m))) = m ^ 3 := by rw [card_X]; simp [V, rectBox]
  have hωB_n : ‖ωB‖ = 1 := by
    dsimp [ωB]
    rw [show 2 * Real.pi * Complex.I * ((j.1.val * m : ℕ) : ℂ) / ((l + 3 : ℕ) : ℂ) =
        Complex.I * ((2 * Real.pi * ((j.1.val * m : ℕ) : ℝ) / (l + 3 : ℝ) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_exp_I_mul_ofReal]
  have hω_dist : ∀ u : X (rectBox (fun _ => m)), ‖ωSite l (toX u) - ωB‖ ≤ δB := fun u => by
    let u0 : X (torus l) := toX (fun _ => ⟨0, hm1⟩)
    have hjm_lt : j.1.val * m + m ≤ l + 3 := by
      have h1 : (j.1.val + 1) * m ≤ z * m := Nat.mul_le_mul_right m j.1.isLt
      rw [Nat.add_mul, Nat.one_mul] at h1; omega
    have hlt2 : j.1.val * m < l + 3 := by omega
    have hu0 : (u 0).val < m := (u 0).isLt
    have hlt1 : j.1.val * m + (u 0).val < l + 3 := by omega
    have hbu : ωSite l u0 = ωB := by unfold ωSite ωB; dsimp [u0, toX]; simp only [ZMod.val_natCast_of_lt hlt2]
    rw [← hbu]; refine (ωSite_diff_le l (toX u) u0).trans ?_
    have hv1 : (toX u 0).val = j.1.val * m + (u 0).val := ZMod.val_natCast_of_lt hlt1
    have hv2 : (u0 0).val = j.1.val * m := by
      change ((j.1.val * m + 0 : ℕ) : ZMod (l + 3)).val = j.1.val * m
      rw [add_zero, ZMod.val_natCast_of_lt hlt2]
    rw [hv1, hv2, show ((j.1.val * m + (u 0).val : ℕ) : ℝ) - ((j.1.val * m : ℕ) : ℝ) = ((u 0).val : ℝ) by push_cast; ring,
      abs_of_nonneg (Nat.cast_nonneg _), hδB_def]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hu0.le) (by positivity)) hRp.le
  have hkd : 2 * deg + 1 ≤ Fintype.card (X (rectBox (fun _ => m))) := by rw [hm_card]; omega
  have hb := block_F_bounds (x := x) (by linarith only [hc0, hx_lo]) (by linarith only [hx_hi])
    (fun u => ωSite l (toX u)) (fun u => ωSite_norm l (toX u)) ωB hωB_n hω_dist hδB_nn hkd φ hsupp htop α β γ
  refine ⟨hb.1, fun Ma hMa hMbd => ?_, fun hv => ?_⟩
  · simpa [hm_card] using hb.2.1 Ma hMa hMbd
  · have h := hb.2.2 hv
    refine ⟨by simpa [hm_card] using h.1, h.2.trans ?_⟩
    rw [hm_card]; push_cast
    have hpr_nn : 0 ≤ ∏ u : X (rectBox (fun _ => m)), ‖polyF x (ωSite l (toX u)) α β γ‖ :=
      Finset.prod_nonneg fun _ _ => norm_nonneg _
    have hdkr : (deg : ℝ) ≤ K := Nat.cast_le.mpr hdk
    have hv_nn : 0 ≤ vNorm α β := vNorm_nonneg α β
    have hp_le' : (1 + 4 * (m : ℝ) ^ 3 * vNorm α β ^ 2) ^ deg ≤ (1 + 4 * (m : ℝ) ^ 3 * vNorm α β ^ 2) ^ K :=
      pow_le_pow_right₀ (by linarith only [show 0 ≤ 4 * (m : ℝ) ^ 3 * vNorm α β ^ 2 by positivity]) hdk
    have hterm1 : (deg : ℝ) * (4 * (m : ℝ) ^ 3 * vNorm α β ^ 2) * (1 + 4 * (m : ℝ) ^ 3 * vNorm α β ^ 2) ^ deg ≤
        (K : ℝ) * (4 * (m : ℝ) ^ 3 * vNorm α β ^ 2) * (1 + 4 * (m : ℝ) ^ 3 * vNorm α β ^ 2) ^ K :=
      mul_le_mul (mul_le_mul_of_nonneg_right hdkr (by positivity)) hp_le' (by positivity) (by positivity)
    have hterm2 : 8 * (deg : ℝ) * δB * (vNorm α β + (deg : ℝ) * (4 * (m : ℝ) ^ 3 * vNorm α β ^ 2) *
          (1 + 4 * (m : ℝ) ^ 3 * vNorm α β ^ 2) ^ deg) ≤
        8 * (K : ℝ) * δB * (vNorm α β + (K : ℝ) * (4 * (m : ℝ) ^ 3 * vNorm α β ^ 2) *
          (1 + 4 * (m : ℝ) ^ 3 * vNorm α β ^ 2) ^ K) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (by linarith only [hdkr]) hδB_nn)
        (by linarith only [hterm1])
        (add_nonneg hv_nn (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by positivity)) (by positivity)))
        (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hδB_nn)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hterm2 hpr_nn) hm_pos.le

private lemma b2_decay_r1_log {m K d : ℕ} {c0 : ℝ} (hm1 : 1 ≤ m) (hc0 : 0 < c0) (hdk : d ≤ K)
    (hm3_big : 4 * (K : ℝ) + 4096 * (K : ℝ) / c0 + (16 / c0) * ((K : ℝ) * Real.log ((m : ℝ) ^ 3) + 1) ≤ (m : ℝ) ^ 3) :
    ((m : ℝ) ^ 3) ^ d * (Real.exp (-(c0 / 8))) ^ (m ^ 3 - 2 * d) ≤ Real.exp (-(c0 / 16) * (m : ℝ) ^ 3) := by
  have hpow1 : ((m : ℝ) ^ 3) ^ d ≤ Real.exp ((K : ℝ) * Real.log ((m : ℝ) ^ 3)) := by
    have hm3_ge1 : (1 : ℝ) ≤ (m : ℝ) ^ 3 := by exact_mod_cast (Nat.one_le_pow 3 m hm1)
    have heq : ((m : ℝ) ^ 3) ^ d = Real.exp ((d : ℝ) * Real.log ((m : ℝ) ^ 3)) := by
      rw [Real.exp_nat_mul, Real.exp_log (by positivity : (0 : ℝ) < (m : ℝ) ^ 3)]
    rw [heq]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hdk) (Real.log_nonneg hm3_ge1))
  have hpow2 : (Real.exp (-(c0 / 8))) ^ (m ^ 3 - 2 * d) ≤ Real.exp (-(c0 / 8) * ((m : ℝ) ^ 3 - 2 * (K : ℝ))) := by
    rw [← Real.exp_nat_mul]; refine Real.exp_le_exp.mpr ?_
    have hle : (m : ℝ) ^ 3 - 2 * (K : ℝ) ≤ ((m ^ 3 - 2 * d : ℕ) : ℝ) := by
      by_cases hdj : 2 * d ≤ m ^ 3
      · have hdkr : (d : ℝ) ≤ K := Nat.cast_le.mpr hdk
        rw [Nat.cast_sub hdj]; push_cast; linarith only [hdkr]
      · have : (m : ℝ) ^ 3 - 2 * (K : ℝ) ≤ 0 := by
          have : (m ^ 3 : ℝ) < 2 * (d : ℝ) := by exact_mod_cast lt_of_not_ge hdj
          have hdkr : (d : ℝ) ≤ K := Nat.cast_le.mpr hdk
          linarith only [this, hdkr]
        exact this.trans (Nat.cast_nonneg _)
    nlinarith only [hc0, hle]
  calc _ ≤ Real.exp ((K : ℝ) * Real.log ((m : ℝ) ^ 3)) * Real.exp (-(c0 / 8) * ((m : ℝ) ^ 3 - 2 * (K : ℝ))) :=
          mul_le_mul hpow1 hpow2 (by positivity) (Real.exp_pos _).le
    _ = Real.exp ((K : ℝ) * Real.log ((m : ℝ) ^ 3) - (c0 / 8) * (m : ℝ) ^ 3 + (c0 / 4) * (K : ℝ)) := by
          rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (-(c0 / 16) * (m : ℝ) ^ 3) := by
          refine Real.exp_le_exp.mpr ?_
          have h1 := mul_le_mul_of_nonneg_left hm3_big (show 0 ≤ c0 / 16 by positivity)
          have hsimp : (c0 / 16) * (4 * (K : ℝ) + 4096 * (K : ℝ) / c0 + (16 / c0) * ((K : ℝ) * Real.log ((m : ℝ) ^ 3) + 1)) =
              (c0 / 4) * (K : ℝ) + 256 * (K : ℝ) + (K : ℝ) * Real.log ((m : ℝ) ^ 3) + 1 := by
            field_simp [hc0.ne']; ring
          rw [hsimp] at h1
          linarith only [h1, Nat.cast_nonneg (α := ℝ) K]

private lemma b2_decay_r3_ub {K d : ℕ} {c0 δB A1 C1 v m3 F pa ph mB : ℝ}
    (_hc0 : 0 ≤ c0) (hdk : d ≤ K) (hδB : 0 ≤ δB) (hv : 0 ≤ v) (hm3 : 0 ≤ m3) (hpa : 0 ≤ pa) (hmB : 0 ≤ mB)
    (ht_big : m3 * v ^ 2 < C1) (hC1_nn : 0 ≤ C1)
    (hA1 : A1 = 8 * (K : ℝ) * (1 + 4 * (K : ℝ) * (1 + 4 * C1) ^ K))
    (hph_lo : 1 ≤ ph) (hph_hi : ph ≤ Real.exp (2 * (d : ℝ) * v ^ 2))
    (hsub : F - pa * ph * mB ≤ pa * (8 * (K : ℝ) * δB * (v + (K : ℝ) * (4 * m3 * v ^ 2) * (1 + 4 * m3 * v ^ 2) ^ K)) * mB) :
    F ≤ pa * Real.exp (2 * (K : ℝ) * v ^ 2 + A1 * δB * (v + m3 * v ^ 2)) * mB := by
  set Erel := A1 * δB * (v + m3 * v ^ 2)
  have hErel_nn : 0 ≤ Erel := by dsimp [Erel]; rw [hA1]; positivity
  have hph_hi' : ph ≤ Real.exp (2 * (K : ℝ) * v ^ 2) :=
    hph_hi.trans (Real.exp_le_exp.mpr (by nlinarith only [Nat.cast_le (α := ℝ).mpr hdk, sq_nonneg v]))
  have herr_le : 8 * (K : ℝ) * δB * (v + (K : ℝ) * (4 * m3 * v ^ 2) * (1 + 4 * m3 * v ^ 2) ^ K) ≤ Erel := by
    dsimp [Erel]; rw [hA1]
    have hpK : (1 + 4 * m3 * v ^ 2) ^ K ≤ (1 + 4 * C1) ^ K :=
      pow_le_pow_left₀ (by positivity) (by linarith only [ht_big]) K
    have h1 : (K : ℝ) * (4 * m3 * v ^ 2) * (1 + 4 * m3 * v ^ 2) ^ K ≤ (K : ℝ) * (4 * m3 * v ^ 2) * (1 + 4 * C1) ^ K :=
      mul_le_mul_of_nonneg_left hpK (by positivity)
    have hfac : v + (K : ℝ) * (4 * m3 * v ^ 2) * (1 + 4 * m3 * v ^ 2) ^ K ≤
        (1 + 4 * (K : ℝ) * (1 + 4 * C1) ^ K) * (v + m3 * v ^ 2) := by
      have hc0' : 0 ≤ 4 * (K : ℝ) * (1 + 4 * C1) ^ K := by positivity
      have hm0' : 0 ≤ m3 * v ^ 2 := by positivity
      calc _ ≤ v + (4 * (K : ℝ) * (1 + 4 * C1) ^ K) * (m3 * v ^ 2) := by linarith only [h1]
        _ ≤ _ := by nlinarith only [hv, hc0', hm0']
    have := mul_le_mul_of_nonneg_left hfac (show 0 ≤ 8 * (K : ℝ) * δB by positivity)
    linarith only [this]
  have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left herr_le hpa) hmB
  have hstep1 : F ≤ pa * ph * (1 + Erel) * mB := by
    have hpaE : pa * Erel * mB ≤ pa * ph * Erel * mB :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by nlinarith only [hph_lo, hpa]) hErel_nn) hmB
    linarith only [hsub, h2, hpaE]
  calc F ≤ pa * ph * (1 + Erel) * mB := hstep1
    _ ≤ pa * Real.exp (2 * (K : ℝ) * v ^ 2) * Real.exp Erel * mB :=
        mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hph_hi' hpa)
          (by linarith only [Real.add_one_le_exp Erel]) (by linarith only [hErel_nn]) (by positivity)) hmB
    _ = pa * Real.exp (2 * (K : ℝ) * v ^ 2 + Erel) * mB := by rw [Real.exp_add]; ring

private lemma b2_decay_main {z m K : ℕ} {c0 cTail Vn A1 C1 δB v : ℝ}
    (hc0 : 0 < c0) (hVp : 0 < Vn) (hcTail : cTail = c0 / 2048) (hC1_ge1 : 1 ≤ C1)
    (hC1 : C1 = max 1 ((256 * ((K : ℝ) + 1) / c0) ^ 2))
    (hA1 : A1 = 8 * (K : ℝ) * (1 + 4 * (K : ℝ) * (1 + 4 * C1) ^ K))
    (hδB_nn : 0 ≤ δB) (hv_nn : 0 ≤ v) (hv_le1 : v ≤ 1) (hm1 : 1 ≤ m)
    (S Gcubes : Finset (Fin z × Fin z × Fin z)) (hsub : Gcubes ⊆ Finset.univ \ S)
    (hGc_vol : (if S.card = 0 then Vn / 128 else Vn / 160) ≤ (Gcubes.card : ℝ) * (m : ℝ) ^ 3)
    (F pa ph mB : Fin z × Fin z × Fin z → ℝ)
    (hF0 : ∀ j, 0 ≤ F j) (hpa0 : ∀ j, 0 ≤ pa j) (hpa1 : ∀ j, pa j ≤ 1) (hmB0 : ∀ j, 0 < mB j)
    (hF1 : ∀ j, F j ≤ mB j) (deg : Fin z × Fin z × Fin z → ℕ) (hdk : ∀ j, deg j ≤ K)
    (hm3_big : 4 * (K : ℝ) + 4096 * (K : ℝ) / c0 + (16 / c0) * ((K : ℝ) * Real.log ((m : ℝ) ^ 3) + 1) ≤ (m : ℝ) ^ 3)
    (hr1 : 1 / 2 ≤ v → ∀ j ∈ Gcubes, F j ≤ ((m : ℝ) ^ 3) ^ (deg j) * (Real.exp (-(c0 / 8))) ^ (m ^ 3 - 2 * deg j) * mB j)
    (hr2 : v ≤ 1 / 2 → ∀ j ∈ Gcubes, pa j ≤ Real.exp (-(c0 / 2) * (m : ℝ) ^ 3 * v ^ 2))
    (hr3a : v ≤ 1 / 2 → ∀ j, F j ≤ pa j * (1 + 4 * (m : ℝ) ^ 3 * v ^ 2) ^ (deg j) * mB j)
    (hr3b : v ≤ 1 / 2 → ∀ j, 1 ≤ ph j ∧ ph j ≤ Real.exp (2 * (deg j : ℝ) * v ^ 2) ∧
      F j - pa j * ph j * mB j ≤ pa j * (8 * (K : ℝ) * δB *
        (v + (K : ℝ) * (4 * (m : ℝ) ^ 3 * v ^ 2) * (1 + 4 * (m : ℝ) ^ 3 * v ^ 2) ^ K)) * mB j)
    (hr3e : ((Finset.univ \ S).card : ℝ) * (2 * (K : ℝ) * v ^ 2 + A1 * δB * (v + (m : ℝ) ^ 3 * v ^ 2)) ≤
      (c0 / 2048 + c0 / 512) * Vn * v ^ 2) :
    ∏ j ∈ Finset.univ \ S, F j ≤
      Real.exp (-(if S.card = 0 then cTail else cTail / 2) * Vn * v ^ 2) * ∏ j ∈ Finset.univ \ S, mB j := by
  have hcoeff_ge : (if S.card = 0 then cTail else cTail / 2) * Vn ≤
      (c0 / 16) * ((Gcubes.card : ℝ) * (m : ℝ) ^ 3) := by
    rw [hcTail]; by_cases h0 : S.card = 0
    · rw [ite_eq_left h0] at hGc_vol ⊢; nlinarith only [hGc_vol, hc0, hVp]
    · rw [ite_eq_right h0] at hGc_vol ⊢; nlinarith only [hGc_vol, hc0, hVp]
  have hsplit : ∀ γ0 : ℝ, (∀ j ∈ Gcubes, F j ≤ Real.exp (-γ0) * mB j) →
      ∏ j ∈ Finset.univ \ S, F j ≤ Real.exp (-(Gcubes.card : ℝ) * γ0) * ∏ j ∈ Finset.univ \ S, mB j := fun γ0 hgd => by
    calc ∏ j ∈ Finset.univ \ S, F j
        = (∏ j ∈ Gcubes, F j) * ∏ j ∈ (Finset.univ \ S) \ Gcubes, F j := by rw [← Finset.prod_sdiff hsub, mul_comm]
      _ ≤ (∏ j ∈ Gcubes, (Real.exp (-γ0) * mB j)) * ∏ j ∈ (Finset.univ \ S) \ Gcubes, mB j :=
          mul_le_mul (prod_le_prod_nn Gcubes F _ (fun j _ => hF0 j) hgd)
            (prod_le_prod_nn ((Finset.univ \ S) \ Gcubes) F mB (fun j _ => hF0 j) fun j _ => hF1 j)
            (Finset.prod_nonneg fun j _ => hF0 j)
            (Finset.prod_nonneg fun j _ => mul_nonneg (Real.exp_pos _).le (hmB0 j).le)
      _ = _ := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, ← Real.exp_nat_mul,
            mul_assoc, mul_comm (∏ x ∈ Gcubes, mB x), Finset.prod_sdiff hsub]
          congr 2; ring
  by_cases hv_big : 1 / 2 ≤ v
  · refine (hsplit ((c0 / 16) * (m : ℝ) ^ 3) fun j hj => by
      rw [← neg_mul]
      exact (hr1 hv_big j hj).trans (mul_le_mul_of_nonneg_right (b2_decay_r1_log hm1 hc0 (hdk j) hm3_big) (hmB0 j).le)).trans ?_
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Finset.prod_nonneg fun j _ => (hmB0 j).le)
    have hv1 : v ^ 2 ≤ 1 := by nlinarith only [hv_le1, hv_nn]
    have hpos : 0 ≤ (if S.card = 0 then cTail else cTail / 2) * Vn := by rw [hcTail]; split_ifs <;> positivity
    nlinarith only [hcoeff_ge, hv1, hpos]
  · push Not at hv_big
    have hv_le : v ≤ 1 / 2 := hv_big.le
    by_cases ht_big : C1 ≤ (m : ℝ) ^ 3 * v ^ 2
    · refine (hsplit ((c0 / 4) * (m : ℝ) ^ 3 * v ^ 2) fun j hj => by
        have hfac : (1 + 4 * ((m : ℝ) ^ 3 * v ^ 2)) ^ (deg j) ≤ Real.exp ((c0 / 4) * ((m : ℝ) ^ 3 * v ^ 2)) :=
          b2_decay_r2_fac hc0 (hdk j) (hC1 ▸ ht_big)
        calc F j ≤ pa j * (1 + 4 * ((m : ℝ) ^ 3 * v ^ 2)) ^ (deg j) * mB j := by
                simpa only [mul_assoc] using hr3a hv_le j
          _ ≤ Real.exp (-(c0 / 2) * (m : ℝ) ^ 3 * v ^ 2) * Real.exp ((c0 / 4) * ((m : ℝ) ^ 3 * v ^ 2)) * mB j :=
              mul_le_mul_of_nonneg_right (mul_le_mul (hr2 hv_le j hj) hfac (by positivity) (Real.exp_pos _).le) (hmB0 j).le
          _ = _ := by rw [← Real.exp_add]; congr 2; ring).trans ?_
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Finset.prod_nonneg fun j _ => (hmB0 j).le)
      have hmul := mul_le_mul_of_nonneg_right hcoeff_ge (sq_nonneg v)
      have hnn : 0 ≤ (c0 / 16) * ((Gcubes.card : ℝ) * (m : ℝ) ^ 3) * v ^ 2 := by positivity
      linarith only [hmul, hnn]
    · push Not at ht_big
      set Erel := A1 * δB * (v + (m : ℝ) ^ 3 * v ^ 2)
      set E2 := 2 * (K : ℝ) * v ^ 2 + Erel
      have hall : ∀ j, F j ≤ pa j * Real.exp E2 * mB j := fun j => by
        have ⟨hp1, hp2, hp3⟩ := hr3b hv_le j
        exact b2_decay_r3_ub hc0.le (hdk j) hδB_nn hv_nn (by positivity) (hpa0 j) (hmB0 j).le ht_big
          (by linarith only [hC1_ge1]) hA1 hp1 hp2 hp3
      have hpr := b2_decay_r3_split (Finset.univ \ S) Gcubes hsub F mB hF0 (fun j => (hmB0 j).le)
        ((c0 / 2) * (m : ℝ) ^ 3 * v ^ 2) E2
        (fun j hj => (hall j).trans (by
          calc pa j * Real.exp E2 * mB j
              ≤ Real.exp (-(c0 / 2) * (m : ℝ) ^ 3 * v ^ 2) * Real.exp E2 * mB j :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hr2 hv_le j hj) (Real.exp_pos E2).le) (hmB0 j).le
            _ = Real.exp (-((c0 / 2) * (m : ℝ) ^ 3 * v ^ 2) + E2) * mB j := by rw [← Real.exp_add]; congr 2; ring))
        (fun j _ => (hall j).trans (by
          have := mul_le_mul_of_nonneg_right (hpa1 j) (Real.exp_pos E2).le
          rw [one_mul] at this; exact mul_le_mul_of_nonneg_right this (hmB0 j).le))
      refine hpr.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Finset.prod_nonneg fun j _ => (hmB0 j).le))
      have hmain_c : (if S.card = 0 then c0 / 256 else c0 / 320) * Vn ≤ (c0 / 2) * ((Gcubes.card : ℝ) * (m : ℝ) ^ 3) := by
        by_cases h0 : S.card = 0
        · rw [ite_eq_left h0] at hGc_vol ⊢; nlinarith only [hGc_vol, hc0]
        · rw [ite_eq_right h0] at hGc_vol ⊢; nlinarith only [hGc_vol, hc0]
      rw [hcTail]; by_cases h0 : S.card = 0
      · rw [ite_eq_left h0] at hmain_c ⊢
        have hm := mul_le_mul_of_nonneg_right hmain_c (sq_nonneg v)
        linarith only [hm, hr3e, mul_nonneg (mul_nonneg hc0.le hVp.le) (sq_nonneg v)]
      · rw [ite_eq_right h0] at hmain_c ⊢
        have hm := mul_le_mul_of_nonneg_right hmain_c (sq_nonneg v)
        linarith only [hm, hr3e, mul_nonneg (mul_nonneg hc0.le hVp.le) (sq_nonneg v)]

theorem site_hopf_decay {l m z r : ℕ}
    (hzm : z * m + r = l + 3) (hm1 : 1 ≤ m) (hz64 : 64 ≤ z) (hrm : r ≤ m)
    (hstep : 2 * Real.pi * (m : ℝ) / (l + 3 : ℝ) ≤ 1 / 16)
    (hvol_half : (V (torus l) : ℝ) ≤ 2 * (z : ℝ) ^ 3 * (m : ℝ) ^ 3)
    {K : ℕ} (deg : Fin z × Fin z × Fin z → ℕ)
    (hdeg_le : ∀ j, deg j ≤ K)
    (hdeg_indep : ∀ j0 j1 j2, deg (j0, j1, j2) = deg (⟨0, by omega⟩, j1, j2))
    (hk_fit : 2 * K + 1 ≤ m ^ 3)
    {x c0 : ℝ} (hc0 : 0 < c0) (hx_lo : c0 ≤ x) (hx_hi : x ≤ 1 / 2)
    {p : ℕ} (h2p : 2 * p ≤ V (torus l))
    (hk_eq : ((V (torus l) - 2 * p : ℕ) : ℝ) = ((V (torus l) - 2 * ∑ j, deg j : ℕ) : ℝ) * (1 - 2 * x))
    (h2d_le : 2 * ∑ j, deg j ≤ V (torus l))
    (h2d_le_p : ∑ j, deg j ≤ p)
    {C0 εh : ℝ} (hεh : 0 < εh) (hεh1 : εh ≤ 1 / 4)
    (hC0_lo : 1000 / (c0 / 2048) ≤ C0)
    (hC0_log : 32 * Real.log (V (torus l) : ℝ) ≤ (c0 / 2048) * C0 ^ 2)
    -- Asymptotic smallness thresholds (all fixed constants in `c0, K, εh`, satisfied for large `l`):
    (hm3_big : 4 * (K : ℝ) + 4096 * (K : ℝ) / c0 + (16 / c0) * ((K : ℝ) * Real.log ((m : ℝ) ^ 3) + 1) ≤ (m : ℝ) ^ 3)
    (hC0_def : ∀ A1 C1 : ℝ,
      C1 = max 1 ((256 * ((K : ℝ) + 1) / c0) ^ 2) →
      A1 = 8 * (K : ℝ) * (1 + 4 * (K : ℝ) * (1 + 4 * C1) ^ K) →
      (z : ℝ) ^ 3 * A1 * (2 * Real.pi * (m : ℝ) / R l) *
        (C0 / Real.sqrt (V (torus l) : ℝ) + (m : ℝ) ^ 3 * (C0 / Real.sqrt (V (torus l) : ℝ)) ^ 2) ≤ εh / 8 ∧
      2 * Real.pi * A1 ≤ (c0 / 1024) * (m : ℝ) ^ 2 * R l * (C0 / Real.sqrt (V (torus l) : ℝ)) ∧
      2 * Real.pi * A1 * ((m : ℝ) / R l) ≤ c0 / 1024 ∧
      8 * (K : ℝ) * (z : ℝ) ^ 2 * (C0 / Real.sqrt (V (torus l) : ℝ)) ≤ εh / 16 ∧
      2 * (V (torus l) : ℝ) * (4 * C0 / Real.sqrt (V (torus l) : ℝ)) ^ 3 / 3 ≤ εh / 16 ∧
      C0 / Real.sqrt (V (torus l) : ℝ) ≤ εh / 16 ∧
      1 / (2 * Real.sqrt (V (torus l) : ℝ)) ≤ C0 / Real.sqrt (V (torus l) : ℝ) ∧
      (m : ℝ) ^ 3 * (C0 / Real.sqrt (V (torus l) : ℝ)) ^ 2 ≤ C1 ∧
      16 * (K : ℝ) * C0 ^ 2 / (m : ℝ) ^ 3 ≤ εh)
    (hV_big : (10 ^ 16 : ℝ) / c0 ^ 4 ≤ (V (torus l) : ℝ))
    (φ : ∀ j : Fin z × Fin z × Fin z, Finset (X (rectBox (fun _ => m))) → ℝ)
    (hsupp : ∀ j S, S.card ≠ deg j → φ j S = 0)
    (htop : ∀ j, LpB (fun S => (φ j S : ℂ)) = 0)
    (hmass_pos : ∀ j, 0 < ∑ S, φ j S ^ 2) :
    let toX : Fin z × Fin z × Fin z → X (rectBox (fun _ => m)) → X (torus l) :=
      fun ⟨j0, j1, j2⟩ u t =>
        (((if t = 0 then j0.val else if t = 1 then j1.val else j2.val) * m + (u t).val : ℕ) : ZMod (l + 3))
    let Rem := {y : X (torus l) // ∃ t : Fin 3, z * m ≤ (y t).val}
    let mB : Fin z × Fin z × Fin z → ℝ := fun j => ∑ S, φ j S ^ 2
    let mTot : ℝ := ∏ j, mB j
    let Fcube : Fin z × Fin z × Fin z → ℝ → ℝ → ℝ → ℂ := fun j α β γ =>
      let φR := actSiteAll (fun u => rotMat x (ωSite l (toX j u))) (fun S => (φ j S : ℂ))
      cinnerB φR (actAllB (su2 α β γ) φR)
    let Frem : ℝ → ℝ → ℝ → ℂ := fun α β γ => ∏ y : Rem, polyF x (ωSite l y.1) α β γ
    let Gall : ℝ → ℝ → ℝ → ℂ := fun α β γ =>
      (star (su2 α β γ 0 0)) ^ (V (torus l) - 2 * p) * (∏ j, Fcube j α β γ) * Frem α β γ
    let cTail : ℝ := c0 / 2048
    let dom := Set.Ioc (0 : ℝ) (Real.pi / 2) ×ˢ (Set.Ioc (-(Real.pi / 2)) (Real.pi / 2) ×ˢ Set.Ioc (0 : ℝ) (2 * Real.pi))
    let Bset : Set (ℝ × ℝ × ℝ) := {q | vNorm q.1 q.2.1 ≤ C0 / Real.sqrt (V (torus l) : ℝ)}
    (∀ (S : Finset (Fin z × Fin z × Fin z)), S.card ≤ 2 → ∀ (α β γ : ℝ),
      C0 / Real.sqrt (V (torus l) : ℝ) ≤ vNorm α β →
      (∏ j ∈ Finset.univ \ S, ‖Fcube j α β γ‖) ≤
      Real.exp (-(if S.card = 0 then cTail else cTail / 2) * (V (torus l) : ℝ) * vNorm α β ^ 2) *
        (∏ j ∈ Finset.univ \ S, mB j)) := by
  intro toX Rem mB mTot Fcube Frem Gall cTail dom Bset
  set C1 : ℝ := max 1 ((256 * ((K : ℝ) + 1) / c0) ^ 2)
  set A1 : ℝ := 8 * (K : ℝ) * (1 + 4 * (K : ℝ) * (1 + 4 * C1) ^ K)
  set δB : ℝ := 2 * Real.pi * (m : ℝ) / R l
  set Vn : ℝ := (V (torus l) : ℝ)
  have hVp : 0 < Vn := lt_of_lt_of_le (by positivity) hV_big
  have hRp : 0 < R l := R_pos l
  have hR_eq : R l = ((l + 3 : ℕ) : ℝ) := by unfold R; push_cast; ring
  have hδB_nn : 0 ≤ δB := by positivity
  have hC1_ge1 : 1 ≤ C1 := le_max_left _ _
  have hcTail_pos : 0 < cTail := by dsimp [cTail]; positivity
  have ⟨hη_sum_le, hR3_t1, hR3_t2, hlin_le, hcub_le, hC0_le4, hSin_le_C0, hm3_C1, hK_C0_le⟩ :=
    hC0_def A1 C1 rfl rfl
  have hph_bd : ∀ (ω : ℂ) (d : ℕ) (α β γ : ℝ), ‖ω‖ = 1 → vNorm α β ≤ 1 / 2 →
      1 ≤ ‖(((polyF x ω α β γ) ^ 2)⁻¹) ^ d‖ ∧
      ‖(((polyF x ω α β γ) ^ 2)⁻¹) ^ d‖ ≤ Real.exp (2 * (d : ℝ) * vNorm α β ^ 2) :=
    fun ω d α β γ hω hv => ph_inv_bd (by linarith) (by linarith) hω d hv
  have hm_card : ∀ j : Fin z × Fin z × Fin z, Fintype.card (X (rectBox (fun _ => m))) = m ^ 3 :=
    fun _ => by rw [card_X]; simp [V, rectBox]
  have hm_pos : ∀ j, 0 < mB j := hmass_pos
  have hmTot_pos : 0 < mTot := Finset.prod_pos fun j _ => hm_pos j
  -- Cube phase anchor `ωB j := exp(2π i j.1.val * m / (l + 3))` and `‖ω_u - ωB j‖ ≤ δB`.
  let ωB : Fin z × Fin z × Fin z → ℂ := fun j =>
    Complex.exp (2 * Real.pi * Complex.I * ((j.1.val * m : ℕ) : ℂ) / ((l + 3 : ℕ) : ℂ))
  have hωB_n : ∀ j, ‖ωB j‖ = 1 := fun j => by
    dsimp [ωB]
    rw [show 2 * Real.pi * Complex.I * ((j.1.val * m : ℕ) : ℂ) / ((l + 3 : ℕ) : ℂ) =
        Complex.I * ((2 * Real.pi * ((j.1.val * m : ℕ) : ℝ) / (l + 3 : ℝ) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_exp_I_mul_ofReal]
  have hF_bd : ∀ j α β γ,
      let v := vNorm α β
      (‖Fcube j α β γ‖ ≤ mB j) ∧
      (∀ Ma : ℝ, 0 ≤ Ma → (∀ u, ‖polyF x (ωSite l (toX j u)) α β γ‖ ≤ Ma) →
        ‖Fcube j α β γ‖ ≤ ((m : ℝ) ^ 3) ^ (deg j) * Ma ^ (m ^ 3 - 2 * deg j) * mB j) ∧
      (v ≤ 1 / 2 →
        ‖Fcube j α β γ‖ ≤ (∏ u, ‖polyF x (ωSite l (toX j u)) α β γ‖) * (1 + 4 * (m : ℝ) ^ 3 * v ^ 2) ^ (deg j) * mB j ∧
        ‖Fcube j α β γ - (∏ u, polyF x (ωSite l (toX j u)) α β γ) *
            (((polyF x (ωB j) α β γ) ^ 2)⁻¹) ^ (deg j) * (mB j : ℂ)‖ ≤
          (∏ u, ‖polyF x (ωSite l (toX j u)) α β γ‖) *
            (8 * (K : ℝ) * δB * (v + (K : ℝ) * (4 * (m : ℝ) ^ 3 * v ^ 2) *
              (1 + 4 * (m : ℝ) ^ 3 * v ^ 2) ^ K)) * mB j) := fun j α β γ =>
    b2_cube_F_bd (by omega) hm1 hc0 hx_lo hx_hi rfl (hdeg_le j) hk_fit j (φ j) (hsupp j) (htop j) (hm_pos j) α β γ
  have hFrem_le1 : ∀ α β γ, ‖Frem α β γ‖ ≤ 1 := fun α β γ => by
    dsimp [Frem]; rw [norm_prod]
    exact prod_le_one_nn Finset.univ _ (fun _ _ => norm_nonneg _) fun y _ =>
      polyF_norm_le_one x (by linarith only [hc0, hx_lo]) (by linarith only [hx_hi]) (ωSite l y.1) (ωSite_norm l y.1) α β γ
  -- General decay helper for ANY subset `T = Finset.univ \ S` with `S.card ≤ 2`!
  have hdecay_sub : ∀ (S : Finset (Fin z × Fin z × Fin z)), S.card ≤ 2 →
      ∀ (α β γ : ℝ), C0 / Real.sqrt Vn ≤ vNorm α β →
      (∏ j ∈ Finset.univ \ S, ‖Fcube j α β γ‖) ≤
      Real.exp (-(if S.card = 0 then cTail else cTail / 2) * Vn * vNorm α β ^ 2) *
        ∏ j ∈ Finset.univ \ S, mB j := by
    intro S hSc α β γ hv_lo
    set v := vNorm α β
    set good : Finset (Fin z) := Finset.univ.filter fun j0 : Fin z =>
      ∀ a0 : Fin m, |Real.sin (2 * Real.pi * ((j0.val * m + a0.val : ℕ) : ℝ) / (l + 3 : ℝ) - γ)| ≤ 1 / 4
    have hgood_card : z ≤ 64 * good.card := good_slabs_card hm1 hz64 hzm hstep hrm γ
    have hgood_def : ∀ (j0 : Fin z), j0 ∈ good → ∀ (j1 j2 : Fin z) (u : X (rectBox (fun _ => m))),
        c0 * v ^ 2 ≤ 1 - ‖polyF x (ωSite l (toX (j0, j1, j2) u)) α β γ‖ ^ 2 := fun j0 hj0 j1 j2 u =>
      (prod_cube_decay_ge hm1 hz64 hzm hrm hstep hvol_half hc0 hx_lo hx_hi α β γ).2 j0 hj0 j1 j2 u
    let Gcubes : Finset (Fin z × Fin z × Fin z) :=
      (Finset.univ \ S).filter fun j => j.1 ∈ good
    have hall_g : (Finset.univ.filter fun j : Fin z × Fin z × Fin z => j.1 ∈ good).card = good.card * z ^ 2 := by
      have : (Finset.univ.filter fun j : Fin z × Fin z × Fin z => j.1 ∈ good) =
          good ×ˢ (Finset.univ : Finset (Fin z × Fin z)) := by ext ⟨j0, j1, j2⟩; simp
      rw [this, Finset.card_product, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, sq]
    have hGc_ge : (z : ℝ) ^ 3 / 64 - 2 ≤ (Gcubes.card : ℝ) := by
      have hdiff : (Finset.univ.filter fun j : Fin z × Fin z × Fin z => j.1 ∈ good).card ≤ Gcubes.card + S.card := by
        calc _ ≤ (Gcubes ∪ S).card := Finset.card_le_card fun j hj => by
                by_cases hS : j ∈ S
                · exact Finset.mem_union_right _ hS
                · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hS⟩, (Finset.mem_filter.mp hj).2⟩)
          _ ≤ Gcubes.card + S.card := Finset.card_union_le _ _
      rw [hall_g] at hdiff
      have hgc_r : (z : ℝ) ≤ 64 * (good.card : ℝ) := by
        have h := Nat.cast_le (α := ℝ).mpr hgood_card; rw [Nat.cast_mul] at h; simpa using h
      have hS_r : (S.card : ℝ) ≤ 2 := by exact_mod_cast hSc
      have hdiff_r : (good.card : ℝ) * (z : ℝ) ^ 2 ≤ (Gcubes.card : ℝ) + (S.card : ℝ) := by
        have h := Nat.cast_le (α := ℝ).mpr hdiff; simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add] using h
      have h1 : (z : ℝ) ^ 3 / 64 ≤ (good.card : ℝ) * (z : ℝ) ^ 2 := by
        have := mul_le_mul_of_nonneg_right hgc_r (sq_nonneg (z : ℝ))
        linarith only [this, show (z : ℝ) * (z : ℝ) ^ 2 = (z : ℝ) ^ 3 by ring]
      linarith only [h1, hdiff_r, hS_r]
    have hGc_vol : (if S.card = 0 then Vn / 128 else Vn / 160) ≤ (Gcubes.card : ℝ) * (m : ℝ) ^ 3 := by
      have hz3m3 : (z : ℝ) ^ 3 * (m : ℝ) ^ 3 ≥ Vn / 2 := by linarith only [hvol_half]
      by_cases h0 : S.card = 0
      · rw [ite_eq_left h0]
        have hS0 : S = ∅ := Finset.card_eq_zero.mp h0
        have hg_eq : Gcubes.card = good.card * z ^ 2 := by
          dsimp [Gcubes]; rw [hS0, Finset.sdiff_empty, hall_g]
        have hg_r : (z : ℝ) ^ 3 / 64 ≤ (Gcubes.card : ℝ) := by
          rw [hg_eq]; push_cast
          have hgc_r : (z : ℝ) ≤ 64 * (good.card : ℝ) := by
            have h := Nat.cast_le (α := ℝ).mpr hgood_card; rw [Nat.cast_mul] at h; simpa using h
          have := mul_le_mul_of_nonneg_right hgc_r (sq_nonneg (z : ℝ))
          linarith only [this, show (z : ℝ) * (z : ℝ) ^ 2 = (z : ℝ) ^ 3 by ring]
        have hm := mul_le_mul_of_nonneg_right hg_r (pow_nonneg (Nat.cast_nonneg (α := ℝ) m) 3)
        linarith only [hm, hz3m3]
      · rw [ite_eq_right h0]
        have hz_ge : (4096 : ℝ) ≤ (z : ℝ) ^ 3 := by
          have hz64r : (64 : ℝ) ≤ z := by exact_mod_cast hz64
          have hsq : (64 : ℝ) ^ 2 ≤ (z : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) hz64r 2
          have hcb := mul_le_mul hz64r hsq (by norm_num) (by linarith only [hz64r])
          linarith only [hcb]
        have hg_r : (z : ℝ) ^ 3 / 80 ≤ (Gcubes.card : ℝ) := by linarith only [hGc_ge, hz_ge]
        have hm := mul_le_mul_of_nonneg_right hg_r (pow_nonneg (Nat.cast_nonneg (α := ℝ) m) 3)
        linarith only [hm, hz3m3]
    have hc_le : ((Finset.univ \ S).card : ℝ) ≤ (z : ℝ) ^ 3 := by
      have h1 : (Finset.univ \ S).card ≤ Fintype.card (Fin z × Fin z × Fin z) := Finset.card_le_univ _
      have h2 : Fintype.card (Fin z × Fin z × Fin z) = z ^ 3 := by simp [Fintype.card_prod, Fintype.card_fin, pow_succ]; ring
      rw [h2] at h1; exact_mod_cast h1
    have hr3e := b2_decay_r3_err (z := z) (C0 := C0) hm1 (by omega) hR_eq (Conjectures.EdgePublic.FerroSingleDeficitEntropy.V_eq_R_pow l) hc0 hVp
      (vNorm_nonneg α β) hv_lo rfl hm3_big hR3_t1 hR3_t2 (by dsimp [A1]; positivity) _ hc_le
    refine b2_decay_main hc0 hVp rfl hC1_ge1 rfl rfl hδB_nn (vNorm_nonneg α β) (vNorm_le_one α β) hm1
      S Gcubes (Finset.filter_subset _ _) hGc_vol
      (fun j => ‖Fcube j α β γ‖)
      (fun j => ∏ u, ‖polyF x (ωSite l (toX j u)) α β γ‖)
      (fun j => ‖(((polyF x (ωB j) α β γ) ^ 2)⁻¹) ^ (deg j)‖)
      mB (fun _ => norm_nonneg _) (fun _ => Finset.prod_nonneg fun _ _ => norm_nonneg _)
      (fun j => prod_le_one_nn Finset.univ _ (fun _ _ => norm_nonneg _) fun u _ =>
        polyF_norm_le_one x (by linarith only [hc0, hx_lo]) (by linarith only [hx_hi]) (ωSite l (toX j u)) (ωSite_norm l (toX j u)) α β γ)
      hm_pos (fun j => (hF_bd j α β γ).1) deg hdeg_le hm3_big
      (fun hv_big j hj => by
        have hjg : j.1 ∈ good := (Finset.mem_filter.mp hj).2
        refine (hF_bd j α β γ).2.1 (Real.exp (-(c0 / 8))) (Real.exp_pos _).le fun u => ?_
        have hd := hgood_def j.1 hjg j.2.1 j.2.2 u
        have hv2 : (1 / 4 : ℝ) ≤ v ^ 2 := by nlinarith only [hv_big]
        have hsq : ‖polyF x (ωSite l (toX j u)) α β γ‖ ^ 2 ≤ (Real.exp (-(c0 / 8))) ^ 2 := by
          calc _ ≤ 1 - c0 * v ^ 2 := by linarith only [hd]
            _ ≤ 1 - c0 / 4 := by nlinarith only [hc0, hv2]
            _ ≤ Real.exp (-(c0 / 4)) := by linarith only [Real.add_one_le_exp (-(c0 / 4))]
            _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
        nlinarith only [hsq, norm_nonneg (polyF x (ωSite l (toX j u)) α β γ), Real.exp_pos (-(c0 / 8))])
      (fun _ j hj => by
        have hjg : j.1 ∈ good := (Finset.mem_filter.mp hj).2
        have hsq : (∏ u : X (rectBox (fun _ => m)), ‖polyF x (ωSite l (toX j u)) α β γ‖) ^ 2 ≤
            (Real.exp (-(c0 / 2) * (m : ℝ) ^ 3 * v ^ 2)) ^ 2 := by
          rw [← Finset.prod_pow]
          calc _ ≤ ∏ _u : X (rectBox (fun _ => m)), Real.exp (-c0 * v ^ 2) :=
                prod_le_prod_nn Finset.univ _ _ (fun _ _ => sq_nonneg _) fun u _ => by
                  have hd := hgood_def j.1 hjg j.2.1 j.2.2 u
                  linarith only [hd, Real.add_one_le_exp (-c0 * v ^ 2)]
            _ = Real.exp (-(m ^ 3 : ℕ) * (c0 * v ^ 2)) := by
                rw [Finset.prod_const, Finset.card_univ, hm_card j, ← Real.exp_nat_mul]; congr 1; ring
            _ = _ := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        nlinarith only [hsq, Finset.prod_nonneg (s := Finset.univ) fun u _ => norm_nonneg (polyF x (ωSite l (toX j u)) α β γ),
          Real.exp_pos (-(c0 / 2) * (m : ℝ) ^ 3 * v ^ 2)])
      (fun hv_le j => ((hF_bd j α β γ).2.2 hv_le).1)
      (fun hv_le j => by
        have ⟨hp1, hp2⟩ := hph_bd (ωB j) (deg j) α β γ (hωB_n j) hv_le
        refine ⟨hp1, hp2, ?_⟩
        have hsub := norm_sub_norm_le (Fcube j α β γ)
          ((∏ u, polyF x (ωSite l (toX j u)) α β γ) * (((polyF x (ωB j) α β γ) ^ 2)⁻¹) ^ (deg j) * (mB j : ℂ))
        rw [norm_mul, norm_mul, norm_prod, Complex.norm_real, Real.norm_of_nonneg (hm_pos j).le] at hsub
        exact hsub.trans (((hF_bd j α β γ).2.2 hv_le).2))
      hr3e
  exact hdecay_sub

end LowerB2c

end FerroHelix

