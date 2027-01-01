import Conjectures.EdgePublic.FerroTrueOrbitDensity.Basic

noncomputable section
namespace FTOD

open Function Finset Real
open scoped Classical

variable {A : Type} [Fintype A]

def bonus (h : ℝ) (j : ℕ) : ℝ :=
  Real.log (Real.cosh (h * (j : ℝ) / 2)) / j

lemma bonus_nn (h : ℝ) (j : ℕ) : 0 ≤ bonus h j :=
  div_nonneg (Real.log_nonneg (Real.one_le_cosh _)) (Nat.cast_nonneg _)

theorem log_weight_eq (h : ℝ) (σ : Equiv.Perm A) :
    Real.log (weight h σ) - Real.log (weight 0 σ) =
      ∑ x, bonus h (minimalPeriod σ x) := by
  have hp (t : ℝ) (x : A) : 0 < 2 * Real.cosh (t * (minimalPeriod σ x : ℝ) / 2) :=
    mul_pos (by norm_num) (Real.cosh_pos _)
  unfold weight
  rw [Real.log_prod (fun x _ => (Real.rpow_pos_of_pos (hp h x) _).ne'),
      Real.log_prod (fun x _ => (Real.rpow_pos_of_pos (hp 0 x) _).ne'), ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [Real.log_rpow (hp h x), Real.log_rpow (hp 0 x)]
  rw [Real.log_mul (by norm_num) (Real.cosh_pos _).ne']
  simp only [zero_mul, zero_div, Real.cosh_zero, mul_one]
  unfold bonus
  ring

lemma bonus_upper {h : ℝ} (hh : 0 ≤ h) {j : ℕ} (hj : 0 < j) :
    bonus h j ≤ h / 2 := by
  have hj' : 0 < (j : ℝ) := by exact_mod_cast hj
  have hle : -(h * j / 2) ≤ h * j / 2 := neg_le_self (by positivity)
  have hu := Real.exp_le_exp.mpr hle
  apply (div_le_iff₀ hj').mpr
  rw [show h / 2 * j = h * j / 2 by ring]
  exact (Real.log_le_iff_le_exp (Real.cosh_pos _)).mpr (by rw [Real.cosh_eq]; linarith)

lemma bonus_lower (h : ℝ) {j k : ℕ} (hj : k < j) :
    h / 2 - Real.log 2 / ((k : ℝ) + 1) ≤ bonus h j := by
  have hj' : (k : ℝ) + 1 ≤ j := by exact_mod_cast hj
  have hp : 0 < (j : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have ha := Real.exp_pos (-(h * j / 2))
  have hl := Real.log_le_log (show 0 < Real.exp (h * j / 2) / 2 by positivity)
    (show Real.exp (h * j / 2) / 2 ≤ Real.cosh (h * j / 2) by rw [Real.cosh_eq]; linarith)
  rw [Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp] at hl
  calc
    _ ≤ h / 2 - Real.log 2 / (j : ℝ) := by
      gcongr
    _ ≤ _ := by
      apply (le_div_iff₀ hp).mpr
      rw [sub_mul, div_mul_cancel₀ _ hp.ne']
      linarith

theorem alive_lt {σ : Equiv.Perm A} {x : A} {k : ℕ} (h : Alive σ x k) :
    k < minimalPeriod σ x := by
  by_contra! hl
  apply h _ (per_pos σ x) hl
  rw [Equiv.Perm.coe_pow]
  exact isPeriodicPt_minimalPeriod σ x

end FTOD

end

noncomputable section
namespace FTOD

open Finset Real
open scoped Classical

variable {β h : ℝ}

lemma part_ge (l : ℕ) (hb : 0 < β) (h : ℝ) : part l β 0 ≤ part l β h := by
  unfold part total
  rw [FSM.tot_eq, FSM.tot_eq]
  refine sum_le_sum fun σ _ => mul_le_mul_of_nonneg_right ?_ (FSM.ww_nonneg _ (by positivity) _)
  apply (Real.log_le_log_iff (weight_pos 0 σ) (weight_pos h σ)).mp
  rw [← sub_nonneg, log_weight_eq]
  exact sum_nonneg fun _ _ => bonus_nn _ _

theorem part_pos (l : ℕ) (hb : 0 < β) (h : ℝ) : 0 < part l β h :=
  lt_of_lt_of_le (part_zero l hb) (part_ge l hb h)

theorem ratio_av (l : ℕ) (β h : ℝ) :
    av l β (fun σ => weight h σ / weight 0 σ) = part l β h / part l β 0 := by
  unfold av
  have he (σ : Equiv.Perm (X l)) : weight 0 σ * (weight h σ / weight 0 σ) = weight h σ := by
    field_simp [(weight_pos 0 σ).ne']
  simp only [he]
  rfl

theorem jensen (l : ℕ) (hb : 0 < β) (f : Equiv.Perm (X l) → ℝ)
    (hf : ∀ σ, 0 < f σ) : av l β (fun σ => Real.log (f σ)) ≤ Real.log (av l β f) := by
  rw [av_eq, av_eq]
  exact strictConcaveOn_log_Ioi.concaveOn.le_map_sum (p := f)
    (fun σ _ => mass_nonneg l hb σ) (mass_sum l hb) (fun σ _ => hf σ)

lemma log_ratio (l : ℕ) (hb : 0 < β) (h : ℝ) :
    Real.log (part l β h / part l β 0) =
      (press β h l - press β 0 l) * (V l : ℝ) := by
  have hp : (V l : ℝ) ≠ 0 := by unfold V; positivity
  rw [Real.log_div (part_pos l hb h).ne' (part_zero l hb).ne']
  unfold press
  rw [sub_sub_sub_cancel_right, sub_mul, div_mul_cancel₀ _ hp, div_mul_cancel₀ _ hp]

def quota (h : ℝ) (k : ℕ) := h / 2 - Real.log 2 / ((k : ℝ) + 1)

theorem bonus_point {A : Type} [Fintype A] (h : ℝ) (k : ℕ)
    (σ : Equiv.Perm A) (x : A) :
    quota h k * (if Alive σ x k then 1 else 0) ≤ bonus h (Function.minimalPeriod σ x) := by
  by_cases ha : Alive σ x k
  · rw [ite_eq_left ha, mul_one]
    exact bonus_lower h (alive_lt ha)
  · rw [ite_eq_right ha, mul_zero]
    exact bonus_nn _ _

theorem long_bound (l k : ℕ) (hb : 0 < β) (h : ℝ) :
    quota h k * longProb l β k ≤ press β h l - press β 0 l := by
  let f (x : X l) (σ : Equiv.Perm (X l)) := quota h k * (if Alive σ x k then 1 else 0)
  let g (σ : Equiv.Perm (X l)) := weight h σ / weight 0 σ
  have hh := jensen l hb g fun σ => div_pos (weight_pos _ _) (weight_pos _ _)
  have hi : ∀ σ, (∑ x, f x σ) ≤ Real.log (g σ) := by
    intro σ
    unfold g
    rw [Real.log_div (weight_pos _ _).ne' (weight_pos _ _).ne', log_weight_eq]
    exact sum_le_sum fun x _ => bonus_point h k σ x
  have ht := (av_mono hb hi).trans hh
  have he (x : X l) : av l β (f x) = quota h k * longProb l β k := by
    unfold f
    rw [av_mul, av_alive]
  change av l β (fun σ => ∑ x, f x σ) ≤ Real.log (av l β (fun σ => weight h σ / weight 0 σ)) at ht
  rw [av_sum l β univ f, ratio_av, log_ratio l hb] at ht
  simp only [he, sum_const, card_univ, volume_card, nsmul_eq_mul] at ht
  rw [mul_comm (V l : ℝ)] at ht
  exact le_of_mul_le_mul_right ht (show 0 < (V l : ℝ) by unfold V; positivity)

end FTOD

end

noncomputable section
namespace FTOD

open Finset Filter
open scoped Classical Topology

variable {β h m : ℝ}

theorem volume_pos (l : ℕ) : 0 < (V l : ℝ) := by unfold V; positivity

lemma bonus_max (l : ℕ) (hh : 0 ≤ h) (σ : Equiv.Perm (X l)) :
    weight h σ / weight 0 σ ≤ Real.exp (V l * (h / 2)) := by
  apply (Real.log_le_iff_le_exp (div_pos (weight_pos h σ) (weight_pos 0 σ))).mp
  rw [Real.log_div (weight_pos h σ).ne' (weight_pos 0 σ).ne', log_weight_eq]
  calc
    _ ≤ ∑ _x : X l, h / 2 := sum_le_sum fun x _ => bonus_upper hh (per_pos σ x)
    _ = _ := by rw [sum_const, card_univ, volume_card, nsmul_eq_mul]

theorem press_slope (l : ℕ) (hb : 0 < β) (hh : 0 < h) :
    0 ≤ press β h l - press β 0 l ∧ press β h l - press β 0 l ≤ h / 2 := by
  constructor
  · have h0 := Real.log_le_log (part_zero l hb) (part_ge l hb h)
    unfold press
    rw [sub_sub_sub_cancel_right]
    exact sub_nonneg.mpr (div_le_div_of_nonneg_right h0 (volume_pos l).le)
  · have h0 := av_mono hb (bonus_max l hh.le)
    rw [ratio_av, av_const l hb] at h0
    have hr := (Real.log_le_iff_le_exp (div_pos (part_pos l hb h) (part_zero l hb))).mpr h0
    rw [log_ratio l hb, mul_comm (V l : ℝ)] at hr
    exact le_of_mul_le_mul_right hr (volume_pos l)

theorem quota_lim (h : ℝ) : Tendsto (quota h) atTop (𝓝 (h / 2)) := by
  have hz : Tendsto (fun k : ℕ => Real.log 2 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  unfold quota
  simpa only [sub_zero] using hz.const_sub (h / 2)

def PressureLimit (β : ℝ) (P : ℝ → ℝ) :=
  ∀ h, Tendsto (press β h) atTop (𝓝 (P h))

def Slope (P : ℝ → ℝ) (m : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ d : ℝ, 0 < d ∧
    ∀ h : ℝ, 0 < h → h < d → |(P h - P 0) / h - m| < ε

theorem Slope.small {P : ℝ → ℝ} (hs : Slope P m) {ε : ℝ} (he : 0 < ε) :
    ∃ h : ℝ, 0 < h ∧ h < 1 ∧ |(P h - P 0) / h - m| < ε := by
  obtain ⟨d,hd,hs'⟩ := hs ε he
  obtain ⟨t,ht,h⟩ := exists_between (lt_min hd zero_lt_one)
  exact ⟨t, ht, (lt_min_iff.mp h).2, hs' t ht (lt_min_iff.mp h).1⟩

theorem mag_range (hb : 0 < β) (hm : Mag β m) : 0 ≤ m ∧ m ≤ 1/2 := by
  obtain ⟨P,hp,hs⟩ := hm
  have hx (ε : ℝ) (he : 0 < ε) : 0 < m + ε ∧ m - ε < 1/2 := by
    obtain ⟨t,ht,_,ha⟩ := Slope.small hs he
    have hlim := (hp t).sub (hp 0)
    have hu := le_of_tendsto' hlim (fun l => (press_slope l hb ht).2)
    have hd := ge_of_tendsto' hlim (fun l => (press_slope l hb ht).1)
    have h1 := div_nonneg hd ht.le
    have h2 : (P t - P 0)/t ≤ 1/2 := (div_le_iff₀ ht).mpr (by linarith)
    rcases abs_lt.mp ha with ⟨h₁,h₂⟩
    constructor <;> linarith
  constructor
  · by_contra! h
    linarith [(hx (-m) (neg_pos.mpr h)).1]
  · by_contra! h
    linarith [(hx (m-1/2) (by linarith)).2]

theorem cutoff_limit (hb : 0 < β) (hm : Mag β m)
    (p : ℕ → ℝ) (q : ℝ)
    (hfin : ∀ k : ℕ, Tendsto (fun l => longProb l β k) atTop (𝓝 (p k)))
    (hinf : Tendsto p atTop (𝓝 q)) : q ≤ 2*m := by
  obtain ⟨P,hp,hs⟩ := hm
  by_contra! h
  obtain ⟨t,ht,_,ha⟩ := Slope.small hs (show 0 < q/2-m by linarith)
  have hk (k : ℕ) : quota t k * p k ≤ P t - P 0 :=
    le_of_tendsto_of_tendsto' ((hfin k).const_mul _) ((hp t).sub (hp 0))
      (fun l => long_bound l k hb t)
  have hg := le_of_tendsto' ((quota_lim t).mul hinf) hk
  have hu := (abs_lt.mp ha).2
  have hf : (P t - P 0) / t < q/2 := by linarith
  linarith [(div_lt_iff₀ ht).mp hf]

end FTOD

end
