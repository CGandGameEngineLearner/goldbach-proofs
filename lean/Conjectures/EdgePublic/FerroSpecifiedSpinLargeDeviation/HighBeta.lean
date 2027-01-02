import Mathlib
import Conjectures.EdgePublic.FerroSpinGapUniformSectors
import Conjectures.EdgePublic.FerroThermalTraceUniformBound
import Conjectures.EdgePublic.FerroThermalPressureLimits.SpinDict

namespace Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation

open scoped Classical BigOperators

abbrev X (l : ℕ) := Fin 3 → ZMod (l + 3)
abbrev E (l : ℕ) := X l × Fin 3
abbrev V (l : ℕ) : ℕ := (l + 3) ^ 3

def tip {l : ℕ} (e : E l) : X l :=
  fun i : Fin 3 => e.1 i + if i = e.2 then 1 else 0

def net {l n : ℕ} (e : Fin n → E l) : Equiv.Perm (X l) :=
  (List.finRange n).foldl (fun (a : Equiv.Perm (X l)) i => a.trans (Equiv.swap (e i).1 (tip (e i)))) 1

noncomputable def len {l : ℕ} (σ : Equiv.Perm (X l)) (x : X l) : ℕ :=
  ((List.range (V l + 1)).filter (fun j => decide (0 < j ∧ (σ ^ j) x = x))).headD 0

noncomputable def wt {l : ℕ} (h : ℝ) (σ : Equiv.Perm (X l)) : ℝ :=
  ∏ x, (2 * Real.cosh (h * (len σ x : ℝ) / 2)) ^ ((1 : ℝ) / len σ x)

noncomputable def tot (l : ℕ) (β : ℝ) (f : Equiv.Perm (X l) → ℝ) : ℝ :=
  ∑' n : ℕ, (β / 2) ^ n / (n.factorial : ℝ) * (∑ e : Fin n → E l, f (net e))

def R (l : ℕ) : ℝ := (l : ℝ) + 3

noncomputable def gap (l : ℕ) : ℝ := 1 - Real.cos (2 * Real.pi / R l)

noncomputable def bg (l : ℕ) (t : ℝ) (f : Equiv.Perm (X l) → ℝ) : ℝ :=
  Real.exp (-3 * (V l : ℝ) * t / 2) * tot l t f

noncomputable def Z (l : ℕ) (t : ℝ) : ℝ := bg l t (wt 0)

noncomputable def fix {l : ℕ} (p : ℕ) (σ : Equiv.Perm (X l)) : ℝ :=
  (((Finset.univ.powersetCard p).filter (fun A : Finset (X l) => A.image σ = A)).card : ℝ)

noncomputable def W (l : ℕ) (t : ℝ) (p : ℕ) : ℝ :=
  bg l t (fix p) - (if p = 0 then 0 else bg l t (fix (p - 1)))

noncomputable def pr (l : ℕ) (t : ℝ) (p : ℕ) : ℝ :=
  ((V l : ℝ) - 2 * p + 1) * W l t p / Z l t

lemma V_eq_gap (l : ℕ) : V l = FerroSpinGap.V l := rfl

lemma V_eq_trace (l : ℕ) : V l = FerroThermalTraceUniformBound.ferroV l := rfl

lemma R_eq_gap (l : ℕ) : R l = FerroSpinGap.R l := rfl

lemma gap_eq_gap (l : ℕ) : gap l = FerroSpinGap.gap l := rfl

lemma tip_eq_gap {l : ℕ} (e : E l) : tip e = FerroSpinGap.tip e := by
  ext i
  unfold tip FerroSpinGap.tip
  split_ifs <;> rfl

lemma net_eq_gap {l n : ℕ} (e : Fin n → E l) : net e = FerroSpinGap.net e := by
  unfold net FerroSpinGap.net
  simp only [tip_eq_gap]

lemma bg_eq_gap (l : ℕ) (t : ℝ) (f : Equiv.Perm (X l) → ℝ) :
    bg l t f = FerroSpinGap.bg l t f := by
  unfold bg FerroSpinGap.bg tot FerroSpinGap.tot
  simp only [net_eq_gap]

lemma fix_eq_gap {l : ℕ} (p : ℕ) (σ : Equiv.Perm (X l)) :
    fix p σ = FerroSpinGap.fix p σ := by
  unfold fix FerroSpinGap.fix
  congr 1

lemma bg_fix_eq_gap (l : ℕ) (t : ℝ) (p : ℕ) :
    bg l t (fix p) = FerroSpinGap.bg l t (FerroSpinGap.fix p) := by
  rw [bg_eq_gap]
  have hfix : fix (l := l) p = FerroSpinGap.fix p := funext (fix_eq_gap p)
  rw [hfix]

lemma W_eq_gap (l : ℕ) (t : ℝ) (p : ℕ) : W l t p = FerroSpinGap.W l t p := by
  unfold W FerroSpinGap.W
  rw [bg_fix_eq_gap]
  split_ifs
  · rfl
  · rw [bg_fix_eq_gap]

lemma tip_eq_trace {l : ℕ} (e : E l) :
    tip e = FerroThermalTraceUniformBound.ferroTip e := by
  ext i
  unfold tip FerroThermalTraceUniformBound.ferroTip
  split_ifs <;> rfl

lemma net_eq_trace {l n : ℕ} (e : Fin n → E l) :
    net e = FerroThermalTraceUniformBound.ferroNet e := by
  unfold net FerroThermalTraceUniformBound.ferroNet
  simp only [tip_eq_trace]

lemma bg_eq_trace (l : ℕ) (t : ℝ) (f : Equiv.Perm (X l) → ℝ) :
    bg l t f = FerroThermalTraceUniformBound.ferroBg l t f := by
  unfold bg FerroThermalTraceUniformBound.ferroBg tot FerroThermalTraceUniformBound.ferroTot
  simp only [net_eq_trace]
  rfl

lemma len_eq_trace {l : ℕ} (σ : Equiv.Perm (X l)) (x : X l) :
    len σ x = FerroThermalTraceUniformBound.ferroLen σ x := by
  unfold len FerroThermalTraceUniformBound.ferroLen
  apply congr_arg (fun L : List ℕ => L.headD 0)
  apply congr_arg (fun p => (List.range (V l + 1)).filter p)
  funext j
  by_cases h : 0 < j ∧ (σ ^ j) x = x <;> simp [h]

lemma wt_eq_trace {l : ℕ} (h : ℝ) (σ : Equiv.Perm (X l)) :
    wt h σ = FerroThermalTraceUniformBound.ferroWt h σ := by
  unfold wt FerroThermalTraceUniformBound.ferroWt
  simp only [len_eq_trace]

lemma Z_eq_trace (l : ℕ) (t : ℝ) :
    Z l t = FerroThermalTraceUniformBound.ferroZ l t := by
  unfold Z FerroThermalTraceUniformBound.ferroZ
  rw [bg_eq_trace]
  have hwt : wt (l := l) 0 = FerroThermalTraceUniformBound.ferroWt 0 := funext (wt_eq_trace 0)
  rw [hwt]

lemma fix_eq_press {l : ℕ} (p : ℕ) (σ : Equiv.Perm (X l)) :
    fix p σ = FerroThermalPressureLimits.ferroFix p σ := by
  unfold fix FerroThermalPressureLimits.ferroFix
  congr 1

lemma W_eq_press (l : ℕ) (t : ℝ) (p : ℕ) :
    W l t p = FerroThermalPressureLimits.ferroW l t p := by
  unfold W FerroThermalPressureLimits.ferroW
  have hfix : ∀ q, fix (l := l) q = FerroThermalPressureLimits.ferroFix q :=
    fun q => funext (fix_eq_press q)
  rw [bg_eq_trace, hfix]
  split_ifs
  · rfl
  · rw [bg_eq_trace, hfix]

lemma R_ge_three (l : ℕ) : 3 ≤ R l := by
  unfold R
  linarith [Nat.cast_nonneg (α := ℝ) l]

lemma R_pos (l : ℕ) : 0 < R l := by
  linarith [R_ge_three l]

lemma V_eq_R_pow (l : ℕ) : (V l : ℝ) = R l ^ 3 := by
  unfold V R
  push_cast
  ring

lemma V_real_pos (l : ℕ) : (0 : ℝ) < V l := by
  rw [V_eq_R_pow]
  exact pow_pos (R_pos l) 3

lemma W_ge_exp_neg_E₀ (l : ℕ) (t : ℝ) {p : ℕ} (hp : 2 * p ≤ V l) :
    Real.exp (-t * FerroSpinGap.E₀ l p) ≤ W l t p := by
  rw [W_eq_gap, FerroSpinGap.W_eq_sum_kEval l p hp t]
  rcases FerroSpinGap.exists_kEval_eq_E₀ (FerroSpinGap.kDim_pos hp) with ⟨i₀, hi₀⟩
  rw [← hi₀]
  exact Finset.single_le_sum (fun i _ => (Real.exp_pos _).le) (Finset.mem_univ i₀)

lemma W_pos (l : ℕ) (t : ℝ) {p : ℕ} (hp : 2 * p ≤ V l) : 0 < W l t p :=
  lt_of_lt_of_le (Real.exp_pos _) (W_ge_exp_neg_E₀ l t hp)

lemma Z_pos (l : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 < Z l t := by
  rw [Z_eq_trace]
  have h1 := FerroThermalTraceUniformBound.ferroZ_ge_ground_mult l ht
  have h2 : (0 : ℝ) < (V l : ℝ) + 1 := by linarith [V_real_pos l]
  linarith

lemma pr_pos (l : ℕ) {t : ℝ} (ht : 0 ≤ t) {p : ℕ} (hp : 2 * p ≤ V l) : 0 < pr l t p := by
  unfold pr
  have h2p : (2 * p : ℝ) ≤ V l := by exact_mod_cast hp
  have hmult : (0 : ℝ) < (V l : ℝ) - 2 * p + 1 := by linarith
  exact div_pos (mul_pos hmult (W_pos l t hp)) (Z_pos l ht)

lemma W_le_exp_mul_W (l : ℕ) {t θ : ℝ} (ht : 0 ≤ t) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    {p : ℕ} (hp : 2 * p ≤ V l) :
    W l t p ≤ Real.exp (-θ * t * FerroSpinGap.E₀ l p) * W l ((1 - θ) * t) p := by
  rw [W_eq_gap, W_eq_gap, FerroSpinGap.W_eq_sum_kEval l p hp t,
    FerroSpinGap.W_eq_sum_kEval l p hp ((1 - θ) * t), Finset.mul_sum]
  have hpos := FerroSpinGap.kDim_pos hp
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hE := FerroSpinGap.E₀_le_kEval hpos i
  have hmul : θ * t * FerroSpinGap.E₀ l p ≤ θ * t * FerroSpinGap.kEval l p i :=
    mul_le_mul_of_nonneg_left hE (mul_nonneg hθ0 ht)
  have hring : -θ * t * FerroSpinGap.E₀ l p + -((1 - θ) * t) * FerroSpinGap.kEval l p i -
      (-t * FerroSpinGap.kEval l p i) =
      θ * t * FerroSpinGap.kEval l p i - θ * t * FerroSpinGap.E₀ l p := by ring
  linarith

lemma mult_mul_W_le_Z (l : ℕ) (t : ℝ) {p : ℕ} (hp : 2 * p ≤ V l) :
    ((V l : ℝ) - 2 * p + 1) * W l t p ≤ Z l t := by
  rw [Z_eq_trace, FerroThermalPressureLimits.ferroZ_eq_sum_ferroW, W_eq_press]
  have hp_mem : p ∈ Finset.range (V l / 2 + 1) := Finset.mem_range.mpr (by omega)
  refine Finset.single_le_sum
    (f := fun q : ℕ => ((V l : ℝ) - 2 * (q : ℝ) + 1) * FerroThermalPressureLimits.ferroW l t q) ?_ hp_mem
  intro q hq
  have hq_le : q ≤ V l / 2 := Nat.le_of_lt_succ (Finset.mem_range.mp hq)
  have h2q : (2 * q : ℝ) ≤ V l := by exact_mod_cast (by omega : 2 * q ≤ V l)
  exact mul_nonneg (by linarith) (FerroThermalPressureLimits.ferroW_nonneg l t hq_le)

lemma pr_le_exp_theta_E₀ (l : ℕ) {t θ : ℝ} (ht : 0 < t) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (ht1 : 1 ≤ (1 - θ) * t) {p : ℕ} (hp : 2 * p ≤ V l) :
    pr l t p ≤ Real.exp (-θ * t * FerroSpinGap.E₀ l p +
      FerroThermalTraceUniformBound.ferroC * (V l : ℝ) * ((1 - θ) * t) ^ (-(3 : ℝ) / 2)) := by
  unfold pr
  have h2p : (2 * p : ℝ) ≤ V l := by exact_mod_cast hp
  have hmult_nn : (0 : ℝ) ≤ (V l : ℝ) - 2 * p + 1 := by linarith
  have hW_le := W_le_exp_mul_W l ht.le hθ0 hθ1.le hp
  have hnum1 : ((V l : ℝ) - 2 * p + 1) * W l t p ≤
      Real.exp (-θ * t * FerroSpinGap.E₀ l p) *
        (((V l : ℝ) - 2 * p + 1) * W l ((1 - θ) * t) p) :=
    (mul_le_mul_of_nonneg_left hW_le hmult_nn).trans_eq (by ring)
  have hnum2 : ((V l : ℝ) - 2 * p + 1) * W l ((1 - θ) * t) p ≤ Z l ((1 - θ) * t) :=
    mult_mul_W_le_Z l ((1 - θ) * t) hp
  have hZ_hi : Z l ((1 - θ) * t) ≤ ((V l : ℝ) + 1) *
      Real.exp (FerroThermalTraceUniformBound.ferroC * (V l : ℝ) * ((1 - θ) * t) ^ (-(3 : ℝ) / 2)) := by
    rw [Z_eq_trace]
    exact FerroThermalTraceUniformBound.ferroZ_le_uniform_bound l ht1
  have hZ_lo : (V l : ℝ) + 1 ≤ Z l t := by
    rw [Z_eq_trace]
    exact FerroThermalTraceUniformBound.ferroZ_ge_ground_mult l ht.le
  have hV1_pos : (0 : ℝ) < (V l : ℝ) + 1 := by linarith [V_real_pos l]
  have hZ_pos : 0 < Z l t := lt_of_lt_of_le hV1_pos hZ_lo
  have hnum_le : ((V l : ℝ) - 2 * p + 1) * W l t p ≤
      Real.exp (-θ * t * FerroSpinGap.E₀ l p) *
        (((V l : ℝ) + 1) *
          Real.exp (FerroThermalTraceUniformBound.ferroC * (V l : ℝ) * ((1 - θ) * t) ^ (-(3 : ℝ) / 2))) :=
    hnum1.trans (mul_le_mul_of_nonneg_left (hnum2.trans hZ_hi) (Real.exp_pos _).le)
  have hdiv1 : ((V l : ℝ) - 2 * p + 1) * W l t p / Z l t ≤
      Real.exp (-θ * t * FerroSpinGap.E₀ l p) *
        (((V l : ℝ) + 1) *
          Real.exp (FerroThermalTraceUniformBound.ferroC * (V l : ℝ) * ((1 - θ) * t) ^ (-(3 : ℝ) / 2))) /
        Z l t :=
    div_le_div_of_nonneg_right hnum_le hZ_pos.le
  have hdiv2 : Real.exp (-θ * t * FerroSpinGap.E₀ l p) *
        (((V l : ℝ) + 1) *
          Real.exp (FerroThermalTraceUniformBound.ferroC * (V l : ℝ) * ((1 - θ) * t) ^ (-(3 : ℝ) / 2))) /
        Z l t ≤
      Real.exp (-θ * t * FerroSpinGap.E₀ l p) *
        (((V l : ℝ) + 1) *
          Real.exp (FerroThermalTraceUniformBound.ferroC * (V l : ℝ) * ((1 - θ) * t) ^ (-(3 : ℝ) / 2))) /
        ((V l : ℝ) + 1) :=
    div_le_div_of_nonneg_left (by positivity) hV1_pos hZ_lo
  refine (hdiv1.trans hdiv2).trans_eq ?_
  rw [show Real.exp (-θ * t * FerroSpinGap.E₀ l p) *
        (((V l : ℝ) + 1) *
          Real.exp (FerroThermalTraceUniformBound.ferroC * (V l : ℝ) * ((1 - θ) * t) ^ (-(3 : ℝ) / 2))) =
      ((V l : ℝ) + 1) *
        (Real.exp (-θ * t * FerroSpinGap.E₀ l p) *
          Real.exp (FerroThermalTraceUniformBound.ferroC * (V l : ℝ) * ((1 - θ) * t) ^ (-(3 : ℝ) / 2))) by ring,
    mul_div_cancel_left₀ _ hV1_pos.ne', ← Real.exp_add]

lemma pr_ge_exp_neg_E₀ (l : ℕ) {t : ℝ} (ht : 1 ≤ t) {p : ℕ} (hp : 2 * p ≤ V l) :
    Real.exp (-t * FerroSpinGap.E₀ l p -
      FerroThermalTraceUniformBound.ferroC * (V l : ℝ) * t ^ (-(3 : ℝ) / 2)) /
      ((V l : ℝ) + 1) ≤ pr l t p := by
  unfold pr
  have ht0 : 0 ≤ t := by linarith
  have h2p : (2 * p : ℝ) ≤ V l := by exact_mod_cast hp
  have hmult_ge1 : (1 : ℝ) ≤ (V l : ℝ) - 2 * p + 1 := by linarith
  have hW_ge := W_ge_exp_neg_E₀ l t hp
  have hnum : Real.exp (-t * FerroSpinGap.E₀ l p) ≤ ((V l : ℝ) - 2 * p + 1) * W l t p := by
    calc Real.exp (-t * FerroSpinGap.E₀ l p)
        = 1 * Real.exp (-t * FerroSpinGap.E₀ l p) := (one_mul _).symm
      _ ≤ ((V l : ℝ) - 2 * p + 1) * Real.exp (-t * FerroSpinGap.E₀ l p) :=
          mul_le_mul_of_nonneg_right hmult_ge1 (Real.exp_pos _).le
      _ ≤ ((V l : ℝ) - 2 * p + 1) * W l t p :=
          mul_le_mul_of_nonneg_left hW_ge (by linarith)
  have hZ_hi : Z l t ≤ ((V l : ℝ) + 1) *
      Real.exp (FerroThermalTraceUniformBound.ferroC * (V l : ℝ) * t ^ (-(3 : ℝ) / 2)) := by
    rw [Z_eq_trace]
    exact FerroThermalTraceUniformBound.ferroZ_le_uniform_bound l ht
  have hZ_pos : 0 < Z l t := Z_pos l ht0
  have heq : Real.exp (-t * FerroSpinGap.E₀ l p -
        FerroThermalTraceUniformBound.ferroC * (V l : ℝ) * t ^ (-(3 : ℝ) / 2)) /
        ((V l : ℝ) + 1) =
      Real.exp (-t * FerroSpinGap.E₀ l p) /
        (((V l : ℝ) + 1) *
          Real.exp (FerroThermalTraceUniformBound.ferroC * (V l : ℝ) * t ^ (-(3 : ℝ) / 2))) := by
    rw [Real.exp_sub, div_div, mul_comm (Real.exp _) ((V l : ℝ) + 1)]
  rw [heq]
  have h1 : Real.exp (-t * FerroSpinGap.E₀ l p) /
        (((V l : ℝ) + 1) *
          Real.exp (FerroThermalTraceUniformBound.ferroC * (V l : ℝ) * t ^ (-(3 : ℝ) / 2))) ≤
      Real.exp (-t * FerroSpinGap.E₀ l p) / Z l t :=
    div_le_div_of_nonneg_left (Real.exp_pos _).le hZ_pos hZ_hi
  have h2 : Real.exp (-t * FerroSpinGap.E₀ l p) / Z l t ≤
      ((V l : ℝ) - 2 * p + 1) * W l t p / Z l t :=
    div_le_div_of_nonneg_right hnum hZ_pos.le
  exact h1.trans h2

lemma W_zero (l : ℕ) (t : ℝ) : W l t 0 = 1 := by
  rw [W_eq_press]
  exact FerroThermalPressureLimits.ferroW_zero l t

lemma E₀_zero (l : ℕ) : FerroSpinGap.E₀ l 0 = 0 := by
  have h1 := FerroSpinGap.E₀_tendsto l 0 (Nat.zero_le _)
  have hfun : (fun t : ℝ => -Real.log (FerroSpinGap.W l t 0) / t) = fun _ => 0 := by
    funext t
    rw [← W_eq_gap, W_zero, Real.log_one, neg_zero, zero_div]
  rw [hfun] at h1
  exact tendsto_nhds_unique h1 tendsto_const_nhds

lemma E₀_nonneg (l p : ℕ) : 0 ≤ FerroSpinGap.E₀ l p := by
  by_cases h : 0 < FerroSpinGap.kDim l p
  · rcases FerroSpinGap.exists_kEval_eq_E₀ h with ⟨i, hi⟩
    rw [← hi]
    exact FerroSpinGap.kEval_nonneg l p i
  · unfold FerroSpinGap.E₀
    rw [dif_neg h]

lemma tendsto_R_atTop : Filter.Tendsto R Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro b
  refine Filter.eventually_atTop.mpr ⟨Nat.ceil b, fun l hl => ?_⟩
  unfold R
  have hle : (Nat.ceil b : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  linarith [Nat.le_ceil b]

lemma gap_asymptotic :
    Filter.Tendsto (fun l : ℕ => R l ^ 2 * gap l) Filter.atTop (nhds (2 * Real.pi ^ 2)) := by
  have hy_zero : Filter.Tendsto (fun l : ℕ => Real.pi / R l) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_R_atTop
  have hlo_tendsto : Filter.Tendsto (fun l : ℕ => 1 - (Real.pi / R l) ^ 2 / 6) Filter.atTop (nhds 1) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub ((hy_zero.pow 2).div_const 6)
    simpa using h1
  have hsin_div : Filter.Tendsto (fun l : ℕ => Real.sin (Real.pi / R l) / (Real.pi / R l)) Filter.atTop (nhds 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo_tendsto tendsto_const_nhds ?_ ?_
    · intro l
      have hy : 0 < Real.pi / R l := div_pos Real.pi_pos (R_pos l)
      have hgt := Real.sin_gt_sub_cube hy
      rw [le_div_iff₀ hy]
      have hring : (1 - (Real.pi / R l) ^ 2 / 6) * (Real.pi / R l) =
          Real.pi / R l - (Real.pi / R l) ^ 3 / 6 := by ring
      linarith
    · intro l
      have hy : 0 < Real.pi / R l := div_pos Real.pi_pos (R_pos l)
      rw [div_le_one hy]
      exact Real.sin_le hy.le
  have hmul : Filter.Tendsto
      (fun l : ℕ => 2 * Real.pi ^ 2 * (Real.sin (Real.pi / R l) / (Real.pi / R l)) ^ 2)
      Filter.atTop (nhds (2 * Real.pi ^ 2)) := by
    have h1 := (tendsto_const_nhds (x := 2 * Real.pi ^ 2)).mul (hsin_div.pow 2)
    simpa using h1
  refine hmul.congr fun l => ?_
  have hgap : gap l = 2 * Real.sin (Real.pi / R l) ^ 2 := by
    unfold gap
    have h2 : 2 * Real.pi / R l = 2 * (Real.pi / R l) := by ring
    rw [h2]
    linarith [Real.cos_two_mul (Real.pi / R l), Real.sin_sq_add_cos_sq (Real.pi / R l)]
  have hpi2 : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
  rw [hgap, div_pow, div_pow, div_div_eq_mul_div,
    show 2 * Real.pi ^ 2 * (Real.sin (Real.pi / R l) ^ 2 * R l ^ 2 / Real.pi ^ 2) =
      R l ^ 2 * (2 * Real.sin (Real.pi / R l) ^ 2) * (Real.pi ^ 2 / Real.pi ^ 2) by ring,
    div_self hpi2, mul_one]

lemma E₀_div_R_uniform {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ l ≥ N, ∀ p : ℕ, 2 * p ≤ V l →
      let r : ℝ := 1 - 2 * (p : ℝ) / (V l : ℝ)
      |FerroSpinGap.E₀ l p / R l - Real.pi ^ 2 / 2 * (1 - r ^ 2)| ≤ η := by
  obtain ⟨L₁, hL₁⟩ := FerroSpinGap.final_asymptotic (η / 12) (by positivity)
  obtain ⟨L₂, hL₂⟩ := Metric.tendsto_atTop.mp gap_asymptotic (min (2 * η) 1) (lt_min (by positivity) one_pos)
  refine ⟨max L₁ L₂, fun l hl p hp => ?_⟩
  dsimp only
  set r : ℝ := 1 - 2 * (p : ℝ) / (V l : ℝ)
  by_cases hp0 : p = 0
  · subst hp0
    have hr1 : r = 1 := by dsimp only [r]; simp
    rw [E₀_zero, hr1]
    norm_num
    exact hη.le
  · have hp1 : 1 ≤ p := Nat.pos_of_ne_zero hp0
    have hR_pos : 0 < R l := R_pos l
    have hV_pos : (0 : ℝ) < V l := V_real_pos l
    have hgap_pos : 0 < gap l := by rw [gap_eq_gap]; exact FerroSpinGap.gap_pos l
    have hr_id : 1 - r ^ 2 = 4 * ((p : ℝ) / (V l : ℝ)) * (1 - (p : ℝ) / (V l : ℝ)) := by
      dsimp only [r]; ring
    have h2p_real : 2 * (p : ℝ) ≤ (V l : ℝ) := by exact_mod_cast hp
    have hpV_nn : 0 ≤ (p : ℝ) / (V l : ℝ) := div_nonneg (Nat.cast_nonneg p) hV_pos.le
    have hpV_le : (p : ℝ) / (V l : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ hV_pos]; linarith
    have h1mr2_nn : 0 ≤ 1 - r ^ 2 := by
      rw [hr_id]
      exact mul_nonneg (mul_nonneg (by norm_num) hpV_nn) (by linarith)
    have h1mr2_le1 : 1 - r ^ 2 ≤ 1 := by linarith [sq_nonneg r]
    set D : ℝ := gap l * (p : ℝ) * (1 - (p : ℝ) / (V l : ℝ))
    have hD_pos : 0 < D := by
      have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp1
      exact mul_pos (mul_pos hgap_pos hp_pos) (by linarith)
    have hD_div_R : D / R l = (R l ^ 2 * gap l) / 4 * (1 - r ^ 2) := by
      dsimp only [D]
      rw [hr_id]
      have hV3 : (V l : ℝ) = R l ^ 2 * R l := by rw [V_eq_R_pow]; ring
      have hR2 : R l ^ 2 ≠ 0 := pow_ne_zero 2 hR_pos.ne'
      have h1 : (R l ^ 2 * gap l) / 4 * (4 * ((p : ℝ) / (V l : ℝ)) * (1 - (p : ℝ) / (V l : ℝ))) =
          (R l ^ 2 * (gap l * (p : ℝ) * (1 - (p : ℝ) / (V l : ℝ)))) / (V l : ℝ) := by ring
      rw [h1, hV3, mul_div_mul_left _ _ hR2]
    have hE_diff : |FerroSpinGap.E₀ l p / R l - D / R l| ≤ (η / 12) * (D / R l) := by
      have hstep := hL₁ l (le_trans (le_max_left _ _) hl) p hp1 hp
      rw [← gap_eq_gap, ← V_eq_gap] at hstep
      have hmul := mul_le_mul_of_nonneg_right hstep (div_nonneg hD_pos.le hR_pos.le)
      have hDne : D ≠ 0 := hD_pos.ne'
      have hrewrite : |FerroSpinGap.E₀ l p / D - 1| * (D / R l) = |FerroSpinGap.E₀ l p / R l - D / R l| := by
        calc |FerroSpinGap.E₀ l p / D - 1| * (D / R l)
            = |FerroSpinGap.E₀ l p / D - 1| * |D / R l| := by
                rw [abs_of_pos (div_pos hD_pos hR_pos)]
          _ = |(FerroSpinGap.E₀ l p / D - 1) * (D / R l)| := (abs_mul _ _).symm
          _ = |FerroSpinGap.E₀ l p / R l - D / R l| := by
                congr 1
                rw [sub_mul, one_mul, div_mul_div_comm, mul_comm (FerroSpinGap.E₀ l p) D, mul_div_mul_left _ _ hDne]
      rwa [hrewrite] at hmul
    have hgap_err : |R l ^ 2 * gap l - 2 * Real.pi ^ 2| < min (2 * η) 1 := by
      simpa [Real.dist_eq] using hL₂ l (le_trans (le_max_right _ _) hl)
    have hgap_err1 : |R l ^ 2 * gap l - 2 * Real.pi ^ 2| ≤ 2 * η :=
      (lt_of_lt_of_le hgap_err (min_le_left _ _)).le
    have hgap_err2 : |R l ^ 2 * gap l - 2 * Real.pi ^ 2| ≤ 1 :=
      (lt_of_lt_of_le hgap_err (min_le_right _ _)).le
    have hpi2 : Real.pi ^ 2 < 10 := by
      have h1 := Real.pi_lt_d2
      have h2 := Real.pi_pos
      nlinarith
    have hD_div_R_le6 : D / R l ≤ 6 := by
      rw [hD_div_R]
      have hR2gap_le : R l ^ 2 * gap l / 4 ≤ 6 := by linarith [(abs_le.mp hgap_err2).2]
      calc (R l ^ 2 * gap l) / 4 * (1 - r ^ 2)
          ≤ 6 * 1 := mul_le_mul hR2gap_le h1mr2_le1 h1mr2_nn (by norm_num)
        _ = 6 := by norm_num
    have hE_bd : (η / 12) * (D / R l) ≤ η / 2 := by
      calc (η / 12) * (D / R l)
          ≤ (η / 12) * 6 := mul_le_mul_of_nonneg_left hD_div_R_le6 (by positivity)
        _ = η / 2 := by ring
    have hD_err : |D / R l - Real.pi ^ 2 / 2 * (1 - r ^ 2)| ≤ η / 2 := by
      rw [hD_div_R, show (R l ^ 2 * gap l) / 4 * (1 - r ^ 2) - Real.pi ^ 2 / 2 * (1 - r ^ 2) =
          ((R l ^ 2 * gap l - 2 * Real.pi ^ 2) / 4) * (1 - r ^ 2) by ring,
        abs_mul, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), abs_of_nonneg h1mr2_nn]
      calc |R l ^ 2 * gap l - 2 * Real.pi ^ 2| / 4 * (1 - r ^ 2)
          ≤ (2 * η) / 4 * 1 := mul_le_mul (div_le_div_of_nonneg_right hgap_err1 (by norm_num))
              h1mr2_le1 h1mr2_nn (by positivity)
        _ = η / 2 := by ring
    calc |FerroSpinGap.E₀ l p / R l - Real.pi ^ 2 / 2 * (1 - r ^ 2)|
        ≤ |FerroSpinGap.E₀ l p / R l - D / R l| + |D / R l - Real.pi ^ 2 / 2 * (1 - r ^ 2)| :=
          abs_sub_le _ _ _
      _ ≤ η / 2 + η / 2 := by linarith [hE_diff, hD_err, hE_bd]
      _ = η := by ring

lemma log_V_add_one_le (l : ℕ) :
    Real.log ((V l : ℝ) + 1) ≤ 8 * Real.sqrt (R l) := by
  have hR3 : 3 ≤ R l := R_ge_three l
  have hRpos : 0 < R l := R_pos l
  have hV1_pos : (0 : ℝ) < (V l : ℝ) + 1 := by linarith [V_real_pos l]
  have hV1_le : (V l : ℝ) + 1 ≤ R l ^ 4 := by
    rw [V_eq_R_pow]
    have hR3_ge1 : 1 ≤ R l ^ 3 := one_le_pow₀ (by linarith)
    have h1 : R l ^ 3 + 1 ≤ 2 * R l ^ 3 := by linarith
    have h2 : 2 * R l ^ 3 ≤ R l * R l ^ 3 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h3 : R l * R l ^ 3 = R l ^ 4 := by ring
    linarith
  have hlog1 : Real.log ((V l : ℝ) + 1) ≤ 4 * Real.log (R l) := by
    calc Real.log ((V l : ℝ) + 1)
        ≤ Real.log (R l ^ 4) := Real.log_le_log hV1_pos hV1_le
      _ = 4 * Real.log (R l) := by rw [Real.log_pow]; norm_num
  have hlog2 : Real.log (R l) ≤ 2 * Real.sqrt (R l) := by
    have hsq : Real.sqrt (R l) ^ 2 = R l := Real.sq_sqrt hRpos.le
    have hsqrt_pos : 0 < Real.sqrt (R l) := Real.sqrt_pos.mpr hRpos
    have hsub := Real.log_le_sub_one_of_pos hsqrt_pos
    calc Real.log (R l)
        = Real.log (Real.sqrt (R l) ^ 2) := by rw [hsq]
      _ = 2 * Real.log (Real.sqrt (R l)) := by rw [Real.log_pow]; norm_num
      _ ≤ 2 * (Real.sqrt (R l) - 1) := by linarith
      _ ≤ 2 * Real.sqrt (R l) := by linarith
  linarith

lemma R_sq_mul_rpow_le (l : ℕ) {M t : ℝ} (hM : 1 ≤ M) (ht : M * R l ^ ((4 : ℝ) / 5) ≤ t) :
    R l ^ 2 * t ^ (-(5 : ℝ) / 2) ≤ M⁻¹ := by
  have hRpos : 0 < R l := R_pos l
  have hMpos : 0 < M := by linarith
  have hR45_pos : 0 < R l ^ ((4 : ℝ) / 5) := Real.rpow_pos_of_pos hRpos _
  have hMR_pos : 0 < M * R l ^ ((4 : ℝ) / 5) := mul_pos hMpos hR45_pos
  have ht_pos : 0 < t := lt_of_lt_of_le hMR_pos ht
  have hpow : M ^ ((5 : ℝ) / 2) * R l ^ 2 ≤ t ^ ((5 : ℝ) / 2) := by
    have h1 := Real.rpow_le_rpow hMR_pos.le ht (by norm_num : (0 : ℝ) ≤ (5 : ℝ) / 2)
    rw [Real.mul_rpow hMpos.le hR45_pos.le, ← Real.rpow_mul hRpos.le,
      show ((4 : ℝ) / 5) * ((5 : ℝ) / 2) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h1
    exact h1
  have hM52_pos : 0 < M ^ ((5 : ℝ) / 2) := Real.rpow_pos_of_pos hMpos _
  have hR2_pos : 0 < R l ^ 2 := pow_pos hRpos 2
  have hstep1 : R l ^ 2 * t ^ (-(5 : ℝ) / 2) ≤ (M ^ ((5 : ℝ) / 2))⁻¹ := by
    rw [show -(5 : ℝ) / 2 = -((5 : ℝ) / 2) by ring, Real.rpow_neg ht_pos.le, ← div_eq_mul_inv]
    calc R l ^ 2 / t ^ ((5 : ℝ) / 2)
        ≤ R l ^ 2 / (M ^ ((5 : ℝ) / 2) * R l ^ 2) :=
          div_le_div_of_nonneg_left hR2_pos.le (mul_pos hM52_pos hR2_pos) hpow
      _ = (M ^ ((5 : ℝ) / 2))⁻¹ := by
          rw [show R l ^ 2 / (M ^ ((5 : ℝ) / 2) * R l ^ 2) =
              (1 * R l ^ 2) / (M ^ ((5 : ℝ) / 2) * R l ^ 2) by ring,
            mul_div_mul_right _ _ hR2_pos.ne', one_div]
  have hM_le : M ≤ M ^ ((5 : ℝ) / 2) := by
    have h1 := Real.rpow_le_rpow_of_exponent_le hM (by norm_num : (1 : ℝ) ≤ (5 : ℝ) / 2)
    rwa [Real.rpow_one] at h1
  exact hstep1.trans (inv_anti₀ hMpos hM_le)

theorem high_beta_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ (M : ℝ) (N : ℕ), 0 < M ∧ ∀ l ≥ N, ∀ t : ℝ, M * (R l) ^ ((4 : ℝ) / 5) ≤ t →
      ∀ p : ℕ, 2 * p ≤ V l →
        let r : ℝ := 1 - 2 * (p : ℝ) / (V l : ℝ)
        |-Real.log (pr l t p) / (t * R l) - Real.pi ^ 2 / 2 * (1 - r ^ 2)| ≤ ε := by
  let C : ℝ := FerroThermalTraceUniformBound.ferroC
  have hC : 0 < C := FerroThermalTraceUniformBound.ferroC_pos
  let δ : ℝ := min (1 / 2) (ε / 24)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_eps : δ ≤ ε / 24 := min_le_right _ _
  let θ : ℝ := 1 - δ
  have hθ0 : 0 ≤ θ := by dsimp only [θ]; linarith
  have hθ1 : θ < 1 := by dsimp only [θ]; linarith
  have h1mθ : 1 - θ = δ := by dsimp only [θ]; ring
  have hδ_rpow_ge1 : 1 ≤ δ ^ (-(3 : ℝ) / 2) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ_pos (by linarith) (by norm_num)
  let M : ℝ := max (1 / δ) (4 * C * δ ^ (-(3 : ℝ) / 2) / ε + 1)
  have hM_ge_inv : 1 / δ ≤ M := le_max_left _ _
  have hM_ge_C : 4 * C * δ ^ (-(3 : ℝ) / 2) / ε + 1 ≤ M := le_max_right _ _
  have hM_ge1 : 1 ≤ M := by
    have h1 : (1 : ℝ) ≤ 1 / δ := by rw [le_div_iff₀ hδ_pos]; linarith
    exact le_trans h1 hM_ge_inv
  have hM_pos : 0 < M := by linarith
  obtain ⟨N₁, hN₁⟩ := E₀_div_R_uniform (η := min (ε / 4) 1) (lt_min (by positivity) one_pos)
  let N₂ : ℕ := Nat.ceil ((32 / ε) ^ 2)
  refine ⟨M, max N₁ N₂, hM_pos, fun l hl t ht p hp => ?_⟩
  dsimp only
  set r : ℝ := 1 - 2 * (p : ℝ) / (V l : ℝ)
  set A : ℝ := Real.pi ^ 2 / 2 * (1 - r ^ 2)
  have hR3 : 3 ≤ R l := R_ge_three l
  have hRpos : 0 < R l := R_pos l
  have hR45_ge1 : 1 ≤ R l ^ ((4 : ℝ) / 5) := Real.one_le_rpow (by linarith) (by norm_num)
  have ht_ge_M : M ≤ t := by
    calc M = M * 1 := (mul_one M).symm
      _ ≤ M * R l ^ ((4 : ℝ) / 5) := mul_le_mul_of_nonneg_left hR45_ge1 hM_pos.le
      _ ≤ t := ht
  have ht_ge1 : 1 ≤ t := le_trans hM_ge1 ht_ge_M
  have ht_pos : 0 < t := by linarith
  have hδt_ge1 : 1 ≤ (1 - θ) * t := by
    rw [h1mθ]
    have h1 : 1 / δ ≤ t := le_trans hM_ge_inv ht_ge_M
    have h2 := mul_le_mul_of_nonneg_left h1 hδ_pos.le
    rw [one_div, mul_inv_cancel₀ hδ_pos.ne'] at h2
    exact h2
  have hE_asymp := hN₁ l (le_trans (le_max_left _ _) hl) p hp
  have hE_err : |FerroSpinGap.E₀ l p / R l - A| ≤ ε / 4 :=
    hE_asymp.trans (min_le_left _ _)
  have hE_err1 : |FerroSpinGap.E₀ l p / R l - A| ≤ 1 :=
    hE_asymp.trans (min_le_right _ _)
  have hA_le5 : A ≤ 5 := by
    have hpi2 : Real.pi ^ 2 < 10 := by
      have h1 := Real.pi_lt_d2
      have h2 := Real.pi_pos
      nlinarith
    have h1mr2_le1 : 1 - r ^ 2 ≤ 1 := by linarith [sq_nonneg r]
    dsimp only [A]
    have hmul := mul_le_mul_of_nonneg_left h1mr2_le1 (by positivity : (0 : ℝ) ≤ Real.pi ^ 2 / 2)
    linarith
  have hE_le6 : FerroSpinGap.E₀ l p / R l ≤ 6 := by
    linarith [(abs_le.mp hE_err1).2, hA_le5]
  have hE_nn : 0 ≤ FerroSpinGap.E₀ l p / R l := div_nonneg (E₀_nonneg l p) hRpos.le
  have hR2t52 : R l ^ 2 * t ^ (-(5 : ℝ) / 2) ≤ M⁻¹ := R_sq_mul_rpow_le l hM_ge1 ht
  have hC_err_δ : C * δ ^ (-(3 : ℝ) / 2) * (R l ^ 2 * t ^ (-(5 : ℝ) / 2)) ≤ ε / 4 := by
    have hCδ_pos : 0 < C * δ ^ (-(3 : ℝ) / 2) := mul_pos hC (Real.rpow_pos_of_pos hδ_pos _)
    have hM_bound : 4 * C * δ ^ (-(3 : ℝ) / 2) / ε ≤ M := by linarith
    have hinv : C * δ ^ (-(3 : ℝ) / 2) * M⁻¹ ≤ ε / 4 := by
      rw [← div_eq_mul_inv, div_le_iff₀ hM_pos]
      have h1 : 4 * C * δ ^ (-(3 : ℝ) / 2) ≤ M * ε := (div_le_iff₀ hε).mp hM_bound
      linarith
    exact (mul_le_mul_of_nonneg_left hR2t52 hCδ_pos.le).trans hinv
  have hC_err : C * (R l ^ 2 * t ^ (-(5 : ℝ) / 2)) ≤ ε / 4 := by
    have h1 : C * (R l ^ 2 * t ^ (-(5 : ℝ) / 2)) ≤ C * δ ^ (-(3 : ℝ) / 2) * (R l ^ 2 * t ^ (-(5 : ℝ) / 2)) := by
      have hnn : 0 ≤ R l ^ 2 * t ^ (-(5 : ℝ) / 2) := mul_nonneg (sq_nonneg _) (Real.rpow_nonneg ht_pos.le _)
      have hC_le : C ≤ C * δ ^ (-(3 : ℝ) / 2) := by
        calc C = C * 1 := (mul_one C).symm
          _ ≤ C * δ ^ (-(3 : ℝ) / 2) := mul_le_mul_of_nonneg_left hδ_rpow_ge1 hC.le
      exact mul_le_mul_of_nonneg_right hC_le hnn
    exact h1.trans hC_err_δ
  have hlog_err : Real.log ((V l : ℝ) + 1) / (t * R l) ≤ ε / 4 := by
    have hN2_le : (N₂ : ℝ) ≤ R l := by
      have h1 : N₂ ≤ l := le_trans (le_max_right _ _) hl
      have h2 : (N₂ : ℝ) ≤ (l : ℝ) := by exact_mod_cast h1
      unfold R; linarith
    have hsq_ge : (32 / ε) ^ 2 ≤ R l := le_trans (Nat.le_ceil _) hN2_le
    have hsqrt_pos : 0 < Real.sqrt (R l) := Real.sqrt_pos.mpr hRpos
    have hsqrt_ge : 32 / ε ≤ Real.sqrt (R l) := by
      have h1 : (32 / ε) ^ 2 ≤ Real.sqrt (R l) ^ 2 := by rw [Real.sq_sqrt hRpos.le]; exact hsq_ge
      have hpos : 0 ≤ 32 / ε := by positivity
      nlinarith
    have hlogV := log_V_add_one_le l
    have hR_le_tR : R l ≤ t * R l := by
      calc R l = 1 * R l := (one_mul _).symm
        _ ≤ t * R l := mul_le_mul_of_nonneg_right ht_ge1 hRpos.le
    have hlog_nn : 0 ≤ Real.log ((V l : ℝ) + 1) :=
      Real.log_nonneg (by linarith [V_real_pos l])
    calc Real.log ((V l : ℝ) + 1) / (t * R l)
        ≤ Real.log ((V l : ℝ) + 1) / R l := div_le_div_of_nonneg_left hlog_nn hRpos hR_le_tR
      _ ≤ (8 * Real.sqrt (R l)) / R l := div_le_div_of_nonneg_right hlogV hRpos.le
      _ = 8 / Real.sqrt (R l) := by
          rw [show (8 * Real.sqrt (R l)) / R l =
              (8 * Real.sqrt (R l)) / (Real.sqrt (R l) * Real.sqrt (R l)) by
              rw [← sq, Real.sq_sqrt hRpos.le],
            mul_div_mul_right _ _ hsqrt_pos.ne']
      _ ≤ 8 / (32 / ε) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hsqrt_ge
      _ = ε / 4 := by rw [div_div_eq_mul_div]; ring
  have htR_pos : 0 < t * R l := mul_pos ht_pos hRpos
  have hpr_pos : 0 < pr l t p := pr_pos l ht_pos.le hp
  have hupper : -Real.log (pr l t p) / (t * R l) ≤ A + ε := by
    have hge := pr_ge_exp_neg_E₀ l ht_ge1 hp
    have hV1_pos : (0 : ℝ) < (V l : ℝ) + 1 := by linarith [V_real_pos l]
    have hlog_ge := Real.log_le_log (div_pos (Real.exp_pos _) hV1_pos) hge
    rw [Real.log_div (Real.exp_pos _).ne' hV1_pos.ne', Real.log_exp] at hlog_ge
    have hneg : -Real.log (pr l t p) ≤ t * FerroSpinGap.E₀ l p +
        C * (V l : ℝ) * t ^ (-(3 : ℝ) / 2) + Real.log ((V l : ℝ) + 1) := by
      dsimp only [C]; linarith
    have hdiv := div_le_div_of_nonneg_right hneg htR_pos.le
    have h1 : t * FerroSpinGap.E₀ l p / (t * R l) = FerroSpinGap.E₀ l p / R l :=
      mul_div_mul_left (FerroSpinGap.E₀ l p) (R l) ht_pos.ne'
    have h2 : C * (V l : ℝ) * t ^ (-(3 : ℝ) / 2) / (t * R l) = C * (R l ^ 2 * t ^ (-(5 : ℝ) / 2)) := by
      have hV3 : (V l : ℝ) = R l ^ 2 * R l := by rw [V_eq_R_pow]; ring
      have ht52 : t ^ (-(3 : ℝ) / 2) / t = t ^ (-(5 : ℝ) / 2) := by
        rw [← Real.rpow_sub_one ht_pos.ne']
        congr 1; norm_num
      rw [hV3, show C * (R l ^ 2 * R l) * t ^ (-(3 : ℝ) / 2) / (t * R l) =
          ((C * R l ^ 2 * t ^ (-(3 : ℝ) / 2)) * R l) / (t * R l) by ring,
        mul_div_mul_right _ _ hRpos.ne',
        show C * R l ^ 2 * t ^ (-(3 : ℝ) / 2) / t = C * (R l ^ 2 * (t ^ (-(3 : ℝ) / 2) / t)) by ring,
        ht52]
    rw [add_div, add_div, h1, h2] at hdiv
    linarith [(abs_le.mp hE_err).2, hC_err, hlog_err, hdiv]
  have hlower : A - ε ≤ -Real.log (pr l t p) / (t * R l) := by
    have hle := pr_le_exp_theta_E₀ l ht_pos hθ0 hθ1 hδt_ge1 hp
    have hlog_le := Real.log_le_log hpr_pos hle
    rw [Real.log_exp] at hlog_le
    have hneg : θ * t * FerroSpinGap.E₀ l p -
        C * (V l : ℝ) * ((1 - θ) * t) ^ (-(3 : ℝ) / 2) ≤ -Real.log (pr l t p) := by
      dsimp only [C]; linarith
    have hdiv := div_le_div_of_nonneg_right hneg htR_pos.le
    have h1 : θ * t * FerroSpinGap.E₀ l p / (t * R l) = θ * (FerroSpinGap.E₀ l p / R l) := by
      rw [show θ * t * FerroSpinGap.E₀ l p = t * (θ * FerroSpinGap.E₀ l p) by ring,
        mul_div_mul_left _ _ ht_pos.ne', mul_div_assoc]
    have h2 : C * (V l : ℝ) * ((1 - θ) * t) ^ (-(3 : ℝ) / 2) / (t * R l) =
        C * δ ^ (-(3 : ℝ) / 2) * (R l ^ 2 * t ^ (-(5 : ℝ) / 2)) := by
      have hV3 : (V l : ℝ) = R l ^ 2 * R l := by rw [V_eq_R_pow]; ring
      have ht52 : t ^ (-(3 : ℝ) / 2) / t = t ^ (-(5 : ℝ) / 2) := by
        rw [← Real.rpow_sub_one ht_pos.ne']
        congr 1; norm_num
      rw [h1mθ, Real.mul_rpow hδ_pos.le ht_pos.le, hV3,
        show C * (R l ^ 2 * R l) * (δ ^ (-(3 : ℝ) / 2) * t ^ (-(3 : ℝ) / 2)) / (t * R l) =
          ((C * δ ^ (-(3 : ℝ) / 2) * R l ^ 2 * t ^ (-(3 : ℝ) / 2)) * R l) / (t * R l) by ring,
        mul_div_mul_right _ _ hRpos.ne',
        show C * δ ^ (-(3 : ℝ) / 2) * R l ^ 2 * t ^ (-(3 : ℝ) / 2) / t =
          C * δ ^ (-(3 : ℝ) / 2) * (R l ^ 2 * (t ^ (-(3 : ℝ) / 2) / t)) by ring,
        ht52]
    rw [sub_div, h1, h2] at hdiv
    have hδE : δ * (FerroSpinGap.E₀ l p / R l) ≤ ε / 4 := by
      calc δ * (FerroSpinGap.E₀ l p / R l)
          ≤ (ε / 24) * 6 := mul_le_mul hδ_eps hE_le6 hE_nn (by positivity)
        _ = ε / 4 := by ring
    have hθE : θ * (FerroSpinGap.E₀ l p / R l) =
        FerroSpinGap.E₀ l p / R l - δ * (FerroSpinGap.E₀ l p / R l) := by
      dsimp only [θ]; ring
    linarith [(abs_le.mp hE_err).1, hC_err_δ, hδE, hθE, hdiv]
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

end Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation
