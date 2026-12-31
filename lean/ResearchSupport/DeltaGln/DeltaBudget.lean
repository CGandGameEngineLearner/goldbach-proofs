import ResearchSupport.DeltaGln.DBounds

/-! Only a fixed strip is required. The loss from the degree and the approximation
is balanced at n^(9/40), leaving a power n^(1/40) to absorb the logarithms. -/
set_option autoImplicit false
noncomputable section
open Filter
namespace GoldbachGL

def degreeScale (n : ℕ) : ℝ := (n:ℝ) ^ (9/40:ℝ)
def degreeCut (n : ℕ) : ℕ := ⌈degreeScale n⌉₊
def stripScale (n : ℕ) : ℝ := (n:ℝ) ^ (11/20:ℝ)
def modeCost (C : ℝ) (n : ℕ) : ℝ := C * stripScale n * (1 + Real.log n)^2
def signCost (M : ℕ) (B P : ℝ) : ℝ :=
  (8*(M:ℝ)+1)*(100000000*B) + 2*(100000000/(M:ℝ))*P

theorem modeCost_nonneg {C : ℝ} (hC : 0 ≤ C) (n : ℕ) : 0 ≤ modeCost C n := by
  unfold modeCost stripScale
  positivity

theorem degreeScale_one {n : ℕ} (hn : 1 ≤ n) : 1 ≤ degreeScale n :=
  Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)

theorem degreeCut_bounds {n : ℕ} (hn : 1 ≤ n) :
    degreeScale n ≤ (degreeCut n : ℝ) ∧ (degreeCut n : ℝ) ≤ 2 * degreeScale n := by
  have h1 := degreeScale_one hn
  exact ⟨Nat.le_ceil _, by
    unfold degreeCut
    linarith [Nat.ceil_lt_add_one (show 0 ≤ degreeScale n by linarith)]⟩

theorem degree_direct {n : ℕ} (hn : 1 ≤ n) :
    (8*(degreeCut n:ℝ) + 1) ≤ 17 * (n:ℝ) := by
  have h : degreeScale n ≤ (n:ℝ) := by
    unfold degreeScale
    exact Real.rpow_le_self_of_one_le (by exact_mod_cast hn) (by norm_num)
  linarith [(degreeCut_bounds hn).2,degreeScale_one hn]

theorem degreeCut_eventually : ∀ᶠ n : ℕ in atTop, 2 ≤ degreeCut n := by
  have ht : Tendsto degreeScale atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 9/40)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop 2] with n hn
  exact_mod_cast hn.trans (Nat.le_ceil (degreeScale n))

theorem level_eventually : ∀ᶠ n : ℕ in atTop, (L n)^8 ≤ n := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ho := (isLittleO_log_rpow_rpow_atTop (8 : ℕ) (by norm_num : (0:ℝ) < 1)).bound
    (pow_pos h2 8)
  filter_upwards [ht.eventually ho, eventually_ge_atTop 1] with n h hn
  simp only [Real.rpow_natCast, Real.rpow_one, Real.norm_eq_abs] at h
  have hh : (Real.log n)^8 ≤ (Real.log 2)^8 * (n:ℝ) := by
    simpa only [abs_of_nonneg (by positivity : 0 ≤ (Real.log n)^8),
      abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n)] using h
  have h' : (L n:ℝ)^8 ≤ (n:ℝ) := by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) (log_lower hn) 8).trans ?_
    rwa [div_pow, div_le_iff₀ (by positivity), mul_comm (n:ℝ)]
  exact_mod_cast h'

theorem signCost_mono (M : ℕ) {B P P' : ℝ} (hp : P ≤ P') :
    signCost M B P ≤ signCost M B P' := by
  unfold signCost
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hp (by positivity))

theorem strip_budget {C : ℝ} (hC : 0 ≤ C) {n : ℕ} (hn : 1 ≤ n) (hl : 1 ≤ Real.log n) :
    signCost (degreeCut n) (modeCost C n) ((n:ℝ)*Real.log n) ≤
      (6800000000*C + 200000000) * (Real.log n)^2 * (n:ℝ)^(31/40:ℝ) := by
  have he : 0 < (n:ℝ) := by exact_mod_cast hn
  have hlog : 0 < Real.log n := by linarith
  have hs := degreeScale_one hn
  have hsf : 0 < degreeScale n := by linarith
  have hb : 0 ≤ stripScale n := by unfold stripScale; positivity
  have hcut := degreeCut_bounds hn
  have hx : 8*(degreeCut n:ℝ)+1 ≤ 17*degreeScale n := by linarith
  have hc : (1 + Real.log n)^2 ≤ (2*Real.log n)^2 := by gcongr; linarith
  have hmul : degreeScale n * stripScale n = (n:ℝ)^(31/40:ℝ) := by
    unfold degreeScale stripScale
    rw [← Real.rpow_add he, show (9/40:ℝ)+11/20=31/40 by norm_num]
  have hdiv : (n:ℝ) / degreeScale n = (n:ℝ)^(31/40:ℝ) := by
    apply (div_eq_iff hsf.ne').2
    unfold degreeScale
    rw [← Real.rpow_add he, show (31/40:ℝ)+9/40=1 by norm_num, Real.rpow_one]
  have hfirst :
      (8*(degreeCut n:ℝ)+1)*(100000000 * modeCost C n) ≤
        (6800000000*C) * (Real.log n)^2 * (n:ℝ)^(31/40:ℝ) := by
    unfold modeCost
    calc
      _ ≤ (17*degreeScale n)*(100000000 * (C * stripScale n * (2*Real.log n)^2)) := by
        gcongr
      _ = _ := by rw [← hmul]; ring
  have hsecond :
      2*(100000000/(degreeCut n:ℝ))*((n:ℝ)*Real.log n) ≤
        200000000 * (Real.log n)^2 * (n:ℝ)^(31/40:ℝ) := by
    calc
      _ ≤ 2*(100000000/degreeScale n)*((n:ℝ)*(Real.log n)^2) := by
        have hlog2 : Real.log n ≤ (Real.log n)^2 := by nlinarith
        gcongr
        exact hcut.1
      _ = _ := by rw [← hdiv]; ring
  unfold signCost
  conv_rhs => rw [add_mul,add_mul]
  exact add_le_add hfirst hsecond

theorem log_cost_eventually {K : ℝ} (hK : 0 < K) :
    ∀ᶠ n : ℕ in atTop, K * (Real.log n)^2 * (n:ℝ)^(31/40:ℝ) ≤ cap n := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have ho := (isLittleO_log_rpow_rpow_atTop (2 : ℕ) (by norm_num : (0:ℝ) < 1/40)).bound
    (inv_pos.mpr hK)
  filter_upwards [ht.eventually ho, eventually_ge_atTop 1] with n h hn
  have hx : 0 < (n:ℝ) := by exact_mod_cast hn
  simp only [Real.rpow_natCast, Real.norm_eq_abs] at h
  have hh : (Real.log n)^2 ≤ K⁻¹ * (n:ℝ)^(1/40:ℝ) := by
    simpa only [abs_of_nonneg (sq_nonneg (Real.log n)), abs_of_nonneg
      (by positivity : 0 ≤ (n:ℝ)^(1/40:ℝ))] using h
  calc
    _ ≤ (n:ℝ)^(1/40:ℝ) * (n:ℝ)^(31/40:ℝ) :=
      mul_le_mul_of_nonneg_right ((le_inv_mul_iff₀ hK).mp hh) (by positivity)
    _ = cap n := by
      unfold cap
      rw [← Real.rpow_add hx, show (1/40:ℝ)+31/40=4/5 by norm_num]

theorem signCost_eventually {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ n : ℕ in atTop, signCost (degreeCut n) (modeCost C n) ((n:ℝ)*Real.log n) ≤ cap n := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1,(Real.tendsto_log_atTop.comp ht).eventually_ge_atTop 1,
    log_cost_eventually (show 0 < 6800000000*C + 200000000 by positivity)] with n hn hl hb
  exact (strip_budget hC hn hl).trans hb

end GoldbachGL
