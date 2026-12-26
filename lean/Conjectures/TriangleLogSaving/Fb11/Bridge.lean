import Conjectures.TriangleLogSaving.Fb11.BridgeParseval

noncomputable section
namespace FB11
open scoped Classical
open Filter Finset

private theorem bridgePhase (a : ℝ) : Continuous (fun t : ℝ => e (a*t)) :=
  bridge_e_continuous.comp (continuous_const.mul continuous_id')

private theorem bridgeP (W : ℝ → ℝ) (Y : ℕ) : Continuous (P W Y) :=
  continuous_finsetSum _ (fun m _ => continuous_const.mul (bridgePhase m))

private theorem bridgeF (Y : ℕ) (b : ℝ) : Continuous (F Y b) :=
  continuous_finsetSum _ (fun x _ => continuous_const.mul (bridgePhase x))

private theorem bridgePair (u v : ℝ) (q x n : ℕ) :
    (∫ t in (0:ℝ)..1, ((u : ℂ) * e (q*t)) * ((v : ℂ) * e (x*t)) *
      e (-(n:ℝ)*t)) = if q+x = n then ((u*v : ℝ) : ℂ) else 0 := by
  have h (t : ℝ) : ((u : ℂ) * e (q*t)) * ((v : ℂ) * e (x*t)) * e (-(n:ℝ)*t) =
      ((u*v : ℝ) : ℂ) * (e (((q+x:ℕ):ℝ)*t) * e (-(n:ℝ)*t)) := by
    rw [mul_mul_mul_comm (u:ℂ), ← bridge_e_add, ← add_mul, Nat.cast_add,
      Complex.ofReal_mul, mul_assoc]
  simp only [h, intervalIntegral.integral_const_mul, bridge_orth]
  split <;> simp

private theorem bridgeBox {Y n x : ℕ} (hY : 1 ≤ Y)
    (hn : Y ≤ n) (hn' : 100*n ≤ 101*Y) (hx : x ∈ box Y) :
    n-x ∈ Icc 1 Y ∧ x ≤ n ∧ ((n-x:ℕ) : ℝ) / Y ∈ Set.Icc (1/2:ℝ) (76/100) := by
  have hh := mem_Ioc.mp hx
  have hpos : (0:ℝ) < Y := by positivity
  have ha : (Y:ℝ) ≤ 2 * ((n-x:ℕ) : ℝ) := by exact_mod_cast (by omega : Y ≤ 2*(n-x))
  have hb : 100 * ((n-x:ℕ) : ℝ) ≤ 76 * (Y:ℝ) := by
    exact_mod_cast (by omega : 100*(n-x) ≤ 76*Y)
  refine ⟨mem_Icc.mpr (by omega), by omega, (le_div_iff₀ hpos).mpr ?_,
    (div_le_iff₀ hpos).mpr ?_⟩
  · linarith only [ha]
  · linarith only [hb]

private theorem bridgeOne (W : ℝ → ℝ) (hW : Regular W) {Y n x : ℕ} (hY : 1 ≤ Y)
    (hn : Y ≤ n) (hn' : 100*n ≤ 101*Y) (hx : x ∈ box Y) (b : ℝ) :
    (∫ t in (0:ℝ)..1, P W Y t * ((f Y b x : ℂ) * e (x*t)) * e (-(n:ℝ)*t)) =
      ((theta (n-x) * f Y b x : ℝ) : ℂ) := by
  obtain ⟨hq, hle, hr⟩ := bridgeBox hY hn hn' hx
  have hw : W (((n-x:ℕ) : ℝ)/Y) = 1 := hW.2.2.2.2 _ hr
  simp only [P, sum_mul]
  rw [intervalIntegral.integral_finsetSum]
  · simp only [bridgePair]
    rw [sum_eq_single_of_mem (n-x) hq]
    · rw [ite_eq_left (Nat.sub_add_cancel hle), hw, one_mul]
    · intro q _ hq'
      exact ite_eq_right (by omega)
  · intro m _
    exact (((continuous_const.mul (bridgePhase m)).mul
      (continuous_const.mul (bridgePhase x))).mul (bridgePhase (-(n:ℝ)))).intervalIntegrable _ _

theorem bridge_conv (W : ℝ → ℝ) (hW : Regular W) {Y n : ℕ} (hY : 1 ≤ Y)
    (hn : Y ≤ n) (hn' : 100*n ≤ 101*Y) (b : ℝ) :
    (∫ t in (0:ℝ)..1, P W Y t * F Y b t * e (-(n:ℝ)*t)) = (conv Y b n : ℂ) := by
  simp only [F, mul_sum, sum_mul]
  rw [intervalIntegral.integral_finsetSum]
  · rw [conv, Complex.ofReal_sum]
    exact sum_congr rfl (fun _ hx => bridgeOne W hW hY hn hn' hx b)
  · intro x _
    exact (((bridgeP W Y).mul
      (continuous_const.mul (bridgePhase x))).mul (bridgePhase (-(n:ℝ)))).intervalIntegrable _ _

private theorem bridgeShift (W : ℝ → ℝ) (hW : Regular W) {Y j : ℕ}
    (hY : 1 ≤ Y) (hj : 100*j ≤ Y) (b u : ℝ) :
    (∫ t in (0:ℝ)..1, P W Y t * F Y b t * e (-(Y:ℝ)*t) * ((u:ℂ) * e (-(j:ℝ)*t))) =
      ((u * conv Y b (Y+j) : ℝ) : ℂ) := by
  have eq (t : ℝ) : P W Y t * F Y b t * e (-(Y:ℝ)*t) * ((u:ℂ) * e (-(j:ℝ)*t)) =
      (u:ℂ) * (P W Y t * F Y b t * e (-((Y+j:ℕ):ℝ)*t)) := by
    rw [Nat.cast_add, neg_add, add_mul, bridge_e_add]
    ring
  simp only [eq]
  rw [intervalIntegral.integral_const_mul, bridge_conv W hW hY (by omega) (by omega),
    Complex.ofReal_mul]

theorem bridge_signed (W : ℝ → ℝ) (hW : Regular W) {Y h : ℕ}
    (hY : 1 ≤ Y) (hh : 100*h ≤ Y) (b : ℝ) (c : ℕ → ℝ) :
    (∫ t in (0:ℝ)..1, P W Y t * F Y b t * e (-(Y:ℝ)*t) * T h c t) =
      ((∑ j ∈ range h, c j * conv Y b (Y+j) : ℝ) : ℂ) := by
  simp only [T, mul_sum]
  rw [intervalIntegral.integral_finsetSum]
  · rw [Complex.ofReal_sum]
    refine sum_congr rfl fun j hj => bridgeShift W hW hY ?_ b (c j)
    have := mem_range.mp hj
    omega
  · intro j _
    exact ((((bridgeP W Y).mul (bridgeF Y b)).mul (bridgePhase (-(Y:ℝ)))).mul
      (continuous_const.mul (bridgePhase (-(j:ℝ))))).intervalIntegrable _ _

private theorem bridgeSigns (X Y : ℕ) (b : ℝ) :
    ∃ c : ℕ → ℝ, (∀ j ∈ range (H X), |c j| ≤ 1) ∧
      (∑ j ∈ range (H X), c j * conv Y b (Y+j)) = ∑ n ∈ J X Y, |conv Y b n| := by
  let c := fun j => if Even (Y+j) then
      (if 0 ≤ conv Y b (Y+j) then (1:ℝ) else -1) else 0
  refine ⟨c, ?_, ?_⟩
  · intro j _
    unfold c
    split_ifs <;> norm_num
  rw [J, sum_filter]
  refine sum_bij' (fun j _ => Y+j) (fun n _ => n-Y) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    have := mem_range.mp hj
    exact mem_Ico.mpr (by omega)
  · intro n hn
    have := mem_Ico.mp hn
    exact mem_range.mpr (by omega)
  · intro j _
    omega
  · intro n hn
    have := mem_Ico.mp hn
    omega
  · intro j _
    unfold c
    by_cases h : Even (Y+j)
    · rw [ite_eq_left h, ite_eq_left h]
      by_cases hp : 0 ≤ conv Y b (Y+j)
      · rw [ite_eq_left hp, one_mul, abs_of_nonneg hp]
      · rw [ite_eq_right hp, neg_one_mul, abs_of_neg (lt_of_not_ge hp)]
    · simp [h]

private theorem bridgeH : ∀ᶠ X : ℕ in atTop, 100 * H X ≤ X := by
  have h := (isLittleO_log_rpow_rpow_atTop (10:ℝ) (by norm_num : (0:ℝ) < 1)).bound
    (by norm_num : (0:ℝ) < 1/200)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h, eventually_ge_atTop 200] with X hX hx
  rw [show (10:ℝ) = ((10:ℕ):ℝ) by norm_num, Real.rpow_natCast, Real.rpow_one,
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hX
  have hc : (H X:ℝ) < (Real.log X)^10 + 1 := Nat.ceil_lt_add_one (by positivity)
  have h2 : (200:ℝ) ≤ X := by exact_mod_cast hx
  exact_mod_cast (by linarith only [hX,hc,h2] : (100:ℝ) * H X ≤ X)

theorem conv_integral (W : ℝ → ℝ) (hW : Regular W) :
    ∀ᶠ X : ℕ in atTop, ∀ Y : ℕ, valid X Y → ∀ b : ℝ,
    ∃ c : ℕ → ℝ, (∀ j ∈ Finset.range (H X), |c j| ≤ 1) ∧
      (∑ n ∈ J X Y, |conv Y b n|) ≤
      ∫ t in (0:ℝ)..1, ‖P W Y t‖ * ‖F Y b t‖ * ‖T (H X) c t‖ := by
  filter_upwards [bridgeH, eventually_ge_atTop 1] with X hh hX
  intro Y hv b
  obtain ⟨c, hc, hsum⟩ := bridgeSigns X Y b
  refine ⟨c, hc, ?_⟩
  have he := bridge_signed W hW (hX.trans hv.1) (hh.trans hv.1) b c
  rw [hsum] at he
  have hn : 0 ≤ ∑ n ∈ J X Y, |conv Y b n| := sum_nonneg fun _ _ => abs_nonneg _
  calc
    _ = ‖∫ t in (0:ℝ)..1, P W Y t * F Y b t * e (-(Y:ℝ)*t) * T (H X) c t‖ := by
      rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hn]
    _ ≤ ∫ t in (0:ℝ)..1, ‖P W Y t * F Y b t * e (-(Y:ℝ)*t) * T (H X) c t‖ :=
      intervalIntegral.norm_integral_le_integral_norm (by norm_num)
    _ = _ := by simp only [norm_mul, bridge_e_unit, mul_one]

end FB11
end
