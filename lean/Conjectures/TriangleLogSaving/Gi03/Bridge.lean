import Conjectures.TriangleLogSaving.Gi03.BridgeKernel

/- Adapted under Apache-2.0 from goldbach-proofs Fb11/Bridge at
   revision 3ce03507647e. We use the indicator of an arbitrary subset
   of the even window in place of signs of real coefficients. -/
noncomputable section
namespace GIB
open Finset Filter FB11
open scoped Classical
namespace RowBridge

private def mask (Y : ℕ) (B : Finset ℕ) (j : ℕ) : ℝ :=
  if Y+j ∈ B then 1 else 0

private theorem mask_bound (Y : ℕ) (B : Finset ℕ) (j : ℕ) : |mask Y B j| ≤ 1 := by
  unfold mask
  split <;> norm_num

private theorem mask_eq {X Y : ℕ} (B : Finset ℕ) (hb : B ⊆ J X Y) (t : ℝ) :
    e (-(Y:ℝ)*t) * T (H X) (mask Y B) t = ∑ n ∈ B, e (-(n:ℝ)*t) := by
  rw [T,mul_sum]
  calc
    _ = ∑ j ∈ (range (H X)).filter (fun j => Y+j ∈ B), e (-((Y+j:ℕ):ℝ)*t) := by
      rw [sum_filter]
      refine sum_congr rfl fun j _ => ?_
      by_cases hj : Y+j ∈ B
      · simp only [mask, hj, ite_true, Complex.ofReal_one, one_mul,
          Nat.cast_add, neg_add, add_mul, bridge_e_add]
      · simp [mask,hj]
    _ = _ := by
      refine sum_bij' (fun j _ => Y+j) (fun n _ => n-Y) ?_ ?_ ?_ ?_ ?_
      · exact fun _ h => (mem_filter.mp h).2
      · intro n hn
        have h := mem_Ico.mp (mem_filter.mp (hb hn)).1
        exact mem_filter.mpr ⟨mem_range.mpr (by omega),by rwa [Nat.add_sub_of_le h.1]⟩
      · intro j _
        omega
      · intro n hn
        exact Nat.add_sub_of_le (mem_Ico.mp (mem_filter.mp (hb hn)).1).1
      · exact fun _ _ => rfl

private theorem sum_integral (W : ℝ → ℝ) (hW : Regular W) {X Y : ℕ}
    (hv : valid X Y) (hY : 1 ≤ Y) (hh : 100 * H X ≤ Y)
    {R : Rows} (hR : R ⊆ rows (anchor Y)) (B : Finset ℕ) (hb : B ⊆ J X Y) :
    (∫ t in (0:ℝ)..1, (P W Y t - approx W X Y t) * signal R t *
       (e (-(Y:ℝ)*t) * T (H X) (mask Y B) t)) =
      ∑ n ∈ B, ((actual R n : ℂ) - pred R X n) := by
  simp only [mask_eq B hb,mul_sum]
  rw [intervalIntegral.integral_finsetSum]
  · exact sum_congr rfl fun _ hn => coefficient W hW hv hY hh (hb hn) hR
  · intro n _
    exact ((((Arc.p_cont W Y).sub (Arc.approx_cont W X Y)).mul (signal_cont R)).mul
      (bridge_e_continuous.comp (continuous_const.mul continuous_id'))).intervalIntegrable _ _

theorem integral_upper (W : ℝ → ℝ) (hW : Regular W) {X Y : ℕ}
    (hv : valid X Y) (hY : 1 ≤ Y) (hh : 100 * H X ≤ Y)
    {R : Rows} (hR : R ⊆ rows (anchor Y)) (B : Finset ℕ) (hb : B ⊆ J X Y) :
    ∃ c : ℕ → ℝ, (∀ j ∈ range (H X), |c j| ≤ 1) ∧
    ‖∑ n ∈ B, ((actual R n : ℂ) - pred R X n)‖ ≤
      ∫ t in (0:ℝ)..1, ‖P W Y t - approx W X Y t‖ * ‖signal R t‖ * ‖T (H X) c t‖ := by
  refine ⟨mask Y B,fun j _ => mask_bound Y B j,?_⟩
  rw [← sum_integral W hW hv hY hh hR B hb]
  refine (intervalIntegral.norm_integral_le_integral_norm (by norm_num : (0:ℝ) ≤ 1)).trans_eq ?_
  simp only [norm_mul,bridge_e_unit,one_mul]

theorem small_window : ∀ᶠ X : ℕ in atTop, 100 * H X ≤ X := by
  have h := (isLittleO_log_rpow_rpow_atTop (10:ℝ) (by norm_num : (0:ℝ) < 1)).bound
    (by norm_num : (0:ℝ) < 1/200)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h, eventually_ge_atTop 200] with X hX hx
  rw [show (10:ℝ) = ((10:ℕ):ℝ) by norm_num, Real.rpow_natCast, Real.rpow_one,
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hX
  have hc : (H X:ℝ) < (Real.log X)^10 + 1 := Nat.ceil_lt_add_one (by positivity)
  have h2 : (200:ℝ) ≤ X := by exact_mod_cast hx
  exact_mod_cast (by linarith only [hX,hc,h2] : (100:ℝ) * H X ≤ X)

end RowBridge

theorem arc_mean (hg : FB11.Grh) {s : ℕ → GIB.Rows} (hs : GIB.family s) :
    GIB.Mean (fun X Y n =>
      (GIB.actual (s (GIB.anchor Y)) n : ℂ) - GIB.pred (s (GIB.anchor Y)) X n) := by
  obtain ⟨W,hW⟩ := smooth_exists
  intro δ hδ
  filter_upwards [arc_bound W hW hg δ hδ, RowBridge.small_window,
    eventually_ge_atTop (1:ℕ)] with X ha hh hx
  intro Y hv B hb
  have hR := family_sub hs (anchor Y)
  obtain ⟨c,hc,hi⟩ :=
    RowBridge.integral_upper W hW hv (hx.trans hv.1) (hh.trans hv.1) hR B hb
  exact hi.trans (ha Y hv _ (RowBridge.signal_cont _) (RowBridge.signal_energy hv hR) c hc)

end GIB
end
