import Conjectures.TriangleLogSaving.Gi03.Packet
import Conjectures.TriangleLogSaving.Gi03.Arc
import Conjectures.TriangleLogSaving.Fb11.BridgeParseval

/- Orthogonality and the smooth plateau argument are adapted under
   Apache-2.0 from goldbach-proofs Fb11/Bridge, revision 3ce03507647e.
   The second spectrum here is the full rational model. -/
noncomputable section
namespace GIB.RowBridge
open Finset Filter FB11
open scoped Classical

private theorem phase_eq (t : ℝ) (x : ℕ) : PF.phase t x = e (x*t) := by
  unfold PF.phase e
  congr 1
  push_cast
  ring

theorem signal_cont (R : Rows) : Continuous (signal R) := by
  unfold signal
  simp only [phase_eq]
  exact continuous_finsetSum _ (fun _ _ => bridge_e_continuous.comp
    (continuous_const.mul continuous_id'))

private theorem grouped {X Y : ℕ} (hv : valid X Y)
    {R : Rows} (hR : R ⊆ rows (anchor Y)) (t : ℝ) :
    signal R t = ∑ v ∈ Icc 1 (2*X), (multi R v : ℂ) * e (v*t) := by
  have hm (r : ℕ × ℕ) (hr : r ∈ R) : r.1*r.2 ∈ Icc 1 (2*X) := by
    have hu := (Move.row_info (hR hr)).2.2.2.2
    have hp := Move.row_pos (hR hr)
    have hy := Move.anchor_high Y
    have he := hv.2
    exact mem_Icc.mpr (by omega)
  unfold signal
  rw [← sum_fiberwise_of_maps_to (g := fun r : ℕ × ℕ => r.1*r.2) hm]
  refine sum_congr rfl ?_
  intro v _
  calc
    _ = ∑ _r ∈ R.filter (fun r => r.1*r.2 = v), e (v*t) := by
      refine sum_congr rfl fun r hr => ?_
      rw [phase_eq,(mem_filter.mp hr).2]
    _ = _ := by rw [sum_const,nsmul_eq_mul]; rfl

theorem signal_energy {X Y : ℕ} (hv : valid X Y)
    {R : Rows} (hR : R ⊆ rows (anchor Y)) :
    (∫ t in (0:ℝ)..1, ‖signal R t‖^2) ≤ 200 * (X:ℝ) := by
  simp only [grouped hv hR]
  rw [bridge_parseval (Icc 1 (2*X)) (fun v => (multi R v : ℂ))]
  calc
    _ ≤ ∑ _v ∈ Icc 1 (2*X), (2:ℝ)^2 := by
      apply sum_le_sum
      intro v _
      rw [Complex.norm_natCast]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Move.fiber_le hR v) 2
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
      push_cast
      linarith only [Nat.cast_nonneg (α := ℝ) X]

private theorem model_coefficients (W : ℝ → ℝ) (X Y : ℕ) (t : ℝ) :
    approx W X Y t =
      ∑ m ∈ Icc 1 Y, (W ((m:ℝ)/Y) : ℂ) * FB.ram (K X) m * e (m*t) := by
  have wt (q : ℕ) :
      ((((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ) : ℝ) : ℂ) =
        FB.wt q := by
    simp [FB.wt, FB.mu]
  unfold approx M FB.ram
  simp only [mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun m _ => sum_congr rfl fun p _ => ?_
  rw [wt, phase_eq, sub_eq_add_neg, mul_add, bridge_e_add]
  ring

private def coeff (W : ℝ → ℝ) (X Y m : ℕ) : ℂ :=
  (W ((m:ℝ)/Y) : ℂ) * ((theta m : ℂ) - FB.ram (K X) m)

private theorem difference (W : ℝ → ℝ) (X Y : ℕ) (t : ℝ) :
    P W Y t - approx W X Y t = ∑ m ∈ Icc 1 Y, coeff W X Y m * e (m*t) := by
  rw [model_coefficients, P, ← sum_sub_distrib]
  exact sum_congr rfl fun m _ => by rw [coeff, Complex.ofReal_mul, mul_sub, sub_mul]

private theorem single_mode (u : ℂ) (q x n : ℕ) :
    (∫ t in (0:ℝ)..1, u * e (q*t) * PF.phase t x * e (-(n:ℝ)*t)) =
      if q+x=n then u else 0 := by
  have h (t : ℝ) : u * e (q*t) * PF.phase t x * e (-(n:ℝ)*t) =
      u * (e (((q+x:ℕ):ℝ)*t) * e (-(n:ℝ)*t)) := by
    rw [phase_eq, Nat.cast_add, add_mul, bridge_e_add]
    simp only [mul_assoc]
  simp only [h, intervalIntegral.integral_const_mul, bridge_orth]
  split <;> simp

private theorem in_plateau {X Y n : ℕ} (hv : valid X Y)
    (hY : 1 ≤ Y) (hh : 100 * H X ≤ Y) (hn : n ∈ J X Y)
    {r : ℕ × ℕ} (hr : r ∈ rows (anchor Y)) :
    n-r.1*r.2 ∈ Icc 1 Y ∧ r.1*r.2 ≤ n ∧
      ((n-r.1*r.2:ℕ) : ℝ) / Y ∈ Set.Icc (1/2:ℝ) (76/100) := by
  obtain ⟨_,_,_,hl,hu⟩ := Move.row_info hr
  obtain ⟨_,ha,hb,_⟩ := Move.from_window hv hn
  have hlo := Move.anchor_low Y
  have hpos : 0 < (Y:ℝ) := by positivity
  have h₁ : (Y:ℝ) ≤ 2 * ((n-r.1*r.2:ℕ) : ℝ) := by
    exact_mod_cast (by omega : Y ≤ 2*(n-r.1*r.2))
  have h₂ : 100 * ((n-r.1*r.2:ℕ) : ℝ) ≤ 76 * (Y:ℝ) := by
    exact_mod_cast (by omega : 100*(n-r.1*r.2) ≤ 76*Y)
  refine ⟨mem_Icc.mpr (by omega), by omega, (le_div_iff₀ hpos).mpr ?_,
    (div_le_iff₀ hpos).mpr ?_⟩
  · linarith only [h₁]
  · linarith only [h₂]

private theorem row_integral (W : ℝ → ℝ) (hW : Regular W) {X Y n : ℕ}
    (hv : valid X Y) (hY : 1 ≤ Y) (hh : 100 * H X ≤ Y) (hn : n ∈ J X Y)
    {r : ℕ × ℕ} (hr : r ∈ rows (anchor Y)) :
    (∫ t in (0:ℝ)..1, (P W Y t - approx W X Y t) * PF.phase t (r.1*r.2) * e (-(n:ℝ)*t)) =
      (theta (n-r.1*r.2) : ℂ) - FB.ram (K X) (n-r.1*r.2) := by
  obtain ⟨hq,hle,hrange⟩ := in_plateau hv hY hh hn hr
  have hw : W (((n-r.1*r.2:ℕ) : ℝ)/Y) = 1 := hW.2.2.2.2 _ hrange
  simp only [difference, sum_mul]
  rw [intervalIntegral.integral_finsetSum]
  · simp only [single_mode]
    rw [sum_eq_single_of_mem (n-r.1*r.2) hq]
    · rw [ite_eq_left (Nat.sub_add_cancel hle), coeff, hw, Complex.ofReal_one, one_mul]
    · intro q _ hq'
      exact ite_eq_right (by omega)
  · intro m _
    simp only [phase_eq]
    exact (((continuous_const.mul (bridge_e_continuous.comp
      (continuous_const.mul continuous_id'))).mul (bridge_e_continuous.comp
      (continuous_const.mul continuous_id'))).mul (bridge_e_continuous.comp
      (continuous_const.mul continuous_id'))).intervalIntegrable _ _

theorem coefficient (W : ℝ → ℝ) (hW : Regular W) {X Y n : ℕ}
    (hv : valid X Y) (hY : 1 ≤ Y) (hh : 100 * H X ≤ Y) (hn : n ∈ J X Y)
    {R : Rows} (hR : R ⊆ rows (anchor Y)) :
    (∫ t in (0:ℝ)..1, (P W Y t - approx W X Y t) * signal R t * e (-(n:ℝ)*t)) =
      (actual R n : ℂ) - pred R X n := by
  simp only [signal, mul_sum, sum_mul]
  rw [intervalIntegral.integral_finsetSum]
  · rw [actual, pred, Complex.ofReal_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun r hr => row_integral W hW hv hY hh hn (hR hr)
  · intro r _
    simp only [phase_eq]
    exact ((((Arc.p_cont W Y).sub (Arc.approx_cont W X Y)).mul
      (bridge_e_continuous.comp (continuous_const.mul continuous_id'))).mul
      (bridge_e_continuous.comp (continuous_const.mul continuous_id'))).intervalIntegrable _ _

end GIB.RowBridge
end
