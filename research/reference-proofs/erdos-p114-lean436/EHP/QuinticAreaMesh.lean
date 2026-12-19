module

public import EHP.CubicMidpointSamples
public import EHP.QuinticPhaseScaling

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace EHP

/-- A certified set of positive midpoints in an m by l rectangle gives a
lower bound on the actual quintic phase area. The cell dimensions are 2u
and 2v. Every height row costs at most 14 cells and every angular column
at most three, independently of all four polynomial parameters. -/
theorem quintic_rectangle_midpoint_lower (α β f g b a u v : ℝ) (hu : 0<u) (hv : 0<v)
    (m l : ℕ) (hb : -Real.pi ≤ b) (hend : b+2*(m:ℝ)*u ≤ Real.pi) (s : ℕ → Finset ℕ)
    (hs : ∀ j<l, s j ⊆ Finset.range m)
    (mark : ∀ j<l, ∀ i∈s j, 0<cubicPhaseTest 5 α β f g
      (b+(2*(i:ℝ)+1)*u) (a+(2*(j:ℝ)+1)*v)) :
    ENNReal.ofReal ((4*u*v)*(((∑ j ∈ Finset.range l, (s j).card)-(14*l+3*m):ℕ):ℝ)) ≤
      ∫⁻ θ in Icc b (b+2*(m:ℝ)*u), ∫⁻ t : ℝ,
        if 0<cubicPhaseTest 5 α β f g θ t then (1:ℝ≥0∞) else 0 := by
  classical
  let I := Icc b (b+2*(m:ℝ)*u)
  let h (j : ℕ) := a+(2*(j:ℝ)+1)*v
  let B (j : ℕ) (θ : ℝ) : ℝ≥0∞ := if 0<cubicPhaseTest 5 α β f g θ (h j) then 1 else 0
  let W (θ : ℝ) := ∫⁻ t : ℝ, if 0<cubicPhaseTest 5 α β f g θ t then (1:ℝ≥0∞) else 0
  let A := ∫⁻ θ in I, W θ
  let U := ENNReal.ofReal u
  let V := ENNReal.ofReal v
  let N := ∑ j ∈ Finset.range l, (s j).card
  let K := 14*l+3*m
  have bmeas (j : ℕ) : Measurable (B j) := by
    have hc : Continuous (fun θ => cubicPhaseTest 5 α β f g θ (h j)) := by unfold cubicPhaseTest; fun_prop
    exact Measurable.ite (isOpen_lt continuous_const hc).measurableSet measurable_const measurable_const
  have row (j : ℕ) (hj : j∈Finset.range l) :
      (2*U)*((s j).card:ℝ≥0∞) ≤ (∫⁻ θ in I, B j θ)+28*U := by
    have hj' := Finset.mem_range.mp hj
    have hbound := cubic_midpoint_angle_count 2 α β f g (h j) b u hu m hb hend (s j) (hs j hj')
      (by simpa only [Nat.cast_ofNat,show (2:ℝ)+3=5 by norm_num,zero_add,h] using mark j hj')
    simpa only [U,I,B,Nat.cast_ofNat,
      show 2*(4*2+6)=28 by decide,show (2:ℝ)+3=5 by norm_num] using hbound
  have column (θ : ℝ) : (2*V)*(∑ j ∈ Finset.range l, B j θ) ≤ W θ + 6*V := by
    let t := (Finset.range l).filter (fun j => 0<cubicPhaseTest 5 α β f g θ (h j))
    have step := cubic_midpoint_height_count 5 α β f g θ a v hv l t (Finset.filter_subset ..)
      (fun _ hj => (Finset.mem_filter.mp hj).2)
    simpa only [t,B,Finset.sum_boole,h,W,V] using step
  have int_bound : (2*V)*(∑ j ∈ Finset.range l, ∫⁻ θ in I, B j θ) ≤
      A+(6*V)*ENNReal.ofReal (2*(m:ℝ)*u) := by
    calc
      _ = ∫⁻ θ in I, (2*V)*(∑ j ∈ Finset.range l, B j θ) := by
        rw [lintegral_const_mul' _ _ (by dsimp [V]; finiteness),
          lintegral_finsetSum _ (fun j _ => bmeas j)]
      _ ≤ ∫⁻ θ in I, W θ + 6*V := lintegral_mono column
      _ = _ := by
        rw [lintegral_add_right _ measurable_const,lintegral_const,Measure.restrict_apply_univ,
          show volume I=ENNReal.ofReal (2*(m:ℝ)*u) by simp [I,Real.volume_Icc]]
  have span' : ENNReal.ofReal (2*(m:ℝ)*u)=2*(m:ℝ≥0∞)*U := by
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by norm_num)]
    norm_num [U]
  have weighted : (4*U*V)*(N:ℝ≥0∞) ≤ A+(4*U*V)*(K:ℝ≥0∞) := by
    calc
      _ = (2*V)*(∑ j ∈ Finset.range l, (2*U)*((s j).card:ℝ≥0∞)) := by
        rw [←Finset.mul_sum,←Nat.cast_sum]
        dsimp only [N]; ring
      _ ≤ (2*V)*(∑ j ∈ Finset.range l, ((∫⁻ θ in I, B j θ)+28*U)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum row) bot_le
      _ = (2*V)*(∑ j ∈ Finset.range l, ∫⁻ θ in I, B j θ)+(2*V)*(l*(28*U)) := by
        simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_add]
      _ ≤ (A+(6*V)*ENNReal.ofReal (2*(m:ℝ)*u))+(2*V)*(l*(28*U)) :=
        add_le_add int_bound le_rfl
      _ = _ := by rw [span']; dsimp only [K]; push_cast; ring
  have hcell : ENNReal.ofReal (4*u*v)=4*U*V := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num)]
    norm_num [U,V]
  rw [ENNReal.ofReal_mul (by positivity),hcell,ENNReal.ofReal_natCast]
  change (4*U*V)*((N-K:ℕ):ℝ≥0∞) ≤ _
  by_cases hk : K ≤ N
  · apply ENNReal.le_of_add_le_add_right (show (4*U*V)*(K:ℝ≥0∞)≠⊤ by dsimp [U,V]; finiteness)
    rw [←mul_add,←Nat.cast_add,Nat.sub_add_cancel hk]
    exact weighted
  · simp [Nat.sub_eq_zero_of_le (le_of_not_ge hk)]

/-- On the interval of directions used to define the phase area. -/
theorem quintic_area_midpoint_lower (α β f g a u v : ℝ) (hu : 0<u) (hv : 0<v)
    (m l : ℕ) (span : 2*(m:ℝ)*u=Real.pi) (s : ℕ → Finset ℕ)
    (hs : ∀ j<l, s j ⊆ Finset.range m)
    (mark : ∀ j<l, ∀ i∈s j, 0<cubicPhaseTest 5 α β f g
      ((2*(i:ℝ)+1)*u) (a+(2*(j:ℝ)+1)*v)) :
    ENNReal.ofReal ((4*u*v)*(((∑ j ∈ Finset.range l, (s j).card)-(14*l+3*m):ℕ):ℝ)) ≤
      quinticPhaseArea α β f g := by
  simpa only [quinticPhaseArea,zero_add,span] using
    quintic_rectangle_midpoint_lower α β f g 0 a u v hu hv m l
      (by linarith only [Real.pi_pos]) (by rw [zero_add,span]) s hs (by simpa only [zero_add] using mark)

end EHP
