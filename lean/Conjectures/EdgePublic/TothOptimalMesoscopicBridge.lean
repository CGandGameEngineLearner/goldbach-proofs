import Mathlib
import Conjectures.EdgePublic.TothDistantOrbitDurationBridge.Finish
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow

/- The final reduction adapts TV, Ratio, Finish and Conclude of
   TothDistantOrbitDurationBridge (yingjie-zhou, goldbach-proofs 9bfd4f9055,
   Apache-2.0). We change the comparison to the radius-dependent estimate
   of TothOptimalConditionalPathWindow (shallwe16623, e0889209b0) and
   identify the constant of the joint mass limit. -/

noncomputable section
namespace OptimalMesoscopic
open MeasureTheory Filter Topology

private theorem raw_formula {s : ℝ} (hs : 1 < s) :
    (∫ t in Set.Ioi (0 : ℝ), t ^ (-s) * Real.exp (-1 / (4*t))) =
      (4:ℝ) ^ (s-1) * Real.Gamma (s-1) := by
  rw [← integral_comp_rpow_Ioi _ (show (-1:ℝ) ≠ 0 by norm_num)]
  calc
    _ = ∫ x in Set.Ioi (0:ℝ), x ^ (s-2) * Real.exp (-(1/4:ℝ) * x ^ (1:ℝ)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      have hx' : 0 < x := hx
      rw [smul_eq_mul, abs_neg, abs_one, one_mul, ← Real.rpow_mul hx'.le,
        ← mul_assoc, ← Real.rpow_add hx', Real.rpow_neg_one, Real.rpow_one]
      rw [show (-1:ℝ) - 1 + (-1)*(-s) = s - 2 by ring,
        show (-1:ℝ)/(4*x⁻¹) = -(1/4:ℝ)*x by field_simp]
    _ = _ := by
      rw [integral_rpow_mul_exp_neg_mul_rpow (by norm_num) (by linarith) (by norm_num),
        show s-2+1 = s-1 by ring, div_one, div_one, one_div, Real.inv_rpow (by norm_num),
        Real.rpow_neg (by norm_num), inv_inv, div_one, mul_one]

private theorem half_gt_one {d : ℕ} (hd : 3 ≤ d) : 1 < (d:ℝ)/2 := by
  have hr : (3:ℝ) ≤ d := by exact_mod_cast hd
  linarith

theorem profile_positive {d : ℕ} (hd : 3 ≤ d) :
    0 < ∫ t in Set.Ioi (0:ℝ), t^(-((d:ℝ)/2))*Real.exp (-1/(4*t)) := by
  rw [raw_formula (half_gt_one hd)]
  exact mul_pos (by positivity) (Real.Gamma_pos_of_pos (sub_pos.mpr (half_gt_one hd)))

theorem profile_formula {d : ℕ} (hd : 3 ≤ d) :
    (∫ t in Set.Ioi (0:ℝ), (4*Real.pi*t)^(-(d:ℝ)/2) * Real.exp (-1/(4*t))) =
      Real.Gamma ((d:ℝ)/2-1) / (4*Real.pi^((d:ℝ)/2)) := by
  let s := (d:ℝ)/2
  have hs : 1 < s := half_gt_one hd
  calc
    _ = (4*Real.pi)^(-s) * ∫ t in Set.Ioi (0:ℝ),
        t^(-s)*Real.exp (-1/(4*t)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      rw [neg_div, Real.mul_rpow (by positivity) (le_of_lt ht), mul_assoc]
    _ = _ := by
      rw [raw_formula hs, Real.rpow_neg (by positivity),
        Real.mul_rpow (by norm_num) Real.pi_pos.le, Real.rpow_sub_one (by norm_num)]
      change ((4:ℝ)^s * Real.pi^s)⁻¹ * ((4:ℝ)^s / 4 * Real.Gamma (s-1)) =
        Real.Gamma (s-1) / (4*Real.pi^s)
      have h4 : 0 < (4:ℝ)^s := by positivity
      field_simp

def windowErr (d : ℕ) (β R : ℝ) : ℝ :=
  let s := (d:ℝ)/2
  let u := (1+R^2/β)/β^(s-1)
  if s < 2 then u^(s-1) else if s = 2 then u*(1-Real.log u) else u

private theorem window_estimate {b r v s : ℝ} (hb : 0 < b) (hr : 0 < r)
    (hrv : r ≤ v*b^(s/2)) :
    (1+r^2/b)/b^(s-1) ≤ b^(-(s-1)) + v^2 := by
  rw [add_div, one_div, Real.rpow_neg hb.le]
  apply add_le_add le_rfl
  rw [div_div]
  have hi : b * b^(s-1) = b^s := by rw [mul_comm, ← Real.rpow_add_one hb.ne', sub_add_cancel]
  have hj : (b^(s/2))^2 = b^s := by
    rw [← Real.rpow_mul_natCast hb.le, Nat.cast_ofNat, div_mul_cancel₀ _ (two_ne_zero' ℝ)]
  rw [hi, div_le_iff₀ (by positivity)]
  simpa only [mul_pow, hj] using pow_le_pow_left₀ hr.le hrv 2

theorem window_error {d : ℕ} (hd : 3 ≤ d) {β r δ : ℕ → ℝ}
    (hb : ∀ n, 1 < β n) (hb' : Tendsto β atTop atTop) (hr : ∀ n, 0 < r n)
    (hδ : Tendsto δ atTop (𝓝 0)) (hu : ∀ n, r n ≤ δ n * (β n)^((d:ℝ)/4)) :
    (∀ᶠ n in atTop, 1+(r n)^2/β n ≤ (β n)^((d:ℝ)/2-1)) ∧
    Tendsto (fun n => windowErr d (β n) (r n)) atTop (𝓝 0) := by
  let s := (d:ℝ)/2
  let u := fun n => (1+(r n)^2/β n)/(β n)^(s-1)
  have hs : 0 < s-1 := sub_pos.mpr (half_gt_one hd)
  have hb₀ (n : ℕ) : 0 < β n := zero_lt_one.trans (hb n)
  have ha : Tendsto (fun n => (β n)^(-(s-1)) + δ n ^ 2) atTop (𝓝 0) := by
    simpa only [Function.comp_def, zero_pow (by decide : (2:ℕ) ≠ 0), add_zero] using
      ((tendsto_rpow_neg_atTop hs).comp hb').add (hδ.pow 2)
  have hz : Tendsto u atTop (𝓝 0) := by
    refine squeeze_zero (fun n => ?_) (fun n => ?_) ha
    · have := hb₀ n
      unfold u
      positivity
    · exact window_estimate (hb₀ n) (hr n) (s:=s) (by
        rw [show s / 2 = (d:ℝ)/4 by dsimp [s]; ring]
        exact hu n)
  constructor
  · filter_upwards [hz.eventually_le_const zero_lt_one] with n hn
    have := hb₀ n
    exact (div_le_one (by positivity : 0 < (β n)^(s-1))).mp hn
  · change Tendsto (fun n => if s < 2 then u n ^ (s-1)
        else if s = 2 then u n * (1-Real.log (u n)) else u n) atTop (𝓝 0)
    by_cases hl : s < 2
    · simpa only [ite_eq_left hl, Real.zero_rpow hs.ne'] using
        (show Tendsto (fun n => u n ^ (s-1)) atTop (𝓝 (0^(s-1):ℝ)) from
          hz.rpow_const (Or.inr hs.le))
    by_cases he : s = 2
    · have hlog := (Real.continuous_mul_log.tendsto 0).comp hz
      simpa only [ite_eq_right hl, ite_eq_left he, mul_sub, mul_one, Function.comp_def, zero_mul, sub_zero]
        using hz.sub hlog
    · simpa only [ite_eq_right hl, ite_eq_right he] using hz

end OptimalMesoscopic
end

noncomputable section
namespace OptimalMesoscopic
open TothPTL TothGreen MeasureTheory Filter Topology DistantBridge DistantTV
open scoped Classical

def amplitude (d : ℕ) : ℝ :=
  Real.Gamma ((d:ℝ)/2-1) / (4*Real.pi^((d:ℝ)/2))

/- The radius occurs with y-x in the reference limit, but x-y in the
   quantitative comparison.  It is important not to reverse the bridge. -/
lemma square_eq {d : ℕ} (x y : Lat d) :
    radius (y-x)^2 = ∑ i, ((x i:ℝ)-y i)^2 := by
  rw [radius, Real.sq_sqrt (by positivity)]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Pi.sub_apply, Int.cast_sub, sub_sq_comm]

lemma green_eq {d : ℕ} (R : RWData d) (β : ℝ) (x y : Lat d)
    [IsFiniteMeasure (mix R.ν (pin R β x y) (Yrec R β x))] :
    refArg R β x y (fun _ _ => 1) =
      ∑' j : ℕ, (R.ν (pin R β x y j)).toReal := by
  rw [DistantTV.ref_eq R β x y _ measurable_const (by simp)]
  simp only [DistantTV.test, integral_const, smul_eq_mul, mul_one]
  rw [DistantTV.ref_set R β x y Set.univ MeasurableSet.univ]
  exact tsum_congr fun j => by simp only [Set.mem_univ, and_true]; rfl

/- Unlike the global common law bound, this bound scales with the
   mass of a walk hitting y. Its normalized error is small up to o(β^(d/4)). -/
set_option maxHeartbeats 1500000 in
theorem relative_tv {d : ℕ} (hd : 3 ≤ d) :
    ∃ C b : ℝ, 0 < C ∧ 1 < b ∧ ∀ β : ℝ, b ≤ β →
    ∀ (I : InterchangeData d β) (R : RWData d) (x y : Lat d), x ≠ y →
    1 + radius (y-x)^2 / β ≤ β^((d:ℝ)/2-1) →
    ∀ F : ℝ → W d → ℝ, Measurable (Function.uncurry F) → (∀ t p, |F t p| ≤ 1) →
    let e := C * refArg R β x y (fun _ _ => 1) * windowErr d β (radius (y-x))
    |realArg I x y F - refArg R β x y F| ≤ e ∧
    |realMass I x y - refArg R β x y (fun _ _ => 1)| ≤ e := by
  obtain ⟨_,C,b,_,hC,hb,h⟩ := Conjectures.EdgePublic.TothOptimalConditionalPathWindow d hd 1 zero_lt_one
  obtain ⟨_,b',_,_,hs⟩ := TothCapstone.ref_bridge_excess_le d hd 2
  refine ⟨2*C,max b b',by positivity,hb.trans_le (le_max_left _ _),?_⟩
  intro β hβ I R x y hxy hu F hm hf
  obtain ⟨hbβ,hbβ'⟩ := max_le_iff.mp hβ
  have hcard : ({x,y} : Finset (Lat d)).card ≤ 2 := by simp [hxy]
  have hsum : Summable (fun i => (R.ν (pin R β x y i)).toReal) :=
    (hs β hbβ' R.Ξ R.ν R.N R.hN_meas R.hN0 R.hN_mono R.hN_law {x,y} hcard x y).1
  have hX : IsFiniteMeasure (mix I.μ (event I x y) (Xrec I x)) := by
    constructor
    rw [actual_set I x y Set.univ MeasurableSet.univ]
    exact measure_lt_top _ _
  have hY := mix_finite R.ν (Yrec_meas R β x) hsum
  rw [square_eq] at hu
  have htv (s : Set (Hist d)) (hms : MeasurableSet s) :
      |(mix I.μ (event I x y) (Xrec I x)).real s -
        (mix R.ν (pin R β x y) (Yrec R β x)).real s| ≤
        C*refArg R β x y (fun _ _ => 1)*windowErr d β (radius (y-x)) := by
    rw [DistantTV.ref_set R β x y s hms, Measure.real, actual_set I x y s hms,
      green_eq, windowErr, square_eq]
    exact (((h β hbβ I.Ω I.μ I.bells I.hbells_mem I.hcount_meas I.hcount_law
      I.π I.hπ_meas I.hπ_path R.Ξ R.ν R.N R.hN0_meas R.hN_meas R.hN0
      R.hN_mono R.hN_law x y hxy true).2.2.1 hu).1 s hms).1
  have hall (G : ℝ → W d → ℝ) (hmg : Measurable (Function.uncurry G))
      (hbg : ∀ t p, |G t p| ≤ 1) :
      |realArg I x y G - refArg R β x y G| ≤
        2*C*refArg R β x y (fun _ _ => 1)*windowErr d β (radius (y-x)) := by
    rw [actual_eq I x y G hmg hbg,DistantTV.ref_eq R β x y G hmg hbg,
      mul_assoc (2:ℝ) C, mul_assoc (2:ℝ)]
    exact signed_tv _ _ (test_meas _ _ _ hmg) (fun _ => hbg _ _) htv
  rw [← realArg_one I x y]
  exact ⟨hall F hm hf,hall (fun _ _ => 1) measurable_const (by simp)⟩

private lemma carry {a b c k : ℕ → ℝ} {L : ℝ}
    (hp : ∀ n, 0 < k n)
    (ha : Tendsto (fun n => k n * a n) atTop (𝓝 L))
    (hc : Tendsto (fun n => k n * c n) atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, |b n - a n| ≤ c n) :
    Tendsto (fun n => k n * b n) atTop (𝓝 L) := by
  have hh : Tendsto (fun n => k n * (b n - a n)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hc
    filter_upwards [h] with n hn
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hp n)]
    exact mul_le_mul_of_nonneg_left hn (hp n).le
  simpa only [mul_sub,sub_add_cancel,zero_add] using
    (show Tendsto (fun n => k n * (b n - a n) + k n * a n) atTop (𝓝 (0+L)) from hh.add ha)

theorem joint_limit {d : ℕ} (hd : 3 ≤ d) {κ : Measure (W d)} [IsProbabilityMeasure κ]
    (hκ : IsBridge κ) {θ : Y d} {F : ℝ → W d → ℝ} (hF : Test F)
    {β : ℕ → ℝ} (I : ∀ n, InterchangeData d (β n)) (x y : ℕ → Lat d)
    (hb : ∀ n, 1 < β n) (hb' : Tendsto β atTop atTop)
    (hr : ∀ n, 0 < radius (y n - x n))
    (hz : Tendsto (fun n => radius (y n - x n) / Real.sqrt (β n)) atTop atTop)
    (hh : Tendsto (fun n => radius (y n - x n)^2) atTop atTop)
    (hu : ∀ n, radius (y n - x n) ≤ delta n * (β n)^((d:ℝ)/4))
    (hv : ∀ i, Tendsto (fun n => ((y n - x n) i:ℝ) / radius (y n - x n)) atTop (𝓝 (θ i))) :
    (∀ᶠ n in atTop, 0 < realMass (I n) (x n) (y n)) ∧
    Tendsto (fun n => β n * radius (y n - x n)^(d-2) * realMass (I n) (x n) (y n))
      atTop (𝓝 (amplitude d)) ∧
    Tendsto (fun n => realArg (I n) (x n) (y n) F / realMass (I n) (x n) (y n))
      atTop (𝓝 (wanted κ θ F)) := by
  obtain ⟨R⟩ := rw_exists hd (hb 0).le (I 0)
  obtain ⟨C,b,_,_,htv⟩ := relative_tv hd
  let k := fun n => factor d (β n) (radius (y n - x n))

  let z := fun n => refArg R (β n) (x n) (y n) (fun _ _ => 1)
  let u := fun n => windowErr d (β n) (radius (y n - x n))
  let e := fun n => C * z n * u n
  have hk (n) : 0 < k n := mul_pos (zero_lt_one.trans (hb n)) (pow_pos (hr n) _)
  obtain ⟨hreg,hsmall⟩ := window_error hd hb hb' hr scale_delta_lim hu
  have hone : Tendsto (fun n => k n * z n) atTop
      (𝓝 (∫ t in Set.Ioi (0:ℝ), normalProfile d t)) :=
    const_limit hd hκ R (x:=x) (y:=y) hb' hz hv
  have he : Tendsto (fun n => k n * e n) atTop (𝓝 0) := by
    have hl := (hone.const_mul C).mul hsmall
    rw [mul_zero] at hl
    refine hl.congr' (Eventually.of_forall fun n => ?_)
    change C * (k n * z n) * u n = k n * (C * z n * u n)
    ring
  have hcmp : ∀ᶠ n in atTop,
      |realArg (I n) (x n) (y n) F - refArg R (β n) (x n) (y n) F| ≤ e n ∧
      |realMass (I n) (x n) (y n) - refArg R (β n) (x n) (y n) (fun _ _ => 1)| ≤ e n := by
    filter_upwards [hb'.eventually (eventually_ge_atTop b),hreg] with n hn hregular
    have hne : x n ≠ y n := by
      intro hx
      have := hr n
      simp [hx,radius] at this
    exact htv (β n) hn (I n) R (x n) (y n) hne hregular F hF.1 hF.2.1
  have hn := carry (k:=k) (a:=fun n => refArg R (β n) (x n) (y n) F)
    (b:=fun n => realArg (I n) (x n) (y n) F) hk
    (ref_limit hd hκ R hF (x:=x) (y:=y) hb' hz hv) he (hcmp.mono fun _ h => h.1)
  have hm := carry (k:=k) (a:=fun n => refArg R (β n) (x n) (y n) (fun _ _ => 1))
    (b:=fun n => realMass (I n) (x n) (y n)) hk
    hone he (hcmp.mono fun _ h => h.2)
  have hp := profile_pos hd (fun n => y n - x n) hh

  refine ⟨?_,?_,?_⟩
  · filter_upwards [hm.eventually (lt_mem_nhds hp)] with n h
    exact pos_of_mul_pos_right h (hk n).le
  · have hval : (∫ t in Set.Ioi (0:ℝ), normalProfile d t) = amplitude d :=
      profile_formula hd
    rw [← hval]
    exact hm
  · rw [← wanted_eq]
    refine (hn.div hm hp.ne').congr' ?_
    exact Eventually.of_forall fun n => mul_div_mul_left _ _ (hk n).ne'

def JointGoal (d : ℕ) (κ : Measure (W d)) : Prop :=
  ∀ (θ : Y d) (F : ℝ → W d → ℝ), Measurable (Function.uncurry F) →
    (∀ t p, |F t p| ≤ 1) →
    (∀ s t p q (u : ℝ), 0 ≤ u → (∀ i a k, |p i a k-q i a k| ≤ u) →
      |F s p-F t q| ≤ |s-t|+u) →
    ∀ ε : ℝ, 0 < ε → ∃ b M δ : ℝ, 1 < b ∧ 1 < M ∧ 0 < δ ∧ δ < 1 ∧ ∀ β : ℝ, b ≤ β →
    ∀ (I : TothPTL.InterchangeData d β) (x y : TothPTL.Lat d),
    let r := TothGreen.radius (y-x)
    M*Real.sqrt β ≤ r → r ≤ δ * β^((d:ℝ)/4) →
    (∀ i, |(((y-x) i:ℤ):ℝ)/r-θ i| ≤ δ) →
    0 < realMass I x y ∧ |β*r^(d-2)*realMass I x y - amplitude d| ≤ ε ∧
      |realArg I x y F / realMass I x y - wanted κ θ F| ≤ ε

private lemma rising : Tendsto (fun n : ℕ => (n:ℝ)+2) atTop atTop := by
  exact tendsto_atTop_mono (fun _ => le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 2))
    tendsto_natCast_atTop_atTop

theorem uniform_limit {d : ℕ} (hd : 3 ≤ d) (κ : Measure (W d)) [IsProbabilityMeasure κ]
    (hκ : IsBridge κ) : JointGoal d κ := by
  classical
  intro θ F hm hf hl ε he
  by_contra bad
  have hlarge (n : ℕ) : (1:ℝ) < (n:ℝ)+2 := by
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  have fail (n : ℕ) : ∃ β : ℝ, (n:ℝ)+2 ≤ β ∧
      ∃ (I : InterchangeData d β) (x y : Lat d),
      ((n:ℝ)+2) * Real.sqrt β ≤ radius (y-x) ∧
      radius (y-x) ≤ delta n * β^((d:ℝ)/4) ∧
      (∀ i, |((y-x) i:ℝ)/radius (y-x)-θ i| ≤ delta n) ∧
      ¬ (0 < realMass I x y ∧ |β*radius (y-x)^(d-2)*realMass I x y - amplitude d| ≤ ε ∧
        |realArg I x y F/realMass I x y - wanted κ θ F| ≤ ε) := by
    by_contra h
    refine bad ⟨(n:ℝ)+2,(n:ℝ)+2,delta n,hlarge n,hlarge n,by unfold delta; positivity,
      (div_lt_one (by positivity : (0:ℝ) < (n:ℝ)+2)).mpr (hlarge n),?_⟩
    intro β hb I x y r hlow hu hv
    by_contra hfail
    exact h ⟨β,hb,I,x,y,hlow,hu,hv,hfail⟩
  choose β hb I x y hlow hu hdir hfail using fail
  have hp (n) := (hlarge n).trans_le (hb n)
  have hb' := tendsto_atTop_mono hb rising
  have hr (n) : 0 < radius (y n - x n) := by
    have := zero_lt_one.trans (hp n)
    exact lt_of_lt_of_le (by positivity) (hlow n)
  have hz : Tendsto (fun n => radius (y n - x n) / Real.sqrt (β n)) atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_) rising
    exact (le_div_iff₀ (Real.sqrt_pos.mpr (zero_lt_one.trans (hp n)))).mpr (hlow n)
  have hh : Tendsto (fun n => radius (y n - x n)^2) atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_) hb'
    exact (Real.sqrt_le_iff.mp ((le_mul_of_one_le_left (Real.sqrt_nonneg _)
      (hlarge n).le).trans (hlow n))).2
  have hv (i) : Tendsto (fun n => ((y n - x n) i:ℝ) / radius (y n - x n)) atTop (𝓝 (θ i)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => by
      rw [Real.norm_eq_abs]
      exact hdir n i) scale_delta_lim
  obtain ⟨hpos,hmass,hlim⟩ := joint_limit hd hκ (F:=F) ⟨hm,hf,hl⟩ I x y hp hb' hr hz hh hu hv
  obtain ⟨n,hn,hn',hn''⟩ := (hpos.and ((Metric.tendsto_nhds.mp hmass ε he).and
    (Metric.tendsto_nhds.mp hlim ε he))).exists
  rw [Real.dist_eq] at hn' hn''
  exact hfail n ⟨hn,hn'.le,hn''.le⟩

end OptimalMesoscopic
end

open OptimalMesoscopic DistantBridge

set_option maxHeartbeats 1400000 in
theorem Conjectures.EdgePublic.TothOptimalMesoscopicBridge : (by
  classical
  exact (∀ d : ℕ, 3 ≤ d → let r := 1
let Y := Fin d → ℝ
let Q := Set.Icc (0:ℚ) 1
let P := Fin r → Q → Y
∃ κ : MeasureTheory.Measure P, MeasureTheory.IsProbabilityMeasure κ ∧
 (∀ (n : ℕ) (t : Fin n → Q) (u : Fin n → Fin r → Y),
 (∫ w, Complex.exp (Complex.I*((∑ j, ∑ i, ∑ a, u j i a * w i (t j) a : ℝ):ℂ)) ∂κ) =
 ((Real.exp (-(∑ j, ∑ l, ∑ i, ∑ a, u j i a*u l i a*
  (min ((t j).val:ℝ) ((t l).val:ℝ)-((t j).val:ℝ)*((t l).val:ℝ))))):ℂ)) ∧
∀ θ : Y, (∑ i, θ i ^ 2) = 1 →
∀ F : ℝ → P → ℝ, Measurable (Function.uncurry F) → (∀ t p, |F t p| ≤ 1) →
(∀ s t p q (u : ℝ), 0 ≤ u → (∀ i a k, |p i a k-q i a k| ≤ u) → |F s p-F t q| ≤ |s-t|+u) →
let h := fun t : ℝ => t^(-((d:ℝ)/2))*Real.exp (-1/(4*t))
let L := (∫ t in Set.Ioi (0:ℝ), h t * ∫ w, F t (fun i a k =>
 (a.val:ℝ)*θ k + Real.sqrt t*w i a k) ∂κ) / (∫ t in Set.Ioi (0:ℝ), h t)
let C := Real.Gamma ((d:ℝ)/2-1) / (4 * Real.pi^((d:ℝ)/2))
0 < (∫ t in Set.Ioi (0:ℝ), h t) ∧
∀ ε : ℝ, 0 < ε → ∃ b M δ : ℝ, 1 < b ∧ 1 < M ∧ 0 < δ ∧ δ < 1 ∧ ∀ β : ℝ, b ≤ β →
let X := (Fin d → ℤ)
let E := X × Fin d
let tip := fun e : E => fun j : Fin d => e.1 j + (if j = e.2 then 1 else 0)
let touches := fun (e : E) (x : X) => x = e.1 ∨ x = tip e
∀ (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
  (bells : E → Ω → Finset ℝ),
let count := fun (e : E) (s t : ℝ) (ω : Ω) =>
  ((bells e ω).filter (fun u => s < u ∧ u ≤ t)).card
(∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β) →
(∀ e s t, Measurable (count e s t)) →
(∀ (n : ℕ) (edge : Fin n → E) (a b : Fin n → ℝ) (k : Fin n → ℕ),
  (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β) →
  (∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) →
  (μ {ω | ∀ i, count (edge i) (a i) (b i) ω = k i}).toReal =
    ∏ i, (Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ))) →
let quiet := fun (ω : Ω) (x : X) (s t : ℝ) =>
  ∀ e, touches e x → ∀ u ∈ bells e ω, s < u → u < t → False
let step := fun (ω : Ω) (p r : ℝ × X) =>
  p.1 < r.1 ∧ quiet ω p.2 p.1 r.1 ∧
    ∃ e, r.1 ∈ bells e ω ∧ ((p.2 = e.1 ∧ r.2 = tip e) ∨ (p.2 = tip e ∧ r.2 = e.1))

∀ π : ℝ → Ω → Equiv.Perm X,
(∀ t x, Measurable (fun ω => π t ω x)) →
(∀ t : ℝ, 0 ≤ t → t ≤ β →
 μ {ω | ¬ (∀ x y, π t ω x = y ↔
   (∃ a : ℝ, a ≤ t ∧ Relation.ReflTransGen (step ω) (0,x) (a,y) ∧
    ∀ e, touches e y → ∀ u ∈ bells e ω, u ≤ t → u ≤ a))} = 0) →
let orbit := fun ω n (x : X) => Nat.iterate (π β ω : X → X) n x
let hit := fun ω (T : Finset X) x y (j : ℕ) =>
  0 < j ∧ orbit ω j x = y ∧ ∀ k : ℕ, 0 < k → k < j → orbit ω k x ∉ T
let free := fun ω x => ∀ k : ℕ, 0 < k → orbit ω k x ≠ x

∀ x y : X,
let R := Real.sqrt (∑ i, ((y i:ℝ)-x i)^2)
M * Real.sqrt β ≤ R → R ≤ δ * β^((d:ℝ)/4) →
 (∀ i, |((y i:ℝ)-x i)/R-θ i| ≤ δ) →
let event := fun (j : ℕ) (ω : Ω) => free ω x ∧ hit ω {x,y} x y (j+1)
let path := fun (j : ℕ) ω (_i : Fin r) (u : Q) (k : Fin d) =>
 let t := (u.val:ℝ)*((j:ℝ)+1)
 let z := π ((t-⌊t⌋₊)*β) ω (orbit ω ⌊t⌋₊ x)
 ((z k:ℝ)-x k)/R
let mass := (μ {ω | ∃ j, event j ω}).toReal
0 < mass ∧ |β*R^(d-2)*mass-C| ≤ ε ∧
 |(∑' j : ℕ, ∫ ω in {ω | event j ω},
 F (((j:ℝ)+1)*β/R^2) (path j ω) ∂μ)/mass-L| ≤ ε)) := by
  intro d hd r Y Q P
  obtain ⟨κ,hκ,hchar⟩ := bridge_exists hd
  refine ⟨κ,hκ,hchar,?_⟩
  intro θ _ F hm hf hl h₀ L C
  refine ⟨profile_positive hd,?_⟩
  intro ε he
  obtain ⟨b,M,δ,hb,hM,hδ,hδ1,hw⟩ := uniform_limit hd κ hchar θ F hm hf hl ε he
  refine ⟨b,M,δ,hb,hM,hδ,hδ1,?_⟩
  intro β hβ X E tip touches Ω m μ hμ bells count hrange hmeas hlaw
    quiet step π hπ hpath orbit hit free x y R hlow hu hdir event path mass
  let I : TothPTL.InterchangeData d β :=
    ⟨Ω,m,μ,hμ,bells,hrange,hmeas,hlaw,π,hπ,hpath⟩
  have hcoord (i : Fin d) : (((y-x) i:ℤ):ℝ) = (y i:ℝ)-x i := Int.cast_sub (y i) (x i)
  have hr : TothGreen.radius (y-x) = R := by
    simp only [TothGreen.radius,hcoord,R]
  have hx := hw β hβ I x y
  dsimp only at hx
  rw [hr] at hx
  have hdir' : ∀ i, |(((y-x) i:ℤ):ℝ)/R-θ i| ≤ δ := by
    simpa only [hcoord] using hdir
  have hf' := hx hlow hu hdir'
  unfold realArg at hf'
  rw [hr] at hf'
  exact hf'
