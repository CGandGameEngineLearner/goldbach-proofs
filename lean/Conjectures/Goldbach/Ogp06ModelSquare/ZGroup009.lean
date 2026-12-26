import Conjectures.Goldbach.Ogp06ModelSquare.ZGroup008
import Conjectures.Goldbach.Ogp06SquareLiouville.Fourier

-- Harmonic
noncomputable section
namespace DM
open OGP Finset MeasureTheory Filter
open scoped Real Topology ComplexConjugate UpperHalfPlane

def osc (n : ℕ) (x : ℝ) := Complex.exp (2*π*Complex.I*n*x)

lemma osc_norm (n : ℕ) (x : ℝ) : ‖osc n x‖ = 1 := by
  simp [osc,Complex.norm_exp]

lemma osc_add (n : ℕ) (x y : ℝ) : osc n (x+y) = osc n x * osc n y := by
  rw [osc,osc,osc,Complex.ofReal_add,mul_add,Complex.exp_add]

lemma osc_nat (n i : ℕ) : osc n i = 1 := by
  have h := Complex.exp_int_mul_two_pi_mul_I (↑(n*i))
  push_cast at h
  rw [osc,Complex.ofReal_natCast,← h]
  congr 1
  ring

lemma shift_term (a : ℕ → ℂ) (z : ℂ) (n : ℕ) (x : ℝ) :
    term a (x+z) n = term a z n * osc n x := by
  unfold term osc
  rw [mul_add,Complex.exp_add]
  ring

lemma osc_int (m n : ℕ) :
    (∫ x in (0:ℝ)..1, osc m x * conj (osc n x)) = if m = n then 1 else 0 := by
  let c := ((m:ℂ)-n)*(2*π*Complex.I)
  have h (x : ℝ) : osc m x * conj (osc n x) = Complex.exp (c*x) := by
    simp only [osc,← Complex.exp_conj,← Complex.exp_add,map_mul,map_natCast,map_ofNat,
      Complex.conj_ofReal,Complex.conj_I]
    unfold c; congr 1; ring
  simp_rw [h]
  split
  next he =>
    have hc : c = 0 := by simp [c,he]
    simp [hc]
  next he =>
    have h0 : (m:ℂ)-n ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast he)
    have hc : c ≠ 0 := mul_ne_zero h0 (mul_ne_zero
      (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero)
    have hec : Complex.exp c = 1 := by
      simpa only [Int.cast_sub, Int.cast_natCast] using
        Complex.exp_int_mul_two_pi_mul_I ((m:ℤ)-n)
    rw [integral_exp_mul_complex hc]
    simp [hec]

lemma int_sum {f : ℝ → ℂ} {A : ℕ → ℝ} {u : ℕ → ℝ → ℂ}
    (hA : Summable A) (hc : ∀ n, Continuous (u n)) (hb : ∀ n x, ‖u n x‖ ≤ A n)
    (ht : ∀ x, HasSum (fun n => u n x) (f x)) :
    HasSum (fun n => ∫ x in (0:ℝ)..1, u n x) (∫ x in (0:ℝ)..1, f x) :=
  intervalIntegral.hasSum_integral_of_dominated_convergence (fun n _ => A n)
    (fun n => (hc n).aestronglyMeasurable) (fun n => Eventually.of_forall fun x _ => hb n x)
    (Eventually.of_forall fun _ _ => hA) intervalIntegrable_const
    (Eventually.of_forall fun x _ => ht x)

variable {a b : ℕ → ℂ} {z w : ℂ}

lemma coeff_int (hb : Summable (term b w)) (n : ℕ) :
    (∫ x in (0:ℝ)..1, osc n x * conj (series b (x+w))) = conj (term b w n) := by
  let u (m : ℕ) (x : ℝ) := osc n x * conj (term b (x+w) m)
  have hc (m : ℕ) : Continuous (u m) := by
    unfold u osc term
    fun_prop
  have hb' (m : ℕ) (x : ℝ) : ‖u m x‖ ≤ ‖term b w m‖ := by
    simp [u,osc_norm,shift_term]
  have hf (x : ℝ) : HasSum (fun m => term b (x+w) m) (series b (x+w)) := by
    refine Summable.hasSum (Summable.of_norm_bounded hb.norm (fun m => ?_))
    simp [shift_term,osc_norm]
  refine HasSum.unique (int_sum hb.norm hc hb' (f := fun x => osc n x * conj (series b (x+w)))
    (fun x => ((hf x).map _ Complex.continuous_conj).mul_left _)) ?_
  refine (hasSum_ite_eq' n (conj (term b w n))).congr_fun fun m => ?_
  have e (x : ℝ) : u m x = conj (term b w m) * (osc n x * conj (osc m x)) := by
    unfold u; rw [shift_term,map_mul]; ring
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul,osc_int]
  split <;> simp_all only [mul_one,mul_zero]


lemma cross_int (ha : Summable (term a z)) (hb : Summable (term b w))
    {k : ℕ} {C : ℝ} (hg : Moderate k C (series b)) (hw : 0 < w.im) :
    HasSum (fun m => term a z m * conj (term b w m))
      (∫ x in (0:ℝ)..1, series a (x+z) * conj (series b (x+w))) := by
  let g (x : ℝ) := series b (x+w)
  have hi (x : ℝ) : (x+w:ℂ).im = w.im := by simp
  have hgc : Continuous g := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    exact (hg.holo (x+w) (by rwa [hi])).continuousAt.comp (f := fun t : ℝ => t+w)
      (by fun_prop)
  have hgb (x : ℝ) : ‖g x‖ ≤ C/w.im^((k:ℝ)/2) := by
    rw [le_div_iff₀ (by positivity)]
    simpa only [g,hi] using hg.growth (x+w) (by rwa [hi])
  let u (m : ℕ) (x : ℝ) := term a z m * osc m x * conj (g x)
  have hc (m : ℕ) : Continuous (u m) := by unfold u osc; fun_prop
  have hb' (m : ℕ) (x : ℝ) : ‖u m x‖ ≤ ‖term a z m‖ * (C/w.im^((k:ℝ)/2)) := by
    simp only [u,norm_mul,osc_norm,mul_one,RCLike.norm_conj]
    exact mul_le_mul_of_nonneg_left (hgb x) (norm_nonneg _)
  have hf (x : ℝ) : HasSum (fun m => term a (x+z) m) (series a (x+z)) := by
    refine Summable.hasSum (Summable.of_norm_bounded ha.norm (fun m => ?_))
    simp [shift_term,osc_norm]
  refine (int_sum (ha.norm.mul_right _) hc hb'
    (f := fun x => series a (x+z) * conj (series b (x+w)))
    (fun x => ((hf x).mul_right _).congr_fun fun m => by unfold u g; rw [shift_term])).congr_fun
    fun m => ?_
  simp only [u,mul_assoc,intervalIntegral.integral_const_mul]
  rw [← coeff_int hb m]

end DM
end

-- Heat
noncomputable section
namespace DM
open OGP Finset MeasureTheory Filter
open scoped Real Topology ComplexConjugate UpperHalfPlane

variable {a b : ℕ → ℂ} {n k : ℕ} {y C : ℝ} {v : ℂ}

def Fourier (a : ℕ → ℂ) := ∀ z : ℂ, 0 < z.im → Summable (term a z)

def height (y : ℝ) (v : ℂ) := (y:ℂ)/(1-v)
def lterm (a b : ℕ → ℂ) (q : ℂ) (m : ℕ) :=
  a m * conj (b m) * Complex.exp (-(4*π*(m:ℂ)*q))
def heat (k : ℕ) (a b : ℕ → ℂ) (q : ℂ) :=
  q^k * ∑' m, lterm a b q m
def energy (k : ℕ) (a b : ℕ → ℂ) (v : ℂ) := view k (series a) (series b) v

lemma series_nat (a : ℕ → ℂ) (z : ℂ) (n : ℕ) : series a (n+z) = series a z := by
  have hn := Complex.ofReal_natCast n
  rw [← hn,series,series]
  exact tsum_congr fun m => by rw [shift_term,osc_nat,mul_one]

lemma sweep_eq (n k : ℕ) (a b : ℕ → ℂ) (v : ℂ) (z : ℍ) :
    sweep n (energy k a b v) z = n * pair k (series a) (series b) z v := by
  have h (i : ℕ) : beam ((i:ℝ) +ᵥ z) v = i + beam z v := by
    simp only [beam,UpperHalfPlane.vadd_im,UpperHalfPlane.vadd_re,Complex.ofReal_add,
      Complex.ofReal_natCast]
    ring
  simp only [sweep,energy,view,mul_one,pair,UpperHalfPlane.vadd_im,h,
    UpperHalfPlane.coe_vadd,Complex.ofReal_natCast,series_nat,sum_const,card_range,nsmul_eq_mul]

lemma axis_heat_raw (n k : ℕ) (a b : ℕ → ℂ) (v : ℂ) (hy : 0 < y) :
    axis n (energy k a b v) y =
      n * ((height y v)^k * ∫ x in (0:ℝ)..1,
        series a (x+↑y*Complex.I*slope v) * conj (series b (x+↑y*Complex.I))) := by
  rw [axis,← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  change sweep _ _ (atY _ x) = _
  rw [sweep_eq,pair,beam,atY_im hy,atY_coe hy,height,mul_assoc ((↑y/(1-v))^k)]
  rfl

lemma term_lterm (a b : ℕ → ℂ) (y : ℝ) (hv : ‖v‖ < 1) (m : ℕ) :
    term a (↑y*Complex.I*slope v) m * conj (term b (↑y*Complex.I) m) =
      lterm a b (height y v) m := by
  simp only [term,map_mul,map_natCast,Complex.conj_ofReal,map_ofNat,
    ← Complex.exp_conj,Complex.conj_I,lterm]
  rw [mul_mul_mul_comm,← Complex.exp_add]
  congr 2
  unfold slope height
  have he := one_sub_ne hv
  field_simp
  ring_nf
  simp [Complex.I_sq]

lemma heat_sum (ha : Fourier a) (hb : Fourier b) (hg : Moderate k C (series b))
    (hy : 0 < y) (hv : ‖v‖ < 1) :
    HasSum (lterm a b (height y v)) (∫ x in (0:ℝ)..1,
        series a (x+↑y*Complex.I*slope v) * conj (series b (x+↑y*Complex.I))) := by
  have h1 : 0 < (↑y*Complex.I*slope v).im := by
    have h := beam_pos (atY y 0) hv
    rw [beam,atY_im hy,Complex.add_im,Complex.ofReal_im,zero_add] at h
    exact h
  have h2 : 0 < (↑y*Complex.I).im := by simpa using hy
  exact (cross_int (ha _ h1) (hb _ h2) hg h2).congr_fun (fun m => (term_lterm _ _ y hv m).symm)

lemma axis_heat (n : ℕ) (ha : Fourier a) (hb : Fourier b) (hg : Moderate k C (series b))
    (hy : 0 < y) (hv : ‖v‖ < 1) :
    axis n (energy k a b v) y = n * heat k a b (height y v) := by
  rw [axis_heat_raw _ _ _ _ _ hy,heat,(heat_sum ha hb hg hy hv).tsum_eq]

lemma hsumm (ha : Fourier a) (hb : Fourier b) (hg : Moderate k C (series b)) (hy : 0 < y) :
    Summable (lterm a b y) := by
  simpa only [height,sub_zero,div_one] using (heat_sum ha hb hg hy
    (v := 0) (by simp)).summable

end DM
end

-- Holomorphic
noncomputable section
namespace DM
open OGP Finset MeasureTheory Filter
open scoped Real Topology ComplexConjugate UpperHalfPlane

variable {a b : ℕ → ℂ} {n k : ℕ} {y C r : ℝ} {v : ℂ}

structure Regular (n k : ℕ) (C : ℝ) (a : ℕ → ℂ) : Prop where
  summ : Fourier a
  bound : Moderate k C (series a)
  form : Adapted n k (series a)

lemma height_low (hy : 0 < y) (hv : ‖v‖ < 1) : y/2 ≤ (height y v).re := by
  have h : height y v = (↑(y/2):ℂ)*(1+slope v) := by
    have := one_sub_ne hv
    rw [height,slope,Complex.ofReal_div,Complex.ofReal_ofNat]
    field_simp
    ring
  have h1 : 0 < (slope v).re :=
    lt_of_lt_of_le (by linarith) (slope_low (show 0 < 1-‖v‖ by linarith)
      (show ‖v‖ ≤ 1-(1-‖v‖) by linarith))
  rw [h,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    Complex.add_re,Complex.one_re]
  nlinarith

lemma lterm_bd (a b : ℕ → ℂ) {q t : ℂ} (h : t.re ≤ q.re) (m : ℕ) :
    ‖lterm a b q m‖ ≤ ‖lterm a b t m‖ := by
  unfold lterm
  simp only [norm_mul,Complex.norm_exp]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  rw [show (4:ℂ)*π*m = (↑(4*π*m:ℝ):ℂ) by push_cast; rfl]
  simp only [Complex.neg_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero]
  exact neg_le_neg (mul_le_mul_of_nonneg_left h (by positivity))

lemma heat_holo (ha : Fourier a) (hb : Fourier b) (hg : Moderate k C (series b))
    (hy : 0 < y) (hr : 0 < r) :
    DifferentiableOn ℂ (fun v => heat k a b (height y v)) (Metric.ball 0 (1-r)) := by
  have hv (v : ℂ) (h : v ∈ Metric.ball (0:ℂ) (1-r)) : ‖v‖ < 1 := by
    rw [Metric.mem_ball,dist_zero_right] at h
    linarith
  have hc : DifferentiableOn ℂ (height y) (Metric.ball 0 (1-r)) := by
    intro v h
    have := one_sub_ne (hv v h)
    apply DifferentiableAt.differentiableWithinAt
    unfold height
    fun_prop
  refine (hc.pow k).mul (Complex.differentiableOn_tsum_of_summable_norm
    (F := fun m v => lterm a b (height y v) m) (hsumm ha hb hg (half_pos hy)).norm ?_
      Metric.isOpen_ball ?_)
  · intro i
    unfold lterm
    fun_prop
  · intro i v h
    exact lterm_bd a b (by rw [Complex.ofReal_re]; exact height_low hy (hv v h)) i


variable [NeZero n] (ha : Regular n k C a) (hb : Regular n k C b)
include ha hb

lemma limit_energy (hv : ‖v‖ < 1) :
    Tendsto (axis n (energy k a b v)) (𝓝[>] (0:ℝ)) (𝓝 (avg n (energy k a b v))) := by
  have hr : 0 < 1-‖v‖ := by linarith
  have hv' : ‖v‖ ≤ 1-(1-‖v‖) := by linarith
  exact (pair_frame ha.bound hb.bound ha.form hb.form hr hv').limit
    (pair_smooth ha.bound hb.bound ha.form hb.form hr hv')

lemma rate_energy {A : ℝ} (hr : 0 < r) (hv : ‖v‖ ≤ 1-r) (hA : 2 ≤ A)
    (hc : diskCost k C r ≤ A) (hd : n*riseCost k C r ≤ A) (hn : (n:ℝ) ≤ A)
    (hy : 0 < y) (hu : y ≤ radius A) :
    ‖n * heat k a b (height y v) - avg n (energy k a b v)‖ ≤ expense/A := by
  rw [← axis_heat n ha.summ hb.summ hb.bound hy (show ‖v‖ < 1 by linarith)]
  exact (pair_frame ha.bound hb.bound ha.form hb.form hr hv).rate
    (pair_smooth ha.bound hb.bound ha.form hb.form hr hv) hA hc hd hn hy hu

lemma avg_holo (hr : 0 < r) : AnalyticOnNhd ℂ (fun v => avg n (energy k a b v))
    (Metric.ball 0 (1-r)) := by
  have h : TendstoUniformlyOn (fun y v => n * heat k a b (height y v))
      (fun v => avg n (energy k a b v)) (𝓝[>] (0:ℝ)) (Metric.ball 0 (1-r)) := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε he => ?_
    obtain ⟨A,hA,hc,hd,hn,hu⟩ := parameter n (diskCost k C r) (n*riseCost k C r) he
    filter_upwards [Ioc_mem_nhdsGT (radius_pos (show 0 < A by linarith))] with t ht v hv
    rw [dist_comm,dist_eq_norm]
    rw [Metric.mem_ball,dist_zero_right] at hv
    exact (rate_energy ha hb hr hv.le hA hc hd hn ht.1 ht.2).trans_lt hu
  apply DifferentiableOn.analyticOnNhd _ Metric.isOpen_ball
  apply h.tendstoLocallyUniformlyOn.differentiableOn _ Metric.isOpen_ball
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (heat_holo ha.summ hb.summ hb.bound ht hr).const_mul (n:ℂ)

end DM
end

-- Average
noncomputable section
namespace DM
open OGP Finset MeasureTheory Filter
open scoped Real Topology ComplexConjugate UpperHalfPlane

variable {a b : ℕ → ℂ} {n k : ℕ} [NeZero n] {y C r : ℝ} {v : ℂ}

def heat0 (k : ℕ) (a b : ℕ → ℂ) (t : ℝ) := heat k a b t
def main (k : ℕ) (a b : ℕ → ℂ) := limUnder (𝓝[>] (0:ℝ)) (heat0 k a b)

lemma scale_tends {u : ℝ} (hu : 0 < u) :
    Tendsto (fun t => t/u) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · have h : Tendsto (fun t => t/u) (𝓝[>] (0:ℝ)) (𝓝 (0/u)) :=
      tendsto_nhdsWithin_of_tendsto_nhds ((continuousAt_id (x := (0:ℝ))).tendsto.div_const u)
    rwa [zero_div] at h
  · filter_upwards [self_mem_nhdsWithin] with t ht using div_pos ht hu

variable (ha : Regular n k C a) (hb : Regular n k C b)
include ha hb

omit [NeZero n] in
lemma axis_real (hy : 0 < y) :
    axis n (energy k a b 0) y = n * heat0 k a b y := by
  simpa only [height,sub_zero,div_one,heat0] using
    axis_heat n ha.summ hb.summ hb.bound hy (v := 0) (by simp)

lemma heat_limit : Tendsto (heat0 k a b) (𝓝[>] (0:ℝ)) (𝓝 (main k a b)) := by
  have h := (limit_energy ha hb (v := 0) (by simp)).div_const (n:ℂ)
  have h' : Tendsto (heat0 k a b) (𝓝[>] (0:ℝ)) (𝓝 (avg n (energy k a b 0)/n)) := by
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [axis_real ha hb ht,mul_div_cancel_left₀ _ (by exact_mod_cast NeZero.ne n)]
  rwa [main,h'.limUnder_eq]

lemma avg_real {t : ℝ} (ht : 0 < t) (hu : t < 1) :
    avg n (energy k a b t) = n * main k a b := by
  have hv : ‖(t:ℂ)‖ < 1 := by rwa [Complex.norm_real,Real.norm_of_nonneg ht.le]
  have h := ((heat_limit ha hb).comp (scale_tends (sub_pos.mpr hu))).const_mul (n:ℂ)
  apply tendsto_nhds_unique (limit_energy ha hb hv)
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [axis_heat n ha.summ hb.summ hb.bound hy hv,Function.comp_apply,heat0,
    Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_one,height]

lemma avg_heat (hv : ‖v‖ < 1) :
    avg n (energy k a b v) = n * main k a b := by
  let r := (1-‖v‖)/2
  have hr : 0 < r := by unfold r; linarith
  have h1 : r < 1 := by unfold r; linarith [norm_nonneg v]
  have h2 : v ∈ Metric.ball (0:ℂ) (1-r) := by
    rw [Metric.mem_ball,dist_zero_right]; unfold r; linarith
  have h3 : (0:ℂ) ∈ Metric.ball (0:ℂ) (1-r) := Metric.mem_ball_self (sub_pos.mpr h1)
  have hc : Tendsto Complex.ofReal (𝓝[>] (0:ℝ)) (𝓝[≠] (0:ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [Complex.ofReal_zero] using (Complex.continuous_ofReal.continuousWithinAt
        (x := (0:ℝ)) (s := Set.Ioi 0)).tendsto
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact (show (t:ℂ) ≠ 0 from Complex.ofReal_ne_zero.mpr (ne_of_gt ht))
  refine (avg_holo ha hb hr).eqOn_of_preconnected_of_frequently_eq
    (g := fun _ => n * main k a b) analyticOnNhd_const (convex_ball _ _).isPreconnected
    h3 (hc.frequently (Eventually.frequently ?_)) h2
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with t ht
  exact avg_real ha hb ht.1 ht.2

lemma heat_rate {A : ℝ} (hr : 0 < r) (hv : ‖v‖ ≤ 1-r) (hA : 2 ≤ A)
    (hc : diskCost k C r ≤ A) (hd : n*riseCost k C r ≤ A) (hn : (n:ℝ) ≤ A)
    (hy : 0 < y) (hu : y ≤ radius A) :
    ‖heat k a b (height y v) - main k a b‖ ≤ expense/A := by
  have h := rate_energy ha hb hr hv hA hc hd hn hy hu
  rw [avg_heat ha hb (by linarith : ‖v‖ < 1),← mul_sub,norm_mul,Complex.norm_natCast] at h
  exact (le_mul_of_one_le_left (norm_nonneg _) (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne n) : 1 ≤ (n:ℝ))).trans h

end DM
end

-- Projection
noncomputable section
namespace DM
open OGP Finset MeasureTheory Filter ZMod
open scoped Real Topology ComplexConjugate UpperHalfPlane

variable {q k : ℕ} [NeZero q] {a : ℕ → ℂ} {ψ : DirichletCharacter ℂ q}
  {C : ℝ}

def freq (q m j : ℕ) := (m:ℝ)*j/q

lemma osc_freq (m n : ℕ) (j : ZMod q) :
    osc n (freq q m j.val) = stdAddChar (j*(m:ZMod q)*(n:ZMod q)) := by
  have e := stdAddChar_coe (N := q) ((j.val:ℤ)*m*n)
  push_cast at e
  rw [natCast_zmod_val] at e
  rw [e,osc,freq]
  push_cast
  congr 1
  ring

def spectral (ψ : DirichletCharacter ℂ q) (j : ZMod q) := (q:ℂ)⁻¹ * 𝓕 (⇑ψ) j

lemma spectral_eq (ψ : DirichletCharacter ℂ q) (m n : ℕ) :
    ∑ j : ZMod q, spectral ψ j * osc n (freq q m j.val) = ψ m * ψ n := by
  have h := congrFun ((𝓕 : (ZMod q → ℂ) ≃ₗ[ℂ] _).symm_apply_apply (⇑ψ)) ((m:ZMod q)*n)
  rw [invDFT_apply,map_mul] at h
  simp only [smul_eq_mul,mul_sum] at h
  refine Eq.trans (sum_congr rfl (fun j _ => ?_)) h
  rw [spectral,osc_freq,mul_assoc j]
  ring

lemma spectral_le (ψ : DirichletCharacter ℂ q) (j : ZMod q) : ‖spectral ψ j‖ ≤ 1 := by
  rw [spectral,norm_mul,norm_inv,Complex.norm_natCast,dft_apply]
  have hq : 0 < (q:ℝ) := by exact_mod_cast NeZero.pos q
  rw [inv_mul_le_iff₀ hq,mul_one]
  refine le_trans (norm_sum_le _ _) (le_trans (b := ∑ _i : ZMod q, (1:ℝ))
    (sum_le_sum (fun i _ => ?_)) ?_)
  · rw [norm_smul,stdAddChar_apply,Circle.norm_coe,one_mul]
    exact ψ.norm_le_one _
  · simp

def twist (a : ℕ → ℂ) (ψ : DirichletCharacter ℂ q) (m : ℕ) := a m * ψ m

omit [NeZero q] in
lemma Fourier.twist (ha : Fourier a) (ψ : DirichletCharacter ℂ q) :
    Fourier (DM.twist a ψ) := by
  intro z hz
  refine Summable.of_norm_bounded (ha z hz).norm fun m => ?_
  unfold term DM.twist
  rw [mul_right_comm (a m),norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (ψ.norm_le_one _)

lemma twist_id (ha : Fourier a) (ψ : DirichletCharacter ℂ q) (m : ℕ) {z : ℂ}
    (hz : 0 < z.im) :
    ∑ j : ZMod q, spectral ψ j * series a (freq q m j.val + z) =
    ψ m * series (twist a ψ) z := by
  have h (j : ZMod q) : HasSum (fun n => spectral ψ j * term a (freq q m j.val + z) n)
      (spectral ψ j * series a (freq q m j.val + z)) :=
    (ha _ (by simpa using hz)).hasSum.mul_left _
  refine (hasSum_sum (s := univ) (fun i _ => h i)).unique ?_
  refine (((ha.twist ψ) z hz).hasSum.mul_left _).congr_fun fun n => ?_
  rw [← show (∑ j : ZMod q, spectral ψ j * osc n (freq q m j.val)) * term a z n =
      ∑ j : ZMod q, spectral ψ j * term a (freq q m j.val + z) n from by
        rw [sum_mul]
        exact sum_congr rfl fun j _ => by rw [shift_term]; ring, spectral_eq]
  unfold term twist
  ring

lemma twist_eq (ha : Fourier a) (ψ : DirichletCharacter ℂ q) {z : ℂ} (hz : 0 < z.im) :
    series (twist a ψ) z =
    ∑ j : ZMod q, spectral ψ j * series a (freq q 1 j.val + z) := by
  rw [twist_id ha ψ _ hz,Nat.cast_one,map_one,one_mul]


lemma Moderate.shift {F : ℂ → ℂ} (h : Moderate k C F) {z : ℂ} (hz : 0 < z.im) (x : ℝ) :
    DifferentiableAt ℂ (fun w : ℂ => F (x+w)) z := by
  exact DifferentiableAt.comp (f := fun w : ℂ => x+w) z
    (h.holo (x+z) (by simpa using hz)) (by fun_prop)

lemma Moderate.twist (h : Moderate k C (series a)) (ha : Fourier a)
    (ψ : DirichletCharacter ℂ q) : Moderate k (q*C) (series (twist a ψ)) := by
  have hq : 0 < (q:ℝ) := by exact_mod_cast NeZero.pos q
  refine ⟨mul_pos hq h.pos,fun z hz => ?_,fun z hz => ?_⟩
  · have he : series (DM.twist a ψ) =ᶠ[𝓝 z] fun w =>
        ∑ j : ZMod q, spectral ψ j * series a (freq q 1 j.val + w) := by
      filter_upwards [Complex.continuous_im.continuousAt.eventually (lt_mem_nhds hz)]
        with w hw using twist_eq ha ψ hw
    refine DifferentiableAt.congr_of_eventuallyEq ?_ he
    refine DifferentiableAt.fun_sum fun j _ => ?_
    exact (h.shift hz (freq q 1 j.val)).const_mul (spectral ψ j)
  · rw [twist_eq ha ψ hz]
    refine le_trans (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)) ?_
    rw [sum_mul]
    refine le_trans (sum_le_sum (g := fun _ => C) (fun j _ => ?_)) (by simp)
    rw [norm_mul,mul_assoc]
    refine le_trans (mul_le_of_le_one_left (by positivity) (spectral_le ψ j)) ?_
    simpa using h.growth (freq q 1 j.val + z) (by simpa using hz)

end DM
end
