import Mathlib

/-! Real spectral comparison for finite configurations. We use cyclic frequency
    throughout. The exponential and Poisson kernels interchange under the
    cosine transform. Subtracting two translates of an exponential gives
    a compact window whose spectrum is strictly positive at every frequency. -/
noncomputable section
open Real MeasureTheory Filter Finset
open scoped Classical Topology FourierTransform

namespace SpectralWindows

def wave (x t : ℝ) := cos (2*π*t*x)
def decay (u t : ℝ) := exp (-u * |t|)
def lorentz (u t : ℝ) := 2*u / (u^2 + (2*π*t)^2)
def CT (w : ℝ → ℝ) (x : ℝ) := ∫ t, w t * wave x t

variable {u : ℝ}

lemma decay_transform (hu : 0 < u) (x : ℝ) :
    𝓕 (fun t => (decay u t : ℂ)) x = (lorentz u x : ℂ) := by
  let a : ℂ := u - ↑(2*π*x) * Complex.I
  let b : ℂ := -↑u - ↑(2*π*x) * Complex.I
  let f (t : ℝ) := Complex.exp (↑(-2*π*t*x)*Complex.I) * ↑(decay u t)
  have ha : 0 < a.re := by simpa [a] using hu
  have hb : b.re < 0 := by simpa [b] using hu
  have hl : Set.EqOn f (fun t => Complex.exp (a*t)) (Set.Iic 0) := by
    intro t ht
    dsimp [f,decay,a]
    rw [abs_of_nonpos ht, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hr : Set.EqOn f (fun t => Complex.exp (b*t)) (Set.Ioi 0) := by
    intro t ht
    dsimp [f,decay,b]
    rw [abs_of_pos ht, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hi : Integrable f := by
    have l := (integrableOn_exp_mul_complex_Iic ha 0).congr_fun hl.symm measurableSet_Iic
    have r := (integrableOn_exp_mul_complex_Ioi hb 0).congr_fun hr.symm measurableSet_Ioi
    simpa using l.union r
  rw [Real.fourier_real_eq_integral_exp_smul]
  change (∫ t, f t) = _
  rw [← integral_add_compl (measurableSet_Iic (a := 0)) hi, Set.compl_Iic,
    setIntegral_congr_fun measurableSet_Iic hl, setIntegral_congr_fun measurableSet_Ioi hr,
    integral_exp_mul_complex_Iic ha, integral_exp_mul_complex_Ioi hb]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  have na : a ≠ 0 := fun e => (ne_of_gt ha) (by rw [e]; rfl)
  have nb : b ≠ 0 := fun e => (ne_of_lt hb) (by rw [e]; rfl)
  have hm : a*b = -↑(u^2 + (2*π*x)^2 : ℝ) := by
    dsimp [a,b]
    push_cast
    linear_combination (2 * ↑π * ↑x)^2 * Complex.I_sq
  unfold lorentz
  rw [Complex.ofReal_div, ← neg_eq_iff_eq_neg.mpr hm]
  push_cast
  field_simp
  dsimp [a,b]
  ring


lemma decay_int (hu : 0 < u) : Integrable (decay u) := by
  have l : IntegrableOn (decay u) (Set.Iic 0) :=
    (integrableOn_exp_mul_Iic hu 0).congr_fun (by
      intro t ht
      simp [decay,abs_of_nonpos (Set.mem_Iic.mp ht)]) measurableSet_Iic
  have r : IntegrableOn (decay u) (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_neg_of_pos hu) 0).congr_fun (by
      intro t ht
      simp [decay,abs_of_pos (Set.mem_Ioi.mp ht)]) measurableSet_Ioi
  simpa using l.union r

lemma lorentz_int (hu : 0 < u) : Integrable (lorentz u) := by
  have h := (integrable_inv_one_add_sq.comp_mul_left'
    (show 2*π/u ≠ 0 by positivity)).const_mul (2/u)
  refine h.congr (ae_of_all _ fun x => ?_)
  change 2/u * (1 + (2*π/u*x)^2)⁻¹ = _
  rw [lorentz, ← div_eq_mul_inv]
  field_simp

variable {w : ℝ → ℝ}

lemma CT_eq (hw : Integrable w) (x : ℝ) : CT w x = (𝓕 (fun t => (w t : ℂ)) x).re := by
  let f (t : ℝ) := Complex.exp (↑(-2*π*t*x)*Complex.I) * ↑(w t)
  have hi : Integrable f := by
    apply hw.norm.mono' (by
      exact (show Continuous (fun t : ℝ => Complex.exp (↑(-2*π*t*x)*Complex.I)) by
        fun_prop).aestronglyMeasurable.mul hw.ofReal.aestronglyMeasurable)
    exact ae_of_all _ fun t => by
      simp only [f, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, le_refl]
  rw [Real.fourier_real_eq_integral_exp_smul]
  change _ = RCLike.re (∫ t, f t)
  rw [← integral_re hi]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  change _ = (f t).re
  simp only [f,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.exp_ofReal_mul_I_re,mul_zero,sub_zero,neg_mul,cos_neg,wave,mul_comm (w t)]

lemma CT_decay (hu : 0 < u) (x : ℝ) : CT (decay u) x = lorentz u x := by
  rw [CT_eq (decay_int hu), decay_transform hu, Complex.ofReal_re]

lemma CT_lorentz (hu : 0 < u) (x : ℝ) : CT (lorentz u) x = decay u x := by
  have hc : Continuous (fun t => (decay u t : ℂ)) := by unfold decay; fun_prop
  have he := funext (decay_transform hu)
  have hf := hc.fourierInv_fourier_eq (decay_int hu).ofReal
    (he.symm ▸ (lorentz_int hu).ofReal)
  rw [he] at hf
  have h := congrFun hf (-x)
  rw [Real.fourierInv_eq_fourier_neg,neg_neg] at h
  rw [CT_eq (lorentz_int hu),h,Complex.ofReal_re]
  simp [decay]


lemma wave_comm (x t : ℝ) : wave x t = wave t x := by
  unfold wave; rw [mul_right_comm]

lemma wave_pair (x t c : ℝ) :
    wave x (t+c) + wave x (t-c) = 2 * wave c x * wave x t := by
  unfold wave
  rw [mul_add,add_mul,cos_add,mul_sub,sub_mul,cos_sub,mul_right_comm (2*π) c x]
  ring

lemma wave_int (hw : Integrable w) (x : ℝ) : Integrable (fun t => w t * wave x t) :=
  hw.mul_bdd (show Continuous (wave x) by unfold wave; fun_prop).aestronglyMeasurable
    (ae_of_all _ fun t => show ‖wave x t‖ ≤ 1 by rw [Real.norm_eq_abs]; apply abs_cos_le_one)

def shift (w : ℝ → ℝ) (c t : ℝ) := w (t-c) + w (t+c)

lemma shift_int (hw : Integrable w) (c : ℝ) : Integrable (shift w c) :=
  (hw.comp_sub_right c).add (hw.comp_add_right c)

lemma CT_shift (hw : Integrable w) (c x : ℝ) :
    CT (shift w c) x = 2 * wave c x * CT w x := by
  have l := wave_int (hw.comp_sub_right c) x
  have r := wave_int (hw.comp_add_right c) x
  unfold CT shift
  simp_rw [add_mul]
  rw [integral_add l r, ← integral_add_right_eq_self (fun t => w (t-c)*wave x t) c,
    ← integral_sub_right_eq_self (fun t => w (t+c)*wave x t) c,
    ← integral_add (l.comp_add_right c) (r.comp_sub_right c), ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  dsimp only
  rw [add_sub_cancel_right,sub_add_cancel,← mul_add,wave_pair]
  ring

lemma CT_modulate (hw : Integrable w) (c x : ℝ) :
    CT (fun t => w t * wave c t) x = shift (CT w) c x / 2 := by
  apply (eq_div_iff (by norm_num : (2:ℝ) ≠ 0)).mpr
  unfold CT shift
  rw [← integral_mul_const, ← integral_add (wave_int hw (x-c)) (wave_int hw (x+c))]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  dsimp only
  rw [← mul_add,add_comm (wave (x-c) t),wave_comm (x+c), wave_comm (x-c),
    wave_pair,wave_comm t x]
  ring


def q := exp (-1)
def window (u t : ℝ) := (1+q^2)*decay u t - q*shift (decay u) u⁻¹ t
def shape (u t : ℝ) := 1+q^2 - 2*q*wave u⁻¹ t
def density (u t : ℝ) := shape u t * lorentz u t

lemma q_bounds : 0 ≤ q ∧ q ≤ 1/2 := by
  unfold q
  rw [exp_neg]
  refine ⟨by positivity, ?_⟩
  rw [one_div]
  exact inv_anti₀ (by norm_num) (by linarith [add_one_le_exp 1])

lemma shape_bounds (u t : ℝ) : 1/4 ≤ shape u t ∧ shape u t ≤ 4 := by
  have hb : |wave u⁻¹ t| ≤ 1 := abs_cos_le_one _
  obtain ⟨l,r⟩ := abs_le.mp hb
  obtain ⟨h0,h1⟩ := q_bounds
  unfold shape
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left r h0]
  · nlinarith [mul_le_mul_of_nonneg_left l h0]

lemma window_int (hu : 0 < u) : Integrable (window u) :=
  ((decay_int hu).const_mul _).sub ((shift_int (decay_int hu) _).const_mul _)

lemma density_int (hu : 0 < u) : Integrable (density u) := by
  have h : Continuous (shape u) := by unfold shape wave; fun_prop
  exact (lorentz_int hu).bdd_mul h.aestronglyMeasurable (ae_of_all _ fun t =>
    show ‖shape u t‖ ≤ 4 by
      rw [Real.norm_of_nonneg ((show (0:ℝ) ≤ 1/4 by norm_num).trans (shape_bounds u t).1)]
      exact (shape_bounds u t).2)

lemma CT_window (hu : 0 < u) (x : ℝ) : CT (window u) x = density u x := by
  unfold CT window
  simp_rw [sub_mul,mul_assoc]
  rw [integral_sub ((wave_int (decay_int hu) x).const_mul _)
    ((wave_int (shift_int (decay_int hu) u⁻¹) x).const_mul _),integral_const_mul,integral_const_mul]
  change (1+q^2)*CT (decay u) x - q*CT (shift (decay u) u⁻¹) x = _
  rw [CT_shift (decay_int hu),CT_decay hu]
  unfold density shape
  ring

lemma CT_density (hu : 0 < u) (x : ℝ) : CT (density u) x = window u x := by
  have hd : density u = fun t => (1+q^2)*lorentz u t -
      2*q*(lorentz u t * wave u⁻¹ t) := by
    funext t; unfold density shape; ring
  rw [hd]
  have hi := lorentz_int hu
  unfold CT
  simp_rw [sub_mul,mul_assoc (1+q^2),mul_assoc (2*q)]
  rw [integral_sub ((wave_int hi x).const_mul _)
    ((wave_int (wave_int hi u⁻¹) x).const_mul _),integral_const_mul,integral_const_mul]
  change (1+q^2)*CT (lorentz u) x -
    2*q*CT (fun t => lorentz u t * wave u⁻¹ t) x = _
  rw [CT_modulate hi, funext (CT_lorentz hu)]
  unfold window
  ring


lemma window_cont (u : ℝ) : Continuous (window u) := by
  unfold window shift decay
  fun_prop

lemma window_bound (hu : 0 < u) (x : ℝ) : |window u x| ≤ 4 := by
  have hb (t : ℝ) : decay u t ∈ Set.Icc 0 1 :=
    ⟨(exp_pos _).le, exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu.le)
      (abs_nonneg _))⟩
  obtain ⟨h0,h1⟩ := q_bounds
  have h : shift (decay u) u⁻¹ x ∈ Set.Icc 0 2 :=
    ⟨add_nonneg (hb _).1 (hb _).1, by unfold shift; linarith [(hb (x-u⁻¹)).2,(hb (x+u⁻¹)).2]⟩
  have s : q^2 ≤ 1 := by nlinarith
  unfold window
  apply abs_le.mpr
  constructor
  · nlinarith [mul_nonneg (show 0 ≤ 1+q^2 by positivity) (hb x).1,
      mul_le_mul_of_nonneg_left h.2 h0]
  · nlinarith [mul_nonneg h0 h.1, mul_le_mul_of_nonneg_left (hb x).2
      (show 0 ≤ 1+q^2 by positivity)]

lemma window_even (u x : ℝ) : window u (-x) = window u x := by
  simp only [window,shift,decay,abs_neg,show -x-u⁻¹ = -(x+u⁻¹) by ring,
    show -x+u⁻¹ = -(x-u⁻¹) by ring]
  ring

lemma window_far (hu : 0 < u) {x : ℝ} (hx : u⁻¹ ≤ x) : window u x = 0 := by
  have hp := (inv_pos.mpr hu).le
  have hx' := hp.trans hx
  unfold window shift decay
  rw [abs_of_nonneg hx',abs_of_nonneg (sub_nonneg.mpr hx),abs_of_nonneg (add_nonneg hx' hp)]
  have h : q * exp (-u * (x-u⁻¹)) = exp (-u*x) := by
    rw [q,← exp_add,mul_sub,neg_mul u u⁻¹,mul_inv_cancel₀ hu.ne']
    congr 1; ring
  have h' : exp (-u*(x+u⁻¹)) = q * exp (-u*x) := by
    rw [q,← exp_add,mul_add,neg_mul u u⁻¹,mul_inv_cancel₀ hu.ne']
    congr 1; ring
  rw [h',mul_add q,h]
  ring

lemma window_cpt (hu : 0 < u) : HasCompactSupport (window u) := by
  apply HasCompactSupport.intro (isCompact_Icc (a := -u⁻¹) (b := u⁻¹))
  intro x hx
  rcases le_or_gt u⁻¹ x with h|h
  · exact window_far hu h
  rw [← window_even]
  exact window_far hu (by linarith [not_le.mp fun h' => hx ⟨h',h.le⟩])


section Energies

variable {ι : Type*} [Fintype ι] (x a : ι → ℝ)

/-- Quadratic form of the kernel on any signed configuration. -/
def energy (f : ℝ → ℝ) :=
  ∑ i, ∑ j, a i * a j * f (x i - x j)

lemma energy_wave (t : ℝ) : 0 ≤ energy x a (wave t) := by
  let c (i : ι) := a i * cos (2*π*t*x i)
  let s (i : ι) := a i * sin (2*π*t*x i)
  suffices energy x a (wave t) = (∑ i, c i)^2 + (∑ i, s i)^2 by
    rw [this]
    positivity
  unfold energy
  rw [sq,sq,sum_mul,sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [wave_comm t,wave,mul_sub,cos_sub]
  unfold c s
  ring

lemma energy_spectral (hw : Integrable w) :
    Integrable (fun t => w t * energy x a (wave t)) ∧
    (∫ t, w t * energy x a (wave t)) = energy x a (CT w) := by
  let f (i j : ι) (t : ℝ) := (a i * a j) * (w t * wave (x i - x j) t)
  have hi (i j : ι) : Integrable (f i j) := (wave_int hw _).const_mul _
  have he : (fun t => w t * energy x a (wave t)) = fun t => ∑ i, ∑ j, f i j t := by
    funext t
    unfold energy
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    unfold f; rw [wave_comm t]; ring
  rw [he]
  have hr (i : ι) : Integrable (fun t => ∑ j, f i j t) :=
    integrable_finsetSum _ (fun j _ => hi i j)
  refine ⟨integrable_finsetSum _ (fun i _ => hr i), ?_⟩
  rw [integral_finsetSum _ (fun i _ => hr i)]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  exact sum_congr rfl fun j _ => integral_const_mul _ _

lemma energy_pos (hw : Integrable w) (hn : ∀ t, 0 ≤ w t) :
    0 ≤ energy x a (CT w) := by
  rw [← (energy_spectral x a hw).2]
  exact integral_nonneg fun t => mul_nonneg (hn t) (energy_wave x a t)

lemma energy_le {v : ℝ → ℝ} (hw : Integrable w) (hv : Integrable v)
    (k : ℝ) (h : ∀ t, w t ≤ k * v t) :
    energy x a (CT w) ≤ k * energy x a (CT v) := by
  obtain ⟨lw,ew⟩ := energy_spectral x a hw
  obtain ⟨lv,ev⟩ := energy_spectral x a hv
  rw [← ew, ← ev, ← integral_const_mul]
  refine integral_mono lw (lv.const_mul _) fun t => ?_
  dsimp only
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h t) (energy_wave x a t)

end Energies


def budget := 2*(1+40*π^2)
lemma budget_pos : 0 < budget := by unfold budget; positivity

lemma decay_second {A : ℝ} (hu : 0 < u) (hA : 1 ≤ A*u) (t : ℝ) :
    decay A t * t^2 ≤ 4 * u^2 := by
  have h0 : |t| ≤ u * (A*|t|) := by
    rw [← mul_assoc,mul_comm u]
    exact le_mul_of_one_le_left (abs_nonneg _) hA
  have h1 : |t| ≤ 2*u * exp (A*|t|/2) := by
    linarith [mul_le_mul_of_nonneg_left (add_one_le_exp (A*|t|/2)) hu.le]
  have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [sq_abs,mul_pow,← Real.exp_nat_mul,show ↑(2:ℕ)*(A*|t|/2) = A*|t| by push_cast; ring] at h2
  rw [decay,neg_mul,exp_neg,inv_mul_eq_div,div_le_iff₀ (exp_pos _)]
  exact h2.trans_eq (by ring)

lemma density_majorant {A : ℝ} (hu : 0 < u) (hA : 1 ≤ A*u) {t r : ℝ} (h : |t-r| ≤ u) :
    decay A t ≤ (budget*u) * density u r := by
  have hA' : 0 < A := pos_of_mul_pos_left (lt_of_lt_of_le zero_lt_one hA) hu.le
  have hd : decay A t ≤ 1 := exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hA'.le) (abs_nonneg _))
  have hd' : 0 ≤ decay A t := (exp_pos _).le
  have e : decay A t * u^2 ≤ u^2 := mul_le_of_le_one_left (sq_nonneg _) hd
  have hf : r^2 ≤ 2*(t^2+u^2) := by
    have hc := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs] at hc
    linarith [sq_nonneg (2*t-r)]
  have he : decay A t * r^2 ≤ 10*u^2 := by
    linarith [mul_le_mul_of_nonneg_left hf hd',decay_second hu hA t]
  rw [density,lorentz,← mul_assoc,← mul_div_assoc,le_div_iff₀ (by positivity)]
  calc
    _ ≤ u^2 + 4*π^2*(10*u^2) := by
      rw [mul_add,show (2*π*r)^2 = 4*π^2*r^2 by ring, mul_left_comm (decay A t)]
      gcongr
    _ = budget*u * (1/4) * (2*u) := by unfold budget; ring
    _ ≤ _ := by have := budget_pos; gcongr; exact (shape_bounds u r).1

lemma shift_comparison {A : ℝ} (hu : 0 < u) (hA : 1 ≤ A*u)
    {ξ c : ℝ} (hc : |ξ-c| ≤ u) (t : ℝ) :
    shift (decay A) ξ t ≤ (budget*u)*shift (density u) c t := by
  unfold shift
  rw [mul_add]
  exact add_le_add
    (density_majorant hu hA (by rwa [show t-ξ-(t-c) = -(ξ-c) by ring,abs_neg]))
    (density_majorant hu hA (by rwa [show t+ξ-(t+c) = ξ-c by ring]))


def test (u c t : ℝ) := window u t * wave c t
def peak (L ξ t : ℝ) := cos (2*π*ξ*t) / (1+(t/L)^2) / L

lemma test_cont (u c : ℝ) : Continuous (test u c) :=
  (window_cont u).mul (show Continuous (wave c) by unfold wave; fun_prop)

lemma test_cpt (hu : 0 < u) (c : ℝ) : HasCompactSupport (test u c) :=
  (window_cpt hu).mul_right

lemma test_bound (hu : 0 < u) (c t : ℝ) : |test u c t| ≤ 4 := by
  rw [test,abs_mul]
  exact (mul_le_mul_of_nonneg_left (show |wave c t| ≤ 1 from abs_cos_le_one _)
    (abs_nonneg _)).trans (by rw [mul_one]; exact window_bound hu t)

lemma peak_eq {L : ℝ} (hL : 0 < L) (ξ t : ℝ) :
    peak L ξ t = π * (lorentz (2*π*L) t * wave ξ t) := by
  rw [peak,lorentz,wave_comm,wave]
  field_simp

lemma shifted_energy {ι : Type*} [Fintype ι] (x a : ι → ℝ)
    (hw : Integrable w) (c : ℝ) :
    energy x a (CT (shift w c)) = 2*energy x a (fun t => CT w t * wave c t) := by
  unfold energy
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [CT_shift hw]
  ring

/-- Moving frequencies and arbitrary signed weights are allowed. The radius
    of the frequency neighbourhood equals the inverse window width. -/
theorem finite_comparison {ι : Type*} [Fintype ι] (x a : ι → ℝ)
    {L ξ c : ℝ} (hu : 0 < u) (hL : 0 < L)
    (hb : 1 ≤ (2*π*L)*u) (hc : |ξ-c| ≤ u) :
    0 ≤ energy x a (peak L ξ) ∧
      energy x a (peak L ξ) ≤ (π*budget*u)*energy x a (test u c) := by
  have ht : 0 < 2*π*L := by positivity
  have hd := decay_int ht
  have hw := density_int hu
  have hl := energy_pos x a (shift_int hd ξ)
    (fun t => add_nonneg (exp_pos _).le (exp_pos _).le)
  have hh := energy_le x a (shift_int hd ξ) (shift_int hw c)
    (budget*u) (shift_comparison hu hb hc)
  rw [shifted_energy _ _ hd, funext (CT_decay ht)] at hl hh
  rw [shifted_energy _ _ hw, funext (CT_density hu)] at hh
  have he : energy x a (peak L ξ) =
      π * energy x a (fun t => lorentz (2*π*L) t * wave ξ t) := by
    unfold energy
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [peak_eq hL]; ring
  rw [he]
  refine ⟨mul_nonneg pi_pos.le (by linarith), ?_⟩
  rw [mul_assoc π budget, mul_assoc π]
  exact mul_le_mul_of_nonneg_left (by unfold test; linarith) pi_pos.le


/-- Pointwise bounds on fixed compactly supported windows exclude moving
    concentrations, uniformly on a compact set of frequencies. No
    separation, positivity of charges or prescribed growth rate is used. -/
theorem vanishing {α : Type*} {l : Filter α} {ι : α → Type*} [∀ m, Fintype (ι m)]
    (x a : ∀ m, ι m → ℝ) (W : α → ℝ) (hW : ∀ᶠ m in l, 0 < W m)
    {K : Set ℝ} (hK : IsCompact K)
    (h : ∀ c ∈ K, ∃ B : ℝ, 0 < B ∧ ∀ u : ℝ, 0 < u → u ≤ 1 →
      ∀ᶠ m in l, energy (x m) (a m) (test u c) / W m < B)
    {L ξ : α → ℝ} (hL : Tendsto L l atTop) (hf : ∀ᶠ m in l, ξ m ∈ K) :
    Tendsto (fun m => energy (x m) (a m) (peak (L m) (ξ m)) / W m) l (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let P (s : Set ℝ) := ∀ᶠ m in l, ∀ z ∈ s,
    dist (energy (x m) (a m) (peak (L m) z) / W m) 0 < ε
  suffices pk : P K from (pk.and hf).mono fun _ h' => h'.1 _ h'.2
  refine hK.induction_on (p := P) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun _ _ he => False.elim he
  · intro s t hs ht
    exact ht.mono fun m hm z hz => hm z (hs hz)
  · intro s t hs ht
    exact (hs.and ht).mono fun m hm z hz =>
      hz.elim (hm.1 z) (hm.2 z)
  intro c hc
  obtain ⟨B,hB,hc'⟩ := h c hc
  have hp := budget_pos
  let u := min 1 (ε/(π*budget*B))
  have hu : 0 < u := by unfold u; positivity
  have he : π*budget*u * B ≤ ε := by
    rw [mul_right_comm]
    exact (le_div_iff₀' (by positivity : 0 < π*budget*B)).mp (min_le_right _ _)
  refine ⟨Metric.ball c u, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds c hu), ?_⟩
  have hA : Tendsto (fun m => 2*π*L m*u) l atTop :=
    (hL.const_mul_atTop (by positivity : (0:ℝ) < 2*π)).atTop_mul_const hu
  filter_upwards [hA.eventually (eventually_ge_atTop 1),hL.eventually (eventually_gt_atTop 0),
    hW,hc' u hu (min_le_left _ _)] with m hA' hL' hW' hm
  intro z hz
  rw [Metric.mem_ball, Real.dist_eq] at hz
  obtain ⟨h0,h1⟩ := finite_comparison (x m) (a m) hu hL' hA' hz.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg h0 hW'.le)]
  apply (div_le_div_of_nonneg_right h1 hW'.le).trans_lt
  rw [mul_div_assoc]
  exact (mul_lt_mul_of_pos_left hm (by positivity : 0 < π*budget*u)).trans_le he


lemma test_integral {g : ℝ → ℝ} (hg : Integrable g) (hu : 0 < u)
    (hu' : u ≤ 1) {c : ℝ} (hc : c ≠ 0) :
    (∫ t, test u c t * (1-g t)) ≤ 8/(2*π*c)^2 + ∫ t, 4*|g t| := by
  have hi : Integrable (test u c) := wave_int (window_int hu) c
  have hb (t : ℝ) : ‖test u c t‖ ≤ 4 := by
    rw [Real.norm_eq_abs]; exact test_bound hu _ _
  have hi' : Integrable (fun t => test u c t * g t) :=
    hg.bdd_mul (test_cont _ _).aestronglyMeasurable (ae_of_all _ hb)
  simp_rw [mul_sub,mul_one]
  rw [integral_sub hi hi',sub_eq_add_neg]
  apply add_le_add
  · change CT (window u) c ≤ _
    rw [CT_window hu,density,lorentz,← mul_div_assoc]
    have h0 : 0 < (2*π*c)^2 := by positivity
    refine div_le_div₀ (by norm_num) ?_ h0 (le_add_of_nonneg_left (sq_nonneg u))
    exact (mul_le_mul_of_nonneg_right (shape_bounds u c).2 (by positivity :
      0 ≤ 2*u)).trans (by linarith)
  · apply (neg_le_abs _).trans
    rw [← Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le (hg.abs.const_mul _)
    exact ae_of_all _ fun t => by
      rw [norm_mul,← Real.norm_eq_abs (g t)]
      exact mul_le_mul_of_nonneg_right (hb t) (norm_nonneg _)

def pairs {m : ℕ} (x : Fin m → ℝ) (f : ℝ → ℝ) :=
  (∑ i, ∑ j ∈ Finset.univ.erase i, f (x i - x j)) / (m:ℝ)

lemma diagonal {m : ℕ} (hm : 0 < m) (x : Fin m → ℝ) (f : ℝ → ℝ) :
    energy x (fun _ => 1) f / m = pairs x f + f 0 := by
  have he : energy x (fun _ => 1) f =
      ∑ i, ((∑ j ∈ Finset.univ.erase i, f (x i - x j)) + f 0) := by
    simp only [energy,one_mul]
    refine sum_congr rfl fun i _ => ?_
    simp
  rw [he,sum_add_distrib,add_div]
  simp [pairs,hm.ne']

theorem pair_limit (x : ∀ m : ℕ, Fin m → ℝ) {g : ℝ → ℝ} (hg : Integrable g)
    (h : ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun m => pairs (x m) f) atTop (𝓝 (∫ t, f t * (1-g t))))
    {K : Set ℝ} (hK : IsCompact K) (h0 : 0 ∉ K)
    {L ξ : ℕ → ℝ} (hL : Tendsto L atTop atTop) (hf : ∀ᶠ m in atTop, ξ m ∈ K) :
    Tendsto (fun m => energy (x m) (fun _ => 1) (peak (L m) (ξ m)) / m)
      atTop (𝓝 0) := by
  refine vanishing x (fun _ _ => 1) (fun m => (m:ℝ)) ?_ hK ?_ hL hf
  · filter_upwards [eventually_gt_atTop 0] with m hm using by exact_mod_cast hm
  intro c hc
  let V := 8/(2*π*c)^2 + ∫ t, 4*|g t|
  refine ⟨|V|+5, by positivity, ?_⟩
  intro u hu hu'
  have hc' : c ≠ 0 := fun he => h0 (he ▸ hc)
  have hl := test_integral hg hu hu' hc'
  have hlt : (∫ t, test u c t*(1-g t)) < |V|+1 :=
    (hl.trans (le_abs_self V)).trans_lt (by linarith)
  have ht := (h _ (test_cont u c) (test_cpt hu c)).eventually (gt_mem_nhds hlt)
  filter_upwards [ht,eventually_gt_atTop 0] with m hm hm'
  rw [diagonal hm']
  linarith [(abs_le.mp (test_bound hu c 0)).2]


lemma sinc_int : Integrable (fun t : ℝ => Real.sinc (π*t)^2) := by
  have hc : Continuous (fun t : ℝ => Real.sinc (π*t)^2) :=
    (continuous_sinc.comp (continuous_const.mul continuous_id')).pow 2
  refine (integrable_inv_one_add_sq.const_mul 2).mono' hc.aestronglyMeasurable
    (ae_of_all _ fun t => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), ← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  have h1 : Real.sinc (π*t)^2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) (abs_sinc_le_one (π*t)) 2
  rcases eq_or_ne t 0 with rfl|ht
  · simp
  have h2 : (Real.sinc (π*t)*t)^2 ≤ 1 := by
    rw [sinc_of_ne_zero (mul_ne_zero pi_pos.ne' ht),← div_div,div_mul_cancel₀ _ ht,
      div_pow,div_le_iff₀ (by positivity)]
    nlinarith [pi_gt_three, sin_sq_le_one (π*t)]
  nlinarith

end SpectralWindows

end

open SpectralWindows

theorem Conjectures.TriangleLogSaving.Nd03 : (open scoped Classical in
open MeasureTheory Filter Topology in
let pts := fun (M : ℕ) (x : Fin M → ℝ) =>
  Function.Injective x ∧ ∀ i, 0 ≤ x i ∧ x i ≤ M
let sinc := fun t : ℝ => if t = 0 then 1 else Real.sin (Real.pi*t)/(Real.pi*t)
∀ x : (M : ℕ) → Fin M → ℝ, (∀ M ≥ 3, pts M (x M)) →
 (∀ g : ℝ → ℝ, Continuous g → HasCompactSupport g →
  Tendsto (fun M : ℕ =>
    (∑ i, ∑ j ∈ Finset.univ.erase i, g (x M i - x M j)) / (M:ℝ))
    atTop (𝓝 (∫ u : ℝ, g u * (1 - sinc u ^ 2)))) →
 ∀ a b : ℝ, 0 < a → a ≤ b → ∀ L ξ : ℕ → ℝ,
 Tendsto L atTop atTop → (∀ M, a ≤ ξ M ∧ ξ M ≤ b) →
 Tendsto (fun M : ℕ =>
   (∑ i, ∑ j, Real.cos (2*Real.pi*ξ M*(x M i - x M j)) /
    (1+((x M i - x M j)/L M)^2)) / ((M:ℝ)*L M)) atTop (𝓝 0)) := by
  intro pts sinc x _ h a b ha _ L ξ hL hf
  have hs : ∀ t, sinc t = Real.sinc (Real.pi*t) := by
    intro t
    by_cases ht : t = 0
    · simp [ht,sinc]
    · simp only [sinc,ht, ↓reduceIte,Real.sinc_of_ne_zero (mul_ne_zero Real.pi_pos.ne' ht)]
  have h0 : (0:ℝ) ∉ Set.Icc a b := fun h' => ha.not_ge h'.1
  have hh := pair_limit x sinc_int (by
    intro f hc hp
    simpa only [pairs,hs] using h f hc hp) isCompact_Icc h0 hL
      (Filter.Eventually.of_forall hf)
  refine hh.congr' (Filter.Eventually.of_forall fun m => ?_)
  dsimp only [energy,peak]
  simp only [one_mul, ← Finset.sum_div]
  rw [div_div, mul_comm (L m)]
