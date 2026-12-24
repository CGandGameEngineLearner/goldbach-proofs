import Mathlib
import Conjectures.TriangleLogSaving.Nd03

/-! A converse to finite spectral comparison. The argument repeatedly
    integrates out one point. This avoids measure products of growing
    dimension, and does not require any estimate on Riemann sums. -/
noncomputable section
open MeasureTheory Filter Finset
open scoped Topology Classical

namespace KernelPositivity

def avg (f : ℝ → ℝ) : ℝ := ∫ x in Set.Icc (0:ℝ) 1, f x

lemma avg_const (a : ℝ) : avg (fun _ => a) = a := by
  simp [avg, Real.volume_real_Icc]

lemma avg_add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    avg (fun t => f t + g t) = avg f + avg g :=
  integral_add (hf.integrableOn_Icc) (hg.integrableOn_Icc)

lemma avg_mul (a : ℝ) (f : ℝ → ℝ) : avg (fun t => a * f t) = a * avg f :=
  integral_const_mul _ _

lemma avg_sum {n : ℕ} {f : Fin n → ℝ → ℝ} (hf : ∀ i, Continuous (f i)) :
    avg (fun t => ∑ i, f i t) = ∑ i, avg (f i) :=
  integral_finsetSum _ (fun i _ => (hf i).integrableOn_Icc)

def cost (F : ℝ → ℝ → ℝ) {n : ℕ} (x : Fin n → ℝ) := ∑ i, ∑ j, F (x i) (x j)

lemma cost_cons {F : ℝ → ℝ → ℝ} (hs : ∀ x y, F x y = F y x)
    {n : ℕ} (x : Fin n → ℝ) (t : ℝ) :
    cost F (Fin.cons t x) = cost F x + 2 * (∑ i, F (x i) t) + F t t := by
  unfold cost
  simp_rw [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, hs t, sum_add_distrib]
  ring

def row (F : ℝ → ℝ → ℝ) (x : ℝ) := avg (F x)

lemma row_cont {F : ℝ → ℝ → ℝ} (hc : Continuous (Function.uncurry F)) :
    Continuous (row F) :=
  continuous_parametric_integral_of_continuous hc isCompact_Icc


/-- If every finite cost is nonnegative, the average over a square is
    nonnegative. A bounded diagonal would also suffice. -/
lemma avg_nonneg {F : ℝ → ℝ → ℝ} (hc : Continuous (Function.uncurry F))
    (hs : ∀ x y, F x y = F y x) (d : ℝ) (hd : ∀ t, F t t = d)
    (hp : ∀ n (x : Fin n → ℝ), 0 ≤ cost F x) :
    0 ≤ avg (row F) := by
  let B := avg (row F)
  have h (r n : ℕ) (x : Fin n → ℝ) :
      0 ≤ cost F x + 2*r*(∑ i, row F (x i)) + r*d + r*((r:ℝ)-1)*B := by
    induction r generalizing n with
    | zero => simpa using hp n x
    | succ r ih =>
      let A := cost F x + (r+1:ℝ)*d + 2*r*(∑ i, row F (x i)) + r*((r:ℝ)-1)*B
      let g (t : ℝ) := ∑ i, F (x i) t
      have ht (i) : Continuous (F (x i)) := hc.comp (continuous_const.prodMk continuous_id)
      have hg : Continuous g := continuous_finsetSum _ fun i _ => ht i
      have hu : 0 ≤ avg (fun t => A + 2*g t + (2*r)*row F t) := by
        apply integral_nonneg
        intro t
        have hi := ih _ (Fin.cons t x)
        rw [cost_cons hs,hd,Fin.sum_univ_succ,Fin.cons_zero] at hi
        simp only [Fin.cons_succ] at hi
        dsimp [A,g]
        linarith
      have he : avg g = ∑ i, row F (x i) := avg_sum ht
      rw [avg_add (f:=fun t => A+2*g t) (g:=fun t => 2*r*row F t)
          (by fun_prop) (continuous_const.mul (row_cont hc)),
        avg_add (f:=fun _ => A) (g:=fun t => 2*g t) continuous_const (by fun_prop),
        avg_const,avg_mul,avg_mul,he] at hu
      push_cast
      dsimp only [A,B] at *
      linarith
  by_contra! he
  obtain ⟨n, hn⟩ := exists_nat_gt (d / -B)
  have hh := h (n+1) 0 Fin.elim0
  simp [cost] at hh
  have hne : 0 < -B := neg_pos.mpr he
  have ht := (div_lt_iff₀ hne).mp hn
  nlinarith [mul_pos (show (0:ℝ) < n+1 by positivity)
    (sub_pos.mpr ht)]


variable {k : ℝ → ℝ}

def box (k : ℝ → ℝ) (T s t : ℝ) := k (T * (s-t))

lemma scale_row {T : ℝ} (hT : 0 < T) (s : ℝ) :
    T * row (box k T) s = ∫ t in Set.Ioc (T*(s-1)) (T*s), k t := by
  unfold row avg box
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_sub_left (fun t => k (T*t)),
    intervalIntegral.integral_comp_mul_left k hT.ne',sub_zero,
    intervalIntegral.integral_of_le (by nlinarith),smul_eq_mul,mul_inv_cancel_left₀ hT.ne']

lemma row_limit (hi : Integrable k) {s : ℝ} (hs : s ∈ Set.Ioo 0 1) :
    Tendsto (fun T : ℝ => T * row (box k T) s) atTop (𝓝 (∫ t, k t)) := by
  let I := fun T : ℝ => Set.Ioc (T*(s-1)) (T*s)
  have hmono : Monotone I := fun a b hab =>
    Set.Ioc_subset_Ioc (mul_le_mul_of_nonpos_right hab (sub_nonpos.mpr hs.2.le))
      (mul_le_mul_of_nonneg_right hab hs.1.le)
  have hall : (⋃ T, I T) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro y
    have hl := tendsto_id.atTop_mul_const_of_neg (sub_neg.mpr hs.2)
    have hr := tendsto_id.atTop_mul_const hs.1
    obtain ⟨T,ht⟩ := ((hl.eventually (eventually_lt_atBot y)).and
      (hr.eventually (eventually_ge_atTop y))).exists
    exact Set.mem_iUnion.mpr ⟨T,ht⟩
  have h := tendsto_setIntegral_of_monotone (fun _ => measurableSet_Ioc) hmono hi.integrableOn
  rw [hall,setIntegral_univ] at h
  exact h.congr' ((eventually_gt_atTop 0).mono fun T hT => (scale_row hT _).symm)


/-- An even integrable continuous kernel need only be tested on unweighted
    finite configurations to force its integral to be nonnegative. -/
theorem integral_nonnegative (hc : Continuous k) (hi : Integrable k)
    (he : ∀ t, k (-t) = k t) (hp : ∀ n (x : Fin n → ℝ), 0 ≤ ∑ i, ∑ j, k (x i - x j)) :
    0 ≤ ∫ t, k t := by
  have hb (T : ℝ) : Continuous (Function.uncurry (box k T)) := by
    unfold Function.uncurry box
    fun_prop
  have hT (T : ℝ) : 0 ≤ avg (row (box k T)) := by
    refine avg_nonneg (hb T) ?_ (k 0) (by simp [box]) ?_
    · intro s t
      rw [box, box, ← he, ← mul_neg, neg_sub]
    · intro n x
      simpa only [cost, box, mul_sub] using hp n (fun i => T*x i)
  have hm : Tendsto (fun T : ℝ => avg (fun s => T*row (box k T) s))
      atTop (𝓝 (avg (fun _ => ∫ t, k t))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => ∫ t, ‖k t‖) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun T =>
        (continuous_const.mul (row_cont (hb T))).aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop 0] with T ht
      refine ae_of_all _ fun s => ?_
      rw [scale_row ht]
      exact (norm_integral_le_integral_norm _).trans
        (setIntegral_le_integral hi.norm (ae_of_all _ fun _ => norm_nonneg _))
    · exact continuous_const.integrableOn_Icc
    · rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
      exact (ae_restrict_mem measurableSet_Ioo).mono fun s hs => row_limit hi hs
  rw [avg_const] at hm
  apply ge_of_tendsto hm
  filter_upwards [eventually_gt_atTop 0] with T ht
  rw [avg_mul]
  exact mul_nonneg ht.le (hT T)

end KernelPositivity

end

noncomputable section
open Real MeasureTheory Finset Filter
open scoped Classical Topology FourierTransform ComplexConjugate
open SpectralWindows KernelPositivity

namespace TentSpectrum

variable {f g : ℝ → ℝ}

lemma cosine_inversion (hc : Continuous f) (hi : Integrable f)
    (he : ∀ t, f (-t) = f t) (ht : Integrable (CT f)) : CT (CT f) = f := by
  have hf : 𝓕 (fun t => (f t : ℂ)) = fun t => (CT f t : ℂ) := by
    funext x
    rw [CT_eq hi]
    symm
    apply Complex.conj_eq_iff_re.mp
    rw [Real.fourier_real_eq_integral_exp_smul, ← integral_conj]
    refine Eq.trans ?_ (integral_neg_eq_self _ _)
    apply integral_congr_ae
    filter_upwards with t
    simp only [he,smul_eq_mul,map_mul,Complex.conj_ofReal,← Complex.exp_conj,Complex.conj_I]
    congr 2
    push_cast
    ring
  have hc' : Continuous (fun t => (f t : ℂ)) := by fun_prop
  have hh := hc'.fourierInv_fourier_eq hi.ofReal (hf.symm ▸ ht.ofReal)
  rw [hf] at hh
  funext t
  have h := congrFun hh (-t)
  rw [Real.fourierInv_eq_fourier_neg,neg_neg] at h
  rw [CT_eq ht,h,Complex.ofReal_re,he]

lemma cosine_nonneg (hc : Continuous f) (hi : Integrable f) (he : ∀ t, f (-t) = f t)
    (hp : ∀ n (x a : Fin n → ℝ), 0 ≤ energy x a f) (z : ℝ) :
    0 ≤ CT f z := by
  have hw : Continuous (wave z) := by unfold wave; fun_prop
  refine integral_nonnegative (hc.mul hw) (wave_int hi z) ?_ ?_
  · intro t
    simp [he,wave]
  intro n x
  let a (i) := cos (2*π*z*x i)
  let b (i) := sin (2*π*z*x i)
  refine (add_nonneg (hp _ x a) (hp _ x b)).trans_eq ?_
  unfold energy
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [wave_comm z,wave,mul_sub,cos_sub]
  unfold a b; ring

/-- For integrable Fourier pairs, a quadratic inequality over all weighted
    atomic configurations is equivalent to a pointwise spectral inequality. -/
theorem criterion (hf : Continuous f) (hg : Continuous g)
    (hi : Integrable f) (hj : Integrable g)
    (he : ∀ t, f (-t) = f t) (hd : ∀ t, g (-t) = g t)
    (hu : Integrable (CT f)) (hv : Integrable (CT g)) (C : ℝ) :
    (∀ n (x a : Fin n → ℝ), energy x a f ≤ C*energy x a g) ↔
      ∀ t, CT f t ≤ C*CT g t := by
  constructor
  · intro h z
    let k := fun t => C*g t - f t
    have hpos : ∀ n (x a : Fin n → ℝ), 0 ≤ energy x a k := by
      intro n x a
      refine (sub_nonneg.mpr (h n x a)).trans_eq ?_
      simp only [energy,mul_sum,← sum_sub_distrib]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      unfold k; ring
    have hct := cosine_nonneg (f:=k) (by unfold k; fun_prop) ((hj.const_mul _).sub hi)
      (fun t => by simp [k,hd,he]) hpos z
    unfold CT k at hct
    simp_rw [sub_mul,mul_assoc] at hct
    rw [integral_sub ((wave_int hj z).const_mul _) (wave_int hi z),
      integral_const_mul] at hct
    exact sub_nonneg.mp hct
  · intro h n x a
    have hct := energy_le x a hu hv C h
    rwa [cosine_inversion hf hi he hu, cosine_inversion hg hj hd hv] at hct


def tent (r x : ℝ) := max (1-|x|/r) 0 / r
def sync (r t : ℝ) := Real.sinc (π*(r*t)) ^ 2
def pool (t : ℝ) := 1 / (π*(1+t^2))

variable {r : ℝ}

lemma tent_cont (r : ℝ) : Continuous (tent r) := by
  unfold tent; fun_prop

lemma tent_far (hr : 0 < r) (x : ℝ) (h : x ∉ Set.Icc (-r) r) : tent r x = 0 := by
  rw [tent,max_eq_right,zero_div]
  exact sub_nonpos.mpr ((le_div_iff₀ hr).mpr (by
    rw [one_mul]; exact le_of_not_ge fun e => h (abs_le.mp e)))

lemma tent_int (hr : 0 < r) : Integrable (tent r) :=
  (tent_cont r).integrable_of_hasCompactSupport (HasCompactSupport.intro
    isCompact_Icc (tent_far hr))

lemma sync_int (hr : 0 < r) : Integrable (sync r) := sinc_int.comp_mul_left' hr.ne'

lemma half_tent (hr : 0 < r) (t : ℝ) :
    (∫ x in (0:ℝ)..r, tent r x * wave t x) = sync r t / 2 := by
  let A := 2*π*t
  let g := fun x => (r-x)*cos (A*x)/r^2
  have hi : IntervalIntegrable g volume 0 r :=
    (show Continuous g by unfold g; fun_prop).intervalIntegrable _ _
  have he : (∫ x in (0:ℝ)..r, tent r x * wave t x) = ∫ x in (0:ℝ)..r, g x := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le hr.le] at hx
    dsimp only [g,A]
    rw [tent,abs_of_nonneg hx.1,max_eq_left (sub_nonneg.mpr ((div_le_one hr).mpr hx.2)),
      wave_comm,wave]
    field_simp
  rw [he]
  rcases eq_or_ne t 0 with rfl | hn
  · have hd (x : ℝ) : HasDerivAt (fun y => (r*y-y^2/2)/r^2) (g x) x := by
      convert (((hasDerivAt_id' x).const_mul r).sub
        (((hasDerivAt_id' x).pow 2).div_const 2)).div_const (r^2) using 1
      simp [g,A]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) hi]
    simp [sync]
    field_simp
    ring
  have hA : A ≠ 0 := by unfold A; positivity
  let F := fun x => ((r-x)*sin (A*x)*A-cos (A*x))/(r*A)^2
  have hd (x : ℝ) : HasDerivAt F (g x) x := by
    have h := (hasDerivAt_id' x).const_mul A
    convert (((((hasDerivAt_id' x).const_sub r).mul h.sin).mul_const A).sub h.cos).div_const
      ((r*A)^2) using 1
    unfold g
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) hi]
  simp only [F,sub_self,zero_mul,mul_zero,sin_zero,cos_zero,sync,sinc_of_ne_zero
    (show π*(r*t) ≠ 0 by positivity),sin_sq_eq_half_sub,div_pow]
  unfold A
  rw [show 2*π*t*r = 2*(π*(r*t)) by ring]
  field_simp
  ring


lemma CT_tent (hr : 0 < r) : CT (tent r) = sync r := by
  funext t
  let f := fun x => tent r x * wave t x
  have hc : Continuous f := (tent_cont r).mul (by unfold wave; fun_prop)
  have he : (fun x => f (-x)) = f := by
    funext x; simp [f,tent,wave]
  change (∫ x, f x) = _
  have hv (x : ℝ) (hx : x ∉ Set.Icc (-r) r) : f x = 0 := by
    simp [f,tent_far hr _ hx]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hv,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -r ≤ r),
    ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-r) 0)
      (hc.intervalIntegrable 0 r)]
  have hf := intervalIntegral.integral_comp_neg (a := 0) (b := r) f
  rw [neg_zero,he] at hf
  rw [← hf,show (∫ x in (0:ℝ)..r, f x) = sync r t / 2 from half_tent hr t]
  ring

lemma pool_eq : pool = lorentz (2*π) := by
  funext t
  rw [pool,lorentz]
  field_simp

lemma pool_int : Integrable pool := pool_eq.symm ▸ lorentz_int (by positivity : 0 < 2*π)
lemma CT_pool : CT pool = decay (2*π) := by
  rw [pool_eq]; exact funext (CT_lorentz (by positivity))

lemma CT_tents (hr : 0 < r) :
    CT (fun x => tent 1 x + tent r x) = fun t => sync 1 t + sync r t := by
  rw [← CT_tent hr, ← CT_tent one_pos]
  funext t
  unfold CT
  simp_rw [add_mul]
  exact integral_add (wave_int (tent_int one_pos) _) (wave_int (tent_int hr) _)

lemma domination (hr : 0 < r) (C : ℝ) :
    (∀ n (x a : Fin n → ℝ), energy x a pool ≤ C*energy x a (fun y => tent 1 y + tent r y)) ↔
    ∀ t, decay (2*π) t ≤ C*(sync 1 t + sync r t) := by
  have hc : Continuous pool := by
    unfold pool; fun_prop (disch := intro; positivity)
  have hu : Integrable (CT pool) := by rw [CT_pool]; exact decay_int (by positivity)
  have hv : Integrable (CT (fun y => tent 1 y + tent r y)) := by
    rw [CT_tents hr]; exact (sync_int one_pos).add (sync_int hr)
  rw [criterion (g := fun y => tent 1 y + tent r y) hc ((tent_cont 1).add (tent_cont r)) pool_int
    ((tent_int one_pos).add (tent_int hr)) (by simp [pool]) (by simp [tent]) hu hv C,
    CT_pool,CT_tents hr]


def amp (t : ℝ) := |Real.sinc (π*t)|

lemma amp_nonneg (t : ℝ) : 0 ≤ amp t := abs_nonneg _

lemma amp_sq (r t : ℝ) : amp (r*t)^2 = sync r t := sq_abs _

lemma amp_sin {t : ℝ} (ht : 0 ≤ t) :
    π*t*amp t = |sin (π*t)| := by
  rcases ht.eq_or_lt with h|h
  · simp [← h]
  rw [amp,sinc_of_ne_zero (by positivity),abs_div,abs_of_pos (by positivity : 0 < π*t)]
  field_simp

lemma abs_sin_shift (t : ℝ) (m : ℤ) :
    |sin (π * (t-m))| = |sin (π*t)| := by
  rw [mul_sub,mul_comm π (m:ℝ),sin_sub_int_mul_pi,abs_mul,abs_zpow]
  simp

lemma upper {t : ℝ} (ht : 0 ≤ t) (m : ℤ) :
    t * amp t ≤ |t-m| := by
  apply le_of_mul_le_mul_left _ pi_pos
  rw [← mul_assoc,amp_sin ht, ← abs_sin_shift t m]
  simpa only [abs_mul,abs_of_pos pi_pos] using (abs_sin_le_abs (x:=π*(t-m)))

lemma lower {t : ℝ} (ht : 0 ≤ t) {m : ℤ} (hm : |t-m| ≤ 1/2) :
    2*|t-m| ≤ π*t*amp t := by
  rw [amp_sin ht, ← abs_sin_shift t m]
  have hu : |π*(t-m)| ≤ π/2 := by
    rw [abs_mul,abs_of_pos pi_pos]
    linarith [mul_le_mul_of_nonneg_left hm pi_pos.le]
  have hs := (mul_le_sin (abs_nonneg _) hu).trans (le_abs_self _)
  rw [show |sin (|π*(t-m)|)| = |sin (π*(t-m))| by
    rcases le_total 0 (π*(t-m)) with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h,sin_neg,abs_neg], abs_mul,abs_of_pos pi_pos] at hs
  exact le_trans (le_of_eq (by field_simp)) hs

lemma decay_sq {t : ℝ} (ht : 0 ≤ t) : decay (2*π) t = exp (-π*t)^2 := by
  rw [decay,abs_of_nonneg ht,← exp_nat_mul]; push_cast; ring_nf

lemma amp_nat {n : ℕ} (hn : 1 ≤ n) : sync 1 n = 0 := by
  have ht : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [sync,one_mul,sinc_of_ne_zero (by positivity),mul_comm π (n:ℝ),sin_nat_mul_pi]
  simp

lemma necessity {C : ℝ} (hr : 0 < r) (hC : 0 < C)
    (h : ∀ t, decay (2*π) t ≤ C*(sync 1 t + sync r t)) (n : ℕ) (hn : 1 ≤ n) (m : ℤ) :
    r/√C*n*exp (-π*n) ≤ |(n:ℝ)*r-m| := by
  have ht : 0 < (n:ℝ) := by exact_mod_cast hn
  have he := h n
  rw [decay_sq ht.le, amp_nat hn,zero_add, ← amp_sq,← Real.sq_sqrt hC.le,
    ← mul_pow] at he
  have ht' := le_of_sq_le_sq he (mul_nonneg (sqrt_nonneg _) (amp_nonneg _))
  rw [mul_comm (n:ℝ) r]
  refine le_trans ?_ (upper (mul_pos hr ht).le m)
  have hp := Real.sqrt_pos.mpr hC
  field_simp
  simpa only [neg_mul,mul_comm π (n:ℝ)] using ht'


lemma near_origin {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1/2) : 1 ≤ π*amp t := by
  rcases ht.eq_or_lt with h|h
  · simp [← h,amp]; linarith [pi_gt_three]
  have hh := lower ht (m := 0) (by simpa [abs_of_nonneg ht] using hu)
  rw [Int.cast_zero, sub_zero,abs_of_nonneg ht] at hh
  apply le_of_mul_le_mul_left _ h
  linarith

lemma transfer {c t : ℝ} (hr : 0 < r) (hc : 0 < c) (ht : 0 ≤ t)
    (h : ∀ n : ℕ, 1 ≤ n → ∀ m : ℤ, c*n*exp (-π*n) ≤ |(n:ℝ)*r-m|)
    {n : ℕ} (hn : 1 ≤ n) (hu : |t-n| ≤ 1/2) :
    exp (-π*t) ≤ (exp π*π*r/c)*(amp t + amp (r*t)) := by
  let m := round (r*t)
  have ht' : t ≤ 2*n := by
    have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    linarith [(abs_le.mp hu).2]
  have e : exp (-π*t) ≤ exp π * exp (-π*n) := by
    rw [← exp_add,exp_le_exp]
    nlinarith [pi_pos, (abs_le.mp hu).1]
  have hr' := lower (mul_nonneg hr.le ht) (abs_sub_round (r*t))
  have h1 := lower ht (m := (n:ℤ)) (by simpa only [Int.cast_natCast] using hu)
  rw [Int.cast_natCast] at h1
  have h2 : |(n:ℝ)*r - m| ≤ r*|t-n| + |r*t-m| := by
    apply (abs_sub_le _ (r*t) _).trans
    rw [mul_comm (n:ℝ),← mul_sub,abs_mul,abs_of_pos hr, abs_sub_comm (n:ℝ)]
  have h3 : c*n*exp (-π*n) ≤ π*r*n*(amp t + amp (r*t)) := by
    refine (h n hn m).trans (h2.trans ?_)
    calc
      _ ≤ π*r*t/2 * (amp t + amp (r*t)) := by
        dsimp only [m]
        linarith [mul_le_mul_of_nonneg_left h1 hr.le]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (add_nonneg (amp_nonneg _) (amp_nonneg _))
        linarith [mul_le_mul_of_nonneg_left ht' (mul_pos pi_pos hr).le]
  refine e.trans ?_
  have h4 : exp (-π*n) ≤ π*r/c*(amp t + amp (r*t)) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hc]
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < n by exact_mod_cast hn)
    linarith
  convert mul_le_mul_of_nonneg_left h4 (exp_pos π).le using 1
  ring


lemma sufficiency {c : ℝ} (hr : 0 < r) (hc : 0 < c)
    (h : ∀ n : ℕ, 1 ≤ n → ∀ m : ℤ, c*n*exp (-π*n) ≤ |(n:ℝ)*r-m|) :
    ∃ C : ℝ, 0 < C ∧ ∀ t, decay (2*π) t ≤ C*(sync 1 t + sync r t) := by
  let A := max π (exp π*π*r/c)
  have hA : 0 < A := pi_pos.trans_le (le_max_left _ _)
  refine ⟨2*A^2,by positivity,?_⟩
  suffices hpos : ∀ t : ℝ, 0 ≤ t → decay (2*π) t ≤ 2*A^2*(sync 1 t + sync r t) by
    intro t
    rcases le_total 0 t with ht|ht
    · exact hpos _ ht
    simpa [decay,sync] using hpos (-t) (neg_nonneg.mpr ht)
  intro t ht
  have ha : exp (-π*t) ≤ A*(amp t + amp (r*t)) := by
    rcases le_or_gt t (1/2) with hlt|hlt
    · have ht' : exp (-π*t) ≤ 1 :=
        exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr pi_pos.le) ht)
      exact (ht'.trans (near_origin ht hlt)).trans (mul_le_mul (le_max_left _ _)
        (le_add_of_nonneg_right (amp_nonneg _)) (amp_nonneg _) hA.le)
    have hu := abs_sub_round t
    have hz : 0 < round t := by
      have hx : (0:ℝ) < round t := by linarith [(abs_le.mp hu).2]
      exact_mod_cast hx
    let n := (round t).toNat
    have hn : 1 ≤ n := by unfold n; omega
    have he : (n:ℝ) = round t := by
      rw [← Int.cast_natCast,show (n:ℤ) = round t from Int.toNat_of_nonneg hz.le]
    exact (transfer hr hc ht h hn (he.symm ▸ hu)).trans (mul_le_mul_of_nonneg_right
      (le_max_right _ _) (add_nonneg (amp_nonneg _) (amp_nonneg _)))
  rw [decay_sq ht, ← amp_sq,← amp_sq,one_mul]
  refine (pow_le_pow_left₀ (exp_pos _).le ha 2).trans ?_
  rw [mul_pow,mul_assoc]
  linarith [mul_nonneg (sq_nonneg A) (sq_nonneg (amp t - amp (r*t)))]

theorem two_tent_criterion (hr : 0 < r) :
    (∃ C : ℝ, 0 < C ∧ ∀ n (x a : Fin n → ℝ),
      energy x a pool ≤ C*energy x a (fun y => tent 1 y + tent r y)) ↔
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n → ∀ m : ℤ, c*n*exp (-π*n) ≤ |(n:ℝ)*r-m| := by
  constructor
  · rintro ⟨C,hC,h⟩
    exact ⟨r/√C,by positivity,necessity hr hC ((domination hr C).mp h)⟩
  · rintro ⟨c,hc,h⟩
    obtain ⟨C,hC,h'⟩ := sufficiency hr hc h
    exact ⟨C,hC,(domination hr C).mpr h'⟩

end TentSpectrum

end

theorem Conjectures.TriangleLogSaving.Nd02 : (
let P := fun (k : ℕ) (x a : Fin k → ℝ) =>
  ∑ i, ∑ j, a i * a j / (Real.pi*(1+(x i - x j)^2))
let K := fun (k : ℕ) (x a : Fin k → ℝ) (r : ℝ) =>
  ∑ i, ∑ j, a i * a j * max (1-|x i - x j|/r) 0/r
∀ α : ℝ, 0 < α →
  ((∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, ∀ x a : Fin k → ℝ,
   P k x a ≤ C*(K k x a 1 + K k x a α)) ↔
  (∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n → ∀ m : ℤ,
   c*n*Real.exp (-Real.pi*n) ≤ |(n:ℝ)*α-(m:ℝ)|))) := by
  intro P K α hα
  simpa only [P,K,SpectralWindows.energy,TentSpectrum.pool,TentSpectrum.tent,
    mul_add,Finset.sum_add_distrib,← mul_div_assoc,mul_one] using
    TentSpectrum.two_tent_criterion hα
