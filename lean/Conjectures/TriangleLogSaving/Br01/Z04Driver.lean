import Mathlib
import Conjectures.TriangleLogSaving.Br01.Z03Cube

section PartDriver
noncomputable section
namespace Osc.Tiny
open Real MeasureTheory Filter Topology

def den (d x : ℝ) := (d+x^2)^(1/4:ℝ)
def out (d x : ℝ) := arctan (x / den d x)
def rate (d x : ℝ) := (1 - x^2/(2*(d+x^2))) / (den d x * (1+(x / den d x)^2))
def hit (d x : ℝ) := (d+x^2)^(-(1/24):ℝ)

variable {d : ℝ}

lemma den_pos (hd : 0 < d) (x : ℝ) : 0 < den d x := by unfold den; positivity

lemma den_four (hd : 0 < d) (x : ℝ) : den d x ^ 4 = d+x^2 := by
  rw [den, ← Real.rpow_mul_natCast (by positivity)]
  norm_num

lemma out_bound (d x : ℝ) : |out d x| ≤ 2 := by
  apply abs_le.mpr
  constructor
  · unfold out
    linarith [neg_pi_div_two_lt_arctan (x / den d x),pi_lt_four]
  · unfold out
    linarith [arctan_lt_pi_div_two (x / den d x),pi_lt_four]

lemma out_der (hd : 0 < d) (x : ℝ) : HasDerivAt (out d) (rate d x) x := by
  have hp : 0 < d+x^2 := by positivity
  have hr := (((hasDerivAt_id' x).pow 2).const_add d).rpow_const
    (p := 1/4) (Or.inl hp.ne')
  change HasDerivAt (den d) (_ * (1/4) * (d+x^2)^((1/4:ℝ)-1)) x at hr
  rw [Real.rpow_sub_one hp.ne'] at hr
  have hn := (den_pos hd x).ne'
  have hi := (Real.hasDerivAt_arctan _).comp x ((hasDerivAt_id' x).div hr hn)
  refine (show HasDerivAt (out d) _ x from hi).congr_deriv ?_
  simp only [rate, Nat.reduceSub, pow_one, Pi.div_apply,
    show (d+x^2)^(1/4:ℝ) = den d x from rfl]
  field_simp
  ring

lemma rate_cont (hd : 0 < d) : Continuous (rate d) := by
  have hp := fun x : ℝ => (den_pos hd x).ne'
  have hr : Continuous (den d) :=
    (continuous_const.add (continuous_id'.pow 2)).rpow_const (fun x => .inl (by
      change d + x^2 ≠ 0; positivity))
  unfold rate
  fun_prop (disch := intro x; have := den_pos hd x; positivity)

lemma rate_floor (hd : 0 < d) (x : ℝ) :
    1/2 ≤ 1 - x^2/(2*(d+x^2)) := by
  have hh : x^2/(2*(d+x^2)) ≤ 1/2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  linarith

lemma rate_nonneg (hd : 0 < d) (x : ℝ) : 0 ≤ rate d x := by
  have := den_pos hd x
  exact div_nonneg ((by norm_num : (0:ℝ) ≤ 1/2).trans (rate_floor hd x)) (by positivity)

lemma rate_high (hd : 0 < d) (x : ℝ) (hx : |x| ≤ 1) :
    1 ≤ 4 * den d x * rate d x := by
  have hp := den_pos hd x
  have hy : |x| ≤ den d x ^ 2 := by
    have he : x^2 ≤ (den d x ^ 2)^2 := by rw [← pow_mul,den_four hd]; linarith
    exact le_of_sq_le_sq (by rw [sq_abs]; exact he) (by positivity)
  have hz : (x / den d x)^2 ≤ 1 := by
    rw [div_pow, div_le_iff₀ (by positivity), one_mul]
    nlinarith [abs_nonneg x, sq_abs x]
  unfold rate
  rw [← mul_div_assoc, le_div_iff₀ (by positivity),one_mul,mul_comm 4 (den d x),mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith [rate_floor hd x]) hp.le
end Osc.Tiny
end
end PartDriver

section PartHits
noncomputable section
namespace Osc.Tiny
open MeasureTheory Filter Topology
open scoped ENNReal

def step (n : ℕ) : ℝ := (n + (1:ℝ))⁻¹
lemma step_pos (n : ℕ) : 0 < step n := by unfold step; positivity

lemma step_zero : Tendsto step atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨by simpa [one_div,step,show step = fun n : ℕ => (n + (1:ℝ))⁻¹ from rfl]
    using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)), Eventually.of_forall step_pos⟩

def upper (x : ℝ) := ⨆ n, ENNReal.ofReal (hit (step n) x)

lemma upper_zero : upper 0 = ⊤ := by
  have h := ENNReal.tendsto_ofReal_atTop.comp ((tendsto_rpow_neg_nhdsGT_zero
    (by norm_num : -(1/24:ℝ) < 0)).comp step_zero)
  refine top_unique (le_of_tendsto h (Eventually.of_forall fun n => ?_))
  apply le_trans _ (le_iSup (fun k => ENNReal.ofReal (hit (step k) 0)) n)
  simp [hit]

lemma upper_pos {x : ℝ} (hx : x ≠ 0) : ENNReal.ofReal (|x|^(-(1/12):ℝ)) ≤ upper x := by
  have he : (x^2)^(-(1/24):ℝ) = |x|^(-(1/12):ℝ) := by
    rw [← sq_abs x, ← Real.rpow_natCast_mul (abs_nonneg _)]
    norm_num
  have ht : Tendsto (fun n => step n + x^2) atTop (𝓝 (x^2)) := by
    simpa using (tendsto_nhdsWithin_iff.mp step_zero).1.add_const (x^2)
  have hu := (ENNReal.continuous_ofReal.tendsto _).comp
    (ht.rpow_const (p := -(1/24)) (Or.inl (pow_ne_zero _ hx)))
  rw [← he]
  exact le_of_tendsto hu (Eventually.of_forall fun n =>
    le_iSup (fun k => ENNReal.ofReal (hit (step k) x)) n)

lemma hit_mono (x : ℝ) : Monotone (fun n => ENNReal.ofReal (hit (step n) x)) := by
  intro n m h
  apply ENNReal.ofReal_le_ofReal
  apply Real.rpow_le_rpow_of_nonpos (add_pos_of_pos_of_nonneg (step_pos _) (sq_nonneg _))
  · apply add_le_add_left
    simpa [step,one_div] using one_div_le_one_div_of_le (by positivity) (add_le_add_left (Nat.cast_le.mpr h) (1:ℝ))
  norm_num
end Osc.Tiny
end
end PartHits

section PartCycle
noncomputable section
namespace Osc.Tiny
open Real MeasureTheory

def cwave (a t : ℝ) := cos (a + 2*π*t)
def swave (a t : ℝ) := sin (a + 2*π*t)

lemma cwave_cont (a : ℝ) : Continuous (cwave a) := by unfold cwave; fun_prop
lemma swave_cont (a : ℝ) : Continuous (swave a) := by unfold swave; fun_prop

lemma cwave_der (a t : ℝ) : HasDerivAt (cwave a) (-(swave a t)*(2*π)) t := by
  unfold swave cwave
  simpa using (((hasDerivAt_id' t).const_mul (2*π)).const_add a).cos
lemma swave_der (a t : ℝ) : HasDerivAt (swave a) (cwave a t*(2*π)) t := by
  unfold swave cwave
  simpa using (((hasDerivAt_id' t).const_mul (2*π)).const_add a).sin

lemma unit_zero {f g : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (g t) t)
    (hg : Continuous g) (h : f 1 = f 0) : (∫ t, g t ∂unitLaw) = 0 := by
  rw [unitLaw,integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hf x)
      (hg.intervalIntegrable _ _),h,sub_self]

lemma cwave_mean (a : ℝ) : (∫ t, cwave a t ∂unitLaw) = 0 := by
  have hh := unit_zero (swave_der a) ((cwave_cont a).mul continuous_const) (by simp [swave])
  rw [integral_mul_const] at hh
  exact (mul_eq_zero.mp hh).resolve_right (by positivity)

variable {d : ℝ}

lemma out_cont (hd : 0 < d) : Continuous (out d) :=
  continuous_iff_continuousAt.mpr fun x => (out_der hd x).continuousAt

lemma cycle (hd : 0 < d) (a b c : ℝ) (hc : c ≠ 0) :
    (∫ t, rate d (b+c*cwave a t) * swave a t ^ 2 ∂unitLaw) =
    ∫ t, out d (b+c*cwave a t) * (cwave a t/c) ∂unitLaw := by
  let s := fun t => b + c*cwave a t
  have hs : Continuous s := continuous_const.add (continuous_const.mul (cwave_cont a))
  let g := fun t => out d (s t) * (cwave a t / c)
  let h := fun t => rate d (s t) * swave a t ^ 2
  have hg : Continuous g := ((out_cont hd).comp hs).mul ((cwave_cont a).div_const c)
  have hh : Continuous h := ((rate_cont hd).comp hs).mul ((swave_cont a).pow 2)
  let f := fun t => out d (s t) * swave a t / (2*π*c)
  have hd' (t : ℝ) : HasDerivAt f (g t - h t) t := by
    have he := ((out_der hd (s t)).comp t (((cwave_der a t).const_mul c).const_add b))
    refine (show HasDerivAt f _ t from
      ((he.mul (swave_der a t)).div_const (2*π*c))).congr_deriv ?_
    simp only [g,h,s,Function.comp_apply]
    field_simp
    ring
  have h₀ : f 1 = f 0 := by simp [f,s,swave,cwave]
  have he := unit_zero hd' (hg.sub hh) h₀
  change (∫ t, g t - h t ∂unitLaw) = 0 at he
  rw [integral_sub (unit_int hg) (unit_int hh)] at he
  exact (sub_eq_zero.mp he).symm

lemma offset_cycle (hd : 0 < d) (a : ℝ) :
    (∫ t, rate d (swave a t) * cwave a t ^ 2 ∂unitLaw) =
    ∫ t, out d (swave a t) * swave a t ∂unitLaw := by
  have hu : cwave (a-π/2) = swave a := by
    ext t; rw [cwave,show a-π/2+2*π*t=a+2*π*t-π/2 by ring,cos_sub_pi_div_two]; rfl
  have hv (t : ℝ) : swave (a-π/2) t = -cwave a t := by
    rw [swave,show a-π/2+2*π*t=a+2*π*t-π/2 by ring,sin_sub_pi_div_two]; rfl
  simpa only [hu,hv,neg_sq,one_mul,zero_add,div_one] using cycle hd (a-π/2) 0 1 one_ne_zero
end Osc.Tiny
end
end PartCycle

section PartPrice
noncomputable section
namespace Osc.Tiny
open Real MeasureTheory Filter Topology

variable {d : ℝ}

lemma hit_pow (hd : 0 < d) (x : ℝ) : den d x * hit d x^6 = 1 := by
  unfold den hit
  rw [← Real.rpow_mul_natCast (by positivity), ← Real.rpow_add (by positivity)]
  norm_num

lemma deposit (hd : 0 < d) (x u : ℝ) (hx : 2 ≤ hit d x)
    (h : 1 ≤ hit d x^4*u^2) : hit d x ≤ 4 * (rate d x * u^2) := by
  let b := hit d x
  have hb : 2 ≤ b := hx
  have hp : 0 < b := by linarith
  have hy : den d x * b^6 = 1 := hit_pow hd x
  have hq : 1 ≤ b^6 := one_le_pow₀ (by linarith)
  have hz := den_pos hd x
  have hm : den d x ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_left hq hz.le]
  have hh : |x| ≤ 1 := by
    have hv := pow_le_pow_left₀ hz.le hm 4
    rw [den_four hd, one_pow] at hv
    exact le_of_sq_le_sq (by rw [sq_abs]; nlinarith) zero_le_one
  have h₀ := rate_high hd x hh
  have h₁ : b^6 ≤ 4 * rate d x := by
    apply le_of_mul_le_mul_left _ hz
    rw [hy]
    linarith
  have h₂ : 1 ≤ b^4*u^2 := h
  have h₃ := mul_le_mul_of_nonneg_left h₂ (sq_nonneg b)
  exact (show b ≤ b^6*u^2 by nlinarith).trans
    ((mul_le_mul_of_nonneg_right h₁ (sq_nonneg u)).trans (le_of_eq (by ring)))

lemma offset_rate (hd : 0 < d) (x u v : ℝ) (hu : u^2 + v^2 = 1)
    (hx : 2 ≤ hit d x) (h : hit d x^4*u^2 ≤ 1) :
    hit d x ≤ 16 * (rate d u * v^2) := by
  let b := hit d x
  have hb : 2 ≤ b := hx
  have hp : 0 < b := by linarith
  have hy : den d x * b^6 = 1 := hit_pow hd x
  have hg : 16 ≤ b^4 := by norm_num; exact (show (16:ℝ) = 2^4 by norm_num).trans_le (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hb 4)
  have h₀ : b^4 * u^2 ≤ 1 := h
  have hq : 1/2 ≤ v^2 := by nlinarith [sq_nonneg u]
  have hh : |u| ≤ 1 := le_of_sq_le_sq (by rw [sq_abs]; nlinarith) zero_le_one
  have hr : den d u * b ≤ 2 := by
    apply le_of_pow_le_pow_left₀ (show 4 ≠ 0 by decide) (by norm_num)
    rw [mul_pow,den_four hd]
    have hh := congrArg (fun z : ℝ => z^4) hy
    simp only [mul_pow,den_four hd,one_pow,← pow_mul] at hh
    have hw : d*b^4 ≤ 1 := by
      apply le_trans (b := (d+x^2)*b^(6*4))
      · exact mul_le_mul (le_add_of_nonneg_right (sq_nonneg _))
          (pow_le_pow_right₀ (by linarith : 1 ≤ b) (by decide)) (by positivity) (by positivity)
      exact hh.le
    nlinarith
  have hc := rate_high hd u hh
  have hk := rate_nonneg hd u
  have hs : b ≤ 8 * rate d u := by
    nlinarith [mul_le_mul_of_nonneg_left hc hp.le, mul_le_mul_of_nonneg_left hr hk]
  exact hs.trans (by nlinarith [mul_le_mul_of_nonneg_left hq hk])

lemma price (hd : 0 < d) (x u v : ℝ) (hu : u^2 + v^2 = 1) :
    hit d x ≤ 2 + 16 * (rate d x * u^2 + rate d u * v^2) := by
  have h₁ := mul_nonneg (rate_nonneg hd x) (sq_nonneg u)
  have h₂ := mul_nonneg (rate_nonneg hd u) (sq_nonneg v)
  rcases le_total (hit d x) 2 with ha|ha
  · linarith
  rcases le_total 1 (hit d x^4*u^2) with h|h
  · linarith [deposit hd x u ha h]
  linarith [offset_rate hd x u v hu ha h]
end Osc.Tiny
end
end PartPrice

section PartCharge
noncomputable section
namespace Osc.Tiny
open Real MeasureTheory Filter
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {F : (ι → ℝ) → ℝ} {d : ℝ}

lemma hit_cont (hd : 0 < d) : Continuous (hit d) := by
  unfold hit
  exact (continuous_const.add (continuous_id'.pow 2)).rpow_const (fun x => .inl (by
    change d + x^2 ≠ 0; positivity))

lemma charge_axis (hd : 0 < d) (hf : Continuous F) (j : ι) (a c : ℝ) (hc : c ≠ 0)
    (hp : ∀ x, ∃ b, ∀ t, F (Function.update x j t) = b + c*cwave a t) :
    (∫ x, rate d (F x) * swave a (x j)^2 ∂cube ι) =
    ∫ x, out d (F x) * (cwave a (x j)/c) ∂cube ι := by
  have h₁ : Continuous (fun x => rate d (F x) * swave a (x j)^2) := ((rate_cont hd).comp hf).mul (((swave_cont a).comp (continuous_apply j)).pow 2)
  have h₂ : Continuous (fun x => out d (F x) * (cwave a (x j)/c)) := ((out_cont hd).comp hf).mul (((cwave_cont a).comp (continuous_apply j)).div_const c)
  refine (resample j h₁).trans (Eq.trans ?_ (resample j h₂).symm)
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  obtain ⟨b,hb⟩ := hp x
  simp only [Function.update_self,hb]
  exact cycle hd a b c hc

lemma charge_shift (hd : 0 < d) (j : ι) (a : ℝ) :
    (∫ x, rate d (swave a (x j)) * cwave a (x j)^2 ∂cube ι) ≤ 2 := by
  have hh := ((rate_cont hd).comp (swave_cont a)).mul ((cwave_cont a).pow 2)
  refine (integral_comp_eval (μ := fun _ => unitLaw) (i := j) hh.aestronglyMeasurable).trans_le ?_
  change (∫ t, rate d (swave a t) * cwave a t^2 ∂unitLaw) ≤ 2
  rw [offset_cycle hd]
  have he : (∫ _t, (2:ℝ) ∂unitLaw) = 2 := by simp
  refine le_trans ?_ he.le
  apply integral_mono (unit_int (((out_cont hd).comp (swave_cont a)).mul (swave_cont a)))
    (integrable_const _)
  intro t
  change out d (swave a t) * swave a t ≤ 2
  exact (le_abs_self _).trans (by
    rw [abs_mul]
    simpa [swave] using mul_le_mul (out_bound d (swave a t)) (abs_sin_le_one (a+2*π*t))
      (abs_nonneg _) (by norm_num))

lemma charge (hd : 0 < d) (hf : Continuous F) (j : ι) (a c : ℝ) (hc : c ≠ 0)
    (hp : ∀ x, ∃ b, ∀ t, F (Function.update x j t) = b + c*cwave a t) :
    (∫ x, hit d (F x) ∂cube ι) ≤
      34 + 16 * ∫ x, out d (F x) * (cwave a (x j)/c) ∂cube ι := by
  have hu : Continuous (fun x : ι → ℝ => swave a (x j)) := (swave_cont a).comp (continuous_apply j)
  have hv : Continuous (fun x : ι → ℝ => cwave a (x j)) := (cwave_cont a).comp (continuous_apply j)
  have h₁ : Integrable (fun x => rate d (F x) * swave a (x j)^2) (cube ι) := cube_int (((rate_cont hd).comp hf).mul (hu.pow 2))
  have h₂ : Integrable (fun x => rate d (swave a (x j)) * cwave a (x j)^2) (cube ι) := cube_int (((rate_cont hd).comp hu).mul (hv.pow 2))
  have hh := integral_mono (cube_int ((hit_cont hd).comp hf))
    ((integrable_const 2).add ((h₁.add h₂).const_mul 16))
    (fun x => price hd (F x) (swave a (x j)) (cwave a (x j)) (sin_sq_add_cos_sq _))
  simp only [Pi.add_apply] at hh
  have h₃ := (h₁.add h₂).const_mul (16:ℝ)
  simp only [Pi.add_apply] at h₃
  rw [integral_add (integrable_const _) h₃,
    integral_const_mul,integral_add h₁ h₂,integral_const] at hh
  simp only [probReal_univ,one_smul,Function.comp_apply] at hh
  rw [← charge_axis hd hf j a c hc hp]
  linarith [charge_shift hd j a]
end Osc.Tiny
end
end PartCharge

section PartOrth
noncomputable section
namespace Osc
open MeasureTheory Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma centered {g : ℝ → ℝ} (hg : Continuous g) (h₀ : (∫ t, g t ∂unitLaw) = 0)
    {F : (ι → ℝ) → ℝ} (hf : Continuous F) (j : ι)
    (hn : ∀ x t, F (Function.update x j t) = F x) :
    (∫ x, g (x j) * F x ∂cube ι) = 0 := by
  rw [resample j (F := fun x => g (x j) * F x) ((hg.comp (continuous_apply j)).mul hf)]
  simp [hn,integral_mul_const,h₀]

lemma orth_sq (s : Finset ι) (g : ι → ℝ → ℝ) (hg : ∀ i, Continuous (g i))
    (h₀ : ∀ i ∈ s, (∫ t, g i t ∂unitLaw) = 0) :
    (∫ x, (∑ i ∈ s, g i (x i))^2 ∂cube ι) =
    ∑ i ∈ s, ∫ t, (g i t)^2 ∂unitLaw := by
  have hi (i j : ι) : Integrable (fun x => g i (x i)*g j (x j)) (cube ι) :=
    cube_int (((hg i).comp (continuous_apply i)).mul ((hg j).comp (continuous_apply j)))
  simp only [sq, sum_mul_sum]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  refine sum_congr rfl fun i his => ?_
  rw [integral_finsetSum _ (fun j _ => hi i j),sum_eq_single_of_mem i his]
  · exact integral_comp_eval (μ := fun _ => unitLaw) (i := i)
      (f := fun t => g i t * g i t) (((hg i).mul (hg i)).aestronglyMeasurable)
  intro j hj hji
  exact centered (hg i) (h₀ i his) ((hg j).comp (continuous_apply j)) i
    (by simp [hji])

lemma orth_bound (s : Finset ι) (g : ι → ℝ → ℝ) (hg : ∀ i, Continuous (g i))
    (h₀ : ∀ i ∈ s, (∫ t, g i t ∂unitLaw) = 0) (B : ι → ℝ)
    (hb : ∀ i ∈ s, ∀ t, (g i t)^2 ≤ B i) :
    (∫ x, (∑ i ∈ s, g i (x i))^2 ∂cube ι) ≤ ∑ i ∈ s, B i := by
  rw [orth_sq s g hg h₀]
  apply sum_le_sum
  intro i hi
  simpa using (integral_mono (μ := unitLaw) (unit_int ((hg i).pow 2))
    (integrable_const (B i)) (show (fun t => (g i t)^2) ≤ fun _ => B i from hb i hi))
end Osc
end
end PartOrth
