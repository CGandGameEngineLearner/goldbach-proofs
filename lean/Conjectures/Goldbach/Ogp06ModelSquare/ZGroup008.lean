import Conjectures.Goldbach.Ogp06ModelSquare.ZGroup007

-- ComplexScale
noncomputable section
namespace DM
open UpperHalfPlane
open scoped UpperHalfPlane ComplexConjugate

structure Moderate (k : ℕ) (C : ℝ) (F : ℂ → ℂ) : Prop where
  pos : 0 < C
  holo : ∀ z : ℂ, 0 < z.im → DifferentiableAt ℂ F z
  growth : ∀ z : ℂ, 0 < z.im → ‖F z‖ * z.im ^ ((k:ℝ)/2) ≤ C

variable {k : ℕ} {C r y : ℝ} {F G : ℂ → ℂ} {v t : ℂ}

lemma Moderate.mono (h : Moderate k C F) {B : ℝ} (hc : C ≤ B) : Moderate k B F :=
  ⟨h.pos.trans_le hc,h.holo,fun z hz => (h.growth z hz).trans hc⟩

lemma Moderate.lower (h : Moderate k C F) {z : ℂ} (hy : 0 < y) (hz : y ≤ z.im) :
    ‖F z‖ * y ^ ((k:ℝ)/2) ≤ C := by
  refine le_trans ?_ (h.growth z (hy.trans_le hz))
  gcongr

lemma pair_lower (hf : Moderate k C F) (hg : Moderate k C G) {z w : ℂ}
    (hy : 0 < y) (hz : y ≤ z.im) (hw : y ≤ w.im) :
    ‖F z‖ * ‖G w‖ * y^k ≤ C^2 := by
  have h := mul_le_mul (hf.lower hy hz) (hg.lower hy hw) (by positivity) hf.pos.le
  rw [mul_mul_mul_comm,← Real.rpow_add hy,add_halves,Real.rpow_natCast,← sq C] at h
  exact h

def ray (z : ℍ) (t : ℂ) := z.re + (z.im:ℂ) * Complex.I * t

lemma ray_im (z : ℍ) (t : ℂ) : (ray z t).im = z.im*t.re := by simp [ray]

def lens (k : ℕ) (F G : ℂ → ℂ) (z : ℍ) (v t : ℂ) :=
  ((z.im:ℂ)*t/(1-v))^k * F (ray z (t*slope v)) * conj (G (ray z (conj t)))

lemma lens_one (k : ℕ) (F G : ℂ → ℂ) (z : ℍ) (v : ℂ) :
    lens k F G z v 1 = pair k F G z v := by
  have h : ray z 1 = z := by simp only [ray,mul_one]; exact Complex.re_add_im z
  rw [lens,map_one,one_mul,mul_one,h]
  rfl

def cost (k : ℕ) (C r : ℝ) := (48/r^2)^k * C^2

lemma lens_bound (hf : Moderate k C F) (hg : Moderate k C G) (z : ℍ)
    (hr : 0 < r) (hv : ‖v‖ ≤ 1-r) (ht : ‖t‖ ≤ 3)
    (ha : r/16 ≤ (t*slope v).re) (hb : r/16 ≤ t.re) :
    ‖lens k F G z v t‖ ≤ cost k C r := by
  have hy : 0 < z.im * (r/16) := mul_pos z.im_pos (by positivity)
  have h1 : z.im * (r/16) ≤ (ray z (t*slope v)).im := by
    rw [ray_im]; exact mul_le_mul_of_nonneg_left ha z.im_pos.le
  have h2 : z.im * (r/16) ≤ (ray z (conj t)).im := by
    rw [ray_im,Complex.conj_re]; exact mul_le_mul_of_nonneg_left hb z.im_pos.le
  have h := pair_lower hf hg hy h1 h2
  unfold lens
  rw [norm_mul,norm_mul,norm_pow,norm_div,norm_mul,Complex.norm_real,Real.norm_of_nonneg z.im_pos.le,
    RCLike.norm_conj,mul_assoc,cost]
  have hn : z.im * ‖t‖ / ‖1-v‖ ≤ 48/r^2 * (z.im * (r/16)) := by
    refine le_trans (div_le_div₀ (by have := z.im_pos; positivity)
      (mul_le_mul_of_nonneg_left ht z.im_pos.le) hr (slope_den hv)) ?_
    apply le_of_eq
    field_simp
    ring
  refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (by have := z.im_pos; positivity) hn k) (by positivity)) ?_
  rw [mul_pow,mul_assoc,mul_comm ((_ * (_/16))^k)]
  exact mul_le_mul_of_nonneg_left h (by positivity)


lemma lens_holo (hf : Moderate k C F) (hg : Moderate k C G) (z : ℍ)
    (hv : ‖v‖ < 1) (ha : 0 < (t*slope v).re) (hb : 0 < t.re) :
    DifferentiableAt ℂ (lens k F G z v) t := by
  have hd (a : ℂ) : DifferentiableAt ℂ (ray z) a := by unfold ray; fun_prop
  have e := hf.holo (ray z (t*slope v)) (by rw [ray_im]; exact mul_pos z.im_pos ha)
  have d := hg.holo (ray z (conj t)) (by rw [ray_im,Complex.conj_re]; exact mul_pos z.im_pos hb)
  have d' := (d.comp (conj t) (hd _)).conj_conj
  rw [starRingEnd_self_apply] at d'
  have h1 : DifferentiableAt ℂ (fun a => ((z.im:ℂ)*a/(1-v))^k) t := by
    have := one_sub_ne hv
    fun_prop
  have h2 : DifferentiableAt ℂ (fun a => F (ray z (a*slope v))) t := by
    have hc : DifferentiableAt ℂ (fun a => ray z (a*slope v)) t := by unfold ray; fun_prop
    exact DifferentiableAt.comp (f := fun a => ray z (a*slope v)) t e hc
  have h3 : DifferentiableAt ℂ (fun a => conj (G (ray z (conj a)))) t := d'
  exact (h1.mul h2).mul h3

lemma pair_holo (hf : Moderate k C F) (G : ℂ → ℂ) (z : ℍ)
    (hv : ‖v‖ < 1) : DifferentiableAt ℂ (pair k F G z) v := by
  have he := one_sub_ne hv
  have h : DifferentiableAt ℂ (beam z) v := by unfold beam slope; fun_prop
  unfold pair
  exact (DifferentiableAt.mul (by fun_prop) ((hf.holo _ (beam_pos z hv)).comp v h)).mul_const _

end DM
end

-- Disk
noncomputable section
namespace DM
open UpperHalfPlane
open scoped UpperHalfPlane ComplexConjugate

lemma hol_lip {E : ℂ → ℂ} {s : Set ℂ} {u v : ℂ} {R T : ℝ} (hR : 0 < R)
    (h : ∀ z ∈ s, ∀ w, ‖w-z‖ < R → DifferentiableAt ℂ E w ∧ ‖E w‖ ≤ T)
    (hs : Convex ℝ s) (hu : u ∈ s) (hv : v ∈ s) :
    ‖E u - E v‖ ≤ (T+T)/R * ‖u-v‖ := by
  have h0 (z : ℂ) (hz : z ∈ s) := h z hz z (by simpa using hR)
  refine Convex.norm_image_sub_le_of_norm_deriv_le (fun z hz => (h0 z hz).1) ?_ hs hv hu
  intro z hz
  refine Complex.norm_deriv_le_div_of_mapsTo_ball ?_ ?_ hR
  · intro w hw
    exact (h _ hz _ (by rwa [Metric.mem_ball,dist_eq_norm] at hw)).1.differentiableWithinAt
  · intro w hw
    rw [Metric.mem_closedBall,dist_eq_norm]
    exact (norm_sub_le _ _).trans (add_le_add
      (h _ hz _ (by rwa [Metric.mem_ball,dist_eq_norm] at hw)).2 (h0 z hz).2)

variable {k : ℕ} {C r : ℝ} {F G : ℂ → ℂ} {v t : ℂ}

lemma pair_bound (hf : Moderate k C F) (hg : Moderate k C G) (z : ℍ)
    (hr : 0 < r) (hv : ‖v‖ ≤ 1-r) : ‖pair k F G z v‖ ≤ cost k C r := by
  rw [← lens_one]
  apply lens_bound hf hg z hr hv (by simp)
  · rw [one_mul]; linarith [slope_low hr hv]
  · rw [Complex.one_re]; linarith [norm_nonneg v]

def diskCost (k : ℕ) (C r : ℝ) : ℝ :=
  1 + cost k C r + (cost k C (r/2) + cost k C (r/2))/(r/2)

lemma cost_nonneg (k : ℕ) (C r : ℝ) : 0 ≤ cost k C r := by unfold cost; positivity

def view (k : ℕ) (F G : ℂ → ℂ) (v : ℂ) : View := fun z w => pair k F G z (v*w)

lemma vmul_le (h : ‖v‖ ≤ 1-r) (ht : ‖t‖ ≤ 1) : ‖v*t‖ ≤ 1-r := by
  rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) ht).trans h

lemma pair_pattern (hf : Moderate k C F) (hg : Moderate k C G) (z : ℍ)
    (hr : 0 < r) (hv : ‖v‖ ≤ 1-r) :
    Pattern (diskCost k C r) (view k F G v z) := by
  have h0 := cost_nonneg k C r
  have h1 := cost_nonneg k C (r/2)
  have hp : 0 ≤ (cost k C (r/2) + cost k C (r/2))/(r/2) := by positivity
  unfold diskCost
  refine ⟨by linarith,fun w hw => (pair_bound hf hg z hr (vmul_le hv hw)).trans
    (by linarith),fun u w hu hw => ?_⟩
  let s := Metric.closedBall (0:ℂ) (1-r)
  have mem {a : ℂ} (ha : ‖a‖ ≤ 1) : v*a ∈ s := by
    simpa [s] using vmul_le hv ha
  have hb : ‖v*u - v*w‖ ≤ ‖u-w‖ := by
    rw [← mul_sub,norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
  refine le_trans (hol_lip (E := pair k F G z) (T := cost k C (r/2))
    (half_pos hr) ?_ (convex_closedBall _ _) (mem hu) (mem hw)) ?_
  · intro a ha b he
    have ha' : ‖a‖ ≤ 1-r := by simpa using ha
    have he' : ‖b‖ ≤ 1-r/2 := by linarith [norm_sub_norm_le b a]
    exact ⟨pair_holo hf G z (by linarith),pair_bound hf hg z (half_pos hr) he'⟩
  · exact mul_le_mul (by linarith) hb (norm_nonneg _) (by linarith)

lemma pair_cont (hf : Moderate k C F) (hg : Moderate k C G) (hv : ‖v‖ < 1) :
    Continuous (fun z => pair k F G z v) := by
  have hc : Continuous (fun z : ℍ => F (beam z v)) := by
    refine continuous_iff_continuousAt.mpr fun z => ?_
    exact (hf.holo _ (beam_pos z hv)).continuousAt.comp (f := fun x => beam x v)
      (by unfold beam; fun_prop)
  have hd : Continuous (fun z : ℍ => G z) := by
    refine continuous_iff_continuousAt.mpr fun z => ?_
    exact (hg.holo _ z.im_pos).continuousAt.comp (f := UpperHalfPlane.coe)
      (by fun_prop)
  have h1 : Continuous (fun z : ℍ => ((z.im:ℂ)/(1-v))^k) := by fun_prop
  exact (h1.mul hc).mul (Complex.continuous_conj.comp hd)

lemma pair_frame {n : ℕ} (hf : Moderate k C F) (hg : Moderate k C G)
    (hF : Adapted n k F) (hG : Adapted n k G) (hr : 0 < r) (hv : ‖v‖ ≤ 1-r) :
    Frame n (diskCost k C r) (view k F G v) := by
  refine ⟨fun z => pair_pattern hf hg z hr hv,?_,fun g h z w hw => ?_⟩
  · simpa only [view,mul_one] using pair_cont hf hg (show ‖v‖ < 1 by linarith)
  · unfold view
    rw [pair_action hF hG g h z ((vmul_le hv hw).trans_lt (by linarith)),mul_left_comm]

end DM
end

-- Vertical
noncomputable section
namespace DM
open UpperHalfPlane
open scoped UpperHalfPlane ComplexConjugate

variable {k : ℕ} {C r y a : ℝ} {F G : ℂ → ℂ} {v t : ℂ}

lemma vertical_domain (hr : 0 < r) (hv : ‖v‖ ≤ 1-r) (ha : a ∈ Set.Icc (1/2:ℝ) 2)
    (ht : ‖t-(a:ℂ)‖ < r^2/64) :
    ‖t‖ ≤ 3 ∧ r/16 ≤ (t*slope v).re ∧ r/16 ≤ t.re := by
  obtain ⟨ha1,ha2⟩ := ha
  have hr' : r ≤ 1 := by linarith [norm_nonneg v]
  have h0 : 0 < a := by linarith
  have he : ‖t-(a:ℂ)‖ ≤ 1/64 := by nlinarith
  refine ⟨?_,?_,?_⟩
  · have h := norm_sub_norm_le t (a:ℂ)
    rw [Complex.norm_real,Real.norm_of_nonneg h0.le] at h
    linarith
  · have h : ‖(a:ℂ)*slope v - t*slope v‖ ≤ r/32 := by
      rw [← sub_mul,norm_mul,norm_sub_rev]
      refine le_trans (mul_le_mul ht.le (slope_bound hr hv) (norm_nonneg _) (by positivity)) ?_
      apply le_of_eq
      field_simp
      ring
    have h1 := (Complex.re_le_norm _).trans h
    conv at h1 => lhs; rw [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    nlinarith [slope_low hr hv]
  · have h := Complex.re_le_norm ((a:ℂ)-t)
    rw [Complex.sub_re,Complex.ofReal_re,norm_sub_rev] at h
    linarith

def riseCost (k : ℕ) (C r : ℝ) := (cost k C r + cost k C r)/(r^2/64)

lemma lens_scale (k : ℕ) (F G : ℂ → ℂ) (v : ℂ) (z w : ℍ)
    (hx : z.re = w.re) :
    lens k F G z v (w.im/z.im:ℝ) = pair k F G w v := by
  have hy : (z.im:ℂ)*(↑w.im/↑z.im) = ↑w.im :=
    mul_div_cancel₀ _ (by exact_mod_cast z.im_ne_zero)
  have he : ray z (↑w.im/↑z.im) = (w:ℂ) := by
    rw [ray,hx,mul_right_comm,hy]
    exact Complex.re_add_im w
  rw [lens,Complex.conj_ofReal,Complex.ofReal_div,he,hy,pair]
  simp only [ray,beam,hx,← mul_assoc,mul_right_comm (z.im:ℂ) Complex.I
    (↑w.im/↑z.im),hy]

lemma pair_rise (hf : Moderate k C F) (hg : Moderate k C G) (hr : 0 < r)
    (hv : ‖v‖ ≤ 1-r) (z w : ℍ) (hx : z.re = w.re)
    (hy : z.im ∈ Set.Icc (w.im/2) (2*w.im)) :
    ‖pair k F G z v - pair k F G w v‖ ≤ riseCost k C r * |w.im/z.im-1| := by
  have h : w.im / z.im ∈ Set.Icc (1/2:ℝ) 2 := by
    rw [Set.mem_Icc,le_div_iff₀ z.im_pos,div_le_iff₀ z.im_pos]
    constructor <;> linarith [hy.1,hy.2]
  let S := Complex.ofRealCLM.toLinearMap '' Set.Icc (1/2:ℝ) 2
  have hg1 : (1:ℂ) ∈ S := ⟨1,by norm_num,Complex.ofReal_one⟩
  have hg2 : (↑(w.im/z.im):ℂ) ∈ S := ⟨_,h,rfl⟩
  rw [norm_sub_rev,← lens_one k F G z,← lens_scale k F G v z w hx,
    ← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub,Complex.ofReal_one]
  refine hol_lip (s := S) (T := cost k C r) (by positivity : 0 < r^2/64) ?_
    ((convex_Icc _ _).linear_image _) hg2 hg1
  rintro _ ⟨a,ha,rfl⟩ t ht
  obtain ⟨h1,h2,h3⟩ := vertical_domain hr hv ha (t := t) ht
  exact ⟨lens_holo hf hg z (by linarith) (by linarith) (by linarith),
    lens_bound hf hg z hr hv h1 h2 h3⟩

end DM
end

-- PairAxis
noncomputable section
namespace DM
open UpperHalfPlane Finset DRMeasure MeasureTheory Filter Topology
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
open scoped UpperHalfPlane ComplexConjugate

abbrev atY (y x : ℝ) := upperHalfPlaneAt (x,y)

variable {n k : ℕ} {a y C r : ℝ} {F G : ℂ → ℂ} {P : View} {v : ℂ}

lemma atY_im (hy : 0 < y) (x : ℝ) : (atY y x).im = y := upperHalfPlaneAt_im hy
lemma atY_coe (hy : 0 < y) (x : ℝ) : (atY y x : ℂ) = x + y*Complex.I := upperHalfPlaneAt_coe hy
lemma atY_cont (hy : 0 < y) : Continuous (atY y) := by
  rw [continuous_induced_rng (f := UpperHalfPlane.coe)]
  simp only [Function.comp_def,atY_coe hy]
  fun_prop

lemma Frame.axis_int (h : Frame n C P) (hy : 0 < y) :
    IntervalIntegrable (fun x => sweep n P (atY y x)) volume 0 1 :=
  (h.continuous.comp (atY_cont hy)).intervalIntegrable 0 1

lemma pair_smooth (hf : Moderate k C F) (hg : Moderate k C G)
    (hF : Adapted n k F) (hG : Adapted n k G) (hr : 0 < r) (hv : ‖v‖ ≤ 1-r) :
    Smooth n (n*riseCost k C r) (view k F G v) := by
  have h := pair_frame hf hg hF hG hr hv
  refine ⟨by unfold riseCost cost; positivity,fun a y ha hy he => ?_⟩
  rw [axis,axis,← intervalIntegral.integral_sub (h.axis_int hy) (h.axis_int ha)]
  have hb (x : ℝ) :
      ‖sweep n (view k F G v) (atY y x) - sweep n (view k F G v) (atY a x)‖ ≤
        n*riseCost k C r*|a/y-1| := by
    rw [sweep,sweep,← sum_sub_distrib,mul_assoc]
    refine le_trans (norm_sum_le _ _) (le_trans
      (b := ∑ _i ∈ range n, riseCost k C r * |a/y-1|) (sum_le_sum (fun i _ => ?_)) ?_)
    · simp only [view,mul_one]
      have h1 : (((i:ℝ) +ᵥ atY y x : ℍ)).im = y := by rw [vadd_im,atY_im hy]
      have h2 : (((i:ℝ) +ᵥ atY a x : ℍ)).im = a := by rw [vadd_im,atY_im ha]
      simpa only [h1,h2] using pair_rise hf hg hr hv ((i:ℝ) +ᵥ atY y x)
        ((i:ℝ) +ᵥ atY a x) (by simp [vadd_re,atY,upperHalfPlaneAt_re]) (by rwa [h1,h2])
    · simp only [sum_const,card_range,nsmul_eq_mul,le_refl]
  simpa only [sub_zero,abs_one,mul_one] using
    intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1) (fun x _ => hb x)

end DM
end
