import Conjectures.TriangleLogSaving.Br01.Z05Group

section PartPhase
noncomputable section
namespace Osc
open Complex Filter Topology

def gp (z : ℂ) := 1/4 + I*z/2
def gm (z : ℂ) := 1/4 - I*z/2
def core (K : ℕ) := ((Real.pi * (K:ℝ)^2 : ℝ):ℂ) * I

variable {G : ℂ → ℂ} {z : ℂ} {K : ℕ}

lemma gp_formula (z : ℂ) : (gp z).re = 1/4-z.im/2 ∧ (gp z).im = z.re/2 := by
  simp [gp];ring
lemma gm_formula (z : ℂ) : (gm z).re = 1/4+z.im/2 ∧ (gm z).im = -(z.re/2) := by
  simp [gm];ring
lemma gamma_positive (hz : |z.im| < 1/2) :
    (0 < (gp z).re ∧ (gp z).re < 1) ∧ (0 < (gm z).re ∧ (gm z).re < 1) := by
  rw [(gp_formula z).1,(gm_formula z).1]
  obtain ⟨h,h'⟩ := abs_lt.mp hz
  constructor <;> constructor <;> linarith

lemma th_der (hg : Rsv.IsLogGamma G) (hz : |z.im| < 1/2) :
    deriv (Rsv.th G) z = (digamma (gp z)+digamma (gm z))/4 - (Real.log Real.pi:ℂ)/2 := by
  have hd := ((hasDerivAt_id' z).const_mul I).div_const (2:ℂ)
  have h₁ := (gamma_der hg (gamma_positive hz).1.1).comp z (hd.const_add (1/4:ℂ))
  have h₂ := (gamma_der hg (gamma_positive hz).2.1).comp z (hd.const_sub (1/4:ℂ))
  have h₃ := (((h₁.sub h₂).div_const (2*I)).sub
    (((hasDerivAt_id' z).mul_const (Real.log Real.pi:ℂ)).div_const 2))
  rw [(show HasDerivAt (Rsv.th G) _ z from h₃).deriv]
  have hn := I_ne_zero
  field_simp
  ring

lemma core_im (K : ℕ) : (core K).im = Real.pi*K^2 := by simp [core,sq]

lemma Zone.k_im (h : Zone K z) : (K:ℝ)^2 ≤ z.re/2 ∧
    (K:ℝ)^2 ≤ (core K).im ∧ |z.re/2-(core K).im| ≤ 16*K := by
  rw [core_im]
  have hp := mul_le_mul_of_nonneg_right Real.pi_gt_three.le (sq_nonneg (K:ℝ))
  have hq := mul_le_mul_of_nonneg_right Real.pi_lt_four.le (Nat.cast_nonneg K)
  exact ⟨by nlinarith [h.lo,h.k], by nlinarith,abs_le.mpr
    ⟨by linarith [h.lo,h.k],by nlinarith [h.hi,h.k,Real.pi_lt_four]⟩⟩

lemma Zone.psi (h : Zone K z) {w v : ℂ} (hr : 0 < w.re ∧ w.re < 1)
    (hu : w.im = z.re/2 ∧ v = core K ∨ w.im = -(z.re/2) ∧ v = -core K) :
    ‖digamma w - Complex.log v‖ ≤ 18/(K:ℝ) := by
  obtain ⟨ha,hb,hc⟩ := h.k_im
  have hk := h.k
  have hp : 0 < (K:ℝ) := by linarith
  have h₂ : 1 ≤ (K:ℝ)^2 := by nlinarith
  have hg : (K:ℝ)^2 ≤ |w.im| ∧ |w.im - v.im| ≤ 16*K ∧
      ( (K:ℝ)^2 ≤ v.im ∧ (K:ℝ)^2 ≤ w.im ∨ v.im ≤ -(K:ℝ)^2 ∧ w.im ≤ -(K:ℝ)^2) := by
    rcases hu with ⟨hr,rfl⟩|⟨hr,rfl⟩
    · rw [hr]
      exact ⟨ha.trans (le_abs_self _),hc,Or.inl ⟨hb,ha⟩⟩
    rw [hr,neg_im, abs_neg,neg_sub_neg,abs_sub_comm]
    exact ⟨ha.trans (le_abs_self _),hc,Or.inr ⟨neg_le_neg hb,neg_le_neg ha⟩⟩
  have hv : v.re = 0 := by rcases hu with ⟨_,rfl⟩|⟨_,rfl⟩ <;> simp [core,sq]
  have hh : ‖w-v‖ ≤ 17*K := by
    apply (norm_le_abs_re_add_abs_im _).trans
    rw [sub_re,sub_im,hv,sub_zero,abs_of_pos hr.1]
    linarith [hr.2,hg.2.1]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (Complex.log w) _).trans
  apply (add_le_add (psi_high h₂ hr.1 hg.1) (log_high (by positivity) hg.2.2)).trans
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left hh (by positivity))).trans
  field_simp
  linarith
end Osc
end
end PartPhase

section PartLinear
noncomputable section
namespace Osc
open Complex Filter Topology
variable {K : ℕ} {G : ℂ → ℂ} {z w : ℂ}

lemma log_curve (hk : 0 < (K:ℝ)) :
    (Complex.log (core K) + Complex.log (-core K))/4 - (Real.log Real.pi:ℂ)/2 =
      (Real.log K:ℂ) := by
  have hp : 0 < Real.pi*(K:ℝ)^2 := by positivity
  unfold core
  rw [← mul_neg,log_ofReal_mul hp I_ne_zero,log_ofReal_mul hp (neg_ne_zero.mpr I_ne_zero),
    log_I,log_neg_I,Real.log_mul Real.pi_ne_zero (by positivity),Real.log_pow]
  push_cast
  ring

lemma Zone.der (h : Zone K z) (hg : Rsv.IsLogGamma G) :
    ‖deriv (Rsv.th G) z - (Real.log K:ℂ)‖ ≤ 9/K := by
  have hp := gamma_positive h.thin
  have h₁ := h.psi hp.1 (Or.inl ⟨(gp_formula z).2,rfl⟩)
  have h₂ := h.psi hp.2 (Or.inr ⟨(gm_formula z).2,rfl⟩)
  have hk : 0 < (K:ℝ) := by linarith [h.k]
  rw [th_der hg h.thin,← log_curve hk,sub_sub_sub_cancel_right,← sub_div, add_sub_add_comm,norm_div,show ‖(4:ℂ)‖ = 4 by norm_num]
  exact (div_le_div_of_nonneg_right ((norm_add_le _ _).trans (add_le_add h₁ h₂))
    (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by ring)

lemma zone_convex (hk : 1000 ≤ K) : Convex ℝ {w | Zone K w} := by
  have he : {w | Zone K w} = {w : ℂ | 2*Real.pi*K^2-128 ≤ w.re} ∩
      ({w : ℂ | w.re ≤ 2*Real.pi*((K:ℝ)+1)^2+128} ∩
        ({w : ℂ | -(1/2) < w.im} ∩ {w : ℂ | w.im < 1/2})) := by
    ext1 w
    exact ⟨fun h => ⟨h.lo,h.hi,abs_lt.mp h.thin⟩,fun h =>
      ⟨hk,h.1,h.2.1,abs_lt.mpr h.2.2⟩⟩
  rw [he]
  exact (convex_halfSpace_re_ge _).inter ((convex_halfSpace_re_le _).inter
    ((convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _)))

lemma linear (hg : Rsv.IsLogGamma G) (hz : Zone K z) (hw : Zone K w) :
    ‖Rsv.th G z - Rsv.th G w - (Real.log K:ℂ)*(z-w)‖ ≤ (9/K)*‖z-w‖ := by
  let f (u : ℂ) := Rsv.th G u - (Real.log K:ℂ)*u
  have hd (u : ℂ) (hu : Zone K u) :
      HasDerivAt f (deriv (Rsv.th G) u - (Real.log K:ℂ)) u := by
    have hv := (Rsv.theta_analytic G hg u hu.thin).differentiableAt.hasDerivAt.sub
      ((hasDerivAt_id' u).const_mul (Real.log K:ℂ))
    rw [mul_one] at hv
    exact hv
  have he := (zone_convex hz.large).norm_image_sub_le_of_norm_deriv_le
    (fun u hu => (hd u hu).differentiableAt)
    (fun u hu => by rw [(hd u hu).deriv]; exact Zone.der hu hg)
    (show w ∈ {u | Zone K u} from hw) hz
  rw [show Rsv.th G z - Rsv.th G w - (Real.log K:ℂ)*(z-w) = f z-f w by unfold f;ring]
  exact he
end Osc
end
end PartLinear

section PartRem
noncomputable section
namespace Osc
open Filter Topology Complex RSWindow

lemma box_compact : IsCompact patchBox := by
  have hc : IsClosed patchBox := (isClosed_le continuous_const continuous_re).inter
    ((isClosed_le continuous_re continuous_const).inter
    (isClosed_le continuous_im.abs continuous_const))
  refine (isCompact_closedBall (0:ℂ) 4).of_isClosed_subset hc ?_
  intro w hw
  rw [Metric.mem_closedBall,dist_zero_right]
  apply (norm_le_abs_re_add_abs_im w).trans
  have h₀ : |w.re| ≤ 2 := abs_le.mpr ⟨by linarith [hw.1], by linarith [hw.2.1]⟩
  linarith [hw.2.2]

lemma box_prod {w : ℂ} (hw : w ∈ patchBox) : AnalyticAt ℂ C w ∧ C w * D w = N w := by
  apply prodC
  intro h
  obtain ⟨m,hm⟩ := cos_eq_zero_iff.mp h
  have hp : (Real.pi:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have he : w = (2*(m:ℂ)+1)/4 := by
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2:ℂ) ≠ 0) hp)
    rw [hm];ring
  have hr : w.re = (2*(m:ℝ)+1)/4 := by rw [he];simp
  have h₁ : (-1:ℤ) < m := by exact_mod_cast (show (-1:ℝ) < m by linarith [hw.1])
  have h₂ : m < 2 := by exact_mod_cast (show (m:ℝ) < 2 by linarith [hw.2.1])
  rw [he]
  interval_cases m <;> norm_num

variable {K : ℕ} {z : ℂ}

lemma Zone.rem_an (h : Zone K z) : AnalyticAt ℂ (remTerm K) z := by
  have hx : 0 < z.re := zero_lt_one.trans h.xpos
  exact (analyticAt_const.mul ((ay z).cpow analyticAt_const (slit hx))).mul
    ((box_prod h.loc).1.comp (ap K hx))

lemma Zone.y_bound (h : Zone K z) : ‖Y z ^ (-1/4:ℂ)‖ ≤ (K:ℝ)^(-1/4:ℝ) := by
  have hk : (K:ℝ) ≤ ‖Y z‖ := by
    apply le_trans _ (abs_re_le_norm _)
    apply le_trans _ (le_abs_self _)
    nlinarith [h.k,h.ylarge]
  rw [show (-1/4:ℂ) = ((-1/4:ℝ):ℂ) by norm_num,norm_cpow_real]
  exact Real.rpow_le_rpow_of_nonpos (by linarith [h.k]) hk (by norm_num)

lemma rem_uniform : ∃ A : ℝ, 1 ≤ A ∧ ∀ (K : ℕ) (z : ℂ), Zone K z →
    ‖remTerm K z‖ ≤ A * (K:ℝ)^(-1/4:ℝ) := by
  obtain ⟨B,hB⟩ := box_compact.exists_bound_of_continuousOn
    (show ContinuousOn C patchBox from fun _ hw => (box_prod hw).1.continuousAt.continuousWithinAt)
  refine ⟨max 1 B, le_max_left _ _, fun k w h => ?_⟩
  rw [remTerm,norm_mul,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,mul_comm]
  exact mul_le_mul ((hB _ h.loc).trans (le_max_right _ _)) h.y_bound
    (norm_nonneg _) (le_max_of_le_left zero_le_one)

lemma Zone.rem_equation (h : Zone K z) (S : ℂ → ℂ) :
    remTerm K z + S z = 0 → H K S z = 0 := by
  have hn : Q z ≠ 0 := cpow_ne_zero_iff.mpr (.inl (slitPlane_ne_zero
    (slit (zero_lt_one.trans h.xpos))))
  have he : Y z ^ (-1/4:ℂ) = (Q z)⁻¹ := by rw [neg_div,cpow_neg]; rfl
  intro hh
  unfold remTerm at hh
  rw [he] at hh
  rw [H,← (box_prod h.loc).2,← neg_eq_iff_add_eq_zero.mpr hh]
  field_simp
  ring
end Osc
end
end PartRem

section PartThin
noncomputable section
namespace Osc
open Filter Topology Complex
open PrimeRows (X angle)
variable {K : ℕ} {z : ℂ} {G : ℂ → ℂ} {a : ℕ → ℝ}

def cosineSum (G : ℂ → ℂ) (K : ℕ) (a : ℕ → ℝ) (z : ℂ) :=
  ∑ n ∈ Finset.Icc 1 K, term G a z n

lemma cosine_an (hg : Rsv.IsLogGamma G) (K : ℕ) (a : ℕ → ℝ) (z : ℂ) (hz : |z.im| < 1/2) :
    AnalyticAt ℂ (cosineSum G K a) z := by
  have he : cosineSum G K a = ∑ n ∈ Finset.Icc 1 K, (fun z => term G a z n) := by
    ext1 z; simp [cosineSum,Finset.sum_apply]
  rw [he]
  apply Finset.analyticAt_sum
  intro n hn
  have ha : AnalyticAt ℂ (fun y => Rsv.th G y + (a n:ℂ) - y * (Real.log n:ℂ)) z :=
    ((Rsv.theta_analytic G hg z hz).add analyticAt_const).sub (by fun_prop)
  exact (analyticAt_const.mul (analyticAt_cos.comp ha)).div_const

lemma Zone.field_an (h : Zone K z) (hg : Rsv.IsLogGamma G) (a : ℕ → ℝ) :
    AnalyticAt ℂ (field G K a) z := h.rem_an.add (cosine_an hg K a z h.thin)

def Inner (K : ℕ) (z : ℂ) := ∀ᶠ w in 𝓝 z, Zone K w
lemma Inner.zone (h : Inner K z) : Zone K z := h.self_of_nhds

lemma Zone.noCluster (h : Zone K z) (hg : Rsv.IsLogGamma G) (a : ℕ → ℝ) :
    ¬∃ᶠ w in 𝓝[≠] z, Zone K w ∧ field G K a w = 0 := by
  intro hf
  apply RSWindow.isolated K _ (cosine_an hg K a)
    (show z ∈ RSWindow.U from ⟨zero_lt_one.trans h.xpos, abs_lt.mp h.thin⟩)
  exact hf.mono fun w hw => hw.1.rem_equation _ hw.2

lemma Inner.order (h : Inner K z) (hg : Rsv.IsLogGamma G) (ha : field G K a z = 0) :
    0 < analyticOrderNatAt (field G K a) z := by
  have hn : analyticOrderAt (field G K a) z ≠ ⊤ := by
    intro he
    apply h.zone.noCluster hg a
    apply Eventually.frequently
    apply Eventually.filter_mono nhdsWithin_le_nhds
    exact h.and (analyticOrderAt_eq_top.mp he)
  refine Nat.pos_of_ne_zero fun hm => ?_
  have he := Nat.cast_analyticOrderNatAt hn
  rw [hm, Nat.cast_zero] at he
  exact (analyticOrderAt_ne_zero.mpr ⟨h.zone.field_an hg a,ha⟩) he.symm

lemma finite_field (hg : Rsv.IsLogGamma G) (a : ℕ → ℝ) {D : Set ℂ}
    (hc : IsCompact D) (hz : ∀ z ∈ D, Zone K z) :
    {z | z ∈ D ∧ field G K a z = 0}.Finite := by
  by_contra he
  obtain ⟨z,hz',ha⟩ := Set.Infinite.exists_accPt_of_subset_isCompact he hc
    (fun _ hw => hw.1)
  exact (hz _ hz').noCluster hg a ((accPt_iff_frequently_nhdsNE.mp ha).mono
    (fun w hw => ⟨hz w hw.1,hw.2⟩))

def slopeTerm (G : ℂ → ℂ) (a : ℕ → ℝ) (z : ℂ) (n : ℕ) :=
  2 * (-Complex.sin (Rsv.th G z + (a n:ℂ) - z * (Real.log n:ℂ)) *
    (deriv (Rsv.th G) z - (Real.log n:ℂ))) / (Real.sqrt n:ℂ)

lemma slope_eq (hg : Rsv.IsLogGamma G) (hz : Zone K z) (a : ℕ → ℝ) :
    deriv (field G K a) z = deriv (remTerm K) z +
      ∑ n ∈ Finset.Icc 1 K, slopeTerm G a z n := by
  have ht := (Rsv.theta_analytic G hg z hz.thin).differentiableAt.hasDerivAt
  have hd (n : ℕ) (_ : n ∈ Finset.Icc 1 K) :
      HasDerivAt (fun w => term G a w n) (slopeTerm G a z n) z := by
    have hh := ((ht.add_const (a n:ℂ)).sub ((hasDerivAt_id' z).mul_const (Real.log n:ℂ))).ccos
    simpa only [term,slopeTerm,one_mul,Pi.sub_apply] using
      ((hh.const_mul (2:ℂ)).div_const (Real.sqrt n:ℂ))
  exact (hz.rem_an.differentiableAt.hasDerivAt.add (HasDerivAt.fun_sum hd)).deriv
end Osc
end
end PartThin

section PartLocality
noncomputable section
namespace Osc
open Complex Filter Topology
variable {K : ℕ} {z : ℂ}

structure Close (K : ℕ) (z : ℂ) : Prop where
  large : 1000 ≤ K
  log : 100 ≤ Real.log K
  lo : 2*Real.pi*K^2 - 64 ≤ z.re
  hi : z.re ≤ 2*Real.pi*((K:ℝ)+1)^2 + 64
  thin : |z.im| * Real.log K ≤ 8

namespace Close
variable (h : Close K z)
include h
lemma im : |z.im| ≤ 1/5 := by nlinarith [h.thin,h.log,abs_nonneg z.im]

lemma zone_ball (w : ℂ) (hw : w ∈ Metric.closedBall z (1/8)) : Zone K w := by
  rw [Metric.mem_closedBall,dist_eq_norm] at hw
  have hx := (abs_re_le_norm _).trans hw
  have hy := (abs_im_le_norm _).trans hw
  rw [sub_re,abs_le] at hx
  rw [sub_im,abs_le] at hy
  exact ⟨h.large,by linarith [h.lo],by linarith [h.hi],
    abs_lt.mpr ⟨by linarith [(abs_le.mp h.im).1],by linarith [(abs_le.mp h.im).2]⟩⟩

lemma inner : Inner K z :=
  eventually_of_mem (Metric.closedBall_mem_nhds z (by norm_num : (0:ℝ) < 1/8))
    fun w hw => h.zone_ball w hw

lemma zone : Zone K z := h.inner.zone
lemma zone_re : Zone K (z.re:ℂ) :=
  ⟨h.large,by rw [ofReal_re];linarith [h.lo],by rw [ofReal_re];linarith [h.hi], by norm_num⟩

lemma psi_im {G : ℂ → ℂ} (hg : Rsv.IsLogGamma G) :
    |(Rsv.th G z).im| ≤ 9 := by
  have he := (abs_im_le_norm _).trans (linear hg h.zone h.zone_re)
  rw [show ‖z-(z.re:ℂ)‖ = |z.im| by
    rw [show z-(z.re:ℂ) = (z.im:ℂ)*I by linear_combination -(re_add_im z)]
    simp,sub_im,sub_im,Rsv.theta_real G hg,sub_zero,im_ofReal_mul,sub_im,ofReal_im,sub_zero] at he
  have ht : 9/(K:ℝ) ≤ 1 := by
    rw [div_le_iff₀ (by linarith [h.zone.k])]
    linarith [h.zone.k]
  have hh : |Real.log K * z.im| ≤ 8 := by
    rw [mul_comm, abs_mul, abs_of_pos (by linarith [h.log] : 0 < Real.log K)]
    exact h.thin
  have hb := mul_le_mul_of_nonneg_right ht (abs_nonneg z.im)
  rw [abs_le] at he hh ⊢
  constructor <;> linarith [h.im]

end Close

lemma rem_wide : ∃ A : ℝ, 1 ≤ A ∧ ∀ (K : ℕ) (z : ℂ), Close K z →
    ‖remTerm K z‖ ≤ A * (K:ℝ)^(-1/4:ℝ) ∧ ‖deriv (remTerm K) z‖ ≤ A * (K:ℝ)^(-1/4:ℝ) := by
  obtain ⟨B,hB,h⟩ := rem_uniform
  refine ⟨8*B,by linarith,fun k w hw => ⟨(h _ _ hw.zone).trans
    (mul_le_mul_of_nonneg_right (by linarith) (by positivity)),?_⟩⟩
  have hd : DifferentiableOn ℂ (remTerm k) (Metric.closedBall w (1/8)) :=
    fun z hz => (hw.zone_ball _ hz).rem_an.differentiableAt.differentiableWithinAt
  have hh := norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0:ℝ) < 1/8)
    (hd.diffContOnCl_ball Set.Subset.rfl) (fun z hz => h _ z (hw.zone_ball _ (Metric.sphere_subset_closedBall hz)))
  exact hh.trans_eq (by ring)
end Osc
end
end PartLocality
