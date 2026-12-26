import Conjectures.TriangleLogSaving.Am15.Z15Arc
import Conjectures.TriangleLogSaving.Am15.Z06ProductRule

section PartFund
noncomputable section
namespace Many
open Osc MeasureTheory Filter
variable {K : ℕ} {S : Spec K} {b : Base} {j k l : ℝ}

structure Reserve (g : Grid K) (b : Base) : Prop where
  rate : fieldRate g.Q g.lo ≤ b.w 1
  count : countRate g.Q g.lo ≤ b.w 1
  khin : kh 32 ≤ b.w 1
  large : b.w 10000000 ≤ K

structure Bench (S : Spec K) (b : Base) (j : ℝ) : Prop where
  cell : Cell S j
  site : ∀ z ∈ tile j 4, Site K S.c z
  armed : Armed S b
  fund : Fund b
  reserve : Reserve S.g b

lemma Bench.ae (h : Bench S b j) :
    ∀ᵐ p ∂rays j (horizon b), Point S b p ∧ p.1 ∈ tile j 4 := by
  filter_upwards [rays_ae j (horizon b)] with p hp
  exact ⟨⟨h.armed,h.reserve.rate,h.site _ hp.1,hp.2⟩,hp.1⟩
end Many
end
end PartFund

section PartStill
noncomputable section
namespace Many
open Osc Complex Finset MeasureTheory
variable {K r : ℕ} {S : Spec K} {b : Base} {z : ℂ} {j : ℝ}

def silent (z : ℂ) : Ray := (z,0,0)
lemma silent_arrow (z : ℂ) : arrow (silent z) = 0 := by simp [arrow,horiz,vert,silent]
lemma silent_zero (z : ℂ) (j : ℝ) : port j (silent z) 0 = 0 := by
  simp [port,taps,signal,probeD,silent_arrow]
lemma silent_tame (hr : Rich b) (hz : z ∈ tile j 4) (hi : |z.im| ≤ 4) :
    Tame 1 (b.w 1) (port j (silent z)) := by
  have hs : Tame 1 (b.w 1) (signal j (silent z)) := by
    rw [show signal j (silent z) = (fun _ => (0:ℂ)) by funext v; simp [signal,silent_arrow]]
    exact Tame.zero (b.nn _)
  exact hs.pair ((taps_tame hi (tile_slide hz) (probe8 hr)).pair (Tame.zero (b.nn _)))

lemma Bench.still (h : Bench S b j) (ha : S.amp j ≤ b.w (-2279999))
    (hz : z ∈ tile j 4) (hr : 0 < r) (hu : r < point S.g.Q S.g.n ∨ r ∈ S.g.right) :
    ‖S.raw (silent z) r‖ ≤ b.w (-2279997) := by
  have hs := h.site z hz
  have hh := S.aligned (p := silent z) hs j
  have hf := silent_tame h.armed.toRich hz hs.thin
  have hc : Spec.loadRow (silent z) ≤ b.w 1100000000000 := by
    simp only [Spec.loadRow,silent_arrow,norm_zero,mul_zero,add_zero];exact b.ge (by decide)
  let s : Scale := ⟨b,1,le_rfl⟩
  have he := h.armed.toReady.err (s := s) hc (by decide : (0:ℤ) ≤ 1)
  simp only [Scale.w,s,one_pow,mul_one] at he
  rcases hu with hl|hu
  · exact (hh.bottom h.armed.wide hf hr hl).trans
      (b.add_le he (b.mul_le ha le_rfl (b.nn _) (k := -2279998) le_rfl) (by decide) (by decide))
  have ht := hh.top hf hu
  rw [silent_zero,smul_zero,sub_zero] at ht
  exact ht.trans (he.trans (b.le (by decide)))

def Spec.changes (S : Spec K) (z : ℂ) :=
  row S.G K S.g.Q (Real.log K) S.d (chart (Real.log K) S.c z) true
lemma changes_le {A : ℝ} (hr : 0 < r) (hh : ‖S.raw (silent z) r‖ ≤ A) (t : ℝ) :
    ‖S.changes z r t‖ ≤ stake A r := by
  have hq : 0 < Real.sqrt r := by positivity
  rw [Spec.raw,norm_smul,norm_real,Real.norm_eq_abs,abs_of_pos hq,mul_comm,← le_div_iff₀ hq] at hh
  simp only [leg,Prod.norm_def,max_le_iff,norm_conj] at hh
  apply (oscillate_le ..).trans
  exact (add_le_add hh.2.1.1 hh.2.1.2).trans_eq (by unfold stake;ring)
end Many
end
end PartStill

section PartQuiet
noncomputable section
namespace Many
open scoped Classical
open Osc Complex Finset MeasureTheory
open PrimeRows (X)
variable {K r : ℕ} {S : Spec K} {b : Base} {z : ℂ} {j : ℝ}

lemma Bench.silent_var (h : Bench S b j) :
    (∑ r ∈ axes S.g.Q K, stake (b.w (-2279997)) r ^ 2) ≤ b.w (-1079995) ^ 2 := by
  have hs : axes S.g.Q K ⊆ Icc 1 K := axes_sub.trans (filter_subset _ _)
  have he := (sum_le_sum_of_subset_of_nonneg hs (f := fun r : ℕ => (r:ℝ)⁻¹)
    (fun _ _ _ => by positivity)).trans (harmonic_upper K)
  have hh := he.trans (b.add_le b.w0.ge h.armed.log.le (k := 2400001) (by decide) le_rfl)
  have ht := b.mul_le b.w2 le_rfl (b.nn (-2279997)) (k := -2279996) le_rfl
  rw [stake_sq,b.pow]
  exact b.mul_le ((pow_le_pow_left₀ (mul_nonneg zero_le_two (b.nn _)) ht 2).trans_eq
    (b.pow _ _)) hh (by positivity) (by decide)

lemma generic_khin {f : ℕ → ℝ → ℂ} {s : Finset ℕ} {A : ℕ → ℝ} {i : ℤ}
    (hj : Set.InjOn (ix K) (s:Set ℕ))
    (hg : ∀ i ∈ s, Continuous (f i)) (ha : ∀ i ∈ s, ∀ t, f i (t+1/2) = -f i t)
    (hb : ∀ i ∈ s, ∀ t, ‖f i t‖ ≤ A i)
    (hv : (∑ i ∈ s, (A i)^2) ≤ (b.w i)^2) :
    Mom (law K) 32 (total s f) (kh 32 * b.w i) :=
  khin (G := f) hj hg ha hb hv (by decide) (b.p i)

lemma Bench.silent_mom (h : Bench S b j) (ha : S.amp j ≤ b.w (-2279999))
    (hz : z ∈ tile j 4) :
    Mom (law K) 32 (total (axes S.g.Q K) (S.changes z)) (b.w (-1079994)) := by
  have he : Set.InjOn (ix K) (axes S.g.Q K:Set ℕ) := ix_inj.mono (by exact axes_odd S.g.lo)
  have hs : ∀ r ∈ axes S.g.Q K, ∀ t, ‖S.changes z r t‖ ≤ stake (b.w (-2279997)) r := by
    intro r hr
    have hp := (axes_mem.mp hr).1.le
    exact changes_le hp (h.still ha hz hp
      (or_iff_not_imp_left.mpr fun hn => mem_filter.mpr ⟨hr,le_of_not_gt hn⟩))
  
  have ht := generic_khin (f := S.changes z) (b := b) (i := -1079995)
    (A := stake (b.w (-2279997))) he (fun _ _ => oscillate_cont _ _)
    (fun _ _ => oscillate_neg _ _) hs h.silent_var
  exact ht.weak (b.mul_le h.reserve.khin le_rfl (b.nn (-1079995)) (k := -1079994) (by decide))

lemma Bench.quiet (h : Bench S b j) (ha : S.amp j ≤ b.w (-2279999))
    (hz : z ∈ tile j 4) :
    Mom (law K) 32 (fun x => deriv (S.bright x) z) (b.w (-1079992)) := by
  let w := chart (Real.log K) S.c z
  have hn : 1 < point S.g.Q S.g.n := point_strict S.g.Q (S.g.start.trans S.g.ordered)
  have hh := changes_le (by decide : 0 < 1) (h.still ha hz (by decide) (.inl hn)) 0
  rw [stake,Nat.cast_one,Real.sqrt_one,inv_one,mul_one] at hh
  have he := b.lift_add (h.armed.rem w (h.cell.close _ hz) true)
    (hh.trans (b.mul_le b.w2 le_rfl (b.nn _) (k := -2279996) le_rfl))
    (k := -2279995) (by decide) le_rfl
  have hm := ((Mom.const (by decide : 1 ≤ 32) he).add (h.silent_mom ha hz)).weak
    (b.add (k := -1079993) (by decide) le_rfl)
  have hx := hm.const_mul (step S.g.Q:ℂ)
  rw [norm_natCast] at hx
  have hy := hx.weak (b.mul_le h.armed.period le_rfl (b.nn _) (k := -1079992) le_rfl)
  refine hy.eq_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [Spec.scale_der,Spec.subject,localF_der S.hg _ _ (h.cell.close _ hz).zone]
  exact congrArg ((step S.g.Q:ℂ) * ·) (split_readout S.hg (h.cell.close _ hz).zone
    (Real.log K) S.d true x (Q := S.g.Q)).symm
end Many
end
end PartQuiet

section PartBoundLoop
noncomputable section
namespace Many
open Osc MeasureTheory Complex Metric
open PrimeRows (X)
variable {K : ℕ} {S : Spec K} {b : Base} {j : ℝ} {z : ℂ}

lemma at_zero {F : ℂ → ℂ} (ha : AnalyticOnNhd ℂ F (tile j 4))
    (hz : z ∈ tile j 1) (he : F z = 0) : |(F j).re| ≤ 6 * edgeCost j (deriv F) := by
  have hs : closedBall (j:ℂ) 2 ⊆ tile j 4 :=
    (closedBall_subset_closedBall (by norm_num : (2:ℝ) ≤ 3)).trans (ball_tile j)
  have hd : AnalyticOnNhd ℂ (deriv F) (tile j 4) := fun x hx => (ha x hx).deriv
  have hu : z ∈ closedBall (j:ℂ) 2 := by simpa using tile_ball j 1 hz
  have hp := (convex_closedBall (j:ℂ) 2).norm_image_sub_le_of_norm_deriv_le
    (𝕜 := ℂ) (f := F) (fun x hx => (ha x (hs hx)).differentiableAt)
    (fun x hx => from_loop hd hx) (mem_closedBall_self (by norm_num)) hu
  rw [he,zero_sub,norm_neg] at hp
  rw [mem_closedBall,dist_eq_norm] at hu
  exact (abs_re_le_norm _).trans (hp.trans (by nlinarith [edge_nn j (deriv F)]))

def Spec.loopCost (S : Spec K) (j : ℝ) (x : X K) := edgeCost j (deriv (S.bright x))
lemma Bench.loop_mom (h : Bench S b j) (ha : S.amp j ≤ b.w (-2279999)) :
    Mom (law K) 32 (S.loopCost j) (b.w (-1079991)) := by
  let F (x : X K) (t : ℝ) := ‖deriv (S.bright x) (loop j t)‖
  have hc : Continuous (Function.uncurry F) := by
    have hu := h.cell.pack.derivs.comp_continuous
      (f := fun p : X K × ℝ => (p.1,loop j p.2))
      (continuous_fst.prodMk ((loop_ct j).comp continuous_snd)) (fun p => ⟨Set.mem_univ _,loop_in _ _⟩)
    exact hu.norm
  have he := (Mom.integral (F := F) (μ := law K) (ν := loopLaw) (by decide : 1 ≤ 32)
    (b.nn (-1079992)) hc.aestronglyMeasurable (Filter.Eventually.of_forall
      fun t => (h.quiet ha (loop_in j t)).to_norm))
  exact he.weak (b.mul_le le_rfl
    (loop_vol.trans (h.fund.num (by norm_num))) measureReal_nonneg le_rfl)
end Many
end
end PartBoundLoop

section PartRamp
noncomputable section
namespace Many
open Osc Osc.Tiny Real MeasureTheory
variable {d : ℝ}

def ramp (d x : ℝ) := arctan (x/d)
def rise (d x : ℝ) := d⁻¹/(1+(x/d)^2)
def nearZero (d x : ℝ) := d*rise d x

lemma ramp_cont (d : ℝ) : Continuous (ramp d) := by unfold ramp;fun_prop
lemma rise_cont (d : ℝ) : Continuous (rise d) := by
  unfold rise
  fun_prop (disch := intro x;positivity)
lemma ramp_bound (d x : ℝ) : |ramp d x| ≤ 2 := by
  unfold ramp
  exact abs_le.mpr ⟨by linarith [neg_pi_div_two_lt_arctan (x/d),pi_lt_four],
    by linarith [arctan_lt_pi_div_two (x/d),pi_lt_four]⟩
lemma ramp_der (d x : ℝ) : HasDerivAt (ramp d) (rise d x) x := by
  have he := (Real.hasDerivAt_arctan (x/d)).comp x ((hasDerivAt_id' x).div_const d)
  refine (show HasDerivAt (ramp d) _ x from he).congr_deriv ?_
  simp only [rise,Function.comp_apply,div_eq_mul_inv,one_mul,mul_one,mul_comm]

lemma nearZero_cont (d : ℝ) : Continuous (nearZero d) := continuous_const.mul (rise_cont d)
lemma nearZero_eq (hd : 0 < d) (x : ℝ) : nearZero d x = 1/(1+(x/d)^2) := by
  rw [nearZero,rise,← mul_div_assoc,mul_inv_cancel₀ hd.ne']
lemma nearZero_bounds (hd : 0 < d) (x : ℝ) : 0 ≤ nearZero d x ∧ nearZero d x ≤ 1 := by
  rw [nearZero_eq hd];exact ⟨by positivity,div_le_self (by norm_num) (le_add_of_nonneg_right (sq_nonneg _))⟩
lemma nearZero_high (hd : 0 < d) {x : ℝ} (hx : |x| ≤ d) : 1 ≤ 2*nearZero d x := by
  have ht : |x/d|^2 ≤ 1 := pow_le_one₀ (abs_nonneg (x/d)) (show |x/d| ≤ 1 by
    rw [abs_div,abs_of_pos hd];exact (div_le_one hd).mpr hx)
  rw [sq_abs] at ht
  rw [nearZero_eq hd,← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith
lemma ramp_cycle (d : ℝ) (a b c : ℝ) (hc : c ≠ 0) :
    (∫ t, rise d (b+c*cwave a t) * swave a t ^ 2 ∂unitLaw) =
    ∫ t, ramp d (b+c*cwave a t) * (cwave a t/c) ∂unitLaw := by
  let s := fun t => b + c*cwave a t
  have hs : Continuous s := continuous_const.add (continuous_const.mul (cwave_cont a))
  let g := fun t => ramp d (s t) * (cwave a t / c)
  let h := fun t => rise d (s t) * swave a t ^ 2
  have hg : Continuous g := ((ramp_cont d).comp hs).mul ((cwave_cont a).div_const c)
  have hh : Continuous h := ((rise_cont d).comp hs).mul ((swave_cont a).pow 2)
  let f := fun t => ramp d (s t) * swave a t / (2*π*c)
  have hd' (t : ℝ) : HasDerivAt f (g t - h t) t := by
    have he := ((ramp_der d (s t)).comp t (((cwave_der a t).const_mul c).const_add b))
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
end Many
end
end PartRamp

section PartRampCost
noncomputable section
namespace Many
open Osc Osc.Tiny Real MeasureTheory Filter Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {F : (ι → ℝ) → ℝ} {d : ℝ}
lemma ramp_axis (d : ℝ) (hf : Continuous F) (j : ι) (a c : ℝ) (hc : c ≠ 0)
    (hp : ∀ x, ∃ b, ∀ t, F (Function.update x j t) = b + c*cwave a t) :
    (∫ x, rise d (F x) * swave a (x j)^2 ∂cube ι) =
    ∫ x, ramp d (F x) * (cwave a (x j)/c) ∂cube ι := by
  have h₁ : Continuous (fun x => rise d (F x) * swave a (x j)^2) := ((rise_cont d).comp hf).mul (((swave_cont a).comp (continuous_apply j)).pow 2)
  have h₂ : Continuous (fun x => ramp d (F x) * (cwave a (x j)/c)) := ((ramp_cont d).comp hf).mul (((cwave_cont a).comp (continuous_apply j)).div_const c)
  refine (resample j h₁).trans (Eq.trans ?_ (resample j h₂).symm)
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  obtain ⟨b,hb⟩ := hp x
  simp only [Function.update_self,hb]
  exact ramp_cycle d a b c hc


variable (p : Patch F)
lemma ramp_cost (d : ℝ) : (∫ x, ramp d (F x) * p.score x ∂cube ι) ≤ 6 * p.ids.card := by
  let m : ℝ := p.ids.card
  have hm : 0 < m := Nat.cast_pos.mpr (card_pos.mpr p.ne)
  have hi : Integrable (fun x => ramp d (F x)*p.score x) (cube ι) :=
    cube_int (((ramp_cont d).comp p.f).mul p.score_cont)
  have hj : Integrable (fun x => p.score x^2) (cube ι) := cube_int (p.score_cont.pow 2)
  have hk : ∀ x, 2*m*(ramp d (F x)*p.score x) ≤ 4*m^2 + p.score x^2 := by
    intro x
    have hb : (ramp d (F x))^2 ≤ 4 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (ramp d (F x)),ramp_bound d (F x)]
    nlinarith [sq_nonneg (m*ramp d (F x) - p.score x), mul_le_mul_of_nonneg_left hb (sq_nonneg m)]
  have hh := integral_mono (hi.const_mul (2*m)) ((integrable_const (4*m^2)).add hj) hk
  simp only [Pi.add_apply] at hh
  rw [integral_const_mul,integral_add (integrable_const _) hj,integral_const,probReal_univ,
    one_smul] at hh
  apply le_of_mul_le_mul_left _ (show 0 < 2*m by positivity)
  change _ ≤ 2 * m * (6*m)
  have hl : (∫ x, p.score x ^ 2 ∂cube ι) ≤ 8 * m^2 := p.sq
  linarith
end Many
end
end PartRampCost

section PartVariance
noncomputable section
namespace Many
open Osc Osc.Tiny Real MeasureTheory Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {F : (ι → ℝ) → ℝ}

def imbalance (a t : ℝ) := 1-2*(swave a t)^2
lemma imbalance_cont (a : ℝ) : Continuous (imbalance a) :=
  continuous_const.sub (continuous_const.mul ((swave_cont a).pow 2))
lemma imbalance_sq (a t : ℝ) : (imbalance a t)^2 ≤ 1 := by
  have ht : swave a t ^ 2 ≤ 1 := by
    rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (abs_sin_le_one _)
  unfold imbalance
  nlinarith [sq_nonneg (swave a t),mul_nonneg (sq_nonneg (swave a t)) (sub_nonneg.mpr ht)]

lemma imbalance_zero (a : ℝ) : (∫ t, imbalance a t ∂unitLaw) = 0 := by
  have he (t : ℝ) : HasDerivAt (fun y => swave a y*cwave a y)
      (imbalance a t*(2*π)) t := by
    refine ((swave_der a t).mul (cwave_der a t)).congr_deriv ?_
    unfold imbalance cwave swave
    linear_combination 2*π*(Real.sin_sq_add_cos_sq (a+2*π*t))
  have hh := unit_zero he ((imbalance_cont a).mul continuous_const) (by simp [swave,cwave])
  rw [integral_mul_const] at hh
  exact (mul_eq_zero.mp hh).resolve_right (by positivity)

variable (p : Patch F)
def energy (x : ι → ℝ) := ∑ i ∈ p.ids, swave (p.a i) (x i)^2
lemma energy_cont : Continuous (energy p) :=
  continuous_finsetSum _ fun i _ => ((swave_cont _).comp (continuous_apply _)).pow 2
lemma variance_bound :
    (∫ x, ((p.ids.card:ℝ)-2*energy p x)^2 ∂cube ι) ≤ (p.ids.card:ℝ) := by
  have he := orth_bound p.ids (fun i => imbalance (p.a i)) (fun _ => imbalance_cont _)
    (fun _ _ => imbalance_zero _) (fun _ => 1) (fun i _ t => imbalance_sq _ _)
  simpa only [imbalance,energy,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,← mul_sum] using he
end Many
end
end PartVariance

section PartProbability
noncomputable section
namespace Many
open Osc Osc.Tiny Real MeasureTheory Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {F : (ι → ℝ) → ℝ}
variable (p : Patch F) {d : ℝ}

lemma integral_rise (d : ℝ) :
    (∫ x, rise d (F x) * energy p x ∂cube ι) ≤ 6 * p.ids.card := by
  apply le_trans _ (ramp_cost p d)
  have hi (i : ι) (_ : i ∈ p.ids) :
      Integrable (fun x => ramp d (F x) * p.vec i (x i)) (cube ι) :=
    cube_int (((ramp_cont d).comp p.f).mul ((p.vec_cont i).comp (continuous_apply i)))
  have hj (i : ι) (_ : i ∈ p.ids) :
      Integrable (fun x => rise d (F x) * swave (p.a i) (x i)^2) (cube ι) :=
    cube_int (((rise_cont d).comp p.f).mul (((swave_cont _).comp (continuous_apply _)).pow 2))
  simp only [energy,Patch.score,mul_sum]
  rw [integral_finsetSum _ hj,integral_finsetSum _ hi]
  exact (sum_congr rfl fun i hi => ramp_axis d p.f i _ _ (p.pos i hi) (p.wave i hi)).le

lemma gate_cost (hd : 0 < d) (x m V : ℝ) :
    m^2*nearZero d x^2 ≤ (4*d*m)*(rise d x * V)+(m-2*V)^2 := by
  obtain ⟨ha,hb⟩ := nearZero_bounds hd x
  have hh : nearZero d x^2 ≤ nearZero d x := by nlinarith
  have hu := mul_le_mul_of_nonneg_left hh (sq_nonneg m)
  have hv := mul_le_mul_of_nonneg_right hb (sq_nonneg (m-2*V))
  have ht := mul_nonneg ha (sq_nonneg V)
  unfold nearZero at *
  linarith only [hu,hv,ht]

lemma probability (hd : 0 < d) :
    (∫ x, nearZero d (F x)^2 ∂cube ι) ≤ 24*d + (p.ids.card:ℝ)⁻¹ := by
  let m : ℝ := p.ids.card
  have hm : 0 < m := Nat.cast_pos.mpr (card_pos.mpr p.ne)
  have hf := cube_int (((nearZero_cont d).comp p.f).pow 2)
  have hi := cube_int (((rise_cont d).comp p.f).mul (energy_cont p))
  have hj := cube_int ((continuous_const (y := m) |>.sub
    (continuous_const (y := 2) |>.mul (energy_cont p))).pow 2)
  have he := integral_mono (hf.const_mul (m^2)) ((hi.const_mul (4*d*m)).add hj)
    (fun x => gate_cost hd (F x) m (energy p x))
  simp only [Pi.add_apply,Function.comp_apply] at he
  rw [integral_const_mul,integral_add (hi.const_mul _) hj,integral_const_mul] at he
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hm)
  apply he.trans
  apply (add_le_add (mul_le_mul_of_nonneg_left (integral_rise p d) (by positivity))
    (variance_bound p)).trans_eq
  change 4*d*m*(6*m)+m = m^2*(24*d+m⁻¹)
  field_simp
  ring
end Many
end
end PartProbability

section PartRare
noncomputable section
namespace Many
open Osc Complex Finset MeasureTheory
open PrimeRows (X)
variable {K : ℕ} {S : Spec K} {b : Base} {j : ℝ}

lemma Bench.upper_cost (h : Bench S b j) : ((upper S.g.Q K).card:ℝ)⁻¹ ≤ b.w (-2000000) := by
  have hn : 8*(step S.g.Q:ℝ) ≤ b.w 2 := b.mul_le
    (h.fund.num (by norm_num)) h.armed.period (by positivity) le_rfl
  have hu : (K:ℝ) ≤ 8*(step S.g.Q:ℝ)*(upper S.g.Q K).card := by exact_mod_cast upper_card h.cell.big
  rw [← b.inv]
  apply (inv_le_inv₀ (Nat.cast_pos.mpr (card_pos.mpr (upper_nz h.cell.big))) (b.p _)).mpr
  apply le_of_mul_le_mul_left _ (b.p 2)
  rw [b.prod]
  exact ((b.le (by decide)).trans h.reserve.large).trans
    (hu.trans (mul_le_mul_of_nonneg_right hn (by positivity)))

lemma Bench.rare (h : Bench S b j) (z : ℂ) :
    Mom (law K) 2 (fun x => nearZero (b.w (-1030000)) (S.bright x z).re) (b.w (-510000)) := by
  let d := b.w (-1030000)
  let p := (frozen S.g.Q K S.d).patches h.cell.big S.G (chart (Real.log K) S.c z)
  have hm : Continuous (fun x => nearZero d (S.bright x z).re) := (nearZero_cont d).comp p.f
  apply Mom.from_mono (by decide) (b.nn _) hm.aestronglyMeasurable (cube_int (hm.pow 2))
  · exact Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs,sq_abs];exact le_rfl
  rw [b.pow]
  exact (probability p (b.p _)).trans (b.add_le
    (b.mul_le (h.fund.num (by norm_num)) le_rfl (b.nn _) (k := -1029999) le_rfl)
    h.upper_cost (by decide) (by decide))
end Many
end
end PartRare
