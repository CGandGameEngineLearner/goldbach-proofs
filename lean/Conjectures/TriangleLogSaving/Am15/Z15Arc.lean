import Conjectures.TriangleLogSaving.Am15.Z14Far

section PartArc
noncomputable section
namespace Many
open Osc MeasureTheory Complex Metric
open Real (pi)
variable {j : ℝ} {w z : ℂ}

def loop (j : ℝ) (t : ℝ) := circleMap (j:ℂ) 3 t
def loopLaw := volume.restrict (Set.Icc (0:ℝ) (2*pi))
instance loop_finite : IsFiniteMeasure loopLaw := by unfold loopLaw;infer_instance
lemma loop_vol : loopLaw.real Set.univ ≤ 8 := by
  simp only [loopLaw,Measure.real,Measure.restrict_apply_univ,Real.volume_Icc,sub_zero,
    ENNReal.toReal_ofReal (show 0 ≤ 2*pi by positivity)]
  linarith [Real.pi_lt_four]
lemma loop_ct (j : ℝ) : Continuous (loop j) := continuous_circleMap _ _
lemma loop_dist (j t : ℝ) : dist (loop j t) (j:ℂ) = 3 :=
  circleMap_mem_sphere _ (by norm_num) _
lemma ball_tile (j : ℝ) : closedBall (j:ℂ) 3 ⊆ tile j 4 := by
  intro z hz
  rw [mem_closedBall,dist_eq_norm] at hz
  have he := (abs_re_le_norm (z-j)).trans hz
  have hh := (abs_im_le_norm (z-j)).trans hz
  simp only [sub_re,sub_im,ofReal_re,ofReal_im,sub_zero] at he hh
  exact ⟨by linarith,by linarith⟩
lemma loop_in (j t : ℝ) : loop j t ∈ tile j 4 :=
  ball_tile j (mem_closedBall.mpr (loop_dist j t).le)

def edgeCost (j : ℝ) (F : ℂ → ℂ) := ∫ t, ‖F (loop j t)‖ ∂loopLaw
lemma edge_nn (j : ℝ) (F : ℂ → ℂ) : 0 ≤ edgeCost j F := integral_nonneg fun _ => norm_nonneg _

lemma from_loop {F : ℂ → ℂ} (ha : AnalyticOnNhd ℂ F (tile j 4))
    (hw : w ∈ closedBall (j:ℂ) 2) : ‖F w‖ ≤ 3*edgeCost j F := by
  have hc : Continuous (fun t => F (loop j t)) :=
    continuous_iff_continuousAt.mpr fun t =>
      (ha _ (loop_in j t)).continuousAt.comp (loop_ct j).continuousAt
  have hi : Integrable (fun t => 3*‖F (loop j t)‖) loopLaw :=
    (continuous_const.mul hc.norm).continuousOn.integrableOn_compact isCompact_Icc
  have hd : DifferentiableOn ℂ F (closedBall (j:ℂ) 3) :=
    fun _ hz => (ha _ (ball_tile _ hz)).differentiableAt.differentiableWithinAt
  rw [mem_closedBall] at hw
  have hcau := hd.circleIntegral_sub_inv_smul (w := w) (mem_ball.mpr (by linarith))
  apply le_trans (b := ‖(2*pi*I:ℂ) • F w‖)
  · rw [norm_smul,norm_mul,norm_I,mul_one,norm_mul,norm_ofNat,norm_real,
      Real.norm_eq_abs,abs_of_pos Real.pi_pos]
    exact le_mul_of_one_le_left (norm_nonneg _) (by linarith [Real.pi_gt_three])
  rw [← hcau,circleIntegral,intervalIntegral.integral_of_le (by positivity : 0 ≤ 2*pi),
    ← integral_Icc_eq_integral_Ioc,edgeCost,← integral_const_mul]
  apply norm_integral_le_of_norm_le hi
  refine Filter.Eventually.of_forall fun t => ?_
  have hx : 1 ≤ ‖loop j t-w‖ := by
    rw [← dist_eq_norm];linarith [dist_triangle (loop j t) w (j:ℂ),loop_dist j t]
  rw [norm_smul,deriv_circleMap,norm_mul,norm_circleMap_zero,norm_I,mul_one,
    abs_of_pos (by norm_num : (0:ℝ)<3),norm_smul,norm_inv]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hx))
    (by norm_num)
end Many
end
end PartArc

section PartSensor
noncomputable section
namespace Many
open Osc
open MeasureTheory
open scoped ComplexConjugate
open PrimeRows (X)
variable {K : ℕ} {S : Spec K} {b : Base} {a c j k l : ℝ} {f g : ℂ → ℂ}

namespace Spec
variable (S : Spec K)
def reader (j : ℝ) (f : ℂ → ℂ) := tally (tile j 4) S.bright f
def smooth (b : Base) (j a : ℝ) (f : ℂ → ℂ) :=
  regular (tile j 4) (fun _ => S.ratio a^2) f S.bright (horizon b)
def focus (b : Base) (j a : ℝ) (f : ℂ → ℂ) :=
  project S.g.body (S.smooth b j a f)
def scanline (a : ℝ) (f : ℂ → ℂ) (x : X K) := scan f (S.alpha a) (S.subject x)
end Spec


lemma Cell.sensor (h : Cell S j) (hf : Weigh j l f) (b : Base) (a : ℝ) :
    Repr (law K) (rays j (horizon b)) (S.smooth b j a f) (S.scanline a f) := by
  have hr := regular_repr h.pack hf.test (horizon_nonneg b) (S.ratio a)
  have he : (fun x => scan f (S.ratio a) (S.bright x)) = S.scanline a f := by
    funext x p
    simp only [Spec.scanline,scan,Osc.note,Spec.scale_der,Spec.scale_up,S.cancel]
  rw [he] at hr
  exact hr

lemma Cell.focus (h : Cell S j) (hf : Weigh j l f) (b : Base) (a : ℝ) :
    Repr (law K) (rays j (horizon b)) (S.focus b j a f)
      (fun x p => front f p * S.avgNote a p x) := by
  have he : down S.g.body (S.scanline a f) = (fun x p => front f p * S.avgNote a p x) := by
    funext x p
    rw [down,Spec.avgNote,← integral_const_mul];rfl
  rw [← he]
  exact (h.sensor hf b a).down _

lemma Cell.focusTwo (h : Cell S j) (h' : Cell S k)
    (hf : Weigh j l f) (hg : Weigh k l g) (b : Base) (a c : ℝ) :
    Form (law K) ((rays j (horizon b)).prod (rays k (horizon b)))
      (project S.g.body (paired (S.smooth b j a f) (S.smooth b k c g)))
      (fun x w => frontPair f g w * S.avgTwo a c w.1 w.2 x) := by
  have he : down S.g.body (cross (S.scanline a f) (S.scanline c g)) =
      (fun x w => frontPair f g w * S.avgTwo a c w.1 w.2 x) := by
    funext x w
    rw [down,Spec.avgTwo,← integral_const_mul]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun y => ?_
    simp only [cross,Spec.scanline,scan,frontPair,map_mul,Spec.subject,Spec.scene];ring
  rw [← he]
  exact ((h.sensor hf b a).cross (h'.sensor hg b c)).down _
end Many
end
end PartSensor

section PartSoft
noncomputable section
namespace Many
open Osc
open MeasureTheory
variable {K : ℕ} {S : Spec K} {b : Base} {p r : Ray} {i j k : ℤ}

lemma Point.slow (h : Point S b p) :
    1 ≤ Osc.slow (horiz p) * (b.w 25000000000*(1+‖p.2.2‖)) := by
  rw [Osc.slow,le_inv_mul_iff₀ (by positivity),mul_one,horiz,abs_mul,mul_add,mul_one]
  apply add_le_add (b.ge (by decide))
  rw [mul_comm]
  exact mul_le_mul ((abs_of_nonneg h.time.1).trans_le (h.time.2.trans
    (b.le (by decide)))) (norm_fst_le p.2.2) (abs_nonneg _) (b.nn _)

lemma Point.soft_bound (h : Point S b p) : growth 23 p.2.2 ≤ b.w 25000000000*soft p := by
  apply (le_mul_of_one_le_left (growth_pos _ _).le h.slow).trans_eq
  rw [soft,growth,growth,pow_succ]
  ring

lemma Point.soft_lb (h : Point S b p) : b.w (-25000000000) ≤ soft p := by
  rw [← b.inv,inv_le_iff_one_le_mul₀' (b.p _)]
  exact (growth_one ..).trans h.soft_bound

lemma Point.huge (h : Point S b p) (hx : ¬ Lite b p) : b.w 400000000000 ≤ soft p := by
  unfold Lite at hx
  have he : b.w 20000000000 ≤ 1+‖p.2.2‖ := by
    apply le_trans _ (le_add_of_nonneg_left zero_le_one)
    exact le_of_not_ge hx
  have ht := pow_le_pow_left₀ (b.nn _) he 23
  rw [b.pow] at ht
  have big := ht.trans h.soft_bound
  have lt : b.w 25000000000 * b.w 400000000000 ≤ b.w 25000000000 * soft p := by
    rw [b.prod]
    exact (b.le (by decide)).trans big
  exact b.left_reduce lt

lemma Point.double_lb (h : Point S b p) (hr : Point S b r) :
    b.w (-50000000000) ≤ double p r := by
  have hm := mul_le_mul h.soft_lb hr.soft_lb (b.nn _) (soft_pos _).le
  rw [b.prod] at hm;exact hm

lemma Point.large_pair (h : Point S b p) (hr : Point S b r) (hx : ¬ (Lite b p ∧ Lite b r)) :
    b.w 375000000000 ≤ double p r := by
  by_cases hp : Lite b p
  · have hm := mul_le_mul h.soft_lb (hr.huge (fun hh => hx ⟨hp,hh⟩)) (b.nn _) (soft_pos _).le
    rw [b.prod] at hm;exact hm
  have hm := mul_le_mul (h.huge hp) hr.soft_lb (b.nn _) (soft_pos _).le
  rw [b.prod] at hm;exact hm
end Many
end
end PartSoft

section PartActualSingle
noncomputable section
namespace Many
open Osc
open MeasureTheory
open PrimeRows (X)
variable {K : ℕ} {S : Spec K} {b : Base} {p : Ray} {j q : ℝ} {a : ℤ}

def Spec.jump (S : Spec K) (j : ℝ) (p : Ray) (x : X K) :=
  S.avgNote j p x - S.avgNote j (flipRay p) x

lemma Point.tail (h : Point S b p) (hl : Level S b j a) (hp : ¬ Lite b p) :
    Mom (law K) 2 (S.avgNote j p) (b.w (-300000000000)*soft p) :=
  (h.note hl).weak (b.weight (h.huge hp) (by decide))

lemma Point.nearNote (h : Point S b p) (hl : Level S b j a) (hp : Lite b p) :
    Mom (law K) 2 (fun x => S.avgNote j p x-S.mainNote j p x)
      (b.w (-300000000000)*soft p) :=
  ((h.spot hp).note hl).weak (b.weight h.soft_lb (by decide))

lemma Point.size (h : Point S b p) (hl : Level S b j a) (ht : p.1 ∈ tile j 4) :
    Mom (law K) 2 (S.avgNote j p) (b.w 255*soft p) := by
  by_cases hp : Lite b p
  · obtain ⟨q,hq⟩ := (h.spot hp).tip hl ht
    exact ((hq.main.enlarge (soft_ge p)).via_diff (h.nearNote hl hp)).weak
      (b.pair (soft_pos p).le (by decide) (by decide))
  exact (h.tail hl hp).pad (soft_pos p).le (by decide)

lemma Point.plain (h : Point S b p) (hl : Level S b j 100000) (ht : p.1 ∈ tile j 4)
    (hp : Lite b p) :
    Mom (law K) 2 (fun x => S.avgNote j p x-Osc.plain j p) (b.w (-640000)*soft p) := by
  obtain ⟨q,hq⟩ := (h.spot hp).tip hl ht
  exact (h.nearNote hl hp).link ((hq.plain le_rfl).enlarge (soft_ge _))
    (soft_pos _).le (by decide) (by decide)

lemma Point.aim (h : Point S b p) (hl : Level S b j a) (ht : p.1 ∈ tile j 4)
    (hp : Lite b p) :
    Mom (law K) 2 (fun x => S.jump j p x-Osc.aim j p (S.bias b j x))
      (b.w (biasCost a-2340000)*soft p) := by
  obtain ⟨q,hq⟩ := (h.spot hp).tip hl ht
  have hh := h.flip.nearNote hl (Lite.flip.mpr hp)
  rw [soft_flip] at hh
  have hm := (h.nearNote hl hp).sub hh
  simp only [sub_sub_sub_comm (S.avgNote j p _) (S.mainNote j p _)] at hm
  exact (hm.weak (b.pair (soft_pos p).le (k := -200000000000) (by decide) (by decide))).link
    (hq.aim.enlarge (soft_ge _)) (soft_pos _).le (by unfold biasCost;split <;> omega) (by omega)

lemma Point.jump_tail (h : Point S b p) (hl : Level S b j a) (hp : ¬ Lite b p) :
    Mom (law K) 2 (S.jump j p) (b.w (-200000000000)*soft p) := by
  have hh := h.flip.tail hl (mt Lite.flip.mp hp)
  rw [soft_flip] at hh
  exact ((h.tail hl hp).sub hh).weak (b.pair (soft_pos p).le (by decide) (by decide))
end Many
end
end PartActualSingle

section PartFarBound
noncomputable section
namespace Many.Far
open Osc
open MeasureTheory
open PrimeRows (X)
variable {K : ℕ} {S : Spec K} {b : Base} {a c m : ℤ} {p r : Ray} {j k q v : ℝ}

lemma main (h : Far S b j k a c m p r q v) :
    Mom (law K) 2 (S.gap j k p r)
      (b.w (350-m)*(slow (horiz p)*slow (horiz r))) := by
  let s : Scale := ⟨b,1+q+v,by linarith [h.left.cost.peak.nn,h.right.cost.peak.nn]⟩
  have he : s.y = 1+q+v := rfl
  have hg := Scale.far_gain (s := s) h.left.cost.peak h.right.cost.peak he.ge
  have hc := (h.offsets he).1.connected h.left.armed.toRich (h.both he).1 hg
    (by decide) (l := 350-m) (by omega)
  rw [← S.joint] at hc
  rw [show S.gap j k p r = _ from funext (S.gap_eq j k p r)]
  exact hc.m

lemma symm (h : Far S b j k 100000 c m p r q v) :
    Mom (law K) 2 (fun x => S.gap j k p r x - S.gap j k (flipRay p) r x)
      (b.w (350-m-min m 650000)*(slow (horiz p)*slow (horiz r))) := by
  let s : Scale := ⟨b,1+q+v,by linarith [h.left.cost.peak.nn,h.right.cost.peak.nn]⟩
  have he : s.y = 1+q+v := rfl
  have hg := Scale.far_gain (s := s) h.left.cost.peak h.right.cost.peak he.ge
  obtain ⟨h₁,h₂,h₃⟩ := h.shifts he
  have hx := h.offsets he
  have hc := hx.1.swing hx.2 h.left.armed.toRich (h.both he).1 (h.both he).2 hg
    (by decide) (mul_pos (slow_pos _) (slow_pos _)).le h₁ h₂ h₃
    (l := 350-m-min m 650000) (by omega) (by omega)
  simp only [Spec.gap_eq,S.indep_flip,S.flip_pairV]
  rw [← S.joint] at hc
  exact hc
end Many.Far
end
end PartFarBound

section PartGapCost
noncomputable section
namespace Many
open Osc
open MeasureTheory
open scoped ComplexConjugate
open PrimeRows (X)
variable {K : ℕ} {S : Spec K} {b : Base} {p r : Ray} {j k : ℝ} {a c : ℤ}

def Spec.avgGap (S : Spec K) (j k : ℝ) (p r : Ray) (x : X K) :=
  S.avgTwo j k p r x - S.avgNote j p x * conj (S.avgNote k r x)

def Spec.avgSwing (S : Spec K) (j k : ℝ) (p r : Ray) (x : X K) :=
  S.avgGap j k p r x - S.avgGap j k (flipRay p) r x

lemma Point.tailGap (h : Point S b p) (hr : Point S b r) (hl : Level S b j a)
    (hk : Level S b k c) (hp : ¬ (Lite b p ∧ Lite b r)) :
    Mom (law K) 1 (S.avgGap j k p r) (b.w (-300000000000)*double p r) := by
  have ha := (h.two hr hl hk).smaller (by decide : 1 ≤ 1) (by decide)
  have hb := ((h.note hl).mul (p := 1) (hr.note hk).conj).weak (b.prod _ _).le
  exact (ha.sub hb).weak ((b.add (k := 8000001) le_rfl le_rfl).trans
    (b.weight (h.large_pair hr hp) (by decide)))

lemma Point.cltGap (h : Point S b p) (hr : Point S b r) (hl : Level S b j a)
    (hk : Level S b k c) (hp : Lite b p ∧ Lite b r) :
    Mom (law K) 1 (fun x => S.avgGap j k p r x - S.gap j k p r x)
      (b.w (-300000000000)*double p r) := by
  have ha := (h.spot hp.1).note hl
  have hb := (hr.spot hp.2).note hk
  have hu := ((h.note hl).via_diff ha.swap).weak (b.add (k := 4000001) le_rfl (by decide))
  have ht := ha.product_sub (n := 1) hb hu (hr.note hk)
  rw [b.prod,b.prod] at ht
  have hy := ht.weak (b.add (k := -490000000000) (by decide) (by decide))
  have hz := ((h.spot hp.1).two (hr.spot hp.2) hl hk).smaller (by decide : 1 ≤ 1) (by decide)
  simp only [Spec.avgGap, Spec.gap,sub_sub_sub_comm (S.avgTwo j k p r _) (S.avgNote j p _ * _)]
  exact (hz.sub hy).weak ((b.add (k := -480000000000) (by decide) (by decide)).trans
    (b.weight (h.double_lb hr) (by decide)))
end Many
end
end PartGapCost

section PartActualFar
noncomputable section
namespace Many
open Osc
open MeasureTheory
variable {K : ℕ} {S : Spec K} {b : Base} {p r : Ray} {j k q v : ℝ} {a c m u : ℤ}

structure Apart (b : Base) (K : ℕ) (j k : ℝ) (a c m : ℤ) : Prop where
  large : 1000 ≤ m
  small : m ≤ 2399997-max a c
  lo : b.w m ≤ |k-j|
  hi : |k-j| ≤ 40*Real.log K

lemma Far.swing (h : Far S b j k a c m p r q v) (hu : u = 0 ∨ a = 100000 ∧ u = 650000) :
    Mom (law K) 1 (fun x => S.gap j k p r x - S.gap j k (flipRay p) r x)
      (b.w (360-m-min m u)*double p r) := by
  rcases hu with rfl | ⟨rfl,rfl⟩
  · have hf : Far S b j k a c m (flipRay p) r q v :=
      ⟨h.left.flip,h.right,h.large,h.small,h.lo,h.hi⟩
    have hl := h.large
    have ht := hf.main.enlarge (double_ge ..)
    rw [double_flip] at ht
    exact (((h.main.enlarge (double_ge ..)).sub ht).weak
      (b.pair (double_pos ..).le (by omega) (by omega))).smaller (by decide) (by decide)
  exact ((h.symm.enlarge (double_ge ..)).pad (double_pos ..).le (by omega)).smaller
    (by decide) (by decide)

lemma Point.swing (h : Point S b p) (hr : Point S b r) (hl : Level S b j a)
    (hk : Level S b k c) (ht : p.1 ∈ tile j 4) (hv : r.1 ∈ tile k 4)
    (hd : Apart b K j k a c m) (hu : u = 0 ∨ a = 100000 ∧ u = 650000) :
    Mom (law K) 1 (S.avgSwing j k p r) (b.w (370-m-min m u)*double p r) := by
  have hu' := hd.small
  have ha := hl.lo
  have he : -200000000000+1 ≤ 370-m-min m u := by omega
  by_cases hp : Lite b p ∧ Lite b r
  · obtain ⟨q,hq⟩ := (h.spot hp.1).tip hl ht
    obtain ⟨v,hv'⟩ := (hr.spot hp.2).tip hk hv
    have hf : Far S b j k a c m p r q v := ⟨hq,hv',hd.large,hd.small,hd.lo,hd.hi⟩
    have hh := h.flip.cltGap hr hl hk ⟨Lite.flip.mpr hp.1,hp.2⟩
    rw [double_flip] at hh
    have hm := (h.cltGap hr hl hk hp).sub hh
    simp only [sub_sub_sub_comm (S.avgGap j k p r _) (S.gap j k p r _)] at hm
    exact ((hf.swing hu).via_diff (f := S.avgSwing j k p r) (hm.weak
      (b.pair (double_pos ..).le (k := -200000000000) (by decide) (by decide)))).weak
      (b.pair (double_pos ..).le (by omega) he)
  have hh := h.flip.tailGap hr hl hk (fun hx => hp ⟨Lite.flip.mp hx.1,hx.2⟩)
  rw [double_flip] at hh
  exact ((h.tailGap hr hl hk hp).sub hh).weak (b.pair (double_pos ..).le (by omega) (by omega))
end Many
end
end PartActualFar

section PartDepart
noncomputable section
namespace Many
open Osc
open MeasureTheory
open scoped ComplexConjugate
open PrimeRows (X)
variable {K : ℕ} {S : Spec K} {b : Base} {j k l : ℝ} {f g : ℂ → ℂ}

lemma Cell.jump (h : Cell S j) (hf : Weigh j l f) (b : Base) :
    Form (law K) (rays j (horizon b)) (fun x => S.focus b j j f x + S.focus b j j f x)
      (fun x p => front f p * S.jump j p x) := by
  have hx := (h.focus hf b j).form
  have he : (fun x p => front f p * S.avgNote j p x +
      front f (flipRay p) * S.avgNote j (flipRay p) x) =
      (fun x p => front f p * S.jump j p x) := by
    funext x p;rw [Spec.jump,flipRay_front];ring
  rw [← he]
  exact hx.plus (hx.shift (flip_mp _ _))

lemma Cell.gap (h : Cell S j) (h' : Cell S k)
    (hf : Weigh j l f) (hg : Weigh k l g) (b : Base) :
    Form (law K) ((rays j (horizon b)).prod (rays k (horizon b)))
      (depart S.g.body (S.smooth b j j f) (S.smooth b k k g))
      (fun x w => frontPair f g w * S.avgGap j k w.1 w.2 x) := by
  have ha := h.focusTwo h' hf hg b j k
  have hb := (h.focus hf b j).cross (h'.focus hg b k)
  have he := ha.diff hb
  have hi : (fun x w => frontPair f g w * S.avgTwo j k w.1 w.2 x -
      cross (fun y p => front f p * S.avgNote j p y)
        (fun y r => front g r * S.avgNote k r y) x w) =
      (fun x w => frontPair f g w * S.avgGap j k w.1 w.2 x) := by
    funext x w; simp only [cross,Spec.avgGap,frontPair,map_mul];ring
  rw [← hi];exact he

lemma Cell.swing (h : Cell S j) (h' : Cell S k)
    (hf : Weigh j l f) (hg : Weigh k l g) (b : Base) :
    let D := depart S.g.body (S.smooth b j j f) (S.smooth b k k g)
    Form (law K) ((rays j (horizon b)).prod (rays k (horizon b))) (fun x => D x+D x)
      (fun x w => frontPair f g w * S.avgSwing j k w.1 w.2 x) := by
  have ha := h.gap h' hf hg b
  have he : (fun x w => frontPair f g w * S.avgGap j k w.1 w.2 x +
      frontPair f g (flipRay w.1,w.2) * S.avgGap j k (flipRay w.1) w.2 x) =
      (fun x w => frontPair f g w * S.avgSwing j k w.1 w.2 x) := by
    funext x w;simp only [Spec.avgSwing,frontPair,flipRay_front];ring
  rw [← he]
  exact ha.plus (ha.shift ((flip_mp _ _).prod (MeasurePreserving.id _)))
end Many
end
end PartDepart

section PartActualNear
noncomputable section
namespace Many
open Osc
open MeasureTheory
open PrimeRows (X)
variable {K : ℕ} {S T : Spec K} {b : Base} {p r : Ray} {j k : ℝ} {a c : ℤ}

lemma Point.exchange (h : Point S b p) (h' : Point T b p) (hl : Level S b j 100000)
    (hl' : Level T b j 100000) (ht : p.1 ∈ tile j 4) :
    Mom (law K) 2 (fun x => S.avgNote j p x-T.avgNote j p x)
      (b.w (-630000)*soft p) := by
  by_cases hp : Lite b p
  · exact (h.plain hl ht hp).parallel (h'.plain hl' ht hp) (soft_pos _).le (by decide) (by decide)
  exact ((h.tail hl hp).sub (h'.tail hl' hp)).weak (b.pair (soft_pos _).le (by decide) (by decide))

lemma Point.equalize (h : Point S b p) (hr : Point S b r) (hl : Level S b j 100000)
    (hk : Level S b k 100000) (ht : p.1 ∈ tile j 4) (hu : r.1 ∈ tile k 4)
    (hh : |k-j| ≤ b.w 1000) (hp : Lite b p ∧ Lite b r) :
    Mom (law K) 2 (fun x => S.avgTwo j j p r x - twin j p r)
      (b.w (-520000)*blend j p r) := by
  obtain ⟨q,hq⟩ := (h.spot hp.1).tip hl ht
  obtain ⟨v,hv⟩ := (hr.spot hp.2).tip hk hu
  obtain ⟨s,hs⟩ := near_exists hq hv hh
  have hb := (h.double_lb hr).trans (blend_ge j p r)
  have he := ((h.spot hp.1).two (hr.spot hp.2) hl hl).weak
    (b.weight hb (k := -300000000000) (by decide))
  exact he.link (hs.main.enlarge (le_add_of_nonneg_right (double_pos p r).le))
    (blend_pos j p r).le (by decide) (by decide)

lemma Point.exchangeTwo (h : Point S b p) (hr : Point S b r)
    (h' : Point T b p) (hr' : Point T b r) (hl : Level S b j 100000)
    (hk : Level S b k 100000) (hl' : Level T b j 100000) (hk' : Level T b k 100000)
    (ht : p.1 ∈ tile j 4) (hu : r.1 ∈ tile k 4) (hh : |k-j| ≤ b.w 1000) :
    Mom (law K) 2 (fun x => S.avgTwo j j p r x - T.avgTwo j j p r x)
      (b.w (-510000)*blend j p r) := by
  by_cases hp : Lite b p ∧ Lite b r
  · exact (h.equalize hr hl hk ht hu hh hp).parallel (h'.equalize hr' hl' hk' ht hu hh hp)
      (blend_pos j p r).le (by decide) (by decide)
  exact ((h.two hr hl hl).sub (h'.two hr' hl' hl')).weak
    ((b.add (k := 8000001) le_rfl le_rfl).trans
      (b.weight ((h.large_pair hr hp).trans (blend_ge ..)) (by decide)))
end Many
end
end PartActualNear
