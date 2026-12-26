import Conjectures.TriangleLogSaving.Am15.Z11Reflect

section PartGates
noncomputable section
namespace Many
open Osc
open Complex Finset MeasureTheory
open PrimeRows (X coord)
variable {K : ℕ}

structure Armed (S : Spec K) (b : Base) : Prop extends Ready S.g b where
  rem : ∀ z, Close K z → ∀ k, ‖small K (Real.log K) z k‖ ≤ b.w (-5000000000000)

structure Gate (S : Spec K) (s : Scale) (j : ℝ) (f : ℕ → Vec)
    (F : ℝ → Vec) (a : ℤ) (L : ℝ) : Prop where
  armed : Armed S s.b
  level : Level S s.b j a
  align : S.Aligned j f F L
  cheap : L ≤ s.b.w 1100000000000
  tame : Tame 1 (s.w 5000 1) F

namespace Spec
variable (S : Spec K)
def marginal (j : ℝ) (f : ℕ → Vec) (x : X K) :=
  play S.g (S.col j f) 1 0 + stream S.g S.g.left (S.col j f) x + stream S.g S.g.right (S.col j f) x
def headCol (j : ℝ) (F : ℝ → Vec) := S.col j (fun r => S.upperTag j r • F 0)
def topTerm (j : ℝ) (F : ℝ → Vec) := stream S.g S.g.right (S.headCol j F)
end Spec

variable {S : Spec K} {s : Scale} {j L : ℝ} {a : ℤ} {f : ℕ → Vec} {F : ℝ → Vec} {r : ℕ}

lemma Gate.error (h : Gate S s j f F a L) :
    S.errRate L (s.w 5000 1)/S.amp j ≤ s.w 5000 1 := by
  have hh := h.armed.toReady.err h.cheap (by decide : (0:ℤ) ≤ 5000)
  exact (s.ratio hh h.level.main).trans (s.le (by decide) le_rfl)

lemma Gate.low (h : Gate S s j f F a L) (hr : 0 < r) (ht : r < point S.g.Q S.g.n) :
    ‖S.col j f r‖ ≤ s.w 5001 1 := by
  have hh := h.align.bottom h.armed.wide h.tame hr ht
  rw [Spec.col_norm]
  apply (div_le_div_of_nonneg_right hh h.level.pos.le).trans
  rw [add_div,mul_div_cancel_left₀ _ h.level.pos.ne']
  exact s.plus h.error le_rfl le_rfl le_rfl le_rfl le_rfl

lemma Gate.high (h : Gate S s j f F a L) (hr : r ∈ S.g.right) :
    ‖(S.col j f - S.headCol j F) r‖ ≤ s.w 5000 1 := by
  rw [Pi.sub_apply,Spec.headCol,Spec.col,Spec.col,← smul_sub,norm_smul,norm_inv,Spec.amp_cast,
    inv_mul_eq_div]
  exact (div_le_div_of_nonneg_right (h.align.top h.tame hr) h.level.pos.le).trans h.error

lemma Gate.upper (h : Gate S s j f F a L) (r : ℕ) :
    ‖S.headCol j F r‖ ≤ s.w (weight a+5001) 1 := by
  rw [Spec.headCol,Spec.col_norm,norm_smul]
  have ht := (S.tag_bound j r).trans h.armed.budget
  have hv := s.timesL ht (h.tame.val 0 ⟨le_rfl,zero_le_one⟩) (norm_nonneg _)
  exact (s.ratio hv h.level.amp).trans (s.le (by omega) le_rfl)
end Many
end
end PartGates

section PartMargin
noncomputable section
namespace Many
open Osc
open Complex Finset MeasureTheory
open PrimeRows (X coord)
variable {K : ℕ} {S : Spec K} {s : Scale} {j L : ℝ} {a : ℤ} {f : ℕ → Vec} {F : ℝ → Vec}

lemma Gate.exact (h : Gate S s j f F a L) :
    Mom (law K) 8 (fun x => S.marginal j f x - S.topTerm j F x) (s.w (-1194000) 1) := by
  have hr := h.armed.toReady
  have hn : 1 < point S.g.Q S.g.n := by
    exact (point_strict S.g.Q) (S.g.start.trans S.g.ordered)
  have h₁ := Mom.const (μ := law K) (by decide : 1 ≤ 8) (hr.lone (f := S.col j f) (h.low (by decide) hn))
  have hl := hr.stream S.g.left_sub S.g.left_cost (f := S.col j f) (fun i hi =>
    h.low (axes_mem.mp (S.g.left_sub hi)).1.le (lt_of_lt_of_le (mem_filter.mp hi).2 S.g.size))
  have hu := hr.stream S.g.right_sub S.g.right_cost (f := S.col j f - S.headCol j F) (fun _ => h.high)
  have ht := (h₁.add hl).add hu
  simp only [stream_sub,← add_sub_assoc] at ht
  exact ht.weak (s.plus (s.add (k := -1194990) (p := 1)
    (by decide) (by decide) le_rfl le_rfl) le_rfl (by decide) (by decide) le_rfl le_rfl)

lemma Gate.top (h : Gate S s j f F a L) :
    Mom (law K) 8 (S.topTerm j F) (s.w (weight a-1194995) 1) :=
  (h.armed.toReady.stream S.g.right_sub S.g.right_cost (f := S.headCol j F)
    (fun i _ => h.upper i)).weak (s.le (by omega) le_rfl)

lemma Gate.all (h : Gate S s j f F a L) :
    Mom (law K) 8 (S.marginal j f) (s.w (weight a-1193000) 1) :=
  (h.top.via_diff h.exact).weak (s.add (by omega) (by have := weight_pos a;omega) le_rfl le_rfl)

lemma Level.alpha {b : Base} (h : Level S b j a) (hr : Ready S.g b) :
    |S.alpha j| ≤ b.w (weight a-1199999) := by
  rw [Spec.alpha,abs_of_nonneg (by have := h.pos;have := S.g.scale_pos;positivity),hr.sqrt,b.inv]
  have hh := (inv_le_inv₀ h.pos (b.p _)).mpr h.amp
  rw [b.inv,neg_neg] at hh
  exact b.mul_le (b.mul_le hr.scale le_rfl (b.nn _) (k := -1199999) le_rfl) hh (inv_nonneg.mpr h.pos.le) (by omega)

lemma Level.dust {b : Base} (h : Level S b j a) (hr : Armed S b) {p : Ray}
    (hp : Site K S.c p.1) (hc : Spec.loadRow p ≤ b.w 1100000000000) :
    ‖S.dust j p‖ ≤ b.w (-3000000000000) := by
  apply (view_norm p (S.alpha j) (hr.rem _ hp.touch)).trans
  exact b.mul_le hc (b.mul_le (h.alpha hr.toReady) le_rfl (b.nn _) (k := -4900000000000)
    (by have := weight_le a;omega)) (mul_nonneg (abs_nonneg _) (b.nn _)) (by decide)
end Many
end
end PartMargin

section PartTip
noncomputable section
namespace Many
open Osc
open Complex MeasureTheory
open PrimeRows (X coord)
variable {K : ℕ}

structure Tip (S : Spec K) (b : Base) (j : ℝ) (a : ℤ) (p : Ray) (q : ℝ) : Prop where
  armed : Armed S b
  level : Level S b j a
  site : Site K S.c p.1
  tile : p.1 ∈ Osc.tile j 4
  cheap : Spec.loadRow p ≤ b.w 1000000000000
  cost : Band.Cost (signal j p) (Band.fee 8) q

variable {S : Spec K} {s : Scale} {b : Base} {j k q : ℝ} {a : ℤ} {p : Ray}

namespace Tip
variable (h : Tip S b j a p q)

lemma cheap' (h : Tip S b j a p q) : Spec.loadRow p ≤ b.w 1100000000000 :=
  h.cheap.trans (b.le (by decide))
lemma live (h : Tip S s.b j a p q) (hy : 1+q ≤ s.y) :
    (1+8)*Real.exp 4 ≤ s.w 4 1 ∧ Band.fee 8*q ≤ s.w 4 1 := by
  have he := fee8 h.armed.toRich
  refine ⟨(probe8 h.armed.toRich).trans (s.cost (by decide) _),?_⟩
  have hh := s.timesL he (s.w1.ge : s.y ≤ s.w 0 1) s.y_pos.le
  exact (mul_le_mul_of_nonneg_left (by linarith : q ≤ s.y)
    (zero_le_one.trans h.cost.large)).trans (hh.trans (s.le (by decide) le_rfl))

lemma port (h : Tip S s.b j a p q) (hy : 1+q ≤ s.y) :
    Tame 1 (s.w 4 1) (Osc.port j p) :=
  port_tame h.site.thin (tile_slide h.tile) (h.live hy).1 h.cost (h.live hy).2
lemma stern (h : Tip S s.b j a p q) (hy : 1+q ≤ s.y) :
    Tame 1 (s.w 4 1) (Osc.stern j p) :=
  stern_tame h.site.thin (tile_slide h.tile) (h.live hy).1 h.cost (h.live hy).2

lemma rapid (h : Tip S s.b j a p q) (hy : 1+q ≤ s.y) :
    Rapid (s.w 4 1) (Osc.port j p) := by
  have he := fee8 h.armed.toRich
  have hn := zero_le_one.trans h.cost.large
  have hv := mul_nonneg hn h.cost.peak.nn
  refine rapid_port h.site.thin (tile_slide h.tile) h.cost ?_ ?_
  · have hh := (mul_le_mul_of_nonneg_left (by linarith : q ≤ s.y) hn).trans
      (s.timesL he (s.w1.ge : s.y ≤ s.w 0 1) s.y_pos.le)
    exact (s.timesL he hh hv).trans (s.le (by decide) le_rfl)
  have hh : 100*Real.exp 4 ≤ s.b.w 1 := by
    rw [show Real.exp 4 = Real.exp 1^4 by rw [← Real.exp_nat_mul];norm_num]
    apply h.armed.num
    have hi := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le 4
    linarith
  exact hh.trans (s.cost (by decide) _)

lemma gate (h : Tip S s.b j a p q) (hy : 1+q ≤ s.y) :
    Gate S s j (S.raw p) (Osc.port j p) a (Spec.loadRow p) :=
  ⟨h.armed,h.level,S.aligned h.site j,h.cheap',(h.port hy).weak zero_le_one le_rfl (s.le (by decide) le_rfl)⟩
lemma price (h : Tip S s.b j a p q) (hy : 1+q ≤ s.y) :
    Proxy S.g S.η j (S.leftCol j p) (Osc.port j p) (s.w 4 1) (s.w (drift 4 a) 1) :=
  (S.aligned h.site j).sharp h.armed.toReady h.cheap' (by decide) (h.port hy) (h.rapid hy) h.level
lemma price' (h : Tip S s.b j a p q) (hy : 1+q ≤ s.y) :
    Proxy S.g S.η j (S.rightCol j p) (Osc.stern j p) (s.w 4 1) (s.w (drift 4 a) 1) :=
  (S.aligned_rev h.site j).sharp h.armed.toReady h.cheap' (by decide) (h.stern hy) (h.rapid hy).back h.level

lemma buffered (h : Tip S s.b j a p q) (hy : s.y = 1+q) :
    Buffer s (ideal (Osc.port j p)) (S.V j p) 10 20 (a-2390000) := by
  have hh := h.price hy.ge
  have hs := shield_of h.armed.toRich (by decide : (0:ℤ) ≤ 1) hy.le hh.tune rfl h.cost (fee8 h.armed.toRich)
  exact (hh.buffer h.armed.toReady h.level.lo h.level.hi (by decide) (by decide) hs).pad
    (by decide) (by decide) (by unfold loss;omega)
end Tip
end Many
end
end PartTip

section PartBias
noncomputable section
namespace Many
open Osc
open Complex Finset MeasureTheory
open PrimeRows (X)
variable {K : ℕ} {S : Spec K} {b : Base} {j k a : ℝ}
namespace Spec

def den (S : Spec K) (b : Base) (j : ℝ) := max (b.w (-2280000)) (S.amp j)
def peg (S : Spec K) (b : Base) (j : ℝ) (r : ℕ) : Vec :=
  (((S.den b j:ℂ)⁻¹*S.upperTag j r)*2,0,0)
def bias (S : Spec K) (b : Base) (j : ℝ) (x : X K) :=
  (stream S.g S.g.right (S.peg b j) x).1
lemma den_aux (b : Base) (i : ℤ) (x : ℝ) : 0 < max (b.w i) x :=
  lt_of_lt_of_le (b.p i) (le_max_left _ _)
lemma den_pos (S : Spec K) (b : Base) (j : ℝ) : 0 < S.den b j := by
  unfold den
  generalize (-2280000:ℤ) = n
  exact den_aux b n (S.amp j)
lemma den_eq {a : ℤ} (h : Level S b j a) : S.den b j = S.amp j :=
  max_eq_right h.main

lemma head_peg {a : ℤ} (h : Level S b j a) (p : Ray) (r : ℕ) :
    S.headCol j (port j p) r = (horiz p:ℂ) • S.peg b j r := by
  simp [headCol,peg,den_eq h,col,port,taps,probeD,signal_zero];ring

lemma play_peg (S : Spec K) (b : Base) (j : ℝ) (r : ℕ) (t : ℝ) :
    (play S.g (S.peg b j) r t).2 = 0 := by
  simp [play,act,duo,peg,oscillate]

lemma bias_top {a : ℤ} (h : Level S b j a) (p : Ray) (x : X K) :
    S.topTerm j (port j p) x = solo (horiz p*S.bias b j x) 0 := by
  have ht (r : ℕ) (t : ℝ) : play S.g (S.headCol j (port j p)) r t =
      horiz p • play S.g (S.peg b j) r t := by
    rw [play,play,head_peg h,smul_comm,act_scale]
  have hz : (stream S.g S.g.right (S.peg b j) x).2 = 0 := by
    simp [stream_sum,Prod.snd_sum,play_peg]
  have hh : S.topTerm j (port j p) x = horiz p • stream S.g S.g.right (S.peg b j) x := by
    simp only [topTerm,stream_sum,ht,smul_sum]
  rw [hh,bias,solo]
  exact Prod.ext rfl (by rw [Prod.smul_snd,hz,smul_zero];rfl)
lemma bias_ct (S : Spec K) (b : Base) (j : ℝ) : Continuous (S.bias b j) :=
  (stream_ct _ _ _).fst
end Spec
end Many
end
end PartBias

section PartTagLip
noncomputable section
namespace Many.Spec
open Osc
open Complex Finset
variable {K r : ℕ} {j k : ℝ} (S : Spec K)
lemma tag_eq (hr : 0 < r) (j : ℝ) :
    S.upperTag j r = S.η r • ∑ a ∈ powers S.g.Q K r,
      (choir S.g.Q K S.d).term S.c a*cis (j*freq (Real.log K) (r*part a)) := by
  simp only [upperTag,spin,smul_eq_mul,Finset.mul_sum,arg,freq_shift hr,mix_move,mul_assoc]

lemma tag_lip (hr : r ∈ S.g.right) (h : |j-k| ≤ 10) :
    ‖S.upperTag j r - S.upperTag k r‖ ≤ (10*pot S.g.Q)*(S.g.debt/Real.log K) := by
  have hp : 0 < r := (axes_mem.mp (S.g.right_sub hr)).1.le
  rw [S.tag_eq hp,S.tag_eq hp,← smul_sub,norm_smul,eta_norm,one_mul,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ a ∈ powers S.g.Q K r, (Real.sqrt (part a))⁻¹ * (10*(S.g.debt/Real.log K)) := by
      refine sum_le_sum fun a ha => ?_
      have hx := S.g.freq_mem (Nat.mul_pos hp (part_pos a)) (powers_mem.mp ha)
      rw [← mul_sub,norm_mul,mass_norm]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply (cis_lip _ _).trans
      rw [← sub_mul,abs_mul,abs_of_nonneg hx.1]
      apply mul_le_mul h _ hx.1 (by norm_num)
      exact (top_freq S.g hr ha).2
    _ ≤ _ := by
      rw [← sum_mul]
      have hn : 0 ≤ S.g.debt/Real.log K := div_nonneg (by linarith [S.g.debt_large]) S.g.logpos.le
      exact (mul_le_mul_of_nonneg_right (mass_total _) (by positivity)).trans_eq (by ring)
end Many.Spec
end
end PartTagLip

section PartRatio
noncomputable section
namespace Many
open Osc Complex
variable {K : ℕ} {S : Spec K} {b : Base} {j k : ℝ} {a : ℤ}

lemma Level.amp_gap (hj : Level S b j a) (hr : Ready S.g b) (h : |j-k| ≤ 10) :
    |S.amp j-S.amp k| ≤ b.w (a-2399997)*S.amp j := by
  let A := choir S.g.Q K S.d
  let t := S.arg k - S.arg j
  have ht : |t| ≤ b.w (-2399999) := by
    unfold t
    rw [S.arg_gap,abs_sub_comm,hr.log]
    exact (div_le_div_of_nonneg_right (h.trans (hr.num (by norm_num))) (b.nn _)).trans_eq (b.div _ _)
  have hx : ‖S.C k-S.C j‖ ≤ A.cost* |t|^2 + ‖S.D j‖* |t| := by
    have he := norm_sub_le (S.C k-S.C j+S.D j*I*(t:ℂ)) (S.D j*I*(t:ℂ))
    rw [add_sub_cancel_right,norm_mul,norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs] at he
    exact he.trans (add_le_add (A.two _ _) le_rfl)
  rw [abs_sub_comm]
  apply ((abs_norm_sub_norm_le _ _).trans hx).trans
  have hc : A.cost ≤ b.w 1 := (choir_cost ..).trans hr.cap
  have hw := b.mul_le hc ((pow_le_pow_left₀ (abs_nonneg _) ht 2).trans_eq (b.pow _ 2))
    (sq_nonneg _) (k := -4799997) (by decide)
  have hn := hj.lo
  have h₁ : A.cost* |t|^2 ≤ b.w (a-2399998)*S.amp j := by
    apply hw.trans
    apply le_trans _ (mul_le_mul_of_nonneg_left hj.main (b.nn _))
    rw [b.prod];exact b.le (by omega)
  have h₂ : ‖S.D j‖* |t| ≤ b.w (a-2399998)*S.amp j := by
    apply (mul_le_mul hj.slope ht (abs_nonneg _) (mul_nonneg (b.nn _) hj.pos.le)).trans_eq
    rw [mul_right_comm,b.prod];congr 2;omega
  apply (add_le_add h₁ h₂).trans
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (b.add (by omega) (by omega)) hj.pos.le

lemma Level.inv_gap (hj : Level S b j a) (hk : Level S b k a) (hr : Ready S.g b)
    (h : |j-k| ≤ 10) :
    ‖(S.amp j:ℂ)⁻¹ - (S.amp k:ℂ)⁻¹‖ ≤ b.w (a+weight a-2399997) := by
  rw [inv_cost hj.pos hk.pos]
  have hh := (div_le_iff₀ hj.pos).mpr (hj.amp_gap hr h)
  exact (div_le_div₀ (b.nn _) hh (b.p _) hk.amp).trans_eq
    (by rw [b.div];congr 1;omega)
end Many
end
end PartRatio

section PartBiasMove
noncomputable section
namespace Many
open Osc Complex MeasureTheory
variable {K : ℕ} {S : Spec K} {b : Base} {j k : ℝ} {a : ℤ}

lemma peg_move (hr : Ready S.g b) (h : |j-k| ≤ 10)
    (hj : Level S b j a) (hk : Level S b k a) {r : ℕ}
    (he : r ∈ S.g.right) :
    ‖(S.peg b j - S.peg b k) r‖ ≤ b.w (a+weight a-2399993) := by
  simp only [Pi.sub_apply,Spec.peg,Prod.mk_sub_mk,sub_self,Prod.norm_def,norm_zero,max_le_iff,
    Spec.den_eq hj,Spec.den_eq hk]
  have h₁ := hj.inv_gap hk hr h
  have h₂ : ‖(S.amp k:ℂ)⁻¹‖ ≤ b.w (weight a) := by
    rw [norm_inv,Spec.amp_cast]
    exact ((inv_le_inv₀ hk.pos (b.p _)).mpr hk.amp).trans_eq (by rw [b.inv,neg_neg])
  have h₃ := (S.tag_lip he h).trans (b.mul_le (show 10*pot S.g.Q ≤ b.w 1 from
    le_trans (by linarith [pot_pos S.g.Q]) hr.cap)
    hr.rate hr.debt_nn (k := -2399998) (by decide))
  have h₄ := (S.tag_bound j r).trans hr.budget
  have hn := hj.lo
  refine ⟨?_,b.nn _⟩
  rw [← sub_mul,show (S.amp j:ℂ)⁻¹*S.upperTag j r - (S.amp k:ℂ)⁻¹*S.upperTag k r =
    ((S.amp j:ℂ)⁻¹-(S.amp k:ℂ)⁻¹)*S.upperTag j r +
      (S.amp k:ℂ)⁻¹*(S.upperTag j r-S.upperTag k r) by ring]
  have h₅ := b.lift_mul h₁ h₄ (k := a+weight a-2399996) (by omega)
  have h₆ := b.lift_mul h₂ h₃ (k := a+weight a-2399996) (by omega)
  exact b.lift_mul (b.lift_add h₅ h₆ (k := a+weight a-2399995) (by omega) (by omega))
    ((show ‖(2:ℂ)‖ = 2 by norm_num).trans_le b.w2) (by omega)

lemma bias_move (hr : Ready S.g b) (h : |j-k| ≤ 10) (hj : Level S b j a) (hk : Level S b k a) :
    Mom (law K) 8 (fun x => S.bias b j x - S.bias b k x) (b.w (a+weight a-3599988)) := by
  let s : Scale := ⟨b,1,le_rfl⟩
  have ht := hr.stream (z := s) S.g.right_sub S.g.right_cost (f := S.peg b j-S.peg b k)
    (fun _ he => s.cast (peg_move hr h hj hk he))
  rw [show stream S.g S.g.right (S.peg b j-S.peg b k) = _ from
    funext (stream_sub S.g.right (S.peg b j) (S.peg b k) (q := S.g))] at ht
  exact ht.fst.weak ((s.w0 _).trans_le (b.le (by omega)))
end Many
end
end PartBiasMove
