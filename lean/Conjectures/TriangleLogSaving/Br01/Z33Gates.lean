import Conjectures.TriangleLogSaving.Br01.Z32Observe

section PartGates
noncomputable section
namespace Osc
open Complex Finset MeasureTheory
open PrimeRows (X coord)
variable {K : ℕ}

structure Armed (S : Spec K) (b : Base) : Prop extends Ready S.g b where
  rem : ∀ z, Close K z → ∀ k, ‖small K (Real.log K) z k‖ ≤ b.w (-5000000000000)

structure Level (S : Spec K) (b : Base) (j : ℝ) (a : ℤ) : Prop where
  lo : 0 ≤ a
  hi : a ≤ 1300000
  amp : b.w (-a) ≤ S.amp j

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
  play K (S.col j f) 1 0 + stream K S.g.left (S.col j f) x + stream K S.g.right (S.col j f) x
def headCol (j : ℝ) (F : ℝ → Vec) := S.col j (fun r => S.upperTag j r • F 0)
def topTerm (j : ℝ) (F : ℝ → Vec) := stream K S.g.right (S.headCol j F)
end Spec

variable {S : Spec K} {s : Scale} {j L : ℝ} {a : ℤ} {f : ℕ → Vec} {F : ℝ → Vec} {r : ℕ}

lemma Level.pos {b : Base} (h : Level S b j a) : 0 < S.amp j := (b.p _).trans_le h.amp

lemma Gate.error (h : Gate S s j f F a L) :
    S.errRate L (s.w 5000 1)/S.amp j ≤ s.w 5000 1 := by
  have hh := h.armed.toReady.err h.cheap (by decide : (0:ℤ) ≤ 5000)
  exact (s.ratio hh h.level.amp).trans (s.le (by have := h.level.hi;omega) le_rfl)

lemma Gate.low (h : Gate S s j f F a L) (hr : Odd r) (ht : r < oddAt S.g.n) :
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
    ‖S.headCol j F r‖ ≤ s.w (a+5001) 1 := by
  rw [Spec.headCol,Spec.col_norm,norm_smul]
  have ht := (S.tag_bound j r).trans (h.armed.toRich.num (show (4:ℝ) ≤ 10^80 by norm_num))
  have hv := s.timesL ht (h.tame.val 0 ⟨le_rfl,zero_le_one⟩) (norm_nonneg _)
  exact (s.ratio hv h.level.amp).trans (s.le (by omega) le_rfl)
end Osc
end
end PartGates

section PartMargin
noncomputable section
namespace Osc
open Complex Finset MeasureTheory
open PrimeRows (X coord)
variable {K : ℕ} {S : Spec K} {s : Scale} {j L : ℝ} {a : ℤ} {f : ℕ → Vec} {F : ℝ → Vec}

lemma Gate.exact (h : Gate S s j f F a L) :
    Mom (law K) 8 (fun x => S.marginal j f x - S.topTerm j F x) (s.w (-1194000) 1) := by
  have hr := h.armed.toReady
  have hn : 1 < oddAt S.g.n := by
    have := S.g.start;have := S.g.ordered;unfold oddAt;omega
  have h₁ := Mom.const (μ := law K) (by decide : 1 ≤ 8) (hr.lone (f := S.col j f) (h.low odd_one hn))
  have hl := hr.stream S.g.left_sub S.g.left_cost (f := S.col j f) (fun i hi =>
    h.low (axes_mem.mp (S.g.left_sub hi)).2.2 (lt_of_lt_of_le (mem_filter.mp hi).2 S.g.size))
  have hu := hr.stream S.g.right_sub S.g.right_cost (f := S.col j f - S.headCol j F) (fun _ => h.high)
  have ht := (h₁.add hl).add hu
  simp only [stream_sub,← add_sub_assoc] at ht
  exact ht.weak (s.plus (s.add (k := -1194990) (p := 1)
    (by decide) (by decide) le_rfl le_rfl) le_rfl (by decide) (by decide) le_rfl le_rfl)

lemma Gate.top (h : Gate S s j f F a L) :
    Mom (law K) 8 (S.topTerm j F) (s.w (a-1194996) 1) :=
  (h.armed.toReady.stream S.g.right_sub S.g.right_cost (f := S.headCol j F)
    (fun i _ => h.upper i)).weak (s.le (by omega) le_rfl)

lemma Gate.all (h : Gate S s j f F a L) :
    Mom (law K) 8 (S.marginal j f) (s.w (a-1193000) 1) :=
  (h.top.via_diff h.exact).weak (s.add (by omega) (by have := h.level.lo;omega) le_rfl le_rfl)

lemma Level.alpha {b : Base} (h : Level S b j a) (hr : Ready S.g b) :
    |S.alpha j| ≤ b.w (a-1200000) := by
  rw [Spec.alpha,abs_of_nonneg (by have := h.pos;positivity),hr.sqrt,b.inv]
  have hh := (inv_le_inv₀ h.pos (b.p _)).mpr h.amp
  rw [b.inv,neg_neg] at hh
  exact b.mul_le le_rfl hh (inv_nonneg.mpr h.pos.le) (by omega)

lemma Level.dust {b : Base} (h : Level S b j a) (hr : Armed S b) {p : Ray}
    (hp : Site K S.c p.1) (hc : Spec.loadRow p ≤ b.w 1100000000000) :
    ‖S.dust j p‖ ≤ b.w (-3000000000000) := by
  apply (view_norm p (S.alpha j) (hr.rem _ hp.touch)).trans
  exact b.mul_le hc (b.mul_le (h.alpha hr.toReady) le_rfl (b.nn _) (k := -4900000000000)
    (by have := h.hi;omega)) (mul_nonneg (abs_nonneg _) (b.nn _)) (by decide)
end Osc
end
end PartMargin

section PartBias
noncomputable section
namespace Osc
open Complex Finset MeasureTheory
open PrimeRows (X)
variable {K : ℕ} {S : Spec K} {b : Base} {j k a : ℝ}
namespace Spec

def den (S : Spec K) (b : Base) (j : ℝ) := max (b.w (-1300000)) (S.amp j)
def peg (S : Spec K) (b : Base) (j : ℝ) (r : ℕ) : Vec :=
  (((S.den b j:ℂ)⁻¹*S.upperTag j r)*2,0,0)
def bias (S : Spec K) (b : Base) (j : ℝ) (x : X K) :=
  (stream K S.g.right (S.peg b j) x).1
lemma den_aux (b : Base) (i : ℤ) (x : ℝ) : 0 < max (b.w i) x :=
  lt_of_lt_of_le (b.p i) (le_max_left _ _)
lemma den_pos (S : Spec K) (b : Base) (j : ℝ) : 0 < S.den b j := by
  unfold den
  generalize (-1300000:ℤ) = n
  exact den_aux b n (S.amp j)
lemma den_lip (S : Spec K) (b : Base) (j k : ℝ) :
    |S.den b j - S.den b k| ≤ 20*(|j-k|/Real.log K) := by
  have he := S.amp_lip j k
  have hn := (abs_nonneg _).trans he
  unfold den
  rw [abs_le] at he ⊢
  exact ⟨by rcases max_choice (b.w (-1300000)) (S.amp j) with h|h <;>
          rcases max_choice (b.w (-1300000)) (S.amp k) with g|g <;>
          linarith [le_max_left (b.w (-1300000)) (S.amp j),le_max_right (b.w (-1300000)) (S.amp j)],
    by rcases max_choice (b.w (-1300000)) (S.amp j) with h|h <;>
          rcases max_choice (b.w (-1300000)) (S.amp k) with g|g <;>
          linarith [le_max_left (b.w (-1300000)) (S.amp k),le_max_right (b.w (-1300000)) (S.amp k)]⟩

lemma den_eq {a : ℤ} (h : Level S b j a) : S.den b j = S.amp j :=
  max_eq_right ((b.le (by have := h.hi;omega)).trans h.amp)

lemma head_peg {a : ℤ} (h : Level S b j a) (p : Ray) (r : ℕ) :
    S.headCol j (port j p) r = (horiz p:ℂ) • S.peg b j r := by
  simp [headCol,peg,den_eq h,col,port,taps,probeD,signal_zero];ring

lemma play_peg (S : Spec K) (b : Base) (j : ℝ) (r : ℕ) (t : ℝ) :
    (play K (S.peg b j) r t).2 = 0 := by
  simp [play,act,duo,peg,oscillate]

lemma bias_top {a : ℤ} (h : Level S b j a) (p : Ray) (x : X K) :
    S.topTerm j (port j p) x = solo (horiz p*S.bias b j x) 0 := by
  have ht (r : ℕ) (t : ℝ) : play K (S.headCol j (port j p)) r t =
      horiz p • play K (S.peg b j) r t := by
    rw [play,play,head_peg h,smul_comm,act_scale]
  have hz : (stream K S.g.right (S.peg b j) x).2 = 0 := by
    simp [stream_sum,Prod.snd_sum,play_peg]
  have hh : S.topTerm j (port j p) x = horiz p • stream K S.g.right (S.peg b j) x := by
    simp only [topTerm,stream_sum,ht,smul_sum]
  rw [hh,bias,solo]
  exact Prod.ext rfl (by rw [Prod.smul_snd,hz,smul_zero];rfl)
lemma bias_ct (S : Spec K) (b : Base) (j : ℝ) : Continuous (S.bias b j) :=
  (stream_ct _ _ _).fst
end Spec
end Osc
end
end PartBias

section PartTagLip
noncomputable section
namespace Osc.Spec
open Complex Finset
variable {K r : ℕ} {j k : ℝ} (S : Spec K)
lemma tag_eq (hr : 0 < r) (j : ℝ) :
    S.upperTag j r = S.η r • ∑ a ∈ powers K r,
      mix S.u (origin S.b S.c) a*cis (j*freq (Real.log K) (r*2^a)) := by
  simp only [upperTag,spin,smul_eq_mul,Finset.mul_sum,arg,Grid.shift hr,mix_move,mul_assoc]

lemma tag_lip (hr : r ∈ S.g.right) (h : |j-k| ≤ 10) :
    ‖S.upperTag j r - S.upperTag k r‖ ≤ 40*(S.g.debt/Real.log K) := by
  have hp : 0 < r := (axes_mem.mp (S.g.right_sub hr)).1.le
  rw [S.tag_eq hp,S.tag_eq hp,← smul_sub,norm_smul,eta_norm,one_mul,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ a ∈ powers K r, (Real.sqrt 2)⁻¹ ^ a * (10*(S.g.debt/Real.log K)) := by
      refine sum_le_sum fun a ha => ?_
      have hx := S.g.freq_mem (show 1 ≤ r*2^a by change 0 < _;positivity)
        ((powers_mem hp).mp ha)
      rw [← mul_sub,norm_mul,mix_size]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply (cis_lip _ _).trans
      rw [← sub_mul,abs_mul,abs_of_nonneg hx.1]
      apply mul_le_mul h _ hx.1 (by norm_num)
      rw [Grid.shift hp]
      exact (sub_le_self _ (div_nonneg (mul_nonneg (by positivity)
        (by linarith [log2_lo])) S.g.logpos.le)).trans (S.g.right_freq hr)
    _ ≤ _ := by
      rw [← sum_mul]
      have hn : 0 ≤ S.g.debt/Real.log K := div_nonneg (by linarith [S.g.debt_large]) S.g.logpos.le
      exact (mul_le_mul_of_nonneg_right (sum_dyadic _) (by positivity)).trans_eq (by ring)
end Osc.Spec
end
end PartTagLip

section PartPeg
noncomputable section
namespace Osc
open Complex Finset MeasureTheory
open PrimeRows (X)

variable {K : ℕ} {S : Spec K} {b : Base} {j k : ℝ} {a : ℤ}

lemma inv_cost {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ‖(x:ℂ)⁻¹ - (y:ℂ)⁻¹‖ = |x-y| / x / y := by
  rw [← ofReal_inv,← ofReal_inv,← ofReal_sub,norm_real,Real.norm_eq_abs,
    show x⁻¹ - y⁻¹ = (y-x)/x/y by field_simp, abs_div,abs_div,
    abs_of_pos hx,abs_of_pos hy,abs_sub_comm]

lemma Level.above (h : Level S b j a) : b.w (-a) ≤ S.den b j :=
  (h.amp.trans_eq (Spec.den_eq h).symm)

lemma den_move (hr : Ready S.g b) (h : |j-k| ≤ 10) :
    |S.den b j-S.den b k| ≤ b.w (-2399999) := by
  apply (S.den_lip b j k).trans
  rw [← mul_div_assoc,hr.log]
  apply (div_le_div_of_nonneg_right _ (b.nn _)).trans_eq (b.div 1 2400000)
  exact hr.toRich.num (by linarith : 20*|j-k| ≤ (10:ℝ)^80)

lemma peg_move (hr : Ready S.g b) (h : |j-k| ≤ 10) (ha : 0 ≤ a)
    (hj : b.w (-a) ≤ S.den b j) (hk : b.w (-a) ≤ S.den b k) {r : ℕ}
    (he : r ∈ S.g.right) :
    ‖(S.peg b j - S.peg b k) r‖ ≤ b.w (2*a-2399995) := by
  have hd := den_move hr h
  simp only [Pi.sub_apply,Spec.peg,Prod.mk_sub_mk,sub_self,Prod.norm_def,norm_zero,max_le_iff]
  generalize S.den b j = x at hd hj ⊢
  generalize S.den b k = y at hd hk ⊢
  have hA := (b.p (-a)).trans_le hj
  have hB := (b.p (-a)).trans_le hk
  have h₁ : ‖(x:ℂ)⁻¹ - (y:ℂ)⁻¹‖ ≤ b.w (2*a-2399999) := by
    rw [inv_cost hA hB]
    have hh := div_le_div₀ (b.nn _) hd (b.p _) hj
    have hx := div_le_div₀ (div_nonneg (b.nn _) (b.nn _)) hh (b.p _) hk
    rw [b.div,b.div] at hx
    exact hx.trans (b.le (by omega))
  have h₂ : ‖(y:ℂ)⁻¹‖ ≤ b.w a := by
    rw [norm_inv,norm_real,Real.norm_eq_abs,abs_of_pos hB]
    exact ((inv_le_inv₀ hB (b.p _)).mpr hk).trans_eq (by rw [b.inv,neg_neg])
  have h₃ := (S.tag_lip he h).trans (b.mul_le (hr.toRich.num (show (40:ℝ) ≤ 10^80 by norm_num))
    hr.rate hr.debt_nn (k := -2399998) (by decide))
  have h₄ := (S.tag_bound j r).trans (hr.toRich.num (show (4:ℝ) ≤ 10^80 by norm_num))
  refine ⟨?_,b.nn _⟩
  rw [← sub_mul,show (x:ℂ)⁻¹*S.upperTag j r - (y:ℂ)⁻¹*S.upperTag k r =
    ((x:ℂ)⁻¹-(y:ℂ)⁻¹)*S.upperTag j r +
      (y:ℂ)⁻¹*(S.upperTag j r-S.upperTag k r) by ring]
  have h₅ := b.lift_mul h₁ h₄ (k := 2*a-2399998) (by omega)
  have h₆ := b.lift_mul h₂ h₃ (k := 2*a-2399998) (by omega)
  exact b.lift_mul (b.lift_add h₅ h₆ (k := 2*a-2399997) (by omega) (by omega))
    ((show ‖(2:ℂ)‖ = 2 by norm_num).trans_le b.w2) (by omega)
end Osc
end
end PartPeg

section PartDrawParts
noncomputable section
namespace Osc
open MeasureTheory Filter
variable {X A B : Type} [MeasurableSpace X] [NormedAddCommGroup A] [NormedAddCommGroup B] {μ : Measure X}
  {n : ℕ} {T : ℝ} {f : X → A × B}

lemma Mom.fst (h : Mom μ n f T) : Mom μ n (fun x => (f x).1) T :=
  h.via h.meas.fst (Eventually.of_forall fun x => norm_fst_le _)
lemma Mom.snd (h : Mom μ n f T) : Mom μ n (fun x => (f x).2) T :=
  h.via h.meas.snd (Eventually.of_forall fun x => norm_snd_le _)
lemma Mom.flip {u : X → A} (h : Mom μ n u T) : Mom μ n (fun x => -u x) T :=
  h.via h.meas.neg (Eventually.of_forall fun x => (norm_neg _).le)

lemma Mom.trim [IsProbabilityMeasure μ] {K : ℕ} {u : X → A} (h : Mom μ n u T)
    {s : Scale} {i : ℤ} {m : ℕ} (he : T ≤ s.w i m) (h₁ : 1 ≤ K) (h₂ : K ≤ n) :
    Mom μ K u (s.w i m) := (h.weak he).smaller h₁ h₂
end Osc
end
end PartDrawParts

section PartBiasMove
noncomputable section
namespace Osc
open MeasureTheory
variable {K : ℕ} {S : Spec K} {b : Base} {j k : ℝ} {a : ℤ}

lemma bias_move (hr : Ready S.g b) (h : |j-k| ≤ 10) (ha : 0 ≤ a) (hu : a ≤ 1300000)
    (hj : b.w (-a) ≤ S.den b j) :
    Mom (law K) 8 (fun x => S.bias b j x - S.bias b k x) (b.w (2*a-3599990)) := by
  have h₁ : b.w (-(a+1)) ≤ S.den b j := (b.le (by omega)).trans hj
  have h₂ : b.w (-(a+1)) ≤ S.den b k := by
    have hd := (abs_le.mp (den_move hr h)).2
    have he : b.w (-(a+1)) + b.w (-2399999) ≤ b.w (-a) := b.add (by omega) (by omega)
    linarith only [hd,he,hj]
  let s : Scale := ⟨b,1,le_rfl⟩
  have ht := hr.stream (z := s) S.g.right_sub S.g.right_cost (f := S.peg b j-S.peg b k)
    (fun _ he => s.cast (peg_move hr h (by omega) h₁ h₂ he))
  rw [show stream K S.g.right (S.peg b j-S.peg b k) = _ from
    funext (stream_sub S.g.right (S.peg b j) (S.peg b k) (K := K))] at ht
  exact ht.fst.weak ((s.w0 _).trans_le (b.le (by omega)))

lemma bias_move_all (hr : Ready S.g b) (h : |j-k| ≤ 10) :
    Mom (law K) 8 (fun x => S.bias b j x - S.bias b k x) (b.w (-999990)) :=
  bias_move hr h (a := 1300000) (by decide) le_rfl (le_max_left _ _)

lemma bias_move_good (hr : Ready S.g b) (h : |j-k| ≤ 10) (hj : Level S b j 525000) :
    Mom (law K) 8 (fun x => S.bias b j x - S.bias b k x) (b.w (-2549990)) :=
  bias_move hr h (a := 525000) (by decide) (by decide) hj.above
end Osc
end
end PartBiasMove
