import Conjectures.TriangleLogSaving.Am15.Z17Flag
import Conjectures.TriangleLogSaving.Am15.Z12Gates

section PartAimLip
noncomputable section
namespace Many
open Osc
open MeasureTheory
open PrimeRows (X)
variable {K : ℕ} {S : Spec K} {b : Base} {p : Ray} {j k q : ℝ} {a i : ℤ}

lemma Tip.slope (h : Tip S b j a p q) :
    ‖Osc.plain j p‖*(1+|horiz p|) ≤ b.w 250*slow (horiz p) := by
  let s := zoom b q h.cost.peak.nn
  have he : s.y = 1+q := rfl
  have hb := h.buffered he
  have hh := (normal_box (s.one_le (by decide)) hb.norm le_rfl).lt
  have hg := Scale.alone_gain (s := s) h.cost.peak he.ge
  have hp : 1+|horiz p| ≤ s.y := (add_le_add le_rfl (signal_horiz h.cost.peak)).trans_eq he.symm
  have ht := s.timesL b.w2 (s.timesPow le_rfl (s.nn 20 2) 2) (sq_nonneg _)
  apply (mul_le_mul hh hp (by positivity) ((norm_nonneg _).trans hh)).trans
  rw [mul_right_comm]
  exact hb.left.absorb.save h.armed.toRich (s.times ht s.w1.ge s.y_pos.le) hg
    (mul_nonneg (by positivity) s.y_pos.le) (by decide) (by decide)

lemma Tip.aim_move (h : Tip S b j a p q)
    (hh : Mom (law K) 8 (fun x => S.bias b j x-S.bias b k x) (b.w i)) :
    Mom (law K) 2 (fun x => Osc.aim j p (S.bias b j x)-Osc.aim j p (S.bias b k x))
      (b.w (i+251)*soft p) := by
  have he (k : ℝ) : Continuous (fun x => Osc.aim j p (S.bias b k x)) := by
    simp only [aim_eq]
    exact ((cis_cont.comp (continuous_const.mul (S.bias_ct b k))).add
      (cis_cont.comp (continuous_const.mul (S.bias_ct b k)).neg)).mul continuous_const
  have hx := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (show |horiz p| ≤ 1+|horiz p| from le_add_of_nonneg_left zero_le_one) (norm_nonneg (Osc.plain j p)))
    (by norm_num : (0:ℝ) ≤ 2))
  have hu : 2*(‖Osc.plain j p‖*|horiz p|) ≤ b.w 251*soft p := by
    apply hx.trans
    apply (mul_le_mul b.w2 h.slope (by positivity) (b.nn _)).trans
    rw [← mul_assoc,b.prod]
    exact mul_le_mul_of_nonneg_left (soft_ge _) (b.nn _)
  apply ((hh.smaller (by decide : 1 ≤ 2) (by decide)).to_norm.scale_major
    (by positivity : 0 ≤ 2*(‖Osc.plain j p‖*|horiz p|))
    ((he j).sub (he k)).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun x => aim_lip j p _ _))).weak
  exact (mul_le_mul_of_nonneg_right hu (b.nn _)).trans_eq
    (by rw [mul_comm _ (b.w i),← mul_assoc,b.prod])
end Many
end
end PartAimLip

section PartShiftPrice
noncomputable section
namespace Many
open Osc
open MeasureTheory Filter
open PrimeRows (X)
variable {K : ℕ} {S : Spec K} {b : Base} {p : Ray} {j t : ℝ} {a i e : ℤ}


lemma Point.jump_size (h : Point S b p) (hl : Level S b j a) (ht : p.1 ∈ tile j 4) :
    Mom (law K) 2 (S.jump j p) (b.w 256*soft p) := by
  have hh := h.flip.size hl ht
  rw [soft_flip] at hh
  exact ((h.size hl ht).sub hh).weak (b.pair (soft_pos _).le le_rfl le_rfl)

lemma Point.jump_move (h : Point S b p) (h' : Point S b (move t p))
    (hl : Level S b j a) (hl' : Level S b (j+t) a)
    (ht : p.1 ∈ tile j 4) (hr : Mom (law K) 8
      (fun x => S.bias b j x - S.bias b (j+t) x) (b.w i))
    (he : biasCost a-2340000+2 ≤ e) (hi : i+253 ≤ e) :
    Mom (law K) 2 (fun x => S.jump j p x - S.jump (j+t) (move t p) x)
      (b.w e * soft p) := by
  by_cases hp : Lite b p
  · have ha := h.aim hl ht hp
    have hb := h'.aim hl' ((move_tile t j p.1).mpr ht) hp
    simp only [move_aim,soft_move] at hb
    obtain ⟨q,hq⟩ := (h.spot hp).tip hl ht
    have hc := hq.aim_move hr
    exact (ha.link hc (soft_pos _).le (k := e-1) (by omega) (by omega)).parallel hb
      (soft_pos _).le (by omega) (by omega)
  have hx : 0 ≤ biasCost a := by unfold biasCost;split <;> omega
  exact ((h.jump_tail hl hp).sub (h'.jump_tail hl' hp)).weak
    (b.pair (soft_pos _).le (by omega) (by omega))
end Many
end
end PartShiftPrice

section PartShifted
noncomputable section
namespace Many
open Osc
open MeasureTheory Filter
open PrimeRows (X)
variable {K : ℕ} {S : Spec K} {b : Base} {p : Ray} {j T l : ℝ} {a i e : ℤ}

lemma Bench.half (h : Bench S b j) (h' : Bench S b (j+halfStep l))
    (ht : 1 ≤ T) (hl : 2 ≤ l) (hb : b.w 2300000 ≤ T)
    (hj : Level S b j a) (hk : Level S b (j+halfStep l) a)
    (hr : Mom (law K) 8 (fun x => S.bias b j x - S.bias b (j+halfStep l) x) (b.w i))
    (he : biasCost a-2340000+2 ≤ e) (hi : i+253 ≤ e) (he' : -2000000 ≤ e) :
    let k := j+halfStep l
    Mom (law K) 2 (fun x => S.focus b j j (piece j T l) x + S.focus b k k (piece k T l) x)
      (b.w (e+30)) := by
  let k := j+halfStep l
  let m := move (halfStep l)
  let f := piece j T l
  let g := piece k T l
  have hf := weigh_piece j ht hl
  have hg := weigh_piece k ht hl
  have hm := move_mp j (horizon b) (halfStep l)
  have ha := h.cell.jump hf b
  have hc := (h'.cell.jump hg b).shift hm
  have hh : Mom (law K) 2 (fun x =>
      (S.focus b j j f x+S.focus b j j f x)+(S.focus b k k g x+S.focus b k k g x))
      (b.w (e+30)) := by
    refine (h.fund.single hl j).apply (ha.plus hc) (by decide) (i := e+3) ?_ (by omega)
    filter_upwards [h.ae,hm.quasiMeasurePreserving.ae h'.ae] with p hp hp'
    have hw := hp.1.jump_move hp'.1 hj hk hp.2 hr he hi
    have hs := hp'.1.jump_size hk hp'.2
    rw [soft_move] at hs
    have h₁ := hw.face (h.fund.front hf p) (soft_basic l p)
    have h₂ := hs.face (h.fund.move_front ht hl j p hb) (soft_basic l p)
    exact (h₁.join_faces h₂).weak (b.pair (alone_nn (zero_le_two.trans hl) _ _) (by omega) (by omega))
  dsimp only
  apply Mom.halve
  convert hh using 1
  funext x
  exact add_add_add_comm _ _ _ _
end Many
end
end PartShifted

section PartTrueMean
noncomputable section
namespace Many
open Osc
open MeasureTheory
open PrimeRows (X)
variable {K : ℕ} {S : Spec K} {b : Base} {j l T : ℝ} {a i e : ℤ}

def Spec.alignMean (S : Spec K) (j T l : ℝ) (x : X K) :=
    let k := j+halfStep l
    S.mean j (piece j T l) x + S.mean k (piece k T l) x

lemma Bench.align (h : Bench S b j) (h' : Bench S b (j+halfStep l))
    (ht : 1 ≤ T) (hl : 2 ≤ l) (hb : b.w 2300000 ≤ T) (hu : l ≤ b.w 3000000)
    (hj : Level S b j a) (hk : Level S b (j+halfStep l) a)
    (hr : Mom (law K) 8 (fun x => S.bias b j x - S.bias b (j+halfStep l) x) (b.w i))
    (he : biasCost a-2340000+2 ≤ e) (hi : i+253 ≤ e) (he' : -2000000 ≤ e) :
    Mom (law K) 2 (S.alignMean j T l) (b.w (e+40)) := by
  have ha := h.half h' ht hl hb hj hk hr he hi he'
  have hx := (h.mean_error (weigh_piece j ht hl) hu hj).short
  have hy := (h'.mean_error (weigh_piece _ ht hl) hu hk).short
  have hw := hx.add hy
  simp only [sub_add_sub_comm] at hw
  exact (ha.via_diff hw).weak
    (b.add_le le_rfl (b.add (k := -390000000) (by decide) (by decide)) (by omega) (by omega))

lemma Bench.align_good (h : Bench S b j) (h' : Bench S b (j+halfStep l))
    (ht : 1 ≤ T) (hl : 2 ≤ l) (hb : b.w 2300000 ≤ T) (hu : l ≤ b.w 3000000)
    (hj : Level S b j 100000) (hk : Level S b (j+halfStep l) 100000) :
    Mom (law K) 2 (S.alignMean j T l) (b.w (-1799960)) := by
  have he : |j-(j+halfStep l)| ≤ 10 := by
    rw [sub_add_cancel_left,abs_neg];linarith [half_le hl]
  have he₁ := h.align h' ht hl hb hu hj hk (bias_move h.armed.toReady he hj hk)
    (e := -1800000) (by decide) (by decide) (by decide)
  exact he₁.weak (b.le (by decide))

lemma Bench.align_rest (h : Bench S b j) (h' : Bench S b (j+halfStep l))
    (ht : 1 ≤ T) (hl : 2 ≤ l) (hb : b.w 2300000 ≤ T) (hu : l ≤ b.w 3000000)
    (ha : 100000 < a) (hj : Level S b j a) (hk : Level S b (j+halfStep l) a) :
    Mom (law K) 2 (S.alignMean j T l) (b.w (a-1259950)) := by
  have he : |j-(j+halfStep l)| ≤ 10 := by
    rw [sub_add_cancel_left,abs_neg];linarith [half_le hl]
  have he₁ := h.align h' ht hl hb hu hj hk (bias_move h.armed.toReady he hj hk)
    (e := a-1259990) (by unfold biasCost;split <;> omega)
    (by have := weight_le a;omega) (by omega)
  exact he₁.weak (b.le (by omega))

lemma Bench.align_size (h : Bench S b j) (h' : Bench S b (j+halfStep l))
    (ht : 1 ≤ T) (hl : 2 ≤ l) :
    Mom (law K) 2 (S.alignMean j T l) (b.w 4) :=
  ((h.mean (weigh_piece j ht hl)).short.add
    (h'.mean (weigh_piece _ ht hl)).short).weak (b.add le_rfl le_rfl)
end Many
end
end PartTrueMean

section PartHall
noncomputable section
namespace Many
open Osc
open Finset
variable {K : ℕ}

structure Hall (S : Spec K) (b : Base) (T l : ℝ) : Prop where
  armed : Armed S b
  fund : Fund b
  reserve : Reserve S.g b
  low : b.w 2300000 ≤ T
  high : T ≤ 16*Real.log K
  freq : 2 ≤ l
  cap : l ≤ b.w 3000000
  atCell : ∀ j ∈ indices T, ∀ t : ℝ, |t| ≤ 2 → Bench S b (j+t)

variable {S : Spec K} {b : Base} {T l t : ℝ} {j k a : ℤ} {s : Finset ℤ}

namespace Hall
lemma large (h : Hall S b T l) : 1 ≤ T := (b.ge (by decide)).trans h.low

lemma bench (h : Hall S b T l) (hj : j ∈ indices T) : Bench S b j := by
  simpa only [add_zero] using h.atCell j hj 0 (by norm_num)

lemma step (h : Hall S b T l) (hj : j ∈ indices T) : Bench S b (j + halfStep l) :=
  h.atCell j hj _ (half_le h.freq)

lemma size (h : Hall S b T l) (hj : j ∈ indices T) : |(j:ℝ)| ≤ 20*Real.log K := by
  linarith [indices_bound hj,h.high,(h.bench hj).cell.log]

lemma diff (h : Hall S b T l) (hj : j ∈ indices T) (hk : k ∈ indices T) :
    distAt j k ≤ 40*Real.log K :=
  (abs_sub _ _).trans (by linarith [h.size hj,h.size hk])

lemma count (h : Hall S b T l) : ((indices T).card:ℝ) ≤ b.w 2400002 := by
  have hh := S.g.logpos
  have hc := card_diam (s := indices T) (M := 40*Real.log K) (by positivity)
    (fun _ hi _ hj => h.diff hj hi)
  have hw := b.mul_le (h.fund.num (show (40:ℝ) ≤ 10^80 by norm_num)) h.armed.log.le hh.le
    (k := 2400001) le_rfl
  exact hc.trans (b.add_le hw b.w0.ge le_rfl (by decide))
end Hall
end Many
end
end PartHall

section PartMobile
noncomputable section
namespace Many
open Osc Finset
open PrimeRows (X coord)
variable {K Q : ℕ}

def lifted (x : X K) (d : Tune) : Tune :=
  fun p a => 2*Real.pi*((a:ℝ)*coord x p) + d p a

lemma Grid.total (g : Grid K) : 4*step g.Q ≤ K := by
  have hp := step_pos' g.Q
  have he := g.room.trans (Nat.cast_le.mpr (g.size.trans g.stop))
  have hc : (4:ℝ)*(step g.Q:ℝ) ≤ K := by nlinarith [g.full]
  exact_mod_cast hc

lemma Grid.prime_bound (g : Grid K) : g.Q ≤ K := by
  have hx := g.total
  have : g.Q ≤ step g.Q := Nat.self_le_factorial _
  omega

def mobile (g : Grid K) (d : Tune) : Scheme g.Q K where
  bias x := biasAngle g.Q (lifted x d)
  ct n := by
    unfold biasAngle lifted coord
    fun_prop
  skip i hi x t := by
    funext n
    refine sum_congr rfl fun p _ => ?_
    have hn : Fin.ofNat (K+1) p.val ≠ i := by
      intro he
      have hc := congrArg Fin.val he
      have hp := upto p
      rw [num_eq (hp.trans g.prime_bound)] at hc
      have := (upper_mem.mp hi).1
      have := g.total
      have : g.Q ≤ step g.Q := Nat.self_le_factorial _
      omega
    simp only [lifted,coord,Function.update_of_ne hn]
  fixed i hi x := by
    refine sum_congr rfl fun p _ => ?_
    simp only [lifted,free_fact (upper_mem.mp hi).2 p,Nat.cast_zero,zero_mul]

lemma shake (g : Grid K) (x y : X K) (d : Tune) (n : ℕ) :
    biasAngle g.Q (lifted (renew (axes g.Q K) x y) d) n =
      biasAngle g.Q (lifted x d) n := by
  refine sum_congr rfl fun p _ => ?_
  have hn : p.val ∉ axes g.Q K := fun hh =>
    ((axes_mem.mp hh).2.2 _ (prime p) (dvd_refl _)).not_ge (upto p)
  simp only [lifted,renew_out x y (axes_odd g.lo) ((upto p).trans g.prime_bound) hn]

lemma mobile_angle (g : Grid K) (x y : X K) (d : Tune) {n : ℕ} (hn : n ∈ Icc 1 K) :
    (mobile g d).angle (renew (axes g.Q K) x y) n =
      phase g.Q (lifted x d) y n := by
  change spinAngle g.Q (renew _ x y) n + biasAngle g.Q (lifted (renew _ x y) d) n =
    spinAngle g.Q y n + _
  rw [shake]
  congr 1
  unfold spinAngle
  split_ifs with he
  · rfl
  have hp := PrimeRows.r_pos g.Q (mem_Icc.mp hn).1
  have hr : PrimeRows.rough g.Q n ∈ axes g.Q K := axes_mem.mpr
    ⟨by omega,(PrimeRows.r_le _ _).trans (mem_Icc.mp hn).2,PrimeRows.r_free _ (mem_Icc.mp hn).1⟩
  rw [renew_in _ _ hr]
end Many
end
end PartMobile

section PartRehold
noncomputable section
namespace Many
open Osc Finset MeasureTheory
open PrimeRows (X)
variable {K : ℕ} {S : Spec K} {b : Base} {T l : ℝ}

def Spec.rehold (S : Spec K) (x : X K) : Spec K := {S with d := lifted x S.d}
def Spec.unheld (S : Spec K) := (mobile S.g S.d).panel S.G (Real.log K) S.c
def Spec.orig (S : Spec K) := (mobile S.g S.d).scene S.G (Real.log K) S.c

lemma Hall.rehold (h : Hall S b T l) (x : X K) : Hall (S.rehold x) b T l := by
  have ha : Armed (S.rehold x) b := ⟨h.armed.toReady,h.armed.rem⟩
  refine ⟨ha,h.fund,h.reserve,h.low,h.high,h.freq,h.cap,?_⟩
  intro j hj t ht
  have hc := h.atCell j hj t ht
  exact ⟨⟨hc.cell.toCell⟩,hc.site,ha,h.fund,h.reserve⟩

lemma Spec.rehold_eq (S : Spec K) (x y : X K) :
    S.unheld (renew (axes S.g.Q K) x y) = (S.rehold x).bright y := by
  funext z
  simp only [unheld,bright,Scheme.panel,Scheme.scene,Scheme.tone,Function.comp_apply,field]
  apply congrArg ((step S.g.Q:ℂ)* ·)
  apply congrArg (remTerm K (chart (Real.log K) S.c z)+ ·)
  refine sum_congr rfl fun n hn => ?_
  simp only [term,mobile_angle S.g x y S.d hn]
  rfl

lemma Spec.rehold_tally (S : Spec K) (x y : X K) (D : Set ℂ) (f : ℂ → ℂ) :
    tally D S.unheld f (renew (axes S.g.Q K) x y) =
      tally D (S.rehold x).bright f y := by
  simp only [tally,S.rehold_eq x y]

lemma Spec.rehold_charge (S : Spec K) (x y : X K) (T l a c : ℝ) :
    chargeAt S.unheld T l a c (renew (axes S.g.Q K) x y) =
      chargeAt (S.rehold x).bright T l a c y := by
  simp only [chargeAt,score,S.rehold_tally]
end Many
end
end PartRehold

section PartPriceCount
noncomputable section
namespace Many
open Osc Finset
variable {K : ℕ} {S U : Spec K} {b : Base} {T l t : ℝ} {a j : ℤ} {s : Finset ℤ}

lemma Hall.few (h : Hall S b T l) (hs : s ⊆ indices T) (ha : 0 ≤ a) (hc : a ≤ 2280000)
    (t : ℝ) (hp : ∀ j ∈ s, ¬ Safe K S.d (b.w (-a)) (S.arg (j+t))) :
    (s.card:ℝ) ≤ b.w (2400001-a) := by
  have hw : 1 ≤ b.w (-a)*Real.log K := by
    rw [h.armed.log,b.prod];exact b.ge (by omega)
  have hh := poor_count (s := s) (d := S.d) (c := S.c) (t := t)
    S.g.logpos (b.p (-a)) (b.small (by omega)) hw (fun i hi => h.size (hs hi)) hp
  rw [h.armed.log,b.prod] at hh
  exact hh.trans (b.mul_le (h.fund.num (by norm_num)) le_rfl (b.nn _) (by omega))

lemma Hall.at_safe (h : Hall S b T l) (ha : 0 ≤ a) (hc : a ≤ 2280000)
    (hp : Safe K S.d (b.w (-a)) (S.arg t))
    (hx : 3*a+1 ≤ weight a ∨ Level S b t 2280000 ∧ 100000 < a) :
    Level S b t a := by
  refine ⟨ha,hc,?_,?_⟩
  · rcases hx with hx|⟨hx,he⟩
    · have hl := (hp.lower S.g.Q).trans
        (mul_le_mul_of_nonneg_right h.armed.guard (norm_nonneg _))
      rw [b.pow] at hl
      exact b.left_reduce ((b.prod _ _).trans_le ((b.le (by omega)).trans hl))
    simpa only [weight,ite_eq_right (not_le.mpr he)] using hx.main
  have hs := hp.speed S.g.Q
  exact hs.trans (mul_le_mul_of_nonneg_right
    ((div_le_div_of_nonneg_right h.armed.speed (b.nn _)).trans
      ((b.div _ _).trans_le (b.le (by omega)))) (norm_nonneg _))

lemma Hall.few_bad (h : Hall S b T l) (hs : s ⊆ indices T) (ha : 100000 ≤ a) (hc : a ≤ 2280000)
    (t : ℝ) (hp : ∀ j ∈ s, ¬ Level S b (j+t) a)
    (hx : ∀ j ∈ s, a = 100000 ∨ Level S b (j+t) 2280000) :
    (s.card:ℝ) ≤ b.w (2400001-a) := by
  apply h.few hs (by omega : 0 ≤ a) hc t
  intro j hj H
  apply hp j hj
  apply h.at_safe (by omega) hc H
  by_cases he : a = 100000
  · subst a;left;decide
  exact .inr ⟨(hx j hj).resolve_left he,by omega⟩

lemma Hall.few_tiny (h : Hall S b T l) (hs : s ⊆ indices T) (t : ℝ)
    (hp : ∀ j ∈ s, ¬ Level S b (j+t) 2280000) :
    (s.card:ℝ) ≤ b.w 1640002 := by
  refine (h.few hs (a := 759999) (by decide) (by decide) t ?_).trans (b.le (by decide))
  intro j hj H
  exact hp j hj ((h.at_safe (by decide) (by decide) H (Or.inl (by decide))).loosen (by decide) le_rfl)
end Many
end
end PartPriceCount
