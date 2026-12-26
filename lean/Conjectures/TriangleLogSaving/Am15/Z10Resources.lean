import Conjectures.TriangleLogSaving.Am15.Z09Long

section PartResources
noncomputable section
namespace Many
open Osc  

structure Ready {K : ℕ} (g : Grid K) (b : Base) : Prop extends Rich b where
  log : Real.log K = b.w 2400000
  wide : WideBand g
  debt : g.debt ≤ b.w 1
  size : ∀ r ∈ g.body, b.w 1200000000000 ≤ Real.sqrt (r:ℝ)
  tiny : flaw K g.Q ≤ b.w (-5000000000000)
  height : Many.height g.Q ≤ b.w 1
  cap : 4913*pot g.Q ≤ b.w 1
  guard : guardCost g.Q ≤ b.w 1
  speed : speedCost g.Q ≤ b.w 1
  period : (step g.Q:ℝ) ≤ b.w 1
  upto : g.Q ≤ K

variable {K : ℕ} {g : Grid K} {b : Base} {s : Scale} {i j k : ℤ} {m n : ℕ}

lemma Ready.budget (h : Ready g b) : pot g.Q ≤ b.w 1 :=
  le_trans (by linarith [pot_pos g.Q]) h.cap
lemma Ready.scale (h : Ready g b) : g.scale ≤ b.w 1 := g.scale_le.trans h.period

lemma Ready.debt_nn (h : Ready g b) : 0 ≤ g.debt/Real.log K :=
  div_nonneg (by linarith [g.debt_large]) g.logpos.le
lemma Ready.rate (h : Ready g b) : g.debt/Real.log K ≤ b.w (-2399999) := by
  rw [h.log]
  exact (div_le_div_of_nonneg_right h.debt (b.nn _)).trans_eq (b.div _ _)
lemma Ready.sqrt (h : Ready g b) : Real.sqrt (Real.log K) = b.w 1200000 := by
  rw [h.log];exact b.sqrt 1200000

def weight (a : ℤ) : ℤ := if a ≤ 100000 then 525000 else 2280000
lemma weight_pos (a : ℤ) : 0 ≤ weight a := by unfold weight;split <;> decide
lemma weight_le (a : ℤ) : weight a ≤ 2280000 := by unfold weight;split <;> decide

structure Level (S : Spec K) (b : Base) (j : ℝ) (a : ℤ) : Prop where
  lo : 0 ≤ a
  hi : a ≤ 2280000
  amp : b.w (-weight a) ≤ S.amp j
  slope : ‖S.D j‖ ≤ b.w (a+1)*S.amp j

variable {S : Spec K} {a : ℤ} {t : ℝ}

lemma Level.main (h : Level S b t a) : b.w (-2280000) ≤ S.amp t :=
  (b.le (by have := weight_le a;omega)).trans h.amp

lemma Level.pos (h : Level S b t a) : 0 < S.amp t := (b.p _).trans_le h.amp

lemma Level.loosen (h : Level S b t a) (ha : a ≤ i) (hi : i ≤ 2280000) :
    Level S b t i := by
  refine ⟨h.lo.trans ha,hi,(b.le ?_).trans h.amp,h.slope.trans
    (mul_le_mul_of_nonneg_right (b.le (by omega)) h.pos.le)⟩
  unfold weight;split_ifs <;> omega

lemma Level.full (hr : Ready S.g b) (ht : b.w (-2280000) ≤ S.amp t) :
    Level S b t 2280000 := by
  refine ⟨by decide,le_rfl,ht,?_⟩
  apply ((S.D_le _).trans hr.cap).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left ht (b.nn _))
  rw [b.prod];exact b.le (by decide)
end Many
end
end PartResources

section PartDrawMom
noncomputable section
namespace Many
open Osc  
open PrimeRows (X coord)
open Finset MeasureTheory
variable {K : ℕ} {s : Finset ℕ} {u : ℕ → ℝ → Draw} {b : ℕ → ℝ} {V : ℝ}

def costAt {K : ℕ} (g : Grid K) (r : ℕ) := (g.scale * (Real.sqrt (Real.log K))⁻¹) * (Real.sqrt r)⁻¹
def play {K : ℕ} (g : Grid K) (f : ℕ → Vec) (r : ℕ) := act ((costAt g r:ℂ) • f r)
def stream {K : ℕ} (g : Grid K) (s : Finset ℕ) (f : ℕ → Vec) := draws s (ix K) (play g f)

lemma play_axis {g : Grid K} {B : ℝ} {f : ℕ → Vec} {r : ℕ}
    (hf : (g.scale * (Real.sqrt (Real.log K))⁻¹) * ‖f r‖ ≤ B) :
    Axis (play g f r) (stake B r) := by
  rw [stake,mul_assoc]
  apply act_axis
  have hg := g.scale_pos
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,costAt,abs_of_nonneg (by positivity),mul_right_comm]
  exact mul_le_mul_of_nonneg_right hf (by positivity)

lemma drawAxis {g : Grid K} {z : Scale} {i : ℤ} {m : ℕ} {f : ℕ → Vec} {r : ℕ}
    (hr : Ready g z.b) (hf : ‖f r‖ ≤ z.w i m) :
    Axis (play g f r) (stake (z.w (i-1199999) m) r) := by
  apply play_axis
  rw [hr.sqrt,z.b.inv]
  have hs := z.b.mul_le hr.scale le_rfl (z.b.nn (-1200000)) (k := -1199999) le_rfl
  exact (z.timesL hs hf (norm_nonneg _)).trans (z.le (by omega) le_rfl)

lemma Ready.stream {g : Grid K} {z : Scale} {i : ℤ} {m : ℕ} {f : ℕ → Vec}
    (hr : Ready g z.b) (hs : s ⊆ axes g.Q K) (hc : ∑ r ∈ s, (r:ℝ)⁻¹ ≤ g.debt)
    (hf : ∀ r ∈ s, ‖f r‖ ≤ z.w i m) :
    Mom (law K) 8 (Many.stream g s f) (z.w (i-1199996) m) := by
  have ha := fun r h => drawAxis (f := f) hr (hf r h)
  let B := z.w (i-1199999) m
  have hb : 0 < B := z.pos _ _
  have hh := z.b.p 1
  have hv : ∑ r ∈ s, (stake B r)^2 ≤ (2*B*z.b.w 1)^2 := by
    rw [stake_sq,mul_pow (2*B) (z.b.w 1)]
    exact mul_le_mul_of_nonneg_left ((hc.trans hr.debt).trans
      (by nlinarith [z.b.w2])) (sq_nonneg _)
  apply (draw_mom (hs.trans (axes_base g.lo)) ha hv (by positivity)).weak
  have hx := z.timesL z.b.w2 le_rfl hb.le
  exact (z.timesL (hr.toRich.num (show (1300000:ℝ) ≤ 10^80 by norm_num))
    (z.timesR hx le_rfl hh.le) (by positivity)).trans (z.le (by omega) le_rfl)

lemma Ready.lone {g : Grid K} {z : Scale} {i : ℤ} {m : ℕ} {f : ℕ → Vec}
    (hr : Ready g z.b) (hf : ‖f 1‖ ≤ z.w i m) :
    ‖play g f 1 0‖ ≤ z.w (i-1199998) m := by
  have hh := (drawAxis (f := f) hr hf).bound 0
  rw [stake,Nat.cast_one,Real.sqrt_one,inv_one,mul_one] at hh
  exact hh.trans ((z.timesL z.b.w2 le_rfl (z.nn _ _)).trans (z.le (by omega) le_rfl))
end Many
end
end PartDrawMom

section PartPricing
noncomputable section
namespace Many
open Osc  
variable {K : ℕ} {S : Spec K} {g : Grid K} {s : Scale} {j k L : ℝ} {i a m : ℤ}
  {f h : ℕ → Vec} {F H : ℝ → Vec} {η : ℕ → ℂ}

lemma Ready.err (hr : Ready S.g s.b) (hL : L ≤ s.b.w 1100000000000) (hi : 0 ≤ i) :
    S.errRate L (s.w i 1) ≤ s.w (i-2399997) 1 := by
  have h₁ := s.b.mul_le hL hr.tiny (flaw_nn _ _) (k := -3800000000000) (by decide)
  have h₂ := s.b.mul_le (hr.cap) hr.rate hr.debt_nn
    (k := -2399998) (by decide)
  exact s.plus (s.cast h₁) (s.timesL h₂ le_rfl (s.nn i 1)) (by omega) (by omega) (by decide) le_rfl

lemma Spec.Aligned.make (ha : S.Aligned j f F L) (hf : Tame 1 (s.w i 1) F)
    (hc : 0 < S.amp j) (hu : a ≤ 2280000)
    (he : ∀ r, 0 < r → r < point S.g.Q S.g.n →
      ‖f r - (S.spin j r * S.C j) • F (freq (Real.log K) r)‖ / S.amp j ≤ s.w (drift i a) 1) :
    Proxy S.g S.η j (S.col j f) F (s.w i 1) (s.w (drift i a) 1) := by
  refine ⟨hf,s.le (by unfold drift;omega) le_rfl,s.nn _ _,fun r _ => S.eta_norm _,
    S.unitC j,Spec.unitC_norm hc,fun r hr => ?_⟩
  dsimp only
  rw [Spec.col,twistAt,Spec.unitC,← Spec.spin,mul_left_comm (S.spin j r),
    mul_smul ((S.amp j:ℂ)⁻¹),← smul_sub,norm_smul,norm_inv,Spec.amp_cast,inv_mul_eq_div]
  exact he _ (axes_mem.mp (S.g.body_sub hr)).1.le (S.g.body_mem.mp hr).2.1

lemma Spec.Aligned.price (ha : S.Aligned j f F L) (hr : Ready S.g s.b)
    (hL : L ≤ s.b.w 1100000000000) (hi : 0 ≤ i)
    (hf : Tame 1 (s.w i 1) F) (hc : s.b.w (-a) ≤ S.amp j) (hu : a ≤ 2280000) :
    Proxy S.g S.η j (S.col j f) F (s.w i 1) (s.w (drift i a) 1) := by
  refine ha.make hf ((s.b.p _).trans_le hc) hu (fun r hp ht => ?_)
  have hh := s.ratio ((ha.fit hr.wide hf hp ht).trans (hr.err hL hi)) hc
  rwa [sub_neg_eq_add] at hh

lemma Proxy.price (hp : Proxy g η j f F (s.w i 1) (s.w (drift i a) 1)) (hr : Ready g s.b)
    (ha : 0 ≤ a) :
    ‖actualCov g f-ideal F‖ ≤ s.w (loss i a) 2 := by
  have h₂ := hr.toRich.num (show (2:ℝ) ≤ 10^80 by norm_num)
  have h₄ := hr.toRich.num (show (4:ℝ) ≤ 10^80 by norm_num)
  have h := s.timesL h₂ le_rfl (s.nn i 1)
  have hu := s.timesL h₄ h (mul_nonneg (by norm_num) (s.nn _ _))
  have hv := s.times hu le_rfl (s.nn (drift i a) 1)
  have hw := s.timesL h₂ hv (mul_nonneg (mul_nonneg (by norm_num)
      (mul_nonneg (by norm_num) (s.nn _ _))) (s.nn _ _))
  have hb := s.times le_rfl le_rfl (s.nn i 1) (i := i) (m := 1)
  have hx := s.timesL h₄ hb (mul_nonneg (s.nn _ _) (s.nn _ _))
  have hy := s.timesL hr.rate hx (mul_nonneg (by norm_num) (mul_nonneg (s.nn _ _) (s.nn _ _)))
  apply hp.near.trans
  exact s.plus hw hy (by unfold loss drift;omega) (by unfold loss;omega) le_rfl le_rfl
end Many
end
end PartPricing

section PartFarPrice
noncomputable section
namespace Many
open Osc  
variable {K : ℕ} {S : Spec K} {g : Grid K} {s : Scale} {j k L : ℝ} {i a m : ℤ}
  {f h : ℕ → Vec} {F H : ℝ → Vec} {η : ℕ → ℂ}

lemma Proxy.priceFar (hp : Proxy g η j f F (s.w i 1) (s.w (drift i a) 1))
    (hq : Proxy g η k h H (s.w i 1) (s.w (drift i a) 1)) (hr : Ready g s.b)
    (ha : 0 ≤ a) (hm : 1000 ≤ m) (hm' : m ≤ 2399997-a)
    (hl : s.b.w m ≤ |k-j|) (hu : |k-j| ≤ 40*Real.log K) :
    ‖actualCov g (f+h)-(actualCov g f+actualCov g h)‖ ≤ s.w (i+i+10-m) 2 := by
  have h₂ := hr.toRich.num (show (2:ℝ) ≤ 10^80 by norm_num)
  have h₄ := hr.toRich.num (show (4:ℝ) ≤ 10^80 by norm_num)
  have h₆ := hr.toRich.num (show (6:ℝ) ≤ 10^80 by norm_num)
  have h₈ := hr.toRich.num (show (8:ℝ) ≤ 10^80 by norm_num)
  have h₄₁ := hr.toRich.num (show (41:ℝ) ≤ 10^80 by norm_num)
  have hb := s.times le_rfl le_rfl (s.nn i 1) (i := i) (m := 1)
  have hx := s.timesL h₄ hb (mul_nonneg (s.nn _ _) (s.nn _ _))
  have hx' : 0 ≤ 4*(s.w i 1 * s.w i 1) := mul_nonneg (by norm_num) (mul_nonneg (s.nn _ _) (s.nn _ _))
  have hy := s.timesL hr.rate (s.timesL h₄₁ hx hx') (mul_nonneg (by norm_num) hx')
  have hz := s.ratio (s.timesL h₈ hx hx') hl
  have hv := s.times (s.timesL h₆ le_rfl (s.nn i 1)) le_rfl (s.nn (drift i a) 1)
  have hw := s.timesL h₂ hv (mul_nonneg (mul_nonneg (by norm_num) (s.nn _ _)) (s.nn _ _))
  have hn : 4 ≤ |k-j| := (h₄.trans (s.b.le (by omega))).trans hl
  have he := hp.far hq hn hu
  apply he.trans
  rw [mul_comm 2]
  apply (s.timesR (s.plus hw (s.plus hy hz (k := i+i+5-m) (p := 2)
    (by omega) (by omega) le_rfl le_rfl) (k := i+i+7-m) (p := 2)
      (by unfold drift;omega) (by omega) le_rfl le_rfl) h₂ (by norm_num)).trans
  exact s.le (by omega) le_rfl

lemma Proxy.less (hp : Proxy g η j f F (s.w i 1) (s.w (drift i a) 1)) (ha : a ≤ m)
    (hm : m ≤ 2280000) : Proxy g η j f F (s.w i 1) (s.w (drift i m) 1) := by
  obtain ⟨e,he,hf⟩ := hp.anchor
  refine ⟨hp.tune,s.le ?_ le_rfl,s.nn _ _,hp.shade,e,he,fun r hr =>
    (hf _ hr).trans (s.le ?_ le_rfl)⟩ <;> unfold drift <;> omega

lemma actual_nn (g : Grid K) (f : ℕ → Vec) : 0 ≤ (actualCov g f).1 := by
  have hh := g.logpos
  unfold actualCov Grid.comb
  rw [Prod.fst_sum]
  refine Finset.sum_nonneg fun r _ => ?_
  rw [Prod.smul_fst,smul_eq_mul]
  exact mul_nonneg (g.mass_nn _) (covar_nn _)

lemma scale_actual {g : Grid K} {η : ℕ → ℂ} {j : ℝ} {u : ℕ → Vec} {a : ℤ}
    (hp : Proxy g η j u F (s.w i 1) (s.w (drift i a) 1)) (hr : Ready g s.b)
    (ha : 0 ≤ a) (ha' : a ≤ 2280000) :
    ‖actualCov g u‖ ≤ s.w (i+i+3) 2 := by
  apply (norm_le_norm_sub_add _ (ideal F)).trans
  exact s.plus (hp.price hr ha) (scale_ideal hp.tune) (by unfold loss;omega) (by omega) le_rfl le_rfl

lemma Proxy.buffer {u : ℕ → Vec} (hp : Proxy g η j u F (s.w i 1) (s.w (drift i a) 1)) (hr : Ready g s.b)
    (ha : 0 ≤ a) (hu : a ≤ 2280000) (hi : i ≤ 5000)
    (hm : m ≤ 5002) (hs : Shield s (ideal F).1 m) :
    Buffer s (ideal F) (actualCov g u) (m+1) (i+i+3) (loss i a) := by
  have he := hp.price hr ha
  exact ⟨hs.weaken le_rfl (by omega),hs.transfer (actual_nn _ _) he (by unfold loss;omega),
    (scale_ideal hp.tune).trans (s.le (by omega) le_rfl),scale_actual hp hr ha hu,he⟩
end Many
end
end PartFarPrice

section PartTight
noncomputable section
namespace Many
open Osc
variable {K : ℕ} {S : Spec K} {s : Scale} {j L : ℝ} {i a : ℤ}
  {f : ℕ → Vec} {F : ℝ → Vec}

lemma Ready.tight_price (hr : Ready S.g s.b)
    (hL : L ≤ s.b.w 1100000000000) (hi : 0 ≤ i) (ha : Level S s.b j a) :
    S.tightRate j L (s.w i 1)/S.amp j ≤ s.w (drift i a) 1 := by
  have hlo := ha.lo
  have h₁ := s.b.mul_le hL hr.tiny (flaw_nn _ _) (k := -3800000000000) (by decide)
  have h₂ : 4913*pot S.g.Q*(s.w i 1/Real.log K^2) ≤ s.w (i-4799999) 1 := by
    rw [hr.log,s.b.pow]
    exact (s.timesL hr.cap (s.ratio le_rfl le_rfl)
      (div_nonneg (s.nn _ _) (s.b.nn _))).trans (s.le (by omega) le_rfl)
  have h₃ : ‖S.D j‖/Real.log K*s.w i 1/S.amp j ≤ s.w (i+a-2399999) 1 := by
    rw [hr.log,show ‖S.D j‖/s.b.w 2400000*s.w i 1/S.amp j =
      (‖S.D j‖/S.amp j/s.b.w 2400000)*s.w i 1 by ring]
    have he := (div_le_iff₀ ha.pos).mpr ha.slope
    have hx := (div_le_div_of_nonneg_right he (s.b.nn 2400000)).trans_eq (s.b.div _ _)
    exact (s.timesL hx le_rfl (s.nn _ _)).trans (s.le (by omega) le_rfl)
  rw [Spec.tightRate,← add_assoc,add_div]
  have hb := s.plus (s.cast h₁) h₂ (k := i-4799998) (p := 1) (by omega) (by omega)
    (by decide) le_rfl
  exact s.plus (s.ratio hb ha.main) h₃ (by unfold drift;omega) (by unfold drift;omega) le_rfl le_rfl

lemma Spec.Aligned.sharp (ha : S.Aligned j f F L) (hr : Ready S.g s.b)
    (hL : L ≤ s.b.w 1100000000000) (hi : 0 ≤ i)
    (hf : Tame 1 (s.w i 1) F) (ht : Rapid (s.w i 1) F) (hl : Level S s.b j a) :
    Proxy S.g S.η j (S.col j f) F (s.w i 1) (s.w (drift i a) 1) := by
  refine ha.make hf hl.pos hl.hi (fun r hp hv => ?_)
  exact (div_le_div_of_nonneg_right (ha.tight hr.wide hf ht hp hv) hl.pos.le).trans
    (hr.tight_price hL hi hl)
end Many
end
end PartTight

section PartStream
noncomputable section
namespace Many
open Osc  
open Finset Complex MeasureTheory
open PrimeRows (X coord)
open scoped ComplexConjugate

variable {K : ℕ} {q : Grid K}

lemma play_add (q : Grid K) (f g : ℕ → Vec) (r : ℕ) (t : ℝ) :
    play q (f+g) r t = play q f r t+play q g r t := by
  simp only [play,Pi.add_apply,smul_add,act_add]
lemma play_sub (q : Grid K) (f g : ℕ → Vec) (r : ℕ) (t : ℝ) :
    play q (f-g) r t = play q f r t-play q g r t := by
  simp only [play,Pi.sub_apply,smul_sub,act_sub]
lemma stream_add (s : Finset ℕ) (f g : ℕ → Vec) (x : X K) :
    stream q s (f+g) x = stream q s f x + stream q s g x := by
  simp only [stream,draws,play_add,sum_add_distrib]
lemma stream_sub (s : Finset ℕ) (f g : ℕ → Vec) (x : X K) :
    stream q s (f-g) x = stream q s f x - stream q s g x := by
  simp only [stream,draws,play_sub,sum_sub_distrib]
lemma stream_ct (q : Grid K) (s : Finset ℕ) (f : ℕ → Vec) : Continuous (stream q s f) :=
  continuous_finsetSum _ (fun i _ => (duo_ct _ _ _).comp (continuous_apply _))
lemma stream_sum (s : Finset ℕ) (f : ℕ → Vec) (x : X K) :
    stream q s f x = ∑ r ∈ s, play q f r (coord x r) := rfl

lemma play_cov (g : Grid K) (f : ℕ → Vec) (r : ℕ) :
    stats (play g f r) = (g.mass r) • covar (f r) := by
  rw [play,act_stats,covar,gram_pad,conj_ofReal,← ofReal_mul]
  have he : costAt g r * costAt g r = g.mass r := by
    rw [← sq,costAt,mul_pow,mul_pow,g.scale_sq,inv_pow,inv_pow,Real.sq_sqrt g.logpos.le,Real.sq_sqrt (Nat.cast_nonneg _),
      Grid.mass,mul_inv];ring
  rw [he]
  generalize g.mass r = a
  rw [show ∀ x : Mat, (a:ℂ) • x = a • x from fun x => by
    exact (Complex.coe_smul a x)]
  exact Prod.ext (map_smul Complex.reCLM a (gram (f r) (f r)).1) rfl

lemma stream_cov (g : Grid K) (f : ℕ → Vec) :
    ∑ r ∈ g.body, stats (play g f r) = actualCov g f := by
  simp only [play_cov g,actualCov,Grid.comb]
end Many
end
end PartStream
