import Conjectures.TriangleLogSaving.Br01.Z25Proxy
import Conjectures.TriangleLogSaving.Br01.Z02Absorb

section PartFit
noncomputable section
namespace Osc
open Complex Finset
variable {K : ℕ}

def WideBand (g : Grid K) := ∀ r : ℕ, 0 < r → r < oddAt g.n →
  r*4 ≤ K ∧ (Real.sqrt (K/r:ℝ))⁻¹ ≤ (Real.log K)⁻¹

namespace Spec
variable {S : Spec K} {j L B : ℝ} {f : ℕ → Vec} {F : ℝ → Vec} {r : ℕ}

def errRate (S : Spec K) (L B : ℝ) := L*flaw K + 20*(S.g.debt/Real.log K)*B
def unitC (S : Spec K) (j : ℝ) := (S.amp j:ℂ)⁻¹*S.C j
def col (S : Spec K) (j : ℝ) (f : ℕ → Vec) (r : ℕ) := (S.amp j:ℂ)⁻¹ • f r
def upperTag (S : Spec K) (j : ℝ) (r : ℕ) :=
  S.spin j r * ∑ a ∈ powers K r, mix S.u (S.arg j) a

lemma amp_cast (S : Spec K) (j : ℝ) : ‖(S.amp j:ℂ)‖ = S.amp j := by
  rw [norm_real,Real.norm_eq_abs,amp,abs_of_nonneg (norm_nonneg _)]
lemma unitC_norm (hc : 0 < S.amp j) : ‖S.unitC j‖ = 1 := by
  rw [unitC,norm_mul,norm_inv,amp_cast];exact inv_mul_cancel₀ hc.ne'
lemma col_norm (S : Spec K) (j : ℝ) (f : ℕ → Vec) (r : ℕ) :
    ‖S.col j f r‖ = ‖f r‖ / S.amp j := by
  rw [col,norm_smul,norm_inv,amp_cast,div_eq_mul_inv,mul_comm]
lemma col_sum (S : Spec K) (j : ℝ) (f h : ℕ → Vec) : S.col j (f+h) = S.col j f+S.col j h := by
  ext1;simp [col,smul_add]
lemma tag_bound (S : Spec K) (j : ℝ) (r : ℕ) : ‖S.upperTag j r‖ ≤ 4 := by
  rw [upperTag,norm_mul,spin_norm,one_mul]
  apply (norm_sum_le _ _).trans
  simp_rw [mix_size];exact sum_dyadic _

lemma Aligned.fit (ha : S.Aligned j f F L) (hw : WideBand S.g)
    (hf : Tame 1 B F) (hr : Odd r) (ht : r < oddAt S.g.n) :
    ‖f r - (S.spin j r * S.C j) • F (freq (Real.log K) r)‖ ≤ S.errRate L B := by
  have hp : 0 < r := by rw [Nat.odd_iff] at hr; omega
  obtain ⟨ha',hb⟩ := hw _ hp ht
  rw [errRate,mul_smul]
  apply (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
  refine add_le_add (ha.err r hr) ?_
  rw [← smul_sub,norm_smul,spin_norm,one_mul]
  apply (hf.spread S.g S.u (S.arg j) hp ha').trans
  have hl := S.g.logpos
  have hh := hf.nn
  have hd : 1 ≤ S.g.debt := by linarith [S.g.debt_large]
  simp only [div_eq_mul_inv] at *
  linarith only [mul_le_mul_of_nonneg_right hb hh,
    mul_le_mul_of_nonneg_right hd (show 0 ≤ (Real.log K)⁻¹*B by positivity)]

lemma Aligned.top (ha : S.Aligned j f F L)
    (hf : Tame 1 B F) (hr : r ∈ S.g.right) :
    ‖f r - S.upperTag j r • F 0‖ ≤ S.errRate L B := by
  rw [errRate,upperTag,mul_smul]
  apply (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
  refine add_le_add (ha.err r (axes_mem.mp (S.g.right_sub hr)).2.2) ?_
  rw [← smul_sub,norm_smul,spin_norm,one_mul]
  apply (hf.top S.g S.u (S.arg j) hr).trans
  have hn := hf.nn
  have hd : 0 ≤ S.g.debt := by linarith [S.g.debt_large]
  have hl := S.g.logpos
  linarith only [show 0 ≤ S.g.debt/Real.log K*B by positivity]


lemma Aligned.proxy (ha : S.Aligned j f F L) (hw : WideBand S.g)
    (hf : Tame 1 B F) (hc : 0 < S.amp j) {D : ℝ}
    (hd : S.errRate L B ≤ D*S.amp j) (hn : 0 ≤ D) (he : D ≤ B) :
    Proxy S.g S.η j (S.col j f) F B D := by
  refine ⟨hf,he,hn,fun r _ => S.eta_norm _,S.unitC j,unitC_norm hc,fun r hr => ?_⟩
  have ht := S.g.body_mem.mp hr
  have hu := ha.fit hw hf ht.2.2 ht.2.1
  dsimp only
  rw [col,twistAt,unitC,← spin,mul_left_comm (S.spin j r), mul_smul ((S.amp j:ℂ)⁻¹),← smul_sub,
    norm_smul,norm_inv,amp_cast,inv_mul_le_iff₀ hc,mul_comm (S.amp j) D]
  exact hu.trans hd

lemma Aligned.bottom (ha : S.Aligned j f F L) (hw : WideBand S.g)
    (hf : Tame 1 B F) (hr : Odd r) (ht : r < oddAt S.g.n) :
    ‖f r‖ ≤ S.errRate L B + S.amp j * B := by
  apply (norm_le_norm_sub_add _ _).trans
  refine add_le_add (ha.fit hw hf hr ht) ?_
  rw [norm_smul,norm_mul,spin_norm,one_mul]
  have hn : 0 < r := by rw [Nat.odd_iff] at hr; omega
  exact mul_le_mul_of_nonneg_left (hf.val _ (S.g.freq_mem hn (ht.le.trans S.g.stop))) (norm_nonneg _)
end Spec
end Osc
end
end PartFit

section PartResources
noncomputable section
namespace Osc

structure Ready {K : ℕ} (g : Grid K) (b : Base) : Prop extends Rich b where
  log : Real.log K = b.w 2400000
  wide : WideBand g
  debt : g.debt ≤ b.w 1
  size : ∀ r ∈ g.body, b.w 1200000000000 ≤ Real.sqrt (r:ℝ)
  tiny : flaw K ≤ b.w (-5000000000000)
  height : Osc.height ≤ b.w 1

variable {K : ℕ} {g : Grid K} {b : Base} {s : Scale} {i j k : ℤ} {m n : ℕ}

lemma Rich.num (h : Rich b) {a : ℝ} (ha : a ≤ 10^80) : a ≤ b.w 1 := ha.trans h.cash
lemma Rich.scale (h : Rich s.b) {a : ℝ} (ha : a ≤ 10^80) : a ≤ s.w 1 0 :=
  (h.num ha).trans_eq (s.w0 _).symm
lemma Ready.debt_nn (h : Ready g b) : 0 ≤ g.debt/Real.log K :=
  div_nonneg (by linarith [g.debt_large]) g.logpos.le
lemma Ready.rate (h : Ready g b) : g.debt/Real.log K ≤ b.w (-2399999) := by
  rw [h.log]
  exact (div_le_div_of_nonneg_right h.debt (b.nn _)).trans_eq (b.div _ _)
lemma Ready.sqrt (h : Ready g b) : Real.sqrt (Real.log K) = b.w 1200000 := by
  rw [h.log];exact b.sqrt 1200000

lemma Scale.go {u : ℝ} (h : u ≤ s.w i m) (hi : i ≤ j) (hm : m ≤ n) : u ≤ s.w j n :=
  h.trans (s.le hi hm)

lemma Scale.cast (s : Scale) {i : ℤ} {u : ℝ} (h : u ≤ s.b.w i) : u ≤ s.w i 0 :=
  h.trans_eq (s.w0 _).symm
lemma Scale.timesL (s : Scale) {u v : ℝ} (hu : u ≤ s.b.w i) (hv : v ≤ s.w j n)
    (hn : 0 ≤ v) : u*v ≤ s.w (i+j) n :=
  (mul_le_mul hu hv hn (s.b.nn _)).trans_eq (s.left _ _ _)
lemma Scale.timesR (s : Scale) {u v : ℝ} (hu : u ≤ s.w i n) (hv : v ≤ s.b.w j)
    (hn : 0 ≤ v) : u*v ≤ s.w (i+j) n :=
  (mul_le_mul hu hv hn (s.nn _ _)).trans_eq (s.right _ _ _)

lemma Scale.split (s : Scale) {u v : ℝ} (hu : u ≤ s.w i n) (hv : s.b.w j ≤ v) :
    u ≤ s.w (i-j) n * v := by
  apply hu.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left hv (s.nn _ _))
  rw [s.right,sub_add_cancel]

lemma Scale.ratio (s : Scale) {u v : ℝ} (hu : u ≤ s.w i n) (hv : s.b.w j ≤ v) :
    u/v ≤ s.w (i-j) n := (div_le_iff₀ ((s.b.p _).trans_le hv)).mpr (s.split hu hv)

lemma Scale.timesPow (s : Scale) {u : ℝ} (hu : u ≤ s.w i m)
    (hn : 0 ≤ u) (n : ℕ) : u^n ≤ s.w (i*n) (m*n) :=
  (pow_le_pow_left₀ hn hu _).trans_eq (s.pow _ _ _)

lemma Scale.one_le (s : Scale) (hi : 0 ≤ i) : 1 ≤ s.w i n := (s.b.ge hi).trans (s.cost le_rfl _)
end Osc
end
end PartResources

section PartPricing
noncomputable section
namespace Osc
variable {K : ℕ} {S : Spec K} {g : Grid K} {s : Scale} {j k L : ℝ} {i a m : ℤ}
  {f h : ℕ → Vec} {F H : ℝ → Vec} {η : ℕ → ℂ}

def drift (i a : ℤ) := i - 2399997 + a
def loss (i a : ℤ) := i+i-2399990+a

lemma Ready.err (hr : Ready S.g s.b) (hL : L ≤ s.b.w 1100000000000) (hi : 0 ≤ i) :
    S.errRate L (s.w i 1) ≤ s.w (i-2399997) 1 := by
  have h₁ := s.b.mul_le hL hr.tiny (flaw_nn _) (k := -3800000000000) (by decide)
  have h₂ := s.b.mul_le (hr.toRich.num (show (20:ℝ) ≤ 10^80 by norm_num)) hr.rate hr.debt_nn
    (k := -2399998) (by decide)
  exact s.plus (s.cast h₁) (s.timesL h₂ le_rfl (s.nn i 1)) (by omega) (by omega) (by decide) le_rfl

lemma Spec.Aligned.price (ha : S.Aligned j f F L) (hr : Ready S.g s.b)
    (hL : L ≤ s.b.w 1100000000000) (hi : 0 ≤ i)
    (hf : Tame 1 (s.w i 1) F) (hc : s.b.w (-a) ≤ S.amp j) (hu : a ≤ 1300000) :
    Proxy S.g S.η j (S.col j f) F (s.w i 1) (s.w (drift i a) 1) := by
  refine ha.proxy hr.wide hf ((s.b.p _).trans_le hc) ?_ (s.nn _ _) (s.le ?_ le_rfl)
  · have he := s.split (hr.err hL hi) hc
    rwa [sub_neg_eq_add] at he
  unfold drift;omega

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
end Osc
end
end PartPricing

section PartFarPrice
noncomputable section
namespace Osc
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
    (hm : m ≤ 1300000) : Proxy g η j f F (s.w i 1) (s.w (drift i m) 1) := by
  obtain ⟨e,he,hf⟩ := hp.anchor
  refine ⟨hp.tune,s.le ?_ le_rfl,s.nn _ _,hp.shade,e,he,fun r hr =>
    (hf _ hr).trans (s.le ?_ le_rfl)⟩ <;> unfold drift <;> omega
end Osc
end
end PartFarPrice

section PartIdeal
noncomputable section
namespace Osc
open MeasureTheory
variable {F : ℝ → Vec} {f : ℝ → ℂ} {B P q : ℝ} {K : ℕ} {s : Scale} {i : ℤ}

lemma ideal_val (hf : Tame 1 B F) :
    (ideal F).1 = energy (fun v => (F v).1) / 8 := by
  have hi := hf.covar.ct.integrableOn_Icc (μ := volume) (a := 0) (b := 1)
  rw [ideal,bandMean,Prod.smul_fst,smul_eq_mul,interval,fst_integral hi]
  simp_rw [covar_val]
  rw [integral_div,energy,interval];ring

lemma ideal_nn (hf : Tame 1 B F) : 0 ≤ (ideal F).1 := by
  rw [ideal_val hf]
  exact div_nonneg (energy_nn _) (by norm_num)

lemma ideal_bound (hf : Tame 1 B F) : ‖ideal F‖ ≤ 4*(B*B) := by
  have h := hf.covar.side le_rfl le_rfl zero_le_one
  rw [sub_zero,mul_one] at h
  rw [ideal,bandMean,interval,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one,
    norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans h

lemma ideal_low (hf : Tame 1 B F) (he : (fun v => (F v).1) = f)
    (hs : Band.Cost f P q) :
    q^2 ≤ (P*8)*(ideal F).1 := by
  rw [ideal_val hf,he]
  exact hs.lo.trans_eq (by ring)

lemma actual_nn (g : Grid K) (f : ℕ → Vec) : 0 ≤ (actualCov g f).1 := by
  have hh := g.logpos
  unfold actualCov Grid.comb
  rw [Prod.fst_sum]
  refine Finset.sum_nonneg fun r _ => ?_
  rw [Prod.smul_fst,smul_eq_mul]
  exact mul_nonneg (by positivity) (covar_nn _)

lemma scale_ideal (hf : Tame 1 (s.w i 1) F) :
    ‖ideal F‖ ≤ s.w (i+i+2) 2 := by
  have h := s.times le_rfl le_rfl (s.nn i 1) (i := i) (m := 1)
  have hh : 4 ≤ s.b.w 2 := by
    have hx := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) s.b.w2 2
    rw [s.b.pow] at hx
    exact (by norm_num : (4:ℝ) ≤ 2^2).trans hx
  exact (ideal_bound hf).trans ((s.timesL hh h (mul_nonneg (s.nn _ _) (s.nn _ _))).trans
    (s.le (by omega) le_rfl))

lemma scale_actual {g : Grid K} {η : ℕ → ℂ} {j : ℝ} {u : ℕ → Vec} {a : ℤ}
    (hp : Proxy g η j u F (s.w i 1) (s.w (drift i a) 1)) (hr : Ready g s.b)
    (ha : 0 ≤ a) (ha' : a ≤ 1300000) :
    ‖actualCov g u‖ ≤ s.w (i+i+3) 2 := by
  apply (norm_le_norm_sub_add _ (ideal F)).trans
  exact s.plus (hp.price hr ha) (scale_ideal hp.tune) (by unfold loss;omega) (by omega) le_rfl le_rfl
end Osc
end
end PartIdeal
