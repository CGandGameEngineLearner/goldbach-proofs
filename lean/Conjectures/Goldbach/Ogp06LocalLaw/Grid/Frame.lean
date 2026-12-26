import Conjectures.Goldbach.Ogp06LocalLaw.Grid.Line
import Conjectures.Goldbach.Ogp06SquareLiouville.Correlation

section
/-! A pair of intervals of denominators matching a common reference height. -/
noncomputable section
open Finset Filter OGP.Gain.Pairs
open scoped Classical Real
namespace OGP.Grid

structure Frame (N : ℕ) (R X B : ℝ) : Prop where
  big : 16 ≤ R
  level : (N:ℝ) ≤ R
  low : R^100 ≤ X
  high : X ≤ 2*R^100
  base : R^60 ≤ B
  cap : B ≤ R^62
  ref : (B*N)^2 = X * R^22
  count : ∀ U V : ℝ, 16 ≤ U → V ≤ R^63 → R^59 ≤ V-U → R^57 ≤ (band U V).card

variable {N q : ℕ} {R X B u v : ℝ}

lemma frames (hN : 0 < N) :
    ∀ᶠ R : ℝ in atTop, ∀ X : ℝ, R^100 ≤ X → X ≤ 2*R^100 → ∃ B, Frame N R X B := by
  filter_upwards [eventually_ge_atTop 16,eventually_ge_atTop (N:ℝ),many] with R hr hn hm X hx hu
  have h0 : 0 < R := by linarith
  have hx0 := (pow_pos h0 _).trans_le hx
  have hn0 : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have hn1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  refine ⟨√(X*R^22)/N,hr,hn,hx,hu,?_,?_,?_,hm⟩
  · rw [le_div_iff₀ hn0]
    refine (mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ R^60)).trans
      ((Real.le_sqrt (by positivity) (by positivity)).mpr ?_)
    exact le_trans (le_of_eq (by ring : (R^60*R)^2 = R^100 * R^22))
      (mul_le_mul_of_nonneg_right hx (by positivity))
  · refine (div_le_self (Real.sqrt_nonneg _) hn1).trans (Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩)
    have hh : 2*R^100 ≤ R^102 := by
      rw [show R^102=R^2*R^100 by ring]
      exact mul_le_mul_of_nonneg_right (by nlinarith only [hr]) (by positivity)
    exact (mul_le_mul_of_nonneg_right (hu.trans hh) (by positivity)).trans_eq (by ring)
  rw [div_mul_cancel₀ _ hn0.ne',Real.sq_sqrt (by positivity)]

namespace Frame

lemma one (h : Frame N R X B) : 1 ≤ R := le_trans (by norm_num) h.big
lemma pos (h : Frame N R X B) : 0 < R := zero_lt_one.trans_le h.one
lemma posB (h : Frame N R X B) : 0 < B := (pow_pos h.pos _).trans_le h.base
lemma posX (h : Frame N R X B) : 0 < X := (pow_pos h.pos _).trans_le h.low

lemma band_supply (h : Frame N R X B) (hu : 1-1/R ≤ u) (hv : v ≤ 1+1/R)
    (hw : v-u = 1/R) : Plenty R X (band (u*B) (v*B)) ∧
      ∀ q ∈ band (u*B) (v*B), u ≤ (q:ℝ)/B ∧ (q:ℝ)/B ≤ v := by
  have hp := h.pos
  have hpB := h.posB
  have hinv : 1/R ≤ 1/2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    ((by norm_num : (2:ℝ) ≤ 16).trans h.big)
  have hu' : 1/2 ≤ u := by linarith
  have hv' : v ≤ 2 := by linarith
  have hlo : R^59 ≤ u*B := by
    refine le_trans ?_ (mul_le_mul hu' h.base (by positivity) (by linarith))
    rw [pow_succ' R 59,← mul_assoc]
    exact le_mul_of_one_le_left (by positivity) (by linarith [h.big])
  have hhi : v*B ≤ R^63 := by
    rw [pow_succ' R 62]
    exact mul_le_mul (hv'.trans (by linarith [h.big])) h.cap hpB.le hp.le
  have hwidth : R^59 ≤ v*B-u*B := by
    rw [← sub_mul,hw,div_mul_eq_mul_div,one_mul,le_div_iff₀ hp,← pow_succ]
    exact h.base
  have h16 : 16 ≤ u*B := h.big.trans ((le_self_pow₀ h.one (by decide : 59 ≠ 0)).trans hlo)
  have h₀ : 0 ≤ u*B := by linarith
  have h₁ : 0 ≤ v*B := h₀.trans (sub_nonneg.mp ((pow_pos hp _).le.trans hwidth))
  have hh := primal h.big h.posX.le h.high
  refine ⟨⟨hp,h.count _ _ h16 hhi hwidth,?_,hh.1,hh.2⟩,?_⟩
  · intro q hq
    obtain ⟨hq,huq,_⟩ := (mem_band h₀ h₁).mp hq
    exact ⟨hq,(Nat.floor_lt (by positivity)).mpr (hlo.trans_lt huq)⟩
  intro q hq
  obtain ⟨_,h₁,h₂⟩ := (mem_band h₀ h₁).mp hq
  exact ⟨(le_div_iff₀ hpB).mpr h₁.le,(div_le_iff₀ hpB).mpr h₂⟩

lemma height (h : Frame N R X B) (q : ℕ) :
    ((q:ℝ)/B)^2 * R^22 = scale (q*N) X := by
  have hx := h.posX
  have hb := h.posB
  rw [scale,Nat.cast_mul,eq_div_iff hx.ne',mul_assoc,mul_comm (R^22),← h.ref]
  field_simp

end Frame
end OGP.Grid
end
end

section
/-! Compare two phases through one prime grid. At modulus one, obtain
a relation between the average mass at two different scales. -/
noncomputable section
open Finset Filter OGP.Gain.Pairs DeltaShift
open scoped Classical Real ComplexConjugate
namespace OGP.Grid

variable {q N k d b c : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N} {J R B X Y u v : ℝ}

lemma Frame.large (h : Frame N R X B) : R ≤ X :=
  (le_self_pow₀ h.one (by decide : 100 ≠ 0)).trans h.low

lemma Frame.single (h : Frame N R X B) (f : Form N k χ a)
    (hJ : ∀ T, R ≤ T → Bounds k a J T) (hd : 0 < d) (hc : d.Coprime N)
    (hdR : (d:ℝ) ≤ R) (hq : q.Prime) (hq' : ⌊R^59⌋₊ < q)
    (hl : 1-1/R ≤ (q:ℝ)/B) (hu : (q:ℝ)/B ≤ 1+1/R)
    (hb : b.Coprime d) (he : residual k a X N d b q ≤ 4*J^2/R) :
    ‖mode k a X d b - conj (χ (d:ZMod N)) * main k a (((q:ℝ)/B)^2*R^22) d‖ ≤
      10*J^2/R := by
  have hp := h.pos
  have hq'' := (Nat.floor_lt (by positivity : 0 ≤ R^59)).mp hq'
  have hrq := (le_self_pow₀ h.one (by decide : 59 ≠ 0)).trans_lt hq''
  have hn : N < q := Nat.cast_lt (α := ℝ) |>.mp (h.level.trans_lt hrq)
  have hdq : d < q := Nat.cast_lt (α := ℝ) |>.mp (hdR.trans_lt hrq)
  obtain ⟨hy,hy'⟩ := y_range h.big hl hu
  have hr := (le_self_pow₀ h.one (by decide : 21 ≠ 0)).trans hy
  have h0 := hp.trans_le hr
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hr' := hr.trans (le_mul_of_one_le_left h0.le (one_le_pow₀ hd1 (n := 2)))
  obtain ⟨h₁,h₂⟩ := dual_radii h.one hdR h0.le hy' hq''
  have ht := sampled_main f hq hn hd hdq hc hb hp h.large hr (h.height q)
    (hJ _ h.large) (hJ _ hr) (hJ _ hr') h₁ h₂ hrq.le
  unfold residual at he
  rw [norm_sub_rev] at he
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add he ht).trans_eq (by ring))

lemma Frame.together (h : Frame N R X B) (f : Form N k χ a)
    (hJ : ∀ T, R ≤ T → Bounds k a J T) (hd : 0 < d) (hc : d.Coprime N)
    (hdR : (d:ℝ) ≤ R) (hb : b.Coprime d) (hc' : c.Coprime d)
    (hu : 1-1/R ≤ u) (hv : v ≤ 1+1/R) (hw : v-u = 1/R) :
    ∃ z : ℝ, u ≤ z ∧ z ≤ v ∧
      ‖mode k a X d b - conj (χ (d:ZMod N)) * main k a (z^2*R^22) d‖ ≤ 10*J^2/R ∧
      ‖mode k a X d c - conj (χ (d:ZMod N)) * main k a (z^2*R^22) d‖ ≤ 10*J^2/R := by
  obtain ⟨p,hs⟩ := h.band_supply hu hv hw
  obtain ⟨q,hq,hq₁,hq₂⟩ := p.choose_two (hJ _ h.large) N d b c
  obtain ⟨hp,hl⟩ := p.primes q hq
  obtain ⟨he,he'⟩ := hs q hq
  exact ⟨q/B,he,he',h.single f hJ hd hc hdR hp hl (hu.trans he) (he'.trans hv) hb hq₁,
    h.single f hJ hd hc hdR hp hl (hu.trans he) (he'.trans hv) hc' hq₂⟩

theorem Frame.difference (h : Frame N R X B) (f : Form N k χ a)
    (hJ : ∀ T, R ≤ T → Bounds k a J T) (hd : 0 < d) (hc : d.Coprime N)
    (hdR : (d:ℝ) ≤ R) (hb : b.Coprime d) (hc' : c.Coprime d) :
    ‖mode k a X d b - mode k a X d c‖ ≤ 20*J^2/R := by
  have hp := h.pos
  obtain ⟨_,_,_,h₁,h₂⟩ := h.together f hJ hd hc hdR hb hc'
    (u := 1) (v := 1+1/R) (sub_le_self _ (by positivity)) le_rfl (by ring)
  rw [norm_sub_rev] at h₂
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

theorem Frame.transfer (h : Frame N R X B) (f : Form N k χ a)
    (hJ : ∀ T, R ≤ T → Bounds k a J T)
    (hu : 1-1/R ≤ u) (hv : v ≤ 1+1/R) (hw : v-u = 1/R) :
    ∃ z : ℝ, u ≤ z ∧ z ≤ v ∧
      |(dataAt k a X).total - (dataAt k a (z^2*R^22)).total| ≤ 10*J^2/R := by
  obtain ⟨z,hz,hz',ht,_⟩ := h.together f hJ (d := 1) one_pos (Nat.coprime_one_left N)
    (by rw [Nat.cast_one]; exact h.one) (Nat.coprime_one_right 0) (Nat.coprime_one_right 0)
    hu hv hw
  rw [Nat.cast_one,map_one,map_one,one_mul,main_one,mode_zero,mode_zero,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs] at ht
  exact ⟨z,hz,hz',ht⟩

end OGP.Grid
end
end

section
/-! Distribution on reduced residue classes for the damped square weights. -/
noncomputable section
open Finset Filter MaassReduction.Harcos OGP.Gain.Pairs
open scoped Classical Real
namespace OGP.Grid

variable {N k : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N} {J X : ℝ}

lemma big_frames (f : Form N k χ a) :
    ∃ J : ℝ, 1 ≤ J ∧ ∀ᶠ X : ℝ in atTop, (∀ T, X^(1/100:ℝ) ≤ T → Bounds k a J T) ∧
      ∀ U : ℝ, X ≤ U → U ≤ 2*X → ∃ B, Frame N (X^(1/100:ℝ)) U B := by
  obtain ⟨J,hj,h⟩ := bounds f.wave
  obtain ⟨T,hT⟩ := eventually_atTop.1 h
  have ht := tendsto_rpow_atTop (show (0:ℝ) < 1/100 by norm_num)
  refine ⟨J,hj,?_⟩
  filter_upwards [eventually_ge_atTop 0,ht.eventually_ge_atTop T,ht.eventually (frames f.level)]
    with X hx hu hf
  refine ⟨fun t h => hT t (hu.trans h),fun U h₁ h₂ => ?_⟩
  change (∀ U : ℝ, (X^(1/100:ℝ))^100 ≤ U → U ≤ 2*(X^(1/100:ℝ))^100 → _) at hf
  rw [← Real.rpow_mul_natCast hx,Nat.cast_ofNat,show (1:ℝ)/100*100 = 1 by norm_num,
    Real.rpow_one] at hf
  exact hf U h₁ h₂

lemma fee (J : ℝ) : ∀ᶠ X : ℝ in atTop,
    20*J^2/X^(1/100:ℝ) ≤ 1/(X^(1/1000:ℝ))^4 := by
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<6/1000)).eventually_ge_atTop (20*J^2)]
    with X hx h
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (X^(1/1000:ℝ))^4)).trans_eq ?_
  rw [← Real.rpow_mul_natCast hx.le,← Real.rpow_add hx]
  norm_num

theorem distribution (f : Form N k χ a) :
    ∀ᶠ X : ℝ in atTop, AP N (X^(1/1000:ℝ)) (dataAt k a X) := by
  obtain ⟨J,_,h⟩ := big_frames f
  filter_upwards [h,fee J,eventually_ge_atTop 1] with X h hu hx d hd hc hd' u v
  obtain ⟨B,hB⟩ := h.2 X le_rfl (by linarith)
  refine classes_of_fourier _ _ hd hc ?_ u v
  intro r hr hr' hrd b c hb hc'
  have hR := ((Nat.cast_le (α := ℝ)).mpr hrd).trans
    (hd'.trans (Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (1:ℝ)/1000 ≤ 1/100)))
  exact (hB.difference f h.1 hr hr' hR hb hc').trans hu

end OGP.Grid
end
end

section
/-! The smoothed class estimate supplies the unconditional sharp decay bound. -/
noncomputable section
open Finset Filter OGP.Gain.Pairs
open scoped Classical Real
namespace OGP.Grid

variable {N k n : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N} {X t : ℝ}

def kernel (k : ℕ) (x : ℝ) := x^(k-1)*Real.exp (-(4*π*x))

lemma kernel_pos (k : ℕ) (ht : 0 < t) : 0 < kernel k t := by unfold kernel; positivity

lemma data_weight (hk : 2 ≤ k) (a : ℕ → ℂ) (hx : 0 < X) (hn : 0 < n) :
    (dataAt k a X).w n = wt k a n / X * kernel k (n/X) := by
  have hn0 : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  rw [weight_eq k a hx,wt_eq hk,kernel,div_pow,← mul_div_assoc]
  rw [show X^k = X^(k-1)*X by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ k)]]
  field_simp

def cost (k : ℕ) := (1/2:ℝ)^(k-1)*Real.exp (-(4*π))

lemma kernel_lower (k : ℕ) (hl : 1/2 ≤ t) (hu : t ≤ 1) : cost k ≤ kernel k t := by
  refine mul_le_mul (pow_le_pow_left₀ (by norm_num) hl _) (Real.exp_le_exp.mpr
    (neg_le_neg (mul_le_of_le_one_right (by positivity) hu))) (by positivity) ?_
  have h : 0 ≤ t := by linarith
  positivity

lemma cut_bounds (hx : 1 ≤ X) : ⌊X⌋₊ ≤ cut X ∧ (cut X:ℝ) ≤ X^2 := by
  have hp := zero_le_one.trans hx
  constructor
  · exact Nat.floor_mono (by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (1:ℝ) ≤ 11/10))
  refine (Nat.floor_le (by positivity : 0 ≤ X^(11/10:ℝ))).trans ?_
  rw [← Real.rpow_natCast X 2]
  exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)

theorem control (f : Form N k χ a) : Control (wt k a) N := by
  obtain ⟨J,hJ,h⟩ := total_limit f.wave
  have hc : 0 < cost k := by unfold cost; positivity
  refine ⟨1/1000,max J (cost k)⁻¹,by norm_num,lt_max_of_lt_left hJ,?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (distribution f),eventually_ge_atTop 1]
    with X hX hx
  have hx1 : (1:ℝ) ≤ X := by exact_mod_cast hx
  have hx0 := zero_lt_one.trans_le hx1
  obtain ⟨hl,hu⟩ := cut_bounds hx1
  rw [Nat.floor_natCast] at hl
  refine ⟨dataAt k a X,hX,?_,(h _ hx0).trans (le_max_left _ _),?_⟩
  · intro n hn
    obtain ⟨hn,hn'⟩ := mem_Icc.mp hn
    exact ⟨hn,hn'.trans (by exact_mod_cast hu)⟩
  intro n hn
  obtain ⟨hn,hn'⟩ := mem_Ioc.mp hn
  have hn0 : 0 < n := by omega
  have hn2 : 1/2 ≤ (n:ℝ)/X := (div_le_div_iff₀ (by norm_num) hx0).mpr
    (by rw [one_mul]; exact_mod_cast (show X ≤ n*2 by omega))
  have hn1 : (n:ℝ)/X ≤ 1 := (div_le_one hx0).mpr (Nat.cast_le.mpr hn')
  refine ⟨mem_Icc.mpr ⟨hn0,hn'.trans hl⟩,?_⟩
  rw [data_weight f.weight a hx0 hn0]
  have hnw := wt_nonneg (k := k) (a := a) n
  refine le_trans ?_ (mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right J (cost k)⁻¹) hx0.le)
    (mul_le_mul_of_nonneg_left (kernel_lower k hn2 hn1) (by positivity)) (by positivity) (by positivity))
  apply le_of_eq
  field_simp

theorem decay (f : Form N k χ a) {h : ℤ} (hh : h ≠ 0) : Decay (wt k a) h := by
  obtain ⟨P,hP⟩ := f.ramanujan
  exact decay_of_control f.level wt_nonneg
    (Shift.uniform f.weights (fun _ hp => f.exponential hp) P hP)
    (control f) f.weights.upper hh

end OGP.Grid
end
end

section
/-! Two prime grids straddle a single common scale. Monotonicity after
rescaling converts the comparison into a small oscillation bound. -/
noncomputable section
open Finset Filter OGP.Gain.Pairs
open scoped Classical Real
namespace OGP.Grid

variable {N k : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N} {J X R B z : ℝ}

def rate (k : ℕ) (J : ℝ) := ((2*k:ℕ):ℝ)*2^(2*k-1)*J + 10*J^2

lemma price_pow (k : ℕ) (hr : 1 ≤ R) (hl : 1-1/R ≤ z) (hu : z ≤ 1+1/R) :
    |z^(2*k)-1| ≤ (1/R)*((2*k:ℕ):ℝ)*2^(2*k-1) := by
  have hr' := zero_lt_one.trans_le hr
  have hh := div_le_self zero_le_one hr
  have h₁ : |z-1| ≤ 1/R := abs_le.mpr ⟨by linarith,by linarith⟩
  have h₂ : max |z| |(1:ℝ)| ≤ 2 := max_le (abs_le.mpr ⟨by linarith,by linarith⟩) (by norm_num)
  have hb := abs_pow_sub_pow_le z 1 (2*k)
  rw [one_pow] at hb
  exact hb.trans (mul_le_mul (mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg _))
    (pow_le_pow_left₀ ((abs_nonneg _).trans (le_max_left _ _)) h₂ _)
    (pow_nonneg ((abs_nonneg _).trans (le_max_left _ _)) _) (by positivity))

lemma left_scale (k : ℕ) (a : ℕ → ℂ) (hx : 0 < X) (hz : 0 < z) (hz' : z ≤ 1) :
    (dataAt k a (z^2*X)).total - (dataAt k a X).total ≤
      |z^(2*k)-1| * (dataAt k a (z^2*X)).total := by
  have hy : z^2*X ≤ X := mul_le_of_le_one_left hx.le (pow_le_one₀ hz.le hz')
  have hm := monotone_total k a (by positivity) hy
  rw [mul_pow,mul_comm _ (X^k),mul_assoc,← pow_mul,mul_le_mul_iff_right₀ (by positivity)] at hm
  have hu := mul_le_mul_of_nonneg_right (neg_le_abs (z^(2*k)-1)) (dataAt k a (z^2*X)).pos
  linarith only [hu,hm]

lemma right_scale (k : ℕ) (a : ℕ → ℂ) (hx : 0 < X) (hz : 1 ≤ z) :
    (dataAt k a X).total - (dataAt k a (z^2*X)).total ≤
      |z^(2*k)-1| * (dataAt k a (z^2*X)).total := by
  have hy := le_mul_of_one_le_left hx.le (one_le_pow₀ hz (n := 2))
  have hm := monotone_total k a hx hy
  rw [mul_pow,mul_comm _ (X^k),mul_assoc,← pow_mul,mul_le_mul_iff_right₀ (by positivity)] at hm
  have hu := mul_le_mul_of_nonneg_right (le_abs_self (z^(2*k)-1)) (dataAt k a (z^2*X)).pos
  linarith only [hu,hm]

lemma Frame.rate_bound (h : Frame N R X B) (hJ : ∀ T, R ≤ T → Bounds k a J T)
    (hl : 1-1/R ≤ z) (hu : z ≤ 1+1/R) :
    10*J^2/R + |z^(2*k)-1| * (dataAt k a (z^2*R^22)).total ≤ rate k J / R := by
  have hp := h.pos
  have hy := (le_self_pow₀ h.one (by decide : 21 ≠ 0)).trans (y_range h.big hl hu).1
  exact (add_le_add le_rfl (mul_le_mul (price_pow k h.one hl hu) (hJ _ hy).total
    (dataAt k a _).pos (by positivity))).trans_eq (by unfold rate; ring)

theorem Frame.stable (h : Frame N R X B) (f : Form N k χ a)
    (hJ : ∀ T, R ≤ T → Bounds k a J T) :
    |(dataAt k a X).total - (dataAt k a (R^22)).total| ≤ rate k J/R := by
  have hp := h.pos
  have hm : 1-1/R ≤ 1 := sub_le_self _ (by positivity)
  have hn : 1 ≤ 1+1/R := le_add_of_nonneg_right (by positivity)
  have hz0 : 0 < 1-1/R := sub_pos.mpr
    ((div_lt_one hp).mpr ((by norm_num : (1:ℝ)<16).trans_le h.big))
  apply abs_le.mpr
  constructor
  · obtain ⟨z,hl,hu,ht⟩ := h.transfer f hJ hm le_rfl (by ring)
    have hv := add_le_add (neg_le_abs _ |>.trans ht) (right_scale k a (pow_pos hp 22) hl)
    have hw := hv.trans (h.rate_bound hJ (hm.trans hl) hu)
    linarith only [hw]
  obtain ⟨z,hl,hu,ht⟩ := h.transfer f hJ le_rfl hn (by ring)
  have hv := add_le_add ((le_abs_self _).trans ht)
    (left_scale k a (pow_pos hp 22) (hz0.trans_le hl) hu)
  have hw := hv.trans (h.rate_bound hJ hl (hu.trans hn))
  linarith only [hw]

theorem oscillation (f : Form N k χ a) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ Y : ℝ, X ≤ Y → Y ≤ 2*X →
    |(dataAt k a X).total - (dataAt k a Y).total| ≤ C/X^(1/100:ℝ) := by
  obtain ⟨J,hJ,h⟩ := big_frames f
  have hp := zero_lt_one.trans_le hJ
  refine ⟨2*rate k J,by unfold rate; positivity,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with X h hx Y hy hu
  obtain ⟨B,hB⟩ := h.2 X le_rfl (by linarith)
  obtain ⟨D,hD⟩ := h.2 Y hy hu
  have hv := hD.stable f h.1
  rw [abs_sub_comm] at hv
  exact (abs_sub_le _ _ _).trans ((add_le_add (hB.stable f h.1) hv).trans_eq (by ring))

end OGP.Grid
end
end

section
/-! Geometric summation of dyadic oscillations. No lower bound or
nonvanishing of the limiting mean is needed. -/
noncomputable section
open Filter
open scoped Topology Real
namespace OGP.Grid

variable {F : ℝ → ℝ} {C D s X Y T : ℝ}

lemma dyadic_step (hd : 0 < D) (he : C + D/2^s = D)
    (h : ∀ x ≥ T, ∀ y : ℝ, x ≤ y → y ≤ 2*x → |F x - F y| ≤ C/x^s)
    (hx : 0 < X) (ht : T ≤ X) (hy : X ≤ Y) (n : ℕ) (hu : Y ≤ 2^n*X) :
    |F X - F Y| ≤ D/X^s := by
  have hc : C ≤ D := le_trans (le_add_of_nonneg_right (by positivity)) he.le
  induction n generalizing X with
  | zero =>
    rw [pow_zero,one_mul] at hu
    rw [← le_antisymm hy hu,sub_self,abs_zero]
    positivity
  | succ n ih =>
    have hl : X ≤ 2*X := by linarith
    by_cases h₂ : Y ≤ 2*X
    · exact (h X ht Y hy h₂).trans (div_le_div_of_nonneg_right hc (by positivity))
    rw [pow_succ,mul_assoc] at hu
    have hv := ih (by positivity) (ht.trans hl) (le_of_not_ge h₂) hu
    refine (abs_sub_le _ _ _).trans ((add_le_add (h X ht (2*X) hl le_rfl) hv).trans_eq ?_)
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hx.le,← div_div,← add_div,he]

lemma dyadic_cauchy (hs : 0 < s) (hc : 0 < C)
    (h : ∀ᶠ x : ℝ in atTop, ∀ y : ℝ, x ≤ y → y ≤ 2*x → |F x - F y| ≤ C/x^s) :
    ∃ M : ℝ, Tendsto F atTop (𝓝 M) := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp h
  have hp : 1 < (2:ℝ)^s := Real.one_lt_rpow (by norm_num) hs
  let D := C/(1-1/(2:ℝ)^s)
  have hq : 0 < 1-1/(2:ℝ)^s := sub_pos.mpr ((div_lt_one (by positivity)).mpr hp)
  have hd : 0 < D := div_pos hc hq
  have he : C + D/2^s = D := by
    have hh : D*(1-1/2^s) = C := div_mul_cancel₀ C hq.ne'
    rw [mul_sub,mul_one,← mul_div_assoc,mul_one] at hh
    linarith only [hh]
  apply cauchy_iff_exists_le_nhds.mp
  refine Metric.cauchy_iff.mpr ⟨inferInstance,fun ε hε => ?_⟩
  obtain ⟨X,hx,ht,heX⟩ := ((eventually_gt_atTop 0).and ((eventually_ge_atTop T).and
    ((tendsto_rpow_atTop hs).eventually_gt_atTop (2*D/ε)))).exists
  have hδ : 2*(D/X^s) < ε := by
    rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hε,mul_comm _ ε] at heX
    exact heX
  have hh (Y : ℝ) (hY : X ≤ Y) : dist (F X) (F Y) ≤ D/X^s := by
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (Y/X) (by norm_num : (1:ℝ) < 2)
    rw [Real.dist_eq]
    exact dyadic_step hd he hT hx ht hY n ((div_lt_iff₀ hx).mp hn).le
  refine ⟨F '' Set.Ici X,?_,?_⟩
  · exact mem_map.mpr (mem_of_superset (eventually_ge_atTop X) fun t ht => ⟨t,ht,rfl⟩)
  rintro _ ⟨Y,hY,rfl⟩ _ ⟨Z,hZ,rfl⟩
  exact (dist_triangle_left _ _ (F X)).trans_lt
    ((add_le_add (hh Y hY) (hh Z hZ)).trans_lt (by rwa [← two_mul]))

theorem convergence {N k : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
    (f : Form N k χ a) :
    ∃ M : ℝ, 0 ≤ M ∧ Tendsto (fun X : ℝ => (dataAt k a X).total) atTop (𝓝 M) := by
  obtain ⟨C,hC,h⟩ := oscillation f
  obtain ⟨M,hM⟩ := dyadic_cauchy (F := fun X => (dataAt k a X).total)
    (by norm_num : (0:ℝ)<1/100) hC h
  exact ⟨M,ge_of_tendsto hM (Eventually.of_forall fun X => (dataAt k a X).pos),hM⟩

end OGP.Grid
end
end
