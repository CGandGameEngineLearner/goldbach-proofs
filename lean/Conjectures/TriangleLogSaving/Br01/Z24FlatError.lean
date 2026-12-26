import Conjectures.TriangleLogSaving.Br01.Z23GramTame
import Conjectures.TriangleLogSaving.Br01.Z02Absorb
import Conjectures.TriangleLogSaving.Br01.Z12Grid

section PartFlatError
noncomputable section
namespace Osc
open Complex Finset
variable {K r n : ℕ} {c b u : ℝ} {z s : ℂ} {G : ℂ → ℂ}

lemma fac_diff (hp : Site K c z) (hg : Rsv.IsLogGamma G) (hn : n ∈ Icc 1 K)
    (hs : s=I ∨ s= -I) (k : Bool) :
    ‖factor G (Real.log K) (chart (Real.log K) c z) n s k -
      flatFac (freq (Real.log K) n) s k‖ ≤ 9/(K:ℝ) := by
  have hh := hp.touch.log
  have hl : 1 ≤ Real.log K := by linarith
  have hz : (Real.log K:ℂ) ≠ 0 := by exact_mod_cast (by linarith : Real.log K ≠ 0)
  cases k
  · simp [factor,flatFac];positivity
  simp only [factor,flatFac,↓reduceIte,freq,loc,ofReal_sub,ofReal_one,ofReal_div]
  let w := chart (Real.log K) c z
  rw [show (deriv (Rsv.th G) w - (Real.log n:ℂ))*s / (Real.log K:ℂ) -
      s*(1-(Real.log n:ℂ)/(Real.log K:ℂ)) =
      (deriv (Rsv.th G) w-(Real.log K:ℂ))*s/(Real.log K:ℂ) by field_simp;ring,
    norm_div,norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos (by linarith),
    show ‖s‖=1 by rcases hs with rfl|rfl <;> simp,mul_one]
  exact (div_le_self (norm_nonneg _) hl).trans (hp.touch.zone.der hg)

lemma flat_abs (g : Grid K) (hp : Site K c z) (b u : ℝ) (G : ℂ → ℂ)
    {a : ℕ} (hn : r*2^a ∈ Icc 1 K) (hs : s=I ∨ s= -I) :
    ‖Complex.exp (flatArg G K c b u z r a*s)‖ ≤ Real.exp 4 := by
  have hv := g.freq_mem (mem_Icc.mp hn).1 (mem_Icc.mp hn).2
  have ht : |(flatArg G K c b u z r a).im| ≤ 4 := by
    rw [flatArg,add_im,ofReal_im,zero_add,mul_im,ofReal_re,ofReal_im,mul_zero,zero_add,abs_mul,abs_of_nonneg hv.1]
    exact (mul_le_of_le_one_right (abs_nonneg _) hv.2).trans hp.thin
  rw [norm_exp,Real.exp_le_exp]
  rcases hs with rfl|rfl <;> simp only [mul_neg,neg_re,mul_I_re] <;> linarith [(abs_le.mp ht).1,(abs_le.mp ht).2]

lemma times_exp_err {a b x y : ℂ} {t : ℝ} (h : ‖a-b‖ ≤ t) (hl : t ≤ 1)
    (hb : ‖Complex.exp b‖ ≤ Real.exp 4) (hx : ‖x‖ ≤ 2) (hy : ‖x-y‖ ≤ t) :
    ‖Complex.exp a*x - Complex.exp b*y‖ ≤ Real.exp 4 * (5*t) := by
  have hn := (norm_nonneg _).trans h
  rw [show Complex.exp a*x - Complex.exp b*y =
    Complex.exp b*((Complex.exp (a-b)-1)*x+(x-y)) by
      rw [mul_add,← mul_assoc, mul_sub, ← Complex.exp_add,show b+(a-b) = a by abel];ring,norm_mul]
  refine mul_le_mul hb ?_ (norm_nonneg _) (by positivity)
  exact (Jet.bound_add (Jet.bound_mul ((Complex.norm_exp_sub_one_le
    (h.trans hl)).trans (by linarith : 2*‖a-b‖ ≤ 2*t)) hx) hy).trans_eq (by ring)

lemma flat_err (g : Grid K) (hp : Site K c z) (hg : Rsv.IsLogGamma G) (b u : ℝ)
    (hr : Odd r) {a : ℕ} (hn : r*2^a ∈ Icc 1 K) (hs : s=I ∨ s= -I) (k : Bool) :
    ‖shortWave G (Real.log K) (tune u) b (chart (Real.log K) c z) (r*2^a) s k -
      flatWave G K c b u z r a s k‖ ≤ (Real.exp 4*(5*(270/K)))/Real.sqrt (r*2^a:ℕ) := by
  rw [shortWave,flatWave,← sub_div,norm_div,norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  have hk : (1000:ℝ) ≤ K := by exact_mod_cast hp.touch.large
  refine div_le_div_of_nonneg_right (times_exp_err ?_ ?_ (flat_abs g hp b u G hn hs)
    (hp.touch.factorBound hg hn hs k) ?_) (by positivity)
  · rw [← sub_mul,norm_mul,show ‖s‖=1 by rcases hs with rfl|rfl <;> simp,mul_one]
    exact hp.arg_bound hg b u hr a
  · rw [div_le_iff₀ (by linarith)];linarith
  exact (fac_diff hp hg hn hs k).trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))

def flaw (K : ℕ) := Real.exp 4*(5*(270/K))*4
lemma flaw_nn (K : ℕ) : 0 ≤ flaw K := by unfold flaw;positivity

lemma wing_err (g : Grid K) (hp : Site K c z) (hg : Rsv.IsLogGamma G) (b u : ℝ)
    (hr : Odd r) (hs : s=I ∨ s= -I) (k : Bool) :
    ‖wing G K (Real.log K) (tune u) b (chart (Real.log K) c z) r s k -
      flatWing G K c b u z r s k‖ ≤ flaw K/Real.sqrt r := by
  have hn : 0 < r := by rw [Nat.odd_iff] at hr;omega
  rw [wing,flatWing,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ a ∈ powers K r, Real.exp 4*(5*(270/K))/Real.sqrt r * (Real.sqrt 2)⁻¹ ^ a := by
      refine sum_le_sum fun a ha => ?_
      apply (flat_err g hp hg b u hr (mem_Icc.mpr
        ⟨by change 0 < _;positivity,(powers_mem hn).mp ha⟩) hs k).trans_eq
      rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Real.sqrt_mul (by positivity),sqrt_powers,
        inv_pow,div_mul_eq_div_div,div_eq_mul_inv _ ((Real.sqrt 2)^a)]
    _ ≤ _ := by
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left (sum_dyadic _) (by positivity)).trans_eq (by unfold flaw;ring)
end Osc
end
end PartFlatError

section PartFlatCoef
noncomputable section
namespace Osc
open Complex Finset
open scoped ComplexConjugate
variable {K r : ℕ} {c b u : ℝ} {z : ℂ} {G : ℂ → ℂ}

lemma cis_nat (d : ℝ) (a : ℕ) : cis (a*d) = cis d ^ a := by
  rw [cis,cis,ofReal_mul,ofReal_natCast,mul_assoc,Complex.exp_nat_mul]

lemma cis_flat (G : ℂ → ℂ) (c b u : ℝ) (r a : ℕ) :
    cis (basePhase G c r + a*origin b c + spike u a) / ((Real.sqrt 2:ℂ)^a) =
      shade G c r * mix u (origin b c) a := by
  rw [cis_add,cis_add,cis_nat,shade,mix,rho,div_pow];ring

lemma conjugate_flat (G : ℂ → ℂ) (c b u : ℝ) (r a : ℕ) :
    conj (cis (basePhase G c r + a*origin b c + spike u a)) / ((Real.sqrt 2:ℂ)^a) =
      conj (shade G c r * mix u (origin b c) a) := by
  rw [← cis_flat,map_div₀,map_pow,conj_ofReal]

lemma denom_flat (hr : 0 < r) (a : ℕ) (x y t : ℂ) :
    (Real.sqrt r:ℂ) * (x*y*t/(Real.sqrt (r*2^a:ℕ):ℂ)) = (x/(Real.sqrt 2:ℂ)^a)*y*t := by
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Real.sqrt_mul (by positivity),sqrt_powers,
    ofReal_mul,ofReal_pow]
  have hn : (Real.sqrt r:ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  have he : (Real.sqrt 2:ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  field_simp

lemma wave_plus (G : ℂ → ℂ) (K : ℕ) (c b u : ℝ) (p : Ray) (hr : 0 < r) (a : ℕ)
    (k : Bool) :
    (Real.sqrt r:ℂ) * flatWave G K c b u p.1 r a I k =
      shade G c r * mix u (origin b c) a * chirp (node 0 p) (freq (Real.log K) (r*2^a)) *
        flatFac (freq (Real.log K) (r*2^a)) I k := by
  rw [flatWave,flatArg,add_mul,Complex.exp_add,denom_flat hr a,← cis_flat,cis,node,slide,ofReal_zero,sub_zero,
    chirp,show p.1*(freq (Real.log K) (r*2^a):ℂ)*I = freq (Real.log K) (r*2^a)*(I*p.1) by ring]

lemma wave_minus (G : ℂ → ℂ) (K : ℕ) (c b u : ℝ) (p : Ray) (hr : 0 < r) (a : ℕ)
    (k : Bool) :
    (Real.sqrt r:ℂ) * flatWave G K c b u p.1 r a (-I) k =
      conj (shade G c r * mix u (origin b c) a) * chirp (-node 0 p) (freq (Real.log K) (r*2^a)) *
        flatFac (freq (Real.log K) (r*2^a)) (-I) k := by
  rw [flatWave,flatArg,add_mul,Complex.exp_add,denom_flat hr a,← conjugate_flat,cis,← Complex.exp_conj,
    map_mul,conj_ofReal,conj_I,node,slide,ofReal_zero,sub_zero,chirp,
    show p.1*(freq (Real.log K) (r*2^a):ℂ)*(-I) = freq (Real.log K) (r*2^a)*(-(I*p.1)) by ring]
end Osc
end
end PartFlatCoef

section PartLeg
noncomputable section
namespace Osc
open Complex Finset
open scoped ComplexConjugate

def leg (p : Ray) (A B : Bool → ℂ) : Vec :=
  (arrow p*A false + conj (arrow p*B false),(A true,conj (B true)),0)

lemma leg_scale (p : Ray) (A B : Bool → ℂ) (w : ℝ) :
    (w:ℂ) • leg p A B = leg p (fun k => w*A k) (fun k => w*B k) := by
  simp [leg]
  ring
lemma leg_sum (p : Ray) (s : Finset ℕ) (A B : ℕ → Bool → ℂ) :
    leg p (fun k => ∑ a ∈ s, A a k) (fun k => ∑ a ∈ s, B a k) =
      ∑ a ∈ s, leg p (A a) (B a) := by
  induction s using Finset.induction_on with
  | empty => simp [leg]
  | insert a s ha ih =>
    simp only [sum_insert ha,← ih]
    simp [leg,mul_add];ring

lemma chirp_mate (p : Ray) (j v : ℝ) :
    conj (chirp (-node j p) v) = chirp (mate j p) v := by
  simp [chirp,mate,node,← Complex.exp_conj]

lemma leg_shape (p : Ray) (v : ℝ) (w : ℂ) :
    leg p (fun k => w*chirp (node 0 p) v * flatFac v I k)
      (fun k => conj w * chirp (-node 0 p) v * flatFac v (-I) k) =
      w • port 0 p v := by
  simp [leg,port,taps,signal,probeD,flatFac,chirp_mate]
  exact ⟨by ring,by ring,by ring⟩

lemma leg_flat (G : ℂ → ℂ) (K : ℕ) (c b u : ℝ) (p : Ray) {r : ℕ} (hr : 0 < r) :
    (Real.sqrt r:ℂ) • leg p (flatWing G K c b u p.1 r I) (flatWing G K c b u p.1 r (-I)) =
      shade G c r • spread K r u (origin b c) (port 0 p) := by
  unfold flatWing spread
  simp only [leg_scale,mul_sum,wave_plus G K c b u p hr,wave_minus G K c b u p hr,smul_sum]
  rw [leg_sum]
  exact sum_congr rfl fun a ha => by rw [leg_shape,mul_smul]

lemma leg_diff (p : Ray) {A B F H : Bool → ℂ} {D : ℝ}
    (ha : ∀ k, ‖A k-F k‖ ≤ D) (hb : ∀ k, ‖B k-H k‖ ≤ D) :
    ‖leg p A B-leg p F H‖ ≤ (1+2*‖arrow p‖)*D := by
  have hn := (norm_nonneg _).trans (ha false)
  have hi : D ≤ (1+2*‖arrow p‖)*D :=
    le_mul_of_one_le_left hn (by linarith [norm_nonneg (arrow p)])
  simp only [leg,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,max_le_iff,← map_sub,norm_conj]
  refine ⟨?_,⟨(ha _).trans hi,(hb _).trans hi⟩,?_⟩
  · rw [add_sub_add_comm,← map_sub,← mul_sub,← mul_sub]
    apply (norm_add_le _ _).trans
    rw [norm_conj,norm_mul,norm_mul]
    linarith only [hn,mul_le_mul_of_nonneg_left (ha false) (norm_nonneg (arrow p)),
      mul_le_mul_of_nonneg_left (hb false) (norm_nonneg (arrow p))]
  simp [hn.trans hi]
end Osc
end
end PartLeg

section PartModulate
noncomputable section
namespace Osc
open Complex MeasureTheory
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {f : ℝ → E} {B h d : ℝ}

def modulate (d : ℝ) (f : ℝ → E) (t : ℝ) := cis (d*t) • f t

lemma mod_norm (d : ℝ) (f : ℝ → E) (t : ℝ) : ‖modulate d f t‖ = ‖f t‖ := by
  rw [modulate,norm_smul,cis_norm,one_mul]
lemma mod_ct (hf : Continuous f) (d : ℝ) : Continuous (modulate d f) :=
  (cis_cont.comp (continuous_const.mul continuous_id')).smul hf

lemma Tame.mod (hf : Tame 1 B f) (hh : 1 ≤ h) (hd : |d| ≤ 40*h) :
    Tame h (41*B) (modulate d f) := by
  have hn := hf.nn
  refine ⟨by positivity,mod_ct hf.ct _,fun t ht => ?_,fun t ht v hv => ?_⟩
  · rw [mod_norm];linarith [hf.val t ht]
  unfold modulate
  apply (norm_sub_le_norm_sub_add_norm_sub _ (cis (d*t) • f v) _).trans
  rw [← smul_sub,← sub_smul,norm_smul,norm_smul,cis_norm,one_mul]
  have he := cis_lip (d*t) (d*v)
  rw [← mul_sub,abs_mul] at he
  apply (add_le_add (hf.lip t ht v hv) (mul_le_mul (he.trans
    (mul_le_mul_of_nonneg_right hd (abs_nonneg _))) (hf.val v hv) (norm_nonneg _) (by positivity))).trans
  linarith only [mul_le_mul_of_nonneg_right hh (mul_nonneg hn (abs_nonneg (t-v)))]

lemma mod_neg (d δ : ℝ) (h : d*δ = Real.pi ∨ d*δ = -Real.pi)
    (f : ℝ → E) (t : ℝ) :
    modulate d f (t+δ) = -(cis (d*t) • f (t+δ)) := by
  have he : cis (d*δ) = -1 := by
    rcases h with h|h
    · rw [h,cis,Complex.exp_pi_mul_I]
    rw [h,cis_neg,cis,Complex.exp_pi_mul_I,map_neg,map_one]
  rw [modulate,mul_add,cis_add,he,mul_neg_one,neg_smul]
end Osc
end
end PartModulate

section PartCancel
noncomputable section
namespace Osc
open Complex MeasureTheory
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {f : ℝ → E} {B h d δ : ℝ}

omit [CompleteSpace E] in
lemma interval_as (f : ℝ → E) :
    (∫ t in interval, f t) = ∫ t in (0:ℝ)..1, f t := by
  rw [interval,integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le zero_le_one]

lemma doubling (hf : Continuous f) (δ : ℝ) :
    (2:ℝ) • (∫ t in interval, f t) = (∫ t in 0..1-δ, f t+f (t+δ)) +
      ((∫ t in 1-δ..1, f t)+(∫ t in 0..δ, f t)) := by
  have hi (a b : ℝ) := hf.intervalIntegrable a b (μ := volume)
  have hc : Continuous (fun t => f (t+δ)) := by fun_prop
  rw [interval_as,intervalIntegral.integral_add (hi _ _) (hc.intervalIntegrable _ _),
    intervalIntegral.integral_comp_add_right,zero_add,sub_add_cancel]
  have h₁ := intervalIntegral.integral_add_adjacent_intervals (hi 0 (1-δ)) (hi _ 1)
  have h₂ := intervalIntegral.integral_add_adjacent_intervals (hi 0 δ) (hi _ 1)
  rw [two_smul]
  linear_combination (norm := abel) -h₁-h₂

lemma Tame.swing (hf : Tame 1 B f) (hh : 0 ≤ δ) (hu : δ ≤ 1)
    (ha : d*δ = Real.pi ∨ d*δ = -Real.pi) :
    ‖∫ t in interval, modulate d f t‖ ≤ 2*B*δ := by
  have hn := hf.nn
  let g := modulate d f
  have hg : Continuous g := mod_ct hf.ct d
  have hg' (t) (ht : t ∈ interval) : ‖g t‖ ≤ B := by rw [mod_norm];exact hf.val _ ht
  have hs (a b : ℝ) (hl : 0 ≤ a) (he : a ≤ b) (hr : b ≤ 1) :
      ‖∫ t in a..b, g t‖ ≤ B*(b-a) := by
    rw [← abs_of_nonneg (sub_nonneg.mpr he)]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    rw [Set.uIoc_of_le he]
    exact fun t ht => hg' t ⟨hl.trans ht.1.le,ht.2.trans hr⟩
  have ht : ‖∫ t in 0..1-δ, g t+g (t+δ)‖ ≤ B*δ := by
    have he : 0 ≤ 1-δ := by linarith
    apply (intervalIntegral.norm_integral_le_of_norm_le_const (C := B*δ) ?_).trans
    · rw [sub_zero,abs_of_nonneg he]
      exact mul_le_of_le_one_right (by positivity) (by linarith)
    rw [Set.uIoc_of_le he]
    intro t ht
    unfold g
    rw [mod_neg _ _ ha,modulate,← sub_eq_add_neg,← smul_sub,norm_smul,cis_norm,one_mul]
    have hb := hf.lip t ⟨ht.1.le,by linarith [ht.2]⟩ (t+δ) ⟨by linarith [ht.1],by linarith [ht.2]⟩
    simpa [abs_of_nonneg hh] using hb
  have he := (norm_add_le _ _).trans (add_le_add ht ((norm_add_le _ _).trans
    (add_le_add (hs (1-δ) 1 (by linarith) (by linarith) le_rfl) (hs 0 δ le_rfl hh hu))))
  rw [← doubling hg,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2)] at he
  change ‖∫ t in interval, g t‖ ≤ _
  linarith [mul_nonneg hn hh]

lemma Tame.cancel (hf : Tame 1 B f) (hd : 4 ≤ |d|) :
    ‖∫ t in interval, modulate d f t‖ ≤ 8*B/|d| := by
  have hh : 0 < |d| := by linarith
  have hn := hf.nn
  have ha : d*(Real.pi/|d|) = Real.pi ∨ d*(Real.pi/|d|) = -Real.pi := by
    rcases lt_or_gt_of_ne (abs_pos.mp hh) with h|h
    · right;rw [abs_of_neg h];field_simp [h.ne]
    left;rw [abs_of_pos h];field_simp
  apply (hf.swing (by positivity) (by rw [div_le_iff₀ hh];linarith [Real.pi_lt_four]) ha).trans
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hh.le
  linarith [mul_le_mul_of_nonneg_right Real.pi_lt_four.le hn]

def bandSum {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : ℕ} (g : Grid K) (f : ℝ → E) :=
  ∑ r ∈ g.body, ((r*Real.log K:ℝ)⁻¹) • f (freq (Real.log K) r)
def bandMean {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) := (1/2:ℝ) • ∫ t in interval, f t

lemma Tame.far {K : ℕ} (g : Grid K) (hf : Tame 1 B f) (hd : 4 ≤ |d|)
    (hu : |d| ≤ 40*Real.log K) :
    ‖bandSum g (modulate d f)‖ ≤ g.debt/Real.log K * (41*B) + 8*B/|d| := by
  apply (norm_le_norm_sub_add _ (bandMean (modulate d f))).trans
  apply add_le_add (g.quadrature (hf.mod g.log hu))
  rw [bandMean,norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans (hf.cancel hd)
end Osc
end
end PartCancel

section PartHarm
noncomputable section
namespace Osc.Grid
open Finset
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : ℕ} (g : Grid K)

def comb (f : ℕ → E) := ∑ r ∈ g.body, ((r*Real.log K:ℝ)⁻¹) • f r
lemma comb_add (f h : ℕ → E) : g.comb (f+h) = g.comb f + g.comb h := by
  simp [comb,smul_add,sum_add_distrib]
lemma comb_sub (f h : ℕ → E) : g.comb (f-h) = g.comb f - g.comb h := by
  simp [comb,smul_sub,sum_sub_distrib]
lemma comb_le {f : ℕ → E} {B : ℝ} (hb : 0 ≤ B) (hf : ∀ r ∈ g.body, ‖f r‖ ≤ B) :
    ‖g.comb f‖ ≤ 2*B := by
  have hh := g.logpos
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ r ∈ g.body, (r:ℝ)⁻¹*((Real.log K)⁻¹*B) := by
      refine sum_le_sum fun r hr => ?_
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),← mul_assoc,mul_inv]
      exact mul_le_mul_of_nonneg_left (hf _ hr) (by positivity)
    _ ≤ _ := by
      rw [← sum_mul]
      apply (mul_le_mul_of_nonneg_right g.body_cost (by positivity)).trans_eq
      field_simp
lemma combine {f : ℕ → E} {h : ℝ → E} {B : ℝ} (hb : 0 ≤ B)
    (hf : ∀ r ∈ g.body, ‖f r - h (freq (Real.log K) r)‖ ≤ B) :
    ‖g.comb f - bandSum g h‖ ≤ 2*B := by
  change ‖g.comb f - g.comb (fun r => h (freq (Real.log K) r))‖ ≤ _
  rw [← g.comb_sub]
  exact g.comb_le hb hf

lemma body_freq {r : ℕ} (hr : r ∈ g.body) : freq (Real.log K) r ∈ interval :=
  g.freq_mem (axes_mem.mp (g.body_sub hr)).1.le (axes_mem.mp (g.body_sub hr)).2.1

lemma transfer [CompleteSpace E] {f : ℕ → E} {h : ℝ → E} {B D : ℝ}
    (hh : Tame 1 B h) (hd : 0 ≤ D)
    (hf : ∀ r ∈ g.body, ‖f r - h (freq (Real.log K) r)‖ ≤ D) :
    ‖g.comb f - bandMean h‖ ≤ 2*D+g.debt/Real.log K*B := by
  apply (norm_sub_le_norm_sub_add_norm_sub _ (bandSum g h) _).trans
  apply add_le_add (g.combine hd hf)
  exact g.quadrature ⟨hh.nn,hh.ct,hh.val,fun t ht v hv =>
    (hh.lip _ ht _ hv).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right g.log hh.nn) (abs_nonneg _))⟩
end Osc.Grid
end
end PartHarm
