import Mathlib
section SchoenPart0

open Filter Real
open scoped Topology
noncomputable section GammaInput
namespace GammaCertificate

private def c (b : Bool) (t : ℝ) : ℝ :=
  -t/2+t^2/12-(if b then t^4/120 else 0)
private def cp (b : Bool) (t : ℝ) : ℝ :=
  -1/2+t/6-(if b then t^3/30 else 0)
private theorem dc (b : Bool) (t : ℝ) : HasDerivAt (c b) (cp b t) t := by
  have h := hasDerivAt_id t
  cases b
  · convert (((h.neg.div_const 2).add ((h.pow 2).div_const 12)).sub (hasDerivAt_const t (0 : ℝ))) using 1
    · funext x; rfl
    · simp [cp]; ring
  · convert (((h.neg.div_const 2).add ((h.pow 2).div_const 12)).sub ((h.pow 4).div_const 120)) using 1
    · funext x; rfl
    · simp [cp]; ring

private def gap (b : Bool) (t : ℝ) :=
  t/(1+t) - log (1+t) + c b (t/(1+t)) - c b t
private def gp (b : Bool) (t : ℝ) :=
  if b then t^6*(5+5*t+t^2)/(30*(1+t)^5) else -t^4/(6*(1+t)^3)

private theorem dg (b : Bool) (t : ℝ) (ht : 0 ≤ t) : HasDerivAt (gap b) (gp b t) t := by
  have hn : 1+t ≠ 0 := by positivity
  have h := hasDerivAt_id t
  have h1 := h.const_add 1
  have hu := h.div h1 hn
  convert (((hu.sub (h1.log hn)).add ((dc b _).comp t hu)).sub (dc b t)) using 1
  · funext x; rfl
  · cases b <;> simp [gp,cp,Pi.div_apply] <;> field_simp <;> ring

private theorem gsign (t : ℝ) (ht : 0 ≤ t) : gap false t ≤ 0 ∧ 0 ≤ gap true t := by
  have hcont (b : Bool) : ContinuousOn (gap b) (Set.Ici 0) := fun x hx => (dg b x hx).continuousAt.continuousWithinAt
  have hd (b : Bool) (x : ℝ) (hx : x ∈ interior (Set.Ici (0 : ℝ))) :=
    (dg b x (interior_subset hx)).hasDerivWithinAt (s := interior (Set.Ici (0 : ℝ)))
  have ha := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici (0 : ℝ)) (hcont false) (hd false) (by
    intro x hx; have h : 0 ≤ x := interior_subset hx; change -x^4/(6*(1+x)^3) ≤ 0; exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity))
  have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (0 : ℝ)) (hcont true) (hd true) (by
    intro x hx; have h : 0 ≤ x := interior_subset hx; simp only [gp, ↓reduceIte]; positivity)
  exact ⟨by simpa [gap,c] using ha (show (0 : ℝ) ∈ Set.Ici 0 from by simp) ht ht,
    by simpa [gap,c] using hm (show (0 : ℝ) ∈ Set.Ici 0 from by simp) ht ht⟩

private def f (b : Bool) (n : ℕ) : ℝ :=
  (harmonic (n+1) : ℝ)-log (n+1)+c b (1/(n+1))

private theorem diff (b : Bool) (n : ℕ) : f b (n+1) - f b n = gap b (1/(n+1)) := by
  let x : ℝ := n+1
  have hx : 0 < x := by dsimp [x]; positivity
  have hy : 0 < x+1 := by positivity
  have hl : log (x+1) - log x = log (1+1/x) := by
    rw [← log_div hy.ne' hx.ne']; congr 1; field_simp
  have hr : (1/x)/(1+1/x) = 1/(x+1) := by field_simp
  simp only [f,gap, harmonic_succ (n+1), Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, Nat.cast_add_one]
  change (↑(harmonic (n+1)) + (x+1)⁻¹ - log (x+1) + c b (1/(x+1))) -
    (↑(harmonic (n+1)) - log x + c b (1/x)) = _
  change _ = (1/x)/(1+1/x)-log (1+1/x)+c b ((1/x)/(1+1/x))-c b (1/x)
  rw [hr, ← hl]; ring

private theorem limf (b : Bool) : Tendsto (f b) atTop (𝓝 eulerMascheroniConstant) := by
  have ha := Real.tendsto_harmonic_sub_log.comp (tendsto_add_atTop_nat 1)
  have hb : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hc := ((dc b 0).continuousAt.tendsto).comp hb
  unfold f
  simpa [Function.comp_def,c] using ha.add hc

theorem gamma_bounds : 0.57721565 < eulerMascheroniConstant ∧ eulerMascheroniConstant < 0.57721568 := by
  have hu : Antitone (f false) := antitone_nat_of_succ_le (fun n => by
    exact sub_nonpos.mp ((diff false n).trans_le (gsign _ (by positivity)).1))
  have hl : Monotone (f true) := monotone_nat_of_le_succ (fun n => by
    apply sub_nonneg.mp; rw [diff]; exact (gsign _ (by positivity)).2)
  have ub := hu.le_of_tendsto (limf false) 63
  have lb := hl.ge_of_tendsto (limf true) 63
  have hr : (4.7438909036 : ℝ) < (harmonic 64 : ℝ) ∧ (harmonic 64 : ℝ) < 4.743890904 := by norm_num [harmonic,Finset.sum_range_succ]
  have hlog : log 64 = 6 * log 2 := by
    rw [show (64 : ℝ) = 2^6 by norm_num, log_pow]; norm_num
  norm_num [f,c] at ub lb
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9, hr.1, hr.2]

end GammaCertificate

end GammaInput
end SchoenPart0
section SchoenPart1

open Finset Real Set MeasureTheory
namespace SchoenfeldFinite
noncomputable def T (n : ℕ) (u : ℝ) : ℝ := ∑ k ∈ Finset.range n, u^k / (k.factorial:ℝ)
noncomputable def qterm (u : ℝ) (n : ℕ) := u^(n+1)/(((n+1:ℕ):ℝ)*((n+1).factorial:ℝ))
noncomputable def H (n : ℕ) (u : ℝ) := log u + ∑ k ∈ Finset.range n, qterm u k

theorem dH (n : ℕ) (u : ℝ) (hu : 0<u) : HasDerivAt (H n) (T (n+1) u/u) u := by
  induction n with
  | zero =>
    rw [show H 0 = log by funext z; simp [H]]
    simpa [T,one_div] using Real.hasDerivAt_log hu.ne'
  | succ n ih =>
    have ht := (((hasDerivAt_id u).pow (n+1)).div_const (((n+1:ℕ):ℝ)*((n+1).factorial:ℝ)))
    convert ih.add ht using 1
    · funext x; simp [H,qterm,Finset.sum_range_succ,add_assoc]
    · simp only [T,Finset.sum_range_succ _ (n+1), id_eq, mul_one, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      have h : (0:ℝ)<(n:ℝ)+1 := by positivity
      have hfac : (0:ℝ)<((n+1).factorial:ℝ) := by positivity
      rw [add_div]; field_simp; ring

theorem exp_error (u : ℝ) (hu : 0 ≤ u) (h14 : u ≤ 14) : |exp u - T 65 u| ≤ 1/10^12 := by
  have hx : ‖(u:ℂ)‖ / (65+1:ℕ) ≤ 1/2 := by simp [Complex.norm_real, Real.norm_eq_abs,abs_of_nonneg hu]; linarith
  have h := Complex.exp_bound' (n:=65) (x:=(u:ℂ)) hx
  have he : ‖(u:ℂ)‖=u := by simp [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hu]
  rw [he] at h
  have hh : |exp u - T 65 u| ≤ u^65/((Nat.factorial 65):ℝ)*2 := by
    rw [←Real.norm_eq_abs,←Complex.norm_real]
    simpa [T,Complex.ofReal_exp] using h
  have hpower := pow_le_pow_left₀ hu h14 65
  calc
    _ ≤ _ := hh
    _ ≤ (14:ℝ)^65/((Nat.factorial 65):ℝ)*2 := by gcongr
    _ ≤ _ := by norm_num [Nat.factorial]
noncomputable def slope (x : ℝ) := T 65 (log x)/(log x)/x

theorem integral_approx (x : ℝ) (hx : 2 ≤ x) (hxM : x≤10^6) :
    |(∫ t in (2:ℝ)..x, 1/log t) - (H 64 (log x)-H 64 (log 2))| ≤ 1/10^6 := by
  have hlogM : log (10^6:ℝ) ≤ 14 := by
    apply (Real.log_le_iff_le_exp (by norm_num)).2
    rw [show (14:ℝ) = (14:ℕ)* (1:ℝ) by norm_num,exp_nat_mul]
    exact le_trans (by norm_num : (10:ℝ)^6 ≤ 2.7182818283^14) (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le _)
  have ht (t : ℝ) (h : t ∈ uIcc 2 x) : 2 ≤ t ∧ t ≤ x := by simpa [uIcc_of_le hx] using h
  have der (t : ℝ) (h : t∈uIcc 2 x) :
      HasDerivAt (fun y => H 64 (log y)) (slope t) t := by
    have ht' := ht t h
    have h1 : 1<t := by linarith [ht'.1]
    have hn : t≠0 := by linarith
    convert (dH 64 (log t) (log_pos h1)).comp t (Real.hasDerivAt_log hn) using 1 <;> rfl
  have hi : IntervalIntegrable slope volume 2 x := by
    apply ContinuousOn.intervalIntegrable
    intro t h
    have ht' := ht t h
    have h0 : t≠0 := by linarith [ht'.1]
    have hl : log t≠0 := (log_pos (by linarith [ht'.1])).ne'
    apply ContinuousAt.continuousWithinAt
    unfold slope T; fun_prop (disch := assumption)
  have hli : IntervalIntegrable (fun t : ℝ => 1/log t) volume 2 x := by
    apply ContinuousOn.intervalIntegrable
    intro t h; have ht' := ht t h
    have h0 : t≠0 := by linarith [ht'.1]
    have hl : log t≠0 := (log_pos (by linarith [ht'.1])).ne'
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := assumption)
  have hb (t : ℝ) (h : t∈Set.uIoc 2 x) : ‖1/log t - slope t‖ ≤ 1/10^12 := by
    rw [Set.uIoc_of_le hx] at h
    have h1 : 1<t := by linarith [h.1]
    have hlt := Real.log_pos h1
    have h0 : 0<t := by linarith
    have hlow := log_le_log (by norm_num : (0:ℝ)<2) h.1.le
    have hp : 1≤t*log t := by nlinarith [Real.log_two_gt_d9, mul_le_mul_of_nonneg_right h.1.le hlt.le]
    have he := exp_error (log t) hlt.le ((log_le_log h0 (h.2.trans hxM)).trans hlogM)
    rw [Real.exp_log h0] at he
    rw [Real.norm_eq_abs,show 1/log t - slope t=(t-T 65 (log t))/(t*log t) by unfold slope;field_simp]
    rw [abs_div,abs_of_pos (mul_pos h0 hlt)]
    exact (div_le_self (abs_nonneg _) hp).trans he
  have hb' := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [intervalIntegral.integral_sub hli hi, intervalIntegral.integral_eq_sub_of_hasDerivAt der hi,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hx)] at hb'
  linarith

theorem small_tail :
    0 ≤ (∑' k, qterm (log 2) k) - (∑ k ∈ Finset.range 64, qterm (log 2) k) ∧
    (∑' k, qterm (log 2) k) - (∑ k ∈ Finset.range 64, qterm (log 2) k) ≤ 1/10^12 := by
  have hu : 0 ≤ log 2 := by positivity
  have hu1 : log 2 ≤ 1 := by linarith [log_two_lt_d9]
  have hp (n : ℕ) : 2^n ≤ (n+1).factorial := by
    induction n with
    | zero => decide
    | succ n ih =>
      rw [pow_succ,Nat.factorial_succ (n+1),Nat.mul_comm]
      exact Nat.mul_le_mul (by omega) ih
  have hq (n : ℕ) : qterm (log 2) n ≤ ((1:ℝ)/2)^n := by
    unfold qterm
    have hfac : (2:ℝ)^n ≤ ((n+1).factorial:ℝ) := by exact_mod_cast hp n
    have hn : (1:ℝ) ≤ (n+1:ℕ) := by exact_mod_cast Nat.succ_pos n
    rw [div_pow,one_pow]
    apply div_le_div₀ (by norm_num) (pow_le_one₀ hu hu1) (by positivity)
    exact hfac.trans (le_mul_of_one_le_left (by positivity) hn)
  have hsum := summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1:ℝ)/2<1)
  have hpos (n : ℕ) : 0≤qterm (log 2) n := by unfold qterm;positivity
  have hs := Summable.of_nonneg_of_le hpos hq hsum
  have split := hs.sum_add_tsum_nat_add 64
  have ht := ((summable_nat_add_iff 64).2 hs).tsum_le_tsum (fun i => hq (i+64)) ((summable_nat_add_iff 64).2 hsum)
  have hzero : 0 ≤ ∑' i, qterm (log 2) (i+64) := tsum_nonneg (fun _ => hpos _)
  simp only [pow_add,tsum_mul_right,tsum_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1:ℝ)/2<1)] at ht
  norm_num at ht
  constructor <;> linarith

noncomputable def li (x : ℝ) := (∫ t in (2:ℝ)..x, 1/log t) +
  (eulerMascheroniConstant + log (log 2) + ∑' k, qterm (log 2) k)

theorem approx (x : ℝ) (hx : 2≤x) (hM : x≤10^6) :
    |li x - (Real.eulerMascheroniConstant + H 64 (log x))| ≤ 2/10^6 := by
  have hi := abs_le.mp (integral_approx x hx hM)
  have h2 := small_tail
  rw [show H 64 (log 2) = log (log 2) + ∑ k ∈ Finset.range 64, qterm (log 2) k by rfl] at hi
  unfold li
  apply abs_le.mpr
  constructor <;> linarith [h2.1,h2.2,hi.1,hi.2]


theorem node_bounds (x lo hi : ℝ) (hx : 2≤x) (hM : x≤10^6)
    (hlo : lo ≤ H 64 (log x)) (hhi : H 64 (log x) ≤ hi)
    (hg : 0.57721565 < eulerMascheroniConstant ∧ eulerMascheroniConstant < 0.57721568) :
    lo + 0.577213 ≤ li x ∧ li x ≤ hi + 0.577218 := by
  have h := abs_le.mp (approx x hx hM)
  constructor <;> linarith [h.1,h.2,hg.1,hg.2]

end SchoenfeldFinite

end SchoenPart1
section SchoenPart2

namespace SchoenNode
open Finset Real
abbrev D : ℕ := 10^22
namespace Low
private def sq : ℕ → ℕ → ℕ
  | 0, a => a
  | n+1, a => let b := sq n a; b*b/D
def ex (a : ℕ) : ℕ := sq 36 (D + a / 68719476736)
private theorem scaled_div (a b : ℕ) (hb : 0 < b) : ((a/b : ℕ) : ℝ) ≤ (a:ℝ)/b := by
  apply (le_div_iff₀ (by exact_mod_cast hb)).2
  exact_mod_cast Nat.div_mul_le_self a b
private theorem sq_le (n a : ℕ) (t : ℝ) (h : (a:ℝ)/D ≤ Real.exp t) :
    ((sq n a : ℕ):ℝ)/D ≤ Real.exp ((2:ℝ)^n*t) := by
  induction n with
  | zero => simpa [sq] using h
  | succ n ih =>
    simp only [sq]
    have hu := scaled_div (sq n a * sq n a) D (by decide)
    push_cast at hu
    have hp := mul_self_le_mul_self (by positivity : 0 ≤ ((sq n a:ℕ):ℝ)/D) ih
    rw [← Real.exp_add] at hp
    rw [show (2:ℝ)^(n+1)*t = 2^n*t + 2^n*t by ring]
    refine le_trans ?_ hp
    norm_num [D] at hu ⊢
    linarith
theorem ex_le (a : ℕ) : ((ex a:ℕ):ℝ)/D ≤ Real.exp ((a:ℝ)/D) := by
  have hu := scaled_div a 68719476736 (by decide)
  have hl := Real.add_one_le_exp ((a:ℝ)/D/68719476736)
  have h : ((D+a/68719476736:ℕ):ℝ)/D ≤ Real.exp ((a:ℝ)/D/68719476736) := by
    push_cast
    norm_num [D] at * 
    linarith
  have h' := sq_le 36 _ _ h
  convert h' using 2 <;> norm_num [ex,D] <;> ring
end Low
namespace High
abbrev K : ℕ := 68719476736
private def up (a b : ℕ) := a / b + 1

private theorem up_ge (a b : ℕ) (hb : 0 < b) : (a:ℝ)/b ≤ (up a b : ℝ) := by
  apply (div_le_iff₀ (by exact_mod_cast hb)).2
  exact_mod_cast (Nat.lt_mul_of_div_lt (Nat.lt_succ_self (a/b)) hb).le

private def sq : ℕ → ℕ → ℕ
  | 0, a => a
  | k+1, a => let b := sq k a; up (b*b) D
def ex (a : ℕ) := sq 36 (up (D*D*K) (D*K-a))

private theorem sq_ge (k a : ℕ) (t : ℝ) (h : Real.exp t ≤ (a:ℝ)/D) :
    Real.exp ((2:ℝ)^k*t) ≤ (sq k a : ℝ)/D := by
  induction k with
  | zero => simpa [sq] using h
  | succ k ih =>
    rw [show (2:ℝ)^(k+1)*t=2^k*t+2^k*t by ring, Real.exp_add]
    apply (mul_self_le_mul_self (Real.exp_pos _).le ih).trans
    have hh := up_ge (sq k a * sq k a) D (by decide)
    push_cast at hh
    change _ ≤ (up (sq k a * sq k a) D : ℝ)/D
    norm_num [D] at hh ⊢
    linarith

theorem ex_ge (a : ℕ) (ha : a < D*K) : Real.exp ((a:ℝ)/D) ≤ (ex a : ℝ)/D := by
  have hpos : 0 < D*K-a := by omega
  have hk : (a:ℝ) < (D:ℝ)*K := by exact_mod_cast ha
  have hh := up_ge (D*D*K) (D*K-a) hpos
  rw [Nat.cast_sub ha.le] at hh
  push_cast at hh
  have hfrac : (a:ℝ)/D/K < 1 := by
    apply (div_lt_iff₀ (by norm_num [K])).mpr
    apply (div_lt_iff₀ (by norm_num [D])).mpr
    simpa [mul_comm] using hk
  have ht := Real.exp_bound_div_one_sub_of_interval (by positivity : 0 ≤ (a:ℝ)/D/K) hfrac
  have h1 : Real.exp ((a:ℝ)/D/K) ≤ (up (D*D*K) (D*K-a) : ℝ)/D := by
    refine ht.trans ?_
    calc 1/(1-(a:ℝ)/D/K) = (((D:ℝ)*D*K)/((D:ℝ)*K-a))/D := by
           field_simp
           <;> ring
         _ ≤ _ := div_le_div_of_nonneg_right (by norm_num [D,K] at hh ⊢; exact hh) (by norm_num [D])
  have h2 := sq_ge 36 _ _ h1
  convert h2 using 2 <;> norm_num [K,ex] <;> ring

end High
def term (a n : ℕ) := a^(n+1) / (D^n*((n+1)*(n+1).factorial))
def poly (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => poly a n + term a n
private theorem poly_bounds (a n : ℕ) :
    ((poly a n:ℕ):ℝ)/D ≤ ∑ k ∈ range n, SchoenfeldFinite.qterm ((a:ℝ)/D) k ∧
    (∑ k ∈ range n, SchoenfeldFinite.qterm ((a:ℝ)/D) k) ≤ ((poly a n:ℕ):ℝ)/D+n/D := by
  induction n with
  | zero => simp [poly]
  | succ n ih =>
    let b := D^n*((n+1)*(n+1).factorial)
    have hb : 0 < b := by dsimp [b]; positivity
    have hl : ((a^(n+1)/b:ℕ):ℝ) ≤ (a:ℝ)^(n+1)/b := by
      apply (le_div_iff₀ (by exact_mod_cast hb)).2
      exact_mod_cast Nat.div_mul_le_self (a^(n+1)) b
    have hu : (a:ℝ)^(n+1)/b ≤ ((a^(n+1)/b:ℕ):ℝ)+1 := by
      apply (div_le_iff₀ (by exact_mod_cast hb)).2
      exact_mod_cast (Nat.lt_mul_of_div_lt (Nat.lt_succ_self (a^(n+1)/b)) hb).le
    have he : SchoenfeldFinite.qterm ((a:ℝ)/D) n = ((a:ℝ)^(n+1)/b)/D := by
      dsimp [SchoenfeldFinite.qterm,b]
      push_cast
      rw [div_pow,pow_succ (10^22:ℝ)]
      simp only [div_div]; congr 1 <;> ring
    rw [Finset.sum_range_succ,he]
    simp only [poly,term,Nat.cast_add,Nat.cast_succ,add_div]
    change (↑(poly a n) / (D:ℝ) + ↑(a^(n+1)/b) / D ≤ _ ∧ _ ≤ _)
    dsimp only [b] at hl hu ⊢; norm_num [D] at *; constructor <;> linarith

private theorem monotone_sum (n : ℕ) {u v : ℝ} (hu : 0 ≤ u) (h : u ≤ v) :
    (∑ k ∈ range n, SchoenfeldFinite.qterm u k) ≤ ∑ k ∈ range n, SchoenfeldFinite.qterm v k := by
  apply sum_le_sum
  intro k hk
  unfold SchoenfeldFinite.qterm
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hu h _) (by positivity)

theorem log_bounds (n a b : ℕ) (hn : 0 < n) (ha : High.ex a ≤ n*D) (hb : n*D ≤ Low.ex b) (hcap : a < D*High.K) :
    (a:ℝ)/D ≤ Real.log n ∧ Real.log n ≤ (b:ℝ)/D := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  constructor
  · apply (Real.le_log_iff_exp_le hn').mpr
    refine (High.ex_ge a hcap).trans ((div_le_iff₀ (by norm_num [D])).mpr ?_)
    exact_mod_cast ha
  · apply (Real.log_le_iff_le_exp hn').mpr
    refine le_trans ((le_div_iff₀ (by norm_num [D])).mpr ?_) (Low.ex_le b)
    exact_mod_cast hb

theorem node (n a b c e : ℕ) (hn : 0<n) (hc0 : 0<a)
    (ha : High.ex a ≤ n*D) (hb : n*D ≤ Low.ex b) (hcap : a < D*High.K)
    (hc : High.ex c ≤ a) (he : b ≤ Low.ex e) (hcapc : c < D*High.K) :
    ((c+poly a 64 : ℕ):ℝ)/D ≤ SchoenfeldFinite.H 64 (Real.log n) ∧
    SchoenfeldFinite.H 64 (Real.log n) ≤ ((e+poly b 64+64 : ℕ):ℝ)/D := by
  obtain ⟨hl,hu⟩ := log_bounds n a b hn ha hb hcap
  have hz := lt_of_lt_of_le (show 0 < (a:ℝ)/D by positivity) hl
  have hv : (c:ℝ)/D ≤ Real.log (Real.log n) := by
    apply (Real.le_log_iff_exp_le hz).mpr
    exact (High.ex_ge c hcapc).trans ((div_le_div_of_nonneg_right (by exact_mod_cast hc) (by norm_num [D])).trans hl)
  have hw : Real.log (Real.log n) ≤ (e:ℝ)/D := by
    apply (Real.log_le_iff_le_exp hz).mpr
    exact hu.trans ((div_le_div_of_nonneg_right (by exact_mod_cast he) (by norm_num [D])).trans (Low.ex_le e))
  have hp := (poly_bounds a 64).1.trans (monotone_sum 64 (by positivity) hl)
  have hq := (monotone_sum 64 hz.le hu).trans (poly_bounds b 64).2
  unfold SchoenfeldFinite.H
  push_cast
  constructor <;> linarith
end SchoenNode
namespace SchoenNode
def Cert (n l u g : ℕ) : Prop :=
  (g:ℝ)/10000 ≤ Real.log n ∧
  (l:ℝ)/64 ≤ SchoenfeldFinite.H 64 (Real.log n)+0.5772-0.000002 ∧
  SchoenfeldFinite.H 64 (Real.log n)+0.5773+0.000002 ≤ (u:ℝ)/64

theorem certify (n a b c e l u g : ℕ)
    (check : 0 < n ∧ 0 < a ∧ High.ex a ≤ n*D ∧ n*D ≤ Low.ex b ∧ a < D*High.K ∧
      High.ex c ≤ a ∧ b ≤ Low.ex e ∧ c < D*High.K ∧ g*D ≤ a*10000 ∧
      l*D ≤ 64*(c+poly a 64+577198*(D/1000000)) ∧
      64*(e+poly b 64+64+577302*(D/1000000)) ≤ u*D) : Cert n l u g := by
  obtain ⟨hn,ha0,ha,hb,cap,hc,he,capc,hg,hl,hu⟩ := check
  have hx := (log_bounds n a b hn ha hb cap).1
  obtain ⟨hs,ht⟩ := node n a b c e hn ha0 ha hb cap hc he capc
  have g' : (g:ℝ)*D ≤ (a:ℝ)*10000 := by exact_mod_cast hg
  have l' : (l:ℝ)*D ≤ 64*((c:ℝ)+(poly a 64:ℝ)+577198*10000000000000000) := by exact_mod_cast hl
  have u' : 64*((e:ℝ)+(poly b 64:ℝ)+64+577302*10000000000000000) ≤ (u:ℝ)*D := by exact_mod_cast hu
  unfold Cert
  push_cast at hs ht
  norm_num [D] at hx hs ht g' l' u'
  exact ⟨by linarith,by linarith,by linarith⟩
end SchoenNode

end SchoenPart2

section SchoenPart4

open Finset Real Set MeasureTheory
namespace SchoenfeldBridge
def primeCount (n : ℕ) := ((Finset.range (n+1)).filter Nat.Prime).card
theorem primeCount_mono : Monotone primeCount := by
  intro i j hij
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono (by omega)))
noncomputable def liC (C x : ℝ) := (∫ t in (2:ℝ)..x, 1/Real.log t) + C
noncomputable def budget (x : ℝ) := Real.sqrt x * Real.log x / (8*Real.pi)
def Closed (C : ℝ) (i j : ℕ) : Prop :=
  ∀ x : ℝ, (i:ℝ) ≤ x → x ≤ (j:ℝ) → |(primeCount ⌊x⌋₊ : ℝ) - liC C x| ≤ budget x
theorem join {C : ℝ} {i j k : ℕ} (a : Closed C i j) (b : Closed C j k) : Closed C i k := by
  intro x hi hk
  by_cases hj : x ≤ j
  · exact a x hi hj
  · exact b x (le_of_not_ge hj) hk
private theorem intLog {a b : ℝ} (ha : 2≤a) (hab : a≤b) :
    IntervalIntegrable (fun t : ℝ => 1/log t) volume a b := by
  apply ContinuousOn.intervalIntegrable
  intro t ht
  rw [uIcc_of_le hab] at ht
  have hp : 1<t := by linarith [ht.1]
  have ht0 : t≠0 := by linarith
  have hl : log t ≠ 0 := (log_pos hp).ne'
  apply ContinuousAt.continuousWithinAt
  fun_prop (disch := assumption)
theorem liC_mono {C a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) : liC C a ≤ liC C b := by
  have hadd := intervalIntegral.integral_add_adjacent_intervals (intLog (le_refl 2) ha) (intLog ha hab)
  have hp : 0 ≤ ∫ t in a..b, 1/log t :=
    intervalIntegral.integral_nonneg hab (fun t ht => by have h := log_pos (by linarith [ht.1] : 1<t); positivity)
  unfold liC
  linarith
theorem budget_mono {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) : budget a ≤ budget b := by
  unfold budget
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_mul (Real.sqrt_le_sqrt hab) (Real.log_le_log (by linarith) hab)
    (Real.log_nonneg (by linarith)) (Real.sqrt_nonneg _)
theorem closedCell {i j : ℕ} {C lo hi el : ℝ} (h2 : 2 ≤ i)
    (hlo : lo ≤ liC C i) (hhi : liC C j ≤ hi) (hp : (primeCount j:ℝ)-lo ≤ el)
    (hm : hi-(primeCount i:ℝ) ≤ el) (he : el ≤ budget i) : Closed C i j := by
  intro x hix hxj
  have h2i : (2:ℝ) ≤ i := by exact_mod_cast h2
  have h1 : i ≤ ⌊x⌋₊ := Nat.le_floor hix
  have h2' : ⌊x⌋₊ ≤ j := Nat.floor_le_of_le hxj
  have hp1 : (primeCount i:ℝ) ≤ primeCount ⌊x⌋₊ := by exact_mod_cast primeCount_mono h1
  have hp2 : (primeCount ⌊x⌋₊:ℝ) ≤ primeCount j := by exact_mod_cast primeCount_mono h2'
  have l := hlo.trans (liC_mono h2i hix)
  have u := (liC_mono (h2i.trans hix) hxj).trans hhi
  have b := he.trans (budget_mono h2i hix)
  apply abs_le.mpr
  constructor <;> linarith

private def freeOf (p : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => freeOf p k && decide (p % (k+2) ≠ 0)
private theorem freeOf_spec (p k : ℕ) : freeOf p k = true ↔ ∀ d, 2 ≤ d → d ≤ k+1 → ¬ d ∣ p := by
  induction k with
  | zero => simp [freeOf]; omega
  | succ k ih =>
    simp only [freeOf, Bool.and_eq_true, decide_eq_true_eq, ih]
    constructor
    · intro ⟨h1,h2⟩ d hd hu
      by_cases h : d = k+2
      · subst d; exact fun hh => h2 (Nat.mod_eq_zero_of_dvd hh)
      · exact h1 d hd (by omega)
    · intro h
      exact ⟨fun d hd hu => h d hd (by omega), fun hh => h _ (by omega) (by omega) (Nat.dvd_of_mod_eq_zero hh)⟩
def fastPrime (p : ℕ) : Bool := if p < 1733 then decide (2 ≤ p) && freeOf p (min (p-2) 40) else decide (Nat.Prime p)
theorem fastPrime_iff (p : ℕ) : fastPrime p = true ↔ Nat.Prime p := by
  unfold fastPrime
  split_ifs with hsmall
  · rw [Bool.and_eq_true,decide_eq_true_eq,freeOf_spec]
    constructor
    · rintro ⟨hp,h⟩
      refine Nat.prime_def_le_sqrt.mpr ⟨hp, fun d hd hsq => h d hd ?_⟩
      have hlt : p.sqrt < 42 := Nat.sqrt_lt.mpr (by omega)
      have hsp : p.sqrt < p := Nat.sqrt_lt_self (by omega)
      omega
    · intro hp
      refine ⟨hp.two_le, fun d hd hu hh => ?_⟩
      have := (Nat.dvd_prime hp).mp hh
      omega
  · simp

private def bases : List ℕ := (List.range 1001).filter fastPrime
private def W : ℕ := 19590340644999083431262508198206381046123972390589368223882605328968666316379870661851951648789482321596229559115436019149189529725215266728292282990852649023362731392404017939142010958261393634959471483757196721672243410067118516227661133135192488848989914892157188308679896875137439519338903968094905549750386407106033836586660683539201011635917900039904495065203299749542985993134669814805318474080581207891125910
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem W_eq : W = bases.prod := by decide +kernel
private theorem mem_bases {p : ℕ} : p ∈ bases ↔ p ≤ 1000 ∧ Nat.Prime p := by
  simp [bases,List.mem_filter,fastPrime_iff]; omega
private theorem dvdW {p : ℕ} (hp : Nat.Prime p) (h : p ≤ 1000) : p ∣ W := by
  rw [W_eq]
  exact List.dvd_prod (mem_bases.mpr ⟨h,hp⟩)
private def test (p : ℕ) : Bool := if p ≤ 1000 then fastPrime p else decide (p.gcd W = 1)
private theorem test_iff (p : ℕ) (hu : p ≤ 1000000) : test p = true ↔ Nat.Prime p := by
  unfold test
  split_ifs with h
  · exact fastPrime_iff _
  rw [decide_eq_true_eq]
  change Nat.Coprime p W ↔ p.Prime
  constructor
  · intro hcop
    refine Nat.prime_def_le_sqrt.mpr ⟨by omega,fun m hm hsq hdiv => ?_⟩
    have hsmall : p.sqrt < 1001 := Nat.sqrt_lt.mpr (by omega)
    have ht := Nat.minFac_prime (by omega : m ≠ 1)
    have hW := dvdW ht ((Nat.minFac_le (by omega)).trans (show m≤1000 by omega))
    have hb := Nat.dvd_gcd ((Nat.minFac_dvd m).trans hdiv) hW
    rw [hcop.gcd_eq_one,Nat.dvd_one] at hb
    have := ht.two_le
    omega
  · intro hp
    rw [W_eq,Nat.coprime_list_prod_right_iff]
    intro a ha
    obtain ⟨ha1,hap⟩ := mem_bases.mp ha
    exact hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hap.pos (by omega))
def countDiff (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => countDiff a k + (if test (a+k+1) then 1 else 0)
theorem count_add (a k : ℕ) (h : a+k ≤ 1000000) :
    primeCount (a+k) = primeCount a + countDiff a k := by
  induction k with
  | zero => simp [countDiff]
  | succ k ih =>
    have hs (n : ℕ) : primeCount (n+1) = primeCount n + (if n.succ.Prime then 1 else 0) := by
      unfold primeCount
      rw [Finset.range_add_one,Finset.filter_insert]
      split_ifs <;> simp [Finset.mem_filter]
    rw [← Nat.add_assoc,hs,ih (by omega)]
    simp [countDiff,test_iff _ h,Nat.add_assoc]

end SchoenfeldBridge
end SchoenPart4
section SchoenPart5
namespace SchoenAssemble
open Real SchoenfeldBridge
noncomputable def constant := Real.eulerMascheroniConstant + Real.log (Real.log 2) + ∑' k, SchoenfeldFinite.qterm (Real.log 2) k

theorem certLi {n l u g : ℕ} (h2 : 2≤n) (hm : n≤1000000) (h : SchoenNode.Cert n l u g) :
    (l:ℝ)/64 ≤ liC constant n ∧ liC constant n ≤ (u:ℝ)/64 := by
  have hn : (2:ℝ)≤n := by exact_mod_cast h2
  have hx : (n:ℝ)≤10^6 := by norm_num;exact_mod_cast hm
  have hz := abs_le.mp (SchoenfeldFinite.approx n hn hx)
  have hg := GammaCertificate.gamma_bounds
  change (l:ℝ)/64 ≤ SchoenfeldFinite.li n ∧ SchoenfeldFinite.li n ≤ (u:ℝ)/64
  constructor <;> linarith [h.2.1,h.2.2,hz.1,hz.2,hg.1,hg.2]

theorem cell (a b la ua ga lb ub gb ca cb B q : ℕ)
    (na : SchoenNode.Cert a la ua ga) (nb : SchoenNode.Cert b lb ub gb)
    (pa : primeCount a = ca) (pb : primeCount b = cb)
    (h : 2≤a ∧ a≤b ∧ b≤1000000 ∧ q*q≤10000*a ∧ B*176*100*10000 ≤ 64*7*q*ga ∧
         64*cb≤B+la ∧ ub≤B+64*ca) : Closed constant a b := by
  obtain ⟨ha,hab,hm,hq,hg,hp,hn⟩ := h
  have hpi : (8*Real.pi:ℝ) ≤ 176/7 := by linarith [Real.pi_lt_d4]
  have hnow : (q:ℝ)/100 ≤ Real.sqrt a := by
    apply Real.le_sqrt_of_sq_le
    have hh : (q:ℝ)*q ≤ 10000*a := by exact_mod_cast hq
    nlinarith only [hh]
  have hlog := na.1
  have he : (B:ℝ)/64 ≤ budget a := by
    unfold budget
    apply (le_div_iff₀ (by positivity)).2
    have hag : (B:ℝ)*176*100*10000 ≤ 64*7*q*ga := by exact_mod_cast hg
    calc
      (B:ℝ)/64*(8*Real.pi) ≤ (B:ℝ)/64*(176/7) := mul_le_mul_of_nonneg_left hpi (by positivity)
      _ ≤ ((q:ℝ)/100)*((ga:ℝ)/10000) := by linarith only [hag]
      _ ≤ _ := mul_le_mul hnow hlog (by positivity) (Real.sqrt_nonneg _)
  apply closedCell (lo:=(la:ℝ)/64) (hi:=(ub:ℝ)/64) (el:=(B:ℝ)/64) ha
    (certLi ha (hab.trans hm) na).1 (certLi (ha.trans hab) hm nb).2 _ _ he
  · rw [pb]; have hh : 64*(cb:ℝ)≤B+la := by exact_mod_cast hp
    linarith
  · rw [pa]; have hh : (ub:ℝ)≤B+64*ca := by exact_mod_cast hn
    linarith
end SchoenAssemble


end SchoenPart5
namespace SchoenAssemble
open SchoenfeldBridge

open SchoenNode
private def Step (a b ca cb : ℕ) := primeCount a = ca → primeCount b = cb ∧ Closed constant a b
private theorem chain {a b c ca cb cc : ℕ} (h : Step a b ca cb) (h' : Step b c cb cc) :
    Step a c ca cc := by
  intro x
  obtain ⟨hb,h1⟩ := h x
  obtain ⟨hc,h2⟩ := h' hb
  exact ⟨hc,SchoenfeldBridge.join h1 h2⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem initial : primeCount 2657 = 384 := by
  have pi0 : primeCount 0 = 0 := by decide
  have pi1024 : primeCount 1024 = 172 := by
    have hd : countDiff 0 1024 = 172 := by decide +kernel
    exact (count_add 0 1024 (by decide)).trans (by rw [pi0,hd])
  have pi2048 : primeCount 2048 = 309 := by
    have hd : countDiff 1024 1024 = 137 := by decide +kernel
    exact (count_add 1024 1024 (by decide)).trans (by rw [pi1024,hd])
  have pi2657 : primeCount 2657 = 384 := by
    have hd : countDiff 2048 609 = 75 := by decide +kernel
    exact (count_add 2048 609 (by decide)).trans (by rw [pi2048,hd])
  exact pi2657
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem step2657 : Step 2657 3621 384 506 := by
  intro pi2657
  have pi2661 : primeCount 2661 = 385 := by
    have hd : countDiff 2657 4 = 1 := by decide +kernel
    exact (count_add 2657 4 (by decide)).trans (by rw [pi2657,hd])
  have pi2669 : primeCount 2669 = 386 := by
    have hd : countDiff 2661 8 = 1 := by decide +kernel
    exact (count_add 2661 8 (by decide)).trans (by rw [pi2661,hd])
  have pi2677 : primeCount 2677 = 388 := by
    have hd : countDiff 2669 8 = 2 := by decide +kernel
    exact (count_add 2669 8 (by decide)).trans (by rw [pi2669,hd])
  have pi2693 : primeCount 2693 = 392 := by
    have hd : countDiff 2677 16 = 4 := by decide +kernel
    exact (count_add 2677 16 (by decide)).trans (by rw [pi2677,hd])
  have pi2725 : primeCount 2725 = 397 := by
    have hd : countDiff 2693 32 = 5 := by decide +kernel
    exact (count_add 2693 32 (by decide)).trans (by rw [pi2693,hd])
  have pi2766 : primeCount 2766 = 402 := by
    have hd : countDiff 2725 41 = 5 := by decide +kernel
    exact (count_add 2725 41 (by decide)).trans (by rw [pi2725,hd])
  have pi2806 : primeCount 2806 = 409 := by
    have hd : countDiff 2766 40 = 7 := by decide +kernel
    exact (count_add 2766 40 (by decide)).trans (by rw [pi2766,hd])
  have pi2863 : primeCount 2863 = 416 := by
    have hd : countDiff 2806 57 = 7 := by decide +kernel
    exact (count_add 2806 57 (by decide)).trans (by rw [pi2806,hd])
  have pi2921 : primeCount 2921 = 422 := by
    have hd : countDiff 2863 58 = 6 := by decide +kernel
    exact (count_add 2863 58 (by decide)).trans (by rw [pi2863,hd])
  have pi2970 : primeCount 2970 = 428 := by
    have hd : countDiff 2921 49 = 6 := by decide +kernel
    exact (count_add 2921 49 (by decide)).trans (by rw [pi2921,hd])
  have pi3020 : primeCount 3020 = 433 := by
    have hd : countDiff 2970 50 = 5 := by decide +kernel
    exact (count_add 2970 50 (by decide)).trans (by rw [pi2970,hd])
  have pi3061 : primeCount 3061 = 438 := by
    have hd : countDiff 3020 41 = 5 := by decide +kernel
    exact (count_add 3020 41 (by decide)).trans (by rw [pi3020,hd])
  have pi3103 : primeCount 3103 = 442 := by
    have hd : countDiff 3061 42 = 4 := by decide +kernel
    exact (count_add 3061 42 (by decide)).trans (by rw [pi3061,hd])
  have pi3136 : primeCount 3136 = 445 := by
    have hd : countDiff 3103 33 = 3 := by decide +kernel
    exact (count_add 3103 33 (by decide)).trans (by rw [pi3103,hd])
  have pi3161 : primeCount 3161 = 446 := by
    have hd : countDiff 3136 25 = 1 := by decide +kernel
    exact (count_add 3136 25 (by decide)).trans (by rw [pi3136,hd])
  have pi3170 : primeCount 3170 = 449 := by
    have hd : countDiff 3161 9 = 3 := by decide +kernel
    exact (count_add 3161 9 (by decide)).trans (by rw [pi3161,hd])
  have pi3195 : primeCount 3195 = 452 := by
    have hd : countDiff 3170 25 = 3 := by decide +kernel
    exact (count_add 3170 25 (by decide)).trans (by rw [pi3170,hd])
  have pi3219 : primeCount 3219 = 455 := by
    have hd : countDiff 3195 24 = 3 := by decide +kernel
    exact (count_add 3195 24 (by decide)).trans (by rw [pi3195,hd])
  have pi3244 : primeCount 3244 = 457 := by
    have hd : countDiff 3219 25 = 2 := by decide +kernel
    exact (count_add 3219 25 (by decide)).trans (by rw [pi3219,hd])
  have pi3261 : primeCount 3261 = 461 := by
    have hd : countDiff 3244 17 = 4 := by decide +kernel
    exact (count_add 3244 17 (by decide)).trans (by rw [pi3244,hd])
  have pi3294 : primeCount 3294 = 462 := by
    have hd : countDiff 3261 33 = 1 := by decide +kernel
    exact (count_add 3261 33 (by decide)).trans (by rw [pi3261,hd])
  have pi3303 : primeCount 3303 = 464 := by
    have hd : countDiff 3294 9 = 2 := by decide +kernel
    exact (count_add 3294 9 (by decide)).trans (by rw [pi3294,hd])
  have pi3320 : primeCount 3320 = 467 := by
    have hd : countDiff 3303 17 = 3 := by decide +kernel
    exact (count_add 3303 17 (by decide)).trans (by rw [pi3303,hd])
  have pi3344 : primeCount 3344 = 471 := by
    have hd : countDiff 3320 24 = 4 := by decide +kernel
    exact (count_add 3320 24 (by decide)).trans (by rw [pi3320,hd])
  have pi3378 : primeCount 3378 = 476 := by
    have hd : countDiff 3344 34 = 5 := by decide +kernel
    exact (count_add 3344 34 (by decide)).trans (by rw [pi3344,hd])
  have pi3419 : primeCount 3419 = 480 := by
    have hd : countDiff 3378 41 = 4 := by decide +kernel
    exact (count_add 3378 41 (by decide)).trans (by rw [pi3378,hd])
  have pi3453 : primeCount 3453 = 482 := by
    have hd : countDiff 3419 34 = 2 := by decide +kernel
    exact (count_add 3419 34 (by decide)).trans (by rw [pi3419,hd])
  have pi3470 : primeCount 3470 = 487 := by
    have hd : countDiff 3453 17 = 5 := by decide +kernel
    exact (count_add 3453 17 (by decide)).trans (by rw [pi3453,hd])
  have pi3512 : primeCount 3512 = 490 := by
    have hd : countDiff 3470 42 = 3 := by decide +kernel
    exact (count_add 3470 42 (by decide)).trans (by rw [pi3470,hd])
  have pi3537 : primeCount 3537 = 494 := by
    have hd : countDiff 3512 25 = 4 := by decide +kernel
    exact (count_add 3512 25 (by decide)).trans (by rw [pi3512,hd])
  have pi3571 : primeCount 3571 = 500 := by
    have hd : countDiff 3537 34 = 6 := by decide +kernel
    exact (count_add 3537 34 (by decide)).trans (by rw [pi3537,hd])
  have pi3621 : primeCount 3621 = 506 := by
    have hd : countDiff 3571 50 = 6 := by decide +kernel
    exact (count_add 3571 50 (by decide)).trans (by rw [pi3571,hd])
  have n2657 : Cert 2657 25573 25575 78849 := certify 2657 78849529410000000000000 78849529500000000000000 20649562480000000000000 20649562580000000000000 25573 25575 78849 (by decide +kernel)
  have n2661 : Cert 2661 25605 25608 78864 := certify 2661 78864572660000000000000 78864572750000000000000 20651470140000000000000 20651470240000000000000 25605 25608 78864 (by decide +kernel)
  have n2669 : Cert 2669 25670 25673 78894 := certify 2669 78894591450000000000000 78894591540000000000000 20655275790000000000000 20655275890000000000000 25670 25673 78894 (by decide +kernel)
  have n2677 : Cert 2677 25735 25738 78924 := certify 2677 78924520390000000000000 78924520480000000000000 20659068600000000000000 20659068700000000000000 25735 25738 78924 (by decide +kernel)
  have n2693 : Cert 2693 25865 25868 78984 := certify 2693 78984110880000000000000 78984110970000000000000 20666616070000000000000 20666616170000000000000 25865 25868 78984 (by decide +kernel)
  have n2725 : Cert 2725 26124 26127 79102 := certify 2725 79102237030000000000000 79102237120000000000000 20681560580000000000000 20681560680000000000000 26124 26127 79102 (by decide +kernel)
  have n2766 : Cert 2766 26455 26458 79251 := certify 2766 79251575080000000000000 79251575170000000000000 20700421900000000000000 20700422000000000000000 26455 26458 79251 (by decide +kernel)
  have n2806 : Cert 2806 26778 26781 79395 := certify 2806 79395152560000000000000 79395152650000000000000 20718522180000000000000 20718522280000000000000 26778 26781 79395 (by decide +kernel)
  have n2863 : Cert 2863 27237 27240 79596 := certify 2863 79596253010000000000000 79596253100000000000000 20743819220000000000000 20743819320000000000000 27237 27240 79596 (by decide +kernel)
  have n2921 : Cert 2921 27703 27706 79796 := certify 2921 79796812980000000000000 79796813070000000000000 20768984690000000000000 20768984790000000000000 27703 27706 79796 (by decide +kernel)
  have n2970 : Cert 2970 28095 28098 79963 := certify 2970 79963172270000000000000 79963172360000000000000 20789810850000000000000 20789810950000000000000 28095 28098 79963 (by decide +kernel)
  have n3020 : Cert 3020 28495 28498 80130 := certify 3020 80130121060000000000000 80130121150000000000000 20810667290000000000000 20810667390000000000000 28495 28498 80130 (by decide +kernel)
  have n3061 : Cert 3061 28822 28825 80264 := certify 3061 80264969340000000000000 80264969430000000000000 20827481810000000000000 20827481910000000000000 28822 28825 80264 (by decide +kernel)
  have n3103 : Cert 3103 29157 29160 80401 := certify 3103 80401246600000000000000 80401246690000000000000 20844445840000000000000 20844445940000000000000 29157 29160 80401 (by decide +kernel)
  have n3136 : Cert 3136 29419 29422 80507 := certify 3136 80507033770000000000000 80507033860000000000000 20857594590000000000000 20857594690000000000000 29419 29422 80507 (by decide +kernel)
  have n3161 : Cert 3161 29618 29621 80586 := certify 3161 80586437080000000000000 80586437170000000000000 20867452630000000000000 20867452740000000000000 29618 29621 80586 (by decide +kernel)
  have n3170 : Cert 3170 29689 29692 80614 := certify 3170 80614868620000000000000 80614868710000000000000 20870980090000000000000 20870980190000000000000 29689 29692 80614 (by decide +kernel)
  have n3195 : Cert 3195 29888 29891 80693 := certify 3195 80693423620000000000000 80693423710000000000000 20880719830000000000000 20880719930000000000000 29888 29891 80693 (by decide +kernel)
  have n3219 : Cert 3219 30078 30081 80768 := certify 3219 80768260270000000000000 80768260360000000000000 20889989720000000000000 20889989830000000000000 30078 30081 80768 (by decide +kernel)
  have n3244 : Cert 3244 30276 30279 80845 := certify 3244 80845624110000000000000 80845624200000000000000 20899563640000000000000 20899563740000000000000 30276 30279 80845 (by decide +kernel)
  have n3261 : Cert 3261 30410 30413 80897 := certify 3261 80897891710000000000000 80897891800000000000000 20906026660000000000000 20906026760000000000000 30410 30413 80897 (by decide +kernel)
  have n3294 : Cert 3294 30671 30674 80998 := certify 3294 80998579060000000000000 80998579150000000000000 20918465150000000000000 20918465250000000000000 30671 30674 80998 (by decide +kernel)
  have n3303 : Cert 3303 30742 30745 81025 := certify 3303 81025864210000000000000 81025864300000000000000 20921833170000000000000 20921833280000000000000 30742 30745 81025 (by decide +kernel)
  have n3320 : Cert 3320 30877 30880 81077 := certify 3320 81077200570000000000000 81077200660000000000000 20928166970000000000000 20928167070000000000000 30877 30880 81077 (by decide +kernel)
  have n3344 : Cert 3344 31066 31069 81149 := certify 3344 81149229700000000000000 81149229790000000000000 20937047040000000000000 20937047140000000000000 31066 31069 81149 (by decide +kernel)
  have n3378 : Cert 3378 31334 31337 81250 := certify 3378 81250390930000000000000 81250391020000000000000 20949505350000000000000 20949505450000000000000 31334 31337 81250 (by decide +kernel)
  have n3419 : Cert 3419 31657 31660 81371 := certify 3419 81371033850000000000000 81371033940000000000000 20964342630000000000000 20964342730000000000000 31657 31660 81371 (by decide +kernel)
  have n3453 : Cert 3453 31924 31927 81469 := certify 3453 81469986930000000000000 81469987020000000000000 20976495960000000000000 20976496070000000000000 31924 31927 81469 (by decide +kernel)
  have n3470 : Cert 3470 32058 32061 81519 := certify 3470 81519098680000000000000 81519098770000000000000 20982522350000000000000 20982522450000000000000 32058 32061 81519 (by decide +kernel)
  have n3512 : Cert 3512 32387 32390 81639 := certify 3512 81639409500000000000000 81639409590000000000000 20997270070000000000000 20997270180000000000000 32387 32390 81639 (by decide +kernel)
  have n3537 : Cert 3537 32583 32586 81710 := certify 3537 81710341850000000000000 81710341940000000000000 21005954800000000000000 21005954900000000000000 32583 32586 81710 (by decide +kernel)
  have n3571 : Cert 3571 32849 32852 81806 := certify 3571 81806009430000000000000 81806009520000000000000 21017656080000000000000 21017656180000000000000 32849 32852 81806 (by decide +kernel)
  have n3621 : Cert 3621 33240 33243 81945 := certify 3621 81945055050000000000000 81945055140000000000000 21034638650000000000000 21034638750000000000000 33240 33243 81945 (by decide +kernel)
  have c2657 : Closed constant 2657 2661 := cell 2657 2661 25573 25575 78849 25605 25608 78864 384 385 1034 5154 n2657 n2661 pi2657 pi2661 (by decide)
  have c2661 : Closed constant 2661 2669 := cell 2661 2669 25605 25608 78864 25670 25673 78894 385 386 1035 5158 n2661 n2669 pi2661 pi2669 (by decide)
  have c2669 : Closed constant 2669 2677 := cell 2669 2677 25670 25673 78894 25735 25738 78924 386 388 1037 5166 n2669 n2677 pi2669 pi2677 (by decide)
  have c2677 : Closed constant 2677 2693 := cell 2677 2693 25735 25738 78924 25865 25868 78984 388 392 1039 5173 n2677 n2693 pi2677 pi2693 (by decide)
  have c2693 : Closed constant 2693 2725 := cell 2693 2725 25865 25868 78984 26124 26127 79102 392 397 1043 5189 n2693 n2725 pi2693 pi2725 (by decide)
  have c2725 : Closed constant 2725 2766 := cell 2725 2766 26124 26127 79102 26455 26458 79251 397 402 1051 5220 n2725 n2766 pi2725 pi2766 (by decide)
  have c2766 : Closed constant 2766 2806 := cell 2766 2806 26455 26458 79251 26778 26781 79395 402 409 1060 5259 n2766 n2806 pi2766 pi2806 (by decide)
  have c2806 : Closed constant 2806 2863 := cell 2806 2863 26778 26781 79395 27237 27240 79596 409 416 1070 5297 n2806 n2863 pi2806 pi2863 (by decide)
  have c2863 : Closed constant 2863 2921 := cell 2863 2921 27237 27240 79596 27703 27706 79796 416 422 1083 5350 n2863 n2921 pi2863 pi2921 (by decide)
  have c2921 : Closed constant 2921 2970 := cell 2921 2970 27703 27706 79796 28095 28098 79963 422 428 1097 5404 n2921 n2970 pi2921 pi2970 (by decide)
  have c2970 : Closed constant 2970 3020 := cell 2970 3020 28095 28098 79963 28495 28498 80130 428 433 1109 5449 n2970 n3020 pi2970 pi3020 (by decide)
  have c3020 : Closed constant 3020 3061 := cell 3020 3061 28495 28498 80130 28822 28825 80264 433 438 1120 5495 n3020 n3061 pi3020 pi3061 (by decide)
  have c3061 : Closed constant 3061 3103 := cell 3061 3103 28822 28825 80264 29157 29160 80401 438 442 1130 5532 n3061 n3103 pi3061 pi3103 (by decide)
  have c3103 : Closed constant 3103 3136 := cell 3103 3136 29157 29160 80401 29419 29422 80507 442 445 1139 5570 n3103 n3136 pi3103 pi3136 (by decide)
  have c3136 : Closed constant 3136 3161 := cell 3136 3161 29419 29422 80507 29618 29621 80586 445 446 1147 5600 n3136 n3161 pi3136 pi3161 (by decide)
  have c3161 : Closed constant 3161 3170 := cell 3161 3170 29618 29621 80586 29689 29692 80614 446 449 1153 5622 n3161 n3170 pi3161 pi3170 (by decide)
  have c3170 : Closed constant 3170 3195 := cell 3170 3195 29689 29692 80614 29888 29891 80693 449 452 1155 5630 n3170 n3195 pi3170 pi3195 (by decide)
  have c3195 : Closed constant 3195 3219 := cell 3195 3219 29888 29891 80693 30078 30081 80768 452 455 1160 5652 n3195 n3219 pi3195 pi3219 (by decide)
  have c3219 : Closed constant 3219 3244 := cell 3219 3244 30078 30081 80768 30276 30279 80845 455 457 1166 5673 n3219 n3244 pi3219 pi3244 (by decide)
  have c3244 : Closed constant 3244 3261 := cell 3244 3261 30276 30279 80845 30410 30413 80897 457 461 1171 5695 n3244 n3261 pi3244 pi3261 (by decide)
  have c3261 : Closed constant 3261 3294 := cell 3261 3294 30410 30413 80897 30671 30674 80998 461 462 1175 5710 n3261 n3294 pi3261 pi3294 (by decide)
  have c3294 : Closed constant 3294 3303 := cell 3294 3303 30671 30674 80998 30742 30745 81025 462 464 1183 5739 n3294 n3303 pi3294 pi3303 (by decide)
  have c3303 : Closed constant 3303 3320 := cell 3303 3320 30742 30745 81025 30877 30880 81077 464 467 1185 5747 n3303 n3320 pi3303 pi3320 (by decide)
  have c3320 : Closed constant 3320 3344 := cell 3320 3344 30877 30880 81077 31066 31069 81149 467 471 1188 5761 n3320 n3344 pi3320 pi3344 (by decide)
  have c3344 : Closed constant 3344 3378 := cell 3344 3378 31066 31069 81149 31334 31337 81250 471 476 1194 5782 n3344 n3378 pi3344 pi3378 (by decide)
  have c3378 : Closed constant 3378 3419 := cell 3378 3419 31334 31337 81250 31657 31660 81371 476 480 1202 5812 n3378 n3419 pi3378 pi3419 (by decide)
  have c3419 : Closed constant 3419 3453 := cell 3419 3453 31657 31660 81371 31924 31927 81469 480 482 1211 5847 n3419 n3453 pi3419 pi3453 (by decide)
  have c3453 : Closed constant 3453 3470 := cell 3453 3470 31924 31927 81469 32058 32061 81519 482 487 1218 5876 n3453 n3470 pi3453 pi3470 (by decide)
  have c3470 : Closed constant 3470 3512 := cell 3470 3512 32058 32061 81519 32387 32390 81639 487 490 1222 5890 n3470 n3512 pi3470 pi3512 (by decide)
  have c3512 : Closed constant 3512 3537 := cell 3512 3537 32387 32390 81639 32583 32586 81710 490 494 1231 5926 n3512 n3537 pi3512 pi3537 (by decide)
  have c3537 : Closed constant 3537 3571 := cell 3537 3571 32583 32586 81710 32849 32852 81806 494 500 1236 5947 n3537 n3571 pi3537 pi3571 (by decide)
  have c3571 : Closed constant 3571 3621 := cell 3571 3621 32849 32852 81806 33240 33243 81945 500 506 1244 5975 n3571 n3621 pi3571 pi3621 (by decide)
  exact ⟨pi3621,(SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join c2657 c2661) (SchoenfeldBridge.join c2669 c2677)) (SchoenfeldBridge.join (SchoenfeldBridge.join c2693 c2725) (SchoenfeldBridge.join c2766 c2806))) (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join c2863 c2921) (SchoenfeldBridge.join c2970 c3020)) (SchoenfeldBridge.join (SchoenfeldBridge.join c3061 c3103) (SchoenfeldBridge.join c3136 c3161)))) (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join c3170 c3195) (SchoenfeldBridge.join c3219 c3244)) (SchoenfeldBridge.join (SchoenfeldBridge.join c3261 c3294) (SchoenfeldBridge.join c3303 c3320))) (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join c3344 c3378) (SchoenfeldBridge.join c3419 c3453)) (SchoenfeldBridge.join (SchoenfeldBridge.join c3470 c3512) (SchoenfeldBridge.join c3537 c3571)))))⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem step3621 : Step 3621 5690 506 749 := by
  intro pi3621
  have pi3671 : primeCount 3671 = 512 := by
    have hd : countDiff 3621 50 = 6 := by decide +kernel
    exact (count_add 3621 50 (by decide)).trans (by rw [pi3621,hd])
  have pi3722 : primeCount 3722 = 519 := by
    have hd : countDiff 3671 51 = 7 := by decide +kernel
    exact (count_add 3671 51 (by decide)).trans (by rw [pi3671,hd])
  have pi3781 : primeCount 3781 = 526 := by
    have hd : countDiff 3722 59 = 7 := by decide +kernel
    exact (count_add 3722 59 (by decide)).trans (by rw [pi3722,hd])
  have pi3840 : primeCount 3840 = 532 := by
    have hd : countDiff 3781 59 = 6 := by decide +kernel
    exact (count_add 3781 59 (by decide)).trans (by rw [pi3781,hd])
  have pi3891 : primeCount 3891 = 539 := by
    have hd : countDiff 3840 51 = 7 := by decide +kernel
    exact (count_add 3840 51 (by decide)).trans (by rw [pi3840,hd])
  have pi3951 : primeCount 3951 = 548 := by
    have hd : countDiff 3891 60 = 9 := by decide +kernel
    exact (count_add 3891 60 (by decide)).trans (by rw [pi3891,hd])
  have pi4027 : primeCount 4027 = 557 := by
    have hd : countDiff 3951 76 = 9 := by decide +kernel
    exact (count_add 3951 76 (by decide)).trans (by rw [pi3951,hd])
  have pi4104 : primeCount 4104 = 565 := by
    have hd : countDiff 4027 77 = 8 := by decide +kernel
    exact (count_add 4027 77 (by decide)).trans (by rw [pi4027,hd])
  have pi4173 : primeCount 4173 = 573 := by
    have hd : countDiff 4104 69 = 8 := by decide +kernel
    exact (count_add 4104 69 (by decide)).trans (by rw [pi4104,hd])
  have pi4241 : primeCount 4241 = 581 := by
    have hd : countDiff 4173 68 = 8 := by decide +kernel
    exact (count_add 4173 68 (by decide)).trans (by rw [pi4173,hd])
  have pi4310 : primeCount 4310 = 590 := by
    have hd : countDiff 4241 69 = 9 := by decide +kernel
    exact (count_add 4241 69 (by decide)).trans (by rw [pi4241,hd])
  have pi4387 : primeCount 4387 = 597 := by
    have hd : countDiff 4310 77 = 7 := by decide +kernel
    exact (count_add 4310 77 (by decide)).trans (by rw [pi4310,hd])
  have pi4448 : primeCount 4448 = 604 := by
    have hd : countDiff 4387 61 = 7 := by decide +kernel
    exact (count_add 4387 61 (by decide)).trans (by rw [pi4387,hd])
  have pi4508 : primeCount 4508 = 611 := by
    have hd : countDiff 4448 60 = 7 := by decide +kernel
    exact (count_add 4448 60 (by decide)).trans (by rw [pi4448,hd])
  have pi4569 : primeCount 4569 = 619 := by
    have hd : countDiff 4508 61 = 8 := by decide +kernel
    exact (count_add 4508 61 (by decide)).trans (by rw [pi4508,hd])
  have pi4638 : primeCount 4638 = 625 := by
    have hd : countDiff 4569 69 = 6 := by decide +kernel
    exact (count_add 4569 69 (by decide)).trans (by rw [pi4569,hd])
  have pi4690 : primeCount 4690 = 633 := by
    have hd : countDiff 4638 52 = 8 := by decide +kernel
    exact (count_add 4638 52 (by decide)).trans (by rw [pi4638,hd])
  have pi4759 : primeCount 4759 = 641 := by
    have hd : countDiff 4690 69 = 8 := by decide +kernel
    exact (count_add 4690 69 (by decide)).trans (by rw [pi4690,hd])
  have pi4829 : primeCount 4829 = 649 := by
    have hd : countDiff 4759 70 = 8 := by decide +kernel
    exact (count_add 4759 70 (by decide)).trans (by rw [pi4759,hd])
  have pi4899 : primeCount 4899 = 654 := by
    have hd : countDiff 4829 70 = 5 := by decide +kernel
    exact (count_add 4829 70 (by decide)).trans (by rw [pi4829,hd])
  have pi4943 : primeCount 4943 = 661 := by
    have hd : countDiff 4899 44 = 7 := by decide +kernel
    exact (count_add 4899 44 (by decide)).trans (by rw [pi4899,hd])
  have pi5004 : primeCount 5004 = 670 := by
    have hd : countDiff 4943 61 = 9 := by decide +kernel
    exact (count_add 4943 61 (by decide)).trans (by rw [pi4943,hd])
  have pi5082 : primeCount 5082 = 679 := by
    have hd : countDiff 5004 78 = 9 := by decide +kernel
    exact (count_add 5004 78 (by decide)).trans (by rw [pi5004,hd])
  have pi5161 : primeCount 5161 = 687 := by
    have hd : countDiff 5082 79 = 8 := by decide +kernel
    exact (count_add 5082 79 (by decide)).trans (by rw [pi5082,hd])
  have pi5231 : primeCount 5231 = 695 := by
    have hd : countDiff 5161 70 = 8 := by decide +kernel
    exact (count_add 5161 70 (by decide)).trans (by rw [pi5161,hd])
  have pi5301 : primeCount 5301 = 702 := by
    have hd : countDiff 5231 70 = 7 := by decide +kernel
    exact (count_add 5231 70 (by decide)).trans (by rw [pi5231,hd])
  have pi5363 : primeCount 5363 = 708 := by
    have hd : countDiff 5301 62 = 6 := by decide +kernel
    exact (count_add 5301 62 (by decide)).trans (by rw [pi5301,hd])
  have pi5416 : primeCount 5416 = 714 := by
    have hd : countDiff 5363 53 = 6 := by decide +kernel
    exact (count_add 5363 53 (by decide)).trans (by rw [pi5363,hd])
  have pi5469 : primeCount 5469 = 721 := by
    have hd : countDiff 5416 53 = 7 := by decide +kernel
    exact (count_add 5416 53 (by decide)).trans (by rw [pi5416,hd])
  have pi5531 : primeCount 5531 = 732 := by
    have hd : countDiff 5469 62 = 11 := by decide +kernel
    exact (count_add 5469 62 (by decide)).trans (by rw [pi5469,hd])
  have pi5627 : primeCount 5627 = 739 := by
    have hd : countDiff 5531 96 = 7 := by decide +kernel
    exact (count_add 5531 96 (by decide)).trans (by rw [pi5531,hd])
  have pi5690 : primeCount 5690 = 749 := by
    have hd : countDiff 5627 63 = 10 := by decide +kernel
    exact (count_add 5627 63 (by decide)).trans (by rw [pi5627,hd])
  have n3621 : Cert 3621 33240 33243 81945 := certify 3621 81945055050000000000000 81945055140000000000000 21034638650000000000000 21034638750000000000000 33240 33243 81945 (by decide +kernel)
  have n3671 : Cert 3671 33630 33633 82082 := certify 3671 82082193790000000000000 82082193880000000000000 21051360110000000000000 21051360210000000000000 33630 33633 82082 (by decide +kernel)
  have n3722 : Cert 3722 34027 34030 82220 := certify 3722 82220164330000000000000 82220164420000000000000 21068154830000000000000 21068154930000000000000 34027 34030 82220 (by decide +kernel)
  have n3781 : Cert 3781 34486 34489 82377 := certify 3781 82377437990000000000000 82377438080000000000000 21087264910000000000000 21087265010000000000000 34486 34489 82377 (by decide +kernel)
  have n3840 : Cert 3840 34944 34947 82532 := certify 3840 82532276410000000000000 82532276500000000000000 21106043490000000000000 21106043590000000000000 34944 34947 82532 (by decide +kernel)
  have n3891 : Cert 3891 35339 35342 82664 := certify 3891 82664214680000000000000 82664214770000000000000 21122016980000000000000 21122017090000000000000 35339 35342 82664 (by decide +kernel)
  have n3951 : Cert 3951 35803 35806 82817 := certify 3951 82817239860000000000000 82817239950000000000000 21140511530000000000000 21140511630000000000000 35803 35806 82817 (by decide +kernel)
  have n4027 : Cert 4027 36390 36393 83007 := certify 4027 83007769560000000000000 83007769650000000000000 21163491150000000000000 21163491250000000000000 36390 36393 83007 (by decide +kernel)
  have n4104 : Cert 4104 36983 36986 83197 := certify 4104 83197173820000000000000 83197173910000000000000 21186282810000000000000 21186282910000000000000 36983 36986 83197 (by decide +kernel)
  have n4173 : Cert 4173 37513 37516 83363 := certify 4173 83363904760000000000000 83363904850000000000000 21206303220000000000000 21206303320000000000000 37513 37516 83363 (by decide +kernel)
  have n4241 : Cert 4241 38035 38038 83525 := certify 4241 83525543650000000000000 83525543740000000000000 21225674000000000000000 21225674100000000000000 38035 38038 83525 (by decide +kernel)
  have n4310 : Cert 4310 38563 38566 83686 := certify 4310 83686931790000000000000 83686931880000000000000 21244977360000000000000 21244977460000000000000 38563 38566 83686 (by decide +kernel)
  have n4387 : Cert 4387 39151 39154 83864 := certify 4387 83864008970000000000000 83864009060000000000000 21266114490000000000000 21266114590000000000000 39151 39154 83864 (by decide +kernel)
  have n4448 : Cert 4448 39616 39619 84002 := certify 4448 84002098310000000000000 84002098400000000000000 21282566810000000000000 21282566910000000000000 39616 39619 84002 (by decide +kernel)
  have n4508 : Cert 4508 40073 40076 84136 := certify 4508 84136088710000000000000 84136088800000000000000 21298504940000000000000 21298505040000000000000 40073 40076 84136 (by decide +kernel)
  have n4569 : Cert 4569 40537 40540 84270 := certify 4569 84270496370000000000000 84270496460000000000000 21314467230000000000000 21314467330000000000000 40537 40540 84270 (by decide +kernel)
  have n4638 : Cert 4638 41060 41063 84420 := certify 4638 84420385130000000000000 84420385220000000000000 21332238050000000000000 21332238150000000000000 41060 41063 84420 (by decide +kernel)
  have n4690 : Cert 4690 41454 41457 84531 := certify 4690 84531878570000000000000 84531878660000000000000 21345436270000000000000 21345436370000000000000 41454 41457 84531 (by decide +kernel)
  have n4759 : Cert 4759 41976 41979 84677 := certify 4759 84677928370000000000000 84677928460000000000000 21362698840000000000000 21362698940000000000000 41976 41979 84677 (by decide +kernel)
  have n4829 : Cert 4829 42505 42508 84823 := certify 4829 84823946810000000000000 84823946900000000000000 21379927970000000000000 21379928070000000000000 42505 42508 84823 (by decide +kernel)
  have n4899 : Cert 4899 43033 43036 84967 := certify 4899 84967863770000000000000 84967863860000000000000 21396880140000000000000 21396880240000000000000 43033 43036 84967 (by decide +kernel)
  have n4943 : Cert 4943 43364 43367 85057 := certify 4943 85057277090000000000000 85057277180000000000000 21407397800000000000000 21407397900000000000000 43364 43367 85057 (by decide +kernel)
  have n5004 : Cert 5004 43823 43826 85179 := certify 5004 85179928670000000000000 85179928760000000000000 21421807300000000000000 21421807400000000000000 43823 43826 85179 (by decide +kernel)
  have n5082 : Cert 5082 44408 44411 85334 := certify 5082 85334601590000000000000 85334601680000000000000 21439949210000000000000 21439949310000000000000 44408 44411 85334 (by decide +kernel)
  have n5161 : Cert 5161 45000 45003 85488 := certify 5161 85488856340000000000000 85488856430000000000000 21458009350000000000000 21458009450000000000000 45000 45003 85488 (by decide +kernel)
  have n5231 : Cert 5231 45524 45527 85623 := certify 5231 85623577390000000000000 85623577480000000000000 21473755850000000000000 21473755950000000000000 45524 45527 85623 (by decide +kernel)
  have n5301 : Cert 5301 46046 46049 85756 := certify 5301 85756507560000000000000 85756507650000000000000 21489268760000000000000 21489268860000000000000 46046 46049 85756 (by decide +kernel)
  have n5363 : Cert 5363 46509 46512 85872 := certify 5363 85872787940000000000000 85872788030000000000000 21502818940000000000000 21502819040000000000000 46509 46512 85872 (by decide +kernel)
  have n5416 : Cert 5416 46904 46907 85971 := certify 5416 85971128100000000000000 85971128190000000000000 21514264230000000000000 21514264330000000000000 46904 46907 85971 (by decide +kernel)
  have n5469 : Cert 5469 47298 47301 86068 := certify 5469 86068510590000000000000 86068510680000000000000 21525585160000000000000 21525585260000000000000 47298 47301 86068 (by decide +kernel)
  have n5531 : Cert 5531 47759 47762 86181 := certify 5531 86181239050000000000000 86181239140000000000000 21538674120000000000000 21538674220000000000000 47759 47762 86181 (by decide +kernel)
  have n5627 : Cert 5627 48471 48474 86353 := certify 5627 86353317150000000000000 86353317240000000000000 21558621220000000000000 21558621320000000000000 48471 48474 86353 (by decide +kernel)
  have n5690 : Cert 5690 48937 48940 86464 := certify 5690 86464655230000000000000 86464655320000000000000 21571506230000000000000 21571506330000000000000 48937 48940 86464 (by decide +kernel)
  have c3621 : Closed constant 3621 3671 := cell 3621 3671 33240 33243 81945 33630 33633 82082 506 512 1255 6017 n3621 n3671 pi3621 pi3671 (by decide)
  have c3671 : Closed constant 3671 3722 := cell 3671 3722 33630 33633 82082 34027 34030 82220 512 519 1265 6058 n3671 n3722 pi3671 pi3722 (by decide)
  have c3722 : Closed constant 3722 3781 := cell 3722 3781 34027 34030 82220 34486 34489 82377 519 526 1276 6100 n3722 n3781 pi3722 pi3781 (by decide)
  have c3781 : Closed constant 3781 3840 := cell 3781 3840 34486 34489 82377 34944 34947 82532 526 532 1289 6148 n3781 n3840 pi3781 pi3840 (by decide)
  have c3840 : Closed constant 3840 3891 := cell 3840 3891 34944 34947 82532 35339 35342 82664 532 539 1301 6196 n3840 n3891 pi3840 pi3891 (by decide)
  have c3891 : Closed constant 3891 3951 := cell 3891 3951 35339 35342 82664 35803 35806 82817 539 548 1312 6237 n3891 n3951 pi3891 pi3951 (by decide)
  have c3951 : Closed constant 3951 4027 := cell 3951 4027 35803 35806 82817 36390 36393 83007 548 557 1324 6285 n3951 n4027 pi3951 pi4027 (by decide)
  have c4027 : Closed constant 4027 4104 := cell 4027 4104 36390 36393 83007 36983 36986 83197 557 565 1340 6345 n4027 n4104 pi4027 pi4104 (by decide)
  have c4104 : Closed constant 4104 4173 := cell 4104 4173 36983 36986 83197 37513 37516 83363 565 573 1356 6406 n4104 n4173 pi4104 pi4173 (by decide)
  have c4173 : Closed constant 4173 4241 := cell 4173 4241 37513 37516 83363 38035 38038 83525 573 581 1370 6459 n4173 n4241 pi4173 pi4241 (by decide)
  have c4241 : Closed constant 4241 4310 := cell 4241 4310 38035 38038 83525 38563 38566 83686 581 590 1384 6512 n4241 n4310 pi4241 pi4310 (by decide)
  have c4310 : Closed constant 4310 4387 := cell 4310 4387 38563 38566 83686 39151 39154 83864 590 597 1398 6565 n4310 n4387 pi4310 pi4387 (by decide)
  have c4387 : Closed constant 4387 4448 := cell 4387 4448 39151 39154 83864 39616 39619 84002 597 604 1413 6623 n4387 n4448 pi4387 pi4448 (by decide)
  have c4448 : Closed constant 4448 4508 := cell 4448 4508 39616 39619 84002 40073 40076 84136 604 611 1425 6669 n4448 n4508 pi4448 pi4508 (by decide)
  have c4508 : Closed constant 4508 4569 := cell 4508 4569 40073 40076 84136 40537 40540 84270 611 619 1437 6714 n4508 n4569 pi4508 pi4569 (by decide)
  have c4569 : Closed constant 4569 4638 := cell 4569 4638 40537 40540 84270 41060 41063 84420 619 625 1449 6759 n4569 n4638 pi4569 pi4638 (by decide)
  have c4638 : Closed constant 4638 4690 := cell 4638 4690 41060 41063 84420 41454 41457 84531 625 633 1463 6810 n4638 n4690 pi4638 pi4690 (by decide)
  have c4690 : Closed constant 4690 4759 := cell 4690 4759 41454 41457 84531 41976 41979 84677 633 641 1473 6848 n4690 n4759 pi4690 pi4759 (by decide)
  have c4759 : Closed constant 4759 4829 := cell 4759 4829 41976 41979 84677 42505 42508 84823 641 649 1486 6898 n4759 n4829 pi4759 pi4829 (by decide)
  have c4829 : Closed constant 4829 4899 := cell 4829 4899 42505 42508 84823 43033 43036 84967 649 654 1500 6949 n4829 n4899 pi4829 pi4899 (by decide)
  have c4899 : Closed constant 4899 4943 := cell 4899 4943 43033 43036 84967 43364 43367 85057 654 661 1513 6999 n4899 n4943 pi4899 pi4943 (by decide)
  have c4943 : Closed constant 4943 5004 := cell 4943 5004 43364 43367 85057 43823 43826 85179 661 670 1522 7030 n4943 n5004 pi4943 pi5004 (by decide)
  have c5004 : Closed constant 5004 5082 := cell 5004 5082 43823 43826 85179 44408 44411 85334 670 679 1533 7073 n5004 n5082 pi5004 pi5082 (by decide)
  have c5082 : Closed constant 5082 5161 := cell 5082 5161 44408 44411 85334 45000 45003 85488 679 687 1548 7128 n5082 n5161 pi5082 pi5161 (by decide)
  have c5161 : Closed constant 5161 5231 := cell 5161 5231 45000 45003 85488 45524 45527 85623 687 695 1563 7184 n5161 n5231 pi5161 pi5231 (by decide)
  have c5231 : Closed constant 5231 5301 := cell 5231 5301 45524 45527 85623 46046 46049 85756 695 702 1576 7232 n5231 n5301 pi5231 pi5301 (by decide)
  have c5301 : Closed constant 5301 5363 := cell 5301 5363 46046 46049 85756 46509 46512 85872 702 708 1589 7280 n5301 n5363 pi5301 pi5363 (by decide)
  have c5363 : Closed constant 5363 5416 := cell 5363 5416 46509 46512 85872 46904 46907 85971 708 714 1600 7323 n5363 n5416 pi5363 pi5416 (by decide)
  have c5416 : Closed constant 5416 5469 := cell 5416 5469 46904 46907 85971 47298 47301 86068 714 721 1610 7359 n5416 n5469 pi5416 pi5469 (by decide)
  have c5469 : Closed constant 5469 5531 := cell 5469 5531 47298 47301 86068 47759 47762 86181 721 732 1620 7395 n5469 n5531 pi5469 pi5531 (by decide)
  have c5531 : Closed constant 5531 5627 := cell 5531 5627 47759 47762 86181 48471 48474 86353 732 739 1631 7437 n5531 n5627 pi5531 pi5627 (by decide)
  have c5627 : Closed constant 5627 5690 := cell 5627 5690 48471 48474 86353 48937 48940 86464 739 749 1648 7501 n5627 n5690 pi5627 pi5690 (by decide)
  exact ⟨pi5690,(SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join c3621 c3671) (SchoenfeldBridge.join c3722 c3781)) (SchoenfeldBridge.join (SchoenfeldBridge.join c3840 c3891) (SchoenfeldBridge.join c3951 c4027))) (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join c4104 c4173) (SchoenfeldBridge.join c4241 c4310)) (SchoenfeldBridge.join (SchoenfeldBridge.join c4387 c4448) (SchoenfeldBridge.join c4508 c4569)))) (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join c4638 c4690) (SchoenfeldBridge.join c4759 c4829)) (SchoenfeldBridge.join (SchoenfeldBridge.join c4899 c4943) (SchoenfeldBridge.join c5004 c5082))) (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join c5161 c5231) (SchoenfeldBridge.join c5301 c5363)) (SchoenfeldBridge.join (SchoenfeldBridge.join c5416 c5469) (SchoenfeldBridge.join c5531 c5627)))))⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem step5690 : Step 5690 9205 749 1141 := by
  intro pi5690
  have pi5778 : primeCount 5778 = 757 := by
    have hd : countDiff 5690 88 = 8 := by decide +kernel
    exact (count_add 5690 88 (by decide)).trans (by rw [pi5690,hd])
  have pi5850 : primeCount 5850 = 768 := by
    have hd : countDiff 5778 72 = 11 := by decide +kernel
    exact (count_add 5778 72 (by decide)).trans (by rw [pi5778,hd])
  have pi5947 : primeCount 5947 = 780 := by
    have hd : countDiff 5850 97 = 12 := by decide +kernel
    exact (count_add 5850 97 (by decide)).trans (by rw [pi5850,hd])
  have pi6054 : primeCount 6054 = 790 := by
    have hd : countDiff 5947 107 = 10 := by decide +kernel
    exact (count_add 5947 107 (by decide)).trans (by rw [pi5947,hd])
  have pi6143 : primeCount 6143 = 801 := by
    have hd : countDiff 6054 89 = 11 := by decide +kernel
    exact (count_add 6054 89 (by decide)).trans (by rw [pi6054,hd])
  have pi6242 : primeCount 6242 = 811 := by
    have hd : countDiff 6143 99 = 10 := by decide +kernel
    exact (count_add 6143 99 (by decide)).trans (by rw [pi6143,hd])
  have pi6331 : primeCount 6331 = 824 := by
    have hd : countDiff 6242 89 = 13 := by decide +kernel
    exact (count_add 6242 89 (by decide)).trans (by rw [pi6242,hd])
  have pi6447 : primeCount 6447 = 836 := by
    have hd : countDiff 6331 116 = 12 := by decide +kernel
    exact (count_add 6331 116 (by decide)).trans (by rw [pi6331,hd])
  have pi6555 : primeCount 6555 = 847 := by
    have hd : countDiff 6447 108 = 11 := by decide +kernel
    exact (count_add 6447 108 (by decide)).trans (by rw [pi6447,hd])
  have pi6655 : primeCount 6655 = 857 := by
    have hd : countDiff 6555 100 = 10 := by decide +kernel
    exact (count_add 6555 100 (by decide)).trans (by rw [pi6555,hd])
  have pi6745 : primeCount 6745 = 869 := by
    have hd : countDiff 6655 90 = 12 := by decide +kernel
    exact (count_add 6655 90 (by decide)).trans (by rw [pi6655,hd])
  have pi6853 : primeCount 6853 = 881 := by
    have hd : countDiff 6745 108 = 12 := by decide +kernel
    exact (count_add 6745 108 (by decide)).trans (by rw [pi6745,hd])
  have pi6962 : primeCount 6962 = 894 := by
    have hd : countDiff 6853 109 = 13 := by decide +kernel
    exact (count_add 6853 109 (by decide)).trans (by rw [pi6853,hd])
  have pi7079 : primeCount 7079 = 909 := by
    have hd : countDiff 6962 117 = 15 := by decide +kernel
    exact (count_add 6962 117 (by decide)).trans (by rw [pi6962,hd])
  have pi7215 : primeCount 7215 = 922 := by
    have hd : countDiff 7079 136 = 13 := by decide +kernel
    exact (count_add 7079 136 (by decide)).trans (by rw [pi7079,hd])
  have pi7334 : primeCount 7334 = 935 := by
    have hd : countDiff 7215 119 = 13 := by decide +kernel
    exact (count_add 7215 119 (by decide)).trans (by rw [pi7215,hd])
  have pi7452 : primeCount 7452 = 943 := by
    have hd : countDiff 7334 118 = 8 := by decide +kernel
    exact (count_add 7334 118 (by decide)).trans (by rw [pi7334,hd])
  have pi7526 : primeCount 7526 = 953 := by
    have hd : countDiff 7452 74 = 10 := by decide +kernel
    exact (count_add 7452 74 (by decide)).trans (by rw [pi7452,hd])
  have pi7617 : primeCount 7617 = 967 := by
    have hd : countDiff 7526 91 = 14 := by decide +kernel
    exact (count_add 7526 91 (by decide)).trans (by rw [pi7526,hd])
  have pi7745 : primeCount 7745 = 982 := by
    have hd : countDiff 7617 128 = 15 := by decide +kernel
    exact (count_add 7617 128 (by decide)).trans (by rw [pi7617,hd])
  have pi7882 : primeCount 7882 = 996 := by
    have hd : countDiff 7745 137 = 14 := by decide +kernel
    exact (count_add 7745 137 (by decide)).trans (by rw [pi7745,hd])
  have pi8011 : primeCount 8011 = 1009 := by
    have hd : countDiff 7882 129 = 13 := by decide +kernel
    exact (count_add 7882 129 (by decide)).trans (by rw [pi7882,hd])
  have pi8130 : primeCount 8130 = 1022 := by
    have hd : countDiff 8011 119 = 13 := by decide +kernel
    exact (count_add 8011 119 (by decide)).trans (by rw [pi8011,hd])
  have pi8250 : primeCount 8250 = 1035 := by
    have hd : countDiff 8130 120 = 13 := by decide +kernel
    exact (count_add 8130 120 (by decide)).trans (by rw [pi8130,hd])
  have pi8370 : primeCount 8370 = 1048 := by
    have hd : countDiff 8250 120 = 13 := by decide +kernel
    exact (count_add 8250 120 (by decide)).trans (by rw [pi8250,hd])
  have pi8490 : primeCount 8490 = 1059 := by
    have hd : countDiff 8370 120 = 11 := by decide +kernel
    exact (count_add 8370 120 (by decide)).trans (by rw [pi8370,hd])
  have pi8592 : primeCount 8592 = 1069 := by
    have hd : countDiff 8490 102 = 10 := by decide +kernel
    exact (count_add 8490 102 (by decide)).trans (by rw [pi8490,hd])
  have pi8685 : primeCount 8685 = 1081 := by
    have hd : countDiff 8592 93 = 12 := by decide +kernel
    exact (count_add 8592 93 (by decide)).trans (by rw [pi8592,hd])
  have pi8796 : primeCount 8796 = 1095 := by
    have hd : countDiff 8685 111 = 14 := by decide +kernel
    exact (count_add 8685 111 (by decide)).trans (by rw [pi8685,hd])
  have pi8926 : primeCount 8926 = 1109 := by
    have hd : countDiff 8796 130 = 14 := by decide +kernel
    exact (count_add 8796 130 (by decide)).trans (by rw [pi8796,hd])
  have pi9056 : primeCount 9056 = 1125 := by
    have hd : countDiff 8926 130 = 16 := by decide +kernel
    exact (count_add 8926 130 (by decide)).trans (by rw [pi8926,hd])
  have pi9205 : primeCount 9205 = 1141 := by
    have hd : countDiff 9056 149 = 16 := by decide +kernel
    exact (count_add 9056 149 (by decide)).trans (by rw [pi9056,hd])
  have n5690 : Cert 5690 48937 48940 86464 := certify 5690 86464655230000000000000 86464655320000000000000 21571506230000000000000 21571506330000000000000 48937 48940 86464 (by decide +kernel)
  have n5778 : Cert 5778 49588 49591 86618 := certify 5778 86618128770000000000000 86618128860000000000000 21589240350000000000000 21589240450000000000000 49588 49591 86618 (by decide +kernel)
  have n5850 : Cert 5850 50120 50123 86741 := certify 5850 86741969360000000000000 86741969450000000000000 21603527450000000000000 21603527550000000000000 50120 50123 86741 (by decide +kernel)
  have n5947 : Cert 5947 50835 50838 86906 := certify 5947 86906421650000000000000 86906421740000000000000 21622468290000000000000 21622468390000000000000 50835 50838 86906 (by decide +kernel)
  have n6054 : Cert 6054 51622 51625 87084 := certify 6054 87084744850000000000000 87084744940000000000000 21642966260000000000000 21642966360000000000000 51622 51625 87084 (by decide +kernel)
  have n6143 : Cert 6143 52276 52279 87230 := certify 6143 87230684970000000000000 87230685060000000000000 21659710630000000000000 21659710730000000000000 52276 52279 87230 (by decide +kernel)
  have n6242 : Cert 6242 53001 53004 87390 := certify 6242 87390559180000000000000 87390559270000000000000 21678021610000000000000 21678021710000000000000 53001 53004 87390 (by decide +kernel)
  have n6331 : Cert 6331 53653 53656 87532 := certify 6331 87532134760000000000000 87532134850000000000000 21694208830000000000000 21694208930000000000000 53653 53656 87532 (by decide +kernel)
  have n6447 : Cert 6447 54500 54503 87713 := certify 6447 87713701810000000000000 87713701900000000000000 21714930250000000000000 21714930350000000000000 54500 54503 87713 (by decide +kernel)
  have n6555 : Cert 6555 55287 55290 87879 := certify 6555 87879833920000000000000 87879834010000000000000 21733852600000000000000 21733852700000000000000 55287 55290 87879 (by decide +kernel)
  have n6655 : Cert 6655 56015 56018 88031 := certify 6655 88031237260000000000000 88031237350000000000000 21751066230000000000000 21751066330000000000000 56015 56018 88031 (by decide +kernel)
  have n6745 : Cert 6745 56669 56672 88165 := certify 6745 88165567640000000000000 88165567730000000000000 21766314000000000000000 21766314100000000000000 56669 56672 88165 (by decide +kernel)
  have n6853 : Cert 6853 57452 57455 88324 := certify 6853 88324417870000000000000 88324417960000000000000 21784315050000000000000 21784315150000000000000 57452 57455 88324 (by decide +kernel)
  have n6962 : Cert 6962 58241 58244 88482 := certify 6962 88482220640000000000000 88482220730000000000000 21802165380000000000000 21802165480000000000000 58241 58244 88482 (by decide +kernel)
  have n7079 : Cert 7079 59086 59089 88648 := certify 7079 88648879290000000000000 88648879380000000000000 21820982930000000000000 21820983030000000000000 59086 59089 88648 (by decide +kernel)
  have n7215 : Cert 7215 60067 60070 88839 := certify 7215 88839174670000000000000 88839174760000000000000 21842426110000000000000 21842426210000000000000 60067 60070 88839 (by decide +kernel)
  have n7334 : Cert 7334 60924 60927 89002 := certify 7334 89002763440000000000000 89002763530000000000000 21860823220000000000000 21860823320000000000000 60924 60927 89002 (by decide +kernel)
  have n7452 : Cert 7452 61771 61774 89162 := certify 7452 89162377270000000000000 89162377360000000000000 21878740740000000000000 21878740840000000000000 61771 61774 89162 (by decide +kernel)
  have n7526 : Cert 7526 62302 62305 89261 := certify 7526 89261189670000000000000 89261189760000000000000 21889816900000000000000 21889817000000000000000 62302 62305 89261 (by decide +kernel)
  have n7617 : Cert 7617 62954 62957 89381 := certify 7617 89381378660000000000000 89381378750000000000000 21903272710000000000000 21903272810000000000000 62954 62957 89381 (by decide +kernel)
  have n7745 : Cert 7745 63870 63873 89548 := certify 7745 89548027480000000000000 89548027570000000000000 21921900040000000000000 21921900140000000000000 63870 63873 89548 (by decide +kernel)
  have n7882 : Cert 7882 64848 64851 89723 := certify 7882 89723369530000000000000 89723369620000000000000 21941461680000000000000 21941461780000000000000 64848 64851 89723 (by decide +kernel)
  have n8011 : Cert 8011 65767 65770 89885 := certify 8011 89885708720000000000000 89885708810000000000000 21959538630000000000000 21959538730000000000000 65767 65770 89885 (by decide +kernel)
  have n8130 : Cert 8130 66614 66617 90033 := certify 8130 90033161980000000000000 90033162070000000000000 21975929710000000000000 21975929810000000000000 66614 66617 90033 (by decide +kernel)
  have n8250 : Cert 8250 67466 67469 90179 := certify 8250 90179684750000000000000 90179684840000000000000 21992190800000000000000 21992190900000000000000 67466 67469 90179 (by decide +kernel)
  have n8370 : Cert 8370 68317 68320 90324 := certify 8370 90324091590000000000000 90324091680000000000000 22008191220000000000000 22008191320000000000000 68317 68320 90324 (by decide +kernel)
  have n8490 : Cert 8490 69167 69170 90466 := certify 8490 90466442750000000000000 90466442840000000000000 22023938860000000000000 22023938960000000000000 69167 69170 90466 (by decide +kernel)
  have n8592 : Cert 8592 69888 69891 90585 := certify 8592 90585868120000000000000 90585868210000000000000 22037131220000000000000 22037131320000000000000 69888 69891 90585 (by decide +kernel)
  have n8685 : Cert 8685 70545 70548 90693 := certify 8685 90693526740000000000000 90693526830000000000000 22049008870000000000000 22049008970000000000000 70545 70548 90693 (by decide +kernel)
  have n8796 : Cert 8796 71327 71330 90820 := certify 8796 90820523470000000000000 90820523560000000000000 22063001920000000000000 22063002020000000000000 71327 71330 90820 (by decide +kernel)
  have n8926 : Cert 8926 72243 72246 90967 := certify 8926 90967236410000000000000 90967236500000000000000 22079143050000000000000 22079143150000000000000 72243 72246 90967 (by decide +kernel)
  have n9056 : Cert 9056 73157 73160 91111 := certify 9056 91111827960000000000000 91111828050000000000000 22095025330000000000000 22095025430000000000000 73157 73160 91111 (by decide +kernel)
  have n9205 : Cert 9205 74202 74205 91275 := certify 9205 91275020890000000000000 91275020980000000000000 22112920590000000000000 22112920690000000000000 74202 74205 91275 (by decide +kernel)
  have c5690 : Closed constant 5690 5778 := cell 5690 5778 48937 48940 86464 49588 49591 86618 749 757 1660 7543 n5690 n5778 pi5690 pi5778 (by decide)
  have c5778 : Closed constant 5778 5850 := cell 5778 5850 49588 49591 86618 50120 50123 86741 757 768 1675 7601 n5778 n5850 pi5778 pi5850 (by decide)
  have c5850 : Closed constant 5850 5947 := cell 5850 5947 50120 50123 86741 50835 50838 86906 768 780 1688 7648 n5850 n5947 pi5850 pi5947 (by decide)
  have c5947 : Closed constant 5947 6054 := cell 5947 6054 50835 50838 86906 51622 51625 87084 780 790 1705 7711 n5947 n6054 pi5947 pi6054 (by decide)
  have c6054 : Closed constant 6054 6143 := cell 6054 6143 51622 51625 87084 52276 52279 87230 790 801 1724 7780 n6054 n6143 pi6054 pi6143 (by decide)
  have c6143 : Closed constant 6143 6242 := cell 6143 6242 52276 52279 87230 53001 53004 87390 801 811 1740 7837 n6143 n6242 pi6143 pi6242 (by decide)
  have c6242 : Closed constant 6242 6331 := cell 6242 6331 53001 53004 87390 53653 53656 87532 811 824 1757 7900 n6242 n6331 pi6242 pi6331 (by decide)
  have c6331 : Closed constant 6331 6447 := cell 6331 6447 53653 53656 87532 54500 54503 87713 824 836 1772 7956 n6331 n6447 pi6331 pi6447 (by decide)
  have c6447 : Closed constant 6447 6555 := cell 6447 6555 54500 54503 87713 55287 55290 87879 836 847 1792 8029 n6447 n6555 pi6447 pi6555 (by decide)
  have c6555 : Closed constant 6555 6655 := cell 6555 6655 55287 55290 87879 56015 56018 88031 847 857 1811 8096 n6555 n6655 pi6555 pi6655 (by decide)
  have c6655 : Closed constant 6655 6745 := cell 6655 6745 56015 56018 88031 56669 56672 88165 857 869 1827 8157 n6655 n6745 pi6655 pi6745 (by decide)
  have c6745 : Closed constant 6745 6853 := cell 6745 6853 56669 56672 88165 57452 57455 88324 869 881 1842 8212 n6745 n6853 pi6745 pi6853 (by decide)
  have c6853 : Closed constant 6853 6962 := cell 6853 6962 57452 57455 88324 58241 58244 88482 881 894 1861 8278 n6853 n6962 pi6853 pi6962 (by decide)
  have c6962 : Closed constant 6962 7079 := cell 6962 7079 58241 58244 88482 59086 59089 88648 894 909 1879 8343 n6962 n7079 pi6962 pi7079 (by decide)
  have c7079 : Closed constant 7079 7215 := cell 7079 7215 59086 59089 88648 60067 60070 88839 909 922 1898 8413 n7079 n7215 pi7079 pi7215 (by decide)
  have c7215 : Closed constant 7215 7334 := cell 7215 7334 60067 60070 88839 60924 60927 89002 922 935 1920 8494 n7215 n7334 pi7215 pi7334 (by decide)
  have c7334 : Closed constant 7334 7452 := cell 7334 7452 60924 60927 89002 61771 61774 89162 935 943 1939 8563 n7334 n7452 pi7334 pi7452 (by decide)
  have c7452 : Closed constant 7452 7526 := cell 7452 7526 61771 61774 89162 62302 62305 89261 943 953 1959 8632 n7452 n7526 pi7452 pi7526 (by decide)
  have c7526 : Closed constant 7526 7617 := cell 7526 7617 62302 62305 89261 62954 62957 89381 953 967 1971 8675 n7526 n7617 pi7526 pi7617 (by decide)
  have c7617 : Closed constant 7617 7745 := cell 7617 7745 62954 62957 89381 63870 63873 89548 967 982 1985 8727 n7617 n7745 pi7617 pi7745 (by decide)
  have c7745 : Closed constant 7745 7882 := cell 7745 7882 63870 63873 89548 64848 64851 89723 982 996 2005 8800 n7745 n7882 pi7745 pi7882 (by decide)
  have c7882 : Closed constant 7882 8011 := cell 7882 8011 64848 64851 89723 65767 65770 89885 996 1009 2027 8878 n7882 n8011 pi7882 pi8011 (by decide)
  have c8011 : Closed constant 8011 8130 := cell 8011 8130 65767 65770 89885 66614 66617 90033 1009 1022 2047 8950 n8011 n8130 pi8011 pi8130 (by decide)
  have c8130 : Closed constant 8130 8250 := cell 8130 8250 66614 66617 90033 67466 67469 90179 1022 1035 2066 9016 n8130 n8250 pi8130 pi8250 (by decide)
  have c8250 : Closed constant 8250 8370 := cell 8250 8370 67466 67469 90179 68317 68320 90324 1035 1048 2084 9082 n8250 n8370 pi8250 pi8370 (by decide)
  have c8370 : Closed constant 8370 8490 := cell 8370 8490 68317 68320 90324 69167 69170 90466 1048 1059 2103 9148 n8370 n8490 pi8370 pi8490 (by decide)
  have c8490 : Closed constant 8490 8592 := cell 8490 8592 69167 69170 90466 69888 69891 90585 1059 1069 2121 9214 n8490 n8592 pi8490 pi8592 (by decide)
  have c8592 : Closed constant 8592 8685 := cell 8592 8685 69888 69891 90585 70545 70548 90693 1069 1081 2137 9269 n8592 n8685 pi8592 pi8685 (by decide)
  have c8685 : Closed constant 8685 8796 := cell 8685 8796 70545 70548 90693 71327 71330 90820 1081 1095 2151 9319 n8685 n8796 pi8685 pi8796 (by decide)
  have c8796 : Closed constant 8796 8926 := cell 8796 8926 71327 71330 90820 72243 72246 90967 1095 1109 2167 9378 n8796 n8926 pi8796 pi8926 (by decide)
  have c8926 : Closed constant 8926 9056 := cell 8926 9056 72243 72246 90967 73157 73160 91111 1109 1125 2187 9447 n8926 n9056 pi8926 pi9056 (by decide)
  have c9056 : Closed constant 9056 9205 := cell 9056 9205 73157 73160 91111 74202 74205 91275 1125 1141 2206 9516 n9056 n9205 pi9056 pi9205 (by decide)
  exact ⟨pi9205,(SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join c5690 c5778) (SchoenfeldBridge.join c5850 c5947)) (SchoenfeldBridge.join (SchoenfeldBridge.join c6054 c6143) (SchoenfeldBridge.join c6242 c6331))) (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join c6447 c6555) (SchoenfeldBridge.join c6655 c6745)) (SchoenfeldBridge.join (SchoenfeldBridge.join c6853 c6962) (SchoenfeldBridge.join c7079 c7215)))) (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join c7334 c7452) (SchoenfeldBridge.join c7526 c7617)) (SchoenfeldBridge.join (SchoenfeldBridge.join c7745 c7882) (SchoenfeldBridge.join c8011 c8130))) (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join c8250 c8370) (SchoenfeldBridge.join c8490 c8592)) (SchoenfeldBridge.join (SchoenfeldBridge.join c8685 c8796) (SchoenfeldBridge.join c8926 c9056)))))⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem step9205 : Step 9205 15262 1141 1780 := by
  intro pi9205
  have pi9354 : primeCount 9354 = 1158 := by
    have hd : countDiff 9205 149 = 17 := by decide +kernel
    exact (count_add 9205 149 (by decide)).trans (by rw [pi9205,hd])
  have pi9513 : primeCount 9513 = 1178 := by
    have hd : countDiff 9354 159 = 20 := by decide +kernel
    exact (count_add 9354 159 (by decide)).trans (by rw [pi9354,hd])
  have pi9700 : primeCount 9700 = 1197 := by
    have hd : countDiff 9513 187 = 19 := by decide +kernel
    exact (count_add 9513 187 (by decide)).trans (by rw [pi9513,hd])
  have pi9878 : primeCount 9878 = 1218 := by
    have hd : countDiff 9700 178 = 21 := by decide +kernel
    exact (count_add 9700 178 (by decide)).trans (by rw [pi9700,hd])
  have pi10075 : primeCount 10075 = 1236 := by
    have hd : countDiff 9878 197 = 18 := by decide +kernel
    exact (count_add 9878 197 (by decide)).trans (by rw [pi9878,hd])
  have pi10245 : primeCount 10245 = 1255 := by
    have hd : countDiff 10075 170 = 19 := by decide +kernel
    exact (count_add 10075 170 (by decide)).trans (by rw [pi10075,hd])
  have pi10424 : primeCount 10424 = 1274 := by
    have hd : countDiff 10245 179 = 19 := by decide +kernel
    exact (count_add 10245 179 (by decide)).trans (by rw [pi10245,hd])
  have pi10604 : primeCount 10604 = 1293 := by
    have hd : countDiff 10424 180 = 19 := by decide +kernel
    exact (count_add 10424 180 (by decide)).trans (by rw [pi10424,hd])
  have pi10784 : primeCount 10784 = 1313 := by
    have hd : countDiff 10604 180 = 20 := by decide +kernel
    exact (count_add 10604 180 (by decide)).trans (by rw [pi10604,hd])
  have pi10973 : primeCount 10973 = 1332 := by
    have hd : countDiff 10784 189 = 19 := by decide +kernel
    exact (count_add 10784 189 (by decide)).trans (by rw [pi10784,hd])
  have pi11154 : primeCount 11154 = 1350 := by
    have hd : countDiff 10973 181 = 18 := by decide +kernel
    exact (count_add 10973 181 (by decide)).trans (by rw [pi10973,hd])
  have pi11326 : primeCount 11326 = 1369 := by
    have hd : countDiff 11154 172 = 19 := by decide +kernel
    exact (count_add 11154 172 (by decide)).trans (by rw [pi11154,hd])
  have pi11506 : primeCount 11506 = 1388 := by
    have hd : countDiff 11326 180 = 19 := by decide +kernel
    exact (count_add 11326 180 (by decide)).trans (by rw [pi11326,hd])
  have pi11688 : primeCount 11688 = 1402 := by
    have hd : countDiff 11506 182 = 14 := by decide +kernel
    exact (count_add 11506 182 (by decide)).trans (by rw [pi11506,hd])
  have pi11823 : primeCount 11823 = 1417 := by
    have hd : countDiff 11688 135 = 15 := by decide +kernel
    exact (count_add 11688 135 (by decide)).trans (by rw [pi11688,hd])
  have pi11966 : primeCount 11966 = 1434 := by
    have hd : countDiff 11823 143 = 17 := by decide +kernel
    exact (count_add 11823 143 (by decide)).trans (by rw [pi11823,hd])
  have pi12129 : primeCount 12129 = 1452 := by
    have hd : countDiff 11966 163 = 18 := by decide +kernel
    exact (count_add 11966 163 (by decide)).trans (by rw [pi11966,hd])
  have pi12301 : primeCount 12301 = 1471 := by
    have hd : countDiff 12129 172 = 19 := by decide +kernel
    exact (count_add 12129 172 (by decide)).trans (by rw [pi12129,hd])
  have pi12483 : primeCount 12483 = 1489 := by
    have hd : countDiff 12301 182 = 18 := by decide +kernel
    exact (count_add 12301 182 (by decide)).trans (by rw [pi12301,hd])
  have pi12657 : primeCount 12657 = 1512 := by
    have hd : countDiff 12483 174 = 23 := by decide +kernel
    exact (count_add 12483 174 (by decide)).trans (by rw [pi12483,hd])
  have pi12878 : primeCount 12878 = 1532 := by
    have hd : countDiff 12657 221 = 20 := by decide +kernel
    exact (count_add 12657 221 (by decide)).trans (by rw [pi12657,hd])
  have pi13071 : primeCount 13071 = 1556 := by
    have hd : countDiff 12878 193 = 24 := by decide +kernel
    exact (count_add 12878 193 (by decide)).trans (by rw [pi12878,hd])
  have pi13303 : primeCount 13303 = 1579 := by
    have hd : countDiff 13071 232 = 23 := by decide +kernel
    exact (count_add 13071 232 (by decide)).trans (by rw [pi13071,hd])
  have pi13526 : primeCount 13526 = 1602 := by
    have hd : countDiff 13303 223 = 23 := by decide +kernel
    exact (count_add 13303 223 (by decide)).trans (by rw [pi13303,hd])
  have pi13749 : primeCount 13749 = 1625 := by
    have hd : countDiff 13526 223 = 23 := by decide +kernel
    exact (count_add 13526 223 (by decide)).trans (by rw [pi13526,hd])
  have pi13972 : primeCount 13972 = 1650 := by
    have hd : countDiff 13749 223 = 25 := by decide +kernel
    exact (count_add 13749 223 (by decide)).trans (by rw [pi13749,hd])
  have pi14215 : primeCount 14215 = 1671 := by
    have hd : countDiff 13972 243 = 21 := by decide +kernel
    exact (count_add 13972 243 (by decide)).trans (by rw [pi13972,hd])
  have pi14421 : primeCount 14421 = 1690 := by
    have hd : countDiff 14215 206 = 19 := by decide +kernel
    exact (count_add 14215 206 (by decide)).trans (by rw [pi14215,hd])
  have pi14607 : primeCount 14607 = 1710 := by
    have hd : countDiff 14421 186 = 20 := by decide +kernel
    exact (count_add 14421 186 (by decide)).trans (by rw [pi14421,hd])
  have pi14802 : primeCount 14802 = 1734 := by
    have hd : countDiff 14607 195 = 24 := by decide +kernel
    exact (count_add 14607 195 (by decide)).trans (by rw [pi14607,hd])
  have pi15036 : primeCount 15036 = 1757 := by
    have hd : countDiff 14802 234 = 23 := by decide +kernel
    exact (count_add 14802 234 (by decide)).trans (by rw [pi14802,hd])
  have pi15262 : primeCount 15262 = 1780 := by
    have hd : countDiff 15036 226 = 23 := by decide +kernel
    exact (count_add 15036 226 (by decide)).trans (by rw [pi15036,hd])
  have n9205 : Cert 9205 74202 74205 91275 := certify 9205 91275020890000000000000 91275020980000000000000 22112920590000000000000 22112920690000000000000 74202 74205 91275 (by decide +kernel)
  have n9354 : Cert 9354 75246 75249 91435 := certify 9354 91435593340000000000000 91435593430000000000000 22130497290000000000000 22130497390000000000000 75246 75249 91435 (by decide +kernel)
  have n9513 : Cert 9513 76358 76361 91604 := certify 9513 91604145590000000000000 91604145680000000000000 22148914310000000000000 22148914410000000000000 76358 76361 91604 (by decide +kernel)
  have n9700 : Cert 9700 77663 77666 91798 := certify 9700 91798811600000000000000 91798811690000000000000 22170142550000000000000 22170142640000000000000 77663 77666 91798 (by decide +kernel)
  have n9878 : Cert 9878 78903 78906 91980 := certify 9878 91980653370000000000000 91980653460000000000000 22189931680000000000000 22189931780000000000000 78903 78906 91980 (by decide +kernel)
  have n10075 : Cert 10075 80272 80275 92178 := certify 10075 92178123820000000000000 92178123910000000000000 22211377360000000000000 22211377460000000000000 80272 80275 92178 (by decide +kernel)
  have n10245 : Cert 10245 81451 81454 92345 := certify 10245 92345450560000000000000 92345450650000000000000 22229513450000000000000 22229513550000000000000 81451 81454 92345 (by decide +kernel)
  have n10424 : Cert 10424 82691 82694 92518 := certify 10424 92518661140000000000000 92518661230000000000000 22248252690000000000000 22248252790000000000000 82691 82694 92518 (by decide +kernel)
  have n10604 : Cert 10604 83935 83938 92689 := certify 10604 92689865630000000000000 92689865720000000000000 22266740450000000000000 22266740550000000000000 83935 83938 92689 (by decide +kernel)
  have n10784 : Cert 10784 85177 85180 92858 := certify 10784 92858188290000000000000 92858188380000000000000 22284883750000000000000 22284883850000000000000 85177 85180 92858 (by decide +kernel)
  have n10973 : Cert 10973 86478 86481 93031 := certify 10973 93031929840000000000000 93031929930000000000000 22303576680000000000000 22303576780000000000000 86478 86481 93031 (by decide +kernel)
  have n11154 : Cert 11154 87722 87725 93195 := certify 11154 93195534520000000000000 93195534610000000000000 22321147100000000000000 22321147200000000000000 87722 87725 93195 (by decide +kernel)
  have n11326 : Cert 11326 88902 88905 93348 := certify 11326 93348562420000000000000 93348562510000000000000 22337553720000000000000 22337553820000000000000 88902 88905 93348 (by decide +kernel)
  have n11506 : Cert 11506 90135 90138 93506 := certify 11506 93506239130000000000000 93506239220000000000000 22354430650000000000000 22354430750000000000000 90135 90138 93506 (by decide +kernel)
  have n11688 : Cert 11688 91380 91383 93663 := certify 11688 93663179490000000000000 93663179580000000000000 22371200530000000000000 22371200630000000000000 91380 91383 93663 (by decide +kernel)
  have n11823 : Cert 11823 92302 92305 93778 := certify 11823 93778020610000000000000 93778020700000000000000 22383454090000000000000 22383454190000000000000 92302 92305 93778 (by decide +kernel)
  have n11966 : Cert 11966 93277 93280 93898 := certify 11966 93898245690000000000000 93898245780000000000000 22396266060000000000000 22396266160000000000000 93277 93280 93898 (by decide +kernel)
  have n12129 : Cert 12129 94387 94390 94033 := certify 12129 94033545540000000000000 94033545630000000000000 22410664890000000000000 22410664990000000000000 94387 94390 94033 (by decide +kernel)
  have n12301 : Cert 12301 95557 95560 94174 := certify 12301 94174358340000000000000 94174358430000000000000 22425628430000000000000 22425628530000000000000 95557 95560 94174 (by decide +kernel)
  have n12483 : Cert 12483 96793 96796 94321 := certify 12483 94321229930000000000000 94321230020000000000000 22441211990000000000000 22441212090000000000000 96793 96796 94321 (by decide +kernel)
  have n12657 : Cert 12657 97973 97976 94459 := certify 12657 94459656960000000000000 94459657050000000000000 22455877350000000000000 22455877450000000000000 97973 97976 94459 (by decide +kernel)
  have n12878 : Cert 12878 99469 99472 94632 := certify 12878 94632757040000000000000 94632757130000000000000 22474185880000000000000 22474185970000000000000 99469 99472 94632 (by decide +kernel)
  have n13071 : Cert 13071 100773 100776 94781 := certify 13071 94781513100000000000000 94781513190000000000000 22489892830000000000000 22489892930000000000000 100773 100776 94781 (by decide +kernel)
  have n13303 : Cert 13303 102338 102341 94957 := certify 13303 94957448480000000000000 94957448570000000000000 22508437830000000000000 22508437930000000000000 102338 102341 94957 (by decide +kernel)
  have n13526 : Cert 13526 103840 103843 95123 := certify 13526 95123690340000000000000 95123690430000000000000 22525929510000000000000 22525929610000000000000 103840 103843 95123 (by decide +kernel)
  have n13749 : Cert 13749 105339 105342 95287 := certify 13749 95287213690000000000000 95287213780000000000000 22543105350000000000000 22543105450000000000000 105339 105342 95287 (by decide +kernel)
  have n13972 : Cert 13972 106835 106838 95448 := certify 13972 95448106010000000000000 95448106100000000000000 22559976100000000000000 22559976200000000000000 106835 106838 95448 (by decide +kernel)
  have n14215 : Cert 14215 108463 108466 95620 := certify 14215 95620530200000000000000 95620530290000000000000 22578024510000000000000 22578024600000000000000 108463 108466 95620 (by decide +kernel)
  have n14421 : Cert 14421 109841 109844 95764 := certify 14421 95764407520000000000000 95764407610000000000000 22593059890000000000000 22593059990000000000000 109841 109844 95764 (by decide +kernel)
  have n14607 : Cert 14607 111083 111086 95892 := certify 14607 95892561400000000000000 95892561490000000000000 22606433150000000000000 22606433250000000000000 111083 111086 95892 (by decide +kernel)
  have n14802 : Cert 14802 112384 112387 96025 := certify 14802 96025175810000000000000 96025175900000000000000 22620253080000000000000 22620253180000000000000 112384 112387 96025 (by decide +kernel)
  have n15036 : Cert 15036 113942 113945 96182 := certify 15036 96182026000000000000000 96182026090000000000000 22636574030000000000000 22636574130000000000000 113942 113945 96182 (by decide +kernel)
  have n15262 : Cert 15262 115445 115448 96331 := certify 15262 96331213530000000000000 96331213620000000000000 22652072970000000000000 22652073070000000000000 115445 115448 96331 (by decide +kernel)
  have c9205 : Closed constant 9205 9354 := cell 9205 9354 74202 74205 91275 75246 75249 91435 1141 1158 2229 9594 n9205 n9354 pi9205 pi9354 (by decide)
  have c9354 : Closed constant 9354 9513 := cell 9354 9513 75246 75249 91435 76358 76361 91604 1158 1178 2250 9671 n9354 n9513 pi9354 pi9513 (by decide)
  have c9513 : Closed constant 9513 9700 := cell 9513 9700 76358 76361 91604 77663 77666 91798 1178 1197 2274 9753 n9513 n9700 pi9513 pi9700 (by decide)
  have c9700 : Closed constant 9700 9878 := cell 9700 9878 77663 77666 91798 78903 78906 91980 1197 1218 2301 9848 n9700 n9878 pi9700 pi9878 (by decide)
  have c9878 : Closed constant 9878 10075 := cell 9878 10075 78903 78906 91980 80272 80275 92178 1218 1236 2326 9938 n9878 n10075 pi9878 pi10075 (by decide)
  have c10075 : Closed constant 10075 10245 := cell 10075 10245 80272 80275 92178 81451 81454 92345 1236 1255 2355 10037 n10075 n10245 pi10075 pi10245 (by decide)
  have c10245 : Closed constant 10245 10424 := cell 10245 10424 81451 81454 92345 82691 82694 92518 1255 1274 2379 10121 n10245 n10424 pi10245 pi10424 (by decide)
  have c10424 : Closed constant 10424 10604 := cell 10424 10604 82691 82694 92518 83935 83938 92689 1274 1293 2404 10209 n10424 n10604 pi10424 pi10604 (by decide)
  have c10604 : Closed constant 10604 10784 := cell 10604 10784 83935 83938 92689 85177 85180 92858 1293 1313 2429 10297 n10604 n10784 pi10604 pi10784 (by decide)
  have c10784 : Closed constant 10784 10973 := cell 10784 10973 85177 85180 92858 86478 86481 93031 1313 1332 2454 10384 n10784 n10973 pi10784 pi10973 (by decide)
  have c10973 : Closed constant 10973 11154 := cell 10973 11154 86478 86481 93031 87722 87725 93195 1332 1350 2480 10475 n10973 n11154 pi10973 pi11154 (by decide)
  have c11154 : Closed constant 11154 11326 := cell 11154 11326 87722 87725 93195 88902 88905 93348 1350 1369 2505 10561 n11154 n11326 pi11154 pi11326 (by decide)
  have c11326 : Closed constant 11326 11506 := cell 11326 11506 88902 88905 93348 90135 90138 93506 1369 1388 2528 10642 n11326 n11506 pi11326 pi11506 (by decide)
  have c11506 : Closed constant 11506 11688 := cell 11506 11688 90135 90138 93506 91380 91383 93663 1388 1402 2552 10726 n11506 n11688 pi11506 pi11688 (by decide)
  have c11688 : Closed constant 11688 11823 := cell 11688 11823 91380 91383 93663 92302 92305 93778 1402 1417 2577 10811 n11688 n11823 pi11688 pi11823 (by decide)
  have c11823 : Closed constant 11823 11966 := cell 11823 11966 92302 92305 93778 93277 93280 93898 1417 1434 2595 10873 n11823 n11966 pi11823 pi11966 (by decide)
  have c11966 : Closed constant 11966 12129 := cell 11966 12129 93277 93280 93898 94387 94390 94033 1434 1452 2614 10938 n11966 n12129 pi11966 pi12129 (by decide)
  have c12129 : Closed constant 12129 12301 := cell 12129 12301 94387 94390 94033 95557 95560 94174 1452 1471 2636 11013 n12129 n12301 pi12129 pi12301 (by decide)
  have c12301 : Closed constant 12301 12483 := cell 12301 12483 95557 95560 94174 96793 96796 94321 1471 1489 2658 11090 n12301 n12483 pi12301 pi12483 (by decide)
  have c12483 : Closed constant 12483 12657 := cell 12483 12657 96793 96796 94321 97973 97976 94459 1489 1512 2682 11172 n12483 n12657 pi12483 pi12657 (by decide)
  have c12657 : Closed constant 12657 12878 := cell 12657 12878 97973 97976 94459 99469 99472 94632 1512 1532 2704 11250 n12657 n12878 pi12657 pi12878 (by decide)
  have c12878 : Closed constant 12878 13071 := cell 12878 13071 99469 99472 94632 100773 100776 94781 1532 1556 2733 11348 n12878 n13071 pi12878 pi13071 (by decide)
  have c13071 : Closed constant 13071 13303 := cell 13071 13303 100773 100776 94781 102338 102341 94957 1556 1579 2758 11432 n13071 n13303 pi13071 pi13303 (by decide)
  have c13303 : Closed constant 13303 13526 := cell 13303 13526 102338 102341 94957 103840 103843 95123 1579 1602 2787 11533 n13303 n13526 pi13303 pi13526 (by decide)
  have c13526 : Closed constant 13526 13749 := cell 13526 13749 103840 103843 95123 105339 105342 95287 1602 1625 2815 11630 n13526 n13749 pi13526 pi13749 (by decide)
  have c13749 : Closed constant 13749 13972 := cell 13749 13972 105339 105342 95287 106835 106838 95448 1625 1650 2843 11725 n13749 n13972 pi13749 pi13972 (by decide)
  have c13972 : Closed constant 13972 14215 := cell 13972 14215 106835 106838 95448 108463 108466 95620 1650 1671 2871 11820 n13972 n14215 pi13972 pi14215 (by decide)
  have c14215 : Closed constant 14215 14421 := cell 14215 14421 108463 108466 95620 109841 109844 95764 1671 1690 2901 11922 n14215 n14421 pi14215 pi14421 (by decide)
  have c14421 : Closed constant 14421 14607 := cell 14421 14607 109841 109844 95764 111083 111086 95892 1690 1710 2927 12008 n14421 n14607 pi14421 pi14607 (by decide)
  have c14607 : Closed constant 14607 14802 := cell 14607 14802 111083 111086 95892 112384 112387 96025 1710 1734 2949 12085 n14607 n14802 pi14607 pi14802 (by decide)
  have c14802 : Closed constant 14802 15036 := cell 14802 15036 112384 112387 96025 113942 113945 96182 1734 1757 2973 12166 n14802 n15036 pi14802 pi15036 (by decide)
  have c15036 : Closed constant 15036 15262 := cell 15036 15262 113942 113945 96182 115445 115448 96331 1757 1780 3002 12262 n15036 n15262 pi15036 pi15262 (by decide)
  exact ⟨pi15262,(SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join c9205 c9354) (SchoenfeldBridge.join c9513 c9700)) (SchoenfeldBridge.join (SchoenfeldBridge.join c9878 c10075) (SchoenfeldBridge.join c10245 c10424))) (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join c10604 c10784) (SchoenfeldBridge.join c10973 c11154)) (SchoenfeldBridge.join (SchoenfeldBridge.join c11326 c11506) (SchoenfeldBridge.join c11688 c11823)))) (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join c11966 c12129) (SchoenfeldBridge.join c12301 c12483)) (SchoenfeldBridge.join (SchoenfeldBridge.join c12657 c12878) (SchoenfeldBridge.join c13071 c13303))) (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join c13526 c13749) (SchoenfeldBridge.join c13972 c14215)) (SchoenfeldBridge.join (SchoenfeldBridge.join c14421 c14607) (SchoenfeldBridge.join c14802 c15036)))))⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem step15262 : Step 15262 25127 1780 2774 := by
  intro pi15262
  have pi15488 : primeCount 15488 = 1808 := by
    have hd : countDiff 15262 226 = 28 := by decide +kernel
    exact (count_add 15262 226 (by decide)).trans (by rw [pi15262,hd])
  have pi15762 : primeCount 15762 = 1838 := by
    have hd : countDiff 15488 274 = 30 := by decide +kernel
    exact (count_add 15488 274 (by decide)).trans (by rw [pi15488,hd])
  have pi16057 : primeCount 16057 = 1866 := by
    have hd : countDiff 15762 295 = 28 := by decide +kernel
    exact (count_add 15762 295 (by decide)).trans (by rw [pi15762,hd])
  have pi16334 : primeCount 16334 = 1894 := by
    have hd : countDiff 16057 277 = 28 := by decide +kernel
    exact (count_add 16057 277 (by decide)).trans (by rw [pi16057,hd])
  have pi16611 : primeCount 16611 = 1921 := by
    have hd : countDiff 16334 277 = 27 := by decide +kernel
    exact (count_add 16334 277 (by decide)).trans (by rw [pi16334,hd])
  have pi16878 : primeCount 16878 = 1945 := by
    have hd : countDiff 16611 267 = 24 := by decide +kernel
    exact (count_add 16611 267 (by decide)).trans (by rw [pi16611,hd])
  have pi17117 : primeCount 17117 = 1973 := by
    have hd : countDiff 16878 239 = 28 := by decide +kernel
    exact (count_add 16878 239 (by decide)).trans (by rw [pi16878,hd])
  have pi17394 : primeCount 17394 = 2001 := by
    have hd : countDiff 17117 277 = 28 := by decide +kernel
    exact (count_add 17117 277 (by decide)).trans (by rw [pi17117,hd])
  have pi17672 : primeCount 17672 = 2030 := by
    have hd : countDiff 17394 278 = 29 := by decide +kernel
    exact (count_add 17394 278 (by decide)).trans (by rw [pi17394,hd])
  have pi17961 : primeCount 17961 = 2059 := by
    have hd : countDiff 17672 289 = 29 := by decide +kernel
    exact (count_add 17672 289 (by decide)).trans (by rw [pi17672,hd])
  have pi18250 : primeCount 18250 = 2090 := by
    have hd : countDiff 17961 289 = 31 := by decide +kernel
    exact (count_add 17961 289 (by decide)).trans (by rw [pi17961,hd])
  have pi18560 : primeCount 18560 = 2125 := by
    have hd : countDiff 18250 310 = 35 := by decide +kernel
    exact (count_add 18250 310 (by decide)).trans (by rw [pi18250,hd])
  have pi18909 : primeCount 18909 = 2150 := by
    have hd : countDiff 18560 349 = 25 := by decide +kernel
    exact (count_add 18560 349 (by decide)).trans (by rw [pi18560,hd])
  have pi19162 : primeCount 19162 = 2173 := by
    have hd : countDiff 18909 253 = 23 := by decide +kernel
    exact (count_add 18909 253 (by decide)).trans (by rw [pi18909,hd])
  have pi19393 : primeCount 19393 = 2196 := by
    have hd : countDiff 19162 231 = 23 := by decide +kernel
    exact (count_add 19162 231 (by decide)).trans (by rw [pi19162,hd])
  have pi19624 : primeCount 19624 = 2225 := by
    have hd : countDiff 19393 231 = 29 := by decide +kernel
    exact (count_add 19393 231 (by decide)).trans (by rw [pi19393,hd])
  have pi19915 : primeCount 19915 = 2251 := by
    have hd : countDiff 19624 291 = 26 := by decide +kernel
    exact (count_add 19624 291 (by decide)).trans (by rw [pi19624,hd])
  have pi20177 : primeCount 20177 = 2283 := by
    have hd : countDiff 19915 262 = 32 := by decide +kernel
    exact (count_add 19915 262 (by decide)).trans (by rw [pi19915,hd])
  have pi20499 : primeCount 20499 = 2313 := by
    have hd : countDiff 20177 322 = 30 := by decide +kernel
    exact (count_add 20177 322 (by decide)).trans (by rw [pi20177,hd])
  have pi20802 : primeCount 20802 = 2342 := by
    have hd : countDiff 20499 303 = 29 := by decide +kernel
    exact (count_add 20499 303 (by decide)).trans (by rw [pi20499,hd])
  have pi21096 : primeCount 21096 = 2371 := by
    have hd : countDiff 20802 294 = 29 := by decide +kernel
    exact (count_add 20802 294 (by decide)).trans (by rw [pi20802,hd])
  have pi21390 : primeCount 21390 = 2400 := by
    have hd : countDiff 21096 294 = 29 := by decide +kernel
    exact (count_add 21096 294 (by decide)).trans (by rw [pi21096,hd])
  have pi21684 : primeCount 21684 = 2434 := by
    have hd : countDiff 21390 294 = 34 := by decide +kernel
    exact (count_add 21390 294 (by decide)).trans (by rw [pi21390,hd])
  have pi22028 : primeCount 22028 = 2467 := by
    have hd : countDiff 21684 344 = 33 := by decide +kernel
    exact (count_add 21684 344 (by decide)).trans (by rw [pi21684,hd])
  have pi22364 : primeCount 22364 = 2502 := by
    have hd : countDiff 22028 336 = 35 := by decide +kernel
    exact (count_add 22028 336 (by decide)).trans (by rw [pi22028,hd])
  have pi22720 : primeCount 22720 = 2538 := by
    have hd : countDiff 22364 356 = 36 := by decide +kernel
    exact (count_add 22364 356 (by decide)).trans (by rw [pi22364,hd])
  have pi23087 : primeCount 23087 = 2579 := by
    have hd : countDiff 22720 367 = 41 := by decide +kernel
    exact (count_add 22720 367 (by decide)).trans (by rw [pi22720,hd])
  have pi23505 : primeCount 23505 = 2613 := by
    have hd : countDiff 23087 418 = 34 := by decide +kernel
    exact (count_add 23087 418 (by decide)).trans (by rw [pi23087,hd])
  have pi23854 : primeCount 23854 = 2652 := by
    have hd : countDiff 23505 349 = 39 := by decide +kernel
    exact (count_add 23505 349 (by decide)).trans (by rw [pi23505,hd])
  have pi24253 : primeCount 24253 = 2699 := by
    have hd : countDiff 23854 399 = 47 := by decide +kernel
    exact (count_add 23854 399 (by decide)).trans (by rw [pi23854,hd])
  have pi24735 : primeCount 24735 = 2737 := by
    have hd : countDiff 24253 482 = 38 := by decide +kernel
    exact (count_add 24253 482 (by decide)).trans (by rw [pi24253,hd])
  have pi25127 : primeCount 25127 = 2774 := by
    have hd : countDiff 24735 392 = 37 := by decide +kernel
    exact (count_add 24735 392 (by decide)).trans (by rw [pi24735,hd])
  have n15262 : Cert 15262 115445 115448 96331 := certify 15262 96331213530000000000000 96331213620000000000000 22652072970000000000000 22652073070000000000000 115445 115448 96331 (by decide +kernel)
  have n15488 : Cert 15488 116945 116948 96478 := certify 15488 96478208050000000000000 96478208140000000000000 22667320620000000000000 22667320720000000000000 116945 116948 96478 (by decide +kernel)
  have n15762 : Cert 15762 118761 118764 96653 := certify 15762 96653572540000000000000 96653572630000000000000 22685480710000000000000 22685480810000000000000 118761 118764 96653 (by decide +kernel)
  have n16057 : Cert 16057 120712 120715 96839 := certify 16057 96839001660000000000000 96839001750000000000000 22704647250000000000000 22704647350000000000000 120712 120715 96839 (by decide +kernel)
  have n16334 : Cert 16334 122542 122545 97010 := certify 16334 97010040990000000000000 97010041080000000000000 22722293910000000000000 22722294010000000000000 122542 122545 97010 (by decide +kernel)
  have n16611 : Cert 16611 124367 124370 97178 := certify 16611 97178204010000000000000 97178204100000000000000 22739613500000000000000 22739613600000000000000 124367 124370 97178 (by decide +kernel)
  have n16878 : Cert 16878 126124 126127 97337 := certify 16878 97337662730000000000000 97337662820000000000000 22756008950000000000000 22756009050000000000000 126124 126127 97337 (by decide +kernel)
  have n17117 : Cert 17117 127695 127698 97478 := certify 17117 97478273960000000000000 97478274050000000000000 22770444240000000000000 22770444340000000000000 127695 127698 97478 (by decide +kernel)
  have n17394 : Cert 17394 129512 129515 97638 := certify 17394 97638805940000000000000 97638806030000000000000 22786899190000000000000 22786899290000000000000 129512 129515 97638 (by decide +kernel)
  have n17672 : Cert 17672 131333 131336 97797 := certify 17672 97797367410000000000000 97797367500000000000000 22803125610000000000000 22803125710000000000000 131333 131336 97797 (by decide +kernel)
  have n17961 : Cert 17961 133222 133225 97959 := certify 17961 97959580150000000000000 97959580240000000000000 22819698490000000000000 22819698590000000000000 133222 133225 97959 (by decide +kernel)
  have n18250 : Cert 18250 135109 135112 98119 := certify 18250 98119203550000000000000 98119203640000000000000 22835980050000000000000 22835980150000000000000 135109 135112 98119 (by decide +kernel)
  have n18560 : Cert 18560 137129 137132 98287 := certify 18560 98287640020000000000000 98287640110000000000000 22853131840000000000000 22853131940000000000000 137129 137132 98287 (by decide +kernel)
  have n18909 : Cert 18909 139399 139402 98473 := certify 18909 98473932740000000000000 98473932830000000000000 22872067730000000000000 22872067830000000000000 139399 139402 98473 (by decide +kernel)
  have n19162 : Cert 19162 141043 141046 98606 := certify 19162 98606844260000000000000 98606844350000000000000 22885555760000000000000 22885555860000000000000 141043 141046 98606 (by decide +kernel)
  have n19393 : Cert 19393 142541 142544 98726 := certify 19393 98726674510000000000000 98726674600000000000000 22897700710000000000000 22897700810000000000000 142541 142544 98726 (by decide +kernel)
  have n19624 : Cert 19624 144038 144041 98845 := certify 19624 98845085810000000000000 98845085900000000000000 22909687370000000000000 22909687470000000000000 144038 144041 98845 (by decide +kernel)
  have n19915 : Cert 19915 145920 145923 98992 := certify 19915 98992284910000000000000 98992285000000000000000 22924568190000000000000 22924568290000000000000 145920 145923 98992 (by decide +kernel)
  have n20177 : Cert 20177 147613 147616 99122 := certify 20177 99122986160000000000000 99122986250000000000000 22937762660000000000000 22937762760000000000000 147613 147616 99122 (by decide +kernel)
  have n20499 : Cert 20499 149690 149693 99281 := certify 20499 99281313790000000000000 99281313880000000000000 22953722760000000000000 22953722860000000000000 149690 149693 99281 (by decide +kernel)
  have n20802 : Cert 20802 151642 151645 99428 := certify 20802 99428044100000000000000 99428044190000000000000 22968491100000000000000 22968491200000000000000 151642 151645 99428 (by decide +kernel)
  have n21096 : Cert 21096 153533 153536 99568 := certify 21096 99568387240000000000000 99568387330000000000000 22982596200000000000000 22982596290000000000000 153533 153536 99568 (by decide +kernel)
  have n21390 : Cert 21390 155422 155425 99706 := certify 21390 99706787980000000000000 99706788070000000000000 22996486610000000000000 22996486710000000000000 155422 155425 99706 (by decide +kernel)
  have n21684 : Cert 21684 157308 157311 99843 := certify 21684 99843299360000000000000 99843299450000000000000 23010168530000000000000 23010168630000000000000 157308 157311 99843 (by decide +kernel)
  have n22028 : Cert 22028 159511 159514 100000 := certify 22028 100000696460000000000000 100000696550000000000000 23025920530000000000000 23025920630000000000000 159511 159514 100000 (by decide +kernel)
  have n22364 : Cert 22364 161660 161663 100152 := certify 22364 100152077980000000000000 100152078070000000000000 23041047130000000000000 23041047230000000000000 161660 161663 100152 (by decide +kernel)
  have n22720 : Cert 22720 163933 163936 100310 := certify 22720 100310008680000000000000 100310008770000000000000 23056803800000000000000 23056803900000000000000 163933 163936 100310 (by decide +kernel)
  have n23087 : Cert 23087 166273 166276 100470 := certify 23087 100470249630000000000000 100470249720000000000000 23072765630000000000000 23072765720000000000000 166273 166276 100470 (by decide +kernel)
  have n23505 : Cert 23505 168933 168936 100649 := certify 23505 100649684390000000000000 100649684480000000000000 23090609190000000000000 23090609290000000000000 168933 168936 100649 (by decide +kernel)
  have n23854 : Cert 23854 171150 171153 100797 := certify 23854 100797071930000000000000 100797072020000000000000 23105242090000000000000 23105242190000000000000 171150 171153 100797 (by decide +kernel)
  have n24253 : Cert 24253 173682 173685 100962 := certify 24253 100962955960000000000000 100962956050000000000000 23121685790000000000000 23121685890000000000000 173682 173685 100962 (by decide +kernel)
  have n24735 : Cert 24735 176734 176737 101159 := certify 24735 101159745190000000000000 101159745280000000000000 23141158050000000000000 23141158150000000000000 176734 176737 101159 (by decide +kernel)
  have n25127 : Cert 25127 179212 179215 101316 := certify 25127 101316982400000000000000 101316982490000000000000 23156689440000000000000 23156689540000000000000 179212 179215 101316 (by decide +kernel)
  have c15262 : Closed constant 15262 15488 := cell 15262 15488 115445 115448 96331 116945 116948 96478 1780 1808 3029 12353 n15262 n15488 pi15262 pi15488 (by decide)
  have c15488 : Closed constant 15488 15762 := cell 15488 15762 116945 116948 96478 118761 118764 96653 1808 1838 3056 12445 n15488 n15762 pi15488 pi15762 (by decide)
  have c15762 : Closed constant 15762 16057 := cell 15762 16057 118761 118764 96653 120712 120715 96839 1838 1866 3088 12554 n15762 n16057 pi15762 pi16057 (by decide)
  have c16057 : Closed constant 16057 16334 := cell 16057 16334 120712 120715 96839 122542 122545 97010 1866 1894 3123 12671 n16057 n16334 pi16057 pi16334 (by decide)
  have c16334 : Closed constant 16334 16611 := cell 16334 16611 122542 122545 97010 124367 124370 97178 1894 1921 3155 12780 n16334 n16611 pi16334 pi16611 (by decide)
  have c16611 : Closed constant 16611 16878 := cell 16611 16878 124367 124370 97178 126124 126127 97337 1921 1945 3188 12888 n16611 n16878 pi16611 pi16878 (by decide)
  have c16878 : Closed constant 16878 17117 := cell 16878 17117 126124 126127 97337 127695 127698 97478 1945 1973 3218 12991 n16878 n17117 pi16878 pi17117 (by decide)
  have c17117 : Closed constant 17117 17394 := cell 17117 17394 127695 127698 97478 129512 129515 97638 1973 2001 3246 13083 n17117 n17394 pi17117 pi17394 (by decide)
  have c17394 : Closed constant 17394 17672 := cell 17394 17672 129512 129515 97638 131333 131336 97797 2001 2030 3277 13188 n17394 n17672 pi17394 pi17672 (by decide)
  have c17672 : Closed constant 17672 17961 := cell 17672 17961 131333 131336 97797 133222 133225 97959 2030 2059 3309 13293 n17672 n17961 pi17672 pi17961 (by decide)
  have c17961 : Closed constant 17961 18250 := cell 17961 18250 133222 133225 97959 135109 135112 98119 2059 2090 3341 13401 n17961 n18250 pi17961 pi18250 (by decide)
  have c18250 : Closed constant 18250 18560 := cell 18250 18560 135109 135112 98119 137129 137132 98287 2090 2125 3373 13509 n18250 n18560 pi18250 pi18560 (by decide)
  have c18560 : Closed constant 18560 18909 := cell 18560 18909 137129 137132 98287 139399 139402 98473 2125 2150 3408 13623 n18560 n18909 pi18560 pi18909 (by decide)
  have c18909 : Closed constant 18909 19162 := cell 18909 19162 139399 139402 98473 141043 141046 98606 2150 2173 3446 13750 n18909 n19162 pi18909 pi19162 (by decide)
  have c19162 : Closed constant 19162 19393 := cell 19162 19393 141043 141046 98606 142541 142544 98726 2173 2196 3474 13842 n19162 n19393 pi19162 pi19393 (by decide)
  have c19393 : Closed constant 19393 19624 := cell 19393 19624 142541 142544 98726 144038 144041 98845 2196 2225 3499 13925 n19393 n19624 pi19393 pi19624 (by decide)
  have c19624 : Closed constant 19624 19915 := cell 19624 19915 144038 144041 98845 145920 145923 98992 2225 2251 3524 14008 n19624 n19915 pi19624 pi19915 (by decide)
  have c19915 : Closed constant 19915 20177 := cell 19915 20177 145920 145923 98992 147613 147616 99122 2251 2283 3555 14112 n19915 n20177 pi19915 pi20177 (by decide)
  have c20177 : Closed constant 20177 20499 := cell 20177 20499 147613 147616 99122 149690 149693 99281 2283 2313 3583 14204 n20177 n20499 pi20177 pi20499 (by decide)
  have c20499 : Closed constant 20499 20802 := cell 20499 20802 149690 149693 99281 151642 151645 99428 2313 2342 3618 14317 n20499 n20802 pi20499 pi20802 (by decide)
  have c20802 : Closed constant 20802 21096 := cell 20802 21096 151642 151645 99428 153533 153536 99568 2342 2371 3650 14422 n20802 n21096 pi20802 pi21096 (by decide)
  have c21096 : Closed constant 21096 21390 := cell 21096 21390 153533 153536 99568 155422 155425 99706 2371 2400 3681 14524 n21096 n21390 pi21096 pi21390 (by decide)
  have c21390 : Closed constant 21390 21684 := cell 21390 21684 155422 155425 99706 157308 157311 99843 2400 2434 3711 14625 n21390 n21684 pi21390 pi21684 (by decide)
  have c21684 : Closed constant 21684 22028 := cell 21684 22028 157308 157311 99843 159511 159514 100000 2434 2467 3742 14725 n21684 n22028 pi21684 pi22028 (by decide)
  have c22028 : Closed constant 22028 22364 := cell 22028 22364 159511 159514 100000 161660 161663 100152 2467 2502 3777 14841 n22028 n22364 pi22028 pi22364 (by decide)
  have c22364 : Closed constant 22364 22720 := cell 22364 22720 161660 161663 100152 163933 163936 100310 2502 2538 3812 14954 n22364 n22720 pi22364 pi22720 (by decide)
  have c22720 : Closed constant 22720 23087 := cell 22720 23087 163933 163936 100310 166273 166276 100470 2538 2579 3848 15073 n22720 n23087 pi22720 pi23087 (by decide)
  have c23087 : Closed constant 23087 23505 := cell 23087 23505 166273 166276 100470 168933 168936 100649 2579 2613 3885 15194 n23087 n23505 pi23087 pi23505 (by decide)
  have c23505 : Closed constant 23505 23854 := cell 23505 23854 168933 168936 100649 171150 171153 100797 2613 2652 3927 15331 n23505 n23854 pi23505 pi23854 (by decide)
  have c23854 : Closed constant 23854 24253 := cell 23854 24253 171150 171153 100797 173682 173685 100962 2652 2699 3962 15444 n23854 n24253 pi23854 pi24253 (by decide)
  have c24253 : Closed constant 24253 24735 := cell 24253 24735 173682 173685 100962 176734 176737 101159 2699 2737 4002 15573 n24253 n24735 pi24253 pi24735 (by decide)
  have c24735 : Closed constant 24735 25127 := cell 24735 25127 176734 176737 101159 179212 179215 101316 2737 2774 4049 15727 n24735 n25127 pi24735 pi25127 (by decide)
  exact ⟨pi25127,(SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join c15262 c15488) (SchoenfeldBridge.join c15762 c16057)) (SchoenfeldBridge.join (SchoenfeldBridge.join c16334 c16611) (SchoenfeldBridge.join c16878 c17117))) (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join c17394 c17672) (SchoenfeldBridge.join c17961 c18250)) (SchoenfeldBridge.join (SchoenfeldBridge.join c18560 c18909) (SchoenfeldBridge.join c19162 c19393)))) (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join c19624 c19915) (SchoenfeldBridge.join c20177 c20499)) (SchoenfeldBridge.join (SchoenfeldBridge.join c20802 c21096) (SchoenfeldBridge.join c21390 c21684))) (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join c22028 c22364) (SchoenfeldBridge.join c22720 c23087)) (SchoenfeldBridge.join (SchoenfeldBridge.join c23505 c23854) (SchoenfeldBridge.join c24253 c24735)))))⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem step25127 : Step 25127 40005 2774 4203 := by
  intro pi25127
  have pi25508 : primeCount 25508 = 2810 := by
    have hd : countDiff 25127 381 = 36 := by decide +kernel
    exact (count_add 25127 381 (by decide)).trans (by rw [pi25127,hd])
  have pi25879 : primeCount 25879 = 2847 := by
    have hd : countDiff 25508 371 = 37 := by decide +kernel
    exact (count_add 25508 371 (by decide)).trans (by rw [pi25508,hd])
  have pi26261 : primeCount 26261 = 2886 := by
    have hd : countDiff 25879 382 = 39 := by decide +kernel
    exact (count_add 25879 382 (by decide)).trans (by rw [pi25879,hd])
  have pi26664 : primeCount 26664 = 2922 := by
    have hd : countDiff 26261 403 = 36 := by decide +kernel
    exact (count_add 26261 403 (by decide)).trans (by rw [pi26261,hd])
  have pi27038 : primeCount 27038 = 2964 := by
    have hd : countDiff 26664 374 = 42 := by decide +kernel
    exact (count_add 26664 374 (by decide)).trans (by rw [pi26664,hd])
  have pi27472 : primeCount 27472 = 3001 := by
    have hd : countDiff 27038 434 = 37 := by decide +kernel
    exact (count_add 27038 434 (by decide)).trans (by rw [pi27038,hd])
  have pi27857 : primeCount 27857 = 3042 := by
    have hd : countDiff 27472 385 = 41 := by decide +kernel
    exact (count_add 27472 385 (by decide)).trans (by rw [pi27472,hd])
  have pi28283 : primeCount 28283 = 3080 := by
    have hd : countDiff 27857 426 = 38 := by decide +kernel
    exact (count_add 27857 426 (by decide)).trans (by rw [pi27857,hd])
  have pi28679 : primeCount 28679 = 3124 := by
    have hd : countDiff 28283 396 = 44 := by decide +kernel
    exact (count_add 28283 396 (by decide)).trans (by rw [pi28283,hd])
  have pi29137 : primeCount 29137 = 3167 := by
    have hd : countDiff 28679 458 = 43 := by decide +kernel
    exact (count_add 28679 458 (by decide)).trans (by rw [pi28679,hd])
  have pi29586 : primeCount 29586 = 3211 := by
    have hd : countDiff 29137 449 = 44 := by decide +kernel
    exact (count_add 29137 449 (by decide)).trans (by rw [pi29137,hd])
  have pi30046 : primeCount 30046 = 3248 := by
    have hd : countDiff 29586 460 = 37 := by decide +kernel
    exact (count_add 29586 460 (by decide)).trans (by rw [pi29586,hd])
  have pi30434 : primeCount 30434 = 3287 := by
    have hd : countDiff 30046 388 = 39 := by decide +kernel
    exact (count_add 30046 388 (by decide)).trans (by rw [pi30046,hd])
  have pi30843 : primeCount 30843 = 3325 := by
    have hd : countDiff 30434 409 = 38 := by decide +kernel
    exact (count_add 30434 409 (by decide)).trans (by rw [pi30434,hd])
  have pi31242 : primeCount 31242 = 3366 := by
    have hd : countDiff 30843 399 = 41 := by decide +kernel
    exact (count_add 30843 399 (by decide)).trans (by rw [pi30843,hd])
  have pi31672 : primeCount 31672 = 3407 := by
    have hd : countDiff 31242 430 = 41 := by decide +kernel
    exact (count_add 31242 430 (by decide)).trans (by rw [pi31242,hd])
  have pi32104 : primeCount 32104 = 3445 := by
    have hd : countDiff 31672 432 = 38 := by decide +kernel
    exact (count_add 31672 432 (by decide)).trans (by rw [pi31672,hd])
  have pi32504 : primeCount 32504 = 3488 := by
    have hd : countDiff 32104 400 = 43 := by decide +kernel
    exact (count_add 32104 400 (by decide)).trans (by rw [pi32104,hd])
  have pi32957 : primeCount 32957 = 3532 := by
    have hd : countDiff 32504 453 = 44 := by decide +kernel
    exact (count_add 32504 453 (by decide)).trans (by rw [pi32504,hd])
  have pi33422 : primeCount 33422 = 3579 := by
    have hd : countDiff 32957 465 = 47 := by decide +kernel
    exact (count_add 32957 465 (by decide)).trans (by rw [pi32957,hd])
  have pi33918 : primeCount 33918 = 3631 := by
    have hd : countDiff 33422 496 = 52 := by decide +kernel
    exact (count_add 33422 496 (by decide)).trans (by rw [pi33422,hd])
  have pi34468 : primeCount 34468 = 3680 := by
    have hd : countDiff 33918 550 = 49 := by decide +kernel
    exact (count_add 33918 550 (by decide)).trans (by rw [pi33918,hd])
  have pi34988 : primeCount 34988 = 3732 := by
    have hd : countDiff 34468 520 = 52 := by decide +kernel
    exact (count_add 34468 520 (by decide)).trans (by rw [pi34468,hd])
  have pi35540 : primeCount 35540 = 3785 := by
    have hd : countDiff 34988 552 = 53 := by decide +kernel
    exact (count_add 34988 552 (by decide)).trans (by rw [pi34988,hd])
  have pi36103 : primeCount 36103 = 3834 := by
    have hd : countDiff 35540 563 = 49 := by decide +kernel
    exact (count_add 35540 563 (by decide)).trans (by rw [pi35540,hd])
  have pi36625 : primeCount 36625 = 3882 := by
    have hd : countDiff 36103 522 = 48 := by decide +kernel
    exact (count_add 36103 522 (by decide)).trans (by rw [pi36103,hd])
  have pi37137 : primeCount 37137 = 3935 := by
    have hd : countDiff 36625 512 = 53 := by decide +kernel
    exact (count_add 36625 512 (by decide)).trans (by rw [pi36625,hd])
  have pi37702 : primeCount 37702 = 3993 := by
    have hd : countDiff 37137 565 = 58 := by decide +kernel
    exact (count_add 37137 565 (by decide)).trans (by rw [pi37137,hd])
  have pi38322 : primeCount 38322 = 4045 := by
    have hd : countDiff 37702 620 = 52 := by decide +kernel
    exact (count_add 37702 620 (by decide)).trans (by rw [pi37702,hd])
  have pi38879 : primeCount 38879 = 4096 := by
    have hd : countDiff 38322 557 = 51 := by decide +kernel
    exact (count_add 38322 557 (by decide)).trans (by rw [pi38322,hd])
  have pi39426 : primeCount 39426 = 4150 := by
    have hd : countDiff 38879 547 = 54 := by decide +kernel
    exact (count_add 38879 547 (by decide)).trans (by rw [pi38879,hd])
  have pi40005 : primeCount 40005 = 4203 := by
    have hd : countDiff 39426 579 = 53 := by decide +kernel
    exact (count_add 39426 579 (by decide)).trans (by rw [pi39426,hd])
  have n25127 : Cert 25127 179212 179215 101316 := certify 25127 101316982400000000000000 101316982490000000000000 23156689440000000000000 23156689540000000000000 179212 179215 101316 (by decide +kernel)
  have n25508 : Cert 25508 181617 181620 101467 := certify 25508 101467474030000000000000 101467474120000000000000 23171531970000000000000 23171532070000000000000 181617 181620 101467 (by decide +kernel)
  have n25879 : Cert 25879 183956 183959 101611 := certify 25879 101611871030000000000000 101611871120000000000000 23185752720000000000000 23185752820000000000000 183956 183959 101611 (by decide +kernel)
  have n26261 : Cert 26261 186360 186363 101758 := certify 26261 101758402230000000000000 101758402320000000000000 23200163010000000000000 23200163110000000000000 186360 186363 101758 (by decide +kernel)
  have n26664 : Cert 26664 188893 188896 101910 := certify 26664 101910696150000000000000 101910696240000000000000 23215118040000000000000 23215118140000000000000 188893 188896 101910 (by decide +kernel)
  have n27038 : Cert 27038 191240 191243 102049 := certify 27038 102049985580000000000000 102049985670000000000000 23228776500000000000000 23228776600000000000000 191240 191243 102049 (by decide +kernel)
  have n27472 : Cert 27472 193959 193962 102209 := certify 27472 102209225790000000000000 102209225880000000000000 23244368480000000000000 23244368580000000000000 193959 193962 102209 (by decide +kernel)
  have n27857 : Cert 27857 196368 196371 102348 := certify 27857 102348395560000000000000 102348395650000000000000 23257975380000000000000 23257975480000000000000 196368 196371 102348 (by decide +kernel)
  have n28283 : Cert 28283 199030 199033 102500 := certify 28283 102500161920000000000000 102500162010000000000000 23272792810000000000000 23272792910000000000000 199030 199033 102500 (by decide +kernel)
  have n28679 : Cert 28679 201501 201504 102639 := certify 28679 102639204220000000000000 102639204310000000000000 23286348700000000000000 23286348800000000000000 201501 201504 102639 (by decide +kernel)
  have n29137 : Cert 29137 204355 204358 102797 := certify 29137 102797641190000000000000 102797641280000000000000 23301773100000000000000 23301773200000000000000 204355 204358 102797 (by decide +kernel)
  have n29586 : Cert 29586 207148 207151 102950 := certify 29586 102950565510000000000000 102950565600000000000000 23316638290000000000000 23316638390000000000000 207148 207151 102950 (by decide +kernel)
  have n30046 : Cert 30046 210006 210009 103104 := certify 30046 103104848150000000000000 103104848240000000000000 23331613160000000000000 23331613260000000000000 210006 210009 103104 (by decide +kernel)
  have n30434 : Cert 30434 212413 212416 103233 := certify 30434 103233156790000000000000 103233156880000000000000 23344049910000000000000 23344050010000000000000 212413 212416 103233 (by decide +kernel)
  have n30843 : Cert 30843 214946 214949 103366 := certify 30843 103366650950000000000000 103366651040000000000000 23356972880000000000000 23356972980000000000000 214946 214949 103366 (by decide +kernel)
  have n31242 : Cert 31242 217415 217418 103495 := certify 31242 103495186180000000000000 103495186270000000000000 23369400040000000000000 23369400140000000000000 217415 217418 103495 (by decide +kernel)
  have n31672 : Cert 31672 220073 220076 103631 := certify 31672 103631882840000000000000 103631882930000000000000 23382599340000000000000 23382599440000000000000 220073 220076 103631 (by decide +kernel)
  have n32104 : Cert 32104 222739 222742 103767 := certify 32104 103767359070000000000000 103767359160000000000000 23395663640000000000000 23395663740000000000000 222739 222742 103767 (by decide +kernel)
  have n32504 : Cert 32504 225204 225207 103891 := certify 32504 103891184330000000000000 103891184420000000000000 23407589490000000000000 23407589590000000000000 225204 225207 103891 (by decide +kernel)
  have n32957 : Cert 32957 227993 227996 104029 := certify 32957 104029589560000000000000 104029589650000000000000 23420902760000000000000 23420902860000000000000 227993 227996 104029 (by decide +kernel)
  have n33422 : Cert 33422 230852 230855 104169 := certify 33422 104169696400000000000000 104169696490000000000000 23434361680000000000000 23434361780000000000000 230852 230855 104169 (by decide +kernel)
  have n33918 : Cert 33918 233897 233900 104317 := certify 33918 104317011210000000000000 104317011300000000000000 23448493500000000000000 23448493600000000000000 233897 233900 104317 (by decide +kernel)
  have n34468 : Cert 34468 237269 237272 104477 := certify 34468 104477866320000000000000 104477866410000000000000 23463901460000000000000 23463901560000000000000 237269 237272 104477 (by decide +kernel)
  have n34988 : Cert 34988 240452 240455 104627 := certify 34988 104627604200000000000000 104627604290000000000000 23478223220000000000000 23478223320000000000000 240452 240455 104627 (by decide +kernel)
  have n35540 : Cert 35540 243826 243829 104784 := certify 35540 104784140970000000000000 104784141060000000000000 23493173360000000000000 23493173460000000000000 243826 243829 104784 (by decide +kernel)
  have n36103 : Cert 36103 247262 247265 104941 := certify 36103 104941312390000000000000 104941312480000000000000 23508161670000000000000 23508161770000000000000 247262 247265 104941 (by decide +kernel)
  have n36625 : Cert 36625 250443 250446 105084 := certify 36625 105084863420000000000000 105084863510000000000000 23521831490000000000000 23521831590000000000000 250443 250446 105084 (by decide +kernel)
  have n37137 : Cert 37137 253560 253563 105223 := certify 37137 105223690520000000000000 105223690610000000000000 23535033730000000000000 23535033820000000000000 253560 253563 105223 (by decide +kernel)
  have n37702 : Cert 37702 256994 256997 105374 := certify 37702 105374684180000000000000 105374684270000000000000 23549373220000000000000 23549373320000000000000 256994 256997 105374 (by decide +kernel)
  have n38322 : Cert 38322 260756 260759 105537 := certify 38322 105537794180000000000000 105537794270000000000000 23564840300000000000000 23564840400000000000000 260756 260759 105537 (by decide +kernel)
  have n38879 : Cert 38879 264132 264135 105682 := certify 38879 105682095340000000000000 105682095430000000000000 23578503900000000000000 23578504000000000000000 264132 264135 105682 (by decide +kernel)
  have n39426 : Cert 39426 267442 267445 105821 := certify 39426 105821807720000000000000 105821807810000000000000 23591715230000000000000 23591715330000000000000 267442 267445 105821 (by decide +kernel)
  have n40005 : Cert 40005 270941 270944 105967 := certify 40005 105967597210000000000000 105967597300000000000000 23605482630000000000000 23605482730000000000000 270941 270944 105967 (by decide +kernel)
  have c25127 : Closed constant 25127 25508 := cell 25127 25508 179212 179215 101316 181617 181620 101467 2774 2810 4087 15851 n25127 n25508 pi25127 pi25508 (by decide)
  have c25508 : Closed constant 25508 25879 := cell 25508 25879 181617 181620 101467 183956 183959 101611 2810 2847 4124 15971 n25508 n25879 pi25508 pi25879 (by decide)
  have c25879 : Closed constant 25879 26261 := cell 25879 26261 183956 183959 101611 186360 186363 101758 2847 2886 4160 16086 n25879 n26261 pi25879 pi26261 (by decide)
  have c26261 : Closed constant 26261 26664 := cell 26261 26664 186360 186363 101758 188893 188896 101910 2886 2922 4197 16205 n26261 n26664 pi26261 pi26664 (by decide)
  have c26664 : Closed constant 26664 27038 := cell 26664 27038 188893 188896 101910 191240 191243 102049 2922 2964 4235 16329 n26664 n27038 pi26664 pi27038 (by decide)
  have c27038 : Closed constant 27038 27472 := cell 27038 27472 191240 191243 102049 193959 193962 102209 2964 3001 4271 16443 n27038 n27472 pi27038 pi27472 (by decide)
  have c27472 : Closed constant 27472 27857 := cell 27472 27857 193959 193962 102209 196368 196371 102348 3001 3042 4312 16574 n27472 n27857 pi27472 pi27857 (by decide)
  have c27857 : Closed constant 27857 28283 := cell 27857 28283 196368 196371 102348 199030 199033 102500 3042 3080 4348 16690 n27857 n28283 pi27857 pi28283 (by decide)
  have c28283 : Closed constant 28283 28679 := cell 28283 28679 199030 199033 102500 201501 201504 102639 3080 3124 4387 16817 n28283 n28679 pi28283 pi28679 (by decide)
  have c28679 : Closed constant 28679 29137 := cell 28679 29137 201501 201504 102639 204355 204358 102797 3124 3167 4424 16934 n28679 n29137 pi28679 pi29137 (by decide)
  have c29137 : Closed constant 29137 29586 := cell 29137 29586 204355 204358 102797 207148 207151 102950 3167 3211 4466 17069 n29137 n29586 pi29137 pi29586 (by decide)
  have c29586 : Closed constant 29586 30046 := cell 29586 30046 207148 207151 102950 210006 210009 103104 3211 3248 4507 17200 n29586 n30046 pi29586 pi30046 (by decide)
  have c30046 : Closed constant 30046 30434 := cell 30046 30434 210006 210009 103104 212413 212416 103233 3248 3287 4548 17333 n30046 n30434 pi30046 pi30434 (by decide)
  have c30434 : Closed constant 30434 30843 := cell 30434 30843 212413 212416 103233 214946 214949 103366 3287 3325 4584 17445 n30434 n30843 pi30434 pi30843 (by decide)
  have c30843 : Closed constant 30843 31242 := cell 30843 31242 214946 214949 103366 217415 217418 103495 3325 3366 4620 17562 n30843 n31242 pi30843 pi31242 (by decide)
  have c31242 : Closed constant 31242 31672 := cell 31242 31672 217415 217418 103495 220073 220076 103631 3366 3407 4656 17675 n31242 n31672 pi31242 pi31672 (by decide)
  have c31672 : Closed constant 31672 32104 := cell 31672 32104 220073 220076 103631 222739 222742 103767 3407 3445 4694 17796 n31672 n32104 pi31672 pi32104 (by decide)
  have c32104 : Closed constant 32104 32504 := cell 32104 32504 222739 222742 103767 225204 225207 103891 3445 3488 4732 17917 n32104 n32504 pi32104 pi32504 (by decide)
  have c32504 : Closed constant 32504 32957 := cell 32504 32957 225204 225207 103891 227993 227996 104029 3488 3532 4767 18028 n32504 n32957 pi32504 pi32957 (by decide)
  have c32957 : Closed constant 32957 33422 := cell 32957 33422 227993 227996 104029 230852 230855 104169 3532 3579 4807 18154 n32957 n33422 pi32957 pi33422 (by decide)
  have c33422 : Closed constant 33422 33918 := cell 33422 33918 230852 230855 104169 233897 233900 104317 3579 3631 4847 18281 n33422 n33918 pi33422 pi33918 (by decide)
  have c33918 : Closed constant 33918 34468 := cell 33918 34468 233897 233900 104317 237269 237272 104477 3631 3680 4890 18416 n33918 n34468 pi33918 pi34468 (by decide)
  have c34468 : Closed constant 34468 34988 := cell 34468 34988 237269 237272 104477 240452 240455 104627 3680 3732 4937 18565 n34468 n34988 pi34468 pi34988 (by decide)
  have c34988 : Closed constant 34988 35540 := cell 34988 35540 240452 240455 104627 243826 243829 104784 3732 3785 4981 18705 n34988 n35540 pi34988 pi35540 (by decide)
  have c35540 : Closed constant 35540 36103 := cell 35540 36103 243826 243829 104784 247262 247265 104941 3785 3834 5028 18852 n35540 n36103 pi35540 pi36103 (by decide)
  have c36103 : Closed constant 36103 36625 := cell 36103 36625 247262 247265 104941 250443 250446 105084 3834 3882 5075 19000 n36103 n36625 pi36103 pi36625 (by decide)
  have c36625 : Closed constant 36625 37137 := cell 36625 37137 250443 250446 105084 253560 253563 105223 3882 3935 5118 19137 n36625 n37137 pi36625 pi37137 (by decide)
  have c37137 : Closed constant 37137 37702 := cell 37137 37702 253560 253563 105223 256994 256997 105374 3935 3993 5161 19270 n37137 n37702 pi37137 pi37702 (by decide)
  have c37702 : Closed constant 37702 38322 := cell 37702 38322 256994 256997 105374 260756 260759 105537 3993 4045 5208 19417 n37702 n38322 pi37702 pi38322 (by decide)
  have c38322 : Closed constant 38322 38879 := cell 38322 38879 260756 260759 105537 264132 264135 105682 4045 4096 5258 19576 n38322 n38879 pi38322 pi38879 (by decide)
  have c38879 : Closed constant 38879 39426 := cell 38879 39426 264132 264135 105682 267442 267445 105821 4096 4150 5304 19717 n38879 n39426 pi38879 pi39426 (by decide)
  have c39426 : Closed constant 39426 40005 := cell 39426 40005 267442 267445 105821 270941 270944 105967 4150 4203 5348 19855 n39426 n40005 pi39426 pi40005 (by decide)
  exact ⟨pi40005,(SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join c25127 c25508) (SchoenfeldBridge.join c25879 c26261)) (SchoenfeldBridge.join (SchoenfeldBridge.join c26664 c27038) (SchoenfeldBridge.join c27472 c27857))) (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join c28283 c28679) (SchoenfeldBridge.join c29137 c29586)) (SchoenfeldBridge.join (SchoenfeldBridge.join c30046 c30434) (SchoenfeldBridge.join c30843 c31242)))) (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join c31672 c32104) (SchoenfeldBridge.join c32504 c32957)) (SchoenfeldBridge.join (SchoenfeldBridge.join c33422 c33918) (SchoenfeldBridge.join c34468 c34988))) (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join c35540 c36103) (SchoenfeldBridge.join c36625 c37137)) (SchoenfeldBridge.join (SchoenfeldBridge.join c37702 c38322) (SchoenfeldBridge.join c38879 c39426)))))⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem step40005 : Step 40005 61910 4203 6223 := by
  intro pi40005
  have pi40575 : primeCount 40575 = 4252 := by
    have hd : countDiff 40005 570 = 49 := by decide +kernel
    exact (count_add 40005 570 (by decide)).trans (by rw [pi40005,hd])
  have pi41103 : primeCount 41103 = 4300 := by
    have hd : countDiff 40575 528 = 48 := by decide +kernel
    exact (count_add 40575 528 (by decide)).trans (by rw [pi40575,hd])
  have pi41620 : primeCount 41620 = 4353 := by
    have hd : countDiff 41103 517 = 53 := by decide +kernel
    exact (count_add 41103 517 (by decide)).trans (by rw [pi41103,hd])
  have pi42191 : primeCount 42191 = 4410 := by
    have hd : countDiff 41620 571 = 57 := by decide +kernel
    exact (count_add 41620 571 (by decide)).trans (by rw [pi41620,hd])
  have pi42806 : primeCount 42806 = 4476 := by
    have hd : countDiff 42191 615 = 66 := by decide +kernel
    exact (count_add 42191 615 (by decide)).trans (by rw [pi42191,hd])
  have pi43518 : primeCount 43518 = 4535 := by
    have hd : countDiff 42806 712 = 59 := by decide +kernel
    exact (count_add 42806 712 (by decide)).trans (by rw [pi42806,hd])
  have pi44158 : primeCount 44158 = 4595 := by
    have hd : countDiff 43518 640 = 60 := by decide +kernel
    exact (count_add 43518 640 (by decide)).trans (by rw [pi43518,hd])
  have pi44808 : primeCount 44808 = 4656 := by
    have hd : countDiff 44158 650 = 61 := by decide +kernel
    exact (count_add 44158 650 (by decide)).trans (by rw [pi44158,hd])
  have pi45470 : primeCount 45470 = 4714 := by
    have hd : countDiff 44808 662 = 58 := by decide +kernel
    exact (count_add 44808 662 (by decide)).trans (by rw [pi44808,hd])
  have pi46101 : primeCount 46101 = 4770 := by
    have hd : countDiff 45470 631 = 56 := by decide +kernel
    exact (count_add 45470 631 (by decide)).trans (by rw [pi45470,hd])
  have pi46711 : primeCount 46711 = 4827 := by
    have hd : countDiff 46101 610 = 57 := by decide +kernel
    exact (count_add 46101 610 (by decide)).trans (by rw [pi46101,hd])
  have pi47332 : primeCount 47332 = 4880 := by
    have hd : countDiff 46711 621 = 53 := by decide +kernel
    exact (count_add 46711 621 (by decide)).trans (by rw [pi46711,hd])
  have pi47911 : primeCount 47911 = 4937 := by
    have hd : countDiff 47332 579 = 57 := by decide +kernel
    exact (count_add 47332 579 (by decide)).trans (by rw [pi47332,hd])
  have pi48533 : primeCount 48533 = 4993 := by
    have hd : countDiff 47911 622 = 56 := by decide +kernel
    exact (count_add 47911 622 (by decide)).trans (by rw [pi47911,hd])
  have pi49145 : primeCount 49145 = 5051 := by
    have hd : countDiff 48533 612 = 58 := by decide +kernel
    exact (count_add 48533 612 (by decide)).trans (by rw [pi48533,hd])
  have pi49780 : primeCount 49780 = 5110 := by
    have hd : countDiff 49145 635 = 59 := by decide +kernel
    exact (count_add 49145 635 (by decide)).trans (by rw [pi49145,hd])
  have pi50426 : primeCount 50426 = 5175 := by
    have hd : countDiff 49780 646 = 65 := by decide +kernel
    exact (count_add 49780 646 (by decide)).trans (by rw [pi49780,hd])
  have pi51138 : primeCount 51138 = 5233 := by
    have hd : countDiff 50426 712 = 58 := by decide +kernel
    exact (count_add 50426 712 (by decide)).trans (by rw [pi50426,hd])
  have pi51776 : primeCount 51776 = 5297 := by
    have hd : countDiff 51138 638 = 64 := by decide +kernel
    exact (count_add 51138 638 (by decide)).trans (by rw [pi51138,hd])
  have pi52479 : primeCount 52479 = 5358 := by
    have hd : countDiff 51776 703 = 61 := by decide +kernel
    exact (count_add 51776 703 (by decide)).trans (by rw [pi51776,hd])
  have pi53151 : primeCount 53151 = 5423 := by
    have hd : countDiff 52479 672 = 65 := by decide +kernel
    exact (count_add 52479 672 (by decide)).trans (by rw [pi52479,hd])
  have pi53867 : primeCount 53867 = 5487 := by
    have hd : countDiff 53151 716 = 64 := by decide +kernel
    exact (count_add 53151 716 (by decide)).trans (by rw [pi53151,hd])
  have pi54573 : primeCount 54573 = 5553 := by
    have hd : countDiff 53867 706 = 66 := by decide +kernel
    exact (count_add 53867 706 (by decide)).trans (by rw [pi53867,hd])
  have pi55302 : primeCount 55302 = 5616 := by
    have hd : countDiff 54573 729 = 63 := by decide +kernel
    exact (count_add 54573 729 (by decide)).trans (by rw [pi54573,hd])
  have pi55999 : primeCount 55999 = 5683 := by
    have hd : countDiff 55302 697 = 67 := by decide +kernel
    exact (count_add 55302 697 (by decide)).trans (by rw [pi55302,hd])
  have pi56740 : primeCount 56740 = 5753 := by
    have hd : countDiff 55999 741 = 70 := by decide +kernel
    exact (count_add 55999 741 (by decide)).trans (by rw [pi55999,hd])
  have pi57516 : primeCount 57516 = 5828 := by
    have hd : countDiff 56740 776 = 75 := by decide +kernel
    exact (count_add 56740 776 (by decide)).trans (by rw [pi56740,hd])
  have pi58348 : primeCount 58348 = 5906 := by
    have hd : countDiff 57516 832 = 78 := by decide +kernel
    exact (count_add 57516 832 (by decide)).trans (by rw [pi57516,hd])
  have pi59214 : primeCount 59214 = 5987 := by
    have hd : countDiff 58348 866 = 81 := by decide +kernel
    exact (count_add 58348 866 (by decide)).trans (by rw [pi58348,hd])
  have pi60115 : primeCount 60115 = 6069 := by
    have hd : countDiff 59214 901 = 82 := by decide +kernel
    exact (count_add 59214 901 (by decide)).trans (by rw [pi59214,hd])
  have pi61028 : primeCount 61028 = 6148 := by
    have hd : countDiff 60115 913 = 79 := by decide +kernel
    exact (count_add 60115 913 (by decide)).trans (by rw [pi60115,hd])
  have pi61910 : primeCount 61910 = 6223 := by
    have hd : countDiff 61028 882 = 75 := by decide +kernel
    exact (count_add 61028 882 (by decide)).trans (by rw [pi61028,hd])
  have n40005 : Cert 40005 270941 270944 105967 := certify 40005 105967597210000000000000 105967597300000000000000 23605482630000000000000 23605482730000000000000 270941 270944 105967 (by decide +kernel)
  have n40575 : Cert 40575 274382 274385 106109 := certify 40575 106109073880000000000000 106109073970000000000000 23618824660000000000000 23618824760000000000000 274382 274385 106109 (by decide +kernel)
  have n41103 : Cert 41103 277564 277567 106238 := certify 41103 106238363860000000000000 106238363950000000000000 23631001880000000000000 23631001980000000000000 277564 277567 106238 (by decide +kernel)
  have n41620 : Cert 41620 280677 280680 106363 := certify 41620 106363360950000000000000 106363361040000000000000 23642760680000000000000 23642760780000000000000 280677 280680 106363 (by decide +kernel)
  have n42191 : Cert 42191 284111 284114 106499 := certify 42191 106499622030000000000000 106499622120000000000000 23655563390000000000000 23655563480000000000000 284111 284114 106499 (by decide +kernel)
  have n42806 : Cert 42806 287804 287807 106644 := certify 42806 106644335540000000000000 106644335630000000000000 23669142330000000000000 23669142430000000000000 287804 287807 106644 (by decide +kernel)
  have n43518 : Cert 43518 292073 292076 106809 := certify 43518 106809299200000000000000 106809299290000000000000 23684598960000000000000 23684599060000000000000 292073 292076 106809 (by decide +kernel)
  have n44158 : Cert 44158 295906 295909 106955 := certify 44158 106955293860000000000000 106955293950000000000000 23698258350000000000000 23698258450000000000000 295906 295909 106955 (by decide +kernel)
  have n44808 : Cert 44808 299793 299796 107101 := certify 44808 107101419690000000000000 107101419780000000000000 23711911360000000000000 23711911450000000000000 299793 299796 107101 (by decide +kernel)
  have n45470 : Cert 45470 303746 303749 107248 := certify 45470 107248080420000000000000 107248080510000000000000 23725595620000000000000 23725595720000000000000 303746 303749 107248 (by decide +kernel)
  have n46101 : Cert 46101 307509 307512 107385 := certify 46101 107385899160000000000000 107385899250000000000000 23738437830000000000000 23738437930000000000000 307509 307512 107385 (by decide +kernel)
  have n46711 : Cert 46711 311142 311145 107517 := certify 46711 107517349570000000000000 107517349660000000000000 23750671280000000000000 23750671380000000000000 311142 311145 107517 (by decide +kernel)
  have n47332 : Cert 47332 314836 314839 107649 := certify 47332 107649418740000000000000 107649418830000000000000 23762947270000000000000 23762947370000000000000 314836 314839 107649 (by decide +kernel)
  have n47911 : Cert 47911 318277 318280 107771 := certify 47911 107771003980000000000000 107771004070000000000000 23774235450000000000000 23774235550000000000000 318277 318280 107771 (by decide +kernel)
  have n48533 : Cert 48533 321968 321971 107899 := certify 48533 107899992530000000000000 107899992620000000000000 23786197060000000000000 23786197150000000000000 321968 321971 107899 (by decide +kernel)
  have n49145 : Cert 49145 325596 325599 108025 := certify 49145 108025303870000000000000 108025303960000000000000 23797803970000000000000 23797804070000000000000 325596 325599 108025 (by decide +kernel)
  have n49780 : Cert 49780 329356 329359 108153 := certify 49780 108153685710000000000000 108153685800000000000000 23809681340000000000000 23809681440000000000000 329356 329359 108153 (by decide +kernel)
  have n50426 : Cert 50426 333176 333179 108282 := certify 50426 108282621900000000000000 108282621990000000000000 23821595810000000000000 23821595910000000000000 333176 333179 108282 (by decide +kernel)
  have n51138 : Cert 51138 337382 337385 108422 := certify 51138 108422831350000000000000 108422831440000000000000 23834535910000000000000 23834536000000000000000 337382 337385 108422 (by decide +kernel)
  have n51776 : Cert 51776 341146 341149 108546 := certify 51776 108546819960000000000000 108546820050000000000000 23845965030000000000000 23845965130000000000000 341146 341149 108546 (by decide +kernel)
  have n52479 : Cert 52479 345288 345291 108681 := certify 52479 108681683640000000000000 108681683730000000000000 23858381790000000000000 23858381880000000000000 345288 345291 108681 (by decide +kernel)
  have n53151 : Cert 53151 349243 349246 108808 := certify 53151 108808921940000000000000 108808922030000000000000 23870082370000000000000 23870082470000000000000 349243 349246 108808 (by decide +kernel)
  have n53867 : Cert 53867 353452 353455 108942 := certify 53867 108942733200000000000000 108942733290000000000000 23882372630000000000000 23882372730000000000000 353452 353455 108942 (by decide +kernel)
  have n54573 : Cert 54573 357597 357600 109072 := certify 54573 109072945290000000000000 109072945380000000000000 23894317840000000000000 23894317940000000000000 357597 357600 109072 (by decide +kernel)
  have n55302 : Cert 55302 361872 361875 109205 := certify 55302 109205643490000000000000 109205643580000000000000 23906476450000000000000 23906476550000000000000 361872 361875 109205 (by decide +kernel)
  have n55999 : Cert 55999 365954 365957 109330 := certify 55999 109330891080000000000000 109330891170000000000000 23917938840000000000000 23917938940000000000000 365954 365957 109330 (by decide +kernel)
  have n56740 : Cert 56740 370289 370292 109462 := certify 56740 109462347040000000000000 109462347130000000000000 23929955300000000000000 23929955400000000000000 370289 370292 109462 (by decide +kernel)
  have n57516 : Cert 57516 374823 374826 109598 := certify 57516 109598184440000000000000 109598184530000000000000 23942357120000000000000 23942357210000000000000 374823 374826 109598 (by decide +kernel)
  have n58348 : Cert 58348 379679 379682 109741 := certify 58348 109741803570000000000000 109741803660000000000000 23955452690000000000000 23955452790000000000000 379679 379682 109741 (by decide +kernel)
  have n59214 : Cert 59214 384726 384729 109889 := certify 59214 109889132750000000000000 109889132840000000000000 23968868760000000000000 23968868860000000000000 384726 384729 109889 (by decide +kernel)
  have n60115 : Cert 60115 389970 389973 110040 := certify 60115 110040146690000000000000 110040146780000000000000 23982601720000000000000 23982601810000000000000 389970 389973 110040 (by decide +kernel)
  have n61028 : Cert 61028 395276 395279 110190 := certify 61028 110190880500000000000000 110190880590000000000000 23996290420000000000000 23996290520000000000000 395276 395279 110190 (by decide +kernel)
  have n61910 : Cert 61910 400395 400398 110334 := certify 61910 110334369920000000000000 110334370010000000000000 24009303840000000000000 24009303940000000000000 400395 400398 110334 (by decide +kernel)
  have c40005 : Closed constant 40005 40575 := cell 40005 40575 270941 270944 105967 274382 274385 106109 4203 4252 5394 20001 n40005 n40575 pi40005 pi40575 (by decide)
  have c40575 : Closed constant 40575 41103 := cell 40575 41103 274382 274385 106109 277564 277567 106238 4252 4300 5440 20143 n40575 n41103 pi40575 pi41103 (by decide)
  have c41103 : Closed constant 41103 41620 := cell 41103 41620 277564 277567 106238 280677 280680 106363 4300 4353 5482 20273 n41103 n41620 pi41103 pi41620 (by decide)
  have c41620 : Closed constant 41620 42191 := cell 41620 42191 280677 280680 106363 284111 284114 106499 4353 4410 5523 20400 n41620 n42191 pi41620 pi42191 (by decide)
  have c42191 : Closed constant 42191 42806 := cell 42191 42806 284111 284114 106499 287804 287807 106644 4410 4476 5568 20540 n42191 n42806 pi42191 pi42806 (by decide)
  have c42806 : Closed constant 42806 43518 := cell 42806 43518 287804 287807 106644 292073 292076 106809 4476 4535 5616 20689 n42806 n43518 pi42806 pi43518 (by decide)
  have c43518 : Closed constant 43518 44158 := cell 43518 44158 292073 292076 106809 295906 295909 106955 4535 4595 5671 20860 n43518 n44158 pi43518 pi44158 (by decide)
  have c44158 : Closed constant 44158 44808 := cell 44158 44808 295906 295909 106955 299793 299796 107101 4595 4656 5720 21013 n44158 n44808 pi44158 pi44808 (by decide)
  have c44808 : Closed constant 44808 45470 := cell 44808 45470 299793 299796 107101 303746 303749 107248 4656 4714 5770 21167 n44808 n45470 pi44808 pi45470 (by decide)
  have c45470 : Closed constant 45470 46101 := cell 45470 46101 303746 303749 107248 307509 307512 107385 4714 4770 5821 21323 n45470 n46101 pi45470 pi46101 (by decide)
  have c46101 : Closed constant 46101 46711 := cell 46101 46711 307509 307512 107385 311142 311145 107517 4770 4827 5868 21471 n46101 n46711 pi46101 pi46711 (by decide)
  have c46711 : Closed constant 46711 47332 := cell 46711 47332 311142 311145 107517 314836 314839 107649 4827 4880 5914 21612 n46711 n47332 pi46711 pi47332 (by decide)
  have c47332 : Closed constant 47332 47911 := cell 47332 47911 314836 314839 107649 318277 318280 107771 4880 4937 5961 21755 n47332 n47911 pi47332 pi47911 (by decide)
  have c47911 : Closed constant 47911 48533 := cell 47911 48533 318277 318280 107771 321968 321971 107899 4937 4993 6004 21888 n47911 n48533 pi47911 pi48533 (by decide)
  have c48533 : Closed constant 48533 49145 := cell 48533 49145 321968 321971 107899 325596 325599 108025 4993 5051 6050 22030 n48533 n49145 pi48533 pi49145 (by decide)
  have c49145 : Closed constant 49145 49780 := cell 49145 49780 325596 325599 108025 329356 329359 108153 5051 5110 6095 22168 n49145 n49780 pi49145 pi49780 (by decide)
  have c49780 : Closed constant 49780 50426 := cell 49780 50426 329356 329359 108153 333176 333179 108282 5110 5175 6142 22311 n49780 n50426 pi49780 pi50426 (by decide)
  have c50426 : Closed constant 50426 51138 := cell 50426 51138 333176 333179 108282 337382 337385 108422 5175 5233 6189 22455 n50426 n51138 pi50426 pi51138 (by decide)
  have c51138 : Closed constant 51138 51776 := cell 51138 51776 337382 337385 108422 341146 341149 108546 5233 5297 6240 22613 n51138 n51776 pi51138 pi51776 (by decide)
  have c51776 : Closed constant 51776 52479 := cell 51776 52479 341146 341149 108546 345288 345291 108681 5297 5358 6286 22754 n51776 n52479 pi51776 pi52479 (by decide)
  have c52479 : Closed constant 52479 53151 := cell 52479 53151 345288 345291 108681 349243 349246 108808 5358 5423 6337 22908 n52479 n53151 pi52479 pi53151 (by decide)
  have c53151 : Closed constant 53151 53867 := cell 53151 53867 349243 349246 108808 353452 353455 108942 5423 5487 6385 23054 n53151 n53867 pi53151 pi53867 (by decide)
  have c53867 : Closed constant 53867 54573 := cell 53867 54573 353452 353455 108942 357597 357600 109072 5487 5553 6436 23209 n53867 n54573 pi53867 pi54573 (by decide)
  have c54573 : Closed constant 54573 55302 := cell 54573 55302 357597 357600 109072 361872 361875 109205 5553 5616 6485 23360 n54573 n55302 pi54573 pi55302 (by decide)
  have c55302 : Closed constant 55302 55999 := cell 55302 55999 361872 361875 109205 365954 365957 109330 5616 5683 6536 23516 n55302 n55999 pi55302 pi55999 (by decide)
  have c55999 : Closed constant 55999 56740 := cell 55999 56740 365954 365957 109330 370289 370292 109462 5683 5753 6585 23664 n55999 n56740 pi55999 pi56740 (by decide)
  have c56740 : Closed constant 56740 57516 := cell 56740 57516 370289 370292 109462 374823 374826 109598 5753 5828 6636 23820 n56740 n57516 pi56740 pi57516 (by decide)
  have c57516 : Closed constant 57516 58348 := cell 57516 58348 374823 374826 109598 379679 379682 109741 5828 5906 6690 23982 n57516 n58348 pi57516 pi58348 (by decide)
  have c58348 : Closed constant 58348 59214 := cell 58348 59214 379679 379682 109741 384726 384729 109889 5906 5987 6747 24155 n58348 n59214 pi58348 pi59214 (by decide)
  have c59214 : Closed constant 59214 60115 := cell 59214 60115 384726 384729 109889 389970 389973 110040 5987 6069 6806 24333 n59214 n60115 pi59214 pi60115 (by decide)
  have c60115 : Closed constant 60115 61028 := cell 60115 61028 389970 389973 110040 395276 395279 110190 6069 6148 6867 24518 n60115 n61028 pi60115 pi61028 (by decide)
  have c61028 : Closed constant 61028 61910 := cell 61028 61910 395276 395279 110190 400395 400398 110334 6148 6223 6928 24703 n61028 n61910 pi61028 pi61910 (by decide)
  exact ⟨pi61910,(SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join c40005 c40575) (SchoenfeldBridge.join c41103 c41620)) (SchoenfeldBridge.join (SchoenfeldBridge.join c42191 c42806) (SchoenfeldBridge.join c43518 c44158))) (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join c44808 c45470) (SchoenfeldBridge.join c46101 c46711)) (SchoenfeldBridge.join (SchoenfeldBridge.join c47332 c47911) (SchoenfeldBridge.join c48533 c49145)))) (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join c49780 c50426) (SchoenfeldBridge.join c51138 c51776)) (SchoenfeldBridge.join (SchoenfeldBridge.join c52479 c53151) (SchoenfeldBridge.join c53867 c54573))) (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join c55302 c55999) (SchoenfeldBridge.join c56740 c57516)) (SchoenfeldBridge.join (SchoenfeldBridge.join c58348 c59214) (SchoenfeldBridge.join c60115 c61028)))))⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem step61910 : Step 61910 91820 6223 8872 := by
  intro pi61910
  have pi62748 : primeCount 62748 = 6297 := by
    have hd : countDiff 61910 838 = 74 := by decide +kernel
    exact (count_add 61910 838 (by decide)).trans (by rw [pi61910,hd])
  have pi63576 : primeCount 63576 = 6370 := by
    have hd : countDiff 62748 828 = 73 := by decide +kernel
    exact (count_add 62748 828 (by decide)).trans (by rw [pi62748,hd])
  have pi64393 : primeCount 64393 = 6444 := by
    have hd : countDiff 63576 817 = 74 := by decide +kernel
    exact (count_add 63576 817 (by decide)).trans (by rw [pi63576,hd])
  have pi65222 : primeCount 65222 = 6517 := by
    have hd : countDiff 64393 829 = 73 := by decide +kernel
    exact (count_add 64393 829 (by decide)).trans (by rw [pi64393,hd])
  have pi66041 : primeCount 66041 = 6594 := by
    have hd : countDiff 65222 819 = 77 := by decide +kernel
    exact (count_add 65222 819 (by decide)).trans (by rw [pi65222,hd])
  have pi66906 : primeCount 66906 = 6666 := by
    have hd : countDiff 66041 865 = 72 := by decide +kernel
    exact (count_add 66041 865 (by decide)).trans (by rw [pi66041,hd])
  have pi67716 : primeCount 67716 = 6743 := by
    have hd : countDiff 66906 810 = 77 := by decide +kernel
    exact (count_add 66906 810 (by decide)).trans (by rw [pi66906,hd])
  have pi68582 : primeCount 68582 = 6819 := by
    have hd : countDiff 67716 866 = 76 := by decide +kernel
    exact (count_add 67716 866 (by decide)).trans (by rw [pi67716,hd])
  have pi69438 : primeCount 69438 = 6892 := by
    have hd : countDiff 68582 856 = 73 := by decide +kernel
    exact (count_add 68582 856 (by decide)).trans (by rw [pi68582,hd])
  have pi70262 : primeCount 70262 = 6964 := by
    have hd : countDiff 69438 824 = 72 := by decide +kernel
    exact (count_add 69438 824 (by decide)).trans (by rw [pi69438,hd])
  have pi71075 : primeCount 71075 = 7038 := by
    have hd : countDiff 70262 813 = 74 := by decide +kernel
    exact (count_add 70262 813 (by decide)).trans (by rw [pi70262,hd])
  have pi71911 : primeCount 71911 = 7118 := by
    have hd : countDiff 71075 836 = 80 := by decide +kernel
    exact (count_add 71075 836 (by decide)).trans (by rw [pi71075,hd])
  have pi72815 : primeCount 72815 = 7198 := by
    have hd : countDiff 71911 904 = 80 := by decide +kernel
    exact (count_add 71911 904 (by decide)).trans (by rw [pi71911,hd])
  have pi73721 : primeCount 73721 = 7280 := by
    have hd : countDiff 72815 906 = 82 := by decide +kernel
    exact (count_add 72815 906 (by decide)).trans (by rw [pi72815,hd])
  have pi74651 : primeCount 74651 = 7361 := by
    have hd : countDiff 73721 930 = 81 := by decide +kernel
    exact (count_add 73721 930 (by decide)).trans (by rw [pi73721,hd])
  have pi75570 : primeCount 75570 = 7444 := by
    have hd : countDiff 74651 919 = 83 := by decide +kernel
    exact (count_add 74651 919 (by decide)).trans (by rw [pi74651,hd])
  have pi76513 : primeCount 76513 = 7527 := by
    have hd : countDiff 75570 943 = 83 := by decide +kernel
    exact (count_add 75570 943 (by decide)).trans (by rw [pi75570,hd])
  have pi77457 : primeCount 77457 = 7608 := by
    have hd : countDiff 76513 944 = 81 := by decide +kernel
    exact (count_add 76513 944 (by decide)).trans (by rw [pi76513,hd])
  have pi78380 : primeCount 78380 = 7694 := by
    have hd : countDiff 77457 923 = 86 := by decide +kernel
    exact (count_add 77457 923 (by decide)).trans (by rw [pi77457,hd])
  have pi79359 : primeCount 79359 = 7777 := by
    have hd : countDiff 78380 979 = 83 := by decide +kernel
    exact (count_add 78380 979 (by decide)).trans (by rw [pi78380,hd])
  have pi80306 : primeCount 80306 = 7863 := by
    have hd : countDiff 79359 947 = 86 := by decide +kernel
    exact (count_add 79359 947 (by decide)).trans (by rw [pi79359,hd])
  have pi81288 : primeCount 81288 = 7954 := by
    have hd : countDiff 80306 982 = 91 := by decide +kernel
    exact (count_add 80306 982 (by decide)).trans (by rw [pi80306,hd])
  have pi82312 : primeCount 82312 = 8049 := by
    have hd : countDiff 81288 1024 = 95 := by decide +kernel
    exact (count_add 81288 1024 (by decide)).trans (by rw [pi81288,hd])
  have pi82328 : primeCount 82328 = 8049 := by
    have hd : countDiff 82312 16 = 0 := by decide +kernel
    exact (count_add 82312 16 (by decide)).trans (by rw [pi82312,hd])
  have pi83352 : primeCount 83352 = 8136 := by
    have hd : countDiff 82328 1024 = 87 := by decide +kernel
    exact (count_add 82328 1024 (by decide)).trans (by rw [pi82328,hd])
  have pi83415 : primeCount 83415 = 8142 := by
    have hd : countDiff 83352 63 = 6 := by decide +kernel
    exact (count_add 83352 63 (by decide)).trans (by rw [pi83352,hd])
  have pi84439 : primeCount 84439 = 8230 := by
    have hd : countDiff 83415 1024 = 88 := by decide +kernel
    exact (count_add 83415 1024 (by decide)).trans (by rw [pi83415,hd])
  have pi84480 : primeCount 84480 = 8235 := by
    have hd : countDiff 84439 41 = 5 := by decide +kernel
    exact (count_add 84439 41 (by decide)).trans (by rw [pi84439,hd])
  have pi85504 : primeCount 85504 = 8321 := by
    have hd : countDiff 84480 1024 = 86 := by decide +kernel
    exact (count_add 84480 1024 (by decide)).trans (by rw [pi84480,hd])
  have pi85547 : primeCount 85547 = 8325 := by
    have hd : countDiff 85504 43 = 4 := by decide +kernel
    exact (count_add 85504 43 (by decide)).trans (by rw [pi85504,hd])
  have pi86571 : primeCount 86571 = 8417 := by
    have hd : countDiff 85547 1024 = 92 := by decide +kernel
    exact (count_add 85547 1024 (by decide)).trans (by rw [pi85547,hd])
  have pi86581 : primeCount 86581 = 8419 := by
    have hd : countDiff 86571 10 = 2 := by decide +kernel
    exact (count_add 86571 10 (by decide)).trans (by rw [pi86571,hd])
  have pi87605 : primeCount 87605 = 8505 := by
    have hd : countDiff 86581 1024 = 86 := by decide +kernel
    exact (count_add 86581 1024 (by decide)).trans (by rw [pi86581,hd])
  have pi87660 : primeCount 87660 = 8512 := by
    have hd : countDiff 87605 55 = 7 := by decide +kernel
    exact (count_add 87605 55 (by decide)).trans (by rw [pi87605,hd])
  have pi88684 : primeCount 88684 = 8591 := by
    have hd : countDiff 87660 1024 = 79 := by decide +kernel
    exact (count_add 87660 1024 (by decide)).trans (by rw [pi87660,hd])
  have pi88731 : primeCount 88731 = 8593 := by
    have hd : countDiff 88684 47 = 2 := by decide +kernel
    exact (count_add 88684 47 (by decide)).trans (by rw [pi88684,hd])
  have pi89665 : primeCount 89665 = 8684 := by
    have hd : countDiff 88731 934 = 91 := by decide +kernel
    exact (count_add 88731 934 (by decide)).trans (by rw [pi88731,hd])
  have pi90689 : primeCount 90689 = 8777 := by
    have hd : countDiff 89665 1024 = 93 := by decide +kernel
    exact (count_add 89665 1024 (by decide)).trans (by rw [pi89665,hd])
  have pi90713 : primeCount 90713 = 8780 := by
    have hd : countDiff 90689 24 = 3 := by decide +kernel
    exact (count_add 90689 24 (by decide)).trans (by rw [pi90689,hd])
  have pi91737 : primeCount 91737 = 8864 := by
    have hd : countDiff 90713 1024 = 84 := by decide +kernel
    exact (count_add 90713 1024 (by decide)).trans (by rw [pi90713,hd])
  have pi91820 : primeCount 91820 = 8872 := by
    have hd : countDiff 91737 83 = 8 := by decide +kernel
    exact (count_add 91737 83 (by decide)).trans (by rw [pi91737,hd])
  have n61910 : Cert 61910 400395 400398 110334 := certify 61910 110334369920000000000000 110334370010000000000000 24009303840000000000000 24009303940000000000000 400395 400398 110334 (by decide +kernel)
  have n62748 : Cert 62748 405253 405256 110468 := certify 62748 110468819790000000000000 110468819880000000000000 24021482100000000000000 24021482200000000000000 405253 405256 110468 (by decide +kernel)
  have n63576 : Cert 63576 410047 410050 110599 := certify 63576 110599913150000000000000 110599913240000000000000 24033342060000000000000 24033342160000000000000 410047 410050 110599 (by decide +kernel)
  have n64393 : Cert 64393 414772 414775 110727 := certify 64393 110727602060000000000000 110727602150000000000000 24044880520000000000000 24044880620000000000000 414772 414775 110727 (by decide +kernel)
  have n65222 : Cert 65222 419561 419564 110855 := certify 65222 110855521100000000000000 110855521190000000000000 24056426440000000000000 24056426540000000000000 419561 419564 110855 (by decide +kernel)
  have n66041 : Cert 66041 424287 424290 110980 := certify 66041 110980310360000000000000 110980310450000000000000 24067677040000000000000 24067677140000000000000 424287 424290 110980 (by decide +kernel)
  have n66906 : Cert 66906 429272 429275 111110 := certify 66906 111110439240000000000000 111110439330000000000000 24079395570000000000000 24079395670000000000000 429272 429275 111110 (by decide +kernel)
  have n67716 : Cert 67716 433935 433938 111230 := certify 67716 111230777630000000000000 111230777720000000000000 24090220230000000000000 24090220330000000000000 433935 433938 111230 (by decide +kernel)
  have n68582 : Cert 68582 438915 438918 111357 := certify 68582 111357853840000000000000 111357853930000000000000 24101638270000000000000 24101638360000000000000 438915 438918 111357 (by decide +kernel)
  have n69438 : Cert 69438 443832 443835 111481 := certify 69438 111481895430000000000000 111481895520000000000000 24112771070000000000000 24112771170000000000000 443832 443835 111481 (by decide +kernel)
  have n70262 : Cert 70262 448560 448563 111599 := certify 70262 111599863870000000000000 111599863960000000000000 24123347330000000000000 24123347420000000000000 448560 448563 111599 (by decide +kernel)
  have n71075 : Cert 71075 453220 453223 111714 := certify 71075 111714909320000000000000 111714909410000000000000 24133650760000000000000 24133650860000000000000 453220 453223 111714 (by decide +kernel)
  have n71911 : Cert 71911 458007 458010 111831 := certify 71911 111831845180000000000000 111831845270000000000000 24144112630000000000000 24144112730000000000000 458007 458010 111831 (by decide +kernel)
  have n72815 : Cert 72815 463177 463180 111956 := certify 72815 111956772520000000000000 111956772610000000000000 24155277400000000000000 24155277490000000000000 463177 463180 111956 (by decide +kernel)
  have n73721 : Cert 73721 468354 468357 112080 := certify 73721 112080429720000000000000 112080429810000000000000 24166316390000000000000 24166316480000000000000 468354 468357 112080 (by decide +kernel)
  have n74651 : Cert 74651 473661 473664 112205 := certify 74651 112205791940000000000000 112205792030000000000000 24177495160000000000000 24177495260000000000000 473661 473664 112205 (by decide +kernel)
  have n75570 : Cert 75570 478900 478903 112328 := certify 75570 112328146540000000000000 112328146630000000000000 24188393700000000000000 24188393800000000000000 478900 478903 112328 (by decide +kernel)
  have n76513 : Cert 76513 484270 484273 112452 := certify 76513 112452159360000000000000 112452159450000000000000 24199427840000000000000 24199427930000000000000 484270 484273 112452 (by decide +kernel)
  have n77457 : Cert 77457 489640 489643 112574 := certify 77457 112574782180000000000000 112574782270000000000000 24210326340000000000000 24210326440000000000000 489640 489643 112574 (by decide +kernel)
  have n78380 : Cert 78380 494884 494887 112693 := certify 78380 112693240670000000000000 112693240760000000000000 24220843450000000000000 24220843550000000000000 494884 494887 112693 (by decide +kernel)
  have n79359 : Cert 79359 500441 500444 112817 := certify 79359 112817371370000000000000 112817371460000000000000 24231852310000000000000 24231852410000000000000 500441 500444 112817 (by decide +kernel)
  have n80306 : Cert 80306 505811 505814 112935 := certify 80306 112935996120000000000000 112935996210000000000000 24242361550000000000000 24242361650000000000000 505811 505814 112935 (by decide +kernel)
  have n81288 : Cert 81288 511372 511375 113057 := certify 81288 113057536790000000000000 113057536880000000000000 24253117670000000000000 24253117770000000000000 511372 511375 113057 (by decide +kernel)
  have n82328 : Cert 82328 517256 517259 113184 := certify 82328 113184665430000000000000 113184665520000000000000 24264355950000000000000 24264356040000000000000 517256 517259 113184 (by decide +kernel)
  have n83415 : Cert 83415 523399 523402 113315 := certify 83415 113315834240000000000000 113315834330000000000000 24275938160000000000000 24275938260000000000000 523399 523402 113315 (by decide +kernel)
  have n84480 : Cert 84480 529411 529414 113442 := certify 84480 113442700940000000000000 113442701030000000000000 24287127740000000000000 24287127840000000000000 529411 529414 113442 (by decide +kernel)
  have n85547 : Cert 85547 535427 535430 113568 := certify 85547 113568212070000000000000 113568212160000000000000 24298185460000000000000 24298185560000000000000 535427 535430 113568 (by decide +kernel)
  have n86581 : Cert 86581 541251 541254 113688 := certify 86581 113688356660000000000000 113688356750000000000000 24308758940000000000000 24308759040000000000000 541251 541254 113688 (by decide +kernel)
  have n87660 : Cert 87660 547322 547325 113812 := certify 87660 113812209690000000000000 113812209780000000000000 24319647090000000000000 24319647190000000000000 547322 547325 113812 (by decide +kernel)
  have n88731 : Cert 88731 553341 553344 113933 := certify 88731 113933645950000000000000 113933646040000000000000 24330311280000000000000 24330311380000000000000 553341 553344 113933 (by decide +kernel)
  have n89665 : Cert 89665 558585 558588 114038 := certify 89665 114038357780000000000000 114038357870000000000000 24339497660000000000000 24339497760000000000000 558585 558588 114038 (by decide +kernel)
  have n90713 : Cert 90713 564464 564467 114154 := certify 90713 114154559510000000000000 114154559600000000000000 24349682180000000000000 24349682280000000000000 564464 564467 114154 (by decide +kernel)
  have n91820 : Cert 91820 570667 570670 114275 := certify 91820 114275854130000000000000 114275854220000000000000 24360302010000000000000 24360302110000000000000 570667 570670 114275 (by decide +kernel)
  have c61910 : Closed constant 61910 62748 := cell 61910 62748 400395 400398 110334 405253 405256 110468 6223 6297 6987 24881 n61910 n62748 pi61910 pi62748 (by decide)
  have c62748 : Closed constant 62748 63576 := cell 62748 63576 405253 405256 110468 410047 410050 110599 6297 6370 7043 25049 n62748 n63576 pi62748 pi63576 (by decide)
  have c63576 : Closed constant 63576 64393 := cell 63576 64393 410047 410050 110599 414772 414775 110727 6370 6444 7098 25214 n63576 n64393 pi63576 pi64393 (by decide)
  have c64393 : Closed constant 64393 65222 := cell 64393 65222 414772 414775 110727 419561 419564 110855 6444 6517 7151 25375 n64393 n65222 pi64393 pi65222 (by decide)
  have c65222 : Closed constant 65222 66041 := cell 65222 66041 419561 419564 110855 424287 424290 110980 6517 6594 7206 25538 n65222 n66041 pi65222 pi66041 (by decide)
  have c66041 : Closed constant 66041 66906 := cell 66041 66906 424287 424290 110980 429272 429275 111110 6594 6666 7259 25698 n66041 n66906 pi66041 pi66906 (by decide)
  have c66906 : Closed constant 66906 67716 := cell 66906 67716 429272 429275 111110 433935 433938 111230 6666 6743 7315 25866 n66906 n67716 pi66906 pi67716 (by decide)
  have c67716 : Closed constant 67716 68582 := cell 67716 68582 433935 433938 111230 438915 438918 111357 6743 6819 7367 26022 n67716 n68582 pi67716 pi68582 (by decide)
  have c68582 : Closed constant 68582 69438 := cell 68582 69438 438915 438918 111357 443832 443835 111481 6819 6892 7423 26188 n68582 n69438 pi68582 pi69438 (by decide)
  have c69438 : Closed constant 69438 70262 := cell 69438 70262 443832 443835 111481 448560 448563 111599 6892 6964 7477 26351 n69438 n70262 pi69438 pi70262 (by decide)
  have c70262 : Closed constant 70262 71075 := cell 70262 71075 448560 448563 111599 453220 453223 111714 6964 7038 7529 26506 n70262 n71075 pi70262 pi71075 (by decide)
  have c71075 : Closed constant 71075 71911 := cell 71075 71911 453220 453223 111714 458007 458010 111831 7038 7118 7580 26659 n71075 n71911 pi71075 pi71911 (by decide)
  have c71911 : Closed constant 71911 72815 := cell 71911 72815 458007 458010 111831 463177 463180 111956 7118 7198 7633 26816 n71911 n72815 pi71911 pi72815 (by decide)
  have c72815 : Closed constant 72815 73721 := cell 72815 73721 463177 463180 111956 468354 468357 112080 7198 7280 7689 26984 n72815 n73721 pi72815 pi73721 (by decide)
  have c73721 : Closed constant 73721 74651 := cell 73721 74651 468354 468357 112080 473661 473664 112205 7280 7361 7746 27151 n73721 n74651 pi73721 pi74651 (by decide)
  have c74651 : Closed constant 74651 75570 := cell 74651 75570 473661 473664 112205 478900 478903 112328 7361 7444 7803 27322 n74651 n75570 pi74651 pi75570 (by decide)
  have c75570 : Closed constant 75570 76513 := cell 75570 76513 478900 478903 112328 484270 484273 112452 7444 7527 7859 27489 n75570 n76513 pi75570 pi76513 (by decide)
  have c76513 : Closed constant 76513 77457 := cell 76513 77457 484270 484273 112452 489640 489643 112574 7527 7608 7917 27660 n76513 n77457 pi76513 pi77457 (by decide)
  have c77457 : Closed constant 77457 78380 := cell 77457 78380 489640 489643 112574 494884 494887 112693 7608 7694 7975 27831 n77457 n78380 pi77457 pi78380 (by decide)
  have c78380 : Closed constant 78380 79359 := cell 78380 79359 494884 494887 112693 500441 500444 112817 7694 7777 8030 27996 n78380 n79359 pi78380 pi79359 (by decide)
  have c79359 : Closed constant 79359 80306 := cell 79359 80306 500441 500444 112817 505811 505814 112935 7777 7863 8089 28170 n79359 n80306 pi79359 pi80306 (by decide)
  have c80306 : Closed constant 80306 81288 := cell 80306 81288 505811 505814 112935 511372 511375 113057 7863 7954 8146 28338 n80306 n81288 pi80306 pi81288 (by decide)
  have c81288 : Closed constant 81288 82328 := cell 81288 82328 511372 511375 113057 517256 517259 113184 7954 8049 8204 28511 n81288 n82328 pi81288 pi82328 (by decide)
  have c82328 : Closed constant 82328 83415 := cell 82328 83415 517256 517259 113184 523399 523402 113315 8049 8142 8266 28692 n82328 n83415 pi82328 pi83415 (by decide)
  have c83415 : Closed constant 83415 84480 := cell 83415 84480 523399 523402 113315 529411 529414 113442 8142 8235 8330 28881 n83415 n84480 pi83415 pi84480 (by decide)
  have c84480 : Closed constant 84480 85547 := cell 84480 85547 529411 529414 113442 535427 535430 113568 8235 8325 8392 29065 n84480 n85547 pi84480 pi85547 (by decide)
  have c85547 : Closed constant 85547 86581 := cell 85547 86581 535427 535430 113568 541251 541254 113688 8325 8419 8455 29248 n85547 n86581 pi85547 pi86581 (by decide)
  have c86581 : Closed constant 86581 87660 := cell 86581 87660 541251 541254 113688 547322 547325 113812 8419 8512 8514 29424 n86581 n87660 pi86581 pi87660 (by decide)
  have c87660 : Closed constant 87660 88731 := cell 87660 88731 547322 547325 113812 553341 553344 113933 8512 8593 8577 29607 n87660 n88731 pi87660 pi88731 (by decide)
  have c88731 : Closed constant 88731 89665 := cell 88731 89665 553341 553344 113933 558585 558588 114038 8593 8684 8638 29787 n88731 n89665 pi88731 pi89665 (by decide)
  have c89665 : Closed constant 89665 90713 := cell 89665 90713 558585 558588 114038 564464 564467 114154 8684 8780 8692 29944 n89665 n90713 pi89665 pi90713 (by decide)
  have c90713 : Closed constant 90713 91820 := cell 90713 91820 564464 564467 114154 570667 570670 114275 8780 8872 8751 30118 n90713 n91820 pi90713 pi91820 (by decide)
  exact ⟨pi91820,(SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join c61910 c62748) (SchoenfeldBridge.join c63576 c64393)) (SchoenfeldBridge.join (SchoenfeldBridge.join c65222 c66041) (SchoenfeldBridge.join c66906 c67716))) (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join c68582 c69438) (SchoenfeldBridge.join c70262 c71075)) (SchoenfeldBridge.join (SchoenfeldBridge.join c71911 c72815) (SchoenfeldBridge.join c73721 c74651)))) (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join c75570 c76513) (SchoenfeldBridge.join c77457 c78380)) (SchoenfeldBridge.join (SchoenfeldBridge.join c79359 c80306) (SchoenfeldBridge.join c81288 c82328))) (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join c83415 c84480) (SchoenfeldBridge.join c85547 c86581)) (SchoenfeldBridge.join (SchoenfeldBridge.join c87660 c88731) (SchoenfeldBridge.join c89665 c90713)))))⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem step91820 : Step 91820 132528 8872 12370 := by
  intro pi91820
  have pi92844 : primeCount 92844 = 8969 := by
    have hd : countDiff 91820 1024 = 97 := by decide +kernel
    exact (count_add 91820 1024 (by decide)).trans (by rw [pi91820,hd])
  have pi92883 : primeCount 92883 = 8974 := by
    have hd : countDiff 92844 39 = 5 := by decide +kernel
    exact (count_add 92844 39 (by decide)).trans (by rw [pi92844,hd])
  have pi93907 : primeCount 93907 = 9059 := by
    have hd : countDiff 92883 1024 = 85 := by decide +kernel
    exact (count_add 92883 1024 (by decide)).trans (by rw [pi92883,hd])
  have pi94061 : primeCount 94061 = 9075 := by
    have hd : countDiff 93907 154 = 16 := by decide +kernel
    exact (count_add 93907 154 (by decide)).trans (by rw [pi93907,hd])
  have pi95085 : primeCount 95085 = 9164 := by
    have hd : countDiff 94061 1024 = 89 := by decide +kernel
    exact (count_add 94061 1024 (by decide)).trans (by rw [pi94061,hd])
  have pi95230 : primeCount 95230 = 9179 := by
    have hd : countDiff 95085 145 = 15 := by decide +kernel
    exact (count_add 95085 145 (by decide)).trans (by rw [pi95085,hd])
  have pi96254 : primeCount 96254 = 9271 := by
    have hd : countDiff 95230 1024 = 92 := by decide +kernel
    exact (count_add 95230 1024 (by decide)).trans (by rw [pi95230,hd])
  have pi96435 : primeCount 96435 = 9286 := by
    have hd : countDiff 96254 181 = 15 := by decide +kernel
    exact (count_add 96254 181 (by decide)).trans (by rw [pi96254,hd])
  have pi97459 : primeCount 97459 = 9373 := by
    have hd : countDiff 96435 1024 = 87 := by decide +kernel
    exact (count_add 96435 1024 (by decide)).trans (by rw [pi96435,hd])
  have pi97675 : primeCount 97675 = 9392 := by
    have hd : countDiff 97459 216 = 19 := by decide +kernel
    exact (count_add 97459 216 (by decide)).trans (by rw [pi97459,hd])
  have pi98699 : primeCount 98699 = 9474 := by
    have hd : countDiff 97675 1024 = 82 := by decide +kernel
    exact (count_add 97675 1024 (by decide)).trans (by rw [pi97675,hd])
  have pi98906 : primeCount 98906 = 9494 := by
    have hd : countDiff 98699 207 = 20 := by decide +kernel
    exact (count_add 98699 207 (by decide)).trans (by rw [pi98699,hd])
  have pi99930 : primeCount 99930 = 9588 := by
    have hd : countDiff 98906 1024 = 94 := by decide +kernel
    exact (count_add 98906 1024 (by decide)).trans (by rw [pi98906,hd])
  have pi100092 : primeCount 100092 = 9598 := by
    have hd : countDiff 99930 162 = 10 := by decide +kernel
    exact (count_add 99930 162 (by decide)).trans (by rw [pi99930,hd])
  have pi101116 : primeCount 101116 = 9683 := by
    have hd : countDiff 100092 1024 = 85 := by decide +kernel
    exact (count_add 100092 1024 (by decide)).trans (by rw [pi100092,hd])
  have pi101302 : primeCount 101302 = 9702 := by
    have hd : countDiff 101116 186 = 19 := by decide +kernel
    exact (count_add 101116 186 (by decide)).trans (by rw [pi101116,hd])
  have pi102326 : primeCount 102326 = 9800 := by
    have hd : countDiff 101302 1024 = 98 := by decide +kernel
    exact (count_add 101302 1024 (by decide)).trans (by rw [pi101302,hd])
  have pi102513 : primeCount 102513 = 9815 := by
    have hd : countDiff 102326 187 = 15 := by decide +kernel
    exact (count_add 102326 187 (by decide)).trans (by rw [pi102326,hd])
  have pi103537 : primeCount 103537 = 9892 := by
    have hd : countDiff 102513 1024 = 77 := by decide +kernel
    exact (count_add 102513 1024 (by decide)).trans (by rw [pi102513,hd])
  have pi103829 : primeCount 103829 = 9916 := by
    have hd : countDiff 103537 292 = 24 := by decide +kernel
    exact (count_add 103537 292 (by decide)).trans (by rw [pi103537,hd])
  have pi104853 : primeCount 104853 = 10012 := by
    have hd : countDiff 103829 1024 = 96 := by decide +kernel
    exact (count_add 103829 1024 (by decide)).trans (by rw [pi103829,hd])
  have pi105009 : primeCount 105009 = 10024 := by
    have hd : countDiff 104853 156 = 12 := by decide +kernel
    exact (count_add 104853 156 (by decide)).trans (by rw [pi104853,hd])
  have pi106033 : primeCount 106033 = 10110 := by
    have hd : countDiff 105009 1024 = 86 := by decide +kernel
    exact (count_add 105009 1024 (by decide)).trans (by rw [pi105009,hd])
  have pi106270 : primeCount 106270 = 10126 := by
    have hd : countDiff 106033 237 = 16 := by decide +kernel
    exact (count_add 106033 237 (by decide)).trans (by rw [pi106033,hd])
  have pi107294 : primeCount 107294 = 10222 := by
    have hd : countDiff 106270 1024 = 96 := by decide +kernel
    exact (count_add 106270 1024 (by decide)).trans (by rw [pi106270,hd])
  have pi107463 : primeCount 107463 = 10232 := by
    have hd : countDiff 107294 169 = 10 := by decide +kernel
    exact (count_add 107294 169 (by decide)).trans (by rw [pi107294,hd])
  have pi108487 : primeCount 108487 = 10317 := by
    have hd : countDiff 107463 1024 = 85 := by decide +kernel
    exact (count_add 107463 1024 (by decide)).trans (by rw [pi107463,hd])
  have pi108703 : primeCount 108703 = 10333 := by
    have hd : countDiff 108487 216 = 16 := by decide +kernel
    exact (count_add 108487 216 (by decide)).trans (by rw [pi108487,hd])
  have pi109727 : primeCount 109727 = 10429 := by
    have hd : countDiff 108703 1024 = 96 := by decide +kernel
    exact (count_add 108703 1024 (by decide)).trans (by rw [pi108703,hd])
  have pi109887 : primeCount 109887 = 10444 := by
    have hd : countDiff 109727 160 = 15 := by decide +kernel
    exact (count_add 109727 160 (by decide)).trans (by rw [pi109727,hd])
  have pi110911 : primeCount 110911 = 10525 := by
    have hd : countDiff 109887 1024 = 81 := by decide +kernel
    exact (count_add 109887 1024 (by decide)).trans (by rw [pi109887,hd])
  have pi111187 : primeCount 111187 = 10550 := by
    have hd : countDiff 110911 276 = 25 := by decide +kernel
    exact (count_add 110911 276 (by decide)).trans (by rw [pi110911,hd])
  have pi112211 : primeCount 112211 = 10637 := by
    have hd : countDiff 111187 1024 = 87 := by decide +kernel
    exact (count_add 111187 1024 (by decide)).trans (by rw [pi111187,hd])
  have pi112431 : primeCount 112431 = 10660 := by
    have hd : countDiff 112211 220 = 23 := by decide +kernel
    exact (count_add 112211 220 (by decide)).trans (by rw [pi112211,hd])
  have pi113455 : primeCount 113455 = 10747 := by
    have hd : countDiff 112431 1024 = 87 := by decide +kernel
    exact (count_add 112431 1024 (by decide)).trans (by rw [pi112431,hd])
  have pi113723 : primeCount 113723 = 10765 := by
    have hd : countDiff 113455 268 = 18 := by decide +kernel
    exact (count_add 113455 268 (by decide)).trans (by rw [pi113455,hd])
  have pi114747 : primeCount 114747 = 10850 := by
    have hd : countDiff 113723 1024 = 85 := by decide +kernel
    exact (count_add 113723 1024 (by decide)).trans (by rw [pi113723,hd])
  have pi114958 : primeCount 114958 = 10868 := by
    have hd : countDiff 114747 211 = 18 := by decide +kernel
    exact (count_add 114747 211 (by decide)).trans (by rw [pi114747,hd])
  have pi115982 : primeCount 115982 = 10963 := by
    have hd : countDiff 114958 1024 = 95 := by decide +kernel
    exact (count_add 114958 1024 (by decide)).trans (by rw [pi114958,hd])
  have pi116170 : primeCount 116170 = 10977 := by
    have hd : countDiff 115982 188 = 14 := by decide +kernel
    exact (count_add 115982 188 (by decide)).trans (by rw [pi115982,hd])
  have pi117194 : primeCount 117194 = 11061 := by
    have hd : countDiff 116170 1024 = 84 := by decide +kernel
    exact (count_add 116170 1024 (by decide)).trans (by rw [pi116170,hd])
  have pi117454 : primeCount 117454 = 11084 := by
    have hd : countDiff 117194 260 = 23 := by decide +kernel
    exact (count_add 117194 260 (by decide)).trans (by rw [pi117194,hd])
  have pi118478 : primeCount 118478 = 11173 := by
    have hd : countDiff 117454 1024 = 89 := by decide +kernel
    exact (count_add 117454 1024 (by decide)).trans (by rw [pi117454,hd])
  have pi118715 : primeCount 118715 = 11191 := by
    have hd : countDiff 118478 237 = 18 := by decide +kernel
    exact (count_add 118478 237 (by decide)).trans (by rw [pi118478,hd])
  have pi119739 : primeCount 119739 = 11276 := by
    have hd : countDiff 118715 1024 = 85 := by decide +kernel
    exact (count_add 118715 1024 (by decide)).trans (by rw [pi118715,hd])
  have pi119978 : primeCount 119978 = 11298 := by
    have hd : countDiff 119739 239 = 22 := by decide +kernel
    exact (count_add 119739 239 (by decide)).trans (by rw [pi119739,hd])
  have pi121002 : primeCount 121002 = 11390 := by
    have hd : countDiff 119978 1024 = 92 := by decide +kernel
    exact (count_add 119978 1024 (by decide)).trans (by rw [pi119978,hd])
  have pi121241 : primeCount 121241 = 11408 := by
    have hd : countDiff 121002 239 = 18 := by decide +kernel
    exact (count_add 121002 239 (by decide)).trans (by rw [pi121002,hd])
  have pi122265 : primeCount 122265 = 11501 := by
    have hd : countDiff 121241 1024 = 93 := by decide +kernel
    exact (count_add 121241 1024 (by decide)).trans (by rw [pi121241,hd])
  have pi122541 : primeCount 122541 = 11527 := by
    have hd : countDiff 122265 276 = 26 := by decide +kernel
    exact (count_add 122265 276 (by decide)).trans (by rw [pi122265,hd])
  have pi123565 : primeCount 123565 = 11612 := by
    have hd : countDiff 122541 1024 = 85 := by decide +kernel
    exact (count_add 122541 1024 (by decide)).trans (by rw [pi122541,hd])
  have pi123948 : primeCount 123948 = 11645 := by
    have hd : countDiff 123565 383 = 33 := by decide +kernel
    exact (count_add 123565 383 (by decide)).trans (by rw [pi123565,hd])
  have pi124972 : primeCount 124972 = 11730 := by
    have hd : countDiff 123948 1024 = 85 := by decide +kernel
    exact (count_add 123948 1024 (by decide)).trans (by rw [pi123948,hd])
  have pi125345 : primeCount 125345 = 11764 := by
    have hd : countDiff 124972 373 = 34 := by decide +kernel
    exact (count_add 124972 373 (by decide)).trans (by rw [pi124972,hd])
  have pi126369 : primeCount 126369 = 11853 := by
    have hd : countDiff 125345 1024 = 89 := by decide +kernel
    exact (count_add 125345 1024 (by decide)).trans (by rw [pi125345,hd])
  have pi126755 : primeCount 126755 = 11885 := by
    have hd : countDiff 126369 386 = 32 := by decide +kernel
    exact (count_add 126369 386 (by decide)).trans (by rw [pi126369,hd])
  have pi127779 : primeCount 127779 = 11969 := by
    have hd : countDiff 126755 1024 = 84 := by decide +kernel
    exact (count_add 126755 1024 (by decide)).trans (by rw [pi126755,hd])
  have pi128191 : primeCount 128191 = 12000 := by
    have hd : countDiff 127779 412 = 31 := by decide +kernel
    exact (count_add 127779 412 (by decide)).trans (by rw [pi127779,hd])
  have pi129215 : primeCount 129215 = 12094 := by
    have hd : countDiff 128191 1024 = 94 := by decide +kernel
    exact (count_add 128191 1024 (by decide)).trans (by rw [pi128191,hd])
  have pi129557 : primeCount 129557 = 12127 := by
    have hd : countDiff 129215 342 = 33 := by decide +kernel
    exact (count_add 129215 342 (by decide)).trans (by rw [pi129215,hd])
  have pi130581 : primeCount 130581 = 12212 := by
    have hd : countDiff 129557 1024 = 85 := by decide +kernel
    exact (count_add 129557 1024 (by decide)).trans (by rw [pi129557,hd])
  have pi131065 : primeCount 131065 = 12250 := by
    have hd : countDiff 130581 484 = 38 := by decide +kernel
    exact (count_add 130581 484 (by decide)).trans (by rw [pi130581,hd])
  have pi132089 : primeCount 132089 = 12333 := by
    have hd : countDiff 131065 1024 = 83 := by decide +kernel
    exact (count_add 131065 1024 (by decide)).trans (by rw [pi131065,hd])
  have pi132528 : primeCount 132528 = 12370 := by
    have hd : countDiff 132089 439 = 37 := by decide +kernel
    exact (count_add 132089 439 (by decide)).trans (by rw [pi132089,hd])
  have n91820 : Cert 91820 570667 570670 114275 := certify 91820 114275854130000000000000 114275854220000000000000 24360302010000000000000 24360302110000000000000 570667 570670 114275 (by decide +kernel)
  have n92883 : Cert 92883 576617 576620 114390 := certify 92883 114390959110000000000000 114390959200000000000000 24370369500000000000000 24370369590000000000000 576617 576620 114390 (by decide +kernel)
  have n94061 : Cert 94061 583204 583207 114516 := certify 94061 114516987820000000000000 114516987910000000000000 24381380800000000000000 24381380900000000000000 583204 583207 114516 (by decide +kernel)
  have n95230 : Cert 95230 589734 589737 114640 := certify 95230 114640502930000000000000 114640503020000000000000 24392160730000000000000 24392160830000000000000 589734 589737 114640 (by decide +kernel)
  have n96435 : Cert 96435 596457 596460 114766 := certify 96435 114766244810000000000000 114766244900000000000000 24403123080000000000000 24403123180000000000000 596457 596460 114766 (by decide +kernel)
  have n97675 : Cert 97675 603369 603372 114894 := certify 97675 114894009150000000000000 114894009240000000000000 24414249460000000000000 24414249560000000000000 603369 603372 114894 (by decide +kernel)
  have n98906 : Cert 98906 610222 610225 115019 := certify 98906 115019251790000000000000 115019251880000000000000 24425144240000000000000 24425144340000000000000 610222 610225 115019 (by decide +kernel)
  have n100092 : Cert 100092 616818 616821 115138 := certify 100092 115138450380000000000000 115138450470000000000000 24435502230000000000000 24435502330000000000000 616818 616821 115138 (by decide +kernel)
  have n101302 : Cert 101302 623540 623543 115258 := certify 101302 115258614290000000000000 115258614380000000000000 24445933260000000000000 24445933360000000000000 623540 623543 115258 (by decide +kernel)
  have n102513 : Cert 102513 630261 630264 115377 := certify 102513 115377448940000000000000 115377449030000000000000 24456238210000000000000 24456238310000000000000 630261 630264 115377 (by decide +kernel)
  have n103829 : Cert 103829 637557 637560 115505 := certify 103829 115505005900000000000000 115505005990000000000000 24467287730000000000000 24467287820000000000000 637557 637560 115505 (by decide +kernel)
  have n105009 : Cert 105009 644092 644095 115618 := certify 105009 115618013350000000000000 115618013440000000000000 24477066710000000000000 24477066810000000000000 644092 644095 115618 (by decide +kernel)
  have n106270 : Cert 106270 651068 651071 115737 := certify 106270 115737383000000000000000 115737383090000000000000 24487385870000000000000 24487385970000000000000 651068 651071 115737 (by decide +kernel)
  have n107463 : Cert 107463 657662 657665 115849 := certify 107463 115849018770000000000000 115849018860000000000000 24497026840000000000000 24497026930000000000000 657662 657665 115849 (by decide +kernel)
  have n108703 : Cert 108703 664509 664512 115963 := certify 108703 115963746670000000000000 115963746760000000000000 24506925160000000000000 24506925260000000000000 664509 664512 115963 (by decide +kernel)
  have n109887 : Cert 109887 671040 671043 116072 := certify 109887 116072078400000000000000 116072078490000000000000 24516262660000000000000 24516262760000000000000 671040 671043 116072 (by decide +kernel)
  have n111187 : Cert 111187 678205 678208 116189 := certify 111187 116189687430000000000000 116189687520000000000000 24526389950000000000000 24526390040000000000000 678205 678208 116189 (by decide +kernel)
  have n112431 : Cert 112431 685054 685057 116300 := certify 112431 116300949750000000000000 116300949840000000000000 24535961280000000000000 24535961380000000000000 685054 685057 116300 (by decide +kernel)
  have n113723 : Cert 113723 692160 692163 116415 := certify 113723 116415209420000000000000 116415209510000000000000 24545780940000000000000 24545781040000000000000 692160 692163 116415 (by decide +kernel)
  have n114958 : Cert 114958 698946 698949 116523 := certify 114958 116523221190000000000000 116523221280000000000000 24555054790000000000000 24555054890000000000000 698946 698949 116523 (by decide +kernel)
  have n116170 : Cert 116170 705600 705603 116628 := certify 116170 116628099100000000000000 116628099190000000000000 24564051350000000000000 24564051440000000000000 705600 705603 116628 (by decide +kernel)
  have n117454 : Cert 117454 712643 712646 116738 := certify 117454 116738020420000000000000 116738020510000000000000 24573471850000000000000 24573471950000000000000 712643 712646 116738 (by decide +kernel)
  have n118715 : Cert 118715 719553 719556 116844 := certify 118715 116844809370000000000000 116844809460000000000000 24582615410000000000000 24582615510000000000000 719553 719556 116844 (by decide +kernel)
  have n119978 : Cert 119978 726468 726471 116950 := certify 119978 116950636670000000000000 116950636760000000000000 24591668390000000000000 24591668490000000000000 726468 726471 116950 (by decide +kernel)
  have n121241 : Cert 121241 733376 733379 117055 := certify 121241 117055355750000000000000 117055355840000000000000 24600618510000000000000 24600618610000000000000 733376 733379 117055 (by decide +kernel)
  have n122541 : Cert 122541 740481 740484 117162 := certify 122541 117162009420000000000000 117162009510000000000000 24609725750000000000000 24609725850000000000000 740481 740484 117162 (by decide +kernel)
  have n123948 : Cert 123948 748163 748166 117276 := certify 123948 117276173970000000000000 117276174060000000000000 24619465170000000000000 24619465270000000000000 748163 748166 117276 (by decide +kernel)
  have n125345 : Cert 125345 755783 755786 117388 := certify 125345 117388252100000000000000 117388252190000000000000 24629017380000000000000 24629017470000000000000 755783 755786 117388 (by decide +kernel)
  have n126755 : Cert 126755 763467 763470 117500 := certify 126755 117500113640000000000000 117500113730000000000000 24638542030000000000000 24638542130000000000000 763467 763470 117500 (by decide +kernel)
  have n128191 : Cert 128191 771284 771287 117612 := certify 128191 117612766140000000000000 117612766230000000000000 24648124880000000000000 24648124970000000000000 771284 771287 117612 (by decide +kernel)
  have n129557 : Cert 129557 778714 778717 117718 := certify 129557 117718762130000000000000 117718762220000000000000 24657133100000000000000 24657133200000000000000 778714 778717 117718 (by decide +kernel)
  have n131065 : Cert 131065 786909 786912 117834 := certify 131065 117834486580000000000000 117834486670000000000000 24666958860000000000000 24666958960000000000000 786909 786912 117834 (by decide +kernel)
  have n132528 : Cert 132528 794851 794854 117945 := certify 132528 117945492180000000000000 117945492270000000000000 24676374900000000000000 24676374990000000000000 794851 794854 117945 (by decide +kernel)
  have c91820 : Closed constant 91820 92883 := cell 91820 92883 570667 570670 114275 576617 576620 114390 8872 8974 8814 30301 n91820 n92883 pi91820 pi92883 (by decide)
  have c92883 : Closed constant 92883 94061 := cell 92883 94061 576617 576620 114390 583204 583207 114516 8974 9075 8873 30476 n92883 n94061 pi92883 pi94061 (by decide)
  have c94061 : Closed constant 94061 95230 := cell 94061 95230 583204 583207 114516 589734 589737 114640 9075 9179 8939 30669 n94061 n95230 pi94061 pi95230 (by decide)
  have c95230 : Closed constant 95230 96435 := cell 95230 96435 589734 589737 114640 596457 596460 114766 9179 9286 9004 30859 n95230 n96435 pi95230 pi96435 (by decide)
  have c96435 : Closed constant 96435 97675 := cell 96435 97675 596457 596460 114766 603369 603372 114894 9286 9392 9071 31053 n96435 n97675 pi96435 pi97675 (by decide)
  have c97675 : Closed constant 97675 98906 := cell 97675 98906 603369 603372 114894 610222 610225 115019 9392 9494 9139 31252 n97675 n98906 pi97675 pi98906 (by decide)
  have c98906 : Closed constant 98906 100092 := cell 98906 100092 610222 610225 115019 616818 616821 115138 9494 9598 9207 31449 n98906 n100092 pi98906 pi100092 (by decide)
  have c100092 : Closed constant 100092 101302 := cell 100092 101302 616818 616821 115138 623540 623543 115258 9598 9702 9272 31637 n100092 n101302 pi100092 pi101302 (by decide)
  have c101302 : Closed constant 101302 102513 := cell 101302 102513 623540 623543 115258 630261 630264 115377 9702 9815 9337 31827 n101302 n102513 pi101302 pi102513 (by decide)
  have c102513 : Closed constant 102513 103829 := cell 102513 103829 630261 630264 115377 637557 637560 115505 9815 9916 9402 32017 n102513 n103829 pi102513 pi103829 (by decide)
  have c103829 : Closed constant 103829 105009 := cell 103829 105009 637557 637560 115505 644092 644095 115618 9916 10024 9473 32222 n103829 n105009 pi103829 pi105009 (by decide)
  have c105009 : Closed constant 105009 106270 := cell 105009 106270 644092 644095 115618 651068 651071 115737 10024 10126 9536 32405 n105009 n106270 pi105009 pi106270 (by decide)
  have c106270 : Closed constant 106270 107463 := cell 106270 107463 651068 651071 115737 657662 657665 115849 10126 10232 9603 32599 n106270 n107463 pi106270 pi107463 (by decide)
  have c107463 : Closed constant 107463 108703 := cell 107463 108703 657662 657665 115849 664509 664512 115963 10232 10333 9666 32781 n107463 n108703 pi107463 pi108703 (by decide)
  have c108703 : Closed constant 108703 109887 := cell 108703 109887 664509 664512 115963 671040 671043 116072 10333 10444 9732 32970 n108703 n109887 pi108703 pi109887 (by decide)
  have c109887 : Closed constant 109887 111187 := cell 109887 111187 671040 671043 116072 678205 678208 116189 10444 10550 9794 33149 n109887 n111187 pi109887 pi111187 (by decide)
  have c111187 : Closed constant 111187 112431 := cell 111187 112431 678205 678208 116189 685054 685057 116300 10550 10660 9861 33344 n111187 n112431 pi111187 pi112431 (by decide)
  have c112431 : Closed constant 112431 113723 := cell 112431 113723 685054 685057 116300 692160 692163 116415 10660 10765 9926 33530 n112431 n113723 pi112431 pi113723 (by decide)
  have c113723 : Closed constant 113723 114958 := cell 113723 114958 692160 692163 116415 698946 698949 116523 10765 10868 9992 33722 n113723 n114958 pi113723 pi114958 (by decide)
  have c114958 : Closed constant 114958 116170 := cell 114958 116170 698946 698949 116523 705600 705603 116628 10868 10977 10056 33905 n114958 n116170 pi114958 pi116170 (by decide)
  have c116170 : Closed constant 116170 117454 := cell 116170 117454 705600 705603 116628 712643 712646 116738 10977 11084 10118 34083 n116170 n117454 pi116170 pi117454 (by decide)
  have c117454 : Closed constant 117454 118715 := cell 117454 118715 712643 712646 116738 719553 719556 116844 11084 11191 10183 34271 n117454 n118715 pi117454 pi118715 (by decide)
  have c118715 : Closed constant 118715 119978 := cell 118715 119978 719553 719556 116844 726468 726471 116950 11191 11298 10247 34455 n118715 n119978 pi118715 pi119978 (by decide)
  have c119978 : Closed constant 119978 121241 := cell 119978 121241 726468 726471 116950 733376 733379 117055 11298 11408 10311 34637 n119978 n121241 pi119978 pi121241 (by decide)
  have c121241 : Closed constant 121241 122541 := cell 121241 122541 733376 733379 117055 740481 740484 117162 11408 11527 10374 34819 n121241 n122541 pi121241 pi122541 (by decide)
  have c122541 : Closed constant 122541 123948 := cell 122541 123948 740481 740484 117162 748163 748166 117276 11527 11645 10439 35005 n122541 n123948 pi122541 pi123948 (by decide)
  have c123948 : Closed constant 123948 125345 := cell 123948 125345 748163 748166 117276 755783 755786 117388 11645 11764 10509 35206 n123948 n125345 pi123948 pi125345 (by decide)
  have c125345 : Closed constant 125345 126755 := cell 125345 126755 755783 755786 117388 763467 763470 117500 11764 11885 10578 35404 n125345 n126755 pi125345 pi126755 (by decide)
  have c126755 : Closed constant 126755 128191 := cell 126755 128191 763467 763470 117500 771284 771287 117612 11885 12000 10648 35602 n126755 n128191 pi126755 pi128191 (by decide)
  have c128191 : Closed constant 128191 129557 := cell 128191 129557 771284 771287 117612 778714 778717 117718 12000 12127 10718 35803 n128191 n129557 pi128191 pi129557 (by decide)
  have c129557 : Closed constant 129557 131065 := cell 129557 131065 778714 778717 117718 786909 786912 117834 12127 12250 10785 35994 n129557 n131065 pi129557 pi131065 (by decide)
  have c131065 : Closed constant 131065 132528 := cell 131065 132528 786909 786912 117834 794851 794854 117945 12250 12370 10858 36202 n131065 n132528 pi131065 pi132528 (by decide)
  exact ⟨pi132528,(SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join c91820 c92883) (SchoenfeldBridge.join c94061 c95230)) (SchoenfeldBridge.join (SchoenfeldBridge.join c96435 c97675) (SchoenfeldBridge.join c98906 c100092))) (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join c101302 c102513) (SchoenfeldBridge.join c103829 c105009)) (SchoenfeldBridge.join (SchoenfeldBridge.join c106270 c107463) (SchoenfeldBridge.join c108703 c109887)))) (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join c111187 c112431) (SchoenfeldBridge.join c113723 c114958)) (SchoenfeldBridge.join (SchoenfeldBridge.join c116170 c117454) (SchoenfeldBridge.join c118715 c119978))) (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join c121241 c122541) (SchoenfeldBridge.join c123948 c125345)) (SchoenfeldBridge.join (SchoenfeldBridge.join c126755 c128191) (SchoenfeldBridge.join c129557 c131065)))))⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem step132528 : Step 132528 185476 12370 16783 := by
  intro pi132528
  have pi133552 : primeCount 133552 = 12461 := by
    have hd : countDiff 132528 1024 = 91 := by decide +kernel
    exact (count_add 132528 1024 (by decide)).trans (by rw [pi132528,hd])
  have pi133957 : primeCount 133957 = 12490 := by
    have hd : countDiff 133552 405 = 29 := by decide +kernel
    exact (count_add 133552 405 (by decide)).trans (by rw [pi133552,hd])
  have pi134981 : primeCount 134981 = 12574 := by
    have hd : countDiff 133957 1024 = 84 := by decide +kernel
    exact (count_add 133957 1024 (by decide)).trans (by rw [pi133957,hd])
  have pi135387 : primeCount 135387 = 12609 := by
    have hd : countDiff 134981 406 = 35 := by decide +kernel
    exact (count_add 134981 406 (by decide)).trans (by rw [pi134981,hd])
  have pi136411 : primeCount 136411 = 12704 := by
    have hd : countDiff 135387 1024 = 95 := by decide +kernel
    exact (count_add 135387 1024 (by decide)).trans (by rw [pi135387,hd])
  have pi136807 : primeCount 136807 = 12741 := by
    have hd : countDiff 136411 396 = 37 := by decide +kernel
    exact (count_add 136411 396 (by decide)).trans (by rw [pi136411,hd])
  have pi137831 : primeCount 137831 = 12827 := by
    have hd : countDiff 136807 1024 = 86 := by decide +kernel
    exact (count_add 136807 1024 (by decide)).trans (by rw [pi136807,hd])
  have pi138381 : primeCount 138381 = 12873 := by
    have hd : countDiff 137831 550 = 46 := by decide +kernel
    exact (count_add 137831 550 (by decide)).trans (by rw [pi137831,hd])
  have pi139405 : primeCount 139405 = 12958 := by
    have hd : countDiff 138381 1024 = 85 := by decide +kernel
    exact (count_add 138381 1024 (by decide)).trans (by rw [pi138381,hd])
  have pi139958 : primeCount 139958 = 13004 := by
    have hd : countDiff 139405 553 = 46 := by decide +kernel
    exact (count_add 139405 553 (by decide)).trans (by rw [pi139405,hd])
  have pi140982 : primeCount 140982 = 13095 := by
    have hd : countDiff 139958 1024 = 91 := by decide +kernel
    exact (count_add 139958 1024 (by decide)).trans (by rw [pi139958,hd])
  have pi141525 : primeCount 141525 = 13140 := by
    have hd : countDiff 140982 543 = 45 := by decide +kernel
    exact (count_add 140982 543 (by decide)).trans (by rw [pi140982,hd])
  have pi142549 : primeCount 142549 = 13227 := by
    have hd : countDiff 141525 1024 = 87 := by decide +kernel
    exact (count_add 141525 1024 (by decide)).trans (by rw [pi141525,hd])
  have pi143152 : primeCount 143152 = 13274 := by
    have hd : countDiff 142549 603 = 47 := by decide +kernel
    exact (count_add 142549 603 (by decide)).trans (by rw [pi142549,hd])
  have pi144176 : primeCount 144176 = 13356 := by
    have hd : countDiff 143152 1024 = 82 := by decide +kernel
    exact (count_add 143152 1024 (by decide)).trans (by rw [pi143152,hd])
  have pi144758 : primeCount 144758 = 13403 := by
    have hd : countDiff 144176 582 = 47 := by decide +kernel
    exact (count_add 144176 582 (by decide)).trans (by rw [pi144176,hd])
  have pi145782 : primeCount 145782 = 13490 := by
    have hd : countDiff 144758 1024 = 87 := by decide +kernel
    exact (count_add 144758 1024 (by decide)).trans (by rw [pi144758,hd])
  have pi146306 : primeCount 146306 = 13534 := by
    have hd : countDiff 145782 524 = 44 := by decide +kernel
    exact (count_add 145782 524 (by decide)).trans (by rw [pi145782,hd])
  have pi147330 : primeCount 147330 = 13619 := by
    have hd : countDiff 146306 1024 = 85 := by decide +kernel
    exact (count_add 146306 1024 (by decide)).trans (by rw [pi146306,hd])
  have pi147878 : primeCount 147878 = 13668 := by
    have hd : countDiff 147330 548 = 49 := by decide +kernel
    exact (count_add 147330 548 (by decide)).trans (by rw [pi147330,hd])
  have pi148902 : primeCount 148902 = 13747 := by
    have hd : countDiff 147878 1024 = 79 := by decide +kernel
    exact (count_add 147878 1024 (by decide)).trans (by rw [pi147878,hd])
  have pi149487 : primeCount 149487 = 13803 := by
    have hd : countDiff 148902 585 = 56 := by decide +kernel
    exact (count_add 148902 585 (by decide)).trans (by rw [pi148902,hd])
  have pi150511 : primeCount 150511 = 13892 := by
    have hd : countDiff 149487 1024 = 89 := by decide +kernel
    exact (count_add 149487 1024 (by decide)).trans (by rw [pi149487,hd])
  have pi151110 : primeCount 151110 = 13941 := by
    have hd : countDiff 150511 599 = 49 := by decide +kernel
    exact (count_add 150511 599 (by decide)).trans (by rw [pi150511,hd])
  have pi152134 : primeCount 152134 = 14036 := by
    have hd : countDiff 151110 1024 = 95 := by decide +kernel
    exact (count_add 151110 1024 (by decide)).trans (by rw [pi151110,hd])
  have pi152770 : primeCount 152770 = 14087 := by
    have hd : countDiff 152134 636 = 51 := by decide +kernel
    exact (count_add 152134 636 (by decide)).trans (by rw [pi152134,hd])
  have pi153794 : primeCount 153794 = 14173 := by
    have hd : countDiff 152770 1024 = 86 := by decide +kernel
    exact (count_add 152770 1024 (by decide)).trans (by rw [pi152770,hd])
  have pi154528 : primeCount 154528 = 14233 := by
    have hd : countDiff 153794 734 = 60 := by decide +kernel
    exact (count_add 153794 734 (by decide)).trans (by rw [pi153794,hd])
  have pi155552 : primeCount 155552 = 14318 := by
    have hd : countDiff 154528 1024 = 85 := by decide +kernel
    exact (count_add 154528 1024 (by decide)).trans (by rw [pi154528,hd])
  have pi156288 : primeCount 156288 = 14380 := by
    have hd : countDiff 155552 736 = 62 := by decide +kernel
    exact (count_add 155552 736 (by decide)).trans (by rw [pi155552,hd])
  have pi157312 : primeCount 157312 = 14468 := by
    have hd : countDiff 156288 1024 = 88 := by decide +kernel
    exact (count_add 156288 1024 (by decide)).trans (by rw [pi156288,hd])
  have pi158062 : primeCount 158062 = 14526 := by
    have hd : countDiff 157312 750 = 58 := by decide +kernel
    exact (count_add 157312 750 (by decide)).trans (by rw [pi157312,hd])
  have pi159086 : primeCount 159086 = 14604 := by
    have hd : countDiff 158062 1024 = 78 := by decide +kernel
    exact (count_add 158062 1024 (by decide)).trans (by rw [pi158062,hd])
  have pi159825 : primeCount 159825 = 14671 := by
    have hd : countDiff 159086 739 = 67 := by decide +kernel
    exact (count_add 159086 739 (by decide)).trans (by rw [pi159086,hd])
  have pi160849 : primeCount 160849 = 14757 := by
    have hd : countDiff 159825 1024 = 86 := by decide +kernel
    exact (count_add 159825 1024 (by decide)).trans (by rw [pi159825,hd])
  have pi161578 : primeCount 161578 = 14816 := by
    have hd : countDiff 160849 729 = 59 := by decide +kernel
    exact (count_add 160849 729 (by decide)).trans (by rw [pi160849,hd])
  have pi162602 : primeCount 162602 = 14895 := by
    have hd : countDiff 161578 1024 = 79 := by decide +kernel
    exact (count_add 161578 1024 (by decide)).trans (by rw [pi161578,hd])
  have pi163332 : primeCount 163332 = 14959 := by
    have hd : countDiff 162602 730 = 64 := by decide +kernel
    exact (count_add 162602 730 (by decide)).trans (by rw [pi162602,hd])
  have pi164356 : primeCount 164356 = 15045 := by
    have hd : countDiff 163332 1024 = 86 := by decide +kernel
    exact (count_add 163332 1024 (by decide)).trans (by rw [pi163332,hd])
  have pi165064 : primeCount 165064 = 15099 := by
    have hd : countDiff 164356 708 = 54 := by decide +kernel
    exact (count_add 164356 708 (by decide)).trans (by rw [pi164356,hd])
  have pi166088 : primeCount 166088 = 15180 := by
    have hd : countDiff 165064 1024 = 81 := by decide +kernel
    exact (count_add 165064 1024 (by decide)).trans (by rw [pi165064,hd])
  have pi166761 : primeCount 166761 = 15233 := by
    have hd : countDiff 166088 673 = 53 := by decide +kernel
    exact (count_add 166088 673 (by decide)).trans (by rw [pi166088,hd])
  have pi167785 : primeCount 167785 = 15323 := by
    have hd : countDiff 166761 1024 = 90 := by decide +kernel
    exact (count_add 166761 1024 (by decide)).trans (by rw [pi166761,hd])
  have pi168387 : primeCount 168387 = 15365 := by
    have hd : countDiff 167785 602 = 42 := by decide +kernel
    exact (count_add 167785 602 (by decide)).trans (by rw [pi167785,hd])
  have pi169411 : primeCount 169411 = 15447 := by
    have hd : countDiff 168387 1024 = 82 := by decide +kernel
    exact (count_add 168387 1024 (by decide)).trans (by rw [pi168387,hd])
  have pi169990 : primeCount 169990 = 15496 := by
    have hd : countDiff 169411 579 = 49 := by decide +kernel
    exact (count_add 169411 579 (by decide)).trans (by rw [pi169411,hd])
  have pi171014 : primeCount 171014 = 15585 := by
    have hd : countDiff 169990 1024 = 89 := by decide +kernel
    exact (count_add 169990 1024 (by decide)).trans (by rw [pi169990,hd])
  have pi171581 : primeCount 171581 = 15630 := by
    have hd : countDiff 171014 567 = 45 := by decide +kernel
    exact (count_add 171014 567 (by decide)).trans (by rw [pi171014,hd])
  have pi172605 : primeCount 172605 = 15720 := by
    have hd : countDiff 171581 1024 = 90 := by decide +kernel
    exact (count_add 171581 1024 (by decide)).trans (by rw [pi171581,hd])
  have pi173210 : primeCount 173210 = 15771 := by
    have hd : countDiff 172605 605 = 51 := by decide +kernel
    exact (count_add 172605 605 (by decide)).trans (by rw [pi172605,hd])
  have pi174234 : primeCount 174234 = 15853 := by
    have hd : countDiff 173210 1024 = 82 := by decide +kernel
    exact (count_add 173210 1024 (by decide)).trans (by rw [pi173210,hd])
  have pi174924 : primeCount 174924 = 15910 := by
    have hd : countDiff 174234 690 = 57 := by decide +kernel
    exact (count_add 174234 690 (by decide)).trans (by rw [pi174234,hd])
  have pi175948 : primeCount 175948 = 15985 := by
    have hd : countDiff 174924 1024 = 75 := by decide +kernel
    exact (count_add 174924 1024 (by decide)).trans (by rw [pi174924,hd])
  have pi176617 : primeCount 176617 = 16055 := by
    have hd : countDiff 175948 669 = 70 := by decide +kernel
    exact (count_add 175948 669 (by decide)).trans (by rw [pi175948,hd])
  have pi177641 : primeCount 177641 = 16131 := by
    have hd : countDiff 176617 1024 = 76 := by decide +kernel
    exact (count_add 176617 1024 (by decide)).trans (by rw [pi176617,hd])
  have pi178383 : primeCount 178383 = 16190 := by
    have hd : countDiff 177641 742 = 59 := by decide +kernel
    exact (count_add 177641 742 (by decide)).trans (by rw [pi177641,hd])
  have pi179407 : primeCount 179407 = 16283 := by
    have hd : countDiff 178383 1024 = 93 := by decide +kernel
    exact (count_add 178383 1024 (by decide)).trans (by rw [pi178383,hd])
  have pi180030 : primeCount 180030 = 16345 := by
    have hd : countDiff 179407 623 = 62 := by decide +kernel
    exact (count_add 179407 623 (by decide)).trans (by rw [pi179407,hd])
  have pi181054 : primeCount 181054 = 16418 := by
    have hd : countDiff 180030 1024 = 73 := by decide +kernel
    exact (count_add 180030 1024 (by decide)).trans (by rw [pi180030,hd])
  have pi181920 : primeCount 181920 = 16485 := by
    have hd : countDiff 181054 866 = 67 := by decide +kernel
    exact (count_add 181054 866 (by decide)).trans (by rw [pi181054,hd])
  have pi182944 : primeCount 182944 = 16578 := by
    have hd : countDiff 181920 1024 = 93 := by decide +kernel
    exact (count_add 181920 1024 (by decide)).trans (by rw [pi181920,hd])
  have pi183632 : primeCount 183632 = 16636 := by
    have hd : countDiff 182944 688 = 58 := by decide +kernel
    exact (count_add 182944 688 (by decide)).trans (by rw [pi182944,hd])
  have pi184656 : primeCount 184656 = 16718 := by
    have hd : countDiff 183632 1024 = 82 := by decide +kernel
    exact (count_add 183632 1024 (by decide)).trans (by rw [pi183632,hd])
  have pi185476 : primeCount 185476 = 16783 := by
    have hd : countDiff 184656 820 = 65 := by decide +kernel
    exact (count_add 184656 820 (by decide)).trans (by rw [pi184656,hd])
  have n132528 : Cert 132528 794851 794854 117945 := certify 132528 117945492180000000000000 117945492270000000000000 24676374900000000000000 24676374990000000000000 794851 794854 117945 (by decide +kernel)
  have n133957 : Cert 133957 802602 802605 118052 := certify 133957 118052741270000000000000 118052741360000000000000 24685463870000000000000 24685463970000000000000 802602 802605 118052 (by decide +kernel)
  have n135387 : Cert 135387 810351 810354 118158 := certify 135387 118158926190000000000000 118158926280000000000000 24694454530000000000000 24694454630000000000000 810351 810354 118158 (by decide +kernel)
  have n136807 : Cert 136807 818039 818042 118263 := certify 136807 118263264480000000000000 118263264570000000000000 24703280970000000000000 24703281070000000000000 818039 818042 118263 (by decide +kernel)
  have n138381 : Cert 138381 826552 826555 118377 := certify 138381 118377660250000000000000 118377660340000000000000 24712949270000000000000 24712949370000000000000 826552 826555 118377 (by decide +kernel)
  have n139958 : Cert 139958 835074 835077 118490 := certify 139958 118490976520000000000000 118490976610000000000000 24722517130000000000000 24722517220000000000000 835074 835077 118490 (by decide +kernel)
  have n141525 : Cert 141525 843534 843537 118602 := certify 141525 118602316540000000000000 118602316630000000000000 24731909210000000000000 24731909310000000000000 843534 843537 118602 (by decide +kernel)
  have n143152 : Cert 143152 852309 852312 118716 := certify 143152 118716622770000000000000 118716622860000000000000 24741542350000000000000 24741542440000000000000 852309 852312 118716 (by decide +kernel)
  have n144758 : Cert 144758 860963 860966 118828 := certify 144758 118828186570000000000000 118828186660000000000000 24750935420000000000000 24750935520000000000000 860963 860966 118828 (by decide +kernel)
  have n146306 : Cert 146306 869297 869300 118934 := certify 146306 118934555930000000000000 118934556020000000000000 24759882940000000000000 24759883040000000000000 869297 869300 118934 (by decide +kernel)
  have n147878 : Cert 147878 877752 877755 119041 := certify 147878 119041428840000000000000 119041428930000000000000 24768864770000000000000 24768864860000000000000 877752 877755 119041 (by decide +kernel)
  have n149487 : Cert 149487 886399 886402 119149 := certify 149487 119149647070000000000000 119149647160000000000000 24777951440000000000000 24777951540000000000000 886399 886402 119149 (by decide +kernel)
  have n151110 : Cert 151110 895113 895116 119257 := certify 151110 119257633230000000000000 119257633320000000000000 24787010410000000000000 24787010500000000000000 895113 895116 119257 (by decide +kernel)
  have n152770 : Cert 152770 904017 904020 119366 := certify 152770 119366887970000000000000 119366888060000000000000 24796167450000000000000 24796167550000000000000 904017 904020 119366 (by decide +kernel)
  have n154528 : Cert 154528 913438 913441 119481 := certify 154528 119481305840000000000000 119481305930000000000000 24805748250000000000000 24805748350000000000000 913438 913441 119481 (by decide +kernel)
  have n156288 : Cert 156288 922861 922864 119594 := certify 156288 119594557340000000000000 119594557430000000000000 24815222360000000000000 24815222460000000000000 922861 922864 119594 (by decide +kernel)
  have n158062 : Cert 158062 932350 932353 119707 := certify 158062 119707426360000000000000 119707426450000000000000 24824655550000000000000 24824655640000000000000 932350 932353 119707 (by decide +kernel)
  have n159825 : Cert 159825 941771 941774 119818 := certify 159825 119818347410000000000000 119818347500000000000000 24833917270000000000000 24833917370000000000000 941771 941774 119818 (by decide +kernel)
  have n161578 : Cert 161578 951130 951133 119927 := certify 161578 119927432730000000000000 119927432820000000000000 24843017350000000000000 24843017450000000000000 951130 951133 119927 (by decide +kernel)
  have n163332 : Cert 163332 960487 960490 120035 := certify 163332 120035402140000000000000 120035402230000000000000 24852016200000000000000 24852016290000000000000 960487 960490 120035 (by decide +kernel)
  have n165064 : Cert 165064 969717 969720 120140 := certify 165064 120140885520000000000000 120140885610000000000000 24860800030000000000000 24860800120000000000000 969717 969720 120140 (by decide +kernel)
  have n166761 : Cert 166761 978753 978756 120243 := certify 166761 120243169240000000000000 120243169330000000000000 24869310050000000000000 24869310150000000000000 978753 978756 120243 (by decide +kernel)
  have n168387 : Cert 168387 987404 987407 120340 := certify 168387 120340201760000000000000 120340201850000000000000 24877376490000000000000 24877376590000000000000 987404 987407 120340 (by decide +kernel)
  have n169990 : Cert 169990 995926 995929 120434 := certify 169990 120434948860000000000000 120434948950000000000000 24885246660000000000000 24885246760000000000000 995926 995929 120434 (by decide +kernel)
  have n171581 : Cert 171581 1004378 1004381 120528 := certify 171581 120528107330000000000000 120528107420000000000000 24892978840000000000000 24892978940000000000000 1004378 1004381 120528 (by decide +kernel)
  have n173210 : Cert 173210 1013024 1013027 120622 := certify 173210 120622600060000000000000 120622600150000000000000 24900815660000000000000 24900815760000000000000 1013024 1013027 120622 (by decide +kernel)
  have n174924 : Cert 174924 1022114 1022117 120721 := certify 174924 120721068680000000000000 120721068770000000000000 24908975690000000000000 24908975790000000000000 1022114 1022117 120721 (by decide +kernel)
  have n176617 : Cert 176617 1031086 1031089 120817 := certify 176617 120817388210000000000000 120817388300000000000000 24916951200000000000000 24916951300000000000000 1031086 1031089 120817 (by decide +kernel)
  have n178383 : Cert 178383 1040437 1040440 120916 := certify 178383 120916881990000000000000 120916882080000000000000 24925182860000000000000 24925182960000000000000 1040437 1040440 120916 (by decide +kernel)
  have n180030 : Cert 180030 1049151 1049154 121008 := certify 180030 121008787780000000000000 121008787870000000000000 24932780720000000000000 24932780810000000000000 1049151 1049154 121008 (by decide +kernel)
  have n181920 : Cert 181920 1059143 1059146 121113 := certify 181920 121113223040000000000000 121113223130000000000000 24941407380000000000000 24941407480000000000000 1059143 1059146 121113 (by decide +kernel)
  have n183632 : Cert 183632 1068186 1068189 121206 := certify 183632 121206890290000000000000 121206890380000000000000 24949138250000000000000 24949138350000000000000 1068186 1068189 121206 (by decide +kernel)
  have n185476 : Cert 185476 1077919 1077922 121306 := certify 185476 121306807680000000000000 121306807770000000000000 24957378400000000000000 24957378490000000000000 1077919 1077922 121306 (by decide +kernel)
  have c132528 : Closed constant 132528 133957 := cell 132528 133957 794851 794854 117945 802602 802605 118052 12370 12490 10929 36404 n132528 n133957 pi132528 pi133957 (by decide)
  have c133957 : Closed constant 133957 135387 := cell 133957 135387 802602 802605 118052 810351 810354 118158 12490 12609 10998 36600 n133957 n135387 pi133957 pi135387 (by decide)
  have c135387 : Closed constant 135387 136807 := cell 135387 136807 810351 810354 118158 818039 818042 118263 12609 12741 11066 36794 n135387 n136807 pi135387 pi136807 (by decide)
  have c136807 : Closed constant 136807 138381 := cell 136807 138381 818039 818042 118263 826552 826555 118377 12741 12873 11134 36987 n136807 n138381 pi136807 pi138381 (by decide)
  have c138381 : Closed constant 138381 139958 := cell 138381 139958 826552 826555 118377 835074 835077 118490 12873 13004 11208 37199 n138381 n139958 pi138381 pi139958 (by decide)
  have c139958 : Closed constant 139958 141525 := cell 139958 141525 835074 835077 118490 843534 843537 118602 13004 13140 11283 37410 n139958 n141525 pi139958 pi141525 (by decide)
  have c141525 : Closed constant 141525 143152 := cell 141525 143152 843534 843537 118602 852309 852312 118716 13140 13274 11357 37619 n141525 n143152 pi141525 pi143152 (by decide)
  have c143152 : Closed constant 143152 144758 := cell 143152 144758 852309 852312 118716 860963 860966 118828 13274 13403 11433 37835 n143152 n144758 pi143152 pi144758 (by decide)
  have c144758 : Closed constant 144758 146306 := cell 144758 146306 860963 860966 118828 869297 869300 118934 13403 13534 11508 38047 n144758 n146306 pi144758 pi146306 (by decide)
  have c146306 : Closed constant 146306 147878 := cell 146306 147878 869297 869300 118934 877752 877755 119041 13534 13668 11579 38249 n146306 n147878 pi146306 pi147878 (by decide)
  have c147878 : Closed constant 147878 149487 := cell 147878 149487 877752 877755 119041 886399 886402 119149 13668 13803 11652 38454 n147878 n149487 pi147878 pi149487 (by decide)
  have c149487 : Closed constant 149487 151110 := cell 149487 151110 886399 886402 119149 895113 895116 119257 13803 13941 11726 38663 n149487 n151110 pi149487 pi151110 (by decide)
  have c151110 : Closed constant 151110 152770 := cell 151110 152770 895113 895116 119257 904017 904020 119366 13941 14087 11800 38872 n151110 n152770 pi151110 pi152770 (by decide)
  have c152770 : Closed constant 152770 154528 := cell 152770 154528 904017 904020 119366 913438 913441 119481 14087 14233 11875 39085 n152770 n154528 pi152770 pi154528 (by decide)
  have c154528 : Closed constant 154528 156288 := cell 154528 156288 913438 913441 119481 922861 922864 119594 14233 14380 11955 39310 n154528 n156288 pi154528 pi156288 (by decide)
  have c156288 : Closed constant 156288 158062 := cell 156288 158062 922861 922864 119594 932350 932353 119707 14380 14526 12034 39533 n156288 n158062 pi156288 pi158062 (by decide)
  have c158062 : Closed constant 158062 159825 := cell 158062 159825 932350 932353 119707 941771 941774 119818 14526 14671 12114 39757 n158062 n159825 pi158062 pi159825 (by decide)
  have c159825 : Closed constant 159825 161578 := cell 159825 161578 941771 941774 119818 951130 951133 119927 14671 14816 12192 39978 n159825 n161578 pi159825 pi161578 (by decide)
  have c161578 : Closed constant 161578 163332 := cell 161578 163332 951130 951133 119927 960487 960490 120035 14816 14959 12270 40196 n161578 n163332 pi161578 pi163332 (by decide)
  have c163332 : Closed constant 163332 165064 := cell 163332 165064 960487 960490 120035 969717 969720 120140 14959 15099 12348 40414 n163332 n165064 pi163332 pi165064 (by decide)
  have c165064 : Closed constant 165064 166761 := cell 165064 166761 969717 969720 120140 978753 978756 120243 15099 15233 12424 40628 n165064 n166761 pi165064 pi166761 (by decide)
  have c166761 : Closed constant 166761 168387 := cell 166761 168387 978753 978756 120243 987404 987407 120340 15233 15365 12498 40836 n166761 n168387 pi166761 pi168387 (by decide)
  have c168387 : Closed constant 168387 169990 := cell 168387 169990 987404 987407 120340 995926 995929 120434 15365 15496 12569 41034 n168387 n169990 pi168387 pi169990 (by decide)
  have c169990 : Closed constant 169990 171581 := cell 169990 171581 995926 995929 120434 1004378 1004381 120528 15496 15630 12639 41229 n169990 n171581 pi169990 pi171581 (by decide)
  have c171581 : Closed constant 171581 173210 := cell 171581 173210 1004378 1004381 120528 1013024 1013027 120622 15630 15771 12708 41422 n171581 n173210 pi171581 pi173210 (by decide)
  have c173210 : Closed constant 173210 174924 := cell 173210 174924 1013024 1013027 120622 1022114 1022117 120721 15771 15910 12778 41618 n173210 n174924 pi173210 pi174924 (by decide)
  have c174924 : Closed constant 174924 176617 := cell 174924 176617 1022114 1022117 120721 1031086 1031089 120817 15910 16055 12851 41823 n174924 n176617 pi174924 pi176617 (by decide)
  have c176617 : Closed constant 176617 178383 := cell 176617 178383 1031086 1031089 120817 1040437 1040440 120916 16055 16190 12924 42025 n176617 n178383 pi176617 pi178383 (by decide)
  have c178383 : Closed constant 178383 180030 := cell 178383 180030 1040437 1040440 120916 1049151 1049154 121008 16190 16345 12999 42235 n178383 n180030 pi178383 pi180030 (by decide)
  have c180030 : Closed constant 180030 181920 := cell 180030 181920 1049151 1049154 121008 1059143 1059146 121113 16345 16485 13068 42429 n180030 n181920 pi180030 pi181920 (by decide)
  have c181920 : Closed constant 181920 183632 := cell 181920 183632 1059143 1059146 121113 1068186 1068189 121206 16485 16636 13149 42652 n181920 n183632 pi181920 pi183632 (by decide)
  have c183632 : Closed constant 183632 185476 := cell 183632 185476 1068186 1068189 121206 1077919 1077922 121306 16636 16783 13220 42852 n183632 n185476 pi183632 pi185476 (by decide)
  exact ⟨pi185476,(SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join c132528 c133957) (SchoenfeldBridge.join c135387 c136807)) (SchoenfeldBridge.join (SchoenfeldBridge.join c138381 c139958) (SchoenfeldBridge.join c141525 c143152))) (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join c144758 c146306) (SchoenfeldBridge.join c147878 c149487)) (SchoenfeldBridge.join (SchoenfeldBridge.join c151110 c152770) (SchoenfeldBridge.join c154528 c156288)))) (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join c158062 c159825) (SchoenfeldBridge.join c161578 c163332)) (SchoenfeldBridge.join (SchoenfeldBridge.join c165064 c166761) (SchoenfeldBridge.join c168387 c169990))) (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join c171581 c173210) (SchoenfeldBridge.join c174924 c176617)) (SchoenfeldBridge.join (SchoenfeldBridge.join c178383 c180030) (SchoenfeldBridge.join c181920 c183632)))))⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem step185476 : Step 185476 253279 16783 22296 := by
  intro pi185476
  have pi186500 : primeCount 186500 = 16879 := by
    have hd : countDiff 185476 1024 = 96 := by decide +kernel
    exact (count_add 185476 1024 (by decide)).trans (by rw [pi185476,hd])
  have pi187274 : primeCount 187274 = 16944 := by
    have hd : countDiff 186500 774 = 65 := by decide +kernel
    exact (count_add 186500 774 (by decide)).trans (by rw [pi186500,hd])
  have pi188298 : primeCount 188298 = 17020 := by
    have hd : countDiff 187274 1024 = 76 := by decide +kernel
    exact (count_add 187274 1024 (by decide)).trans (by rw [pi187274,hd])
  have pi189244 : primeCount 189244 = 17099 := by
    have hd : countDiff 188298 946 = 79 := by decide +kernel
    exact (count_add 188298 946 (by decide)).trans (by rw [pi188298,hd])
  have pi190268 : primeCount 190268 = 17185 := by
    have hd : countDiff 189244 1024 = 86 := by decide +kernel
    exact (count_add 189244 1024 (by decide)).trans (by rw [pi189244,hd])
  have pi191144 : primeCount 191144 = 17259 := by
    have hd : countDiff 190268 876 = 74 := by decide +kernel
    exact (count_add 190268 876 (by decide)).trans (by rw [pi190268,hd])
  have pi192168 : primeCount 192168 = 17341 := by
    have hd : countDiff 191144 1024 = 82 := by decide +kernel
    exact (count_add 191144 1024 (by decide)).trans (by rw [pi191144,hd])
  have pi193105 : primeCount 193105 = 17424 := by
    have hd : countDiff 192168 937 = 83 := by decide +kernel
    exact (count_add 192168 937 (by decide)).trans (by rw [pi192168,hd])
  have pi194129 : primeCount 194129 = 17511 := by
    have hd : countDiff 193105 1024 = 87 := by decide +kernel
    exact (count_add 193105 1024 (by decide)).trans (by rw [pi193105,hd])
  have pi195130 : primeCount 195130 = 17585 := by
    have hd : countDiff 194129 1001 = 74 := by decide +kernel
    exact (count_add 194129 1001 (by decide)).trans (by rw [pi194129,hd])
  have pi196154 : primeCount 196154 = 17669 := by
    have hd : countDiff 195130 1024 = 84 := by decide +kernel
    exact (count_add 195130 1024 (by decide)).trans (by rw [pi195130,hd])
  have pi197108 : primeCount 197108 = 17744 := by
    have hd : countDiff 196154 954 = 75 := by decide +kernel
    exact (count_add 196154 954 (by decide)).trans (by rw [pi196154,hd])
  have pi198132 : primeCount 198132 = 17832 := by
    have hd : countDiff 197108 1024 = 88 := by decide +kernel
    exact (count_add 197108 1024 (by decide)).trans (by rw [pi197108,hd])
  have pi199062 : primeCount 199062 = 17912 := by
    have hd : countDiff 198132 930 = 80 := by decide +kernel
    exact (count_add 198132 930 (by decide)).trans (by rw [pi198132,hd])
  have pi200086 : primeCount 200086 = 17992 := by
    have hd : countDiff 199062 1024 = 80 := by decide +kernel
    exact (count_add 199062 1024 (by decide)).trans (by rw [pi199062,hd])
  have pi201110 : primeCount 201110 = 18069 := by
    have hd : countDiff 200086 1024 = 77 := by decide +kernel
    exact (count_add 200086 1024 (by decide)).trans (by rw [pi200086,hd])
  have pi201128 : primeCount 201128 = 18071 := by
    have hd : countDiff 201110 18 = 2 := by decide +kernel
    exact (count_add 201110 18 (by decide)).trans (by rw [pi201110,hd])
  have pi202152 : primeCount 202152 = 18161 := by
    have hd : countDiff 201128 1024 = 90 := by decide +kernel
    exact (count_add 201128 1024 (by decide)).trans (by rw [pi201128,hd])
  have pi203086 : primeCount 203086 = 18232 := by
    have hd : countDiff 202152 934 = 71 := by decide +kernel
    exact (count_add 202152 934 (by decide)).trans (by rw [pi202152,hd])
  have pi204110 : primeCount 204110 = 18313 := by
    have hd : countDiff 203086 1024 = 81 := by decide +kernel
    exact (count_add 203086 1024 (by decide)).trans (by rw [pi203086,hd])
  have pi205070 : primeCount 205070 = 18387 := by
    have hd : countDiff 204110 960 = 74 := by decide +kernel
    exact (count_add 204110 960 (by decide)).trans (by rw [pi204110,hd])
  have pi206094 : primeCount 206094 = 18475 := by
    have hd : countDiff 205070 1024 = 88 := by decide +kernel
    exact (count_add 205070 1024 (by decide)).trans (by rw [pi205070,hd])
  have pi206982 : primeCount 206982 = 18546 := by
    have hd : countDiff 206094 888 = 71 := by decide +kernel
    exact (count_add 206094 888 (by decide)).trans (by rw [pi206094,hd])
  have pi208006 : primeCount 208006 = 18636 := by
    have hd : countDiff 206982 1024 = 90 := by decide +kernel
    exact (count_add 206982 1024 (by decide)).trans (by rw [pi206982,hd])
  have pi208943 : primeCount 208943 = 18714 := by
    have hd : countDiff 208006 937 = 78 := by decide +kernel
    exact (count_add 208006 937 (by decide)).trans (by rw [pi208006,hd])
  have pi209967 : primeCount 209967 = 18803 := by
    have hd : countDiff 208943 1024 = 89 := by decide +kernel
    exact (count_add 208943 1024 (by decide)).trans (by rw [pi208943,hd])
  have pi210991 : primeCount 210991 = 18891 := by
    have hd : countDiff 209967 1024 = 88 := by decide +kernel
    exact (count_add 209967 1024 (by decide)).trans (by rw [pi209967,hd])
  have pi211017 : primeCount 211017 = 18892 := by
    have hd : countDiff 210991 26 = 1 := by decide +kernel
    exact (count_add 210991 26 (by decide)).trans (by rw [pi210991,hd])
  have pi212041 : primeCount 212041 = 18979 := by
    have hd : countDiff 211017 1024 = 87 := by decide +kernel
    exact (count_add 211017 1024 (by decide)).trans (by rw [pi211017,hd])
  have pi213065 : primeCount 213065 = 19050 := by
    have hd : countDiff 212041 1024 = 71 := by decide +kernel
    exact (count_add 212041 1024 (by decide)).trans (by rw [pi212041,hd])
  have pi213216 : primeCount 213216 = 19064 := by
    have hd : countDiff 213065 151 = 14 := by decide +kernel
    exact (count_add 213065 151 (by decide)).trans (by rw [pi213065,hd])
  have pi214240 : primeCount 214240 = 19150 := by
    have hd : countDiff 213216 1024 = 86 := by decide +kernel
    exact (count_add 213216 1024 (by decide)).trans (by rw [pi213216,hd])
  have pi215264 : primeCount 215264 = 19229 := by
    have hd : countDiff 214240 1024 = 79 := by decide +kernel
    exact (count_add 214240 1024 (by decide)).trans (by rw [pi214240,hd])
  have pi215344 : primeCount 215344 = 19235 := by
    have hd : countDiff 215264 80 = 6 := by decide +kernel
    exact (count_add 215264 80 (by decide)).trans (by rw [pi215264,hd])
  have pi216368 : primeCount 216368 = 19312 := by
    have hd : countDiff 215344 1024 = 77 := by decide +kernel
    exact (count_add 215344 1024 (by decide)).trans (by rw [pi215344,hd])
  have pi217392 : primeCount 217392 = 19398 := by
    have hd : countDiff 216368 1024 = 86 := by decide +kernel
    exact (count_add 216368 1024 (by decide)).trans (by rw [pi216368,hd])
  have pi217461 : primeCount 217461 = 19405 := by
    have hd : countDiff 217392 69 = 7 := by decide +kernel
    exact (count_add 217392 69 (by decide)).trans (by rw [pi217392,hd])
  have pi218485 : primeCount 218485 = 19481 := by
    have hd : countDiff 217461 1024 = 76 := by decide +kernel
    exact (count_add 217461 1024 (by decide)).trans (by rw [pi217461,hd])
  have pi219509 : primeCount 219509 = 19567 := by
    have hd : countDiff 218485 1024 = 86 := by decide +kernel
    exact (count_add 218485 1024 (by decide)).trans (by rw [pi218485,hd])
  have pi219566 : primeCount 219566 = 19572 := by
    have hd : countDiff 219509 57 = 5 := by decide +kernel
    exact (count_add 219509 57 (by decide)).trans (by rw [pi219509,hd])
  have pi220590 : primeCount 220590 = 19663 := by
    have hd : countDiff 219566 1024 = 91 := by decide +kernel
    exact (count_add 219566 1024 (by decide)).trans (by rw [pi219566,hd])
  have pi221614 : primeCount 221614 = 19744 := by
    have hd : countDiff 220590 1024 = 81 := by decide +kernel
    exact (count_add 220590 1024 (by decide)).trans (by rw [pi220590,hd])
  have pi221637 : primeCount 221637 = 19746 := by
    have hd : countDiff 221614 23 = 2 := by decide +kernel
    exact (count_add 221614 23 (by decide)).trans (by rw [pi221614,hd])
  have pi222661 : primeCount 222661 = 19830 := by
    have hd : countDiff 221637 1024 = 84 := by decide +kernel
    exact (count_add 221637 1024 (by decide)).trans (by rw [pi221637,hd])
  have pi223685 : primeCount 223685 = 19916 := by
    have hd : countDiff 222661 1024 = 86 := by decide +kernel
    exact (count_add 222661 1024 (by decide)).trans (by rw [pi222661,hd])
  have pi223795 : primeCount 223795 = 19923 := by
    have hd : countDiff 223685 110 = 7 := by decide +kernel
    exact (count_add 223685 110 (by decide)).trans (by rw [pi223685,hd])
  have pi224819 : primeCount 224819 = 20005 := by
    have hd : countDiff 223795 1024 = 82 := by decide +kernel
    exact (count_add 223795 1024 (by decide)).trans (by rw [pi223795,hd])
  have pi225843 : primeCount 225843 = 20092 := by
    have hd : countDiff 224819 1024 = 87 := by decide +kernel
    exact (count_add 224819 1024 (by decide)).trans (by rw [pi224819,hd])
  have pi225992 : primeCount 225992 = 20104 := by
    have hd : countDiff 225843 149 = 12 := by decide +kernel
    exact (count_add 225843 149 (by decide)).trans (by rw [pi225843,hd])
  have pi227016 : primeCount 227016 = 20181 := by
    have hd : countDiff 225992 1024 = 77 := by decide +kernel
    exact (count_add 225992 1024 (by decide)).trans (by rw [pi225992,hd])
  have pi228040 : primeCount 228040 = 20262 := by
    have hd : countDiff 227016 1024 = 81 := by decide +kernel
    exact (count_add 227016 1024 (by decide)).trans (by rw [pi227016,hd])
  have pi228241 : primeCount 228241 = 20278 := by
    have hd : countDiff 228040 201 = 16 := by decide +kernel
    exact (count_add 228040 201 (by decide)).trans (by rw [pi228040,hd])
  have pi229265 : primeCount 229265 = 20372 := by
    have hd : countDiff 228241 1024 = 94 := by decide +kernel
    exact (count_add 228241 1024 (by decide)).trans (by rw [pi228241,hd])
  have pi230289 : primeCount 230289 = 20462 := by
    have hd : countDiff 229265 1024 = 90 := by decide +kernel
    exact (count_add 229265 1024 (by decide)).trans (by rw [pi229265,hd])
  have pi230405 : primeCount 230405 = 20476 := by
    have hd : countDiff 230289 116 = 14 := by decide +kernel
    exact (count_add 230289 116 (by decide)).trans (by rw [pi230289,hd])
  have pi231429 : primeCount 231429 = 20552 := by
    have hd : countDiff 230405 1024 = 76 := by decide +kernel
    exact (count_add 230405 1024 (by decide)).trans (by rw [pi230405,hd])
  have pi232453 : primeCount 232453 = 20633 := by
    have hd : countDiff 231429 1024 = 81 := by decide +kernel
    exact (count_add 231429 1024 (by decide)).trans (by rw [pi231429,hd])
  have pi232867 : primeCount 232867 = 20665 := by
    have hd : countDiff 232453 414 = 32 := by decide +kernel
    exact (count_add 232453 414 (by decide)).trans (by rw [pi232453,hd])
  have pi233891 : primeCount 233891 = 20737 := by
    have hd : countDiff 232867 1024 = 72 := by decide +kernel
    exact (count_add 232867 1024 (by decide)).trans (by rw [pi232867,hd])
  have pi234915 : primeCount 234915 = 20824 := by
    have hd : countDiff 233891 1024 = 87 := by decide +kernel
    exact (count_add 233891 1024 (by decide)).trans (by rw [pi233891,hd])
  have pi235222 : primeCount 235222 = 20851 := by
    have hd : countDiff 234915 307 = 27 := by decide +kernel
    exact (count_add 234915 307 (by decide)).trans (by rw [pi234915,hd])
  have pi236246 : primeCount 236246 = 20923 := by
    have hd : countDiff 235222 1024 = 72 := by decide +kernel
    exact (count_add 235222 1024 (by decide)).trans (by rw [pi235222,hd])
  have pi237270 : primeCount 237270 = 21003 := by
    have hd : countDiff 236246 1024 = 80 := by decide +kernel
    exact (count_add 236246 1024 (by decide)).trans (by rw [pi236246,hd])
  have pi237540 : primeCount 237540 = 21020 := by
    have hd : countDiff 237270 270 = 17 := by decide +kernel
    exact (count_add 237270 270 (by decide)).trans (by rw [pi237270,hd])
  have pi238564 : primeCount 238564 = 21107 := by
    have hd : countDiff 237540 1024 = 87 := by decide +kernel
    exact (count_add 237540 1024 (by decide)).trans (by rw [pi237540,hd])
  have pi239588 : primeCount 239588 = 21189 := by
    have hd : countDiff 238564 1024 = 82 := by decide +kernel
    exact (count_add 238564 1024 (by decide)).trans (by rw [pi238564,hd])
  have pi239650 : primeCount 239650 = 21194 := by
    have hd : countDiff 239588 62 = 5 := by decide +kernel
    exact (count_add 239588 62 (by decide)).trans (by rw [pi239588,hd])
  have pi240674 : primeCount 240674 = 21274 := by
    have hd : countDiff 239650 1024 = 80 := by decide +kernel
    exact (count_add 239650 1024 (by decide)).trans (by rw [pi239650,hd])
  have pi241698 : primeCount 241698 = 21363 := by
    have hd : countDiff 240674 1024 = 89 := by decide +kernel
    exact (count_add 240674 1024 (by decide)).trans (by rw [pi240674,hd])
  have pi241821 : primeCount 241821 = 21373 := by
    have hd : countDiff 241698 123 = 10 := by decide +kernel
    exact (count_add 241698 123 (by decide)).trans (by rw [pi241698,hd])
  have pi242845 : primeCount 242845 = 21458 := by
    have hd : countDiff 241821 1024 = 85 := by decide +kernel
    exact (count_add 241821 1024 (by decide)).trans (by rw [pi241821,hd])
  have pi243869 : primeCount 243869 = 21537 := by
    have hd : countDiff 242845 1024 = 79 := by decide +kernel
    exact (count_add 242845 1024 (by decide)).trans (by rw [pi242845,hd])
  have pi244057 : primeCount 244057 = 21550 := by
    have hd : countDiff 243869 188 = 13 := by decide +kernel
    exact (count_add 243869 188 (by decide)).trans (by rw [pi243869,hd])
  have pi245081 : primeCount 245081 = 21638 := by
    have hd : countDiff 244057 1024 = 88 := by decide +kernel
    exact (count_add 244057 1024 (by decide)).trans (by rw [pi244057,hd])
  have pi246105 : primeCount 246105 = 21718 := by
    have hd : countDiff 245081 1024 = 80 := by decide +kernel
    exact (count_add 245081 1024 (by decide)).trans (by rw [pi245081,hd])
  have pi246269 : primeCount 246269 = 21734 := by
    have hd : countDiff 246105 164 = 16 := by decide +kernel
    exact (count_add 246105 164 (by decide)).trans (by rw [pi246105,hd])
  have pi247293 : primeCount 247293 = 21815 := by
    have hd : countDiff 246269 1024 = 81 := by decide +kernel
    exact (count_add 246269 1024 (by decide)).trans (by rw [pi246269,hd])
  have pi248317 : primeCount 248317 = 21906 := by
    have hd : countDiff 247293 1024 = 91 := by decide +kernel
    exact (count_add 247293 1024 (by decide)).trans (by rw [pi247293,hd])
  have pi248570 : primeCount 248570 = 21925 := by
    have hd : countDiff 248317 253 = 19 := by decide +kernel
    exact (count_add 248317 253 (by decide)).trans (by rw [pi248317,hd])
  have pi249594 : primeCount 249594 = 22014 := by
    have hd : countDiff 248570 1024 = 89 := by decide +kernel
    exact (count_add 248570 1024 (by decide)).trans (by rw [pi248570,hd])
  have pi250618 : primeCount 250618 = 22080 := by
    have hd : countDiff 249594 1024 = 66 := by decide +kernel
    exact (count_add 249594 1024 (by decide)).trans (by rw [pi249594,hd])
  have pi250961 : primeCount 250961 = 22110 := by
    have hd : countDiff 250618 343 = 30 := by decide +kernel
    exact (count_add 250618 343 (by decide)).trans (by rw [pi250618,hd])
  have pi251985 : primeCount 251985 = 22203 := by
    have hd : countDiff 250961 1024 = 93 := by decide +kernel
    exact (count_add 250961 1024 (by decide)).trans (by rw [pi250961,hd])
  have pi253009 : primeCount 253009 = 22282 := by
    have hd : countDiff 251985 1024 = 79 := by decide +kernel
    exact (count_add 251985 1024 (by decide)).trans (by rw [pi251985,hd])
  have pi253279 : primeCount 253279 = 22296 := by
    have hd : countDiff 253009 270 = 14 := by decide +kernel
    exact (count_add 253009 270 (by decide)).trans (by rw [pi253009,hd])
  have n185476 : Cert 185476 1077919 1077922 121306 := certify 185476 121306807680000000000000 121306807770000000000000 24957378400000000000000 24957378490000000000000 1077919 1077922 121306 (by decide +kernel)
  have n187274 : Cert 187274 1087401 1087404 121403 := certify 187274 121403280600000000000000 121403280690000000000000 24965328040000000000000 24965328140000000000000 1087401 1087404 121403 (by decide +kernel)
  have n189244 : Cert 189244 1097782 1097785 121507 := certify 189244 121507924620000000000000 121507924710000000000000 24973943860000000000000 24973943960000000000000 1097782 1097785 121507 (by decide +kernel)
  have n191144 : Cert 191144 1107786 1107789 121607 := certify 191144 121607823450000000000000 121607823540000000000000 24982162080000000000000 24982162170000000000000 1107786 1107789 121607 (by decide +kernel)
  have n193105 : Cert 193105 1118102 1118105 121709 := certify 193105 121709893570000000000000 121709893660000000000000 24990551940000000000000 24990552040000000000000 1118102 1118105 121709 (by decide +kernel)
  have n195130 : Cert 195130 1128745 1128748 121814 := certify 195130 121814212780000000000000 121814212870000000000000 24999119400000000000000 24999119500000000000000 1128745 1128748 121814 (by decide +kernel)
  have n197108 : Cert 197108 1139133 1139136 121915 := certify 197108 121915070760000000000000 121915070850000000000000 25007395640000000000000 25007395730000000000000 1139133 1139136 121915 (by decide +kernel)
  have n199062 : Cert 199062 1149387 1149390 122013 := certify 199062 122013716080000000000000 122013716170000000000000 25015483680000000000000 25015483780000000000000 1149387 1149390 122013 (by decide +kernel)
  have n201128 : Cert 201128 1160219 1160222 122116 := certify 201128 122116967960000000000000 122116968050000000000000 25023942420000000000000 25023942510000000000000 1160219 1160222 122116 (by decide +kernel)
  have n203086 : Cert 203086 1170476 1170479 122213 := certify 203086 122213848090000000000000 122213848180000000000000 25031872660000000000000 25031872760000000000000 1170476 1170479 122213 (by decide +kernel)
  have n205070 : Cert 205070 1180862 1180865 122311 := certify 205070 122311066590000000000000 122311066680000000000000 25039824280000000000000 25039824380000000000000 1180862 1180865 122311 (by decide +kernel)
  have n206982 : Cert 206982 1190863 1190866 122403 := certify 206982 122403871070000000000000 122403871160000000000000 25047408980000000000000 25047409080000000000000 1190863 1190866 122403 (by decide +kernel)
  have n208943 : Cert 208943 1201112 1201115 122498 := certify 208943 122498167620000000000000 122498167710000000000000 25055109740000000000000 25055109840000000000000 1201112 1201115 122498 (by decide +kernel)
  have n211017 : Cert 211017 1211944 1211947 122596 := certify 211017 122596939730000000000000 122596939820000000000000 25063169640000000000000 25063169740000000000000 1211944 1211947 122596 (by decide +kernel)
  have n213216 : Cert 213216 1223418 1223421 122700 := certify 213216 122700610110000000000000 122700610200000000000000 25071622270000000000000 25071622360000000000000 1223418 1223421 122700 (by decide +kernel)
  have n215344 : Cert 215344 1234513 1234516 122799 := certify 215344 122799920240000000000000 122799920330000000000000 25079712690000000000000 25079712780000000000000 1234513 1234516 122799 (by decide +kernel)
  have n217461 : Cert 217461 1245542 1245545 122897 := certify 217461 122897747990000000000000 122897748080000000000000 25087675950000000000000 25087676050000000000000 1245542 1245545 122897 (by decide +kernel)
  have n219566 : Cert 219566 1256500 1256503 122994 := certify 219566 122994081450000000000000 122994081540000000000000 25095511380000000000000 25095511480000000000000 1256500 1256503 122994 (by decide +kernel)
  have n221637 : Cert 221637 1267272 1267275 123087 := certify 221637 123087961830000000000000 123087961920000000000000 25103141390000000000000 25103141490000000000000 1267272 1267275 123087 (by decide +kernel)
  have n223795 : Cert 223795 1278488 1278491 123184 := certify 223795 123184857290000000000000 123184857380000000000000 25111010340000000000000 25111010440000000000000 1278488 1278491 123184 (by decide +kernel)
  have n225992 : Cert 225992 1289898 1289901 123282 := certify 225992 123282548750000000000000 123282548840000000000000 25118937680000000000000 25118937780000000000000 1289898 1289901 123282 (by decide +kernel)
  have n228241 : Cert 228241 1301569 1301572 123381 := certify 228241 123381573630000000000000 123381573720000000000000 25126966810000000000000 25126966900000000000000 1301569 1301572 123381 (by decide +kernel)
  have n230405 : Cert 230405 1312789 1312792 123475 := certify 230405 123475939040000000000000 123475939130000000000000 25134612140000000000000 25134612240000000000000 1312789 1312792 123475 (by decide +kernel)
  have n232867 : Cert 232867 1325545 1325548 123582 := certify 232867 123582227500000000000000 123582227590000000000000 25143216470000000000000 25143216560000000000000 1325545 1325548 123582 (by decide +kernel)
  have n235222 : Cert 235222 1337736 1337739 123682 := certify 235222 123682850240000000000000 123682850330000000000000 25151355320000000000000 25151355420000000000000 1337736 1337739 123682 (by decide +kernel)
  have n237540 : Cert 237540 1349726 1349729 123780 := certify 237540 123780913050000000000000 123780913140000000000000 25159280750000000000000 25159280850000000000000 1349726 1349729 123780 (by decide +kernel)
  have n239650 : Cert 239650 1360631 1360634 123869 := certify 239650 123869348000000000000000 123869348090000000000000 25166422670000000000000 25166422770000000000000 1360631 1360634 123869 (by decide +kernel)
  have n241821 : Cert 241821 1371844 1371847 123959 := certify 241821 123959530580000000000000 123959530670000000000000 25173700490000000000000 25173700580000000000000 1371844 1371847 123959 (by decide +kernel)
  have n244057 : Cert 244057 1383384 1383387 124051 := certify 244057 124051570790000000000000 124051570880000000000000 25181122750000000000000 25181122850000000000000 1383384 1383387 124051 (by decide +kernel)
  have n246269 : Cert 246269 1394792 1394795 124141 := certify 246269 124141797090000000000000 124141797180000000000000 25188393400000000000000 25188393490000000000000 1394792 1394795 124141 (by decide +kernel)
  have n248570 : Cert 248570 1406650 1406653 124234 := certify 248570 124234797700000000000000 124234797790000000000000 25195882070000000000000 25195882170000000000000 1406650 1406653 124234 (by decide +kernel)
  have n250961 : Cert 250961 1418963 1418966 124330 := certify 250961 124330528230000000000000 124330528320000000000000 25203584720000000000000 25203584820000000000000 1418963 1418966 124330 (by decide +kernel)
  have n253279 : Cert 253279 1430891 1430894 124422 := certify 253279 124422469220000000000000 124422469310000000000000 25210976870000000000000 25210976970000000000000 1430891 1430894 124422 (by decide +kernel)
  have c185476 : Closed constant 185476 187274 := cell 185476 187274 1077919 1077922 121306 1087401 1087404 121403 16783 16944 13297 43066 n185476 n187274 pi185476 pi187274 (by decide)
  have c187274 : Closed constant 187274 189244 := cell 187274 189244 1087401 1087404 121403 1097782 1097785 121507 16944 17099 13373 43275 n187274 n189244 pi187274 pi189244 (by decide)
  have c189244 : Closed constant 189244 191144 := cell 189244 191144 1097782 1097785 121507 1107786 1107789 121607 17099 17259 13454 43502 n189244 n191144 pi189244 pi191144 (by decide)
  have c191144 : Closed constant 191144 193105 := cell 191144 193105 1107786 1107789 121607 1118102 1118105 121709 17259 17424 13533 43720 n191144 n193105 pi191144 pi193105 (by decide)
  have c193105 : Closed constant 193105 195130 := cell 193105 195130 1118102 1118105 121709 1128745 1128748 121814 17424 17585 13613 43943 n193105 n195130 pi193105 pi195130 (by decide)
  have c195130 : Closed constant 195130 197108 := cell 195130 197108 1128745 1128748 121814 1139133 1139136 121915 17585 17744 13696 44173 n195130 n197108 pi195130 pi197108 (by decide)
  have c197108 : Closed constant 197108 199062 := cell 197108 199062 1139133 1139136 121915 1149387 1149390 122013 17744 17912 13777 44396 n197108 n199062 pi197108 pi199062 (by decide)
  have c199062 : Closed constant 199062 201128 := cell 199062 201128 1149387 1149390 122013 1160219 1160222 122116 17912 18071 13856 44616 n199062 n201128 pi199062 pi201128 (by decide)
  have c201128 : Closed constant 201128 203086 := cell 201128 203086 1160219 1160222 122116 1170476 1170479 122213 18071 18232 13940 44847 n201128 n203086 pi201128 pi203086 (by decide)
  have c203086 : Closed constant 203086 205070 := cell 203086 205070 1170476 1170479 122213 1180862 1180865 122311 18232 18387 14019 45065 n203086 n205070 pi203086 pi205070 (by decide)
  have c205070 : Closed constant 205070 206982 := cell 205070 206982 1180862 1180865 122311 1190863 1190866 122403 18387 18546 14098 45284 n205070 n206982 pi205070 pi206982 (by decide)
  have c206982 : Closed constant 206982 208943 := cell 206982 208943 1190863 1190866 122403 1201112 1201115 122498 18546 18714 14174 45495 n206982 n208943 pi206982 pi208943 (by decide)
  have c208943 : Closed constant 208943 211017 := cell 208943 211017 1201112 1201115 122498 1211944 1211947 122596 18714 18892 14252 45710 n208943 n211017 pi208943 pi211017 (by decide)
  have c211017 : Closed constant 211017 213216 := cell 211017 213216 1211944 1211947 122596 1223418 1223421 122700 18892 19064 14334 45936 n211017 n213216 pi211017 pi213216 (by decide)
  have c213216 : Closed constant 213216 215344 := cell 213216 215344 1223418 1223421 122700 1234513 1234516 122799 19064 19235 14421 46175 n213216 n215344 pi213216 pi215344 (by decide)
  have c215344 : Closed constant 215344 217461 := cell 215344 217461 1234513 1234516 122799 1245542 1245545 122897 19235 19405 14505 46405 n215344 n217461 pi215344 pi217461 (by decide)
  have c217461 : Closed constant 217461 219566 := cell 217461 219566 1245542 1245545 122897 1256500 1256503 122994 19405 19572 14587 46632 n217461 n219566 pi217461 pi219566 (by decide)
  have c219566 : Closed constant 219566 221637 := cell 219566 221637 1256500 1256503 122994 1267272 1267275 123087 19572 19746 14669 46857 n219566 n221637 pi219566 pi221637 (by decide)
  have c221637 : Closed constant 221637 223795 := cell 221637 223795 1267272 1267275 123087 1278488 1278491 123184 19746 19923 14750 47078 n221637 n223795 pi221637 pi223795 (by decide)
  have c223795 : Closed constant 223795 225992 := cell 223795 225992 1278488 1278491 123184 1289898 1289901 123282 19923 20104 14833 47306 n223795 n225992 pi223795 pi225992 (by decide)
  have c225992 : Closed constant 225992 228241 := cell 225992 228241 1289898 1289901 123282 1301569 1301572 123381 20104 20278 14917 47538 n225992 n228241 pi225992 pi228241 (by decide)
  have c228241 : Closed constant 228241 230405 := cell 228241 230405 1301569 1301572 123381 1312789 1312792 123475 20278 20476 15003 47774 n228241 n230405 pi228241 pi230405 (by decide)
  have c230405 : Closed constant 230405 232867 := cell 230405 232867 1312789 1312792 123475 1325545 1325548 123582 20476 20665 15086 48000 n230405 n232867 pi230405 pi232867 (by decide)
  have c232867 : Closed constant 232867 235222 := cell 232867 235222 1325545 1325548 123582 1337736 1337739 123682 20665 20851 15180 48256 n232867 n235222 pi232867 pi235222 (by decide)
  have c235222 : Closed constant 235222 237540 := cell 235222 237540 1337736 1337739 123682 1349726 1349729 123780 20851 21020 15268 48499 n235222 n237540 pi235222 pi237540 (by decide)
  have c237540 : Closed constant 237540 239650 := cell 237540 239650 1349726 1349729 123780 1360631 1360634 123869 21020 21194 15356 48738 n237540 n239650 pi237540 pi239650 (by decide)
  have c239650 : Closed constant 239650 241821 := cell 239650 241821 1360631 1360634 123869 1371844 1371847 123959 21194 21373 15435 48954 n239650 n241821 pi239650 pi241821 (by decide)
  have c241821 : Closed constant 241821 244057 := cell 241821 244057 1371844 1371847 123959 1383384 1383387 124051 21373 21550 15516 49175 n241821 n244057 pi241821 pi244057 (by decide)
  have c244057 : Closed constant 244057 246269 := cell 244057 246269 1383384 1383387 124051 1394792 1394795 124141 21550 21734 15599 49402 n244057 n246269 pi244057 pi246269 (by decide)
  have c246269 : Closed constant 246269 248570 := cell 246269 248570 1394792 1394795 124141 1406650 1406653 124234 21734 21925 15681 49625 n246269 n248570 pi246269 pi248570 (by decide)
  have c248570 : Closed constant 248570 250961 := cell 248570 250961 1406650 1406653 124234 1418963 1418966 124330 21925 22110 15766 49856 n248570 n250961 pi248570 pi250961 (by decide)
  have c250961 : Closed constant 250961 253279 := cell 250961 253279 1418963 1418966 124330 1430891 1430894 124422 22110 22296 15854 50096 n250961 n253279 pi250961 pi253279 (by decide)
  exact ⟨pi253279,(SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join c185476 c187274) (SchoenfeldBridge.join c189244 c191144)) (SchoenfeldBridge.join (SchoenfeldBridge.join c193105 c195130) (SchoenfeldBridge.join c197108 c199062))) (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join c201128 c203086) (SchoenfeldBridge.join c205070 c206982)) (SchoenfeldBridge.join (SchoenfeldBridge.join c208943 c211017) (SchoenfeldBridge.join c213216 c215344)))) (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join c217461 c219566) (SchoenfeldBridge.join c221637 c223795)) (SchoenfeldBridge.join (SchoenfeldBridge.join c225992 c228241) (SchoenfeldBridge.join c230405 c232867))) (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join c235222 c237540) (SchoenfeldBridge.join c239650 c241821)) (SchoenfeldBridge.join (SchoenfeldBridge.join c244057 c246269) (SchoenfeldBridge.join c248570 c250961)))))⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem step253279 : Step 253279 335443 22296 28831 := by
  intro pi253279
  have pi254303 : primeCount 254303 = 22386 := by
    have hd : countDiff 253279 1024 = 90 := by decide +kernel
    exact (count_add 253279 1024 (by decide)).trans (by rw [pi253279,hd])
  have pi255327 : primeCount 255327 = 22468 := by
    have hd : countDiff 254303 1024 = 82 := by decide +kernel
    exact (count_add 254303 1024 (by decide)).trans (by rw [pi254303,hd])
  have pi255610 : primeCount 255610 = 22490 := by
    have hd : countDiff 255327 283 = 22 := by decide +kernel
    exact (count_add 255327 283 (by decide)).trans (by rw [pi255327,hd])
  have pi256634 : primeCount 256634 = 22573 := by
    have hd : countDiff 255610 1024 = 83 := by decide +kernel
    exact (count_add 255610 1024 (by decide)).trans (by rw [pi255610,hd])
  have pi257658 : primeCount 257658 = 22648 := by
    have hd : countDiff 256634 1024 = 75 := by decide +kernel
    exact (count_add 256634 1024 (by decide)).trans (by rw [pi256634,hd])
  have pi258043 : primeCount 258043 = 22678 := by
    have hd : countDiff 257658 385 = 30 := by decide +kernel
    exact (count_add 257658 385 (by decide)).trans (by rw [pi257658,hd])
  have pi259067 : primeCount 259067 = 22765 := by
    have hd : countDiff 258043 1024 = 87 := by decide +kernel
    exact (count_add 258043 1024 (by decide)).trans (by rw [pi258043,hd])
  have pi260091 : primeCount 260091 = 22845 := by
    have hd : countDiff 259067 1024 = 80 := by decide +kernel
    exact (count_add 259067 1024 (by decide)).trans (by rw [pi259067,hd])
  have pi260404 : primeCount 260404 = 22864 := by
    have hd : countDiff 260091 313 = 19 := by decide +kernel
    exact (count_add 260091 313 (by decide)).trans (by rw [pi260091,hd])
  have pi261428 : primeCount 261428 = 22944 := by
    have hd : countDiff 260404 1024 = 80 := by decide +kernel
    exact (count_add 260404 1024 (by decide)).trans (by rw [pi260404,hd])
  have pi262452 : primeCount 262452 = 23024 := by
    have hd : countDiff 261428 1024 = 80 := by decide +kernel
    exact (count_add 261428 1024 (by decide)).trans (by rw [pi261428,hd])
  have pi262741 : primeCount 262741 = 23051 := by
    have hd : countDiff 262452 289 = 27 := by decide +kernel
    exact (count_add 262452 289 (by decide)).trans (by rw [pi262452,hd])
  have pi263765 : primeCount 263765 = 23130 := by
    have hd : countDiff 262741 1024 = 79 := by decide +kernel
    exact (count_add 262741 1024 (by decide)).trans (by rw [pi262741,hd])
  have pi264789 : primeCount 264789 = 23211 := by
    have hd : countDiff 263765 1024 = 81 := by decide +kernel
    exact (count_add 263765 1024 (by decide)).trans (by rw [pi263765,hd])
  have pi265092 : primeCount 265092 = 23236 := by
    have hd : countDiff 264789 303 = 25 := by decide +kernel
    exact (count_add 264789 303 (by decide)).trans (by rw [pi264789,hd])
  have pi266116 : primeCount 266116 = 23323 := by
    have hd : countDiff 265092 1024 = 87 := by decide +kernel
    exact (count_add 265092 1024 (by decide)).trans (by rw [pi265092,hd])
  have pi267140 : primeCount 267140 = 23402 := by
    have hd : countDiff 266116 1024 = 79 := by decide +kernel
    exact (count_add 266116 1024 (by decide)).trans (by rw [pi266116,hd])
  have pi267419 : primeCount 267419 = 23428 := by
    have hd : countDiff 267140 279 = 26 := by decide +kernel
    exact (count_add 267140 279 (by decide)).trans (by rw [pi267140,hd])
  have pi268443 : primeCount 268443 = 23514 := by
    have hd : countDiff 267419 1024 = 86 := by decide +kernel
    exact (count_add 267419 1024 (by decide)).trans (by rw [pi267419,hd])
  have pi269467 : primeCount 269467 = 23605 := by
    have hd : countDiff 268443 1024 = 91 := by decide +kernel
    exact (count_add 268443 1024 (by decide)).trans (by rw [pi268443,hd])
  have pi269836 : primeCount 269836 = 23631 := by
    have hd : countDiff 269467 369 = 26 := by decide +kernel
    exact (count_add 269467 369 (by decide)).trans (by rw [pi269467,hd])
  have pi270860 : primeCount 270860 = 23717 := by
    have hd : countDiff 269836 1024 = 86 := by decide +kernel
    exact (count_add 269836 1024 (by decide)).trans (by rw [pi269836,hd])
  have pi271884 : primeCount 271884 = 23796 := by
    have hd : countDiff 270860 1024 = 79 := by decide +kernel
    exact (count_add 270860 1024 (by decide)).trans (by rw [pi270860,hd])
  have pi272392 : primeCount 272392 = 23841 := by
    have hd : countDiff 271884 508 = 45 := by decide +kernel
    exact (count_add 271884 508 (by decide)).trans (by rw [pi271884,hd])
  have pi273416 : primeCount 273416 = 23918 := by
    have hd : countDiff 272392 1024 = 77 := by decide +kernel
    exact (count_add 272392 1024 (by decide)).trans (by rw [pi272392,hd])
  have pi274440 : primeCount 274440 = 23992 := by
    have hd : countDiff 273416 1024 = 74 := by decide +kernel
    exact (count_add 273416 1024 (by decide)).trans (by rw [pi273416,hd])
  have pi275039 : primeCount 275039 = 24041 := by
    have hd : countDiff 274440 599 = 49 := by decide +kernel
    exact (count_add 274440 599 (by decide)).trans (by rw [pi274440,hd])
  have pi276063 : primeCount 276063 = 24129 := by
    have hd : countDiff 275039 1024 = 88 := by decide +kernel
    exact (count_add 275039 1024 (by decide)).trans (by rw [pi275039,hd])
  have pi277087 : primeCount 277087 = 24211 := by
    have hd : countDiff 276063 1024 = 82 := by decide +kernel
    exact (count_add 276063 1024 (by decide)).trans (by rw [pi276063,hd])
  have pi277563 : primeCount 277563 = 24244 := by
    have hd : countDiff 277087 476 = 33 := by decide +kernel
    exact (count_add 277087 476 (by decide)).trans (by rw [pi277087,hd])
  have pi278587 : primeCount 278587 = 24324 := by
    have hd : countDiff 277563 1024 = 80 := by decide +kernel
    exact (count_add 277563 1024 (by decide)).trans (by rw [pi277563,hd])
  have pi279611 : primeCount 279611 = 24404 := by
    have hd : countDiff 278587 1024 = 80 := by decide +kernel
    exact (count_add 278587 1024 (by decide)).trans (by rw [pi278587,hd])
  have pi280126 : primeCount 280126 = 24443 := by
    have hd : countDiff 279611 515 = 39 := by decide +kernel
    exact (count_add 279611 515 (by decide)).trans (by rw [pi279611,hd])
  have pi281150 : primeCount 281150 = 24527 := by
    have hd : countDiff 280126 1024 = 84 := by decide +kernel
    exact (count_add 280126 1024 (by decide)).trans (by rw [pi280126,hd])
  have pi282174 : primeCount 282174 = 24619 := by
    have hd : countDiff 281150 1024 = 92 := by decide +kernel
    exact (count_add 281150 1024 (by decide)).trans (by rw [pi281150,hd])
  have pi282640 : primeCount 282640 = 24651 := by
    have hd : countDiff 282174 466 = 32 := by decide +kernel
    exact (count_add 282174 466 (by decide)).trans (by rw [pi282174,hd])
  have pi283664 : primeCount 283664 = 24729 := by
    have hd : countDiff 282640 1024 = 78 := by decide +kernel
    exact (count_add 282640 1024 (by decide)).trans (by rw [pi282640,hd])
  have pi284688 : primeCount 284688 = 24813 := by
    have hd : countDiff 283664 1024 = 84 := by decide +kernel
    exact (count_add 283664 1024 (by decide)).trans (by rw [pi283664,hd])
  have pi285269 : primeCount 285269 = 24863 := by
    have hd : countDiff 284688 581 = 50 := by decide +kernel
    exact (count_add 284688 581 (by decide)).trans (by rw [pi284688,hd])
  have pi286293 : primeCount 286293 = 24936 := by
    have hd : countDiff 285269 1024 = 73 := by decide +kernel
    exact (count_add 285269 1024 (by decide)).trans (by rw [pi285269,hd])
  have pi287317 : primeCount 287317 = 25019 := by
    have hd : countDiff 286293 1024 = 83 := by decide +kernel
    exact (count_add 286293 1024 (by decide)).trans (by rw [pi286293,hd])
  have pi287951 : primeCount 287951 = 25061 := by
    have hd : countDiff 287317 634 = 42 := by decide +kernel
    exact (count_add 287317 634 (by decide)).trans (by rw [pi287317,hd])
  have pi288975 : primeCount 288975 = 25135 := by
    have hd : countDiff 287951 1024 = 74 := by decide +kernel
    exact (count_add 287951 1024 (by decide)).trans (by rw [pi287951,hd])
  have pi289999 : primeCount 289999 = 25224 := by
    have hd : countDiff 288975 1024 = 89 := by decide +kernel
    exact (count_add 288975 1024 (by decide)).trans (by rw [pi288975,hd])
  have pi290459 : primeCount 290459 = 25262 := by
    have hd : countDiff 289999 460 = 38 := by decide +kernel
    exact (count_add 289999 460 (by decide)).trans (by rw [pi289999,hd])
  have pi291483 : primeCount 291483 = 25347 := by
    have hd : countDiff 290459 1024 = 85 := by decide +kernel
    exact (count_add 290459 1024 (by decide)).trans (by rw [pi290459,hd])
  have pi292507 : primeCount 292507 = 25424 := by
    have hd : countDiff 291483 1024 = 77 := by decide +kernel
    exact (count_add 291483 1024 (by decide)).trans (by rw [pi291483,hd])
  have pi293006 : primeCount 293006 = 25463 := by
    have hd : countDiff 292507 499 = 39 := by decide +kernel
    exact (count_add 292507 499 (by decide)).trans (by rw [pi292507,hd])
  have pi294030 : primeCount 294030 = 25535 := by
    have hd : countDiff 293006 1024 = 72 := by decide +kernel
    exact (count_add 293006 1024 (by decide)).trans (by rw [pi293006,hd])
  have pi295054 : primeCount 295054 = 25621 := by
    have hd : countDiff 294030 1024 = 86 := by decide +kernel
    exact (count_add 294030 1024 (by decide)).trans (by rw [pi294030,hd])
  have pi295554 : primeCount 295554 = 25656 := by
    have hd : countDiff 295054 500 = 35 := by decide +kernel
    exact (count_add 295054 500 (by decide)).trans (by rw [pi295054,hd])
  have pi296578 : primeCount 296578 = 25735 := by
    have hd : countDiff 295554 1024 = 79 := by decide +kernel
    exact (count_add 295554 1024 (by decide)).trans (by rw [pi295554,hd])
  have pi297602 : primeCount 297602 = 25814 := by
    have hd : countDiff 296578 1024 = 79 := by decide +kernel
    exact (count_add 296578 1024 (by decide)).trans (by rw [pi296578,hd])
  have pi298003 : primeCount 298003 = 25846 := by
    have hd : countDiff 297602 401 = 32 := by decide +kernel
    exact (count_add 297602 401 (by decide)).trans (by rw [pi297602,hd])
  have pi299027 : primeCount 299027 = 25922 := by
    have hd : countDiff 298003 1024 = 76 := by decide +kernel
    exact (count_add 298003 1024 (by decide)).trans (by rw [pi298003,hd])
  have pi300051 : primeCount 300051 = 26001 := by
    have hd : countDiff 299027 1024 = 79 := by decide +kernel
    exact (count_add 299027 1024 (by decide)).trans (by rw [pi299027,hd])
  have pi300415 : primeCount 300415 = 26029 := by
    have hd : countDiff 300051 364 = 28 := by decide +kernel
    exact (count_add 300051 364 (by decide)).trans (by rw [pi300051,hd])
  have pi301439 : primeCount 301439 = 26116 := by
    have hd : countDiff 300415 1024 = 87 := by decide +kernel
    exact (count_add 300415 1024 (by decide)).trans (by rw [pi300415,hd])
  have pi302463 : primeCount 302463 = 26192 := by
    have hd : countDiff 301439 1024 = 76 := by decide +kernel
    exact (count_add 301439 1024 (by decide)).trans (by rw [pi301439,hd])
  have pi302740 : primeCount 302740 = 26211 := by
    have hd : countDiff 302463 277 = 19 := by decide +kernel
    exact (count_add 302463 277 (by decide)).trans (by rw [pi302463,hd])
  have pi303764 : primeCount 303764 = 26305 := by
    have hd : countDiff 302740 1024 = 94 := by decide +kernel
    exact (count_add 302740 1024 (by decide)).trans (by rw [pi302740,hd])
  have pi304788 : primeCount 304788 = 26389 := by
    have hd : countDiff 303764 1024 = 84 := by decide +kernel
    exact (count_add 303764 1024 (by decide)).trans (by rw [pi303764,hd])
  have pi305053 : primeCount 305053 = 26415 := by
    have hd : countDiff 304788 265 = 26 := by decide +kernel
    exact (count_add 304788 265 (by decide)).trans (by rw [pi304788,hd])
  have pi306077 : primeCount 306077 = 26494 := by
    have hd : countDiff 305053 1024 = 79 := by decide +kernel
    exact (count_add 305053 1024 (by decide)).trans (by rw [pi305053,hd])
  have pi307101 : primeCount 307101 = 26579 := by
    have hd : countDiff 306077 1024 = 85 := by decide +kernel
    exact (count_add 306077 1024 (by decide)).trans (by rw [pi306077,hd])
  have pi307646 : primeCount 307646 = 26624 := by
    have hd : countDiff 307101 545 = 45 := by decide +kernel
    exact (count_add 307101 545 (by decide)).trans (by rw [pi307101,hd])
  have pi308670 : primeCount 308670 = 26697 := by
    have hd : countDiff 307646 1024 = 73 := by decide +kernel
    exact (count_add 307646 1024 (by decide)).trans (by rw [pi307646,hd])
  have pi309694 : primeCount 309694 = 26780 := by
    have hd : countDiff 308670 1024 = 83 := by decide +kernel
    exact (count_add 308670 1024 (by decide)).trans (by rw [pi308670,hd])
  have pi310305 : primeCount 310305 = 26823 := by
    have hd : countDiff 309694 611 = 43 := by decide +kernel
    exact (count_add 309694 611 (by decide)).trans (by rw [pi309694,hd])
  have pi311329 : primeCount 311329 = 26903 := by
    have hd : countDiff 310305 1024 = 80 := by decide +kernel
    exact (count_add 310305 1024 (by decide)).trans (by rw [pi310305,hd])
  have pi312353 : primeCount 312353 = 26983 := by
    have hd : countDiff 311329 1024 = 80 := by decide +kernel
    exact (count_add 311329 1024 (by decide)).trans (by rw [pi311329,hd])
  have pi312840 : primeCount 312840 = 27020 := by
    have hd : countDiff 312353 487 = 37 := by decide +kernel
    exact (count_add 312353 487 (by decide)).trans (by rw [pi312353,hd])
  have pi313864 : primeCount 313864 = 27103 := by
    have hd : countDiff 312840 1024 = 83 := by decide +kernel
    exact (count_add 312840 1024 (by decide)).trans (by rw [pi312840,hd])
  have pi314888 : primeCount 314888 = 27188 := by
    have hd : countDiff 313864 1024 = 85 := by decide +kernel
    exact (count_add 313864 1024 (by decide)).trans (by rw [pi313864,hd])
  have pi315350 : primeCount 315350 = 27219 := by
    have hd : countDiff 314888 462 = 31 := by decide +kernel
    exact (count_add 314888 462 (by decide)).trans (by rw [pi314888,hd])
  have pi316374 : primeCount 316374 = 27305 := by
    have hd : countDiff 315350 1024 = 86 := by decide +kernel
    exact (count_add 315350 1024 (by decide)).trans (by rw [pi315350,hd])
  have pi317398 : primeCount 317398 = 27388 := by
    have hd : countDiff 316374 1024 = 83 := by decide +kernel
    exact (count_add 316374 1024 (by decide)).trans (by rw [pi316374,hd])
  have pi317887 : primeCount 317887 = 27431 := by
    have hd : countDiff 317398 489 = 43 := by decide +kernel
    exact (count_add 317398 489 (by decide)).trans (by rw [pi317398,hd])
  have pi318911 : primeCount 318911 = 27518 := by
    have hd : countDiff 317887 1024 = 87 := by decide +kernel
    exact (count_add 317887 1024 (by decide)).trans (by rw [pi317887,hd])
  have pi319935 : primeCount 319935 = 27603 := by
    have hd : countDiff 318911 1024 = 85 := by decide +kernel
    exact (count_add 318911 1024 (by decide)).trans (by rw [pi318911,hd])
  have pi320591 : primeCount 320591 = 27658 := by
    have hd : countDiff 319935 656 = 55 := by decide +kernel
    exact (count_add 319935 656 (by decide)).trans (by rw [pi319935,hd])
  have pi321615 : primeCount 321615 = 27737 := by
    have hd : countDiff 320591 1024 = 79 := by decide +kernel
    exact (count_add 320591 1024 (by decide)).trans (by rw [pi320591,hd])
  have pi322639 : primeCount 322639 = 27823 := by
    have hd : countDiff 321615 1024 = 86 := by decide +kernel
    exact (count_add 321615 1024 (by decide)).trans (by rw [pi321615,hd])
  have pi323487 : primeCount 323487 = 27884 := by
    have hd : countDiff 322639 848 = 61 := by decide +kernel
    exact (count_add 322639 848 (by decide)).trans (by rw [pi322639,hd])
  have pi324511 : primeCount 324511 = 27963 := by
    have hd : countDiff 323487 1024 = 79 := by decide +kernel
    exact (count_add 323487 1024 (by decide)).trans (by rw [pi323487,hd])
  have pi325535 : primeCount 325535 = 28049 := by
    have hd : countDiff 324511 1024 = 86 := by decide +kernel
    exact (count_add 324511 1024 (by decide)).trans (by rw [pi324511,hd])
  have pi326374 : primeCount 326374 = 28117 := by
    have hd : countDiff 325535 839 = 68 := by decide +kernel
    exact (count_add 325535 839 (by decide)).trans (by rw [pi325535,hd])
  have pi327398 : primeCount 327398 = 28193 := by
    have hd : countDiff 326374 1024 = 76 := by decide +kernel
    exact (count_add 326374 1024 (by decide)).trans (by rw [pi326374,hd])
  have pi328422 : primeCount 328422 = 28284 := by
    have hd : countDiff 327398 1024 = 91 := by decide +kernel
    exact (count_add 327398 1024 (by decide)).trans (by rw [pi327398,hd])
  have pi329352 : primeCount 329352 = 28354 := by
    have hd : countDiff 328422 930 = 70 := by decide +kernel
    exact (count_add 328422 930 (by decide)).trans (by rw [pi328422,hd])
  have pi330376 : primeCount 330376 = 28436 := by
    have hd : countDiff 329352 1024 = 82 := by decide +kernel
    exact (count_add 329352 1024 (by decide)).trans (by rw [pi329352,hd])
  have pi331400 : primeCount 331400 = 28518 := by
    have hd : countDiff 330376 1024 = 82 := by decide +kernel
    exact (count_add 330376 1024 (by decide)).trans (by rw [pi330376,hd])
  have pi332384 : primeCount 332384 = 28593 := by
    have hd : countDiff 331400 984 = 75 := by decide +kernel
    exact (count_add 331400 984 (by decide)).trans (by rw [pi331400,hd])
  have pi333408 : primeCount 333408 = 28671 := by
    have hd : countDiff 332384 1024 = 78 := by decide +kernel
    exact (count_add 332384 1024 (by decide)).trans (by rw [pi332384,hd])
  have pi334432 : primeCount 334432 = 28753 := by
    have hd : countDiff 333408 1024 = 82 := by decide +kernel
    exact (count_add 333408 1024 (by decide)).trans (by rw [pi333408,hd])
  have pi335443 : primeCount 335443 = 28831 := by
    have hd : countDiff 334432 1011 = 78 := by decide +kernel
    exact (count_add 334432 1011 (by decide)).trans (by rw [pi334432,hd])
  have n253279 : Cert 253279 1430891 1430894 124422 := certify 253279 124422469220000000000000 124422469310000000000000 25210976870000000000000 25210976970000000000000 1430891 1430894 124422 (by decide +kernel)
  have n255610 : Cert 255610 1442876 1442879 124514 := certify 255610 124514081200000000000000 124514081290000000000000 25218337140000000000000 25218337240000000000000 1442876 1442879 124514 (by decide +kernel)
  have n258043 : Cert 258043 1455377 1455380 124608 := certify 258043 124608815120000000000000 124608815210000000000000 25225942540000000000000 25225942630000000000000 1455377 1455380 124608 (by decide +kernel)
  have n260404 : Cert 260404 1467499 1467502 124699 := certify 260404 124699895460000000000000 124699895550000000000000 25233249170000000000000 25233249270000000000000 1467499 1467502 124699 (by decide +kernel)
  have n262741 : Cert 262741 1479489 1479492 124789 := certify 262741 124789240310000000000000 124789240400000000000000 25240411390000000000000 25240411490000000000000 1479489 1479492 124789 (by decide +kernel)
  have n265092 : Cert 265092 1491542 1491545 124878 := certify 265092 124878322100000000000000 124878322190000000000000 25247547430000000000000 25247547520000000000000 1491542 1491545 124878 (by decide +kernel)
  have n267419 : Cert 267419 1503464 1503467 124965 := certify 267419 124965719910000000000000 124965720000000000000000 25254543610000000000000 25254543710000000000000 1503464 1503467 124965 (by decide +kernel)
  have n269836 : Cert 269836 1515838 1515841 125055 := certify 269836 125055696420000000000000 125055696510000000000000 25261741120000000000000 25261741220000000000000 1515838 1515841 125055 (by decide +kernel)
  have n272392 : Cert 272392 1528914 1528917 125149 := certify 272392 125149974800000000000000 125149974890000000000000 25269277190000000000000 25269277290000000000000 1528914 1528917 125149 (by decide +kernel)
  have n275039 : Cert 275039 1542445 1542448 125246 := certify 275039 125246681800000000000000 125246681890000000000000 25277001500000000000000 25277001590000000000000 1542445 1542448 125246 (by decide +kernel)
  have n277563 : Cert 277563 1555338 1555341 125338 := certify 277563 125338032090000000000000 125338032180000000000000 25284292470000000000000 25284292560000000000000 1555338 1555341 125338 (by decide +kernel)
  have n280126 : Cert 280126 1568420 1568423 125429 := certify 280126 125429947760000000000000 125429947850000000000000 25291623200000000000000 25291623300000000000000 1568420 1568423 125429 (by decide +kernel)
  have n282640 : Cert 282640 1581243 1581246 125519 := certify 282640 125519292780000000000000 125519292870000000000000 25298743770000000000000 25298743860000000000000 1581243 1581246 125519 (by decide +kernel)
  have n285269 : Cert 285269 1594643 1594646 125611 := certify 285269 125611878690000000000000 125611878780000000000000 25306117280000000000000 25306117370000000000000 1594643 1594646 125611 (by decide +kernel)
  have n287951 : Cert 287951 1608303 1608306 125705 := certify 287951 125705456010000000000000 125705456100000000000000 25313564220000000000000 25313564320000000000000 1608303 1608306 125705 (by decide +kernel)
  have n290459 : Cert 290459 1621067 1621070 125792 := certify 290459 125792177050000000000000 125792177140000000000000 25320460590000000000000 25320460690000000000000 1621067 1621070 125792 (by decide +kernel)
  have n293006 : Cert 293006 1634021 1634024 125879 := certify 293006 125879483610000000000000 125879483700000000000000 25327398720000000000000 25327398820000000000000 1634021 1634024 125879 (by decide +kernel)
  have n295554 : Cert 295554 1646971 1646974 125966 := certify 295554 125966068360000000000000 125966068450000000000000 25334274740000000000000 25334274840000000000000 1646971 1646974 125966 (by decide +kernel)
  have n298003 : Cert 298003 1659410 1659413 126048 := certify 298003 126048588280000000000000 126048588370000000000000 25340823560000000000000 25340823660000000000000 1659410 1659413 126048 (by decide +kernel)
  have n300415 : Cert 300415 1671653 1671656 126129 := certify 300415 126129201270000000000000 126129201360000000000000 25347216910000000000000 25347217010000000000000 1671653 1671656 126129 (by decide +kernel)
  have n302740 : Cert 302740 1683447 1683450 126206 := certify 302740 126206296260000000000000 126206296350000000000000 25353327420000000000000 25353327520000000000000 1683447 1683450 126206 (by decide +kernel)
  have n305053 : Cert 305053 1695172 1695175 126282 := certify 305053 126282408060000000000000 126282408150000000000000 25359356350000000000000 25359356450000000000000 1695172 1695175 126282 (by decide +kernel)
  have n307646 : Cert 307646 1708309 1708312 126367 := certify 307646 126367050460000000000000 126367050550000000000000 25366056730000000000000 25366056830000000000000 1708309 1708312 126367 (by decide +kernel)
  have n310305 : Cert 310305 1721771 1721774 126453 := certify 310305 126453109590000000000000 126453109680000000000000 25372864670000000000000 25372864760000000000000 1721771 1721774 126453 (by decide +kernel)
  have n312840 : Cert 312840 1734597 1734600 126534 := certify 312840 126534471520000000000000 126534471610000000000000 25379296760000000000000 25379296850000000000000 1734597 1734600 126534 (by decide +kernel)
  have n315350 : Cert 315350 1747289 1747292 126614 := certify 315350 126614384080000000000000 126614384170000000000000 25385610240000000000000 25385610340000000000000 1747289 1747292 126614 (by decide +kernel)
  have n317887 : Cert 317887 1760109 1760112 126694 := certify 317887 126694512480000000000000 126694512570000000000000 25391936780000000000000 25391936870000000000000 1760109 1760112 126694 (by decide +kernel)
  have n320591 : Cert 320591 1773763 1773766 126779 := certify 320591 126779214420000000000000 126779214510000000000000 25398620070000000000000 25398620170000000000000 1773763 1773766 126779 (by decide +kernel)
  have n323487 : Cert 323487 1788377 1788380 126869 := certify 323487 126869142020000000000000 126869142110000000000000 25405710800000000000000 25405710900000000000000 1788377 1788380 126869 (by decide +kernel)
  have n326374 : Cert 326374 1802936 1802939 126957 := certify 326374 126957992380000000000000 126957992470000000000000 25412711660000000000000 25412711750000000000000 1802936 1802939 126957 (by decide +kernel)
  have n329352 : Cert 329352 1817943 1817946 127048 := certify 329352 127048823620000000000000 127048823710000000000000 25419863530000000000000 25419863630000000000000 1817943 1817946 127048 (by decide +kernel)
  have n332384 : Cert 332384 1833211 1833214 127140 := certify 332384 127140462020000000000000 127140462110000000000000 25427073780000000000000 25427073880000000000000 1833211 1833214 127140 (by decide +kernel)
  have n335443 : Cert 335443 1848604 1848607 127232 := certify 335443 127232073210000000000000 127232073300000000000000 25434276700000000000000 25434276790000000000000 1848604 1848607 127232 (by decide +kernel)
  have c253279 : Closed constant 253279 255610 := cell 253279 255610 1430891 1430894 124422 1442876 1442879 124514 22296 22490 15938 50326 n253279 n255610 pi253279 pi255610 (by decide)
  have c255610 : Closed constant 255610 258043 := cell 255610 258043 1442876 1442879 124514 1455377 1455380 124608 22490 22678 16023 50557 n255610 n258043 pi255610 pi258043 (by decide)
  have c258043 : Closed constant 258043 260404 := cell 258043 260404 1455377 1455380 124608 1467499 1467502 124699 22678 22864 16111 50797 n258043 n260404 pi258043 pi260404 (by decide)
  have c260404 : Closed constant 260404 262741 := cell 260404 262741 1467499 1467502 124699 1479489 1479492 124789 22864 23051 16197 51029 n260404 n262741 pi260404 pi262741 (by decide)
  have c262741 : Closed constant 262741 265092 := cell 262741 265092 1479489 1479492 124789 1491542 1491545 124878 23051 23236 16281 51258 n262741 n265092 pi262741 pi265092 (by decide)
  have c265092 : Closed constant 265092 267419 := cell 265092 267419 1491542 1491545 124878 1503464 1503467 124965 23236 23428 16366 51487 n265092 n267419 pi265092 pi267419 (by decide)
  have c267419 : Closed constant 267419 269836 := cell 267419 269836 1503464 1503467 124965 1515838 1515841 125055 23428 23631 16449 51712 n267419 n269836 pi267419 pi269836 (by decide)
  have c269836 : Closed constant 269836 272392 := cell 269836 272392 1515838 1515841 125055 1528914 1528917 125149 23631 23841 16535 51945 n269836 n272392 pi269836 pi272392 (by decide)
  have c272392 : Closed constant 272392 275039 := cell 272392 275039 1528914 1528917 125149 1542445 1542448 125246 23841 24041 16626 52191 n272392 n275039 pi272392 pi275039 (by decide)
  have c275039 : Closed constant 275039 277563 := cell 275039 277563 1542445 1542448 125246 1555338 1555341 125338 24041 24244 16719 52444 n275039 n277563 pi275039 pi277563 (by decide)
  have c277563 : Closed constant 277563 280126 := cell 277563 280126 1555338 1555341 125338 1568420 1568423 125429 24244 24443 16808 52684 n277563 n280126 pi277563 pi280126 (by decide)
  have c280126 : Closed constant 280126 282640 := cell 280126 282640 1568420 1568423 125429 1581243 1581246 125519 24443 24651 16897 52926 n280126 n282640 pi280126 pi282640 (by decide)
  have c282640 : Closed constant 282640 285269 := cell 282640 285269 1581243 1581246 125519 1594643 1594646 125611 24651 24863 16985 53163 n282640 n285269 pi282640 pi285269 (by decide)
  have c285269 : Closed constant 285269 287951 := cell 285269 287951 1594643 1594646 125611 1608303 1608306 125705 24863 25061 17077 53410 n285269 n287951 pi285269 pi287951 (by decide)
  have c287951 : Closed constant 287951 290459 := cell 287951 290459 1608303 1608306 125705 1621067 1621070 125792 25061 25262 17170 53661 n287951 n290459 pi287951 pi290459 (by decide)
  have c290459 : Closed constant 290459 293006 := cell 290459 293006 1621067 1621070 125792 1634021 1634024 125879 25262 25463 17256 53894 n290459 n293006 pi290459 pi293006 (by decide)
  have c293006 : Closed constant 293006 295554 := cell 293006 295554 1634021 1634024 125879 1646971 1646974 125966 25463 25656 17344 54130 n293006 n295554 pi293006 pi295554 (by decide)
  have c295554 : Closed constant 295554 298003 := cell 295554 298003 1646971 1646974 125966 1659410 1659413 126048 25656 25846 17431 54364 n295554 n298003 pi295554 pi298003 (by decide)
  have c298003 : Closed constant 298003 300415 := cell 298003 300415 1659410 1659413 126048 1671653 1671656 126129 25846 26029 17514 54589 n298003 n300415 pi298003 pi300415 (by decide)
  have c300415 : Closed constant 300415 302740 := cell 300415 302740 1671653 1671656 126129 1683447 1683450 126206 26029 26211 17597 54810 n300415 n302740 pi300415 pi302740 (by decide)
  have c302740 : Closed constant 302740 305053 := cell 302740 305053 1683447 1683450 126206 1695172 1695175 126282 26211 26415 17675 55021 n302740 n305053 pi302740 pi305053 (by decide)
  have c305053 : Closed constant 305053 307646 := cell 305053 307646 1695172 1695175 126282 1708309 1708312 126367 26415 26624 17753 55231 n305053 n307646 pi305053 pi307646 (by decide)
  have c307646 : Closed constant 307646 310305 := cell 307646 310305 1708309 1708312 126367 1721771 1721774 126453 26624 26823 17840 55465 n307646 n310305 pi307646 pi310305 (by decide)
  have c310305 : Closed constant 310305 312840 := cell 310305 312840 1721771 1721774 126453 1734597 1734600 126534 26823 27020 17930 55705 n310305 n312840 pi310305 pi312840 (by decide)
  have c312840 : Closed constant 312840 315350 := cell 312840 315350 1734597 1734600 126534 1747289 1747292 126614 27020 27219 18014 55932 n312840 n315350 pi312840 pi315350 (by decide)
  have c315350 : Closed constant 315350 317887 := cell 315350 317887 1747289 1747292 126614 1760109 1760112 126694 27219 27431 18098 56156 n315350 n317887 pi315350 pi317887 (by decide)
  have c317887 : Closed constant 317887 320591 := cell 317887 320591 1760109 1760112 126694 1773763 1773766 126779 27431 27658 18182 56381 n317887 n320591 pi317887 pi320591 (by decide)
  have c320591 : Closed constant 320591 323487 := cell 320591 323487 1773763 1773766 126779 1788377 1788380 126869 27658 27884 18271 56620 n320591 n323487 pi320591 pi323487 (by decide)
  have c323487 : Closed constant 323487 326374 := cell 323487 326374 1788377 1788380 126869 1802936 1802939 126957 27884 28117 18367 56875 n323487 n326374 pi323487 pi326374 (by decide)
  have c326374 : Closed constant 326374 329352 := cell 326374 329352 1802936 1802939 126957 1817943 1817946 127048 28117 28354 18461 57129 n326374 n329352 pi326374 pi329352 (by decide)
  have c329352 : Closed constant 329352 332384 := cell 329352 332384 1817943 1817946 127048 1833211 1833214 127140 28354 28593 18559 57389 n329352 n332384 pi329352 pi332384 (by decide)
  have c332384 : Closed constant 332384 335443 := cell 332384 335443 1833211 1833214 127140 1848604 1848607 127232 28593 28831 18657 57652 n332384 n335443 pi332384 pi335443 (by decide)
  exact ⟨pi335443,(SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join c253279 c255610) (SchoenfeldBridge.join c258043 c260404)) (SchoenfeldBridge.join (SchoenfeldBridge.join c262741 c265092) (SchoenfeldBridge.join c267419 c269836))) (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join c272392 c275039) (SchoenfeldBridge.join c277563 c280126)) (SchoenfeldBridge.join (SchoenfeldBridge.join c282640 c285269) (SchoenfeldBridge.join c287951 c290459)))) (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join c293006 c295554) (SchoenfeldBridge.join c298003 c300415)) (SchoenfeldBridge.join (SchoenfeldBridge.join c302740 c305053) (SchoenfeldBridge.join c307646 c310305))) (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join c312840 c315350) (SchoenfeldBridge.join c317887 c320591)) (SchoenfeldBridge.join (SchoenfeldBridge.join c323487 c326374) (SchoenfeldBridge.join c329352 c332384)))))⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem step335443 : Step 335443 436983 28831 36719 := by
  intro pi335443
  have pi336467 : primeCount 336467 = 28908 := by
    have hd : countDiff 335443 1024 = 77 := by decide +kernel
    exact (count_add 335443 1024 (by decide)).trans (by rw [pi335443,hd])
  have pi337491 : primeCount 337491 = 28995 := by
    have hd : countDiff 336467 1024 = 87 := by decide +kernel
    exact (count_add 336467 1024 (by decide)).trans (by rw [pi336467,hd])
  have pi338492 : primeCount 338492 = 29081 := by
    have hd : countDiff 337491 1001 = 86 := by decide +kernel
    exact (count_add 337491 1001 (by decide)).trans (by rw [pi337491,hd])
  have pi339516 : primeCount 339516 = 29146 := by
    have hd : countDiff 338492 1024 = 65 := by decide +kernel
    exact (count_add 338492 1024 (by decide)).trans (by rw [pi338492,hd])
  have pi340540 : primeCount 340540 = 29223 := by
    have hd : countDiff 339516 1024 = 77 := by decide +kernel
    exact (count_add 339516 1024 (by decide)).trans (by rw [pi339516,hd])
  have pi341564 : primeCount 341564 = 29308 := by
    have hd : countDiff 340540 1024 = 85 := by decide +kernel
    exact (count_add 340540 1024 (by decide)).trans (by rw [pi340540,hd])
  have pi341696 : primeCount 341696 = 29320 := by
    have hd : countDiff 341564 132 = 12 := by decide +kernel
    exact (count_add 341564 132 (by decide)).trans (by rw [pi341564,hd])
  have pi342720 : primeCount 342720 = 29401 := by
    have hd : countDiff 341696 1024 = 81 := by decide +kernel
    exact (count_add 341696 1024 (by decide)).trans (by rw [pi341696,hd])
  have pi343744 : primeCount 343744 = 29480 := by
    have hd : countDiff 342720 1024 = 79 := by decide +kernel
    exact (count_add 342720 1024 (by decide)).trans (by rw [pi342720,hd])
  have pi344763 : primeCount 344763 = 29559 := by
    have hd : countDiff 343744 1019 = 79 := by decide +kernel
    exact (count_add 343744 1019 (by decide)).trans (by rw [pi343744,hd])
  have pi345787 : primeCount 345787 = 29640 := by
    have hd : countDiff 344763 1024 = 81 := by decide +kernel
    exact (count_add 344763 1024 (by decide)).trans (by rw [pi344763,hd])
  have pi346811 : primeCount 346811 = 29724 := by
    have hd : countDiff 345787 1024 = 84 := by decide +kernel
    exact (count_add 345787 1024 (by decide)).trans (by rw [pi345787,hd])
  have pi347831 : primeCount 347831 = 29802 := by
    have hd : countDiff 346811 1020 = 78 := by decide +kernel
    exact (count_add 346811 1020 (by decide)).trans (by rw [pi346811,hd])
  have pi348855 : primeCount 348855 = 29885 := by
    have hd : countDiff 347831 1024 = 83 := by decide +kernel
    exact (count_add 347831 1024 (by decide)).trans (by rw [pi347831,hd])
  have pi349879 : primeCount 349879 = 29965 := by
    have hd : countDiff 348855 1024 = 80 := by decide +kernel
    exact (count_add 348855 1024 (by decide)).trans (by rw [pi348855,hd])
  have pi350903 : primeCount 350903 = 30044 := by
    have hd : countDiff 349879 1024 = 79 := by decide +kernel
    exact (count_add 349879 1024 (by decide)).trans (by rw [pi349879,hd])
  have pi350952 : primeCount 350952 = 30046 := by
    have hd : countDiff 350903 49 = 2 := by decide +kernel
    exact (count_add 350903 49 (by decide)).trans (by rw [pi350903,hd])
  have pi351976 : primeCount 351976 = 30131 := by
    have hd : countDiff 350952 1024 = 85 := by decide +kernel
    exact (count_add 350952 1024 (by decide)).trans (by rw [pi350952,hd])
  have pi353000 : primeCount 353000 = 30214 := by
    have hd : countDiff 351976 1024 = 83 := by decide +kernel
    exact (count_add 351976 1024 (by decide)).trans (by rw [pi351976,hd])
  have pi354024 : primeCount 354024 = 30294 := by
    have hd : countDiff 353000 1024 = 80 := by decide +kernel
    exact (count_add 353000 1024 (by decide)).trans (by rw [pi353000,hd])
  have pi354088 : primeCount 354088 = 30300 := by
    have hd : countDiff 354024 64 = 6 := by decide +kernel
    exact (count_add 354024 64 (by decide)).trans (by rw [pi354024,hd])
  have pi355112 : primeCount 355112 = 30392 := by
    have hd : countDiff 354088 1024 = 92 := by decide +kernel
    exact (count_add 354088 1024 (by decide)).trans (by rw [pi354088,hd])
  have pi356136 : primeCount 356136 = 30464 := by
    have hd : countDiff 355112 1024 = 72 := by decide +kernel
    exact (count_add 355112 1024 (by decide)).trans (by rw [pi355112,hd])
  have pi357160 : primeCount 357160 = 30533 := by
    have hd : countDiff 356136 1024 = 69 := by decide +kernel
    exact (count_add 356136 1024 (by decide)).trans (by rw [pi356136,hd])
  have pi357355 : primeCount 357355 = 30550 := by
    have hd : countDiff 357160 195 = 17 := by decide +kernel
    exact (count_add 357160 195 (by decide)).trans (by rw [pi357160,hd])
  have pi358379 : primeCount 358379 = 30632 := by
    have hd : countDiff 357355 1024 = 82 := by decide +kernel
    exact (count_add 357355 1024 (by decide)).trans (by rw [pi357355,hd])
  have pi359403 : primeCount 359403 = 30718 := by
    have hd : countDiff 358379 1024 = 86 := by decide +kernel
    exact (count_add 358379 1024 (by decide)).trans (by rw [pi358379,hd])
  have pi360427 : primeCount 360427 = 30788 := by
    have hd : countDiff 359403 1024 = 70 := by decide +kernel
    exact (count_add 359403 1024 (by decide)).trans (by rw [pi359403,hd])
  have pi360573 : primeCount 360573 = 30796 := by
    have hd : countDiff 360427 146 = 8 := by decide +kernel
    exact (count_add 360427 146 (by decide)).trans (by rw [pi360427,hd])
  have pi361597 : primeCount 361597 = 30872 := by
    have hd : countDiff 360573 1024 = 76 := by decide +kernel
    exact (count_add 360573 1024 (by decide)).trans (by rw [pi360573,hd])
  have pi362621 : primeCount 362621 = 30953 := by
    have hd : countDiff 361597 1024 = 81 := by decide +kernel
    exact (count_add 361597 1024 (by decide)).trans (by rw [pi361597,hd])
  have pi363645 : primeCount 363645 = 31035 := by
    have hd : countDiff 362621 1024 = 82 := by decide +kernel
    exact (count_add 362621 1024 (by decide)).trans (by rw [pi362621,hd])
  have pi363742 : primeCount 363742 = 31041 := by
    have hd : countDiff 363645 97 = 6 := by decide +kernel
    exact (count_add 363645 97 (by decide)).trans (by rw [pi363645,hd])
  have pi364766 : primeCount 364766 = 31125 := by
    have hd : countDiff 363742 1024 = 84 := by decide +kernel
    exact (count_add 363742 1024 (by decide)).trans (by rw [pi363742,hd])
  have pi365790 : primeCount 365790 = 31206 := by
    have hd : countDiff 364766 1024 = 81 := by decide +kernel
    exact (count_add 364766 1024 (by decide)).trans (by rw [pi364766,hd])
  have pi366814 : primeCount 366814 = 31285 := by
    have hd : countDiff 365790 1024 = 79 := by decide +kernel
    exact (count_add 365790 1024 (by decide)).trans (by rw [pi365790,hd])
  have pi366900 : primeCount 366900 = 31293 := by
    have hd : countDiff 366814 86 = 8 := by decide +kernel
    exact (count_add 366814 86 (by decide)).trans (by rw [pi366814,hd])
  have pi367924 : primeCount 367924 = 31380 := by
    have hd : countDiff 366900 1024 = 87 := by decide +kernel
    exact (count_add 366900 1024 (by decide)).trans (by rw [pi366900,hd])
  have pi368948 : primeCount 368948 = 31453 := by
    have hd : countDiff 367924 1024 = 73 := by decide +kernel
    exact (count_add 367924 1024 (by decide)).trans (by rw [pi367924,hd])
  have pi369972 : primeCount 369972 = 31518 := by
    have hd : countDiff 368948 1024 = 65 := by decide +kernel
    exact (count_add 368948 1024 (by decide)).trans (by rw [pi368948,hd])
  have pi370150 : primeCount 370150 = 31535 := by
    have hd : countDiff 369972 178 = 17 := by decide +kernel
    exact (count_add 369972 178 (by decide)).trans (by rw [pi369972,hd])
  have pi371174 : primeCount 371174 = 31604 := by
    have hd : countDiff 370150 1024 = 69 := by decide +kernel
    exact (count_add 370150 1024 (by decide)).trans (by rw [pi370150,hd])
  have pi372198 : primeCount 372198 = 31683 := by
    have hd : countDiff 371174 1024 = 79 := by decide +kernel
    exact (count_add 371174 1024 (by decide)).trans (by rw [pi371174,hd])
  have pi373222 : primeCount 373222 = 31768 := by
    have hd : countDiff 372198 1024 = 85 := by decide +kernel
    exact (count_add 372198 1024 (by decide)).trans (by rw [pi372198,hd])
  have pi373274 : primeCount 373274 = 31771 := by
    have hd : countDiff 373222 52 = 3 := by decide +kernel
    exact (count_add 373222 52 (by decide)).trans (by rw [pi373222,hd])
  have pi374298 : primeCount 374298 = 31847 := by
    have hd : countDiff 373274 1024 = 76 := by decide +kernel
    exact (count_add 373274 1024 (by decide)).trans (by rw [pi373274,hd])
  have pi375322 : primeCount 375322 = 31936 := by
    have hd : countDiff 374298 1024 = 89 := by decide +kernel
    exact (count_add 374298 1024 (by decide)).trans (by rw [pi374298,hd])
  have pi376322 : primeCount 376322 = 32013 := by
    have hd : countDiff 375322 1000 = 77 := by decide +kernel
    exact (count_add 375322 1000 (by decide)).trans (by rw [pi375322,hd])
  have pi377346 : primeCount 377346 = 32093 := by
    have hd : countDiff 376322 1024 = 80 := by decide +kernel
    exact (count_add 376322 1024 (by decide)).trans (by rw [pi376322,hd])
  have pi378370 : primeCount 378370 = 32168 := by
    have hd : countDiff 377346 1024 = 75 := by decide +kernel
    exact (count_add 377346 1024 (by decide)).trans (by rw [pi377346,hd])
  have pi379394 : primeCount 379394 = 32248 := by
    have hd : countDiff 378370 1024 = 80 := by decide +kernel
    exact (count_add 378370 1024 (by decide)).trans (by rw [pi378370,hd])
  have pi379449 : primeCount 379449 = 32254 := by
    have hd : countDiff 379394 55 = 6 := by decide +kernel
    exact (count_add 379394 55 (by decide)).trans (by rw [pi379394,hd])
  have pi380473 : primeCount 380473 = 32337 := by
    have hd : countDiff 379449 1024 = 83 := by decide +kernel
    exact (count_add 379449 1024 (by decide)).trans (by rw [pi379449,hd])
  have pi381497 : primeCount 381497 = 32412 := by
    have hd : countDiff 380473 1024 = 75 := by decide +kernel
    exact (count_add 380473 1024 (by decide)).trans (by rw [pi380473,hd])
  have pi382521 : primeCount 382521 = 32482 := by
    have hd : countDiff 381497 1024 = 70 := by decide +kernel
    exact (count_add 381497 1024 (by decide)).trans (by rw [pi381497,hd])
  have pi382565 : primeCount 382565 = 32485 := by
    have hd : countDiff 382521 44 = 3 := by decide +kernel
    exact (count_add 382521 44 (by decide)).trans (by rw [pi382521,hd])
  have pi383589 : primeCount 383589 = 32567 := by
    have hd : countDiff 382565 1024 = 82 := by decide +kernel
    exact (count_add 382565 1024 (by decide)).trans (by rw [pi382565,hd])
  have pi384613 : primeCount 384613 = 32654 := by
    have hd : countDiff 383589 1024 = 87 := by decide +kernel
    exact (count_add 383589 1024 (by decide)).trans (by rw [pi383589,hd])
  have pi385555 : primeCount 385555 = 32725 := by
    have hd : countDiff 384613 942 = 71 := by decide +kernel
    exact (count_add 384613 942 (by decide)).trans (by rw [pi384613,hd])
  have pi386579 : primeCount 386579 = 32810 := by
    have hd : countDiff 385555 1024 = 85 := by decide +kernel
    exact (count_add 385555 1024 (by decide)).trans (by rw [pi385555,hd])
  have pi387603 : primeCount 387603 = 32880 := by
    have hd : countDiff 386579 1024 = 70 := by decide +kernel
    exact (count_add 386579 1024 (by decide)).trans (by rw [pi386579,hd])
  have pi388627 : primeCount 388627 = 32954 := by
    have hd : countDiff 387603 1024 = 74 := by decide +kernel
    exact (count_add 387603 1024 (by decide)).trans (by rw [pi387603,hd])
  have pi388661 : primeCount 388661 = 32956 := by
    have hd : countDiff 388627 34 = 2 := by decide +kernel
    exact (count_add 388627 34 (by decide)).trans (by rw [pi388627,hd])
  have pi389685 : primeCount 389685 = 33038 := by
    have hd : countDiff 388661 1024 = 82 := by decide +kernel
    exact (count_add 388661 1024 (by decide)).trans (by rw [pi388661,hd])
  have pi390709 : primeCount 390709 = 33124 := by
    have hd : countDiff 389685 1024 = 86 := by decide +kernel
    exact (count_add 389685 1024 (by decide)).trans (by rw [pi389685,hd])
  have pi391654 : primeCount 391654 = 33198 := by
    have hd : countDiff 390709 945 = 74 := by decide +kernel
    exact (count_add 390709 945 (by decide)).trans (by rw [pi390709,hd])
  have pi392678 : primeCount 392678 = 33286 := by
    have hd : countDiff 391654 1024 = 88 := by decide +kernel
    exact (count_add 391654 1024 (by decide)).trans (by rw [pi391654,hd])
  have pi393702 : primeCount 393702 = 33376 := by
    have hd : countDiff 392678 1024 = 90 := by decide +kernel
    exact (count_add 392678 1024 (by decide)).trans (by rw [pi392678,hd])
  have pi394726 : primeCount 394726 = 33451 := by
    have hd : countDiff 393702 1024 = 75 := by decide +kernel
    exact (count_add 393702 1024 (by decide)).trans (by rw [pi393702,hd])
  have pi394789 : primeCount 394789 = 33458 := by
    have hd : countDiff 394726 63 = 7 := by decide +kernel
    exact (count_add 394726 63 (by decide)).trans (by rw [pi394726,hd])
  have pi395813 : primeCount 395813 = 33536 := by
    have hd : countDiff 394789 1024 = 78 := by decide +kernel
    exact (count_add 394789 1024 (by decide)).trans (by rw [pi394789,hd])
  have pi396837 : primeCount 396837 = 33609 := by
    have hd : countDiff 395813 1024 = 73 := by decide +kernel
    exact (count_add 395813 1024 (by decide)).trans (by rw [pi395813,hd])
  have pi397861 : primeCount 397861 = 33688 := by
    have hd : countDiff 396837 1024 = 79 := by decide +kernel
    exact (count_add 396837 1024 (by decide)).trans (by rw [pi396837,hd])
  have pi398160 : primeCount 398160 = 33713 := by
    have hd : countDiff 397861 299 = 25 := by decide +kernel
    exact (count_add 397861 299 (by decide)).trans (by rw [pi397861,hd])
  have pi399184 : primeCount 399184 = 33796 := by
    have hd : countDiff 398160 1024 = 83 := by decide +kernel
    exact (count_add 398160 1024 (by decide)).trans (by rw [pi398160,hd])
  have pi400208 : primeCount 400208 = 33875 := by
    have hd : countDiff 399184 1024 = 79 := by decide +kernel
    exact (count_add 399184 1024 (by decide)).trans (by rw [pi399184,hd])
  have pi401232 : primeCount 401232 = 33947 := by
    have hd : countDiff 400208 1024 = 72 := by decide +kernel
    exact (count_add 400208 1024 (by decide)).trans (by rw [pi400208,hd])
  have pi401470 : primeCount 401470 = 33963 := by
    have hd : countDiff 401232 238 = 16 := by decide +kernel
    exact (count_add 401232 238 (by decide)).trans (by rw [pi401232,hd])
  have pi402494 : primeCount 402494 = 34038 := by
    have hd : countDiff 401470 1024 = 75 := by decide +kernel
    exact (count_add 401470 1024 (by decide)).trans (by rw [pi401470,hd])
  have pi403518 : primeCount 403518 = 34114 := by
    have hd : countDiff 402494 1024 = 76 := by decide +kernel
    exact (count_add 402494 1024 (by decide)).trans (by rw [pi402494,hd])
  have pi404542 : primeCount 404542 = 34200 := by
    have hd : countDiff 403518 1024 = 86 := by decide +kernel
    exact (count_add 403518 1024 (by decide)).trans (by rw [pi403518,hd])
  have pi404716 : primeCount 404716 = 34206 := by
    have hd : countDiff 404542 174 = 6 := by decide +kernel
    exact (count_add 404542 174 (by decide)).trans (by rw [pi404542,hd])
  have pi405740 : primeCount 405740 = 34283 := by
    have hd : countDiff 404716 1024 = 77 := by decide +kernel
    exact (count_add 404716 1024 (by decide)).trans (by rw [pi404716,hd])
  have pi406764 : primeCount 406764 = 34359 := by
    have hd : countDiff 405740 1024 = 76 := by decide +kernel
    exact (count_add 405740 1024 (by decide)).trans (by rw [pi405740,hd])
  have pi407788 : primeCount 407788 = 34433 := by
    have hd : countDiff 406764 1024 = 74 := by decide +kernel
    exact (count_add 406764 1024 (by decide)).trans (by rw [pi406764,hd])
  have pi407874 : primeCount 407874 = 34442 := by
    have hd : countDiff 407788 86 = 9 := by decide +kernel
    exact (count_add 407788 86 (by decide)).trans (by rw [pi407788,hd])
  have pi408898 : primeCount 408898 = 34523 := by
    have hd : countDiff 407874 1024 = 81 := by decide +kernel
    exact (count_add 407874 1024 (by decide)).trans (by rw [pi407874,hd])
  have pi409922 : primeCount 409922 = 34606 := by
    have hd : countDiff 408898 1024 = 83 := by decide +kernel
    exact (count_add 408898 1024 (by decide)).trans (by rw [pi408898,hd])
  have pi410943 : primeCount 410943 = 34684 := by
    have hd : countDiff 409922 1021 = 78 := by decide +kernel
    exact (count_add 409922 1021 (by decide)).trans (by rw [pi409922,hd])
  have pi411967 : primeCount 411967 = 34767 := by
    have hd : countDiff 410943 1024 = 83 := by decide +kernel
    exact (count_add 410943 1024 (by decide)).trans (by rw [pi410943,hd])
  have pi412991 : primeCount 412991 = 34842 := by
    have hd : countDiff 411967 1024 = 75 := by decide +kernel
    exact (count_add 411967 1024 (by decide)).trans (by rw [pi411967,hd])
  have pi414015 : primeCount 414015 = 34912 := by
    have hd : countDiff 412991 1024 = 70 := by decide +kernel
    exact (count_add 412991 1024 (by decide)).trans (by rw [pi412991,hd])
  have pi414091 : primeCount 414091 = 34920 := by
    have hd : countDiff 414015 76 = 8 := by decide +kernel
    exact (count_add 414015 76 (by decide)).trans (by rw [pi414015,hd])
  have pi415115 : primeCount 415115 = 35011 := by
    have hd : countDiff 414091 1024 = 91 := by decide +kernel
    exact (count_add 414091 1024 (by decide)).trans (by rw [pi414091,hd])
  have pi416139 : primeCount 416139 = 35087 := by
    have hd : countDiff 415115 1024 = 76 := by decide +kernel
    exact (count_add 415115 1024 (by decide)).trans (by rw [pi415115,hd])
  have pi417163 : primeCount 417163 = 35160 := by
    have hd : countDiff 416139 1024 = 73 := by decide +kernel
    exact (count_add 416139 1024 (by decide)).trans (by rw [pi416139,hd])
  have pi418187 : primeCount 418187 = 35246 := by
    have hd : countDiff 417163 1024 = 86 := by decide +kernel
    exact (count_add 417163 1024 (by decide)).trans (by rw [pi417163,hd])
  have pi419211 : primeCount 419211 = 35329 := by
    have hd : countDiff 418187 1024 = 83 := by decide +kernel
    exact (count_add 418187 1024 (by decide)).trans (by rw [pi418187,hd])
  have pi420235 : primeCount 420235 = 35403 := by
    have hd : countDiff 419211 1024 = 74 := by decide +kernel
    exact (count_add 419211 1024 (by decide)).trans (by rw [pi419211,hd])
  have pi420288 : primeCount 420288 = 35408 := by
    have hd : countDiff 420235 53 = 5 := by decide +kernel
    exact (count_add 420235 53 (by decide)).trans (by rw [pi420235,hd])
  have pi421312 : primeCount 421312 = 35488 := by
    have hd : countDiff 420288 1024 = 80 := by decide +kernel
    exact (count_add 420288 1024 (by decide)).trans (by rw [pi420288,hd])
  have pi422336 : primeCount 422336 = 35567 := by
    have hd : countDiff 421312 1024 = 79 := by decide +kernel
    exact (count_add 421312 1024 (by decide)).trans (by rw [pi421312,hd])
  have pi423360 : primeCount 423360 = 35649 := by
    have hd : countDiff 422336 1024 = 82 := by decide +kernel
    exact (count_add 422336 1024 (by decide)).trans (by rw [pi422336,hd])
  have pi423518 : primeCount 423518 = 35663 := by
    have hd : countDiff 423360 158 = 14 := by decide +kernel
    exact (count_add 423360 158 (by decide)).trans (by rw [pi423360,hd])
  have pi424542 : primeCount 424542 = 35741 := by
    have hd : countDiff 423518 1024 = 78 := by decide +kernel
    exact (count_add 423518 1024 (by decide)).trans (by rw [pi423518,hd])
  have pi425566 : primeCount 425566 = 35824 := by
    have hd : countDiff 424542 1024 = 83 := by decide +kernel
    exact (count_add 424542 1024 (by decide)).trans (by rw [pi424542,hd])
  have pi426590 : primeCount 426590 = 35890 := by
    have hd : countDiff 425566 1024 = 66 := by decide +kernel
    exact (count_add 425566 1024 (by decide)).trans (by rw [pi425566,hd])
  have pi426843 : primeCount 426843 = 35911 := by
    have hd : countDiff 426590 253 = 21 := by decide +kernel
    exact (count_add 426590 253 (by decide)).trans (by rw [pi426590,hd])
  have pi427867 : primeCount 427867 = 35988 := by
    have hd : countDiff 426843 1024 = 77 := by decide +kernel
    exact (count_add 426843 1024 (by decide)).trans (by rw [pi426843,hd])
  have pi428891 : primeCount 428891 = 36069 := by
    have hd : countDiff 427867 1024 = 81 := by decide +kernel
    exact (count_add 427867 1024 (by decide)).trans (by rw [pi427867,hd])
  have pi429915 : primeCount 429915 = 36153 := by
    have hd : countDiff 428891 1024 = 84 := by decide +kernel
    exact (count_add 428891 1024 (by decide)).trans (by rw [pi428891,hd])
  have pi430078 : primeCount 430078 = 36168 := by
    have hd : countDiff 429915 163 = 15 := by decide +kernel
    exact (count_add 429915 163 (by decide)).trans (by rw [pi429915,hd])
  have pi431102 : primeCount 431102 = 36247 := by
    have hd : countDiff 430078 1024 = 79 := by decide +kernel
    exact (count_add 430078 1024 (by decide)).trans (by rw [pi430078,hd])
  have pi432126 : primeCount 432126 = 36329 := by
    have hd : countDiff 431102 1024 = 82 := by decide +kernel
    exact (count_add 431102 1024 (by decide)).trans (by rw [pi431102,hd])
  have pi433150 : primeCount 433150 = 36414 := by
    have hd : countDiff 432126 1024 = 85 := by decide +kernel
    exact (count_add 432126 1024 (by decide)).trans (by rw [pi432126,hd])
  have pi433432 : primeCount 433432 = 36440 := by
    have hd : countDiff 433150 282 = 26 := by decide +kernel
    exact (count_add 433150 282 (by decide)).trans (by rw [pi433150,hd])
  have pi434456 : primeCount 434456 = 36519 := by
    have hd : countDiff 433432 1024 = 79 := by decide +kernel
    exact (count_add 433432 1024 (by decide)).trans (by rw [pi433432,hd])
  have pi435480 : primeCount 435480 = 36603 := by
    have hd : countDiff 434456 1024 = 84 := by decide +kernel
    exact (count_add 434456 1024 (by decide)).trans (by rw [pi434456,hd])
  have pi436504 : primeCount 436504 = 36683 := by
    have hd : countDiff 435480 1024 = 80 := by decide +kernel
    exact (count_add 435480 1024 (by decide)).trans (by rw [pi435480,hd])
  have pi436983 : primeCount 436983 = 36719 := by
    have hd : countDiff 436504 479 = 36 := by decide +kernel
    exact (count_add 436504 479 (by decide)).trans (by rw [pi436504,hd])
  have n335443 : Cert 335443 1848604 1848607 127232 := certify 335443 127232073210000000000000 127232073300000000000000 25434276700000000000000 25434276790000000000000 1848604 1848607 127232 (by decide +kernel)
  have n338492 : Cert 338492 1863935 1863938 127322 := certify 338492 127322557330000000000000 127322557420000000000000 25441385910000000000000 25441386000000000000000 1863935 1863938 127322 (by decide +kernel)
  have n341696 : Cert 341696 1880035 1880038 127416 := certify 341696 127416767270000000000000 127416767360000000000000 25448782480000000000000 25448782580000000000000 1880035 1880038 127416 (by decide +kernel)
  have n344763 : Cert 344763 1895434 1895437 127506 := certify 344763 127506124990000000000000 127506125080000000000000 25455793050000000000000 25455793150000000000000 1895434 1895437 127506 (by decide +kernel)
  have n347831 : Cert 347831 1910828 1910831 127594 := certify 347831 127594720040000000000000 127594720130000000000000 25462738940000000000000 25462739030000000000000 1910828 1910831 127594 (by decide +kernel)
  have n350952 : Cert 350952 1926477 1926480 127684 := certify 350952 127684047360000000000000 127684047450000000000000 25469737350000000000000 25469737450000000000000 1926477 1926480 127684 (by decide +kernel)
  have n354088 : Cert 354088 1942191 1942194 127773 := certify 354088 127773007440000000000000 127773007530000000000000 25476702130000000000000 25476702220000000000000 1942191 1942194 127773 (by decide +kernel)
  have n357355 : Cert 357355 1958549 1958552 127864 := certify 357355 127864849600000000000000 127864849690000000000000 25483887460000000000000 25483887560000000000000 1958549 1958552 127864 (by decide +kernel)
  have n360573 : Cert 360573 1974650 1974653 127954 := certify 360573 127954497070000000000000 127954497160000000000000 25490896120000000000000 25490896210000000000000 1974650 1974653 127954 (by decide +kernel)
  have n363742 : Cert 363742 1990495 1990498 128042 := certify 363742 128042001000000000000000 128042001090000000000000 25497732450000000000000 25497732550000000000000 1990495 1990498 128042 (by decide +kernel)
  have n366900 : Cert 366900 2006275 2006278 128128 := certify 366900 128128446060000000000000 128128446150000000000000 25504481480000000000000 25504481580000000000000 2006275 2006278 128128 (by decide +kernel)
  have n370150 : Cert 370150 2022503 2022506 128216 := certify 370150 128216636030000000000000 128216636120000000000000 25511362050000000000000 25511362150000000000000 2022503 2022506 128216 (by decide +kernel)
  have n373274 : Cert 373274 2038092 2038095 128300 := certify 373274 128300680090000000000000 128300680180000000000000 25517914750000000000000 25517914850000000000000 2038092 2038095 128300 (by decide +kernel)
  have n376322 : Cert 376322 2053291 2053294 128382 := certify 376322 128382004340000000000000 128382004430000000000000 25524251310000000000000 25524251410000000000000 2053291 2053294 128382 (by decide +kernel)
  have n379449 : Cert 379449 2068874 2068877 128464 := certify 379449 128464754750000000000000 128464754840000000000000 25530694870000000000000 25530694970000000000000 2068874 2068877 128464 (by decide +kernel)
  have n382565 : Cert 382565 2084393 2084396 128546 := certify 382565 128546538480000000000000 128546538570000000000000 25537059080000000000000 25537059180000000000000 2084393 2084396 128546 (by decide +kernel)
  have n385555 : Cert 385555 2099275 2099278 128624 := certify 385555 128624391290000000000000 128624391380000000000000 25543113640000000000000 25543113740000000000000 2099275 2099278 128624 (by decide +kernel)
  have n388661 : Cert 388661 2114725 2114728 128704 := certify 388661 128704627730000000000000 128704627820000000000000 25549349740000000000000 25549349840000000000000 2114725 2114728 128704 (by decide +kernel)
  have n391654 : Cert 391654 2129604 2129607 128781 := certify 391654 128781340710000000000000 128781340800000000000000 25555308350000000000000 25555308450000000000000 2129604 2129607 128781 (by decide +kernel)
  have n394789 : Cert 394789 2145179 2145182 128861 := certify 394789 128861067190000000000000 128861067280000000000000 25561497280000000000000 25561497380000000000000 2145179 2145182 128861 (by decide +kernel)
  have n398160 : Cert 398160 2161915 2161918 128946 := certify 398160 128946092090000000000000 128946092180000000000000 25568093290000000000000 25568093380000000000000 2161915 2161918 128946 (by decide +kernel)
  have n401470 : Cert 401470 2178339 2178342 129028 := certify 401470 129028880850000000000000 129028880940000000000000 25574511640000000000000 25574511740000000000000 2178339 2178342 129028 (by decide +kernel)
  have n404716 : Cert 404716 2194434 2194437 129109 := certify 404716 129109408610000000000000 129109408700000000000000 25580750760000000000000 25580750860000000000000 2194434 2194437 129109 (by decide +kernel)
  have n407874 : Cert 407874 2210084 2210087 129187 := certify 407874 129187135780000000000000 129187135870000000000000 25586769210000000000000 25586769300000000000000 2210084 2210087 129187 (by decide +kernel)
  have n410943 : Cert 410943 2225283 2225286 129262 := certify 410943 129262097930000000000000 129262098020000000000000 25592570130000000000000 25592570220000000000000 2225283 2225286 129262 (by decide +kernel)
  have n414091 : Cert 414091 2240865 2240868 129338 := certify 414091 129338410310000000000000 129338410400000000000000 25598472080000000000000 25598472170000000000000 2240865 2240868 129338 (by decide +kernel)
  have n417163 : Cert 417163 2256062 2256065 129412 := certify 417163 129412323070000000000000 129412323160000000000000 25604185120000000000000 25604185220000000000000 2256062 2256065 129412 (by decide +kernel)
  have n420288 : Cert 420288 2271512 2271515 129486 := certify 420288 129486954650000000000000 129486954740000000000000 25609950420000000000000 25609950520000000000000 2271512 2271515 129486 (by decide +kernel)
  have n423518 : Cert 423518 2287472 2287475 129563 := certify 423518 129563512910000000000000 129563513000000000000000 25615861110000000000000 25615861200000000000000 2287472 2287475 129563 (by decide +kernel)
  have n426843 : Cert 426843 2303891 2303894 129641 := certify 426843 129641715390000000000000 129641715480000000000000 25621895130000000000000 25621895220000000000000 2303891 2303894 129641 (by decide +kernel)
  have n430078 : Cert 430078 2319857 2319860 129717 := certify 430078 129717218620000000000000 129717218710000000000000 25627717420000000000000 25627717520000000000000 2319857 2319860 129717 (by decide +kernel)
  have n433432 : Cert 433432 2336400 2336403 129794 := certify 433432 129794901960000000000000 129794902050000000000000 25633704300000000000000 25633704400000000000000 2336400 2336403 129794 (by decide +kernel)
  have n436983 : Cert 436983 2353904 2353907 129876 := certify 436983 129876495670000000000000 129876495760000000000000 25639988680000000000000 25639988780000000000000 2353904 2353907 129876 (by decide +kernel)
  have c335443 : Closed constant 335443 338492 := cell 335443 338492 1848604 1848607 127232 1863935 1863938 127322 28831 29081 18757 57917 n335443 n338492 pi335443 pi338492 (by decide)
  have c338492 : Closed constant 338492 341696 := cell 338492 341696 1863935 1863938 127322 1880035 1880038 127416 29081 29320 18855 58180 n338492 n341696 pi338492 pi341696 (by decide)
  have c341696 : Closed constant 341696 344763 := cell 341696 344763 1880035 1880038 127416 1895434 1895437 127506 29320 29559 18958 58454 n341696 n344763 pi341696 pi344763 (by decide)
  have c344763 : Closed constant 344763 347831 := cell 344763 347831 1895434 1895437 127506 1910828 1910831 127594 29559 29802 19056 58716 n344763 n347831 pi344763 pi347831 (by decide)
  have c347831 : Closed constant 347831 350952 := cell 347831 350952 1910828 1910831 127594 1926477 1926480 127684 29802 30046 19154 58977 n347831 n350952 pi347831 pi350952 (by decide)
  have c350952 : Closed constant 350952 354088 := cell 350952 354088 1926477 1926480 127684 1942191 1942194 127773 30046 30300 19254 59241 n350952 n354088 pi350952 pi354088 (by decide)
  have c354088 : Closed constant 354088 357355 := cell 354088 357355 1942191 1942194 127773 1958549 1958552 127864 30300 30550 19353 59505 n354088 n357355 pi354088 pi357355 (by decide)
  have c357355 : Closed constant 357355 360573 := cell 357355 360573 1958549 1958552 127864 1974650 1974653 127954 30550 30796 19456 59779 n357355 n360573 pi357355 pi360573 (by decide)
  have c360573 : Closed constant 360573 363742 := cell 360573 363742 1974650 1974653 127954 1990495 1990498 128042 30796 31041 19557 60047 n360573 n363742 pi360573 pi363742 (by decide)
  have c363742 : Closed constant 363742 366900 := cell 363742 366900 1990495 1990498 128042 2006275 2006278 128128 31041 31293 19656 60311 n363742 n366900 pi363742 pi366900 (by decide)
  have c366900 : Closed constant 366900 370150 := cell 366900 370150 2006275 2006278 128128 2022503 2022506 128216 31293 31535 19755 60572 n366900 n370150 pi366900 pi370150 (by decide)
  have c370150 : Closed constant 370150 373274 := cell 370150 373274 2022503 2022506 128216 2038092 2038095 128300 31535 31771 19855 60839 n370150 n373274 pi370150 pi373274 (by decide)
  have c373274 : Closed constant 373274 376322 := cell 373274 376322 2038092 2038095 128300 2053291 2053294 128382 31771 32013 19952 61096 n373274 n376322 pi373274 pi376322 (by decide)
  have c376322 : Closed constant 376322 379449 := cell 376322 379449 2053291 2053294 128382 2068874 2068877 128464 32013 32254 20046 61345 n376322 n379449 pi376322 pi379449 (by decide)
  have c379449 : Closed constant 379449 382565 := cell 379449 382565 2068874 2068877 128464 2084393 2084396 128546 32254 32485 20142 61599 n379449 n382565 pi379449 pi382565 (by decide)
  have c382565 : Closed constant 382565 385555 := cell 382565 385555 2084393 2084396 128546 2099275 2099278 128624 32485 32725 20238 61851 n382565 n385555 pi382565 pi385555 (by decide)
  have c385555 : Closed constant 385555 388661 := cell 385555 388661 2099275 2099278 128624 2114725 2114728 128704 32725 32956 20329 62093 n385555 n388661 pi385555 pi388661 (by decide)
  have c388661 : Closed constant 388661 391654 := cell 388661 391654 2114725 2114728 128704 2129604 2129607 128781 32956 33198 20423 62342 n388661 n391654 pi388661 pi391654 (by decide)
  have c391654 : Closed constant 391654 394789 := cell 391654 394789 2129604 2129607 128781 2145179 2145182 128861 33198 33458 20514 62582 n391654 n394789 pi391654 pi394789 (by decide)
  have c394789 : Closed constant 394789 398160 := cell 394789 398160 2145179 2145182 128861 2161915 2161918 128946 33458 33713 20609 62832 n394789 n398160 pi394789 pi398160 (by decide)
  have c398160 : Closed constant 398160 401470 := cell 398160 401470 2161915 2161918 128946 2178339 2178342 129028 33713 33963 20710 63099 n398160 n401470 pi398160 pi401470 (by decide)
  have c401470 : Closed constant 401470 404716 := cell 401470 404716 2178339 2178342 129028 2194434 2194437 129109 33963 34206 20809 63361 n401470 n404716 pi401470 pi404716 (by decide)
  have c404716 : Closed constant 404716 407874 := cell 404716 407874 2194434 2194437 129109 2210084 2210087 129187 34206 34442 20907 63617 n404716 n407874 pi404716 pi407874 (by decide)
  have c407874 : Closed constant 407874 410943 := cell 407874 410943 2210084 2210087 129187 2225283 2225286 129262 34442 34684 21001 63865 n407874 n410943 pi407874 pi410943 (by decide)
  have c410943 : Closed constant 410943 414091 := cell 410943 414091 2225283 2225286 129262 2240865 2240868 129338 34684 34920 21092 64104 n410943 n414091 pi410943 pi414091 (by decide)
  have c414091 : Closed constant 414091 417163 := cell 414091 417163 2240865 2240868 129338 2256062 2256065 129412 34920 35160 21185 64349 n414091 n417163 pi414091 pi417163 (by decide)
  have c417163 : Closed constant 417163 420288 := cell 417163 420288 2256062 2256065 129412 2271512 2271515 129486 35160 35408 21276 64588 n417163 n420288 pi417163 pi420288 (by decide)
  have c420288 : Closed constant 420288 423518 := cell 420288 423518 2271512 2271515 129486 2287472 2287475 129563 35408 35663 21367 64829 n420288 n423518 pi420288 pi423518 (by decide)
  have c423518 : Closed constant 423518 426843 := cell 423518 426843 2287472 2287475 129563 2303891 2303894 129641 35663 35911 21462 65078 n423518 n426843 pi423518 pi426843 (by decide)
  have c426843 : Closed constant 426843 430078 := cell 426843 430078 2303891 2303894 129641 2319857 2319860 129717 35911 36168 21559 65333 n426843 n430078 pi426843 pi430078 (by decide)
  have c430078 : Closed constant 430078 433432 := cell 430078 433432 2319857 2319860 129717 2336400 2336403 129794 36168 36440 21653 65580 n430078 n433432 pi430078 pi433432 (by decide)
  have c433432 : Closed constant 433432 436983 := cell 433432 436983 2336400 2336403 129794 2353904 2353907 129876 36440 36719 21750 65835 n433432 n436983 pi433432 pi436983 (by decide)
  exact ⟨pi436983,(SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join c335443 c338492) (SchoenfeldBridge.join c341696 c344763)) (SchoenfeldBridge.join (SchoenfeldBridge.join c347831 c350952) (SchoenfeldBridge.join c354088 c357355))) (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join c360573 c363742) (SchoenfeldBridge.join c366900 c370150)) (SchoenfeldBridge.join (SchoenfeldBridge.join c373274 c376322) (SchoenfeldBridge.join c379449 c382565)))) (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join c385555 c388661) (SchoenfeldBridge.join c391654 c394789)) (SchoenfeldBridge.join (SchoenfeldBridge.join c398160 c401470) (SchoenfeldBridge.join c404716 c407874))) (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join c410943 c414091) (SchoenfeldBridge.join c417163 c420288)) (SchoenfeldBridge.join (SchoenfeldBridge.join c423518 c426843) (SchoenfeldBridge.join c430078 c433432)))))⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem step436983 : Step 436983 559795 36719 46056 := by
  intro pi436983
  have pi438007 : primeCount 438007 = 36792 := by
    have hd : countDiff 436983 1024 = 73 := by decide +kernel
    exact (count_add 436983 1024 (by decide)).trans (by rw [pi436983,hd])
  have pi439031 : primeCount 439031 = 36868 := by
    have hd : countDiff 438007 1024 = 76 := by decide +kernel
    exact (count_add 438007 1024 (by decide)).trans (by rw [pi438007,hd])
  have pi440055 : primeCount 440055 = 36945 := by
    have hd : countDiff 439031 1024 = 77 := by decide +kernel
    exact (count_add 439031 1024 (by decide)).trans (by rw [pi439031,hd])
  have pi440629 : primeCount 440629 = 36990 := by
    have hd : countDiff 440055 574 = 45 := by decide +kernel
    exact (count_add 440055 574 (by decide)).trans (by rw [pi440055,hd])
  have pi441653 : primeCount 441653 = 37070 := by
    have hd : countDiff 440629 1024 = 80 := by decide +kernel
    exact (count_add 440629 1024 (by decide)).trans (by rw [pi440629,hd])
  have pi442677 : primeCount 442677 = 37147 := by
    have hd : countDiff 441653 1024 = 77 := by decide +kernel
    exact (count_add 441653 1024 (by decide)).trans (by rw [pi441653,hd])
  have pi443701 : primeCount 443701 = 37239 := by
    have hd : countDiff 442677 1024 = 92 := by decide +kernel
    exact (count_add 442677 1024 (by decide)).trans (by rw [pi442677,hd])
  have pi444173 : primeCount 444173 = 37280 := by
    have hd : countDiff 443701 472 = 41 := by decide +kernel
    exact (count_add 443701 472 (by decide)).trans (by rw [pi443701,hd])
  have pi445197 : primeCount 445197 = 37362 := by
    have hd : countDiff 444173 1024 = 82 := by decide +kernel
    exact (count_add 444173 1024 (by decide)).trans (by rw [pi444173,hd])
  have pi446221 : primeCount 446221 = 37430 := by
    have hd : countDiff 445197 1024 = 68 := by decide +kernel
    exact (count_add 445197 1024 (by decide)).trans (by rw [pi445197,hd])
  have pi447245 : primeCount 447245 = 37502 := by
    have hd : countDiff 446221 1024 = 72 := by decide +kernel
    exact (count_add 446221 1024 (by decide)).trans (by rw [pi446221,hd])
  have pi447966 : primeCount 447966 = 37554 := by
    have hd : countDiff 447245 721 = 52 := by decide +kernel
    exact (count_add 447245 721 (by decide)).trans (by rw [pi447245,hd])
  have pi448990 : primeCount 448990 = 37623 := by
    have hd : countDiff 447966 1024 = 69 := by decide +kernel
    exact (count_add 447966 1024 (by decide)).trans (by rw [pi447966,hd])
  have pi450014 : primeCount 450014 = 37708 := by
    have hd : countDiff 448990 1024 = 85 := by decide +kernel
    exact (count_add 448990 1024 (by decide)).trans (by rw [pi448990,hd])
  have pi451038 : primeCount 451038 = 37799 := by
    have hd : countDiff 450014 1024 = 91 := by decide +kernel
    exact (count_add 450014 1024 (by decide)).trans (by rw [pi450014,hd])
  have pi451555 : primeCount 451555 = 37836 := by
    have hd : countDiff 451038 517 = 37 := by decide +kernel
    exact (count_add 451038 517 (by decide)).trans (by rw [pi451038,hd])
  have pi452579 : primeCount 452579 = 37912 := by
    have hd : countDiff 451555 1024 = 76 := by decide +kernel
    exact (count_add 451555 1024 (by decide)).trans (by rw [pi451555,hd])
  have pi453603 : primeCount 453603 = 37978 := by
    have hd : countDiff 452579 1024 = 66 := by decide +kernel
    exact (count_add 452579 1024 (by decide)).trans (by rw [pi452579,hd])
  have pi454627 : primeCount 454627 = 38056 := by
    have hd : countDiff 453603 1024 = 78 := by decide +kernel
    exact (count_add 453603 1024 (by decide)).trans (by rw [pi453603,hd])
  have pi455248 : primeCount 455248 = 38101 := by
    have hd : countDiff 454627 621 = 45 := by decide +kernel
    exact (count_add 454627 621 (by decide)).trans (by rw [pi454627,hd])
  have pi456272 : primeCount 456272 = 38182 := by
    have hd : countDiff 455248 1024 = 81 := by decide +kernel
    exact (count_add 455248 1024 (by decide)).trans (by rw [pi455248,hd])
  have pi457296 : primeCount 457296 = 38264 := by
    have hd : countDiff 456272 1024 = 82 := by decide +kernel
    exact (count_add 456272 1024 (by decide)).trans (by rw [pi456272,hd])
  have pi458320 : primeCount 458320 = 38335 := by
    have hd : countDiff 457296 1024 = 71 := by decide +kernel
    exact (count_add 457296 1024 (by decide)).trans (by rw [pi457296,hd])
  have pi458724 : primeCount 458724 = 38366 := by
    have hd : countDiff 458320 404 = 31 := by decide +kernel
    exact (count_add 458320 404 (by decide)).trans (by rw [pi458320,hd])
  have pi459748 : primeCount 459748 = 38444 := by
    have hd : countDiff 458724 1024 = 78 := by decide +kernel
    exact (count_add 458724 1024 (by decide)).trans (by rw [pi458724,hd])
  have pi460772 : primeCount 460772 = 38513 := by
    have hd : countDiff 459748 1024 = 69 := by decide +kernel
    exact (count_add 459748 1024 (by decide)).trans (by rw [pi459748,hd])
  have pi461796 : primeCount 461796 = 38590 := by
    have hd : countDiff 460772 1024 = 77 := by decide +kernel
    exact (count_add 460772 1024 (by decide)).trans (by rw [pi460772,hd])
  have pi462199 : primeCount 462199 = 38618 := by
    have hd : countDiff 461796 403 = 28 := by decide +kernel
    exact (count_add 461796 403 (by decide)).trans (by rw [pi461796,hd])
  have pi463223 : primeCount 463223 = 38689 := by
    have hd : countDiff 462199 1024 = 71 := by decide +kernel
    exact (count_add 462199 1024 (by decide)).trans (by rw [pi462199,hd])
  have pi464247 : primeCount 464247 = 38775 := by
    have hd : countDiff 463223 1024 = 86 := by decide +kernel
    exact (count_add 463223 1024 (by decide)).trans (by rw [pi463223,hd])
  have pi465271 : primeCount 465271 = 38865 := by
    have hd : countDiff 464247 1024 = 90 := by decide +kernel
    exact (count_add 464247 1024 (by decide)).trans (by rw [pi464247,hd])
  have pi465507 : primeCount 465507 = 38881 := by
    have hd : countDiff 465271 236 = 16 := by decide +kernel
    exact (count_add 465271 236 (by decide)).trans (by rw [pi465271,hd])
  have pi466531 : primeCount 466531 = 38951 := by
    have hd : countDiff 465507 1024 = 70 := by decide +kernel
    exact (count_add 465507 1024 (by decide)).trans (by rw [pi465507,hd])
  have pi467555 : primeCount 467555 = 39027 := by
    have hd : countDiff 466531 1024 = 76 := by decide +kernel
    exact (count_add 466531 1024 (by decide)).trans (by rw [pi466531,hd])
  have pi468579 : primeCount 468579 = 39112 := by
    have hd : countDiff 467555 1024 = 85 := by decide +kernel
    exact (count_add 467555 1024 (by decide)).trans (by rw [pi467555,hd])
  have pi468959 : primeCount 468959 = 39148 := by
    have hd : countDiff 468579 380 = 36 := by decide +kernel
    exact (count_add 468579 380 (by decide)).trans (by rw [pi468579,hd])
  have pi469983 : primeCount 469983 = 39222 := by
    have hd : countDiff 468959 1024 = 74 := by decide +kernel
    exact (count_add 468959 1024 (by decide)).trans (by rw [pi468959,hd])
  have pi471007 : primeCount 471007 = 39311 := by
    have hd : countDiff 469983 1024 = 89 := by decide +kernel
    exact (count_add 469983 1024 (by decide)).trans (by rw [pi469983,hd])
  have pi472031 : primeCount 472031 = 39390 := by
    have hd : countDiff 471007 1024 = 79 := by decide +kernel
    exact (count_add 471007 1024 (by decide)).trans (by rw [pi471007,hd])
  have pi472467 : primeCount 472467 = 39424 := by
    have hd : countDiff 472031 436 = 34 := by decide +kernel
    exact (count_add 472031 436 (by decide)).trans (by rw [pi472031,hd])
  have pi473491 : primeCount 473491 = 39498 := by
    have hd : countDiff 472467 1024 = 74 := by decide +kernel
    exact (count_add 472467 1024 (by decide)).trans (by rw [pi472467,hd])
  have pi474515 : primeCount 474515 = 39580 := by
    have hd : countDiff 473491 1024 = 82 := by decide +kernel
    exact (count_add 473491 1024 (by decide)).trans (by rw [pi473491,hd])
  have pi475539 : primeCount 475539 = 39662 := by
    have hd : countDiff 474515 1024 = 82 := by decide +kernel
    exact (count_add 474515 1024 (by decide)).trans (by rw [pi474515,hd])
  have pi476094 : primeCount 476094 = 39715 := by
    have hd : countDiff 475539 555 = 53 := by decide +kernel
    exact (count_add 475539 555 (by decide)).trans (by rw [pi475539,hd])
  have pi477118 : primeCount 477118 = 39789 := by
    have hd : countDiff 476094 1024 = 74 := by decide +kernel
    exact (count_add 476094 1024 (by decide)).trans (by rw [pi476094,hd])
  have pi478142 : primeCount 478142 = 39859 := by
    have hd : countDiff 477118 1024 = 70 := by decide +kernel
    exact (count_add 477118 1024 (by decide)).trans (by rw [pi477118,hd])
  have pi479166 : primeCount 479166 = 39943 := by
    have hd : countDiff 478142 1024 = 84 := by decide +kernel
    exact (count_add 478142 1024 (by decide)).trans (by rw [pi478142,hd])
  have pi479920 : primeCount 479920 = 40000 := by
    have hd : countDiff 479166 754 = 57 := by decide +kernel
    exact (count_add 479166 754 (by decide)).trans (by rw [pi479166,hd])
  have pi480944 : primeCount 480944 = 40078 := by
    have hd : countDiff 479920 1024 = 78 := by decide +kernel
    exact (count_add 479920 1024 (by decide)).trans (by rw [pi479920,hd])
  have pi481968 : primeCount 481968 = 40159 := by
    have hd : countDiff 480944 1024 = 81 := by decide +kernel
    exact (count_add 480944 1024 (by decide)).trans (by rw [pi480944,hd])
  have pi482992 : primeCount 482992 = 40242 := by
    have hd : countDiff 481968 1024 = 83 := by decide +kernel
    exact (count_add 481968 1024 (by decide)).trans (by rw [pi481968,hd])
  have pi483671 : primeCount 483671 = 40291 := by
    have hd : countDiff 482992 679 = 49 := by decide +kernel
    exact (count_add 482992 679 (by decide)).trans (by rw [pi482992,hd])
  have pi484695 : primeCount 484695 = 40367 := by
    have hd : countDiff 483671 1024 = 76 := by decide +kernel
    exact (count_add 483671 1024 (by decide)).trans (by rw [pi483671,hd])
  have pi485719 : primeCount 485719 = 40429 := by
    have hd : countDiff 484695 1024 = 62 := by decide +kernel
    exact (count_add 484695 1024 (by decide)).trans (by rw [pi484695,hd])
  have pi486743 : primeCount 486743 = 40508 := by
    have hd : countDiff 485719 1024 = 79 := by decide +kernel
    exact (count_add 485719 1024 (by decide)).trans (by rw [pi485719,hd])
  have pi487503 : primeCount 487503 = 40568 := by
    have hd : countDiff 486743 760 = 60 := by decide +kernel
    exact (count_add 486743 760 (by decide)).trans (by rw [pi486743,hd])
  have pi488527 : primeCount 488527 = 40651 := by
    have hd : countDiff 487503 1024 = 83 := by decide +kernel
    exact (count_add 487503 1024 (by decide)).trans (by rw [pi487503,hd])
  have pi489551 : primeCount 489551 = 40730 := by
    have hd : countDiff 488527 1024 = 79 := by decide +kernel
    exact (count_add 488527 1024 (by decide)).trans (by rw [pi488527,hd])
  have pi490575 : primeCount 490575 = 40812 := by
    have hd : countDiff 489551 1024 = 82 := by decide +kernel
    exact (count_add 489551 1024 (by decide)).trans (by rw [pi489551,hd])
  have pi491153 : primeCount 491153 = 40853 := by
    have hd : countDiff 490575 578 = 41 := by decide +kernel
    exact (count_add 490575 578 (by decide)).trans (by rw [pi490575,hd])
  have pi492177 : primeCount 492177 = 40933 := by
    have hd : countDiff 491153 1024 = 80 := by decide +kernel
    exact (count_add 491153 1024 (by decide)).trans (by rw [pi491153,hd])
  have pi493201 : primeCount 493201 = 41008 := by
    have hd : countDiff 492177 1024 = 75 := by decide +kernel
    exact (count_add 492177 1024 (by decide)).trans (by rw [pi492177,hd])
  have pi494225 : primeCount 494225 = 41085 := by
    have hd : countDiff 493201 1024 = 77 := by decide +kernel
    exact (count_add 493201 1024 (by decide)).trans (by rw [pi493201,hd])
  have pi494909 : primeCount 494909 = 41143 := by
    have hd : countDiff 494225 684 = 58 := by decide +kernel
    exact (count_add 494225 684 (by decide)).trans (by rw [pi494225,hd])
  have pi495933 : primeCount 495933 = 41230 := by
    have hd : countDiff 494909 1024 = 87 := by decide +kernel
    exact (count_add 494909 1024 (by decide)).trans (by rw [pi494909,hd])
  have pi496957 : primeCount 496957 = 41301 := by
    have hd : countDiff 495933 1024 = 71 := by decide +kernel
    exact (count_add 495933 1024 (by decide)).trans (by rw [pi495933,hd])
  have pi497981 : primeCount 497981 = 41382 := by
    have hd : countDiff 496957 1024 = 81 := by decide +kernel
    exact (count_add 496957 1024 (by decide)).trans (by rw [pi496957,hd])
  have pi498734 : primeCount 498734 = 41435 := by
    have hd : countDiff 497981 753 = 53 := by decide +kernel
    exact (count_add 497981 753 (by decide)).trans (by rw [pi497981,hd])
  have pi499758 : primeCount 499758 = 41523 := by
    have hd : countDiff 498734 1024 = 88 := by decide +kernel
    exact (count_add 498734 1024 (by decide)).trans (by rw [pi498734,hd])
  have pi500782 : primeCount 500782 = 41598 := by
    have hd : countDiff 499758 1024 = 75 := by decide +kernel
    exact (count_add 499758 1024 (by decide)).trans (by rw [pi499758,hd])
  have pi501806 : primeCount 501806 = 41677 := by
    have hd : countDiff 500782 1024 = 79 := by decide +kernel
    exact (count_add 500782 1024 (by decide)).trans (by rw [pi500782,hd])
  have pi502588 : primeCount 502588 = 41729 := by
    have hd : countDiff 501806 782 = 52 := by decide +kernel
    exact (count_add 501806 782 (by decide)).trans (by rw [pi501806,hd])
  have pi503612 : primeCount 503612 = 41803 := by
    have hd : countDiff 502588 1024 = 74 := by decide +kernel
    exact (count_add 502588 1024 (by decide)).trans (by rw [pi502588,hd])
  have pi504636 : primeCount 504636 = 41882 := by
    have hd : countDiff 503612 1024 = 79 := by decide +kernel
    exact (count_add 503612 1024 (by decide)).trans (by rw [pi503612,hd])
  have pi505660 : primeCount 505660 = 41969 := by
    have hd : countDiff 504636 1024 = 87 := by decide +kernel
    exact (count_add 504636 1024 (by decide)).trans (by rw [pi504636,hd])
  have pi506470 : primeCount 506470 = 42025 := by
    have hd : countDiff 505660 810 = 56 := by decide +kernel
    exact (count_add 505660 810 (by decide)).trans (by rw [pi505660,hd])
  have pi507494 : primeCount 507494 = 42102 := by
    have hd : countDiff 506470 1024 = 77 := by decide +kernel
    exact (count_add 506470 1024 (by decide)).trans (by rw [pi506470,hd])
  have pi508518 : primeCount 508518 = 42180 := by
    have hd : countDiff 507494 1024 = 78 := by decide +kernel
    exact (count_add 507494 1024 (by decide)).trans (by rw [pi507494,hd])
  have pi509542 : primeCount 509542 = 42250 := by
    have hd : countDiff 508518 1024 = 70 := by decide +kernel
    exact (count_add 508518 1024 (by decide)).trans (by rw [pi508518,hd])
  have pi510381 : primeCount 510381 = 42323 := by
    have hd : countDiff 509542 839 = 73 := by decide +kernel
    exact (count_add 509542 839 (by decide)).trans (by rw [pi509542,hd])
  have pi511405 : primeCount 511405 = 42398 := by
    have hd : countDiff 510381 1024 = 75 := by decide +kernel
    exact (count_add 510381 1024 (by decide)).trans (by rw [pi510381,hd])
  have pi512429 : primeCount 512429 = 42467 := by
    have hd : countDiff 511405 1024 = 69 := by decide +kernel
    exact (count_add 511405 1024 (by decide)).trans (by rw [pi511405,hd])
  have pi513453 : primeCount 513453 = 42555 := by
    have hd : countDiff 512429 1024 = 88 := by decide +kernel
    exact (count_add 512429 1024 (by decide)).trans (by rw [pi512429,hd])
  have pi514320 : primeCount 514320 = 42621 := by
    have hd : countDiff 513453 867 = 66 := by decide +kernel
    exact (count_add 513453 867 (by decide)).trans (by rw [pi513453,hd])
  have pi515344 : primeCount 515344 = 42690 := by
    have hd : countDiff 514320 1024 = 69 := by decide +kernel
    exact (count_add 514320 1024 (by decide)).trans (by rw [pi514320,hd])
  have pi516368 : primeCount 516368 = 42769 := by
    have hd : countDiff 515344 1024 = 79 := by decide +kernel
    exact (count_add 515344 1024 (by decide)).trans (by rw [pi515344,hd])
  have pi517392 : primeCount 517392 = 42856 := by
    have hd : countDiff 516368 1024 = 87 := by decide +kernel
    exact (count_add 516368 1024 (by decide)).trans (by rw [pi516368,hd])
  have pi518262 : primeCount 518262 = 42931 := by
    have hd : countDiff 517392 870 = 75 := by decide +kernel
    exact (count_add 517392 870 (by decide)).trans (by rw [pi517392,hd])
  have pi519286 : primeCount 519286 = 43005 := by
    have hd : countDiff 518262 1024 = 74 := by decide +kernel
    exact (count_add 518262 1024 (by decide)).trans (by rw [pi518262,hd])
  have pi520310 : primeCount 520310 = 43081 := by
    have hd : countDiff 519286 1024 = 76 := by decide +kernel
    exact (count_add 519286 1024 (by decide)).trans (by rw [pi519286,hd])
  have pi521334 : primeCount 521334 = 43161 := by
    have hd : countDiff 520310 1024 = 80 := by decide +kernel
    exact (count_add 520310 1024 (by decide)).trans (by rw [pi520310,hd])
  have pi522358 : primeCount 522358 = 43245 := by
    have hd : countDiff 521334 1024 = 84 := by decide +kernel
    exact (count_add 521334 1024 (by decide)).trans (by rw [pi521334,hd])
  have pi522364 : primeCount 522364 = 43245 := by
    have hd : countDiff 522358 6 = 0 := by decide +kernel
    exact (count_add 522358 6 (by decide)).trans (by rw [pi522358,hd])
  have pi523388 : primeCount 523388 = 43317 := by
    have hd : countDiff 522364 1024 = 72 := by decide +kernel
    exact (count_add 522364 1024 (by decide)).trans (by rw [pi522364,hd])
  have pi524412 : primeCount 524412 = 43399 := by
    have hd : countDiff 523388 1024 = 82 := by decide +kernel
    exact (count_add 523388 1024 (by decide)).trans (by rw [pi523388,hd])
  have pi525436 : primeCount 525436 = 43476 := by
    have hd : countDiff 524412 1024 = 77 := by decide +kernel
    exact (count_add 524412 1024 (by decide)).trans (by rw [pi524412,hd])
  have pi526460 : primeCount 526460 = 43559 := by
    have hd : countDiff 525436 1024 = 83 := by decide +kernel
    exact (count_add 525436 1024 (by decide)).trans (by rw [pi525436,hd])
  have pi526522 : primeCount 526522 = 43563 := by
    have hd : countDiff 526460 62 = 4 := by decide +kernel
    exact (count_add 526460 62 (by decide)).trans (by rw [pi526460,hd])
  have pi527546 : primeCount 527546 = 43644 := by
    have hd : countDiff 526522 1024 = 81 := by decide +kernel
    exact (count_add 526522 1024 (by decide)).trans (by rw [pi526522,hd])
  have pi528570 : primeCount 528570 = 43716 := by
    have hd : countDiff 527546 1024 = 72 := by decide +kernel
    exact (count_add 527546 1024 (by decide)).trans (by rw [pi527546,hd])
  have pi529594 : primeCount 529594 = 43793 := by
    have hd : countDiff 528570 1024 = 77 := by decide +kernel
    exact (count_add 528570 1024 (by decide)).trans (by rw [pi528570,hd])
  have pi530618 : primeCount 530618 = 43875 := by
    have hd : countDiff 529594 1024 = 82 := by decide +kernel
    exact (count_add 529594 1024 (by decide)).trans (by rw [pi529594,hd])
  have pi530735 : primeCount 530735 = 43884 := by
    have hd : countDiff 530618 117 = 9 := by decide +kernel
    exact (count_add 530618 117 (by decide)).trans (by rw [pi530618,hd])
  have pi531759 : primeCount 531759 = 43954 := by
    have hd : countDiff 530735 1024 = 70 := by decide +kernel
    exact (count_add 530735 1024 (by decide)).trans (by rw [pi530735,hd])
  have pi532783 : primeCount 532783 = 44038 := by
    have hd : countDiff 531759 1024 = 84 := by decide +kernel
    exact (count_add 531759 1024 (by decide)).trans (by rw [pi531759,hd])
  have pi533807 : primeCount 533807 = 44108 := by
    have hd : countDiff 532783 1024 = 70 := by decide +kernel
    exact (count_add 532783 1024 (by decide)).trans (by rw [pi532783,hd])
  have pi534831 : primeCount 534831 = 44186 := by
    have hd : countDiff 533807 1024 = 78 := by decide +kernel
    exact (count_add 533807 1024 (by decide)).trans (by rw [pi533807,hd])
  have pi534991 : primeCount 534991 = 44198 := by
    have hd : countDiff 534831 160 = 12 := by decide +kernel
    exact (count_add 534831 160 (by decide)).trans (by rw [pi534831,hd])
  have pi536015 : primeCount 536015 = 44269 := by
    have hd : countDiff 534991 1024 = 71 := by decide +kernel
    exact (count_add 534991 1024 (by decide)).trans (by rw [pi534991,hd])
  have pi537039 : primeCount 537039 = 44362 := by
    have hd : countDiff 536015 1024 = 93 := by decide +kernel
    exact (count_add 536015 1024 (by decide)).trans (by rw [pi536015,hd])
  have pi538063 : primeCount 538063 = 44427 := by
    have hd : countDiff 537039 1024 = 65 := by decide +kernel
    exact (count_add 537039 1024 (by decide)).trans (by rw [pi537039,hd])
  have pi539087 : primeCount 539087 = 44505 := by
    have hd : countDiff 538063 1024 = 78 := by decide +kernel
    exact (count_add 538063 1024 (by decide)).trans (by rw [pi538063,hd])
  have pi539157 : primeCount 539157 = 44514 := by
    have hd : countDiff 539087 70 = 9 := by decide +kernel
    exact (count_add 539087 70 (by decide)).trans (by rw [pi539087,hd])
  have pi540181 : primeCount 540181 = 44585 := by
    have hd : countDiff 539157 1024 = 71 := by decide +kernel
    exact (count_add 539157 1024 (by decide)).trans (by rw [pi539157,hd])
  have pi541205 : primeCount 541205 = 44659 := by
    have hd : countDiff 540181 1024 = 74 := by decide +kernel
    exact (count_add 540181 1024 (by decide)).trans (by rw [pi540181,hd])
  have pi542229 : primeCount 542229 = 44745 := by
    have hd : countDiff 541205 1024 = 86 := by decide +kernel
    exact (count_add 541205 1024 (by decide)).trans (by rw [pi541205,hd])
  have pi543253 : primeCount 543253 = 44821 := by
    have hd : countDiff 542229 1024 = 76 := by decide +kernel
    exact (count_add 542229 1024 (by decide)).trans (by rw [pi542229,hd])
  have pi543352 : primeCount 543352 = 44831 := by
    have hd : countDiff 543253 99 = 10 := by decide +kernel
    exact (count_add 543253 99 (by decide)).trans (by rw [pi543253,hd])
  have pi544376 : primeCount 544376 = 44905 := by
    have hd : countDiff 543352 1024 = 74 := by decide +kernel
    exact (count_add 543352 1024 (by decide)).trans (by rw [pi543352,hd])
  have pi545400 : primeCount 545400 = 44973 := by
    have hd : countDiff 544376 1024 = 68 := by decide +kernel
    exact (count_add 544376 1024 (by decide)).trans (by rw [pi544376,hd])
  have pi546424 : primeCount 546424 = 45053 := by
    have hd : countDiff 545400 1024 = 80 := by decide +kernel
    exact (count_add 545400 1024 (by decide)).trans (by rw [pi545400,hd])
  have pi547448 : primeCount 547448 = 45123 := by
    have hd : countDiff 546424 1024 = 70 := by decide +kernel
    exact (count_add 546424 1024 (by decide)).trans (by rw [pi546424,hd])
  have pi547562 : primeCount 547562 = 45134 := by
    have hd : countDiff 547448 114 = 11 := by decide +kernel
    exact (count_add 547448 114 (by decide)).trans (by rw [pi547448,hd])
  have pi548586 : primeCount 548586 = 45212 := by
    have hd : countDiff 547562 1024 = 78 := by decide +kernel
    exact (count_add 547562 1024 (by decide)).trans (by rw [pi547562,hd])
  have pi549610 : primeCount 549610 = 45293 := by
    have hd : countDiff 548586 1024 = 81 := by decide +kernel
    exact (count_add 548586 1024 (by decide)).trans (by rw [pi548586,hd])
  have pi550634 : primeCount 550634 = 45369 := by
    have hd : countDiff 549610 1024 = 76 := by decide +kernel
    exact (count_add 549610 1024 (by decide)).trans (by rw [pi549610,hd])
  have pi551589 : primeCount 551589 = 45445 := by
    have hd : countDiff 550634 955 = 76 := by decide +kernel
    exact (count_add 550634 955 (by decide)).trans (by rw [pi550634,hd])
  have pi552613 : primeCount 552613 = 45520 := by
    have hd : countDiff 551589 1024 = 75 := by decide +kernel
    exact (count_add 551589 1024 (by decide)).trans (by rw [pi551589,hd])
  have pi553637 : primeCount 553637 = 45599 := by
    have hd : countDiff 552613 1024 = 79 := by decide +kernel
    exact (count_add 552613 1024 (by decide)).trans (by rw [pi552613,hd])
  have pi554661 : primeCount 554661 = 45672 := by
    have hd : countDiff 553637 1024 = 73 := by decide +kernel
    exact (count_add 553637 1024 (by decide)).trans (by rw [pi553637,hd])
  have pi555685 : primeCount 555685 = 45748 := by
    have hd : countDiff 554661 1024 = 76 := by decide +kernel
    exact (count_add 554661 1024 (by decide)).trans (by rw [pi554661,hd])
  have pi555724 : primeCount 555724 = 45751 := by
    have hd : countDiff 555685 39 = 3 := by decide +kernel
    exact (count_add 555685 39 (by decide)).trans (by rw [pi555685,hd])
  have pi556748 : primeCount 556748 = 45827 := by
    have hd : countDiff 555724 1024 = 76 := by decide +kernel
    exact (count_add 555724 1024 (by decide)).trans (by rw [pi555724,hd])
  have pi557772 : primeCount 557772 = 45907 := by
    have hd : countDiff 556748 1024 = 80 := by decide +kernel
    exact (count_add 556748 1024 (by decide)).trans (by rw [pi556748,hd])
  have pi558796 : primeCount 558796 = 45982 := by
    have hd : countDiff 557772 1024 = 75 := by decide +kernel
    exact (count_add 557772 1024 (by decide)).trans (by rw [pi557772,hd])
  have pi559795 : primeCount 559795 = 46056 := by
    have hd : countDiff 558796 999 = 74 := by decide +kernel
    exact (count_add 558796 999 (by decide)).trans (by rw [pi558796,hd])
  have n436983 : Cert 436983 2353904 2353907 129876 := certify 436983 129876495670000000000000 129876495760000000000000 25639988680000000000000 25639988780000000000000 2353904 2353907 129876 (by decide +kernel)
  have n440629 : Cert 440629 2371864 2371867 129959 := certify 440629 129959585260000000000000 129959585350000000000000 25646384220000000000000 25646384320000000000000 2371864 2371867 129959 (by decide +kernel)
  have n444173 : Cert 444173 2389312 2389315 130039 := certify 444173 130039694010000000000000 130039694100000000000000 25652546450000000000000 25652546550000000000000 2389312 2389315 130039 (by decide +kernel)
  have n447966 : Cert 447966 2407973 2407976 130124 := certify 447966 130124726110000000000000 130124726200000000000000 25659083250000000000000 25659083340000000000000 2407973 2407976 130124 (by decide +kernel)
  have n451555 : Cert 451555 2425620 2425623 130204 := certify 451555 130204524560000000000000 130204524650000000000000 25665213830000000000000 25665213920000000000000 2425620 2425623 130204 (by decide +kernel)
  have n455248 : Cert 455248 2443767 2443770 130285 := certify 455248 130285976000000000000000 130285976090000000000000 25671467520000000000000 25671467620000000000000 2443767 2443770 130285 (by decide +kernel)
  have n458724 : Cert 458724 2460837 2460840 130362 := certify 458724 130362039960000000000000 130362040050000000000000 25677304050000000000000 25677304150000000000000 2460837 2460840 130362 (by decide +kernel)
  have n462199 : Cert 462199 2477892 2477895 130437 := certify 462199 130437508090000000000000 130437508180000000000000 25683091490000000000000 25683091590000000000000 2477892 2477895 130437 (by decide +kernel)
  have n465507 : Cert 465507 2494118 2494121 130508 := certify 465507 130508824090000000000000 130508824180000000000000 25688557450000000000000 25688557540000000000000 2494118 2494121 130508 (by decide +kernel)
  have n468959 : Cert 468959 2511042 2511045 130582 := certify 468959 130582706190000000000000 130582706280000000000000 25694216920000000000000 25694217020000000000000 2511042 2511045 130582 (by decide +kernel)
  have n472467 : Cert 472467 2528230 2528233 130657 := certify 472467 130657231780000000000000 130657231870000000000000 25699922450000000000000 25699922550000000000000 2528230 2528233 130657 (by decide +kernel)
  have n476094 : Cert 476094 2545991 2545994 130733 := certify 476094 130733705880000000000000 130733705970000000000000 25705773770000000000000 25705773870000000000000 2545991 2545994 130733 (by decide +kernel)
  have n479920 : Cert 479920 2564715 2564718 130813 := certify 479920 130813746980000000000000 130813747070000000000000 25711894350000000000000 25711894450000000000000 2564715 2564718 130813 (by decide +kernel)
  have n483671 : Cert 483671 2583061 2583064 130891 := certify 483671 130891601980000000000000 130891602070000000000000 25717844170000000000000 25717844270000000000000 2583061 2583064 130891 (by decide +kernel)
  have n487503 : Cert 487503 2601792 2601795 130970 := certify 487503 130970517190000000000000 130970517280000000000000 25723871410000000000000 25723871500000000000000 2601792 2601795 130970 (by decide +kernel)
  have n491153 : Cert 491153 2619623 2619626 131045 := certify 491153 131045109630000000000000 131045109720000000000000 25729565150000000000000 25729565240000000000000 2619623 2619626 131045 (by decide +kernel)
  have n494909 : Cert 494909 2637962 2637965 131121 := certify 494909 131121291820000000000000 131121291910000000000000 25735376890000000000000 25735376990000000000000 2637962 2637965 131121 (by decide +kernel)
  have n498734 : Cert 498734 2656626 2656629 131198 := certify 498734 131198281620000000000000 131198281710000000000000 25741246820000000000000 25741246910000000000000 2656626 2656629 131198 (by decide +kernel)
  have n502588 : Cert 502588 2675421 2675424 131275 := certify 502588 131275260230000000000000 131275260320000000000000 25747112440000000000000 25747112540000000000000 2675421 2675424 131275 (by decide +kernel)
  have n506470 : Cert 506470 2694341 2694344 131352 := certify 506470 131352203660000000000000 131352203750000000000000 25752971960000000000000 25752972050000000000000 2694341 2694344 131352 (by decide +kernel)
  have n510381 : Cert 510381 2713391 2713394 131429 := certify 510381 131429127800000000000000 131429127890000000000000 25758826570000000000000 25758826660000000000000 2713391 2713394 131429 (by decide +kernel)
  have n514320 : Cert 514320 2732567 2732570 131506 := certify 514320 131506009140000000000000 131506009230000000000000 25764674500000000000000 25764674600000000000000 2732567 2732570 131506 (by decide +kernel)
  have n518262 : Cert 518262 2751746 2751749 131582 := certify 518262 131582361800000000000000 131582361890000000000000 25770478840000000000000 25770478930000000000000 2751746 2751749 131582 (by decide +kernel)
  have n522364 : Cert 522364 2771691 2771694 131661 := certify 522364 131661199370000000000000 131661199460000000000000 25776468540000000000000 25776468640000000000000 2771691 2771694 131661 (by decide +kernel)
  have n526522 : Cert 526522 2791897 2791900 131740 := certify 526522 131740483910000000000000 131740484000000000000000 25782488590000000000000 25782488690000000000000 2791897 2791900 131740 (by decide +kernel)
  have n530735 : Cert 530735 2812358 2812361 131820 := certify 530735 131820181130000000000000 131820181220000000000000 25788536320000000000000 25788536420000000000000 2812358 2812361 131820 (by decide +kernel)
  have n534991 : Cert 534991 2833015 2833018 131900 := certify 534991 131900051990000000000000 131900052080000000000000 25794593560000000000000 25794593660000000000000 2833015 2833018 131900 (by decide +kernel)
  have n539157 : Cert 539157 2853223 2853226 131977 := certify 539157 131977620830000000000000 131977620920000000000000 25800472720000000000000 25800472810000000000000 2853223 2853226 131977 (by decide +kernel)
  have n543352 : Cert 543352 2873560 2873563 132055 := certify 543352 132055126350000000000000 132055126440000000000000 25806343620000000000000 25806343710000000000000 2873560 2873563 132055 (by decide +kernel)
  have n547562 : Cert 547562 2893957 2893960 132132 := certify 547562 132132309720000000000000 132132309810000000000000 25812186690000000000000 25812186790000000000000 2893957 2893960 132132 (by decide +kernel)
  have n551589 : Cert 551589 2913457 2913460 132205 := certify 551589 132205584780000000000000 132205584870000000000000 25817730740000000000000 25817730840000000000000 2913457 2913460 132205 (by decide +kernel)
  have n555724 : Cert 555724 2933469 2933472 132280 := certify 555724 132280270430000000000000 132280270520000000000000 25823378350000000000000 25823378450000000000000 2933469 2933472 132280 (by decide +kernel)
  have n559795 : Cert 559795 2953160 2953163 132353 := certify 559795 132353259200000000000000 132353259290000000000000 25828894560000000000000 25828894660000000000000 2953160 2953163 132353 (by decide +kernel)
  have c436983 : Closed constant 436983 440629 := cell 436983 440629 2353904 2353907 129876 2371864 2371867 129959 36719 36990 21853 66104 n436983 n440629 pi436983 pi440629 (by decide)
  have c440629 : Closed constant 440629 444173 := cell 440629 444173 2371864 2371867 129959 2389312 2389315 130039 36990 37280 21958 66379 n440629 n444173 pi440629 pi444173 (by decide)
  have c444173 : Closed constant 444173 447966 := cell 444173 447966 2389312 2389315 130039 2407973 2407976 130124 37280 37554 22060 66646 n444173 n447966 pi444173 pi447966 (by decide)
  have c447966 : Closed constant 447966 451555 := cell 447966 451555 2407973 2407976 130124 2425620 2425623 130204 37554 37836 22168 66930 n447966 n451555 pi447966 pi451555 (by decide)
  have c451555 : Closed constant 451555 455248 := cell 451555 455248 2425620 2425623 130204 2443767 2443770 130285 37836 38101 22270 67197 n451555 n455248 pi451555 pi455248 (by decide)
  have c455248 : Closed constant 455248 458724 := cell 455248 458724 2443767 2443770 130285 2460837 2460840 130362 38101 38366 22376 67472 n455248 n458724 pi455248 pi458724 (by decide)
  have c458724 : Closed constant 458724 462199 := cell 458724 462199 2460837 2460840 130362 2477892 2477895 130437 38366 38618 22474 67729 n458724 n462199 pi458724 pi462199 (by decide)
  have c462199 : Closed constant 462199 465507 := cell 462199 465507 2477892 2477895 130437 2494118 2494121 130508 38618 38881 22572 67985 n462199 n465507 pi462199 pi465507 (by decide)
  have c465507 : Closed constant 465507 468959 := cell 465507 468959 2494118 2494121 130508 2511042 2511045 130582 38881 39148 22665 68228 n465507 n468959 pi465507 pi468959 (by decide)
  have c468959 : Closed constant 468959 472467 := cell 468959 472467 2511042 2511045 130582 2528230 2528233 130657 39148 39424 22762 68480 n468959 n472467 pi468959 pi472467 (by decide)
  have c472467 : Closed constant 472467 476094 := cell 472467 476094 2528230 2528233 130657 2545991 2545994 130733 39424 39715 22860 68736 n472467 n476094 pi472467 pi476094 (by decide)
  have c476094 : Closed constant 476094 479920 := cell 476094 479920 2545991 2545994 130733 2564715 2564718 130813 39715 40000 22961 68999 n476094 n479920 pi476094 pi479920 (by decide)
  have c479920 : Closed constant 479920 483671 := cell 479920 483671 2564715 2564718 130813 2583061 2583064 130891 40000 40291 23067 69276 n479920 n483671 pi479920 pi483671 (by decide)
  have c483671 : Closed constant 483671 487503 := cell 483671 487503 2583061 2583064 130891 2601792 2601795 130970 40291 40568 23171 69546 n483671 n487503 pi483671 pi487503 (by decide)
  have c487503 : Closed constant 487503 491153 := cell 487503 491153 2601792 2601795 130970 2619623 2619626 131045 40568 40853 23276 69821 n487503 n491153 pi487503 pi491153 (by decide)
  have c491153 : Closed constant 491153 494909 := cell 491153 494909 2619623 2619626 131045 2637962 2637965 131121 40853 41143 23377 70082 n491153 n494909 pi491153 pi494909 (by decide)
  have c494909 : Closed constant 494909 498734 := cell 494909 498734 2637962 2637965 131121 2656626 2656629 131198 41143 41435 23479 70349 n494909 n498734 pi494909 pi498734 (by decide)
  have c498734 : Closed constant 498734 502588 := cell 498734 502588 2656626 2656629 131198 2675421 2675424 131275 41435 41729 23584 70621 n498734 n502588 pi498734 pi502588 (by decide)
  have c502588 : Closed constant 502588 506470 := cell 502588 506470 2675421 2675424 131275 2694341 2694344 131352 41729 42025 23689 70893 n502588 n506470 pi502588 pi506470 (by decide)
  have c506470 : Closed constant 506470 510381 := cell 506470 510381 2694341 2694344 131352 2713391 2713394 131429 42025 42323 23794 71166 n506470 n510381 pi506470 pi510381 (by decide)
  have c510381 : Closed constant 510381 514320 := cell 510381 514320 2713391 2713394 131429 2732567 2732570 131506 42323 42621 23900 71440 n510381 n514320 pi510381 pi514320 (by decide)
  have c514320 : Closed constant 514320 518262 := cell 514320 518262 2732567 2732570 131506 2751746 2751749 131582 42621 42931 24006 71716 n514320 n518262 pi514320 pi518262 (by decide)
  have c518262 : Closed constant 518262 522364 := cell 518262 522364 2751746 2751749 131582 2771691 2771694 131661 42931 43245 24112 71990 n518262 n522364 pi518262 pi522364 (by decide)
  have c522364 : Closed constant 522364 526522 := cell 522364 526522 2771691 2771694 131661 2791897 2791900 131740 43245 43563 24221 72274 n522364 n526522 pi522364 pi526522 (by decide)
  have c526522 : Closed constant 526522 530735 := cell 526522 530735 2791897 2791900 131740 2812358 2812361 131820 43563 43884 24332 72561 n526522 n530735 pi526522 pi530735 (by decide)
  have c530735 : Closed constant 530735 534991 := cell 530735 534991 2812358 2812361 131820 2833015 2833018 131900 43884 44198 24444 72851 n530735 n534991 pi530735 pi534991 (by decide)
  have c534991 : Closed constant 534991 539157 := cell 534991 539157 2833015 2833018 131900 2853223 2853226 131977 44198 44514 24557 73143 n534991 n539157 pi534991 pi539157 (by decide)
  have c539157 : Closed constant 539157 543352 := cell 539157 543352 2853223 2853226 131977 2873560 2873563 132055 44514 44831 24667 73427 n539157 n543352 pi539157 pi543352 (by decide)
  have c543352 : Closed constant 543352 547562 := cell 543352 547562 2873560 2873563 132055 2893957 2893960 132132 44831 45134 24777 73712 n543352 n547562 pi543352 pi547562 (by decide)
  have c547562 : Closed constant 547562 551589 := cell 547562 551589 2893957 2893960 132132 2913457 2913460 132205 45134 45445 24887 73997 n547562 n551589 pi547562 pi551589 (by decide)
  have c551589 : Closed constant 551589 555724 := cell 551589 555724 2913457 2913460 132205 2933469 2933472 132280 45445 45751 24993 74269 n551589 n555724 pi551589 pi555724 (by decide)
  have c555724 : Closed constant 555724 559795 := cell 555724 559795 2933469 2933472 132280 2953160 2953163 132353 45751 46056 25100 74546 n555724 n559795 pi555724 pi559795 (by decide)
  exact ⟨pi559795,(SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join c436983 c440629) (SchoenfeldBridge.join c444173 c447966)) (SchoenfeldBridge.join (SchoenfeldBridge.join c451555 c455248) (SchoenfeldBridge.join c458724 c462199))) (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join c465507 c468959) (SchoenfeldBridge.join c472467 c476094)) (SchoenfeldBridge.join (SchoenfeldBridge.join c479920 c483671) (SchoenfeldBridge.join c487503 c491153)))) (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join c494909 c498734) (SchoenfeldBridge.join c502588 c506470)) (SchoenfeldBridge.join (SchoenfeldBridge.join c510381 c514320) (SchoenfeldBridge.join c518262 c522364))) (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join c526522 c530735) (SchoenfeldBridge.join c534991 c539157)) (SchoenfeldBridge.join (SchoenfeldBridge.join c543352 c547562) (SchoenfeldBridge.join c551589 c555724)))))⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem step559795 : Step 559795 702508 46056 56731 := by
  intro pi559795
  have pi560819 : primeCount 560819 = 46144 := by
    have hd : countDiff 559795 1024 = 88 := by decide +kernel
    exact (count_add 559795 1024 (by decide)).trans (by rw [pi559795,hd])
  have pi561843 : primeCount 561843 = 46209 := by
    have hd : countDiff 560819 1024 = 65 := by decide +kernel
    exact (count_add 560819 1024 (by decide)).trans (by rw [pi560819,hd])
  have pi562867 : primeCount 562867 = 46289 := by
    have hd : countDiff 561843 1024 = 80 := by decide +kernel
    exact (count_add 561843 1024 (by decide)).trans (by rw [pi561843,hd])
  have pi563855 : primeCount 563855 = 46359 := by
    have hd : countDiff 562867 988 = 70 := by decide +kernel
    exact (count_add 562867 988 (by decide)).trans (by rw [pi562867,hd])
  have pi564879 : primeCount 564879 = 46434 := by
    have hd : countDiff 563855 1024 = 75 := by decide +kernel
    exact (count_add 563855 1024 (by decide)).trans (by rw [pi563855,hd])
  have pi565903 : primeCount 565903 = 46516 := by
    have hd : countDiff 564879 1024 = 82 := by decide +kernel
    exact (count_add 564879 1024 (by decide)).trans (by rw [pi564879,hd])
  have pi566927 : primeCount 566927 = 46589 := by
    have hd : countDiff 565903 1024 = 73 := by decide +kernel
    exact (count_add 565903 1024 (by decide)).trans (by rw [pi565903,hd])
  have pi567890 : primeCount 567890 = 46659 := by
    have hd : countDiff 566927 963 = 70 := by decide +kernel
    exact (count_add 566927 963 (by decide)).trans (by rw [pi566927,hd])
  have pi568914 : primeCount 568914 = 46733 := by
    have hd : countDiff 567890 1024 = 74 := by decide +kernel
    exact (count_add 567890 1024 (by decide)).trans (by rw [pi567890,hd])
  have pi569938 : primeCount 569938 = 46816 := by
    have hd : countDiff 568914 1024 = 83 := by decide +kernel
    exact (count_add 568914 1024 (by decide)).trans (by rw [pi568914,hd])
  have pi570962 : primeCount 570962 = 46902 := by
    have hd : countDiff 569938 1024 = 86 := by decide +kernel
    exact (count_add 569938 1024 (by decide)).trans (by rw [pi569938,hd])
  have pi571887 : primeCount 571887 = 46971 := by
    have hd : countDiff 570962 925 = 69 := by decide +kernel
    exact (count_add 570962 925 (by decide)).trans (by rw [pi570962,hd])
  have pi572911 : primeCount 572911 = 47054 := by
    have hd : countDiff 571887 1024 = 83 := by decide +kernel
    exact (count_add 571887 1024 (by decide)).trans (by rw [pi571887,hd])
  have pi573935 : primeCount 573935 = 47128 := by
    have hd : countDiff 572911 1024 = 74 := by decide +kernel
    exact (count_add 572911 1024 (by decide)).trans (by rw [pi572911,hd])
  have pi574959 : primeCount 574959 = 47200 := by
    have hd : countDiff 573935 1024 = 72 := by decide +kernel
    exact (count_add 573935 1024 (by decide)).trans (by rw [pi573935,hd])
  have pi575983 : primeCount 575983 = 47279 := by
    have hd : countDiff 574959 1024 = 79 := by decide +kernel
    exact (count_add 574959 1024 (by decide)).trans (by rw [pi574959,hd])
  have pi576046 : primeCount 576046 = 47286 := by
    have hd : countDiff 575983 63 = 7 := by decide +kernel
    exact (count_add 575983 63 (by decide)).trans (by rw [pi575983,hd])
  have pi577070 : primeCount 577070 = 47365 := by
    have hd : countDiff 576046 1024 = 79 := by decide +kernel
    exact (count_add 576046 1024 (by decide)).trans (by rw [pi576046,hd])
  have pi578094 : primeCount 578094 = 47442 := by
    have hd : countDiff 577070 1024 = 77 := by decide +kernel
    exact (count_add 577070 1024 (by decide)).trans (by rw [pi577070,hd])
  have pi579118 : primeCount 579118 = 47519 := by
    have hd : countDiff 578094 1024 = 77 := by decide +kernel
    exact (count_add 578094 1024 (by decide)).trans (by rw [pi578094,hd])
  have pi580142 : primeCount 580142 = 47595 := by
    have hd : countDiff 579118 1024 = 76 := by decide +kernel
    exact (count_add 579118 1024 (by decide)).trans (by rw [pi579118,hd])
  have pi580247 : primeCount 580247 = 47603 := by
    have hd : countDiff 580142 105 = 8 := by decide +kernel
    exact (count_add 580142 105 (by decide)).trans (by rw [pi580142,hd])
  have pi581271 : primeCount 581271 = 47683 := by
    have hd : countDiff 580247 1024 = 80 := by decide +kernel
    exact (count_add 580247 1024 (by decide)).trans (by rw [pi580247,hd])
  have pi582295 : primeCount 582295 = 47762 := by
    have hd : countDiff 581271 1024 = 79 := by decide +kernel
    exact (count_add 581271 1024 (by decide)).trans (by rw [pi581271,hd])
  have pi583319 : primeCount 583319 = 47838 := by
    have hd : countDiff 582295 1024 = 76 := by decide +kernel
    exact (count_add 582295 1024 (by decide)).trans (by rw [pi582295,hd])
  have pi584343 : primeCount 584343 = 47909 := by
    have hd : countDiff 583319 1024 = 71 := by decide +kernel
    exact (count_add 583319 1024 (by decide)).trans (by rw [pi583319,hd])
  have pi584478 : primeCount 584478 = 47922 := by
    have hd : countDiff 584343 135 = 13 := by decide +kernel
    exact (count_add 584343 135 (by decide)).trans (by rw [pi584343,hd])
  have pi585502 : primeCount 585502 = 48000 := by
    have hd : countDiff 584478 1024 = 78 := by decide +kernel
    exact (count_add 584478 1024 (by decide)).trans (by rw [pi584478,hd])
  have pi586526 : primeCount 586526 = 48082 := by
    have hd : countDiff 585502 1024 = 82 := by decide +kernel
    exact (count_add 585502 1024 (by decide)).trans (by rw [pi585502,hd])
  have pi587550 : primeCount 587550 = 48170 := by
    have hd : countDiff 586526 1024 = 88 := by decide +kernel
    exact (count_add 586526 1024 (by decide)).trans (by rw [pi586526,hd])
  have pi588574 : primeCount 588574 = 48254 := by
    have hd : countDiff 587550 1024 = 84 := by decide +kernel
    exact (count_add 587550 1024 (by decide)).trans (by rw [pi587550,hd])
  have pi588737 : primeCount 588737 = 48265 := by
    have hd : countDiff 588574 163 = 11 := by decide +kernel
    exact (count_add 588574 163 (by decide)).trans (by rw [pi588574,hd])
  have pi589761 : primeCount 589761 = 48335 := by
    have hd : countDiff 588737 1024 = 70 := by decide +kernel
    exact (count_add 588737 1024 (by decide)).trans (by rw [pi588737,hd])
  have pi590785 : primeCount 590785 = 48407 := by
    have hd : countDiff 589761 1024 = 72 := by decide +kernel
    exact (count_add 589761 1024 (by decide)).trans (by rw [pi589761,hd])
  have pi591809 : primeCount 591809 = 48478 := by
    have hd : countDiff 590785 1024 = 71 := by decide +kernel
    exact (count_add 590785 1024 (by decide)).trans (by rw [pi590785,hd])
  have pi592833 : primeCount 592833 = 48554 := by
    have hd : countDiff 591809 1024 = 76 := by decide +kernel
    exact (count_add 591809 1024 (by decide)).trans (by rw [pi591809,hd])
  have pi593318 : primeCount 593318 = 48597 := by
    have hd : countDiff 592833 485 = 43 := by decide +kernel
    exact (count_add 592833 485 (by decide)).trans (by rw [pi592833,hd])
  have pi594342 : primeCount 594342 = 48672 := by
    have hd : countDiff 593318 1024 = 75 := by decide +kernel
    exact (count_add 593318 1024 (by decide)).trans (by rw [pi593318,hd])
  have pi595366 : primeCount 595366 = 48761 := by
    have hd : countDiff 594342 1024 = 89 := by decide +kernel
    exact (count_add 594342 1024 (by decide)).trans (by rw [pi594342,hd])
  have pi596390 : primeCount 596390 = 48832 := by
    have hd : countDiff 595366 1024 = 71 := by decide +kernel
    exact (count_add 595366 1024 (by decide)).trans (by rw [pi595366,hd])
  have pi597414 : primeCount 597414 = 48908 := by
    have hd : countDiff 596390 1024 = 76 := by decide +kernel
    exact (count_add 596390 1024 (by decide)).trans (by rw [pi596390,hd])
  have pi597757 : primeCount 597757 = 48935 := by
    have hd : countDiff 597414 343 = 27 := by decide +kernel
    exact (count_add 597414 343 (by decide)).trans (by rw [pi597414,hd])
  have pi598781 : primeCount 598781 = 49006 := by
    have hd : countDiff 597757 1024 = 71 := by decide +kernel
    exact (count_add 597757 1024 (by decide)).trans (by rw [pi597757,hd])
  have pi599805 : primeCount 599805 = 49084 := by
    have hd : countDiff 598781 1024 = 78 := by decide +kernel
    exact (count_add 598781 1024 (by decide)).trans (by rw [pi598781,hd])
  have pi600829 : primeCount 600829 = 49158 := by
    have hd : countDiff 599805 1024 = 74 := by decide +kernel
    exact (count_add 599805 1024 (by decide)).trans (by rw [pi599805,hd])
  have pi601853 : primeCount 601853 = 49237 := by
    have hd : countDiff 600829 1024 = 79 := by decide +kernel
    exact (count_add 600829 1024 (by decide)).trans (by rw [pi600829,hd])
  have pi602277 : primeCount 602277 = 49271 := by
    have hd : countDiff 601853 424 = 34 := by decide +kernel
    exact (count_add 601853 424 (by decide)).trans (by rw [pi601853,hd])
  have pi603301 : primeCount 603301 = 49349 := by
    have hd : countDiff 602277 1024 = 78 := by decide +kernel
    exact (count_add 602277 1024 (by decide)).trans (by rw [pi602277,hd])
  have pi604325 : primeCount 604325 = 49426 := by
    have hd : countDiff 603301 1024 = 77 := by decide +kernel
    exact (count_add 603301 1024 (by decide)).trans (by rw [pi603301,hd])
  have pi605349 : primeCount 605349 = 49506 := by
    have hd : countDiff 604325 1024 = 80 := by decide +kernel
    exact (count_add 604325 1024 (by decide)).trans (by rw [pi604325,hd])
  have pi606373 : primeCount 606373 = 49579 := by
    have hd : countDiff 605349 1024 = 73 := by decide +kernel
    exact (count_add 605349 1024 (by decide)).trans (by rw [pi605349,hd])
  have pi606773 : primeCount 606773 = 49608 := by
    have hd : countDiff 606373 400 = 29 := by decide +kernel
    exact (count_add 606373 400 (by decide)).trans (by rw [pi606373,hd])
  have pi607797 : primeCount 607797 = 49685 := by
    have hd : countDiff 606773 1024 = 77 := by decide +kernel
    exact (count_add 606773 1024 (by decide)).trans (by rw [pi606773,hd])
  have pi608821 : primeCount 608821 = 49764 := by
    have hd : countDiff 607797 1024 = 79 := by decide +kernel
    exact (count_add 607797 1024 (by decide)).trans (by rw [pi607797,hd])
  have pi609845 : primeCount 609845 = 49849 := by
    have hd : countDiff 608821 1024 = 85 := by decide +kernel
    exact (count_add 608821 1024 (by decide)).trans (by rw [pi608821,hd])
  have pi610869 : primeCount 610869 = 49924 := by
    have hd : countDiff 609845 1024 = 75 := by decide +kernel
    exact (count_add 609845 1024 (by decide)).trans (by rw [pi609845,hd])
  have pi611286 : primeCount 611286 = 49953 := by
    have hd : countDiff 610869 417 = 29 := by decide +kernel
    exact (count_add 610869 417 (by decide)).trans (by rw [pi610869,hd])
  have pi612310 : primeCount 612310 = 50032 := by
    have hd : countDiff 611286 1024 = 79 := by decide +kernel
    exact (count_add 611286 1024 (by decide)).trans (by rw [pi611286,hd])
  have pi613334 : primeCount 613334 = 50107 := by
    have hd : countDiff 612310 1024 = 75 := by decide +kernel
    exact (count_add 612310 1024 (by decide)).trans (by rw [pi612310,hd])
  have pi614358 : primeCount 614358 = 50183 := by
    have hd : countDiff 613334 1024 = 76 := by decide +kernel
    exact (count_add 613334 1024 (by decide)).trans (by rw [pi613334,hd])
  have pi615382 : primeCount 615382 = 50256 := by
    have hd : countDiff 614358 1024 = 73 := by decide +kernel
    exact (count_add 614358 1024 (by decide)).trans (by rw [pi614358,hd])
  have pi615907 : primeCount 615907 = 50301 := by
    have hd : countDiff 615382 525 = 45 := by decide +kernel
    exact (count_add 615382 525 (by decide)).trans (by rw [pi615382,hd])
  have pi616931 : primeCount 616931 = 50384 := by
    have hd : countDiff 615907 1024 = 83 := by decide +kernel
    exact (count_add 615907 1024 (by decide)).trans (by rw [pi615907,hd])
  have pi617955 : primeCount 617955 = 50468 := by
    have hd : countDiff 616931 1024 = 84 := by decide +kernel
    exact (count_add 616931 1024 (by decide)).trans (by rw [pi616931,hd])
  have pi618979 : primeCount 618979 = 50537 := by
    have hd : countDiff 617955 1024 = 69 := by decide +kernel
    exact (count_add 617955 1024 (by decide)).trans (by rw [pi617955,hd])
  have pi620003 : primeCount 620003 = 50613 := by
    have hd : countDiff 618979 1024 = 76 := by decide +kernel
    exact (count_add 618979 1024 (by decide)).trans (by rw [pi618979,hd])
  have pi620571 : primeCount 620571 = 50657 := by
    have hd : countDiff 620003 568 = 44 := by decide +kernel
    exact (count_add 620003 568 (by decide)).trans (by rw [pi620003,hd])
  have pi621595 : primeCount 621595 = 50729 := by
    have hd : countDiff 620571 1024 = 72 := by decide +kernel
    exact (count_add 620571 1024 (by decide)).trans (by rw [pi620571,hd])
  have pi622619 : primeCount 622619 = 50809 := by
    have hd : countDiff 621595 1024 = 80 := by decide +kernel
    exact (count_add 621595 1024 (by decide)).trans (by rw [pi621595,hd])
  have pi623643 : primeCount 623643 = 50876 := by
    have hd : countDiff 622619 1024 = 67 := by decide +kernel
    exact (count_add 622619 1024 (by decide)).trans (by rw [pi622619,hd])
  have pi624667 : primeCount 624667 = 50961 := by
    have hd : countDiff 623643 1024 = 85 := by decide +kernel
    exact (count_add 623643 1024 (by decide)).trans (by rw [pi623643,hd])
  have pi625345 : primeCount 625345 = 51011 := by
    have hd : countDiff 624667 678 = 50 := by decide +kernel
    exact (count_add 624667 678 (by decide)).trans (by rw [pi624667,hd])
  have pi626369 : primeCount 626369 = 51079 := by
    have hd : countDiff 625345 1024 = 68 := by decide +kernel
    exact (count_add 625345 1024 (by decide)).trans (by rw [pi625345,hd])
  have pi627393 : primeCount 627393 = 51156 := by
    have hd : countDiff 626369 1024 = 77 := by decide +kernel
    exact (count_add 626369 1024 (by decide)).trans (by rw [pi626369,hd])
  have pi628417 : primeCount 628417 = 51226 := by
    have hd : countDiff 627393 1024 = 70 := by decide +kernel
    exact (count_add 627393 1024 (by decide)).trans (by rw [pi627393,hd])
  have pi629441 : primeCount 629441 = 51294 := by
    have hd : countDiff 628417 1024 = 68 := by decide +kernel
    exact (count_add 628417 1024 (by decide)).trans (by rw [pi628417,hd])
  have pi630096 : primeCount 630096 = 51346 := by
    have hd : countDiff 629441 655 = 52 := by decide +kernel
    exact (count_add 629441 655 (by decide)).trans (by rw [pi629441,hd])
  have pi631120 : primeCount 631120 = 51412 := by
    have hd : countDiff 630096 1024 = 66 := by decide +kernel
    exact (count_add 630096 1024 (by decide)).trans (by rw [pi630096,hd])
  have pi632144 : primeCount 632144 = 51500 := by
    have hd : countDiff 631120 1024 = 88 := by decide +kernel
    exact (count_add 631120 1024 (by decide)).trans (by rw [pi631120,hd])
  have pi633168 : primeCount 633168 = 51576 := by
    have hd : countDiff 632144 1024 = 76 := by decide +kernel
    exact (count_add 632144 1024 (by decide)).trans (by rw [pi632144,hd])
  have pi634192 : primeCount 634192 = 51651 := by
    have hd : countDiff 633168 1024 = 75 := by decide +kernel
    exact (count_add 633168 1024 (by decide)).trans (by rw [pi633168,hd])
  have pi634595 : primeCount 634595 = 51684 := by
    have hd : countDiff 634192 403 = 33 := by decide +kernel
    exact (count_add 634192 403 (by decide)).trans (by rw [pi634192,hd])
  have pi635619 : primeCount 635619 = 51766 := by
    have hd : countDiff 634595 1024 = 82 := by decide +kernel
    exact (count_add 634595 1024 (by decide)).trans (by rw [pi634595,hd])
  have pi636643 : primeCount 636643 = 51842 := by
    have hd : countDiff 635619 1024 = 76 := by decide +kernel
    exact (count_add 635619 1024 (by decide)).trans (by rw [pi635619,hd])
  have pi637667 : primeCount 637667 = 51919 := by
    have hd : countDiff 636643 1024 = 77 := by decide +kernel
    exact (count_add 636643 1024 (by decide)).trans (by rw [pi636643,hd])
  have pi638691 : primeCount 638691 = 51985 := by
    have hd : countDiff 637667 1024 = 66 := by decide +kernel
    exact (count_add 637667 1024 (by decide)).trans (by rw [pi637667,hd])
  have pi639135 : primeCount 639135 = 52009 := by
    have hd : countDiff 638691 444 = 24 := by decide +kernel
    exact (count_add 638691 444 (by decide)).trans (by rw [pi638691,hd])
  have pi640159 : primeCount 640159 = 52090 := by
    have hd : countDiff 639135 1024 = 81 := by decide +kernel
    exact (count_add 639135 1024 (by decide)).trans (by rw [pi639135,hd])
  have pi641183 : primeCount 641183 = 52162 := by
    have hd : countDiff 640159 1024 = 72 := by decide +kernel
    exact (count_add 640159 1024 (by decide)).trans (by rw [pi640159,hd])
  have pi642207 : primeCount 642207 = 52237 := by
    have hd : countDiff 641183 1024 = 75 := by decide +kernel
    exact (count_add 641183 1024 (by decide)).trans (by rw [pi641183,hd])
  have pi643231 : primeCount 643231 = 52309 := by
    have hd : countDiff 642207 1024 = 72 := by decide +kernel
    exact (count_add 642207 1024 (by decide)).trans (by rw [pi642207,hd])
  have pi643504 : primeCount 643504 = 52324 := by
    have hd : countDiff 643231 273 = 15 := by decide +kernel
    exact (count_add 643231 273 (by decide)).trans (by rw [pi643231,hd])
  have pi644528 : primeCount 644528 = 52405 := by
    have hd : countDiff 643504 1024 = 81 := by decide +kernel
    exact (count_add 643504 1024 (by decide)).trans (by rw [pi643504,hd])
  have pi645552 : primeCount 645552 = 52486 := by
    have hd : countDiff 644528 1024 = 81 := by decide +kernel
    exact (count_add 644528 1024 (by decide)).trans (by rw [pi644528,hd])
  have pi646576 : primeCount 646576 = 52564 := by
    have hd : countDiff 645552 1024 = 78 := by decide +kernel
    exact (count_add 645552 1024 (by decide)).trans (by rw [pi645552,hd])
  have pi647600 : primeCount 647600 = 52642 := by
    have hd : countDiff 646576 1024 = 78 := by decide +kernel
    exact (count_add 646576 1024 (by decide)).trans (by rw [pi646576,hd])
  have pi647740 : primeCount 647740 = 52653 := by
    have hd : countDiff 647600 140 = 11 := by decide +kernel
    exact (count_add 647600 140 (by decide)).trans (by rw [pi647600,hd])
  have pi648764 : primeCount 648764 = 52731 := by
    have hd : countDiff 647740 1024 = 78 := by decide +kernel
    exact (count_add 647740 1024 (by decide)).trans (by rw [pi647740,hd])
  have pi649788 : primeCount 649788 = 52813 := by
    have hd : countDiff 648764 1024 = 82 := by decide +kernel
    exact (count_add 648764 1024 (by decide)).trans (by rw [pi648764,hd])
  have pi650812 : primeCount 650812 = 52876 := by
    have hd : countDiff 649788 1024 = 63 := by decide +kernel
    exact (count_add 649788 1024 (by decide)).trans (by rw [pi649788,hd])
  have pi651836 : primeCount 651836 = 52953 := by
    have hd : countDiff 650812 1024 = 77 := by decide +kernel
    exact (count_add 650812 1024 (by decide)).trans (by rw [pi650812,hd])
  have pi652166 : primeCount 652166 = 52976 := by
    have hd : countDiff 651836 330 = 23 := by decide +kernel
    exact (count_add 651836 330 (by decide)).trans (by rw [pi651836,hd])
  have pi653190 : primeCount 653190 = 53059 := by
    have hd : countDiff 652166 1024 = 83 := by decide +kernel
    exact (count_add 652166 1024 (by decide)).trans (by rw [pi652166,hd])
  have pi654214 : primeCount 654214 = 53139 := by
    have hd : countDiff 653190 1024 = 80 := by decide +kernel
    exact (count_add 653190 1024 (by decide)).trans (by rw [pi653190,hd])
  have pi655238 : primeCount 655238 = 53216 := by
    have hd : countDiff 654214 1024 = 77 := by decide +kernel
    exact (count_add 654214 1024 (by decide)).trans (by rw [pi654214,hd])
  have pi656262 : primeCount 656262 = 53284 := by
    have hd : countDiff 655238 1024 = 68 := by decide +kernel
    exact (count_add 655238 1024 (by decide)).trans (by rw [pi655238,hd])
  have pi656513 : primeCount 656513 = 53306 := by
    have hd : countDiff 656262 251 = 22 := by decide +kernel
    exact (count_add 656262 251 (by decide)).trans (by rw [pi656262,hd])
  have pi657537 : primeCount 657537 = 53383 := by
    have hd : countDiff 656513 1024 = 77 := by decide +kernel
    exact (count_add 656513 1024 (by decide)).trans (by rw [pi656513,hd])
  have pi658561 : primeCount 658561 = 53455 := by
    have hd : countDiff 657537 1024 = 72 := by decide +kernel
    exact (count_add 657537 1024 (by decide)).trans (by rw [pi657537,hd])
  have pi659585 : primeCount 659585 = 53530 := by
    have hd : countDiff 658561 1024 = 75 := by decide +kernel
    exact (count_add 658561 1024 (by decide)).trans (by rw [pi658561,hd])
  have pi660609 : primeCount 660609 = 53616 := by
    have hd : countDiff 659585 1024 = 86 := by decide +kernel
    exact (count_add 659585 1024 (by decide)).trans (by rw [pi659585,hd])
  have pi660957 : primeCount 660957 = 53645 := by
    have hd : countDiff 660609 348 = 29 := by decide +kernel
    exact (count_add 660609 348 (by decide)).trans (by rw [pi660609,hd])
  have pi661981 : primeCount 661981 = 53715 := by
    have hd : countDiff 660957 1024 = 70 := by decide +kernel
    exact (count_add 660957 1024 (by decide)).trans (by rw [pi660957,hd])
  have pi663005 : primeCount 663005 = 53792 := by
    have hd : countDiff 661981 1024 = 77 := by decide +kernel
    exact (count_add 661981 1024 (by decide)).trans (by rw [pi661981,hd])
  have pi664029 : primeCount 664029 = 53870 := by
    have hd : countDiff 663005 1024 = 78 := by decide +kernel
    exact (count_add 663005 1024 (by decide)).trans (by rw [pi663005,hd])
  have pi665053 : primeCount 665053 = 53952 := by
    have hd : countDiff 664029 1024 = 82 := by decide +kernel
    exact (count_add 664029 1024 (by decide)).trans (by rw [pi664029,hd])
  have pi665524 : primeCount 665524 = 53988 := by
    have hd : countDiff 665053 471 = 36 := by decide +kernel
    exact (count_add 665053 471 (by decide)).trans (by rw [pi665053,hd])
  have pi666548 : primeCount 666548 = 54061 := by
    have hd : countDiff 665524 1024 = 73 := by decide +kernel
    exact (count_add 665524 1024 (by decide)).trans (by rw [pi665524,hd])
  have pi667572 : primeCount 667572 = 54138 := by
    have hd : countDiff 666548 1024 = 77 := by decide +kernel
    exact (count_add 666548 1024 (by decide)).trans (by rw [pi666548,hd])
  have pi668596 : primeCount 668596 = 54203 := by
    have hd : countDiff 667572 1024 = 65 := by decide +kernel
    exact (count_add 667572 1024 (by decide)).trans (by rw [pi667572,hd])
  have pi669620 : primeCount 669620 = 54277 := by
    have hd : countDiff 668596 1024 = 74 := by decide +kernel
    exact (count_add 668596 1024 (by decide)).trans (by rw [pi668596,hd])
  have pi670147 : primeCount 670147 = 54320 := by
    have hd : countDiff 669620 527 = 43 := by decide +kernel
    exact (count_add 669620 527 (by decide)).trans (by rw [pi669620,hd])
  have pi671171 : primeCount 671171 = 54398 := by
    have hd : countDiff 670147 1024 = 78 := by decide +kernel
    exact (count_add 670147 1024 (by decide)).trans (by rw [pi670147,hd])
  have pi672195 : primeCount 672195 = 54479 := by
    have hd : countDiff 671171 1024 = 81 := by decide +kernel
    exact (count_add 671171 1024 (by decide)).trans (by rw [pi671171,hd])
  have pi673219 : primeCount 673219 = 54553 := by
    have hd : countDiff 672195 1024 = 74 := by decide +kernel
    exact (count_add 672195 1024 (by decide)).trans (by rw [pi672195,hd])
  have pi674243 : primeCount 674243 = 54630 := by
    have hd : countDiff 673219 1024 = 77 := by decide +kernel
    exact (count_add 673219 1024 (by decide)).trans (by rw [pi673219,hd])
  have pi674625 : primeCount 674625 = 54652 := by
    have hd : countDiff 674243 382 = 22 := by decide +kernel
    exact (count_add 674243 382 (by decide)).trans (by rw [pi674243,hd])
  have pi675649 : primeCount 675649 = 54738 := by
    have hd : countDiff 674625 1024 = 86 := by decide +kernel
    exact (count_add 674625 1024 (by decide)).trans (by rw [pi674625,hd])
  have pi676673 : primeCount 676673 = 54806 := by
    have hd : countDiff 675649 1024 = 68 := by decide +kernel
    exact (count_add 675649 1024 (by decide)).trans (by rw [pi675649,hd])
  have pi677697 : primeCount 677697 = 54883 := by
    have hd : countDiff 676673 1024 = 77 := by decide +kernel
    exact (count_add 676673 1024 (by decide)).trans (by rw [pi676673,hd])
  have pi678721 : primeCount 678721 = 54956 := by
    have hd : countDiff 677697 1024 = 73 := by decide +kernel
    exact (count_add 677697 1024 (by decide)).trans (by rw [pi677697,hd])
  have pi679105 : primeCount 679105 = 54986 := by
    have hd : countDiff 678721 384 = 30 := by decide +kernel
    exact (count_add 678721 384 (by decide)).trans (by rw [pi678721,hd])
  have pi680129 : primeCount 680129 = 55073 := by
    have hd : countDiff 679105 1024 = 87 := by decide +kernel
    exact (count_add 679105 1024 (by decide)).trans (by rw [pi679105,hd])
  have pi681153 : primeCount 681153 = 55152 := by
    have hd : countDiff 680129 1024 = 79 := by decide +kernel
    exact (count_add 680129 1024 (by decide)).trans (by rw [pi680129,hd])
  have pi682177 : primeCount 682177 = 55227 := by
    have hd : countDiff 681153 1024 = 75 := by decide +kernel
    exact (count_add 681153 1024 (by decide)).trans (by rw [pi681153,hd])
  have pi683201 : primeCount 683201 = 55295 := by
    have hd : countDiff 682177 1024 = 68 := by decide +kernel
    exact (count_add 682177 1024 (by decide)).trans (by rw [pi682177,hd])
  have pi683614 : primeCount 683614 = 55325 := by
    have hd : countDiff 683201 413 = 30 := by decide +kernel
    exact (count_add 683201 413 (by decide)).trans (by rw [pi683201,hd])
  have pi684638 : primeCount 684638 = 55406 := by
    have hd : countDiff 683614 1024 = 81 := by decide +kernel
    exact (count_add 683614 1024 (by decide)).trans (by rw [pi683614,hd])
  have pi685662 : primeCount 685662 = 55484 := by
    have hd : countDiff 684638 1024 = 78 := by decide +kernel
    exact (count_add 684638 1024 (by decide)).trans (by rw [pi684638,hd])
  have pi686686 : primeCount 686686 = 55555 := by
    have hd : countDiff 685662 1024 = 71 := by decide +kernel
    exact (count_add 685662 1024 (by decide)).trans (by rw [pi685662,hd])
  have pi687710 : primeCount 687710 = 55642 := by
    have hd : countDiff 686686 1024 = 87 := by decide +kernel
    exact (count_add 686686 1024 (by decide)).trans (by rw [pi686686,hd])
  have pi688192 : primeCount 688192 = 55677 := by
    have hd : countDiff 687710 482 = 35 := by decide +kernel
    exact (count_add 687710 482 (by decide)).trans (by rw [pi687710,hd])
  have pi689216 : primeCount 689216 = 55751 := by
    have hd : countDiff 688192 1024 = 74 := by decide +kernel
    exact (count_add 688192 1024 (by decide)).trans (by rw [pi688192,hd])
  have pi690240 : primeCount 690240 = 55827 := by
    have hd : countDiff 689216 1024 = 76 := by decide +kernel
    exact (count_add 689216 1024 (by decide)).trans (by rw [pi689216,hd])
  have pi691264 : primeCount 691264 = 55894 := by
    have hd : countDiff 690240 1024 = 67 := by decide +kernel
    exact (count_add 690240 1024 (by decide)).trans (by rw [pi690240,hd])
  have pi692288 : primeCount 692288 = 55975 := by
    have hd : countDiff 691264 1024 = 81 := by decide +kernel
    exact (count_add 691264 1024 (by decide)).trans (by rw [pi691264,hd])
  have pi692947 : primeCount 692947 = 56027 := by
    have hd : countDiff 692288 659 = 52 := by decide +kernel
    exact (count_add 692288 659 (by decide)).trans (by rw [pi692288,hd])
  have pi693971 : primeCount 693971 = 56103 := by
    have hd : countDiff 692947 1024 = 76 := by decide +kernel
    exact (count_add 692947 1024 (by decide)).trans (by rw [pi692947,hd])
  have pi694995 : primeCount 694995 = 56178 := by
    have hd : countDiff 693971 1024 = 75 := by decide +kernel
    exact (count_add 693971 1024 (by decide)).trans (by rw [pi693971,hd])
  have pi696019 : primeCount 696019 = 56258 := by
    have hd : countDiff 694995 1024 = 80 := by decide +kernel
    exact (count_add 694995 1024 (by decide)).trans (by rw [pi694995,hd])
  have pi697043 : primeCount 697043 = 56334 := by
    have hd : countDiff 696019 1024 = 76 := by decide +kernel
    exact (count_add 696019 1024 (by decide)).trans (by rw [pi696019,hd])
  have pi697679 : primeCount 697679 = 56384 := by
    have hd : countDiff 697043 636 = 50 := by decide +kernel
    exact (count_add 697043 636 (by decide)).trans (by rw [pi697043,hd])
  have pi698703 : primeCount 698703 = 56456 := by
    have hd : countDiff 697679 1024 = 72 := by decide +kernel
    exact (count_add 697679 1024 (by decide)).trans (by rw [pi697679,hd])
  have pi699727 : primeCount 699727 = 56528 := by
    have hd : countDiff 698703 1024 = 72 := by decide +kernel
    exact (count_add 698703 1024 (by decide)).trans (by rw [pi698703,hd])
  have pi700751 : primeCount 700751 = 56599 := by
    have hd : countDiff 699727 1024 = 71 := by decide +kernel
    exact (count_add 699727 1024 (by decide)).trans (by rw [pi699727,hd])
  have pi701775 : primeCount 701775 = 56678 := by
    have hd : countDiff 700751 1024 = 79 := by decide +kernel
    exact (count_add 700751 1024 (by decide)).trans (by rw [pi700751,hd])
  have pi702508 : primeCount 702508 = 56731 := by
    have hd : countDiff 701775 733 = 53 := by decide +kernel
    exact (count_add 701775 733 (by decide)).trans (by rw [pi701775,hd])
  have n559795 : Cert 559795 2953160 2953163 132353 := certify 559795 132353259200000000000000 132353259290000000000000 25828894560000000000000 25828894660000000000000 2953160 2953163 132353 (by decide +kernel)
  have n563855 : Cert 563855 2972787 2972790 132425 := certify 563855 132425524010000000000000 132425524100000000000000 25834353070000000000000 25834353170000000000000 2972787 2972790 132425 (by decide +kernel)
  have n567890 : Cert 567890 2992282 2992285 132496 := certify 567890 132496830120000000000000 132496830210000000000000 25839736240000000000000 25839736340000000000000 2992282 2992285 132496 (by decide +kernel)
  have n571887 : Cert 571887 3011584 3011587 132566 := certify 571887 132566966940000000000000 132566967030000000000000 25845028310000000000000 25845028410000000000000 3011584 3011587 132566 (by decide +kernel)
  have n576046 : Cert 576046 3031657 3031660 132639 := certify 576046 132639427930000000000000 132639428020000000000000 25850492810000000000000 25850492910000000000000 3031657 3031660 132639 (by decide +kernel)
  have n580247 : Cert 580247 3051922 3051925 132712 := certify 580247 132712091490000000000000 132712091580000000000000 25855969590000000000000 25855969680000000000000 3051922 3051925 132712 (by decide +kernel)
  have n584478 : Cert 584478 3072320 3072323 132784 := certify 584478 132784744160000000000000 132784744250000000000000 25861442550000000000000 25861442640000000000000 3072320 3072323 132784 (by decide +kernel)
  have n588737 : Cert 588737 3092842 3092845 132857 := certify 588737 132857348390000000000000 132857348480000000000000 25866908870000000000000 25866908960000000000000 3092842 3092845 132857 (by decide +kernel)
  have n593318 : Cert 593318 3114903 3114906 132934 := certify 593318 132934857860000000000000 132934857950000000000000 25872741200000000000000 25872741300000000000000 3114903 3114906 132934 (by decide +kernel)
  have n597757 : Cert 597757 3136268 3136271 133009 := certify 597757 133009395910000000000000 133009396000000000000000 25878346740000000000000 25878346840000000000000 3136268 3136271 133009 (by decide +kernel)
  have n602277 : Cert 602277 3158011 3158014 133084 := certify 602277 133084727470000000000000 133084727560000000000000 25884008770000000000000 25884008860000000000000 3158011 3158014 133084 (by decide +kernel)
  have n606773 : Cert 606773 3179626 3179629 133159 := certify 606773 133159100250000000000000 133159100340000000000000 25889595580000000000000 25889595680000000000000 3179626 3179629 133159 (by decide +kernel)
  have n611286 : Cert 611286 3201311 3201314 133233 := certify 611286 133233202090000000000000 133233202180000000000000 25895158940000000000000 25895159040000000000000 3201311 3201314 133233 (by decide +kernel)
  have n615907 : Cert 615907 3223502 3223505 133308 := certify 615907 133308512530000000000000 133308512620000000000000 25900809880000000000000 25900809970000000000000 3223502 3223505 133308 (by decide +kernel)
  have n620571 : Cert 620571 3245887 3245890 133383 := certify 620571 133383952960000000000000 133383953050000000000000 25906467360000000000000 25906467460000000000000 3245887 3245890 133383 (by decide +kernel)
  have n625345 : Cert 625345 3268787 3268790 133460 := certify 625345 133460587720000000000000 133460587810000000000000 25912211140000000000000 25912211230000000000000 3268787 3268790 133460 (by decide +kernel)
  have n630096 : Cert 630096 3291563 3291566 133536 := certify 630096 133536274630000000000000 133536274720000000000000 25917880640000000000000 25917880730000000000000 3291563 3291566 133536 (by decide +kernel)
  have n634595 : Cert 634595 3313120 3313123 133607 := certify 634595 133607422750000000000000 133607422840000000000000 25923207220000000000000 25923207310000000000000 3313120 3313123 133607 (by decide +kernel)
  have n639135 : Cert 639135 3334862 3334865 133678 := certify 639135 133678709740000000000000 133678709830000000000000 25928541350000000000000 25928541450000000000000 3334862 3334865 133678 (by decide +kernel)
  have n643504 : Cert 643504 3355773 3355776 133746 := certify 643504 133746835180000000000000 133746835270000000000000 25933636260000000000000 25933636350000000000000 3355773 3355776 133746 (by decide +kernel)
  have n647740 : Cert 647740 3376038 3376041 133812 := certify 647740 133812446560000000000000 133812446650000000000000 25938540690000000000000 25938540790000000000000 3376038 3376041 133812 (by decide +kernel)
  have n652166 : Cert 652166 3397202 3397205 133880 := certify 652166 133880544050000000000000 133880544140000000000000 25943628430000000000000 25943628520000000000000 3397202 3397205 133880 (by decide +kernel)
  have n656513 : Cert 656513 3417977 3417980 133946 := certify 656513 133946977700000000000000 133946977790000000000000 25948589350000000000000 25948589450000000000000 3417977 3417980 133946 (by decide +kernel)
  have n660957 : Cert 660957 3439205 3439208 134014 := certify 660957 134014440590000000000000 134014440680000000000000 25953624620000000000000 25953624720000000000000 3439205 3439208 134014 (by decide +kernel)
  have n665524 : Cert 665524 3461009 3461012 134083 := certify 665524 134083299750000000000000 134083299840000000000000 25958761490000000000000 25958761590000000000000 3461009 3461012 134083 (by decide +kernel)
  have n670147 : Cert 670147 3483070 3483073 134152 := certify 670147 134152523660000000000000 134152523750000000000000 25963922910000000000000 25963923010000000000000 3483070 3483073 134152 (by decide +kernel)
  have n674625 : Cert 674625 3504428 3504431 134219 := certify 674625 134219122550000000000000 134219122640000000000000 25968886100000000000000 25968886190000000000000 3504428 3504431 134219 (by decide +kernel)
  have n679105 : Cert 679105 3525785 3525788 134285 := certify 679105 134285310290000000000000 134285310380000000000000 25973816200000000000000 25973816300000000000000 3525785 3525788 134285 (by decide +kernel)
  have n683614 : Cert 683614 3547269 3547272 134351 := certify 683614 134351487050000000000000 134351487140000000000000 25978743060000000000000 25978743160000000000000 3547269 3547272 134351 (by decide +kernel)
  have n688192 : Cert 688192 3569072 3569075 134418 := certify 688192 134418231430000000000000 134418231520000000000000 25983709720000000000000 25983709820000000000000 3569072 3569075 134418 (by decide +kernel)
  have n692947 : Cert 692947 3591706 3591709 134487 := certify 692947 134487087920000000000000 134487088010000000000000 25988830960000000000000 25988831060000000000000 3591706 3591709 134487 (by decide +kernel)
  have n697679 : Cert 697679 3614219 3614222 134555 := certify 697679 134555143860000000000000 134555143950000000000000 25993890090000000000000 25993890190000000000000 3614219 3614222 134555 (by decide +kernel)
  have n702508 : Cert 702508 3637181 3637184 134624 := certify 702508 134624120640000000000000 134624120730000000000000 25999015060000000000000 25999015160000000000000 3637181 3637184 134624 (by decide +kernel)
  have c559795 : Closed constant 559795 563855 := cell 559795 563855 2953160 2953163 132353 2972787 2972790 132425 46056 46359 25206 74819 n559795 n563855 pi559795 pi563855 (by decide)
  have c563855 : Closed constant 563855 567890 := cell 563855 567890 2972787 2972790 132425 2992282 2992285 132496 46359 46659 25311 75090 n563855 n567890 pi563855 pi567890 (by decide)
  have c567890 : Closed constant 567890 571887 := cell 567890 571887 2992282 2992285 132496 3011584 3011587 132566 46659 46971 25415 75358 n567890 n571887 pi567890 pi571887 (by decide)
  have c571887 : Closed constant 571887 576046 := cell 571887 576046 3011584 3011587 132566 3031657 3031660 132639 46971 47286 25518 75623 n571887 n576046 pi571887 pi576046 (by decide)
  have c576046 : Closed constant 576046 580247 := cell 576046 580247 3031657 3031660 132639 3051922 3051925 132712 47286 47603 25624 75897 n576046 n580247 pi576046 pi580247 (by decide)
  have c580247 : Closed constant 580247 584478 := cell 580247 584478 3051922 3051925 132712 3072320 3072323 132784 47603 47922 25732 76173 n580247 n584478 pi580247 pi584478 (by decide)
  have c584478 : Closed constant 584478 588737 := cell 584478 588737 3072320 3072323 132784 3092842 3092845 132857 47922 48265 25840 76451 n584478 n588737 pi584478 pi588737 (by decide)
  have c588737 : Closed constant 588737 593318 := cell 588737 593318 3092842 3092845 132857 3114903 3114906 132934 48265 48597 25948 76729 n588737 n593318 pi588737 pi593318 (by decide)
  have c593318 : Closed constant 593318 597757 := cell 593318 597757 3114903 3114906 132934 3136268 3136271 133009 48597 48935 26064 77027 n593318 n597757 pi593318 pi597757 (by decide)
  have c597757 : Closed constant 597757 602277 := cell 597757 602277 3136268 3136271 133009 3158011 3158014 133084 48935 49271 26176 77314 n597757 n602277 pi597757 pi602277 (by decide)
  have c602277 : Closed constant 602277 606773 := cell 602277 606773 3158011 3158014 133084 3179626 3179629 133159 49271 49608 26289 77606 n602277 n606773 pi602277 pi606773 (by decide)
  have c606773 : Closed constant 606773 611286 := cell 606773 611286 3179626 3179629 133159 3201311 3201314 133233 49608 49953 26402 77895 n606773 n611286 pi606773 pi611286 (by decide)
  have c611286 : Closed constant 611286 615907 := cell 611286 615907 3201311 3201314 133233 3223502 3223505 133308 49953 50301 26515 78184 n611286 n615907 pi611286 pi615907 (by decide)
  have c615907 : Closed constant 615907 620571 := cell 615907 620571 3223502 3223505 133308 3245887 3245890 133383 50301 50657 26630 78479 n615907 n620571 pi615907 pi620571 (by decide)
  have c620571 : Closed constant 620571 625345 := cell 620571 625345 3245887 3245890 133383 3268787 3268790 133460 50657 51011 26746 78776 n620571 n625345 pi620571 pi625345 (by decide)
  have c625345 : Closed constant 625345 630096 := cell 625345 630096 3268787 3268790 133460 3291563 3291566 133536 51011 51346 26864 79078 n625345 n630096 pi625345 pi630096 (by decide)
  have c630096 : Closed constant 630096 634595 := cell 630096 634595 3291563 3291566 133536 3313120 3313123 133607 51346 51684 26981 79378 n630096 n634595 pi630096 pi634595 (by decide)
  have c634595 : Closed constant 634595 639135 := cell 634595 639135 3313120 3313123 133607 3334862 3334865 133678 51684 52009 27091 79661 n634595 n639135 pi634595 pi639135 (by decide)
  have c639135 : Closed constant 639135 643504 := cell 639135 643504 3334862 3334865 133678 3355773 3355776 133746 52009 52324 27202 79945 n639135 n643504 pi639135 pi643504 (by decide)
  have c643504 : Closed constant 643504 647740 := cell 643504 647740 3355773 3355776 133746 3376038 3376041 133812 52324 52653 27309 80218 n643504 n647740 pi643504 pi647740 (by decide)
  have c647740 : Closed constant 647740 652166 := cell 647740 652166 3376038 3376041 133812 3397202 3397205 133880 52653 52976 27413 80482 n647740 n652166 pi647740 pi652166 (by decide)
  have c652166 : Closed constant 652166 656513 := cell 652166 656513 3397202 3397205 133880 3417977 3417980 133946 52976 53306 27520 80756 n652166 n656513 pi652166 pi656513 (by decide)
  have c656513 : Closed constant 656513 660957 := cell 656513 660957 3417977 3417980 133946 3439205 3439208 134014 53306 53645 27625 81025 n656513 n660957 pi656513 pi660957 (by decide)
  have c660957 : Closed constant 660957 665524 := cell 660957 665524 3439205 3439208 134014 3461009 3461012 134083 53645 53988 27733 81299 n660957 n665524 pi660957 pi665524 (by decide)
  have c665524 : Closed constant 665524 670147 := cell 665524 670147 3461009 3461012 134083 3483070 3483073 134152 53988 54320 27843 81579 n665524 n670147 pi665524 pi670147 (by decide)
  have c670147 : Closed constant 670147 674625 := cell 670147 674625 3483070 3483073 134152 3504428 3504431 134219 54320 54652 27954 81862 n670147 n674625 pi670147 pi674625 (by decide)
  have c674625 : Closed constant 674625 679105 := cell 674625 679105 3504428 3504431 134219 3525785 3525788 134285 54652 54986 28061 82135 n674625 n679105 pi674625 pi679105 (by decide)
  have c679105 : Closed constant 679105 683614 := cell 679105 683614 3525785 3525788 134285 3547269 3547272 134351 54986 55325 28168 82407 n679105 n683614 pi679105 pi683614 (by decide)
  have c683614 : Closed constant 683614 688192 := cell 683614 688192 3547269 3547272 134351 3569072 3569075 134418 55325 55677 28275 82680 n683614 n688192 pi683614 pi688192 (by decide)
  have c688192 : Closed constant 688192 692947 := cell 688192 692947 3569072 3569075 134418 3591706 3591709 134487 55677 56027 28384 82957 n688192 n692947 pi688192 pi692947 (by decide)
  have c692947 : Closed constant 692947 697679 := cell 692947 697679 3591706 3591709 134487 3614219 3614222 134555 56027 56384 28496 83243 n692947 n697679 pi692947 pi697679 (by decide)
  have c697679 : Closed constant 697679 702508 := cell 697679 702508 3614219 3614222 134555 3637181 3637184 134624 56384 56731 28608 83527 n697679 n702508 pi697679 pi702508 (by decide)
  exact ⟨pi702508,(SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join c559795 c563855) (SchoenfeldBridge.join c567890 c571887)) (SchoenfeldBridge.join (SchoenfeldBridge.join c576046 c580247) (SchoenfeldBridge.join c584478 c588737))) (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join c593318 c597757) (SchoenfeldBridge.join c602277 c606773)) (SchoenfeldBridge.join (SchoenfeldBridge.join c611286 c615907) (SchoenfeldBridge.join c620571 c625345)))) (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join c630096 c634595) (SchoenfeldBridge.join c639135 c643504)) (SchoenfeldBridge.join (SchoenfeldBridge.join c647740 c652166) (SchoenfeldBridge.join c656513 c660957))) (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join c665524 c670147) (SchoenfeldBridge.join c674625 c679105)) (SchoenfeldBridge.join (SchoenfeldBridge.join c683614 c688192) (SchoenfeldBridge.join c692947 c697679)))))⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem step702508 : Step 702508 870057 56731 69100 := by
  intro pi702508
  have pi703532 : primeCount 703532 = 56809 := by
    have hd : countDiff 702508 1024 = 78 := by decide +kernel
    exact (count_add 702508 1024 (by decide)).trans (by rw [pi702508,hd])
  have pi704556 : primeCount 704556 = 56888 := by
    have hd : countDiff 703532 1024 = 79 := by decide +kernel
    exact (count_add 703532 1024 (by decide)).trans (by rw [pi703532,hd])
  have pi705580 : primeCount 705580 = 56969 := by
    have hd : countDiff 704556 1024 = 81 := by decide +kernel
    exact (count_add 704556 1024 (by decide)).trans (by rw [pi704556,hd])
  have pi706604 : primeCount 706604 = 57044 := by
    have hd : countDiff 705580 1024 = 75 := by decide +kernel
    exact (count_add 705580 1024 (by decide)).trans (by rw [pi705580,hd])
  have pi707204 : primeCount 707204 = 57093 := by
    have hd : countDiff 706604 600 = 49 := by decide +kernel
    exact (count_add 706604 600 (by decide)).trans (by rw [pi706604,hd])
  have pi708228 : primeCount 708228 = 57174 := by
    have hd : countDiff 707204 1024 = 81 := by decide +kernel
    exact (count_add 707204 1024 (by decide)).trans (by rw [pi707204,hd])
  have pi709252 : primeCount 709252 = 57244 := by
    have hd : countDiff 708228 1024 = 70 := by decide +kernel
    exact (count_add 708228 1024 (by decide)).trans (by rw [pi708228,hd])
  have pi710276 : primeCount 710276 = 57321 := by
    have hd : countDiff 709252 1024 = 77 := by decide +kernel
    exact (count_add 709252 1024 (by decide)).trans (by rw [pi709252,hd])
  have pi711300 : primeCount 711300 = 57405 := by
    have hd : countDiff 710276 1024 = 84 := by decide +kernel
    exact (count_add 710276 1024 (by decide)).trans (by rw [pi710276,hd])
  have pi712104 : primeCount 712104 = 57465 := by
    have hd : countDiff 711300 804 = 60 := by decide +kernel
    exact (count_add 711300 804 (by decide)).trans (by rw [pi711300,hd])
  have pi713128 : primeCount 713128 = 57538 := by
    have hd : countDiff 712104 1024 = 73 := by decide +kernel
    exact (count_add 712104 1024 (by decide)).trans (by rw [pi712104,hd])
  have pi714152 : primeCount 714152 = 57614 := by
    have hd : countDiff 713128 1024 = 76 := by decide +kernel
    exact (count_add 713128 1024 (by decide)).trans (by rw [pi713128,hd])
  have pi715176 : primeCount 715176 = 57685 := by
    have hd : countDiff 714152 1024 = 71 := by decide +kernel
    exact (count_add 714152 1024 (by decide)).trans (by rw [pi714152,hd])
  have pi716200 : primeCount 716200 = 57765 := by
    have hd : countDiff 715176 1024 = 80 := by decide +kernel
    exact (count_add 715176 1024 (by decide)).trans (by rw [pi715176,hd])
  have pi717143 : primeCount 717143 = 57834 := by
    have hd : countDiff 716200 943 = 69 := by decide +kernel
    exact (count_add 716200 943 (by decide)).trans (by rw [pi716200,hd])
  have pi718167 : primeCount 718167 = 57897 := by
    have hd : countDiff 717143 1024 = 63 := by decide +kernel
    exact (count_add 717143 1024 (by decide)).trans (by rw [pi717143,hd])
  have pi719191 : primeCount 719191 = 57972 := by
    have hd : countDiff 718167 1024 = 75 := by decide +kernel
    exact (count_add 718167 1024 (by decide)).trans (by rw [pi718167,hd])
  have pi720215 : primeCount 720215 = 58045 := by
    have hd : countDiff 719191 1024 = 73 := by decide +kernel
    exact (count_add 719191 1024 (by decide)).trans (by rw [pi719191,hd])
  have pi721239 : primeCount 721239 = 58132 := by
    have hd : countDiff 720215 1024 = 87 := by decide +kernel
    exact (count_add 720215 1024 (by decide)).trans (by rw [pi720215,hd])
  have pi722144 : primeCount 722144 = 58194 := by
    have hd : countDiff 721239 905 = 62 := by decide +kernel
    exact (count_add 721239 905 (by decide)).trans (by rw [pi721239,hd])
  have pi723168 : primeCount 723168 = 58275 := by
    have hd : countDiff 722144 1024 = 81 := by decide +kernel
    exact (count_add 722144 1024 (by decide)).trans (by rw [pi722144,hd])
  have pi724192 : primeCount 724192 = 58355 := by
    have hd : countDiff 723168 1024 = 80 := by decide +kernel
    exact (count_add 723168 1024 (by decide)).trans (by rw [pi723168,hd])
  have pi725216 : primeCount 725216 = 58434 := by
    have hd : countDiff 724192 1024 = 79 := by decide +kernel
    exact (count_add 724192 1024 (by decide)).trans (by rw [pi724192,hd])
  have pi726240 : primeCount 726240 = 58506 := by
    have hd : countDiff 725216 1024 = 72 := by decide +kernel
    exact (count_add 725216 1024 (by decide)).trans (by rw [pi725216,hd])
  have pi727026 : primeCount 727026 = 58567 := by
    have hd : countDiff 726240 786 = 61 := by decide +kernel
    exact (count_add 726240 786 (by decide)).trans (by rw [pi726240,hd])
  have pi728050 : primeCount 728050 = 58642 := by
    have hd : countDiff 727026 1024 = 75 := by decide +kernel
    exact (count_add 727026 1024 (by decide)).trans (by rw [pi727026,hd])
  have pi729074 : primeCount 729074 = 58720 := by
    have hd : countDiff 728050 1024 = 78 := by decide +kernel
    exact (count_add 728050 1024 (by decide)).trans (by rw [pi728050,hd])
  have pi730098 : primeCount 730098 = 58795 := by
    have hd : countDiff 729074 1024 = 75 := by decide +kernel
    exact (count_add 729074 1024 (by decide)).trans (by rw [pi729074,hd])
  have pi731122 : primeCount 731122 = 58865 := by
    have hd : countDiff 730098 1024 = 70 := by decide +kernel
    exact (count_add 730098 1024 (by decide)).trans (by rw [pi730098,hd])
  have pi732085 : primeCount 732085 = 58940 := by
    have hd : countDiff 731122 963 = 75 := by decide +kernel
    exact (count_add 731122 963 (by decide)).trans (by rw [pi731122,hd])
  have pi733109 : primeCount 733109 = 59010 := by
    have hd : countDiff 732085 1024 = 70 := by decide +kernel
    exact (count_add 732085 1024 (by decide)).trans (by rw [pi732085,hd])
  have pi734133 : primeCount 734133 = 59088 := by
    have hd : countDiff 733109 1024 = 78 := by decide +kernel
    exact (count_add 733109 1024 (by decide)).trans (by rw [pi733109,hd])
  have pi735157 : primeCount 735157 = 59168 := by
    have hd : countDiff 734133 1024 = 80 := by decide +kernel
    exact (count_add 734133 1024 (by decide)).trans (by rw [pi734133,hd])
  have pi736181 : primeCount 736181 = 59249 := by
    have hd : countDiff 735157 1024 = 81 := by decide +kernel
    exact (count_add 735157 1024 (by decide)).trans (by rw [pi735157,hd])
  have pi737148 : primeCount 737148 = 59315 := by
    have hd : countDiff 736181 967 = 66 := by decide +kernel
    exact (count_add 736181 967 (by decide)).trans (by rw [pi736181,hd])
  have pi738172 : primeCount 738172 = 59391 := by
    have hd : countDiff 737148 1024 = 76 := by decide +kernel
    exact (count_add 737148 1024 (by decide)).trans (by rw [pi737148,hd])
  have pi739196 : primeCount 739196 = 59468 := by
    have hd : countDiff 738172 1024 = 77 := by decide +kernel
    exact (count_add 738172 1024 (by decide)).trans (by rw [pi738172,hd])
  have pi740220 : primeCount 740220 = 59547 := by
    have hd : countDiff 739196 1024 = 79 := by decide +kernel
    exact (count_add 739196 1024 (by decide)).trans (by rw [pi739196,hd])
  have pi741244 : primeCount 741244 = 59620 := by
    have hd : countDiff 740220 1024 = 73 := by decide +kernel
    exact (count_add 740220 1024 (by decide)).trans (by rw [pi740220,hd])
  have pi742241 : primeCount 742241 = 59691 := by
    have hd : countDiff 741244 997 = 71 := by decide +kernel
    exact (count_add 741244 997 (by decide)).trans (by rw [pi741244,hd])
  have pi743265 : primeCount 743265 = 59767 := by
    have hd : countDiff 742241 1024 = 76 := by decide +kernel
    exact (count_add 742241 1024 (by decide)).trans (by rw [pi742241,hd])
  have pi744289 : primeCount 744289 = 59829 := by
    have hd : countDiff 743265 1024 = 62 := by decide +kernel
    exact (count_add 743265 1024 (by decide)).trans (by rw [pi743265,hd])
  have pi745313 : primeCount 745313 = 59898 := by
    have hd : countDiff 744289 1024 = 69 := by decide +kernel
    exact (count_add 744289 1024 (by decide)).trans (by rw [pi744289,hd])
  have pi746337 : primeCount 746337 = 59972 := by
    have hd : countDiff 745313 1024 = 74 := by decide +kernel
    exact (count_add 745313 1024 (by decide)).trans (by rw [pi745313,hd])
  have pi747349 : primeCount 747349 = 60039 := by
    have hd : countDiff 746337 1012 = 67 := by decide +kernel
    exact (count_add 746337 1012 (by decide)).trans (by rw [pi746337,hd])
  have pi748373 : primeCount 748373 = 60115 := by
    have hd : countDiff 747349 1024 = 76 := by decide +kernel
    exact (count_add 747349 1024 (by decide)).trans (by rw [pi747349,hd])
  have pi749397 : primeCount 749397 = 60197 := by
    have hd : countDiff 748373 1024 = 82 := by decide +kernel
    exact (count_add 748373 1024 (by decide)).trans (by rw [pi748373,hd])
  have pi750421 : primeCount 750421 = 60267 := by
    have hd : countDiff 749397 1024 = 70 := by decide +kernel
    exact (count_add 749397 1024 (by decide)).trans (by rw [pi749397,hd])
  have pi751445 : primeCount 751445 = 60346 := by
    have hd : countDiff 750421 1024 = 79 := by decide +kernel
    exact (count_add 750421 1024 (by decide)).trans (by rw [pi750421,hd])
  have pi752081 : primeCount 752081 = 60395 := by
    have hd : countDiff 751445 636 = 49 := by decide +kernel
    exact (count_add 751445 636 (by decide)).trans (by rw [pi751445,hd])
  have pi753105 : primeCount 753105 = 60471 := by
    have hd : countDiff 752081 1024 = 76 := by decide +kernel
    exact (count_add 752081 1024 (by decide)).trans (by rw [pi752081,hd])
  have pi754129 : primeCount 754129 = 60549 := by
    have hd : countDiff 753105 1024 = 78 := by decide +kernel
    exact (count_add 753105 1024 (by decide)).trans (by rw [pi753105,hd])
  have pi755153 : primeCount 755153 = 60629 := by
    have hd : countDiff 754129 1024 = 80 := by decide +kernel
    exact (count_add 754129 1024 (by decide)).trans (by rw [pi754129,hd])
  have pi756177 : primeCount 756177 = 60699 := by
    have hd : countDiff 755153 1024 = 70 := by decide +kernel
    exact (count_add 755153 1024 (by decide)).trans (by rw [pi755153,hd])
  have pi756922 : primeCount 756922 = 60750 := by
    have hd : countDiff 756177 745 = 51 := by decide +kernel
    exact (count_add 756177 745 (by decide)).trans (by rw [pi756177,hd])
  have pi757946 : primeCount 757946 = 60819 := by
    have hd : countDiff 756922 1024 = 69 := by decide +kernel
    exact (count_add 756922 1024 (by decide)).trans (by rw [pi756922,hd])
  have pi758970 : primeCount 758970 = 60899 := by
    have hd : countDiff 757946 1024 = 80 := by decide +kernel
    exact (count_add 757946 1024 (by decide)).trans (by rw [pi757946,hd])
  have pi759994 : primeCount 759994 = 60978 := by
    have hd : countDiff 758970 1024 = 79 := by decide +kernel
    exact (count_add 758970 1024 (by decide)).trans (by rw [pi758970,hd])
  have pi761018 : primeCount 761018 = 61057 := by
    have hd : countDiff 759994 1024 = 79 := by decide +kernel
    exact (count_add 759994 1024 (by decide)).trans (by rw [pi759994,hd])
  have pi761752 : primeCount 761752 = 61118 := by
    have hd : countDiff 761018 734 = 61 := by decide +kernel
    exact (count_add 761018 734 (by decide)).trans (by rw [pi761018,hd])
  have pi762776 : primeCount 762776 = 61185 := by
    have hd : countDiff 761752 1024 = 67 := by decide +kernel
    exact (count_add 761752 1024 (by decide)).trans (by rw [pi761752,hd])
  have pi763800 : primeCount 763800 = 61264 := by
    have hd : countDiff 762776 1024 = 79 := by decide +kernel
    exact (count_add 762776 1024 (by decide)).trans (by rw [pi762776,hd])
  have pi764824 : primeCount 764824 = 61338 := by
    have hd : countDiff 763800 1024 = 74 := by decide +kernel
    exact (count_add 763800 1024 (by decide)).trans (by rw [pi763800,hd])
  have pi765848 : primeCount 765848 = 61421 := by
    have hd : countDiff 764824 1024 = 83 := by decide +kernel
    exact (count_add 764824 1024 (by decide)).trans (by rw [pi764824,hd])
  have pi766761 : primeCount 766761 = 61494 := by
    have hd : countDiff 765848 913 = 73 := by decide +kernel
    exact (count_add 765848 913 (by decide)).trans (by rw [pi765848,hd])
  have pi767785 : primeCount 767785 = 61570 := by
    have hd : countDiff 766761 1024 = 76 := by decide +kernel
    exact (count_add 766761 1024 (by decide)).trans (by rw [pi766761,hd])
  have pi768809 : primeCount 768809 = 61646 := by
    have hd : countDiff 767785 1024 = 76 := by decide +kernel
    exact (count_add 767785 1024 (by decide)).trans (by rw [pi767785,hd])
  have pi769833 : primeCount 769833 = 61721 := by
    have hd : countDiff 768809 1024 = 75 := by decide +kernel
    exact (count_add 768809 1024 (by decide)).trans (by rw [pi768809,hd])
  have pi770857 : primeCount 770857 = 61798 := by
    have hd : countDiff 769833 1024 = 77 := by decide +kernel
    exact (count_add 769833 1024 (by decide)).trans (by rw [pi769833,hd])
  have pi771881 : primeCount 771881 = 61875 := by
    have hd : countDiff 770857 1024 = 77 := by decide +kernel
    exact (count_add 770857 1024 (by decide)).trans (by rw [pi770857,hd])
  have pi772905 : primeCount 772905 = 61947 := by
    have hd : countDiff 771881 1024 = 72 := by decide +kernel
    exact (count_add 771881 1024 (by decide)).trans (by rw [pi771881,hd])
  have pi773929 : primeCount 773929 = 62024 := by
    have hd : countDiff 772905 1024 = 77 := by decide +kernel
    exact (count_add 772905 1024 (by decide)).trans (by rw [pi772905,hd])
  have pi774953 : primeCount 774953 = 62101 := by
    have hd : countDiff 773929 1024 = 77 := by decide +kernel
    exact (count_add 773929 1024 (by decide)).trans (by rw [pi773929,hd])
  have pi775977 : primeCount 775977 = 62169 := by
    have hd : countDiff 774953 1024 = 68 := by decide +kernel
    exact (count_add 774953 1024 (by decide)).trans (by rw [pi774953,hd])
  have pi777001 : primeCount 777001 = 62241 := by
    have hd : countDiff 775977 1024 = 72 := by decide +kernel
    exact (count_add 775977 1024 (by decide)).trans (by rw [pi775977,hd])
  have pi777072 : primeCount 777072 = 62246 := by
    have hd : countDiff 777001 71 = 5 := by decide +kernel
    exact (count_add 777001 71 (by decide)).trans (by rw [pi777001,hd])
  have pi778096 : primeCount 778096 = 62324 := by
    have hd : countDiff 777072 1024 = 78 := by decide +kernel
    exact (count_add 777072 1024 (by decide)).trans (by rw [pi777072,hd])
  have pi779120 : primeCount 779120 = 62406 := by
    have hd : countDiff 778096 1024 = 82 := by decide +kernel
    exact (count_add 778096 1024 (by decide)).trans (by rw [pi778096,hd])
  have pi780144 : primeCount 780144 = 62476 := by
    have hd : countDiff 779120 1024 = 70 := by decide +kernel
    exact (count_add 779120 1024 (by decide)).trans (by rw [pi779120,hd])
  have pi781168 : primeCount 781168 = 62552 := by
    have hd : countDiff 780144 1024 = 76 := by decide +kernel
    exact (count_add 780144 1024 (by decide)).trans (by rw [pi780144,hd])
  have pi782130 : primeCount 782130 = 62632 := by
    have hd : countDiff 781168 962 = 80 := by decide +kernel
    exact (count_add 781168 962 (by decide)).trans (by rw [pi781168,hd])
  have pi783154 : primeCount 783154 = 62702 := by
    have hd : countDiff 782130 1024 = 70 := by decide +kernel
    exact (count_add 782130 1024 (by decide)).trans (by rw [pi782130,hd])
  have pi784178 : primeCount 784178 = 62775 := by
    have hd : countDiff 783154 1024 = 73 := by decide +kernel
    exact (count_add 783154 1024 (by decide)).trans (by rw [pi783154,hd])
  have pi785202 : primeCount 785202 = 62852 := by
    have hd : countDiff 784178 1024 = 77 := by decide +kernel
    exact (count_add 784178 1024 (by decide)).trans (by rw [pi784178,hd])
  have pi786226 : primeCount 786226 = 62933 := by
    have hd : countDiff 785202 1024 = 81 := by decide +kernel
    exact (count_add 785202 1024 (by decide)).trans (by rw [pi785202,hd])
  have pi787250 : primeCount 787250 = 63002 := by
    have hd : countDiff 786226 1024 = 69 := by decide +kernel
    exact (count_add 786226 1024 (by decide)).trans (by rw [pi786226,hd])
  have pi787393 : primeCount 787393 = 63011 := by
    have hd : countDiff 787250 143 = 9 := by decide +kernel
    exact (count_add 787250 143 (by decide)).trans (by rw [pi787250,hd])
  have pi788417 : primeCount 788417 = 63095 := by
    have hd : countDiff 787393 1024 = 84 := by decide +kernel
    exact (count_add 787393 1024 (by decide)).trans (by rw [pi787393,hd])
  have pi789441 : primeCount 789441 = 63167 := by
    have hd : countDiff 788417 1024 = 72 := by decide +kernel
    exact (count_add 788417 1024 (by decide)).trans (by rw [pi788417,hd])
  have pi790465 : primeCount 790465 = 63242 := by
    have hd : countDiff 789441 1024 = 75 := by decide +kernel
    exact (count_add 789441 1024 (by decide)).trans (by rw [pi789441,hd])
  have pi791489 : primeCount 791489 = 63321 := by
    have hd : countDiff 790465 1024 = 79 := by decide +kernel
    exact (count_add 790465 1024 (by decide)).trans (by rw [pi790465,hd])
  have pi792513 : primeCount 792513 = 63396 := by
    have hd : countDiff 791489 1024 = 75 := by decide +kernel
    exact (count_add 791489 1024 (by decide)).trans (by rw [pi791489,hd])
  have pi792565 : primeCount 792565 = 63402 := by
    have hd : countDiff 792513 52 = 6 := by decide +kernel
    exact (count_add 792513 52 (by decide)).trans (by rw [pi792513,hd])
  have pi793589 : primeCount 793589 = 63473 := by
    have hd : countDiff 792565 1024 = 71 := by decide +kernel
    exact (count_add 792565 1024 (by decide)).trans (by rw [pi792565,hd])
  have pi794613 : primeCount 794613 = 63560 := by
    have hd : countDiff 793589 1024 = 87 := by decide +kernel
    exact (count_add 793589 1024 (by decide)).trans (by rw [pi793589,hd])
  have pi795637 : primeCount 795637 = 63626 := by
    have hd : countDiff 794613 1024 = 66 := by decide +kernel
    exact (count_add 794613 1024 (by decide)).trans (by rw [pi794613,hd])
  have pi796661 : primeCount 796661 = 63707 := by
    have hd : countDiff 795637 1024 = 81 := by decide +kernel
    exact (count_add 795637 1024 (by decide)).trans (by rw [pi795637,hd])
  have pi797685 : primeCount 797685 = 63788 := by
    have hd : countDiff 796661 1024 = 81 := by decide +kernel
    exact (count_add 796661 1024 (by decide)).trans (by rw [pi796661,hd])
  have pi797901 : primeCount 797901 = 63802 := by
    have hd : countDiff 797685 216 = 14 := by decide +kernel
    exact (count_add 797685 216 (by decide)).trans (by rw [pi797685,hd])
  have pi798925 : primeCount 798925 = 63876 := by
    have hd : countDiff 797901 1024 = 74 := by decide +kernel
    exact (count_add 797901 1024 (by decide)).trans (by rw [pi797901,hd])
  have pi799949 : primeCount 799949 = 63946 := by
    have hd : countDiff 798925 1024 = 70 := by decide +kernel
    exact (count_add 798925 1024 (by decide)).trans (by rw [pi798925,hd])
  have pi800973 : primeCount 800973 = 64033 := by
    have hd : countDiff 799949 1024 = 87 := by decide +kernel
    exact (count_add 799949 1024 (by decide)).trans (by rw [pi799949,hd])
  have pi801997 : primeCount 801997 = 64102 := by
    have hd : countDiff 800973 1024 = 69 := by decide +kernel
    exact (count_add 800973 1024 (by decide)).trans (by rw [pi800973,hd])
  have pi803021 : primeCount 803021 = 64172 := by
    have hd : countDiff 801997 1024 = 70 := by decide +kernel
    exact (count_add 801997 1024 (by decide)).trans (by rw [pi801997,hd])
  have pi803364 : primeCount 803364 = 64195 := by
    have hd : countDiff 803021 343 = 23 := by decide +kernel
    exact (count_add 803021 343 (by decide)).trans (by rw [pi803021,hd])
  have pi804388 : primeCount 804388 = 64272 := by
    have hd : countDiff 803364 1024 = 77 := by decide +kernel
    exact (count_add 803364 1024 (by decide)).trans (by rw [pi803364,hd])
  have pi805412 : primeCount 805412 = 64357 := by
    have hd : countDiff 804388 1024 = 85 := by decide +kernel
    exact (count_add 804388 1024 (by decide)).trans (by rw [pi804388,hd])
  have pi806436 : primeCount 806436 = 64432 := by
    have hd : countDiff 805412 1024 = 75 := by decide +kernel
    exact (count_add 805412 1024 (by decide)).trans (by rw [pi805412,hd])
  have pi807460 : primeCount 807460 = 64498 := by
    have hd : countDiff 806436 1024 = 66 := by decide +kernel
    exact (count_add 806436 1024 (by decide)).trans (by rw [pi806436,hd])
  have pi808484 : primeCount 808484 = 64570 := by
    have hd : countDiff 807460 1024 = 72 := by decide +kernel
    exact (count_add 807460 1024 (by decide)).trans (by rw [pi807460,hd])
  have pi808734 : primeCount 808734 = 64588 := by
    have hd : countDiff 808484 250 = 18 := by decide +kernel
    exact (count_add 808484 250 (by decide)).trans (by rw [pi808484,hd])
  have pi809758 : primeCount 809758 = 64663 := by
    have hd : countDiff 808734 1024 = 75 := by decide +kernel
    exact (count_add 808734 1024 (by decide)).trans (by rw [pi808734,hd])
  have pi810782 : primeCount 810782 = 64745 := by
    have hd : countDiff 809758 1024 = 82 := by decide +kernel
    exact (count_add 809758 1024 (by decide)).trans (by rw [pi809758,hd])
  have pi811806 : primeCount 811806 = 64820 := by
    have hd : countDiff 810782 1024 = 75 := by decide +kernel
    exact (count_add 810782 1024 (by decide)).trans (by rw [pi810782,hd])
  have pi812830 : primeCount 812830 = 64895 := by
    have hd : countDiff 811806 1024 = 75 := by decide +kernel
    exact (count_add 811806 1024 (by decide)).trans (by rw [pi811806,hd])
  have pi813854 : primeCount 813854 = 64965 := by
    have hd : countDiff 812830 1024 = 70 := by decide +kernel
    exact (count_add 812830 1024 (by decide)).trans (by rw [pi812830,hd])
  have pi814107 : primeCount 814107 = 64987 := by
    have hd : countDiff 813854 253 = 22 := by decide +kernel
    exact (count_add 813854 253 (by decide)).trans (by rw [pi813854,hd])
  have pi815131 : primeCount 815131 = 65058 := by
    have hd : countDiff 814107 1024 = 71 := by decide +kernel
    exact (count_add 814107 1024 (by decide)).trans (by rw [pi814107,hd])
  have pi816155 : primeCount 816155 = 65132 := by
    have hd : countDiff 815131 1024 = 74 := by decide +kernel
    exact (count_add 815131 1024 (by decide)).trans (by rw [pi815131,hd])
  have pi817179 : primeCount 817179 = 65213 := by
    have hd : countDiff 816155 1024 = 81 := by decide +kernel
    exact (count_add 816155 1024 (by decide)).trans (by rw [pi816155,hd])
  have pi818203 : primeCount 818203 = 65283 := by
    have hd : countDiff 817179 1024 = 70 := by decide +kernel
    exact (count_add 817179 1024 (by decide)).trans (by rw [pi817179,hd])
  have pi819227 : primeCount 819227 = 65348 := by
    have hd : countDiff 818203 1024 = 65 := by decide +kernel
    exact (count_add 818203 1024 (by decide)).trans (by rw [pi818203,hd])
  have pi819564 : primeCount 819564 = 65382 := by
    have hd : countDiff 819227 337 = 34 := by decide +kernel
    exact (count_add 819227 337 (by decide)).trans (by rw [pi819227,hd])
  have pi820588 : primeCount 820588 = 65459 := by
    have hd : countDiff 819564 1024 = 77 := by decide +kernel
    exact (count_add 819564 1024 (by decide)).trans (by rw [pi819564,hd])
  have pi821612 : primeCount 821612 = 65535 := by
    have hd : countDiff 820588 1024 = 76 := by decide +kernel
    exact (count_add 820588 1024 (by decide)).trans (by rw [pi820588,hd])
  have pi822636 : primeCount 822636 = 65616 := by
    have hd : countDiff 821612 1024 = 81 := by decide +kernel
    exact (count_add 821612 1024 (by decide)).trans (by rw [pi821612,hd])
  have pi823660 : primeCount 823660 = 65695 := by
    have hd : countDiff 822636 1024 = 79 := by decide +kernel
    exact (count_add 822636 1024 (by decide)).trans (by rw [pi822636,hd])
  have pi824684 : primeCount 824684 = 65771 := by
    have hd : countDiff 823660 1024 = 76 := by decide +kernel
    exact (count_add 823660 1024 (by decide)).trans (by rw [pi823660,hd])
  have pi824969 : primeCount 824969 = 65793 := by
    have hd : countDiff 824684 285 = 22 := by decide +kernel
    exact (count_add 824684 285 (by decide)).trans (by rw [pi824684,hd])
  have pi825993 : primeCount 825993 = 65876 := by
    have hd : countDiff 824969 1024 = 83 := by decide +kernel
    exact (count_add 824969 1024 (by decide)).trans (by rw [pi824969,hd])
  have pi827017 : primeCount 827017 = 65956 := by
    have hd : countDiff 825993 1024 = 80 := by decide +kernel
    exact (count_add 825993 1024 (by decide)).trans (by rw [pi825993,hd])
  have pi828041 : primeCount 828041 = 66028 := by
    have hd : countDiff 827017 1024 = 72 := by decide +kernel
    exact (count_add 827017 1024 (by decide)).trans (by rw [pi827017,hd])
  have pi829065 : primeCount 829065 = 66097 := by
    have hd : countDiff 828041 1024 = 69 := by decide +kernel
    exact (count_add 828041 1024 (by decide)).trans (by rw [pi828041,hd])
  have pi830089 : primeCount 830089 = 66165 := by
    have hd : countDiff 829065 1024 = 68 := by decide +kernel
    exact (count_add 829065 1024 (by decide)).trans (by rw [pi829065,hd])
  have pi830595 : primeCount 830595 = 66209 := by
    have hd : countDiff 830089 506 = 44 := by decide +kernel
    exact (count_add 830089 506 (by decide)).trans (by rw [pi830089,hd])
  have pi831619 : primeCount 831619 = 66282 := by
    have hd : countDiff 830595 1024 = 73 := by decide +kernel
    exact (count_add 830595 1024 (by decide)).trans (by rw [pi830595,hd])
  have pi832643 : primeCount 832643 = 66366 := by
    have hd : countDiff 831619 1024 = 84 := by decide +kernel
    exact (count_add 831619 1024 (by decide)).trans (by rw [pi831619,hd])
  have pi833667 : primeCount 833667 = 66441 := by
    have hd : countDiff 832643 1024 = 75 := by decide +kernel
    exact (count_add 832643 1024 (by decide)).trans (by rw [pi832643,hd])
  have pi834691 : primeCount 834691 = 66511 := by
    have hd : countDiff 833667 1024 = 70 := by decide +kernel
    exact (count_add 833667 1024 (by decide)).trans (by rw [pi833667,hd])
  have pi835715 : primeCount 835715 = 66580 := by
    have hd : countDiff 834691 1024 = 69 := by decide +kernel
    exact (count_add 834691 1024 (by decide)).trans (by rw [pi834691,hd])
  have pi836292 : primeCount 836292 = 66627 := by
    have hd : countDiff 835715 577 = 47 := by decide +kernel
    exact (count_add 835715 577 (by decide)).trans (by rw [pi835715,hd])
  have pi837316 : primeCount 837316 = 66698 := by
    have hd : countDiff 836292 1024 = 71 := by decide +kernel
    exact (count_add 836292 1024 (by decide)).trans (by rw [pi836292,hd])
  have pi838340 : primeCount 838340 = 66762 := by
    have hd : countDiff 837316 1024 = 64 := by decide +kernel
    exact (count_add 837316 1024 (by decide)).trans (by rw [pi837316,hd])
  have pi839364 : primeCount 839364 = 66840 := by
    have hd : countDiff 838340 1024 = 78 := by decide +kernel
    exact (count_add 838340 1024 (by decide)).trans (by rw [pi838340,hd])
  have pi840388 : primeCount 840388 = 66917 := by
    have hd : countDiff 839364 1024 = 77 := by decide +kernel
    exact (count_add 839364 1024 (by decide)).trans (by rw [pi839364,hd])
  have pi841412 : primeCount 841412 = 66996 := by
    have hd : countDiff 840388 1024 = 79 := by decide +kernel
    exact (count_add 840388 1024 (by decide)).trans (by rw [pi840388,hd])
  have pi842021 : primeCount 842021 = 67031 := by
    have hd : countDiff 841412 609 = 35 := by decide +kernel
    exact (count_add 841412 609 (by decide)).trans (by rw [pi841412,hd])
  have pi843045 : primeCount 843045 = 67113 := by
    have hd : countDiff 842021 1024 = 82 := by decide +kernel
    exact (count_add 842021 1024 (by decide)).trans (by rw [pi842021,hd])
  have pi844069 : primeCount 844069 = 67185 := by
    have hd : countDiff 843045 1024 = 72 := by decide +kernel
    exact (count_add 843045 1024 (by decide)).trans (by rw [pi843045,hd])
  have pi845093 : primeCount 845093 = 67265 := by
    have hd : countDiff 844069 1024 = 80 := by decide +kernel
    exact (count_add 844069 1024 (by decide)).trans (by rw [pi844069,hd])
  have pi846117 : primeCount 846117 = 67333 := by
    have hd : countDiff 845093 1024 = 68 := by decide +kernel
    exact (count_add 845093 1024 (by decide)).trans (by rw [pi845093,hd])
  have pi847141 : primeCount 847141 = 67410 := by
    have hd : countDiff 846117 1024 = 77 := by decide +kernel
    exact (count_add 846117 1024 (by decide)).trans (by rw [pi846117,hd])
  have pi847560 : primeCount 847560 = 67442 := by
    have hd : countDiff 847141 419 = 32 := by decide +kernel
    exact (count_add 847141 419 (by decide)).trans (by rw [pi847141,hd])
  have pi848584 : primeCount 848584 = 67511 := by
    have hd : countDiff 847560 1024 = 69 := by decide +kernel
    exact (count_add 847560 1024 (by decide)).trans (by rw [pi847560,hd])
  have pi849608 : primeCount 849608 = 67591 := by
    have hd : countDiff 848584 1024 = 80 := by decide +kernel
    exact (count_add 848584 1024 (by decide)).trans (by rw [pi848584,hd])
  have pi850632 : primeCount 850632 = 67667 := by
    have hd : countDiff 849608 1024 = 76 := by decide +kernel
    exact (count_add 849608 1024 (by decide)).trans (by rw [pi849608,hd])
  have pi851656 : primeCount 851656 = 67741 := by
    have hd : countDiff 850632 1024 = 74 := by decide +kernel
    exact (count_add 850632 1024 (by decide)).trans (by rw [pi850632,hd])
  have pi852680 : primeCount 852680 = 67813 := by
    have hd : countDiff 851656 1024 = 72 := by decide +kernel
    exact (count_add 851656 1024 (by decide)).trans (by rw [pi851656,hd])
  have pi853198 : primeCount 853198 = 67851 := by
    have hd : countDiff 852680 518 = 38 := by decide +kernel
    exact (count_add 852680 518 (by decide)).trans (by rw [pi852680,hd])
  have pi854222 : primeCount 854222 = 67922 := by
    have hd : countDiff 853198 1024 = 71 := by decide +kernel
    exact (count_add 853198 1024 (by decide)).trans (by rw [pi853198,hd])
  have pi855246 : primeCount 855246 = 67991 := by
    have hd : countDiff 854222 1024 = 69 := by decide +kernel
    exact (count_add 854222 1024 (by decide)).trans (by rw [pi854222,hd])
  have pi856270 : primeCount 856270 = 68068 := by
    have hd : countDiff 855246 1024 = 77 := by decide +kernel
    exact (count_add 855246 1024 (by decide)).trans (by rw [pi855246,hd])
  have pi857294 : primeCount 857294 = 68149 := by
    have hd : countDiff 856270 1024 = 81 := by decide +kernel
    exact (count_add 856270 1024 (by decide)).trans (by rw [pi856270,hd])
  have pi858318 : primeCount 858318 = 68228 := by
    have hd : countDiff 857294 1024 = 79 := by decide +kernel
    exact (count_add 857294 1024 (by decide)).trans (by rw [pi857294,hd])
  have pi858811 : primeCount 858811 = 68255 := by
    have hd : countDiff 858318 493 = 27 := by decide +kernel
    exact (count_add 858318 493 (by decide)).trans (by rw [pi858318,hd])
  have pi859835 : primeCount 859835 = 68329 := by
    have hd : countDiff 858811 1024 = 74 := by decide +kernel
    exact (count_add 858811 1024 (by decide)).trans (by rw [pi858811,hd])
  have pi860859 : primeCount 860859 = 68406 := by
    have hd : countDiff 859835 1024 = 77 := by decide +kernel
    exact (count_add 859835 1024 (by decide)).trans (by rw [pi859835,hd])
  have pi861883 : primeCount 861883 = 68483 := by
    have hd : countDiff 860859 1024 = 77 := by decide +kernel
    exact (count_add 860859 1024 (by decide)).trans (by rw [pi860859,hd])
  have pi862907 : primeCount 862907 = 68566 := by
    have hd : countDiff 861883 1024 = 83 := by decide +kernel
    exact (count_add 861883 1024 (by decide)).trans (by rw [pi861883,hd])
  have pi863931 : primeCount 863931 = 68634 := by
    have hd : countDiff 862907 1024 = 68 := by decide +kernel
    exact (count_add 862907 1024 (by decide)).trans (by rw [pi862907,hd])
  have pi864358 : primeCount 864358 = 68670 := by
    have hd : countDiff 863931 427 = 36 := by decide +kernel
    exact (count_add 863931 427 (by decide)).trans (by rw [pi863931,hd])
  have pi865382 : primeCount 865382 = 68750 := by
    have hd : countDiff 864358 1024 = 80 := by decide +kernel
    exact (count_add 864358 1024 (by decide)).trans (by rw [pi864358,hd])
  have pi866406 : primeCount 866406 = 68824 := by
    have hd : countDiff 865382 1024 = 74 := by decide +kernel
    exact (count_add 865382 1024 (by decide)).trans (by rw [pi865382,hd])
  have pi867430 : primeCount 867430 = 68899 := by
    have hd : countDiff 866406 1024 = 75 := by decide +kernel
    exact (count_add 866406 1024 (by decide)).trans (by rw [pi866406,hd])
  have pi868454 : primeCount 868454 = 68978 := by
    have hd : countDiff 867430 1024 = 79 := by decide +kernel
    exact (count_add 867430 1024 (by decide)).trans (by rw [pi867430,hd])
  have pi869478 : primeCount 869478 = 69059 := by
    have hd : countDiff 868454 1024 = 81 := by decide +kernel
    exact (count_add 868454 1024 (by decide)).trans (by rw [pi868454,hd])
  have pi870057 : primeCount 870057 = 69100 := by
    have hd : countDiff 869478 579 = 41 := by decide +kernel
    exact (count_add 869478 579 (by decide)).trans (by rw [pi869478,hd])
  have n702508 : Cert 702508 3637181 3637184 134624 := certify 702508 134624120640000000000000 134624120730000000000000 25999015060000000000000 25999015160000000000000 3637181 3637184 134624 (by decide +kernel)
  have n707204 : Cert 707204 3659501 3659504 134690 := certify 707204 134690744420000000000000 134690744510000000000000 26003962710000000000000 26003962810000000000000 3659501 3659504 134690 (by decide +kernel)
  have n712104 : Cert 712104 3682778 3682781 134759 := certify 712104 134759792430000000000000 134759792520000000000000 26009087810000000000000 26009087900000000000000 3682778 3682781 134759 (by decide +kernel)
  have n717143 : Cert 717143 3706703 3706706 134830 := certify 717143 134830305370000000000000 134830305460000000000000 26014318930000000000000 26014319030000000000000 3706703 3706706 134830 (by decide +kernel)
  have n722144 : Cert 722144 3730435 3730438 134899 := certify 722144 134899798390000000000000 134899798480000000000000 26019471710000000000000 26019471810000000000000 3730435 3730438 134899 (by decide +kernel)
  have n727026 : Cert 727026 3753590 3753593 134967 := certify 727026 134967175150000000000000 134967175240000000000000 26024465040000000000000 26024465140000000000000 3753590 3753593 134967 (by decide +kernel)
  have n732085 : Cert 732085 3777573 3777576 135036 := certify 732085 135036519020000000000000 135036519110000000000000 26029601560000000000000 26029601650000000000000 3777573 3777576 135036 (by decide +kernel)
  have n737148 : Cert 737148 3801563 3801566 135105 := certify 737148 135105439610000000000000 135105439700000000000000 26034704100000000000000 26034704200000000000000 3801563 3801566 135105 (by decide +kernel)
  have n742241 : Cert 742241 3825683 3825686 135174 := certify 742241 135174292630000000000000 135174292720000000000000 26039799050000000000000 26039799140000000000000 3825683 3825686 135174 (by decide +kernel)
  have n747349 : Cert 747349 3849861 3849864 135242 := certify 747349 135242875530000000000000 135242875620000000000000 26044871430000000000000 26044871520000000000000 3849861 3849864 135242 (by decide +kernel)
  have n752081 : Cert 752081 3872249 3872252 135305 := certify 752081 135305993050000000000000 135305993140000000000000 26049537310000000000000 26049537410000000000000 3872249 3872252 135305 (by decide +kernel)
  have n756922 : Cert 756922 3895141 3895144 135370 := certify 756922 135370154840000000000000 135370154930000000000000 26054278170000000000000 26054278260000000000000 3895141 3895144 135370 (by decide +kernel)
  have n761752 : Cert 761752 3917971 3917974 135433 := certify 761752 135433763180000000000000 135433763270000000000000 26058975910000000000000 26058976000000000000000 3917971 3917974 135433 (by decide +kernel)
  have n766761 : Cert 766761 3941636 3941639 135499 := certify 766761 135499304240000000000000 135499304330000000000000 26063814080000000000000 26063814180000000000000 3941636 3941639 135499 (by decide +kernel)
  have n771881 : Cert 771881 3965813 3965816 135565 := certify 771881 135565856680000000000000 135565856770000000000000 26068724520000000000000 26068724620000000000000 3965813 3965816 135565 (by decide +kernel)
  have n777072 : Cert 777072 3990313 3990316 135632 := certify 777072 135632882850000000000000 135632882940000000000000 26073667480000000000000 26073667570000000000000 3990313 3990316 135632 (by decide +kernel)
  have n782130 : Cert 782130 4014174 4014177 135697 := certify 782130 135697762420000000000000 135697762510000000000000 26078449800000000000000 26078449900000000000000 4014174 4014177 135697 (by decide +kernel)
  have n787393 : Cert 787393 4038991 4038994 135764 := certify 787393 135764827630000000000000 135764827720000000000000 26083390830000000000000 26083390920000000000000 4038991 4038994 135764 (by decide +kernel)
  have n792565 : Cert 792565 4063366 4063369 135830 := certify 792565 135830297960000000000000 135830298050000000000000 26088212000000000000000 26088212100000000000000 4063366 4063369 135830 (by decide +kernel)
  have n797901 : Cert 797901 4088501 4088504 135897 := certify 797901 135897398040000000000000 135897398130000000000000 26093150770000000000000 26093150870000000000000 4088501 4088504 135897 (by decide +kernel)
  have n803364 : Cert 803364 4114223 4114226 135965 := certify 803364 135965631860000000000000 135965631950000000000000 26098170490000000000000 26098170590000000000000 4114223 4114226 135965 (by decide +kernel)
  have n808734 : Cert 808734 4139493 4139496 136032 := certify 808734 136032253360000000000000 136032253450000000000000 26103069170000000000000 26103069270000000000000 4139493 4139496 136032 (by decide +kernel)
  have n814107 : Cert 814107 4164766 4164769 136098 := certify 814107 136098470810000000000000 136098470900000000000000 26107935760000000000000 26107935860000000000000 4164766 4164769 136098 (by decide +kernel)
  have n819564 : Cert 819564 4190421 4190424 136165 := certify 819564 136165277660000000000000 136165277750000000000000 26112843270000000000000 26112843370000000000000 4190421 4190424 136165 (by decide +kernel)
  have n824969 : Cert 824969 4215819 4215822 136231 := certify 824969 136231010840000000000000 136231010930000000000000 26117669560000000000000 26117669660000000000000 4215819 4215822 136231 (by decide +kernel)
  have n830595 : Cert 830595 4242243 4242246 136298 := certify 830595 136298975860000000000000 136298975950000000000000 26122657270000000000000 26122657370000000000000 4242243 4242246 136298 (by decide +kernel)
  have n836292 : Cert 836292 4268987 4268990 136367 := certify 836292 136367331090000000000000 136367331180000000000000 26127671110000000000000 26127671210000000000000 4268987 4268990 136367 (by decide +kernel)
  have n842021 : Cert 842021 4295868 4295871 136435 := certify 842021 136435602290000000000000 136435602380000000000000 26132676280000000000000 26132676370000000000000 4295868 4295871 136435 (by decide +kernel)
  have n847560 : Cert 847560 4321844 4321847 136501 := certify 847560 136501169080000000000000 136501169170000000000000 26137480820000000000000 26137480910000000000000 4321844 4321847 136501 (by decide +kernel)
  have n853198 : Cert 853198 4348272 4348275 136567 := certify 853198 136567469170000000000000 136567469260000000000000 26142336750000000000000 26142336840000000000000 4348272 4348275 136567 (by decide +kernel)
  have n858811 : Cert 858811 4374570 4374573 136633 := certify 858811 136633041490000000000000 136633041580000000000000 26147137050000000000000 26147137150000000000000 4374570 4374573 136633 (by decide +kernel)
  have n864358 : Cert 864358 4400546 4400549 136697 := certify 864358 136697423090000000000000 136697423180000000000000 26151847950000000000000 26151848050000000000000 4400546 4400549 136697 (by decide +kernel)
  have n870057 : Cert 870057 4427222 4427225 136763 := certify 870057 136763140010000000000000 136763140100000000000000 26156654270000000000000 26156654370000000000000 4427222 4427225 136763 (by decide +kernel)
  have c702508 : Closed constant 702508 707204 := cell 702508 707204 3637181 3637184 134624 3659501 3659504 134690 56731 57093 28721 83815 n702508 n707204 pi702508 pi707204 (by decide)
  have c707204 : Closed constant 707204 712104 := cell 707204 712104 3659501 3659504 134690 3682778 3682781 134759 57093 57465 28831 84095 n707204 n712104 pi707204 pi712104 (by decide)
  have c712104 : Closed constant 712104 717143 := cell 712104 717143 3682778 3682781 134759 3706703 3706706 134830 57465 57834 28946 84386 n712104 n717143 pi712104 pi717143 (by decide)
  have c717143 : Closed constant 717143 722144 := cell 717143 722144 3706703 3706706 134830 3730435 3730438 134899 57834 58194 29063 84684 n717143 n722144 pi717143 pi722144 (by decide)
  have c722144 : Closed constant 722144 727026 := cell 722144 727026 3730435 3730438 134899 3753590 3753593 134967 58194 58567 29180 84979 n722144 n727026 pi722144 pi727026 (by decide)
  have c727026 : Closed constant 727026 732085 := cell 727026 732085 3753590 3753593 134967 3777573 3777576 135036 58567 58940 29292 85265 n727026 n732085 pi727026 pi732085 (by decide)
  have c732085 : Closed constant 732085 737148 := cell 732085 737148 3777573 3777576 135036 3801563 3801566 135105 58940 59315 29409 85561 n732085 n737148 pi732085 pi737148 (by decide)
  have c737148 : Closed constant 737148 742241 := cell 737148 742241 3801563 3801566 135105 3825683 3825686 135174 59315 59691 29526 85857 n737148 n742241 pi737148 pi742241 (by decide)
  have c742241 : Closed constant 742241 747349 := cell 742241 747349 3825683 3825686 135174 3849861 3849864 135242 59691 60039 29643 86153 n742241 n747349 pi742241 pi747349 (by decide)
  have c747349 : Closed constant 747349 752081 := cell 747349 752081 3849861 3849864 135242 3872249 3872252 135305 60039 60395 29760 86449 n747349 n752081 pi747349 pi752081 (by decide)
  have c752081 : Closed constant 752081 756922 := cell 752081 756922 3872249 3872252 135305 3895141 3895144 135370 60395 60750 29868 86722 n752081 n756922 pi752081 pi756922 (by decide)
  have c756922 : Closed constant 756922 761752 := cell 756922 761752 3895141 3895144 135370 3917971 3917974 135433 60750 61118 29978 87001 n756922 n761752 pi756922 pi761752 (by decide)
  have c761752 : Closed constant 761752 766761 := cell 761752 766761 3917971 3917974 135433 3941636 3941639 135499 61118 61494 30088 87278 n761752 n766761 pi761752 pi766761 (by decide)
  have c766761 : Closed constant 766761 771881 := cell 766761 771881 3941636 3941639 135499 3965813 3965816 135565 61494 61875 30201 87564 n766761 n771881 pi766761 pi771881 (by decide)
  have c771881 : Closed constant 771881 777072 := cell 771881 777072 3965813 3965816 135565 3990313 3990316 135632 61875 62246 30316 87856 n771881 n777072 pi771881 pi777072 (by decide)
  have c777072 : Closed constant 777072 782130 := cell 777072 782130 3990313 3990316 135632 4014174 4014177 135697 62246 62632 30433 88151 n777072 n782130 pi777072 pi782130 (by decide)
  have c782130 : Closed constant 782130 787393 := cell 782130 787393 4014174 4014177 135697 4038991 4038994 135764 62632 63011 30547 88438 n782130 n787393 pi782130 pi787393 (by decide)
  have c787393 : Closed constant 787393 792565 := cell 787393 792565 4038991 4038994 135764 4063366 4063369 135830 63011 63402 30665 88735 n787393 n792565 pi787393 pi792565 (by decide)
  have c792565 : Closed constant 792565 797901 := cell 792565 797901 4063366 4063369 135830 4088501 4088504 135897 63402 63802 30780 89026 n792565 n797901 pi792565 pi797901 (by decide)
  have c797901 : Closed constant 797901 803364 := cell 797901 803364 4088501 4088504 135897 4114223 4114226 135965 63802 64195 30899 89325 n797901 n803364 pi797901 pi803364 (by decide)
  have c803364 : Closed constant 803364 808734 := cell 803364 808734 4114223 4114226 135965 4139493 4139496 136032 64195 64588 31020 89630 n803364 n808734 pi803364 pi808734 (by decide)
  have c808734 : Closed constant 808734 814107 := cell 808734 814107 4139493 4139496 136032 4164766 4164769 136098 64588 64987 31139 89929 n808734 n814107 pi808734 pi814107 (by decide)
  have c814107 : Closed constant 814107 819564 := cell 814107 819564 4164766 4164769 136098 4190421 4190424 136165 64987 65382 31257 90227 n814107 n819564 pi814107 pi819564 (by decide)
  have c819564 : Closed constant 819564 824969 := cell 819564 824969 4190421 4190424 136165 4215819 4215822 136231 65382 65793 31377 90529 n819564 n824969 pi819564 pi824969 (by decide)
  have c824969 : Closed constant 824969 830595 := cell 824969 830595 4215819 4215822 136231 4242243 4242246 136298 65793 66209 31496 90827 n824969 n830595 pi824969 pi830595 (by decide)
  have c830595 : Closed constant 830595 836292 := cell 830595 836292 4242243 4242246 136298 4268987 4268990 136367 66209 66627 31618 91136 n830595 n836292 pi830595 pi836292 (by decide)
  have c836292 : Closed constant 836292 842021 := cell 836292 842021 4268987 4268990 136367 4295868 4295871 136435 66627 67031 31743 91449 n836292 n842021 pi836292 pi842021 (by decide)
  have c842021 : Closed constant 842021 847560 := cell 842021 847560 4295868 4295871 136435 4321844 4321847 136501 67031 67442 31867 91761 n842021 n847560 pi842021 pi847560 (by decide)
  have c847560 : Closed constant 847560 853198 := cell 847560 853198 4321844 4321847 136501 4348272 4348275 136567 67442 67851 31987 92063 n847560 n853198 pi847560 pi853198 (by decide)
  have c853198 : Closed constant 853198 858811 := cell 853198 858811 4348272 4348275 136567 4374570 4374573 136633 67851 68255 32109 92368 n853198 n858811 pi853198 pi858811 (by decide)
  have c858811 : Closed constant 858811 864358 := cell 858811 864358 4374570 4374573 136633 4400546 4400549 136697 68255 68670 32230 92672 n858811 n864358 pi858811 pi864358 (by decide)
  have c864358 : Closed constant 864358 870057 := cell 864358 870057 4400546 4400549 136697 4427222 4427225 136763 68670 69100 32349 92970 n864358 n870057 pi864358 pi870057 (by decide)
  exact ⟨pi870057,(SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join c702508 c707204) (SchoenfeldBridge.join c712104 c717143)) (SchoenfeldBridge.join (SchoenfeldBridge.join c722144 c727026) (SchoenfeldBridge.join c732085 c737148))) (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join c742241 c747349) (SchoenfeldBridge.join c752081 c756922)) (SchoenfeldBridge.join (SchoenfeldBridge.join c761752 c766761) (SchoenfeldBridge.join c771881 c777072)))) (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join c782130 c787393) (SchoenfeldBridge.join c792565 c797901)) (SchoenfeldBridge.join (SchoenfeldBridge.join c803364 c808734) (SchoenfeldBridge.join c814107 c819564))) (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join c824969 c830595) (SchoenfeldBridge.join c836292 c842021)) (SchoenfeldBridge.join (SchoenfeldBridge.join c847560 c853198) (SchoenfeldBridge.join c858811 c864358)))))⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem step870057 : Step 870057 1000000 69100 78498 := by
  intro pi870057
  have pi871081 : primeCount 871081 = 69179 := by
    have hd : countDiff 870057 1024 = 79 := by decide +kernel
    exact (count_add 870057 1024 (by decide)).trans (by rw [pi870057,hd])
  have pi872105 : primeCount 872105 = 69241 := by
    have hd : countDiff 871081 1024 = 62 := by decide +kernel
    exact (count_add 871081 1024 (by decide)).trans (by rw [pi871081,hd])
  have pi873129 : primeCount 873129 = 69318 := by
    have hd : countDiff 872105 1024 = 77 := by decide +kernel
    exact (count_add 872105 1024 (by decide)).trans (by rw [pi872105,hd])
  have pi874153 : primeCount 874153 = 69386 := by
    have hd : countDiff 873129 1024 = 68 := by decide +kernel
    exact (count_add 873129 1024 (by decide)).trans (by rw [pi873129,hd])
  have pi875177 : primeCount 875177 = 69457 := by
    have hd : countDiff 874153 1024 = 71 := by decide +kernel
    exact (count_add 874153 1024 (by decide)).trans (by rw [pi874153,hd])
  have pi875966 : primeCount 875966 = 69525 := by
    have hd : countDiff 875177 789 = 68 := by decide +kernel
    exact (count_add 875177 789 (by decide)).trans (by rw [pi875177,hd])
  have pi876990 : primeCount 876990 = 69603 := by
    have hd : countDiff 875966 1024 = 78 := by decide +kernel
    exact (count_add 875966 1024 (by decide)).trans (by rw [pi875966,hd])
  have pi878014 : primeCount 878014 = 69671 := by
    have hd : countDiff 876990 1024 = 68 := by decide +kernel
    exact (count_add 876990 1024 (by decide)).trans (by rw [pi876990,hd])
  have pi879038 : primeCount 879038 = 69752 := by
    have hd : countDiff 878014 1024 = 81 := by decide +kernel
    exact (count_add 878014 1024 (by decide)).trans (by rw [pi878014,hd])
  have pi880062 : primeCount 880062 = 69830 := by
    have hd : countDiff 879038 1024 = 78 := by decide +kernel
    exact (count_add 879038 1024 (by decide)).trans (by rw [pi879038,hd])
  have pi881086 : primeCount 881086 = 69910 := by
    have hd : countDiff 880062 1024 = 80 := by decide +kernel
    exact (count_add 880062 1024 (by decide)).trans (by rw [pi880062,hd])
  have pi881809 : primeCount 881809 = 69960 := by
    have hd : countDiff 881086 723 = 50 := by decide +kernel
    exact (count_add 881086 723 (by decide)).trans (by rw [pi881086,hd])
  have pi882833 : primeCount 882833 = 70031 := by
    have hd : countDiff 881809 1024 = 71 := by decide +kernel
    exact (count_add 881809 1024 (by decide)).trans (by rw [pi881809,hd])
  have pi883857 : primeCount 883857 = 70107 := by
    have hd : countDiff 882833 1024 = 76 := by decide +kernel
    exact (count_add 882833 1024 (by decide)).trans (by rw [pi882833,hd])
  have pi884881 : primeCount 884881 = 70178 := by
    have hd : countDiff 883857 1024 = 71 := by decide +kernel
    exact (count_add 883857 1024 (by decide)).trans (by rw [pi883857,hd])
  have pi885905 : primeCount 885905 = 70252 := by
    have hd : countDiff 884881 1024 = 74 := by decide +kernel
    exact (count_add 884881 1024 (by decide)).trans (by rw [pi884881,hd])
  have pi886929 : primeCount 886929 = 70331 := by
    have hd : countDiff 885905 1024 = 79 := by decide +kernel
    exact (count_add 885905 1024 (by decide)).trans (by rw [pi885905,hd])
  have pi887793 : primeCount 887793 = 70396 := by
    have hd : countDiff 886929 864 = 65 := by decide +kernel
    exact (count_add 886929 864 (by decide)).trans (by rw [pi886929,hd])
  have pi888817 : primeCount 888817 = 70473 := by
    have hd : countDiff 887793 1024 = 77 := by decide +kernel
    exact (count_add 887793 1024 (by decide)).trans (by rw [pi887793,hd])
  have pi889841 : primeCount 889841 = 70541 := by
    have hd : countDiff 888817 1024 = 68 := by decide +kernel
    exact (count_add 888817 1024 (by decide)).trans (by rw [pi888817,hd])
  have pi890865 : primeCount 890865 = 70611 := by
    have hd : countDiff 889841 1024 = 70 := by decide +kernel
    exact (count_add 889841 1024 (by decide)).trans (by rw [pi889841,hd])
  have pi891889 : primeCount 891889 = 70694 := by
    have hd : countDiff 890865 1024 = 83 := by decide +kernel
    exact (count_add 890865 1024 (by decide)).trans (by rw [pi890865,hd])
  have pi892913 : primeCount 892913 = 70766 := by
    have hd : countDiff 891889 1024 = 72 := by decide +kernel
    exact (count_add 891889 1024 (by decide)).trans (by rw [pi891889,hd])
  have pi893793 : primeCount 893793 = 70829 := by
    have hd : countDiff 892913 880 = 63 := by decide +kernel
    exact (count_add 892913 880 (by decide)).trans (by rw [pi892913,hd])
  have pi894817 : primeCount 894817 = 70910 := by
    have hd : countDiff 893793 1024 = 81 := by decide +kernel
    exact (count_add 893793 1024 (by decide)).trans (by rw [pi893793,hd])
  have pi895841 : primeCount 895841 = 70988 := by
    have hd : countDiff 894817 1024 = 78 := by decide +kernel
    exact (count_add 894817 1024 (by decide)).trans (by rw [pi894817,hd])
  have pi896865 : primeCount 896865 = 71053 := by
    have hd : countDiff 895841 1024 = 65 := by decide +kernel
    exact (count_add 895841 1024 (by decide)).trans (by rw [pi895841,hd])
  have pi897889 : primeCount 897889 = 71131 := by
    have hd : countDiff 896865 1024 = 78 := by decide +kernel
    exact (count_add 896865 1024 (by decide)).trans (by rw [pi896865,hd])
  have pi898913 : primeCount 898913 = 71208 := by
    have hd : countDiff 897889 1024 = 77 := by decide +kernel
    exact (count_add 897889 1024 (by decide)).trans (by rw [pi897889,hd])
  have pi899755 : primeCount 899755 = 71258 := by
    have hd : countDiff 898913 842 = 50 := by decide +kernel
    exact (count_add 898913 842 (by decide)).trans (by rw [pi898913,hd])
  have pi900779 : primeCount 900779 = 71334 := by
    have hd : countDiff 899755 1024 = 76 := by decide +kernel
    exact (count_add 899755 1024 (by decide)).trans (by rw [pi899755,hd])
  have pi901803 : primeCount 901803 = 71407 := by
    have hd : countDiff 900779 1024 = 73 := by decide +kernel
    exact (count_add 900779 1024 (by decide)).trans (by rw [pi900779,hd])
  have pi902827 : primeCount 902827 = 71481 := by
    have hd : countDiff 901803 1024 = 74 := by decide +kernel
    exact (count_add 901803 1024 (by decide)).trans (by rw [pi901803,hd])
  have pi903851 : primeCount 903851 = 71546 := by
    have hd : countDiff 902827 1024 = 65 := by decide +kernel
    exact (count_add 902827 1024 (by decide)).trans (by rw [pi902827,hd])
  have pi904875 : primeCount 904875 = 71625 := by
    have hd : countDiff 903851 1024 = 79 := by decide +kernel
    exact (count_add 903851 1024 (by decide)).trans (by rw [pi903851,hd])
  have pi905665 : primeCount 905665 = 71682 := by
    have hd : countDiff 904875 790 = 57 := by decide +kernel
    exact (count_add 904875 790 (by decide)).trans (by rw [pi904875,hd])
  have pi906689 : primeCount 906689 = 71759 := by
    have hd : countDiff 905665 1024 = 77 := by decide +kernel
    exact (count_add 905665 1024 (by decide)).trans (by rw [pi905665,hd])
  have pi907713 : primeCount 907713 = 71842 := by
    have hd : countDiff 906689 1024 = 83 := by decide +kernel
    exact (count_add 906689 1024 (by decide)).trans (by rw [pi906689,hd])
  have pi908737 : primeCount 908737 = 71921 := by
    have hd : countDiff 907713 1024 = 79 := by decide +kernel
    exact (count_add 907713 1024 (by decide)).trans (by rw [pi907713,hd])
  have pi909761 : primeCount 909761 = 72006 := by
    have hd : countDiff 908737 1024 = 85 := by decide +kernel
    exact (count_add 908737 1024 (by decide)).trans (by rw [pi908737,hd])
  have pi910785 : primeCount 910785 = 72077 := by
    have hd : countDiff 909761 1024 = 71 := by decide +kernel
    exact (count_add 909761 1024 (by decide)).trans (by rw [pi909761,hd])
  have pi911509 : primeCount 911509 = 72132 := by
    have hd : countDiff 910785 724 = 55 := by decide +kernel
    exact (count_add 910785 724 (by decide)).trans (by rw [pi910785,hd])
  have pi912533 : primeCount 912533 = 72211 := by
    have hd : countDiff 911509 1024 = 79 := by decide +kernel
    exact (count_add 911509 1024 (by decide)).trans (by rw [pi911509,hd])
  have pi913557 : primeCount 913557 = 72271 := by
    have hd : countDiff 912533 1024 = 60 := by decide +kernel
    exact (count_add 912533 1024 (by decide)).trans (by rw [pi912533,hd])
  have pi914581 : primeCount 914581 = 72335 := by
    have hd : countDiff 913557 1024 = 64 := by decide +kernel
    exact (count_add 913557 1024 (by decide)).trans (by rw [pi913557,hd])
  have pi915605 : primeCount 915605 = 72409 := by
    have hd : countDiff 914581 1024 = 74 := by decide +kernel
    exact (count_add 914581 1024 (by decide)).trans (by rw [pi914581,hd])
  have pi916629 : primeCount 916629 = 72486 := by
    have hd : countDiff 915605 1024 = 77 := by decide +kernel
    exact (count_add 915605 1024 (by decide)).trans (by rw [pi915605,hd])
  have pi917653 : primeCount 917653 = 72559 := by
    have hd : countDiff 916629 1024 = 73 := by decide +kernel
    exact (count_add 916629 1024 (by decide)).trans (by rw [pi916629,hd])
  have pi917712 : primeCount 917712 = 72563 := by
    have hd : countDiff 917653 59 = 4 := by decide +kernel
    exact (count_add 917653 59 (by decide)).trans (by rw [pi917653,hd])
  have pi918736 : primeCount 918736 = 72642 := by
    have hd : countDiff 917712 1024 = 79 := by decide +kernel
    exact (count_add 917712 1024 (by decide)).trans (by rw [pi917712,hd])
  have pi919760 : primeCount 919760 = 72715 := by
    have hd : countDiff 918736 1024 = 73 := by decide +kernel
    exact (count_add 918736 1024 (by decide)).trans (by rw [pi918736,hd])
  have pi920784 : primeCount 920784 = 72790 := by
    have hd : countDiff 919760 1024 = 75 := by decide +kernel
    exact (count_add 919760 1024 (by decide)).trans (by rw [pi919760,hd])
  have pi921808 : primeCount 921808 = 72865 := by
    have hd : countDiff 920784 1024 = 75 := by decide +kernel
    exact (count_add 920784 1024 (by decide)).trans (by rw [pi920784,hd])
  have pi922832 : primeCount 922832 = 72943 := by
    have hd : countDiff 921808 1024 = 78 := by decide +kernel
    exact (count_add 921808 1024 (by decide)).trans (by rw [pi921808,hd])
  have pi923659 : primeCount 923659 = 73005 := by
    have hd : countDiff 922832 827 = 62 := by decide +kernel
    exact (count_add 922832 827 (by decide)).trans (by rw [pi922832,hd])
  have pi924683 : primeCount 924683 = 73081 := by
    have hd : countDiff 923659 1024 = 76 := by decide +kernel
    exact (count_add 923659 1024 (by decide)).trans (by rw [pi923659,hd])
  have pi925707 : primeCount 925707 = 73167 := by
    have hd : countDiff 924683 1024 = 86 := by decide +kernel
    exact (count_add 924683 1024 (by decide)).trans (by rw [pi924683,hd])
  have pi926731 : primeCount 926731 = 73242 := by
    have hd : countDiff 925707 1024 = 75 := by decide +kernel
    exact (count_add 925707 1024 (by decide)).trans (by rw [pi925707,hd])
  have pi927755 : primeCount 927755 = 73309 := by
    have hd : countDiff 926731 1024 = 67 := by decide +kernel
    exact (count_add 926731 1024 (by decide)).trans (by rw [pi926731,hd])
  have pi928779 : primeCount 928779 = 73379 := by
    have hd : countDiff 927755 1024 = 70 := by decide +kernel
    exact (count_add 927755 1024 (by decide)).trans (by rw [pi927755,hd])
  have pi929758 : primeCount 929758 = 73458 := by
    have hd : countDiff 928779 979 = 79 := by decide +kernel
    exact (count_add 928779 979 (by decide)).trans (by rw [pi928779,hd])
  have pi930782 : primeCount 930782 = 73530 := by
    have hd : countDiff 929758 1024 = 72 := by decide +kernel
    exact (count_add 929758 1024 (by decide)).trans (by rw [pi929758,hd])
  have pi931806 : primeCount 931806 = 73595 := by
    have hd : countDiff 930782 1024 = 65 := by decide +kernel
    exact (count_add 930782 1024 (by decide)).trans (by rw [pi930782,hd])
  have pi932830 : primeCount 932830 = 73674 := by
    have hd : countDiff 931806 1024 = 79 := by decide +kernel
    exact (count_add 931806 1024 (by decide)).trans (by rw [pi931806,hd])
  have pi933854 : primeCount 933854 = 73746 := by
    have hd : countDiff 932830 1024 = 72 := by decide +kernel
    exact (count_add 932830 1024 (by decide)).trans (by rw [pi932830,hd])
  have pi934878 : primeCount 934878 = 73824 := by
    have hd : countDiff 933854 1024 = 78 := by decide +kernel
    exact (count_add 933854 1024 (by decide)).trans (by rw [pi933854,hd])
  have pi935902 : primeCount 935902 = 73902 := by
    have hd : countDiff 934878 1024 = 78 := by decide +kernel
    exact (count_add 934878 1024 (by decide)).trans (by rw [pi934878,hd])
  have pi936012 : primeCount 936012 = 73906 := by
    have hd : countDiff 935902 110 = 4 := by decide +kernel
    exact (count_add 935902 110 (by decide)).trans (by rw [pi935902,hd])
  have pi937036 : primeCount 937036 = 73981 := by
    have hd : countDiff 936012 1024 = 75 := by decide +kernel
    exact (count_add 936012 1024 (by decide)).trans (by rw [pi936012,hd])
  have pi938060 : primeCount 938060 = 74055 := by
    have hd : countDiff 937036 1024 = 74 := by decide +kernel
    exact (count_add 937036 1024 (by decide)).trans (by rw [pi937036,hd])
  have pi939084 : primeCount 939084 = 74123 := by
    have hd : countDiff 938060 1024 = 68 := by decide +kernel
    exact (count_add 938060 1024 (by decide)).trans (by rw [pi938060,hd])
  have pi940108 : primeCount 940108 = 74195 := by
    have hd : countDiff 939084 1024 = 72 := by decide +kernel
    exact (count_add 939084 1024 (by decide)).trans (by rw [pi939084,hd])
  have pi941132 : primeCount 941132 = 74272 := by
    have hd : countDiff 940108 1024 = 77 := by decide +kernel
    exact (count_add 940108 1024 (by decide)).trans (by rw [pi940108,hd])
  have pi942156 : primeCount 942156 = 74353 := by
    have hd : countDiff 941132 1024 = 81 := by decide +kernel
    exact (count_add 941132 1024 (by decide)).trans (by rw [pi941132,hd])
  have pi942201 : primeCount 942201 = 74358 := by
    have hd : countDiff 942156 45 = 5 := by decide +kernel
    exact (count_add 942156 45 (by decide)).trans (by rw [pi942156,hd])
  have pi943225 : primeCount 943225 = 74431 := by
    have hd : countDiff 942201 1024 = 73 := by decide +kernel
    exact (count_add 942201 1024 (by decide)).trans (by rw [pi942201,hd])
  have pi944249 : primeCount 944249 = 74504 := by
    have hd : countDiff 943225 1024 = 73 := by decide +kernel
    exact (count_add 943225 1024 (by decide)).trans (by rw [pi943225,hd])
  have pi945273 : primeCount 945273 = 74573 := by
    have hd : countDiff 944249 1024 = 69 := by decide +kernel
    exact (count_add 944249 1024 (by decide)).trans (by rw [pi944249,hd])
  have pi946297 : primeCount 946297 = 74647 := by
    have hd : countDiff 945273 1024 = 74 := by decide +kernel
    exact (count_add 945273 1024 (by decide)).trans (by rw [pi945273,hd])
  have pi947321 : primeCount 947321 = 74712 := by
    have hd : countDiff 946297 1024 = 65 := by decide +kernel
    exact (count_add 946297 1024 (by decide)).trans (by rw [pi946297,hd])
  have pi948345 : primeCount 948345 = 74790 := by
    have hd : countDiff 947321 1024 = 78 := by decide +kernel
    exact (count_add 947321 1024 (by decide)).trans (by rw [pi947321,hd])
  have pi948448 : primeCount 948448 = 74799 := by
    have hd : countDiff 948345 103 = 9 := by decide +kernel
    exact (count_add 948345 103 (by decide)).trans (by rw [pi948345,hd])
  have pi949472 : primeCount 949472 = 74865 := by
    have hd : countDiff 948448 1024 = 66 := by decide +kernel
    exact (count_add 948448 1024 (by decide)).trans (by rw [pi948448,hd])
  have pi950496 : primeCount 950496 = 74943 := by
    have hd : countDiff 949472 1024 = 78 := by decide +kernel
    exact (count_add 949472 1024 (by decide)).trans (by rw [pi949472,hd])
  have pi951520 : primeCount 951520 = 75023 := by
    have hd : countDiff 950496 1024 = 80 := by decide +kernel
    exact (count_add 950496 1024 (by decide)).trans (by rw [pi950496,hd])
  have pi952544 : primeCount 952544 = 75093 := by
    have hd : countDiff 951520 1024 = 70 := by decide +kernel
    exact (count_add 951520 1024 (by decide)).trans (by rw [pi951520,hd])
  have pi953568 : primeCount 953568 = 75169 := by
    have hd : countDiff 952544 1024 = 76 := by decide +kernel
    exact (count_add 952544 1024 (by decide)).trans (by rw [pi952544,hd])
  have pi954547 : primeCount 954547 = 75237 := by
    have hd : countDiff 953568 979 = 68 := by decide +kernel
    exact (count_add 953568 979 (by decide)).trans (by rw [pi953568,hd])
  have pi955571 : primeCount 955571 = 75311 := by
    have hd : countDiff 954547 1024 = 74 := by decide +kernel
    exact (count_add 954547 1024 (by decide)).trans (by rw [pi954547,hd])
  have pi956595 : primeCount 956595 = 75379 := by
    have hd : countDiff 955571 1024 = 68 := by decide +kernel
    exact (count_add 955571 1024 (by decide)).trans (by rw [pi955571,hd])
  have pi957619 : primeCount 957619 = 75447 := by
    have hd : countDiff 956595 1024 = 68 := by decide +kernel
    exact (count_add 956595 1024 (by decide)).trans (by rw [pi956595,hd])
  have pi958643 : primeCount 958643 = 75522 := by
    have hd : countDiff 957619 1024 = 75 := by decide +kernel
    exact (count_add 957619 1024 (by decide)).trans (by rw [pi957619,hd])
  have pi959667 : primeCount 959667 = 75593 := by
    have hd : countDiff 958643 1024 = 71 := by decide +kernel
    exact (count_add 958643 1024 (by decide)).trans (by rw [pi958643,hd])
  have pi960606 : primeCount 960606 = 75660 := by
    have hd : countDiff 959667 939 = 67 := by decide +kernel
    exact (count_add 959667 939 (by decide)).trans (by rw [pi959667,hd])
  have pi961630 : primeCount 961630 = 75738 := by
    have hd : countDiff 960606 1024 = 78 := by decide +kernel
    exact (count_add 960606 1024 (by decide)).trans (by rw [pi960606,hd])
  have pi962654 : primeCount 962654 = 75819 := by
    have hd : countDiff 961630 1024 = 81 := by decide +kernel
    exact (count_add 961630 1024 (by decide)).trans (by rw [pi961630,hd])
  have pi963678 : primeCount 963678 = 75892 := by
    have hd : countDiff 962654 1024 = 73 := by decide +kernel
    exact (count_add 962654 1024 (by decide)).trans (by rw [pi962654,hd])
  have pi964702 : primeCount 964702 = 75970 := by
    have hd : countDiff 963678 1024 = 78 := by decide +kernel
    exact (count_add 963678 1024 (by decide)).trans (by rw [pi963678,hd])
  have pi965726 : primeCount 965726 = 76046 := by
    have hd : countDiff 964702 1024 = 76 := by decide +kernel
    exact (count_add 964702 1024 (by decide)).trans (by rw [pi964702,hd])
  have pi966461 : primeCount 966461 = 76099 := by
    have hd : countDiff 965726 735 = 53 := by decide +kernel
    exact (count_add 965726 735 (by decide)).trans (by rw [pi965726,hd])
  have pi967485 : primeCount 967485 = 76165 := by
    have hd : countDiff 966461 1024 = 66 := by decide +kernel
    exact (count_add 966461 1024 (by decide)).trans (by rw [pi966461,hd])
  have pi968509 : primeCount 968509 = 76245 := by
    have hd : countDiff 967485 1024 = 80 := by decide +kernel
    exact (count_add 967485 1024 (by decide)).trans (by rw [pi967485,hd])
  have pi969533 : primeCount 969533 = 76317 := by
    have hd : countDiff 968509 1024 = 72 := by decide +kernel
    exact (count_add 968509 1024 (by decide)).trans (by rw [pi968509,hd])
  have pi970557 : primeCount 970557 = 76389 := by
    have hd : countDiff 969533 1024 = 72 := by decide +kernel
    exact (count_add 969533 1024 (by decide)).trans (by rw [pi969533,hd])
  have pi971581 : primeCount 971581 = 76475 := by
    have hd : countDiff 970557 1024 = 86 := by decide +kernel
    exact (count_add 970557 1024 (by decide)).trans (by rw [pi970557,hd])
  have pi972538 : primeCount 972538 = 76548 := by
    have hd : countDiff 971581 957 = 73 := by decide +kernel
    exact (count_add 971581 957 (by decide)).trans (by rw [pi971581,hd])
  have pi973562 : primeCount 973562 = 76618 := by
    have hd : countDiff 972538 1024 = 70 := by decide +kernel
    exact (count_add 972538 1024 (by decide)).trans (by rw [pi972538,hd])
  have pi974586 : primeCount 974586 = 76691 := by
    have hd : countDiff 973562 1024 = 73 := by decide +kernel
    exact (count_add 973562 1024 (by decide)).trans (by rw [pi973562,hd])
  have pi975610 : primeCount 975610 = 76768 := by
    have hd : countDiff 974586 1024 = 77 := by decide +kernel
    exact (count_add 974586 1024 (by decide)).trans (by rw [pi974586,hd])
  have pi976634 : primeCount 976634 = 76841 := by
    have hd : countDiff 975610 1024 = 73 := by decide +kernel
    exact (count_add 975610 1024 (by decide)).trans (by rw [pi975610,hd])
  have pi977658 : primeCount 977658 = 76903 := by
    have hd : countDiff 976634 1024 = 62 := by decide +kernel
    exact (count_add 976634 1024 (by decide)).trans (by rw [pi976634,hd])
  have pi978682 : primeCount 978682 = 76979 := by
    have hd : countDiff 977658 1024 = 76 := by decide +kernel
    exact (count_add 977658 1024 (by decide)).trans (by rw [pi977658,hd])
  have pi978757 : primeCount 978757 = 76986 := by
    have hd : countDiff 978682 75 = 7 := by decide +kernel
    exact (count_add 978682 75 (by decide)).trans (by rw [pi978682,hd])
  have pi979781 : primeCount 979781 = 77054 := by
    have hd : countDiff 978757 1024 = 68 := by decide +kernel
    exact (count_add 978757 1024 (by decide)).trans (by rw [pi978757,hd])
  have pi980805 : primeCount 980805 = 77121 := by
    have hd : countDiff 979781 1024 = 67 := by decide +kernel
    exact (count_add 979781 1024 (by decide)).trans (by rw [pi979781,hd])
  have pi981829 : primeCount 981829 = 77199 := by
    have hd : countDiff 980805 1024 = 78 := by decide +kernel
    exact (count_add 980805 1024 (by decide)).trans (by rw [pi980805,hd])
  have pi982853 : primeCount 982853 = 77270 := by
    have hd : countDiff 981829 1024 = 71 := by decide +kernel
    exact (count_add 981829 1024 (by decide)).trans (by rw [pi981829,hd])
  have pi983877 : primeCount 983877 = 77342 := by
    have hd : countDiff 982853 1024 = 72 := by decide +kernel
    exact (count_add 982853 1024 (by decide)).trans (by rw [pi982853,hd])
  have pi984827 : primeCount 984827 = 77407 := by
    have hd : countDiff 983877 950 = 65 := by decide +kernel
    exact (count_add 983877 950 (by decide)).trans (by rw [pi983877,hd])
  have pi985851 : primeCount 985851 = 77481 := by
    have hd : countDiff 984827 1024 = 74 := by decide +kernel
    exact (count_add 984827 1024 (by decide)).trans (by rw [pi984827,hd])
  have pi986875 : primeCount 986875 = 77561 := by
    have hd : countDiff 985851 1024 = 80 := by decide +kernel
    exact (count_add 985851 1024 (by decide)).trans (by rw [pi985851,hd])
  have pi987899 : primeCount 987899 = 77625 := by
    have hd : countDiff 986875 1024 = 64 := by decide +kernel
    exact (count_add 986875 1024 (by decide)).trans (by rw [pi986875,hd])
  have pi988923 : primeCount 988923 = 77701 := by
    have hd : countDiff 987899 1024 = 76 := by decide +kernel
    exact (count_add 987899 1024 (by decide)).trans (by rw [pi987899,hd])
  have pi989947 : primeCount 989947 = 77771 := by
    have hd : countDiff 988923 1024 = 70 := by decide +kernel
    exact (count_add 988923 1024 (by decide)).trans (by rw [pi988923,hd])
  have pi990665 : primeCount 990665 = 77826 := by
    have hd : countDiff 989947 718 = 55 := by decide +kernel
    exact (count_add 989947 718 (by decide)).trans (by rw [pi989947,hd])
  have pi991689 : primeCount 991689 = 77899 := by
    have hd : countDiff 990665 1024 = 73 := by decide +kernel
    exact (count_add 990665 1024 (by decide)).trans (by rw [pi990665,hd])
  have pi992713 : primeCount 992713 = 77973 := by
    have hd : countDiff 991689 1024 = 74 := by decide +kernel
    exact (count_add 991689 1024 (by decide)).trans (by rw [pi991689,hd])
  have pi993737 : primeCount 993737 = 78040 := by
    have hd : countDiff 992713 1024 = 67 := by decide +kernel
    exact (count_add 992713 1024 (by decide)).trans (by rw [pi992713,hd])
  have pi994761 : primeCount 994761 = 78118 := by
    have hd : countDiff 993737 1024 = 78 := by decide +kernel
    exact (count_add 993737 1024 (by decide)).trans (by rw [pi993737,hd])
  have pi995785 : primeCount 995785 = 78193 := by
    have hd : countDiff 994761 1024 = 75 := by decide +kernel
    exact (count_add 994761 1024 (by decide)).trans (by rw [pi994761,hd])
  have pi996477 : primeCount 996477 = 78241 := by
    have hd : countDiff 995785 692 = 48 := by decide +kernel
    exact (count_add 995785 692 (by decide)).trans (by rw [pi995785,hd])
  have pi997501 : primeCount 997501 = 78321 := by
    have hd : countDiff 996477 1024 = 80 := by decide +kernel
    exact (count_add 996477 1024 (by decide)).trans (by rw [pi996477,hd])
  have pi998525 : primeCount 998525 = 78395 := by
    have hd : countDiff 997501 1024 = 74 := by decide +kernel
    exact (count_add 997501 1024 (by decide)).trans (by rw [pi997501,hd])
  have pi999549 : primeCount 999549 = 78469 := by
    have hd : countDiff 998525 1024 = 74 := by decide +kernel
    exact (count_add 998525 1024 (by decide)).trans (by rw [pi998525,hd])
  have pi1000000 : primeCount 1000000 = 78498 := by
    have hd : countDiff 999549 451 = 29 := by decide +kernel
    exact (count_add 999549 451 (by decide)).trans (by rw [pi999549,hd])
  have n870057 : Cert 870057 4427222 4427225 136763 := certify 870057 136763140010000000000000 136763140100000000000000 26156654270000000000000 26156654370000000000000 4427222 4427225 136763 (by decide +kernel)
  have n875966 : Cert 875966 4454867 4454870 136830 := certify 875966 136830825520000000000000 136830825610000000000000 26161602150000000000000 26161602250000000000000 4454867 4454870 136830 (by decide +kernel)
  have n881809 : Cert 881809 4482190 4482193 136897 := certify 881809 136897307540000000000000 136897307630000000000000 26166459670000000000000 26166459770000000000000 4482190 4482193 136897 (by decide +kernel)
  have n887793 : Cert 887793 4510158 4510161 136964 := certify 887793 136964938820000000000000 136964938910000000000000 26171398750000000000000 26171398840000000000000 4510158 4510161 136964 (by decide +kernel)
  have n893793 : Cert 893793 4538188 4538191 137032 := certify 893793 137032294790000000000000 137032294880000000000000 26176315290000000000000 26176315390000000000000 4538188 4538191 137032 (by decide +kernel)
  have n899755 : Cert 899755 4566026 4566029 137098 := certify 899755 137098777790000000000000 137098777880000000000000 26181165740000000000000 26181165840000000000000 4566026 4566029 137098 (by decide +kernel)
  have n905665 : Cert 905665 4593609 4593612 137164 := certify 905665 137164247550000000000000 137164247640000000000000 26185939970000000000000 26185940070000000000000 4593609 4593612 137164 (by decide +kernel)
  have n911509 : Cert 911509 4620870 4620873 137228 := certify 911509 137228567420000000000000 137228567510000000000000 26190628130000000000000 26190628230000000000000 4620870 4620873 137228 (by decide +kernel)
  have n917712 : Cert 917712 4649792 4649795 137296 := certify 917712 137296388900000000000000 137296388990000000000000 26195569140000000000000 26195569240000000000000 4649792 4649795 137296 (by decide +kernel)
  have n923659 : Cert 923659 4677507 4677510 137360 := certify 923659 137360982300000000000000 137360982390000000000000 26200272700000000000000 26200272800000000000000 4677507 4677510 137360 (by decide +kernel)
  have n929758 : Cert 929758 4705917 4705920 137426 := certify 929758 137426796120000000000000 137426796210000000000000 26205062860000000000000 26205062960000000000000 4705917 4705920 137426 (by decide +kernel)
  have n936012 : Cert 936012 4735035 4735038 137493 := certify 936012 137493835710000000000000 137493835800000000000000 26209939870000000000000 26209939970000000000000 4735035 4735038 137493 (by decide +kernel)
  have n942201 : Cert 942201 4763836 4763839 137559 := certify 942201 137559739020000000000000 137559739110000000000000 26214731910000000000000 26214732010000000000000 4763836 4763839 137559 (by decide +kernel)
  have n948448 : Cert 948448 4792894 4792897 137625 := certify 948448 137625822390000000000000 137625822480000000000000 26219534730000000000000 26219534830000000000000 4792894 4792897 137625 (by decide +kernel)
  have n954547 : Cert 954547 4821249 4821252 137689 := certify 954547 137689921570000000000000 137689921660000000000000 26224191140000000000000 26224191240000000000000 4821249 4821252 137689 (by decide +kernel)
  have n960606 : Cert 960606 4849406 4849409 137753 := certify 960606 137753196100000000000000 137753196190000000000000 26228785520000000000000 26228785620000000000000 4849406 4849409 137753 (by decide +kernel)
  have n966461 : Cert 966461 4876602 4876605 137813 := certify 966461 137813962210000000000000 137813962300000000000000 26233195780000000000000 26233195880000000000000 4876602 4876605 137813 (by decide +kernel)
  have n972538 : Cert 972538 4904817 4904820 137876 := certify 972538 137876644240000000000000 137876644330000000000000 26237743060000000000000 26237743150000000000000 4904817 4904820 137876 (by decide +kernel)
  have n978757 : Cert 978757 4933678 4933681 137940 := certify 978757 137940386740000000000000 137940386830000000000000 26242365140000000000000 26242365240000000000000 4933678 4933681 137940 (by decide +kernel)
  have n984827 : Cert 984827 4961834 4961837 138002 := certify 984827 138002212660000000000000 138002212750000000000000 26246846210000000000000 26246846310000000000000 4961834 4961837 138002 (by decide +kernel)
  have n990665 : Cert 990665 4988903 4988906 138061 := certify 990665 138061317090000000000000 138061317180000000000000 26251128160000000000000 26251128250000000000000 4988903 4988906 138061 (by decide +kernel)
  have n996477 : Cert 996477 5015839 5015842 138119 := certify 996477 138119813330000000000000 138119813420000000000000 26255364240000000000000 26255364330000000000000 5015839 5015842 138119 (by decide +kernel)
  have n1000000 : Cert 1000000 5032163 5032165 138155 := certify 1000000 138155105530000000000000 138155105620000000000000 26257919100000000000000 26257919190000000000000 5032163 5032165 138155 (by decide +kernel)
  have c870057 : Closed constant 870057 875966 := cell 870057 875966 4427222 4427225 136763 4454867 4454870 136830 69100 69525 32471 93276 n870057 n875966 pi870057 pi875966 (by decide)
  have c875966 : Closed constant 875966 881809 := cell 875966 881809 4454867 4454870 136830 4482190 4482193 136897 69525 69960 32597 93593 n875966 n881809 pi875966 pi881809 (by decide)
  have c881809 : Closed constant 881809 887793 := cell 881809 887793 4482190 4482193 136897 4510158 4510161 136964 69960 70396 32722 93904 n881809 n887793 pi881809 pi887793 (by decide)
  have c887793 : Closed constant 887793 893793 := cell 887793 893793 4510158 4510161 136964 4538188 4538191 137032 70396 70829 32849 94222 n887793 n893793 pi887793 pi893793 (by decide)
  have c893793 : Closed constant 893793 899755 := cell 893793 899755 4538188 4538191 137032 4566026 4566029 137098 70829 71258 32976 94540 n893793 n899755 pi893793 pi899755 (by decide)
  have c899755 : Closed constant 899755 905665 := cell 899755 905665 4566026 4566029 137098 4593609 4593612 137164 71258 71682 33102 94855 n899755 n905665 pi899755 pi905665 (by decide)
  have c905665 : Closed constant 905665 911509 := cell 905665 911509 4593609 4593612 137164 4620870 4620873 137228 71682 72132 33226 95166 n905665 n911509 pi905665 pi911509 (by decide)
  have c911509 : Closed constant 911509 917712 := cell 911509 917712 4620870 4620873 137228 4649792 4649795 137296 72132 72563 33349 95472 n911509 n917712 pi911509 pi917712 (by decide)
  have c917712 : Closed constant 917712 923659 := cell 917712 923659 4649792 4649795 137296 4677507 4677510 137360 72563 73005 33479 95797 n917712 n923659 pi917712 pi923659 (by decide)
  have c923659 : Closed constant 923659 929758 := cell 923659 929758 4677507 4677510 137360 4705917 4705920 137426 73005 73458 33603 96107 n923659 n929758 pi923659 pi929758 (by decide)
  have c929758 : Closed constant 929758 936012 := cell 929758 936012 4705917 4705920 137426 4735035 4735038 137493 73458 73906 33729 96423 n929758 n936012 pi929758 pi936012 (by decide)
  have c936012 : Closed constant 936012 942201 := cell 936012 942201 4735035 4735038 137493 4763836 4763839 137559 73906 74358 33859 96747 n936012 n942201 pi936012 pi942201 (by decide)
  have c942201 : Closed constant 942201 948448 := cell 942201 948448 4763836 4763839 137559 4792894 4792897 137625 74358 74799 33988 97067 n942201 n948448 pi942201 pi948448 (by decide)
  have c948448 : Closed constant 948448 954547 := cell 948448 954547 4792894 4792897 137625 4821249 4821252 137689 74799 75237 34116 97388 n948448 n954547 pi948448 pi954547 (by decide)
  have c954547 : Closed constant 954547 960606 := cell 954547 960606 4821249 4821252 137689 4849406 4849409 137753 75237 75660 34242 97700 n954547 n960606 pi954547 pi960606 (by decide)
  have c960606 : Closed constant 960606 966461 := cell 960606 966461 4849406 4849409 137753 4876602 4876605 137813 75660 76099 34366 98010 n960606 n966461 pi960606 pi966461 (by decide)
  have c966461 : Closed constant 966461 972538 := cell 966461 972538 4876602 4876605 137813 4904817 4904820 137876 76099 76548 34486 98308 n966461 n972538 pi966461 pi972538 (by decide)
  have c972538 : Closed constant 972538 978757 := cell 972538 978757 4904817 4904820 137876 4933678 4933681 137940 76548 76986 34610 98617 n972538 n978757 pi972538 pi978757 (by decide)
  have c978757 : Closed constant 978757 984827 := cell 978757 984827 4933678 4933681 137940 4961834 4961837 138002 76986 77407 34737 98932 n978757 n984827 pi978757 pi984827 (by decide)
  have c984827 : Closed constant 984827 990665 := cell 984827 990665 4961834 4961837 138002 4988903 4988906 138061 77407 77826 34860 99238 n984827 n990665 pi984827 pi990665 (by decide)
  have c990665 : Closed constant 990665 996477 := cell 990665 996477 4988903 4988906 138061 5015839 5015842 138119 77826 78241 34978 99532 n990665 n996477 pi990665 pi996477 (by decide)
  have c996477 : Closed constant 996477 1000000 := cell 996477 1000000 5015839 5015842 138119 5032163 5032165 138155 78241 78498 35095 99823 n996477 n1000000 pi996477 pi1000000 (by decide)
  exact ⟨pi1000000,(SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join c870057 c875966) (SchoenfeldBridge.join c881809 c887793)) (SchoenfeldBridge.join (SchoenfeldBridge.join c893793 c899755) (SchoenfeldBridge.join c905665 c911509))) (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join c917712 c923659) (SchoenfeldBridge.join c929758 c936012)) (SchoenfeldBridge.join (SchoenfeldBridge.join c942201 c948448) (SchoenfeldBridge.join c954547 c960606)))) (SchoenfeldBridge.join (SchoenfeldBridge.join (SchoenfeldBridge.join c966461 c972538) (SchoenfeldBridge.join c978757 c984827)) (SchoenfeldBridge.join c990665 c996477)))⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem all : Closed constant 2657 1000000 := ((chain (chain (chain (chain (chain step2657 step3621) (chain step5690 step9205)) (chain (chain step15262 step25127) (chain step40005 step61910))) (chain (chain (chain step91820 step132528) (chain step185476 step253279)) (chain (chain step335443 step436983) (chain step559795 step702508)))) step870057) initial).2
end SchoenAssemble
theorem Conjectures.Cuts.Task7f3fe2c417717f9f2f0128ed : (have x1 : ℝ := Real.eulerMascheroniConstant + Real.log (Real.log (2 : ℝ)) + ∑' (x1 : ℕ), Real.log (2 : ℝ) ^ (x1 + (1 : ℕ)) / (↑(x1 + (1 : ℕ)) * ↑(x1 + (1 : ℕ)).factorial); ∀ (x2 : ℝ), (2657 : ℝ) ≤ x2 → x2 ≤ (10 : ℝ) ^ (6 : ℕ) → |↑(Finset.filter Nat.Prime (Finset.range (⌊x2⌋₊ + (1 : ℕ)))).card - ((∫ (x5 : ℝ) in (2 : ℝ)..x2, (1 : ℝ) / Real.log x5) + x1)| ≤ √x2 * Real.log x2 / ((8 : ℝ) * Real.pi)) := by
  dsimp only; intro x hx hm
  exact SchoenAssemble.all x (by exact_mod_cast hx) (by norm_num at hm ⊢; exact hm)

