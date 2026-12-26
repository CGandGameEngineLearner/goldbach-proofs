import Conjectures.Goldbach.Ogp06ModelSquare.ZGroup018

-- PrimeAbel
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Sound
open Bins

variable {ι : Type*} {r R : ℕ} {L Y z y E : ℝ} {s : Finset ι} {A : ι → Sound} {v : ι → ℝ}

def harmonicSum (a : Sound) (P : Finset ℕ) := ∑ p ∈ P, a.val p / p

def cutPrime (z : ℝ) (a : Sound) (p : ℕ) :=
  if ⌊z⌋₊ < p ∧ p.Prime then (measure p:ℂ) * a.val p else 0

lemma cutPrime_eq (z : ℝ) (a : Sound) (m : ℕ) :
    ∑ p ∈ Ioc 0 m, cutPrime z a p = logKernel a (band z m) := by
  rw [logKernel,band,Nat.floor_natCast]
  unfold cutPrime
  rw [← sum_filter]
  congr 1
  ext p
  simp only [mem_filter,mem_Ioc]
  exact ⟨fun h => ⟨⟨h.2.1,h.1.2⟩,h.2.2⟩,
    fun h => ⟨⟨Nat.zero_lt_of_lt h.1.1,h.1.2⟩,h.1.1,h.2⟩⟩

lemma insert_log (z y : ℝ) (a : Sound) :
    harmonicSum a (band z y) =
      ∑ p ∈ Ioc ⌊z⌋₊ ⌊y⌋₊, (Real.log p)⁻¹ • cutPrime z a p := by
  rw [harmonicSum,band,sum_filter]
  refine sum_congr rfl fun p hp => ?_
  by_cases ht : p.Prime
  · rw [ite_eq_left ht,cutPrime,ite_eq_left ⟨(mem_Ioc.mp hp).1,ht⟩,Complex.real_smul,
      measure,Complex.ofReal_inv,Complex.ofReal_div,Complex.ofReal_natCast]
    have hn := Complex.ofReal_ne_zero.2 (log_pos ht).ne'
    field_simp
  · simp [cutPrime,ht]

lemma harmonic_bound {a : Sound} {B : ℝ} (hz : 1 < z) (hb : 0 ≤ B)
    (h : ∀ x : ℝ, z ≤ x → x ≤ y → ‖logKernel a (band z x)‖ ≤ B) :
    ‖a.harmonicSum (band z y)‖ ≤ 2 / Real.log z * B := by
  have hl := Real.log_pos hz
  by_cases hy : ⌊z⌋₊ < ⌊y⌋₊
  swap
  · rw [insert_log,Ioc_eq_empty_of_le (le_of_not_gt hy),sum_empty,norm_zero];positivity
  have hy1 := (Nat.floor_pos.mp (Nat.zero_lt_of_lt hy))
  have hf (i : ℕ) (hi : i ≤ ⌊y⌋₊) : ‖∑ p ∈ Ioc 0 i, cutPrime z a p‖ ≤ B := by
    rw [cutPrime_eq]
    by_cases h1 : ⌊z⌋₊ < i
    · exact h i ((Nat.floor_lt (zero_le_one.trans hz.le)).mp h1).le
        ((Nat.le_floor_iff (zero_le_one.trans hy1)).mp hi)
    rw [logKernel,band,Nat.floor_natCast,Ioc_eq_empty_of_le (le_of_not_gt h1)]
    simpa using hb
  have h1 {p : ℕ} (h : ⌊z⌋₊ < p) : Real.log z ≤ Real.log p :=
    Real.log_le_log (zero_lt_one.trans hz)
      ((Nat.floor_lt (zero_le_one.trans hz.le)).mp h).le
  have hw (i) (_ : i ∈ Ioc ⌊z⌋₊ ⌊y⌋₊) : 0 ≤ (Real.log i)⁻¹ :=
    inv_nonneg.mpr (Real.log_natCast_nonneg _)
  have hm (i) (hi : i ∈ Ioc ⌊z⌋₊ (⌊y⌋₊-1)) :
      (Real.log (i+1:ℕ))⁻¹ ≤ (Real.log i)⁻¹ := by
    have hp := (mem_Ioc.mp hi).1
    apply inv_anti₀ (hl.trans_le (h1 hp))
    exact Real.log_le_log (Nat.cast_pos.mpr (Nat.zero_lt_of_lt hp)) (by simp)
  rw [insert_log]
  refine (abel_down _ _ (show cutPrime z a 0 = 0 by simp [cutPrime]) hy hf hw hm).trans ?_
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (inv_anti₀ hl (h1 (Nat.lt_succ_self _))) (by norm_num)) hb
end Sound

end DM
end

-- Overtone
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Sound
open Bins

variable {ι : Type*} {r R : ℕ} {L Y z y E : ℝ} {s : Finset ι} {A : ι → Sound} {v : ι → ℝ}

lemma allows.nonneg (he : allows Y E z) : 0 ≤ E :=
  nonneg_of_mul_nonneg_left ((mul_nonneg
    (add_nonneg (zero_le_one.trans Twist.cost_pos) zero_le_one)
    (sq_nonneg _)).trans he.2) (Real.sqrt_pos.2 (zero_lt_one.trans_le he.1))

lemma Room.logerr (h : Room Y L z y r R)
    (he : allows Y E z) (he' : E*(2+Real.log (y/z)) ≤ 1/R)
    {x : ℝ} (hz : z ≤ x) (hy : x ≤ y) : E*(2+Real.log (x/z)) ≤ 1 := by
  have h1 : 0 < z := zero_lt_one.trans_le he.1
  have h2 := h1.trans_le hz
  refine le_trans ?_ (he'.trans (one_div_le_one_div_of_le zero_lt_one
    (show 1 ≤ (R:ℝ) by exact_mod_cast h.pos) |>.trans_eq one_div_one))
  exact mul_le_mul_of_nonneg_left (add_le_add_right (Real.log_le_log (by positivity)
    (div_le_div_of_nonneg_right hy h1.le)) _) he.nonneg

def tone (a : Sound) (n : ℕ) : Sound := ⟨a.q,a.pos,a.ch ^ n,n*a.t⟩

lemma tone_val (a : Sound) {n : ℕ} (hn : 0 < n) (p : ℕ) :
    (a.tone n).val p = a.val p ^ n := by
  change (a.ch^n) (p:ZMod a.q) * ph (n*a.t*Real.log p) = _
  rw [MulChar.pow_apply' _ hn.ne',val,mul_pow,mul_assoc]
  congr 1
  unfold ph
  rw [Complex.ofReal_mul,Complex.ofReal_natCast,mul_assoc,Complex.exp_nat_mul]

lemma Room.overtone (h : Room Y L z y r R) (hz : 1 < z) {a : Sound}
    (ha : (a.q:ℝ) ≤ Y) (hm : 1 ≤ |a.t|) (ht : |a.t| ≤ 10*Y)
    {n : ℕ} (hn : 1 ≤ n) (hn' : n ≤ 5) :
    ‖(a.tone n).harmonicSum (band z y)‖ ≤ 6/Real.log z := by
  have ht' : |(a.tone n).t| = (n:ℝ) * |a.t| := by
    change |(n:ℝ)*a.t| = _
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  have hu : 1 ≤ |(a.tone n).t| := le_trans (b := (n:ℝ)* |a.t|) (
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast hn) hm) ht'.ge
  have hq : (a.tone n).qualified Y := by
    refine ⟨h.Y_big,ha,?_⟩
    rw [ht']
    have h5 : (n:ℝ) ≤ 5 := by exact_mod_cast hn'
    nlinarith [h.Y_big,abs_nonneg a.t]
  refine (harmonic_bound hz (by norm_num : (0:ℝ) ≤ 3) ?_).trans_eq (by ring)
  intro x hx hx'
  obtain ⟨E,he,he'⟩ := h.acc
  refine (logKernel_far hq he hx (hx'.trans h.stop)
    (abs_pos.mp (zero_lt_one.trans_le hu))).trans ?_
  linarith [h.logerr he he' hx hx',div_le_self (by norm_num : (0:ℝ) ≤ 2) hu]
end Sound

end DM
end

-- RealPart
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Sound
open Bins

variable {ι : Type*} {r R : ℕ} {L Y z y E : ℝ} {s : Finset ι} {A : ι → Sound} {v : ι → ℝ}

def pop (P : Finset ℕ) (F : ℕ → ℝ) := ∑ p ∈ P, F p / p

def ray (a : Sound) (n p : ℕ) := ((a.val p)^n).re / p

lemma price (P : Finset ℕ) (F : ℕ → ℝ) (a : Sound)
    (hu : ∀ p ∈ P, ‖a.val p‖ = 1) (hf : ∀ p ∈ P, 0 ≤ F p ∧ F p ≤ 4) :
    210*(poly P F a).re ≤ 174*pop P F + 24*invs P +
      8 * (5*(∑ p ∈ P, ray a 1 p)+4*(∑ p ∈ P, ray a 2 p)+
         3*(∑ p ∈ P, ray a 3 p)+2*(∑ p ∈ P, ray a 4 p)+(∑ p ∈ P, ray a 5 p)) := by
  rw [poly,Complex.re_sum,pop,invs]
  simp only [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  have h := div_le_div_of_nonneg_right (Sixth.point _ (hu p hp) (hf p hp).1 (hf p hp).2)
    (Nat.cast_nonneg (α := ℝ) p)
  simp only [Complex.div_natCast_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,ray,pow_one]
  simp only [div_eq_mul_inv] at h ⊢
  linear_combination h

lemma Room.ray (h : Room Y L z y r R) (hz : 1 < z) {a : Sound}
    (ha : (a.q:ℝ) ≤ Y) (hm : 1 ≤ |a.t|) (ht : |a.t| ≤ 10*Y)
    {n : ℕ} (hn : 1 ≤ n) (hn' : n ≤ 5) :
    ∑ p ∈ band z y, ray a n p ≤ 6/Real.log z := by
  refine le_trans ?_ ((Complex.re_le_norm _).trans (h.overtone hz ha hm ht hn hn'))
  simp only [harmonicSum,Complex.re_sum,Complex.div_natCast_re,Sound.ray,tone_val a hn,le_refl]

lemma Room.price (h : Room Y L z y r R) (hz : 1 < z) {a : Sound}
    (ha : a.q ≤ r) (hm : 1 ≤ |a.t|) (ht : |a.t| ≤ 10*Y)
    (F : ℕ → ℝ) (hf : ∀ p ∈ band z y, 0 ≤ F p ∧ F p ≤ 4) :
    210*(poly (band z y) F a).re ≤ 174*pop (band z y) F + 24*invs (band z y) +
      720/Real.log z := by
  have hu (p) (hp : p ∈ band z y) : ‖a.val p‖ = 1 := by
    have h0 := zero_le_one.trans hz.le
    have hr : r < p := Nat.cast_lt.mp (h.test.trans_lt
      ((mem_band h0 (h0.trans h.order)).mp hp).1.1)
    have hh := band_prime hp
    exact a.unit (((rough_prime hh).2 hr).cop hh.pos a.pos ha)
  have hh {n : ℕ} := h.ray (n := n) hz ((Nat.cast_le.mpr ha).trans (h.test.trans
    (h.order.trans h.stop))) hm ht
  refine (Sound.price _ F a hu hf).trans ?_
  apply add_le_add_right
  rw [div_eq_mul_inv]
  have he (n) (h1 : 1 ≤ n) (h5 : n ≤ 5) := hh h1 h5
  simp only [div_eq_mul_inv] at he
  linarith only [he 1 (by decide) (by decide),he 2 (by decide) (by decide),
    he 3 (by decide) (by decide),he 4 (by decide) (by decide),
    he 5 (by decide) (by decide)]
end Sound

end DM
end

-- Euler
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Sound
open Bins

variable {ι : Type*} {r R : ℕ} {L Y z y E : ℝ} {s : Finset ι} {A : ι → Sound} {v : ι → ℝ}

lemma norm_one_add (w : ℂ) : ‖1+w‖ ≤ Real.exp (w.re + ‖w‖^2/2) := by
  have hh := Real.add_one_le_exp (2*(w.re+‖w‖^2/2))
  rw [two_mul,Real.exp_add,← sq] at hh
  apply le_of_sq_le_sq _ (Real.exp_pos _).le
  rw [Complex.sq_norm,Complex.normSq_add,Complex.normSq_one,one_mul,Complex.conj_re]
  rw [Complex.normSq_eq_norm_sq]
  linarith

def product (P : Finset ℕ) (F : ℕ → ℝ) (a : Sound) :=
  ∏ p ∈ P, (1 + (F p : ℂ) * a.val p / p)

lemma product_bound (a : Sound) (hz : 1 < z) (F : ℕ → ℝ)
    (hf : ∀ p ∈ band z y, 0 ≤ F p ∧ F p ≤ 4) :
    ‖product (band z y) F a‖ ≤
      Real.exp ((poly (band z y) F a).re + 8*invs (band z y)/z) := by
  rw [product,norm_prod,poly,Complex.re_sum,invs,mul_sum,sum_div,← sum_add_distrib,Real.exp_sum]
  apply prod_le_prod₀ (fun _ _ => norm_nonneg _)
  intro p hp
  refine (norm_one_add _).trans (Real.exp_le_exp.mpr (add_le_add_right ?_ _))
  rw [norm_div,norm_mul,Complex.norm_real,Real.norm_of_nonneg (hf p hp).1,Complex.norm_natCast]
  have h1 := zero_lt_one.trans hz
  have h2 := (Nat.floor_lt h1.le).mp (mem_Ioc.mp (mem_filter.mp hp).1).1
  have h3 := h1.trans h2
  have hl : F p * ‖a.val p‖ ≤ 4 :=
    (mul_le_of_le_one_right (hf p hp).1 (a.bound _)).trans (hf p hp).2
  calc
    _ ≤ (4 / (p:ℝ))^2 / 2 := by
      have hn := (hf p hp).1
      gcongr
    _ = 8*(1/(p:ℝ))/p := by ring
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) h1 h2.le

lemma Room.product (h : Room Y L z y r R) (hz : 1 < z) {a : Sound}
    (ha : a.q ≤ r) (hm : 1 ≤ |a.t|) (ht : |a.t| ≤ 10*Y)
    (F : ℕ → ℝ) (hf : ∀ p ∈ band z y, 0 ≤ F p ∧ F p ≤ 4) :
    ‖Sound.product (band z y) F a‖ ≤
      Real.exp ((174*pop (band z y) F + 24*invs (band z y) + 720/Real.log z)/210 +
        8*invs (band z y)/z) := by
  apply (product_bound a hz F hf).trans
  rw [Real.exp_le_exp]
  exact add_le_add_left ((le_div_iff₀' (by norm_num : (0:ℝ) < 210)).mpr
    (h.price hz ha hm ht F hf)) _
end Sound

end DM
end

-- Osc
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Window
open intervalIntegral

variable {D x y a b u t δ : ℝ} {P i j : ℕ} {f : ℝ → ℂ}

def freq (D : ℝ) (i j : ℕ) := 2*π*((i:ℝ)-j)/D
def coeff (D a b : ℝ) (f : ℝ → ℂ) (u : ℝ) :=
  (∫ y in a..b, f y * ph (-u*y))/(D:ℂ)

lemma ph_cont : Continuous ph := by unfold ph;fun_prop

lemma ph_int (n : ℤ) : ph (2*π*(n:ℝ)) = 1 := by
  rw [ph,Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_ofNat,
    Complex.ofReal_intCast,← Complex.exp_int_mul_two_pi_mul_I n]
  congr 1;ring

lemma ph_log (t : ℝ) (n : ℕ) (hn : 0 < n) :
    ph (t*Real.log n) = (n:ℂ)^((t:ℂ)*Complex.I) := by
  have he := BWA.FrontierTwist.phase_eq_cpow (-t) hn
  simpa only [BWA.FrontierTwist.phase,neg_neg,ph,Complex.ofReal_neg] using he

lemma interval (ht : t ≠ 0) (a b : ℝ) :
    (∫ y in a..b, ph (t*y)) = (ph (t*b)-ph (t*a))/(t*Complex.I) := by
  have hn : (t:ℂ)*Complex.I ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr ht) Complex.I_ne_zero
  have he (y : ℝ) : ph (t*y) = Complex.exp (t*Complex.I*y) := by
    rw [ph,Complex.ofReal_mul];congr 1;ring
  simp_rw [he]
  exact integral_exp_mul_complex hn

lemma coeff_one (hD : 0 < D) (a : ℝ) (i j : ℕ) :
    coeff D a (a+D) (fun _ => 1) (freq D i j) = if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst i
    simp [coeff,freq,ph,intervalIntegral.integral_const,Complex.real_smul,hD.ne']
  have h : (i:ℝ)-j ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hij)
  have hu : -freq D i j ≠ 0 :=
    neg_ne_zero.mpr (div_ne_zero (mul_ne_zero (by positivity) h) hD.ne')
  have hv : ph (-freq D i j * D) = 1 := by
    rw [show -freq D i j * D = 2*π*(((j:ℤ)-i:ℤ):ℝ) by
      unfold freq;push_cast;field_simp;ring]
    exact ph_int _
  simp only [coeff,one_mul,ite_eq_right hij]
  rw [interval hu,mul_add,ph_add,hv,mul_one,sub_self,zero_div,zero_div]

lemma coeff_norm (hD : 0 < D) (hab : a ≤ b) (u : ℝ)
    {C : ℝ} (hf : ∀ x ∈ Set.Icc a b, ‖f x‖ ≤ C) :
    ‖coeff D a b f u‖ ≤ C * (b-a) / D := by
  rw [coeff,norm_div,Complex.norm_real,Real.norm_of_nonneg hD.le]
  apply div_le_div_of_nonneg_right _ hD.le
  have h (x : ℝ) (hx : x ∈ Set.uIoc a b) : ‖f x * ph (-u*x)‖ ≤ C := by
    rw [Set.uIoc_of_le hab] at hx
    rw [norm_mul,ph_norm,mul_one]
    exact hf x ⟨hx.1.le,hx.2⟩
  rw [← abs_of_nonneg (sub_nonneg.mpr hab)]
  exact intervalIntegral.norm_integral_le_of_norm_le_const h
end Window

end DM
end

-- Window
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Window
open intervalIntegral

variable {D x y a b u t δ : ℝ} {P i j : ℕ} {f : ℝ → ℂ}

def kern (P : ℕ) (D x y : ℝ) : ℝ := P * fejer P ((x-y)/D) / D
def approx (P : ℕ) (D a b : ℝ) (f : ℝ → ℂ) (x : ℝ) :=
  ∫ y in a..b, f y * (kern P D x y:ℂ)
def cut (P : ℕ) (D a b x : ℝ) := ∫ y in a..b, kern P D x y

lemma kern_cont (P : ℕ) (D x : ℝ) : Continuous (kern P D x) := by
  unfold kern fejer dirichlet expi ph
  fun_prop

lemma kern_nn (P : ℕ) (hD : 0 < D) (x y : ℝ) : 0 ≤ kern P D x y :=
  div_nonneg (mul_nonneg (Nat.cast_nonneg _) (fejer_nn _ _)) hD.le

lemma cut_eq (P : ℕ) (D a b x : ℝ) :
    (cut P D a b x:ℂ) = approx P D a b (fun _ => 1) x := by
  simp only [cut,approx,one_mul,intervalIntegral.integral_ofReal]

lemma kern_eq (hp : 0 < P) (D x y : ℝ) :
    (kern P D x y:ℂ) = (∑ i ∈ range P, ∑ j ∈ range P,
      ph (-freq D i j*y)*ph (freq D i j*x))/(D:ℂ)/P := by
  rw [kern,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_natCast,fejer_expand]
  rw [show ∑ i ∈ range P, ∑ j ∈ range P, expi (((i:ℝ)-j)*((x-y)/D)) =
      ∑ i ∈ range P, ∑ j ∈ range P, ph (-freq D i j*y)*ph (freq D i j*x) by
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [expi,← ph_add,freq];congr 1;ring]
  have hn : (P:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [div_right_comm _ (D:ℂ) (P:ℂ)]
  congr 1
  field_simp
  simp only [mul_comm]

lemma expand (hp : 0 < P) (D a b x : ℝ) (hf : Continuous f) :
    approx P D a b f x =
      (∑ i ∈ range P, ∑ j ∈ range P,
        coeff D a b f (freq D i j) * ph (freq D i j*x))/P := by
  let g (i j : ℕ) (y : ℝ) := f y * ph (-freq D i j*y) * ph (freq D i j*x)
  have hc (i j : ℕ) : Continuous (g i j) :=
    (hf.mul (ph_cont.comp (continuous_const.mul continuous_id))).mul continuous_const
  have he (y : ℝ) : f y * kern P D x y =
      (∑ i ∈ range P, ∑ j ∈ range P, g i j y)/(D:ℂ)/P := by
    rw [kern_eq hp,← mul_div_assoc,← mul_div_assoc]
    simp only [mul_sum,g,mul_assoc]
  rw [approx]
  simp_rw [he]
  rw [intervalIntegral.integral_div,intervalIntegral.integral_div,
    integral_finsetSum (fun i _ => (continuous_finsetSum _ fun j _ => hc i j).intervalIntegrable _ _),
    sum_div]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum (fun j _ => (hc i j).intervalIntegrable _ _),sum_div]
  refine sum_congr rfl fun j _ => ?_
  unfold g coeff
  rw [intervalIntegral.integral_mul_const,div_mul_eq_mul_div]
end Window

end DM
end

-- Period
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Window
open intervalIntegral

variable {D x y a b u t δ : ℝ} {P i j : ℕ} {f : ℝ → ℂ}

lemma coeff_short (hD : 0 < D) (hab : a ≤ b) (hl : b-a ≤ 1) (u : ℝ) :
    ‖coeff D a b (fun _ => 1) u‖ ≤ 3/D * Sound.cost u := by
  have he := coeff_norm (f := fun _ => (1:ℂ)) hD hab u (C := 1) (by simp)
  have hu : ‖coeff D a b (fun _ => 1) u‖ * |u| ≤ 2/D := by
    by_cases h : u = 0
    · rw [h,abs_zero,mul_zero];positivity
    simp only [coeff,one_mul]
    rw [interval (neg_ne_zero.mpr h),norm_div,norm_div,Complex.norm_real,Real.norm_of_nonneg hD.le,
      norm_mul,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,abs_neg,mul_one,div_right_comm,
      div_mul_cancel₀ _ (abs_ne_zero.mpr h)]
    exact div_le_div_of_nonneg_right ((norm_sub_le _ _).trans_eq
      (by rw [ph_norm,ph_norm];norm_num)) hD.le
  rw [Sound.cost,mul_one_div,le_div_iff₀ (by positivity),mul_add,mul_one]
  exact (add_le_add (he.trans (div_le_div_of_nonneg_right (by linarith : 1*(b-a) ≤ 1) hD.le))
    hu).trans_eq (by ring)

lemma mass (hp : 0 < P) (hD : 0 < D) (x a : ℝ) :
    cut P D a (a+D) x = 1 := by
  apply Complex.ofReal_injective
  rw [cut_eq,expand hp D a (a+D) x continuous_const]
  have he (i : ℕ) (hi : i ∈ range P) :
      ∑ j ∈ range P, coeff D a (a+D) (fun _ => 1) (freq D i j) *
        ph (freq D i j*x) = 1 := by
    simp_rw [coeff_one hD]
    simp [ite_mul,hi,freq,ph]
  rw [sum_congr rfl he,sum_const,card_range,nsmul_eq_mul,mul_one,
    div_self (by exact_mod_cast hp.ne'),Complex.ofReal_one]

lemma cut_nonneg (P : ℕ) (hD : 0 < D) (hab : a ≤ b) (x : ℝ) :
    0 ≤ cut P D a b x := integral_nonneg hab fun _ _ => kern_nn _ hD _ _

lemma cut_le (hp : 0 < P) (hD : 0 < D) (hab : a ≤ b) (hl : b ≤ a+D) (x : ℝ) :
    cut P D a b x ≤ 1 := by
  rw [← mass hp hD x a]
  exact integral_mono_interval le_rfl hab hl
    (Eventually.of_forall (fun y => kern_nn P hD x y))
    ((kern_cont P D x).intervalIntegrable _ _)

lemma periodic_gap (hδ : 0 < δ) (hy : δ ≤ |y|) (hy' : |y| ≤ 1-δ) :
    4*δ ≤ ‖expi y-1‖ := by
  rcases le_or_gt |y| (1/2) with he|he
  · exact (by linarith : 4*δ ≤ 4*|y|).trans (expi_gap_small he)
  rw [abs_le] at hy'
  rcases lt_abs.mp he with he|he
  · have h : |y-1| ≤ 1/2 := abs_le.mpr ⟨by linarith,by linarith⟩
    have e := expi_gap_small h
    rw [show expi (y-1) = expi y by rw [← expi_one (y-1),sub_add_cancel]] at e
    linarith [neg_le_abs (y-1)]
  · have h : |y+1| ≤ 1/2 := abs_le.mpr ⟨by linarith,by linarith⟩
    have e := expi_gap_small h
    rw [expi_one] at e
    linarith [le_abs_self (y+1)]
end Window

end DM
end

-- WindowError
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Window
open intervalIntegral

variable {D x y a b u t δ : ℝ} {P i j : ℕ} {f : ℝ → ℂ}

def tol (P : ℕ) (D δ : ℝ) := D^2/(δ^2*P)
lemma tol_nn (P : ℕ) (D δ : ℝ) : 0 ≤ tol P D δ := by unfold tol;positivity

lemma far (hp : 0 < P) (hD : 0 < D) (hd : 0 < δ)
    (h : δ ≤ |x-y|) (h' : |x-y| ≤ D-δ) :
    kern P D x y ≤ tol P D δ / D := by
  have hu : |(x-y)/D|=|x-y|/D := by rw [abs_div,abs_of_pos hD]
  have he := periodic_gap (by positivity : 0 < δ/D) (y := (x-y)/D)
    (by rw [hu];gcongr)
    (by rw [hu,le_sub_iff_add_le,← add_div,div_le_one hD];linarith)
  have hr := dirichlet_mul P ((x-y)/D)
  have hv : ‖dirichlet P ((x-y)/D)‖ ≤ 1/(δ/D) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left he (norm_nonneg (dirichlet P ((x-y)/D)))]
  unfold kern fejer tol
  refine div_le_div_of_nonneg_right ?_ hD.le
  calc
    _ ≤ (P:ℝ)*((1/(δ/D))^2/P^2) := by gcongr
    _ = _ := by field_simp

lemma small_cut (hp : 0 < P) (hD : 0 < D) (hd : 0 < δ) (hab : a ≤ b)
    (hu : b-a ≤ D) (he : ∀ y ∈ Set.Icc a b, δ ≤ |x-y| ∧ |x-y| ≤ D-δ) :
    cut P D a b x ≤ tol P D δ := by
  have ht (y) (hy : y ∈ Set.uIoc a b) : ‖kern P D x y‖ ≤ tol P D δ / D := by
    rw [Real.norm_of_nonneg (kern_nn _ hD _ _)]
    rw [Set.uIoc_of_le hab] at hy
    exact far hp hD hd (he y ⟨hy.1.le,hy.2⟩).1 (he y ⟨hy.1.le,hy.2⟩).2
  refine (le_trans (le_abs_self (cut P D a b x)) (intervalIntegral.norm_integral_le_of_norm_le_const ht)).trans ?_
  rw [abs_of_nonneg (sub_nonneg.mpr hab)]
  exact (mul_le_mul_of_nonneg_left hu (div_nonneg (tol_nn P D δ) hD.le)).trans_eq
    (div_mul_cancel₀ _ hD.ne')

lemma inside (hp : 0 < P) (hD : 0 < D) (hd : 0 < δ)
    (ha : 0 ≤ a) (hb : b ≤ D/2) (hx : a+δ ≤ x) (hy : x+δ ≤ b) :
    1-cut P D a b x ≤ 2*tol P D δ := by
  have h1 : x-D/2 ≤ a := by linarith
  have h2 : b ≤ x+D/2 := by linarith
  have hl := small_cut hp hD hd h1 (by linarith) (x := x) (by
    intro y h
    rw [abs_of_nonneg (by linarith [h.2] : 0 ≤ x-y)]
    constructor <;> linarith [h.1,h.2])
  have hr := small_cut hp hD hd h2 (by linarith) (x := x) (by
    intro y h
    rw [abs_of_nonpos (by linarith [h.1] : x-y ≤ 0)]
    constructor <;> linarith [h.1,h.2])
  have hj (u v w : ℝ) :
      cut P D u v x + cut P D v w x = cut P D u w x :=
    integral_add_adjacent_intervals ((kern_cont _ _ _).intervalIntegrable _ _)
      ((kern_cont _ _ _).intervalIntegrable _ _)
  have he := mass hp hD x (x-D/2)
  rw [show x-D/2+D=x+D/2 by ring] at he
  linarith only [hl,hr,hj (x-D/2) a b,hj (x-D/2) b (x+D/2),he]
end Window

end DM
end
