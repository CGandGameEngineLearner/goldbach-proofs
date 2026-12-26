import Conjectures.Goldbach.Ogp06ModelSquare.ZGroup015
import Conjectures.Goldbach.Ogp06ModelSquare.ZGroup016

-- Sound
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

def Rough (r n : ℕ) := ∀ p ∈ n.primeFactors, r < p

variable {n m r p q : ℕ}

lemma Rough.cop (h : Rough r n) (hn : 0 < n) (hq : 0 < q) (hs : q ≤ r) :
    n.Coprime q := by
  by_contra hu
  obtain ⟨p,hp,hd,he⟩ := Nat.Prime.not_coprime_iff_dvd.mp hu
  exact (h p (Nat.mem_primeFactors.mpr ⟨hp,hd,hn.ne'⟩)).not_ge
    ((Nat.le_of_dvd hq he).trans hs)

lemma rough_mul (r : ℕ) (hn : 0 < n) (hm : 0 < m) :
    Rough r (n*m) ↔ Rough r n ∧ Rough r m := by
  rw [Rough,Nat.primeFactors_mul hn.ne' hm.ne',Finset.forall_mem_union]
  rfl

lemma rough_prime (hp : p.Prime) : Rough r p ↔ r < p := by
  simp [Rough,Nat.Prime.primeFactors hp]

structure Sound where
  q : ℕ
  pos : 0 < q
  ch : DirichletCharacter ℂ q
  t : ℝ

namespace Sound

def val (a : Sound) (n : ℕ) := a.ch (n : ZMod a.q) * ph (a.t*Real.log n)

def base (t : ℝ) : Sound := ⟨1,one_pos,1,t⟩

def cross (a b : Sound) : Sound :=
  ⟨a.q*b.q,Nat.mul_pos a.pos b.pos,
    DirichletCharacter.changeLevel (dvd_mul_right _ _) a.ch *
    (DirichletCharacter.changeLevel (dvd_mul_left _ _) b.ch)⁻¹,a.t - b.t⟩

def shift (a : Sound) (u : ℝ) : Sound := { a with t := a.t+u }

lemma bound (a : Sound) (n : ℕ) : ‖a.val n‖ ≤ 1 := by
  rw [val,norm_mul,ph_norm,mul_one]
  exact a.ch.norm_le_one _

lemma unit (a : Sound) (hc : n.Coprime a.q) : ‖a.val n‖ = 1 := by
  rw [val,norm_mul,ph_norm,mul_one,← ZMod.coe_unitOfCoprime n hc]
  exact a.ch.unit_norm_eq_one _

lemma trivial (a : Sound) (hc : n.Coprime a.q) (ha : a.ch = 1) :
    a.val n = ph (a.t*Real.log n) := by
  rw [val,ha,MulChar.one_apply ((ZMod.isUnit_iff_coprime n a.q).2 hc),one_mul]

lemma mul (a : Sound) (hn : 0 < n) (hm : 0 < m) : a.val (n*m) = a.val n * a.val m := by
  rw [val,Nat.cast_mul,map_mul,Nat.cast_mul,Real.log_mul (by positivity) (by positivity),
    mul_add,ph_add,val,val]
  ring

lemma shift_val (a : Sound) (u : ℝ) (n : ℕ) :
    (a.shift u).val n = a.val n * ph (u*Real.log n) := by
  simp only [shift,val,add_mul,ph_add,mul_assoc]
  rfl

lemma lift_ch (h : p ∣ q) (c : DirichletCharacter ℂ p) (hc : n.Coprime q) :
    DirichletCharacter.changeLevel h c (n : ZMod q) = c (n : ZMod p) := by
  have he := DirichletCharacter.changeLevel_eq_cast_of_dvd c h (ZMod.unitOfCoprime n hc)
  simpa only [ZMod.coe_unitOfCoprime,ZMod.cast_natCast h] using he

lemma cross_val (a b : Sound) (hc : n.Coprime (a.q*b.q)) :
    (a.cross b).val n = a.val n * conj (b.val n) := by
  have he (x : ℝ) : ph (-x) = conj (ph x) := by
    simp only [ph,← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,
      mul_neg,Complex.ofReal_neg,neg_mul]
  change (DirichletCharacter.changeLevel (dvd_mul_right a.q b.q) a.ch *
    (DirichletCharacter.changeLevel (dvd_mul_left b.q a.q) b.ch)⁻¹) (n : ZMod (a.q*b.q)) *
     ph ((a.t-b.t)*Real.log n) = _
  rw [MulChar.mul_apply,← MulChar.star_apply',lift_ch _ _ hc,lift_ch _ _ hc,
    sub_mul,sub_eq_add_neg,ph_add,he,val,val,map_mul,Complex.star_def]
  ring
end Sound

end DM
end

-- Arch
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Arch

variable {a b x : ℝ}

def kernel (t : ℝ) (x : ℝ) := (x:ℂ)^(t*Complex.I-1)
def integ (t a b : ℝ) := ∫ x in a..b, kernel t x
def main (c : ℂ) (u x : ℝ) := c * ((x:ℂ)^(u*Complex.I+1)/(u*Complex.I+1))
def density (c : ℂ) (u x : ℝ) := c * (x:ℂ)^(u*Complex.I)
def grad (t : ℝ) (x : ℝ) := (t*Complex.I-1) * (x:ℂ)^(t*Complex.I-1-1)

lemma has_cp (s : ℂ) (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => (y:ℂ)^s) (s * (x:ℂ)^(s-1)) x := by
  simpa only [id_eq,mul_one] using
    ((hasDerivAt_id (x:ℂ)).cpow_const (c := s)
      (Complex.ofReal_mem_slitPlane.mpr hx)).comp_ofReal

lemma has_grad (t : ℝ) (hx : 0 < x) :
    HasDerivAt (kernel t) (grad t x) x := has_cp _ hx

lemma has_density (c : ℂ) (u : ℝ) (hx : 0 < x) :
    HasDerivAt (main c u) (density c u x) x := by
  have hn : (u:ℂ)*Complex.I+1 ≠ 0 := by
    intro hz; have h := congrArg Complex.re hz; simp at h
  simpa only [density,main,add_sub_cancel_right,mul_div_cancel_left₀ _ hn] using!
    (((has_cp (u*Complex.I+1) hx).div_const (u*Complex.I+1)).const_mul c)

lemma cp_cont (s : ℂ) (ha : 0 < a) (b : ℝ) :
    ContinuousOn (fun y : ℝ => (y:ℂ)^s) (Set.Icc a b) :=
  Complex.continuous_ofReal.continuousOn.cpow_const
    (fun _ h => Complex.ofReal_mem_slitPlane.mpr (ha.trans_le h.1))

lemma grad_cont (t : ℝ) (ha : 0 < a) (b : ℝ) :
    ContinuousOn (grad t) (Set.Icc a b) := continuousOn_const.mul (cp_cont _ ha b)

lemma main_cont (c : ℂ) (u : ℝ) (ha : 0 < a) (b : ℝ) :
    ContinuousOn (main c u) (Set.Icc a b) :=
  continuousOn_const.mul ((cp_cont _ ha b).div_const _)

lemma kernel_eq (t : ℝ) (hx : 0 < x) :
    kernel t x = ph (t*Real.log x) / x := by
  have hx' : (x:ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  rw [kernel,Complex.cpow_sub _ _ hx',Complex.cpow_one,
    Complex.cpow_def_of_ne_zero hx',ph,Complex.ofReal_mul,Complex.ofReal_log hx.le]
  congr 2
  ring

lemma kernel_norm (t : ℝ) (hx : 0 < x) : ‖kernel t x‖ = 1/x := by
  rw [kernel_eq t hx,norm_div,ph_norm,Complex.norm_real,Real.norm_of_nonneg hx.le]

lemma grad_bound (t : ℝ) (hx : 0 < x) : ‖grad t x‖ ≤ (1+|t|)/x^2 := by
  rw [grad,norm_mul,Complex.cpow_sub _ _ (show (x:ℂ) ≠ 0 by exact_mod_cast hx.ne'),
    Complex.cpow_one,norm_div,Complex.norm_real,Real.norm_of_nonneg hx.le]
  change ‖(t:ℂ)*Complex.I-1‖ * (‖kernel t x‖/x) ≤ _
  rw [kernel_norm t hx]
  refine (mul_le_mul_of_nonneg_right (norm_sub_le _ _) (by positivity)).trans_eq ?_
  rw [norm_mul,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,norm_one]
  ring
end Arch

end DM
end

-- ArchParts
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Arch

variable {a b x t E : ℝ}

lemma no_zero (ha : 0 < a) (hab : a ≤ b) : 0 ∉ Set.uIcc a b := by
  rw [Set.uIcc_of_le hab]
  exact fun h => ha.not_ge h.1

lemma kernel_mul (c : ℂ) (u t : ℝ) (hx : 0 < x) :
    kernel t x * density c u x = c * kernel (t+u) x := by
  rw [density,kernel,kernel,Complex.ofReal_add,add_mul,
    show (t:ℂ)*Complex.I+u*Complex.I-1=t*Complex.I-1+u*Complex.I by ring,
    Complex.cpow_add _ _ (show (x:ℂ) ≠ 0 by exact_mod_cast hx.ne')]
  ring

lemma continuous_parts (ha : 0 < a) (hab : a ≤ b) (c : ℂ) (u t : ℝ) :
    c * integ (t+u) a b =
      kernel t b * main c u b - kernel t a * main c u a -
        ∫ x in Set.Ioc a b, grad t x * main c u x := by
  have hr {x} (hx : x ∈ Set.uIcc a b) : 0 < x := by
    rw [Set.uIcc_of_le hab] at hx; exact ha.trans_le hx.1
  have hg := grad_cont t ha b
  have hd : ContinuousOn (density c u) (Set.Icc a b) := continuousOn_const.mul (cp_cont _ ha b)
  rw [← Set.uIcc_of_le hab] at hg hd
  rw [← intervalIntegral.integral_of_le hab,
      ← intervalIntegral.integral_mul_deriv_eq_deriv_mul (u := kernel t) (v := main c u)
        (u' := grad t) (v' := density c u)
        (fun _ hx => has_grad _ (hr hx)) (fun _ hx => has_density _ _ (hr hx))
        hg.intervalIntegrable hd.intervalIntegrable,
      integ,← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun x hx => (kernel_mul _ _ _ (hr hx)).symm

def sums (d : ℕ → ℂ) (x : ℝ) : ℂ := ∑ n ∈ Icc 0 ⌊x⌋₊, d n

def sample (d : ℕ → ℂ) (t a b : ℝ) :=
  ∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, d n * ph (t*Real.log n) / n

lemma discrete_parts (ha : 0 < a) (hab : a ≤ b) (d : ℕ → ℂ) (t : ℝ) :
    sample d t a b = kernel t b * sums d b - kernel t a * sums d a -
      ∫ x in Set.Ioc a b, grad t x * sums d x := by
  have hg : Set.EqOn (deriv (kernel t)) (grad t) (Set.Icc a b) :=
    fun _ hx => (has_grad t (ha.trans_le hx.1)).deriv
  have hi : IntegrableOn (deriv (kernel t)) (Set.Icc a b) :=
    ((grad_cont t ha b).congr hg).integrableOn_Icc
  have he := sum_mul_eq_sub_sub_integral_mul d ha.le hab (f := kernel t)
    (fun _ hx => (has_grad t (ha.trans_le hx.1)).differentiableAt) hi
  rw [sample,sums,sums]
  refine Eq.trans ?_ (he.trans (congrArg (_ - ·)
    (setIntegral_congr_fun measurableSet_Ioc (fun x hx => ?_))))
  · refine sum_congr rfl fun n hn => ?_
    have h : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (mem_Ioc.mp hn).1)
    rw [kernel_eq _ h,Complex.ofReal_natCast]; ring
  · rw [hg (Set.Ioc_subset_Icc_self hx)];rfl
end Arch

end DM
end

-- ArchRate
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Arch

variable {a b x t E : ℝ}

def tracks (d : ℕ → ℂ) (c : ℂ) (u a b E : ℝ) :=
  ∀ x ∈ Set.Icc a b, ‖sums d x - main c u x‖ ≤ E*x

variable {d : ℕ → ℂ} {c : ℂ} {u : ℝ}

lemma tracks.integral (h : tracks d c u a b E) (ha : 0 < a) (hab : a ≤ b) (t : ℝ) :
    ‖(∫ x in Set.Ioc a b, grad t x * sums d x) -
      ∫ x in Set.Ioc a b, grad t x * main c u x‖ ≤ (1+|t|)*E*Real.log (b/a) := by
  have hg := grad_cont t ha b
  have hi : IntegrableOn (fun x => grad t x * sums d x) (Set.Icc a b) := integrableOn_mul_sum_Icc d (m := 0) ha.le hg.integrableOn_Icc
  have hj : IntegrableOn (fun x => grad t x * main c u x) (Set.Icc a b) := (hg.mul (main_cont c u ha b)).integrableOn_Icc
  have hk : ContinuousOn (fun x : ℝ => (1+|t|)*E*(1/x)) (Set.Icc a b) :=
    continuousOn_const.mul (continuousOn_const.div continuousOn_id
      (fun _ hx => (ha.trans_le hx.1).ne'))
  rw [← integral_sub (hi.mono_set Set.Ioc_subset_Icc_self)
    (hj.mono_set Set.Ioc_subset_Icc_self),← integral_one_div (no_zero ha hab),
    ← intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le hab]
  apply norm_integral_le_of_norm_le (hk.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  have hp := ha.trans hx.1
  change ‖grad t x * sums d x - grad t x * main c u x‖ ≤ _
  rw [← mul_sub,norm_mul]
  refine (mul_le_mul (grad_bound t hp) (h x ⟨hx.1.le,hx.2⟩) (norm_nonneg _) (by positivity)).trans_eq ?_
  field_simp

lemma tracks.harmonic (h : tracks d c u a b E) (ha : 0 < a) (hab : a ≤ b) (t : ℝ) :
    ‖sample d t a b - c * integ (t+u) a b‖ ≤ E*(2+(1+|t|)*Real.log (b/a)) := by
  have hi {x} (hx : x ∈ Set.Icc a b) :
      ‖kernel t x * sums d x - kernel t x * main c u x‖ ≤ E := by
    have hp := ha.trans_le hx.1
    rw [← mul_sub,norm_mul,kernel_norm t hp]
    exact (mul_le_mul_of_nonneg_left (h x hx) (by positivity : 0 ≤ 1/x)).trans_eq
      (by field_simp)
  rw [discrete_parts ha hab,continuous_parts ha hab,sub_sub_sub_comm,
    sub_sub_sub_comm (kernel t b * sums d b)]
  exact (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add
    (hi ⟨hab,le_rfl⟩) (hi ⟨le_rfl,hab⟩))) (h.integral ha hab t)).trans_eq (by ring))

lemma integ_zero (ha : 0 < a) (hab : a ≤ b) : integ 0 a b = Real.log (b/a) := by
  rw [integ,← integral_one_div (no_zero ha hab),← intervalIntegral.integral_ofReal]
  exact intervalIntegral.integral_congr fun x _ => by simp [kernel,Complex.cpow_neg]

lemma integ_ne (ha : 0 < a) (hab : a ≤ b) (ht : t ≠ 0) :
    integ t a b = (ph (t*Real.log b)-ph (t*Real.log a))/(t*Complex.I) := by
  have hn : (t:ℂ)*Complex.I-1 ≠ -1 := by
    intro hz; have h := congrArg Complex.im hz; simp at h; exact ht h
  have he {x : ℝ} (h : 0 < x) : (x:ℂ)^((t:ℂ)*Complex.I) = ph (t*Real.log x) := by
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast h.ne'),ph,Complex.ofReal_mul,
      Complex.ofReal_log h.le]
    congr 1;ring
  unfold integ kernel
  rw [integral_cpow (Or.inr ⟨hn,no_zero ha hab⟩),sub_add_cancel,
    he (ha.trans_le hab),he ha]

lemma integ_bound (ha : 0 < a) (hab : a ≤ b) (ht : t ≠ 0) :
    ‖integ t a b‖ ≤ 2/|t| := by
  rw [integ_ne ha hab ht,norm_div,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,
    Real.norm_eq_abs]
  exact div_le_div_of_nonneg_right ((norm_sub_le _ _).trans_eq (by rw [ph_norm,ph_norm];norm_num))
    (abs_nonneg _)
end Arch

end DM
end

-- PrimeRate
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter BWA
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

open Arch
namespace Sound
variable {Y E x y z : ℝ}

def logPrime (a : Sound) (n : ℕ) := (w n:ℂ) * a.val n
def pri (a : Sound) : ℂ := if a.ch = 1 then 1 else 0

lemma prime_eq (a : Sound) (x : ℝ) :
    sums a.logPrime x = Twist.primes a.ch (-a.t) ⌊x⌋₊ := by
  rw [sums,← add_sum_Ioc_eq_sum_Icc (Nat.zero_le _),
    show Ioc 0 ⌊x⌋₊ = Icc 1 ⌊x⌋₊ by ext;rw [mem_Ioc,mem_Icc];omega,
    show a.logPrime 0 = 0 by simp [logPrime,w],zero_add]
  simp only [Twist.primes,logPrime,val,ph,FrontierTwist.phase,neg_neg,mul_assoc]

lemma main_close (a : Sound) (hx : 1 ≤ x) :
    ‖(if a.ch = 1 then Tw.mainTw ⌊x⌋₊ (-a.t) else 0) - Arch.main a.pri a.t x‖ ≤ 1 := by
  have hn := Nat.le_floor (show ((1:ℕ):ℝ) ≤ x by simpa using hx)
  have he := FrontierTwist.integral_power_close (-a.t) x hn
    (Nat.floor_le (zero_le_one.trans hx)) (Nat.lt_floor_add_one x).le
  rw [norm_sub_rev] at he
  by_cases ha : a.ch = 1
  · simpa only [ha,ite_true,Tw.mainTw,Arch.main,pri,one_mul,Complex.ofReal_neg,neg_mul,
      sub_neg_eq_add,add_comm (1:ℂ)] using he
  · simp [ha,Arch.main,pri]

def qualified (Y : ℝ) (a : Sound) := 16 ≤ Y ∧ (a.q:ℝ) ≤ Y ∧ |a.t| ≤ 64*Y
def allows (Y E x : ℝ) := 1 ≤ x ∧ (Twist.cost+1) * Real.log Y ^ 2 ≤ E * Real.sqrt x

lemma tracks_prime (a : Sound) (hY : qualified Y a) (he : allows Y E z) (hy : y ≤ Y) :
    tracks a.logPrime a.pri a.t z y E := by
  let : NeZero a.q := ⟨a.pos.ne'⟩
  have hc := Twist.cost_pos
  obtain ⟨h16,hq,ht⟩ := hY
  obtain ⟨hz,hz'⟩ := he
  have hlg := Tw.log_large h16
  have he' : 0 ≤ E := nonneg_of_mul_nonneg_left
    (le_trans (mul_nonneg (add_nonneg (zero_le_one.trans hc) zero_le_one) (sq_nonneg _)) hz')
    (Real.sqrt_pos.2 (zero_lt_one.trans_le hz))
  intro x hx
  have h1 := hz.trans hx.1
  have hn := Nat.le_floor (show ((1:ℕ):ℝ) ≤ x by simpa using h1)
  have hlo := Nat.floor_le (zero_le_one.trans h1)
  have hb := hlo.trans (hx.2.trans hy)
  have hu := Twist.est h16 hq hn hb (t := -a.t) (by rwa [abs_neg]) a.ch
  have hk : 1 ≤ Real.sqrt x * Real.log Y ^ 2 := one_le_mul_of_one_le_of_one_le
    (Real.one_le_sqrt.mpr h1) (one_le_pow₀ hlg)
  have hu' : ‖Twist.primes a.ch (-a.t) ⌊x⌋₊ -
      (if a.ch = 1 then Tw.mainTw ⌊x⌋₊ (-a.t) else 0)‖ ≤
      Twist.cost * Real.sqrt ⌊x⌋₊ * Real.log Y ^ 2 := by
    by_cases ht : a.ch = 1
    · simpa only [ht,ite_true] using hu
    · simpa only [ite_eq_right ht] using hu
  have hw := (norm_sub_le_norm_sub_add_norm_sub (Twist.primes a.ch (-a.t) ⌊x⌋₊)
    (if a.ch = 1 then Tw.mainTw ⌊x⌋₊ (-a.t) else 0) (Arch.main a.pri a.t x)).trans
      (add_le_add hu' (main_close a h1))
  rw [prime_eq]
  refine hw.trans ?_
  calc
    _ ≤ Twist.cost * Real.sqrt x * Real.log Y ^ 2 + Real.sqrt x * Real.log Y ^ 2 := by
      have h0 : 0 ≤ Twist.cost := zero_le_one.trans hc
      exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt hlo) h0) (sq_nonneg _)) hk
    _ = ((Twist.cost+1)*Real.log Y ^ 2) * Real.sqrt x := by ring
    _ ≤ E * Real.sqrt x * Real.sqrt x := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact hz'.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hx.1) he')
    _ = _ := by rw [mul_assoc,Real.mul_self_sqrt (zero_le_one.trans h1 : 0 ≤ x)]
end Sound

end DM
end

-- Band
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

def band (z y : ℝ) : Finset ℕ := (Ioc ⌊z⌋₊ ⌊y⌋₊).filter Nat.Prime
variable {Y E z y : ℝ} {p : ℕ}

lemma mem_band (hz : 0 ≤ z) (hy : 0 ≤ y) :
    p ∈ band z y ↔ (z < p ∧ (p:ℝ) ≤ y) ∧ p.Prime := by
  rw [band,mem_filter,mem_Ioc,Nat.floor_lt hz,Nat.le_floor_iff hy]

lemma band_prime (h : p ∈ band z y) : p.Prime := (mem_filter.mp h).2

def logKernel (a : Sound) (S : Finset ℕ) :=
  ∑ p ∈ S, (Real.log p / p:ℝ) * a.val p

lemma logKernel_eq (a : Sound) (z y : ℝ) :
    logKernel a (band z y) = Arch.sample a.logPrime 0 z y := by
  rw [logKernel,band,sum_filter,Arch.sample]
  refine sum_congr rfl fun n _ => ?_
  by_cases h : n.Prime
  · simp [h,Sound.logPrime,BWA.w,ph];ring
  · simp [h,Sound.logPrime,BWA.w]

lemma logKernel_rate {a : Sound} (ha : a.qualified Y) (he : Sound.allows Y E z)
    (hz : z ≤ y) (hy : y ≤ Y) :
    ‖logKernel a (band z y) - a.pri * Arch.integ a.t z y‖ ≤ E*(2+Real.log (y/z)) := by
  rw [logKernel_eq]
  simpa only [zero_add,abs_zero,add_zero,one_mul] using
    (a.tracks_prime ha he hy).harmonic (zero_lt_one.trans_le he.1) hz 0

lemma logKernel_no {a : Sound} (ha : a.qualified Y) (he : Sound.allows Y E z)
    (hz : z ≤ y) (hy : y ≤ Y) (hc : a.ch ≠ 1) :
    ‖logKernel a (band z y)‖ ≤ E*(2+Real.log (y/z)) := by
  simpa only [Sound.pri,ite_eq_right hc,zero_mul,sub_zero] using logKernel_rate ha he hz hy

lemma logKernel_far {a : Sound} (ha : a.qualified Y) (he : Sound.allows Y E z)
    (hz : z ≤ y) (hy : y ≤ Y) (ht : a.t ≠ 0) :
    ‖logKernel a (band z y)‖ ≤ E*(2+Real.log (y/z)) + 2/|a.t| := by
  refine (norm_le_norm_sub_add _ _).trans (add_le_add (logKernel_rate ha he hz hy) ?_)
  rw [norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans
    (Arch.integ_bound (zero_lt_one.trans_le he.1) hz ht)
  unfold Sound.pri; split <;> simp

lemma logKernel_total (z y : ℝ) :
    logKernel (Sound.base 0) (band z y) =
      ((∑ p ∈ band z y, Real.log p / p : ℝ):ℂ) := by
  rw [logKernel,Complex.ofReal_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [Sound.trivial _ (Nat.coprime_one_right n) rfl,
    show (Sound.base 0).t = 0 from rfl]
  simp [ph]

lemma logKernel_all (h : 16 ≤ Y) (he : Sound.allows Y E z) (hz : z ≤ y) (hy : y ≤ Y) :
    ∑ p ∈ band z y, Real.log p / p ≤ Real.log (y/z) + E*(2+Real.log (y/z)) := by
  have hq : (Sound.base 0).qualified Y :=
    ⟨h,by change ((1:ℕ):ℝ) ≤ Y; push_cast;linarith, by change |(0:ℝ)| ≤ 64*Y;rw [abs_zero];linarith⟩
  have h1 : (Sound.base 0).pri = 1 := by unfold Sound.pri;exact ite_eq_left rfl
  have hh := logKernel_rate hq he hz hy
  rw [logKernel_total,h1,one_mul,show (Sound.base 0).t = 0 from rfl,
    Arch.integ_zero (zero_lt_one.trans_le he.1) hz,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hh
  linarith [(abs_le.mp hh).2]

end DM
end
