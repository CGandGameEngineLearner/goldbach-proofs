import Mathlib
import Conjectures.Goldbach.BinaryShiftShortMixedEnergy
import Conjectures.Goldbach.RoughTwoResidueProgressionUpperSieve

/- The estimates are separated into an upper sieve for each first prime,
a finite set of Mertens estimates, and a deterministic accounting of the
loss at exceptional bins. The sieve is used with the scale of the first
prime, which lies between the cube root and square root of n. -/

section
open Finset
open scoped Classical
namespace ProofGI06
noncomputable section

def A (n : ℕ) := ((Finset.Icc 2 n) ×ˢ (Finset.Icc 2 n)).filter fun a =>
 let p := a.1
 let u := a.2
 p.Prime ∧ n < p^3 ∧ p ≤ u ∧ n ≤ 4*(p*u) ∧ 2*(p*u) < n ∧
 (n-p*u).Prime ∧ n < u.minFac^4
def E (n : ℕ) := (A n).filter fun a => a.1^5 ≤ n^2
def U (n : ℕ) := (A n).filter fun a => n^2 < a.1^5
def D (n : ℕ) := (E n).filter fun a => ¬ a.2.Prime
def J (n : ℕ) := (Finset.Icc 2 n).filter fun p => p.Prime ∧ n < p^3 ∧ 2*p^2 < n ∧ ¬ p ∣ n
def bin (n p : ℕ) := 2*Nat.log 2 p + if p^5 ≤ n^2 then 0 else 1
def I (n : ℕ) := (J n).image (bin n)
def a (n p : ℕ) := Real.log (p:ℝ)/Real.log n
def k (n p : ℕ) := Real.log (3-4*a n p)
def z (n p : ℕ) := (1+k n p)/((p:ℝ)*Real.log ((n:ℝ)/p))
def mass (n i : ℕ) := ∑ p ∈ (J n).filter (fun p => bin n p = i), z n p
def w (n i : ℕ) := mass n i / (∑ p ∈ J n, z n p)
def eta (n i : ℕ) := (∑ p ∈ (J n).filter (fun p => bin n p = i), z n p * (k n p/(1+k n p))) / mass n i
def H (n i : ℕ) := (((A n).filter (fun h => bin n h.1 = i)).card:ℝ)
def B (n i : ℕ) := (((D n).filter (fun h => bin n h.1 = i)).card:ℝ)
def s (n : ℕ) := ((A n).card:ℝ)
def delta (n : ℕ) := ∏ p ∈ (Finset.Icc 3 n).filter (fun p => p.Prime ∧ p ∣ n), ((p:ℝ)-1)/((p:ℝ)-2)
def bad (n : ℕ) := (I n).filter fun i => 100*|H n i - s n*w n i| > 3*s n*w n i ∨
  (Even i ∧ 100*|B n i - eta n i * H n i| > H n i)
def early (n : ℕ) := (J n).filter fun p => p^5 ≤ n^2
def late (n : ℕ) := (J n).filter fun p => n^2 < p^5
def mid (n : ℕ) := (late n).filter fun p => p^20 ≤ n^9
def last (n : ℕ) := (late n).filter fun p => n^9 < p^20
def Mert (n : ℕ) : Prop :=
  0.182 ≤ (∑ p ∈ early n, 1/(p:ℝ)) ∧
  (∑ p ∈ early n, 1/(p:ℝ)) ≤ 0.183 ∧
  (∑ p ∈ mid n, 1/(p:ℝ)) ≤ 0.118 ∧
  (∑ p ∈ last n, 1/(p:ℝ)) ≤ 0.106 ∧
  0.0665 ≤ (∑ p ∈ early n, a n p / (p:ℝ))
def Weights (n : ℕ) : Prop :=
  (∀ p ∈ J n, 0 < z n p) ∧
  (∀ p ∈ early n, 0.24 ≤ k n p/(1+k n p) ∧ k n p/(1+k n p) ≤ 0.35) ∧
  0.404 ≤ (∑ p ∈ early n, z n p) * Real.log n ∧
  (∑ p ∈ late n, z n p) * Real.log n ≤ 0.493 ∧
  (3*(∑ p ∈ early n, z n p * (k n p/(1+k n p))) - 0.96*(∑ p ∈ early n, z n p)) * Real.log n ≤ -0.007 ∧
  (∑ p ∈ J n, z n p) * Real.log n ≤ 1.05

end
end ProofGI06
end

section
open Finset Filter
open scoped Classical
open Conjectures.Goldbach.ShiftPairSieve.Foundation
open Conjectures.Goldbach.ShiftPairSieve.Foundation.OAI.Problem337
open Conjectures.Goldbach.ShiftPairSieve.Foundation.CentralSelberg

namespace ProofGI06
noncomputable section

lemma marked_mem (n : ℕ) : ∀ x ∈ A n, x.1 ∈ J n := by
  rintro ⟨p,u⟩ h
  obtain ⟨hi,hp,hn,hu,_,hlt,hq,_⟩ := mem_filter.mp h
  dsimp at hp hn hu hlt hq
  have hk : p^2 ≤ p*u := by rw [sq]; exact Nat.mul_le_mul_left _ hu
  refine mem_filter.mpr ⟨(mem_product.mp hi).1,hp,hn,by dsimp; omega,?_⟩
  intro hd
  have hdiv : p ∣ n-p*u := Nat.dvd_sub hd (dvd_mul_right p u)
  have hpe := (Nat.dvd_prime hq).mp hdiv
  have h1 := hp.one_lt
  have h2 := Nat.le_mul_of_pos_right p (by omega : 0 < u)
  dsimp at hd
  omega

lemma delta_eq {n : ℕ} (hn : 0 < n) : delta n = singular n := by
  have he : (Icc 3 n).filter (fun p => p.Prime ∧ p ∣ n) =
      n.primeFactors.filter (fun p => 2<p) := by
    ext p
    simp only [mem_filter,mem_Icc,Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨hl,_⟩,hp,hd⟩
      exact ⟨⟨hp,hd,hn.ne'⟩,hl⟩
    · rintro ⟨⟨hp,hd,_⟩,hl⟩
      exact ⟨⟨hl,Nat.le_of_dvd hn hd⟩,hp,hd⟩
  unfold delta singular
  rw [he]
  apply prod_congr rfl
  intro p hp
  have ht : (2:ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2
  have h2 : 0 < (p:ℝ)-2 := by linarith
  field_simp
  ring

def rate (n q : ℕ) := (if q ∣ n then (1:ℝ) else 2)/(q:ℝ)
def factor (n y : ℕ) := ∏ q ∈ y.primesLE, (1-rate n q)

lemma cost {y : ℕ} (n : ℕ) (hy : 2 ≤ y) :
    (∑ q ∈ y.primesLE, rate n q * Real.log q) ≤ Real.log (↑(y^8:ℕ) : ℝ) / 2 := by
  have hb : (∑ q ∈ y.primesLE, rate n q * Real.log q) ≤
      2 * ∑ q ∈ y.primesLE, Real.log (q:ℝ)/(q:ℝ) := by
    rw [mul_sum]
    apply sum_le_sum
    intro q hq
    have hl := Real.log_nonneg (show (1:ℝ) ≤ q by
      exact_mod_cast (Nat.prime_of_mem_primesLE hq).one_lt.le)
    unfold rate
    rw [div_mul_eq_mul_div,← mul_div_assoc]
    gcongr
    split <;> norm_num
  rw [Nat.cast_pow,Real.log_pow]
  norm_num
  linarith [weighted_harmonic y (by omega)]

lemma factorBound {n y : ℕ} (hn : 0 < n) (he : Even n) :
    0 ≤ factor n y ∧ factor n y * (Real.log ((y:ℝ)+1))^2 ≤ 2 * delta n := by
  have he' := even_iff_two_dvd.mp he
  have heq (p : ℕ) (hp : p.Prime) : rate n p = rho n p := by
    unfold rate rho
    rw [goldbachSieveDensity_prime n p hp]
    split <;> rfl
  have hpos : 0 ≤ factor n y := by
    apply prod_nonneg
    intro p hp
    have pr := Nat.prime_of_mem_primesLE hp
    rw [heq p pr]
    exact sub_nonneg.mpr (rho_bounds n he' p pr).2.le
  have hinv : factor n y * (∏ p ∈ y.primesLE, (1+wgt n p)) = 1 := by
    unfold factor
    rw [← prod_mul_distrib]
    apply prod_eq_one
    intro p hp
    have pr := Nat.prime_of_mem_primesLE hp
    rw [heq p pr,← wgt_ratio n he' p pr]
    have hw := wgt_pos n he' p pr
    field_simp
    ring
  refine ⟨hpos, (mul_le_mul_of_nonneg_left (euler_mass n y he' hn) hpos).trans ?_⟩
  rw [mul_left_comm,hinv,mul_one,delta_eq hn]

end
end ProofGI06
end

section
open Finset Filter
open scoped Classical
open Conjectures.Goldbach.ShiftPairSieve.Foundation
open Conjectures.Goldbach.ShiftPairSieve.Foundation.OAI.Problem337
open Conjectures.Goldbach.ShiftPairSieve.Foundation.CentralSelberg

namespace ProofGI06
noncomputable section

/-- Use the scale for the first prime. On J one has p < n / p and
log n < 3 log p, so the sieve error fits the same bound as its main term. -/
lemma chooseLevel : ∀ᶠ n : ℕ in atTop, ∀ p ∈ J n, ∃ y : ℕ, 2 ≤ y ∧ y < p ∧ y^4 ≤ n ∧
    Real.log n ≤ 96 * Real.log ((y:ℝ)+1) ∧
    (((y^8:ℕ):ℝ)*(1+Real.log (y^8:ℕ)))^2 * (Real.log n)^2 ≤ 162 * p := by
  have grow : Tendsto (fun m : ℕ => Real.log m) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨m,hm⟩ := eventually_atTop.mp (scales.and (grow.eventually_ge_atTop 1))
  filter_upwards [eventually_ge_atTop (m^3),eventually_ge_atTop 1] with n hn hn0
  intro p hp
  obtain ⟨hi,_,h3,_,_⟩ := mem_filter.mp hp
  have hpn := (mem_Icc.mp hi).2
  have hpm : m ≤ p := by
    by_contra! h
    exact (not_le.mpr h3) ((Nat.pow_le_pow_left h.le _).trans hn)
  obtain ⟨⟨y,hy,hyl,herr⟩,hlp⟩ := hm p hpm
  have hlog : Real.log n ≤ 3*Real.log p := by
    have hl := Real.log_le_log (by exact_mod_cast (show 0 < n from hn0) : (0:ℝ) < n)
      (by exact_mod_cast h3.le : (n:ℝ) ≤ (p:ℝ)^3)
    rw [Real.log_pow] at hl
    norm_num at hl
    exact hl
  have hl := Real.log_nonneg (by exact_mod_cast hn0 : (1:ℝ) ≤ n)
  have h8 : 1 ≤ y^8 := one_le_pow₀ (by omega)
  have ht : 1 ≤ 1+Real.log (y^8:ℕ) :=
    le_add_of_nonneg_right (Real.log_nonneg (by exact_mod_cast h8))
  have he1 : ((y^8:ℕ):ℝ)^2 * (Real.log p)^2 ≤ 18 * p := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) herr
    exact le_add_of_le_of_nonneg (le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ ht))
      (by positivity)
  have he2 : y^16 ≤ 18*p := by
    have h' := (le_mul_of_one_le_right (sq_nonneg ((y^8:ℕ):ℝ))
      (one_le_pow₀ hlp : 1 ≤ Real.log p ^ 2)).trans he1
    rw [show 16 = 8*2 by decide,pow_mul]
    exact_mod_cast h'
  have hy4 : y^4 < p := by
    have h12 := Nat.pow_le_pow_left hy 12
    have h := Nat.mul_le_mul_left (y^4) h12
    rw [← pow_add] at h
    have hmin : 1 ≤ y^4 := one_le_pow₀ (by omega)
    norm_num at h
    omega
  refine ⟨y,hy,lt_of_le_of_lt (Nat.le_self_pow (by decide) _) hy4,
    hy4.le.trans hpn,by linarith,?_⟩
  have herr' : (((y^8:ℕ):ℝ)*(1+Real.log (y^8:ℕ)))^2 * (Real.log p)^2 ≤ 18 * p := by
    rw [mul_pow]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) herr
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ ht (by decide)) (sq_nonneg _)) (by positivity)
  have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl hlog 2)
    (sq_nonneg (((y^8:ℕ):ℝ)*(1+Real.log (y^8:ℕ))))
  linarith only [hh,herr']

end
end ProofGI06
end

section
open Finset Filter
open scoped Classical
open Conjectures.Goldbach.ShiftPairSieve.Foundation
open Conjectures.Goldbach.ShiftPairSieve.Foundation.OAI.Problem337
open Conjectures.Goldbach.ShiftPairSieve.Foundation.CentralSelberg

namespace ProofGI06
noncomputable section

def rows (n p : ℕ) := (A n).filter fun h => h.1 = p

lemma rowBound {n p y : ℕ} (hn : 0 < n) (he : Even n) (hp : p ∈ J n)
    (hy : 2 ≤ y) (hyp : y < p) (hyn : y^4 ≤ n) :
    ((rows n p).card:ℝ) ≤ 2*((n/p+1:ℕ):ℝ)*factor n y +
      (((y^8:ℕ):ℝ)*(1 + Real.log (y^8:ℕ)))^2 := by
  have pp := (mem_filter.mp hp).2.1
  have hq (q : ℕ) (hq : q ∈ y.primesLE) : q.Prime ∧ ¬ q ∣ p := by
    obtain ⟨hq,pr⟩ := Nat.mem_primesLE.mp hq
    refine ⟨pr,fun h => ?_⟩
    have h' := (Nat.dvd_prime pp).mp h
    have := pr.one_lt
    omega
  let T := (range (n/p+1)).filter (fun i =>
      ∀ q ∈ y.primesLE, ¬ q ∣ (0+p*i) ∧ (0+p*i) % q ≠ n % q)
  have ht : (T.card:ℝ) ≤ 2*((n/p+1:ℕ):ℝ)*factor n y +
      (((y^8:ℕ):ℝ)*(1 + Real.log (y^8:ℕ)))^2 :=
    (Conjectures.Goldbach.RoughTwoResidueProgressionUpperSieve
      n 0 p (n/p+1) (y^8) hn he pp.pos (hy.trans (Nat.le_self_pow (by decide) _))
      y.primesLE hq).2 (cost n hy)
  refine le_trans (Nat.cast_le.mpr ?_) ht
  apply card_le_card_of_injOn Prod.snd
  · rintro ⟨r,u⟩ hx
    obtain ⟨ha,hp'⟩ := mem_filter.mp hx
    change r = p at hp'
    subst r
    obtain ⟨_,_,_,hpu,_,hlt,hpr,hmin⟩ := mem_filter.mp ha
    dsimp at hpu hlt hpr hmin
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
       ((Nat.le_div_iff_mul_le pp.pos).mpr ?_)),?_⟩
    · change u*p ≤ n
      rw [mul_comm]
      omega
    intro q hq'
    obtain ⟨qr,hnd⟩ := hq q hq'
    have qy := (Nat.mem_primesLE.mp hq').1
    simp only [zero_add]
    constructor
    · intro hd
      have hd' := (qr.dvd_mul.mp hd).resolve_left hnd
      have hmin' := Nat.minFac_le_of_dvd qr.two_le hd'
      exact not_le.mpr hmin ((Nat.pow_le_pow_left (hmin'.trans qy) 4).trans hyn)
    · intro hm
      have hd : q ∣ n-p*u := (Nat.modEq_iff_dvd' (by omega : p*u ≤ n)).mp hm
      have heq := (Nat.dvd_prime hpr).mp hd
      have h1 := qr.one_lt
      have h2 := Nat.le_mul_of_pos_right p (by omega : 0 < u)
      omega
  · intro v hv t ht' eq
    exact Prod.ext ((mem_filter.mp hv).2.trans (mem_filter.mp ht').2.symm) eq

lemma markedBound : ∀ᶠ n : ℕ in atTop, 0 < n → Even n → ∀ p ∈ J n,
    ((rows n p).card:ℝ) * Real.log n ^ 2 ≤ 74000 * delta n * ((n:ℝ)/p) := by
  filter_upwards [chooseLevel] with n hscale
  intro hn he p hp
  obtain ⟨y,hy,hyp,hyn,hlog,herr⟩ := hscale p hp
  have hb := rowBound hn he hp hy hyp hyn
  have hl := Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast (show 1 ≤ n from hn))
  obtain ⟨hf,hf'⟩ := factorBound (y:=y) hn he
  have hc : factor n y * Real.log n ^ 2 ≤ 18432 * delta n := by
    have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl hlog 2) hf
    linarith only [hh,hf']
  have hd : 1 ≤ delta n := by rw [delta_eq hn]; exact singular_one_le n
  have hp1 : (1:ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  have hpn : (p:ℝ) ≤ (n:ℝ)/p := by
    rw [le_div_iff₀ (by linarith : (0:ℝ) < p),← sq]
    have h := (mem_filter.mp hp).2.2.2.1
    exact_mod_cast (show p^2 ≤ n by omega)
  have hm : ((n/p+1:ℕ):ℝ) ≤ 2*((n:ℝ)/p) := by
    rw [Nat.cast_add,Nat.cast_one]
    linarith [Nat.cast_div_le (m:=n) (n:=p) (α:=ℝ)]
  have hh := mul_le_mul_of_nonneg_right hb (sq_nonneg (Real.log n))
  have h1 := mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 2*((n/p+1:ℕ):ℝ))
  have h2 := mul_le_mul_of_nonneg_right hm (by linarith : 0 ≤ delta n)
  have h3 := le_mul_of_one_le_left (by positivity : 0 ≤ (n:ℝ)/p) hd
  linarith only [hh,h1,h2,h3,hpn,herr, show 0 ≤ (n:ℝ)/p by positivity]

end
end ProofGI06
end

section
open Finset Filter
open scoped Classical
open Conjectures.Goldbach.ShiftPairSieve.Foundation
open Conjectures.Goldbach.ShiftPairSieve.Foundation.OAI.Problem337
open Conjectures.Goldbach.ShiftPairSieve.Foundation.CentralSelberg

namespace ProofGI06
noncomputable section

lemma lowerZ {n p : ℕ} (hn : 1024 ≤ n) (hp : p ∈ J n) :
    (1:ℝ)/p ≤ Real.log n * z n p := by
  obtain ⟨hi,pr,_,hs,_⟩ := mem_filter.mp hp
  have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have h2 := pr.two_le
  have pp : (1:ℝ) < p := by exact_mod_cast pr.one_lt
  have hnp : (p:ℝ)^2 < n := by exact_mod_cast (show p^2 < n by omega)
  have hp0 : (0:ℝ) < p := by linarith
  have hlog := Real.log_lt_log (by positivity) hnp
  rw [Real.log_pow] at hlog
  norm_num at hlog
  have ha : a n p ≤ 1/2 := (div_le_iff₀ hl).mpr (by linarith)
  have hk : 0 ≤ k n p := Real.log_nonneg (by linarith)
  have hlp := Real.log_pos pp
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  unfold z
  rw [Real.log_div hn'.ne' hp0.ne']
  have hsub : 0 < Real.log n - Real.log p := by linarith
  field_simp
  nlinarith [mul_nonneg hl.le hk]

lemma totalPos {n : ℕ} (hn : 1024 ≤ n) (hm : Weights n) :
    0 < (∑ p ∈ J n, z n p) := by
  have h := hm.2.2.1
  have hh : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hp : 0 < (∑ p ∈ early n, z n p) :=
    pos_of_mul_pos_left (by linarith : 0 < (∑ p ∈ early n, z n p)*Real.log n) hh.le
  exact hp.trans_le (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun p h _ => (hm.1 p h).le))

lemma groupUpper {n : ℕ} {c : ℝ} (hc : 0 < c) (hn : 1024 ≤ n)
    (hm : Weights n) (hs : c*n ≤ s n*(Real.log n)^2)
    (hu : ∀ p ∈ J n, ((rows n p).card:ℝ) * Real.log n ^ 2 ≤
      74000 * delta n * ((n:ℝ)/p)) (i : ℕ) :
    H n i ≤ (1+148000/c) * delta n * s n * w n i := by
  let P := (J n).filter fun p => bin n p = i
  let L := Real.log n
  have hl : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hd : 1 ≤ delta n := by rw [delta_eq (by omega)]; exact singular_one_le n
  have hd' : 0 ≤ delta n := by linarith
  have h1 : H n i = ∑ p ∈ P, ((rows n p).card:ℝ) := by
    have eq : ((A n).filter fun h => h.1 ∈ P) =
        ((A n).filter fun h => bin n h.1 = i) := by
      ext h
      simp only [mem_filter,P]
      exact ⟨fun hh => ⟨hh.1,hh.2.2⟩, fun hh => ⟨hh.1,marked_mem n h hh.1,hh.2⟩⟩
    unfold H
    rw [← eq,← sum_card_fiberwise_eq_card_filter (A n) P Prod.fst, Nat.cast_sum]
    rfl
  have hb : H n i * L^2 ≤ 74000 * delta n * n * (L * mass n i) := by
    rw [h1,sum_mul]
    unfold mass
    rw [mul_sum,mul_sum]
    apply sum_le_sum
    intro p hp
    have hj := (mem_filter.mp hp).1
    refine (hu p hj).trans ?_
    rw [mul_assoc (74000 * delta n),← mul_one_div (n:ℝ)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (lowerZ hn hj) (Nat.cast_nonneg _)) (by positivity)
  have hz := totalPos hn hm
  have hw : 0 ≤ w n i := div_nonneg
    (sum_nonneg (fun p hp => (hm.1 p (mem_filter.mp hp).1).le)) hz.le
  have hm' : L * mass n i ≤ 2*w n i := by
    have h : (∑ p ∈ J n, z n p)*L ≤ 2 := by
      exact hm.2.2.2.2.2.trans (by norm_num)
    have eq : mass n i = (∑ p ∈ J n, z n p)*w n i := by
      unfold w
      rw [mul_div_cancel₀ _ hz.ne']
    rw [eq,mul_left_comm,← mul_assoc]
    exact mul_le_mul_of_nonneg_right h hw
  have hn' : (n:ℝ) ≤ s n * L^2 / c := (le_div_iff₀ hc).mpr (by rw [mul_comm]; exact hs)
  have hs0 : 0 ≤ s n := Nat.cast_nonneg _
  refine le_of_mul_le_mul_right (hb.trans ?_) (sq_pos_of_pos hl)
  calc
    _ ≤ 74000 * delta n * (s n * L^2 / c) * (2 * w n i) := by
      have hm0 : 0 ≤ L * mass n i := mul_nonneg hl.le
        (sum_nonneg (fun p hp => (hm.1 p (mem_filter.mp hp).1).le))
      gcongr
    _ = (148000/c) * delta n * s n * w n i * L^2 := by ring
    _ ≤ _ := by gcongr; linarith

end
end ProofGI06
end

section
namespace ProofGI06
open Finset Filter Real ErdosStraus.PrimeEstimates.Mertens
noncomputable section

private def mCut (n : ℕ) (t : ℝ) := primesUpTo ⌊Real.exp (t * Real.log n)⌋₊

private def mStrip (n : ℕ) (l u : ℝ) := mCut n u \ mCut n l

private lemma mCut_mem {p n : ℕ} {t : ℝ} :
    p ∈ mCut n t ↔ p.Prime ∧ log p ≤ t * log n := by
  rw [mCut, mem_primesUpTo, Nat.le_floor_iff (Real.exp_pos _).le]
  exact and_congr_right fun hp => (Real.log_le_iff_le_exp (by exact_mod_cast hp.pos)).symm

private lemma mStrip_mem {p n : ℕ} {l u : ℝ} :
    p ∈ mStrip n l u ↔ p.Prime ∧ l * log n < log p ∧ log p ≤ u * log n := by
  rw [mStrip, Finset.mem_sdiff, mCut_mem, mCut_mem]
  exact ⟨fun h => ⟨h.1.1, lt_of_not_ge fun h' => h.2 ⟨h.1.1,h'⟩, h.1.2⟩,
    fun h => ⟨⟨h.1,h.2.2⟩, fun h' => h.2.1.not_ge h'.2⟩⟩

private lemma mPowers {p n : ℕ} (hp : 0 < p) (hn : 0 < n) (i j : ℕ) :
    p^i ≤ n^j ↔ (i : ℝ) * log p ≤ (j : ℝ) * log n := by
  rw [← Real.log_pow, ← Real.log_pow, Real.log_le_log_iff (by positivity) (by positivity)]
  exact_mod_cast Iff.rfl

private lemma mSizes :
    0.1822 ≤ log ((2/5)/(1/3)) ∧ log ((2/5)/(1/3)) ≤ 0.1829 ∧
    log ((9/20)/(2/5)) ≤ 0.1179 ∧ log ((1/2)/(9/20)) ≤ 0.1059 := by
  have e := abs_le.mp (Real.abs_log_sub_add_sum_range_le
    (x := -1/5) (by norm_num) 6)
  have m := abs_le.mp (Real.abs_log_sub_add_sum_range_le
    (x := -1/8) (by norm_num) 5)
  have l := abs_le.mp (Real.abs_log_sub_add_sum_range_le
    (x := -1/9) (by norm_num) 5)
  norm_num [Finset.sum_range_succ] at e m l ⊢
  exact ⟨by linarith only [e.1],by linarith only [e.2],
    by linarith only [m.2],by linarith only [l.2]⟩

private lemma mEstimate :
    ∀ᶠ n : ℕ in atTop, ∀ l u : ℝ, 1/3 ≤ l → l ≤ u →
      |(∑ p ∈ mStrip n l u, 1/(p:ℝ)) - log (u/l)| ≤ 0.00002 ∧
      |(∑ p ∈ mStrip n l u, a n p / (p:ℝ)) - (u-l)| ≤ 0.00002 := by
  obtain ⟨C, _, hf⟩ := mertensFirst
  obtain ⟨D, _, hs⟩ := mertensSecond
  have htop : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [htop.eventually (eventually_ge_atTop 6),
    htop.eventually (eventually_ge_atTop (100000*C)),
    htop.eventually (eventually_ge_atTop (300000*D))] with n hn hC hD
  have hL : 0 < log (n:ℝ) := by linarith only [hn]
  have hc : ∀ t : ℝ, 1/3 ≤ t →
      |(∑ p ∈ mCut n t, 1/(p:ℝ)) -
        (log t + log (log n) + mertensSecondConstant)| ≤ 0.00001 ∧
      |(∑ p ∈ mCut n t, a n p / (p:ℝ)) - t| ≤ 0.00001 := by
    intro t ht
    have ht0 : 0 < t := by linarith only [ht]
    have htl := mul_le_mul_of_nonneg_right ht hL.le
    have hx : 2 ≤ Real.exp (t*log n) := by
      linarith only [htl, hn, Real.add_one_le_exp (t*log n)]
    have f := hf _ hx
    have g := hs _ hx
    rw [Real.log_exp] at f g
    rw [Real.log_mul ht0.ne' hL.ne'] at g
    constructor
    · apply g.trans
      rw [div_le_iff₀ (mul_pos ht0 hL)]
      linarith only [hD,htl]
    · have he : (∑ p ∈ mCut n t, a n p / (p:ℝ)) =
          (∑ p ∈ mCut n t, log (p:ℝ) / p) / log n := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun p _ => div_right_comm _ _ _
      rw [he, div_sub' hL.ne', mul_comm (log (n:ℝ)) t, abs_div, abs_of_pos hL, div_le_iff₀ hL]
      apply f.trans
      linarith only [hC]
  intro l u hl hu
  have hl0 : 0 < l := by linarith only [hl]
  have hu0 := hl0.trans_le hu
  obtain ⟨g₁,f₁⟩ := hc l hl
  obtain ⟨g₂,f₂⟩ := hc u (hl.trans hu)
  have hsub : mCut n l ⊆ mCut n u := by
    intro p hp
    rw [mCut_mem] at hp ⊢
    exact ⟨hp.1,hp.2.trans (mul_le_mul_of_nonneg_right hu hL.le)⟩
  rw [mStrip, sum_sdiff_eq_sub hsub, sum_sdiff_eq_sub hsub, Real.log_div hu0.ne' hl0.ne']
  rw [abs_le] at g₁ g₂ f₁ f₂
  constructor
  · rw [abs_le]
    constructor <;> linarith only [g₁,g₂]
  · rw [abs_le]
    constructor <;> linarith only [f₁,f₂]

private lemma mBands {n : ℕ} (hn : 0 < n) (hl : 3000000 ≤ log (n:ℝ)) :
    early n = mStrip n (1/3) (2/5) \ n.primeFactors ∧
    mid n ⊆ mStrip n (2/5) (9/20) ∧ last n ⊆ mStrip n (9/20) (1/2) := by
  have h3 : ∀ p : ℕ, p.Prime → (n < p^3 ↔ (1/3) * log n < log p) := by
    intro p hp
    have h := mPowers hp.pos hn 3 1
    norm_num at h
    rw [← not_le, h]
    constructor <;> intro hh <;> linarith only [hh]
  have h5 : ∀ p : ℕ, p.Prime → (p^5 ≤ n^2 ↔ log p ≤ (2/5) * log n) := by
    intro p hp
    have h := mPowers hp.pos hn 5 2
    norm_num at h
    rw [h]
    constructor <;> intro hh <;> linarith only [hh]
  have h20 : ∀ p : ℕ, p.Prime → (p^20 ≤ n^9 ↔ log p ≤ (9/20) * log n) := by
    intro p hp
    have h := mPowers hp.pos hn 20 9
    norm_num at h
    rw [h]
    constructor <;> intro hh <;> linarith only [hh]
  refine ⟨?_,?_,?_⟩
  · ext p
    rw [early, Finset.mem_filter, J, Finset.mem_filter, Finset.mem_Icc,
      Finset.mem_sdiff, mStrip_mem, Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨_,hp,hp3,_,hnd⟩,hp5⟩
      exact ⟨⟨hp,(h3 p hp).mp hp3,(h5 p hp).mp hp5⟩,fun h => hnd h.2.1⟩
    · rintro ⟨⟨hp,hp3,hp5⟩,hnd⟩
      have hp0 := hp.pos
      have hp2 : 2*p^2 < n := by
        have h : 2*(p:ℝ)^2 < n := by
          rw [← Real.log_lt_log_iff (by positivity) (by positivity),
            Real.log_mul (by norm_num) (by positivity),Real.log_pow]
          norm_num
          linarith only [hp5,hl,Real.log_two_lt_d9]
        exact_mod_cast h
      exact ⟨⟨⟨hp.two_le,by nlinarith⟩,hp,(h3 p hp).mpr hp3,hp2,
        fun hd => hnd ⟨hp,hd,hn.ne'⟩⟩,(h5 p hp).mpr hp5⟩
  · intro p hp
    rw [mid, Finset.mem_filter, late, Finset.mem_filter, J, Finset.mem_filter] at hp
    obtain ⟨⟨⟨_,hp,_,_,_⟩,hp5⟩,hp20⟩ := hp
    exact mStrip_mem.mpr ⟨hp,lt_of_not_ge (fun h => hp5.not_ge ((h5 p hp).mpr h)),
      (h20 p hp).mp hp20⟩
  · intro p hp
    rw [last, Finset.mem_filter, late, Finset.mem_filter, J, Finset.mem_filter] at hp
    obtain ⟨⟨⟨_,hp,_,hp2,_⟩,_⟩,hp20⟩ := hp
    have h := mPowers hp.pos hn 2 1
    norm_num at h
    have h' := h.mp (by omega)
    exact mStrip_mem.mpr ⟨hp,lt_of_not_ge (fun h => hp20.not_ge ((h20 p hp).mpr h)),
      by linarith only [h']⟩

private lemma mLoss {n : ℕ} (hn : 0 < n) (hl : 3000000 ≤ log (n:ℝ))
    (S : Finset ℕ) (hs : S ⊆ mStrip n (1/3) (2/5)) (hd : S ⊆ n.primeFactors) :
    (∑ p ∈ S, 1/(p:ℝ)) ≤ 0.00001 ∧
    (∑ p ∈ S, a n p / (p:ℝ)) ≤ 0.00001 := by
  have hL : 0 < log (n:ℝ) := by linarith only [hl]
  have hmass : (S.card:ℝ) * (1/3 * log (n:ℝ)) ≤ log (n:ℝ) := by
    calc
      _ = ∑ _p ∈ S, (1/3 * log (n:ℝ)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ S, log (p:ℝ) :=
        sum_le_sum fun p hp => (mStrip_mem.mp (hs hp)).2.1.le
      _ ≤ ∑ p ∈ n.primeFactors, log (p:ℝ) := by
        apply sum_le_sum_of_subset_of_nonneg hd
        intro p hp _
        exact Real.log_nonneg (by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.one_le)
      _ = log ((∏ p ∈ n.primeFactors, p : ℕ):ℝ) := by
        rw [Nat.cast_prod, Real.log_prod]
        intro p hp
        exact_mod_cast (Nat.mem_primeFactors.mp hp).1.ne_zero
      _ ≤ log (n:ℝ) := by
        apply Real.log_le_log
        · exact_mod_cast (Nat.pos_of_dvd_of_pos (Nat.prod_primeFactors_dvd n) hn)
        · exact_mod_cast Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)
  have hcard : (S.card:ℝ) ≤ 3 := by
    apply le_of_mul_le_mul_right _ hL
    linarith only [hmass]
  have hsum : (∑ p ∈ S, 1/(p:ℝ)) ≤ 0.00001 := by
    calc
      _ ≤ ∑ _p ∈ S, (1/1000000:ℝ) := by
        apply sum_le_sum
        intro p hp
        apply one_div_le_one_div_of_le (by norm_num)
        have h := (mStrip_mem.mp (hs hp)).2.1
        have hp0 : 0 < (p:ℝ) := by exact_mod_cast (mStrip_mem.mp (hs hp)).1.pos
        linarith only [h,hl,Real.log_le_sub_one_of_pos hp0]
      _ ≤ 0.00001 := by
        rw [sum_const,nsmul_eq_mul]
        linarith only [hcard]
  refine ⟨hsum, le_trans ?_ hsum⟩
  apply Finset.sum_le_sum
  intro p hp
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [a, div_le_iff₀ hL]
  linarith only [(mStrip_mem.mp (hs hp)).2.2,hL]

lemma mert : ∀ᶠ n : ℕ in Filter.atTop, Mert n := by
  have htop : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (0 : ℕ), htop.eventually (eventually_ge_atTop 3000000),
    mEstimate] with n hn hl hest
  obtain ⟨he,hm,ht⟩ := mBands hn hl
  obtain ⟨hec,hea⟩ := hest (1/3) (2/5) (by norm_num) (by norm_num)
  have hmc := (hest (2/5) (9/20) (by norm_num) (by norm_num)).1
  have htc := (hest (9/20) (1/2) (by norm_num) (by norm_num)).1
  have he' : early n ⊆ mStrip n (1/3) (2/5) := by
    rw [he]
    exact Finset.sdiff_subset
  have hdiff : mStrip n (1/3) (2/5) \ early n ⊆ n.primeFactors := by
    intro p hp
    rw [Finset.mem_sdiff,he,Finset.mem_sdiff] at hp
    exact by_contra fun h => hp.2 ⟨hp.1,h⟩
  obtain ⟨hlo,hlo'⟩ := mLoss hn hl _ Finset.sdiff_subset hdiff
  rw [Finset.sum_sdiff_eq_sub he'] at hlo hlo'
  obtain ⟨e₁,e₂,m₁,l₁⟩ := mSizes
  rw [abs_le] at hec hea hmc htc
  refine ⟨by linarith only [hec.1,e₁,hlo],?_,?_,?_,by linarith only [hea.1,hlo']⟩
  · apply (Finset.sum_le_sum_of_subset_of_nonneg he' (fun _ _ _ => by positivity)).trans
    linarith only [hec.2,e₂]
  · apply (Finset.sum_le_sum_of_subset_of_nonneg hm (fun _ _ _ => by positivity)).trans
    linarith only [hmc.2,m₁]
  · apply (Finset.sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => by positivity)).trans
    linarith only [htc.2,l₁]

end
end ProofGI06
end

section
open Finset

namespace ProofGI06

private lemma log_chord {t : ℝ} (ht : 1 ≤ t) :
    2 * (t - 1) / (t + 1) ≤ Real.log t := by
  have ht' : 0 < t + 1 := by linarith
  have hr : (1 + (t-1)/(t+1)) / (1 - (t-1)/(t+1)) = t := by
    have hd : 0 < 1 - (t-1)/(t+1) := by
      rw [sub_pos, div_lt_iff₀ ht']
      linarith
    apply (div_eq_iff hd.ne').mpr
    field_simp
    ring
  have h := Real.sum_range_le_log_div (x := (t-1)/(t+1))
    (div_nonneg (by linarith) ht'.le) ((div_lt_iff₀ ht').mpr (by linarith)) 1
  rw [hr] at h
  norm_num at h
  rw [mul_div_assoc]
  linarith

private lemma log_tangent {t a b : ℝ} (ht : 0 < t) (ha : 0 < a)
    (h : Real.log a ≤ b) : 1 + Real.log t ≤ b + t / a := by
  have h' := Real.log_le_sub_one_of_pos (div_pos ht ha)
  rw [Real.log_div ht.ne' ha.ne'] at h'
  linarith

private lemma early_bound {a : ℝ} (ha : 1/3 ≤ a) (hb : a ≤ 2/5) :
    let k := Real.log (3-4*a)
    2.22 ≤ (1+k)/(1-a) ∧ (1+k)/(1-a) ≤ 3 ∧
      0.24 ≤ k/(1+k) ∧ k/(1+k) ≤ 0.35 ∧
      (1+k)/(1-a)*(3*(k/(1+k))-0.96) ≤ 3.05-8.5*a := by
  intro k
  have h₁ : 0 < 1-a := by linarith
  have h₂ : 0 < 3-4*a+1 := by linarith
  have hlow : 2.22*(1-a)-1 ≤ k := by
    apply le_trans _ (log_chord (by linarith : 1 ≤ 3-4*a))
    rw [le_div_iff₀ h₂]
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
  have hlog : Real.log (3/2) ≤ 5/12 := by
    have h := Real.log_div_le_sum_range_add (x := 1/5) (by norm_num) (by norm_num) 1
    norm_num [sum_range_succ] at h
    linarith
  have htop : 1 + k ≤ 5/12 + (3-4*a) / (3/2) :=
    log_tangent (by linarith) (by norm_num) hlog
  have h₃ : 0 < 1+k := by linarith
  refine ⟨(le_div_iff₀ h₁).mpr (by linarith), (div_le_iff₀ h₁).mpr (by linarith),
    (le_div_iff₀ h₃).mpr (by linarith), (div_le_iff₀ h₃).mpr (by linarith), ?_⟩
  calc
    _ = (2.04*k - 0.96)/(1-a) := by field_simp; ring
    _ ≤ _ := by
      rw [div_le_iff₀ h₁]
      nlinarith only [htop, sq_nonneg (a-611/1700)]

private lemma late_low_bound {a : ℝ} (ha : 2/5 ≤ a) (hb : a ≤ 1/2) :
    (1 + Real.log (3-4*a))/(1-a) ≤ 2.23 := by
  have hlog : Real.log (7/5) ≤ 0.337 := by
    have h := Real.log_div_le_sum_range_add (x := 1/6) (by norm_num) (by norm_num) 2
    norm_num [sum_range_succ] at h
    linarith
  rw [div_le_iff₀ (by linarith : 0 < 1-a)]
  linarith [log_tangent (by linarith : 0 < 3-4*a) (by norm_num) hlog]

private lemma late_high_bound {a : ℝ} (ha : 9/20 ≤ a) (hb : a ≤ 1/2) :
    (1 + Real.log (3-4*a))/(1-a) ≤ 2.16 := by
  have hlog : Real.log (6/5) ≤ 0.184 := by
    have h := Real.log_div_le_sum_range_add (x := 1/11) (by norm_num) (by norm_num) 1
    norm_num [sum_range_succ] at h
    linarith
  rw [div_le_iff₀ (by linarith : 0 < 1-a)]
  linarith [log_tangent (by linarith : 0 < 3-4*a) (by norm_num) hlog]

private lemma pow_logs {p q b c : ℕ} (hp : 0 < p) (h : p^b ≤ q^c) :
    (b : ℝ) * Real.log p ≤ (c : ℝ) * Real.log q := by
  rw [← Real.log_pow, ← Real.log_pow]
  exact Real.log_le_log (by positivity) (by exact_mod_cast h)

private lemma normalized {n p : ℕ} (hn : 1024 ≤ n) (hp : p ∈ J n) :
    0 < p ∧ 1/3 ≤ a n p ∧ a n p ≤ 1/2 ∧
    z n p * Real.log n = (1+k n p)/(1-a n p) * (1/(p:ℝ)) ∧ 0 < z n p := by
  have hp' : 0 < p := (mem_filter.mp hp).2.1.pos
  have hn' : 1 < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hl := Real.log_pos hn'
  have h₁ := pow_logs (b := 1) (c := 3) (p := n) (q := p) (by omega)
    (by simpa using (mem_filter.mp hp).2.2.1.le)
  have h₂ := pow_logs (b := 2) (c := 1) (q := n) hp' (by
    have := (mem_filter.mp hp).2.2.2.1
    rw [pow_one]
    omega)
  norm_num at h₁ h₂
  have hlo : 1/3 ≤ a n p := (le_div_iff₀ hl).mpr (by linarith)
  have hhi : a n p ≤ 1/2 := (div_le_iff₀ hl).mpr (by linarith)
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp'
  refine ⟨hp', hlo, hhi, ?_, ?_⟩
  · have hc : Real.log n - Real.log p = (1-a n p)*Real.log n := by
      rw [a]
      field_simp
    rw [z, Real.log_div (by linarith) hpR.ne', hc]
    have hpos : 0 < 1-a n p := by linarith
    field_simp
  · have hk : 0 ≤ k n p := Real.log_nonneg (by linarith : 1 ≤ 3-4*a n p)
    rw [z, Real.log_div (by linarith) hpR.ne']
    exact div_pos (by linarith) (mul_pos hpR (by linarith))

private lemma weight_upper {n : ℕ} (hn : 1024 ≤ n) {S : Finset ℕ} {b : ℝ}
    (hs : S ⊆ J n) (h : ∀ p ∈ S, (1+k n p)/(1-a n p) ≤ b) :
    (∑ p ∈ S, z n p) * Real.log n ≤ b * ∑ p ∈ S, 1/(p:ℝ) := by
  rw [sum_mul, mul_sum]
  apply sum_le_sum
  intro p hp
  rw [(normalized hn (hs hp)).2.2.2.1]
  exact mul_le_mul_of_nonneg_right (h p hp) (by positivity)

set_option maxHeartbeats 500000 in
lemma weights {n : ℕ} (hn : 1024 ≤ n) (hm : Mert n) : Weights n := by
  obtain ⟨he₁, he₂, hm₁, hl₁, hlog⟩ := hm
  have hln := Real.log_pos (by exact_mod_cast (by omega : 1 < n) : 1 < (n : ℝ))
  have hearly (p : ℕ) (hp : p ∈ early n) :
      2.22 ≤ (1+k n p)/(1-a n p) ∧ (1+k n p)/(1-a n p) ≤ 3 ∧
      0.24 ≤ k n p/(1+k n p) ∧ k n p/(1+k n p) ≤ 0.35 ∧
      (1+k n p)/(1-a n p)*(3*(k n p/(1+k n p))-0.96) ≤ 3.05-8.5*a n p := by
    obtain ⟨hj, hh⟩ := mem_filter.mp hp
    obtain ⟨hpos, hlo, _⟩ := normalized hn hj
    have h := pow_logs hpos hh
    norm_num at h
    exact early_bound hlo ((div_le_iff₀ hln).mpr (by linarith))
  have hmid := weight_upper (S := mid n) (b := 2.23) hn
    ((filter_subset _ _).trans (filter_subset _ _)) (by
      intro p hp
      obtain ⟨hj, hh⟩ := mem_filter.mp (mem_filter.mp hp).1
      have h := pow_logs (by omega : 0 < n) hh.le
      norm_num at h
      exact late_low_bound ((le_div_iff₀ hln).mpr (by linarith))
        (normalized hn hj).2.2.1)
  have hlast := weight_upper (S := last n) (b := 2.16) hn
    ((filter_subset _ _).trans (filter_subset _ _)) (by
      intro p hp
      obtain ⟨hj, hh⟩ := mem_filter.mp hp
      have h := pow_logs (by omega : 0 < n) hh.le
      norm_num at h
      exact late_high_bound ((le_div_iff₀ hln).mpr (by linarith))
        (normalized hn (mem_filter.mp hj).1).2.2.1)
  have hlate : (∑ p ∈ late n, z n p) * Real.log n ≤ 0.493 := by
    have hsplit : (∑ p ∈ mid n, z n p) + (∑ p ∈ last n, z n p) = ∑ p ∈ late n, z n p := by
      rw [show last n = (late n).filter (fun p => ¬ p^20 ≤ n^9) by ext; simp [last]]
      exact sum_filter_add_sum_filter_not (late n) (fun p => p^20 ≤ n^9) (z n)
    rw [← hsplit, add_mul]
    linarith only [hmid, hlast, hm₁, hl₁]
  refine ⟨fun p hp => (normalized hn hp).2.2.2.2,
    fun p hp => ⟨(hearly p hp).2.2.1, (hearly p hp).2.2.2.1⟩, ?_, hlate, ?_, ?_⟩
  · apply le_trans (b := 2.22 * ∑ p ∈ early n, 1/(p:ℝ)) (by linarith only [he₁])
    rw [sum_mul, mul_sum]
    refine sum_le_sum fun p hp => ?_
    rw [(normalized hn (mem_filter.mp hp).1).2.2.2.1]
    exact mul_le_mul_of_nonneg_right (hearly p hp).1 (by positivity)
  · apply le_trans (b := 3.05 * (∑ p ∈ early n, 1/(p:ℝ)) -
        8.5 * (∑ p ∈ early n, a n p / (p:ℝ))) _ (by linarith only [he₂, hlog])
    rw [mul_sum, mul_sum, ← sum_sub_distrib, sum_mul, mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_le_sum fun p hp => ?_
    calc
      _ = (z n p * Real.log n) * (3*(k n p/(1+k n p))-0.96) := by ring
      _ = (1+k n p)/(1-a n p) * (3*(k n p/(1+k n p))-0.96) * (1/(p:ℝ)) := by
          rw [(normalized hn (mem_filter.mp hp).1).2.2.2.1]
          ring
      _ ≤ (3.05-8.5*a n p) * (1/(p:ℝ)) :=
          mul_le_mul_of_nonneg_right (hearly p hp).2.2.2.2 (by positivity)
      _ = _ := by ring
  · have he := weight_upper (S := early n) (b := 3) hn (filter_subset _ _)
      (fun p hp => (hearly p hp).2.1)
    have hsplit : (∑ p ∈ early n, z n p) + (∑ p ∈ late n, z n p) = ∑ p ∈ J n, z n p := by
      rw [show late n = (J n).filter (fun p => ¬ p^5 ≤ n^2) by ext; simp [late]]
      exact sum_filter_add_sum_filter_not (J n) (fun p => p^5 ≤ n^2) (z n)
    rw [← hsplit, add_mul]
    linarith only [he, he₂, hlate]

end ProofGI06
end

section
open Finset
open scoped Classical
namespace ProofGI06
noncomputable section


private def evenBinSet (n : ℕ) := (I n).filter Even
private def oddBinSet (n : ℕ) := (I n).filter fun i => ¬ Even i
private def weightedPart (n i : ℕ) :=
  ∑ p ∈ (J n).filter (fun p => bin n p = i), z n p * (k n p/(1+k n p))
private def penalty (n : ℕ) (C : ℝ) (i : ℕ) :=
  if i ∈ bad n then 13 * C * delta n * s n * w n i else 0

private lemma bin_even_test (n p : ℕ) : Even (bin n p) ↔ p^5 ≤ n^2 := by
  by_cases h : p^5 ≤ n^2 <;> simp [bin, h]

private lemma even_membership {n p : ℕ} (hp : p ∈ J n) :
    bin n p ∈ evenBinSet n ↔ p^5 ≤ n^2 := by
  have hi : bin n p ∈ I n := mem_image_of_mem _ hp
  simp only [evenBinSet, mem_filter, hi, true_and, bin_even_test]

private lemma odd_membership {n p : ℕ} (hp : p ∈ J n) :
    bin n p ∈ oddBinSet n ↔ n^2 < p^5 := by
  have hi : bin n p ∈ I n := mem_image_of_mem _ hp
  simp only [oddBinSet, mem_filter, hi, true_and, bin_even_test, not_le]

private lemma regroup_counts {n : ℕ} (ha : ∀ x ∈ A n, x.1 ∈ J n) :
    (∑ i ∈ evenBinSet n, H n i) = ((E n).card : ℝ) ∧
    (∑ i ∈ oddBinSet n, H n i) = ((U n).card : ℝ) ∧
    (∑ i ∈ evenBinSet n, B n i) = ((D n).card : ℝ) := by
  have hE : (A n).filter (fun x => bin n x.1 ∈ evenBinSet n) = E n := by
    exact filter_congr fun x hx => even_membership (ha x hx)
  have hU : (A n).filter (fun x => bin n x.1 ∈ oddBinSet n) = U n := by
    exact filter_congr fun x hx => odd_membership (ha x hx)
  have hD : (D n).filter (fun x => bin n x.1 ∈ evenBinSet n) = D n := by
    apply filter_true_of_mem
    intro x hx
    have hxE : x ∈ E n := (mem_filter.mp hx).1
    exact (even_membership (ha x (mem_filter.mp hxE).1)).mpr (mem_filter.mp hxE).2
  refine ⟨?_, ?_, ?_⟩
  · have h := sum_card_fiberwise_eq_card_filter (A n) (evenBinSet n) (fun x => bin n x.1)
    rw [hE] at h
    unfold H
    exact_mod_cast h
  · have h := sum_card_fiberwise_eq_card_filter (A n) (oddBinSet n) (fun x => bin n x.1)
    rw [hU] at h
    unfold H
    exact_mod_cast h
  · have h := sum_card_fiberwise_eq_card_filter (D n) (evenBinSet n) (fun x => bin n x.1)
    rw [hD] at h
    unfold B
    exact_mod_cast h

private lemma regroup_masses (n : ℕ) :
    (∑ i ∈ evenBinSet n, mass n i) = ∑ p ∈ early n, z n p ∧
    (∑ i ∈ oddBinSet n, mass n i) = ∑ p ∈ late n, z n p ∧
    (∑ i ∈ evenBinSet n, weightedPart n i) =
        ∑ p ∈ early n, z n p * (k n p/(1+k n p)) := by
  have hE : (J n).filter (fun p => bin n p ∈ evenBinSet n) = early n :=
    filter_congr fun _ hp => even_membership hp
  have hU : (J n).filter (fun p => bin n p ∈ oddBinSet n) = late n :=
    filter_congr fun _ hp => odd_membership hp
  refine ⟨?_, ?_, ?_⟩
  · unfold mass
    rw [sum_fiberwise_eq_sum_filter, hE]
  · unfold mass
    rw [sum_fiberwise_eq_sum_filter, hU]
  · unfold weightedPart
    rw [sum_fiberwise_eq_sum_filter, hE]

private lemma fiber_mass_pos {n i : ℕ} (hm : Weights n) (hi : i ∈ I n) :
    0 < mass n i := by
  obtain ⟨p, hp, hpi⟩ := mem_image.mp hi
  exact sum_pos (fun x hx => hm.1 x (mem_filter.mp hx).1)
    ⟨p, mem_filter.mpr ⟨hp,hpi⟩⟩

private lemma eta_estimate {n i : ℕ} (hm : Weights n) (hi : i ∈ I n) (he : Even i) :
    0.24 ≤ eta n i ∧ eta n i ≤ 0.35 := by
  have hM := fiber_mass_pos hm hi
  have hq (p : ℕ) (hp : p ∈ (J n).filter (fun p => bin n p = i)) :
      0.24 * z n p ≤ z n p * (k n p/(1+k n p)) ∧
      z n p * (k n p/(1+k n p)) ≤ 0.35 * z n p := by
    obtain ⟨hj,hb⟩ := mem_filter.mp hp
    have hp' : p ∈ early n := mem_filter.mpr ⟨hj, (bin_even_test _ _).mp (hb.symm ▸ he)⟩
    obtain ⟨h₁,h₂⟩ := hm.2.1 p hp'
    have hz := (hm.1 p hj).le
    rw [mul_comm (z n p)]
    exact ⟨mul_le_mul_of_nonneg_right h₁ hz, mul_le_mul_of_nonneg_right h₂ hz⟩
  unfold eta
  rw [le_div_iff₀ hM, div_le_iff₀ hM]
  unfold mass
  rw [mul_sum, mul_sum]
  exact ⟨sum_le_sum fun p hp => (hq p hp).1, sum_le_sum fun p hp => (hq p hp).2⟩

private lemma good_even_estimate {t b h x : ℝ} (hx : 0 ≤ x)
    (ht : 0.24 ≤ t ∧ t ≤ 0.35) (hh : 100 * |h - x| ≤ 3 * x)
    (hb : 100 * |b - t * h| ≤ h) :
    3 * b - h ≤ (3*t - 0.96) * x := by
  have hmin : 0.97 * x ≤ h := by linarith only [hh, neg_le_abs (h - x)]
  have hmax : h ≤ 1.03 * x := by linarith only [hh, le_abs_self (h - x)]
  have hp : 3 * b - h ≤ (3*t - 0.97)*h := by
    linarith only [hb, le_abs_self (b - t*h)]
  by_cases hn : 3*t - 0.97 ≤ 0
  · refine hp.trans ((mul_le_mul_of_nonpos_left hmin hn).trans ?_)
    linarith only [hx, mul_le_mul_of_nonneg_right ht.1 hx]
  · refine hp.trans ((mul_le_mul_of_nonneg_left hmax (le_of_not_ge hn)).trans ?_)
    linarith only [hx, mul_le_mul_of_nonneg_right ht.2 hx]

private lemma local_bin_estimates {n i : ℕ} {C : ℝ} (hC : 1 ≤ C)
    (hm : Weights n) (hs : 0 < s n) (hd : 1 ≤ delta n)
    (hz : 0 < ∑ p ∈ J n, z n p) (hi : i ∈ I n)
    (hu : H n i ≤ C * delta n * s n * w n i) :
    -13 * H n i ≤ -12.61 * (s n * w n i) + penalty n C i ∧
    10 * H n i ≤ 10.3 * (s n * w n i) + penalty n C i ∧
    (Even i → 3 * B n i - H n i ≤ (3 * eta n i - 0.96) * (s n * w n i) + penalty n C i) := by
  have hw : 0 < w n i := div_pos (fiber_mass_pos hm hi) hz
  have hx := (mul_pos hs hw).le
  by_cases hbad : i ∈ bad n
  · have hdom : s n * w n i ≤ C * delta n * s n * w n i := by
      have hc := one_le_mul_of_one_le_of_one_le hC hd
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hs.le hc) hw.le
    have hH : 0 ≤ H n i := Nat.cast_nonneg _
    have hB : B n i ≤ H n i := by
      apply Nat.cast_le.mpr
      apply card_le_card
      intro x hx'
      have hD := (mem_filter.mp hx').1
      have hE := (mem_filter.mp hD).1
      exact mem_filter.mpr ⟨(mem_filter.mp hE).1, (mem_filter.mp hx').2⟩
    unfold penalty
    simp only [hbad, ↓reduceIte]
    refine ⟨by linarith only [hdom, hx, hH], by linarith only [hu, hx, hdom], ?_⟩
    intro he
    have hη := (eta_estimate hm hi he).1
    linarith only [hB, hu, hdom, hx, mul_le_mul_of_nonneg_right hη hx]
  · have hg : ¬ (100 * |H n i - s n*w n i| > 3*s n*w n i ∨
        (Even i ∧ 100 * |B n i - eta n i * H n i| > H n i)) :=
      fun h => hbad (mem_filter.mpr ⟨hi,h⟩)
    have hH : 100 * |H n i - s n*w n i| ≤ 3 * (s n*w n i) := by
      rw [← mul_assoc]
      exact le_of_not_gt (fun h => hg (.inl h))
    unfold penalty
    simp only [hbad, ↓reduceIte, add_zero]
    refine ⟨?_, ?_, ?_⟩
    · linarith only [hH, neg_le_abs (H n i - s n * w n i)]
    · linarith only [hH, le_abs_self (H n i - s n * w n i)]
    · intro he
      exact good_even_estimate hx (eta_estimate hm hi he) hH
        (le_of_not_gt fun h => hg (.inr ⟨he,h⟩))

private lemma regroup_scales {n : ℕ} (hm : Weights n) :
    let t := s n / (∑ p ∈ J n, z n p)
    (∑ i ∈ evenBinSet n, s n * w n i) = t * (∑ p ∈ early n, z n p) ∧
    (∑ i ∈ oddBinSet n, s n * w n i) = t * (∑ p ∈ late n, z n p) ∧
    (∑ i ∈ evenBinSet n, (3 * eta n i - 0.96) * (s n * w n i)) =
      t * (3 * (∑ p ∈ early n, z n p * (k n p/(1+k n p))) - 0.96 * (∑ p ∈ early n, z n p)) := by
  intro t
  obtain ⟨he,hu,hd⟩ := regroup_masses n
  have hsw (i : ℕ) : s n * w n i = t * mass n i := by
    unfold w t
    ring
  refine ⟨?_, ?_, ?_⟩
  · simp_rw [hsw, ← mul_sum, he]
  · simp_rw [hsw, ← mul_sum, hu]
  · rw [← he, ← hd, mul_sum, mul_sum, ← sum_sub_distrib, mul_sum]
    apply sum_congr rfl
    intro i hi
    have hM := (fiber_mass_pos hm (mem_filter.mp hi).1).ne'
    rw [hsw]
    change (3 * (weightedPart n i / mass n i) - 0.96) * (t * mass n i) = _
    field_simp

private lemma penalty_total (n : ℕ) (C : ℝ) :
    (∑ i ∈ evenBinSet n, penalty n C i) + (∑ i ∈ oddBinSet n, penalty n C i) =
      13 * C * delta n * s n * (∑ i ∈ bad n, w n i) := by
  unfold evenBinSet oddBinSet
  rw [sum_filter_add_sum_filter_not]
  unfold penalty
  rw [← sum_filter, ← mul_sum]
  have h : (I n).filter (fun i => i ∈ bad n) = bad n := by
    ext i
    simp [bad]
  rw [h]

private lemma mass_contradiction {C Z S L v M : ℝ} (hC : 1 ≤ C) (hZ : 0 < Z) (hS : 0 < S)
    (hL : 0 < L) (hz : Z * L ≤ 1.05) (hv : v * L ≤ -0.007)
    (hr : 0 < S / Z * v + 13 * C * S * M) :
    1 / (2000*C) ≤ M := by
  have h : 0 < v * L + 13 * (M*C) * (Z * L) := by
    apply pos_of_mul_pos_right _ hS.le
    have h' := mul_pos (mul_pos hr hZ) hL
    convert h' using 1
    field_simp
  have hc : 0 < C := lt_of_lt_of_le zero_lt_one hC
  rw [div_le_iff₀ (by positivity)]
  by_contra! he
  have h' := mul_le_mul_of_nonneg_right he.le (mul_pos hZ hL).le
  linarith only [h, h', hz, hv]

theorem endGI {n : ℕ} {C : ℝ} (hC : 1 ≤ C) (hl : 0 < Real.log n) (hm : Weights n)
    (ha : ∀ x ∈ A n, x.1 ∈ J n) (hs : 0 < s n) (hd : 1 ≤ delta n)
    (hu : ∀ i ∈ I n, H n i ≤ C * delta n * s n * w n i)
    (hcase : 13*(E n).card < 10*(U n).card ∨ (E n).card < 3*(D n).card) :
    1 / (2000*C) ≤ delta n * (∑ i ∈ bad n, w n i) := by
  have hz : 0 < ∑ p ∈ J n, z n p := by
    have hA : (A n).Nonempty := card_pos.mp (by unfold s at hs; exact_mod_cast hs)
    obtain ⟨x,hx⟩ := hA
    exact sum_pos hm.1 ⟨x.1,ha x hx⟩
  have hbin (i : ℕ) (hi : i ∈ I n) := local_bin_estimates hC hm hs hd hz hi (hu i hi)
  obtain ⟨hE,hU,hD⟩ := regroup_counts ha
  obtain ⟨hWe,hWu,hWd⟩ := regroup_scales hm
  have hP := penalty_total n C
  obtain ⟨he, hu', hv, hZ⟩ := hm.2.2
  rcases hcase with hcase | hcase
  · have h1 := sum_le_sum (s := evenBinSet n)
      (fun i hi => (hbin i (mem_filter.mp hi).1).1)
    have h2 := sum_le_sum (s := oddBinSet n)
      (fun i hi => (hbin i (mem_filter.mp hi).1).2.1)
    rw [← mul_sum, hE, sum_add_distrib, ← mul_sum, hWe] at h1
    rw [← mul_sum, hU, sum_add_distrib, ← mul_sum, hWu] at h2
    have hc : 13*((E n).card : ℝ) < 10*((U n).card : ℝ) := by exact_mod_cast hcase
    refine mass_contradiction (v := 10.3 * (∑ p ∈ late n, z n p) -
      12.61 * (∑ p ∈ early n, z n p)) hC hz hs hl hZ ?_ ?_
    · linarith only [he,hu']
    · linarith only [h1,h2,hc,hP]
  · have h3 := sum_le_sum (s := evenBinSet n)
      (fun i hi => (hbin i (mem_filter.mp hi).1).2.2 (mem_filter.mp hi).2)
    rw [sum_sub_distrib, ← mul_sum, hD, hE, sum_add_distrib, hWd] at h3
    have hp : 0 ≤ (∑ i ∈ oddBinSet n, penalty n C i) := by
      apply sum_nonneg
      intro i hi
      have hW : 0 < w n i := div_pos (fiber_mass_pos hm (mem_filter.mp hi).1) hz
      have hc : 0 < C := zero_lt_one.trans_le hC
      have hδ : 0 < delta n := zero_lt_one.trans_le hd
      unfold penalty
      split <;> positivity
    have hc : ((E n).card : ℝ) < 3*((D n).card : ℝ) := by exact_mod_cast hcase
    exact mass_contradiction hC hz hs hl hZ hv (by linarith only [h3,hc,hP,hp])

end
end ProofGI06
end

open ProofGI06 Conjectures.Goldbach.ShiftPairSieve.Foundation.CentralSelberg

set_option maxHeartbeats 1200000 in
theorem Conjectures.TriangleLogSaving.Gi06 : (open scoped Classical in
∀ c : ℝ, 0 < c → ∃ δ : ℝ, 0 < δ ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 1024 ≤ n → Even n →
let A := ((Finset.Icc 2 n) ×ˢ (Finset.Icc 2 n)).filter fun a =>
 let p := a.1
 let u := a.2
 p.Prime ∧ n < p^3 ∧ p ≤ u ∧ n ≤ 4*(p*u) ∧ 2*(p*u) < n ∧
 (n-p*u).Prime ∧ n < u.minFac^4
let E := A.filter fun a => a.1^5 ≤ n^2
let U := A.filter fun a => n^2 < a.1^5
let D := E.filter fun a => ¬ a.2.Prime
let J := (Finset.Icc 2 n).filter fun p => p.Prime ∧ n < p^3 ∧ 2*p^2 < n ∧ ¬ p ∣ n
let bin := fun p : ℕ => 2*Nat.log 2 p + if p^5 ≤ n^2 then 0 else 1
let I := J.image bin
let a := fun p : ℕ => Real.log (p:ℝ)/Real.log n
let k := fun p : ℕ => Real.log (3-4*a p)
let z := fun p : ℕ => (1+k p)/((p:ℝ)*Real.log ((n:ℝ)/p))
let mass := fun i : ℕ => ∑ p ∈ J.filter (fun p => bin p = i), z p
let w := fun i : ℕ => mass i / (∑ p ∈ J, z p)
let η := fun i : ℕ => (∑ p ∈ J.filter (fun p => bin p = i), z p * (k p/(1+k p))) / mass i
let H := fun i : ℕ => ((A.filter (fun h => bin h.1 = i)).card:ℝ)
let B := fun i : ℕ => ((D.filter (fun h => bin h.1 = i)).card:ℝ)
let s := (A.card:ℝ)
let Δ := ∏ p ∈ (Finset.Icc 3 n).filter (fun p => p.Prime ∧ p ∣ n), ((p:ℝ)-1)/((p:ℝ)-2)
c*n ≤ s*(Real.log n)^2 → (13*E.card < 10*U.card ∨ E.card < 3*D.card) →
let bad := I.filter fun i => 100*|H i - s*w i| > 3*s*w i ∨ (Even i ∧ 100*|B i - η i * H i| > H i)
δ ≤ Δ*(∑ i ∈ bad, w i)) := by
  intro c hc
  let C := 1 + 148000/c
  have hC : 1 ≤ C := le_add_of_nonneg_right (by positivity)
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  refine ⟨1/(2000*C),by positivity,?_⟩
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (markedBound.and mert)
  refine ⟨N,?_⟩
  intro n hn h0 he _A _E _U _D _J _bin _I _a _k _z _mass _w _eta _H _B _s _Δ hsize hover _bad
  obtain ⟨hu,hm⟩ := hN n hn
  have hn' : 0 < n := by omega
  have hl := Real.log_pos (show (1:ℝ) < n by exact_mod_cast (show 1 < n by omega))
  have hw := weights h0 hm
  have hδ : 1 ≤ delta n := by rw [delta_eq hn']; exact singular_one_le n
  have hs : 0 < s n := by
    have hh : 0 < s n * (Real.log n)^2 := lt_of_lt_of_le (by positivity) hsize
    exact pos_of_mul_pos_left hh (sq_nonneg _)
  exact endGI hC hl hw (marked_mem n) hs hδ
    (fun i _ => groupUpper hc h0 hw hsize (hu hn' he) i) hover
