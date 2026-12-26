import Conjectures.Goldbach.Ogp06LocalLaw.Exchange.Factors
import Conjectures.Goldbach.Ogp01Maass.PhaseSieve

section
/-! Positive finite sums and the required uniformity over reduced residue classes. -/
noncomputable section
open Finset Filter MaassReduction
open scoped Classical
namespace OGP.Gain.Pairs

def index (h : ℤ) (n : ℕ) := ((n:ℤ) + h).natAbs

lemma index_pos {h : ℤ} {n : ℕ} (hn : 0 < (n:ℤ)+h) : index h n = ((n:ℤ)+h).toNat := by
  unfold index
  omega

lemma hit_index (h : ℤ) (n p : ℕ) : hit h n p = if p ∣ index h n then 1 else 0 := by
  unfold hit index
  exact if_congr Int.natCast_dvd rfl rfl

lemma count_hit (P : Finset ℕ) (h : ℤ) (n : ℕ) :
    count P (index h n) = ∑ p ∈ P, hit h n p := by
  simp only [count,hits,hit_index,← sum_filter,sum_const,nsmul_eq_mul,mul_one]

structure Sample where
  s : Finset ℕ
  w : ℕ → ℝ
  nn : ∀ n ∈ s, 0 ≤ w n

namespace Sample

def eval (A : Sample) (f : ℕ → ℝ) := ∑ n ∈ A.s, A.w n * f n

def total (A : Sample) := ∑ n ∈ A.s, A.w n

variable (A : Sample)

lemma pos : 0 ≤ A.total := sum_nonneg A.nn
lemma add (f g : ℕ → ℝ) : A.eval (fun n => f n + g n) = A.eval f + A.eval g := by
  simp only [eval,mul_add,sum_add_distrib]
lemma sub (f g : ℕ → ℝ) : A.eval (fun n => f n - g n) = A.eval f - A.eval g := by
  simp only [eval,mul_sub,sum_sub_distrib]
lemma const (x : ℝ) : A.eval (fun _ => x) = A.total * x := by
  rw [eval,total,sum_mul]
lemma mul (x : ℝ) (f : ℕ → ℝ) : A.eval (fun n => x * f n) = x * A.eval f := by
  rw [eval,eval,mul_sum]
  exact sum_congr rfl fun n _ => mul_left_comm _ _ _
lemma sum {ι : Type} (s : Finset ι) (f : ι → ℕ → ℝ) :
    A.eval (fun n => ∑ i ∈ s, f i n) = ∑ i ∈ s, A.eval (f i) := by
  simp only [eval,mul_sum]
  rw [sum_comm]
lemma le {f g : ℕ → ℝ} (h : ∀ n ∈ A.s, f n ≤ g n) : A.eval f ≤ A.eval g :=
  sum_le_sum fun n hn => mul_le_mul_of_nonneg_left (h n hn) (A.nn n hn)
lemma eq {f g : ℕ → ℝ} (h : ∀ n ∈ A.s, f n = g n) : A.eval f = A.eval g :=
  sum_congr rfl fun n hn => congrArg (A.w n * ·) (h n hn)
lemma bound {f : ℕ → ℝ} {b : ℝ} (h : ∀ n ∈ A.s, f n ≤ b) : A.eval f ≤ A.total*b :=
  (A.le (g := fun _ => b) h).trans_eq (A.const b)
lemma nonneg {f : ℕ → ℝ} (h : ∀ n ∈ A.s, 0 ≤ f n) : 0 ≤ A.eval f :=
  sum_nonneg fun n hn => mul_nonneg (A.nn n hn) (h n hn)

end Sample

def AP (N : ℕ) (Y : ℝ) (A : Sample) : Prop :=
  ∀ d : ℕ, 0 < d → d.Coprime N → (d:ℝ) ≤ Y → ∀ u v : (ZMod d)ˣ,
      |(∑ n ∈ A.s.filter (fun n : ℕ => (n:ZMod d) = u.val), A.w n) -
       (∑ n ∈ A.s.filter (fun n : ℕ => (n:ZMod d) = v.val), A.w n)| ≤ 1/Y^4

def Admissible (N : ℕ) (h : ℤ) (p : ℕ) := p.Prime ∧ p.Coprime N ∧ p.Coprime h.natAbs

variable {A : Sample} {N H p : ℕ} {Y : ℝ} {h : ℤ} {J : Finset ℕ}

lemma Admissible.prime (hp : Admissible N h p) : p.Prime := hp.1
lemma Admissible.not_shift (hp : Admissible N h p) : ¬(p:ℤ) ∣ h :=
  fun hd => hp.1.coprime_iff_not_dvd.mp hp.2.2 (Int.natCast_dvd.mp hd)

lemma AP.compare (ha : AP N Y A) (hp : ∀ p ∈ J, Admissible N h p)
    (hd : ((∏ p ∈ J, p : ℕ) : ℝ) ≤ Y) :
    |A.eval (fun n => ∏ p ∈ J, hit h n p) - A.eval (fun n => ∏ p ∈ J, Sift.rho n p)| ≤ 1/Y^4 :=
  Sift.ap_average (fun _ h => (hp _ h).1) (fun _ h => (hp _ h).not_shift)
    (ha _ (prod_pos fun _ h => (hp _ h).1.pos)
      (Nat.coprime_prod_left_iff.mpr fun _ h => (hp _ h).2.1) hd)

end OGP.Gain.Pairs
end
end

section
/-! Transfer the first two factorial moments to the averages over units. -/
noncomputable section
open Finset Filter MaassReduction MaassReduction.Sift
open scoped Classical
namespace OGP.Gain.Pairs

variable {N p q : ℕ} {h : ℤ} {Y : ℝ} {A : Sample} {P : Finset ℕ}

lemma AP.one (ha : AP N Y A) (hp : Admissible N h p) (hy : (p:ℝ) ≤ Y) :
    |A.eval (fun n => hit h n p) - A.eval (fun n => rho n p)| ≤ 1/Y^4 := by
  have he : ∀ q ∈ ({p} : Finset ℕ), Admissible N h q := by simpa using hp
  simpa only [prod_singleton] using ha.compare he (by simpa only [prod_singleton] using hy)

lemma AP.two (ha : AP N Y A) (hp : Admissible N h p) (hq : Admissible N h q)
    (hne : p ≠ q) (hy : (p:ℝ)*q ≤ Y) :
    |A.eval (fun n => hit h n p * hit h n q) -
      A.eval (fun n => rho n p * rho n q)| ≤ 1/Y^4 := by
  have he : ∀ u ∈ ({p,q} : Finset ℕ), Admissible N h u := by
    intro u hu
    rcases mem_insert.mp hu with rfl|hu
    · exact hp
    · rwa [mem_singleton.mp hu]
  have hn : p ∉ ({q} : Finset ℕ) := by simpa only [mem_singleton] using hne
  simpa only [prod_insert hn,prod_singleton] using ha.compare he
    (by simpa only [prod_insert hn,prod_singleton,Nat.cast_mul] using hy)

lemma AP.pair_upper (ha : AP N Y A) (hp : Admissible N h p) (hq : Admissible N h q)
    (h₁ : (p:ℝ) ≤ Y) (h₂ : (p:ℝ)*q ≤ Y) :
    A.eval (fun n => hit h n p * hit h n q) ≤
    A.eval (fun n => rho n p * rho n q) + 1/Y^4 +
      if q = p then A.eval (fun n => rho n p) else 0 := by
  by_cases hn : q = p
  · subst q
    have he (n) : hit h n p * hit h n p = hit h n p := by unfold hit; split <;> simp
    simp only [he,ite_true]
    have hn : 0 ≤ A.eval (fun n => rho n p * rho n p) := A.nonneg fun n _ => mul_self_nonneg _
    linarith only [hn,(abs_le.mp (ha.one hp h₁)).2]
  · rw [ite_eq_right hn,add_zero]
    linarith only [(abs_le.mp (ha.two hp hq (Ne.symm hn) h₂)).2]

def expected (P : Finset ℕ) (n : ℕ) := ∑ p ∈ P, rho n p

lemma AP.first (ha : AP N Y A) (hp : ∀ p ∈ P, Admissible N h p)
    (hY : ∀ p ∈ P, (p:ℝ) ≤ Y) :
    A.eval (expected P) - A.eval (fun n => count P (index h n)) ≤ P.card * (1/Y^4) := by
  unfold expected
  simp only [count_hit]
  rw [A.sum P (fun p n => rho n p),A.sum P (fun p n => hit h n p),← sum_sub_distrib]
  refine (sum_le_card_nsmul _ _ _ ?_).trans_eq (nsmul_eq_mul _ _)
  intro p hP
  linarith only [(abs_le.mp (ha.one (hp _ hP) (hY _ hP))).1]

lemma AP.second (ha : AP N Y A) (hp : ∀ p ∈ P, Admissible N h p)
    (hY : ∀ p ∈ P, (p:ℝ) ≤ Y) (hY' : ∀ p ∈ P, ∀ q ∈ P, (p:ℝ)*q ≤ Y) :
    A.eval (fun n => count P (index h n)^2) ≤
      A.eval (fun n => expected P n ^ 2) + (P.card:ℝ)^2 * (1/Y^4) + A.eval (expected P) := by
  unfold expected
  simp only [count_hit,sq,sum_mul_sum]
  rw [A.sum P (fun p n => ∑ q ∈ P, hit h n p * hit h n q),
    A.sum P (fun p n => ∑ q ∈ P, rho n p * rho n q),A.sum P (fun p n => rho n p)]
  have he : (P.card:ℝ)*P.card*(1/Y^4) = ∑ _p ∈ P, ∑ _q ∈ P, (1:ℝ)/Y^4 := by
    rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_assoc]
  rw [he,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun p hP => ?_
  rw [A.sum P (fun q n => hit h n p * hit h n q),
    A.sum P (fun q n => rho n p * rho n q)]
  refine (sum_le_sum (fun q hQ => ha.pair_upper (hp _ hP) (hp _ hQ) (hY _ hP)
    (hY' _ hP _ hQ))).trans_eq ?_
  rw [sum_add_distrib,sum_add_distrib,sum_ite_eq',ite_eq_left hP]

end OGP.Gain.Pairs
end
end

section
/-! The density over units differs little from the prime harmonic sum, uniformly in n. -/
noncomputable section
open Finset Filter MaassReduction MaassReduction.Sift
open scoped Classical
namespace OGP.Gain.Pairs

variable {N p n H : ℕ} {h : ℤ} {Y L : ℝ} {A : Sample} {P : Finset ℕ}

lemma rho_close (n : ℕ) (hp : p.Prime) (hL : 0 < L) (hl : L ≤ p) :
    |rho n p - 1/(p:ℝ)| ≤ (2/L)*(1/(p:ℝ)) + (if p ∣ n then 1/L else 0) := by
  have hp' := hL.trans_le hl
  by_cases hd : p ∣ n
  · rw [rho,ite_eq_left hd,zero_sub,abs_neg,abs_of_nonneg (by positivity),ite_eq_left hd]
    exact (one_div_le_one_div_of_le hL hl).trans (le_add_of_nonneg_left (by positivity))
  rw [rho,ite_eq_right hd,ite_eq_right hd,add_zero]
  have h := (base_bounds _ hp).2.2
  rw [show (1:ℝ)+1 = 2 by norm_num,Real.rpow_two] at h
  refine h.trans ?_
  rw [div_mul_div_comm,mul_one,sq]
  gcongr

lemma rho_total (hL : 0 < L) (hp : ∀ p ∈ P, Nat.Prime p ∧ L ≤ p) (n : ℕ) :
    |expected P n - mass P| ≤ (2/L) * mass P + count P n * (1/L) := by
  rw [expected,mass,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun p h => rho_close n
    (hp _ h).1 hL (hp _ h).2).trans_eq ?_)
  rw [sum_add_distrib,← mul_sum,← sum_filter,sum_const,nsmul_eq_mul]
  rfl

lemma small_count (hp : ∀ p ∈ P, Nat.Prime p)
    (hn : 0 < n) (hu : n ≤ H^2) : count P n ≤ 4 * Real.log H := by
  have hb : count P n * (1/2) ≤ Real.log n := by
    refine count_log hn fun p h => ⟨hp _ h,?_⟩
    have h2 : (2:ℝ) ≤ p := by exact_mod_cast (hp _ h).two_le
    exact le_trans (by linarith [Real.log_two_gt_d9] : (1/2:ℝ) ≤ Real.log 2)
      (Real.log_le_log (by norm_num) h2)
  have he := Real.log_le_log (Nat.cast_pos.mpr hn : 0 < (n:ℝ)) (Nat.cast_le.mpr hu)
  rw [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat] at he
  linarith only [he,hb]

lemma expected_close (hl : 0 < Real.log H)
    (hp : ∀ p ∈ P, Nat.Prime p ∧ Real.log H ≤ p) (hm : mass P ≤ Real.log H)
    (hn : 0 < n) (hu : n ≤ H^2) : |expected P n - mass P| ≤ 6 := by
  refine (rho_total hl hp n).trans ?_
  have hc := small_count (fun _ h => (hp _ h).1) hn hu
  refine (add_le_add (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 2/Real.log H))
    (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 1/Real.log H))).trans_eq ?_
  field_simp
  ring

end OGP.Gain.Pairs
end
end

section
/-! A variance estimate for sets of primes above the logarithm. -/
noncomputable section
open Finset Filter MaassReduction MaassReduction.Sift
open scoped Classical
namespace OGP.Gain.Pairs

lemma Sample.variance (A : Sample) (f : ℕ → ℝ) (x : ℝ) :
    A.eval (fun n => (f n - x)^2) =
      A.eval (fun n => f n ^ 2) - 2*x*A.eval f + A.total * x^2 := by
  rw [← A.mul,← A.sub,← A.const,← A.add]
  exact A.eq (fun n _ => by ring)

lemma Sample.shifted_variance (A : Sample) (P : Finset ℕ) (h : ℤ) :
    A.eval (fun n => squareDev P (index h n)) =
      A.eval (fun n => count P (index h n)^2) -
        2*mass P*A.eval (fun n => count P (index h n)) + A.total * mass P ^ 2 :=
  A.variance (fun n => count P (index h n)) _

variable {N H : ℕ} {h : ℤ} {Y : ℝ} {A : Sample} {P : Finset ℕ}

lemma card_limit (hY : 0 ≤ Y) (hp : ∀ p ∈ P, Nat.Prime p) (hu : ∀ p ∈ P, (p:ℝ) ≤ Y) :
    (P.card:ℝ) ≤ Y := by
  have he : P ⊆ Ioc 0 ⌊Y⌋₊ :=
    fun p h => mem_Ioc.mpr ⟨(hp p h).pos,Nat.le_floor (hu p h)⟩
  have hb := card_le_card he
  rw [Nat.card_Ioc,Nat.sub_zero] at hb
  exact (Nat.cast_le.mpr hb).trans (Nat.floor_le hY)

lemma mass_le_card (hp : ∀ p ∈ P, Nat.Prime p) : mass P ≤ P.card := by
  refine (sum_le_card_nsmul P (fun p => (1:ℝ)/p) 1 ?_).trans_eq ?_
  · intro p h
    have h1 : 1 ≤ (p:ℝ) := by exact_mod_cast (hp _ h).one_le
    exact div_le_self zero_le_one h1
  · rw [nsmul_eq_mul,mul_one]

lemma card_price {m b : ℝ} (hy : 1 ≤ Y) (hm : 0 ≤ m) (hl : m ≤ b) (hu : b ≤ Y) :
    b^2 * (1/Y^4) + 2*m*(b*(1/Y^4)) ≤ 3 := by
  have hp := zero_lt_one.trans_le hy
  have hb := hm.trans hl
  have h₂ : b^2*(1/Y^4) ≤ 1 := by
    rw [← mul_div_assoc,mul_one,div_le_one (by positivity)]
    exact (pow_le_pow_left₀ hb hu _).trans (pow_le_pow_right₀ hy (by decide))
  have hh := mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ b*(1/Y^4))
  linarith only [hh,h₂]

lemma AP.dev_model (ha : AP N Y A) (hy : 1 ≤ Y) (hp : ∀ p ∈ P, Admissible N h p)
    (hY : ∀ p ∈ P, (p:ℝ) ≤ Y) (hY' : ∀ p ∈ P, ∀ q ∈ P, (p:ℝ)*q ≤ Y) :
    A.eval (fun n => squareDev P (index h n)) ≤
      A.eval (fun n => (expected P n - mass P)^2 + expected P n) + 3 := by
  have hh : ∀ p ∈ P, Nat.Prime p := fun _ h => (hp _ h).1
  have hcard := card_limit (zero_le_one.trans hy) hh hY
  have hprice := card_price hy (mass_nonneg _) (mass_le_card hh) hcard
  have hs := ha.second hp hY hY'
  have hf := mul_le_mul_of_nonneg_left (ha.first hp hY)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (mass_nonneg P))
  rw [A.shifted_variance,A.add (fun n => (expected P n - mass P)^2) (expected P),
    A.variance (expected P) (mass P)]
  linarith only [hprice,hs,hf]

lemma AP.variance (ha : AP N Y A) (hy : 1 ≤ Y) (hl : 0 < Real.log H)
    (hs : ∀ n ∈ A.s, 0 < n ∧ n ≤ H^2) (hp : ∀ p ∈ P, Admissible N h p)
    (hL : ∀ p ∈ P, Real.log H ≤ p) (hm : mass P ≤ Real.log H)
    (hY : ∀ p ∈ P, (p:ℝ) ≤ Y) (hY' : ∀ p ∈ P, ∀ q ∈ P, (p:ℝ)*q ≤ Y) :
    A.eval (fun n => squareDev P (index h n)) ≤ A.total * (mass P + 42) + 3 := by
  refine (ha.dev_model hy hp hY hY').trans (add_le_add (A.bound ?_) le_rfl)
  intro n hn
  have h := expected_close hl (fun p h => ⟨(hp p h).1,hL p h⟩) hm (hs n hn).1 (hs n hn).2
  have hb := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at hb
  linarith only [hb,(abs_le.mp h).2]

end OGP.Gain.Pairs
end
end

section
/-!
A one-sided form of averaging over the units, also for prime powers.
The unit-counting argument follows MaassReduction.Sift.ap_average.
-/
noncomputable section
open Finset Filter MaassReduction MaassReduction.Sift
open scoped Classical
namespace OGP.Gain.Pairs

variable {N p q d : ℕ} {h : ℤ} {Y : ℝ} {A : Sample}

def per (A : Sample) (d : ℕ) (u : (ZMod d)ˣ) :=
  ∑ n ∈ A.s.filter (fun n : ℕ => (n:ZMod d) = u.val), A.w n

lemma all_units (A : Sample) (d : ℕ) [NeZero d] :
    ∑ u : (ZMod d)ˣ, per A d u ≤ A.total := by
  simp only [per,sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun n hn => ?_
  rw [unit_sum]
  split
  · exact le_rfl
  · exact A.nn n hn

lemma AP.unit_upper (ha : AP N Y A) (hd : 0 < d) (hc : d.Coprime N) (hy : (d:ℝ) ≤ Y)
    (u : (ZMod d)ˣ) : per A d u ≤ A.total / d.totient + 1/Y^4 := by
  let : NeZero d := ⟨hd.ne'⟩
  have hpos : 0 < (d.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hd)
  have hsum : (∑ _ : (ZMod d)ˣ, (per A d u - 1/Y^4)) ≤ ∑ v : (ZMod d)ˣ, per A d v := by
    refine sum_le_sum fun v _ => ?_
    have h : per A d u - per A d v ≤ 1/Y^4 := (abs_le.mp (ha _ hd hc hy u v)).2
    linarith only [h]
  rw [sum_const,nsmul_eq_mul,card_univ,ZMod.card_units_eq_totient] at hsum
  rw [← sub_le_iff_le_add,le_div_iff₀' hpos]
  exact hsum.trans (all_units A d)

lemma hit_mod (n d : ℕ) (h : ℤ) :
    hit h n d = if (n:ZMod d) = -(h:ZMod d) then 1 else 0 := by
  unfold hit
  refine if_congr ?_ rfl rfl
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_add,Int.cast_natCast,eq_neg_iff_add_eq_zero]

lemma AP.hit_upper (ha : AP N Y A) (hd : 0 < d) (hc : d.Coprime N)
    (hh : d.Coprime h.natAbs) (hy : (d:ℝ) ≤ Y) :
    A.eval (fun n => hit h n d) ≤ A.total / d.totient + 1/Y^4 := by
  have hu := (ZMod.isUnit_iff_coprime h.natAbs d).mpr hh.symm
  have hu' : IsUnit (-(h:ZMod d)) := by
    rw [← Int.cast_natCast,Int.natCast_natAbs] at hu
    rcases le_total 0 h with hp|hn
    · rw [abs_of_nonneg hp] at hu
      exact hu.neg
    · rwa [abs_of_nonpos hn,Int.cast_neg] at hu
  apply le_of_eq_of_le _ (ha.unit_upper hd hc hy hu'.unit)
  rw [per,sum_filter,Sample.eval]
  refine sum_congr rfl fun n _ => ?_
  rw [hit_mod,mul_ite,mul_one,mul_zero]
  exact if_congr (by rw [hu'.unit_spec]) rfl rfl

lemma AP.hit_bd (ha : AP N Y A) (hd : 0 < d) (hc : d.Coprime N)
    (hh : d.Coprime h.natAbs) (hy : (d:ℝ) ≤ Y) (hφ : d ≤ 4*d.totient) :
    A.eval (fun n => hit h n d) ≤ 4*A.total * (1/d) + 1/Y^4 := by
  refine (ha.hit_upper hd hc hh hy).trans (add_le_add ?_ le_rfl)
  have ht : 0 < (d.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hd)
  have hu : (d:ℝ) ≤ 4 * d.totient := by exact_mod_cast hφ
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ ht (Nat.cast_pos.mpr hd)]
  linarith only [mul_le_mul_of_nonneg_left hu A.pos]

lemma AP.prime_power (ha : AP N Y A) (hp : Admissible N h p) {m : ℕ}
    (hm : 0 < m) (hy : (p:ℝ)^m ≤ Y) :
    A.eval (fun n => hit h n (p^m)) ≤ 4*A.total * (1/(p:ℝ)^m) + 1/Y^4 := by
  rw [← Nat.cast_pow]
  refine ha.hit_bd (pow_pos hp.1.pos m) (hp.2.1.pow_left _) (hp.2.2.pow_left _) (by simpa using hy) ?_
  rw [Nat.totient_prime_pow hp.1 hm]
  conv_lhs => rw [← Nat.sub_add_cancel hm,pow_succ]
  have he : p ≤ 4*(p-1) := by have := hp.1.two_le; omega
  exact (Nat.mul_le_mul_left _ he).trans_eq (by ring)

end OGP.Gain.Pairs
end
end

section
/-! The mixed moment with one prime and one prime power. -/
noncomputable section
open Finset Filter MaassReduction
open scoped Classical
namespace OGP.Gain.Pairs

variable {N p q m d : ℕ} {h : ℤ} {Y : ℝ} {A : Sample} {P Q : Finset ℕ}

lemma hit_mul (hc : q.Coprime d) (n : ℕ) (h : ℤ) :
    hit h n q * hit h n d = hit h n (q*d) := by
  simp only [hit_index]
  by_cases hd : q*d ∣ index h n
  · rw [ite_eq_left hd,ite_eq_left ((dvd_mul_right _ _).trans hd),
      ite_eq_left ((dvd_mul_left _ _).trans hd),one_mul]
  rw [ite_eq_right hd]
  by_cases hq : q ∣ index h n
  · rw [ite_eq_right (show ¬d ∣ index h n from fun he => hd (hc.mul_dvd_of_dvd_of_dvd hq he)),
      mul_zero]
  rw [ite_eq_right hq,zero_mul]

lemma phi_large (hp : p.Prime) (hm : 0 < m) : p^m ≤ 2*(p^m).totient := by
  rw [Nat.totient_prime_pow hp hm]
  conv_lhs => rw [← Nat.sub_add_cancel hm,pow_succ]
  have he : p ≤ 2*(p-1) := by have := hp.two_le; omega
  exact (Nat.mul_le_mul_left _ he).trans_eq (by ring)

lemma AP.cross (ha : AP N Y A) (hq : Admissible N h q) (hp : Admissible N h p)
    (hne : q ≠ p) (hm : 0 < m) (hy : (q:ℝ)*p^m ≤ Y) :
    A.eval (fun n => hit h n q * hit h n (p^m)) ≤
      4*A.total * (1/q) * (1/(p:ℝ)^m) + 1/Y^4 := by
  have hc : q.Coprime (p^m) := ((Nat.coprime_primes hq.1 hp.1).mpr hne).pow_right _
  have hφ : q*p^m ≤ 4*(q*p^m).totient := by
    rw [Nat.totient_mul hc]
    have hq' : q ≤ 2*q.totient := by simpa using phi_large hq.1 (show 0 < 1 by decide)
    exact (Nat.mul_le_mul hq' (phi_large hp.1 hm)).trans_eq (by ring)
  simp only [hit_mul hc]
  refine (ha.hit_bd (Nat.mul_pos hq.1.pos (pow_pos hp.1.pos m))
    (hq.2.1.mul_left (hp.2.1.pow_left _)) (hq.2.2.mul_left (hp.2.2.pow_left _))
    (by simpa only [Nat.cast_mul,Nat.cast_pow] using hy) hφ).trans_eq ?_
  rw [Nat.cast_mul,Nat.cast_pow]
  ring

lemma AP.row (ha : AP N Y A) (hq : ∀ q ∈ Q, Admissible N h q)
    (hp : Admissible N h p) (hne : ∀ q ∈ Q, q ≠ p)
    (hm : 0 < m) (hy : ∀ q ∈ Q, (q:ℝ)*p^m ≤ Y) :
    A.eval (fun n => count Q (index h n) * hit h n (p^m)) ≤
      4*A.total * mass Q * (1/(p:ℝ)^m) + Q.card*(1/Y^4) := by
  simp only [count_hit,sum_mul]
  rw [A.sum Q (fun q n => hit h n q * hit h n (p^m))]
  refine (sum_le_sum (fun q h => ha.cross (hq q h) hp (hne q h) hm (hy q h))).trans_eq ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← sum_mul,← mul_sum,mass]

lemma AP.surcharge_row (ha : AP N Y A) (hq : ∀ q ∈ Q, Admissible N h q)
    (hp : Admissible N h p) (hne : ∀ q ∈ Q, q ≠ p)
    (hm : 0 < m) (hu : (p:ℝ)^m ≤ Y) (hy : ∀ q ∈ Q, (q:ℝ)*p^m ≤ Y) :
    A.eval (fun n => (count Q (index h n) + mass Q) * hit h n (p^m)) ≤
      8*A.total * mass Q * (1/(p:ℝ)^m) + 2*Q.card*(1/Y^4) := by
  simp only [add_mul]
  rw [A.add,A.mul (mass Q)]
  refine (add_le_add (ha.row hq hp hne hm hy)
    (mul_le_mul_of_nonneg_left (ha.prime_power hp hm hu) (mass_nonneg _))).trans ?_
  have hle := mul_le_mul_of_nonneg_right (mass_le_card (fun q h => (hq q h).1))
    (by positivity : (0:ℝ) ≤ 1/Y^4)
  linarith only [hle]

def inverseMass (P : Finset ℕ) (m : ℕ) := ∑ p ∈ P, 1/(p:ℝ)^m

def instances (P : Finset ℕ) (m : ℕ) (h : ℤ) (n : ℕ) := ∑ p ∈ P, hit h n (p^m)

lemma AP.mixed (ha : AP N Y A) (hq : ∀ q ∈ Q, Admissible N h q)
    (hp : ∀ p ∈ P, Admissible N h p) (hne : ∀ q ∈ Q, ∀ p ∈ P, q ≠ p)
    (hm : 0 < m) (hu : ∀ p ∈ P, (p:ℝ)^m ≤ Y)
    (hy : ∀ q ∈ Q, ∀ p ∈ P, (q:ℝ)*p^m ≤ Y) :
    A.eval (fun n => (count Q (index h n) + mass Q) * instances P m h n) ≤
      8*A.total * mass Q * inverseMass P m + P.card*(2*Q.card*(1/Y^4)) := by
  simp only [instances,mul_sum]
  rw [A.sum P (fun p n => (count Q (index h n) + mass Q) * hit h n (p^m))]
  refine (sum_le_sum (fun p h => ha.surcharge_row hq (hp p h) (fun q hq => hne q hq p h)
    hm (hu p h) (fun q hq => hy q hq p h))).trans_eq ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,inverseMass]

end OGP.Gain.Pairs
end
end

section
/-! Harmonic costs of shortening a carrier band at either endpoint. -/
noncomputable section
open Finset Filter MaassReduction
open scoped Classical
namespace OGP.Gain.Pairs

def fringe (η : ℝ) (H : ℕ) := wide η H \ core η H

variable {η : ℝ} {H p : ℕ}

lemma mass_le {S T : Finset ℕ} (hst : S ⊆ T) : mass S ≤ mass T :=
  sum_le_sum_of_subset_of_nonneg hst fun _ _ _ => by positivity

lemma mass_union (S T : Finset ℕ) : mass (S ∪ T) ≤ mass S + mass T := by
  have h : mass (S ∪ T) + mass (S ∩ T) = mass S + mass T :=
    by unfold mass; exact sum_union_inter
  linarith only [h,mass_nonneg (S ∩ T)]

lemma fringe_sub :
    fringe η H ⊆ band (start η H / hi H) (start η H) ∪
      band (stop η H / hi H) (stop η H) := by
  intro p hp
  obtain ⟨hp,hnot⟩ := mem_sdiff.mp hp
  obtain ⟨hp,hl,hu⟩ := mem_wide.mp hp
  rw [mem_union,mem_band (a := start η H / hi H) (b := start η H) (div_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (Real.exp_pos _).le,
    mem_band (a := stop η H / hi H) (b := stop η H) (div_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (Real.exp_pos _).le]
  rcases le_or_gt (p:ℝ) (start η H) with h|h
  · exact Or.inl ⟨hp,hl,h⟩
  · exact Or.inr ⟨hp,lt_of_not_ge fun he => hnot (mem_core.mpr ⟨hp,h,he⟩),hu⟩

lemma wide_mass (c : Config η H) : mass (wide η H) ≤ mass (carriers η H) + mass (fringe η H) := by
  refine (mass_le ?_).trans (mass_union _ _)
  intro p hp
  by_cases h : p ∈ core η H
  · exact mem_union_left _ (core_sub c h)
  · exact mem_union_right _ (mem_sdiff.mpr ⟨hp,h⟩)

lemma narrow_log {x v : ℝ} (hv : 1 ≤ v) (hx : 2 ≤ x/v) :
    center x - center (x/v) ≤ Real.log v / Real.log (x/v) := by
  have hv0 := zero_lt_one.trans_le hv
  have hx0 := zero_lt_two.trans_le hx
  have hxx := (div_le_iff₀ hv0).mpr (show x ≤ x*v by
    have h : 0 < x := (div_pos_iff_of_pos_right hv0).mp hx0
    exact le_mul_of_one_le_right h.le hv)
  have h1 : 0 < Real.log x := Real.log_pos (by linarith)
  have h2 : 0 < Real.log (x/v) := Real.log_pos (by linarith)
  rw [center,center,← Real.log_div h1.ne' h2.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos h1 h2)).trans_eq ?_
  rw [div_sub_one h2.ne']
  congr 1
  rw [Real.log_div (hx0.trans_le hxx).ne' hv0.ne']
  ring

lemma gap_cost (e : Regime η H) (hs : center H ^ 2 ≤ Real.log H ^ (1/64:ℝ))
    {x : ℝ} (hx : start η H ≤ x) :
    (2*center H + 1) * Real.log (hi H) ≤ Real.log x := by
  have hl : 1 ≤ Real.log H := by linarith only [e.large]
  have ha := Real.log_le_log (show 0 < start η H from Real.exp_pos _) hx
  rw [start,sizeAt,Real.log_exp] at ha
  rw [hi,sizeAt,Real.log_exp]
  have he : 2*center H + 1 ≤ Real.log H ^ (1/64:ℝ) := by nlinarith only [e.bigY,hs]
  refine (mul_le_mul_of_nonneg_right he (by positivity)).trans ?_
  rw [← Real.rpow_add (zero_lt_one.trans_le hl)]
  exact (Real.rpow_le_rpow_of_exponent_le hl (by linarith only [e.small] :
    1/64+19/20 ≤ 1-η/32)).trans ha

lemma thin_eventually {η : ℝ} (he : 0 < η) (h1 : η < 1) :
    ∀ᶠ H : ℕ in atTop, ∀ x : ℝ, start η H ≤ x →
      mass (band (x / hi H) x) ≤ 1 / center H := by
  obtain ⟨C,hC,h⟩ := harmonic
  filter_upwards [regime he h1,slow (show (0:ℝ) < 1/64 by norm_num) 2,
    ((tendsto_rpow_atTop (show (0:ℝ) < 19/20 by norm_num)).comp logs).eventually_ge_atTop C]
    with H e hs hC' x hx
  rw [Real.rpow_two] at hs
  have hv : 1 ≤ hi H := by linarith only [e.toConfig.bigger]
  have hv' := zero_lt_one.trans_le hv
  have hxp := lt_of_lt_of_le (show 0 < start η H from Real.exp_pos _) hx
  have hx' : 2 ≤ x/hi H :=
    (e.toConfig.bigger.trans e.toConfig.spread.le).trans (div_le_div_of_nonneg_right hx hv'.le)
  have hle := div_le_self hxp.le hv
  have hf : C ≤ Real.log (hi H) := by rw [hi,sizeAt,Real.log_exp]; exact hC'
  have hlog := Real.log_pos (show 1 < x/hi H by linarith)
  have hm := (abs_le.mp (h _ _ hx' hle)).2
  have ha := narrow_log hv hx'
  have hb := div_le_div_of_nonneg_right hf hlog.le
  have hh : 2 * Real.log (hi H) / Real.log (x/hi H) ≤ 1 / center H := by
    rw [div_le_div_iff₀ hlog e.pos,Real.log_div hxp.ne' hv'.ne']
    linarith only [gap_cost e hs hx]
  rw [mul_div_assoc] at hh
  linarith only [hm,ha,hb,hh]

end OGP.Gain.Pairs
end
end

section
/-! Collect the inequalities needed at a fixed positive power level of distribution. -/
noncomputable section
open Finset Filter MaassReduction
open scoped Classical
namespace OGP.Gain.Pairs

variable {η Y δ : ℝ} {H N p : ℕ} {h : ℤ}

lemma fringe_mass (c : Config η H) (ht : ∀ x : ℝ, start η H ≤ x →
      mass (band (x / hi H) x) ≤ 1 / center H) :
    mass (fringe η H) ≤ 2 / center H := by
  refine ((mass_le fringe_sub).trans (mass_union _ _)).trans ?_
  refine (add_le_add (ht _ le_rfl) (ht _ c.high)).trans_eq ?_
  rw [← add_div]; norm_num

lemma hi_low (c : Config η H) (hp : p ∈ wide η H) : lo H < p :=
  (c.mid.trans c.spread.le).trans_lt (mem_wide.mp hp).2.1

lemma square_mass (e : Regime η H) (hw : mass (wide η H) ≤ center H)
    (hy : center H ^ 2 ≤ Real.log H) :
    inverseMass (wide η H) 2 ≤ 1 / center H := by
  have hl : 0 < Real.log H := by linarith only [e.large]
  calc
    _ ≤ ∑ p ∈ wide η H, (1/(p:ℝ))*(1/Real.log H) := by
      refine sum_le_sum fun p hp => ?_
      have h : Real.log H ≤ (p:ℝ) :=
        (e.floor.trans e.low).trans (hi_low e.toConfig hp).le
      have hp0 := hl.trans_le h
      rw [sq,div_mul_div_comm,one_mul]
      gcongr
    _ = mass (wide η H) * (1/Real.log H) := by rw [mass,sum_mul]
    _ ≤ center H * (1/Real.log H) := mul_le_mul_of_nonneg_right hw (by positivity)
    _ ≤ _ := by
      rw [← mul_div_assoc,mul_one,div_le_div_iff₀ hl e.pos,one_mul,← sq]
      exact hy

structure Scales (η : ℝ) (H N : ℕ) (h : ℤ) (Y : ℝ) : Prop extends Regime η H where
  level : 0 < N
  shift : h ≠ 0
  level_small : (N:ℝ) ≤ Real.log H
  shift_small : (h.natAbs:ℝ) ≤ Real.log H
  range : stop η H ^ 3 ≤ Y
  center_log : center H ≤ Real.log H
  wide_total : mass (wide η H) ≤ center H
  edge : inverseMass (fringe η H) 1 ≤ 2 / center H
  powers : inverseMass (wide η H) 2 ≤ 1 / center H

lemma scales (he : 0 < η) (h1 : η < 1) (hn : 0 < N) (hh : h ≠ 0) (hd : 0 < δ) :
    ∀ᶠ H : ℕ in atTop, ∀ Y : ℝ, (H:ℝ)^δ ≤ Y → Scales η H N h Y := by
  filter_upwards [regime he h1,thin_eventually he h1,carrier_mass he h1,logs.eventually_ge_atTop N,
    logs.eventually_ge_atTop h.natAbs,slow zero_lt_one 2,
    size_below (show 1-η/64 < 1 by linarith) (div_pos hd (by norm_num : (0:ℝ) < 3))]
    with H e ht hc hN hshift hs hu Y hY
  rw [Real.rpow_two,Real.rpow_one] at hs
  have hF := fringe_mass e.toConfig ht
  have hb : 2 / center H ≤ 1 := (div_le_one e.pos).mpr (by linarith only [e.bigY])
  have hw : mass (wide η H) ≤ center H := by
    have hmid := mul_le_mul_of_nonneg_right (show η/64 ≤ 1/2 by linarith) e.pos.le
    linarith only [wide_mass e.toConfig,hF,hb,(abs_le.mp hc).2,hmid,e.bigY]
  refine ⟨e,hn,hh,hN,hshift,?_,?_,hw,?_,square_mass e hw hs⟩
  · have hstop : 0 < stop η H := Real.exp_pos _
    refine (pow_le_pow_left₀ hstop.le hu 3).trans ?_
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _),show δ/3 * (↑(3:ℕ):ℝ) = δ by norm_num]
    exact hY
  · nlinarith only [e.bigY,hs]
  · simpa only [inverseMass,pow_one,mass] using hF

namespace Scales

lemma admissible (s : Scales η H N h Y) (hp : p.Prime) (hl : lo H < p) :
    Admissible N h p := by
  have hm := (s.floor.trans s.low).trans_lt hl
  exact ⟨hp,prime_large hp (Nat.cast_lt.mp (s.level_small.trans_lt hm)) s.level,
    prime_large hp (Nat.cast_lt.mp (s.shift_small.trans_lt hm)) (Int.natAbs_pos.mpr s.shift)⟩

lemma admissible_q (s : Scales η H N h Y) (hp : p ∈ inserts H) : Admissible N h p :=
  s.admissible (band_prime hp) (mem_inserts.mp hp).2.1

lemma admissible_p (s : Scales η H N h Y) (hp : p ∈ wide η H) : Admissible N h p :=
  s.admissible (band_prime hp) (hi_low s.toConfig hp)

lemma one (s : Scales η H N h Y) : 1 ≤ stop η H :=
  (show (1:ℝ) ≤ 2 by norm_num).trans ((s.toConfig.big.trans s.toConfig.cap).trans s.high)
lemma sq_le (s : Scales η H N h Y) : stop η H ^ 2 ≤ Y :=
  (pow_le_pow_right₀ s.one (by decide : 2 ≤ 3)).trans s.range
lemma top (s : Scales η H N h Y) : stop η H ≤ Y :=
  (le_self_pow₀ s.one (by decide : (2:ℕ) ≠ 0)).trans s.sq_le
lemma y_one (s : Scales η H N h Y) : 1 ≤ Y := s.one.trans s.top
lemma q_bound (s : Scales η H N h Y) (hp : p ∈ inserts H) : (p:ℝ) ≤ stop η H :=
  (mem_inserts.mp hp).2.2.trans (s.toConfig.width.le.trans s.high)

end Scales
end OGP.Gain.Pairs
end
end

section
/-! Averaged price of exceptional insertions. -/
noncomputable section
open Finset Filter MaassReduction
open scoped Classical
namespace OGP.Gain.Pairs

variable {η Y : ℝ} {H N p m : ℕ} {h : ℤ} {A : Sample} {P : Finset ℕ}

lemma loss_le (η : ℝ) (H n : ℕ) (h : ℤ) :
    loss η H (index h n) ≤ instances (fringe η H) 1 h n + instances (wide η H) 2 h n := by
  have he : fringe η H = (wide η H).filter (· ∉ core η H) := by
    ext p
    rw [mem_filter]
    exact Finset.mem_sdiff
  rw [loss,hits,sum_filter,instances,he,sum_filter,instances,← sum_add_distrib]
  refine sum_le_sum fun p _ => ?_
  simp only [pow_one,hit_index,defect]
  split_ifs <;> norm_num
  tauto

lemma card_pair_cost (hy : 1 ≤ Y) {a b : ℝ} (hb : 0 ≤ b) (ha' : a ≤ Y) (hb' : b ≤ Y) :
    a*(2*b*(1/Y^4)) ≤ 2 := by
  have hp := zero_lt_one.trans_le hy
  have h₁ := mul_le_mul ha' hb' hb hp.le
  have h₂ := pow_le_pow_right₀ hy (by decide : 2 ≤ 4)
  calc
    _ = 2 * (a*b/Y^4) := by ring
    _ ≤ 2 * 1 := mul_le_mul_of_nonneg_left
      (div_le_one_of_le₀ (h₁.trans (by rwa [← sq])) (by positivity)) (by norm_num)
    _ = _ := mul_one _

lemma Scales.mixed_bound (s : Scales η H N h Y) (ha : AP N Y A)
    (hP : P ⊆ wide η H) (hm : 0 < m) (hm' : m ≤ 2)
    (hmass : inverseMass P m ≤ 2/center H) :
    A.eval (fun n => (count (inserts H) (index h n) + mass (inserts H)) *
      instances P m h n) ≤ 16*A.total + 2 := by
  have hp (p) (hu : p ∈ P) := s.admissible_p (hP hu)
  have hq (q) (hu : q ∈ inserts H) := s.admissible_q hu
  have hn : ∀ q ∈ inserts H, ∀ p ∈ P, q ≠ p :=
    fun _ hq _ hp => (s.toConfig.distinct hq (hP hp)).ne
  have hu (p) (hx : p ∈ P) : (p:ℝ)^m ≤ stop η H ^ 2 :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (mem_wide.mp (hP hx)).2.2 _).trans
      (pow_le_pow_right₀ s.one hm')
  have hv (q) (hq : q ∈ inserts H) (p) (hp : p ∈ P) : (q:ℝ)*p^m ≤ Y := by
    refine (mul_le_mul (s.q_bound hq) (hu p hp) (by positivity) (zero_le_one.trans s.one)).trans ?_
    rw [← pow_succ']
    exact s.range
  refine (ha.mixed hq hp hn hm (fun p h => (hu p h).trans s.sq_le) hv).trans (add_le_add ?_ ?_)
  · have hnn := A.pos
    have h0 := mass_nonneg (inserts H)
    have h1 := s.toRegime.pos
    have hb : mass (inserts H) ≤ center H := by linarith only [h0,s.upper]
    have ht : 0 ≤ inverseMass P m := sum_nonneg fun _ _ => by positivity
    calc
      _ ≤ 8*A.total * center H * (2/center H) := by gcongr
      _ = _ := by field_simp; ring
  · have hx := zero_le_one.trans s.y_one
    exact card_pair_cost s.y_one (Nat.cast_nonneg _)
      (card_limit hx (fun p h => (hp p h).1) fun p h => (mem_wide.mp (hP h)).2.2.trans s.top)
      (card_limit hx (fun p h => (hq p h).1) fun p h => (s.q_bound h).trans s.top)

lemma Scales.loss_bound (s : Scales η H N h Y) (ha : AP N Y A) :
    A.eval (fun n => (count (inserts H) (index h n) + mass (inserts H)) *
      loss η H (index h n)) ≤ 32*A.total + 4 := by
  have he := s.mixed_bound ha (show fringe η H ⊆ wide η H from sdiff_subset)
    (show 0 < 1 by decide) (by decide) s.edge
  have hw := s.mixed_bound ha (Subset.refl (wide η H)) (show 0 < 2 by decide) le_rfl
    (s.powers.trans (div_le_div_of_nonneg_right (by norm_num) s.toRegime.pos.le))
  refine (A.le fun n _ => mul_le_mul_of_nonneg_left (loss_le η H n h)
    (add_nonneg (count_nonneg _ _) (mass_nonneg _))).trans ?_
  simp only [mul_add]
  rw [A.add]
  linarith only [he,hw]

end OGP.Gain.Pairs
end
end

section
/-! The cost of the second difference is linear in the central parameter. -/
noncomputable section
open Finset Filter
open scoped Classical
namespace OGP.Gain.Pairs

variable {η Y : ℝ} {H N : ℕ} {h : ℤ} {A : Sample} {P : Finset ℕ}

lemma Scales.variance_bound (s : Scales η H N h Y) (ha : AP N Y A)
    (hs : ∀ n ∈ A.s, 0 < n ∧ n ≤ H^2)
    (hp : ∀ p ∈ P, Admissible N h p)
    (hl : ∀ p ∈ P, lo H < p) (hu : ∀ p ∈ P, (p:ℝ) ≤ stop η H) (hm : mass P ≤ center H) :
    A.eval (fun n => squareDev P (index h n)) ≤ 2*(A.total+1)*center H := by
  have hlog : 0 < Real.log H := by linarith only [s.large]
  refine (ha.variance s.y_one hlog hs hp
    (fun p h => (s.floor.trans s.low).trans (hl p h).le) (hm.trans s.center_log)
    (fun p h => (hu p h).trans s.top) ?_).trans ?_
  · intro p hq q hr
    exact (mul_le_mul (hu p hq) (hu q hr) (Nat.cast_nonneg _) (zero_le_one.trans s.one)).trans
      (by rw [← sq]; exact s.sq_le)
  · have hprice : mass P + 42 ≤ 2 * center H := by linarith only [hm,s.bigY]
    linarith only [s.bigY,mul_le_mul_of_nonneg_left hprice A.pos]

lemma Scales.lambda_le (s : Scales η H N h Y) : mass (inserts H) ≤ center H := by
  linarith only [s.upper,mass_nonneg (inserts H)]

lemma Scales.q_dev (s : Scales η H N h Y) (ha : AP N Y A)
    (hs : ∀ n ∈ A.s, 0 < n ∧ n ≤ H^2) :
    A.eval (fun n => squareDev (inserts H) (index h n)) ≤ 2*(A.total+1)*center H :=
  s.variance_bound ha hs (fun _ h => s.admissible_q h)
    (fun _ h => (mem_inserts.mp h).2.1) (fun _ h => s.q_bound h) s.lambda_le

lemma Scales.p_dev (s : Scales η H N h Y) (ha : AP N Y A)
    (hs : ∀ n ∈ A.s, 0 < n ∧ n ≤ H^2) :
    A.eval (fun n => squareDev (carriers η H) (index h n)) ≤ 2*(A.total+1)*center H :=
  s.variance_bound ha hs (fun _ h => s.admissible_p (s.toConfig.carriers_wide h))
    (fun _ h => s.toConfig.cap.trans_lt (mem_carriers.mp h).2.1)
    (fun _ h => (mem_carriers.mp h).2.2)
    ((mass_le s.toConfig.carriers_wide).trans s.wide_total)

lemma Scales.q_mean (s : Scales η H N h Y) (ha : AP N Y A)
    (hs : ∀ n ∈ A.s, 0 < n ∧ n ≤ H^2) :
    A.eval (fun n => count (inserts H) (index h n)) ≤ 4*(A.total+1)*center H := by
  have hle (r : ℕ) : count (inserts H) r ≤ squareDev (inserts H) r + 2*center H := by
    unfold squareDev
    nlinarith only [s.lambda_le,s.bigY,sq_nonneg (count (inserts H) r - mass (inserts H) - 1/2)]
  refine (A.le (g := fun n => squareDev (inserts H) (index h n) + 2*center H)
    (fun n _ => hle _)).trans ?_
  rw [A.add,A.const]
  linarith only [s.q_dev ha hs,s.bigY]

def budget (η : ℝ) := 80 + 2*(128/η)^2

lemma budget_pos (η : ℝ) : 0 < budget η := by unfold budget; positivity

theorem Scales.price (s : Scales η H N h Y) (ha : AP N Y A)
    (hs : ∀ n ∈ A.s, 0 < n ∧ n ≤ H^2) :
    A.eval (fun n => priceAt η H (index h n)) ≤ budget η * (A.total+1) * center H := by
  have hL := s.loss_bound ha
  have h₁ := s.q_mean ha hs
  have h₂ := s.q_dev ha hs
  have h₃ := s.p_dev ha hs
  unfold priceAt varianceCost surcharge
  simp_rw [mul_assoc (2*center H)]
  rw [A.add,A.add,A.add,A.mul,A.mul,A.mul,A.mul]
  have he : 32*A.total+4 ≤ 32*(A.total+1) := by linarith
  have h₄ := mul_le_mul_of_nonneg_left (hL.trans he)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) s.toRegime.pos.le)
  have h₅ := mul_le_mul_of_nonneg_left h₃ (sq_nonneg (128/η))
  unfold budget
  linarith only [h₁,h₂,h₄,h₅]

end OGP.Gain.Pairs
end
end
