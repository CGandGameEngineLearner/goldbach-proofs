import Mathlib

/-
Adapted from Cameron-Lyons, Left to Solve, proofs/oeis-a234475.lean.
https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a234475.lean
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Apache License 2.0, see LICENSE. Adapted to the Goldbach Proofs statement
and split into modules with separate numerical checks.
-/

-- Credit: @Cameron-Lyons
-- Source: OEIS A234475 and Zhi-Wei Sun, Problems on Combinatorial Properties
-- of Primes, Conjecture 4.4(ii), arXiv:1402.6641.
-- Counterexample announced in Left to Solve notes 2993401 and 2994474.

/-
There are 7795 unordered splits of 15595 with both summands greater than two.
For each split we compute both totients and refute primality of q(j)+1 by
a proper divisor or a failure of Fermat's congruence. Here q counts partitions
into distinct parts and j is the product of the totients divided by four.

The expensive step is computing q. All needed indices are even. Let E be the
pentagonal series, Q the series of q, and T the alternating square series.
We prove E(X) Q(X) = E(X^2) from the products in Mathlib. For the required
finite range we certify E(X) E(-X) = E(X^2) T(X^2). Extracting the even
terms gives T(X) sum_i q(2i) X^i = sum_i e(2i) X^i, where e denotes the
coefficients of E. The constant term of T is 1, so the solution is unique.

Each coefficient is represented in base 2^104. One layer holds the digits at
one place for all 3798720 coefficients, in base 2^128. The checked recurrence
between carries is R_k = T F_k + 2^104 R_(k+1), ending with R_70 = 0.
The estimate on the action of T rules out any ambiguity in packed arithmetic.
Two residue tables retain just the positions needed to reconstruct the answer.

The kernel checks the finite identities, all carries and digit bounds, the residue tables at
every queried position, and all 7795 cases. No correctness of the inverse
iteration, the projection hints or the suggested divisors is assumed.
-/

-- The generating functions and the finite coefficient comparison.
namespace Sun15595
open PowerSeries PowerSeries.WithPiTopology Nat.Partition Finset Filter

noncomputable def e (n : ℕ) : ℤ := coeff n (pentagonalSeries ℤ)
noncomputable def q (n : ℕ) : ℕ := (distincts n).card

theorem e_zero : e 0 = 1 := by
  simpa [e, show pentagonal 0 = 0 by decide] using coeff_pentagonalSeries_pentagonal ℤ 0

theorem e_at (k : ℤ) : e (pentagonal k) = (k.negOnePow : ℤ) := by
  simp only [e, coeff_pentagonalSeries_pentagonal, Int.cast_id]

theorem e_outside {n : ℕ} (h : n ∉ Set.range pentagonal) : e n = 0 :=
  coeff_pentagonalSeries_eq_zero ℤ h

theorem double_cont : Continuous (expand (R := ℤ) 2 (by decide)) := by
  rw [continuous_iff_continuousAt]
  intro f
  rw [ContinuousAt, tendsto_iff_coeff_tendsto]
  intro n
  simp only [coeff_expand]
  by_cases h : 2 ∣ n
  · simp only [if_pos h]
    exact (continuous_coeff ℤ (n / 2)).continuousAt
  · simp only [if_neg h]
    exact tendsto_const_nhds

theorem series_eq :
    pentagonalSeries ℤ * PowerSeries.mk (fun n ↦ (q n : ℤ)) =
    expand 2 (by decide) (pentagonalSeries ℤ) := by
  have hq : HasProd (fun n : ℕ ↦ 1 + (X : ℤ⟦X⟧)^(n + 1))
      (PowerSeries.mk (fun n ↦ (q n : ℤ))) := by
    simpa [Finset.sum_range_succ, countRestricted_two, q] using
      hasProd_powerSeriesMk_card_countRestricted ℤ (show 0 < 2 by decide)
  have hp := hasProd_one_sub_X_pow ℤ
  have he := hp.map (expand 2 (by decide)) double_cont
  apply (hp.mul hq).unique
  convert he using 1
  ext1 n
  simp only [Function.comp_apply, map_sub, map_one, map_pow, expand_X]
  rw [← pow_mul, mul_comm 2, pow_mul]
  ring

def cert (v w : ℕ) : Prop :=
  (1 < w ∧ w < v ∧ v % w = 0) ∨ (2 < v ∧ 2^v % v ≠ 2)

theorem cert_sound {v w : ℕ} (h : cert v w) : ¬ v.Prime := by
  intro hp
  rcases h with ⟨hw,hlt,hd⟩ | ⟨hv,hf⟩
  · exact hw.ne' ((Nat.prime_def_lt.mp hp).2 w hlt (Nat.dvd_of_mod_eq_zero hd))
  · let : Fact v.Prime := ⟨hp⟩
    apply hf
    have hx : (2:ℕ)^v % v = 2 % v := by
      apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
      rw [Nat.cast_pow, ZMod.pow_card]
    exact hx.trans (Nat.mod_eq_of_lt hv)

def index (k : ℕ) : ℕ := k.totient * (15595 - k).totient / 4

end Sun15595

namespace SunCheck
open PowerSeries Finset

noncomputable def enc (B : ℤ) (n : ℕ) (f : ℤ⟦X⟧) : ℤ :=
  (trunc n f).eval B

def agree (n : ℕ) (f g : ℤ⟦X⟧) : Prop := ∀ i < n, coeff i f = coeff i g

theorem enc_eq (B : ℤ) (n : ℕ) (f : ℤ⟦X⟧) :
    enc B n f = ∑ i ∈ range n, coeff i f * B^i := by
  exact eval₂_trunc_eq_sum_range B (RingHom.id ℤ) n f

theorem enc_poly (B : ℤ) (n : ℕ) (p : Polynomial ℤ) :
    enc B n (p : ℤ⟦X⟧) ≡ p.eval B [ZMOD B^n] := by
  have d : Polynomial.X^n ∣ p - trunc n (p : ℤ⟦X⟧) := by
    rw [Polynomial.X_pow_dvd_iff]
    intro i hi
    rw [Polynomial.coeff_sub, coeff_trunc, if_pos hi, Polynomial.coeff_coe, sub_self]
  obtain ⟨v,hv⟩ := d
  rw [Int.modEq_iff_dvd, enc, ← Polynomial.eval_sub, hv, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_X]
  exact dvd_mul_right _ _

theorem enc_mul (B : ℤ) (n : ℕ) (p q : ℤ⟦X⟧) :
    enc B n (p*q) ≡ enc B n p * enc B n q [ZMOD B^n] := by
  have h := enc_poly B n (trunc n p * trunc n q)
  rw [Polynomial.coe_mul, enc, trunc_trunc_mul_trunc, Polynomial.eval_mul] at h
  exact h

theorem enc_add (B : ℤ) (n : ℕ) (p q : ℤ⟦X⟧) :
    enc B n (p+q) = enc B n p + enc B n q := by
  simp [enc,Polynomial.eval_add]
theorem enc_sub (B : ℤ) (n : ℕ) (p q : ℤ⟦X⟧) :
    enc B n (p-q) = enc B n p - enc B n q := by
  simp [enc,Polynomial.eval_sub]

theorem enc_mono (B : ℤ) {m n : ℕ} (h : m ≤ n) (f : ℤ⟦X⟧) :
    enc B m f ≡ enc B n f [ZMOD B^m] := by
  have a := enc_poly B m (trunc n f)
  rw [enc, trunc_trunc_of_le _ h] at a
  exact a

theorem decode {B : ℤ} (hB : 0 < B) {n : ℕ} {f g : ℤ⟦X⟧}
    (h : enc B n f ≡ enc B n g [ZMOD B^n])
    (hb : ∀ i < n, |coeff i g - coeff i f| < B) : agree n f g := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    have hpre : enc B i f = enc B i g := by
      rw [enc_eq, enc_eq]
      exact sum_congr rfl fun j hj => by
        have hj' := mem_range.mp hj
        rw [ih j hj' (hj'.trans hi)]
    have hd := (enc_mono B hi f).trans
      ((Int.ModEq.of_dvd (pow_dvd_pow B hi) h).trans (enc_mono B hi g).symm)
    have hnext (p : ℤ⟦X⟧) : enc B (i+1) p = enc B i p + coeff i p * B^i := by
      rw [enc_eq,enc_eq,sum_range_succ]
    change enc B (i+1) f ≡ enc B (i+1) g [ZMOD B^(i+1)] at hd
    rw [hnext,hnext,hpre, Int.modEq_iff_dvd, add_sub_add_left_eq_sub, ← sub_mul, pow_succ',
        mul_dvd_mul_iff_right (pow_ne_zero i hB.ne')] at hd
    have hlt := hb i hi
    have hh : (coeff i g - coeff i f).natAbs < B.natAbs := by
      rw [← Int.ofNat_lt, Int.natCast_natAbs, Int.natCast_natAbs, abs_of_pos hB]
      exact hlt
    exact (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd hh)).symm

theorem agree.mul {n : ℕ} {p q : ℤ⟦X⟧} (h : agree n p q) (r : ℤ⟦X⟧) :
    agree n (p*r) (q*r) := by
  intro i hi
  rw [coeff_mul,coeff_mul]
  apply sum_congr rfl
  rintro ⟨u,v⟩ huv
  have eq : u+v=i := by simpa using huv
  exact congrArg (· * coeff v r) (h u (by omega))

theorem agree.cancel {n : ℕ} {p q r : ℤ⟦X⟧} (hr : coeff 0 r = 1)
    (h : agree n (r*p) (r*q)) : agree n p q := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    have e := h i hi
    rw [coeff_mul,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ',
      Finset.sum_range_succ'] at e
    simp only [hr, one_mul, Nat.sub_zero] at e
    refine add_left_cancel (e.trans ?_)
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have := mem_range.mp hj
    rw [ih (i-(j+1)) (by omega) (by omega)]

theorem coeff_prod_bound {n : ℕ} {p q : ℤ⟦X⟧} {C D : ℤ}
    (hp : ∀ i < n, |coeff i p| ≤ C) (hq : ∀ i < n, |coeff i q| ≤ D)
    {i : ℕ} (hi : i < n) : |coeff i (p*q)| ≤ n * (C*D) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j ∈ range (i+1), C*D := by
      apply sum_le_sum
      intro j hj
      have := mem_range.mp hj
      rw [abs_mul]
      exact mul_le_mul (hp j (by omega)) (hq (i-j) (by omega)) (abs_nonneg _)
        ((abs_nonneg _).trans (hp j (by omega)))
    _ ≤ _ := by
      rw [sum_const,card_range,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi)
        (mul_nonneg ((abs_nonneg _).trans (hp i hi)) ((abs_nonneg _).trans (hq i hi)))

end SunCheck

namespace SunCheck
open PowerSeries Finset Sun15595

noncomputable def evenPart (f : ℤ⟦X⟧) := PowerSeries.mk (fun i => coeff (2*i) f)
noncomputable abbrev E : ℤ⟦X⟧ := pentagonalSeries ℤ
noncomputable abbrev Q : ℤ⟦X⟧ := PowerSeries.mk (fun n ↦ (q n : ℤ))
noncomputable abbrev lift2 := expand (R := ℤ) 2 (by decide)
noncomputable abbrev Em : ℤ⟦X⟧ := rescale (-1) E

theorem coeffE0 : coeff 0 E = 1 := e_zero

theorem e_le (n : ℕ) : |e n| ≤ 1 := by
  by_cases h : n ∈ Set.range pentagonal
  · obtain ⟨k,rfl⟩ := h
    rw [e_at, Int.abs_negOnePow]
  · rw [e_outside h, abs_zero]
    decide

theorem even_lift_mul (p q : ℤ⟦X⟧) :
    evenPart (lift2 p * q) = p * evenPart q := by
  ext1 n
  rw [evenPart, coeff_mk, coeff_mul, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_expand, lift2, ite_mul, zero_mul, evenPart, coeff_mk]
  rw [← sum_filter]
  refine sum_bij' (fun i _ => i/2) (fun i _ => 2*i) ?_ ?_ ?_ ?_ ?_
  · simp only [mem_filter,mem_range]
    omega
  · simp only [mem_filter,mem_range]
    omega
  · simp only [mem_filter,mem_range]
    omega
  · simp only [mem_range]
    omega
  · intro i hi
    have ht := (mem_filter.mp hi).2
    rw [show 2*n-i = 2*(n-i/2) by omega]

theorem recover {n : ℕ} {T : ℤ⟦X⟧}
    (hT : agree (2*n) (E*Em) (lift2 (E*T))) :
    agree n (T * evenPart Q) (evenPart E) := by
  have h := hT.mul Q
  have hq : E * Q = lift2 E := series_eq
  rw [mul_right_comm E Em Q, hq, map_mul, mul_assoc (lift2 E)] at h
  have hu : coeff 0 (lift2 E) = 1 := by
    rw [lift2, coeff_expand, if_pos (dvd_zero _), Nat.zero_div, coeffE0]
  have h' := agree.cancel hu h
  rw [← even_lift_mul]
  intro i hi
  rw [evenPart, evenPart, coeff_mk, coeff_mk, ← h' (2*i) (by omega)]
  rw [Em, coeff_rescale, pow_mul, neg_one_sq, one_pow, one_mul]

theorem unique_even {n : ℕ} {T A : ℤ⟦X⟧}
    (hT : agree (2*n) (E*Em) (lift2 (E*T)))
    (h0 : coeff 0 T = 1)
    (hc : agree n (T*A) (evenPart E)) :
    ∀ i < n, coeff i A = (q (2*i) : ℤ) := by
  have hh : agree n (T*A) (T*evenPart Q) :=
    fun i hi => (hc i hi).trans ((recover hT i hi).symm)
  intro i hi
  rw [agree.cancel h0 hh i hi, evenPart, coeff_mk, Q, coeff_mk]

end SunCheck

namespace SunCheck
open PowerSeries Finset

def evSq : List ℕ := (List.range 974).map (fun j => (2*j+2)^2)
def odSq : List ℕ := (List.range 975).map (fun j => (2*j+1)^2)

noncomputable def sparse (ds : List ℕ) : ℤ⟦X⟧ :=
  (ds.map (fun i => (X : ℤ⟦X⟧)^i)).sum
noncomputable def T : ℤ⟦X⟧ :=
  1 + (sparse evSq + sparse evSq) -
    (sparse odSq + sparse odSq)

theorem sparse_nil : sparse [] = 0 := by simp [sparse]
theorem sparse_cons (d : ℕ) (ds : List ℕ) :
    sparse (d::ds) = X^d + sparse ds := by simp [sparse]
theorem sparse_append (ds es : List ℕ) :
    sparse (ds++es) = sparse ds + sparse es := by simp [sparse,List.sum_append]

theorem sparse_bound (ds : List ℕ) (i : ℕ) :
    |coeff i (sparse ds)| ≤ (ds.length : ℤ) := by
  induction ds with
  | nil => simp [sparse_nil]
  | cons d ds ih =>
    rw [sparse_cons,map_add,coeff_X_pow]
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    rw [abs_le] at ih ⊢
    split <;> omega

theorem sparse_zero (ds : List ℕ) (h : 0 ∉ ds) : coeff 0 (sparse ds) = 0 := by
  induction ds with
  | nil => simp [sparse_nil]
  | cons d ds ih =>
    simp only [List.mem_cons,not_or] at h
    rw [sparse_cons,map_add,coeff_X_pow,if_neg h.1,zero_add,ih h.2]


set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem len_ev : evSq.length = 974 := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem len_od : odSq.length = 975 := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem pos_ev : 0 ∉ evSq := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem pos_od : 0 ∉ odSq := by decide +kernel

theorem coeffT0 : coeff 0 T = 1 := by
  rw [T,map_sub,map_add,map_add,map_add,sparse_zero _ pos_ev,sparse_zero _ pos_od,coeff_one]
  simp

theorem T_bound (n : ℕ) : |coeff n T| ≤ 3899 := by
  have a := sparse_bound evSq n
  have b := sparse_bound odSq n
  rw [len_ev] at a
  rw [len_od] at b
  rw [T,map_sub,map_add,map_add,map_add,coeff_one]
  rw [abs_le] at a b ⊢
  split <;> omega

theorem T_squares :
    T = 1 + (sparse evSq + sparse evSq) - (sparse odSq + sparse odSq) := by
  rfl

theorem enc_zero (x : ℤ) (n : ℕ) : enc x n 0 = 0 := by simp [enc]
theorem enc_xpow (x : ℤ) (n i : ℕ) : enc x n (X^i) ≡ x^i [ZMOD x^n] := by
  have h := enc_poly x n (Polynomial.X^i)
  rw [Polynomial.coe_pow,Polynomial.coe_X,Polynomial.eval_pow,Polynomial.eval_X] at h
  exact h
theorem enc_one (x : ℤ) (n : ℕ) : enc x n 1 ≡ 1 [ZMOD x^n] := by
  simpa only [pow_zero] using enc_xpow x n 0

end SunCheck

namespace SunCheck
open PowerSeries Finset Sun15595

def digit (b i x : ℕ) : ℕ := x / b ^ i % b
def stripe (b p n : ℕ) : ℕ := (b^n-1)/(b-1)*p

theorem stripe_rec (b p : ℕ) (hb : 1 < b) (n : ℕ) :
    stripe b p (n+1) = p + b * stripe b p n := by
  have pe : b^(n+1) - 1 = (b^n-1)*b + (b-1) := by
    have h1 : 1 ≤ b^n := by exact Nat.one_le_pow _ _ (by omega)
    rw [pow_succ,Nat.sub_mul,one_mul]
    have h2 : b ≤ b^n*b := by simpa using Nat.mul_le_mul_right b h1
    omega
  have dv : b-1 ∣ b^n-1 := Nat.sub_one_dvd_pow_sub_one b n
  obtain ⟨a,ha⟩ := dv
  rw [stripe,stripe,pe, ha,mul_assoc,← Nat.mul_succ, Nat.mul_div_cancel_left _ (by omega),
    Nat.mul_div_cancel_left _ (by omega)]
  rw [Nat.succ_eq_add_one]
  ring

theorem digit_stripe (b p : ℕ) (hb : 1 < b) (hp : p < b) (n i : ℕ) (hi : i < n) :
    digit b i (stripe b p n) = p := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [stripe_rec b p hb n]
    cases i with
    | zero => simp only [digit,pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hp]
    | succ i =>
      rw [digit,pow_succ',← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (by omega),
        Nat.div_eq_of_lt hp,zero_add]
      exact ih _ (by omega)

theorem digit_and (w i a b : ℕ) :
    digit (2^w) i (a &&& b) = digit (2^w) i a &&& digit (2^w) i b := by
  simp only [digit,← pow_mul,Nat.and_div_two_pow,Nat.and_mod_two_pow]

theorem block_sums {M : Type*} [AddCommMonoid M] (b n : ℕ) (f : ℕ → M) :
    ∑ i ∈ range (b*n), f i = ∑ t ∈ range n, ∑ j ∈ range b, f (b*t+j) := by
  induction n with
  | zero => simp
  | succ n ih => rw [mul_add,mul_one,sum_range_add,sum_range_succ,ih]

theorem digit_sum (b x n : ℕ) (_hb : 0 < b) :
    (∑ j ∈ range n, digit b j x * b^j) + x / b^n * b^n = x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,add_assoc,pow_succ,← Nat.div_div_eq_div_mul, mul_comm (b^n) b,
      ← mul_assoc,← add_mul, digit,mul_comm (_ / b) b, Nat.mod_add_div]
    exact ih

def loPent (h : ℕ) := h*(3*h-1)
def hiPent (h : ℕ) := h*(3*h+1)

theorem lo_val (h : ℕ) : loPent h = 2 * pentagonal (h : ℤ) := by
  cases h with
  | zero => decide
  | succ h =>
    rw [← Nat.cast_inj (R := ℤ)]
    rw [loPent,Nat.cast_mul,Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat,
      Nat.cast_mul, Nat.cast_ofNat,two_mul_natCast_pentagonal]

theorem hi_val (h : ℕ) : hiPent h = 2 * pentagonal (-(h : ℤ)) := by
  rw [← Nat.cast_inj (R := ℤ)]
  simp only [hiPent,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,
    two_mul_natCast_pentagonal_neg]

theorem bracket (k : ℤ) :
    3*k.natAbs*k.natAbs ≤ 2*pentagonal k + k.natAbs ∧
    2*pentagonal k ≤ 3*k.natAbs*k.natAbs + k.natAbs := by
  let a := k.natAbs
  have hl : loPent a + a = 3*a*a := by
    unfold loPent
    cases a with
    | zero => rfl
    | succ t =>
      have h : 3*(t+1)-1+1=3*(t+1) := by omega
      nlinarith [congrArg (fun z => (t+1)*z) h]
  have hr : hiPent a = 3*a*a+a := by unfold hiPent; ring
  have h : k = (a : ℤ) ∨ k = -(a : ℤ) := by unfold a; omega
  change 3*a*a ≤ 2*pentagonal k + a ∧ 2*pentagonal k ≤ 3*a*a+a
  rcases h with h|h
  · rw [h,←lo_val]; omega
  · rw [h,←hi_val]; omega

noncomputable def twins (h n : ℕ) : ℤ :=
  (if pentagonal (h : ℤ) = n then 1 else 0) +
  (if h ≠ 0 ∧ pentagonal (-(h : ℤ)) = n then 1 else 0)

theorem twins_zero {h n : ℕ} (hn : ∀ k : ℤ, pentagonal k = n → h ≠ k.natAbs) :
    twins h n = 0 := by
  have hp : pentagonal (h : ℤ) ≠ n := fun e => hn _ e (by simp)
  have hm : pentagonal (-(h : ℤ)) ≠ n := fun e => hn _ e (by simp)
  simp only [twins,hp,hm, and_false, if_false, zero_add]

theorem twins_eq (k : ℤ) : twins k.natAbs (pentagonal k) = 1 := by
  unfold twins
  simp only [pentagonal_inj]
  split_ifs <;> first | rfl | omega

theorem e_sum (n a l : ℕ)
    (hc : ∀ k : ℤ, pentagonal k = n → a ≤ k.natAbs ∧ k.natAbs < a+l) :
    e n = ∑ i ∈ range l, (-1:ℤ)^(a+i) * twins (a+i) n := by
  by_cases hm : n ∈ Set.range pentagonal
  · obtain ⟨k,rfl⟩ := hm
    obtain ⟨ha,hb⟩ := hc k rfl
    rw [sum_eq_single (k.natAbs-a)]
    · rw [show a+(k.natAbs-a) = k.natAbs by omega, twins_eq, mul_one,e_at]
      exact Int.coe_negOnePow ℤ k
    · intro i _ hi
      rw [twins_zero (h := a+i) (n := pentagonal k) (by
        intro j hj
        rw [pentagonal_inj.mp hj]
        omega),mul_zero]
    · intro h
      exact (h (by rw [mem_range]; omega)).elim
  · rw [e_outside hm]
    symm
    refine sum_eq_zero ?_
    intro i _
    rw [twins_zero (h := a+i) (n := n) (fun k hk => (hm ⟨k,hk⟩).elim),mul_zero]


end SunCheck

namespace SunCheck
open PowerSeries Finset Sun15595

def up (v : ℤ) (b : ℕ) : ℤ :=
  if 0 ≤ v then ↑(v.natAbs <<< b) else -↑(v.natAbs <<< b)

theorem up_val (v : ℤ) (b : ℕ) : up v b = v * 2^b := by
  simp only [up, Nat.shiftLeft_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    Int.natCast_natAbs]
  split
  · rw [abs_of_nonneg (by assumption)]
  · rw [abs_of_neg (by omega),neg_mul,neg_neg]

def foldPack (w : ℕ) (f : ℕ → ℕ) (s : ℕ → ℤ) : ℕ → ℕ → ℕ → ℤ
  | 0, a, _ => s a
  | d+1, a, m =>
    if m ≤ 1 then s a
    else
      let k := m/2
      foldPack w f s d a k +
        up (foldPack w f s d (a+k) (m-k)) (w*(f (a+k) - f a))

def encode (w : ℕ) (f : ℕ → ℕ) (s : ℕ → ℤ) (m : ℕ) :=
  up (foldPack w f s 13 0 m) (w*f 0)

theorem fold_val (w : ℕ) (f : ℕ → ℕ) (s : ℕ → ℤ) (hf : Monotone f)
    (d a m : ℕ) (hm : 0 < m) (hu : m ≤ 2^d) :
    foldPack w f s d a m * (2^w : ℤ)^(f a) =
      ∑ i ∈ range m, s (a+i) * (2^w : ℤ)^(f (a+i)) := by
  induction d generalizing a m with
  | zero =>
    have : m = 1 := by simp only [pow_zero] at hu; omega
    simp [this,foldPack]
  | succ d ih =>
    rw [foldPack]
    split
    · have : m = 1 := by omega
      simp [this]
    · rw [pow_succ] at hu
      let k := m/2
      have hk : 0 < k := by unfold k; omega
      have hka := ih a k hk (by unfold k; omega)
      have hkb := ih (a+k) (m-k) (by unfold k; omega) (by unfold k; omega)
      have hz : up (foldPack w f s d (a+k) (m-k)) (w*(f (a+k)-f a)) * (2^w:ℤ)^f a =
          foldPack w f s d (a+k) (m-k) * (2^w:ℤ)^f (a+k) := by
        rw [up_val,pow_mul,mul_assoc,←pow_add, Nat.sub_add_cancel (hf (by omega))]
      rw [add_mul,hka,hz,hkb]
      have eq : k+(m-k) = m := by unfold k; omega
      conv => rhs; rw [← eq, sum_range_add]
      simp only [add_assoc]

theorem encode_val (w : ℕ) (f : ℕ → ℕ) (s : ℕ → ℤ) (hf : Monotone f)
    {m : ℕ} (hm : 0 < m) (hu : m ≤ 8192) :
    encode w f s m = ∑ i ∈ range m, s i * (2^w:ℤ)^(f i) := by
  rw [encode,up_val,pow_mul,fold_val w f s hf 13 0 m hm hu]
  simp only [zero_add]

def lowerDeg (h : ℕ) := loPent h / 2
def upperDeg (h : ℕ) := hiPent h / 2

theorem lower_eq (h : ℕ) : lowerDeg h = pentagonal (h : ℤ) := by
  rw [lowerDeg,lo_val,Nat.mul_div_cancel_left _ (by decide)]

theorem upper_eq (h : ℕ) : upperDeg h = pentagonal (-(h : ℤ)) := by
  rw [upperDeg,hi_val,Nat.mul_div_cancel_left _ (by decide)]

theorem lower_mono : Monotone lowerDeg := by
  intro i j h
  rw [lower_eq,lower_eq]
  exact pentagonal_strictMonoOn.monotoneOn (by simp) (by simp) (by exact_mod_cast h)

theorem upper_mono : Monotone upperDeg := by
  intro i j h
  rw [upper_eq,upper_eq]
  exact pentagonal_strictAntiOn.antitoneOn (by simp) (by simp) (by omega)

def sg (alt : Bool) (d i : ℕ) : ℤ :=
  (-1:ℤ)^i * (if alt then (-1:ℤ)^d else 1)

def bot (w : ℕ) (alt : Bool) (m : ℕ) :=
  encode w lowerDeg (fun i => sg alt (lowerDeg i) i) m
def top (w : ℕ) (alt : Bool) (m : ℕ) :=
  encode w upperDeg (fun i => if i = 0 then 0 else sg alt (upperDeg i) i) m

def evenDeg (j : ℕ) := (2*j+2)^2
def oddDeg (j : ℕ) := (2*j+1)^2

def plusSq (w : ℕ) := encode w evenDeg (fun _ => 1) 974
def minusSq (w : ℕ) := encode w oddDeg (fun _ => 1) 975

end SunCheck

namespace SunCheck
open PowerSeries Finset Sun15595

theorem rescale_enc (x : ℤ) (n : ℕ) : enc x n Em = enc (-x) n E := by
  rw [Em,enc_eq,enc_eq]
  apply sum_congr rfl
  intro i _
  rw [coeff_rescale,neg_pow]
  ring

theorem lift_enc (x : ℤ) (n : ℕ) (f : ℤ⟦X⟧) :
    enc x (2*n) (lift2 f) = enc (x^2) n f := by
  rw [lift2,enc_eq,enc_eq, block_sums]
  apply sum_congr rfl
  intro j _
  rw [sum_range_succ, sum_range_one]
  rw [Nat.add_zero,coeff_expand,coeff_expand,if_pos (by omega),if_neg (by omega),
    Nat.mul_div_cancel_left _ (by decide),zero_mul,add_zero,pow_mul]

theorem congr_sum {m : ℤ} {f g : ℕ → ℤ} (n : ℕ)
    (h : ∀ i < n, f i ≡ g i [ZMOD m]) :
    (∑ i ∈ range n, f i) ≡ (∑ i ∈ range n, g i) [ZMOD m] := by
  induction n with
  | zero => simp [Int.ModEq]
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ]
    exact (ih (fun i hi => h i (by omega))).add (h n (by omega))

theorem mask_single (x : ℤ) (n k : ℕ) :
    (∑ j ∈ range n, (if k = j then 1 else 0 : ℤ)*x^j) ≡ x^k [ZMOD x^n] := by
  have h := enc_xpow x n k
  rw [enc_eq] at h
  simp only [coeff_X_pow] at h
  simpa only [eq_comm] using h

theorem both_terms (x : ℤ) (n h : ℕ) :
    (∑ j ∈ range n, twins h j*x^j) ≡
      x^(lowerDeg h) + (if h=0 then 0 else x^(upperDeg h)) [ZMOD x^n] := by
  simp only [twins,add_mul,sum_add_distrib,lower_eq,upper_eq]
  refine (mask_single _ _ _).add ?_
  by_cases hh : h = 0
  · simp [hh,Int.ModEq]
  · simp only [if_neg hh,and_iff_right hh]
    exact mask_single _ _ _

theorem e_power (x : ℤ) (n l : ℕ) (hc : ∀ k : ℤ, pentagonal k < n → k.natAbs < l) :
    enc x n E ≡ ∑ i ∈ range l, (-1:ℤ)^i *
      (x^(lowerDeg i)+(if i=0 then 0 else x^(upperDeg i))) [ZMOD x^n] := by
  have eq : enc x n E =
      ∑ j ∈ range n, (∑ i ∈ range l, (-1:ℤ)^i * twins i j) * x^j := by
    rw [enc_eq]
    apply sum_congr rfl
    intro j hj
    have h := e_sum j 0 l (by
      intro k hk
      have := hc k (hk.symm ▸ mem_range.mp hj)
      omega)
    simp only [zero_add] at h
    rw [← h]
    rfl
  rw [eq]
  simp_rw [sum_mul,mul_assoc]
  rw [sum_comm]
  apply congr_sum
  intro i _
  rw [← mul_sum]
  exact (both_terms _ _ _).mul_left _

def signedX (w : ℕ) (a : Bool) : ℤ := if a then -(2^w:ℤ) else 2^w

theorem sg_eq (w : ℕ) (a : Bool) (h d : ℕ) :
    sg a d h * ((2:ℤ)^w)^d = (-1:ℤ)^h * (signedX w a)^d := by
  cases a
  · simp [sg,signedX]
  · rw [sg,signedX,if_pos rfl,if_pos rfl,neg_pow ((2:ℤ)^w),mul_assoc]

theorem encode_e (w : ℕ) (a : Bool) (n l : ℕ) (hl : 0 < l) (hu : l ≤ 8192)
    (hc : ∀ k : ℤ, pentagonal k < n → k.natAbs < l) :
    enc (signedX w a) n E ≡ bot w a l + top w a l [ZMOD (signedX w a)^n] := by
  have h := e_power (signedX w a) n l hc
  rw [bot,top,encode_val _ _ _ lower_mono hl hu, encode_val _ _ _ upper_mono hl hu,
    ← sum_add_distrib]
  apply h.trans
  apply congr_sum
  intro i _
  rw [mul_add,sg_eq]
  split <;> simp only [mul_zero,zero_mul,sg_eq,Int.ModEq]

theorem sparse_range (f : ℕ → ℕ) (l : ℕ) :
    sparse ((List.range l).map f) = ∑ i ∈ range l, (X:ℤ⟦X⟧)^(f i) := by
  rw [sparse,List.map_map,← List.sum_toFinset _ (List.nodup_range),List.toFinset_range]
  rfl

theorem enc_squares (x : ℤ) (n l : ℕ) (f : ℕ → ℕ) :
    enc x n (sparse ((List.range l).map f)) ≡
      ∑ i ∈ range l, x^(f i) [ZMOD x^n] := by
  rw [sparse_range]
  induction l with
  | zero => rw [range_zero,sum_empty,sum_empty,enc_zero]
  | succ l ih =>
    rw [sum_range_succ,sum_range_succ,enc_add]
    exact ih.add (enc_xpow _ _ _)

theorem enc_t (w n : ℕ) :
    enc (2^w) n T ≡ 1+(plusSq w+plusSq w)-(minusSq w+minusSq w)
      [ZMOD ((2:ℤ)^w)^n] := by
  have he : Monotone evenDeg := by
    intro i j h
    unfold evenDeg
    exact Nat.pow_le_pow_left (by omega) _
  have ho : Monotone oddDeg := by
    intro i j h
    unfold oddDeg
    exact Nat.pow_le_pow_left (by omega) _
  have hp : enc (2^w) n (sparse evSq) ≡ plusSq w [ZMOD ((2:ℤ)^w)^n] := by
    rw [plusSq,encode_val w evenDeg _ he (by decide) (by decide)]
    simp only [one_mul]
    exact enc_squares _ _ 974 evenDeg
  have hm : enc (2^w) n (sparse odSq) ≡ minusSq w [ZMOD ((2:ℤ)^w)^n] := by
    rw [minusSq,encode_val w oddDeg _ ho (by decide) (by decide)]
    simp only [one_mul]
    exact enc_squares _ _ 975 oddDeg
  rw [T_squares,enc_sub,enc_add,enc_add,enc_add]
  exact ((enc_one _ _).add (hp.add hp)).sub (hm.add hm)
end SunCheck

-- Bounds for sparse convolutions and identities for evaluating even coefficients.
namespace SunCheck
open PowerSeries Finset Sun15595

theorem enc_const_mul (b : ℤ) (n : ℕ) (a : ℤ) (f : ℤ⟦X⟧) :
    enc b n (C a * f) = a * enc b n f := by
  simp only [enc_eq,coeff_C_mul,mul_sum,mul_assoc]

noncomputable def wordSeries (b x : ℕ) : ℤ⟦X⟧ :=
  PowerSeries.mk (fun i => (digit b i x : ℤ))

theorem wordCoeff (b x i : ℕ) :
    coeff i (wordSeries b x) = (digit b i x : ℤ) := by rw [wordSeries,coeff_mk]

theorem enc_word (b x n : ℕ) (hb : 0 < b) :
    enc (b : ℤ) n (wordSeries b x) ≡ (x:ℤ) [ZMOD (b:ℤ)^n] := by
  have h := congrArg (Nat.cast : ℕ → ℤ) (digit_sum b x n hb)
  simp only [Nat.cast_add,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow] at h
  rw [Int.modEq_iff_dvd,enc_eq]
  simp only [wordCoeff]
  refine ⟨↑(x / b^n), ?_⟩
  rw [mul_comm]
  exact sub_eq_iff_eq_add'.mpr h.symm

theorem sparse_action {D : ℤ} {f : ℤ⟦X⟧} {i : ℕ}
    (hD : 0 ≤ D) (hf : ∀ j ≤ i, |coeff j f| ≤ D) (ds : List ℕ) :
    |coeff i (sparse ds * f)| ≤ (ds.length : ℤ) * D := by
  induction ds with
  | nil => simp [sparse_nil]
  | cons d ds ih =>
    rw [sparse_cons,add_mul,map_add,coeff_X_pow_mul',List.length_cons,Nat.cast_add,
      Nat.cast_one,add_mul,one_mul,add_comm _ D]
    apply (abs_add_le _ _).trans
    refine add_le_add ?_ ih
    split
    · exact hf _ (Nat.sub_le _ _)
    · rwa [abs_zero]

theorem square_bound {D : ℤ} {f : ℤ⟦X⟧} {i : ℕ}
    (hD : 0 ≤ D) (hf : ∀ j ≤ i, |coeff j f| ≤ D) :
    |coeff i (T * f)| ≤ 3899 * D := by
  have e := sparse_action hD hf evSq
  have o := sparse_action hD hf odSq
  rw [len_ev] at e
  rw [len_od] at o
  have s := hf i le_rfl
  rw [T,sub_mul,add_mul,add_mul,add_mul,one_mul,map_sub,map_add,map_add,map_add]
  rw [abs_le] at e o s ⊢
  norm_num only [Nat.cast_ofNat] at e o
  omega

theorem pair_even (x : ℤ) (n : ℕ) (p : ℤ⟦X⟧) :
    enc x (2*n) p + enc (-x) (2*n) p = 2 * enc (x^2) n (evenPart p) := by
  rw [enc_eq,enc_eq,enc_eq,block_sums,block_sums,← sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [sum_range_succ,sum_range_one,sum_range_succ,sum_range_one]
  simp only [evenPart,coeff_mk,Nat.add_zero,pow_succ,pow_mul]
  ring

theorem pair_congr (x : ℤ) (n : ℕ) (p : ℤ⟦X⟧) (y : ℤ)
    (hp : enc x (2*(n+1)) p + enc (-x) (2*(n+1)) p ≡ 2*y [ZMOD 2*(x^2)^n]) :
    enc (x^2) n (evenPart p) ≡ y [ZMOD (x^2)^n] := by
  rw [pair_even] at hp
  exact (enc_mono _ (Nat.le_succ n) _).trans (Int.ModEq.mul_left_cancel' (by decide) hp)

theorem word_mask_bound (w b x y i n : ℕ)
    (hb : b < 2^w) (hw : 1 < (2:ℕ)^w)
    (hy : y = stripe (2^w) b n) (h : x &&& y = x) (hi : i < n) :
    digit (2^w) i x ≤ b := by
  have e := congrArg (digit (2^w) i) h
  rw [digit_and,hy,digit_stripe _ _ hw hb n i hi] at e
  exact le_trans (le_of_eq e.symm) Nat.and_le_right

theorem scaled_remainder (v y off size : ℕ) (hv : v >>> off <<< off = v) :
    ((v >>> off) * (y &&& ((1:ℕ) <<< (size-off) - 1))) <<< off ≡
      v*y [MOD (1:ℕ) <<< size] := by
  have a : 2^size ∣ 2^(size-off) * (2:ℕ)^off := by
    rw [← pow_add]
    exact pow_dvd_pow _ (by omega)
  simp only [Nat.shiftLeft_eq,one_mul,Nat.and_two_pow_sub_one_eq_mod]
  apply Nat.ModEq.of_dvd a
  have hh := ((Nat.mod_modEq y (2^(size-off))).mul_left (v >>> off)).mul_right' (2^off)
  rw [mul_right_comm (v >>> off) y,← Nat.shiftLeft_eq (v >>> off) off, hv] at hh
  exact hh

end SunCheck
