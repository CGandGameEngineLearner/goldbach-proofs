import Conjectures.Goldbach.RoughTwoResidueProgressionUpperSieve
import Conjectures.Goldbach.BinaryShiftShortMixedEnergy

/-!
The sieve variable is q.  A single even residue can encode the second
forbidden class modulo every small prime, including primes dividing v.
This leaves just one forbidden class at such primes.
-/
noncomputable section
open Finset Filter
namespace SASH

def singular (N : ℕ) : ℝ :=
  ∏ p ∈ N.primeFactors.filter (2 < ·), ((p:ℝ)-1)/((p:ℝ)-2)

namespace Kernel

def candidates (U N v : ℕ) := (Icc 1 U).filter (fun q =>
  q.Prime ∧ v*q < N ∧ ∀ r ∈ (N-v*q).primeFactors, N < r^3 ∧ r.Prime)

def W (U N v : ℕ) := N * v^(2*U.factorial-1)

def rho (n p : ℕ) := (if p ∣ n then (1:ℝ) else 2) / p

set_option maxHeartbeats 2500000 in
lemma avoid {U N v p q : ℕ} (hp : p.Prime) (hpU : p ≤ U) (hpq : p < q)
    (hpc : p ^ 3 ≤ N) (hq : q ∈ candidates U N v) : ¬p ∣ q ∧ q % p ≠ W U N v % p := by
  obtain ⟨_,hqp,hlt,hfac⟩ := mem_filter.mp hq
  have hnot : ¬p ∣ q := fun h => (ne_of_lt hpq) ((Nat.prime_dvd_prime_iff_eq hp hqp).mp h)
  have hU := Nat.factorial_pos U
  refine ⟨hnot, ?_⟩
  intro h
  have hm : q ≡ W U N v [MOD p] := h
  by_cases hd : p ∣ v
  · have hd' : p ∣ v^(2*U.factorial-1) := hd.trans (dvd_pow_self _ (by omega))
    exact hnot ((hm.dvd_iff (dvd_refl p)).mpr (dvd_mul_of_dvd_right hd' _))
  have hφ : p.totient ∣ 2*U.factorial := by
    apply dvd_mul_of_dvd_right
    exact Nat.dvd_factorial (Nat.totient_pos.mpr hp.pos) ((Nat.totient_le _).trans hpU)
  have he : v^(2*U.factorial) ≡ 1 [MOD p] := by
    obtain ⟨k,hk⟩ := hφ
    rw [hk,pow_mul]
    simpa only [one_pow] using
      (Nat.ModEq.pow_totient (hp.coprime_iff_not_dvd.mpr hd).symm).pow k
  have hmod : v*q ≡ N [MOD p] := by
    rw [mul_comm]
    apply (hm.mul_right v).trans
    unfold W
    rw [mul_assoc,← pow_succ,show 2*U.factorial - 1 + 1 = 2*U.factorial by omega]
    simpa only [mul_one] using he.mul_left N
  have hd' := (Nat.modEq_iff_dvd' hlt.le).mp hmod
  exact not_lt.mpr hpc (hfac p (Nat.mem_primeFactors.mpr ⟨hp,hd',by omega⟩)).1

set_option maxHeartbeats 2500000 in
lemma sift {U N v R z : ℕ} (hN : 0 < N) (hE : Even N) (hv : 0 < v) (hR : 2 ≤ R)
    (hzU : z ≤ U) (hzN : z^3 ≤ N)
    (hlog : ∑ p ∈ Nat.primesLE z, rho (W U N v) p * Real.log p ≤ Real.log R / 2) :
    ((candidates U N v).card:ℝ) ≤ (z:ℝ) +
      (2 * ((U:ℝ)+1) * (∏ p ∈ Nat.primesLE z, (1 - rho (W U N v) p)) +
       ((R:ℝ)*(1 + Real.log R))^2) := by
  let B := (range (U+1)).filter fun i => ∀ p ∈ Nat.primesLE z,
    ¬p ∣ (0+1*i) ∧ (0+1*i) % p ≠ W U N v % p
  have hs : candidates U N v ⊆ Icc 1 z ∪ B := by
    intro q hq
    obtain ⟨hq1,hqU⟩ := mem_Icc.mp (mem_filter.mp hq).1
    apply mem_union.mpr
    rcases le_or_gt q z with h|h
    · exact Or.inl (mem_Icc.mpr ⟨hq1,h⟩)
    right
    refine mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩
    intro p hp
    obtain ⟨hpz,hpp⟩ := Nat.mem_primesLE.mp hp
    simpa only [one_mul,zero_add] using avoid hpp (hpz.trans hzU) (hpz.trans_lt h)
      ((Nat.pow_le_pow_left hpz 3).trans hzN) hq
  have hcard : (candidates U N v).card ≤ z + B.card := by
    simpa [Nat.card_Icc] using (card_le_card hs).trans (card_union_le _ _)
  have hp : ∀ p ∈ Nat.primesLE z, p.Prime ∧ ¬p ∣ 1 := fun p h =>
    ⟨(Nat.mem_primesLE.mp h).2, (Nat.mem_primesLE.mp h).2.not_dvd_one⟩
  have hW : 0 < W U N v := by unfold W; positivity
  have hW' : Even (W U N v) := hE.mul_right _
  have hsieve := (Conjectures.Goldbach.RoughTwoResidueProgressionUpperSieve
    (W U N v) 0 1 (U+1) R hW hW' one_pos hR (Nat.primesLE z) hp).2 hlog
  refine (show ((candidates U N v).card:ℝ) ≤ (z:ℝ) + B.card by exact_mod_cast hcard).trans ?_
  apply add_le_add le_rfl
  rw [← Nat.cast_one (R := ℝ), ← Nat.cast_add]
  exact hsieve

end Kernel
end SASH

end

noncomputable section
open Finset Filter
namespace SASH.Kernel

def f (p : ℕ) := (p:ℝ) / ((p:ℝ)-1)

def corr (n p : ℕ) := if p ∣ n then f p else 1

set_option maxHeartbeats 2500000 in
lemma f_ge {p : ℕ} (hp : p.Prime) : 1 ≤ f p := by
  have h1 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  unfold f
  rw [le_div_iff₀ (by linarith)]
  linarith

set_option maxHeartbeats 2500000 in
lemma corr_ge (n : ℕ) {p : ℕ} (hp : p.Prime) : 1 ≤ corr n p := by
  unfold corr
  split
  · exact f_ge hp
  · exact le_rfl

set_option maxHeartbeats 2500000 in
lemma prod_f {n : ℕ} (hn : 0 < n) : (∏ p ∈ n.primeFactors, f p) = (n:ℝ) / n.totient := by
  have ht : (0:ℝ) < n.totient := by exact_mod_cast Nat.totient_pos.mpr hn
  have hsub (p : ℕ) (h : p ∈ n.primeFactors) : 0 < (p:ℝ) - 1 :=
    sub_pos.mpr (by exact_mod_cast (Nat.mem_primeFactors.mp h).1.one_lt)
  have hprod := prod_pos hsub
  have he : (n.totient:ℝ) * (∏ p ∈ n.primeFactors, (p:ℝ)) =
      (n:ℝ) * ∏ p ∈ n.primeFactors, ((p:ℝ)-1) := by
    have hh := congrArg (Nat.cast : ℕ → ℝ) (Nat.totient_mul_prod_primeFactors n)
    simp only [Nat.cast_mul,Nat.cast_prod] at hh
    rw [hh]
    congr 1
    refine prod_congr rfl fun p hp => ?_
    rw [Nat.cast_sub (Nat.mem_primeFactors.mp hp).1.pos,Nat.cast_one]
  unfold f
  rw [prod_div_distrib,div_eq_div_iff hprod.ne' ht.ne',mul_comm]
  exact he

set_option maxHeartbeats 2500000 in
lemma corr_bound {n : ℕ} (hn : 0 < n) (z : ℕ) :
    ∏ p ∈ Nat.primesLE z, corr n p ≤ (n:ℝ)/n.totient := by
  unfold corr
  rw [← prod_filter, ← prod_f hn]
  apply prod_le_prod_of_subset_of_one_le₀
  · intro p hp
    obtain ⟨hp,hd⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨(Nat.mem_primesLE.mp hp).2,hd,hn.ne'⟩
  · intro p hp
    exact zero_le_one.trans (f_ge (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2)
  · exact fun p hp _ => f_ge (Nat.mem_primeFactors.mp hp).1

set_option maxHeartbeats 2500000 in
lemma N_bound {N : ℕ} (hN : 0 < N) (he : Even N) :
    (N:ℝ)/N.totient ≤ 2 * singular N := by
  have h2 : 2 ∈ N.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two,even_iff_two_dvd.mp he,hN.ne'⟩
  have hset : N.primeFactors.erase 2 = N.primeFactors.filter (2 < ·) := by
    ext p
    rw [mem_erase,mem_filter]
    constructor
    · rintro ⟨hne,hp⟩
      have := (Nat.mem_primeFactors.mp hp).1.two_le
      exact ⟨hp,by omega⟩
    · exact fun h => ⟨ne_of_gt h.2,h.1⟩
  rw [← prod_f hN,← mul_prod_erase _ _ h2,hset,show f 2 = 2 by norm_num [f]]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply prod_le_prod₀
  · exact fun p hp => zero_le_one.trans (f_ge (Nat.mem_primeFactors.mp (mem_filter.mp hp).1).1)
  · intro p hp
    have h2' : (2:ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2
    unfold f
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith

set_option maxHeartbeats 2500000 in
lemma singular_ge (N : ℕ) : 1 ≤ singular N := by
  apply one_le_prod₀
  intro p hp
  have h2 : (2:ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2
  rw [le_div_iff₀ (by linarith)]
  linarith

set_option maxHeartbeats 2500000 in
lemma local_prod {U N v p : ℕ} (hp : p.Prime) :
    1 - rho (W U N v) p ≤ (1 - 1 / (p:ℝ))^2 * corr N p * corr v p := by
  have hp1 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (0:ℝ) < p := by linarith
  have hh := corr_ge N hp
  have hv := corr_ge v hp
  have hid : (1 - 1/(p:ℝ))^2 * f p = 1 - 1/(p:ℝ) := by
    have h := sub_pos.mpr hp1
    unfold f
    field_simp
  have hn : 0 ≤ 1 - 1/(p:ℝ) := sub_nonneg.mpr ((div_le_one hp0).mpr hp1.le)
  unfold rho
  by_cases hd : p ∣ W U N v
  · rw [ite_eq_left hd]
    rcases hp.dvd_mul.mp hd with h | h
    · rw [show corr N p = f p from ite_eq_left h,hid]
      exact le_mul_of_one_le_right hn hv
    · rw [show corr v p = f p from ite_eq_left (hp.dvd_of_dvd_pow h),mul_right_comm,hid]
      exact le_mul_of_one_le_right hn hh
  · rw [ite_eq_right hd]
    have haux : 1 - 2/(p:ℝ) ≤ (1 - 1/(p:ℝ))^2 := by
      rw [show (2:ℝ)/p = 2*(1/p) by ring]
      nlinarith [sq_nonneg (1/(p:ℝ))]
    exact haux.trans ((le_mul_of_one_le_right (sq_nonneg _) hh).trans
      (le_mul_of_one_le_right (mul_nonneg (sq_nonneg _) (zero_le_one.trans hh)) hv))

set_option maxHeartbeats 2500000 in
lemma product_bound {U N v : ℕ} (hN : 0 < N) (he : Even N) (hv : 0 < v) (z : ℕ) :
    ∏ p ∈ Nat.primesLE z, (1 - rho (W U N v) p) ≤
      (∏ p ∈ Nat.primesLE z, (1 - 1/(p:ℝ)))^2 * (2 * singular N) * ((v:ℝ)/v.totient) := by
  have hn (p : ℕ) (hp : p ∈ Nat.primesLE z) : 0 ≤ 1 - rho (W U N v) p := by
    have h2 : (2:ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
    unfold rho
    apply sub_nonneg.mpr
    rw [div_le_one (by linarith)]
    split <;> linarith
  refine (prod_le_prod₀ hn (fun p hp => local_prod (U := U) (N := N) (v := v)
    (Nat.mem_primesLE.mp hp).2)).trans ?_
  rw [prod_mul_distrib,prod_mul_distrib,prod_pow]
  have hnn : 0 ≤ ∏ p ∈ Nat.primesLE z, corr v p :=
    prod_nonneg fun p hp => zero_le_one.trans (corr_ge v (Nat.mem_primesLE.mp hp).2)
  have hsn := zero_le_one.trans (singular_ge N)
  exact mul_le_mul (mul_le_mul_of_nonneg_left ((corr_bound hN z).trans (N_bound hN he))
    (sq_nonneg _)) (corr_bound hv z) hnn (by positivity)

end SASH.Kernel

end

noncomputable section
open Finset Filter
namespace SASH.Kernel

/- The two Mertens estimates used here are those formalized in
   Conjectures.Goldbach.BinaryShiftShortMixedEnergy. -/
open ErdosStraus.PrimeEstimates.Mertens in
set_option maxHeartbeats 2500000 in
lemma mertens : ∃ B : ℝ, 0 < B ∧ ∀ x : ℝ, 2 ≤ x →
    (∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 - 1/(p:ℝ))) ≤ B / Real.log x := by
  obtain ⟨C,hC,hm⟩ := mertensSecond
  let K := C / Real.log 2 - mertensSecondConstant
  refine ⟨Real.exp K,Real.exp_pos _,?_⟩
  intro x hx
  have hL := Real.log_pos (by linarith : 1 < x)
  have hrec : Real.log (Real.log x) - K ≤ ∑ p ∈ Nat.primesLE ⌊x⌋₊, 1/(p:ℝ) := by
    have hb := (abs_le.mp (hm x hx)).1
    have hle := div_le_div_of_nonneg_left hC.le (Real.log_pos (by norm_num : (1:ℝ) < 2))
      (Real.log_le_log (by norm_num) hx)
    change Real.log (Real.log x) - K ≤ primeReciprocalSum ⌊x⌋₊
    unfold K
    linarith
  calc
    _ ≤ ∏ p ∈ Nat.primesLE ⌊x⌋₊, Real.exp (-(1/(p:ℝ))) := by
      apply prod_le_prod₀
      · intro p hp
        have hp' : (1:ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.pos
        exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr hp')
      · intro p _
        linarith [Real.add_one_le_exp (-(1/(p:ℝ)))]
    _ ≤ Real.exp (K - Real.log (Real.log x)) := by
      rw [← Real.exp_sum,sum_neg_distrib,Real.exp_le_exp]
      linarith
    _ = _ := by rw [Real.exp_sub,Real.exp_log hL]

set_option maxHeartbeats 2500000 in
lemma prime_log_cost : ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ) (x : ℝ), 2 ≤ x →
    ∑ p ∈ Nat.primesLE ⌊x⌋₊, rho n p * Real.log p ≤ 2 * (Real.log x + K) := by
  obtain ⟨K,hK,hm⟩ := WeightedTorusJets.Mertens.prime_log_div_bounded_error
  refine ⟨K,hK,?_⟩
  intro n x hx
  have hh := (abs_le.mp (hm x (by linarith))).2
  calc
    _ ≤ ∑ p ∈ Nat.primesLE ⌊x⌋₊, 2 * (Real.log p / p) := by
      refine sum_le_sum fun p hp => ?_
      have hu : rho n p ≤ (2:ℝ)/p := by
        unfold rho
        apply div_le_div_of_nonneg_right _ (by positivity)
        split <;> norm_num
      exact (mul_le_mul_of_nonneg_right hu (Real.log_natCast_nonneg p)).trans_eq (by ring)
    _ ≤ _ := by rw [← mul_sum]; linarith

def y (U : ℕ) := (U:ℝ)^((1:ℝ)/64)
def level (U : ℕ) := ⌈(U:ℝ)^((1:ℝ)/8)⌉₊

set_option maxHeartbeats 2500000 in
lemma prep (K : ℝ) : ∀ᶠ U : ℕ in atTop, 2 ≤ U ∧ 2 ≤ y U ∧ 64*K ≤ Real.log U ∧
    (Real.log U)^2 ≤ Real.sqrt U := by
  have hL : Tendsto (fun U : ℕ => Real.log (U:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hy : Tendsto y atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/64)).comp tendsto_natCast_atTop_atTop
  have hsmall := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0:ℝ)<1/2)).bound
    (by norm_num : (0:ℝ)<1)
  filter_upwards [eventually_ge_atTop 2,hy.eventually (eventually_ge_atTop 2),
    hL.eventually (eventually_ge_atTop (64*K)),tendsto_natCast_atTop_atTop.eventually hsmall]
    with U hU hy' hK hs
  refine ⟨hU,hy',hK,?_⟩
  rw [Real.sqrt_eq_rpow]
  simpa only [Real.rpow_two,Real.norm_of_nonneg (sq_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg U) ((1:ℝ)/2)),one_mul] using hs

set_option maxHeartbeats 2500000 in
lemma sizes {U : ℕ} (hU : 2 ≤ U) (hy : 2 ≤ y U) :
    ⌊y U⌋₊ ≤ U ∧ (⌊y U⌋₊)^3 ≤ U ∧ ((⌊y U⌋₊:ℕ):ℝ) ≤ Real.sqrt U ∧
    2 ≤ level U ∧ Real.log U/8 ≤ Real.log (level U) ∧
    ((level U:ℝ) * (1+Real.log (level U)))^2 ≤ 16 * Real.sqrt U := by
  have hU1 : (1:ℝ) ≤ U := by exact_mod_cast (show 1 ≤ U by omega)
  have hU0 : (0:ℝ) < U := by linarith
  have hlow := Nat.floor_le (by linarith : 0 ≤ y U)
  have hyR : y U ≤ (U:ℝ)^((1:ℝ)/8) :=
    Real.rpow_le_rpow_of_exponent_le hU1 (by norm_num : (1:ℝ)/64 ≤ 1/8)
  have hR : (U:ℝ)^((1:ℝ)/8) ≤ level U := Nat.le_ceil _
  have hR2 : (2:ℝ) ≤ level U := (hy.trans hyR).trans hR
  have hR0 : (0:ℝ) < level U := by linarith
  refine ⟨?_,?_,?_,by exact_mod_cast hR2,?_,?_⟩
  · have h := Real.rpow_le_rpow_of_exponent_le hU1 (by norm_num : (1:ℝ)/64 ≤ 1)
    rw [Real.rpow_one] at h
    exact_mod_cast hlow.trans h
  · have h : (y U)^3 ≤ (U:ℝ) := by
      unfold y
      rw [← Real.rpow_mul_natCast hU0.le]
      exact (Real.rpow_le_rpow_of_exponent_le hU1
        (by norm_num : (1:ℝ)/64*(3:ℕ) ≤ 1)).trans_eq (Real.rpow_one _)
    exact_mod_cast (pow_le_pow_left₀ (by positivity) hlow 3).trans h
  · rw [Real.sqrt_eq_rpow]
    exact hlow.trans (Real.rpow_le_rpow_of_exponent_le hU1 (by norm_num : (1:ℝ)/64 ≤ 1/2))
  · have h := Real.log_le_log (by positivity) hR
    rw [Real.log_rpow hU0] at h
    linarith
  · have hR' : (level U:ℝ) ≤ 2*(U:ℝ)^((1:ℝ)/8) := by
      have hh : (level U:ℝ) < (U:ℝ)^((1:ℝ)/8) + 1 := Nat.ceil_lt_add_one (by positivity)
      linarith
    have hlog : 1+Real.log (level U) ≤ (level U:ℝ) := by
      linarith [Real.log_le_sub_one_of_pos hR0]
    have hlog0 := Real.log_natCast_nonneg (level U)
    calc
      _ ≤ ((level U:ℝ) * level U)^2 :=
        pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hlog hR0.le) 2
      _ = (level U:ℝ)^4 := by ring
      _ ≤ (2*(U:ℝ)^((1:ℝ)/8))^4 := pow_le_pow_left₀ hR0.le hR' 4
      _ = _ := by
        rw [mul_pow,← Real.rpow_mul_natCast hU0.le,Real.sqrt_eq_rpow]
        norm_num

end SASH.Kernel

end

noncomputable section
open Finset Filter
namespace SASH
namespace Kernel

set_option maxHeartbeats 2500000 in
lemma combine {B : ℝ} {U N v : ℕ} (hU : 2 ≤ U) (hv : 0 < v)
    (hsmall : (Real.log U)^2 ≤ Real.sqrt U)
    (ht : ((candidates U N v).card:ℝ) ≤ Real.sqrt U +
      (2*((U:ℝ)+1)*((B / Real.log (y U))^2 * (2*singular N) * ((v:ℝ)/v.totient)) +
        16*Real.sqrt U)) :
    ((candidates U N v).card:ℝ) ≤
      (17 + 8*(64*B)^2) * singular N * (v:ℝ) / v.totient * U / (Real.log U)^2 := by
  have hU1 : (1:ℝ) < U := by exact_mod_cast (show 1 < U by omega)
  have hU0 : (0:ℝ) < U := by linarith
  have hL := Real.log_pos hU1
  have hs := singular_ge N
  have hs0 : 0 < singular N := by linarith
  have hv0 : (0:ℝ) < v.totient := by exact_mod_cast Nat.totient_pos.mpr hv
  have hv1 : 1 ≤ (v:ℝ)/v.totient :=
    (one_le_div hv0).mpr (by exact_mod_cast Nat.totient_le v)
  have hdev : Real.sqrt U ≤ U / (Real.log U)^2 := by
    rw [le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left hsmall (Real.sqrt_nonneg _)).trans_eq
      (Real.mul_self_sqrt hU0.le)
  have hS : 1 ≤ singular N * ((v:ℝ)/v.totient) := one_le_mul_of_one_le_of_one_le hs hv1
  have hdev' := hdev.trans (le_mul_of_one_le_left (by positivity) hS)
  have hL' : Real.log (y U) = Real.log U/64 := by
    rw [y,Real.log_rpow hU0]
    ring
  refine ht.trans ?_
  rw [hL']
  calc
    _ ≤ 17 * (singular N * ((v:ℝ)/v.totient) * ((U:ℝ)/(Real.log U)^2)) +
        4*U * ((B / (Real.log U/64))^2 * (2*singular N) * ((v:ℝ)/v.totient)) := by
      have ht' := mul_le_mul_of_nonneg_right
        (show 2*((U:ℝ)+1) ≤ 4*U by linarith)
        (by positivity : 0 ≤ (B/(Real.log U/64))^2 * (2*singular N) * ((v:ℝ)/v.totient))
      linarith
    _ = _ := by ring

end Kernel
open Kernel

set_option maxHeartbeats 2500000 in
theorem sieve_kernel : ∃ C : ℝ, 0 < C ∧ ∃ U₀ : ℕ,
    ∀ U N v : ℕ, U₀ ≤ U → U ≤ N → 0 < v → Even N →
    ((((Icc 1 U).filter (fun q => q.Prime ∧ v*q < N ∧
      ∀ r ∈ (N-v*q).primeFactors, N < r^3 ∧ r.Prime)).card):ℝ) ≤
      C * singular N * (v:ℝ) / v.totient * U / (Real.log U)^2 := by
  obtain ⟨B,hB,hM⟩ := mertens
  obtain ⟨K,_,hK⟩ := prime_log_cost
  obtain ⟨U₀,h₀⟩ := eventually_atTop.mp (prep K)
  refine ⟨17 + 8*(64*B)^2,by positivity,U₀,?_⟩
  intro U N v hU hUN hv he
  obtain ⟨hU2,hy,hcost,hsmall⟩ := h₀ U hU
  have hU0 : (0:ℝ) < U := by exact_mod_cast (show 0 < U by omega)
  have hN : 0 < N := by omega
  obtain ⟨hzU,hz3,hz,hR,hL,herr⟩ := sizes hU2 hy
  have hlog := hK (W U N v) (y U) hy
  have hL' : Real.log (y U) = 1/64 * Real.log U := Real.log_rpow hU0 _
  have hS := sift hN he hv hR hzU (hz3.trans hUN)
    (show ∑ p ∈ Nat.primesLE ⌊y U⌋₊, rho (W U N v) p * Real.log p ≤
      Real.log (level U) / 2 by linarith)
  have hprod := product_bound (U := U) hN he hv ⌊y U⌋₊
  have hpos : 0 ≤ ∏ p ∈ Nat.primesLE ⌊y U⌋₊, (1 - 1/(p:ℝ)) := by
    apply prod_nonneg
    intro p hp
    have hp' : (1:ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.pos
    exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr hp')
  have hs := zero_le_one.trans (singular_ge N)
  refine combine hU2 hv hsmall (hS.trans (add_le_add hz
    (add_le_add (mul_le_mul_of_nonneg_left (hprod.trans ?_) (by positivity)) herr)))
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hpos (hM _ hy) 2) (by positivity))
    (by positivity)

end SASH

end
