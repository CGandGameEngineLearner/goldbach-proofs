import Conjectures.TwinPrimes.Bgp212StadlmannTypeI.Rough

/-
SPDX-License-Identifier: Apache-2.0
Copyright OpenAI and contributors.
Adapted from PrimeGaps186, revision 61340d0b74163003b32756bb16e91d9209a5e330.
https://github.com/openai/PrimeGaps186
The fixed windows use the divisor normalization and finite support conversions
from the BGP212 Type II proof. The Taylor estimate uses the shortened frequency
range. The remaining divisor choices use the full range.
-/

open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise

open MeasureTheory AddChar Filter Metric

namespace Stad212
open PrimeGap186 ArithmeticFunction
noncomputable section

def term (f : ℕ →₀ ℂ) (q a n : ℕ) : ℂ :=
  (if n % q = a % q then f n else 0) -
  (if n.Coprime q then f n else 0) / (q.totient : ℂ)

def mask (f : ℕ →₀ ℂ) (q r a : ℕ) : ℂ :=
  fullDiscrepancy (f.filter fun n => n.Coprime r) q a

theorem mask_eq (f : ℕ →₀ ℂ) (q r a : ℕ) :
    mask f q r a = ∑ n ∈ f.support with n.Coprime r, term f q a n := by
  rw [mask, fullDiscrepancy_eq_finsupp_sum, Finsupp.sum, Finsupp.support_filter]
  apply Finset.sum_congr rfl
  intro n hn
  rw [Finsupp.filter_apply, ite_eq_left (Finset.mem_filter.mp hn).2]
  rfl

def component (f : ℕ →₀ ℂ) (q a : ℕ) : ArithmeticFunction ℂ :=
  ⟨fun d => (moebius d : ℂ) * ∑ n ∈ f.support with d ∣ n, term f q a n, by simp⟩

theorem mask_sum (f : ℕ →₀ ℂ) (hf : ∀ n ∈ f.support, 0 < n) (q r a : ℕ) (hr : 0 < r) :
    mask f q r a = ∑ d ∈ r.divisors, component f q a d := by
  rw [mask_eq]
  change _ = ∑ d ∈ r.divisors, (moebius d : ℂ) * ∑ n ∈ f.support with d ∣ n, term f q a n
  simp only [Finset.sum_filter, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n hn
  have he (d : ℕ) : (if d ∣ n then (moebius d : ℂ) * term f q a n else 0) = (if d ∣ n then (moebius d : ℂ) else 0) * term f q a n := by simp [ite_mul]
  simp_rw [he]
  rw [← Finset.sum_mul]
  rw [sum_moebius_divisors_eq_coprimeIndicator (hf n hn) hr]
  simp only [ite_mul, one_mul, zero_mul]

theorem inv_mask (f : ℕ →₀ ℂ) (hf : ∀ n ∈ f.support, 0 < n) (q d a : ℕ) :
    component f q a d = ∑ e ∈ d.divisors, mask f q e a * (moebius (d/e) : ℂ) := by
  let g := component f q a
  have he : g = (g * (zeta : ArithmeticFunction ℂ)) * (moebius : ArithmeticFunction ℂ) := by
    rw [mul_assoc, mul_comm (zeta : ArithmeticFunction ℂ), coe_moebius_mul_coe_zeta, mul_one]
  change g d = _
  rw [he, ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
    (fun u v => (g * (zeta : ArithmeticFunction ℂ)) u * (moebius : ArithmeticFunction ℂ) v)]
  apply Finset.sum_congr rfl
  intro e he'
  rw [coe_mul_zeta_apply, mask_sum f hf q e a (Nat.pos_of_mem_divisors he')]
  rfl

theorem moebius_bound (n : ℕ) : ‖(moebius n : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_intCast]
  exact_mod_cast (abs_moebius_le_one (n := n))

theorem term_bound (f : ℕ →₀ ℂ) (q a n : ℕ) (hq : 0 < q) :
    ‖term f q a n‖ ≤ 2 * ‖f n‖ := by
  have ht : 1 ≤ ‖(q.totient : ℂ)‖ := by
    rw [Complex.norm_natCast]
    exact_mod_cast (Nat.totient_pos.mpr hq)
  rw [term, two_mul]
  apply (norm_sub_le ..).trans
  apply add_le_add
  · split <;> simp
  · rw [norm_div]
    exact (div_le_self (norm_nonneg _) ht).trans (by split <;> simp)

theorem component_sq (f : ℕ →₀ ℂ) (q a d : ℕ) (hq : 0 < q) (hd : 0 < d)
    (T N K L F : ℝ) (hT : 0 < T) (hN : 0 < N)
    (hs : ∀ n ∈ f.support, 0 < n ∧ (n : ℝ) ≤ T*N)
    (hm : (∑ n ∈ f.support, ‖f n‖ ^ 2) ≤ K*N*L^F) :
    ‖component f q a d‖ ^ 2 ≤ 4 * (T*N / (d:ℝ)) * (K*N*L^F) := by
  let S := f.support.filter (fun n => d ∣ n)
  have hcard : (S.card : ℝ) ≤ T*N / (d:ℝ) := by
    have hsub : S ⊆ (Finset.Ioc 0 ⌊T*N⌋₊).filter (fun n => d ∣ n) := by
      intro n hn
      obtain ⟨hm, hdn⟩ := Finset.mem_filter.mp hn
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨(hs n hm).1, Nat.le_floor (hs n hm).2⟩, hdn⟩
    have hc := Finset.card_le_card hsub
    rw [Nat.Ioc_filter_dvd_card_eq_div] at hc
    exact (Nat.cast_le.mpr hc).trans (Nat.cast_div_le.trans
      (div_le_div_of_nonneg_right (Nat.floor_le (by positivity)) (by positivity)))
  have hcs : (∑ n ∈ S, ‖f n‖) ^ 2 ≤ (S.card : ℝ) * ∑ n ∈ S, ‖f n‖ ^ 2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun n => ‖f n‖)
  have hsum : ‖component f q a d‖ ≤ 2 * ∑ n ∈ S, ‖f n‖ := by
    change ‖(moebius d : ℂ) * ∑ n ∈ S, term f q a n‖ ≤ _
    rw [norm_mul, Finset.mul_sum]
    exact (mul_le_of_le_one_left (norm_nonneg _) (moebius_bound _)).trans
      ((norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => term_bound f q a n hq))
  have hm' : (∑ n ∈ S, ‖f n‖ ^ 2) ≤ K*N*L^F :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
       (fun _ _ _ => sq_nonneg _)).trans hm
  refine (pow_le_pow_left₀ (norm_nonneg _) hsum 2).trans ?_
  rw [mul_pow, show (2:ℝ)^2 = 4 by norm_num, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (hcs.trans (mul_le_mul hcard hm' (by positivity) (by positivity))) (by norm_num)

theorem big_d (f : ℕ →₀ ℂ) (q a d : ℕ) (hq : 0 < q) (hd : 0 < d)
    (T N K L F A : ℝ) (hT : 0 < T) (hN : 0 < N) (hK : 0 < K) (hL : 1 ≤ L)
    (hs : ∀ n ∈ f.support, 0 < n ∧ (n : ℝ) ≤ T*N)
    (hm : (∑ n ∈ f.support, ‖f n‖ ^ 2) ≤ K*N*L^F)
    (hbig : L ^ (|F| + 2*A) ≤ (d:ℝ)) :
    ‖component f q a d‖ ≤ Real.sqrt (4*T*K) * N / L ^ A := by
  have hl : 0 < L := by linarith
  have hd' : 0 < (d : ℝ) := by positivity
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  apply (component_sq f q a d hq hd T N K L F hT hN hs hm).trans
  have hpow : L ^ F * (L^A)^2 ≤ (d : ℝ) := by
    rw [← Real.rpow_two (L^A), ← Real.rpow_mul hl.le, ← Real.rpow_add hl]
    exact (Real.rpow_le_rpow_of_exponent_le hL (by linarith [le_abs_self F])).trans hbig
  rw [div_pow, mul_pow (Real.sqrt _), Real.sq_sqrt (by positivity)]
  field_simp
  nlinarith only [hpow]

theorem small_d (f : ℕ →₀ ℂ) (q a d : ℕ) (hq : 0 < q) (hd : 0 < d)
    (hf : ∀ n ∈ f.support, 0 < n)
    (N K L A J : ℝ) (s : ℕ) (hN : 0 < N) (hK : 0 ≤ K) (hL : 1 ≤ L) (hJ : 0 < J)
    (hsize : (↑(q*d) : ℝ) ≤ L^J)
    (V : ℝ) (hV : 0 < V)
    (hpow : ∀ n : ℕ, n ≠ 0 → (n.divisors.card : ℝ) ^ (s+1) ≤ V * (n:ℝ) ^ J⁻¹)
    (hsw : ∀ e : ℕ, 0 < e → ‖mask f q e a‖ ≤
      K * ((q*e).divisors.card : ℝ)^s * N / L ^ (A+1)) :
    ‖component f q a d‖ ≤ V * K * N / L ^ A := by
  have hl : 0 < L := by linarith
  have hqd : q*d ≠ 0 := by positivity
  let t := ((q*d).divisors.card : ℝ)
  have htd : (d.divisors.card : ℝ) ≤ t :=
    Nat.cast_le.mpr (Finset.card_le_card (Nat.divisors_subset_of_dvd hqd (dvd_mul_left d q)))
  have hv : t ^ (s+1) ≤ V * L := by
    apply (hpow _ hqd).trans
    have hh := Real.rpow_le_rpow (by positivity) hsize (by positivity : 0 ≤ J⁻¹)
    rw [← Real.rpow_mul hl.le, mul_inv_cancel₀ hJ.ne', Real.rpow_one] at hh
    exact mul_le_mul_of_nonneg_left hh hV.le
  have ht : 0 ≤ t := by unfold t; positivity
  rw [inv_mask f hf]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _e ∈ d.divisors, K * t^s * N / L^(A+1) := by
      refine Finset.sum_le_sum fun e he => ?_
      have heq : ((q*e).divisors.card : ℝ) ≤ t := Nat.cast_le.mpr
        (Finset.card_le_card (Nat.divisors_subset_of_dvd hqd
          (mul_dvd_mul_left q (Nat.dvd_of_mem_divisors he))))
      rw [norm_mul]
      apply (mul_le_of_le_one_right (norm_nonneg _) (moebius_bound _)).trans
      apply (hsw e (Nat.pos_of_mem_divisors he)).trans
      gcongr
    _ = (d.divisors.card : ℝ) * (K * t^s * N / L^(A+1)) := by simp
    _ ≤ t * (K * t^s * N / L^(A+1)) := mul_le_mul_of_nonneg_right htd (by positivity)
    _ = t^(s+1) * (K * N / L^(A+1)) := by ring
    _ ≤ (V*L) * (K * N / L^(A+1)) := mul_le_mul_of_nonneg_right hv (by positivity)
    _ = _ := by rw [Real.rpow_add hl, Real.rpow_one]; field_simp

def variableSW (f : ℕ →₀ ℂ) (N x : ℝ) (S : ℝ → ℝ) (E : ℝ → ℕ) : Prop :=
  ∀ B > (0:ℝ), ∀ q r a : ℕ, 0 < q → 0 < r → a.Coprime q →
    ‖mask f q r a‖ ≤ |S B| * ((q*r).divisors.card : ℝ) ^ E B * N / (Real.log x) ^ B

theorem fixedSW (k : ℕ) (W c T : ℝ) (S : ℝ → ℝ) (E : ℝ → ℕ)
    (hW : 0 ≤ W) (hc : 0 < c) (hT : 0 < T) (A : ℝ) (hA : 0 < A) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ x : ℝ in Filter.atTop,
      ∀ (N : ℝ), x ^ (1/8:ℝ) ≤ N → N ≤ x ^ (2:ℝ) →
      ∀ f : ℕ →₀ ℂ, (∀ n ∈ f.support, c*N ≤ (n:ℝ) ∧ (n:ℝ) ≤ T*N) →
      (∀ n ∈ f.support, ‖f n‖ ≤ W * (n.divisors.card : ℝ)^k * (Real.log x)^k) →
      variableSW f N x S E →
      ∀ q r a : ℕ, 0 < q → 0 < r → a.Coprime q →
        ‖mask f q r a‖ ≤ K * ((q*r).divisors.card : ℝ)^1 * N / (Real.log x) ^ A := by
  obtain ⟨B,hB,hlarge⟩ := eventually_large_modulus_finsupp_discrepancy_le
    k W (1/8) c T 2 (by norm_num) hc hT A hA
  obtain ⟨K,F,hK,hmom⟩ := opening_moment k k W T hW hT
  let J := B + (|F| + 2*A)
  have hJ : 0 < J := by unfold J; positivity
  obtain ⟨V,hV,hpow⟩ := exists_divisorPower_bound (E (A+1)+1) (inv_pos.mpr hJ)
  let U := 1 + V * |S (A+1)| + Real.sqrt (4*T*K)
  have hU : 1 ≤ U := by
    unfold U
    linarith only [mul_nonneg hV.le (abs_nonneg (S (A+1))), Real.sqrt_nonneg (4*T*K)]
  have hU0 := zero_lt_one.trans_le hU
  refine ⟨U,hU0,?_⟩
  filter_upwards [hlarge, hmom, Filter.eventually_ge_atTop (Real.exp 1)]
    with x hbig hm hx
  have hx0 := (Real.exp_pos 1).trans_le hx
  have hl : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr hx
  have hl0 := zero_lt_one.trans_le hl
  intro N hlo hhi f hs hw hsw q r a hq hr ha
  have hN := (Real.rpow_pos_of_pos hx0 _).trans_le hlo
  have hqr : q*r ≠ 0 := by positivity
  rw [pow_one]
  by_cases hqbig : (Real.log x)^B < (q:ℝ)
  · have hh := hbig N hlo hhi q hq hqbig a ha r hr f hs
      (fun n hn => by simpa only [Real.rpow_natCast] using hw n hn)
    have hm' : mask f q r a =
        (∑ n ∈ f.support with Nat.ModEq q n a ∧ Nat.Coprime n r, f n) -
        (q.totient : ℂ)⁻¹ * ∑ n ∈ f.support with Nat.Coprime n q ∧ Nat.Coprime n r, f n := by
      rw [mask_eq]
      unfold term
      rw [Finset.sum_sub_distrib, ← Finset.sum_div, div_eq_inv_mul]
      congr 1
      · rw [Finset.sum_filter, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro n _
        unfold Nat.ModEq; split_ifs <;> first | rfl | tauto
      · congr 1
        rw [Finset.sum_filter, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro n _
        split_ifs <;> first | rfl | tauto
    rw [hm']
    rw [Real.rpow_neg hl0.le] at hh
    apply hh.trans
    rw [← div_eq_mul_inv]
    have hqle : (q.divisors.card:ℝ) ≤ ((q*r).divisors.card:ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card (Nat.divisors_subset_of_dvd hqr (dvd_mul_right q r)))
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (hqle.trans (le_mul_of_one_le_left (by positivity) hU)) hN.le) (by positivity)
  have hf (n : ℕ) (hn : n ∈ f.support) : 0 < n :=
    Nat.cast_pos.mp ((mul_pos hc hN).trans_le (hs n hn).1)
  have hhi' : N ≤ x ^ (2:ℕ) := by simpa using hhi
  have hm' := hm N hN hhi' f (fun n hn => ⟨hf n hn, (hs n hn).2,
    by simpa only [Real.rpow_natCast] using hw n hn⟩)
  rw [mask_sum f hf q r a hr]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _d ∈ r.divisors, U * N / (Real.log x)^A := by
      refine Finset.sum_le_sum fun d hd => ?_
      have hd0 := Nat.pos_of_mem_divisors hd
      by_cases hdb : (Real.log x) ^ (|F| + 2*A) ≤ (d:ℝ)
      · apply (big_d f q a d hq hd0 T N K _ F A hT hN hK hl
          (fun n hn => ⟨hf n hn, (hs n hn).2⟩) hm' hdb).trans
        have ht : Real.sqrt (4*T*K) ≤ U := le_add_of_nonneg_left (by positivity)
        gcongr
      · have hsize : (↑(q*d) : ℝ) ≤ (Real.log x)^J := by
          dsimp only [J]
          rw [Nat.cast_mul, Real.rpow_add hl0 B (|F|+2*A)]
          exact mul_le_mul (le_of_not_gt hqbig) (le_of_not_ge hdb) (by positivity) (by positivity)
        apply (small_d f q a d hq hd0 hf N |S (A+1)| _ A J (E (A+1))
          hN (abs_nonneg _) hl hJ hsize V hV hpow
          (fun e he => hsw _ (by positivity : 0 < A+1) q e a hq he ha)).trans
        have ht : V * |S (A+1)| ≤ U := (le_add_of_nonneg_left zero_le_one).trans
          (le_add_of_nonneg_right (by positivity))
        gcongr
    _ = U * (r.divisors.card : ℝ) * N / (Real.log x)^A := by
      rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ _ := by
      have hh : (r.divisors.card:ℝ) ≤ ((q*r).divisors.card:ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card (Nat.divisors_subset_of_dvd hqr (dvd_mul_left r q)))
      gcongr

end
end Stad212

open PrimeGap186
namespace Stad212
noncomputable section
structure Box where
  M : ℝ
  N : ℝ
  u : ℕ →₀ ℂ
  v : ℕ →₀ ℂ

structure Good (c C W : ℝ) (k : ℕ) (S : ℝ → ℝ) (E : ℝ → ℕ) (x : ℝ) (z : Box) : Prop where
  scales : x / C ≤ z.M * z.N ∧ z.M * z.N ≤ C * x ∧
    x ^ (1/2-1/4:ℝ) ≤ z.N ∧ z.N ≤ x ^ (1/2:ℝ)
  supp : (∀ n ∈ z.u.support, c*z.M ≤ (n:ℝ) ∧ (n:ℝ) ≤ C*z.M) ∧
         (∀ n ∈ z.v.support, c*z.N ≤ (n:ℝ) ∧ (n:ℝ) ≤ C*z.N)
  coeff : ∀ n : ℕ,
    ‖z.u n‖ ≤ W * (n.divisors.card:ℝ)^k * (Real.log x)^k ∧
    ‖z.v n‖ ≤ W * (n.divisors.card:ℝ)^k * (Real.log x)^k
  sw : variableSW z.v z.N x S E

theorem fallback (c C W : ℝ) (k : ℕ) (S : ℝ → ℝ) (E : ℝ → ℕ) (x : ℝ)
    (hC : 1 ≤ C) (hW : 0 ≤ W) (hx : Real.exp 1 ≤ x) :
    Good c C W k S E x ⟨x^(1/2:ℝ), x^(1/2:ℝ), 0, 0⟩ := by
  have hx1 := Real.exp_one_gt_two.le.trans hx
  have hx1' : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hlog := Real.log_nonneg hx1'
  constructor
  · dsimp
    rw [← Real.rpow_add hx0, show (1/2 + 1/2 : ℝ) = 1 by norm_num, Real.rpow_one]
    exact ⟨div_le_self hx0.le hC, le_mul_of_one_le_left hx0.le hC,
      Real.rpow_le_rpow_of_exponent_le hx1' (by norm_num), le_rfl⟩
  · simp
  · intro n
    simp only [Finsupp.coe_zero, Pi.zero_apply, norm_zero]
    constructor <;> positivity
  · intro B hB q r a hq hr ha
    simp only [mask_eq, Finsupp.support_zero, Finset.filter_empty, Finset.sum_empty, norm_zero]
    positivity

open scoped Classical in
theorem uniform_large (ω ε c C W : ℝ) (k : ℕ) (S : ℝ → ℝ) (E : ℝ → ℕ)
    (hω : 0 < ω) (hε : 0 < ε)
    (hDeligne : RankThreeKloostermanBound186 ∧ RankTwoKloostermanCorrelationBound186)
    (δ₀ : ℝ) (hδ₀ : 0 < δ₀) (hm : 72*ω+24*δ₀ < 1) (hsmall : ε < δ₀ / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (hc : 0 < c) (hC : 1 ≤ C) (hW : 0 ≤ W) (A : ℝ) (hA : 0 < A) :
    ∃ K X : ℝ, 0 < K ∧ Real.exp 1 ≤ X ∧
    ∀ x : ℝ, X ≤ x → ∀ z, Good c C W k S E x z → ∀ δ : ℝ, 0 < δ →
    δ + 70*ε ≤ δ₀ →
    max (1/4+12*ω+4*δ₀+100*ε) (32*ω+10*δ₀+400*ε) ≤ Real.log z.N / Real.log x →
    Real.log z.N / Real.log x ≤ 1/2 - 4*ω - 2*δ₀ - 50*ε →

    ∀ I : Finset ℕ, (∀ p ∈ I, Nat.Prime p) → ∀ a : ℕ, Nat.Coprime a (∏ p ∈ I, p) →
    (∑ q ∈ (Finset.Icc 1 ⌊x ^ (1 / 2 + 2 * ω)⌋₊).filter (fun q =>
      q ∣ (∏ p ∈ I, p) ∧ fixedWindow (x^(-5*ε)*z.N) (max 1 (x^(δ+ε))) (guards x z.N δ ε) q),
      ‖fullDiscrepancy (finiteConvolution z.u z.v) q a‖) ≤ K*x/(Real.log x)^A := by
  classical
  let Z (x : ℝ) (z : Box) : Box :=
    if Good c C W k S E x z then z else ⟨x^(1/2:ℝ), x^(1/2:ℝ), 0, 0⟩
  have hg (x : ℝ) (hx : Real.exp 1 ≤ x) (z : Box) : Good c C W k S E x (Z x z) := by
    unfold Z
    split
    · assumption
    · exact fallback c C W k S E x hC hW hx
  have hsw : ∀ B : ℝ, 0 < B →
      ∃ V Y : ℝ, 0 < V ∧ Real.exp 1 ≤ Y ∧
      ∀ x : ℝ, Y ≤ x → ∀ z : Box, ∀ q r a : ℕ, 0 < q → 0 < r → a.Coprime q →
      ‖mask (Z x z).v q r a‖ ≤ V * ((q*r).divisors.card : ℝ)^1 * (Z x z).N / (Real.log x)^B := by
    intro B hB
    obtain ⟨V,hV,h⟩ := fixedSW k W c C S E hW hc (zero_lt_one.trans_le hC) B hB
    obtain ⟨Y,hY⟩ := h.exists_forall_of_atTop
    refine ⟨V,max (Real.exp 1) Y,hV,le_max_left _ _,?_⟩
    intro x hx z
    have hx1 := (le_max_left _ _).trans hx
    have hx2 : 1 ≤ x := by linarith [Real.exp_one_gt_two]
    have hz := hg x hx1 z
    exact hY x ((le_max_right _ _).trans hx) _
      ((Real.rpow_le_rpow_of_exponent_le hx2 (by norm_num : (1/8:ℝ) ≤ 1/2-1/4)).trans hz.scales.2.2.1)
      (hz.scales.2.2.2.trans (Real.rpow_le_rpow_of_exponent_le hx2 (by norm_num)))
      _ hz.supp.2 (fun n _ => (hz.coeff n).2) hz.sw
  obtain ⟨K,X,hK,hX,h⟩ := stad_global hDeligne ω ε δ₀ hω hε hδ₀ hm hsmall
    (fun x z => (Z x z).M) (fun x z => (Z x z).N)
    (fun x z => (Z x z).u) (fun x z => (Z x z).v) c C W (Real.exp 1) k 1
    hc hC hW le_rfl (fun x hx z => (hg x hx z).scales) (fun x hx z => (hg x hx z).supp)
    (fun x hx z => (hg x hx z).coeff) hsw A hA
  refine ⟨K,X,hK,hX,?_⟩
  intro x hx z hz
  have hh := h x hx z
  rw [show Z x z = z by exact ite_eq_left hz] at hh
  exact hh

theorem uniform (ω ε c C W : ℝ) (k : ℕ) (S : ℝ → ℝ) (E : ℝ → ℕ)
    (hω : 0 < ω) (hε : 0 < ε)
    (hDeligne : RankThreeKloostermanBound186 ∧ RankTwoKloostermanCorrelationBound186)
    (δ₀ : ℝ) (hδ₀ : 0 < δ₀) (hm : 72*ω+24*δ₀ < 1) (hsmall : ε < δ₀ / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (hc : 0 < c) (hC : 1 ≤ C) (hW : 0 ≤ W) (A : ℝ) (hA : 0 < A) :
    ∃ K : ℝ, ∀ x ≥ (3:ℝ), ∀ z, Good c C W k S E x z → ∀ δ : ℝ, 0 < δ →
    δ + 70*ε ≤ δ₀ →
    max (1/4+12*ω+4*δ₀+100*ε) (32*ω+10*δ₀+400*ε) ≤ Real.log z.N / Real.log x →
    Real.log z.N / Real.log x ≤ 1/2 - 4*ω - 2*δ₀ - 50*ε →

    ∀ D : Finset ℕ, (∀ q ∈ D, q ∈ Finset.Icc 1 ⌊x^(1/2+2*ω)⌋₊ ∧
      fixedWindow (x^(-5*ε)*z.N) (max 1 (x^(δ+ε))) (guards x z.N δ ε) q) →
    ∀ a : ℕ, (∀ p : ℕ, p.Prime → (p:ℝ) ≤ x → a.Coprime p) →
      (∑ q ∈ D with Squarefree q, ‖fullDiscrepancy (finiteConvolution z.u z.v) q a‖) ≤
        K * x / (Real.log x)^A := by
  classical
  obtain ⟨K,X,hK,hX,h⟩ := uniform_large ω ε c C W k S E hω hε hDeligne δ₀ hδ₀ hm hsmall hc hC hW A hA
  have hθ : 1/2+2*ω < 1 := by linarith
  obtain ⟨P,J,hJ,hj⟩ := weighted_fullDiscrepancy_positiveSupport_log_growth
    (1/2+2*ω) (by positivity) hθ (2*k+1) 0 (↑(2*k:ℕ)) (C^3) (one_le_pow₀ hC)
  let L := J * W^2 * (Real.log X)^P * (Real.log X)^A
  refine ⟨max K L, ?_⟩
  intro x hx z hz δ hd hslack h₁ h₂ D hD a ha
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hxE : Real.exp 1 ≤ x := Real.exp_one_lt_three.le.trans hx
  have hlog := Real.log_nonneg hx1
  let I := (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime
  have hI (p : ℕ) (hp : p ∈ I) := (Finset.mem_filter.mp hp).2
  have haI : a.Coprime (∏ p ∈ I, p) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro p hp
    exact ha p (hI p hp) ((Nat.le_floor_iff hx0.le).mp
      (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2)
  have hdvd (q : ℕ) (hq : q ∈ D.filter Squarefree) : q ∣ (∏ p ∈ I, p) := by
    obtain ⟨hq1,hqs⟩ := Finset.mem_filter.mp hq
    have hq2 := (Finset.mem_Icc.mp (hD q hq1).1).2
    have hq3 : (q:ℝ) ≤ x := ((Nat.le_floor_iff (by positivity)).mp hq2).trans (by
      simpa using Real.rpow_le_rpow_of_exponent_le hx1 hθ.le)
    have hs : q.primeFactors ⊆ I := by
      intro p hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpp.pos, Nat.le_floor
        ((Nat.cast_le.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero hqs.ne_zero)
          (Nat.dvd_of_mem_primeFactors hp))).trans hq3)⟩, hpp⟩
    exact (Nat.prod_primeFactors_of_squarefree hqs) ▸
      (Finset.prod_dvd_prod_of_subset q.primeFactors I (fun p => p) hs)
  by_cases hxX : X ≤ x
  · refine le_trans ?_ (le_trans (h x hxX z hz δ hd hslack h₁ h₂ I hI a haI) ?_)
    · apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro q hq
        have ht := hD q (Finset.mem_filter.mp hq).1
        exact Finset.mem_filter.mpr ⟨ht.1,hdvd q hq,ht.2⟩
      · exact fun _ _ _ => norm_nonneg _
    · exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hx0.le) (by positivity)
  · have hN := (Real.rpow_pos_of_pos hx0 _).trans_le hz.scales.2.2.1
    have hM := pos_of_mul_pos_left ((div_pos hx0 (zero_lt_one.trans_le hC)).trans_le hz.scales.1) hN.le
    obtain ⟨hs,hb⟩ := finiteConvolution_support_and_divisor_bound z.u z.v x z.M z.N c C W k
      hx1 hM hN hc hC hW hz.scales.2.1 hz.supp.1 hz.supp.2
      (fun n _ => (hz.coeff n).1) (fun n _ => (hz.coeff n).2)
    have ht := hj x hxE (W^2) (sq_nonneg W) (D.filter Squarefree)
      (fun q hq => (hD q (Finset.mem_filter.mp hq).1).1)
      (fun _ => a) (fun q hq => haI.of_dvd_right (hdvd q hq)) _ hs
      (fun n _ => by simpa only [Real.rpow_natCast] using hb n)
    simp only [pow_zero,one_mul] at ht
    apply ht.trans
    apply (le_div_iff₀ (Real.rpow_pos_of_pos (Real.log_pos (by linarith : 1 < x)) A)).mpr
    have hxl := Real.log_le_log hx0 (le_of_not_ge hxX)
    have hlogX := hlog.trans hxl
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right K L) hx0.le)
    unfold L
    rw [show J * W^2 * x * Real.log x ^ P * Real.log x ^ A =
      J * W^2 * Real.log x ^ P * Real.log x ^ A * x by ring]
    gcongr
end
end Stad212

-- The coefficient and finite sum conversions adapt the existing BGP212 helpers.
-- SPDX-License-Identifier: Apache-2.0
namespace Stad212
open PrimeGap186

def AsympEq' (lo hi x y : ℝ) : Prop := lo * y ≤ x ∧ x ≤ hi * y

def IsCoeff' (C : ℝ) (k l : ℕ) (α : ℕ → ℂ) : Prop :=
  ∀ n ≥ (1 : ℕ), ‖α n‖ ≤ C * (n.divisors.card : ℝ) ^ k * (1 + Real.log n) ^ l

def LocScale' (c₀ c₁ : ℝ) (α : ℕ → ℂ) (N : ℝ) : Prop :=
  ∀ n ≥ (1 : ℕ), α n ≠ 0 → c₀ * N ≤ (n : ℝ) ∧ (n : ℝ) ≤ c₁ * N

def DConv' (α β : ℕ → ℂ) : ℕ → ℂ :=
  fun n ↦ ∑ d ∈ n.divisors, α d * β (n / d)

noncomputable def SumErr' (f : ℕ → ℂ) (d a : ℕ) : ℂ :=
  (∑ᶠ n ∈ {n : ℕ | n ≡ a [MOD d]}, f n) -
    (1 / (Nat.totient d : ℂ)) * ∑ᶠ n ∈ {n : ℕ | Nat.Coprime n d}, f n

def HasSW' (S : ℝ → ℝ) (E : ℝ → ℕ) (α : ℕ → ℂ) (N : ℝ) : Prop :=
  ∀ B > (0 : ℝ), ∀ q ≥ (1 : ℕ), ∀ r ≥ (1 : ℕ), ∀ a : ℕ, Nat.Coprime a q →
      ‖(∑ᶠ n ∈ {n : ℕ | n ≡ a [MOD q] ∧ Nat.Coprime n r}, α n) -
        (1 / (Nat.totient q : ℂ)) * ∑ᶠ n ∈ {n : ℕ | Nat.Coprime n (q * r)}, α n‖ ≤
      S B * ((q * r).divisors.card : ℝ) ^ E B * N / (1 + Real.log N) ^ B
lemma finsum_mem_finsupp (f : ℕ →₀ ℂ) (P : ℕ → Prop) [DecidablePred P] :
    (∑ᶠ n ∈ {n : ℕ | P n}, f n) = ∑ n ∈ f.support, if P n then f n else 0 := by
  rw [finsum_mem_def]
  have hsub : Function.support (Set.indicator {n : ℕ | P n} (fun n => f n)) ⊆ (f.support : Set ℕ) := by
    intro n hn
    rw [Function.mem_support] at hn
    rw [Finset.mem_coe, Finsupp.mem_support_iff]
    intro h0
    apply hn
    simp [Set.indicator_apply, h0]
  rw [finsum_eq_sum_of_support_subset _ hsub]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp [Set.indicator_apply]

lemma sumErr_eq_fullDiscrepancy (f : ℕ →₀ ℂ) (d a : ℕ) :
    SumErr' (fun n => f n) d a = PrimeGap186.fullDiscrepancy f d a := by
  classical
  unfold SumErr' PrimeGap186.fullDiscrepancy PrimeGap186.progressionMass PrimeGap186.reducedMass
  rw [finsum_mem_finsupp f (fun n => n ≡ a [MOD d]),
      finsum_mem_finsupp f (fun n => Nat.Coprime n d),
      one_div_mul_eq_div]
  rfl

lemma sw_lhs_eq_fullDiscrepancy (f : ℕ →₀ ℂ) (q r a : ℕ) :
    (∑ᶠ n ∈ {n : ℕ | n ≡ a [MOD q] ∧ Nat.Coprime n r}, f n) -
      (1 / (Nat.totient q : ℂ)) * ∑ᶠ n ∈ {n : ℕ | Nat.Coprime n (q * r)}, f n =
    PrimeGap186.fullDiscrepancy (f.filter (fun n => Nat.Coprime n r)) q a := by
  classical
  rw [finsum_mem_finsupp f (fun n => n ≡ a [MOD q] ∧ Nat.Coprime n r),
      finsum_mem_finsupp f (fun n => Nat.Coprime n (q * r)),
      one_div_mul_eq_div]
  unfold PrimeGap186.fullDiscrepancy PrimeGap186.progressionMass PrimeGap186.reducedMass
  rw [Finsupp.support_filter]
  congr 1
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finsupp.filter_apply]
    unfold Nat.ModEq
    split_ifs <;> first | rfl | tauto
  · congr 1
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finsupp.filter_apply]
    simp only [Nat.coprime_mul_iff_right]
    split_ifs <;> first | rfl | tauto

lemma coeff_mul_eq_dconv (u v : MonoidAlgebra ℂ ℕ)
    (hu0 : u.coeff 0 = 0) (hv0 : v.coeff 0 = 0) (n : ℕ) :
    (u * v).coeff n = DConv' (fun k => u.coeff k) (fun k => v.coeff k) n := by
  unfold DConv'
  by_cases hn : n = 0
  · subst hn
    simp only [Nat.divisors_zero, Finset.sum_empty]
    by_contra hne
    have hmem : (0 : ℕ) ∈ (u * v).coeff.support := Finsupp.mem_support_iff.mpr hne
    have hsub := MonoidAlgebra.support_coeff_mul_subset u v hmem
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.mem_mul.mp hsub
    rcases mul_eq_zero.mp hab with rfl | rfl
    · exact Finsupp.mem_support_iff.mp ha hu0
    · exact Finsupp.mem_support_iff.mp hb hv0
  · rw [MonoidAlgebra.coeff_mul_antidiag u v n n.divisorsAntidiagonal
      (by simp [Nat.mem_divisorsAntidiagonal, hn])]
    exact Nat.sum_divisorsAntidiagonal (fun d k => u.coeff d * v.coeff k)

noncomputable def clip (f : ℕ → ℂ) (T : ℝ) : ℕ →₀ ℂ :=
  Finsupp.indicator (Finset.Icc 1 ⌊T⌋₊) (fun n _ => f n)

theorem clip_eq {c C M : ℝ} {f : ℕ → ℂ} (hl : LocScale' c C f M)
    (n : ℕ) (hn : 0 < n) : clip f (C*M) n = f n := by
  rw [clip, Finsupp.indicator_apply]
  split
  · rfl
  · rename_i h
    exact (not_ne_iff.mp (fun hne => h (Finset.mem_Icc.mpr
      ⟨hn, Nat.le_floor (hl n hn hne).2⟩))).symm

theorem clip_zero (f : ℕ → ℂ) (T : ℝ) : clip f T 0 = 0 := by
  simp [clip, Finsupp.indicator_apply]

theorem clip_support {c C M L : ℝ} {f : ℕ → ℂ} (hl : LocScale' c C f M)
    (hC : C ≤ L) (hm : 0 < M) (n : ℕ) (hn : n ∈ (clip f (C*M)).support) :
    c*M ≤ (n:ℝ) ∧ (n:ℝ) ≤ L*M := by
  have hne := Finsupp.mem_support_iff.mp hn
  have hpos : 0 < n := Nat.pos_of_ne_zero (by intro h; subst n; exact hne (clip_zero ..))
  rw [clip_eq hl n hpos] at hne
  have h := hl n hpos hne
  exact ⟨h.1,h.2.trans (mul_le_mul_of_nonneg_right hC hm.le)⟩

theorem conv_eq {c C M N : ℝ} {f g : ℕ → ℂ} (hf : LocScale' c C f M)
    (hg : LocScale' c C g N) :
    DConv' f g = ⇑(finiteConvolution (clip f (C*M)) (clip g (C*N))) := by
  funext n
  have he : finiteConvolution (clip f (C*M)) (clip g (C*N)) n =
      DConv' (clip f (C*M)) (clip g (C*N)) n :=
    coeff_mul_eq_dconv (MonoidAlgebra.ofCoeff (clip f (C*M)))
      (MonoidAlgebra.ofCoeff (clip g (C*N))) (clip_zero ..) (clip_zero ..) _
  rw [he]
  apply Finset.sum_congr rfl
  intro d hd
  have hd0 := Nat.pos_of_mem_divisors hd
  have hnd : 0 < n / d := Nat.div_pos
    (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2) (Nat.dvd_of_mem_divisors hd)) hd0
  rw [clip_eq hf _ hd0,clip_eq hg _ hnd]

theorem sw_clip {c C N x : ℝ} {g : ℕ → ℂ} {S : ℝ → ℝ} {E : ℝ → ℕ}
    (hg : LocScale' c C g N) (hs : HasSW' S E g N)
    (hx : 1 < x) (hN : x^(1/8:ℝ) ≤ N) :
    variableSW (clip g (C*N)) N x (fun B => |S B| * 8^B) E := by
  intro B hB q r a hq hr ha
  have hx0 := zero_lt_one.trans hx
  have hn := (Real.rpow_pos_of_pos hx0 _).trans_le hN
  have hl := Real.log_pos hx
  have hNlog := Real.log_le_log (Real.rpow_pos_of_pos hx0 _) hN
  rw [Real.log_rpow hx0] at hNlog
  by_cases hq1 : q = 1
  · subst q
    have hz : mask (clip g (C*N)) 1 r a = 0 := by
      rw [mask_eq]
      simp [term, Nat.mod_one]
    rw [hz,norm_zero]; positivity
  have h1 : (∑ᶠ n ∈ {n : ℕ | n ≡ a [MOD q] ∧ Nat.Coprime n r}, g n) =
      ∑ᶠ n ∈ {n : ℕ | n ≡ a [MOD q] ∧ Nat.Coprime n r}, clip g (C*N) n := by
    apply finsum_mem_congr rfl
    intro n hn'
    apply (clip_eq hg n _).symm
    apply Nat.pos_of_ne_zero
    intro hz
    subst n
    have hqa := Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.symm hn'.1)
    have hd := Nat.dvd_gcd hqa (dvd_refl q)
    rw [ha.gcd_eq_one] at hd
    exact hq1 (Nat.dvd_one.mp hd)
  have h2 : (∑ᶠ n ∈ {n : ℕ | Nat.Coprime n (q*r)}, g n) =
      ∑ᶠ n ∈ {n : ℕ | Nat.Coprime n (q*r)}, clip g (C*N) n := by
    apply finsum_mem_congr rfl
    intro n hn'
    apply (clip_eq hg n _).symm
    apply Nat.pos_of_ne_zero
    intro hz
    subst n
    exact hq1 ((Nat.coprime_zero_left q).mp ((Nat.coprime_mul_iff_right.mp hn').1))
  have h := hs B hB q hq r hr a ha
  rw [h1,h2,sw_lhs_eq_fullDiscrepancy] at h
  apply h.trans
  have hlog8 : 0 < Real.log x / 8 := by positivity
  have hlow : Real.log x / 8 ≤ 1 + Real.log N := by linarith
  have hnum := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self (S B))
      (pow_nonneg (Nat.cast_nonneg ((q*r).divisors.card) : (0:ℝ) ≤ _) (E B))) hn.le
  refine (div_le_div₀ (by positivity) hnum (Real.rpow_pos_of_pos hlog8 B)
    (Real.rpow_le_rpow hlog8.le hlow hB.le)).trans ?_
  dsimp only
  rw [abs_of_nonneg (by positivity : 0 ≤ |S B| * (8:ℝ)^B), Real.div_rpow hl.le (by norm_num : (0:ℝ) ≤ 8)]
  exact le_of_eq (by field_simp)

theorem coeff_clip {c C M x L W : ℝ} {f : ℕ → ℂ} {k l : ℕ}
    (hl : LocScale' c C f M) (hf : IsCoeff' W k l f)
    (hx : 3 ≤ x) (hL : 1 ≤ L) (hC : C ≤ L) (hm : 0 < M) (hMx : M ≤ L*x) (n : ℕ) :
    ‖clip f (C*M) n‖ ≤ (|W| * (2+2*Real.log L)^l) *
      (n.divisors.card:ℝ)^(k+l) * (Real.log x)^(k+l) := by
  have hx0 : 0 < x := by linarith
  have hL0 := zero_lt_one.trans_le hL
  have hlog := Real.log_nonneg hL
  have hlogx : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr (Real.exp_one_lt_three.le.trans hx)
  have hlogx0 := zero_lt_one.trans_le hlogx
  by_cases hz : clip f (C*M) n = 0
  · rw [hz,norm_zero]; positivity
  have hn := Nat.pos_of_ne_zero (show n ≠ 0 by intro h; subst n; exact hz (clip_zero ..))
  have hne := Finsupp.mem_support_iff.mpr hz
  have hnL : (n:ℝ) ≤ L*(L*x) := (clip_support hl hC hm n hne).2.trans
    (mul_le_mul_of_nonneg_left hMx hL0.le)
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have ht : 1 ≤ (n.divisors.card : ℝ) := by
    exact_mod_cast (Finset.card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr hn.ne'⟩)
  have hlogs : 1 + Real.log n ≤ (2 + 2*Real.log L)*Real.log x := by
    have h := Real.log_le_log (zero_lt_one.trans_le hn1) hnL
    rw [Real.log_mul hL0.ne' (mul_pos hL0 hx0).ne',Real.log_mul hL0.ne' hx0.ne'] at h
    nlinarith only [h,hlogx,mul_le_mul_of_nonneg_left hlogx hlog]
  rw [clip_eq hl n hn]
  apply (hf n hn).trans
  have hln := Real.log_nonneg hn1
  calc
    _ ≤ |W| * (n.divisors.card:ℝ)^(k+l) * ((2 + 2*Real.log L)*Real.log x)^l := by
      apply mul_le_mul _ (pow_le_pow_left₀ (by positivity) hlogs _) (by positivity) (by positivity)
      exact mul_le_mul (le_abs_self _) (pow_le_pow_right₀ ht (by omega)) (by positivity) (by positivity)
    _ = |W| * (2 + 2*Real.log L)^l * (n.divisors.card:ℝ)^(k+l) * (Real.log x)^l := by
      rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hlogx (by omega)) (by positivity)

end Stad212

open PrimeGap186
namespace Stad212
open scoped Classical in
theorem uniform_all (ω ε θ c C W : ℝ) (k : ℕ) (S : ℝ → ℝ) (E : ℝ → ℕ)
    (hω : 0 < ω) (hε : 0 < ε) (hθ : 0 < θ)
    (he : ε < θ / 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (hDeligne : RankThreeKloostermanBound186 ∧ RankTwoKloostermanCorrelationBound186)
    (hc : 0 < c) (hC : 1 ≤ C) (hW : 0 ≤ W) (A : ℝ) (hA : 0 < A) :
    ∃ K : ℝ, ∀ x ≥ (3:ℝ), ∀ z, Good c C W k S E x z → ∀ δ : ℝ, 0 < δ →
    8*ω+4*δ+2*(Real.log z.N/Real.log x)+θ ≤ 1 →
    32*ω+10*δ-(Real.log z.N/Real.log x)+θ ≤ 0 →
    48*ω+16*δ-4*(Real.log z.N/Real.log x)+θ ≤ -1 →
    ∀ D : Finset ℕ, (∀ q ∈ D, q ∈ Finset.Icc 1 ⌊x^(1/2+2*ω)⌋₊ ∧
      fixedWindow (x^(-5*ε)*z.N) (max 1 (x^(δ+ε))) (guards x z.N δ ε) q) →
    ∀ a : ℕ, (∀ p : ℕ, p.Prime → (p:ℝ) ≤ x → a.Coprime p) →
      (∑ q ∈ D with Squarefree q, ‖fullDiscrepancy (finiteConvolution z.u z.v) q a‖) ≤
        K * x / (Real.log x)^A := by
  classical
  let t : ℝ := θ/100
  have ht : 0 < t := by dsimp [t]; positivity
  let d : ℕ → ℝ := fun j => (j:ℝ) * t
  have hall (j : ℕ) : ∃ K : ℝ, 0 < d j → 72*ω+24*d j < 1 → ε < d j / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 →
      ∀ x ≥ (3:ℝ), ∀ z, Good c C W k S E x z → ∀ δ : ℝ, 0 < δ →
      δ + 70*ε ≤ d j →
      max (1/4+12*ω+4*d j+100*ε) (32*ω+10*d j+400*ε) ≤ Real.log z.N / Real.log x →
      Real.log z.N / Real.log x ≤ 1/2 - 4*ω - 2*d j - 50*ε →
      ∀ D : Finset ℕ, (∀ q ∈ D, q ∈ Finset.Icc 1 ⌊x^(1/2+2*ω)⌋₊ ∧
        fixedWindow (x^(-5*ε)*z.N) (max 1 (x^(δ+ε))) (guards x z.N δ ε) q) →
      ∀ a : ℕ, (∀ p : ℕ, p.Prime → (p:ℝ) ≤ x → a.Coprime p) →
        (∑ q ∈ D with Squarefree q, ‖fullDiscrepancy (finiteConvolution z.u z.v) q a‖) ≤
        K * x / (Real.log x)^A := by
    by_cases h : 0 < d j ∧ 72*ω + 24*d j < 1 ∧ ε < d j / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
    · obtain ⟨K,hK⟩ := uniform ω ε c C W k S E hω hε hDeligne (d j) h.1 h.2.1 h.2.2 hc hC hW A hA
      exact ⟨K, fun _ _ _ => hK⟩
    · exact ⟨0, fun h₁ h₂ h₃ => (h ⟨h₁,h₂,h₃⟩).elim⟩
  choose K hK using hall
  let I := Finset.range (⌊1/t⌋₊+3)
  refine ⟨∑ j ∈ I, |K j|, ?_⟩
  intro x hx z hz δ hd h₁ h₂ h₃ D hD a ha
  have hδ : δ ≤ 1 := by linarith only [h₁,h₂,hω,hθ]
  let j := ⌊δ/t⌋₊ + 2
  have hj : j ∈ I := Finset.mem_range.mpr (by
    have := Nat.floor_mono (div_le_div_of_nonneg_right hδ ht.le)
    dsimp only [j]; omega)
  have hlow : δ + t ≤ d j := by
    have h := (div_lt_iff₀ ht).mp (Nat.lt_floor_add_one (δ/t))
    dsimp only [d,j]; push_cast; linarith only [h]
  have hhigh : d j ≤ δ + 2*t := by
    have h := (le_div_iff₀ ht).mp (Nat.floor_le (show 0 ≤ δ/t by positivity))
    dsimp only [d,j]; push_cast; linarith only [h]
  have hdj : 0 < d j := (add_pos hd ht).trans_le hlow
  have hwork : 72*ω + 24*d j < 1 := by unfold t at hhigh; linarith only [hhigh,h₁,h₂,hθ]
  have hsmall : ε < d j / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by unfold t at hlow; linarith only [he,hd,hlow,hθ]
  have hh : 100000*ε < θ := by linarith only [he,hθ]
  have hslack : δ + 70*ε ≤ d j := by unfold t at hlow; linarith only [hlow,hh,hθ]
  unfold t at hhigh
  apply (hK j hdj hwork hsmall x hx z hz δ hd hslack
    (max_le (by linarith only [hhigh,h₃,hh,hθ]) (by linarith only [hhigh,h₂,hh,hθ]))
    (by linarith only [hhigh,h₁,hh,hθ]) D hD a ha).trans
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    ((le_abs_self (K j)).trans (Finset.single_le_sum (f:=fun s => |K s|) (fun i _ => abs_nonneg _) hj))
    (show 0 ≤ x by linarith only [hx])) (Real.rpow_nonneg (Real.log_nonneg (by linarith only [hx])) _)

end Stad212
