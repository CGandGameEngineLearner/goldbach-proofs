import Conjectures.TriangleLogSaving.Dy15.PairDefs

/-!
Exact support and uniform bounds for the ordered prime pairs.
The logarithmic divisor bound uses CentralSelberg.prime_log_mass from
Conjectures.Goldbach.BinaryShiftShortMixedEnergy (Apache-2.0).
-/

namespace TriangleDensity

open Finset
open scoped Classical
noncomputable section

namespace PairBounds

variable {N n p q : ℕ} {b : ℝ}

private theorem half_membership :
    p ∈ upto N (1 / 2) ↔ p.Prime ∧ p ^ 2 ≤ N := by
  rw [mem_upto, ← Real.sqrt_eq_rpow, Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    ← Nat.cast_pow, Nat.cast_le]

private theorem smaller_prime (hp : p.Prime) (hpq : p < q) (hq : q ∈ upto N b) :
    p ∈ upto N b :=
  mem_upto.mpr ⟨hp, (Nat.cast_le.mpr hpq.le).trans (mem_upto.mp hq).2⟩

private theorem cut_subset (hN : Dyadic N) (hb : b ≤ 1 / 2) :
    upto N b ⊆ upto N (1 / 2) := by
  have hbase : (1 : ℝ) ≤ N := by
    have h := hN.large
    exact_mod_cast (show 1 ≤ N by omega)
  intro r hr
  obtain ⟨hprime, hle⟩ := mem_upto.mp hr
  exact mem_upto.mpr ⟨hprime, hle.trans (Real.rpow_le_rpow_of_exponent_le hbase hb)⟩

private theorem pair_subset (hN : Dyadic N) (hb : b ≤ 1 / 2) :
    pairSet N b ⊆ pairSet N (1 / 2) := by
  rintro ⟨p, q⟩ hz
  obtain ⟨⟨hp, hq⟩, hrest⟩ := mem_pairSet.mp hz
  exact mem_pairSet.mpr ⟨⟨cut_subset hN hb hp, cut_subset hN hb hq⟩, hrest⟩

/-- In an ordered pair only the larger prime needs to be tested against
the lower cutoff. -/
private theorem removed_second (hz : (p, q) ∈ pairSet N (1 / 2) \ pairSet N b) :
    q ∈ upto N (1 / 2) \ upto N b := by
  obtain ⟨hbig, hsmall⟩ := mem_sdiff.mp hz
  obtain ⟨⟨hp, hq⟩, hlt, hprod⟩ := mem_pairSet.mp hbig
  refine mem_sdiff.mpr ⟨hq, fun hqb => hsmall ?_⟩
  exact mem_pairSet.mpr ⟨⟨smaller_prime (mem_upto.mp hp).1 hlt hqb, hqb⟩, hlt, hprod⟩

private theorem factor_pair (hn : 1 ≤ n) (hz : (p, q) ∈ pairSet N (1 / 2)) (hd : p * q ∣ n) :
    p ∈ n.primeFactors ∧ q ∈ n.primeFactors := by
  obtain ⟨⟨hp, hq⟩, _⟩ := mem_pairSet.mp hz
  have hn0 : n ≠ 0 := Nat.pos_iff_ne_zero.mp hn
  exact ⟨Nat.mem_primeFactors.mpr ⟨(mem_upto.mp hp).1, (dvd_mul_right p q).trans hd, hn0⟩,
    Nat.mem_primeFactors.mpr ⟨(mem_upto.mp hq).1, (dvd_mul_left q p).trans hd, hn0⟩⟩

private theorem hits_eq (N : ℕ) (hn : 1 ≤ n) :
    (pairSet N (1 / 2)).filter (fun z => z.1 * z.2 ∣ n) =
      (n.primeFactors ×ˢ n.primeFactors).filter
        (fun z => z.1 < z.2 ∧ z.2 ^ 2 ≤ N ∧ N < (z.1 * z.2) ^ 2) := by
  ext ⟨p, q⟩
  simp only [mem_filter, mem_product]
  constructor
  · rintro ⟨hz, hd⟩
    obtain ⟨⟨_, hq⟩, hlt, hprod⟩ := mem_pairSet.mp hz
    exact ⟨factor_pair hn hz hd, hlt, (half_membership.mp hq).2, hprod⟩
  · rintro ⟨⟨hp, hq⟩, hlt, hsq, hprod⟩
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hqu : q ∈ upto N (1 / 2) := half_membership.mpr ⟨hqp, hsq⟩
    have hcop := (Nat.coprime_primes hpp hqp).mpr hlt.ne
    exact ⟨mem_pairSet.mpr ⟨⟨smaller_prime hpp hlt hqu, hqu⟩, hlt, hprod⟩,
      hcop.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hq)⟩

private theorem tp_nonneg (hN : Dyadic N) (p : ℕ) : 0 ≤ tp N p :=
  div_nonneg (Real.log_natCast_nonneg p) hN.log_pos.le

private theorem tp_half (hN : Dyadic N) (hp : p ∈ upto N (1 / 2)) :
    tp N p ≤ 1 / 2 := by
  obtain ⟨hprime, hle⟩ := mem_upto.mp hp
  have hlog := Real.log_le_log (Nat.cast_pos.mpr hprime.pos) hle
  rw [Real.log_rpow hN.pos] at hlog
  exact (div_le_iff₀ hN.log_pos).mpr hlog

private theorem kernel_bound {u v : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1 / 2)
    (hv : 0 ≤ v) (hv' : v ≤ 1 / 2) : |pairKernel u v| ≤ 1 := by
  have sq_bound (x : ℝ) (hx : |x| ≤ 1) : x ^ 2 ≤ 1 := by
    simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg x) hx 2
  have hd := sq_bound (u - v) (abs_le.mpr ⟨by linarith, by linarith⟩)
  have hr := sq_bound (1 - u - v) (abs_le.mpr ⟨by linarith, by linarith⟩)
  unfold pairKernel
  exact abs_le.mpr ⟨by linarith only [hr, sq_nonneg (u - v)],
    by linarith only [hd, sq_nonneg (1 - u - v)]⟩

private theorem weight_bound (hN : Dyadic N) (hp : p ∈ upto N (1 / 2))
    (hq : q ∈ upto N (1 / 2)) :
    |pairWeight N p q| ≤ tp N p * tp N q := by
  have hpos := mul_nonneg (tp_nonneg hN p) (tp_nonneg hN q)
  rw [pairWeight, abs_mul, abs_of_nonneg hpos]
  exact mul_le_of_le_one_right hpos
    (kernel_bound (tp_nonneg hN p) (tp_half hN hp) (tp_nonneg hN q) (tp_half hN hq))

open Conjectures.Goldbach.ShiftPairSieve.Foundation in
private theorem factor_sum (hN : Dyadic N) (hn : 1 ≤ n) (hnN : n ≤ N) :
    (∑ p ∈ n.primeFactors, tp N p) ≤ 1 := by
  unfold tp
  rw [← sum_div, div_le_one hN.log_pos]
  exact (CentralSelberg.prime_log_mass n hn).trans
    (Real.log_le_log (Nat.cast_pos.mpr hn) (Nat.cast_le.mpr hnN))

/-- Majorize a sum over a subset of a rectangle by a product of two sums. -/
private theorem sum_rectangle {P Q : Finset ℕ} {S : Finset (ℕ × ℕ)}
    {w : ℕ → ℝ} {f : ℕ × ℕ → ℝ} (hw : ∀ p, 0 ≤ w p) (hs : S ⊆ P ×ˢ Q)
    (hf : ∀ z ∈ S, f z ≤ w z.1 * w z.2) :
    (∑ z ∈ S, f z) ≤ (∑ p ∈ P, w p) * (∑ q ∈ Q, w q) := by
  calc
    _ ≤ ∑ z ∈ S, w z.1 * w z.2 := sum_le_sum hf
    _ ≤ ∑ z ∈ P ×ˢ Q, w z.1 * w z.2 :=
      sum_le_sum_of_subset_of_nonneg hs (fun z _ _ => mul_nonneg (hw z.1) (hw z.2))
    _ = _ := by rw [sum_product, sum_mul_sum]

/-- For the divisor score we sum the first coordinate over all prime
factors of n, keeping the chosen support of the second coordinate. -/
private theorem score_bound {S : Finset (ℕ × ℕ)} {Q : Finset ℕ}
    (hN : Dyadic N) (hn : 1 ≤ n) (hnN : n ≤ N) (hs : S ⊆ pairSet N (1 / 2))
    (hq : ∀ p q : ℕ, (p, q) ∈ S → p * q ∣ n → q ∈ Q) :
    |∑ z ∈ S, if z.1 * z.2 ∣ n then pairWeight N z.1 z.2 else 0| ≤ ∑ q ∈ Q, tp N q := by
  have hrect : S.filter (fun z => z.1 * z.2 ∣ n) ⊆ n.primeFactors ×ˢ Q := by
    rintro ⟨p, q⟩ hz
    obtain ⟨h, hd⟩ := mem_filter.mp hz
    exact mem_product.mpr ⟨(factor_pair hn (hs h) hd).1, hq p q h hd⟩
  rw [← sum_filter]
  calc
    _ ≤ ∑ z ∈ S.filter (fun z => z.1 * z.2 ∣ n), |pairWeight N z.1 z.2| :=
      abs_sum_le_sum_abs _ _
    _ ≤ (∑ p ∈ n.primeFactors, tp N p) * (∑ q ∈ Q, tp N q) := by
      refine sum_rectangle (tp_nonneg hN) hrect ?_
      rintro ⟨p, q⟩ hz
      obtain ⟨⟨hp, hq'⟩, _⟩ := mem_pairSet.mp (hs (mem_filter.mp hz).1)
      exact weight_bound hN hp hq'
    _ ≤ _ := mul_le_of_le_one_left (sum_nonneg fun q _ => tp_nonneg hN q) (factor_sum hN hn hnN)

private theorem mass_bound {S : Finset (ℕ × ℕ)} {Q : Finset ℕ}
    (hN : Dyadic N) (hs : S ⊆ pairSet N (1 / 2)) (hq : ∀ p q : ℕ, (p, q) ∈ S → q ∈ Q) :
    (∑ z ∈ S, |pairWeight N z.1 z.2| / ((z.1 * z.2 : ℕ) : ℝ)) ≤
      mass (upto N (1 / 2)) (tp N) * mass Q (tp N) := by
  have hrect : S ⊆ upto N (1 / 2) ×ˢ Q := by
    rintro ⟨p, q⟩ hz
    exact mem_product.mpr ⟨(mem_pairSet.mp (hs hz)).1.1, hq p q hz⟩
  unfold mass
  refine sum_rectangle (w := fun p => tp N p / (p : ℝ))
    (fun p => div_nonneg (tp_nonneg hN p) (Nat.cast_nonneg p)) hrect ?_
  rintro ⟨p, q⟩ hz
  obtain ⟨⟨hp, hq'⟩, _⟩ := mem_pairSet.mp (hs hz)
  rw [Nat.cast_mul, div_mul_div_comm]
  exact div_le_div_of_nonneg_right (weight_bound hN hp hq') (by positivity)

end PairBounds

open PairBounds

theorem pair_exact (N : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    pairScore N (1 / 2) n =
    ∑ p ∈ n.primeFactors, ∑ q ∈ n.primeFactors,
    if p < q ∧ q ^ 2 ≤ N ∧ N < (p * q) ^ 2 then
      tp N p * tp N q * ((tp N p - tp N q) ^ 2 - (1 - tp N p - tp N q) ^ 2 / 3) else 0 := by
  unfold pairScore pairWeight pairKernel
  rw [← sum_filter, hits_eq N hn, sum_filter, sum_product]

theorem pair_score_le {N n : ℕ} {b : ℝ} (hN : Dyadic N) (hb : b ≤ 1 / 2)
    (hn : 1 ≤ n) (hnN : n ≤ N) : |pairScore N b n| ≤ 1 := by
  have hs := pair_subset hN hb
  unfold pairScore
  refine le_trans ?_ (factor_sum hN hn hnN)
  exact score_bound hN hn hnN hs (fun p q hz hd => (factor_pair hn (hs hz) hd).2)

theorem pair_score_tail {N n : ℕ} {b : ℝ} (hN : Dyadic N) (hb : b ≤ 1 / 2)
    (hn : 1 ≤ n) (hnN : n ≤ N) :
    |pairScore N (1 / 2) n - pairScore N b n| ≤ score (upto N (1 / 2) \ upto N b) (tp N) n := by
  unfold pairScore score
  rw [← sum_sdiff_eq_sub (pair_subset hN hb)]
  conv_rhs => rw [← sum_filter]
  refine score_bound hN hn hnN (fun _ hz => (mem_sdiff.mp hz).1) ?_
  intro p q hz hd
  exact mem_filter.mpr ⟨removed_second hz, (dvd_mul_left q p).trans hd⟩

theorem pair_abs_mass {N : ℕ} {b : ℝ} (hN : Dyadic N) (hb : b ≤ 1 / 2) :
    pairAbsMass N b ≤ mass (upto N (1 / 2)) (tp N) ^ 2 := by
  have hs := pair_subset hN hb
  rw [pairAbsMass, pow_two]
  exact mass_bound hN hs (fun p q hz => (mem_pairSet.mp (hs hz)).1.2)

theorem pair_mass_tail {N : ℕ} {b : ℝ} (hN : Dyadic N) (hb : b ≤ 1 / 2) :
    |pairMass N (1 / 2) - pairMass N b| ≤
      mass (upto N (1 / 2)) (tp N) * mass (upto N (1 / 2) \ upto N b) (tp N) := by
  unfold pairMass
  rw [← sum_sdiff_eq_sub (pair_subset hN hb)]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simp only [abs_div, Nat.abs_cast]
  exact mass_bound hN (fun _ hz => (mem_sdiff.mp hz).1) (fun p q hz => removed_second hz)

theorem pair_weight_le {N p q : ℕ} {b : ℝ} (hN : Dyadic N) (hb : b ≤ 1 / 2)
    (hp : p ∈ upto N b) (hq : q ∈ upto N b) : |pairWeight N p q| ≤ 1 := by
  have hp' := cut_subset hN hb hp
  have hq' := cut_subset hN hb hq
  have hp1 : tp N p ≤ 1 := (tp_half hN hp').trans (by norm_num)
  have hq1 : tp N q ≤ 1 := (tp_half hN hq').trans (by norm_num)
  exact (weight_bound hN hp' hq').trans ((mul_le_of_le_one_right (tp_nonneg hN p) hq1).trans hp1)

end
end TriangleDensity
