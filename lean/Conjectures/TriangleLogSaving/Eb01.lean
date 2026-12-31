import Mathlib
import Conjectures.TriangleLogSaving.Dy16.SignedTransfer
import Conjectures.TriangleLogSaving.Dy18.SparseTransfer
import Conjectures.TriangleLogSaving.Dy18.TripleShape
import Conjectures.TriangleLogSaving.Dy18.Removal
import Conjectures.TriangleLogSaving.Dy18.Majorant
import Conjectures.TriangleLogSaving.Dy18.Selberg
import Conjectures.TriangleLogSaving.Dy16.LiouvilleAP
import Conjectures.TriangleLogSaving.Dy14.Comparison
import Conjectures.TriangleLogSaving.Dy18.TripleDensity

/- SPDX-License-Identifier: Apache-2.0
   Interval reindexing and error budget adapted from xiao-qiu-qiu's
   Dy16.SignedSieve (and its cited Dy14 and KcTargetThm12 sources).
   Here the divisor is an arbitrary product in the three dyadic windows.
   We retain its Liouville sign and allow a different sign for each triple. -/

namespace TriangleDensity.Thin.EB1
open Finset Filter KcSieveParameters KcSieveInterior SignedSieve
noncomputable section

private theorem quotient_mem {p l r t : ℕ} (hp : 0 < p) (hl : 1 ≤ l) :
    t ∈ Icc ((l - 1) / p + 1) (r / p) ↔ p * t ∈ Icc l r := by
  rw [mem_Icc, mem_Icc, Nat.le_div_iff_mul_le hp, Nat.mul_comm p t]
  have hlt : (l - 1) / p < t ↔ l - 1 < t * p := Nat.div_lt_iff_lt_mul hp
  omega

private theorem sum_multiples {p l r : ℕ} (hp : 0 < p) (hl : 1 ≤ l) (f : ℕ → ℝ) :
    ∑ n ∈ (Icc l r).filter (fun n => p ∣ n), f n =
      ∑ t ∈ Icc ((l - 1) / p + 1) (r / p), f (p * t) := by
  refine Finset.sum_nbij' (fun n => n / p) (fun t => p * t) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨hn, hd⟩ := mem_filter.mp hn
    apply (quotient_mem hp hl).mpr
    rw [Nat.mul_div_cancel' hd]
    exact hn
  · intro t ht
    exact mem_filter.mpr ⟨(quotient_mem hp hl).mp ht, Nat.dvd_mul_right p t⟩
  · intro n hn
    exact Nat.mul_div_cancel' (mem_filter.mp hn).2
  · intro t _
    exact Nat.mul_div_cancel_left t hp
  · intro n hn
    rw [Nat.mul_div_cancel' (mem_filter.mp hn).2]


private theorem sign_mul {p t : ℕ} (hp : 0 < p) (ht : 0 < t) :
    factorSign (p * t) = factorSign p * factorSign t := by
  have h := (Nat.perm_primeFactorsList_mul hp.ne' ht.ne').length_eq
  rw [List.length_append] at h
  unfold factorSign
  rw [h, pow_add]

private theorem marked_eq {N a h l r p : ℕ} (hp : 0 < p) (hl : 1 ≤ l) :
    localSum N a h l r (fun n => if p ∣ n then factorSign n else 0) =
      factorSign p * localSum N (a * p) h ((l - 1) / p + 1) (r / p) factorSign := by
  let F := fun n : ℕ => if h ∣ N - a * n ∧
    (∀ q ∈ (N - a * n).primeFactors, zz zeta N < (q : ℝ)) then factorSign n else 0
  calc
    _ = ∑ n ∈ (Icc l r).filter (fun n => p ∣ n), F n := by
      rw [localSum, sum_filter]
      refine sum_congr rfl fun n _ => ?_
      dsimp only [F]
      split_ifs <;> rfl
    _ = _ := by
      rw [sum_multiples hp hl F, localSum, Finset.mul_sum]
      refine sum_congr rfl fun t ht => ?_
      have ht0 : 0 < t := (Nat.succ_pos _).trans_le (mem_Icc.mp ht).1
      dsimp only [F]
      rw [sign_mul hp ht0, Nat.mul_assoc]
      split <;> simp

private theorem power_room {X Y s : ℝ} (hs : 0 < s) (hX : 1 ≤ X)
    (hY : X ^ (1000 * s) ≤ Y) :
    X ^ (8 * s) * Y ^ (9 / 10 : ℝ) ≤ Y / X ^ (5 * s) := by
  have hX0 := zero_lt_one.trans_le hX
  have hY0 : 0 < Y := (Real.rpow_pos_of_pos hX0 _).trans_le hY
  have hroom : X ^ (13 * s) ≤ Y ^ (1 / 10 : ℝ) := by
    calc
      _ ≤ X ^ (1000 * s * (1 / 10)) := Real.rpow_le_rpow_of_exponent_le hX (by linarith)
      _ = (X ^ (1000 * s)) ^ (1 / 10 : ℝ) := Real.rpow_mul hX0.le _ _
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hY (by norm_num)
  apply (le_div_iff₀ (by positivity : 0 < X ^ (5 * s))).mpr
  calc
    _ = X ^ (13 * s) * Y ^ (9 / 10 : ℝ) := by
      rw [mul_right_comm, ← Real.rpow_add hX0, show 8 * s + 5 * s = 13 * s by ring]
    _ ≤ Y ^ (1 / 10 : ℝ) * Y ^ (9 / 10 : ℝ) :=
      mul_le_mul_of_nonneg_right hroom (by positivity)
    _ = _ := by rw [← Real.rpow_add hY0, show (1 / 10 : ℝ) + 9 / 10 = 1 by norm_num, Real.rpow_one]

private theorem cost_absorb {C s X Y R : ℝ} (hC : 0 < C) (hs : 0 < s)
    (hX : 1 ≤ X) (hlarge : 1 + 4 * C ≤ X ^ s) (hY : X ^ (1000 * s) ≤ Y)
    (hR0 : 0 ≤ R) (hR : R ≤ Y) :
    (1 + C * (2 * X ^ (3 * s)) ^ (2 : ℕ) * R ^ (9 / 10 : ℝ)) * X ^ s ≤
      Y / X ^ (5 * s) := by
  have hX0 := zero_lt_one.trans_le hX
  have hY1 : 1 ≤ Y := (Real.one_le_rpow hX (by positivity : 0 ≤ 1000 * s)).trans hY
  have hY0 := zero_lt_one.trans_le hY1
  have hw : 1 ≤ (X ^ (3 * s)) ^ (2 : ℕ) * Y ^ (9 / 10 : ℝ) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (Real.one_le_rpow hX (by positivity)))
      (Real.one_le_rpow hY1 (by norm_num))
  have heq : X ^ (8 * s) = X ^ s * (X ^ (3 * s)) ^ (2 : ℕ) * X ^ s := by
    rw [sq, ← Real.rpow_add hX0, ← Real.rpow_add hX0, ← Real.rpow_add hX0]
    congr 1
    ring
  calc
    _ ≤ ((X ^ (3 * s)) ^ (2 : ℕ) * Y ^ (9 / 10 : ℝ) +
          C * (2 * X ^ (3 * s)) ^ (2 : ℕ) * Y ^ (9 / 10 : ℝ)) * X ^ s :=
      mul_le_mul_of_nonneg_right (add_le_add hw (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hR0 hR (by norm_num)) (by positivity))) (by positivity)
    _ = (1 + 4 * C) * ((X ^ (3 * s)) ^ (2 : ℕ) * Y ^ (9 / 10 : ℝ)) * X ^ s := by ring
    _ ≤ X ^ s * ((X ^ (3 * s)) ^ (2 : ℕ) * Y ^ (9 / 10 : ℝ)) * X ^ s :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlarge (by positivity)) (by positivity)
    _ = X ^ (8 * s) * Y ^ (9 / 10 : ℝ) := by rw [heq]; ring
    _ ≤ _ := power_room hs hX hY

private theorem cost_quotient {C s : ℝ} {N r p : ℕ} (hC : 0 < C) (hs : 0 < s)
    (hN : 1 ≤ (N : ℝ)) (hlarge : 1 + 4 * C ≤ (N : ℝ) ^ s) (hr : r ≤ N)
    (hp : 0 < p) (hpN : (p : ℝ) ≤ (N : ℝ) ^ (1 - 1000 * s)) :
    levelCost C s N (r / p) * (N : ℝ) ^ s ≤ (N : ℝ) ^ (1 - 5 * s) / p := by
  have hp0 : 0 < (p : ℝ) := Nat.cast_pos.mpr hp
  have hN0 := zero_lt_one.trans_le hN
  have hY : (N : ℝ) ^ (1000 * s) ≤ (N : ℝ) / p := by
    apply (le_div_iff₀ hp0).mpr
    calc
      _ ≤ (N : ℝ) ^ (1000 * s) * (N : ℝ) ^ (1 - 1000 * s) :=
        mul_le_mul_of_nonneg_left hpN (by positivity)
      _ = _ := by rw [← Real.rpow_add hN0, show 1000 * s + (1 - 1000 * s) = 1 by ring, Real.rpow_one]
  have hR : ((r / p : ℕ) : ℝ) ≤ (N : ℝ) / p := by
    apply (le_div_iff₀ hp0).mpr
    exact_mod_cast (Nat.div_mul_le_self r p).trans hr
  refine (cost_absorb hC hs hN hlarge hY (Nat.cast_nonneg _) hR).trans_eq ?_
  rw [Real.rpow_sub hN0, Real.rpow_one, div_div, div_div, mul_comm (p : ℝ)]

private theorem one_divisor {C s : ℝ} {N a h l r p : ℕ} (hC : 0 < C) (hAP : APBound C)
    (hs : 0 < s) (hs' : s ≤ 1 / 4000) (E : Estimates zeta s 13 N)
    (hlarge : 1 + 4 * C ≤ (N : ℝ) ^ s) (hD : Dyadic N)
    (ha : 1 ≤ a) (haN : a.Coprime N) (hap : ∀ q ∈ a.primeFactors, (q : ℝ) ≤ zz zeta N)
    (hh : 1 ≤ h) (hhs : (h : ℝ) ≤ (N : ℝ) ^ (2 * s)) (hhN : h.Coprime N)
    (hhp : ∀ q ∈ h.primeFactors, zz zeta N < (q : ℝ))
    (hl : 1 ≤ l) (har : a * r < N) (hp : Far N p) :
    |localSum N a h l r (fun n => if p ∣ n then factorSign n else 0)| ≤
      ((N : ℝ) / ((a : ℝ) * h * lg N ^ 12) + (N : ℝ) ^ (1 - 5 * s)) / p := by
  rw [marked_eq hp.1 hl, abs_mul, factorSign_abs, one_mul]
  by_cases hnonempty : (l - 1) / p + 1 ≤ r / p
  · have hN1 : (1 : ℝ) ≤ N := by
      exact_mod_cast (show 1 ≤ N by have := E.large; omega)

    have hpN := hp.2.1.trans (Real.rpow_le_rpow_of_exponent_le hN1
      (show (7:ℝ) / 10 ≤ 1 - 1000 * s by linarith))
    have hph : p.Coprime h := by
      apply Nat.coprime_of_dvd
      intro q hq hqp hqh
      exact ((hp.2.2 q hq hqp).not_ge ((Nat.cast_le.mpr (Nat.le_of_dvd hh hqh)).trans
        (hhs.trans (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)))))
    have hpNc : p.Coprime N := by
      apply Nat.coprime_of_dvd
      intro q hq hqp hqN
      obtain ⟨hz2, hzsmall⟩ := sieve_product_cutoff E
      have hzq : zz zeta N < (q : ℝ) :=
        (hzsmall.trans (Real.rpow_le_rpow_of_exponent_le hN1
          (show s ≤ 1 / 10 by linarith))).trans_lt (hp.2.2 q hq hqp)
      rw [sieve_product_dyadic_factor hD hq hqN, Nat.cast_ofNat] at hzq
      exact hzq.not_ge hz2
    have hah := sieveM_coprime_smooth_rough ha hh hap hhp
    have hapr : a * p * (r / p) < N := by
      rw [Nat.mul_assoc]
      exact (Nat.mul_le_mul_left a (Nat.mul_div_le r p)).trans_lt har
    have hbound := interval hC hAP E hD (Nat.mul_pos ha hp.1) (haN.mul_left hpNc)
      (hah.mul_left hph) hh hhs hhN hhp (Nat.succ_pos ((l - 1) / p)) hnonempty hapr
    have hr := (Nat.le_mul_of_pos_left r ha).trans har.le
    rw [add_div]
    refine hbound.trans (add_le_add (le_of_eq ?_) (cost_quotient hC hs hN1 hlarge hr hp.1 hpN))
    rw [Nat.cast_mul, div_div]
    congr 1
    ring
  · rw [localSum, Finset.Icc_eq_empty_of_lt (lt_of_not_ge hnonempty), sum_empty, abs_zero]
    positivity


abbrev Z3 := ℕ × ℕ × ℕ

def value (N : ℕ) (w : Z3 → ℝ) (n : ℕ) : ℝ :=
  factorSign n * ∑ z ∈ triples N, w z * Unmark.hit (modulus z) n

def test (N : ℕ) (w : Z3 → ℝ) (n : ℕ) : ℝ :=
  if 1 ≤ n ∧ n ≤ N then value N w n / 1000 else 0

private theorem expand {N a h l r : ℕ} (w : Z3 → ℝ)
    (ha : 1 ≤ a) (hl : 1 ≤ l) (har : a * r < N) :
    localSum N a h l r (test N w) =
      (∑ z ∈ triples N, w z * localSum N a h l r
        (fun n => if modulus z ∣ n then factorSign n else 0)) / 1000 := by
  unfold localSum
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_div]
  refine sum_congr rfl fun n hn => ?_
  obtain ⟨hln, hnr⟩ := mem_Icc.mp hn
  have hnN : n ≤ N := hnr.trans ((Nat.le_mul_of_pos_left r ha).trans har.le)
  by_cases hok : h ∣ N - a * n ∧ ∀ q ∈ (N - a * n).primeFactors, zz zeta N < (q : ℝ)
  · rw [ite_eq_left hok, test, ite_eq_left ⟨hl.trans hln, hnN⟩, value, Finset.mul_sum]
    congr 1
    refine sum_congr rfl fun z _ => ?_
    rw [ite_eq_left hok]
    by_cases hdiv : modulus z ∣ n <;> simp [Unmark.hit, hdiv, mul_comm]
  · simp only [ite_eq_right hok, mul_zero, Finset.sum_const_zero, zero_div]

theorem local_test (hAP : ∃ C : ℝ, 0 < C ∧ APBound C)
    {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1 / 4000) :
    ∀ᶠ N : ℕ in atTop, Dyadic N → ∀ (w : Z3 → ℝ), (∀ z, |w z| ≤ 1) →
    (∀ z ∈ triples N, Far N (modulus z)) →
    (∑ z ∈ triples N, 1 / (modulus z : ℝ)) ≤ 1 →
    LocalControl s N (test N w) := by
  obtain ⟨C,hC,hbound⟩ := hAP
  have hz0 : 0 < zeta := by norm_num [zeta]
  have hz1 : zeta < 1 := by norm_num [zeta]
  have hpow : Tendsto (fun N : ℕ => (N : ℝ) ^ s) atTop atTop :=
    (tendsto_rpow_atTop hs).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_estimates hz0 hz1 hs 13, hpow.eventually_ge_atTop (1 + 4 * C)]
    with N E hlarge
  intro hd w hw hfar hm a h l r ha _ haN hap hh hhs hhN hhp hl _ har
  let B := (N : ℝ) / ((a : ℝ) * h * lg N ^ 12) + (N : ℝ) ^ (1 - 5 * s)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let g := fun z : Z3 => localSum N a h l r
    (fun n => if modulus z ∣ n then factorSign n else 0)
  have hpoint : ∀ z ∈ triples N, |w z * g z| ≤ 1 / (modulus z : ℝ) * B := by
    intro z hz
    have hi : |g z| ≤ B / (modulus z : ℝ) :=
      one_divisor hC hbound hs hs' E hlarge hd ha haN hap hh hhs hhN hhp hl har (hfar z hz)
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hw z)).trans (hi.trans_eq (by ring))
  rw [expand w ha hl har, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 1000)]
  change |∑ z ∈ triples N, w z * g z| / 1000 ≤ B
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 1000)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hpoint).trans ?_)
  rw [← Finset.sum_mul]
  exact (mul_le_of_le_one_left hB hm).trans (by linarith)

theorem test_marked (hII : BilinearInput) (hAP : ∃ C : ℝ, 0 < C ∧ APBound C)
    (hShape : Shape) (hG : DensityInput)
    (w : ℕ → Z3 → ℝ) (hw : ∀ N z, |w N z| ≤ 1) :
    MarkedSmall (fun N n => lg N ^ 3 * test N (w N) n) := by
  let s : ℝ := 1 / 4000
  have hs : 0 < s := by norm_num [s]
  obtain ⟨_,_,hg⟩ := hG
  apply marked_comparison_cube hII hs le_rfl (fun N => test N (w N))
  filter_upwards [hShape, hg 1 one_pos, rough_small (show (0 : ℝ) < 1 / 10 by norm_num),
    local_test hAP hs le_rfl] with N h hdens hz hl
  intro hd
  obtain ⟨hfar,_,hb,heq,_⟩ := h hd
  refine ⟨?_, ?_, hl hd _ (hw N) hfar (heq.le.trans (hdens hd).2.2.2.2)⟩
  · intro n
    rw [test]
    split_ifs with hn
    · rw [value, abs_div, abs_mul, factorSign_abs, one_mul,
        abs_of_pos (by norm_num : (0:ℝ) < 1000), div_le_iff₀ (by norm_num : (0:ℝ) < 1000), one_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum ?_).trans (hb n hn.1 hn.2).2)
      intro z _
      rw [abs_mul]
      have hh : 0 ≤ Unmark.hit (modulus z) n := by unfold Unmark.hit; split <;> norm_num
      rw [abs_of_nonneg hh]
      exact mul_le_of_le_one_left hh (hw N z)
    simp
  · intro a n ha hn han hsq hcard hpf
    have hnN : n ≤ N := (Nat.le_mul_of_pos_left n ha).trans han
    rw [test, ite_eq_left ⟨Nat.mul_pos ha hn,han⟩, test, ite_eq_left ⟨hn,hnN⟩,
      value, value, factorSign_mark hsq hcard hn]
    congr 2
    refine sum_congr rfl fun z hzt => ?_
    have hc : (modulus z).Coprime a := by
      apply Nat.coprime_of_dvd
      intro q hq hdq hqa
      have hmem := Nat.mem_primeFactors.mpr ⟨hq, hqa, Nat.ne_of_gt ha⟩
      exact ((hfar z hzt).2.2 q hq hdq).not_ge ((hpf q hmem).trans hz)
    simp only [Unmark.hit, hc.dvd_mul_left]

end
end TriangleDensity.Thin.EB1

/-!
The reduction to a mean follows xiao-qiu-qiu's Dy18.TripleShape.total
in Conjectures/TriangleLogSaving/Dy18/TripleShape.lean, revision 371058a851.
We reindex by a direct bijection and take the sign of each reflected sum.
-/
namespace TriangleDensity.Thin.EB1
open Finset Filter SignedSieve
noncomputable section

def target (N : ℕ) : ℝ :=
  ∑ p ∈ pool N 17, ∑ q ∈ pool N 20, ∑ r ∈ pool N 23,
    |∑ t ∈ (Icc 1 N).filter (fun t => 3*N ≤ 8*(p*q*r*t) ∧ 8*(p*q*r*t) ≤ 5*N),
      factorSign t * primeLog (N-p*q*r*t)|

private def signedTerm (N d : ℕ) : ℝ :=
  ∑ t ∈ (Icc 1 N).filter (fun t => 3*N ≤ 8*(d*t) ∧ 8*(d*t) ≤ 5*N),
    factorSign t * primeLog (N-d*t)

private def reflectedTerm (N d : ℕ) : ℝ :=
  ∑ n ∈ ResidueTable.window N, primeLog (N-n) * (factorSign n * Unmark.hit d n)

private theorem reflect_abs {N d : ℕ} (hd : Dyadic N) (hd' : 0 < d) :
    |signedTerm N d| = |reflectedTerm N d| := by
  have e : factorSign d * signedTerm N d = reflectedTerm N d := by
    unfold signedTerm reflectedTerm
    rw [mul_sum]
    have hfilter : (∑ n ∈ ResidueTable.window N, primeLog (N-n) * (factorSign n * Unmark.hit d n)) =
        ∑ n ∈ (ResidueTable.window N).filter (fun n => d ∣ n), primeLog (N-n) * factorSign n := by
      simp only [Unmark.hit, sum_filter, mul_ite, mul_one, mul_zero]
    rw [hfilter]
    apply sum_bij (fun t _ => d * t)
    · intro t ht
      obtain ⟨_, h1, h2⟩ := mem_filter.mp ht
      exact mem_filter.mpr ⟨mem_Icc.mpr (by omega), Nat.dvd_mul_right d t⟩
    · intro a _ b _ h
      exact Nat.eq_of_mul_eq_mul_left hd' h
    · intro n hn
      obtain ⟨hw, t, rfl⟩ := mem_filter.mp hn
      obtain ⟨h1,h2⟩ := mem_Icc.mp hw
      obtain ⟨k, hk⟩ := hd.eight
      have hh := hd.large
      have ht := Nat.le_mul_of_pos_left t hd'
      have ht0 : t = 0 → d*t = 0 := by
        intro h
        rw [h, Nat.mul_zero]
      exact ⟨t, mem_filter.mpr ⟨mem_Icc.mpr (by omega), by omega⟩, rfl⟩
    · intro t ht
      have ht' := (mem_Icc.mp (mem_filter.mp ht).1).1
      have hlen := (Nat.perm_primeFactorsList_mul hd'.ne' (Nat.ne_of_gt ht')).length_eq
      rw [List.length_append] at hlen
      unfold factorSign
      rw [hlen,pow_add]
      ring
  rw [← e, abs_mul, factorSign, abs_pow, abs_neg, abs_one, one_pow, one_mul]

theorem represent {N : ℕ} (hd : Dyadic N) (hf : ∀ z ∈ triples N, Far N (modulus z)) :
    ∃ w : ℕ × ℕ × ℕ → ℝ, (∀ z, |w z| ≤ 1) ∧
      target N = (N : ℝ) * mean N (fun n => factorSign n *
        (∑ z ∈ triples N, w z * Unmark.hit (modulus z) n)) := by
  let w := fun z => if 0 ≤ reflectedTerm N (modulus z) then (1 : ℝ) else -1
  refine ⟨w, fun z => ?_, ?_⟩
  · unfold w
    split <;> simp
  have hs : target N = ∑ z ∈ triples N, |signedTerm N (modulus z)| := by
    simp only [target, signedTerm, triples, modulus, sum_product]
    rfl
  rw [hs, mean_mirror hd, ← mul_div_assoc, mul_div_cancel_left₀ _ hd.pos.ne']
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun z hz => ?_
  rw [reflect_abs hd (hf z hz).1]
  calc
    _ = w z * reflectedTerm N (modulus z) := by
      unfold w
      split
      next h => rw [one_mul, abs_of_nonneg h]
      next h => rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
    _ = _ := by
      unfold reflectedTerm
      rw [mul_sum]
      exact sum_congr rfl (fun _ _ => by ring)

end
end TriangleDensity.Thin.EB1

/-!
The uniform first- and second-moment argument below adapts the private
lemmas in Conjectures.TriangleLogSaving.Dy18.Removal by xiao-qiu-qiu
(Apache-2.0). Its multiplier sets and AGood come from
KcTargetThm12Existence.InteriorTypeDefs by zicanc (Apache-2.0).

For EB01 the pointwise modulus must be kept inside the mean. The same
variance budget controls this stronger quantity because the majorant
dominates every nonnegative test, including the absolute deviation.
-/

namespace TriangleDensity.Thin.EB1
open Finset Filter KcSieveInterior
open scoped Classical
noncomputable section
namespace MarkMoments

open Unmark

private def Uniform (N : ℕ) (w : ℕ → ℝ) (κ δ : ℝ) : Prop :=
  ∀ a : ℕ, Smooth N a → |avg N w (hit a) - κ * Unmark.density a| ≤ δ * Unmark.density a

private def Separated (N : ℕ) (e r : ℝ) : Prop :=
  ∀ a ∈ Aset e N bands, ∀ b ∈ Aset r N bands, a.Coprime b

private def PairTotal (N : ℕ) (e r : ℝ) : ℝ :=
  ∑ a ∈ Aset e N bands, ∑ b ∈ Aset r N bands, Unmark.density (Nat.lcm a b)

private def Family (k N : ℕ) : Prop :=
  (∀ i ∈ range k, AGood zeta (exponent i) N bands) ∧
    ∀ i ∈ range k, ∀ j ∈ range k, i ≠ j → Separated N (exponent i) (exponent j)

private theorem exponent_range (i : ℕ) : 0 < exponent i ∧ exponent i < 1 / 10 := by
  unfold exponent
  constructor
  · positivity
  · rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith [Nat.cast_nonneg (α := ℝ) i]

private theorem exponent_injective : Function.Injective exponent := by
  intro i j h
  unfold exponent at h
  rw [div_eq_div_iff (by positivity) (by positivity)] at h
  have heq : (i : ℝ) = j := by linarith
  exact_mod_cast heq

private theorem eventually_range {k : ℕ} {P : ℕ → ℕ → Prop}
    (h : ∀ i, ∀ᶠ N : ℕ in atTop, P N i) :
    ∀ᶠ N : ℕ in atTop, ∀ i ∈ range k, P N i := by
  have hfin : ∀ᶠ N : ℕ in atTop, ∀ i : Fin k, P N i.val :=
    Filter.eventually_all.mpr fun i => h i.val
  exact hfin.mono fun _ hN i hi => hN ⟨i, mem_range.mp hi⟩

private theorem family_eventually (k : ℕ) :
    ∀ᶠ N : ℕ in atTop, Dyadic N → Family k N := by
  have hg : ∀ᶠ N : ℕ in atTop, ∀ i ∈ range k, Dyadic N → AGood zeta (exponent i) N bands :=
    eventually_range fun i => mark_good _ (exponent_range i).1 (exponent_range i).2
  have hs : ∀ᶠ N : ℕ in atTop, ∀ i ∈ range k, ∀ j ∈ range k,
      i ≠ j → Separated N (exponent i) (exponent j) := by
    refine eventually_range fun i => eventually_range fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => (h hij).elim
    · filter_upwards [different_marks (exponent_range i).1 (exponent_range i).2
        (exponent_range j).1 (exponent_range j).2 (fun h => hij (exponent_injective h))]
        with N h
      exact fun _ => h
  filter_upwards [hg, hs] with N hA hcop
  exact fun hN => ⟨fun i hi => hA i hi hN, hcop⟩

private theorem smooth_one {N : ℕ} (hN : Dyadic N) : Smooth N 1 := by
  refine ⟨le_rfl, Nat.coprime_one_left _, ?_, ?_⟩
  · rw [Nat.cast_one]
    exact Real.one_le_rpow hN.one_le (by norm_num)
  · simp

private theorem smooth_single {N a : ℕ} {e : ℝ} (hN : Dyadic N)
    (A : AGood zeta e N bands) (ha : a ∈ Aset e N bands) : Smooth N a := by
  refine ⟨Aset_pos ha, A.cop a ha, (A.small a ha).trans ?_, A.pf_hi a ha⟩
  exact Real.rpow_le_rpow_of_exponent_le hN.one_le (by norm_num)

private theorem smooth_lcm {N a b : ℕ} {e r : ℝ} (hN : Dyadic N)
    (A : AGood zeta e N bands) (R : AGood zeta r N bands)
    (ha : a ∈ Aset e N bands) (hb : b ∈ Aset r N bands) :
    Smooth N (Nat.lcm a b) := by
  have hdvd : Nat.lcm a b ∣ a * b :=
    Nat.lcm_dvd (Nat.dvd_mul_right a b) (Nat.dvd_mul_left b a)
  have hcop : (a * b).Coprime N :=
    Nat.coprime_mul_iff_left.mpr ⟨A.cop a ha, R.cop b hb⟩
  have ha0 : 0 < a := Aset_pos ha
  have hb0 : 0 < b := Aset_pos hb
  refine ⟨Nat.lcm_pos ha0 hb0, Nat.Coprime.of_dvd_left hdvd hcop, ?_, ?_⟩
  · calc
      _ ≤ ((a * b : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_of_dvd (Nat.mul_pos ha0 hb0) hdvd)
      _ ≤ (N : ℝ) ^ ((1 : ℝ) / 100) * (N : ℝ) ^ ((1 : ℝ) / 100) := by
        rw [Nat.cast_mul]
        exact mul_le_mul (A.small a ha) (R.small b hb) (Nat.cast_nonneg _) (by positivity)
      _ = _ := by
        rw [← Real.rpow_add hN.pos]
        norm_num
  · intro p hp
    obtain ⟨hpr, hpl, _⟩ := Nat.mem_primeFactors.mp hp
    rcases hpr.dvd_mul.mp (hpl.trans hdvd) with hpa | hpb
    · exact A.pf_hi a ha p (Nat.mem_primeFactors.mpr ⟨hpr, hpa, ha0.ne'⟩)
    · exact R.pf_hi b hb p (Nat.mem_primeFactors.mpr ⟨hpr, hpb, hb0.ne'⟩)

private theorem avg_sum {ι : Type*} (N : ℕ) (w : ℕ → ℝ) (s : Finset ι) (F : ι → ℕ → ℝ) :
    avg N w (fun n => ∑ i ∈ s, F i n) = ∑ i ∈ s, avg N w (F i) := by
  simp only [avg, mul_sum]
  rw [sum_comm]

private theorem avg_div (N : ℕ) (w f : ℕ → ℝ) (c : ℝ) :
    avg N w (fun n => f n / c) = avg N w f / c := by
  simp only [avg, mul_div_assoc, sum_div]

private theorem hit_product (a b n : ℕ) : hit a n * hit b n = hit (Nat.lcm a b) n := by
  have h : Nat.lcm a b ∣ n ↔ a ∣ n ∧ b ∣ n :=
    ⟨fun h => ⟨(Nat.dvd_lcm_left a b).trans h, (Nat.dvd_lcm_right a b).trans h⟩,
      fun h => Nat.lcm_dvd h.1 h.2⟩
  unfold hit
  by_cases ha : a ∣ n <;> by_cases hb : b ∣ n <;> simp [h, ha, hb]

private theorem avg_pair (N : ℕ) (w : ℕ → ℝ) (e r : ℝ) :
    avg N w (fun n => weight e N n * weight r N n) =
      (∑ a ∈ Aset e N bands, ∑ b ∈ Aset r N bands, avg N w (hit (Nat.lcm a b))) /
        (total e N * total r N) := by
  simp only [weight, div_mul_div_comm, avg_div, raw, sum_mul, mul_sum, hit_product, avg_sum]
  rw [sum_comm]

private theorem mass_upper {N : ℕ} {w : ℕ → ℝ} {κ δ : ℝ} (hN : Dyadic N)
    (H : Uniform N w κ δ) : avg N w (fun _ => 1) ≤ κ + δ := by
  have h := (abs_le.mp (H 1 (smooth_one hN))).2
  have hone : hit 1 = fun _ => 1 := by funext n; simp [hit]
  rw [hone, show Unmark.density 1 = 1 by simp [Unmark.density], mul_one, mul_one] at h
  linarith

private theorem single_lower {N : ℕ} {w : ℕ → ℝ} {κ δ e : ℝ} (hN : Dyadic N)
    (H : Uniform N w κ δ) (A : AGood zeta e N bands) : κ - δ ≤ avg N w (weight e N) := by
  change κ - δ ≤ avg N w (fun n => raw e N n / total e N)
  rw [avg_div, le_div_iff₀ (total_pos A)]
  unfold raw total
  rw [avg_sum, mul_sum]
  refine sum_le_sum fun a ha => ?_
  linarith only [(abs_le.mp (H a (smooth_single hN A ha))).1]

private theorem pair_upper {N : ℕ} {w : ℕ → ℝ} {κ δ e r : ℝ} (hN : Dyadic N)
    (H : Uniform N w κ δ) (A : AGood zeta e N bands) (R : AGood zeta r N bands) :
    avg N w (fun n => weight e N n * weight r N n) ≤
      (κ + δ) * PairTotal N e r / (total e N * total r N) := by
  rw [avg_pair]
  apply div_le_div_of_nonneg_right _ (mul_pos (total_pos A) (total_pos R)).le
  rw [PairTotal, mul_sum]
  refine sum_le_sum fun a ha => ?_
  rw [mul_sum]
  refine sum_le_sum fun b hb => ?_
  linarith only [(abs_le.mp (H _ (smooth_lcm hN A R ha hb))).2]

private theorem diagonal {N : ℕ} {w : ℕ → ℝ} {C B κ δ e : ℝ} (hN : Dyadic N)
    (H : Uniform N w κ δ) (A : AGood zeta e N bands)
    (hs : PairTotal N e e ≤ B) (hB : 0 < B) (hκ : 0 ≤ κ) (hC : κ ≤ C)
    (hd : 0 < δ) (hd' : δ ≤ 1) :
    avg N w (fun n => weight e N n * weight e N n) ≤ (C + 1) * B / (lower * lower) := by
  have hn := (mul_le_mul_of_nonneg_left hs (add_nonneg hκ hd.le)).trans
    (mul_le_mul_of_nonneg_right (add_le_add hC hd') hB.le)
  have hden := mul_le_mul (total_lower A) (total_lower A) lower_pos.le (total_pos A).le
  have hC0 := hκ.trans hC
  exact (pair_upper hN H A A).trans
    ((div_le_div_of_nonneg_right hn (mul_self_nonneg _)).trans
      (div_le_div_of_nonneg_left (by positivity) (mul_pos lower_pos lower_pos) hden))

private theorem cross {N : ℕ} {w : ℕ → ℝ} {κ δ e r : ℝ} (hN : Dyadic N)
    (H : Uniform N w κ δ) (A : AGood zeta e N bands) (R : AGood zeta r N bands)
    (hs : Separated N e r) :
    avg N w (fun n => weight e N n * weight r N n) ≤ κ + δ := by
  have h := pair_upper hN H A R
  rw [PairTotal, factor_pair hs, mul_div_cancel_right₀ _ (mul_pos (total_pos A)
    (total_pos R)).ne'] at h
  exact h

/- Sum the off-diagonal bound over the entire square and pay for k diagonal terms. -/
private theorem average_lower {k N : ℕ} {w : ℕ → ℝ} {κ δ : ℝ} (hk : 0 < (k : ℝ))
    (h : ∀ i ∈ range k, κ - δ ≤ avg N w (weight (exponent i) N)) :
    κ - δ ≤ avg N w (averageMark k N) := by
  unfold averageMark
  rw [avg_div, le_div_iff₀ hk, avg_sum]
  have hs := sum_le_sum h
  rw [sum_const, card_range, nsmul_eq_mul, mul_comm] at hs
  exact hs

set_option maxHeartbeats 600000 in
private theorem average_square {k N : ℕ} {w : ℕ → ℝ} {D κ δ : ℝ} (hk : 0 < (k : ℝ))
    (hκ : 0 ≤ κ) (hd : 0 < δ)
    (hdiag : ∀ i ∈ range k,
      avg N w (fun n => weight (exponent i) N n * weight (exponent i) N n) ≤ D)
    (hcross : ∀ i ∈ range k, ∀ j ∈ range k, i ≠ j →
      avg N w (fun n => weight (exponent i) N n * weight (exponent j) N n) ≤ κ + δ) :
    avg N w (fun n => averageMark k N n * averageMark k N n) ≤ D / (k : ℝ) + (κ + δ) := by
  let W (i : ℕ) := weight (exponent i) N
  have hrow (i : ℕ) (hi : i ∈ range k) :
      (∑ j ∈ range k, avg N w (fun n => W i n * W j n)) ≤ D + (k : ℝ) * (κ + δ) := by
    calc
      _ ≤ ∑ j ∈ range k, ((if i = j then D else 0) + (κ + δ)) := by
        refine sum_le_sum fun j hj => ?_
        by_cases hij : i = j
        · subst j
          rw [ite_eq_left rfl]
          exact le_add_of_le_of_nonneg (hdiag i hi) (add_nonneg hκ hd.le)
        · rw [ite_eq_right hij, zero_add]
          exact hcross i hi j hj hij
      _ = _ := by
        rw [sum_add_distrib, sum_ite_eq (range k) i (fun _ => D), ite_eq_left hi,
          sum_const, card_range, nsmul_eq_mul]
  have hs : (∑ i ∈ range k, ∑ j ∈ range k, avg N w (fun n => W i n * W j n)) ≤
      (k : ℝ) * (D + (k : ℝ) * (κ + δ)) := by
    simpa only [sum_const, card_range, nsmul_eq_mul] using sum_le_sum hrow
  have hid : avg N w (fun n => averageMark k N n * averageMark k N n) =
      (∑ i ∈ range k, ∑ j ∈ range k, avg N w (fun n => W i n * W j n)) /
        ((k : ℝ) * (k : ℝ)) := by
    simp only [averageMark, W, div_mul_div_comm, avg_div, sum_mul, mul_sum, avg_sum]
    rw [sum_comm]
  rw [hid, div_le_iff₀ (mul_pos hk hk)]
  refine hs.trans_eq ?_
  field_simp

private theorem variance {k N : ℕ} {w : ℕ → ℝ} {D κ : ℝ}
    (hmass : avg N w (fun _ => 1) ≤ κ + 1 / (k : ℝ))
    (hfirst : κ - 1 / (k : ℝ) ≤ avg N w (averageMark k N))
    (hsecond : avg N w (fun n => averageMark k N n * averageMark k N n) ≤
      D / (k : ℝ) + (κ + 1 / (k : ℝ))) :
    avg N w (fun n => (averageMark k N n - 1) ^ 2) ≤ (D + 4) / (k : ℝ) := by
  have hid : avg N w (fun n => (averageMark k N n - 1) ^ 2) =
      avg N w (fun n => averageMark k N n * averageMark k N n) -
        avg N w (averageMark k N) - avg N w (averageMark k N) + avg N w (fun _ => 1) := by
    unfold avg
    rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun n _ => by ring
  rw [hid, add_div, show (4 : ℝ) / (k : ℝ) = 4 * (1 / (k : ℝ)) by ring]
  linarith only [hmass, hfirst, hsecond]

private theorem cauchy {N : ℕ} {w : ℕ → ℝ} (hw : ∀ n ∈ Icc 1 (N - 1), 0 ≤ w n)
    (f : ℕ → ℝ) :
    avg N w (fun n => |f n|) ^ 2 ≤
      avg N w (fun _ => 1) * avg N w (fun n => f n ^ 2) := by
  let a (n : ℕ) := Real.sqrt (w n)
  let b (n : ℕ) := a n * |f n|
  have ha (n : ℕ) (hn : n ∈ Icc 1 (N - 1)) : a n ^ 2 = w n := Real.sq_sqrt (hw n hn)
  have h0 : (∑ n ∈ Icc 1 (N - 1), a n * b n) = avg N w (fun n => |f n|) := by
    refine sum_congr rfl fun n hn => ?_
    rw [show b n = a n * |f n| from rfl, ← mul_assoc, ← sq, ha n hn]
  have h1 : (∑ n ∈ Icc 1 (N - 1), a n ^ 2) = avg N w (fun _ => 1) := by
    exact sum_congr rfl fun n hn => by rw [ha n hn, mul_one]
  have h2 : (∑ n ∈ Icc 1 (N - 1), b n ^ 2) = avg N w (fun n => f n ^ 2) := by
    refine sum_congr rfl fun n hn => ?_
    rw [show b n = a n * |f n| from rfl, mul_pow, ha n hn, sq_abs]
  rw [← h0, ← h1, ← h2]
  exact sum_mul_sq_le_sq_mul_sq _ a b

private def budget (C B : ℝ) : ℝ := (C + 1) * B / (lower * lower)

set_option maxHeartbeats 800000 in
private theorem fixed_scale_abs {N d k : ℕ} {C B t : ℝ} (hN : Dyadic N) (hd : Far N d)
    (ht : 0 < t) (hC : 0 < C) (hB : 0 < B) (hk : 1 ≤ (k : ℝ))
    (hsize : (C + 1) * (budget C B + 4) ≤ t ^ 2 * (k : ℝ))
    (hsame : ∀ e : ℝ, AGood zeta e N bands → PairTotal N e e ≤ B)
    (F : Family k N) (hM : Majorant C (1 / (k : ℝ)) N d) :
    |mean N (fun n => |averageMark k N n - 1| * hit d n)| ≤ t / (d : ℝ) := by
  obtain ⟨κ, w, hκ, hκC, hw, hdom, H⟩ := hM
  change Uniform N w κ (1 / (k : ℝ)) at H
  have hk0 := zero_lt_one.trans_le hk
  have hδ : 0 < 1 / (k : ℝ) := by positivity
  have hδ' : 1 / (k : ℝ) ≤ 1 := (div_le_one hk0).mpr hk
  have hm := mass_upper hN H
  have hfirst := average_lower (κ := κ) (δ := 1 / (k : ℝ)) hk0
    (fun i hi => single_lower hN H (F.1 i hi))
  have hsecond := average_square (D := budget C B) hk0 hκ hδ
    (fun i hi => diagonal hN H (F.1 i hi) (hsame _ (F.1 i hi)) hB hκ hκC hδ hδ')
    (fun i hi j hj hij => cross hN H (F.1 i hi) (F.1 j hj) (F.2 i hi j hj hij))
  have hv := variance hm hfirst hsecond
  let f (n : ℕ) := averageMark k N n - 1
  have hd0 : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d from hd.1)
  have htest := hdom (fun n => |f n|) (fun _ => abs_nonneg _)
  rw [le_div_iff₀ hd0, mul_comm]
  refine le_trans ?_ (htest.trans ?_)
  · apply mul_le_mul_of_nonneg_left _ hd0.le
    apply abs_mean_le hN
    intro n _
    have hhit : 0 ≤ hit d n := by
      unfold hit
      split <;> norm_num
    change abs (|f n| * hit d n) ≤ hit d n * |f n|
    rw [abs_mul, abs_abs, abs_of_nonneg hhit, mul_comm]
  apply le_of_sq_le_sq _ ht.le
  refine (cauchy hw f).trans ?_
  have hpos : 0 ≤ avg N w (fun n => f n ^ 2) :=
    sum_nonneg fun n hn => mul_nonneg (hw n hn) (sq_nonneg _)
  calc
    _ ≤ (C + 1) * ((budget C B + 4) / (k : ℝ)) :=
      mul_le_mul (hm.trans (add_le_add hκC hδ')) hv hpos (by positivity)
    _ ≤ _ := by rw [← mul_div_assoc, div_le_iff₀ hk0]; exact hsize

end MarkMoments

open MarkMoments in
theorem removal_abs (hm : MajorantInput) :
    ∀ t : ℝ, 0 < t → ∃ k : ℕ, 1 ≤ k ∧ ∀ᶠ N : ℕ in atTop, Dyadic N →
      ∀ d : ℕ, Far N d →
        |mean N (fun n => |averageMark k N n - 1| * Unmark.hit d n)| ≤ t / (d : ℝ) := by
  obtain ⟨C, hC, hM⟩ := hm
  obtain ⟨B, hB, hs⟩ := same_pair_bound
  intro t ht
  have hbudget : 0 < budget C B := by
    have hl := Unmark.lower_pos
    unfold budget
    positivity
  obtain ⟨k, hk⟩ := exists_nat_gt ((C + 1) * (budget C B + 4) / t ^ 2)
  have hk0 : 0 < (k : ℝ) := lt_trans (by positivity) hk
  have hk1 : 1 ≤ k := show 0 < k by exact_mod_cast hk0
  have hsize : (C + 1) * (budget C B + 4) ≤ t ^ 2 * (k : ℝ) :=
    ((div_lt_iff₀ (sq_pos_of_pos ht)).mp hk).le.trans_eq (mul_comm _ _)
  refine ⟨k, hk1, ?_⟩
  filter_upwards [family_eventually k, hM (1 / (k : ℝ)) (by positivity)] with N hF hmaj
  intro hN d hd
  exact fixed_scale_abs hN hd ht hC hB (by exact_mod_cast hk1) hsize
    (fun e => hs e N hN.log_pos) (hF hN) (hmaj hN d hd)

end
end TriangleDensity.Thin.EB1

namespace TriangleDensity.Thin.EB1
open Finset Filter KcSieveInterior SignedSieve
noncomputable section

/- The normalization and finite averaging follow Dy18.SparseTransfer
   by xiao-qiu-qiu (Apache-2.0), here with a signed test. -/
theorem signed_averaged (w : ℕ → Z3 → ℝ) (hm : MarkedSmall (fun N n => lg N ^ 3 * test N (w N) n))
    {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ N : ℕ in atTop, Dyadic N →
      |mean N (fun n => averageMark k N n * (lg N ^ 3 * test N (w N) n))| ≤ t := by
  have h : ∀ᶠ N : ℕ in atTop, ∀ i ∈ range k, Dyadic N →
      |mean N (fun n => Unmark.weight (exponent i) N n * (lg N ^ 3 * test N (w N) n))| ≤ t := by
    apply (eventually_all_finset (range k)).mpr
    intro i _
    exact Unmark.weight_small mark_good hm (exponent i) (exponent_bounds i).1 (exponent_bounds i).2 t ht
  filter_upwards [h] with N hN
  intro hd
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  let f (i n : ℕ) := Unmark.weight (exponent i) N n * (lg N ^ 3 * test N (w N) n)
  have he : (fun n => averageMark k N n * (lg N ^ 3 * test N (w N) n)) =
      fun n => (∑ i ∈ range k, f i n) / (k : ℝ) := by
    funext n
    rw [averageMark, div_mul_eq_mul_div, sum_mul]
  rw [he, Unmark.mean_div, mean_finset (range k) f, abs_div, abs_of_pos hk', div_le_iff₀ hk']
  calc
    _ ≤ ∑ i ∈ range k, |mean N (f i)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ range k, t := sum_le_sum fun i hi => hN i hi hd
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, mul_comm]

theorem signed_relative (w : ℕ → Z3 → ℝ) (hw : ∀ N z, |w N z| ≤ 1)
    (hAP : ∃ C : ℝ, 0 < C ∧ APBound C) (hII : BilinearInput) (hShape : Shape) (hG : DensityInput)
    {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ N : ℕ in atTop, Dyadic N →
      |mean N (fun n => averageMark k N n * value N (w N) n)| ≤ t * G N := by
  have hm := test_marked hII hAP hShape hG w hw
  obtain ⟨c, hc, hden⟩ := hG
  have ht' : 0 < t * c / 1000 := by positivity
  filter_upwards [signed_averaged w hm hk ht', hden t ht] with N h hD
  intro hd
  have hc' := (hD hd).2.1
  have hl := hd.log_pos
  have he : mean N (fun n => averageMark k N n * (lg N ^ 3 * test N (w N) n)) =
      lg N ^ 3 / 1000 * mean N (fun n => averageMark k N n * value N (w N) n) := by
    rw [← mean_mul]
    apply mean_congr hd
    intro n hn
    obtain ⟨hn0,hnN⟩ := central_range hd hn
    rw [test, ite_eq_left ⟨hn0, hnN.le⟩]
    ring
  have h' := h hd
  rw [he, abs_mul, abs_of_pos (by positivity : 0 < lg N ^ 3 / 1000)] at h'
  apply (mul_le_mul_iff_right₀ (show 0 < lg N ^ 3 / 1000 by positivity)).mp
  exact h'.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hc' ht.le)
    (by norm_num : (0 : ℝ) ≤ 1000)).trans_eq (by ring))


theorem loss {N k : ℕ} {t : ℝ} (hN : Dyadic N)
    (hfar : ∀ z ∈ triples N, Far N (modulus z))
    (hG : (∑ z ∈ triples N, 1 / (modulus z : ℝ)) = G N)
    (hr : ∀ d : ℕ, Far N d →
      |mean N (fun n => |averageMark k N n - 1| * Unmark.hit d n)| ≤ t / (d : ℝ))
    (w : Z3 → ℝ) (hw : ∀ z, |w z| ≤ 1) :
    mean N (value N w) ≤ mean N (fun n => averageMark k N n * value N w n) + t * G N := by
  let error := fun z n => |averageMark k N n - 1| * Unmark.hit (modulus z) n
  have he : mean N (fun n => ∑ z ∈ triples N, error z n) ≤ t * G N := by
    rw [mean_finset (triples N) error, ← hG, mul_sum]
    refine sum_le_sum fun z hz => ?_
    exact (le_abs_self _).trans ((hr _ (hfar z hz)).trans_eq (by ring))
  refine le_trans ?_ (add_le_add le_rfl he)
  rw [← mean_add]
  apply mean_mono hN
  intro n _
  have hv : |value N w n| ≤ ∑ z ∈ triples N, Unmark.hit (modulus z) n := by
    rw [value, abs_mul, factorSign_abs, one_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => ?_)
    have hh : 0 ≤ Unmark.hit (modulus z) n := by unfold Unmark.hit; split <;> norm_num
    rw [abs_mul, abs_of_nonneg hh]
    exact mul_le_of_le_one_left hh (hw z)
  dsimp only [error]
  rw [← mul_sum]
  have hh := (neg_le_abs ((averageMark k N n - 1) * value N w n))
  rw [abs_mul] at hh
  linarith only [hh.trans (mul_le_mul_of_nonneg_left hv (abs_nonneg _))]

theorem solve (hAP : ∃ C : ℝ, 0 < C ∧ APBound C)
    (hII : BilinearInput) (hG : DensityInput) (ε : ℝ) (he : 0 < ε) :
    ∃ K : ℕ, 34 ≤ K ∧ ∀ k : ℕ, K ≤ k →
      let N : ℕ := 2^k
      0 < H N ∧ target N ≤ ε * (((N : ℝ)/4) * H N) := by
  classical
  have hs : Shape := triple_shape
  have chooser (N : ℕ) : ∃ w : Z3 → ℝ, (∀ z, |w z| ≤ 1) ∧
      (Dyadic N → (∀ z ∈ triples N, Far N (modulus z)) →
       target N = (N : ℝ) * mean N (value N w)) := by
    by_cases h : Dyadic N ∧ ∀ z ∈ triples N, Far N (modulus z)
    · obtain ⟨w, hw, ht⟩ := represent h.1 h.2
      exact ⟨w, hw, fun _ _ => ht⟩
    · exact ⟨fun _ => 0, by simp, fun h₁ h₂ => (h ⟨h₁,h₂⟩).elim⟩
  choose w hw hrep using chooser
  let t := ε / 8
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨j,hj,hr⟩ := removal_abs (majorant selberg_input) t ht
  have hm := signed_relative w hw hAP hII hs hG hj ht
  obtain ⟨_, _, hden⟩ := hG
  have h : ∀ᶠ N : ℕ in atTop, Dyadic N →
      0 < H N ∧ target N ≤ ε * (((N : ℝ)/4) * H N) := by
    filter_upwards [hm, hden t ht, hs, hr] with N hmN hG' hS hR
    intro hd
    obtain ⟨hg,_,hgh,_,_⟩ := hG' hd
    obtain ⟨hf,_,_,heq,_⟩ := hS hd
    have hm' := loss hd hf heq (hR hd) (w N) (hw N)
    refine ⟨hg.trans_le hgh, ?_⟩
    rw [hrep N hd hf]
    calc
      _ ≤ (N : ℝ) * (t * G N + t * G N) :=
        mul_le_mul_of_nonneg_left (hm'.trans
          (add_le_add ((le_abs_self _).trans (hmN hd)) le_rfl)) (Nat.cast_nonneg _)
      _ = ε * (((N : ℝ)/4) * G N) := by unfold t; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgh (by positivity)) he.le
  obtain ⟨K, _, hK⟩ := dyadic_eventually h
  exact ⟨max 34 K, le_max_left _ _, fun k hk => hK k ((le_max_right _ _).trans hk)⟩

end
end TriangleDensity.Thin.EB1

theorem Conjectures.TriangleLogSaving.Eb01 : (open scoped Classical in
letI _dec : (p : Prop) → Decidable p := Classical.propDecidable
∀ ε : ℝ, 0 < ε →
∃ K : ℕ, 34 ≤ K ∧ ∀ k : ℕ, K ≤ k →
let X : ℕ := 2^k
let W := (X : ℝ)/4
let P := fun b : ℕ => (Finset.Icc 2 X).filter fun p =>
  Nat.Prime p ∧ X^b < p^100 ∧ p^100 ≤ 2^100 * X^b
let a := fun p : ℕ => (1 : ℝ) / ((p : ℝ)-1)
let h := fun b : ℕ => ∑ p ∈ P b, a p
let H := h 17 * h 20 * h 23
let J := fun d : ℕ => (Finset.Icc 1 X).filter fun t => 3*X ≤ 8*(d*t) ∧ 8*(d*t) ≤ 5*X
let w := fun n : ℕ => if Nat.Prime n then Real.log (n : ℝ) else 0
let total := fun g : ℕ → ℕ → ℕ → ℝ => ∑ p ∈ P 17, ∑ q ∈ P 20, ∑ r ∈ P 23, g p q r
let L := fun t : ℕ => (-1:ℝ) ^ t.primeFactorsList.length
let B := fun d : ℕ => ∑ t ∈ J d, L t * w (X-d*t)
0 < H ∧ total (fun p q r => |B (p*q*r)|) ≤ ε*(W*H)) := by
  intro ε he
  obtain ⟨K,hK,h⟩ := TriangleDensity.Thin.EB1.solve TriangleDensity.liouville_progression
    TriangleDensity.bilinear_input (TriangleDensity.Thin.triple_density TriangleDensity.ap_input) ε he
  refine ⟨K,hK,fun k hk => ?_⟩
  have hx := h k hk
  dsimp only [TriangleDensity.Thin.EB1.target, TriangleDensity.Thin.pool,
    TriangleDensity.Thin.H, TriangleDensity.Thin.h, TriangleDensity.SignedSieve.factorSign,
    TriangleDensity.primeLog] at hx
  convert hx using 1 <;> congr!
