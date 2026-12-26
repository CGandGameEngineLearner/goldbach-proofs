import Conjectures.TriangleLogSaving.Dy14.Defs
import Conjectures.TriangleLogSaving.Dy14.SieveProductPure

/-!
We use the pure Brun sieve with the two nonnegative weights one plus
and one minus the sign. The mean terms cancel upon subtraction.
The odd residue is imposed before applying the sieve.

The congruence and density arguments adapt KcTargetThm12Existence
modules InteriorArithmetic, InteriorPure and InteriorBrun, based on
zicanc, KcTargetThm12Asymptotic at d0eb482f7, Apache-2.0.
The interval arguments follow Dy14.SieveProductPure.
-/

namespace TriangleDensity
namespace SignedSieve

open Finset KcSieveParameters KcSieveInterior

noncomputable def factorSign (n : ℕ) : ℝ := (-1 : ℝ) ^ n.primeFactorsList.length

def APBound (C : ℝ) : Prop :=
  ∀ q b l r : ℕ, 1 ≤ q → b.Coprime q → 1 ≤ l → l ≤ r →
    |∑ n ∈ (Icc l r).filter (fun n => n ≡ b [MOD q]), factorSign n| ≤
      C * (q : ℝ) ^ (2 : ℕ) * (r : ℝ) ^ (9 / 10 : ℝ)

private def baseSet (N a h l r : ℕ) : Finset ℕ :=
  (Icc l r).filter (fun n => n ≡ 1 [MOD 2] ∧ h ∣ N - a * n)

private noncomputable def obstacles (N a n : ℕ) : Finset ℕ :=
  (PA zeta N a).filter (fun q => q ∣ N - a * n)

private theorem two_dvd {N : ℕ} (hD : Dyadic N) : 2 ∣ N := by
  obtain ⟨k, hk, rfl⟩ := hD
  cases k with
  | zero => omega
  | succ k => rw [pow_succ]; exact Nat.dvd_mul_left _ _

private theorem odd_iff (n : ℕ) : n ≡ 1 [MOD 2] ↔ ¬ 2 ∣ n := by
  have hmod : Nat.mod n 2 = 0 ∨ Nat.mod n 2 = 1 := Nat.mod_two_eq_zero_or_one n
  rw [Nat.dvd_iff_mod_eq_zero]
  change Nat.mod n 2 = Nat.mod 1 2 ↔ ¬ Nat.mod n 2 = 0
  rw [show Nat.mod 1 2 = 1 by decide]
  omega

private theorem local_eq_sift {N a h l r : ℕ} (hD : Dyadic N) (hz : 2 ≤ zz zeta N)
    (haN : a.Coprime N) (har : a * r < N) :
    localSum N a h l r factorSign =
      ∑ n ∈ (baseSet N a h l r).filter (fun n => obstacles N a n = ∅), factorSign n := by
  unfold localSum baseSet obstacles
  rw [← sum_filter, filter_filter]
  refine sum_congr (filter_congr ?_) (fun _ _ => rfl)
  intro n hn
  have han := (Nat.mul_le_mul_left a (mem_Icc.mp hn).2).trans_lt har
  have hM : N - a * n ≠ 0 := by omega
  rw [filter_eq_empty_iff, odd_iff]
  constructor
  · rintro ⟨hd, hr⟩
    refine ⟨⟨?_, hd⟩, ?_⟩
    · intro h2
      have h2M := Nat.dvd_sub (two_dvd hD) (h2.mul_left a)
      have hbig := hr 2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2M, hM⟩)
      rw [Nat.cast_ofNat] at hbig
      exact (not_lt.mpr hz) hbig
    · intro q hq hqM
      obtain ⟨hprime, -, -, hsmall⟩ := sieveM_mem_PA hq
      exact (not_lt.mpr hsmall) (hr q (Nat.mem_primeFactors.mpr ⟨hprime, hqM, hM⟩))
  · rintro ⟨⟨hodd, hd⟩, hPA⟩
    have hnN : n.Coprime N := by
      apply Nat.coprime_of_dvd
      intro q hq hqn hqN
      rw [sieve_product_dyadic_factor hD hq hqN] at hqn
      exact hodd hqn
    refine ⟨hd, fun q hq => ?_⟩
    obtain ⟨hprime, hqM, -⟩ := Nat.mem_primeFactors.mp hq
    have hqN : ¬ q ∣ N := by
      intro hdiv
      have hdvd : q ∣ (N - a * n) + a * n := by
        rw [Nat.sub_add_cancel han.le]
        exact hdiv
      exact Nat.not_coprime_of_dvd_of_dvd hprime.one_lt
        ((Nat.dvd_add_right hqM).mp hdvd) hdiv (haN.mul_left hnN)
    have hqa : ¬ q ∣ a := by
      intro hdiv
      apply hqN
      exact (Nat.sub_add_cancel han.le) ▸ hqM.add (hdiv.mul_right n)
    by_contra! hsmall
    have hmem : q ∈ PA zeta N a :=
      sieveP_mem_PA.mpr ⟨Nat.le_floor hsmall, hprime, hqa, hqN⟩
    exact hPA hmem hqM

private theorem coprime_of_congr {b c m : ℕ} (hbc : b ≡ c [MOD m]) (hc : c.Coprime m) :
    b.Coprime m := by
  apply Nat.coprime_of_dvd
  intro d hd hdb hdm
  have hcd : c ≡ 0 [MOD d] := (hbc.of_dvd hdm).symm.trans (Nat.modEq_zero_iff_dvd.mpr hdb)
  exact Nat.not_coprime_of_dvd_of_dvd hd.one_lt (Nat.modEq_zero_iff_dvd.mp hcd) hdm hc

/-- The odd points satisfying all selected divisibility conditions make up
one reduced residue class, including when the selected set is empty. -/
private theorem level_class {N a h l r : ℕ} (hD : Dyadic N)
    (hah : a.Coprime h) (hh : 1 ≤ h) (hhN : h.Coprime N)
    (hhp : ∀ q ∈ h.primeFactors, zz zeta N < (q : ℝ)) (har : a * r < N)
    {T : Finset ℕ} (hT : T ⊆ PA zeta N a) :
    0 < 2 * (h * ∏ q ∈ T, q) ∧ ∃ b : ℕ, b.Coprime (2 * (h * ∏ q ∈ T, q)) ∧
      (baseSet N a h l r).filter (fun n => T ⊆ obstacles N a n) =
        (Icc l r).filter (fun n => n ≡ b [MOD 2 * (h * ∏ q ∈ T, q)]) := by
  let M := h * ∏ q ∈ T, q
  have hpr : ∀ q ∈ T, Nat.Prime q := fun q hq => (sieveM_mem_PA (hT hq)).1
  have hM : 0 < M := Nat.mul_pos hh (Finset.prod_pos fun q hq => (hpr q hq).pos)
  have hhe : h.Coprime (∏ q ∈ T, q) := Nat.Coprime.prod_right
    (fun _ hq => sieveM_coprime_rough_PA hh hhp (hT hq))
  have haM : a.Coprime M := hah.mul_right (Nat.Coprime.prod_right fun q hq =>
    ((hpr q hq).coprime_iff_not_dvd.mpr (sieveM_mem_PA (hT hq)).2.1).symm)
  have hNM : N.Coprime M := hhN.symm.mul_right (Nat.Coprime.prod_right fun q hq =>
    ((hpr q hq).coprime_iff_not_dvd.mpr (sieveM_mem_PA (hT hq)).2.2.1).symm)
  obtain ⟨c, hc, hclass⟩ := sieveP_class N a M hM haM hNM
  have h2M : Nat.Coprime 2 M := Nat.Coprime.coprime_dvd_left (two_dvd hD) hNM
  obtain ⟨b, hb1, hbc⟩ : ∃ b : ℕ, b ≡ 1 [MOD 2] ∧ b ≡ c [MOD M] :=
    ⟨(Nat.chineseRemainder h2M 1 c : ℕ), (Nat.chineseRemainder h2M 1 c).prop⟩
  have hb : b.Coprime (2 * M) := (coprime_of_congr hb1 (Nat.coprime_one_left 2)).mul_right
    (coprime_of_congr hbc hc)
  refine ⟨Nat.mul_pos (by decide : 0 < 2) hM, b, hb, ?_⟩
  unfold baseSet obstacles
  rw [filter_filter]
  refine filter_congr fun n hn => ?_
  have hcond : T ⊆ (PA zeta N a).filter (fun q => q ∣ N - a * n) ↔
      ∀ q ∈ T, q ∣ N - a * n :=
    ⟨fun hsub _ hq => (mem_filter.mp (hsub hq)).2,
      fun hd _ hq => mem_filter.mpr ⟨hT hq, hd _ hq⟩⟩
  have hd : (h ∣ N - a * n ∧ ∀ q ∈ T, q ∣ N - a * n) ↔ M ∣ N - a * n := by
    constructor
    · rintro ⟨h1, h2⟩
      exact hhe.mul_dvd_of_dvd_of_dvd h1 ((sieveM_prod_dvd_iff T hpr _).mpr h2)
    · intro h1
      exact ⟨(Nat.dvd_mul_right _ _).trans h1,
        (sieveM_prod_dvd_iff T hpr _).mp ((Nat.dvd_mul_left _ _).trans h1)⟩
  have hm : M ∣ N - a * n ↔ n ≡ c [MOD M] :=
    hclass n ((Nat.mul_le_mul_left a (mem_Icc.mp hn).2).trans har.le)
  rw [hcond, and_assoc, hd, hm, ← Nat.modEq_and_modEq_iff_modEq_mul h2M]
  exact ⟨fun h => ⟨h.1.trans hb1.symm, h.2.trans hbc.symm⟩,
    fun h => ⟨h.1.trans hb1, h.2.trans hbc⟩⟩

private theorem modulus_bound {N a h : ℕ} {s : ℝ} (E : Estimates zeta s 13 N)
    (hhs : (h : ℝ) ≤ (N : ℝ) ^ (2 * s)) {T : Finset ℕ} (hT : T ⊆ PA zeta N a)
    (hcard : T.card ≤ rank zeta (lg N) + 1) :
    ((2 * (h * ∏ q ∈ T, q) : ℕ) : ℝ) ≤ 2 * (N : ℝ) ^ (3 * s) := by
  have hz1 : 1 ≤ zz zeta N := le_trans (by norm_num) (sieve_product_cutoff E).1
  have hp : ∏ q ∈ T, (q : ℝ) ≤ (N : ℝ) ^ s := by
    calc
      _ ≤ ∏ _q ∈ T, zz zeta N := prod_le_prod₀ (fun q _ => Nat.cast_nonneg q)
        (fun _ hq => (sieveM_mem_PA (hT hq)).2.2.2)
      _ = zz zeta N ^ T.card := prod_const _
      _ ≤ zz zeta N ^ (rank zeta (lg N) + 1) := pow_le_pow_right₀ hz1 hcard
      _ ≤ _ := E.subset_cost_of_le (zero_le_one.trans hz1)
        (by unfold zz; linarith [E.log_large])
  have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr (by have := E.large; omega)
  push_cast
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  calc
    _ ≤ (N : ℝ) ^ (2 * s) * (N : ℝ) ^ s :=
      mul_le_mul hhs hp (prod_nonneg fun q _ => Nat.cast_nonneg _) (by positivity)
    _ = _ := by rw [← Real.rpow_add hN, show 2 * s + s = 3 * s by ring]

noncomputable def levelCost (C s : ℝ) (N r : ℕ) : ℝ :=
  1 + C * (2 * (N : ℝ) ^ (3 * s)) ^ (2 : ℕ) * (r : ℝ) ^ (9 / 10 : ℝ)

private theorem signed_level {C s : ℝ} {N a h l r : ℕ} (hC : 0 < C) (hAP : APBound C)
    (E : Estimates zeta s 13 N) (hD : Dyadic N) (hah : a.Coprime h)
    (hh : 1 ≤ h) (hhs : (h : ℝ) ≤ (N : ℝ) ^ (2 * s)) (hhN : h.Coprime N)
    (hhp : ∀ q ∈ h.primeFactors, zz zeta N < (q : ℝ))
    (hl : 1 ≤ l) (hlr : l ≤ r) (har : a * r < N)
    (c : ℝ) (hc : |c| = 1) (T : Finset ℕ) (hT : T ⊆ PA zeta N a)
    (ht : T.card ≤ rank zeta (lg N) + 1) :
    |(∑ n ∈ (baseSet N a h l r).filter (fun n => T ⊆ obstacles N a n), (1 + c * factorSign n)) -
        ((r + 1 - l : ℕ) : ℝ) / (2 * (h : ℝ)) * ∏ q ∈ T, 1 / (q : ℝ)| ≤
      levelCost C s N r := by
  let Q := 2 * (h * ∏ q ∈ T, q)
  obtain ⟨hQ, b, hb, hset⟩ := level_class (l := l) hD hah hh hhN hhp har hT
  have hcount : |(((Icc l r).filter (fun n => n ≡ b [MOD Q])).card : ℝ) -
      ((r + 1 - l : ℕ) : ℝ) / (Q : ℝ)| ≤ 1 :=
    sieveM_count_class Q b l r hQ (by omega)
  have hmain : ((r + 1 - l : ℕ) : ℝ) / (2 * (h : ℝ)) * ∏ q ∈ T, 1 / (q : ℝ) =
      ((r + 1 - l : ℕ) : ℝ) / (Q : ℝ) := by
    rw [Finset.prod_div_distrib, Finset.prod_const_one, div_mul_div_comm, mul_one]
    unfold Q
    push_cast
    congr 1
    ring
  have hbound : (Q : ℝ) ≤ 2 * (N : ℝ) ^ (3 * s) := modulus_bound E hhs hT ht
  rw [hset, hmain, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one, add_sub_right_comm]
  unfold levelCost
  refine (abs_add_le _ _).trans (add_le_add hcount ?_)
  rw [abs_mul, hc, one_mul]
  refine (hAP Q b l r hQ hb hl hlr).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg Q) hbound 2) hC.le)
    (by positivity)

/-- The two estimates have the same main term, regardless of the density. -/
private theorem cancel_mean {u v m B : ℝ}
    (h : ∀ c : ℝ, |c| = 1 → |u + c * v - m| ≤ B) : |v| ≤ B := by
  obtain ⟨hp, hp'⟩ := abs_le.mp (h 1 abs_one)
  obtain ⟨hm, hm'⟩ := abs_le.mp (h (-1) (by norm_num))
  rw [abs_le]
  constructor <;> linarith only [hp, hp', hm, hm']

private theorem tail_bound {N a h l r : ℕ} {s : ℝ} (E : Estimates zeta s 13 N)
    (ha : 1 ≤ a) (hh : 1 ≤ h) (hl : 1 ≤ l) (har : a * r < N) :
    3 * (((r + 1 - l : ℕ) : ℝ) / (2 * (h : ℝ))) *
      (depth zeta (lg N) ^ (rank zeta (lg N) + 1) /
        ((rank zeta (lg N) + 1).factorial : ℝ)) ≤
      (N : ℝ) / ((a : ℝ) * h * lg N ^ 12) := by
  have ha0 : 0 < (a : ℝ) := Nat.cast_pos.mpr ha
  have hh0 : 0 < (h : ℝ) := Nat.cast_pos.mpr hh
  have hL : 1 ≤ lg N := E.log_large
  have hlen : ((r + 1 - l : ℕ) : ℝ) ≤ (N : ℝ) / a := by
    apply (le_div_iff₀ ha0).mpr
    have hmul : (r + 1 - l) * a ≤ N := by
      rw [Nat.mul_comm]
      exact (Nat.mul_le_mul_left a (show r + 1 - l ≤ r by omega)).trans har.le
    exact_mod_cast hmul
  have hX : ((r + 1 - l : ℕ) : ℝ) / (2 * (h : ℝ)) ≤ (N : ℝ) / a / h :=
    (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hh0 (by linarith : (h : ℝ) ≤ 2 * h)).trans
      (div_le_div_of_nonneg_right hlen hh0.le)
  have htail : 3 * (depth zeta (lg N) ^ (rank zeta (lg N) + 1) /
      ((rank zeta (lg N) + 1).factorial : ℝ)) ≤ (lg N ^ 12)⁻¹ := by
    refine (E.factorial_tail.trans E.logarithmic_tail).trans ?_
    refine (Real.rpow_le_rpow_of_exponent_le hL (by norm_num : -(13 : ℝ) ≤ -12)).trans_eq ?_
    rw [Real.rpow_neg (zero_le_one.trans hL)]
    congr 1
    exact_mod_cast Real.rpow_natCast (lg N) 12
  have hG0 : 0 ≤ depth zeta (lg N) := Real.rpow_nonneg (zero_le_one.trans hL) _
  rw [mul_assoc, mul_left_comm (3 : ℝ)]
  calc
    _ ≤ (N : ℝ) / a / h * (lg N ^ 12)⁻¹ :=
      mul_le_mul hX htail (by positivity) (by positivity)
    _ = _ := by rw [div_div, ← div_eq_mul_inv, div_div]

/-- An interval estimate uniform in the multiplier. The progression input
is used only for the signed part of each nonnegative weight. -/
theorem interval {C s : ℝ} {N a h l r : ℕ} (hC : 0 < C) (hAP : APBound C)
    (E : Estimates zeta s 13 N) (hD : Dyadic N) (ha : 1 ≤ a)
    (haN : a.Coprime N) (hah : a.Coprime h)
    (hh : 1 ≤ h) (hhs : (h : ℝ) ≤ (N : ℝ) ^ (2 * s)) (hhN : h.Coprime N)
    (hhp : ∀ q ∈ h.primeFactors, zz zeta N < (q : ℝ))
    (hl : 1 ≤ l) (hlr : l ≤ r) (har : a * r < N) :
    |localSum N a h l r factorSign| ≤
      (N : ℝ) / ((a : ℝ) * h * lg N ^ 12) + levelCost C s N r * (N : ℝ) ^ s := by
  let R := rank zeta (lg N)
  let G := depth zeta (lg N)
  let X := ((r + 1 - l : ℕ) : ℝ) / (2 * (h : ℝ))
  let P := PA zeta N a
  let Ω := baseSet N a h l r
  let D := obstacles N a
  let W := Ω.filter (fun n => D n = ∅)
  have hG : ∑ q ∈ P, (1 : ℝ) / q ≤ G := by
    apply E.pure_density
    intro q hq
    obtain ⟨hp, -, -, hle⟩ := sieveM_mem_PA hq
    exact ⟨hp, by exact_mod_cast hle.trans E.cutoff_le_N⟩
  have hR : 2 * G ≤ (R : ℝ) + 2 := by
    have hG0 : 0 ≤ G := Real.rpow_nonneg (zero_le_one.trans E.log_large) _
    have h := E.rank_lower
    change 16 * G ≤ (R : ℝ) at h
    linarith
  have hN : N ≠ 0 := by have := E.large; omega
  have hcard := sieveM_card_P_le N a hN (ζ := zeta)
  have hsub : (P.card : ℝ) ≤ ((PA zeta N a ∪ N.primeFactors).card : ℝ) :=
    Nat.cast_le.mpr (card_le_card subset_union_left)
  have hcost : ((P.card : ℝ) + 1) ^ (R + 1) ≤ (N : ℝ) ^ s :=
    E.subset_cost_of_le (by positivity) (by unfold zz at hcard; linarith)
  have hcost0 : 0 ≤ levelCost C s N r := by unfold levelCost; positivity
  have hsign : ∀ c : ℝ, |c| = 1 →
      |(∑ _n ∈ W, (1 : ℝ)) + c * (∑ n ∈ W, factorSign n) -
          X * ∏ q ∈ P, (1 - 1 / (q : ℝ))| ≤
        3 * X * (G ^ (R + 1) / ((R + 1).factorial : ℝ)) +
          levelCost C s N r * ((P.card : ℝ) + 1) ^ (R + 1) := by
    intro c hc
    have hpos : ∀ n ∈ Ω, 0 ≤ 1 + c * factorSign n := by
      intro n _
      have hunit : |c * factorSign n| = 1 := by
        rw [factorSign, abs_mul, hc, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      linarith [(abs_le.mp hunit.le).1]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact brun_pure Ω (fun n => 1 + c * factorSign n) hpos P D
      (fun _ _ => Finset.filter_subset _ _)
      (fun q => 1 / (q : ℝ)) (fun _ _ => by positivity) X (by dsimp [X]; positivity)
      R (levelCost C s N r) hcost0
      (signed_level hC hAP E hD hah hh hhs hhN hhp hl hlr har c hc) G hG hR
  rw [local_eq_sift hD (sieve_product_cutoff E).1 haN har]
  exact (cancel_mean hsign).trans (add_le_add (tail_bound E ha hh hl har)
    (mul_le_mul_of_nonneg_left hcost hcost0))

end SignedSieve
end TriangleDensity
