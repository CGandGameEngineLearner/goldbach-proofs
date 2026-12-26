import Conjectures.TriangleLogSaving.Dy14.Defs
import Conjectures.TriangleLogSaving.Dy16.SignedSieveBrun

/-!
Pass from a marked multiple to its cofactor. The interval bijection
and the large prime comparison follow Dy14.SieveProduct, using the
reindexing pattern of KcTargetThm12Existence.InteriorReindex, based on
zicanc, KcTargetThm12Asymptotic, Apache-2.0.
-/

namespace TriangleDensity

open Finset Filter KcSieveParameters KcSieveInterior

namespace SignedSieve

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

private theorem sign_mul {p t : ℕ} (hp : p.Prime) (ht : 0 < t) :
    factorSign (p * t) = -factorSign t := by
  have heq := (Nat.perm_primeFactorsList_mul hp.ne_zero ht.ne').length_eq
  rw [Nat.primeFactorsList_prime hp, List.length_append] at heq
  change (p * t).primeFactorsList.length = 1 + t.primeFactorsList.length at heq
  unfold factorSign
  rw [heq, pow_add, pow_one, neg_one_mul]

private theorem marked_eq {N a h l r p : ℕ} (hp : p.Prime) (hl : 1 ≤ l) :
    localSum N a h l r (fun n => if p ∣ n then factorSign n else 0) =
      -localSum N (a * p) h ((l - 1) / p + 1) (r / p) factorSign := by
  let F := fun n : ℕ => if h ∣ N - a * n ∧
    (∀ q ∈ (N - a * n).primeFactors, zz zeta N < (q : ℝ)) then factorSign n else 0
  calc
    _ = ∑ n ∈ (Icc l r).filter (fun n => p ∣ n), F n := by
      rw [localSum, sum_filter]
      refine sum_congr rfl fun n _ => ?_
      dsimp only [F]
      split_ifs <;> rfl
    _ = _ := by
      rw [sum_multiples hp.pos hl F, localSum, ← Finset.sum_neg_distrib]
      refine sum_congr rfl fun t ht => ?_
      have ht0 : 0 < t := (Nat.succ_pos _).trans_le (mem_Icc.mp ht).1
      dsimp only [F]
      rw [sign_mul hp ht0, Nat.mul_assoc]
      split <;> simp

private theorem large_prime {s : ℝ} {N p : ℕ} (hs' : s ≤ 1 / 4000)
    (hN : 1 ≤ (N : ℝ)) (hNp : N < p ^ 2) : (N : ℝ) ^ (2 * s) < p := by
  have hN0 := zero_lt_one.trans_le hN
  have hNp' : (N : ℝ) < (p : ℝ) ^ 2 := by exact_mod_cast hNp
  by_contra! hle
  have hsq := pow_le_pow_left₀ (Nat.cast_nonneg p) hle 2
  rw [sq ((N : ℝ) ^ (2 * s)), ← Real.rpow_add hN0] at hsq
  exact (not_le.mpr hNp') (hsq.trans
    ((Real.rpow_le_rpow_of_exponent_le hN (by linarith : 2 * s + 2 * s ≤ 1)).trans_eq
      (Real.rpow_one _)))

/-- The factor Y raised to one tenth pays for the sieve and the modulus.
Here Y will be the real quotient N divided by the marked prime. -/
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

private theorem one_prime {C s : ℝ} {N a h l r p : ℕ} (hC : 0 < C) (hAP : APBound C)
    (hs : 0 < s) (hs' : s ≤ 1 / 4000) (E : Estimates zeta s 13 N)
    (hlarge : 1 + 4 * C ≤ (N : ℝ) ^ s) (hD : Dyadic N)
    (ha : 1 ≤ a) (haN : a.Coprime N) (hap : ∀ q ∈ a.primeFactors, (q : ℝ) ≤ zz zeta N)
    (hh : 1 ≤ h) (hhs : (h : ℝ) ≤ (N : ℝ) ^ (2 * s)) (hhN : h.Coprime N)
    (hhp : ∀ q ∈ h.primeFactors, zz zeta N < (q : ℝ))
    (hl : 1 ≤ l) (har : a * r < N) (hp : p.Prime) (hNp : N < p ^ 2)
    (hpN : (p : ℝ) ≤ (N : ℝ) ^ (1 - 1000 * s)) :
    |localSum N a h l r (fun n => if p ∣ n then factorSign n else 0)| ≤
      ((N : ℝ) / ((a : ℝ) * h * lg N ^ 12) + (N : ℝ) ^ (1 - 5 * s)) / p := by
  rw [marked_eq hp hl, abs_neg]
  by_cases hnonempty : (l - 1) / p + 1 ≤ r / p
  · have hN1 : (1 : ℝ) ≤ N := by
      exact_mod_cast (show 1 ≤ N by have := E.large; omega)
    have hps := large_prime hs' hN1 hNp
    have hph : p.Coprime h := by
      apply hp.coprime_iff_not_dvd.mpr
      intro hd
      exact (not_le.mpr (hhs.trans_lt hps)) (Nat.cast_le.mpr (Nat.le_of_dvd hh hd))
    have hpNc : p.Coprime N := by
      apply hp.coprime_iff_not_dvd.mpr
      intro hd
      obtain ⟨hz2, hzsmall⟩ := sieve_product_cutoff E
      have hzp : zz zeta N < (p : ℝ) := (hzsmall.trans
        (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith : s ≤ 2 * s))).trans_lt hps
      rw [sieve_product_dyadic_factor hD hp hd, Nat.cast_ofNat] at hzp
      exact (not_lt.mpr hz2) hzp
    have hah := sieveM_coprime_smooth_rough ha hh hap hhp
    have hapr : a * p * (r / p) < N := by
      rw [Nat.mul_assoc]
      exact (Nat.mul_le_mul_left a (Nat.mul_div_le r p)).trans_lt har
    have hbound := interval hC hAP E hD (Nat.mul_pos ha hp.pos) (haN.mul_left hpNc)
      (hah.mul_left hph) hh hhs hhN hhp (Nat.succ_pos ((l - 1) / p)) hnonempty hapr
    have hr := (Nat.le_mul_of_pos_left r ha).trans har.le
    rw [add_div]
    refine hbound.trans (add_le_add (le_of_eq ?_) (cost_quotient hC hs hN1 hlarge hr hp.pos hpN))
    rw [Nat.cast_mul, div_div]
    congr 1
    ring
  · rw [localSum, Finset.Icc_eq_empty_of_lt (lt_of_not_ge hnonempty), sum_empty, abs_zero]
    positivity

private theorem expand_score {N a h l r : ℕ} (P : Finset ℕ) (w : ℕ → ℝ)
    (ha : 1 ≤ a) (hl : 1 ≤ l) (har : a * r < N) :
    localSum N a h l r (signedScore N P w) =
      ∑ p ∈ P, w p * localSum N a h l r (fun n => if p ∣ n then factorSign n else 0) := by
  unfold localSum
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun n hn => ?_
  obtain ⟨hln, hnr⟩ := mem_Icc.mp hn
  have hnN : n ≤ N := hnr.trans ((Nat.le_mul_of_pos_left r ha).trans har.le)
  by_cases hok : h ∣ N - a * n ∧ ∀ q ∈ (N - a * n).primeFactors, zz zeta N < (q : ℝ)
  · rw [ite_eq_left hok, signedScore, ite_eq_left ⟨hl.trans hln, hnN⟩, score, Finset.mul_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [ite_eq_left hok]
    by_cases hd : p ∣ n <;> simp [hd, factorSign, mul_comm]
  · simp only [ite_eq_right hok, mul_zero, Finset.sum_const_zero]

end SignedSieve

open SignedSieve

theorem local_signed
    (hAP : ∃ C : ℝ, 0 < C ∧
    ∀ q b l r : ℕ, 1 ≤ q → b.Coprime q → 1 ≤ l → l ≤ r →
    |∑ n ∈ (Finset.Icc l r).filter (fun n => n ≡ b [MOD q]),
      (-1 : ℝ) ^ n.primeFactorsList.length| ≤ C * (q : ℝ) ^ (2 : ℕ) * (r : ℝ) ^ (9 / 10 : ℝ))
    {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1 / 4000) :
  ∀ᶠ N : ℕ in Filter.atTop, Dyadic N → ∀ (P : Finset ℕ) (w : ℕ → ℝ),
    PrimeBand s N P → (∀ p ∈ P, 0 ≤ w p ∧ w p ≤ 1) → mass P w ≤ 1 →
    LocalControl s N (signedScore N P w) := by
  obtain ⟨C, hC, hbound⟩ := hAP
  have hapC : APBound C := hbound
  have hz0 : 0 < zeta := by norm_num [zeta]
  have hz1 : zeta < 1 := by norm_num [zeta]
  have hpow : Tendsto (fun N : ℕ => (N : ℝ) ^ s) atTop atTop :=
    (tendsto_rpow_atTop hs).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_estimates hz0 hz1 hs 13, hpow.eventually_ge_atTop (1 + 4 * C)]
    with N E hlarge
  intro hD P w hP hw hm a h l r ha _ haN hap hh hhs hhN hhp hl _ har
  let B := (N : ℝ) / ((a : ℝ) * h * lg N ^ 12) + (N : ℝ) ^ (1 - 5 * s)
  let f := fun p n : ℕ => if p ∣ n then factorSign n else 0
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hpoint : ∀ p ∈ P, |w p * localSum N a h l r (f p)| ≤ w p / (p : ℝ) * B := by
    intro p hp
    obtain ⟨hprime, hNp, hpN⟩ := hP p hp
    have hw0 := (hw p hp).1
    have hsingle : |localSum N a h l r (f p)| ≤ B / p :=
      one_prime hC hapC hs hs' E hlarge hD ha haN hap hh hhs hhN hhp hl har hprime hNp hpN
    rw [abs_mul, abs_of_nonneg hw0]
    exact (mul_le_mul_of_nonneg_left hsingle hw0).trans_eq (by ring)
  rw [expand_score P w ha hl har]
  calc
    _ ≤ ∑ p ∈ P, |w p * localSum N a h l r (f p)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ P, w p / (p : ℝ) * B := Finset.sum_le_sum hpoint
    _ = mass P w * B := by rw [mass, Finset.sum_mul]
    _ ≤ _ := mul_le_of_le_one_left hB hm

end TriangleDensity
