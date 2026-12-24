import Mathlib
import Conjectures.Goldbach.LehmerDobrowolskiMahlerMeasure.DobrowolskiTools
import Conjectures.Goldbach.LehmerDobrowolskiMahlerMeasure.DobrowolskiCapelli
import Conjectures.Goldbach.LehmerDobrowolskiMahlerMeasure.DobrowolskiMain
import Conjectures.CenterManuscripts.UnitReducedCoordinates.MahlerLowerBound
import Conjectures.CenterManuscripts.UnitReducedCoordinates.MahlerCS
import Conjectures.CenterManuscripts.UnitReducedCoordinates.MahlerDeg6

namespace UnitReducedCoordinates

open LehmerDobrowolski NumberField

/-! ### Bucketed `log p` lower bounds (`b = 10`, instant `norm_num`) -/

def bucketLb10 (p : ℕ) : ℕ :=
  if 401 ≤ p then 59 else if 307 ≤ p then 57 else if 211 ≤ p then 53
  else if 127 ≤ p then 48 else if 83 ≤ p then 44 else if 47 ≤ p then 38
  else if 29 ≤ p then 33 else if 17 ≤ p then 28 else if 11 ≤ p then 23
  else if 7 ≤ p then 19 else if 5 ≤ p then 16 else 10

lemma bucketLb10_le_log (p : ℕ) (hp : 3 ≤ p) :
    (bucketLb10 p : ℝ) / 10 ≤ Real.log (p : ℝ) := by
  have hstep : ∀ (t lb : ℕ), 0 < t → t ≤ p → (2.7182818286 : ℝ) ^ lb ≤ (t : ℝ) ^ 10 →
      (lb : ℝ) / 10 ≤ Real.log (p : ℝ) := fun t lb ht htp hexp =>
    (log_ge_of_exp_pow_le (by exact_mod_cast ht) (by norm_num) hexp).trans
      (Real.log_le_log (by exact_mod_cast ht) (by exact_mod_cast htp))
  unfold bucketLb10
  split_ifs with h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  · exact hstep 401 59 (by norm_num) h1 (by norm_num)
  · exact hstep 307 57 (by norm_num) h2 (by norm_num)
  · exact hstep 211 53 (by norm_num) h3 (by norm_num)
  · exact hstep 127 48 (by norm_num) h4 (by norm_num)
  · exact hstep 83 44 (by norm_num) h5 (by norm_num)
  · exact hstep 47 38 (by norm_num) h6 (by norm_num)
  · exact hstep 29 33 (by norm_num) h7 (by norm_num)
  · exact hstep 17 28 (by norm_num) h8 (by norm_num)
  · exact hstep 11 23 (by norm_num) h9 (by norm_num)
  · exact hstep 7 19 (by norm_num) h10 (by norm_num)
  · exact hstep 5 16 (by norm_num) h11 (by norm_num)
  · exact hstep 3 10 (by norm_num) hp (by norm_num)

lemma sum_log_factorial_ge (k srf : ℕ) (h : (2.7182818286 : ℝ) ^ srf ≤ ((∏ r ∈ Finset.range k, r.factorial : ℕ) : ℝ)) :
    (srf : ℝ) ≤ ∑ r : Fin k, Real.log (r.1.factorial : ℝ) := by
  have h1 : (srf : ℝ) ≤ Real.log ((∏ r ∈ Finset.range k, r.factorial : ℕ) : ℝ) := by
    have := log_ge_of_exp_pow_le (a := srf) (b := 1)
      (x := ((∏ r ∈ Finset.range k, r.factorial : ℕ) : ℝ))
      (by exact_mod_cast Finset.prod_pos fun r _ => Nat.factorial_pos r) (by norm_num) (by simpa using h)
    simpa using this
  refine h1.trans_eq ?_
  rw [Nat.cast_prod, Real.log_prod (fun r _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)),
    ← Fin.sum_univ_eq_sum_range (fun i => Real.log (i.factorial : ℝ)) k]

/-- Reusable certificate runner for `cantor_straus_tight_log_fact`. -/
lemma cs_cert_apply (Q : Polynomial ℤ) (hQmon : Q.Monic) (hQirr : Irreducible Q)
    (hM : 1 < mahler Q) (k : ℕ) (hk : 1 ≤ k) (L : List ℕ)
    (hprime : ∀ p ∈ L, p.Prime) (hge3 : ∀ p ∈ L, 3 ≤ p) (hnodup : L.Nodup)
    (hnodup_t : ∀ p ∈ L, ((powRootsPoly Q p).map (Int.castRingHom ℂ)).roots.Nodup)
    (ln_num ln_den srf : ℕ) (hln_den : 0 < ln_den) (tgt : ℝ)
    (hlogN : Real.log ((Q.natDegree * (k + L.length) : ℕ) : ℝ) ≤ (ln_num : ℝ) / (ln_den : ℝ))
    (hsrf : (2.7182818286 : ℝ) ^ srf ≤ ((∏ r ∈ Finset.range k, r.factorial : ℕ) : ℝ))
    (hnum : ((k + L.length : ℕ) : ℝ) * ((ln_num : ℝ) / (ln_den : ℝ)) +
      2 * ((∑ r ∈ Finset.range k, r : ℕ) * ((ln_num : ℝ) / (ln_den : ℝ)) - (srf : ℝ)) +
      2 * ((k + L.length : ℕ) : ℝ) * ((k + L.sum : ℕ) : ℝ) * tgt ≤
      2 * (k : ℝ) * ((L.map bucketLb10).sum : ℝ) / 10)
    (hd_pos : 0 < Q.natDegree) :
    tgt ≤ Real.log (mahler Q) := by
  let primes : Fin L.length → ℕ := fun t => L.get t
  have hprimes_inj : Function.Injective primes := List.nodup_iff_injective_get.mp hnodup
  have hprimes_prime : ∀ t : Fin L.length, (primes t).Prime := fun t => hprime _ (List.get_mem L t)
  have hcs := cantor_straus_tight_log_fact Q hQmon hQirr hM k L.length hd_pos hk primes
    hprimes_inj hprimes_prime (fun t => hnodup_t _ (List.get_mem L t))
  have hsum_p : ∑ t : Fin L.length, primes t = L.sum := by
    rw [← List.sum_ofFn]; congr 1; exact List.ofFn_get L
  have hsum_lb : ((L.map bucketLb10).sum : ℝ) / 10 ≤ ∑ t : Fin L.length, Real.log (primes t : ℝ) := by
    have hget : ∑ t : Fin L.length, (bucketLb10 (primes t) : ℝ) / 10 =
        ((L.map bucketLb10).sum : ℝ) / 10 := by
      rw [← Finset.sum_div]; congr 1
      rw [← Nat.cast_sum]; congr 1
      rw [← List.sum_ofFn]; congr 1; exact (List.ofFn_get _).symm.trans (by simp [primes])
    rw [← hget]
    exact Finset.sum_le_sum fun t _ => bucketLb10_le_log (primes t) (hge3 _ (List.get_mem L t))
  have hsum_r : ∑ r : Fin k, (r.1 : ℝ) * Real.log ((Q.natDegree * (k + L.length) : ℕ) : ℝ) =
      ((∑ r ∈ Finset.range k, r : ℕ) : ℝ) * Real.log ((Q.natDegree * (k + L.length) : ℕ) : ℝ) := by
    rw [Nat.cast_sum, Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun i => (i : ℝ) * Real.log ((Q.natDegree * (k + L.length) : ℕ) : ℝ)) k]
  have hfac := sum_log_factorial_ge k srf hsrf
  have hr_bd : ∑ r : Fin k, ((r.1 : ℝ) * Real.log ((Q.natDegree * (k + L.length) : ℕ) : ℝ) -
      Real.log (r.1.factorial : ℝ)) ≤
      ((∑ r ∈ Finset.range k, r : ℕ) : ℝ) * ((ln_num : ℝ) / (ln_den : ℝ)) - (srf : ℝ) := by
    rw [Finset.sum_sub_distrib, hsum_r]
    have hsr_nn : (0 : ℝ) ≤ ((∑ r ∈ Finset.range k, r : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left hlogN hsr_nn]
  have hcoeff_pos : (0 : ℝ) < 2 * ((k + L.length : ℕ) : ℝ) * ((k + L.sum : ℕ) : ℝ) := by
    have h1 : (0 : ℝ) < ((k + L.length : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have h2 : (0 : ℝ) < ((k + L.sum : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  rw [hsum_p] at hcs
  by_contra hlt; push Not at hlt
  have h1 : 2 * (k : ℝ) * (((L.map bucketLb10).sum : ℝ) / 10) ≤ 2 * (k : ℝ) * ∑ t : Fin L.length, Real.log (primes t : ℝ) :=
    mul_le_mul_of_nonneg_left hsum_lb (by positivity)
  have h2 : ((k + L.length : ℕ) : ℝ) * Real.log ((Q.natDegree * (k + L.length) : ℕ) : ℝ) ≤
      ((k + L.length : ℕ) : ℝ) * ((ln_num : ℝ) / (ln_den : ℝ)) :=
    mul_le_mul_of_nonneg_left hlogN (Nat.cast_nonneg _)
  have h3 := mul_lt_mul_of_pos_left hlt hcoeff_pos
  linarith

private def primes_d6 : List ℕ := [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61]
private lemma primes_d6_prime : ∀ p ∈ primes_d6, p.Prime := by
  intro p hp; simp only [primes_d6, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
private lemma primes_d6_nodup : primes_d6.Nodup := by
  decide
private lemma primes_d6_len : primes_d6.length = 16 := by decide
private lemma primes_d6_sum : primes_d6.sum = 496 := by decide
private lemma primes_d6_lbsum : (primes_d6.map bucketLb10).sum = 482 := by decide
private def primes_d8 : List ℕ := [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]
private lemma primes_d8_prime : ∀ p ∈ primes_d8, p.Prime := by
  intro p hp; simp only [primes_d8, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
private lemma primes_d8_nodup : primes_d8.Nodup := by
  decide
private lemma primes_d8_len : primes_d8.length = 23 := by decide
private lemma primes_d8_sum : primes_d8.sum = 1055 := by decide
private lemma primes_d8_lbsum : (primes_d8.map bucketLb10).sum = 766 := by decide
private def primes_d10 : List ℕ := [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163]
private lemma primes_d10_prime : ∀ p ∈ primes_d10, p.Prime := by
  intro p hp; simp only [primes_d10, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
private lemma primes_d10_nodup : primes_d10.Nodup := by
  decide
private lemma primes_d10_len : primes_d10.length = 36 := by decide
private lemma primes_d10_sum : primes_d10.sum = 2742 := by decide
private lemma primes_d10_lbsum : (primes_d10.map bucketLb10).sum = 1370 := by decide
private def primes_d199 : List ℕ := [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199]
private lemma primes_d199_prime : ∀ p ∈ primes_d199, p.Prime := by
  intro p hp; simp only [primes_d199, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
private lemma primes_d199_nodup : primes_d199.Nodup := by
  decide
private lemma primes_d199_len : primes_d199.length = 43 := by decide
private lemma primes_d199_sum : primes_d199.sum = 4217 := by decide
private lemma primes_d199_lbsum : (primes_d199.map bucketLb10).sum = 1738 := by decide
private def primes_d2k : List ℕ := [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199]
private lemma primes_d2k_prime : ∀ p ∈ primes_d2k, p.Prime := by
  intro p hp; simp only [primes_d2k, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
private lemma primes_d2k_nodup : primes_d2k.Nodup := by
  decide
private lemma primes_d2k_len : primes_d2k.length = 43 := by decide
private lemma primes_d2k_sum : primes_d2k.sum = 4217 := by decide
private lemma primes_d2k_lbsum : (primes_d2k.map bucketLb10).sum = 1738 := by decide
private def primes_d50k : List ℕ := [11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443]
private lemma primes_d50k_prime : ∀ p ∈ primes_d50k, p.Prime := by
  intro p hp; simp only [primes_d50k, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
private lemma primes_d50k_nodup : primes_d50k.Nodup := by
  decide
private lemma primes_d50k_len : primes_d50k.length = 82 := by decide
private lemma primes_d50k_sum : primes_d50k.sum = 17266 := by decide
private lemma primes_d50k_lbsum : (primes_d50k.map bucketLb10).sum = 3951 := by decide
private def primes_d5m : List ℕ := [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499]
private lemma primes_d5m_prime : ∀ p ∈ primes_d5m, p.Prime := by
  intro p hp; simp only [primes_d5m, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
private lemma primes_d5m_nodup : primes_d5m.Nodup := by
  decide
private lemma primes_d5m_len : primes_d5m.length = 93 := by decide
private lemma primes_d5m_sum : primes_d5m.sum = 21531 := by decide
private lemma primes_d5m_lbsum : (primes_d5m.map bucketLb10).sum = 4517 := by decide
private def primes_de40 : List ℕ := [11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701]
private lemma primes_de40_prime : ∀ p ∈ primes_de40, p.Prime := by
  intro p hp; simp only [primes_de40, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
private lemma primes_de40_nodup : primes_de40.Nodup := by
  decide
private lemma primes_de40_len : primes_de40.length = 122 := by decide
private lemma primes_de40_sum : primes_de40.sum = 40296 := by
  have h1 : (primes_de40.take 41).sum = 4011 := by decide
  have h2 : ((primes_de40.drop 41).take 41).sum = 13255 := by decide
  have h3 : (primes_de40.drop 82).sum = 23030 := by decide
  have hsp : primes_de40 = primes_de40.take 41 ++ ((primes_de40.drop 41).take 41 ++ primes_de40.drop 82) := by
    rw [show (82 : ℕ) = 41 + 41 by norm_num, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
  rw [hsp, List.sum_append, List.sum_append, h1, h2, h3]
private lemma primes_de40_lbsum : (primes_de40.map bucketLb10).sum = 6311 := by
  have h1 : ((primes_de40.take 41).map bucketLb10).sum = 1671 := by decide
  have h2 : (((primes_de40.drop 41).take 41).map bucketLb10).sum = 2280 := by decide
  have h3 : ((primes_de40.drop 82).map bucketLb10).sum = 2360 := by decide
  have hsp : primes_de40 = primes_de40.take 41 ++ ((primes_de40.drop 41).take 41 ++ primes_de40.drop 82) := by
    rw [show (82 : ℕ) = 41 + 41 by norm_num, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
  rw [hsp, List.map_append, List.map_append, List.sum_append, List.sum_append, h1, h2, h3]

/-! ### Elementary Chebyshev lower bound for primes in `(L, 2 * L]` -/

lemma chebyshev_Ioc_two (L : ℕ) (hL : 1000 ≤ L) :
    ((L : ℝ) / 3 * Real.log 4 - Real.log (2 * (L : ℝ) + 1) -
      Real.sqrt (2 * (L : ℝ)) * Real.log (2 * (L : ℝ))) / Real.log (2 * (L : ℝ)) ≤
      (((Finset.Ioc L (2 * L)).filter Nat.Prime).card : ℝ) := by
  set cb := L.centralBinom
  have hcb_pos : 0 < cb := Nat.centralBinom_pos L
  have hlb : 4 ^ L ≤ (2 * L + 1) * cb := Nat.four_pow_le_two_mul_add_one_mul_centralBinom L
  have hcb_fac : cb = ∏ p ∈ cb.primeFactors, p ^ (cb.factorization p) := by
    have h1 := Nat.prod_factorization_pow_eq_self hcb_pos.ne'
    simpa [Finsupp.prod, Nat.support_factorization] using h1.symm
  have hpp_le : ∀ p, p ^ (cb.factorization p) ≤ 2 * L := fun p => by
    simpa [cb, Nat.centralBinom] using Nat.pow_factorization_choose_le (p := p) (n := 2 * L) (k := L) (by omega)
  have hp_le_2L : ∀ p ∈ cb.primeFactors, p ≤ 2 * L := fun p hp => by
    have h1 : 1 ≤ cb.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ (cb.factorization p) := Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos h1
      _ ≤ 2 * L := hpp_le p
  -- Crucial: no prime `p` with `2*L/3 < p ≤ L` divides `C(2L, L)`!
  have hmid_zero : ∀ p : ℕ, p.Prime → 2 * L / 3 < p → p ≤ L → cb.factorization p = 0 := by
    intro p hp hlo hhi
    have hlt2 : 2 * L < p ^ 2 := by
      have h3 : 2 * L < 3 * p := by omega
      have h9 : 9 * (2 * L) < 9 * (p * p) := by nlinarith
      rw [sq]; omega
    have hlog_lt : Nat.log p (L + L) < 2 := by
      rw [← two_mul]; exact Nat.log_lt_of_lt_pow (by omega) hlt2
    rw [show cb = (L + L).choose L by simp [cb, Nat.centralBinom, two_mul],
      Nat.factorization_choose' hp hlog_lt]
    simp only [Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_Ico]
    intro i hi
    have hi1 : i = 1 := by omega
    subst hi1; rw [pow_one]
    have hmod : L % p = L - p := by
      rw [Nat.mod_eq_sub_mod hhi, Nat.mod_eq_of_lt (by omega)]
    omega
  set S := cb.primeFactors
  set sq2L := Nat.sqrt (2 * L)
  set S1 := S.filter (fun p => p ≤ sq2L)
  set S2 := S.filter (fun p => sq2L < p ∧ p ≤ 2 * L / 3)
  set S3 := S.filter (fun p => L < p)
  have hS_eq : S = S1 ∪ (S2 ∪ S3) := by
    ext p; simp only [S1, S2, S3, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hp
      by_cases h1 : p ≤ sq2L
      · exact Or.inl ⟨hp, h1⟩
      · by_cases h2 : p ≤ 2 * L / 3
        · exact Or.inr (Or.inl ⟨hp, by omega, h2⟩)
        · by_cases h3 : L < p
          · exact Or.inr (Or.inr ⟨hp, h3⟩)
          · exfalso
            have h0 := hmid_zero p (Nat.prime_of_mem_primeFactors hp) (by omega) (by omega)
            exact (Finsupp.mem_support_iff.mp hp) h0
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  have hsq_le : sq2L ≤ 2 * L / 3 := by
    have hsq := Nat.sqrt_le (2 * L)
    by_contra hgt
    have h1 : 2 * L / 3 + 1 ≤ sq2L := by omega
    have h2 : 2 * L ≤ 3 * (2 * L / 3) + 2 := by omega
    nlinarith
  have hd1 : Disjoint S1 (S2 ∪ S3) := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    simp only [S1, S2, S3, Finset.mem_union, Finset.mem_filter] at hp1 hp2
    rcases hp2 with ⟨_, hgt, _⟩ | ⟨_, hgt⟩ <;> omega
  have hd2 : Disjoint S2 S3 := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    simp only [S2, S3, Finset.mem_filter] at hp1 hp2; omega
  have hcb_split : cb = (∏ p ∈ S1, p ^ cb.factorization p) *
      ((∏ p ∈ S2, p ^ cb.factorization p) * (∏ p ∈ S3, p ^ cb.factorization p)) := by
    conv_lhs => rw [hcb_fac]; rw [hS_eq, Finset.prod_union hd1, Finset.prod_union hd2]
  have hS1_bound : (∏ p ∈ S1, p ^ cb.factorization p) ≤ (2 * L) ^ sq2L := by
    have hcard : S1.card ≤ sq2L := by
      calc S1.card ≤ (Finset.Icc 1 sq2L).card := Finset.card_le_card fun p hp => by
            simp only [S1, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
            exact ⟨(Nat.prime_of_mem_primeFactors hp.1).pos, hp.2⟩
        _ = sq2L := by simp
    calc _ ≤ ∏ _p ∈ S1, (2 * L) := Finset.prod_le_prod fun p _ => hpp_le p
      _ = (2 * L) ^ S1.card := by simp
      _ ≤ (2 * L) ^ sq2L := Nat.pow_le_pow_right (by omega) hcard
  have hS2_bound : (∏ p ∈ S2, p ^ cb.factorization p) ≤ 4 ^ (2 * L / 3) := by
    have h1 : ∀ p ∈ S2, p ^ cb.factorization p ≤ p := fun p hp => by
      simp only [S2, Finset.mem_filter] at hp
      have hp_sq : 2 * L < p * p := by have := Nat.lt_succ_sqrt (2 * L); nlinarith
      have hv_le1 : cb.factorization p ≤ 1 := by
        by_contra h2; have hpow : p * p ≤ p ^ cb.factorization p := by
          calc p * p = p ^ 2 := by ring
            _ ≤ p ^ cb.factorization p := Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp.1).pos (by omega)
        have := hpp_le p; omega
      exact (Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp.1).pos hv_le1).trans_eq (pow_one p)
    calc _ ≤ ∏ p ∈ S2, p := Finset.prod_le_prod h1
      _ ≤ ∏ p ∈ (Finset.Iic (2 * L / 3)).filter Nat.Prime, p :=
            Finset.prod_le_prod_of_subset_of_one_le
              (fun p hp => by simp only [S2, Finset.mem_filter, Finset.mem_Iic] at hp ⊢; exact ⟨hp.2.2, Nat.prime_of_mem_primeFactors hp.1⟩)
              (fun p hp _ => (Finset.mem_filter.mp hp).2.pos)
      _ = primorial' (2 * L / 3) := rfl
      _ ≤ 4 ^ (2 * L / 3) := primorial'_le_four_pow (2 * L / 3)
  set M := ((Finset.Ioc L (2 * L)).filter Nat.Prime).card
  have hS3_bound : (∏ p ∈ S3, p ^ cb.factorization p) ≤ (2 * L) ^ M := by
    have hcard : S3.card ≤ M := Finset.card_le_card fun p hp => by
      simp only [S3, Finset.mem_filter, Finset.mem_Ioc] at hp ⊢
      exact ⟨⟨hp.2, hp_le_2L p hp.1⟩, Nat.prime_of_mem_primeFactors hp.1⟩
    calc _ ≤ ∏ _p ∈ S3, (2 * L) := Finset.prod_le_prod fun p _ => hpp_le p
      _ = (2 * L) ^ S3.card := by simp
      _ ≤ (2 * L) ^ M := Nat.pow_le_pow_right (by omega) hcard
  have hnat : 4 ^ (L - 2 * L / 3) ≤ (2 * L + 1) * (2 * L) ^ (sq2L + M) := by
    have hcomb : 4 ^ L ≤ 4 ^ (2 * L / 3) * ((2 * L + 1) * (2 * L) ^ (sq2L + M)) := by
      calc 4 ^ L ≤ (2 * L + 1) * cb := hlb
        _ = (2 * L + 1) * ((∏ p ∈ S1, p ^ cb.factorization p) *
            ((∏ p ∈ S2, p ^ cb.factorization p) * (∏ p ∈ S3, p ^ cb.factorization p))) :=
            congrArg ((2 * L + 1) * ·) hcb_split
        _ ≤ (2 * L + 1) * ((2 * L) ^ sq2L * (4 ^ (2 * L / 3) * (2 * L) ^ M)) := by gcongr
        _ = 4 ^ (2 * L / 3) * ((2 * L + 1) * (2 * L) ^ (sq2L + M)) := by rw [pow_add]; ring
    have hsp : 4 ^ L = 4 ^ (2 * L / 3) * 4 ^ (L - 2 * L / 3) := by rw [← pow_add]; congr 1; omega
    rw [hsp] at hcomb
    exact Nat.le_of_mul_le_mul_left hcomb (by positivity)
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hreal : (4 : ℝ) ^ (L - 2 * L / 3) ≤ (2 * (L : ℝ) + 1) * (2 * (L : ℝ)) ^ (sq2L + M) := by
    exact_mod_cast hnat
  have hlog := Real.log_le_log (by positivity) hreal
  rw [Real.log_pow, Real.log_mul (by linarith) (by positivity), Real.log_pow] at hlog
  push_cast at hlog
  have hlog2L_pos : 0 < Real.log (2 * (L : ℝ)) :=
    Real.log_pos (by
      have h1000 : (1000 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
      linarith)
  have hdiv3 : (L : ℝ) / 3 ≤ ((L - 2 * L / 3 : ℕ) : ℝ) := by
    have : L ≤ 3 * (L - 2 * L / 3) := by omega
    have hR : (L : ℝ) ≤ 3 * ((L - 2 * L / 3 : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have hsqR : (sq2L : ℝ) ≤ Real.sqrt (2 * (L : ℝ)) := by
    rw [Real.le_sqrt (Nat.cast_nonneg _) (by positivity)]
    exact_mod_cast Nat.sqrt_le' (2 * L)
  have hlog4_pos : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  rw [div_le_iff₀ hlog2L_pos]
  nlinarith

/-! ### Asymptotic Cantor–Straus bound for `log d ≥ 40` -/

private lemma cheb_s0_le_card (ld lld : ℝ) (hld : 40 ≤ ld) (hlld_eq : lld = Real.log ld)
    (hlld_gt : 3.68 ≤ lld) (h10lld_le : 10 * lld ≤ ld) (hratio_ge100 : (100 : ℝ) ≤ ld ^ 2 / lld ^ 2)
    (L s0 : ℕ) (hL_ge6000 : 6000 ≤ L) (hL_ub : (L : ℝ) ≤ 16 * ld ^ 2 / lld)
    (hL_lb : 15 * ld ^ 2 / lld ≤ (L : ℝ)) (hs0_ub : (s0 : ℝ) ≤ 1.5 * ld ^ 2 / lld ^ 2)
    (hlog2L_pos : 0 < Real.log (2 * (L : ℝ))) (hlog2L_ub : Real.log (2 * (L : ℝ)) ≤ 2.62 * lld) :
    s0 ≤ ((Finset.Ioc L (2 * L)).filter Nat.Prime).card := by
  have hld_pos : 0 < ld := by linarith
  have hlld_pos : 0 < lld := by linarith
  have hL_ge : 1000 ≤ L := by omega
  have hL_R : (6000 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge6000
  have hcheb := chebyshev_Ioc_two L hL_ge
  have hR : (s0 : ℝ) ≤ (((Finset.Ioc L (2 * L)).filter Nat.Prime).card : ℝ) := by
    refine hs0_ub.trans (le_trans ?_ hcheb)
    rw [le_div_iff₀ hlog2L_pos]
    have hlog4_ge : (1.38 : ℝ) ≤ Real.log 4 := by
      have h : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
      linarith [Real.log_two_gt_d9]
    have hlog_p1 : Real.log (2 * (L : ℝ) + 1) ≤ 2 * Real.log (2 * (L : ℝ)) := by
      have h1 : 2 * (L : ℝ) + 1 ≤ (2 * (L : ℝ)) ^ 2 := by nlinarith
      have := Real.log_le_log (by linarith) h1
      rwa [Real.log_pow, show ((2 : ℕ) : ℝ) = 2 by norm_num] at this
    have hsq_ub : Real.sqrt (2 * (L : ℝ)) ≤ 1.07 * ld ^ 2 / lld ^ 2 := by
      rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
      have h2L : 2 * (L : ℝ) ≤ 32 * ld ^ 2 / lld := by
        rw [show 32 * ld ^ 2 / lld = 2 * (16 * ld ^ 2 / lld) by ring]; linarith
      refine h2L.trans ?_
      rw [div_pow, mul_pow, show (1.07 : ℝ) ^ 2 = 1.1449 by norm_num,
        show (ld ^ 2) ^ 2 = ld ^ 4 by ring, show (lld ^ 2) ^ 2 = lld ^ 4 by ring,
        div_le_div_iff₀ hlld_pos (pow_pos hlld_pos 4)]
      have hexp_ge : 32 * lld ^ 3 ≤ 1.1449 * ld ^ 2 := by
        have htay := Real.sum_le_exp_of_nonneg (show 0 ≤ 2 * lld by positivity) 12
        have heq_e : Real.exp (2 * lld) = ld ^ 2 := by
          rw [show 2 * lld = ((2 : ℕ) : ℝ) * Real.log ld by rw [hlld_eq]; push_cast; ring,
            Real.exp_nat_mul, Real.exp_log hld_pos]
        rw [heq_e] at htay
        have hsum_ge : lld ^ 3 * (4 / 3 + 2 / 3 * lld + 4 / 15 * lld ^ 2 + 4 / 45 * lld ^ 3 +
            8 / 315 * lld ^ 4 + 2 / 315 * lld ^ 5 + 4 / 2835 * lld ^ 6 +
            4 / 14175 * lld ^ 7 + 8 / 155925 * lld ^ 8) ≤
            ∑ i ∈ Finset.range 12, (2 * lld) ^ i / i.factorial := by
          norm_num [Finset.sum_range_succ, Nat.factorial]
          have hnn : 0 ≤ 1 + 2 * lld + (2 * lld) ^ 2 / 2 := by positivity
          linarith
        have hp1 : (3.68 : ℝ) ≤ lld := hlld_gt
        have hp2 : (3.68 : ℝ) ^ 2 ≤ lld ^ 2 := pow_le_pow_left₀ (by norm_num) hp1 2
        have hp3 : (3.68 : ℝ) ^ 3 ≤ lld ^ 3 := pow_le_pow_left₀ (by norm_num) hp1 3
        have hp4 : (3.68 : ℝ) ^ 4 ≤ lld ^ 4 := pow_le_pow_left₀ (by norm_num) hp1 4
        have hp5 : (3.68 : ℝ) ^ 5 ≤ lld ^ 5 := pow_le_pow_left₀ (by norm_num) hp1 5
        have hp6 : (3.68 : ℝ) ^ 6 ≤ lld ^ 6 := pow_le_pow_left₀ (by norm_num) hp1 6
        have hp7 : (3.68 : ℝ) ^ 7 ≤ lld ^ 7 := pow_le_pow_left₀ (by norm_num) hp1 7
        have hp8 : (3.68 : ℝ) ^ 8 ≤ lld ^ 8 := pow_le_pow_left₀ (by norm_num) hp1 8
        have hbr : (32 : ℝ) ≤ 1.1449 * (4 / 3 + 2 / 3 * lld + 4 / 15 * lld ^ 2 + 4 / 45 * lld ^ 3 +
            8 / 315 * lld ^ 4 + 2 / 315 * lld ^ 5 + 4 / 2835 * lld ^ 6 +
            4 / 14175 * lld ^ 7 + 8 / 155925 * lld ^ 8) := by linarith
        have hmul := mul_le_mul_of_nonneg_left hbr (pow_pos hlld_pos 3).le
        have hmul2 := mul_le_mul_of_nonneg_left (hsum_ge.trans htay) (by norm_num : (0 : ℝ) ≤ 1.1449)
        linarith
      calc 32 * ld ^ 2 * lld ^ 4 = (32 * lld ^ 3) * (ld ^ 2 * lld) := by ring
        _ ≤ (1.1449 * ld ^ 2) * (ld ^ 2 * lld) := mul_le_mul_of_nonneg_right hexp_ge (by positivity)
        _ = 1.1449 * ld ^ 4 * lld := by ring
    have h2_ub : (2 : ℝ) ≤ 0.02 * ld ^ 2 / lld ^ 2 := by
      rw [show 0.02 * ld ^ 2 / lld ^ 2 = 0.02 * (ld ^ 2 / lld ^ 2) by ring]; linarith
    have hterm1 : 6.9 * ld ^ 2 / lld ≤ (L : ℝ) / 3 * Real.log 4 := by
      have hstep : (15 * ld ^ 2 / lld) / 3 * 1.38 ≤ (L : ℝ) / 3 * Real.log 4 :=
        mul_le_mul (by linarith) hlog4_ge (by norm_num) (by positivity)
      have heq : (15 * ld ^ 2 / lld) / 3 * 1.38 = 6.9 * ld ^ 2 / lld := by ring
      linarith
    have hterm_s0 : (1.5 * ld ^ 2 / lld ^ 2) * Real.log (2 * (L : ℝ)) ≤ 3.93 * ld ^ 2 / lld := by
      calc (1.5 * ld ^ 2 / lld ^ 2) * Real.log (2 * (L : ℝ))
          ≤ (1.5 * ld ^ 2 / lld ^ 2) * (2.62 * lld) := mul_le_mul_of_nonneg_left hlog2L_ub (by positivity)
        _ = 3.93 * ld ^ 2 / lld := by field_simp [hlld_pos.ne']; ring
    have hterm_sq : (Real.sqrt (2 * (L : ℝ)) + 2) * Real.log (2 * (L : ℝ)) ≤ 2.8558 * ld ^ 2 / lld := by
      have hsum_ub : Real.sqrt (2 * (L : ℝ)) + 2 ≤ 1.09 * ld ^ 2 / lld ^ 2 := by
        rw [show 1.09 * ld ^ 2 / lld ^ 2 = 1.07 * ld ^ 2 / lld ^ 2 + 0.02 * ld ^ 2 / lld ^ 2 by ring]; linarith
      calc (Real.sqrt (2 * (L : ℝ)) + 2) * Real.log (2 * (L : ℝ))
          ≤ (1.09 * ld ^ 2 / lld ^ 2) * (2.62 * lld) :=
            mul_le_mul hsum_ub hlog2L_ub hlog2L_pos.le (by positivity)
        _ = 2.8558 * ld ^ 2 / lld := by field_simp [hlld_pos.ne']; ring
    have hpos_q : 0 < ld ^ 2 / lld := by positivity
    have hgap : 3.93 * ld ^ 2 / lld + 2.8558 * ld ^ 2 / lld ≤ 6.9 * ld ^ 2 / lld := by
      rw [show 3.93 * ld ^ 2 / lld + 2.8558 * ld ^ 2 / lld = 6.7858 * (ld ^ 2 / lld) by ring,
        show 6.9 * ld ^ 2 / lld = 6.9 * (ld ^ 2 / lld) by ring]; linarith
    calc (1.5 * ld ^ 2 / lld ^ 2) * Real.log (2 * (L : ℝ))
        ≤ (3.93 * ld ^ 2 / lld + 2.8558 * ld ^ 2 / lld) - (Real.sqrt (2 * (L : ℝ)) + 2) * Real.log (2 * (L : ℝ)) := by
            linarith
      _ ≤ (L : ℝ) / 3 * Real.log 4 - (Real.sqrt (2 * (L : ℝ)) + 2) * Real.log (2 * (L : ℝ)) := by linarith
      _ ≤ (L : ℝ) / 3 * Real.log 4 - Real.log (2 * (L : ℝ) + 1) - Real.sqrt (2 * (L : ℝ)) * Real.log (2 * (L : ℝ)) := by
            linarith
  exact_mod_cast hR

private lemma cantor_straus_final_arith (d k s0 L : ℕ) (hd_pos : 0 < d) (hk_ge1 : 1 ≤ k)
    (primes : Fin s0 → ℕ)
    (ld lld : ℝ) (hld : 40 ≤ ld) (hlld_eq : lld = Real.log ld) (hlld_gt : 3.68 ≤ lld)
    (h10lld_le : 10 * lld ≤ ld) (h2lld_le : 0.7 + 2 * lld ≤ 0.205 * ld)
    (hld_eq : ld = Real.log (d : ℝ))
    (hL_ub : (L : ℝ) ≤ 16 * ld ^ 2 / lld) (hL_R : (6000 : ℝ) ≤ (L : ℝ))
    (hk_ub : (k : ℝ) ≤ 2 * ld / lld) (hk_lb : 1.9 * ld / lld ≤ (k : ℝ))
    (hs0_ub : (s0 : ℝ) ≤ 1.5 * ld ^ 2 / lld ^ 2) (hs0_lb : 1.48 * ld ^ 2 / lld ^ 2 ≤ (s0 : ℝ))
    (hlogL_lb : 1.9 * lld + 1.3 ≤ Real.log (L : ℝ))
    (hsum_p_le : (∑ t : Fin s0, primes t : ℝ) ≤ 2 * (L : ℝ) * (s0 : ℝ))
    (hsum_log_ge : (s0 : ℝ) * Real.log (L : ℝ) ≤ ∑ t : Fin s0, Real.log (primes t : ℝ))
    (hsum_r_le : ∑ r : Fin k, ((r.1 : ℝ) * Real.log ((d * (k + s0) : ℕ) : ℝ) - Real.log (r.1.factorial : ℝ)) ≤
      (k : ℝ) ^ 2 / 2 * Real.log ((d * (k + s0) : ℕ) : ℝ))
    (Q : Polynomial ℤ) (hd_eq : d = Q.natDegree)
    (hcs : 2 * (k : ℝ) * (∑ t : Fin s0, Real.log (primes t : ℝ)) ≤
      ((k + s0 : ℕ) : ℝ) * Real.log ((d * (k + s0) : ℕ) : ℝ) +
      2 * (∑ r : Fin k, ((r.1 : ℝ) * Real.log ((d * (k + s0) : ℕ) : ℝ) - Real.log (r.1.factorial : ℝ))) +
      2 * ((k + s0 : ℕ) : ℝ) * ((k + ∑ t : Fin s0, primes t : ℕ) : ℝ) * Real.log (mahler Q)) :
    1 / (Real.log (3 * (d : ℝ))) ^ 3 ≤ Real.log (mahler Q) := by
  have hld_pos : 0 < ld := by linarith
  have hlld_pos : 0 < lld := by linarith
  set Q0 : ℝ := ld ^ 3 / lld ^ 2
  have hQ0_pos : 0 < Q0 := by positivity
  have hks_ub : (k : ℝ) + (s0 : ℝ) ≤ 1.7 * ld ^ 2 / lld ^ 2 := by
    have hk_s : 2 * ld / lld ≤ 0.2 * ld ^ 2 / lld ^ 2 := by
      rw [div_le_div_iff₀ hlld_pos (pow_pos hlld_pos 2)]
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h10lld_le (show 0 ≤ 0.2 * ld by positivity)) hlld_pos.le
      linarith
    rw [show 1.7 * ld ^ 2 / lld ^ 2 = 0.2 * ld ^ 2 / lld ^ 2 + 1.5 * ld ^ 2 / lld ^ 2 by ring]
    linarith
  have hlogN_ub : Real.log ((d * (k + s0) : ℕ) : ℝ) ≤ 1.205 * ld := by
    have hd_R : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
    have hks_pos : (0 : ℝ) < ((k + s0 : ℕ) : ℝ) := by positivity
    rw [Nat.cast_mul, Real.log_mul hd_R.ne' hks_pos.ne']
    have hks_2 : ((k + s0 : ℕ) : ℝ) ≤ 2 * ld ^ 2 := by
      have h1 : 1.7 * ld ^ 2 / lld ^ 2 ≤ 2 * ld ^ 2 := by
        rw [div_le_iff₀ (pow_pos hlld_pos 2)]
        have hsq : (1 : ℝ) ≤ lld ^ 2 := by nlinarith [hlld_gt]
        have hmul := mul_le_mul_of_nonneg_left hsq (show 0 ≤ 2 * ld ^ 2 by positivity)
        have h17 : 1.7 * ld ^ 2 ≤ 2 * ld ^ 2 := by linarith [show 0 ≤ ld ^ 2 by positivity]
        linarith
      rw [Nat.cast_add]; linarith [hks_ub]
    have hlog2_ub : Real.log 2 ≤ 0.7 := by linarith [Real.log_two_lt_d9]
    have hl_ks : Real.log ((k + s0 : ℕ) : ℝ) ≤ 0.7 + 2 * lld := by
      have hle := Real.log_le_log hks_pos hks_2
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hle
      have h2eq : ((2 : ℕ) : ℝ) = 2 := by norm_num
      rw [h2eq, ← hlld_eq] at hle
      linarith
    rw [← hld_eq]; linarith [h2lld_le]
  have hLHS : 10.68 * Q0 ≤ 2 * (k : ℝ) * (∑ t : Fin s0, Real.log (primes t : ℝ)) := by
    have h1 : 2 * (1.9 * ld / lld) * (1.48 * ld ^ 2 / lld ^ 2) * (1.9 * lld + 1.3) ≤
        2 * (k : ℝ) * ((s0 : ℝ) * Real.log (L : ℝ)) := by
      have ha := mul_le_mul_of_nonneg_left hk_lb (by norm_num : (0 : ℝ) ≤ 2)
      have hb := mul_le_mul hs0_lb hlogL_lb (by positivity) (Nat.cast_nonneg _)
      exact (by ring : 2 * (1.9 * ld / lld) * (1.48 * ld ^ 2 / lld ^ 2) * (1.9 * lld + 1.3) =
        2 * (1.9 * ld / lld) * (1.48 * ld ^ 2 / lld ^ 2 * (1.9 * lld + 1.3))).trans_le
        (mul_le_mul ha hb (by positivity) (by positivity))
    have h2 : 10.68 * Q0 ≤ 2 * (1.9 * ld / lld) * (1.48 * ld ^ 2 / lld ^ 2) * (1.9 * lld + 1.3) := by
      have hsimp : 2 * (1.9 * ld / lld) * (1.48 * ld ^ 2 / lld ^ 2) * (1.9 * lld + 1.3) =
          (5.624 * (1.9 + 1.3 / lld)) * Q0 := by
        have hQ0 : Q0 = ld ^ 3 / lld ^ 2 := rfl
        rw [hQ0]; field_simp [hlld_pos.ne']; ring
      rw [hsimp]
      exact mul_le_mul_of_nonneg_right (by linarith [show 0 ≤ 1.3 / lld by positivity]) hQ0_pos.le
    exact h2.trans (h1.trans (mul_le_mul_of_nonneg_left hsum_log_ge (by positivity)))
  have hlogN_nn : 0 ≤ Real.log ((d * (k + s0) : ℕ) : ℝ) :=
    Real.log_nonneg (by
      have h1 : 1 ≤ d * (k + s0) := Nat.mul_pos hd_pos (by omega)
      exact_mod_cast h1)
  have ht1 : ((k + s0 : ℕ) : ℝ) * Real.log ((d * (k + s0) : ℕ) : ℝ) ≤ 2.05 * Q0 := by
    rw [Nat.cast_add]
    calc ((k : ℝ) + (s0 : ℝ)) * Real.log ((d * (k + s0) : ℕ) : ℝ)
        ≤ (1.7 * ld ^ 2 / lld ^ 2) * (1.205 * ld) := mul_le_mul hks_ub hlogN_ub hlogN_nn (by positivity)
      _ = 2.0485 * Q0 := by have : Q0 = ld ^ 3 / lld ^ 2 := rfl; rw [this]; ring
      _ ≤ 2.05 * Q0 := by linarith
  have ht2 : 2 * (∑ r : Fin k, ((r.1 : ℝ) * Real.log ((d * (k + s0) : ℕ) : ℝ) - Real.log (r.1.factorial : ℝ))) ≤ 4.82 * Q0 := by
    calc _ ≤ 2 * ((k : ℝ) ^ 2 / 2 * Real.log ((d * (k + s0) : ℕ) : ℝ)) := by linarith
      _ = (k : ℝ) ^ 2 * Real.log ((d * (k + s0) : ℕ) : ℝ) := by ring
      _ ≤ (2 * ld / lld) ^ 2 * (1.205 * ld) :=
          mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hk_ub 2) hlogN_ub hlogN_nn (by positivity)
      _ = 4.82 * Q0 := by have : Q0 = ld ^ 3 / lld ^ 2 := rfl; rw [this]; field_simp [hlld_pos.ne']; ring
  have ht3 : 2 * ((k + s0 : ℕ) : ℝ) * ((k + ∑ t : Fin s0, primes t : ℕ) : ℝ) * (1 / ld ^ 3) ≤ 3.34 * Q0 := by
    have hsp_ub : ((k + ∑ t : Fin s0, primes t : ℕ) : ℝ) ≤ 48.8 * ld ^ 4 / lld ^ 3 := by
      rw [Nat.cast_add, Nat.cast_sum]
      have h2Ls : 2 * (L : ℝ) * (s0 : ℝ) ≤ 48 * ld ^ 4 / lld ^ 3 := by
        calc 2 * (L : ℝ) * (s0 : ℝ)
            ≤ 2 * (16 * ld ^ 2 / lld) * (1.5 * ld ^ 2 / lld ^ 2) :=
              mul_le_mul (by linarith) hs0_ub (Nat.cast_nonneg _) (by positivity)
          _ = 48 * ld ^ 4 / lld ^ 3 := by field_simp [hlld_pos.ne']; ring
      have hk_small : (k : ℝ) ≤ 0.8 * ld ^ 4 / lld ^ 3 := by
        have hstep : 2 * ld / lld ≤ 0.8 * ld ^ 4 / lld ^ 3 := by
          rw [div_le_div_iff₀ hlld_pos (pow_pos hlld_pos 3)]
          have h1 : 20 * lld ^ 2 ≤ ld ^ 2 := by
            have := pow_le_pow_left₀ (by positivity) h10lld_le 2
            linarith [show 0 ≤ lld ^ 2 by positivity]
          have h2 : 20 * lld ^ 2 ≤ 0.8 * ld ^ 3 := by
            have hmul := mul_le_mul_of_nonneg_left hld (show 0 ≤ 0.8 * ld ^ 2 by positivity)
            linarith [show 0 ≤ ld ^ 2 by positivity]
          have h3 := mul_le_mul_of_nonneg_left (show 2 * lld ^ 2 ≤ 0.8 * ld ^ 3 by linarith [show 0 ≤ lld ^ 2 by positivity]) (show 0 ≤ ld * lld by positivity)
          linarith
        linarith
      rw [show 48.8 * ld ^ 4 / lld ^ 3 = 0.8 * ld ^ 4 / lld ^ 3 + 48 * ld ^ 4 / lld ^ 3 by ring]
      linarith
    rw [Nat.cast_add]
    calc 2 * ((k : ℝ) + (s0 : ℝ)) * ((k + ∑ t : Fin s0, primes t : ℕ) : ℝ) * (1 / ld ^ 3)
        ≤ 2 * (1.7 * ld ^ 2 / lld ^ 2) * (48.8 * ld ^ 4 / lld ^ 3) * (1 / ld ^ 3) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (by linarith [hks_ub]) hsp_ub (Nat.cast_nonneg _) (by positivity)) (by positivity)
      _ = (165.92 / lld ^ 3) * Q0 := by have : Q0 = ld ^ 3 / lld ^ 2 := rfl; rw [this]; field_simp [hld_pos.ne', hlld_pos.ne']; ring
      _ ≤ 3.34 * Q0 := by
          refine mul_le_mul_of_nonneg_right ?_ hQ0_pos.le
          rw [div_le_iff₀ (pow_pos hlld_pos 3)]
          have hp3 : (3.68 : ℝ) ^ 3 ≤ lld ^ 3 := pow_le_pow_left₀ (by norm_num) hlld_gt 3
          linarith
  have hlog3d : 1 / (Real.log (3 * (d : ℝ))) ^ 3 ≤ 1 / ld ^ 3 := by
    have hle : ld ≤ Real.log (3 * (d : ℝ)) := by
      rw [hld_eq]
      exact Real.log_le_log (Nat.cast_pos.mpr hd_pos) (by linarith [show (0 : ℝ) < (d : ℝ) from Nat.cast_pos.mpr hd_pos])
    exact one_div_le_one_div_of_le (pow_pos hld_pos 3) (pow_le_pow_left₀ hld_pos.le hle 3)
  by_contra hlt; push Not at hlt
  have hlt' : Real.log (mahler Q) < 1 / ld ^ 3 := hlt.trans_le hlog3d
  have hmul_lt := mul_lt_mul_of_pos_left hlt' (show (0 : ℝ) < 2 * ((k + s0 : ℕ) : ℝ) * ((k + ∑ t : Fin s0, primes t : ℕ) : ℝ) by positivity)
  linarith

lemma cantor_straus_ld_ge40 (Q : Polynomial ℤ) (hQmon : Q.Monic) (hQirr : Irreducible Q)
    (hM : 1 < mahler Q) (hld : 40 ≤ Real.log (Q.natDegree : ℝ))
    (hnodup_t : ∀ p ∈ (Finset.Ioc (Nat.floor (16 * (Real.log (Q.natDegree : ℝ)) ^ 2 / Real.log (Real.log (Q.natDegree : ℝ))))
        (2 * Nat.floor (16 * (Real.log (Q.natDegree : ℝ)) ^ 2 / Real.log (Real.log (Q.natDegree : ℝ))))).filter Nat.Prime,
        ((powRootsPoly Q p).map (Int.castRingHom ℂ)).roots.Nodup) :
    1 / (Real.log (3 * (Q.natDegree : ℝ))) ^ 3 ≤ Real.log (mahler Q) := by
  set d := Q.natDegree
  set ld := Real.log (d : ℝ)
  set lld := Real.log ld
  have hd_pos : 0 < d := by
    by_contra h0; push Not at h0; have : d = 0 := by omega
    have hld0 : ld = 0 := by change Real.log (d : ℝ) = 0; rw [this, Nat.cast_zero, Real.log_zero]
    linarith
  have hld_pos : 0 < ld := by linarith
  have hlld_gt : 3.68 ≤ lld := by
    have h40 : (3.68 : ℝ) ≤ Real.log 40 := by
      have := log_ge_of_exp_pow_le (a := 92) (b := 25) (x := 40) (by norm_num) (by norm_num) (by norm_num)
      linarith
    exact h40.trans (Real.log_le_log (by norm_num) hld)
  have hlld_pos : 0 < lld := by linarith
  have h10lld_le : 10 * lld ≤ ld := by
    have h1 : Real.log (ld / 20) ≤ ld / 20 - 1 := Real.log_le_sub_one_of_pos (by linarith)
    have h2 : Real.log 20 ≤ 3 := by
      have := log_le_of_le_exp_pow (a := 3) (b := 1) (x := 20) (by norm_num) (by norm_num) (by norm_num)
      linarith
    have h3 : lld = Real.log (ld / 20) + Real.log 20 := by
      rw [← Real.log_mul (by linarith) (by norm_num)]
      change Real.log ld = Real.log (ld / 20 * 20); congr 1; ring
    linarith
  have hratio_ge100 : (100 : ℝ) ≤ ld ^ 2 / lld ^ 2 := by
    rw [le_div_iff₀ (pow_pos hlld_pos 2)]; nlinarith [h10lld_le, hlld_pos]
  have h2lld_le : 0.7 + 2 * lld ≤ 0.205 * ld := by
    have h1 : Real.log (ld / 40) ≤ ld / 40 - 1 := Real.log_le_sub_one_of_pos (by linarith)
    have h2 : Real.log 40 ≤ 3.7 := by
      have := log_le_of_le_exp_pow (a := 37) (b := 10) (x := 40) (by norm_num) (by norm_num) (by norm_num)
      linarith
    have h3 : lld = Real.log (ld / 40) + Real.log 40 := by
      rw [← Real.log_mul (by linarith) (by norm_num)]
      change Real.log ld = Real.log (ld / 40 * 40); congr 1; ring
    linarith
  have hlld_log_ub : Real.log lld ≤ lld / 10 + 1.4 := by
    have h1 : Real.log (lld / 10) ≤ lld / 10 - 1 := Real.log_le_sub_one_of_pos (by positivity)
    have h2 : Real.log 10 ≤ 2.4 := by
      have := log_le_of_le_exp_pow (a := 12) (b := 5) (x := 10) (by norm_num) (by norm_num) (by norm_num)
      linarith
    have h3 : Real.log lld = Real.log (lld / 10) + Real.log 10 := by
      rw [← Real.log_mul (by positivity) (by norm_num)]; congr 1; ring
    linarith
  set L : ℕ := Nat.floor (16 * ld ^ 2 / lld)
  set k : ℕ := Nat.floor (2 * ld / lld)
  set s0 : ℕ := Nat.floor (1.5 * ld ^ 2 / lld ^ 2)
  have hld2_div_ge : (1 : ℝ) ≤ ld ^ 2 / lld := by
    rw [le_div_iff₀ hlld_pos]; nlinarith
  have hL_ge6000 : 6000 ≤ L := by
    refine Nat.le_floor ?_
    rw [le_div_iff₀ hlld_pos]
    push_cast
    nlinarith [hld, h10lld_le, hlld_pos]
  have hL_ub : (L : ℝ) ≤ 16 * ld ^ 2 / lld := Nat.floor_le (by positivity)
  have hL_lb : 15 * ld ^ 2 / lld ≤ (L : ℝ) := by
    have h1 : (1 : ℝ) ≤ ld ^ 2 / lld := hld2_div_ge
    have h2 : 16 * ld ^ 2 / lld - 15 * ld ^ 2 / lld = ld ^ 2 / lld := by ring
    linarith [Nat.lt_floor_add_one (16 * ld ^ 2 / lld)]
  have hk_ub : (k : ℝ) ≤ 2 * ld / lld := Nat.floor_le (by positivity)
  have hk_lb : 1.9 * ld / lld ≤ (k : ℝ) := by
    have h1 : (1 : ℝ) ≤ 0.1 * ld / lld := by rw [le_div_iff₀ hlld_pos]; linarith
    have h2 : 2 * ld / lld - 1.9 * ld / lld = 0.1 * ld / lld := by ring
    linarith [Nat.lt_floor_add_one (2 * ld / lld)]
  have hk_ge1 : 1 ≤ k := by
    have : (1 : ℝ) ≤ (k : ℝ) := by
      have : (1 : ℝ) ≤ 1.9 * ld / lld := by rw [le_div_iff₀ hlld_pos]; linarith
      linarith
    exact_mod_cast this
  have hs0_ub : (s0 : ℝ) ≤ 1.5 * ld ^ 2 / lld ^ 2 := Nat.floor_le (by positivity)
  have hs0_lb : 1.48 * ld ^ 2 / lld ^ 2 ≤ (s0 : ℝ) := by
    have h1 : (1 : ℝ) ≤ 0.02 * (ld ^ 2 / lld ^ 2) := by linarith [hratio_ge100]
    have h2 : 1.5 * ld ^ 2 / lld ^ 2 - 1.48 * ld ^ 2 / lld ^ 2 = 0.02 * (ld ^ 2 / lld ^ 2) := by ring
    have hfl : 1.5 * ld ^ 2 / lld ^ 2 < (s0 : ℝ) + 1 := Nat.lt_floor_add_one (1.5 * ld ^ 2 / lld ^ 2)
    linarith
  -- Bound `log (2 * L) ≤ 2.62 * lld` and `log L ≥ 1.9 * lld + 1.3`
  have hL_R : (6000 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge6000
  have hlog2L_pos : 0 < Real.log (2 * (L : ℝ)) := Real.log_pos (by linarith)
  have hlog2L_ub : Real.log (2 * (L : ℝ)) ≤ 2.62 * lld := by
    have h1 : 2 * (L : ℝ) ≤ 32 * ld ^ 2 / lld := by
      rw [show 32 * ld ^ 2 / lld = 2 * (16 * ld ^ 2 / lld) by ring]; linarith
    have h2 : Real.log (32 * ld ^ 2 / lld) = Real.log 32 + 2 * lld - Real.log lld := by
      rw [Real.log_div (by positivity) hlld_pos.ne', Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      push_cast; ring
    have h32 : Real.log 32 ≤ 3.47 := by
      have h : Real.log 32 = 5 * Real.log 2 := by
        rw [show (32 : ℝ) = 2 ^ (5 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
      linarith [Real.log_two_lt_d9]
    have hlog_lld_lb : (1.3 : ℝ) ≤ Real.log lld := by
      have h368 : (1.3 : ℝ) ≤ Real.log 3.68 := by
        have := log_ge_of_exp_pow_le (a := 13) (b := 10) (x := 3.68) (by norm_num) (by norm_num) (by norm_num)
        linarith
      exact h368.trans (Real.log_le_log (by norm_num) hlld_gt)
    have hle := Real.log_le_log (by linarith) h1
    rw [h2] at hle; linarith
  have hlogL_lb : 1.9 * lld + 1.3 ≤ Real.log (L : ℝ) := by
    have h15 : (2.7 : ℝ) ≤ Real.log 15 := by
      have h : Real.log 15 = Real.log 3 + Real.log 5 := by
        rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
      linarith [Real.log_three_gt_d9, Real.log_five_gt_d9]
    have h2 : Real.log (15 * ld ^ 2 / lld) = Real.log 15 + 2 * lld - Real.log lld := by
      rw [Real.log_div (by positivity) hlld_pos.ne', Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      push_cast; ring
    have hle := Real.log_le_log (by positivity) hL_lb
    rw [h2] at hle; linarith
  set Pset := (Finset.Ioc L (2 * L)).filter Nat.Prime
  have hs0_le_card : s0 ≤ Pset.card :=
    cheb_s0_le_card ld lld hld rfl hlld_gt h10lld_le hratio_ge100 L s0 hL_ge6000 hL_ub hL_lb hs0_ub hlog2L_pos hlog2L_ub
  -- Take any `s0` primes from `Pset` and run `cantor_straus_tight_log_fact`!
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hs0_le_card
  let Llist := S.toList
  have hLlen : Llist.length = s0 := by simp [Llist, hS_card]
  have hLnodup : Llist.Nodup := Finset.nodup_toList S
  let primes : Fin s0 → ℕ := fun t => Llist.get (Fin.cast hLlen.symm t)
  have hprimes_inj : Function.Injective primes := fun a b h => by
    have := List.nodup_iff_injective_get.mp hLnodup h
    exact Fin.ext (by simpa using congrArg Fin.val this)
  have hprimes_mem : ∀ t : Fin s0, primes t ∈ Pset := fun t =>
    hS_sub (Finset.mem_toList.mp (List.get_mem _ _))
  have hprimes_prime : ∀ t : Fin s0, (primes t).Prime := fun t => (Finset.mem_filter.mp (hprimes_mem t)).2
  have hprimes_gt : ∀ t : Fin s0, L < primes t := fun t => (Finset.mem_Ioc.mp (Finset.mem_filter.mp (hprimes_mem t)).1).1
  have hprimes_le : ∀ t : Fin s0, primes t ≤ 2 * L := fun t => (Finset.mem_Ioc.mp (Finset.mem_filter.mp (hprimes_mem t)).1).2
  have hcs := cantor_straus_tight_log_fact Q hQmon hQirr hM k s0 hd_pos hk_ge1
    primes hprimes_inj hprimes_prime (fun t => hnodup_t _ (hprimes_mem t))
  have hsum_r_le : ∑ r : Fin k, ((r.1 : ℝ) * Real.log ((d * (k + s0) : ℕ) : ℝ) - Real.log (r.1.factorial : ℝ)) ≤
      (k : ℝ) ^ 2 / 2 * Real.log ((d * (k + s0) : ℕ) : ℝ) := by
    have hlogN_nn : 0 ≤ Real.log ((d * (k + s0) : ℕ) : ℝ) :=
      Real.log_nonneg (by
        have h1 : 1 ≤ d * (k + s0) := Nat.mul_pos hd_pos (by omega)
        exact_mod_cast h1)
    have hsum_id : ∑ r : Fin k, (r.1 : ℝ) ≤ (k : ℝ) ^ 2 / 2 := by
      have hnat : 2 * ∑ i : Fin k, i.1 ≤ k * k := by
        rw [Fin.sum_univ_eq_sum_range (n := k) (f := fun i => i), mul_comm, Finset.sum_range_id_mul_two]
        exact Nat.mul_le_mul_left k (Nat.sub_le k 1)
      have hR : 2 * ∑ i : Fin k, (i.1 : ℝ) ≤ (k : ℝ) ^ 2 := by
        rw [sq]; exact_mod_cast hnat
      linarith
    have hstep1 : ∑ r : Fin k, ((r.1 : ℝ) * Real.log ((d * (k + s0) : ℕ) : ℝ) - Real.log (r.1.factorial : ℝ)) ≤
        ∑ r : Fin k, (r.1 : ℝ) * Real.log ((d * (k + s0) : ℕ) : ℝ) :=
      Finset.sum_le_sum fun r _ => sub_le_self _ (Real.log_nonneg (by
        have hp : 1 ≤ r.1.factorial := Nat.factorial_pos r.1
        exact_mod_cast hp))
    have hstep2 : ∑ r : Fin k, (r.1 : ℝ) * Real.log ((d * (k + s0) : ℕ) : ℝ) =
        (∑ r : Fin k, (r.1 : ℝ)) * Real.log ((d * (k + s0) : ℕ) : ℝ) :=
      (Finset.sum_mul Finset.univ (fun r : Fin k => (r.1 : ℝ)) _).symm
    exact hstep1.trans (hstep2.le.trans (mul_le_mul_of_nonneg_right hsum_id hlogN_nn))
  have hsum_p_le : (∑ t : Fin s0, primes t : ℝ) ≤ 2 * (L : ℝ) * (s0 : ℝ) := by
    have hnat : ∑ t : Fin s0, primes t ≤ 2 * L * s0 := by
      calc _ ≤ ∑ _t : Fin s0, 2 * L := Finset.sum_le_sum fun t _ => hprimes_le t
        _ = 2 * L * s0 := by rw [Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_comm]
    exact_mod_cast hnat
  have hsum_log_ge : (s0 : ℝ) * Real.log (L : ℝ) ≤ ∑ t : Fin s0, Real.log (primes t : ℝ) := by
    calc _ = ∑ _t : Fin s0, Real.log (L : ℝ) := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun t _ => Real.log_le_log (by linarith) (by exact_mod_cast (hprimes_gt t).le)
  exact cantor_straus_final_arith d k s0 L hd_pos hk_ge1 primes ld lld hld rfl hlld_gt h10lld_le h2lld_le rfl
    hL_ub hL_R hk_ub hk_lb hs0_ub hs0_lb hlogL_lb hsum_p_le hsum_log_ge hsum_r_le Q rfl hcs

/-- Monotone-decreasing explicit lower bound on `log (pmahler P)` for monic irreducible `P` of degree `d`. -/
noncomputable def mahlerLower (d : ℕ) : ℝ :=
  if d ≤ 5 then 0.18
  else if d ≤ 7 then 0.0166
  else if d ≤ 9 then 0.0125
  else if d ≤ 11 then 0.0059
  else if d ≤ 199 then 0.0039
  else 1 / (Real.log (3 * (d : ℝ))) ^ 3

lemma mahlerLower_anti {d₁ d₂ : ℕ} (h1 : 1 ≤ d₁) (hle : d₁ ≤ d₂) :
    mahlerLower d₂ ≤ mahlerLower d₁ := by
  have hlog199 : 1 / (Real.log (3 * (200 : ℝ))) ^ 3 ≤ (0.0039 : ℝ) := by
    have h600 : (6.39 : ℝ) ≤ Real.log 600 := by
      have h : Real.log 600 = 3 * Real.log 2 + Real.log 3 + 2 * Real.log 5 := by
        have := Real.log_mul (by norm_num : (8 : ℝ) ≠ 0) (by norm_num : (75 : ℝ) ≠ 0)
        have h2 := Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) (by norm_num : (25 : ℝ) ≠ 0)
        rw [show (600 : ℝ) = 8 * 75 by norm_num, this, show (75 : ℝ) = 3 * 25 by norm_num, h2,
          show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, show (25 : ℝ) = 5 ^ (2 : ℕ) by norm_num,
          Real.log_pow, Real.log_pow]
        push_cast; ring
      linarith [Real.log_two_gt_d9, Real.log_three_gt_d9, Real.log_five_gt_d9]
    have hcube : (6.39 : ℝ) ^ 3 ≤ (Real.log (3 * (200 : ℝ))) ^ 3 :=
      pow_le_pow_left₀ (by norm_num) (by rw [show (3 * (200 : ℝ)) = 600 by norm_num]; exact h600) 3
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have htail : ∀ d : ℕ, 200 ≤ d → 1 / (Real.log (3 * (d : ℝ))) ^ 3 ≤ (0.0039 : ℝ) := fun d hd => by
    have hd200 : (200 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hlog := Real.log_le_log (by norm_num) (by linarith : (3 * 200 : ℝ) ≤ 3 * (d : ℝ))
    have hpos : 0 < Real.log (3 * (200 : ℝ)) := Real.log_pos (by norm_num)
    exact (one_div_le_one_div_of_le (pow_pos hpos 3) (pow_le_pow_left₀ hpos.le hlog 3)).trans hlog199
  unfold mahlerLower
  by_cases b1 : d₁ ≤ 5
  · rw [if_pos b1]
    by_cases a1 : d₂ ≤ 5; · rw [if_pos a1]
    rw [if_neg a1]; by_cases a2 : d₂ ≤ 7; · rw [if_pos a2]; norm_num
    rw [if_neg a2]; by_cases a3 : d₂ ≤ 9; · rw [if_pos a3]; norm_num
    rw [if_neg a3]; by_cases a4 : d₂ ≤ 11; · rw [if_pos a4]; norm_num
    rw [if_neg a4]; by_cases a5 : d₂ ≤ 199; · rw [if_pos a5]; norm_num
    rw [if_neg a5]; exact (htail d₂ (by omega)).trans (by norm_num)
  rw [if_neg b1]
  by_cases b2 : d₁ ≤ 7
  · rw [if_pos b2, if_neg (by omega : ¬ d₂ ≤ 5)]
    by_cases a2 : d₂ ≤ 7; · rw [if_pos a2]
    rw [if_neg a2]; by_cases a3 : d₂ ≤ 9; · rw [if_pos a3]; norm_num
    rw [if_neg a3]; by_cases a4 : d₂ ≤ 11; · rw [if_pos a4]; norm_num
    rw [if_neg a4]; by_cases a5 : d₂ ≤ 199; · rw [if_pos a5]; norm_num
    rw [if_neg a5]; exact (htail d₂ (by omega)).trans (by norm_num)
  rw [if_neg b2]
  by_cases b3 : d₁ ≤ 9
  · rw [if_pos b3, if_neg (by omega : ¬ d₂ ≤ 5), if_neg (by omega : ¬ d₂ ≤ 7)]
    by_cases a3 : d₂ ≤ 9; · rw [if_pos a3]
    rw [if_neg a3]; by_cases a4 : d₂ ≤ 11; · rw [if_pos a4]; norm_num
    rw [if_neg a4]; by_cases a5 : d₂ ≤ 199; · rw [if_pos a5]; norm_num
    rw [if_neg a5]; exact (htail d₂ (by omega)).trans (by norm_num)
  rw [if_neg b3]
  by_cases b4 : d₁ ≤ 11
  · rw [if_pos b4, if_neg (by omega : ¬ d₂ ≤ 5), if_neg (by omega : ¬ d₂ ≤ 7), if_neg (by omega : ¬ d₂ ≤ 9)]
    by_cases a4 : d₂ ≤ 11; · rw [if_pos a4]
    rw [if_neg a4]; by_cases a5 : d₂ ≤ 199; · rw [if_pos a5]; norm_num
    rw [if_neg a5]; exact (htail d₂ (by omega)).trans (by norm_num)
  rw [if_neg b4]
  by_cases b5 : d₁ ≤ 199
  · rw [if_pos b5, if_neg (by omega : ¬ d₂ ≤ 5), if_neg (by omega : ¬ d₂ ≤ 7),
      if_neg (by omega : ¬ d₂ ≤ 9), if_neg (by omega : ¬ d₂ ≤ 11)]
    by_cases a5 : d₂ ≤ 199; · rw [if_pos a5]
    rw [if_neg a5]; exact htail d₂ (by omega)
  rw [if_neg b5, if_neg (by omega : ¬ d₂ ≤ 5), if_neg (by omega : ¬ d₂ ≤ 7),
    if_neg (by omega : ¬ d₂ ≤ 9), if_neg (by omega : ¬ d₂ ≤ 11), if_neg (by omega : ¬ d₂ ≤ 199)]
  have hd1 : (200 : ℝ) ≤ (d₁ : ℝ) := by exact_mod_cast (show 200 ≤ d₁ by omega)
  have hlog := Real.log_le_log (by linarith) (by exact_mod_cast (Nat.mul_le_mul_left 3 hle) : 3 * (d₁ : ℝ) ≤ 3 * (d₂ : ℝ))
  have hpos1 : 0 < Real.log (3 * (d₁ : ℝ)) := Real.log_pos (by linarith)
  exact one_div_le_one_div_of_le (pow_pos hpos1 3) (pow_le_pow_left₀ hpos1.le hlog 3)

/-- Helper: if a monic irreducible `Q` has a prime `p` where `Q(α^p)` has repeated roots,
drop degree via `DobrowolskiCapelli.capelli_degree_drop` and apply the induction hypothesis. -/
private lemma log_mahler_capelli_step (Q : Polynomial ℤ) (hQmon : Q.Monic) (hQirr : Irreducible Q)
    (hMQ : 1 < mahler Q) (p : ℕ) (hp : p.Prime)
    (hrep : ¬ ((powRootsPoly Q p).map (Int.castRingHom ℂ)).roots.Nodup)
    (ih : ∀ m < Q.natDegree, ∀ S : Polynomial ℤ, S.natDegree = m → S.Monic → Irreducible S →
      1 < mahler S → mahlerLower m ≤ Real.log (mahler S)) :
    mahlerLower Q.natDegree ≤ Real.log (mahler Q) := by
  obtain ⟨S, hSmon, hSdeg_lt, hMS_gt1, hMS_le⟩ := capelli_degree_drop Q hQmon hQirr hMQ p hp hrep
  obtain ⟨S₀, hS₀mon, hS₀irr, hS₀deg_le, hMS₀_gt1, hMS₀_le⟩ := extract_monic_irred_factor S hSmon hMS_gt1
  have hS₀deg_lt : S₀.natDegree < Q.natDegree := lt_of_le_of_lt hS₀deg_le hSdeg_lt
  have hS₀_pos : 1 ≤ S₀.natDegree := by
    by_contra h0; push Not at h0; have hd0 : S₀.natDegree = 0 := by omega
    have hlc : S₀.coeff 0 = 1 := by have h := hS₀mon.leadingCoeff; rwa [Polynomial.leadingCoeff, hd0] at h
    have hS1 : S₀ = 1 := by rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, hlc, map_one]
    have hM1 : pmahler S₀ = 1 := by unfold pmahler LehmerDobrowolski.mahler; simp [hS1]
    linarith
  exact (mahlerLower_anti hS₀_pos hS₀deg_lt.le).trans
    ((ih S₀.natDegree hS₀deg_lt S₀ rfl hS₀mon hS₀irr hMS₀_gt1).trans
      (Real.log_le_log (mahler_pos S₀ hS₀mon.ne_zero) (hMS₀_le.trans hMS_le)))

/-- Explicit lower bound `mahlerLower Q.natDegree ≤ Real.log (pmahler Q)` for ALL monic irreducible
`Q : Polynomial ℤ` with `1 ≤ Q.natDegree` and `1 < pmahler Q`. -/
theorem log_mahler_ge_mahlerLower :
    ∀ (d : ℕ) (Q : Polynomial ℤ), Q.natDegree = d → Q.Monic → Irreducible Q →
      1 ≤ d → 1 < pmahler Q → mahlerLower d ≤ Real.log (pmahler Q) := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro Q hQdeg hQmon hQirr hd1 hMQ
    have hih : ∀ m < Q.natDegree, ∀ S : Polynomial ℤ, S.natDegree = m → S.Monic → Irreducible S →
        1 < mahler S → mahlerLower m ≤ Real.log (mahler S) := fun m hm S hSm hSmon hSirr hMS => by
      rw [hQdeg] at hm
      have hS_pos : 1 ≤ m := by
        by_contra h0; push Not at h0; have hm0 : m = 0 := by omega
        have hlc : S.coeff 0 = 1 := by have := hSmon.leadingCoeff; rwa [Polynomial.leadingCoeff, hSm, hm0] at this
        have hS1 : S = 1 := by rw [Polynomial.eq_C_of_natDegree_eq_zero (p := S) (by rw [hSm, hm0]), hlc, map_one]
        have : pmahler S = 1 := by unfold pmahler LehmerDobrowolski.mahler; simp [hS1]
        linarith
      exact ih m hm S hSm hSmon hSirr hS_pos hMS
    have hcert : ∀ (k : ℕ) (hk : 1 ≤ k) (L : List ℕ)
        (hprime : ∀ p ∈ L, p.Prime) (hge3 : ∀ p ∈ L, 3 ≤ p) (hnodup : L.Nodup)
        (ln_num ln_den srf : ℕ) (hln_den : 0 < ln_den) (tgt : ℝ)
        (htgt_le : mahlerLower d ≤ tgt)
        (hlogN : Real.log ((Q.natDegree * (k + L.length) : ℕ) : ℝ) ≤ (ln_num : ℝ) / (ln_den : ℝ))
        (hsrf : (2.7182818286 : ℝ) ^ srf ≤ ((∏ r ∈ Finset.range k, r.factorial : ℕ) : ℝ))
        (hnum : ((k + L.length : ℕ) : ℝ) * ((ln_num : ℝ) / (ln_den : ℝ)) +
          2 * ((∑ r ∈ Finset.range k, r : ℕ) * ((ln_num : ℝ) / (ln_den : ℝ)) - (srf : ℝ)) +
          2 * ((k + L.length : ℕ) : ℝ) * ((k + L.sum : ℕ) : ℝ) * tgt ≤
          2 * (k : ℝ) * ((L.map bucketLb10).sum : ℝ) / 10),
        mahlerLower d ≤ Real.log (pmahler Q) := fun k hk L hp hg3 hn lnn lnd srf hlnd tgt htgt hln hs hnm => by
      by_cases hall : ∀ p ∈ L, ((powRootsPoly Q p).map (Int.castRingHom ℂ)).roots.Nodup
      · exact htgt.trans (cs_cert_apply Q hQmon hQirr hMQ k hk L hp hg3 hn hall lnn lnd srf hlnd tgt hln hs hnm (by omega))
      · push Not at hall; obtain ⟨p, hpL, hrep⟩ := hall
        exact hQdeg ▸ log_mahler_capelli_step Q hQmon hQirr hMQ p (hp p hpL) hrep hih
    -- Small degrees `1..5`
    by_cases h5 : d ≤ 5
    · simpa [mahlerLower, h5] using log_mahler_deg_le5 Q hQmon hQirr (by omega) (by omega) hMQ
    -- Odd degree ≥ 7: Smyth gives `0.28 > 0.0166 ≥ mahlerLower d`!
    by_cases hodd : Odd d
    · have hQ0 : Q.eval 0 ≠ 0 := by
        intro h0; obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr h0
        simp only [map_zero, sub_zero] at hq
        rcases hQirr.isUnit_or_isUnit hq with hu | hu
        · exact not_isUnit_X_int hu
        · have hq0 := Polynomial.natDegree_eq_zero_of_isUnit hu
          have hqne : q ≠ 0 := fun hz => hQirr.ne_zero (by rw [hq, hz, mul_zero])
          rw [hq, Polynomial.natDegree_mul Polynomial.X_ne_zero hqne, Polynomial.natDegree_X, hq0] at hQdeg
          omega
      have hnr := not_recip_of_odd_deg Q hQirr (by omega) (hQdeg ▸ hodd)
      have hsmyth := log_mahler_ge_of_nonrecip Q hQmon.ne_zero hQ0 hnr.1 hnr.2
      have hml_le : mahlerLower d ≤ 0.28 := (mahlerLower_anti (by norm_num) (by omega : 1 ≤ d)).trans (by norm_num [mahlerLower])
      exact hml_le.trans hsmyth
    -- Even degrees: 6, 8, 10, [12..199], [200..2000], [2001..50000], [50001..5000000], (5000000..e^40], ≥ e^40!
    have heven : ∃ dm : ℕ, d = dm + dm := Nat.not_odd_iff_even.mp hodd
    rcases heven with ⟨dm, hdm⟩
    by_cases h7 : d ≤ 7
    · exact hcert 10 (by norm_num) primes_d6 primes_d6_prime (fun p hp => by have := List.all_eq_true.mp (show primes_d6.all (3 ≤ ·) = true by decide) p hp; simpa using this) primes_d6_nodup 51 10 48 (by norm_num) (166 / 10000)
        (by rw [mahlerLower, ite_eq_right (by omega), ite_eq_left h7]; norm_num)
        (by rw [hQdeg, primes_d6_len]
            exact (Real.log_le_log (by positivity) (by exact_mod_cast (show d * (10 + 16) ≤ 156 by omega) : ((d * (10 + 16) : ℕ) : ℝ) ≤ 156)).trans
              (log_le_of_le_exp_pow (a := 51) (b := 10) (x := 156) (by norm_num) (by norm_num) (by norm_num)))
        (by norm_num [Finset.prod_range_succ, Nat.factorial])
        (by rw [primes_d6_len, primes_d6_sum, primes_d6_lbsum]; norm_num [Finset.sum_range_succ])
    by_cases h9 : d ≤ 9
    · exact hcert 15 (by norm_num) primes_d8 primes_d8_prime (fun p hp => by have := List.all_eq_true.mp (show primes_d8.all (3 ≤ ·) = true by decide) p hp; simpa using this) primes_d8_nodup 6 1 149 (by norm_num) (125 / 10000)
        (by rw [mahlerLower, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h9]; norm_num)
        (by rw [hQdeg, primes_d8_len]
            have := log_le_of_le_exp_pow (a := 6) (b := 1) (x := 304) (by norm_num) (by norm_num) (by norm_num)
            exact (Real.log_le_log (by positivity) (by exact_mod_cast (show d * (15 + 23) ≤ 304 by omega) : ((d * (15 + 23) : ℕ) : ℝ) ≤ 304)).trans (by simpa using this))
        (by norm_num [Finset.prod_range_succ, Nat.factorial])
        (by rw [primes_d8_len, primes_d8_sum, primes_d8_lbsum]; norm_num [Finset.sum_range_succ])
    by_cases h11 : d ≤ 11
    · exact hcert 15 (by norm_num) primes_d10 primes_d10_prime (fun p hp => by have := List.all_eq_true.mp (show primes_d10.all (3 ≤ ·) = true by decide) p hp; simpa using this) primes_d10_nodup 7 1 149 (by norm_num) (59 / 10000)
        (by rw [mahlerLower, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h11]; norm_num)
        (by rw [hQdeg, primes_d10_len]
            have := log_le_of_le_exp_pow (a := 7) (b := 1) (x := 510) (by norm_num) (by norm_num) (by norm_num)
            exact (Real.log_le_log (by positivity) (by exact_mod_cast (show d * (15 + 36) ≤ 510 by omega) : ((d * (15 + 36) : ℕ) : ℝ) ≤ 510)).trans (by simpa using this))
        (by norm_num [Finset.prod_range_succ, Nat.factorial])
        (by rw [primes_d10_len, primes_d10_sum, primes_d10_lbsum]; norm_num [Finset.sum_range_succ])
    by_cases h199 : d ≤ 199
    · exact hcert 15 (by norm_num) primes_d199 primes_d199_prime (fun p hp => by have := List.all_eq_true.mp (show primes_d199.all (3 ≤ ·) = true by decide) p hp; simpa using this) primes_d199_nodup 10 1 149 (by norm_num) (39 / 10000)
        (by rw [mahlerLower, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h199]; norm_num)
        (by rw [hQdeg, primes_d199_len]
            have := log_le_of_le_exp_pow (a := 10) (b := 1) (x := 11542) (by norm_num) (by norm_num) (by norm_num)
            exact (Real.log_le_log (by positivity) (by exact_mod_cast (show d * (15 + 43) ≤ 11542 by omega) : ((d * (15 + 43) : ℕ) : ℝ) ≤ 11542)).trans (by simpa using this))
        (by norm_num [Finset.prod_range_succ, Nat.factorial])
        (by rw [primes_d199_len, primes_d199_sum, primes_d199_lbsum]; norm_num [Finset.sum_range_succ])
    by_cases h2k : d ≤ 2000
    · exact hcert 15 (by norm_num) primes_d2k primes_d2k_prime (fun p hp => by have := List.all_eq_true.mp (show primes_d2k.all (3 ≤ ·) = true by decide) p hp; simpa using this) primes_d2k_nodup 12 1 149 (by norm_num) (383 / 100000)
        (by rw [mahlerLower, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
            have h600 : (6.396 : ℝ) ≤ Real.log 600 := by
              have h : Real.log 600 = 3 * Real.log 2 + Real.log 3 + 2 * Real.log 5 := by
                have := Real.log_mul (by norm_num : (8 : ℝ) ≠ 0) (by norm_num : (75 : ℝ) ≠ 0)
                have h2 := Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) (by norm_num : (25 : ℝ) ≠ 0)
                rw [show (600 : ℝ) = 8 * 75 by norm_num, this, show (75 : ℝ) = 3 * 25 by norm_num, h2,
                  show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, show (25 : ℝ) = 5 ^ (2 : ℕ) by norm_num,
                  Real.log_pow, Real.log_pow]
                push_cast; ring
              linarith [Real.log_two_gt_d9, Real.log_three_gt_d9, Real.log_five_gt_d9]
            have hlog := h600.trans (Real.log_le_log (by norm_num) (by exact_mod_cast (show 600 ≤ 3 * d by omega) : (600 : ℝ) ≤ 3 * (d : ℝ)))
            have hcube := pow_le_pow_left₀ (by norm_num) hlog 3
            rw [div_le_iff₀ (by positivity)]; nlinarith)
        (by rw [hQdeg, primes_d2k_len]
            have := log_le_of_le_exp_pow (a := 12) (b := 1) (x := 116000) (by norm_num) (by norm_num) (by norm_num)
            exact (Real.log_le_log (by positivity) (by exact_mod_cast (show d * (15 + 43) ≤ 116000 by omega) : ((d * (15 + 43) : ℕ) : ℝ) ≤ 116000)).trans (by simpa using this))
        (by norm_num [Finset.prod_range_succ, Nat.factorial])
        (by rw [primes_d2k_len, primes_d2k_sum, primes_d2k_lbsum]; norm_num [Finset.sum_range_succ])
    by_cases h50k : d ≤ 50000
    · exact hcert 17 (by norm_num) primes_d50k primes_d50k_prime (fun p hp => by have := List.all_eq_true.mp (show primes_d50k.all (3 ≤ ·) = true by decide) p hp; simpa using this) primes_d50k_nodup 16 1 207 (by norm_num) (153 / 100000)
        (by rw [mahlerLower, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
            have h6k : (8.699 : ℝ) ≤ Real.log 6000 := by
              have h1 := Real.log_mul (by norm_num : (16 : ℝ) ≠ 0) (by norm_num : (375 : ℝ) ≠ 0)
              have h2 := Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) (by norm_num : (125 : ℝ) ≠ 0)
              have h : Real.log 6000 = 4 * Real.log 2 + Real.log 3 + 3 * Real.log 5 := by
                rw [show (6000 : ℝ) = 16 * 375 by norm_num, h1, show (375 : ℝ) = 3 * 125 by norm_num, h2,
                  show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, show (125 : ℝ) = 5 ^ (3 : ℕ) by norm_num,
                  Real.log_pow, Real.log_pow]; push_cast; ring
              linarith [Real.log_two_gt_d9, Real.log_three_gt_d9, Real.log_five_gt_d9]
            have hlog := h6k.trans (Real.log_le_log (by norm_num) (by exact_mod_cast (show 6000 ≤ 3 * d by omega) : (6000 : ℝ) ≤ 3 * (d : ℝ)))
            have hcube := pow_le_pow_left₀ (by norm_num) hlog 3
            rw [div_le_iff₀ (by positivity)]; nlinarith)
        (by rw [hQdeg, primes_d50k_len]
            have := log_le_of_le_exp_pow (a := 16) (b := 1) (x := 4950000) (by norm_num) (by norm_num) (by norm_num)
            exact (Real.log_le_log (by positivity) (by exact_mod_cast (show d * (17 + 82) ≤ 4950000 by omega) : ((d * (17 + 82) : ℕ) : ℝ) ≤ 4950000)).trans (by simpa using this))
        (by norm_num [Finset.prod_range_succ, Nat.factorial])
        (by rw [primes_d50k_len, primes_d50k_sum, primes_d50k_lbsum]; norm_num [Finset.sum_range_succ])
    by_cases h5m : d ≤ 5000000
    · exact hcert 17 (by norm_num) primes_d5m primes_d5m_prime (fun p hp => by have := List.all_eq_true.mp (show primes_d5m.all (3 ≤ ·) = true by decide) p hp; simpa using this) primes_d5m_nodup 21 1 207 (by norm_num) (60 / 100000)
        (by rw [mahlerLower, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
            have h150k : (11.91 : ℝ) ≤ Real.log 150000 := by
              have h1 := Real.log_mul (by norm_num : (16 : ℝ) ≠ 0) (by norm_num : (9375 : ℝ) ≠ 0)
              have h2 := Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) (by norm_num : (3125 : ℝ) ≠ 0)
              have h : Real.log 150000 = 4 * Real.log 2 + Real.log 3 + 5 * Real.log 5 := by
                rw [show (150000 : ℝ) = 16 * 9375 by norm_num, h1, show (9375 : ℝ) = 3 * 3125 by norm_num, h2,
                  show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, show (3125 : ℝ) = 5 ^ (5 : ℕ) by norm_num,
                  Real.log_pow, Real.log_pow]; push_cast; ring
              linarith [Real.log_two_gt_d9, Real.log_three_gt_d9, Real.log_five_gt_d9]
            have hlog := h150k.trans (Real.log_le_log (by norm_num) (by exact_mod_cast (show 150000 ≤ 3 * d by omega) : (150000 : ℝ) ≤ 3 * (d : ℝ)))
            have hcube := pow_le_pow_left₀ (by norm_num) hlog 3
            rw [div_le_iff₀ (by positivity)]; nlinarith)
        (by rw [hQdeg, primes_d5m_len]
            have := log_le_of_le_exp_pow (a := 21) (b := 1) (x := 550000000) (by norm_num) (by norm_num) (by norm_num)
            exact (Real.log_le_log (by positivity) (by exact_mod_cast (show d * (17 + 93) ≤ 550000000 by omega) : ((d * (17 + 93) : ℕ) : ℝ) ≤ 550000000)).trans (by simpa using this))
        (by norm_num [Finset.prod_range_succ, Nat.factorial])
        (by rw [primes_d5m_len, primes_d5m_sum, primes_d5m_lbsum]; norm_num [Finset.sum_range_succ])
    by_cases hld40 : Real.log (d : ℝ) ≤ 40
    · exact hcert 16 (by norm_num) primes_de40 primes_de40_prime (fun p hp => by
        have h1 : (primes_de40.take 41).all (3 ≤ ·) = true := by decide
        have h2 : ((primes_de40.drop 41).take 41).all (3 ≤ ·) = true := by decide
        have h3 : (primes_de40.drop 82).all (3 ≤ ·) = true := by decide
        have hsp : primes_de40 = primes_de40.take 41 ++ ((primes_de40.drop 41).take 41 ++ primes_de40.drop 82) := by
          rw [show (82 : ℕ) = 41 + 41 by norm_num, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
        rw [hsp] at hp; simp only [List.mem_append] at hp
        rcases hp with h | h | h
        · simpa using List.all_eq_true.mp h1 p h
        · simpa using List.all_eq_true.mp h2 p h
        · simpa using List.all_eq_true.mp h3 p h) primes_de40_nodup 45 1 177 (by norm_num) (23 / 100000)
        (by rw [mahlerLower, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
            have h15m : (16.52 : ℝ) ≤ Real.log 15000000 := by
              have h1 := Real.log_mul (by norm_num : (64 : ℝ) ≠ 0) (by norm_num : (234375 : ℝ) ≠ 0)
              have h2 := Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) (by norm_num : (78125 : ℝ) ≠ 0)
              have h : Real.log 15000000 = 6 * Real.log 2 + Real.log 3 + 7 * Real.log 5 := by
                rw [show (15000000 : ℝ) = 64 * 234375 by norm_num, h1, show (234375 : ℝ) = 3 * 78125 by norm_num, h2,
                  show (64 : ℝ) = 2 ^ (6 : ℕ) by norm_num, show (78125 : ℝ) = 5 ^ (7 : ℕ) by norm_num,
                  Real.log_pow, Real.log_pow]; push_cast; ring
              linarith [Real.log_two_gt_d9, Real.log_three_gt_d9, Real.log_five_gt_d9]
            have hlog := h15m.trans (Real.log_le_log (by norm_num) (by exact_mod_cast (show 15000000 ≤ 3 * d by omega) : (15000000 : ℝ) ≤ 3 * (d : ℝ)))
            have hcube := pow_le_pow_left₀ (by norm_num) hlog 3
            rw [div_le_iff₀ (by positivity)]; nlinarith)
        (by rw [hQdeg, primes_de40_len, Nat.cast_mul, Real.log_mul (by exact_mod_cast (show d ≠ 0 by omega)) (by norm_num)]
            have h138 := log_le_of_le_exp_pow (a := 5) (b := 1) (x := 138) (by norm_num) (by norm_num) (by norm_num)
            linarith)
        (by norm_num [Finset.prod_range_succ, Nat.factorial])
        (by rw [primes_de40_len, primes_de40_sum, primes_de40_lbsum]; norm_num [Finset.sum_range_succ])
    · push Not at hld40
      set L := Nat.floor (16 * (Real.log (Q.natDegree : ℝ)) ^ 2 / Real.log (Real.log (Q.natDegree : ℝ)))
      by_cases hall : ∀ p ∈ (Finset.Ioc L (2 * L)).filter Nat.Prime,
          ((powRootsPoly Q p).map (Int.castRingHom ℂ)).roots.Nodup
      · have hcs := cantor_straus_ld_ge40 Q hQmon hQirr hMQ (by rw [hQdeg]; linarith) hall
        rw [hQdeg] at hcs
        simpa [mahlerLower, h5, h7, h9, h11, h199] using hcs
      · push Not at hall; obtain ⟨p, hp_mem, hrep⟩ := hall
        exact hQdeg ▸ log_mahler_capelli_step Q hQmon hQirr hMQ p (Finset.mem_filter.mp hp_mem).2 hrep hih

/-- Final height lower bound used in `UnitReducedCoordinates.lean`! -/
theorem logHeight₁_lower_bound (K : Type) [Field K] [NumberField K]
    (T : Finset (NumberField.FinitePlace K))
    (α : K) (hα0 : α ≠ 0) (hnotroot : ¬ ∃ k : ℕ, 0 < k ∧ α ^ k = 1) :
    let d := Module.finrank ℚ K
    let r := Nat.card (NumberField.InfinitePlace K) + T.card - 1
    (if d = 1 then Real.log 2
      else (if r = 1 then (1 : ℝ) else (2 : ℝ) ^ r / (Nat.choose (2 * r) r : ℝ)) /
        (Real.log (3 * (d : ℝ))) ^ 3) ≤ Height.logHeight₁ α := by
  classical
  intro d r
  -- Helper: `2^r / C(2r, r)` is antitone in `r`!
  have hM_anti : ∀ {r₁ r₂ : ℕ}, r₁ ≤ r₂ →
      (2 : ℝ) ^ r₂ / (Nat.choose (2 * r₂) r₂ : ℝ) ≤ (2 : ℝ) ^ r₁ / (Nat.choose (2 * r₁) r₁ : ℝ) := by
    intro r₁ r₂ hle
    induction hle with
    | refl => exact le_rfl
    | @step m _ ih =>
      refine le_trans ?_ ih
      have hstep : 2 * Nat.choose (2 * m) m ≤ Nat.choose (2 * (m + 1)) (m + 1) := by
        have h1 : Nat.choose (2 * (m + 1)) (m + 1) =
            Nat.choose (2 * m + 1) m + Nat.choose (2 * m + 1) (m + 1) := by
          rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega]; exact Nat.choose_succ_succ (2 * m + 1) m
        have h2 : Nat.choose (2 * m + 1) (m + 1) = Nat.choose (2 * m + 1) m := by
          have := Nat.choose_succ_right_eq (2 * m + 1) m
          have heq : 2 * m + 1 - m = m + 1 := by omega
          rw [heq] at this; exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos m) this
        have h3 : Nat.choose (2 * m) m ≤ Nat.choose (2 * m + 1) m := Nat.choose_le_succ (2 * m) m
        omega
      have hcp : (0 : ℝ) < (Nat.choose (2 * m) m : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      have hcp' : (0 : ℝ) < (Nat.choose (2 * (m + 1)) (m + 1) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      rw [div_le_div_iff₀ hcp' hcp, pow_succ]
      have hR : 2 * (Nat.choose (2 * m) m : ℝ) ≤ (Nat.choose (2 * (m + 1)) (m + 1) : ℝ) := by exact_mod_cast hstep
      nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ m by positivity]
  have hM_le1 : (if r = 1 then (1 : ℝ) else (2 : ℝ) ^ r / (Nat.choose (2 * r) r : ℝ)) ≤ 1 := by
    split_ifs with hr1
    · exact le_rfl
    · rcases eq_or_lt_of_le (Nat.zero_le r) with h0 | hpos
      · rw [← h0]; norm_num
      · exact (hM_anti (show 1 ≤ r by omega)).trans (by norm_num)
  -- Case 1: `α` is NOT an algebraic integer → some finite place has `v α ≥ 2` → `logHeight₁ α ≥ log 2`!
  by_cases hint : IsIntegral ℤ α
  swap
  · have hsome : ∃ v : NumberField.FinitePlace K, 2 ≤ v α := by
      by_contra hall; push Not at hall
      apply hint
      have hrange : α ∈ (algebraMap (𝓞 K) K).range :=
        IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 K) K α fun w => by
          by_contra hgt; push Not at hgt
          let v := NumberField.FinitePlace.mk w
          have hv_lt : v α < 2 := hall v
          have hne : w.valuation K α ≠ 0 := (w.valuation K).ne_zero_iff.mpr hα0
          have hv_eq : v α = (Ideal.absNorm w.asIdeal : ℝ) ^ (WithZero.log (w.valuation K α)) := by
            rw [NumberField.FinitePlace.mk_apply, NumberField.FinitePlace.norm_embedding',
              WithZeroMulInt.toNNReal_neg_apply (NumberField.HeightOneSpectrum.absNorm_ne_zero w) hne]
            simp [NNReal.coe_zpow]
          have hlog_pos : (1 : ℤ) ≤ WithZero.log (w.valuation K α) := by
            rw [← WithZero.exp_log hne, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hgt; omega
          have hN2 : (2 : ℝ) ≤ (Ideal.absNorm w.asIdeal : ℝ) := by
            exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm w
          have hge2 : (2 : ℝ) ≤ (Ideal.absNorm w.asIdeal : ℝ) ^ (WithZero.log (w.valuation K α)) := by
            calc (2 : ℝ) ≤ (Ideal.absNorm w.asIdeal : ℝ) := by exact_mod_cast hN2
              _ = (Ideal.absNorm w.asIdeal : ℝ) ^ (1 : ℤ) := (zpow_one _).symm
              _ ≤ _ := zpow_le_zpow_right₀ (by linarith) hlog_pos
          linarith
      rcases hrange with ⟨β, rfl⟩
      exact NumberField.RingOfIntegers.isIntegral_coe β
    obtain ⟨v₀, hv₀⟩ := hsome
    have hlog2_le : Real.log 2 ≤ Height.logHeight₁ α := by
      rw [NumberField.logHeight₁_eq]
      have hinf_nn : 0 ≤ ∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * Real.posLog (w α) :=
        Finset.sum_nonneg fun w _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg
      have hfin_supp : (fun v : NumberField.FinitePlace K => Real.posLog (v α)).support.Finite := by
        refine (NumberField.FinitePlace.hasFiniteMulSupport hα0).subset fun v hv => ?_
        simp only [Function.mem_support, Function.mem_mulSupport] at hv ⊢
        intro h1; exact hv (by simp [h1, Real.posLog])
      have hv₀_le : Real.posLog (v₀ α) ≤ ∑ᶠ v : NumberField.FinitePlace K, Real.posLog (v α) :=
        single_le_finsum v₀ hfin_supp (fun _ => Real.posLog_nonneg)
      have hpl : Real.log 2 ≤ Real.posLog (v₀ α) := by
        have h2 : (0 : ℝ) < 2 := by norm_num
        rw [Real.posLog_def]
        exact (Real.log_le_log h2 hv₀).trans (le_max_right _ _)
      linarith
    by_cases hd1 : d = 1
    · rw [if_pos hd1]; exact hlog2_le
    · rw [if_neg hd1]
      have hd2 : (2 : ℝ) ≤ (d : ℝ) := by
        exact_mod_cast (show 2 ≤ d by have := Module.finrank_pos (R := ℚ) (M := K); omega)
      have h6 : (1.79 : ℝ) ≤ Real.log 6 := by
        have h6eq : Real.log 6 = Real.log 2 + Real.log 3 := by
          rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
        linarith [Real.log_two_gt_d9, Real.log_three_gt_d9]
      have hlog_ge : (1.79 : ℝ) ≤ Real.log (3 * (d : ℝ)) :=
        h6.trans (Real.log_le_log (by norm_num) (by linarith))
      have hlog2_gt : (0.69 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hcube : (1.79 : ℝ) ^ 3 ≤ (Real.log (3 * (d : ℝ))) ^ 3 := pow_le_pow_left₀ (by norm_num) hlog_ge 3
      calc _ ≤ 1 / (Real.log (3 * (d : ℝ))) ^ 3 :=
            div_le_div_of_nonneg_right hM_le1 (by positivity)
        _ ≤ 1 / (1.79 : ℝ) ^ 3 := one_div_le_one_div_of_le (by norm_num) hcube
        _ ≤ 0.69 := by norm_num
        _ ≤ Real.log 2 := hlog2_gt
        _ ≤ Height.logHeight₁ α := hlog2_le
  -- Case 2: `α` is an algebraic integer!
  set P : Polynomial ℤ := minpoly ℤ α
  have hPmon : P.Monic := minpoly.monic hint
  have hPirr : Irreducible P := minpoly.irreducible hint
  set d' := P.natDegree
  have hα_int_Q : IsIntegral ℚ α := hint.tower_top
  have hminQ : minpoly ℚ α = P.map (algebraMap ℤ ℚ) :=
    (minpoly.eq_of_irreducible_of_monic
      ((Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map hPmon.isPrimitive).mp hPirr)
      (by rw [Polynomial.aeval_def, Polynomial.eval₂_map]
          have hcomp : (algebraMap ℚ K).comp (algebraMap ℤ ℚ) = algebraMap ℤ K := by ext n; simp
          rw [hcomp]; exact minpoly.aeval ℤ α)
      (hPmon.map (algebraMap ℤ ℚ))).symm
  have hd'_dvd : d' ∣ d := by
    have hfin : Module.finrank ℚ (IntermediateField.adjoin ℚ ({α} : Set K)) = d' := by
      rw [IntermediateField.adjoin.finrank hα_int_Q, hminQ, hPmon.natDegree_map]
    rw [← hfin]
    exact ⟨Module.finrank (IntermediateField.adjoin ℚ ({α} : Set K)) K,
      (Module.finrank_mul_finrank ℚ (IntermediateField.adjoin ℚ ({α} : Set K)) K).symm⟩
  have hd'_le : d' ≤ d := Nat.le_of_dvd (Module.finrank_pos (R := ℚ) (M := K)) hd'_dvd
  have hd'_pos : 1 ≤ d' := by
    change 1 ≤ (minpoly ℤ α).natDegree
    exact minpoly.natDegree_pos hint
  -- `1 < pmahler P` (else by Kronecker's theorem, `α` is a root of unity!)
  have hM_gt1 : 1 < pmahler P := by
    by_contra hle; push Not at hle
    have hM1 : pmahler P = 1 := le_antisymm hle (mahler_ge_one P hPmon.ne_zero)
    have hP0 : P.eval 0 ≠ 0 := by
      intro h0
      obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr h0
      have hα_prod : Polynomial.eval₂ (Int.castRingHom K) α P = 0 := by
        simpa [Polynomial.aeval_def] using minpoly.aeval ℤ α
      rw [hq, map_zero, sub_zero, Polynomial.eval₂_mul, Polynomial.eval₂_X] at hα_prod
      have hq0 := (mul_eq_zero.mp hα_prod).resolve_left hα0
      rcases hPirr.isUnit_or_isUnit (by simpa using hq) with hu | hu
      · exact not_isUnit_X_int hu
      · have hq0_deg := Polynomial.natDegree_eq_zero_of_isUnit hu
        have hqC := Polynomial.eq_C_of_natDegree_eq_zero hq0_deg
        rw [hqC, Polynomial.eval₂_C] at hq0
        have : q.coeff 0 = 0 := by
          change ((q.coeff 0 : ℤ) : K) = 0 at hq0; exact_mod_cast hq0
        rw [hqC, this, map_zero, mul_zero] at hq; exact hPmon.ne_zero (by simpa using hq)
    have hroots_unit : ∀ z ∈ (P.map (Int.castRingHom ℂ)).roots, ∃ k : ℕ, 0 < k ∧ z ^ k = 1 :=
      ((LehmerDobrowolski.kronecker_mahler P hPmon.ne_zero hP0).mp hM1).2
    let σ : K →+* ℂ := (IsAlgClosed.lift (R := ℚ) (S := K) (M := ℂ)).toRingHom
    have hσ_mem : σ α ∈ (P.map (Int.castRingHom ℂ)).roots := by
      rw [Polynomial.mem_roots (hPmon.map _).ne_zero, Polynomial.IsRoot.def, Polynomial.eval_map]
      have h1 := congrArg σ (minpoly.aeval ℤ α)
      rw [Polynomial.aeval_def, Polynomial.hom_eval₂, map_zero] at h1
      have hcomp : σ.comp (algebraMap ℤ K) = Int.castRingHom ℂ := RingHom.ext_int _ _
      rwa [hcomp] at h1
    obtain ⟨k, hk, hzk⟩ := hroots_unit (σ α) hσ_mem
    apply hnotroot; refine ⟨k, hk, ?_⟩
    have hσ_pow : σ (α ^ k) = σ 1 := by
      rw [map_pow, map_one]; exact hzk
    exact σ.injective hσ_pow
  -- Every root `z` of `P.map (Int.castRingHom ℂ)` is `σ α` for some `σ : K →+* ℂ`!
  have hroot_surj : ∀ z ∈ (P.map (Int.castRingHom ℂ)).roots, ∃ σ : K →+* ℂ, σ α = z := by
    intro z hz
    have hz0 : (P.map (Int.castRingHom ℂ)).eval z = 0 :=
      Polynomial.IsRoot.def.mp ((Polynomial.mem_roots (hPmon.map _).ne_zero).mp hz)
    have hmin_z : Polynomial.aeval z (minpoly ℚ α) = 0 := by
      rw [hminQ, Polynomial.aeval_def, Polynomial.eval₂_map]
      have hcomp : (algebraMap ℚ ℂ).comp (algebraMap ℤ ℚ) = Int.castRingHom ℂ := by ext n; simp
      rw [hcomp]; simpa [Polynomial.eval_map] using hz0
    let eQ : IntermediateField.adjoin ℚ ({α} : Set K) ≃ₐ[ℚ] AdjoinRoot (minpoly ℚ α) :=
      (IntermediateField.adjoinRootEquivAdjoin ℚ hα_int_Q).symm
    let φ0 : AdjoinRoot (minpoly ℚ α) →ₐ[ℚ] ℂ :=
      AdjoinRoot.liftAlgHom (minpoly ℚ α) (Algebra.ofId ℚ ℂ) z hmin_z
    let φ : IntermediateField.adjoin ℚ ({α} : Set K) →ₐ[ℚ] ℂ := φ0.comp eQ.toAlgHom
    letI : Algebra (IntermediateField.adjoin ℚ ({α} : Set K)) ℂ := φ.toRingHom.toAlgebra
    let σ : K →ₐ[IntermediateField.adjoin ℚ ({α} : Set K)] ℂ := IsAlgClosed.lift
    refine ⟨σ.toRingHom, ?_⟩
    have hcomm := σ.commutes ⟨α, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton α)⟩
    have h1 : φ ⟨α, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton α)⟩ = z := by
      have heq_root : eQ ⟨α, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton α)⟩ =
          AdjoinRoot.root (minpoly ℚ α) := by
        rw [show (⟨α, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton α)⟩ : _) =
          IntermediateField.AdjoinSimple.gen ℚ α from rfl]
        exact IntermediateField.adjoinRootEquivAdjoin_symm_apply_gen ℚ hα_int_Q
      change φ0 (eQ ⟨α, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton α)⟩) = z
      rw [heq_root]
      dsimp only [φ0]
      exact AdjoinRoot.liftAlgHom_root _ _ _ _
    exact hcomm.trans h1
  -- Lower bound `Height.logHeight₁ α ≥ Real.log (pmahler P)`!
  have hH_ge_M : Real.log (pmahler P) ≤ Height.logHeight₁ α := by
    have hsum_emb : ∑ σ : K →+* ℂ, Real.posLog ‖σ α‖ =
        ∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * Real.posLog (w α) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := NumberField.InfinitePlace.mk)
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun w _ => ?_
      have hcard : (Finset.univ.filter (fun σ : K →+* ℂ => NumberField.InfinitePlace.mk σ = w)).card = w.mult :=
        NumberField.InfinitePlace.card_filter_mk_eq w
      calc ∑ σ ∈ Finset.univ.filter (fun σ : K →+* ℂ => NumberField.InfinitePlace.mk σ = w), Real.posLog ‖σ α‖
          = ∑ _σ ∈ Finset.univ.filter (fun σ : K →+* ℂ => NumberField.InfinitePlace.mk σ = w), Real.posLog (w α) :=
              Finset.sum_congr rfl fun σ hσ => by
                rw [← (Finset.mem_filter.mp hσ).2]; rfl
        _ = (w.mult : ℝ) * Real.posLog (w α) := by rw [Finset.sum_const, nsmul_eq_mul, hcard]
    have hlogM_eq : Real.log (pmahler P) =
        ∑ z ∈ (P.map (Int.castRingHom ℂ)).roots.toFinset, Real.posLog ‖z‖ := by
      have hnod := monic_irreducible_roots_nodup P hPmon hPirr
      unfold pmahler LehmerDobrowolski.mahler
      rw [hPmon.leadingCoeff, Int.cast_one, norm_one, one_mul,
        show ((P.map (Int.castRingHom ℂ)).roots.map (fun z : ℂ => max (1 : ℝ) ‖z‖)).prod =
          ∏ z ∈ (P.map (Int.castRingHom ℂ)).roots.toFinset, max (1 : ℝ) ‖z‖ by
            rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnod],
        Real.log_prod (fun z _ => (lt_of_lt_of_le zero_lt_one (le_max_left 1 _)).ne')]
      exact Finset.sum_congr rfl fun z _ => (Real.posLog_eq_log_max_one (norm_nonneg z)).symm
    have hsurj_le : ∑ z ∈ (P.map (Int.castRingHom ℂ)).roots.toFinset, Real.posLog ‖z‖ ≤
        ∑ σ : K →+* ℂ, Real.posLog ‖σ α‖ := by
      have hpick : ∀ z ∈ (P.map (Int.castRingHom ℂ)).roots.toFinset, ∃ σ : K →+* ℂ, σ α = z :=
        fun z hz => hroot_surj z (Multiset.mem_toFinset.mp hz)
      choose σof hσof using fun z : (P.map (Int.castRingHom ℂ)).roots.toFinset => hpick z.1 z.2
      rw [← Finset.sum_coe_sort ((P.map (Int.castRingHom ℂ)).roots.toFinset)]
      calc ∑ z : (P.map (Int.castRingHom ℂ)).roots.toFinset, Real.posLog ‖z.1‖
          = ∑ z : (P.map (Int.castRingHom ℂ)).roots.toFinset, Real.posLog ‖σof z α‖ :=
              Finset.sum_congr rfl fun z _ => by rw [hσof z]
        _ ≤ ∑ σ ∈ Finset.univ.image σof, Real.posLog ‖σ α‖ := by
              rw [Finset.sum_image (fun z₁ _ z₂ _ h => Subtype.ext (by rw [← hσof z₁, ← hσof z₂, h]))]
        _ ≤ ∑ σ : K →+* ℂ, Real.posLog ‖σ α‖ :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => Real.posLog_nonneg
    rw [NumberField.logHeight₁_eq]
    have hfin_nn : 0 ≤ ∑ᶠ v : NumberField.FinitePlace K, Real.posLog (v α) :=
      finsum_nonneg fun _ => Real.posLog_nonneg
    linarith [hlogM_eq, hsurj_le, hsum_emb]
  -- Conjugation-orbit lower bound on `Nat.card (InfinitePlace K)` when `P` has a real root!
  have hinf_lb_real : (∃ z ∈ (P.map (Int.castRingHom ℂ)).roots, z.im = 0) →
      d' ≤ 2 * Nat.card (NumberField.InfinitePlace K) - 1 := by
    rintro ⟨z₀, hz₀, hz₀_im⟩
    have hnod := monic_irreducible_roots_nodup P hPmon hPirr
    have hcard_roots : (P.map (Int.castRingHom ℂ)).roots.toFinset.card = d' := by
      rw [Multiset.toFinset_card_of_nodup hnod, monic_roots_card P hPmon]
    let Sw (w : NumberField.InfinitePlace K) : Finset ℂ := {w.embedding α, starRingEnd ℂ (w.embedding α)}
    have hcover : (P.map (Int.castRingHom ℂ)).roots.toFinset ⊆ Finset.univ.biUnion Sw := by
      intro z hz
      obtain ⟨σ, hσ⟩ := hroot_surj z (Multiset.mem_toFinset.mp hz)
      refine Finset.mem_biUnion.mpr ⟨NumberField.InfinitePlace.mk σ, Finset.mem_univ _, ?_⟩
      simp only [Sw, Finset.mem_insert, Finset.mem_singleton]
      rcases NumberField.InfinitePlace.embedding_mk_eq σ with h | h
      · left; rw [h, hσ]
      · right; rw [h]; change z = starRingEnd ℂ (starRingEnd ℂ (σ α)); simp [hσ]
    have hSw_le : ∀ w : NumberField.InfinitePlace K, (Sw w).card ≤ 2 := fun w =>
      (Finset.card_insert_le _ _).trans (by simp)
    obtain ⟨σ₀, hσ₀⟩ := hroot_surj z₀ hz₀
    let w₀ := NumberField.InfinitePlace.mk σ₀
    have hSw₀ : (Sw w₀).card ≤ 1 := by
      have heq : starRingEnd ℂ (w₀.embedding α) = w₀.embedding α := by
        rcases NumberField.InfinitePlace.embedding_mk_eq σ₀ with h | h
        · rw [h, hσ₀]; exact Complex.conj_eq_iff_im.mpr hz₀_im
        · rw [h]; change starRingEnd ℂ (starRingEnd ℂ (σ₀ α)) = starRingEnd ℂ (σ₀ α)
          rw [hσ₀, Complex.conj_conj, Complex.conj_eq_iff_im.mpr hz₀_im]
      simp [Sw, heq]
    have hsum_le : ∑ w : NumberField.InfinitePlace K, (Sw w).card ≤
        2 * Nat.card (NumberField.InfinitePlace K) - 1 := by
      have hsplit := Finset.add_sum_erase Finset.univ (fun w => (Sw w).card) (Finset.mem_univ w₀)
      have hrest : ∑ w ∈ Finset.univ.erase w₀, (Sw w).card ≤ 2 * (Nat.card (NumberField.InfinitePlace K) - 1) := by
        calc _ ≤ ∑ _w ∈ Finset.univ.erase w₀, 2 := Finset.sum_le_sum fun w _ => hSw_le w
          _ = 2 * (Finset.univ.erase w₀).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ = 2 * (Nat.card (NumberField.InfinitePlace K) - 1) := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Nat.card_eq_fintype_card]
      have hpos : 1 ≤ Nat.card (NumberField.InfinitePlace K) := Nat.card_pos
      omega
    exact hcard_roots ▸ (Finset.card_le_card hcover).trans ((Finset.card_biUnion_le).trans hsum_le)
  have h2inf : d' ≤ 2 * Nat.card (NumberField.InfinitePlace K) := by
    have hnod := monic_irreducible_roots_nodup P hPmon hPirr
    have hcard_roots : (P.map (Int.castRingHom ℂ)).roots.toFinset.card = d' := by
      rw [Multiset.toFinset_card_of_nodup hnod, monic_roots_card P hPmon]
    let Sw (w : NumberField.InfinitePlace K) : Finset ℂ := {w.embedding α, starRingEnd ℂ (w.embedding α)}
    have hcover : (P.map (Int.castRingHom ℂ)).roots.toFinset ⊆ Finset.univ.biUnion Sw := by
      intro z hz
      obtain ⟨σ, hσ⟩ := hroot_surj z (Multiset.mem_toFinset.mp hz)
      refine Finset.mem_biUnion.mpr ⟨NumberField.InfinitePlace.mk σ, Finset.mem_univ _, ?_⟩
      simp only [Sw, Finset.mem_insert, Finset.mem_singleton]
      rcases NumberField.InfinitePlace.embedding_mk_eq σ with h | h
      · left; rw [h, hσ]
      · right; rw [h]; change z = starRingEnd ℂ (starRingEnd ℂ (σ α)); simp [hσ]
    calc d' = (P.map (Int.castRingHom ℂ)).roots.toFinset.card := hcard_roots.symm
      _ ≤ ∑ w : NumberField.InfinitePlace K, (Sw w).card := (Finset.card_le_card hcover).trans Finset.card_biUnion_le
      _ ≤ ∑ _w : NumberField.InfinitePlace K, 2 := Finset.sum_le_sum fun w _ => (Finset.card_insert_le _ _).trans (by simp)
      _ = 2 * Nat.card (NumberField.InfinitePlace K) := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm, Finset.card_univ, Nat.card_eq_fintype_card]
  -- Case `d = 1`: `d' = 1`, `logHeight₁ α ≥ log (pmahler P) = log |a₀| ≥ log 2`!
  by_cases hd1 : d = 1
  · rw [if_pos hd1]
    have hd'1 : d' = 1 := by omega
    have hP_eq : P = Polynomial.X + Polynomial.C (P.coeff 0) := by
      ext k; match k with
      | 0 => simp
      | 1 =>
        have hlc : P.coeff 1 = 1 := by have h := hPmon.leadingCoeff; rwa [Polynomial.leadingCoeff, show P.natDegree = 1 from hd'1] at h
        rw [Polynomial.coeff_add, Polynomial.coeff_X_one, Polynomial.coeff_C_of_ne_zero (by omega), add_zero, hlc]
      | n + 2 =>
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < n + 2),
          Polynomial.coeff_add, Polynomial.coeff_X_of_ne_one (by omega),
          Polynomial.coeff_C_of_ne_zero (by omega), add_zero]
    have hc0_ge2 : 2 ≤ |P.coeff 0| := by
      by_contra hlt
      have h1 : |P.coeff 0| ≤ 1 := by omega
      have hM1 := mahler_eq_one_of_roots_le_one P hPmon fun z hz => by
        have hev := Polynomial.IsRoot.def.mp ((Polynomial.mem_roots (hPmon.map _).ne_zero).mp hz)
        rw [hP_eq] at hev
        simp only [Polynomial.map_add, Polynomial.map_X, Polynomial.map_C, Polynomial.eval_add,
          Polynomial.eval_X, Polynomial.eval_C] at hev
        rw [eq_neg_of_add_eq_zero_left hev, norm_neg]; change ‖(P.coeff 0 : ℂ)‖ ≤ 1
        rw [Complex.norm_intCast]; exact_mod_cast h1
      linarith
    have hr_mem : (-(P.coeff 0 : ℂ)) ∈ (P.map (Int.castRingHom ℂ)).roots := by
      rw [Polynomial.mem_roots (hPmon.map _).ne_zero, hP_eq]; simp
    have hM_ge2 : 2 ≤ pmahler P := by
      unfold pmahler LehmerDobrowolski.mahler
      rw [hPmon.leadingCoeff, Int.cast_one, norm_one, one_mul,
        ← Multiset.cons_erase hr_mem, Multiset.map_cons, Multiset.prod_cons]
      have hrest : 1 ≤ ((((P.map (Int.castRingHom ℂ)).roots.erase (-(P.coeff 0 : ℂ))).map
          (fun z : ℂ => max (1 : ℝ) ‖z‖))).prod := by
        have hgen : ∀ s : Multiset ℝ, (∀ x ∈ s, (1 : ℝ) ≤ x) → 1 ≤ s.prod := fun s h => by
          induction s using Multiset.induction_on with
          | empty => simp
          | cons u s ih => rw [Multiset.prod_cons]; nlinarith [h u (Multiset.mem_cons_self _ _), ih fun x hx => h x (Multiset.mem_cons_of_mem hx)]
        exact hgen _ fun x hx => by rcases Multiset.mem_map.mp hx with ⟨z, _, rfl⟩; exact le_max_left 1 ‖z‖
      have hn : 2 ≤ max (1 : ℝ) ‖-(P.coeff 0 : ℂ)‖ := by
        rw [norm_neg, Complex.norm_intCast]; exact (by exact_mod_cast hc0_ge2 : (2 : ℝ) ≤ _).trans (le_max_right _ _)
      nlinarith
    exact (Real.log_le_log (by norm_num) hM_ge2).trans hH_ge_M
  -- Case `d ≥ 2`: compare `(if r=1 then 1 else 2^r / C(2r,r)) / (log(3d))^3` to `mahlerLower d'`!
  rw [if_neg hd1]
  have hd2 : 2 ≤ d := by have := Module.finrank_pos (R := ℚ) (M := K); omega
  have hlog3d_pos : 0 < Real.log (3 * (d : ℝ)) := Real.log_pos (by
    have h2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
    linarith)
  have hml := log_mahler_ge_mahlerLower d' P rfl hPmon hPirr hd'_pos hM_gt1
  -- Special subcase: `d' = 6` and no real roots (`r ≥ 2`, `0.031 > (2/3) / (log 18)^3`)
  by_cases hd6_nr : d' = 6 ∧ ∀ z ∈ (P.map (Int.castRingHom ℂ)).roots, z.im ≠ 0
  · have h6nr := log_mahler_deg6_no_real P hPmon hPirr hd6_nr.1 hM_gt1 hd6_nr.2
    have hr2 : 2 ≤ r := by
      have : 3 ≤ Nat.card (NumberField.InfinitePlace K) := by omega
      omega
    have hM_le : (if r = 1 then (1 : ℝ) else (2 : ℝ) ^ r / (Nat.choose (2 * r) r : ℝ)) ≤ 2 / 3 := by
      rw [ite_eq_right (by omega)]
      exact (hM_anti hr2).trans (by rw [show Nat.choose (2 * 2) 2 = 6 by decide]; norm_num)
    have h18 : (2.89 : ℝ) ≤ Real.log 18 := by
      have h : Real.log 18 = Real.log 2 + 2 * Real.log 3 := by
        rw [show (18 : ℝ) = 2 * 3 ^ (2 : ℕ) by norm_num, Real.log_mul (by norm_num) (by norm_num),
          Real.log_pow]; push_cast; ring
      linarith [Real.log_two_gt_d9, Real.log_three_gt_d9]
    have hlog := h18.trans (Real.log_le_log (by norm_num) (by exact_mod_cast (show 18 ≤ 3 * d by omega) : (18 : ℝ) ≤ 3 * (d : ℝ)))
    have hcube := pow_le_pow_left₀ (by norm_num) hlog 3
    calc _ ≤ (2 / 3 : ℝ) / (Real.log (3 * (d : ℝ))) ^ 3 := div_le_div_of_nonneg_right hM_le (by positivity)
      _ ≤ (2 / 3 : ℝ) / (2.89 : ℝ) ^ 3 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hcube
      _ ≤ 0.031 := by norm_num
      _ ≤ Real.log (pmahler P) := h6nr
      _ ≤ Height.logHeight₁ α := hH_ge_M
  -- General subcase: show `(if r=1 then 1 else M_mult r) / (log(3d))^3 ≤ mahlerLower d'`!
  -- Handle odd `d' ≥ 7` directly via Smyth!
  by_cases h5 : d' ≤ 5
  · refine le_trans ?_ (hml.trans hH_ge_M)
    rw [mahlerLower, ite_eq_left h5]
    have h6 : (1.79 : ℝ) ≤ Real.log 6 := by
      have : Real.log 6 = Real.log 2 + Real.log 3 := by rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
      linarith [Real.log_two_gt_d9, Real.log_three_gt_d9]
    have hlog := h6.trans (Real.log_le_log (by norm_num) (by exact_mod_cast (show 6 ≤ 3 * d by omega) : (6 : ℝ) ≤ 3 * (d : ℝ)))
    have hcube := pow_le_pow_left₀ (by norm_num) hlog 3
    calc _ ≤ 1 / (Real.log (3 * (d : ℝ))) ^ 3 := div_le_div_of_nonneg_right hM_le1 (by positivity)
      _ ≤ 1 / (1.79 : ℝ) ^ 3 := one_div_le_one_div_of_le (by norm_num) hcube
      _ ≤ 0.18 := by norm_num
  by_cases hodd : Odd d'
  · have hQ0 : P.eval 0 ≠ 0 := by
      intro h0; obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr h0
      simp only [map_zero, sub_zero] at hq
      rcases hPirr.isUnit_or_isUnit hq with hu | hu
      · exact not_isUnit_X_int hu
      · have hq0 := Polynomial.natDegree_eq_zero_of_isUnit hu
        have hqne : q ≠ 0 := fun hz => hPirr.ne_zero (by rw [hq, hz, mul_zero])
        have : P.natDegree = 1 := by rw [hq, Polynomial.natDegree_mul Polynomial.X_ne_zero hqne, Polynomial.natDegree_X, hq0]
        omega
    have hnr := not_recip_of_odd_deg P hPirr (by omega) hodd
    have hsmyth := log_mahler_ge_of_nonrecip P hPmon.ne_zero hQ0 hnr.1 hnr.2
    have h6 : (1.79 : ℝ) ≤ Real.log 6 := by
      have : Real.log 6 = Real.log 2 + Real.log 3 := by rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
      linarith [Real.log_two_gt_d9, Real.log_three_gt_d9]
    have hlog := h6.trans (Real.log_le_log (by norm_num) (by exact_mod_cast (show 6 ≤ 3 * d by omega) : (6 : ℝ) ≤ 3 * (d : ℝ)))
    have hcube := pow_le_pow_left₀ (by norm_num) hlog 3
    exact ((div_le_div_of_nonneg_right hM_le1 (by positivity)).trans (one_div_le_one_div_of_le (by norm_num) hcube)).trans ((show (1 : ℝ) / (1.79 : ℝ) ^ 3 ≤ 0.28 by norm_num).trans (hsmyth.trans hH_ge_M))
  have hlog18 : (2.89 : ℝ) ≤ Real.log 18 := by
    have : Real.log 18 = Real.log 2 + 2 * Real.log 3 := by
      rw [show (18 : ℝ) = 2 * 3 ^ (2 : ℕ) by norm_num, Real.log_mul (by norm_num) (by norm_num),
        Real.log_pow]; push_cast; ring
    linarith [Real.log_two_gt_d9, Real.log_three_gt_d9]
  by_cases h7 : d' ≤ 7
  · have hd'6 : d' = 6 := by rcases Nat.not_odd_iff_even.mp hodd with ⟨m, hm⟩; omega
    have hreal : ∃ z ∈ (P.map (Int.castRingHom ℂ)).roots, z.im = 0 := by
      by_contra hno; push Not at hno; exact hd6_nr ⟨hd'6, hno⟩
    have hr3 : 3 ≤ r := by
      have hbd := hinf_lb_real hreal
      omega
    have hM_le : (if r = 1 then (1 : ℝ) else (2 : ℝ) ^ r / (Nat.choose (2 * r) r : ℝ)) ≤ 0.4 := by
      rw [ite_eq_right (by omega)]; exact (hM_anti hr3).trans (by rw [show Nat.choose (2 * 3) 3 = 20 by decide]; norm_num)
    refine le_trans ?_ (hml.trans hH_ge_M)
    rw [mahlerLower, ite_eq_right h5, ite_eq_left h7]
    have hlog := hlog18.trans (Real.log_le_log (by norm_num) (by exact_mod_cast (show 18 ≤ 3 * d by omega) : (18 : ℝ) ≤ 3 * (d : ℝ)))
    calc _ ≤ 0.4 / (Real.log (3 * (d : ℝ))) ^ 3 := div_le_div_of_nonneg_right hM_le (by positivity)
      _ ≤ 0.4 / (2.89 : ℝ) ^ 3 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (pow_le_pow_left₀ (by norm_num) hlog 3)
      _ ≤ 0.0166 := by norm_num
  by_cases h9 : d' ≤ 9
  · have hr3 : 3 ≤ r := by omega
    have hM_le : (if r = 1 then (1 : ℝ) else (2 : ℝ) ^ r / (Nat.choose (2 * r) r : ℝ)) ≤ 0.4 := by
      rw [ite_eq_right (by omega)]; exact (hM_anti hr3).trans (by rw [show Nat.choose (2 * 3) 3 = 20 by decide]; norm_num)
    refine le_trans ?_ (hml.trans hH_ge_M)
    rw [mahlerLower, ite_eq_right h5, ite_eq_right h7, ite_eq_left h9]
    have h24 : (3.178 : ℝ) ≤ Real.log 24 := by
      have : Real.log 24 = 3 * Real.log 2 + Real.log 3 := by
        rw [show (24 : ℝ) = 2 ^ (3 : ℕ) * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num),
          Real.log_pow]; push_cast; ring
      linarith [Real.log_two_gt_d9, Real.log_three_gt_d9]
    have hlog := h24.trans (Real.log_le_log (by norm_num) (by exact_mod_cast (show 24 ≤ 3 * d by omega) : (24 : ℝ) ≤ 3 * (d : ℝ)))
    calc _ ≤ 0.4 / (Real.log (3 * (d : ℝ))) ^ 3 := div_le_div_of_nonneg_right hM_le (by positivity)
      _ ≤ 0.4 / (3.178 : ℝ) ^ 3 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (pow_le_pow_left₀ (by norm_num) hlog 3)
      _ ≤ 0.0125 := by norm_num
  by_cases h11 : d' ≤ 11
  · have hr4 : 4 ≤ r := by omega
    have hM_le : (if r = 1 then (1 : ℝ) else (2 : ℝ) ^ r / (Nat.choose (2 * r) r : ℝ)) ≤ 16 / 70 := by
      rw [ite_eq_right (by omega)]; exact (hM_anti hr4).trans (by rw [show Nat.choose (2 * 4) 4 = 70 by decide]; norm_num)
    refine le_trans ?_ (hml.trans hH_ge_M)
    rw [mahlerLower, ite_eq_right h5, ite_eq_right h7, ite_eq_right h9, ite_eq_left h11]
    have h30 : (3.40 : ℝ) ≤ Real.log 30 := by
      have h1 := Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (15 : ℝ) ≠ 0)
      have h2 := Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) (by norm_num : (5 : ℝ) ≠ 0)
      have : Real.log 30 = Real.log 2 + Real.log 3 + Real.log 5 := by
        rw [show (30 : ℝ) = 2 * 15 by norm_num, h1, show (15 : ℝ) = 3 * 5 by norm_num, h2]; ring
      linarith [Real.log_two_gt_d9, Real.log_three_gt_d9, Real.log_five_gt_d9]
    have hlog := h30.trans (Real.log_le_log (by norm_num) (by exact_mod_cast (show 30 ≤ 3 * d by omega) : (30 : ℝ) ≤ 3 * (d : ℝ)))
    calc _ ≤ (16 / 70 : ℝ) / (Real.log (3 * (d : ℝ))) ^ 3 := div_le_div_of_nonneg_right hM_le (by positivity)
      _ ≤ (16 / 70 : ℝ) / (3.40 : ℝ) ^ 3 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (pow_le_pow_left₀ (by norm_num) hlog 3)
      _ ≤ 0.0059 := by norm_num
  by_cases h199 : d' ≤ 199
  · have hr5 : 5 ≤ r := by omega
    have hM_le : (if r = 1 then (1 : ℝ) else (2 : ℝ) ^ r / (Nat.choose (2 * r) r : ℝ)) ≤ 32 / 252 := by
      rw [ite_eq_right (by omega)]; exact (hM_anti hr5).trans (by rw [show Nat.choose (2 * 5) 5 = 252 by decide]; norm_num)
    refine le_trans ?_ (hml.trans hH_ge_M)
    rw [mahlerLower, ite_eq_right h5, ite_eq_right h7, ite_eq_right h9, ite_eq_right h11, ite_eq_left h199]
    have h36 : (3.58 : ℝ) ≤ Real.log 36 := by
      have : Real.log 36 = 2 * Real.log 2 + 2 * Real.log 3 := by
        rw [show (36 : ℝ) = 2 ^ (2 : ℕ) * 3 ^ (2 : ℕ) by norm_num, Real.log_mul (by norm_num) (by norm_num),
          Real.log_pow, Real.log_pow]; push_cast; ring
      linarith [Real.log_two_gt_d9, Real.log_three_gt_d9]
    have hlog := h36.trans (Real.log_le_log (by norm_num) (by exact_mod_cast (show 36 ≤ 3 * d by omega) : (36 : ℝ) ≤ 3 * (d : ℝ)))
    calc _ ≤ (32 / 252 : ℝ) / (Real.log (3 * (d : ℝ))) ^ 3 := div_le_div_of_nonneg_right hM_le (by positivity)
      _ ≤ (32 / 252 : ℝ) / (3.58 : ℝ) ^ 3 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (pow_le_pow_left₀ (by norm_num) hlog 3)
      _ ≤ 0.0039 := by norm_num
  · refine le_trans ?_ (hml.trans hH_ge_M)
    rw [mahlerLower, ite_eq_right h5, ite_eq_right h7, ite_eq_right h9, ite_eq_right h11, ite_eq_right h199]
    have hd'200 : (200 : ℝ) ≤ (d' : ℝ) := by exact_mod_cast (show 200 ≤ d' by omega)
    have hlog := Real.log_le_log (by linarith)
      (by exact_mod_cast (Nat.mul_le_mul_left 3 hd'_le) : 3 * (d' : ℝ) ≤ 3 * (d : ℝ))
    have hpos : 0 < Real.log (3 * (d' : ℝ)) := Real.log_pos (by linarith)
    exact (div_le_div_of_nonneg_right hM_le1 (by positivity)).trans
      (one_div_le_one_div_of_le (pow_pos hpos 3) (pow_le_pow_left₀ hpos.le hlog 3))

end UnitReducedCoordinates
