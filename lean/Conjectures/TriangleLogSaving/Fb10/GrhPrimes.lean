import Mathlib
import Main
import Conjectures.Goldbach.GrhProgressionError

namespace Fb10
noncomputable section

open scoped BigOperators Classical ArithmeticFunction.vonMangoldt
open Finset Filter

/-- Direct GRH progression bound from `Main.LFunction_eq_zero_re` and `GrhProgressionError`. -/
theorem grh_ap_error :
    ∃ C : ℝ, 0 < C ∧ ∀ q a X : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ X →
      |(∑ k ∈ (Finset.range (X + 1)).filter (fun k => k % q = a % q), Λ k) -
        (X : ℝ) / (q.totient : ℝ)| ≤
        C * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2 :=
  Conjectures.Goldbach.GrhProgressionError LFunction_eq_zero_re

/-- GRH progression bound on `Ioc u v` for any `u ≤ v`, `2 ≤ v`. -/
lemma grh_ap_Ioc_error {C : ℝ} (hC : 0 < C)
    (hAP : ∀ q a X : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ X →
      |(∑ k ∈ (Finset.range (X + 1)).filter (fun k => k % q = a % q), Λ k) -
        (X : ℝ) / (q.totient : ℝ)| ≤
        C * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2)
    {q a u v : ℕ} (hq : 0 < q) (ha : Nat.Coprime a q) (huv : u ≤ v) (hv : 2 ≤ v) :
    |(∑ k ∈ (Finset.Ioc u v).filter (fun k => k % q = a % q), Λ k) -
      ((v - u : ℕ) : ℝ) / (q.totient : ℝ)| ≤
      (2 * C + 2) * Real.sqrt (v : ℝ) * (Real.log (2 * (q : ℝ) * (v : ℝ))) ^ 2 := by
  have hsum_diff :
      (∑ k ∈ (Finset.Ioc u v).filter (fun k => k % q = a % q), Λ k) =
        (∑ k ∈ (Finset.range (v + 1)).filter (fun k => k % q = a % q), Λ k) -
        (∑ k ∈ (Finset.range (u + 1)).filter (fun k => k % q = a % q), Λ k) := by
    have hunion : (Finset.range (v + 1)).filter (fun k => k % q = a % q) =
        (Finset.range (u + 1)).filter (fun k => k % q = a % q) ∪
          (Finset.Ioc u v).filter (fun k => k % q = a % q) := by
      ext k
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
      constructor
      · rintro ⟨hk, hm⟩
        by_cases hku : k ≤ u
        · exact Or.inl ⟨by omega, hm⟩
        · exact Or.inr ⟨⟨by omega, by omega⟩, hm⟩
      · rintro (⟨hk, hm⟩ | ⟨⟨_, hk⟩, hm⟩)
        · exact ⟨by omega, hm⟩
        · exact ⟨by omega, hm⟩
    have hdisj : Disjoint ((Finset.range (u + 1)).filter (fun k => k % q = a % q))
        ((Finset.Ioc u v).filter (fun k => k % q = a % q)) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hk1).1
      have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hk2).1).1
      omega
    have hadd := Finset.sum_union hdisj (f := fun k => Λ k)
    rw [← hunion] at hadd
    linarith
  rw [hsum_diff, Nat.cast_sub huv, sub_div]
  have hrew :
      (∑ k ∈ (range (v + 1)).filter (fun k => k % q = a % q), Λ k) -
      (∑ k ∈ (range (u + 1)).filter (fun k => k % q = a % q), Λ k) -
      ((v : ℝ) / (q.totient : ℝ) - (u : ℝ) / (q.totient : ℝ)) =
      ((∑ k ∈ (range (v + 1)).filter (fun k => k % q = a % q), Λ k) - (v : ℝ) / (q.totient : ℝ)) -
      ((∑ k ∈ (range (u + 1)).filter (fun k => k % q = a % q), Λ k) - (u : ℝ) / (q.totient : ℝ)) := by
    ring
  rw [hrew]
  have hv_err := hAP q a v hq ha hv
  have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hvR : (2 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv
  have hLge1 : 1 ≤ Real.log (2 * (q : ℝ) * (v : ℝ)) := by
    have h4 : (4 : ℝ) ≤ 2 * (q : ℝ) * (v : ℝ) := by nlinarith
    have hlog4 : 1 ≤ Real.log 4 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      linarith [Real.exp_one_lt_d9]
    exact hlog4.trans (Real.log_le_log (by norm_num) h4)
  have hLsq1 : 1 ≤ (Real.log (2 * (q : ℝ) * (v : ℝ))) ^ 2 := by nlinarith
  have hsqv1 : 1 ≤ Real.sqrt (v : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith
  have hu_err : |(∑ k ∈ (range (u + 1)).filter (fun k => k % q = a % q), Λ k) -
      (u : ℝ) / (q.totient : ℝ)| ≤
      (C + 2) * Real.sqrt (v : ℝ) * (Real.log (2 * (q : ℝ) * (v : ℝ))) ^ 2 := by
    by_cases hu2 : 2 ≤ u
    · have h1 := hAP q a u hq ha hu2
      have huR : (2 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu2
      have hsq : Real.sqrt (u : ℝ) ≤ Real.sqrt (v : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast huv)
      have hlog : Real.log (2 * (q : ℝ) * (u : ℝ)) ≤ Real.log (2 * (q : ℝ) * (v : ℝ)) :=
        Real.log_le_log (by positivity) (by gcongr)
      have hlog_nn : 0 ≤ Real.log (2 * (q : ℝ) * (u : ℝ)) :=
        Real.log_nonneg (by nlinarith)
      calc |(∑ k ∈ (range (u + 1)).filter (fun k => k % q = a % q), Λ k) -
              (u : ℝ) / (q.totient : ℝ)|
          ≤ C * Real.sqrt (u : ℝ) * (Real.log (2 * (q : ℝ) * (u : ℝ))) ^ 2 := h1
        _ ≤ C * Real.sqrt (v : ℝ) * (Real.log (2 * (q : ℝ) * (v : ℝ))) ^ 2 := by gcongr
        _ ≤ (C + 2) * Real.sqrt (v : ℝ) * (Real.log (2 * (q : ℝ) * (v : ℝ))) ^ 2 := by
            have : 0 ≤ Real.sqrt (v : ℝ) * (Real.log (2 * (q : ℝ) * (v : ℝ))) ^ 2 := by positivity
            nlinarith
    · have hu_le1 : u ≤ 1 := by omega
      have hsum0 : ∑ k ∈ (range (u + 1)).filter (fun k => k % q = a % q), Λ k = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hk2 : k ≤ 1 := by have := mem_range.mp (mem_filter.mp hk).1; omega
        interval_cases k <;> simp
      rw [hsum0, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
      have htot : (1 : ℝ) ≤ (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
      have hdiv_le : (u : ℝ) / (q.totient : ℝ) ≤ 1 := by
        calc (u : ℝ) / (q.totient : ℝ) ≤ 1 / 1 :=
              div_le_div₀ zero_le_one (by exact_mod_cast hu_le1) zero_lt_one htot
          _ = 1 := by norm_num
      have hprod : 1 ≤ Real.sqrt (v : ℝ) * (Real.log (2 * (q : ℝ) * (v : ℝ))) ^ 2 :=
        one_le_mul_of_one_le_of_one_le hsqv1 hLsq1
      nlinarith
  calc _ ≤ |(∑ k ∈ (range (v + 1)).filter (fun k => k % q = a % q), Λ k) - (v : ℝ) / (q.totient : ℝ)| +
           |(∑ k ∈ (range (u + 1)).filter (fun k => k % q = a % q), Λ k) - (u : ℝ) / (q.totient : ℝ)| :=
         abs_sub _ _
    _ ≤ C * Real.sqrt (v : ℝ) * (Real.log (2 * (q : ℝ) * (v : ℝ))) ^ 2 +
        (C + 2) * Real.sqrt (v : ℝ) * (Real.log (2 * (q : ℝ) * (v : ℝ))) ^ 2 := by
         exact add_le_add hv_err hu_err
    _ = (2 * C + 2) * Real.sqrt (v : ℝ) * (Real.log (2 * (q : ℝ) * (v : ℝ))) ^ 2 := by ring

/-- GRH Chebyshev ψ bound (`q = 1, a = 0`). -/
lemma grh_psi_error {C : ℝ}
    (hAP : ∀ q a X : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ X →
      |(∑ k ∈ (Finset.range (X + 1)).filter (fun k => k % q = a % q), Λ k) -
        (X : ℝ) / (q.totient : ℝ)| ≤
        C * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2)
    {X : ℕ} (hX : 2 ≤ X) :
    |(∑ k ∈ Finset.range (X + 1), Λ k) - (X : ℝ)| ≤
      C * Real.sqrt (X : ℝ) * (Real.log (2 * (X : ℝ))) ^ 2 := by
  have h1 := hAP 1 0 X one_pos (Nat.coprime_zero_left 1 |>.mpr rfl) hX
  simpa [Nat.mod_one] using h1

/-- Bound on `∑ Λ(k)` over `k ∈ Ioc u v` not coprime to `q`. -/
lemma sum_vonMangoldt_noncoprime_le {q u v : ℕ} (hq : 1 ≤ q) (hv : 2 ≤ v) :
    ∑ k ∈ (Finset.Ioc u v).filter (fun k => ¬ Nat.Coprime k q), Λ k ≤
      2 * (q : ℝ) * (Real.log (v : ℝ)) ^ 2 := by
  have hlogv_pos : 0 < Real.log (v : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < v by omega))
  set S := (Finset.Ioc u v).filter (fun k => ¬ Nat.Coprime k q ∧ Λ k ≠ 0)
  have hS_sub : S ⊆ ((Finset.Icc 2 q) ×ˢ (Finset.Icc 1 (Nat.log 2 v))).image
      (fun pr => pr.1 ^ pr.2) := by
    intro k hk
    rcases mem_filter.mp hk with ⟨hkI, hnc, hlam⟩
    have hkv : k ≤ v := (mem_Ioc.mp hkI).2
    have hpp : IsPrimePow k := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hlam
    obtain ⟨p, m, hp, hm, hpm⟩ := (isPrimePow_nat_iff k).mp hpp
    have hp_dvd_q : p ∣ q := by
      by_contra hnd
      have hcop_p : Nat.Coprime p q := hp.coprime_iff_not_dvd.mpr hnd
      exact hnc (hpm ▸ hcop_p.pow_left m)
    have hp_le_q : p ≤ q := Nat.le_of_dvd (by omega) hp_dvd_q
    have h2m : 2 ^ m ≤ v := (Nat.pow_le_pow_left hp.two_le m).trans (hpm.le.trans hkv)
    have hm_le : m ≤ Nat.log 2 v := Nat.le_log_of_pow_le (by norm_num) h2m
    exact mem_image.mpr ⟨(p, m), mem_product.mpr ⟨mem_Icc.mpr ⟨hp.two_le, hp_le_q⟩,
      mem_Icc.mpr ⟨hm, hm_le⟩⟩, hpm⟩
  have hcard : (S.card : ℝ) ≤ 2 * (q : ℝ) * Real.log (v : ℝ) := by
    have hc : S.card ≤ q * Nat.log 2 v := by
      calc S.card ≤ (((Icc 2 q) ×ˢ (Icc 1 (Nat.log 2 v))).image (fun pr => pr.1 ^ pr.2)).card :=
            card_le_card hS_sub
        _ ≤ ((Icc 2 q) ×ˢ (Icc 1 (Nat.log 2 v))).card := card_image_le
        _ = (Icc 2 q).card * (Icc 1 (Nat.log 2 v)).card := card_product _ _
        _ ≤ q * Nat.log 2 v := by
            rw [Nat.card_Icc, Nat.card_Icc]
            exact Nat.mul_le_mul (by omega) (by omega)
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hnl : (Nat.log 2 v : ℝ) ≤ 2 * Real.log (v : ℝ) := by
      have hpow : (2 : ℝ) ^ (Nat.log 2 v) ≤ (v : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      have hl := Real.log_le_log (by positivity) hpow
      rw [Real.log_pow] at hl
      nlinarith
    calc (S.card : ℝ) ≤ (q : ℝ) * (Nat.log 2 v : ℝ) := by exact_mod_cast hc
      _ ≤ (q : ℝ) * (2 * Real.log (v : ℝ)) := by gcongr
      _ = 2 * (q : ℝ) * Real.log (v : ℝ) := by ring
  have hrew : ∑ k ∈ (Finset.Ioc u v).filter (fun k => ¬ Nat.Coprime k q), Λ k =
      ∑ k ∈ S, Λ k := by
    symm
    refine Finset.sum_subset (fun k hk => by
      rcases mem_filter.mp hk with ⟨h1, h2, _⟩
      exact mem_filter.mpr ⟨h1, h2⟩) ?_
    intro k hk hnot
    by_contra hne
    exact hnot (mem_filter.mpr ⟨(mem_filter.mp hk).1, (mem_filter.mp hk).2, hne⟩)
  rw [hrew]
  calc ∑ k ∈ S, Λ k
      ≤ ∑ _k ∈ S, Real.log (v : ℝ) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hkI := mem_Ioc.mp (mem_filter.mp hk).1
        have hk1 : 1 ≤ k := by omega
        exact ArithmeticFunction.vonMangoldt_le_log.trans
          (Real.log_le_log (by exact_mod_cast hk1) (by exact_mod_cast hkI.2))
    _ = (S.card : ℝ) * Real.log (v : ℝ) := by simp [nsmul_eq_mul]
    _ ≤ (2 * (q : ℝ) * Real.log (v : ℝ)) * Real.log (v : ℝ) := by gcongr
    _ = 2 * (q : ℝ) * (Real.log (v : ℝ)) ^ 2 := by ring

/-- Elementary divisor-sum average: `∑_{n ∈ Ico X (2X)} τ(n) ≤ 2X (1 + log(2X))`. -/
lemma sum_divisors_card_Ico_le {X : ℕ} (hX : 1 ≤ X) :
    ∑ n ∈ Finset.Ico X (2 * X), (n.divisors.card : ℝ) ≤
      2 * (X : ℝ) * (1 + Real.log (2 * (X : ℝ))) := by
  have hswap : ∑ n ∈ Finset.Ico X (2 * X), n.divisors.card ≤
      ∑ d ∈ Finset.Icc 1 (2 * X), (2 * X) / d := by
    calc ∑ n ∈ Finset.Ico X (2 * X), n.divisors.card
        = ∑ n ∈ Finset.Ico X (2 * X), ∑ d ∈ Finset.Icc 1 (2 * X), if d ∣ n then 1 else 0 := by
          refine Finset.sum_congr rfl fun n hn => ?_
          have hn1 : 1 ≤ n := by have := (mem_Ico.mp hn).1; omega
          have hn2 : n ≤ 2 * X := by have := (mem_Ico.mp hn).2; omega
          rw [← Finset.card_filter]
          congr 1; ext d
          simp only [Nat.mem_divisors, mem_filter, mem_Icc]
          constructor
          · rintro ⟨hd, _⟩
            exact ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega), (Nat.le_of_dvd (by omega) hd).trans hn2⟩, hd⟩
          · rintro ⟨_, hd⟩
            exact ⟨hd, by omega⟩
      _ = ∑ d ∈ Finset.Icc 1 (2 * X), ∑ n ∈ Finset.Ico X (2 * X), if d ∣ n then 1 else 0 :=
          Finset.sum_comm
      _ ≤ ∑ d ∈ Finset.Icc 1 (2 * X), ∑ n ∈ Finset.Ioc 0 (2 * X), if d ∣ n then 1 else 0 := by
          refine Finset.sum_le_sum fun d _ => Finset.sum_le_sum_of_subset fun n hn => ?_
          have := mem_Ico.mp hn; exact mem_Ioc.mpr ⟨by omega, by omega⟩
      _ = ∑ d ∈ Finset.Icc 1 (2 * X), (2 * X) / d := by
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [← Finset.card_filter, Nat.Ioc_filter_dvd_card_eq_div]
  have hharm : ∑ d ∈ Finset.Icc 1 (2 * X), (1 : ℝ) / (d : ℝ) ≤ 1 + Real.log (2 * (X : ℝ)) := by
    have hind : ∀ N : ℕ, 1 ≤ N →
        ∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / (d : ℝ) ≤ 1 + Real.log (N : ℝ) := by
      intro N hN
      induction N, hN using Nat.le_induction with
      | base => simp
      | succ k hk ih =>
        have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext d; simp only [mem_Icc, mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp)]
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
        have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
          rw [← Real.log_div (by positivity) hk_pos.ne']
          have h1 := Real.one_sub_inv_le_log_of_pos
            (div_pos (show (0 : ℝ) < ((k + 1 : ℕ) : ℝ) by positivity) hk_pos)
          have heq : 1 - (((k + 1 : ℕ) : ℝ) / (k : ℝ))⁻¹ = 1 / ((k + 1 : ℕ) : ℝ) := by
            push_cast; field_simp; ring
          linarith
        linarith
    simpa [Nat.cast_mul, Nat.cast_ofNat] using hind (2 * X) (by omega)
  calc ∑ n ∈ Finset.Ico X (2 * X), (n.divisors.card : ℝ)
      = ((∑ n ∈ Finset.Ico X (2 * X), n.divisors.card : ℕ) : ℝ) := by push_cast; rfl
    _ ≤ ((∑ d ∈ Finset.Icc 1 (2 * X), (2 * X) / d : ℕ) : ℝ) := by exact_mod_cast hswap
    _ = ∑ d ∈ Finset.Icc 1 (2 * X), (((2 * X) / d : ℕ) : ℝ) := by push_cast; rfl
    _ ≤ ∑ d ∈ Finset.Icc 1 (2 * X), (2 * (X : ℝ)) * ((1 : ℝ) / (d : ℝ)) := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (mem_Icc.mp hd).1
        rw [mul_one_div, le_div_iff₀ hd_pos]
        exact_mod_cast Nat.div_mul_le_self (2 * X) d
    _ = 2 * (X : ℝ) * ∑ d ∈ Finset.Icc 1 (2 * X), (1 : ℝ) / (d : ℝ) := by rw [← Finset.mul_sum]
    _ ≤ 2 * (X : ℝ) * (1 + Real.log (2 * (X : ℝ))) := by gcongr

/-- Markov bound on the set of `n ∈ [X, 2X)` with large divisor count `τ(n) > X^(1/200)`. -/
lemma card_large_divisors_le {X : ℕ} (hX : 16 ≤ X) :
    (((Finset.Ico X (2 * X)).filter (fun n => (X : ℝ) ^ (1 / 200 : ℝ) < (n.divisors.card : ℝ))).card : ℝ) ≤
      4 * (X : ℝ) ^ (199 / 200 : ℝ) * Real.log (2 * (X : ℝ)) := by
  set S := (Finset.Ico X (2 * X)).filter (fun n => (X : ℝ) ^ (1 / 200 : ℝ) < (n.divisors.card : ℝ))
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hpow_pos : 0 < (X : ℝ) ^ (1 / 200 : ℝ) := Real.rpow_pos_of_pos hX_pos _
  have hmarkov : (S.card : ℝ) * (X : ℝ) ^ (1 / 200 : ℝ) ≤
      ∑ n ∈ Finset.Ico X (2 * X), (n.divisors.card : ℝ) := by
    calc (S.card : ℝ) * (X : ℝ) ^ (1 / 200 : ℝ)
        = ∑ _n ∈ S, (X : ℝ) ^ (1 / 200 : ℝ) := by simp [nsmul_eq_mul]
      _ ≤ ∑ n ∈ S, (n.divisors.card : ℝ) :=
          Finset.sum_le_sum fun n hn => le_of_lt (mem_filter.mp hn).2
      _ ≤ ∑ n ∈ Finset.Ico X (2 * X), (n.divisors.card : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.cast_nonneg _)
  have hlog1 : 1 ≤ Real.log (2 * (X : ℝ)) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have : (32 : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast (show 32 ≤ 2 * X by omega)
    linarith [Real.exp_one_lt_d9]
  have htot := hmarkov.trans (sum_divisors_card_Ico_le (by omega))
  rw [← le_div_iff₀ hpow_pos] at htot
  have hdiv_pow : (X : ℝ) / (X : ℝ) ^ (1 / 200 : ℝ) = (X : ℝ) ^ (199 / 200 : ℝ) := by
    calc (X : ℝ) / (X : ℝ) ^ (1 / 200 : ℝ)
        = (X : ℝ) ^ (1 : ℝ) / (X : ℝ) ^ (1 / 200 : ℝ) := by rw [Real.rpow_one]
      _ = (X : ℝ) ^ ((1 : ℝ) - 1 / 200) := (Real.rpow_sub hX_pos _ _).symm
      _ = (X : ℝ) ^ (199 / 200 : ℝ) := by norm_num
  calc (S.card : ℝ)
      ≤ 2 * (X : ℝ) * (1 + Real.log (2 * (X : ℝ))) / (X : ℝ) ^ (1 / 200 : ℝ) := htot
    _ ≤ 2 * (X : ℝ) * (2 * Real.log (2 * (X : ℝ))) / (X : ℝ) ^ (1 / 200 : ℝ) := by gcongr; linarith
    _ = 4 * ((X : ℝ) / (X : ℝ) ^ (1 / 200 : ℝ)) * Real.log (2 * (X : ℝ)) := by ring
    _ = 4 * (X : ℝ) ^ (199 / 200 : ℝ) * Real.log (2 * (X : ℝ)) := by rw [hdiv_pow]

/-- Discrete Abel summation for `∑_{n ∈ Ioc L R} (f n - 1) * φ n` when `φ` is decreasing. -/
lemma abel_sum_decreasing_le {L R : ℕ} (hLR : L ≤ R) (f : ℕ → ℝ) (φ : ℕ → ℝ)
    (hφ_nn : ∀ n, L ≤ n → n ≤ R → 0 ≤ φ n)
    (hφ_anti : ∀ n, L ≤ n → n < R → φ (n + 1) ≤ φ n)
    {M : ℝ} (hM : 0 ≤ M)
    (hE : ∀ n, L ≤ n → n ≤ R → |(∑ k ∈ Finset.range (n + 1), f k) - (n : ℝ)| ≤ M) :
    |∑ n ∈ Finset.Ioc L R, (f n - 1) * φ n| ≤ 2 * M * φ L := by
  let E : ℕ → ℝ := fun n => (∑ k ∈ Finset.range (n + 1), f k) - (n : ℝ)
  have hstep : ∀ n : ℕ, E (n + 1) - E n = f (n + 1) - 1 := by
    intro n; dsimp [E]; rw [Finset.sum_range_succ]; push_cast; ring
  have htel : ∀ m : ℕ, 1 ≤ m →
      ∑ n ∈ Finset.Ioc L (L + m), (f n - 1) * φ n =
        E (L + m) * φ (L + m) - E L * φ (L + 1) +
          ∑ k ∈ Finset.Ico (L + 1) (L + m), E k * (φ k - φ (k + 1)) := by
    intro m hm
    induction m with
    | zero => omega
    | succ r ih =>
      by_cases hr : r = 0
      · subst hr
        have hIoc : Finset.Ioc L (L + 1) = {L + 1} := by
          ext n; simp only [mem_Ioc, mem_singleton]; omega
        rw [hIoc, Finset.sum_singleton, Finset.Ico_self, Finset.sum_empty, add_zero]
        have := hstep L
        linarith [show (f (L + 1) - 1) * φ (L + 1) = (E (L + 1) - E L) * φ (L + 1) by rw [this]]
      · have hr1 : 1 ≤ r := by omega
        have hIoc_s : Finset.Ioc L (L + (r + 1)) = insert (L + r + 1) (Finset.Ioc L (L + r)) := by
          ext n; simp only [mem_Ioc, mem_insert]; omega
        have hIco_s : Finset.Ico (L + 1) (L + (r + 1)) =
            insert (L + r) (Finset.Ico (L + 1) (L + r)) := by
          ext n; simp only [mem_Ico, mem_insert]; omega
        rw [hIoc_s, Finset.sum_insert (by simp), ih hr1, hIco_s, Finset.sum_insert (by simp),
          show L + (r + 1) = L + r + 1 by omega]
        have hs := hstep (L + r)
        linarith [show (f (L + r + 1) - 1) * φ (L + r + 1) =
          (E (L + r + 1) - E (L + r)) * φ (L + r + 1) by rw [hs]]
  by_cases hEq : L = R
  · subst hEq; simp only [Ioc_self, sum_empty, abs_zero]
    have := hφ_nn L le_rfl le_rfl; positivity
  · set m := R - L
    have hm : 1 ≤ m := by omega
    have hLm : L + m = R := by omega
    rw [← hLm, htel m hm]
    have hsum_tel : ∀ r : ℕ, 1 ≤ r →
        φ (L + r) + ∑ k ∈ Finset.Ico (L + 1) (L + r), (φ k - φ (k + 1)) = φ (L + 1) := by
      intro r hr
      induction r with
      | zero => omega
      | succ k ih =>
        by_cases hk : k = 0
        · subst hk; simp
        · have hIco_s : Finset.Ico (L + 1) (L + (k + 1)) =
              insert (L + k) (Finset.Ico (L + 1) (L + k)) := by
            ext n; simp only [mem_Ico, mem_insert]; omega
          rw [hIco_s, Finset.sum_insert (by simp), show L + (k + 1) = L + k + 1 by omega]
          linarith [ih (by omega)]
    have h1 : |E (L + m) * φ (L + m)| ≤ M * φ (L + m) := by
      rw [abs_mul, abs_of_nonneg (hφ_nn _ (by omega) (by omega))]
      exact mul_le_mul_of_nonneg_right (hE _ (by omega) (by omega)) (hφ_nn _ (by omega) (by omega))
    have h2 : |E L * φ (L + 1)| ≤ M * φ (L + 1) := by
      rw [abs_mul, abs_of_nonneg (hφ_nn _ (by omega) (by omega))]
      exact mul_le_mul_of_nonneg_right (hE _ le_rfl (by omega)) (hφ_nn _ (by omega) (by omega))
    have h3 : |∑ k ∈ Finset.Ico (L + 1) (L + m), E k * (φ k - φ (k + 1))| ≤
        ∑ k ∈ Finset.Ico (L + 1) (L + m), M * (φ k - φ (k + 1)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
      obtain ⟨hk1, hk2⟩ := mem_Ico.mp hk
      have hdiff_nn : 0 ≤ φ k - φ (k + 1) := sub_nonneg.mpr (hφ_anti k (by omega) (by omega))
      rw [abs_mul, abs_of_nonneg hdiff_nn]
      exact mul_le_mul_of_nonneg_right (hE k (by omega) (by omega)) hdiff_nn
    calc _ ≤ (|E (L + m) * φ (L + m)| + |E L * φ (L + 1)|) +
            ∑ k ∈ Finset.Ico (L + 1) (L + m), M * (φ k - φ (k + 1)) :=
          (abs_add_le _ _).trans (add_le_add (abs_sub _ _) h3)
      _ ≤ (M * φ (L + m) + M * φ (L + 1)) +
            M * ∑ k ∈ Finset.Ico (L + 1) (L + m), (φ k - φ (k + 1)) := by
          rw [Finset.mul_sum]; linarith
      _ = M * (φ (L + m) + ∑ k ∈ Finset.Ico (L + 1) (L + m), (φ k - φ (k + 1))) +
            M * φ (L + 1) := by ring
      _ = 2 * M * φ (L + 1) := by rw [hsum_tel m hm]; ring
      _ ≤ 2 * M * φ L := by have := hφ_anti L le_rfl (by omega); nlinarith

/-- Riemann sum comparison for a nonnegative decreasing function on `[L, R]`. -/
lemma sum_Ioc_sub_integral_le_of_antitone {L R : ℕ} (hLR : L ≤ R) (φ : ℝ → ℝ)
    (hφ_nn : ∀ t ∈ Set.Icc (L : ℝ) (R : ℝ), 0 ≤ φ t)
    (hφ_anti : AntitoneOn φ (Set.Icc (L : ℝ) (R : ℝ)))
    (hφ_int : ∀ k : ℕ, L ≤ k → k < R → IntervalIntegrable φ MeasureTheory.volume (k : ℝ) ((k + 1 : ℕ) : ℝ)) :
    |(∑ n ∈ Finset.Ioc L R, φ (n : ℝ)) - ∫ t in (L : ℝ)..(R : ℝ), φ t| ≤ φ (L : ℝ) := by
  have hind : ∀ m : ℕ, L + m ≤ R →
      0 ≤ (∫ t in (L : ℝ)..((L + m : ℕ) : ℝ), φ t) - (∑ n ∈ Finset.Ioc L (L + m), φ (n : ℝ)) ∧
      (∫ t in (L : ℝ)..((L + m : ℕ) : ℝ), φ t) - (∑ n ∈ Finset.Ioc L (L + m), φ (n : ℝ)) ≤
        φ (L : ℝ) - φ ((L + m : ℕ) : ℝ) := by
    intro m hm
    induction m with
    | zero => simp [Finset.Ioc_self]
    | succ r ih =>
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      have hIoc_s : Finset.Ioc L (L + (r + 1)) = insert (L + r + 1) (Finset.Ioc L (L + r)) := by
        ext n; simp only [mem_Ioc, mem_insert]; omega
      have hint_prev : IntervalIntegrable φ MeasureTheory.volume (L : ℝ) ((L + r : ℕ) : ℝ) := by
        clear ih ih1 ih2 hIoc_s
        induction r with
        | zero => simp
        | succ k ihk =>
          exact (ihk (by omega)).trans (hφ_int (L + k) (by omega) (by omega))
      have hint_step := hφ_int (L + r) (by omega) (by omega)
      have hsplit : (∫ t in (L : ℝ)..((L + (r + 1) : ℕ) : ℝ), φ t) =
          (∫ t in (L : ℝ)..((L + r : ℕ) : ℝ), φ t) +
          (∫ t in ((L + r : ℕ) : ℝ)..((L + r + 1 : ℕ) : ℝ), φ t) := by
        rw [show L + (r + 1) = L + r + 1 by omega]
        exact (intervalIntegral.integral_add_adjacent_intervals hint_prev hint_step).symm
      have hLr_ge : (L : ℝ) ≤ ((L + r : ℕ) : ℝ) := by exact_mod_cast (show L ≤ L + r by omega)
      have hLr1_le : ((L + r + 1 : ℕ) : ℝ) ≤ (R : ℝ) := by exact_mod_cast (show L + r + 1 ≤ R by omega)
      have hlo : φ ((L + r + 1 : ℕ) : ℝ) ≤ ∫ t in ((L + r : ℕ) : ℝ)..((L + r + 1 : ℕ) : ℝ), φ t := by
        have hle : ((L + r : ℕ) : ℝ) ≤ ((L + r + 1 : ℕ) : ℝ) := by push_cast; linarith
        have h := intervalIntegral.integral_mono_on hle intervalIntegrable_const hint_step
          (fun t ht => hφ_anti ⟨hLr_ge.trans ht.1, ht.2.trans hLr1_le⟩
            ⟨hLr_ge.trans hle, hLr1_le⟩ ht.2)
        simp only [intervalIntegral.integral_const, smul_eq_mul] at h
        have hlen : ((L + r + 1 : ℕ) : ℝ) - ((L + r : ℕ) : ℝ) = 1 := by push_cast; ring
        rwa [hlen, one_mul] at h
      have hhi : (∫ t in ((L + r : ℕ) : ℝ)..((L + r + 1 : ℕ) : ℝ), φ t) ≤ φ ((L + r : ℕ) : ℝ) := by
        have hle : ((L + r : ℕ) : ℝ) ≤ ((L + r + 1 : ℕ) : ℝ) := by push_cast; linarith
        have h := intervalIntegral.integral_mono_on hle hint_step intervalIntegrable_const
          (fun t ht => hφ_anti ⟨hLr_ge, hle.trans hLr1_le⟩
            ⟨hLr_ge.trans ht.1, ht.2.trans hLr1_le⟩ ht.1)
        simp only [intervalIntegral.integral_const, smul_eq_mul] at h
        have hlen : ((L + r + 1 : ℕ) : ℝ) - ((L + r : ℕ) : ℝ) = 1 := by push_cast; ring
        rwa [hlen, one_mul] at h
      rw [hsplit, hIoc_s, Finset.sum_insert (by simp), show L + (r + 1) = L + r + 1 by omega]
      constructor <;> linarith
  have hRm : L + (R - L) = R := by omega
  obtain ⟨h1, h2⟩ := hind (R - L) (by omega)
  rw [hRm] at h1 h2
  have hR_nn : 0 ≤ φ (R : ℝ) := hφ_nn (R : ℝ) ⟨by exact_mod_cast hLR, le_rfl⟩
  rw [abs_sub_comm, abs_of_nonneg h1]
  linarith

/-- Exact antiderivative of `1 / (t * log t * log (Y / t))` on `(1, Y)`. -/
lemma integral_inv_mul_log_mul_log_div {Y a b : ℝ} (hY : 1 < Y) (ha : 1 < a) (hab : a ≤ b)
    (hb : b < Y) :
    (∫ t in a..b, 1 / (t * Real.log t * Real.log (Y / t))) =
      (Real.log (Real.log b / Real.log (Y / b)) -
        Real.log (Real.log a / Real.log (Y / a))) / Real.log Y := by
  let H : ℝ → ℝ := fun t => Real.log (Real.log t / Real.log (Y / t)) / Real.log Y
  have hlogY : Real.log Y ≠ 0 := (Real.log_pos hY).ne'
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt H (1 / (t * Real.log t * Real.log (Y / t))) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have ht1 : 1 < t := ha.trans_le ht.1
    have ht0 : 0 < t := zero_lt_one.trans ht1
    have htY : t < Y := ht.2.trans_lt hb
    have hlt_pos : 0 < Real.log t := Real.log_pos ht1
    have hYt_gt1 : 1 < Y / t := (one_lt_div ht0).mpr htY
    have hlYt_pos : 0 < Real.log (Y / t) := Real.log_pos hYt_gt1
    have hd1 : HasDerivAt Real.log (t⁻¹) t := Real.hasDerivAt_log ht0.ne'
    have hd2 : HasDerivAt (fun x => Real.log (Y / x)) (-(t⁻¹)) t := by
      have hEq : (fun x => Real.log (Y / x)) =ᶠ[nhds t] (fun x => Real.log Y - Real.log x) := by
        filter_upwards [eventually_gt_nhds ht0] with x hx
        exact Real.log_div (zero_lt_one.trans hY).ne' hx.ne'
      have hd := (hasDerivAt_const t (Real.log Y)).sub hd1
      simpa using hd.congr_of_eventuallyEq hEq
    have hdq : HasDerivAt (fun x => Real.log x / Real.log (Y / x))
        ((t⁻¹ * Real.log (Y / t) - Real.log t * (-(t⁻¹))) / (Real.log (Y / t)) ^ 2) t :=
      hd1.div hd2 hlYt_pos.ne'
    have hdlog := (hdq.log (div_pos hlt_pos hlYt_pos).ne').div_const (Real.log Y)
    refine hdlog.congr_deriv ?_
    have hlogsum : Real.log (Y / t) + Real.log t = Real.log Y := by
      rw [Real.log_div (zero_lt_one.trans hY).ne' ht0.ne']; ring
    field_simp [ht0.ne', hlt_pos.ne', hlYt_pos.ne', hlogY]
    nlinarith [hlogsum]
  have hcont : ContinuousOn (fun t => 1 / (t * Real.log t * Real.log (Y / t))) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    intro t ht
    have ht1 : 1 < t := ha.trans_le ht.1
    have ht0 : 0 < t := zero_lt_one.trans ht1
    have htY : t < Y := ht.2.trans_lt hb
    have hlt_pos : 0 < Real.log t := Real.log_pos ht1
    have hlYt_pos : 0 < Real.log (Y / t) := Real.log_pos ((one_lt_div ht0).mpr htY)
    have hden_ne : t * Real.log t * Real.log (Y / t) ≠ 0 := by positivity
    refine ContinuousAt.continuousWithinAt ?_
    refine continuousAt_const.div ?_ hden_ne
    exact (continuousAt_id.mul (Real.continuousAt_log ht0.ne')).mul
      ((Real.continuousAt_log (div_pos (zero_lt_one.trans hY) ht0).ne').comp
        (continuousAt_const.div continuousAt_id ht0.ne'))
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  simpa [H, sub_div] using this

end
end Fb10
