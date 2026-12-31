import Mathlib
import Main
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.TriangleLogSaving.Mv01.Mobius

open Filter Topology Finset MeasureTheory
open scoped BigOperators ArithmeticFunction.Moebius

namespace Mv01T3

private lemma minFac_prime_pow {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a) :
    (p ^ a).minFac = p := by
  apply le_antisymm
  · exact Nat.minFac_le_of_dvd hp.two_le (dvd_pow_self p (by omega))
  · have hpos : p ^ a ≠ 1 := by
      have := hp.two_le; have := Nat.le_self_pow (by omega : a ≠ 0) p; omega
    have hmp := Nat.minFac_prime hpos
    have hd := hmp.dvd_of_dvd_pow (Nat.minFac_dvd (p ^ a))
    rw [((Nat.dvd_prime hp).mp hd).resolve_left hmp.ne_one]

private noncomputable def T1 (m X : ℕ) : ℝ :=
  ∑ k ∈ (Finset.Icc 1 X).filter (fun k => k.Coprime m),
    (ArithmeticFunction.moebius k : ℝ) / (k.totient : ℝ)

theorem inv_totient_sum_bound (M : ℕ) (hM : 1 ≤ M) :
    ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k.totient : ℝ) ≤ 8 * (M : ℝ) ^ (1 / 4 : ℝ) := by
  have hphi (k : ℕ) (hk : 1 ≤ k) : (k : ℝ) ^ (3 / 4 : ℝ) ≤ 2 * (k.totient : ℝ) := by
    have hpow_le (p a : ℕ) (hp : p.Prime) (ha : 1 ≤ a) :
        ((p ^ a : ℕ) : ℝ) ^ (3 / 4 : ℝ) ≤
          (if p = 2 then (2 : ℝ) * 2 ^ (-(1 / 4 : ℝ))
           else if p = 3 then (3 / 2 : ℝ) * 3 ^ (-(1 / 4 : ℝ))
           else 1) * ((p ^ a).totient : ℝ) := by
      have hpa : (p ^ a).totient = p ^ (a - 1) * (p - 1) := Nat.totient_prime_pow hp ha
      rw [hpa, Nat.cast_pow, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp.pos, Nat.cast_one]
      have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_le
      have hlhs : ((p : ℝ) ^ a) ^ (3 / 4 : ℝ) =
          (p : ℝ) / ((p : ℝ) - 1) * (p : ℝ) ^ (-(a : ℝ) / 4) *
          ((p : ℝ) ^ (a - 1) * ((p : ℝ) - 1)) := by
        have h1 : (p : ℝ) ^ (a : ℝ) = (p : ℝ) * (p : ℝ) ^ (a - 1) := by
          have : a = 1 + (a - 1) := by omega
          conv_lhs => rw [this, Nat.cast_add, Nat.cast_one, Real.rpow_add hp0, Real.rpow_one, Real.rpow_natCast]
        have h2 : ((p : ℝ) ^ a) ^ (3 / 4 : ℝ) = (p : ℝ) ^ (a : ℝ) * (p : ℝ) ^ (-(a : ℝ) / 4) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le, ← Real.rpow_add hp0]; congr 1; ring
        have hpm : (p : ℝ) - 1 ≠ 0 := by
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
          linarith
        rw [h2, h1]; field_simp [hpm]
      rw [hlhs]
      refine mul_le_mul_of_nonneg_right ?_ (by
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
        exact mul_nonneg (pow_nonneg hp0.le _) (by linarith))
      have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
      have hdec : (p : ℝ) ^ (-(a : ℝ) / 4) ≤ (p : ℝ) ^ (-(1 / 4 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
      by_cases h2 : p = 2
      · subst h2; simp only [↓reduceIte]; norm_num at hdec ⊢; linarith
      · by_cases h3 : p = 3
        · subst h3; simp only [show (3 : ℕ) ≠ 2 by decide, ↓reduceIte]; norm_num at hdec ⊢; linarith
        · simp only [h2, h3, ↓reduceIte]
          have hp5 : (5 : ℝ) ≤ (p : ℝ) := by
            have := hp.two_le
            have : p ≠ 4 := fun e => (by decide : ¬ Nat.Prime 4) (e ▸ hp)
            exact_mod_cast (show 5 ≤ p by omega)
          have h54 : (p : ℝ) / ((p : ℝ) - 1) ≤ 5 / 4 := by
            rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
          have h5p : (p : ℝ) ^ (-(1 / 4 : ℝ)) ≤ (5 : ℝ) ^ (-(1 / 4 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (by norm_num) hp5 (by norm_num)
          have h5v : (5 / 4 : ℝ) * (5 : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 := by
            have hlt : (5 / 4 : ℝ) ^ (4 : ℝ) ≤ 5 := by norm_num
            have h4 : (5 / 4 : ℝ) ≤ (5 : ℝ) ^ (1 / 4 : ℝ) := by
              have := Real.rpow_le_rpow (by positivity) hlt (by norm_num : (0 : ℝ) ≤ 1 / 4)
              rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 5 / 4)] at this; norm_num at this; exact this
            rw [Real.rpow_neg (by norm_num)]
            exact (mul_inv_le_iff₀ (Real.rpow_pos_of_pos (by norm_num) _)).mpr (by linarith)
          calc (p : ℝ) / ((p : ℝ) - 1) * (p : ℝ) ^ (-(a : ℝ) / 4)
              ≤ (5 / 4 : ℝ) * (5 : ℝ) ^ (-(1 / 4 : ℝ)) :=
                mul_le_mul h54 (hdec.trans h5p) (Real.rpow_nonneg hp0.le _) (by norm_num)
            _ ≤ 1 := h5v
    let c2 : ℝ := 2 * (2 : ℝ) ^ (-(1 / 4 : ℝ))
    let c3 : ℝ := (3 / 2 : ℝ) * (3 : ℝ) ^ (-(1 / 4 : ℝ))
    have hc2_ge1 : 1 ≤ c2 := by
      have : (1 : ℝ) ≤ 2 ^ (3 / 4 : ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
      dsimp only [c2]
      calc (1 : ℝ) ≤ (2 : ℝ) ^ (3 / 4 : ℝ) := this
        _ = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-(1 / 4 : ℝ)) := by
            rw [← Real.rpow_add (by norm_num)]; norm_num
        _ = _ := by rw [Real.rpow_one]
    have hc3_ge1 : 1 ≤ c3 := by
      have hlt : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ (4 : ℝ) / 3 := by norm_num
      have h1 : (3 : ℝ) ^ (1 / 4 : ℝ) ≤ 3 / 2 := by
        have := Real.rpow_le_rpow (by norm_num) (by norm_num : (3 : ℝ) ≤ (3 / 2 : ℝ) ^ (4 : ℝ))
          (by norm_num : (0 : ℝ) ≤ 1 / 4)
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3 / 2)] at this; norm_num at this; exact this
      dsimp only [c3]; rw [Real.rpow_neg (by norm_num)]
      exact (le_mul_inv_iff₀ (Real.rpow_pos_of_pos (by norm_num) _)).mpr (by linarith)
    have hprod_le : c2 * c3 ≤ 2 := by
      have h23 : (2 : ℝ) ^ (4 : ℝ) * (3 : ℝ) ^ (4 : ℝ) ≤ (2 : ℝ) ^ (4 : ℝ) * (3 : ℝ) ^ (4 : ℝ) := le_rfl
      have hpow4 : (3 / 2 : ℝ) ^ (4 : ℝ) ≤ (2 : ℝ) * (3 : ℝ) := by norm_num
      have hrt : (3 / 2 : ℝ) ≤ (2 : ℝ) ^ (1 / 4 : ℝ) * (3 : ℝ) ^ (1 / 4 : ℝ) := by
        rw [← Real.mul_rpow (by norm_num) (by norm_num)]
        have := Real.rpow_le_rpow (by positivity) hpow4 (by norm_num : (0 : ℝ) ≤ 1 / 4)
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3 / 2)] at this
        norm_num at this
        simpa [show (6 : ℝ) = 2 * 3 by norm_num] using this
      dsimp only [c2, c3]
      rw [Real.rpow_neg (by norm_num), Real.rpow_neg (by norm_num)]
      have hpos : 0 < (2 : ℝ) ^ (1 / 4 : ℝ) * (3 : ℝ) ^ (1 / 4 : ℝ) := by positivity
      calc 2 * ((2 : ℝ) ^ (1 / 4 : ℝ))⁻¹ * ((3 / 2 : ℝ) * ((3 : ℝ) ^ (1 / 4 : ℝ))⁻¹)
          = 2 * ((3 / 2 : ℝ) * ((2 : ℝ) ^ (1 / 4 : ℝ) * (3 : ℝ) ^ (1 / 4 : ℝ))⁻¹) := by ring
        _ ≤ 2 * 1 := by
            gcongr
            exact (mul_inv_le_iff₀ hpos).mpr (by linarith)
        _ = 2 := by ring
    have hfac (m : ℕ) (hm : 1 ≤ m) :
        (m : ℝ) ^ (3 / 4 : ℝ) ≤
          (∏ p ∈ m.primeFactors,
            if p = 2 then c2 else if p = 3 then c3 else 1) * (m.totient : ℝ) := by
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        by_cases h1 : m = 1
        · subst h1; simp
        · let p := m.minFac
          have hp : p.Prime := Nat.minFac_prime h1
          let a := m.factorization p
          have ha : 1 ≤ a := by
            have := hp.factorization_pos_of_dvd (by omega : m ≠ 0) (Nat.minFac_dvd m)
            omega
          let q := m / p ^ a
          have hmul : p ^ a * q = m := Nat.mul_div_cancel' (Nat.ordProj_dvd m p)
          have hq1 : 1 ≤ q := Nat.pos_of_ne_zero fun h => by simp [h] at hmul; omega
          have hcop : Nat.Coprime (p ^ a) q := (Nat.coprime_ordCompl hp (by omega)).pow_left a
          have hql : q < m := by
            have hp2 : 2 ≤ p ^ a := hp.two_le.trans (Nat.le_self_pow (by omega) p)
            nlinarith
          have ihq := ih q hql hq1
          have ihp := hpow_le p a hp ha
          have hpf_eq : m.primeFactors = insert p q.primeFactors := by
            rw [← hmul, Nat.primeFactors_mul (pow_ne_zero _ hp.ne_zero) (by omega),
              Nat.primeFactors_pow p (by omega), hp.primeFactors]
            ext r; simp
          have hnp : p ∉ q.primeFactors := by
            intro hmem
            have hdp : p ∣ q := (Nat.mem_primeFactors.mp hmem).2.1
            have : ¬ p ∣ q := Nat.not_dvd_ordCompl hp (by omega)
            exact this hdp
          rw [← hmul, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),
            Nat.totient_mul hcop, Nat.cast_mul, hmul, hpf_eq, Finset.prod_insert hnp]
          calc ((p ^ a : ℕ) : ℝ) ^ (3 / 4 : ℝ) * (q : ℝ) ^ (3 / 4 : ℝ)
              ≤ ((if p = 2 then c2 else if p = 3 then c3 else 1) * ((p ^ a).totient : ℝ)) *
                ((∏ r ∈ q.primeFactors, if r = 2 then c2 else if r = 3 then c3 else 1) * (q.totient : ℝ)) :=
                mul_le_mul ihp ihq (Real.rpow_nonneg (Nat.cast_nonneg q) _) (by
                  refine mul_nonneg ?_ (Nat.cast_nonneg _)
                  split_ifs <;> linarith)
            _ = _ := by ring
    have hcoeff : (∏ p ∈ k.primeFactors, if p = 2 then c2 else if p = 3 then c3 else 1) ≤ c2 * c3 := by
      have hsub : k.primeFactors.filter (fun p => p = 2 ∨ p = 3) ⊆ ({2, 3} : Finset ℕ) := by
        intro p hp; simp only [Finset.mem_filter] at hp; simp [hp.2]
      have h1 : (∏ p ∈ k.primeFactors, if p = 2 then c2 else if p = 3 then c3 else 1) =
          ∏ p ∈ k.primeFactors.filter (fun p => p = 2 ∨ p = 3),
            if p = 2 then c2 else if p = 3 then c3 else 1 := by
        symm
        apply Finset.prod_subset (Finset.filter_subset _ _)
        intro p hp hnp
        have : ¬ (p = 2 ∨ p = 3) := fun h => hnp (Finset.mem_filter.mpr ⟨hp, h⟩)
        push Not at this; simp [this.1, this.2]
      rw [h1]
      calc ∏ p ∈ k.primeFactors.filter (fun p => p = 2 ∨ p = 3),
              (if p = 2 then c2 else if p = 3 then c3 else 1)
          ≤ ∏ p ∈ ({2, 3} : Finset ℕ), (if p = 2 then c2 else if p = 3 then c3 else 1) := by
            rw [← Finset.prod_sdiff hsub]
            have h1 : 1 ≤ ∏ p ∈ ({2, 3} : Finset ℕ) \ k.primeFactors.filter (fun p => p = 2 ∨ p = 3),
                (if p = 2 then c2 else if p = 3 then c3 else 1) :=
              Finset.prod_induction _ (fun x => 1 ≤ x)
                (fun _ _ ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl
                (fun _ _ => by split_ifs <;> linarith)
            have h2 : 0 ≤ ∏ p ∈ k.primeFactors.filter (fun p => p = 2 ∨ p = 3),
                (if p = 2 then c2 else if p = 3 then c3 else 1) :=
              Finset.prod_nonneg fun p _ => by split_ifs <;> linarith
            nlinarith
        _ = c2 * c3 := by simp
    exact (hfac k hk).trans (mul_le_mul_of_nonneg_right (hcoeff.trans hprod_le) (Nat.cast_nonneg _))
  calc ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k.totient : ℝ)
      ≤ ∑ k ∈ Finset.Icc 1 M, 2 * (k : ℝ) ^ (-(3 / 4 : ℝ)) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hpos : (0 : ℝ) < (k.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hk1
        have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
        rw [Real.rpow_neg hk0.le, show (2 : ℝ) * ((k : ℝ) ^ (3 / 4 : ℝ))⁻¹ = 2 / (k : ℝ) ^ (3 / 4 : ℝ) by ring,
          div_le_div_iff₀ hpos (Real.rpow_pos_of_pos hk0 _)]
        linarith [hphi k hk1]
    _ = 2 * ∑ k ∈ Finset.Icc 1 M, (k : ℝ) ^ (-(3 / 4 : ℝ)) := by rw [← Finset.mul_sum]
    _ ≤ 2 * (4 * (M : ℝ) ^ (1 / 4 : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        induction M with
        | zero => omega
        | succ m ih =>
          by_cases hm0 : m = 0
          · subst hm0; simp
          · rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
            have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
            have hinc : ((m + 1 : ℕ) : ℝ) ^ (-(3 / 4 : ℝ)) ≤
                4 * (((m + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) - (m : ℝ) ^ (1 / 4 : ℝ)) := by
              have hder (t : ℝ) (ht : t ∈ Set.uIcc (m : ℝ) ((m + 1 : ℕ) : ℝ)) :
                  HasDerivAt (fun x : ℝ => 4 * x ^ (1 / 4 : ℝ)) (t ^ (-(3 / 4 : ℝ))) t := by
                have ht0 : 0 < t := by rcases Set.mem_uIcc.mp ht with h | h <;> push_cast at h <;> linarith
                have hd := (Real.hasDerivAt_rpow_const (Or.inl ht0.ne') (p := (1 / 4 : ℝ))).const_mul 4
                convert hd using 1
                norm_num; ring
              have hcont : IntervalIntegrable (fun t : ℝ => t ^ (-(3 / 4 : ℝ)))
                  volume (m : ℝ) ((m + 1 : ℕ) : ℝ) :=
                (continuousOn_id.rpow_const (fun t ht => Or.inl (by
                  change t ≠ 0; rcases Set.mem_uIcc.mp ht with h | h <;> push_cast at h <;> linarith))).intervalIntegrable
              have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hcont
              have hle : ((m + 1 : ℕ) : ℝ) ^ (-(3 / 4 : ℝ)) ≤
                  ∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), t ^ (-(3 / 4 : ℝ)) := by
                calc ((m + 1 : ℕ) : ℝ) ^ (-(3 / 4 : ℝ))
                    = ∫ _t in (m : ℝ)..((m + 1 : ℕ) : ℝ), ((m + 1 : ℕ) : ℝ) ^ (-(3 / 4 : ℝ)) := by
                      rw [intervalIntegral.integral_const, smul_eq_mul]; push_cast; ring
                  _ ≤ ∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), t ^ (-(3 / 4 : ℝ)) := by
                      refine intervalIntegral.integral_mono_on (by push_cast; linarith)
                        intervalIntegrable_const hcont fun t ht => ?_
                      exact Real.rpow_le_rpow_of_nonpos (by linarith [ht.1]) ht.2 (by norm_num)
              linarith
            linarith [ih (by omega)]
    _ = 8 * (M : ℝ) ^ (1 / 4 : ℝ) := by ring

theorem vm_div_totient_sum_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ c : ℕ, 2 ≤ c →
      ∑ e ∈ Finset.Icc 1 c, ArithmeticFunction.vonMangoldt e / (e.totient : ℝ) ≤ C * Real.log c := by
  obtain ⟨Cp, hCp, hGrh⟩ := Conjectures.Goldbach.GrhProgressionError LFunction_eq_zero_re
  -- First show ψ(c) ≤ K * c for all c ≥ 2
  have hpsi_bd : ∃ K : ℝ, 0 < K ∧ ∀ c : ℕ, 2 ≤ c →
      ∑ e ∈ Finset.Icc 1 c, ArithmeticFunction.vonMangoldt e ≤ K * (c : ℝ) := by
    refine ⟨1 + Cp * 64, by positivity, fun c hc => ?_⟩
    have h := hGrh 1 1 c (by decide) (by decide) hc
    simp only [Nat.mod_one, Finset.filter_true, Nat.totient_one, Nat.cast_one, div_one,
      Nat.cast_one, mul_one] at h
    have hsum : (∑ e ∈ Finset.Icc 1 c, ArithmeticFunction.vonMangoldt e) =
        ∑ e ∈ Finset.range (c + 1), ArithmeticFunction.vonMangoldt e := by
      rw [show Finset.range (c + 1) = Finset.Icc 0 c by ext k; simp,
        Finset.Icc_eq_cons_Ioc (Nat.zero_le c), Finset.sum_cons]
      simp only [ArithmeticFunction.map_zero, zero_add]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext e; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
    rw [hsum]
    have hlog : Real.log (2 * (c : ℝ)) ≤ 8 * (c : ℝ) ^ (1 / 4 : ℝ) := by
      have h1 : Real.log ((2 * (c : ℝ)) ^ (1 / 4 : ℝ)) ≤ (2 * (c : ℝ)) ^ (1 / 4 : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (by positivity) _)
      rw [Real.log_rpow (by positivity)] at h1
      have h2 : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
        calc (2 : ℝ) ^ (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one 2
      have h3 : (2 * (c : ℝ)) ^ (1 / 4 : ℝ) ≤ 2 * (c : ℝ) ^ (1 / 4 : ℝ) := by
        rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg c)]; gcongr
      have hpos_r : (0 : ℝ) ≤ (c : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg c) _
      linarith
    have hsq : Real.sqrt (c : ℝ) * (Real.log (2 * (c : ℝ))) ^ 2 ≤ 64 * (c : ℝ) := by
      have hln_nn : 0 ≤ Real.log (2 * (c : ℝ)) :=
        Real.log_nonneg (by
          have hc2r : (2 : ℝ) ≤ c := by exact_mod_cast hc
          linarith)
      have h1 : (Real.log (2 * (c : ℝ))) ^ 2 ≤ (8 * (c : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := by nlinarith
      calc Real.sqrt (c : ℝ) * (Real.log (2 * (c : ℝ))) ^ 2
          ≤ (c : ℝ) ^ (1 / 2 : ℝ) * (8 * (c : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := by
            rw [Real.sqrt_eq_rpow]; gcongr
        _ = 64 * ((c : ℝ) ^ (1 / 2 : ℝ) * ((c : ℝ) ^ (1 / 4 : ℝ) * (c : ℝ) ^ (1 / 4 : ℝ))) := by ring
        _ = 64 * (c : ℝ) := by
            rw [← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity)]; norm_num
    have hle := (abs_le.mp h).2
    nlinarith [mul_le_mul_of_nonneg_left hsq hCp.le]
  obtain ⟨K, hK, hpsi⟩ := hpsi_bd
  refine ⟨2 * (1 + K / Real.log 2), by positivity, fun c hc => ?_⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogc : Real.log 2 ≤ Real.log c :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hc)
  have hdiv_phi (e : ℕ) : ArithmeticFunction.vonMangoldt e / (e.totient : ℝ) ≤
      2 * (ArithmeticFunction.vonMangoldt e / (e : ℝ)) := by
    by_cases hpp : IsPrimePow e
    · obtain ⟨p, a, hp, ha, rfl⟩ := (isPrimePow_nat_iff _).mp hpp
      have hphi := Nat.totient_prime_pow hp ha
      have h2p : (p ^ a : ℕ) ≤ 2 * (p ^ a).totient := by
        rw [hphi]
        have : p = p ^ 1 := (pow_one p).symm
        have hpa : p ^ a = p ^ (a - 1) * p := by
          conv_lhs => rw [show a = (a - 1) + 1 by omega, pow_succ]
        rw [hpa]; have hp2 := hp.two_le
        calc p ^ (a - 1) * p ≤ p ^ (a - 1) * (2 * (p - 1)) := Nat.mul_le_mul_left _ (by omega)
          _ = 2 * (p ^ (a - 1) * (p - 1)) := by ring
      have hpos : (0 : ℝ) < ((p ^ a).totient : ℝ) := by
        exact_mod_cast Nat.totient_pos.mpr (pow_pos hp.pos a)
      have hvm : 0 ≤ ArithmeticFunction.vonMangoldt (p ^ a) := ArithmeticFunction.vonMangoldt_nonneg
      rw [mul_div_assoc', div_le_div_iff₀ hpos (by exact_mod_cast pow_pos hp.pos a)]
      have h2pr : ((p ^ a : ℕ) : ℝ) ≤ 2 * ((p ^ a).totient : ℝ) := by exact_mod_cast h2p
      nlinarith
    · rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp]; simp
  have hvm_e : ∑ e ∈ Finset.Icc 1 c, ArithmeticFunction.vonMangoldt e / (e : ℝ) ≤
      Real.log c + K := by
    have hfact : ∑ e ∈ Finset.Icc 1 c, ArithmeticFunction.vonMangoldt e * ((c / e : ℕ) : ℝ) =
        Real.log (c.factorial : ℝ) := by
      have hstep : ∀ m : ℕ, 1 ≤ m →
          ∑ e ∈ Finset.Icc 1 m, ArithmeticFunction.vonMangoldt e * ((m / e : ℕ) : ℝ) =
            Real.log (m.factorial : ℝ) := by
        intro m hm
        induction m with
        | zero => omega
        | succ m ih =>
          by_cases hm0 : m = 0
          · subst hm0; simp
          · rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity),
              ← ih (by omega), ← ArithmeticFunction.vonMangoldt_sum (n := m + 1)]
            rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
            rw [Nat.div_self (by omega), Nat.cast_one, mul_one]
            have hdiv : ∑ e ∈ Finset.Icc 1 m,
                ArithmeticFunction.vonMangoldt e * (((m + 1) / e : ℕ) : ℝ) =
                (∑ e ∈ Finset.Icc 1 m, ArithmeticFunction.vonMangoldt e * ((m / e : ℕ) : ℝ)) +
                ∑ e ∈ (m + 1).divisors.erase (m + 1), ArithmeticFunction.vonMangoldt e := by
              have hsub : (m + 1).divisors.erase (m + 1) = (Finset.Icc 1 m).filter (· ∣ m + 1) := by
                ext e; simp only [Finset.mem_erase, Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
                constructor
                · rintro ⟨hne, hd, _⟩
                  have hpos := Nat.pos_of_dvd_of_pos hd (by omega)
                  have hle := Nat.le_of_dvd (by omega) hd
                  exact ⟨⟨hpos, by omega⟩, hd⟩
                · rintro ⟨⟨he1, hem⟩, hd⟩; exact ⟨by omega, hd, by omega⟩
              rw [hsub, Finset.sum_filter, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun e he => ?_
              have he1 : 1 ≤ e := (Finset.mem_Icc.mp he).1
              by_cases hd : e ∣ m + 1
              · rw [ite_eq_left hd]
                have hq : (m + 1) / e = m / e + 1 := by
                  obtain ⟨t, ht⟩ := hd
                  have ht1 : 1 ≤ t := by nlinarith
                  have hm' : m = e * (t - 1) + (e - 1) := by
                    have hsub_e : e * (t - 1) + e = e * t := by
                      rw [Nat.mul_sub_left_distrib, mul_one]
                      exact Nat.sub_add_cancel (Nat.le_mul_of_pos_right e ht1)
                    omega
                  have hd1 : (m + 1) / e = t := by rw [ht]; exact Nat.mul_div_cancel_left t he1
                  have hd2 : m / e = t - 1 := by
                    rw [hm', Nat.mul_add_div he1, Nat.div_eq_of_lt (by omega : e - 1 < e), add_zero]
                  have ht1 : 1 ≤ t := by nlinarith
                  omega
                rw [hq, Nat.cast_add, Nat.cast_one]; ring
              · rw [ite_eq_right hd, add_zero]
                have hq : (m + 1) / e = m / e := by
                  have hmod : (m + 1) % e ≠ 0 := fun h => hd (Nat.dvd_of_mod_eq_zero h)
                  have h1 : m + 1 = e * ((m + 1) / e) + (m + 1) % e := (Nat.div_add_mod _ _).symm
                  have h2 : m = e * ((m + 1) / e) + ((m + 1) % e - 1) := by omega
                  have hlt : (m + 1) % e - 1 < e := by
                    have := Nat.mod_lt (m + 1) he1; omega
                  have hq2 : m / e = (m + 1) / e := by
                    set q0 := (m + 1) / e
                    have h2' : m = e * q0 + ((m + 1) % e - 1) := h2
                    rw [h2', Nat.mul_add_div he1, Nat.div_eq_of_lt hlt, add_zero]
                  exact hq2.symm
                rw [hq]
            rw [hdiv]
            have hmem : m + 1 ∈ (m + 1).divisors := Nat.mem_divisors.mpr ⟨dvd_refl _, by omega⟩
            rw [← Finset.sum_erase_add _ _ hmem]
            ring
      exact hstep c (by omega)
    have hlog_fact : Real.log (c.factorial : ℝ) ≤ (c : ℝ) * Real.log c := by
      have hle : c.factorial ≤ c ^ c := Nat.factorial_le_pow c
      have := Real.log_le_log (by positivity) (by exact_mod_cast hle : (c.factorial : ℝ) ≤ (c : ℝ) ^ c)
      rwa [Real.log_pow] at this
    have hfloor (e : ℕ) (he : 1 ≤ e) : (c : ℝ) / (e : ℝ) - 1 ≤ ((c / e : ℕ) : ℝ) := by
      have h1 : c < e * (c / e + 1) := by
        have := Nat.div_add_mod c e; have := Nat.mod_lt c he; nlinarith
      have h1r : (c : ℝ) ≤ (e : ℝ) * (((c / e : ℕ) : ℝ) + 1) := by exact_mod_cast h1.le
      have he0 : (0 : ℝ) < (e : ℝ) := by exact_mod_cast he
      rw [sub_le_iff_le_add, div_le_iff₀ he0]; linarith
    have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
    have hlow : (c : ℝ) * ∑ e ∈ Finset.Icc 1 c, ArithmeticFunction.vonMangoldt e / (e : ℝ) -
        ∑ e ∈ Finset.Icc 1 c, ArithmeticFunction.vonMangoldt e ≤
        Real.log (c.factorial : ℝ) := by
      rw [← hfact, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun e he => ?_
      have he1 : 1 ≤ e := (Finset.mem_Icc.mp he).1
      have hvm := ArithmeticFunction.vonMangoldt_nonneg (n := e)
      have := mul_le_mul_of_nonneg_left (hfloor e he1) hvm
      linarith [show (c : ℝ) * (ArithmeticFunction.vonMangoldt e / (e : ℝ)) =
        ArithmeticFunction.vonMangoldt e * ((c : ℝ) / (e : ℝ)) by ring]
    have hps := hpsi c hc
    nlinarith
  calc ∑ e ∈ Finset.Icc 1 c, ArithmeticFunction.vonMangoldt e / (e.totient : ℝ)
      ≤ ∑ e ∈ Finset.Icc 1 c, 2 * (ArithmeticFunction.vonMangoldt e / (e : ℝ)) :=
        Finset.sum_le_sum fun e _ => hdiv_phi e
    _ = 2 * ∑ e ∈ Finset.Icc 1 c, ArithmeticFunction.vonMangoldt e / (e : ℝ) := by
        rw [← Finset.mul_sum]
    _ ≤ 2 * (Real.log c + K) := by linarith
    _ ≤ 2 * (1 + K / Real.log 2) * Real.log c := by
        have : K ≤ K / Real.log 2 * Real.log c := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]; nlinarith
        linarith

private lemma t3_inner_eq (n c : ℕ) (e : ℕ) (he : IsPrimePow e) (hce : e.Coprime n) :
    (∑ k ∈ (Finset.Icc 1 c).filter (fun k => k.Coprime n),
        (ArithmeticFunction.moebius k : ℝ) / ((k * e).totient : ℝ)) =
      T1 n c / (e.totient : ℝ) +
        T1 (e.minFac * n) (c / e.minFac) / ((e : ℝ) * ((e.minFac : ℝ) - 1) ^ 2) := by
  obtain ⟨p, a, hp, ha, rfl⟩ := (isPrimePow_nat_iff _).mp he
  have hmf : (p ^ a).minFac = p := minFac_prime_pow hp ha
  rw [hmf]
  have hp_phi : (p ^ a).totient = p ^ (a - 1) * (p - 1) := Nat.totient_prime_pow hp ha
  have hsplit : (∑ k ∈ (Finset.Icc 1 c).filter (fun k => k.Coprime n),
        (ArithmeticFunction.moebius k : ℝ) / ((k * p ^ a).totient : ℝ)) =
      (∑ k ∈ (Finset.Icc 1 c).filter (fun k => k.Coprime n ∧ ¬ p ∣ k),
        (ArithmeticFunction.moebius k : ℝ) / (k.totient : ℝ)) / ((p ^ a).totient : ℝ) +
      (∑ k ∈ (Finset.Icc 1 c).filter (fun k => k.Coprime n ∧ p ∣ k),
        (ArithmeticFunction.moebius k : ℝ) / ((k * p ^ a).totient : ℝ)) := by
    rw [← Finset.sum_filter_add_sum_filter_not
      ((Finset.Icc 1 c).filter (fun k => k.Coprime n)) (fun k => ¬ p ∣ k)]
    congr 1
    · rw [Finset.sum_div, Finset.filter_filter]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hnd : ¬ p ∣ k := (Finset.mem_filter.mp hk).2.2
      have hcop : Nat.Coprime k (p ^ a) := (hp.coprime_iff_not_dvd.mpr hnd).symm.pow_right a
      rw [Nat.totient_mul hcop, Nat.cast_mul, div_div]
    · rw [Finset.filter_filter]
      refine Finset.sum_congr (by ext k; simp) (fun _ _ => rfl)
  have hdiv_gen (p : ℕ) (hp : p.Prime) (hpn : p.Coprime n) (A : ℕ) :
      (∑ k ∈ (Finset.Icc 1 c).filter (fun k => k.Coprime n ∧ p ∣ k),
          (ArithmeticFunction.moebius k : ℝ) / ((k * p ^ A).totient : ℝ)) =
        -(T1 (p * n) (c / p) / (((p ^ A : ℕ) : ℝ) * (if A = 0 then (p : ℝ) - 1 else (p : ℝ) - 1))) := by
    -- Uniform proof for A = 0 (totient (p*m) = (p-1)*φ m) and A ≥ 1 (totient (p^(A+1)*m) = p^A*(p-1)*φ m)!
    have hsub : (Finset.Icc 1 c).filter (fun k => k.Coprime n ∧ p ∣ k) =
        ((Finset.Icc 1 c).filter (fun k => k.Coprime n ∧ p ^ 2 ∣ k)) ∪
        ((Finset.Icc 1 c).filter (fun k => k.Coprime n ∧ p ∣ k ∧ ¬ p ^ 2 ∣ k)) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hk, hkn, hd⟩
        by_cases h2 : p ^ 2 ∣ k
        · exact Or.inl ⟨hk, hkn, h2⟩
        · exact Or.inr ⟨hk, hkn, hd, h2⟩
      · rintro (⟨hk, hkn, h2⟩ | ⟨hk, hkn, hd, _⟩)
        · exact ⟨hk, hkn, dvd_trans (dvd_pow_self p (by decide)) h2⟩
        · exact ⟨hk, hkn, hd⟩
    have hdisj : Disjoint ((Finset.Icc 1 c).filter (fun k => k.Coprime n ∧ p ^ 2 ∣ k))
        ((Finset.Icc 1 c).filter (fun k => k.Coprime n ∧ p ∣ k ∧ ¬ p ^ 2 ∣ k)) :=
      Finset.disjoint_left.mpr fun k h1 h2 =>
        (Finset.mem_filter.mp h2).2.2.2 (Finset.mem_filter.mp h1).2.2
    rw [hsub, Finset.sum_union hdisj, Finset.sum_eq_zero (fun k hk => by
      have hns : ¬ Squarefree k := fun hs =>
        hp.not_isUnit (hs p (by rw [← sq]; exact (Finset.mem_filter.mp hk).2.2))
      rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hns, Int.cast_zero, zero_div]),
      zero_add]
    unfold T1
    rw [Finset.sum_div, ← Finset.sum_neg_distrib]
    refine Finset.sum_nbij' (fun k => k / p) (fun m => p * m) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      have hkf := Finset.mem_filter.mp hk
      have hkc := Finset.mem_Icc.mp hkf.1
      have heq := Nat.mul_div_cancel' hkf.2.2.1
      have hm1 : 1 ≤ k / p := Nat.pos_of_ne_zero fun h => by simp [h] at heq; omega
      have hnpm : ¬ p ∣ k / p := fun h => hkf.2.2.2 (by
        obtain ⟨t, ht⟩ := h; exact ⟨t, by rw [← heq, ht]; ring⟩)
      have hmn : (k / p).Coprime n := by
        rw [← heq] at hkf; exact (Nat.coprime_mul_iff_left.mp hkf.2.1).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, Nat.div_le_div_right hkc.2⟩,
        Nat.coprime_mul_iff_right.mpr ⟨(hp.coprime_iff_not_dvd.mpr hnpm).symm, hmn⟩⟩
    · intro m hm
      have hmf := Finset.mem_filter.mp hm
      have hmc := Finset.mem_Icc.mp hmf.1
      obtain ⟨hmp, hmn⟩ := Nat.coprime_mul_iff_right.mp hmf.2
      have hpm_le : p * m ≤ c :=
        (Nat.mul_le_mul_left p hmc.2).trans (Nat.mul_div_le c p)
      have hnd2 : ¬ p ^ 2 ∣ p * m := fun h => by
        rw [sq] at h
        exact hp.coprime_iff_not_dvd.mp hmp.symm (Nat.dvd_of_mul_dvd_mul_left hp.pos h)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by nlinarith [hp.pos], hpm_le⟩,
        Nat.coprime_mul_iff_left.mpr ⟨hpn, hmn⟩, dvd_mul_right p m, hnd2⟩
    · intro k hk; exact Nat.mul_div_cancel' (Finset.mem_filter.mp hk).2.2.1
    · intro m _; exact Nat.mul_div_cancel_left m hp.pos
    · intro k hk
      have hkf := Finset.mem_filter.mp hk
      have heq := Nat.mul_div_cancel' hkf.2.2.1
      have hnpm : ¬ p ∣ k / p := fun h => hkf.2.2.2 (by
        obtain ⟨t, ht⟩ := h; exact ⟨t, by rw [← heq, ht]; ring⟩)
      have hcop : Nat.Coprime p (k / p) := hp.coprime_iff_not_dvd.mpr hnpm
      have hcop2 : Nat.Coprime (k / p) (p ^ (A + 1)) := hcop.symm.pow_right (A + 1)
      have hmu : ArithmeticFunction.moebius k = -ArithmeticFunction.moebius (k / p) := by
        have h' := congrArg (fun x => ArithmeticFunction.moebius x) heq
        rw [← h', ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
          ArithmeticFunction.moebius_apply_prime hp]; ring
      have hphi : (k * p ^ A).totient = (k / p).totient * p ^ A * (p - 1) := by
        have hkp : k * p ^ A = k / p * p ^ (A + 1) := by
          calc k * p ^ A = (p * (k / p)) * p ^ A := by rw [heq]
            _ = k / p * p ^ (A + 1) := by rw [pow_succ]; ring
        rw [hkp, Nat.totient_mul hcop2, Nat.totient_prime_pow hp (by omega)]
        simp [mul_assoc]
      simp only [ite_self]
      rw [hmu, Int.cast_neg, hphi, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hp.pos, Nat.cast_one]
      have hne1 : ((k / p).totient : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.totient_pos.mpr (by
          have := (Finset.mem_Icc.mp hkf.1).1
          exact Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at heq; omega)).ne'
      have hne2 : ((p ^ A : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (pow_pos hp.pos A).ne'
      have hne3 : (p : ℝ) - 1 ≠ 0 := by
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
        linarith
      field_simp [hne1, hne2, hne3]
  have hpn : p.Coprime n := (Nat.coprime_pow_left_iff ha p n).mp hce
  have hnd_eq : (∑ k ∈ (Finset.Icc 1 c).filter (fun k => k.Coprime n ∧ ¬ p ∣ k),
        (ArithmeticFunction.moebius k : ℝ) / (k.totient : ℝ)) =
      T1 n c + T1 (p * n) (c / p) / ((p : ℝ) - 1) := by
    have hdiv0 := hdiv_gen p hp hpn 0
    simp only [pow_zero, mul_one, Nat.cast_one, one_mul, ite_true] at hdiv0
    have htot := Finset.sum_filter_add_sum_filter_not
      ((Finset.Icc 1 c).filter (fun k => k.Coprime n)) (fun k => ¬ p ∣ k)
      (fun k => (ArithmeticFunction.moebius k : ℝ) / (k.totient : ℝ))
    simp only [Finset.filter_filter, not_not] at htot
    change _ + _ = T1 n c at htot
    linarith
  have hdiv_eq : (∑ k ∈ (Finset.Icc 1 c).filter (fun k => k.Coprime n ∧ p ∣ k),
        (ArithmeticFunction.moebius k : ℝ) / ((k * p ^ a).totient : ℝ)) =
      -(T1 (p * n) (c / p) / (((p ^ a : ℕ) : ℝ) * ((p : ℝ) - 1))) := by
    have h := hdiv_gen p hp hpn a
    simp only [ite_self] at h
    exact h
  rw [hsplit, hnd_eq, hdiv_eq]
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  rw [hp_phi, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_sub hp.pos, Nat.cast_one]
  have hpa : (p : ℝ) ^ a = (p : ℝ) ^ (a - 1) * (p : ℝ) := by
    conv_lhs => rw [show a = (a - 1) + 1 by omega, pow_succ]
  rw [hpa]
  field_simp [show (p : ℝ) - 1 ≠ 0 by linarith, show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) ^ (a - 1) ≠ 0 by positivity]
  ring

private lemma t3_small_wt_sum (c : ℕ) (hc2 : 2 ≤ c) (S : Finset ℕ)
    (hS : ∀ e ∈ S, e ∈ Finset.Icc 1 c ∧ IsPrimePow e) :
    ∑ e ∈ S, ArithmeticFunction.vonMangoldt e / ((e : ℝ) * ((e.minFac : ℝ) - 1) ^ 2) ≤ 32 := by
  let Pset := (Finset.Icc 2 c).filter Nat.Prime
  have hgroup : ∑ e ∈ S,
        ArithmeticFunction.vonMangoldt e / ((e : ℝ) * ((e.minFac : ℝ) - 1) ^ 2) ≤
      ∑ p ∈ Pset, ∑ a ∈ Finset.Icc 1 c,
        Real.log p / (((p ^ a : ℕ) : ℝ) * ((p : ℝ) - 1) ^ 2) := by
    let Simg := (Pset ×ˢ Finset.Icc 1 c).image (fun pa => pa.1 ^ pa.2)
    have hsub : S ⊆ Simg := by
      intro e he
      have hec := Finset.mem_Icc.mp (hS e he).1
      obtain ⟨p, a, hp, ha, rfl⟩ := (isPrimePow_nat_iff _).mp (hS e he).2
      have hple : p ≤ c := (Nat.le_self_pow ha.ne' p).trans hec.2
      have hale : a ≤ c := (Nat.lt_pow_self hp.one_lt).le.trans hec.2
      exact Finset.mem_image.mpr ⟨(p, a), Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.two_le, hple⟩, hp⟩,
          Finset.mem_Icc.mpr ⟨ha, hale⟩⟩, rfl⟩
    have hinj : Set.InjOn (fun pa : ℕ × ℕ => pa.1 ^ pa.2) ↑(Pset ×ˢ Finset.Icc 1 c) := by
      intro ⟨p1, a1⟩ h1 ⟨p2, a2⟩ h2 heq
      have hp1 := (Finset.mem_filter.mp (Finset.mem_product.mp h1).1).2
      have hp2 := (Finset.mem_filter.mp (Finset.mem_product.mp h2).1).2
      have ha1 := (Finset.mem_Icc.mp (Finset.mem_product.mp h1).2).1
      have ha2 := (Finset.mem_Icc.mp (Finset.mem_product.mp h2).2).1
      have hpeq : p1 = p2 := by
        have := congrArg Nat.minFac heq
        rwa [minFac_prime_pow hp1 ha1, minFac_prime_pow hp2 ha2] at this
      subst hpeq
      have haeq : a1 = a2 := Nat.pow_right_injective hp1.two_le heq
      exact Prod.ext rfl haeq
    calc ∑ e ∈ S,
          ArithmeticFunction.vonMangoldt e / ((e : ℝ) * ((e.minFac : ℝ) - 1) ^ 2)
        ≤ ∑ e ∈ Simg, ArithmeticFunction.vonMangoldt e / ((e : ℝ) * ((e.minFac : ℝ) - 1) ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
            div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
      _ = ∑ p ∈ Pset, ∑ a ∈ Finset.Icc 1 c,
            Real.log p / (((p ^ a : ℕ) : ℝ) * ((p : ℝ) - 1) ^ 2) := by
          rw [Finset.sum_image hinj, Finset.sum_product]
          refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun a ha => ?_
          have hpr := (Finset.mem_filter.mp hp).2
          have ha1 := (Finset.mem_Icc.mp ha).1
          dsimp only; rw [minFac_prime_pow hpr ha1, ArithmeticFunction.vonMangoldt_apply_pow (by omega),
            ArithmeticFunction.vonMangoldt_apply_prime hpr]
  calc _ ≤ ∑ p ∈ Pset, ∑ a ∈ Finset.Icc 1 c,
            Real.log p / (((p ^ a : ℕ) : ℝ) * ((p : ℝ) - 1) ^ 2) := hgroup
    _ ≤ ∑ p ∈ Pset, 16 / (p : ℝ) ^ 2 := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hpr := (Finset.mem_filter.mp hp).2
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
        have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
        have hlog_p : Real.log p ≤ 2 * (p : ℝ) ^ (1 / 2 : ℝ) := by
          have h1 : Real.log ((p : ℝ) ^ (1 / 2 : ℝ)) ≤ (p : ℝ) ^ (1 / 2 : ℝ) - 1 :=
            Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hp0 _)
          rw [Real.log_rpow hp0] at h1; linarith
        have hgeom : ∑ a ∈ Finset.Icc 1 c, (1 : ℝ) / (p : ℝ) ^ a ≤ 2 / (p : ℝ) := by
          have h1 : ∑ a ∈ Finset.Icc 1 c, (1 / (p : ℝ)) ^ a ≤
              (1 / (p : ℝ)) * (1 / (1 - 1 / (p : ℝ))) := by
            have hsub : ∑ a ∈ Finset.Icc 1 c, (1 / (p : ℝ)) ^ a =
                (1 / (p : ℝ)) * ∑ j ∈ Finset.range c, (1 / (p : ℝ)) ^ j := by
              rw [Finset.mul_sum]
              refine Finset.sum_nbij' (fun a => a - 1) (fun j => j + 1) ?_ ?_ ?_ ?_ ?_
              · intro a ha; have := Finset.mem_Icc.mp ha; exact Finset.mem_range.mpr (by omega)
              · intro j hj; have := Finset.mem_range.mp hj; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
              · intro a ha; have := Finset.mem_Icc.mp ha; omega
              · intro j _; omega
              · intro a ha
                have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
                rw [← pow_succ', show (a - 1) + 1 = a by omega]
            rw [hsub]
            have hr0 : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
            have hr1 : 1 / (p : ℝ) < 1 := by rw [div_lt_one hp0]; linarith
            rw [geom_sum_eq hr1.ne]
            refine mul_le_mul_of_nonneg_left ?_ hr0
            have hc_nn : (0 : ℝ) ≤ (1 / (p : ℝ)) ^ c := pow_nonneg hr0 c
            rw [show ((1 / (p : ℝ)) ^ c - 1) / (1 / (p : ℝ) - 1) =
              (1 - (1 / (p : ℝ)) ^ c) / (1 - 1 / (p : ℝ)) by
                rw [div_eq_div_iff (show 1 / (p : ℝ) - 1 ≠ 0 by linarith)
                  (show 1 - 1 / (p : ℝ) ≠ 0 by linarith)]; ring]
            exact div_le_div_of_nonneg_right (by linarith) (by linarith)
          have h2 : (1 / (p : ℝ)) * (1 / (1 - 1 / (p : ℝ))) ≤ 2 / (p : ℝ) := by
            have : 1 - 1 / (p : ℝ) ≥ 1 / 2 := by
              rw [show (1 / 2 : ℝ) = 1 - 1 / 2 by norm_num]
              linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hp2]
            have : 1 / (1 - 1 / (p : ℝ)) ≤ 2 := by
              rw [div_le_iff₀ (by linarith)]; linarith
            have hpr0 : 0 ≤ 1 / (p : ℝ) := by positivity
            have h1 : (1 / (p : ℝ)) * (1 / (1 - 1 / (p : ℝ))) ≤ (1 / (p : ℝ)) * 2 :=
              mul_le_mul_of_nonneg_left this hpr0
            linarith [show (1 / (p : ℝ)) * 2 = 2 / (p : ℝ) by ring]
          calc ∑ a ∈ Finset.Icc 1 c, (1 : ℝ) / (p : ℝ) ^ a
              = ∑ a ∈ Finset.Icc 1 c, (1 / (p : ℝ)) ^ a :=
                Finset.sum_congr rfl fun a _ => by rw [one_div_pow]
            _ ≤ _ := h1.trans h2
        have hfac : ∑ a ∈ Finset.Icc 1 c, Real.log p / (((p ^ a : ℕ) : ℝ) * ((p : ℝ) - 1) ^ 2) =
            (Real.log p / ((p : ℝ) - 1) ^ 2) * ∑ a ∈ Finset.Icc 1 c, (1 : ℝ) / (p : ℝ) ^ a := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by rw [Nat.cast_pow]; field_simp
        rw [hfac]
        have hden : (p : ℝ) ^ 2 / 4 ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
        calc (Real.log p / ((p : ℝ) - 1) ^ 2) * ∑ a ∈ Finset.Icc 1 c, (1 : ℝ) / (p : ℝ) ^ a
            ≤ (2 * (p : ℝ) ^ (1 / 2 : ℝ) / ((p : ℝ) ^ 2 / 4)) * (2 / (p : ℝ)) := by gcongr
          _ = 16 * ((p : ℝ) ^ (1 / 2 : ℝ) / (p : ℝ)) / (p : ℝ) ^ 2 := by field_simp; ring
          _ ≤ 16 / (p : ℝ) ^ 2 := by
              have : (p : ℝ) ^ (1 / 2 : ℝ) ≤ (p : ℝ) :=
                Real.rpow_le_self_of_one_le (by linarith) (by norm_num)
              have : (p : ℝ) ^ (1 / 2 : ℝ) / (p : ℝ) ≤ 1 := (div_le_one hp0).mpr this
              gcongr; nlinarith
    _ ≤ ∑ m ∈ Finset.Icc 2 c, 16 / (m : ℝ) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => by positivity)
    _ ≤ 16 * ∑ m ∈ Finset.Icc 2 c, (1 / ((m : ℝ) - 1) - 1 / (m : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun m hm => ?_
        have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).1
        have hdiff : 1 / ((m : ℝ) - 1) - 1 / (m : ℝ) = 1 / ((m : ℝ) * ((m : ℝ) - 1)) := by
          have h1 : (m : ℝ) - 1 ≠ 0 := by linarith
          have h2 : (m : ℝ) ≠ 0 := by linarith
          field_simp [h1, h2]; ring
        rw [hdiff, mul_one_div]
        exact div_le_div_of_nonneg_left (by norm_num) (by nlinarith) (by nlinarith)
    _ ≤ 32 := by
        have htel (k : ℕ) : ∑ m ∈ Finset.Icc 2 (k + 2),
            (1 / ((m : ℝ) - 1) - 1 / (m : ℝ)) = 1 - 1 / ((k + 2 : ℕ) : ℝ) := by
          induction k with
          | zero => simp; norm_num
          | succ k ih =>
            rw [show k + 1 + 2 = (k + 2) + 1 by omega,
              Finset.sum_Icc_succ_top (by omega : 2 ≤ k + 3), ih]
            push_cast; ring
        have hceq : c = (c - 2) + 2 := by omega
        rw [hceq, htel (c - 2)]
        have : 0 ≤ 1 / (((c - 2) + 2 : ℕ) : ℝ) := by positivity
        linarith

private lemma t3_sum_32 (c : ℕ) (hc2 : 2 ≤ c) :
    ∑ e ∈ Finset.Icc 2 c, (1 : ℝ) / (e : ℝ) ^ (3 / 2 : ℝ) ≤ 4 := by
  have hstep : ∀ m : ℕ, 1 ≤ m →
      ∑ e ∈ Finset.Icc 2 (m + 1), (1 : ℝ) / (e : ℝ) ^ (3 / 2 : ℝ) ≤
        2 * (1 - 1 / ((m + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ)) := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0; simp
        have h1 : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
          calc (2 : ℝ) ^ (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 2 := Real.rpow_one 2
        have h2 : (1 : ℝ) / (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 1 / 2 := by
          rw [one_div_le_one_div (by positivity) (by norm_num)]
          calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
            _ ≤ (2 : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        have h3 : 1 / (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 3 / 4 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          have h4 : (4 : ℝ) ^ 2 ≤ (3 * (2 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 := by
            rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (1 / 2 : ℝ)),
              ← Real.rpow_mul (by norm_num)]; norm_num
          nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (1 / 2 : ℝ)]
        simp only [one_div] at h2 h3
        linarith
      · rw [show m + 1 + 1 = (m + 1) + 1 by omega,
          Finset.sum_Icc_succ_top (by omega : 2 ≤ m + 2)]
        have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + 1)
        have hder (t : ℝ) (ht : t ∈ Set.uIcc ((m + 1 : ℕ) : ℝ) ((m + 2 : ℕ) : ℝ)) :
            HasDerivAt (fun x : ℝ => -2 * x ^ (-(1 / 2 : ℝ))) (t ^ (-(3 / 2 : ℝ))) t := by
          have ht0 : 0 < t := by rcases Set.mem_uIcc.mp ht with h | h <;> push_cast at h <;> linarith
          have hd := (Real.hasDerivAt_rpow_const (Or.inl ht0.ne') (p := -(1 / 2))).const_mul (-2)
          convert hd using 1; norm_num; ring
        have hcont : IntervalIntegrable (fun t : ℝ => t ^ (-(3 / 2 : ℝ)))
            volume ((m + 1 : ℕ) : ℝ) ((m + 2 : ℕ) : ℝ) :=
          (continuousOn_id.rpow_const (fun t ht => Or.inl (by
            change t ≠ 0; rcases Set.mem_uIcc.mp ht with h | h <;> push_cast at h <;> linarith))).intervalIntegrable
        have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hcont
        have hle : (1 : ℝ) / ((m + 2 : ℕ) : ℝ) ^ (3 / 2 : ℝ) ≤
            ∫ t in ((m + 1 : ℕ) : ℝ)..((m + 2 : ℕ) : ℝ), t ^ (-(3 / 2 : ℝ)) := by
          rw [one_div, ← Real.rpow_neg (by positivity)]
          calc ((m + 2 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))
              = ∫ _t in ((m + 1 : ℕ) : ℝ)..((m + 2 : ℕ) : ℝ), ((m + 2 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
                rw [intervalIntegral.integral_const, smul_eq_mul]; push_cast; ring
            _ ≤ ∫ t in ((m + 1 : ℕ) : ℝ)..((m + 2 : ℕ) : ℝ), t ^ (-(3 / 2 : ℝ)) :=
                intervalIntegral.integral_mono_on (by push_cast; linarith) intervalIntegrable_const hcont
                  fun t ht => Real.rpow_le_rpow_of_nonpos (by linarith [ht.1]) ht.2 (by norm_num)
        rw [heq, Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)] at hle
        have hih := ih (by omega)
        have hm2_eq : ((m + 1 + 1 : ℕ) : ℝ) = ((m + 2 : ℕ) : ℝ) := by push_cast; ring
        rw [hm2_eq]
        have heq1 : (((m + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ))⁻¹ = 1 / ((m + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) :=
          inv_eq_one_div _
        have heq2 : (((m + 2 : ℕ) : ℝ) ^ (1 / 2 : ℝ))⁻¹ = 1 / ((m + 2 : ℕ) : ℝ) ^ (1 / 2 : ℝ) :=
          inv_eq_one_div _
        rw [heq1, heq2] at hle
        linarith
  have := hstep (c - 1) (by omega)
  rw [show (c - 1) + 1 = c by omega] at this
  have : 0 ≤ 1 / (c : ℝ) ^ (1 / 2 : ℝ) := by positivity
  linarith

theorem t3_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ n c : ℕ, 4 ^ 12 ≤ n → Even n → n ≤ c ^ 12 → c ^ 10 ≤ n →
      |∑ k ∈ Finset.Icc 1 c, ∑ e ∈ Finset.Icc 1 c,
        if (k * e).Coprime n then
          (ArithmeticFunction.moebius k : ℝ) * ArithmeticFunction.vonMangoldt e /
            ((k * e).totient : ℝ)
        else 0| ≤ C * (n : ℝ) ^ (-(1 / 200 : ℝ)) := by
  classical
  obtain ⟨Ct, hCt, ht1⟩ := Mv01Mobius.mobius_totient_zero_bound (1 / 200) (by norm_num)
  obtain ⟨Cv, hCv, hvm⟩ := vm_div_totient_sum_bound
  let Ctot : ℝ := 2 * Ct * Cv * 40 + 2 * Ct * 32 + 256
  refine ⟨Ctot, by positivity, fun n c hn hEven hlo hhi => ?_⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hc4 : 4 ≤ c := by
    by_contra hlt
    have : c ^ 12 ≤ 3 ^ 12 := Nat.pow_le_pow_left (by omega) 12
    have : 3 ^ 12 < 4 ^ 12 := by decide
    omega
  have hc2 : 2 ≤ c := by omega
  have hc1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast (by omega : 1 ≤ c)
  have hc_lo : (n : ℝ) ^ (1 / 12 : ℝ) ≤ (c : ℝ) := by
    have hr : (n : ℝ) ≤ (c : ℝ) ^ (12 : ℝ) := by exact_mod_cast hlo
    have := Real.rpow_le_rpow hn0.le hr (by norm_num : (0 : ℝ) ≤ 1 / 12)
    rw [← Real.rpow_mul (by positivity)] at this; norm_num at this; exact this
  have hc_hi : (c : ℝ) ≤ (n : ℝ) ^ (1 / 10 : ℝ) := by
    have hr : (c : ℝ) ^ (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hhi
    have := Real.rpow_le_rpow (by positivity) hr (by norm_num : (0 : ℝ) ≤ 1 / 10)
    rw [← Real.rpow_mul (by positivity)] at this; norm_num at this; exact this
  -- Swap sum: sum over e in Icc 1 c with e.Coprime n
  have hswap : (∑ k ∈ Finset.Icc 1 c, ∑ e ∈ Finset.Icc 1 c,
        if (k * e).Coprime n then
          (ArithmeticFunction.moebius k : ℝ) * ArithmeticFunction.vonMangoldt e /
            ((k * e).totient : ℝ)
        else 0) =
      ∑ e ∈ (Finset.Icc 1 c).filter (fun e => e.Coprime n ∧ IsPrimePow e),
        ArithmeticFunction.vonMangoldt e *
          ∑ k ∈ (Finset.Icc 1 c).filter (fun k => k.Coprime n),
            (ArithmeticFunction.moebius k : ℝ) / ((k * e).totient : ℝ) := by
    rw [Finset.sum_comm, Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases hce : e.Coprime n ∧ IsPrimePow e
    · rw [ite_eq_left hce, Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hck : k.Coprime n
      · rw [ite_eq_left (Nat.coprime_mul_iff_left.mpr ⟨hck, hce.1⟩), ite_eq_left hck]; ring
      · have hnot : ¬ (k * e).Coprime n := fun h => hck (Nat.coprime_mul_iff_left.mp h).1
        rw [ite_eq_right hnot, ite_eq_right hck]
    · rw [ite_eq_right hce]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hck : (k * e).Coprime n
      · rw [ite_eq_left hck]
        have hnp : ¬ IsPrimePow e := fun hp => hce ⟨(Nat.coprime_mul_iff_left.mp hck).2, hp⟩
        rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnp, mul_zero, zero_div]
      · rw [ite_eq_right hck]
  -- Split inner sum at p ∣ k vs ¬ p ∣ k for e = p^a
  rw [hswap]
  have hS_split : |∑ e ∈ (Finset.Icc 1 c).filter (fun e => e.Coprime n ∧ IsPrimePow e),
      ArithmeticFunction.vonMangoldt e *
        ∑ k ∈ (Finset.Icc 1 c).filter (fun k => k.Coprime n),
          (ArithmeticFunction.moebius k : ℝ) / ((k * e).totient : ℝ)| ≤
      |T1 n c| * (∑ e ∈ (Finset.Icc 1 c).filter (fun e => e.Coprime n ∧ IsPrimePow e),
        ArithmeticFunction.vonMangoldt e / (e.totient : ℝ)) +
      ∑ e ∈ (Finset.Icc 1 c).filter (fun e => e.Coprime n ∧ IsPrimePow e),
        ArithmeticFunction.vonMangoldt e * |T1 (e.minFac * n) (c / e.minFac)| /
          ((e : ℝ) * ((e.minFac : ℝ) - 1) ^ 2) := by
    have heq : (∑ e ∈ (Finset.Icc 1 c).filter (fun e => e.Coprime n ∧ IsPrimePow e),
        ArithmeticFunction.vonMangoldt e *
          ∑ k ∈ (Finset.Icc 1 c).filter (fun k => k.Coprime n),
            (ArithmeticFunction.moebius k : ℝ) / ((k * e).totient : ℝ)) =
        T1 n c * (∑ e ∈ (Finset.Icc 1 c).filter (fun e => e.Coprime n ∧ IsPrimePow e),
          ArithmeticFunction.vonMangoldt e / (e.totient : ℝ)) +
        ∑ e ∈ (Finset.Icc 1 c).filter (fun e => e.Coprime n ∧ IsPrimePow e),
          ArithmeticFunction.vonMangoldt e *
            (T1 (e.minFac * n) (c / e.minFac) / ((e : ℝ) * ((e.minFac : ℝ) - 1) ^ 2)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e he => ?_
      have hh := (Finset.mem_filter.mp he).2
      rw [t3_inner_eq n c e hh.2 hh.1]; ring
    rw [heq]
    calc |T1 n c * _ + _|
        ≤ |T1 n c * _| + |_| := abs_add_le _ _
      _ ≤ |T1 n c| * _ + _ := by
          gcongr
          · rw [abs_mul, abs_of_nonneg (Finset.sum_nonneg fun e _ =>
              div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _))]
          · refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
            refine Finset.sum_congr rfl fun e he => ?_
            have hp : (e.minFac : ℝ) - 1 ≥ 1 := by
              obtain ⟨p0, a0, hp0, ha0, heq0⟩ := (isPrimePow_nat_iff _).mp (Finset.mem_filter.mp he).2.2
              have hne1 : e ≠ 1 := by rw [← heq0]; exact ne_of_gt (lt_of_lt_of_le hp0.one_lt (Nat.le_self_pow ha0.ne' p0))
              have hpr := Nat.minFac_prime hne1
              have : (2 : ℝ) ≤ (e.minFac : ℝ) := by exact_mod_cast hpr.two_le
              linarith
            rw [abs_mul, abs_div, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
              abs_of_nonneg (by positivity : 0 ≤ (e : ℝ) * ((e.minFac : ℝ) - 1) ^ 2), mul_div_assoc]
  -- Bound Term A: |T1 n c| * (Cv * log c)
  have hT1_bd : |T1 n c| ≤ Ct * (n : ℝ) ^ (-(1 / 30 : ℝ)) := by
    have h1 := ht1 n c (by omega) (by omega)
    have h2 : (c : ℝ) ^ (-(1 / 2 : ℝ) + 1 / 200) ≤ (n : ℝ) ^ (-(99 / 2400 : ℝ)) := by
      calc (c : ℝ) ^ (-(1 / 2 : ℝ) + 1 / 200)
          ≤ ((n : ℝ) ^ (1 / 12 : ℝ)) ^ (-(1 / 2 : ℝ) + 1 / 200) :=
            Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hn0 _) hc_lo (by norm_num)
        _ = (n : ℝ) ^ (-(99 / 2400 : ℝ)) := by
            rw [← Real.rpow_mul hn0.le]; norm_num
    calc |T1 n c| ≤ Ct * (n : ℝ) ^ (1 / 200 : ℝ) * (c : ℝ) ^ (-(1 / 2 : ℝ) + 1 / 200) := h1
      _ ≤ Ct * (n : ℝ) ^ (1 / 200 : ℝ) * (n : ℝ) ^ (-(99 / 2400 : ℝ)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = Ct * (n : ℝ) ^ (-(87 / 2400 : ℝ)) := by
          rw [mul_assoc, ← Real.rpow_add hn0]; norm_num
      _ ≤ Ct * (n : ℝ) ^ (-(1 / 30 : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)) hCt.le
  have hTermA : |T1 n c| * (∑ e ∈ (Finset.Icc 1 c).filter (fun e => e.Coprime n ∧ IsPrimePow e),
      ArithmeticFunction.vonMangoldt e / (e.totient : ℝ)) ≤
      (2 * Ct * Cv * 40) * (n : ℝ) ^ (-(1 / 200 : ℝ)) := by
    have hlogc_le : Real.log c ≤ 40 * (n : ℝ) ^ (1 / 40 : ℝ) := by
      have h1 : Real.log ((n : ℝ) ^ (1 / 40 : ℝ)) ≤ (n : ℝ) ^ (1 / 40 : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn0 _)
      rw [Real.log_rpow hn0] at h1
      have h2 : Real.log c ≤ Real.log n := Real.log_le_log (by positivity) (by
        exact hc_hi.trans (Real.rpow_le_self_of_one_le hn1 (by norm_num)))
      linarith
    have hsum_le : ∑ e ∈ (Finset.Icc 1 c).filter (fun e => e.Coprime n ∧ IsPrimePow e),
        ArithmeticFunction.vonMangoldt e / (e.totient : ℝ) ≤ Cv * Real.log c :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _))).trans
        (hvm c hc2)
    calc |T1 n c| * _
        ≤ (Ct * (n : ℝ) ^ (-(1 / 30 : ℝ))) * (Cv * (40 * (n : ℝ) ^ (1 / 40 : ℝ))) := by
          refine mul_le_mul hT1_bd (hsum_le.trans (mul_le_mul_of_nonneg_left hlogc_le hCv.le))
            (Finset.sum_nonneg fun _ _ => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _))
            (by positivity)
      _ = 40 * Ct * Cv * (n : ℝ) ^ (-(1 / 120 : ℝ)) := by
          rw [show (Ct * (n : ℝ) ^ (-(1 / 30 : ℝ))) * (Cv * (40 * (n : ℝ) ^ (1 / 40 : ℝ))) =
            40 * Ct * Cv * ((n : ℝ) ^ (-(1 / 30 : ℝ)) * (n : ℝ) ^ (1 / 40 : ℝ)) by ring,
            ← Real.rpow_add hn0]; norm_num
      _ ≤ (2 * Ct * Cv * 40) * (n : ℝ) ^ (-(1 / 200 : ℝ)) := by
          have hle_p : (n : ℝ) ^ (-(1 / 120 : ℝ)) ≤ (n : ℝ) ^ (-(1 / 200 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
          have h1 := mul_le_mul_of_nonneg_left hle_p (by positivity : 0 ≤ 40 * Ct * Cv)
          have h2 : 0 ≤ (40 * Ct * Cv) * (n : ℝ) ^ (-(1 / 200 : ℝ)) := by positivity
          linarith
  -- Bound Term B: split e.minFac ≤ √c vs > √c
  have hTermB : ∑ e ∈ (Finset.Icc 1 c).filter (fun e => e.Coprime n ∧ IsPrimePow e),
      ArithmeticFunction.vonMangoldt e * |T1 (e.minFac * n) (c / e.minFac)| /
        ((e : ℝ) * ((e.minFac : ℝ) - 1) ^ 2) ≤
      (2 * Ct * 32 + 256) * (n : ℝ) ^ (-(1 / 200 : ℝ)) := by
    let Eset := (Finset.Icc 1 c).filter (fun e => e.Coprime n ∧ IsPrimePow e)
    rw [← Finset.sum_filter_add_sum_filter_not Eset (fun e => (e.minFac : ℝ) ≤ Real.sqrt (c : ℝ))]
    -- Small p ≤ √c: c/p ≥ √c ≥ n^{1/24}, so |T1 (p*n) (c/p)| ≤ 2 * Ct * n^{-1/200}
    have hsm : ∑ e ∈ Eset.filter (fun e => (e.minFac : ℝ) ≤ Real.sqrt (c : ℝ)),
        ArithmeticFunction.vonMangoldt e * |T1 (e.minFac * n) (c / e.minFac)| /
          ((e : ℝ) * ((e.minFac : ℝ) - 1) ^ 2) ≤
        (2 * Ct * 32) * (n : ℝ) ^ (-(1 / 200 : ℝ)) := by
      have hT_sm (e : ℕ) (he : e ∈ Eset.filter (fun e => (e.minFac : ℝ) ≤ Real.sqrt (c : ℝ))) :
          |T1 (e.minFac * n) (c / e.minFac)| ≤ 2 * Ct * (n : ℝ) ^ (-(1 / 200 : ℝ)) := by
        have heE := Finset.mem_filter.mp he
        have hec := Finset.mem_Icc.mp (Finset.mem_filter.mp heE.1).1
        have hne1 : e ≠ 1 := by
          obtain ⟨p, a, hp, ha, heq0⟩ := (isPrimePow_nat_iff _).mp (Finset.mem_filter.mp heE.1).2.2
          rw [← heq0]; exact ne_of_gt (lt_of_lt_of_le hp.one_lt (Nat.le_self_pow ha.ne' p))
        have hp_pr := Nat.minFac_prime hne1
        have hp_le : (e.minFac : ℝ) ≤ (c : ℝ) ^ (1 / 2 : ℝ) := by
          rw [← Real.sqrt_eq_rpow]; exact heE.2
        have hcp_ge_r : (1 / 2 : ℝ) * (c : ℝ) ^ (1 / 2 : ℝ) ≤ ((c / e.minFac : ℕ) : ℝ) := by
          have h1 : (c : ℝ) ≤ (e.minFac : ℝ) * (((c / e.minFac : ℕ) : ℝ) + 1) := by
            have hd := Nat.div_add_mod c e.minFac
            have hm := Nat.mod_lt c hp_pr.pos
            exact_mod_cast (show c ≤ e.minFac * (c / e.minFac + 1) by rw [mul_add, mul_one]; omega)
          have hp0 : (0 : ℝ) < (e.minFac : ℝ) := by exact_mod_cast hp_pr.pos
          have hdiv : (c : ℝ) ^ (1 / 2 : ℝ) ≤ (c : ℝ) / (e.minFac : ℝ) := by
            rw [le_div_iff₀ hp0]
            calc (c : ℝ) ^ (1 / 2 : ℝ) * (e.minFac : ℝ)
                ≤ (c : ℝ) ^ (1 / 2 : ℝ) * (c : ℝ) ^ (1 / 2 : ℝ) := by gcongr
              _ = (c : ℝ) := by rw [← Real.rpow_add (by positivity)]; norm_num
          have hcs : (2 : ℝ) ≤ (c : ℝ) ^ (1 / 2 : ℝ) := by
            have h4 : (4 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc4
            have := Real.rpow_le_rpow (by norm_num) h4 (by norm_num : (0 : ℝ) ≤ 1 / 2)
            rw [show (4 : ℝ) ^ (1 / 2 : ℝ) = 2 by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
              norm_num] at this
            exact this
          have h1' : (c : ℝ) ^ (1 / 2 : ℝ) ≤ ((c / e.minFac : ℕ) : ℝ) + 1 := by
            rw [le_div_iff₀ hp0] at hdiv; nlinarith
          linarith
        have hcp1 : 1 ≤ c / e.minFac := by
          have : e.minFac ≤ c := (Nat.minFac_le (by omega)).trans hec.2
          exact Nat.div_pos this hp_pr.pos
        have hpn_le : ((e.minFac * n : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by
          have h1 : (e.minFac : ℝ) ≤ (c : ℝ) := hp_le.trans (Real.rpow_le_self_of_one_le hc1 (by norm_num))
          have h2 : (c : ℝ) ≤ (n : ℝ) := hc_hi.trans (Real.rpow_le_self_of_one_le hn1 (by norm_num))
          rw [Nat.cast_mul]; nlinarith
        have hbd := ht1 (e.minFac * n) (c / e.minFac) (Nat.mul_pos hp_pr.pos (by omega)) hcp1
        calc |T1 (e.minFac * n) (c / e.minFac)|
            ≤ Ct * ((e.minFac * n : ℕ) : ℝ) ^ (1 / 200 : ℝ) *
                ((c / e.minFac : ℕ) : ℝ) ^ (-(1 / 2 : ℝ) + 1 / 200) := by
              unfold T1; exact hbd
          _ ≤ Ct * ((n : ℝ) ^ 2) ^ (1 / 200 : ℝ) *
                ((1 / 2 : ℝ) * (c : ℝ) ^ (1 / 2 : ℝ)) ^ (-(99 / 200 : ℝ)) := by
              have hA : ((e.minFac * n : ℕ) : ℝ) ^ (1 / 200 : ℝ) ≤ ((n : ℝ) ^ 2) ^ (1 / 200 : ℝ) :=
                Real.rpow_le_rpow (Nat.cast_nonneg _) hpn_le (by norm_num)
              have hB : ((c / e.minFac : ℕ) : ℝ) ^ (-(99 / 200 : ℝ)) ≤
                  ((1 / 2 : ℝ) * (c : ℝ) ^ (1 / 2 : ℝ)) ^ (-(99 / 200 : ℝ)) :=
                Real.rpow_le_rpow_of_nonpos (by positivity) hcp_ge_r (by norm_num)
              rw [show -(1 / 2 : ℝ) + 1 / 200 = -(99 / 200 : ℝ) by norm_num]
              exact mul_le_mul (mul_le_mul_of_nonneg_left hA hCt.le) hB
                (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)
          _ ≤ 2 * Ct * (n : ℝ) ^ (-(1 / 200 : ℝ)) := by
              have h2r : (1 / 2 : ℝ) ^ (-(99 / 200 : ℝ)) ≤ 2 := by
                rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]
                calc (2 : ℝ) ^ (99 / 200 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                  _ = 2 := Real.rpow_one 2
              have hpow : ((n : ℝ) ^ 2) ^ (1 / 200 : ℝ) *
                  ((c : ℝ) ^ (1 / 2 : ℝ)) ^ (-(99 / 200 : ℝ)) ≤ (n : ℝ) ^ (-(1 / 200 : ℝ)) := by
                have hcb := Real.rpow_le_rpow_of_nonpos
                  (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hn0 _) _)
                  (Real.rpow_le_rpow (Real.rpow_nonneg hn0.le _) hc_lo (by norm_num : (0 : ℝ) ≤ 1 / 2))
                  (by norm_num : -(99 / 200 : ℝ) ≤ 0)
                have h1 : ((n : ℝ) ^ 2) ^ (1 / 200 : ℝ) = (n : ℝ) ^ (1 / 100 : ℝ) := by
                  rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
                have h2 : (((n : ℝ) ^ (1 / 12 : ℝ)) ^ (1 / 2 : ℝ)) ^ (-(99 / 200 : ℝ)) =
                    (n : ℝ) ^ (-(99 / 4800 : ℝ)) := by
                  rw [← Real.rpow_mul hn0.le, ← Real.rpow_mul hn0.le]; norm_num
                rw [h1]
                calc (n : ℝ) ^ (1 / 100 : ℝ) * ((c : ℝ) ^ (1 / 2 : ℝ)) ^ (-(99 / 200 : ℝ))
                    ≤ (n : ℝ) ^ (1 / 100 : ℝ) * (n : ℝ) ^ (-(99 / 4800 : ℝ)) := by
                      rw [← h2]; gcongr
                  _ = (n : ℝ) ^ (-(51 / 4800 : ℝ)) := by
                      rw [← Real.rpow_add hn0]; norm_num
                  _ ≤ (n : ℝ) ^ (-(1 / 200 : ℝ)) :=
                      Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
              rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ c) _)]
              calc Ct * ((n : ℝ) ^ 2) ^ (1 / 200 : ℝ) *
                    ((1 / 2 : ℝ) ^ (-(99 / 200 : ℝ)) * ((c : ℝ) ^ (1 / 2 : ℝ)) ^ (-(99 / 200 : ℝ)))
                  = Ct * (1 / 2 : ℝ) ^ (-(99 / 200 : ℝ)) *
                    (((n : ℝ) ^ 2) ^ (1 / 200 : ℝ) * ((c : ℝ) ^ (1 / 2 : ℝ)) ^ (-(99 / 200 : ℝ))) := by ring
                _ ≤ Ct * 2 * (n : ℝ) ^ (-(1 / 200 : ℝ)) := by gcongr
                _ = 2 * Ct * (n : ℝ) ^ (-(1 / 200 : ℝ)) := by ring
      have hwt_sum := t3_small_wt_sum c hc2 (Eset.filter (fun e => (e.minFac : ℝ) ≤ Real.sqrt (c : ℝ))) (fun e he => ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1, (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2.2⟩)
      calc ∑ e ∈ Eset.filter (fun e => (e.minFac : ℝ) ≤ Real.sqrt (c : ℝ)),
            ArithmeticFunction.vonMangoldt e * |T1 (e.minFac * n) (c / e.minFac)| /
              ((e : ℝ) * ((e.minFac : ℝ) - 1) ^ 2)
          ≤ (2 * Ct * (n : ℝ) ^ (-(1 / 200 : ℝ))) *
            ∑ e ∈ Eset.filter (fun e => (e.minFac : ℝ) ≤ Real.sqrt (c : ℝ)),
              ArithmeticFunction.vonMangoldt e / ((e : ℝ) * ((e.minFac : ℝ) - 1) ^ 2) := by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun e he => ?_
            have hT := hT_sm e he
            have hnn : 0 ≤ ArithmeticFunction.vonMangoldt e / ((e : ℝ) * ((e.minFac : ℝ) - 1) ^ 2) :=
              div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
            have := mul_le_mul_of_nonneg_right hT hnn
            linarith [show ArithmeticFunction.vonMangoldt e * |T1 (e.minFac * n) (c / e.minFac)| /
              ((e : ℝ) * ((e.minFac : ℝ) - 1) ^ 2) =
              |T1 (e.minFac * n) (c / e.minFac)| *
                (ArithmeticFunction.vonMangoldt e / ((e : ℝ) * ((e.minFac : ℝ) - 1) ^ 2)) by ring]
        _ ≤ (2 * Ct * 32) * (n : ℝ) ^ (-(1 / 200 : ℝ)) := by
            have := mul_le_mul_of_nonneg_left hwt_sum (by positivity : 0 ≤ 2 * Ct * (n : ℝ) ^ (-(1 / 200 : ℝ)))
            linarith
    -- Large p > √c: |T1 (p*n) (c/p)| ≤ 8 * (c/p)^{1/4}, e ≥ p > √c, log p ≤ 2 p^{1/4}, so sum ≤ 256 * c^{-3/8}
    have hlg : ∑ e ∈ Eset.filter (fun e => ¬ (e.minFac : ℝ) ≤ Real.sqrt (c : ℝ)),
        ArithmeticFunction.vonMangoldt e * |T1 (e.minFac * n) (c / e.minFac)| /
          ((e : ℝ) * ((e.minFac : ℝ) - 1) ^ 2) ≤ 256 * (n : ℝ) ^ (-(1 / 200 : ℝ)) := by
      -- Since e = p^a ≤ c and p > √c, we must have a = 1 (so e = p)!
      have hcard : ∀ e ∈ Eset.filter (fun e => ¬ (e.minFac : ℝ) ≤ Real.sqrt (c : ℝ)),
          e.Prime ∧ (Real.sqrt (c : ℝ) < (e : ℝ)) := fun e he => by
        have heE := Finset.mem_filter.mp he
        have hec := Finset.mem_Icc.mp (Finset.mem_filter.mp heE.1).1
        obtain ⟨p, a, hp, ha, rfl⟩ := (isPrimePow_nat_iff _).mp (Finset.mem_filter.mp heE.1).2.2
        have hmf : (p ^ a).minFac = p := minFac_prime_pow hp ha
        have hp_gt : Real.sqrt (c : ℝ) < (p : ℝ) := by rw [hmf] at heE; linarith [heE.2]
        have ha1 : a = 1 := by
          by_contra hne
          have h2 : 2 ≤ a := by omega
          have : (c : ℝ) < (p : ℝ) ^ 2 := by
            have := mul_self_lt_mul_self (Real.sqrt_nonneg _) hp_gt
            rwa [Real.mul_self_sqrt (by positivity), ← sq] at this
          have hle : (p : ℝ) ^ 2 ≤ ((p ^ a : ℕ) : ℝ) := by
            rw [Nat.cast_pow]; exact pow_le_pow_right₀ (by exact_mod_cast hp.one_le) h2
          have hlec : ((p ^ a : ℕ) : ℝ) ≤ (c : ℝ) := by exact_mod_cast hec.2
          linarith
        subst ha1; simpa using ⟨hp, hp_gt⟩
      have hterm_le (e : ℕ) (he : e ∈ Eset.filter (fun e => ¬ (e.minFac : ℝ) ≤ Real.sqrt (c : ℝ))) :
          ArithmeticFunction.vonMangoldt e * |T1 (e.minFac * n) (c / e.minFac)| /
            ((e : ℝ) * ((e.minFac : ℝ) - 1) ^ 2) ≤ 64 * (c : ℝ) ^ (-(3 / 8 : ℝ)) / (e : ℝ) ^ (3 / 2 : ℝ) := by
        obtain ⟨hp, hp_gt⟩ := hcard e he
        rw [hp.minFac_eq, ArithmeticFunction.vonMangoldt_apply_prime hp]
        have hec := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1
        have hcp1 : 1 ≤ c / e := Nat.div_pos hec.2 hp.pos
        have hT_triv : |T1 (e * n) (c / e)| ≤ 8 * ((c / e : ℕ) : ℝ) ^ (1 / 4 : ℝ) := by
          calc |T1 (e * n) (c / e)|
              ≤ ∑ k ∈ Finset.Icc 1 (c / e), (1 : ℝ) / (k.totient : ℝ) := by
                refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
                refine (Finset.sum_le_sum fun k _ => ?_).trans
                  (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                    (fun _ _ _ => by positivity))
                rw [abs_div, abs_of_nonneg (Nat.cast_nonneg (k.totient) : (0 : ℝ) ≤ (k.totient : ℝ))]
                exact div_le_div_of_nonneg_right
                  (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := k)) (Nat.cast_nonneg _)
            _ ≤ 8 * ((c / e : ℕ) : ℝ) ^ (1 / 4 : ℝ) := inv_totient_sum_bound (c / e) hcp1
        have hcp_le : ((c / e : ℕ) : ℝ) ^ (1 / 4 : ℝ) ≤ (c : ℝ) ^ (1 / 8 : ℝ) := by
          have : ((c / e : ℕ) : ℝ) ≤ (c : ℝ) ^ (1 / 2 : ℝ) := by
            have h1 : (e : ℝ) * ((c / e : ℕ) : ℝ) ≤ (c : ℝ) := by exact_mod_cast Nat.mul_div_le c e
            have h2 : (c : ℝ) ^ (1 / 2 : ℝ) < (e : ℝ) := by rwa [← Real.sqrt_eq_rpow]
            nlinarith [Real.rpow_pos_of_pos (by positivity : 0 < (c : ℝ)) (1 / 2 : ℝ),
              show (c : ℝ) ^ (1 / 2 : ℝ) * (c : ℝ) ^ (1 / 2 : ℝ) = (c : ℝ) by
                rw [← Real.rpow_add (by positivity)]; norm_num]
          calc ((c / e : ℕ) : ℝ) ^ (1 / 4 : ℝ)
              ≤ ((c : ℝ) ^ (1 / 2 : ℝ)) ^ (1 / 4 : ℝ) :=
                Real.rpow_le_rpow (Nat.cast_nonneg _) this (by norm_num)
            _ = (c : ℝ) ^ (1 / 8 : ℝ) := by rw [← Real.rpow_mul (by positivity)]; norm_num
        have he2 : (2 : ℝ) ≤ (e : ℝ) := by exact_mod_cast hp.two_le
        have hlog_le : Real.log e ≤ 2 * (e : ℝ) ^ (1 / 2 : ℝ) := by
          have h1 : Real.log ((e : ℝ) ^ (1 / 2 : ℝ)) ≤ (e : ℝ) ^ (1 / 2 : ℝ) - 1 :=
            Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (by linarith) _)
          rw [Real.log_rpow (by linarith)] at h1; linarith
        have hden : (e : ℝ) ^ 2 / 4 ≤ ((e : ℝ) - 1) ^ 2 := by nlinarith
        have hc_ge : (c : ℝ) ^ (1 / 2 : ℝ) ≤ (e : ℝ) := by rw [← Real.sqrt_eq_rpow]; linarith
        calc Real.log e * |T1 (e * n) (c / e)| / ((e : ℝ) * ((e : ℝ) - 1) ^ 2)
            ≤ (2 * (e : ℝ) ^ (1 / 2 : ℝ)) * (8 * (c : ℝ) ^ (1 / 8 : ℝ)) / ((e : ℝ) * ((e : ℝ) ^ 2 / 4)) := by
              gcongr
              · exact hT_triv.trans (mul_le_mul_of_nonneg_left hcp_le (by norm_num))
          _ = 64 * (c : ℝ) ^ (1 / 8 : ℝ) / (e : ℝ) ^ (5 / 2 : ℝ) := by
              have he0 : (0 : ℝ) < (e : ℝ) := by linarith
              rw [show (e : ℝ) ^ (5 / 2 : ℝ) = (e : ℝ) ^ 3 / (e : ℝ) ^ (1 / 2 : ℝ) by
                rw [show (5 / 2 : ℝ) = 3 - 1 / 2 by norm_num, Real.rpow_sub he0, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]]
              field_simp; ring
          _ ≤ 64 * (c : ℝ) ^ (1 / 8 : ℝ) / ((c : ℝ) ^ (1 / 2 : ℝ) * (e : ℝ) ^ (3 / 2 : ℝ)) := by
              gcongr
              rw [show (e : ℝ) ^ (5 / 2 : ℝ) = (e : ℝ) * (e : ℝ) ^ (3 / 2 : ℝ) by
                rw [← Real.rpow_one_add' (by linarith) (by norm_num)]; norm_num]
              gcongr
          _ = 64 * (c : ℝ) ^ (-(3 / 8 : ℝ)) / (e : ℝ) ^ (3 / 2 : ℝ) := by
              rw [show 64 * (c : ℝ) ^ (1 / 8 : ℝ) / ((c : ℝ) ^ (1 / 2 : ℝ) * (e : ℝ) ^ (3 / 2 : ℝ)) =
                64 * ((c : ℝ) ^ (1 / 8 : ℝ) / (c : ℝ) ^ (1 / 2 : ℝ)) / (e : ℝ) ^ (3 / 2 : ℝ) by ring,
                ← Real.rpow_sub (by positivity)]
              norm_num
      have hsum_32 := t3_sum_32 c hc2
      have hcb : (c : ℝ) ^ (-(3 / 8 : ℝ)) ≤ (n : ℝ) ^ (-(1 / 200 : ℝ)) := by
        calc (c : ℝ) ^ (-(3 / 8 : ℝ))
            ≤ ((n : ℝ) ^ (1 / 12 : ℝ)) ^ (-(3 / 8 : ℝ)) :=
              Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hn0 _) hc_lo (by norm_num)
          _ = (n : ℝ) ^ (-(1 / 32 : ℝ)) := by rw [← Real.rpow_mul hn0.le]; norm_num
          _ ≤ (n : ℝ) ^ (-(1 / 200 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
      calc ∑ e ∈ Eset.filter (fun e => ¬ (e.minFac : ℝ) ≤ Real.sqrt (c : ℝ)),
            ArithmeticFunction.vonMangoldt e * |T1 (e.minFac * n) (c / e.minFac)| /
              ((e : ℝ) * ((e.minFac : ℝ) - 1) ^ 2)
          ≤ ∑ e ∈ Eset.filter (fun e => ¬ (e.minFac : ℝ) ≤ Real.sqrt (c : ℝ)),
              64 * (c : ℝ) ^ (-(3 / 8 : ℝ)) / (e : ℝ) ^ (3 / 2 : ℝ) :=
            Finset.sum_le_sum hterm_le
        _ ≤ ∑ e ∈ Finset.Icc 2 c, 64 * (c : ℝ) ^ (-(3 / 8 : ℝ)) / (e : ℝ) ^ (3 / 2 : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (fun e he => by
              have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1
              have hp := (hcard e he).1
              exact Finset.mem_Icc.mpr ⟨hp.two_le, h1.2⟩) (fun _ _ _ => by positivity)
        _ = (64 * (c : ℝ) ^ (-(3 / 8 : ℝ))) * ∑ e ∈ Finset.Icc 2 c, (1 : ℝ) / (e : ℝ) ^ (3 / 2 : ℝ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ (64 * (c : ℝ) ^ (-(3 / 8 : ℝ))) * 4 := by gcongr
        _ ≤ 256 * (n : ℝ) ^ (-(1 / 200 : ℝ)) := by linarith
    linarith
  exact hS_split.trans (by linarith)

end Mv01T3
