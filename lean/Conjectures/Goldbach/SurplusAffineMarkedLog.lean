import Mathlib

private lemma sum_moebius_divisors_eq (m : ℕ) (hm : 0 < m) :
    ∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℝ) = if m = 1 then 1 else 0 := by
  have h := congrFun (congrArg DFunLike.coe ArithmeticFunction.moebius_mul_coe_zeta) m
  have hL : (ArithmeticFunction.moebius * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) m =
      ∑ d ∈ m.divisors, ArithmeticFunction.moebius d := by
    rw [ArithmeticFunction.mul_apply,
        Nat.sum_divisorsAntidiagonal
          (fun a b => ArithmeticFunction.moebius a * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) b)]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd0 : m / d ≠ 0 := by
      have hdiv := Nat.dvd_of_mem_divisors hd
      have hmul := Nat.mul_div_cancel' hdiv
      intro h0; rw [h0, mul_zero] at hmul; omega
    simp [ArithmeticFunction.zeta_apply, hd0]
  have hR : (1 : ArithmeticFunction ℤ) m = if m = 1 then 1 else 0 := by
    simp [ArithmeticFunction.one_apply]
  have hZ : ∑ d ∈ m.divisors, ArithmeticFunction.moebius d = if m = 1 then 1 else 0 := by
    rw [← hL, h, hR]
  have hcast : ((∑ d ∈ m.divisors, ArithmeticFunction.moebius d : ℤ) : ℝ) =
      ((if m = 1 then (1 : ℤ) else 0) : ℝ) := by exact_mod_cast hZ
  simpa using hcast

private lemma sum_moebius_mul_log_div_eq_vonMangoldt (m : ℕ) (W : ℝ) (hm : 1 < m) (hW : 0 < W) :
    ∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℝ) * Real.log (W / (d : ℝ)) =
      ArithmeticFunction.vonMangoldt m := by
  have hlog_split : ∀ d ∈ m.divisors,
      (ArithmeticFunction.moebius d : ℝ) * Real.log (W / (d : ℝ)) =
      (ArithmeticFunction.moebius d : ℝ) * Real.log W -
      (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ) := by
    intro d hd
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) (by omega)
    have hd_posR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
    rw [Real.log_div hW.ne' hd_posR.ne']
    ring
  rw [Finset.sum_congr rfl hlog_split, Finset.sum_sub_distrib, ← Finset.sum_mul,
      sum_moebius_divisors_eq m (by omega), if_neg (by omega), zero_mul, zero_sub]
  have hvm := ArithmeticFunction.sum_moebius_mul_log_eq (n := m)
  simp only [ArithmeticFunction.log_apply] at hvm
  linarith [hvm]

theorem Conjectures.Goldbach.SurplusAffineMarkedLog : (by
  classical
  exact
    ∀ (n : ℕ) (V : ℝ) (s : Finset ℕ) (h : ℕ → ℝ), 1 < n → 0 < V →
      (∀ r ∈ s, r.Prime ∧ r ∣ n ∧ r < n ∧ ¬ r^2 ∣ n) →
      (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) *
        (1 + ∑ r ∈ s.filter (fun r => r ∣ d), h r) * Real.log (V/(d:ℝ))) =
      ArithmeticFunction.vonMangoldt n - ∑ r ∈ s, h r * ArithmeticFunction.vonMangoldt (n/r)) := by
  classical
  intro n V s h hn hV hs
  have hdist : ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) *
        (1 + ∑ r ∈ s.filter (fun r => r ∣ d), h r) * Real.log (V / (d : ℝ)) =
      (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) * Real.log (V / (d : ℝ))) +
      ∑ d ∈ n.divisors, (∑ r ∈ s.filter (fun r => r ∣ d),
        h r * ((ArithmeticFunction.moebius d : ℝ) * Real.log (V / (d : ℝ)))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    have : (ArithmeticFunction.moebius d : ℝ) *
          (1 + ∑ r ∈ s.filter (fun r => r ∣ d), h r) * Real.log (V / (d : ℝ)) =
        (ArithmeticFunction.moebius d : ℝ) * Real.log (V / (d : ℝ)) +
        (∑ r ∈ s.filter (fun r => r ∣ d), h r) *
          ((ArithmeticFunction.moebius d : ℝ) * Real.log (V / (d : ℝ))) := by ring
    rw [this, Finset.sum_mul]
  rw [hdist, sum_moebius_mul_log_div_eq_vonMangoldt n V hn hV]
  have hswap : ∑ d ∈ n.divisors, (∑ r ∈ s.filter (fun r => r ∣ d),
        h r * ((ArithmeticFunction.moebius d : ℝ) * Real.log (V / (d : ℝ)))) =
      ∑ r ∈ s, h r *
        ∑ d ∈ n.divisors.filter (fun d => r ∣ d),
          (ArithmeticFunction.moebius d : ℝ) * Real.log (V / (d : ℝ)) := by
    have hL : ∀ d ∈ n.divisors,
        (∑ r ∈ s.filter (fun r => r ∣ d),
          h r * ((ArithmeticFunction.moebius d : ℝ) * Real.log (V / (d : ℝ)))) =
        ∑ r ∈ s, if r ∣ d then h r * ((ArithmeticFunction.moebius d : ℝ) * Real.log (V / (d : ℝ))) else 0 :=
      fun d _ => Finset.sum_filter _ _
    rw [Finset.sum_congr rfl hL, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.sum_filter, Finset.mul_sum]
  rw [hswap]
  have hmark : ∀ r ∈ s,
      ∑ d ∈ n.divisors.filter (fun d => r ∣ d),
        (ArithmeticFunction.moebius d : ℝ) * Real.log (V / (d : ℝ)) =
      -ArithmeticFunction.vonMangoldt (n / r) := by
    intro r hr
    rcases hs r hr with ⟨hrp, hr_dvd, hr_lt, hnsq⟩
    have hr_pos : 0 < r := hrp.pos
    have hnr_gt1 : 1 < n / r := by
      rcases hr_dvd with ⟨k, hk⟩
      have hk_eq : n / r = k := by
        rw [hk, Nat.mul_div_cancel_left k hr_pos]
      rw [hk_eq]
      by_contra hle
      push_neg at hle
      have : n ≤ r * 1 := by rw [hk]; exact Nat.mul_le_mul_left r hle
      omega
    have hbij : ∑ d ∈ n.divisors.filter (fun d => r ∣ d),
          (ArithmeticFunction.moebius d : ℝ) * Real.log (V / (d : ℝ)) =
        ∑ e ∈ (n / r).divisors,
          -((ArithmeticFunction.moebius e : ℝ) * Real.log ((V / (r : ℝ)) / (e : ℝ))) := by
      symm
      refine Finset.sum_bij (fun e _ => r * e) ?_ ?_ ?_ ?_
      · intro e he
        have he_dvd : e ∣ n / r := Nat.dvd_of_mem_divisors he
        refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_, by omega⟩, dvd_mul_right r e⟩
        calc r * e ∣ r * (n / r) := Nat.mul_dvd_mul_left r he_dvd
          _ = n := Nat.mul_div_cancel' hr_dvd
      · intro e₁ _ e₂ _ heq
        exact Nat.eq_of_mul_eq_mul_left hr_pos heq
      · intro d hd
        rcases Finset.mem_filter.mp hd with ⟨hd_div, ⟨e, rfl⟩⟩
        have hd_dvd : r * e ∣ n := Nat.dvd_of_mem_divisors hd_div
        have he_dvd : e ∣ n / r := by
          rcases hd_dvd with ⟨k, hk⟩
          refine ⟨k, ?_⟩
          have : r * (n / r) = r * (e * k) := by
            rw [Nat.mul_div_cancel' hr_dvd, hk]; ring
          exact Nat.eq_of_mul_eq_mul_left hr_pos this
        exact ⟨e, Nat.mem_divisors.mpr ⟨he_dvd, by omega⟩, rfl⟩
      · intro e he
        have he_dvd : e ∣ n / r := Nat.dvd_of_mem_divisors he
        have hnot_re : ¬ (r ∣ e) := by
          intro hre
          apply hnsq
          have : r * r ∣ r * (n / r) := Nat.mul_dvd_mul_left r (hre.trans he_dvd)
          simpa [pow_two, Nat.mul_div_cancel' hr_dvd] using this
        have hcop : Nat.Coprime r e := hrp.coprime_iff_not_dvd.mpr hnot_re
        have hmu : ArithmeticFunction.moebius (r * e) =
            ArithmeticFunction.moebius r * ArithmeticFunction.moebius e :=
          ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop
        have hmu_r : ArithmeticFunction.moebius r = -1 :=
          ArithmeticFunction.moebius_apply_prime hrp
        have hmuC : (ArithmeticFunction.moebius (r * e) : ℝ) = -(ArithmeticFunction.moebius e : ℝ) := by
          rw [hmu, hmu_r]; push_cast; ring
        have hdiv_eq : V / ((r * e : ℕ) : ℝ) = (V / (r : ℝ)) / (e : ℝ) := by
          push_cast; rw [div_div]
        rw [hmuC, hdiv_eq]
        ring
    rw [hbij, Finset.sum_neg_distrib,
        sum_moebius_mul_log_div_eq_vonMangoldt (n / r) (V / (r : ℝ)) hnr_gt1
          (div_pos hV (by exact_mod_cast hr_pos))]
  have hfin : ∑ r ∈ s, h r *
        ∑ d ∈ n.divisors.filter (fun d => r ∣ d),
          (ArithmeticFunction.moebius d : ℝ) * Real.log (V / (d : ℝ)) =
      -(∑ r ∈ s, h r * ArithmeticFunction.vonMangoldt (n / r)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [hmark r hr]
    ring
  rw [hfin]
  ring
