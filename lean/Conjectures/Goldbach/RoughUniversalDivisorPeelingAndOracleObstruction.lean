import Mathlib

private lemma binom_pow_term_le {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    x ^ n / (Nat.factorial n : ℝ) ≤ Real.exp x := by
  exact Real.pow_div_factorial_le_exp x hx n

private lemma part1_stirling (K r : ℕ) (hr : 1 ≤ r) (hrK : r ≤ K) :
    (Nat.choose K r : ℝ) ≤ (Real.exp 1 * (K : ℝ) / (r : ℝ)) ^ r := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hfact_pos : (0 : ℝ) < (Nat.factorial r : ℝ) := by exact_mod_cast Nat.factorial_pos r
  have hchoose_le : (Nat.choose K r : ℝ) ≤ (K : ℝ) ^ r / (Nat.factorial r : ℝ) := by
    rw [le_div_iff₀ hfact_pos]
    have hnat : Nat.choose K r * Nat.factorial r ≤ K ^ r := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow K r
    exact_mod_cast hnat
  have hexp_bound : (r : ℝ) ^ r / (Nat.factorial r : ℝ) ≤ Real.exp (r : ℝ) :=
    binom_pow_term_le (le_of_lt hr_pos) r
  have hinv_fact : (1 : ℝ) / (Nat.factorial r : ℝ) ≤ (Real.exp 1 / (r : ℝ)) ^ r := by
    have hrpow_pos : (0 : ℝ) < (r : ℝ) ^ r := by positivity
    rw [div_pow, ← Real.exp_nat_mul, mul_one]
    have h1 := (div_le_iff₀ hfact_pos).mp hexp_bound
    rw [div_le_div_iff₀ hfact_pos hrpow_pos]
    linarith
  calc
    (Nat.choose K r : ℝ)
      ≤ (K : ℝ) ^ r / (Nat.factorial r : ℝ) := hchoose_le
    _ = (K : ℝ) ^ r * (1 / (Nat.factorial r : ℝ)) := by ring
    _ ≤ (K : ℝ) ^ r * (Real.exp 1 / (r : ℝ)) ^ r :=
        mul_le_mul_of_nonneg_left hinv_fact (by positivity)
    _ = (Real.exp 1 * (K : ℝ) / (r : ℝ)) ^ r := by
        rw [← mul_pow]
        congr 1
        ring

private lemma part2_rcancel (L β θS r K R ρ : ℝ)
    (hL : 1 < L) (hβ : 0 < β) (hθS : 0 < θS) (hr : 1 ≤ r) (hrK : r ≤ K)
    (hR : 0 < R) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (habs : r * L ^ β ≤ 2 * R * Real.log (1 / ρ))
    (heq : 2 * R * r * L ^ β ≤ θS * L) :
    L ^ (2 * β) ≤ (θS / r ^ 2) * L * Real.log (1 / ρ) ∧
    (Real.log (1 / ρ) ≤ r * Real.log (Real.exp 1 * K / r) →
      L ^ (2 * β) ≤ (θS / r) * L * Real.log (Real.exp 1 * K / r) ∧
      L ^ (2 * β) ≤ θS * L * Real.log (Real.exp 1 * K) ∧
      (∀ ζ : ℝ, Real.exp 1 ≤ L → 0 < ζ → ζ < 1 → K ≤ L ^ (1 - ζ) →
        L ^ (2 * β) ≤ θS * L * (1 + (1 - ζ) * Real.log L))) := by
  have hL_pos : 0 < L := by linarith
  have hLβ_pos : 0 < L ^ β := Real.rpow_pos_of_pos hL_pos β
  have hr_pos : 0 < r := by linarith
  have hK_pos : 0 < K := by linarith
  have hlog_pos : 0 < Real.log (1 / ρ) :=
    Real.log_pos (by rw [one_lt_div hρ0]; exact hρ1)
  have hmain : L ^ (2 * β) ≤ (θS / r ^ 2) * L * Real.log (1 / ρ) := by
    have hmul : (r * L ^ β) * (r * L ^ β) ≤ (2 * R * Real.log (1 / ρ)) * (r * L ^ β) :=
      mul_le_mul_of_nonneg_right habs (by positivity)
    have hsq_eq : (r * L ^ β) * (r * L ^ β) = r ^ 2 * L ^ (2 * β) := by
      rw [show (2 * β : ℝ) = β + β by ring, Real.rpow_add hL_pos]
      ring
    have hrhs_eq : (2 * R * Real.log (1 / ρ)) * (r * L ^ β) =
        (2 * R * r * L ^ β) * Real.log (1 / ρ) := by ring
    have hbound : r ^ 2 * L ^ (2 * β) ≤ (θS * L) * Real.log (1 / ρ) := by
      calc
        r ^ 2 * L ^ (2 * β) = (r * L ^ β) * (r * L ^ β) := hsq_eq.symm
        _ ≤ (2 * R * Real.log (1 / ρ)) * (r * L ^ β) := hmul
        _ = (2 * R * r * L ^ β) * Real.log (1 / ρ) := hrhs_eq
        _ ≤ (θS * L) * Real.log (1 / ρ) := mul_le_mul_of_nonneg_right heq (le_of_lt hlog_pos)
    have hr2_pos : 0 < r ^ 2 := by positivity
    rw [show (θS / r ^ 2) * L * Real.log (1 / ρ) = (θS * L * Real.log (1 / ρ)) / r ^ 2 by ring]
    exact (le_div_iff₀' hr2_pos).mpr hbound
  refine ⟨hmain, ?_⟩
  intro hlog_ub
  have h1 : L ^ (2 * β) ≤ (θS / r) * L * Real.log (Real.exp 1 * K / r) := by
    calc
      L ^ (2 * β) ≤ (θS / r ^ 2) * L * Real.log (1 / ρ) := hmain
      _ ≤ (θS / r ^ 2) * L * (r * Real.log (Real.exp 1 * K / r)) :=
          mul_le_mul_of_nonneg_left hlog_ub (by positivity)
      _ = (θS / r) * L * Real.log (Real.exp 1 * K / r) := by field_simp
  have hlog_div_le : Real.log (Real.exp 1 * K / r) ≤ Real.log (Real.exp 1 * K) := by
    refine Real.log_le_log (by positivity) ?_
    exact div_le_self (by positivity) hr
  have hlog_eK_pos : 0 ≤ Real.log (Real.exp 1 * K) := by
    have heK : 1 ≤ Real.exp 1 * K := by
      have he : 1 ≤ Real.exp 1 := le_of_lt (Real.one_lt_exp_iff.mpr one_pos)
      have hK1 : 1 ≤ K := le_trans hr hrK
      nlinarith
    exact Real.log_nonneg heK
  have h2 : L ^ (2 * β) ≤ θS * L * Real.log (Real.exp 1 * K) := by
    have hθr : θS / r ≤ θS := div_le_self (le_of_lt hθS) hr
    calc
      L ^ (2 * β) ≤ (θS / r) * L * Real.log (Real.exp 1 * K / r) := h1
      _ ≤ (θS / r) * L * Real.log (Real.exp 1 * K) :=
          mul_le_mul_of_nonneg_left hlog_div_le (by positivity)
      _ ≤ θS * L * Real.log (Real.exp 1 * K) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hθr (le_of_lt hL_pos)) hlog_eK_pos
  refine ⟨h1, h2, ?_⟩
  intro ζ _ _ _ hK_le
  have hlog_eK_le : Real.log (Real.exp 1 * K) ≤ 1 + (1 - ζ) * Real.log L := by
    calc
      Real.log (Real.exp 1 * K)
        ≤ Real.log (Real.exp 1 * L ^ (1 - ζ)) :=
          Real.log_le_log (by positivity)
            (mul_le_mul_of_nonneg_left hK_le (le_of_lt (Real.exp_pos 1)))
      _ = Real.log (Real.exp 1) + Real.log (L ^ (1 - ζ)) :=
          Real.log_mul (ne_of_gt (Real.exp_pos 1)) (ne_of_gt (Real.rpow_pos_of_pos hL_pos _))
      _ = 1 + (1 - ζ) * Real.log L := by
          rw [Real.log_exp, Real.log_rpow hL_pos]
  exact le_trans h2 (mul_le_mul_of_nonneg_left hlog_eK_le (by positivity))

private lemma part3_parity_model (H : ℕ) (lam : ℕ → ℤ)
    (hlam_p : ∀ p, Nat.Prime p → lam p = -1)
    (hlam_mul : ∀ m n, lam (m * n) = lam m * lam n)
    (hlam_pm : ∀ m, 1 ≤ m → lam m = 1 ∨ lam m = -1) :
    let nu : ℕ → ℤ := fun n => if Nat.Prime n then 1 + lam (H - n) else 0
    (∀ n ∈ Finset.Ioo 0 H, 0 ≤ nu n ∧ nu n ≤ 2) ∧
    (∑ n ∈ (Finset.Ioo 0 H).filter (fun n => Nat.Prime (H - n)), nu n) = 0 ∧
    (∀ p q1 q2 : ℕ, Nat.Prime p → Nat.Prime q1 → Nat.Prime q2 → p < H → H - p = q1 * q2 → nu p = 2) ∧
    (∀ p q1 q2 q3 : ℕ, Nat.Prime p → Nat.Prime q1 → Nat.Prime q2 → Nat.Prime q3 →
      p < H → H - p = q1 * q2 * q3 → nu p = 0) ∧
    (∑ n ∈ Finset.Ioo 0 H, nu n) =
      (((Finset.Ioo 0 H).filter Nat.Prime).card : ℤ) +
        ∑ p ∈ (Finset.Ioo 0 H).filter Nat.Prime, lam (H - p) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    have hlt : n < H := (Finset.mem_Ioo.mp hn).2
    have hsub : 1 ≤ H - n := by omega
    by_cases hp : Nat.Prime n
    · simp only [hp, ↓reduceIte]
      rcases hlam_pm (H - n) hsub with h1 | hm1
      · rw [h1]; omega
      · rw [hm1]; omega
    · simp [hp]
  · refine Finset.sum_eq_zero fun n hn => ?_
    have hq : Nat.Prime (H - n) := (Finset.mem_filter.mp hn).2
    by_cases hp : Nat.Prime n
    · simp only [hp, ↓reduceIte, hlam_p (H - n) hq]; norm_num
    · simp [hp]
  · intro p q1 q2 hp hq1 hq2 _ heq
    simp only [hp, ↓reduceIte, heq, hlam_mul, hlam_p q1 hq1, hlam_p q2 hq2]
    norm_num
  · intro p q1 q2 q3 hp hq1 hq2 hq3 _ heq
    simp only [hp, ↓reduceIte, heq, hlam_mul, hlam_p q1 hq1, hlam_p q2 hq2, hlam_p q3 hq3]
    norm_num
  · rw [← Finset.sum_filter]
    rw [Finset.sum_add_distrib]
    simp

private lemma part4_barrier :
    (∀ θ : ℝ, 0 < θ → (2 / θ < 2 ↔ 1 < θ)) ∧
    (∀ (N D : ℕ) (A : Finset ℕ) (w : ℕ → ℝ),
      A ⊆ Finset.Icc 1 N → N ≤ D →
      (∑ d ∈ Finset.Ioc N D, w d * ((A.filter (fun a => d ∣ a)).card : ℝ)) = 0 ∧
      (∑ d ∈ Finset.Icc 1 D, w d * (((A.filter (fun a => d ∣ a)).card : ℝ) - (A.card : ℝ) / (d : ℝ))) =
        (∑ d ∈ Finset.Icc 1 N, w d * (((A.filter (fun a => d ∣ a)).card : ℝ) - (A.card : ℝ) / (d : ℝ))) -
          (A.card : ℝ) * ∑ d ∈ Finset.Ioc N D, w d / (d : ℝ)) := by
  refine ⟨?_, ?_⟩
  · intro θ hθ
    rw [div_lt_iff₀ hθ]
    constructor <;> intro h <;> linarith
  · intro N D A w hA hND
    have hzero_filter : ∀ d ∈ Finset.Ioc N D, A.filter (fun a => d ∣ a) = ∅ := by
      intro d hd
      have hdgt : N < d := (Finset.mem_Ioc.mp hd).1
      rw [Finset.filter_eq_empty_iff]
      intro a ha hdvd
      have haI := Finset.mem_Icc.mp (hA ha)
      have hle : d ≤ a := Nat.le_of_dvd (by omega) hdvd
      omega
    have hzero : (∑ d ∈ Finset.Ioc N D, w d * ((A.filter (fun a => d ∣ a)).card : ℝ)) = 0 := by
      refine Finset.sum_eq_zero fun d hd => ?_
      rw [hzero_filter d hd]
      simp
    refine ⟨hzero, ?_⟩
    have hunion : Finset.Icc 1 D = Finset.Icc 1 N ∪ Finset.Ioc N D := by
      ext d
      simp only [Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_union]
      omega
    have hdisj : Disjoint (Finset.Icc 1 N) (Finset.Ioc N D) := by
      rw [Finset.disjoint_left]
      intro d hd1 hd2
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at hd1 hd2
      omega
    rw [hunion, Finset.sum_union hdisj]
    have htail :
        (∑ d ∈ Finset.Ioc N D, w d * (((A.filter (fun a => d ∣ a)).card : ℝ) - (A.card : ℝ) / (d : ℝ))) =
          -(A.card : ℝ) * ∑ d ∈ Finset.Ioc N D, w d / (d : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [hzero_filter d hd]
      simp
      ring
    rw [htail]
    ring

theorem Conjectures.Goldbach.RoughUniversalDivisorPeelingAndOracleObstruction : (by
  classical
  exact
    (∀ K r : ℕ, 1 ≤ r → r ≤ K →
      (Nat.choose K r : ℝ) ≤ (Real.exp 1 * (K : ℝ) / (r : ℝ)) ^ r) ∧
    (∀ L β θS r K R ρ : ℝ,
      1 < L → 0 < β → 0 < θS → 1 ≤ r → r ≤ K → 0 < R → 0 < ρ → ρ < 1 →
      r * L ^ β ≤ 2 * R * Real.log (1 / ρ) →
      2 * R * r * L ^ β ≤ θS * L →
      L ^ (2 * β) ≤ (θS / r ^ 2) * L * Real.log (1 / ρ) ∧
      (Real.log (1 / ρ) ≤ r * Real.log (Real.exp 1 * K / r) →
        L ^ (2 * β) ≤ (θS / r) * L * Real.log (Real.exp 1 * K / r) ∧
        L ^ (2 * β) ≤ θS * L * Real.log (Real.exp 1 * K) ∧
        (∀ ζ : ℝ, Real.exp 1 ≤ L → 0 < ζ → ζ < 1 → K ≤ L ^ (1 - ζ) →
          L ^ (2 * β) ≤ θS * L * (1 + (1 - ζ) * Real.log L)))) ∧
    (∀ (H : ℕ) (lam : ℕ → ℤ),
      4 ≤ H → Even H →
      lam 1 = 1 →
      (∀ p, Nat.Prime p → lam p = -1) →
      (∀ m n, lam (m * n) = lam m * lam n) →
      (∀ m, 1 ≤ m → lam m = 1 ∨ lam m = -1) →
      let nu : ℕ → ℤ := fun n => if Nat.Prime n then 1 + lam (H - n) else 0
      (∀ n ∈ Finset.Ioo 0 H, 0 ≤ nu n ∧ nu n ≤ 2) ∧
      (∑ n ∈ (Finset.Ioo 0 H).filter (fun n => Nat.Prime (H - n)), nu n) = 0 ∧
      (∀ p q1 q2 : ℕ, Nat.Prime p → Nat.Prime q1 → Nat.Prime q2 → p < H → H - p = q1 * q2 → nu p = 2) ∧
      (∀ p q1 q2 q3 : ℕ, Nat.Prime p → Nat.Prime q1 → Nat.Prime q2 → Nat.Prime q3 →
        p < H → H - p = q1 * q2 * q3 → nu p = 0) ∧
      (∑ n ∈ Finset.Ioo 0 H, nu n) =
        (((Finset.Ioo 0 H).filter Nat.Prime).card : ℤ) +
          ∑ p ∈ (Finset.Ioo 0 H).filter Nat.Prime, lam (H - p)) ∧
    ((∀ θ : ℝ, 0 < θ → (2 / θ < 2 ↔ 1 < θ)) ∧
      (∀ (N D : ℕ) (A : Finset ℕ) (w : ℕ → ℝ),
        A ⊆ Finset.Icc 1 N → N ≤ D →
        (∑ d ∈ Finset.Ioc N D, w d * ((A.filter (fun a => d ∣ a)).card : ℝ)) = 0 ∧
        (∑ d ∈ Finset.Icc 1 D, w d * (((A.filter (fun a => d ∣ a)).card : ℝ) - (A.card : ℝ) / (d : ℝ))) =
          (∑ d ∈ Finset.Icc 1 N, w d * (((A.filter (fun a => d ∣ a)).card : ℝ) - (A.card : ℝ) / (d : ℝ))) -
            (A.card : ℝ) * ∑ d ∈ Finset.Ioc N D, w d / (d : ℝ)))) := by
  classical
  refine ⟨?_, ?_, ?_, part4_barrier⟩
  · intro K r hr hrK
    exact part1_stirling K r hr hrK
  · intro L β θS r K R ρ hL hβ hθS hr hrK hR hρ0 hρ1 habs heq
    exact part2_rcancel L β θS r K R ρ hL hβ hθS hr hrK hR hρ0 hρ1 habs heq
  · intro H lam _ _ _ hlp hlm hlpm
    exact part3_parity_model H lam hlp hlm hlpm
