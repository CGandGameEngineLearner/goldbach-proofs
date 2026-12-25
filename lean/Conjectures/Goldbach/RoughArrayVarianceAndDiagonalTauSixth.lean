import Mathlib

theorem Conjectures.Goldbach.RoughArrayVarianceAndDiagonalTauSixth : (by
  classical
  exact
    (∀ (b : ℕ) (Ω : Finset ℕ) (μ : ℕ → ℝ) (X : Fin b → ℕ → ℝ) (CK : ℝ),
      1 ≤ b → (∀ ω ∈ Ω, 0 ≤ μ ω) → 0 ≤ CK →
      (∀ i j : Fin b, i ≠ j → (∑ ω ∈ Ω, μ ω * X i ω * X j ω) = 0) →
      (∀ i : Fin b, (∑ ω ∈ Ω, μ ω * (X i ω) ^ 2) ≤ CK) →
      (∑ ω ∈ Ω, μ ω * ((∑ i : Fin b, X i ω) / (b : ℝ)) ^ 2) =
        (∑ i : Fin b, ∑ ω ∈ Ω, μ ω * (X i ω) ^ 2) / ((b : ℝ) ^ 2) ∧
      (∑ ω ∈ Ω, μ ω * ((∑ i : Fin b, X i ω) / (b : ℝ)) ^ 2) ≤ CK / (b : ℝ)) ∧
    (∀ (b : ℕ) (x : Fin b → ℝ), 1 ≤ b →
      ((∑ i : Fin b, x i) / (b : ℝ)) ^ 2 ≤ (∑ i : Fin b, (x i) ^ 2) / (b : ℝ) ∧
      (∑ i : Fin b, x i) ^ 2 =
        (∑ i : Fin b, (x i) ^ 2) + ∑ i : Fin b, ∑ j ∈ Finset.univ.erase i, x i * x j) ∧
    (∀ S : Finset ℕ, (∀ v ∈ S, 3 ≤ v ∧ Odd v) →
      (∑ v ∈ S, (v.divisors.card : ℝ) *
        ∑ e ∈ ((v - 1) / 2).divisors, ((((v - 1) / 2) / e).divisors.card : ℝ) ^ 2) ≤
      ∑ v ∈ S, (v.divisors.card : ℝ) * ((v - 1).divisors.card : ℝ) ^ 3) ∧
    (∀ S : Finset ℕ,
      (∑ v ∈ S, (v.divisors.card : ℝ) * ((v - 1).divisors.card : ℝ) ^ 3) ≤
        Real.sqrt (∑ v ∈ S, (v.divisors.card : ℝ) ^ 2) *
          Real.sqrt (∑ v ∈ S, ((v - 1).divisors.card : ℝ) ^ 6))) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro b Ω μ X CK hb hμ hCK horth hdiag
    have hbpos : (0 : ℝ) < b := by exact_mod_cast (show 0<b by omega)
    have hExpand (ω : ℕ) :
        μ ω * (∑ i : Fin b, X i ω)^2 =
          ∑ i : Fin b, ∑ j : Fin b, μ ω * X i ω * X j ω := by
      simp only [pow_two, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm]
    have hSum : (∑ ω ∈ Ω, μ ω * (∑ i : Fin b, X i ω)^2) =
        ∑ i : Fin b, ∑ ω ∈ Ω, μ ω * (X i ω)^2 := by
      simp_rw [hExpand]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm, Finset.sum_eq_single i]
      · simp only [pow_two, mul_assoc]
      · intro j _ hji
        exact horth i j (Ne.symm hji)
      · simp
    have hDiv : (∑ ω ∈ Ω, μ ω * ((∑ i : Fin b, X i ω) / (b:ℝ))^2) =
        (∑ ω ∈ Ω, μ ω * (∑ i : Fin b, X i ω)^2) / (b:ℝ)^2 := by
      rw [div_eq_mul_inv, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro ω _
      rw [div_pow, div_eq_mul_inv]
      ring
    refine ⟨hDiv.trans (congrArg (fun z : ℝ => z/(b:ℝ)^2) hSum), ?_⟩
    rw [hDiv, hSum]
    have hle : (∑ i : Fin b, ∑ ω ∈ Ω, μ ω * (X i ω)^2) ≤ (b:ℝ)*CK := by
      calc
        _ ≤ ∑ _i : Fin b, CK := Finset.sum_le_sum (fun i _ => hdiag i)
        _ = _ := by simp
    calc
      _ ≤ ((b:ℝ)*CK)/(b:ℝ)^2 := div_le_div_of_nonneg_right hle (sq_nonneg _)
      _ = CK/(b:ℝ) := by field_simp
  · intro b x hb
    have hbpos : (0 : ℝ) < b := by exact_mod_cast (show 0<b by omega)
    constructor
    · have hc := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin b)) x (fun _ => (1:ℝ))
      simp at hc
      rw [div_pow]
      calc
        _ ≤ ((∑ i : Fin b, (x i)^2) * (b:ℝ))/(b:ℝ)^2 := div_le_div_of_nonneg_right hc (sq_nonneg _)
        _ = _ := by field_simp
    · have hrow (i : Fin b) :
          (∑ j : Fin b, x i*x j) = (x i)^2 + ∑ j ∈ Finset.univ.erase i, x i*x j := by
        rw [pow_two]
        exact (Finset.add_sum_erase Finset.univ (fun j : Fin b => x i*x j) (Finset.mem_univ i)).symm
      rw [pow_two, Finset.sum_mul]
      simp_rw [Finset.mul_sum, hrow, Finset.sum_add_distrib]
  · intro S hS
    apply Finset.sum_le_sum
    intro v hv
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    let t := (v-1)/2
    let D := ((v-1).divisors.card : ℝ)
    obtain ⟨h3, ⟨k, hk⟩⟩ := hS v hv
    have hn : v-1 ≠ 0 := by omega
    have htd : t ∣ v-1 := ⟨2, by dsimp [t]; omega⟩
    have hcard : (t.divisors.card:ℝ) ≤ D := by
      dsimp [D]
      exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd hn htd)
    change (∑ e ∈ t.divisors, ((t/e).divisors.card : ℝ)^2) ≤ D^3
    calc
      _ ≤ ∑ _e ∈ t.divisors, D^2 := by
        apply Finset.sum_le_sum
        intro e he
        have hed := (Nat.mem_divisors.mp he).1
        have hdiv : t/e ∣ v-1 := (Nat.div_dvd_of_dvd hed).trans htd
        have hc : ((t/e).divisors.card : ℝ) ≤ D := by
          dsimp [D]
          exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd hn hdiv)
        exact (sq_le_sq₀ (by positivity) (by dsimp [D]; positivity)).2 hc
      _ = (t.divisors.card:ℝ)*D^2 := by simp
      _ ≤ D*D^2 := mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
      _ = D^3 := by ring
  · intro S
    have h := Real.sum_mul_le_sqrt_mul_sqrt S (fun v => (v.divisors.card:ℝ))
      (fun v => ((v-1).divisors.card:ℝ)^3)
    simpa only [← pow_mul] using h
