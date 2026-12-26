import Mathlib

theorem Conjectures.Goldbach.RoughDobinskiBellAndFourRangePolylogAverage : (by
  classical
  exact
    (∀ (P : ℕ), 2 ≤ P →
      2 * ∑ p ∈ (Finset.Icc 2 P).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) ^ 2) < 1) ∧
    (∀ (S : Finset ℕ) (a : ℕ → ℝ),
      (∀ p ∈ S, 0 ≤ a p) →
      (∏ p ∈ S, (1 + a p)) ≤ Real.exp (∑ p ∈ S, a p)) ∧
    (∀ (M : ℕ) (X : Fin M → ℝ) (A η : ℝ),
      1 ≤ M → 0 < η →
      (∀ k : Fin M, 0 ≤ X k ∧ X k ≤ A) →
      (1 / (M : ℝ)) * ∑ k : Fin M, X k ≤ η →
      (1 / (M : ℝ)) * ∑ k : Fin M, Real.exp (X k) ≤
        Real.exp (Real.sqrt η) + Real.sqrt η * Real.exp A) ∧
    (∀ (p : ℕ) [Fact p.Prime] (a b : ZMod p),
      a ≠ 0 →
      ((Finset.univ : Finset (ZMod p)).filter (fun k => a * k ^ 2 = b)).card ≤ 2) ∧
    (∀ (J K : ℕ) (S : ℝ),
      1 ≤ J → 0 ≤ S → S ≤ (J : ℝ) / 4 →
      ∑ m ∈ Finset.Icc (J + 1) K, S ^ m / ((m.factorial : ℕ) : ℝ) ≤
        ((3 : ℝ) / 4) ^ J)) := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) 2 * ∑_{p ≤ P prime} 1/p^2 < 1
    intro P _hP
    have htele : ∀ m : ℕ, 4 ≤ m →
        ∑ k ∈ Finset.Icc 5 m, (1 : ℝ) / (((2 * k + 1 : ℕ) : ℝ) ^ 2) ≤
          1 / 18 - 1 / (2 * (2 * (m : ℝ) + 1)) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base =>
        have hempty : Finset.Icc 5 4 = ∅ := by decide
        rw [hempty, Finset.sum_empty]
        norm_num
      | succ m hm ih =>
        have hsplit : Finset.Icc 5 (m + 1) = insert (m + 1) (Finset.Icc 5 m) := by
          ext x
          simp [Finset.mem_Icc]
          omega
        rw [hsplit, Finset.sum_insert (by simp [Finset.mem_Icc])]
        have hstep : (1 : ℝ) / (((2 * (m + 1) + 1 : ℕ) : ℝ) ^ 2) ≤
            1 / (2 * (2 * (m : ℝ) + 1)) - 1 / (2 * (2 * ((m + 1 : ℕ) : ℝ) + 1)) := by
          have hm1 : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
          have hm2 : (0 : ℝ) < 2 * (m : ℝ) + 3 := by positivity
          push_cast
          have h1 : (2 * ((m : ℝ) + 1) + 1) = 2 * (m : ℝ) + 3 := by ring
          rw [h1]
          rw [show (1 : ℝ) / (2 * (2 * (m : ℝ) + 1)) - 1 / (2 * (2 * (m : ℝ) + 3)) =
              1 / ((2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 3)) by field_simp; ring]
          exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
        linarith
    have hsub : (Finset.Icc 2 P).filter Nat.Prime ⊆
        ({2, 3, 5, 7} : Finset ℕ) ∪ (Finset.Icc 5 (max 4 P)).image (fun k => 2 * k + 1) := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_Icc] at hp
      rcases lt_or_ge p 11 with hlt | hge
      · apply Finset.mem_union_left
        have hpr := hp.2
        have hp2 := hp.1.1
        interval_cases p <;> simp_all <;> norm_num at hpr
      · apply Finset.mem_union_right
        rw [Finset.mem_image]
        have hodd : p % 2 = 1 := by
          have := hp.2.eq_two_or_odd
          omega
        refine ⟨p / 2, ?_, ?_⟩
        · rw [Finset.mem_Icc]
          omega
        · omega
    have hdisj : Disjoint ({2, 3, 5, 7} : Finset ℕ)
        ((Finset.Icc 5 (max 4 P)).image (fun k : ℕ => 2 * k + 1)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
      rw [Finset.mem_image] at hx2
      obtain ⟨k, hk, rfl⟩ := hx2
      rw [Finset.mem_Icc] at hk
      omega
    have hsum1 : ∑ p ∈ (Finset.Icc 2 P).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) ^ 2) ≤
        (∑ p ∈ ({2, 3, 5, 7} : Finset ℕ), (1 : ℝ) / ((p : ℝ) ^ 2)) +
        ∑ p ∈ (Finset.Icc 5 (max 4 P)).image (fun k : ℕ => 2 * k + 1), (1 : ℝ) / ((p : ℝ) ^ 2) := by
      calc ∑ p ∈ (Finset.Icc 2 P).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) ^ 2)
          ≤ ∑ p ∈ ({2, 3, 5, 7} : Finset ℕ) ∪
              (Finset.Icc 5 (max 4 P)).image (fun k : ℕ => 2 * k + 1), (1 : ℝ) / ((p : ℝ) ^ 2) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ = _ := Finset.sum_union hdisj
    have hinj : Set.InjOn (fun k : ℕ => 2 * k + 1) (Finset.Icc 5 (max 4 P)) := by
      intro a _ b _ hab
      dsimp at hab
      omega
    have hsum2 : ∑ p ∈ (Finset.Icc 5 (max 4 P)).image (fun k : ℕ => 2 * k + 1),
          (1 : ℝ) / ((p : ℝ) ^ 2) ≤ 1 / 18 := by
      rw [Finset.sum_image hinj]
      have h := htele (max 4 P) (le_max_left 4 P)
      have hpos : (0 : ℝ) ≤ 1 / (2 * (2 * ((max 4 P : ℕ) : ℝ) + 1)) := by positivity
      linarith
    have hsmall : ∑ p ∈ ({2, 3, 5, 7} : Finset ℕ), (1 : ℝ) / ((p : ℝ) ^ 2) =
        1 / 4 + 1 / 9 + 1 / 25 + 1 / 49 := by
      norm_num [Finset.sum_insert, Finset.sum_singleton]
    linarith
  · -- (2) ∏ (1 + a p) ≤ exp (∑ a p)
    intro S a ha
    induction S using Finset.induction_on with
    | empty => simp
    | @insert x s hx ih =>
      rw [Finset.prod_insert hx, Finset.sum_insert hx, Real.exp_add]
      have hx0 : 0 ≤ a x := ha x (Finset.mem_insert_self x s)
      have hx1 : 1 + a x ≤ Real.exp (a x) := by linarith [Real.add_one_le_exp (a x)]
      have hs : ∏ p ∈ s, (1 + a p) ≤ Real.exp (∑ p ∈ s, a p) :=
        ih (fun p hp => ha p (Finset.mem_insert_of_mem hp))
      have hs0 : 0 ≤ ∏ p ∈ s, (1 + a p) :=
        Finset.prod_nonneg (fun p hp => by linarith [ha p (Finset.mem_insert_of_mem hp)])
      exact mul_le_mul hx1 hs hs0 (Real.exp_pos _).le
  · -- (3) Markov exponential bound
    intro M X A η hM hη hX havg
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsqrt_pos : 0 < Real.sqrt η := Real.sqrt_pos.mpr hη
    let S : Finset (Fin M) := Finset.univ.filter (fun k => Real.sqrt η < X k)
    have hsum_X : ∑ k : Fin M, X k ≤ (M : ℝ) * η := by
      have := mul_le_mul_of_nonneg_left havg hMpos.le
      field_simp at this
      linarith
    have hcard_S : (S.card : ℝ) ≤ (M : ℝ) * Real.sqrt η := by
      have h1 : (S.card : ℝ) * Real.sqrt η ≤ ∑ k ∈ S, X k := by
        calc (S.card : ℝ) * Real.sqrt η
            = ∑ _k ∈ S, Real.sqrt η := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ k ∈ S, X k :=
              Finset.sum_le_sum (fun k hk => le_of_lt (Finset.mem_filter.mp hk).2)
      have h2 : ∑ k ∈ S, X k ≤ ∑ k : Fin M, X k :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun k _ _ => (hX k).1)
      have h3 : (M : ℝ) * η = (M : ℝ) * Real.sqrt η * Real.sqrt η := by
        rw [mul_assoc, Real.mul_self_sqrt hη.le]
      nlinarith
    have hsplit : ∑ k : Fin M, Real.exp (X k) =
        (∑ k ∈ S, Real.exp (X k)) + (∑ k ∈ Sᶜ, Real.exp (X k)) := by
      rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
    have hhigh : ∑ k ∈ S, Real.exp (X k) ≤ (S.card : ℝ) * Real.exp A := by
      calc ∑ k ∈ S, Real.exp (X k)
          ≤ ∑ _k ∈ S, Real.exp A :=
            Finset.sum_le_sum (fun k _ => Real.exp_le_exp.mpr (hX k).2)
        _ = (S.card : ℝ) * Real.exp A := by rw [Finset.sum_const, nsmul_eq_mul]
    have hlow : ∑ k ∈ Sᶜ, Real.exp (X k) ≤ (M : ℝ) * Real.exp (Real.sqrt η) := by
      calc ∑ k ∈ Sᶜ, Real.exp (X k)
          ≤ ∑ _k ∈ Sᶜ, Real.exp (Real.sqrt η) :=
            Finset.sum_le_sum (fun k hk => by
              apply Real.exp_le_exp.mpr
              simp only [S, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
                not_lt] at hk
              exact hk)
        _ = (Sᶜ.card : ℝ) * Real.exp (Real.sqrt η) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (M : ℝ) * Real.exp (Real.sqrt η) := by
            gcongr
            have : Sᶜ.card ≤ M := by
              calc Sᶜ.card ≤ (Finset.univ : Finset (Fin M)).card := Finset.card_le_univ _
                _ = M := by simp
            exact_mod_cast this
    have htotal : ∑ k : Fin M, Real.exp (X k) ≤
        (M : ℝ) * (Real.exp (Real.sqrt η) + Real.sqrt η * Real.exp A) := by
      have hEA : 0 ≤ Real.exp A := (Real.exp_pos A).le
      nlinarith
    rw [one_div_mul_eq_div, div_le_iff₀ hMpos]
    linarith
  · -- (4) Quadratic roots in ZMod p
    intro p hp a b ha
    let S : Finset (ZMod p) := Finset.univ.filter (fun k => a * k ^ 2 = b)
    by_cases hne : S.Nonempty
    · obtain ⟨k₀, hk₀⟩ := hne
      have hk₀_eq : a * k₀ ^ 2 = b := (Finset.mem_filter.mp hk₀).2
      have hsub : S ⊆ ({k₀, -k₀} : Finset (ZMod p)) := by
        intro k hk
        have hk_eq : a * k ^ 2 = b := (Finset.mem_filter.mp hk).2
        have hsq : k ^ 2 = k₀ ^ 2 := mul_left_cancel₀ ha (hk_eq.trans hk₀_eq.symm)
        have hmul : (k - k₀) * (k + k₀) = 0 := by linear_combination hsq
        rcases mul_eq_zero.mp hmul with h1 | h2
        · simp [sub_eq_zero.mp h1]
        · simp [eq_neg_of_add_eq_zero_left h2]
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
    · change S.card ≤ 2
      rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp
  · -- (5) Tail of exponential series
    intro J K S _hJ hS hSJ
    have h3pos : (0 : ℝ) < (3 : ℝ) ^ J := by positivity
    have hexp_bound : Real.exp ((3 : ℝ) / 4) ≤ 9 / 4 := by
      have h4 : (Real.exp ((3 : ℝ) / 4)) ^ 4 ≤ ((9 : ℝ) / 4) ^ 4 := by
        have heq : (Real.exp ((3 : ℝ) / 4)) ^ 4 = (Real.exp 1) ^ 3 := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
          norm_num
        rw [heq]
        have he1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
        have he1pos : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
        have : (Real.exp 1) ^ 3 ≤ (2.7182818286 : ℝ) ^ 3 := by gcongr
        linarith [show (2.7182818286 : ℝ) ^ 3 ≤ ((9 : ℝ) / 4) ^ 4 by norm_num]
      exact (pow_le_pow_iff_left₀ (Real.exp_pos _).le (by norm_num) (by norm_num : 4 ≠ 0)).mp h4
    have hmul : (3 : ℝ) ^ J *
          ∑ m ∈ Finset.Icc (J + 1) K, S ^ m / ((m.factorial : ℕ) : ℝ) ≤
        ((9 : ℝ) / 4) ^ J := by
      calc (3 : ℝ) ^ J * ∑ m ∈ Finset.Icc (J + 1) K, S ^ m / ((m.factorial : ℕ) : ℝ)
          = ∑ m ∈ Finset.Icc (J + 1) K, (3 : ℝ) ^ J * (S ^ m / ((m.factorial : ℕ) : ℝ)) := by
              rw [Finset.mul_sum]
        _ ≤ ∑ m ∈ Finset.Icc (J + 1) K, (3 * S) ^ m / ((m.factorial : ℕ) : ℝ) := by
            apply Finset.sum_le_sum
            intro m hm
            have hJm : J ≤ m := by
              have := (Finset.mem_Icc.mp hm).1
              omega
            rw [mul_pow]
            have h3 : (3 : ℝ) ^ J ≤ (3 : ℝ) ^ m := by
              exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hJm
            calc (3 : ℝ) ^ J * (S ^ m / ((m.factorial : ℕ) : ℝ))
                = (3 : ℝ) ^ J * S ^ m / ((m.factorial : ℕ) : ℝ) := by ring
              _ ≤ (3 : ℝ) ^ m * S ^ m / ((m.factorial : ℕ) : ℝ) := by
                  gcongr
        _ ≤ ∑ m ∈ Finset.range (K + 1), (3 * S) ^ m / ((m.factorial : ℕ) : ℝ) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro m hm
              rw [Finset.mem_range]
              have := (Finset.mem_Icc.mp hm).2
              omega
            · intro m _ _
              positivity
        _ ≤ Real.exp (3 * S) := Real.sum_le_exp_of_nonneg (by positivity) (K + 1)
        _ ≤ Real.exp ((J : ℝ) * (3 / 4)) := by
            apply Real.exp_le_exp.mpr
            linarith
        _ = (Real.exp ((3 : ℝ) / 4)) ^ J := Real.exp_nat_mul ((3 : ℝ) / 4) J
        _ ≤ ((9 : ℝ) / 4) ^ J := by gcongr
    have hdiv : ((9 : ℝ) / 4) ^ J / (3 : ℝ) ^ J = ((3 : ℝ) / 4) ^ J := by
      rw [← div_pow]
      norm_num
    rw [← hdiv, le_div_iff₀' h3pos]
    exact hmul
