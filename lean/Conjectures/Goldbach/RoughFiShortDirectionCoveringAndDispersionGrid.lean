import Mathlib

private lemma part1_core :
    (∀ {R : Type} [CommRing R] (j1 j2 j3 y1 y2 y3 α β : R),
      let e1 : R := y1 - (α * j1 + β)
      let e2 : R := y2 - (α * j2 + β)
      let e3 : R := y3 - (α * j3 + β)
      (j2 - j1) * (y3 - y1) - (j3 - j1) * (y2 - y1) =
        (j2 - j1) * (e3 - e1) - (j3 - j1) * (e2 - e1)) ∧
    (∀ j1 j2 j3 y1 y2 y3 α β H Δ : ℝ,
      0 ≤ H → 0 ≤ Δ → |j2 - j1| ≤ H → |j3 - j1| ≤ H →
      |y1 - (α * j1 + β)| ≤ Δ → |y2 - (α * j2 + β)| ≤ Δ → |y3 - (α * j3 + β)| ≤ Δ →
      |(j2 - j1) * (y3 - y1) - (j3 - j1) * (y2 - y1)| ≤ 4 * H * Δ) ∧
    (∀ {K : Type} [Field K] (j1 j2 j3 y1 y2 y3 : K),
      j1 ≠ j2 → (j2 - j1) * (y3 - y1) - (j3 - j1) * (y2 - y1) = 0 →
      y3 = (y2 - y1) / (j2 - j1) * (j3 - j1) + y1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ j1 j2 j3 y1 y2 y3 α β
    dsimp only
    ring
  · intro j1 j2 j3 y1 y2 y3 α β H Δ hH hΔ hj2 hj3 he1 he2 he3
    set e1 : ℝ := y1 - (α * j1 + β)
    set e2 : ℝ := y2 - (α * j2 + β)
    set e3 : ℝ := y3 - (α * j3 + β)
    have hident : (j2 - j1) * (y3 - y1) - (j3 - j1) * (y2 - y1) =
        (j2 - j1) * (e3 - e1) - (j3 - j1) * (e2 - e1) := by
      dsimp only [e1, e2, e3]; ring
    rw [hident]
    have h31 : |e3 - e1| ≤ 2 * Δ := by
      calc |e3 - e1| ≤ |e3| + |e1| := abs_sub _ _
      _ ≤ Δ + Δ := by linarith
      _ = 2 * Δ := by ring
    have h21 : |e2 - e1| ≤ 2 * Δ := by
      calc |e2 - e1| ≤ |e2| + |e1| := abs_sub _ _
      _ ≤ Δ + Δ := by linarith
      _ = 2 * Δ := by ring
    calc
      |(j2 - j1) * (e3 - e1) - (j3 - j1) * (e2 - e1)|
          ≤ |(j2 - j1) * (e3 - e1)| + |(j3 - j1) * (e2 - e1)| := abs_sub _ _
      _ = |j2 - j1| * |e3 - e1| + |j3 - j1| * |e2 - e1| := by rw [abs_mul, abs_mul]
      _ ≤ H * (2 * Δ) + H * (2 * Δ) := by
          have t1 := mul_le_mul hj2 h31 (abs_nonneg _) hH
          have t2 := mul_le_mul hj3 h21 (abs_nonneg _) hH
          linarith
      _ = 4 * H * Δ := by ring
  · intro K _ j1 j2 j3 y1 y2 y3 hne hzero
    have hsub : j2 - j1 ≠ 0 := sub_ne_zero.mpr hne.symm
    have heq : (j2 - j1) * (y3 - y1) = (j3 - j1) * (y2 - y1) := sub_eq_zero.mp hzero
    have hdiv : y3 - y1 = (y2 - y1) / (j2 - j1) * (j3 - j1) := by
      field_simp
      linear_combination heq
    exact eq_add_of_sub_eq hdiv

private lemma gcd_cancel_core (a b j : ℤ) (U g : ℕ) (hU : 1 ≤ U) (hg : 1 ≤ g)
    (hcop : Nat.gcd (Nat.gcd a.natAbs b.natAbs) U = 1)
    (hdvd_lin : (g : ℤ) ∣ a * j + b) (hgU : g ∣ U) : Nat.Coprime a.natAbs g := by
  set d : ℕ := Nat.gcd a.natAbs g
  have hda : d ∣ a.natAbs := Nat.gcd_dvd_left _ _
  have hdg : d ∣ g := Nat.gcd_dvd_right _ _
  have hdU : d ∣ U := hdg.trans hgU
  have hd_lin : (d : ℤ) ∣ a * j + b := (by exact_mod_cast hdg : (d : ℤ) ∣ (g : ℤ)).trans hdvd_lin
  have hd_a : (d : ℤ) ∣ a := Int.natCast_dvd.mpr hda
  have hd_aj : (d : ℤ) ∣ a * j := hd_a.trans (dvd_mul_right a j)
  have hd_b : (d : ℤ) ∣ b := by
    have := dvd_sub hd_lin hd_aj
    simpa using this
  have hdb : d ∣ b.natAbs := Int.natCast_dvd.mp hd_b
  have hd_ab : d ∣ Nat.gcd a.natAbs b.natAbs := Nat.dvd_gcd hda hdb
  have hd1 : d ∣ 1 := by
    rw [← hcop]
    exact Nat.dvd_gcd hd_ab hdU
  exact Nat.dvd_one.mp hd1

private lemma part2_core :
    (∀ (a b j : ℤ) (U g : ℕ), 1 ≤ U → 1 ≤ g →
      Nat.gcd (Nat.gcd a.natAbs b.natAbs) U = 1 →
      ((g : ℤ) ∣ a * j + b) → g ∣ U → Nat.Coprime a.natAbs g) ∧
    (∀ (a b : ℤ) (U H T : ℕ), 1 ≤ U → 1 ≤ H → 1 ≤ T →
      Nat.gcd (Nat.gcd a.natAbs b.natAbs) U = 1 →
      (∀ g ∈ U.divisors.filter (fun g => T ≤ g),
        ((Finset.Icc 1 H).filter (fun j : ℕ => (g : ℤ) ∣ a * (j : ℤ) + b)).card ≤ 1 + H / g) ∧
      ((Finset.Icc 1 H).filter (fun j : ℕ =>
        ∃ g ∈ U.divisors.filter (fun g => T ≤ g), (g : ℤ) ∣ a * (j : ℤ) + b)).card ≤
        U.divisors.card * (1 + H / T)) := by
  classical
  refine ⟨gcd_cancel_core, ?_⟩
  intro a b U H T hU hH hT hcop
  have hline : ∀ g ∈ U.divisors.filter (fun g => T ≤ g),
      ((Finset.Icc 1 H).filter (fun j : ℕ => (g : ℤ) ∣ a * (j : ℤ) + b)).card ≤ 1 + H / g := by
    intro g hg
    simp only [Finset.mem_filter, Nat.mem_divisors] at hg
    rcases hg with ⟨⟨hgU, _⟩, hgT⟩
    have hg_pos : 1 ≤ g := hT.trans hgT
    set S := (Finset.Icc 1 H).filter (fun j : ℕ => (g : ℤ) ∣ a * (j : ℤ) + b)
    by_cases hne : S.Nonempty
    · set j0 : ℕ := S.min' hne
      have hj0_mem : j0 ∈ S := Finset.min'_mem S hne
      have hj0_div : (g : ℤ) ∣ a * (j0 : ℤ) + b := (Finset.mem_filter.mp hj0_mem).2
      have hcop_ag : Nat.Coprime a.natAbs g := gcd_cancel_core a b j0 U g hU hg_pos hcop hj0_div hgU
      have hcop_gaZ : IsCoprime (g : ℤ) a := by
        have h1 : IsCoprime (a.natAbs : ℤ) (g : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop_ag
        have h2 : IsCoprime a (g : ℤ) := by
          rcases Int.natAbs_eq a with h | h
          · rw [h]; exact h1
          · rw [h]; exact h1.neg_left
        exact h2.symm
      have hdvd_diff : ∀ j ∈ S, g ∣ j - j0 := by
        intro j hj
        have hj_ge : j0 ≤ j := Finset.min'_le S j hj
        have hj_div : (g : ℤ) ∣ a * (j : ℤ) + b := (Finset.mem_filter.mp hj).2
        have hsub : (g : ℤ) ∣ a * ((j - j0 : ℕ) : ℤ) := by
          have := dvd_sub hj_div hj0_div
          have heq : (a * (j : ℤ) + b) - (a * (j0 : ℤ) + b) = a * ((j - j0 : ℕ) : ℤ) := by
            have hcast : ((j - j0 : ℕ) : ℤ) = (j : ℤ) - (j0 : ℤ) := by omega
            rw [hcast]; ring
          rwa [heq] at this
        have hzd : (g : ℤ) ∣ ((j - j0 : ℕ) : ℤ) := hcop_gaZ.dvd_of_dvd_mul_left hsub
        exact Int.natCast_dvd_natCast.mp hzd
      calc
        S.card ≤ (Finset.range (1 + H / g)).card := by
          refine Finset.card_le_card_of_injOn (fun j => (j - j0) / g) ?_ ?_
          · intro j hj
            simp only [Finset.mem_coe, Finset.mem_range]
            have hj_le : j ≤ H := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).2
            have hle : (j - j0) / g ≤ H / g := Nat.div_le_div_right (by omega)
            omega
          · intro j₁ hj₁ j₂ hj₂ heq
            dsimp only at heq
            have h1 := Nat.mul_div_cancel' (hdvd_diff j₁ hj₁)
            have h2 := Nat.mul_div_cancel' (hdvd_diff j₂ hj₂)
            have hge1 : j0 ≤ j₁ := Finset.min'_le S j₁ hj₁
            have hge2 : j0 ≤ j₂ := Finset.min'_le S j₂ hj₂
            have hsub_eq : j₁ - j0 = j₂ - j0 := by rw [← h1, heq, h2]
            omega
        _ = 1 + H / g := Finset.card_range _
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      exact Nat.zero_le _
  refine ⟨hline, ?_⟩
  set G := U.divisors.filter (fun g => T ≤ g)
  have hsub : (Finset.Icc 1 H).filter (fun j : ℕ => ∃ g ∈ G, (g : ℤ) ∣ a * (j : ℤ) + b) ⊆
      G.biUnion (fun g => (Finset.Icc 1 H).filter (fun j : ℕ => (g : ℤ) ∣ a * (j : ℤ) + b)) := by
    intro j hj
    rcases Finset.mem_filter.mp hj with ⟨hjI, g, hgG, hgd⟩
    exact Finset.mem_biUnion.mpr ⟨g, hgG, Finset.mem_filter.mpr ⟨hjI, hgd⟩⟩
  calc
    _ ≤ (G.biUnion (fun g => (Finset.Icc 1 H).filter (fun j : ℕ => (g : ℤ) ∣ a * (j : ℤ) + b))).card :=
      Finset.card_le_card hsub
    _ ≤ ∑ g ∈ G, ((Finset.Icc 1 H).filter (fun j : ℕ => (g : ℤ) ∣ a * (j : ℤ) + b)).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ g ∈ G, (1 + H / g) := Finset.sum_le_sum hline
    _ ≤ ∑ _g ∈ G, (1 + H / T) := by
      refine Finset.sum_le_sum fun g hg => ?_
      have hgT : T ≤ g := (Finset.mem_filter.mp hg).2
      exact Nat.add_le_add_left (Nat.div_le_div_left hgT (by omega)) 1
    _ = G.card * (1 + H / T) := by simp
    _ ≤ U.divisors.card * (1 + H / T) := Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)

private lemma part3_core (u : ℕ) (B : ℝ) (hu : 1 ≤ u) (hB : 0 < B) :
    ∑ h ∈ u.divisors, min ((1 : ℝ) / (h : ℝ) + 1 / B ^ 2) ((h : ℝ) / (u : ℝ) + 1 / B ^ 2) ≤
      (u.divisors.card : ℝ) * (1 / Real.sqrt (u : ℝ) + 1 / B ^ 2) := by
  have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (by omega : 0 < u)
  have hsq_pos : 0 < Real.sqrt (u : ℝ) := Real.sqrt_pos.mpr hu_pos
  have hterm : ∀ h ∈ u.divisors,
      min ((1 : ℝ) / (h : ℝ) + 1 / B ^ 2) ((h : ℝ) / (u : ℝ) + 1 / B ^ 2) ≤
        1 / Real.sqrt (u : ℝ) + 1 / B ^ 2 := by
    intro h hh
    have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors hh
    by_cases hle : (h : ℝ) ≤ Real.sqrt (u : ℝ)
    · refine (min_le_right _ _).trans ?_
      have hdiv : (h : ℝ) / (u : ℝ) ≤ 1 / Real.sqrt (u : ℝ) := by
        rw [div_le_div_iff₀ hu_pos hsq_pos, one_mul]
        calc
          (h : ℝ) * Real.sqrt (u : ℝ) ≤ Real.sqrt (u : ℝ) * Real.sqrt (u : ℝ) :=
            mul_le_mul_of_nonneg_right hle (le_of_lt hsq_pos)
          _ = (u : ℝ) := Real.mul_self_sqrt (le_of_lt hu_pos)
      linarith
    · refine (min_le_left _ _).trans ?_
      have hdiv : (1 : ℝ) / (h : ℝ) ≤ 1 / Real.sqrt (u : ℝ) :=
        one_div_le_one_div_of_le hsq_pos (le_of_not_ge hle)
      linarith
  calc
    ∑ h ∈ u.divisors, min ((1 : ℝ) / (h : ℝ) + 1 / B ^ 2) ((h : ℝ) / (u : ℝ) + 1 / B ^ 2)
        ≤ ∑ _h ∈ u.divisors, (1 / Real.sqrt (u : ℝ) + 1 / B ^ 2) := Finset.sum_le_sum hterm
    _ = (u.divisors.card : ℝ) * (1 / Real.sqrt (u : ℝ) + 1 / B ^ 2) := by simp [mul_add]

private lemma card_Icc_dvd (N e : ℕ) (he : 1 ≤ e) :
    ((Finset.Icc 1 N).filter (fun c : ℕ => e ∣ c)).card = N / e := by
  symm
  rw [show N / e = (Finset.Icc 1 (N / e)).card by simp]
  refine Finset.card_bij (fun k _ => e * k) ?_ ?_ ?_
  · intro k hk
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkN⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, dvd_mul_right e k⟩
    · exact Nat.mul_pos he hk1
    · exact (Nat.mul_le_mul_left e hkN).trans (Nat.mul_div_le N e)
  · intro k₁ _ k₂ _ heq
    exact Nat.eq_of_mul_eq_mul_left (by omega) heq
  · intro c hc
    rcases Finset.mem_filter.mp hc with ⟨hcI, hec⟩
    rcases Finset.mem_Icc.mp hcI with ⟨hc1, hcN⟩
    rcases hec with ⟨k, rfl⟩
    refine ⟨k, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
    · by_contra h0
      have : k = 0 := by omega
      rw [this, mul_zero] at hc1; omega
    · exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hcN)

private lemma part4_core :
    (∀ d N : ℕ, 1 ≤ d → 1 ≤ N →
      (∑ c ∈ Finset.Icc 1 N, Nat.gcd c d) = ∑ e ∈ d.divisors, Nat.totient e * (N / e) ∧
      ((∑ c ∈ Finset.Icc 1 N, Nat.gcd c d : ℕ) : ℝ) ≤
        (N : ℝ) * ∑ e ∈ d.divisors, (Nat.totient e : ℝ) / (e : ℝ) ∧
      (N : ℝ) * ∑ e ∈ d.divisors, (Nat.totient e : ℝ) / (e : ℝ) ≤ (N : ℝ) * (d.divisors.card : ℝ)) ∧
    (∀ {K : Type} [Field K] (A B r c : K), A ≠ 0 → B ≠ 0 → r ≠ 0 → c ≠ 0 →
      r ^ 3 * (c * r) ^ 2 * (A / (c * r * B)) ^ 2 * (B / r) ^ 4 = A ^ 2 * B ^ 2 / r) := by
  refine ⟨?_, ?_⟩
  · intro d N hd hN
    have h1 : ∑ c ∈ Finset.Icc 1 N, Nat.gcd c d = ∑ e ∈ d.divisors, Nat.totient e * (N / e) := by
      have hgauss : ∀ c ∈ Finset.Icc 1 N,
          Nat.gcd c d = ∑ e ∈ d.divisors, if e ∣ c then Nat.totient e else 0 := by
        intro c _
        rw [← Nat.sum_totient (Nat.gcd c d), ← Finset.sum_filter]
        congr 1; ext e
        simp only [Nat.mem_divisors, Finset.mem_filter]
        constructor
        · rintro ⟨hed, _⟩
          exact ⟨⟨hed.trans (Nat.gcd_dvd_right c d), by omega⟩, hed.trans (Nat.gcd_dvd_left c d)⟩
        · rintro ⟨⟨hed, _⟩, hec⟩
          exact ⟨Nat.dvd_gcd hec hed, Nat.gcd_ne_zero_right (by omega)⟩
      rw [Finset.sum_congr rfl hgauss, Finset.sum_comm]
      refine Finset.sum_congr rfl fun e he => ?_
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm,
          card_Icc_dvd N e (Nat.pos_of_mem_divisors he)]
    have h2 : ((∑ c ∈ Finset.Icc 1 N, Nat.gcd c d : ℕ) : ℝ) ≤
        (N : ℝ) * ∑ e ∈ d.divisors, (Nat.totient e : ℝ) / (e : ℝ) := by
      rw [h1, Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun e he => ?_
      have he_pos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors he
      have hdiv : ((N / e : ℕ) : ℝ) ≤ (N : ℝ) / (e : ℝ) := by
        rw [le_div_iff₀ he_pos]
        exact_mod_cast Nat.div_mul_le_self N e
      push_cast
      calc
        (Nat.totient e : ℝ) * ((N / e : ℕ) : ℝ)
            ≤ (Nat.totient e : ℝ) * ((N : ℝ) / (e : ℝ)) :=
              mul_le_mul_of_nonneg_left hdiv (Nat.cast_nonneg _)
        _ = (N : ℝ) * ((Nat.totient e : ℝ) / (e : ℝ)) := by ring
    have h3 : (N : ℝ) * ∑ e ∈ d.divisors, (Nat.totient e : ℝ) / (e : ℝ) ≤
        (N : ℝ) * (d.divisors.card : ℝ) := by
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg N)
      calc
        ∑ e ∈ d.divisors, (Nat.totient e : ℝ) / (e : ℝ)
            ≤ ∑ _e ∈ d.divisors, (1 : ℝ) := by
              refine Finset.sum_le_sum fun e he => ?_
              have he_pos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors he
              rw [div_le_one he_pos]
              exact_mod_cast Nat.totient_le e
        _ = (d.divisors.card : ℝ) := by simp
    exact ⟨h1, h2, h3⟩
  · intro K _ A B r c hA hB hr hc
    field_simp

theorem Conjectures.Goldbach.RoughFiShortDirectionCoveringAndDispersionGrid : (by
  classical
  exact
    ((∀ {R : Type} [CommRing R] (j1 j2 j3 y1 y2 y3 α β : R),
      let e1 : R := y1 - (α * j1 + β)
      let e2 : R := y2 - (α * j2 + β)
      let e3 : R := y3 - (α * j3 + β)
      (j2 - j1) * (y3 - y1) - (j3 - j1) * (y2 - y1) =
        (j2 - j1) * (e3 - e1) - (j3 - j1) * (e2 - e1)) ∧
      (∀ j1 j2 j3 y1 y2 y3 α β H Δ : ℝ,
        0 ≤ H → 0 ≤ Δ → |j2 - j1| ≤ H → |j3 - j1| ≤ H →
        |y1 - (α * j1 + β)| ≤ Δ → |y2 - (α * j2 + β)| ≤ Δ → |y3 - (α * j3 + β)| ≤ Δ →
        |(j2 - j1) * (y3 - y1) - (j3 - j1) * (y2 - y1)| ≤ 4 * H * Δ) ∧
      (∀ {K : Type} [Field K] (j1 j2 j3 y1 y2 y3 : K),
        j1 ≠ j2 → (j2 - j1) * (y3 - y1) - (j3 - j1) * (y2 - y1) = 0 →
        y3 = (y2 - y1) / (j2 - j1) * (j3 - j1) + y1)) ∧
    ((∀ (a b j : ℤ) (U g : ℕ), 1 ≤ U → 1 ≤ g →
      Nat.gcd (Nat.gcd a.natAbs b.natAbs) U = 1 →
      ((g : ℤ) ∣ a * j + b) → g ∣ U → Nat.Coprime a.natAbs g) ∧
      (∀ (a b : ℤ) (U H T : ℕ), 1 ≤ U → 1 ≤ H → 1 ≤ T →
        Nat.gcd (Nat.gcd a.natAbs b.natAbs) U = 1 →
        (∀ g ∈ U.divisors.filter (fun g => T ≤ g),
          ((Finset.Icc 1 H).filter (fun j : ℕ => (g : ℤ) ∣ a * (j : ℤ) + b)).card ≤ 1 + H / g) ∧
        ((Finset.Icc 1 H).filter (fun j : ℕ =>
          ∃ g ∈ U.divisors.filter (fun g => T ≤ g), (g : ℤ) ∣ a * (j : ℤ) + b)).card ≤
          U.divisors.card * (1 + H / T))) ∧
    (∀ (u : ℕ) (B : ℝ), 1 ≤ u → 0 < B →
      ∑ h ∈ u.divisors, min ((1 : ℝ) / (h : ℝ) + 1 / B ^ 2) ((h : ℝ) / (u : ℝ) + 1 / B ^ 2) ≤
        (u.divisors.card : ℝ) * (1 / Real.sqrt (u : ℝ) + 1 / B ^ 2)) ∧
    ((∀ d N : ℕ, 1 ≤ d → 1 ≤ N →
      (∑ c ∈ Finset.Icc 1 N, Nat.gcd c d) = ∑ e ∈ d.divisors, Nat.totient e * (N / e) ∧
      ((∑ c ∈ Finset.Icc 1 N, Nat.gcd c d : ℕ) : ℝ) ≤
        (N : ℝ) * ∑ e ∈ d.divisors, (Nat.totient e : ℝ) / (e : ℝ) ∧
      (N : ℝ) * ∑ e ∈ d.divisors, (Nat.totient e : ℝ) / (e : ℝ) ≤ (N : ℝ) * (d.divisors.card : ℝ)) ∧
      (∀ {K : Type} [Field K] (A B r c : K), A ≠ 0 → B ≠ 0 → r ≠ 0 → c ≠ 0 →
        r ^ 3 * (c * r) ^ 2 * (A / (c * r * B)) ^ 2 * (B / r) ^ 4 = A ^ 2 * B ^ 2 / r))) := by
  classical
  exact ⟨part1_core, part2_core, part3_core, part4_core⟩
