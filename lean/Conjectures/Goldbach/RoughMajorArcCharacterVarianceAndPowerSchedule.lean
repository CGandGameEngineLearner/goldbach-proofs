import Mathlib

private lemma char_unit_norm_one {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (u : (ZMod q)ˣ) :
    ‖χ (u : ZMod q)‖ = 1 := by
  have hpow : (χ (u : ZMod q)) ^ Fintype.card (ZMod q)ˣ = 1 := by
    rw [← map_pow]
    have hu : (u : ZMod q) ^ Fintype.card (ZMod q)ˣ = 1 := by
      rw [← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one]
    rw [hu, map_one]
  have hnp : ‖χ (u : ZMod q)‖ ^ Fintype.card (ZMod q)ˣ = 1 := by
    rw [← norm_pow, hpow, norm_one]
  have hpos : 0 < Fintype.card (ZMod q)ˣ := Fintype.card_pos
  have hnn : 0 ≤ ‖χ (u : ZMod q)‖ := norm_nonneg _
  exact (pow_eq_one_iff_of_nonneg hnn (Nat.ne_of_gt hpos)).mp hnp

private lemma char_unit_star_eq_inv {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (u : (ZMod q)ˣ) :
    starRingEnd ℂ (χ (u : ZMod q)) = χ⁻¹ (u : ZMod q) := by
  have hn : ‖χ (u : ZMod q)‖ = 1 := char_unit_norm_one χ u
  have hmul : χ (u : ZMod q) * starRingEnd ℂ (χ (u : ZMod q)) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]
    norm_num
  have hinv : χ⁻¹ (u : ZMod q) = (χ (u : ZMod q))⁻¹ := by
    have hmul' : χ (u : ZMod q) * χ⁻¹ (u : ZMod q) = 1 := by
      rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply u.isUnit]
    exact eq_inv_of_mul_eq_one_right hmul'
  rw [hinv]
  exact eq_inv_of_mul_eq_one_right hmul

private lemma char_orthog_sum {q : ℕ} [NeZero q] (χ₁ χ₂ : DirichletCharacter ℂ q) :
    ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
        χ₁ (a : ZMod q) * starRingEnd ℂ (χ₂ (a : ZMod q)) =
      if χ₁ = χ₂ then (Nat.totient q : ℂ) else 0 := by
  classical
  have hbij : ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
        χ₁ (a : ZMod q) * starRingEnd ℂ (χ₂ (a : ZMod q)) =
      ∑ u : (ZMod q)ˣ, χ₁ (u : ZMod q) * starRingEnd ℂ (χ₂ (u : ZMod q)) := by
    refine Finset.sum_bij (fun a ha => ZMod.unitOfCoprime a (Finset.mem_filter.mp ha).2)
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro a₁ ha₁ a₂ ha₂ heq
      have h1 : (a₁ : ZMod q) = (a₂ : ZMod q) := congr_arg Units.val heq
      have hmod := (ZMod.natCast_eq_natCast_iff' a₁ a₂ q).mp h1
      rw [Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp ha₁).1),
          Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp ha₂).1)] at hmod
      exact hmod
    · intro u _
      have hu_val : ((u : ZMod q).val : ZMod q) = (u : ZMod q) := ZMod.natCast_zmod_val (u : ZMod q)
      have hcop : Nat.Coprime (u : ZMod q).val q :=
        (ZMod.isUnit_iff_coprime (u : ZMod q).val q).mp (by rw [hu_val]; exact u.isUnit)
      refine ⟨(u : ZMod q).val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt _), hcop⟩, ?_⟩
      ext
      simp [hu_val]
    · intro a _; simp
  rw [hbij]
  by_cases heq : χ₁ = χ₂
  · subst heq
    rw [if_pos rfl]
    have : ∑ u : (ZMod q)ˣ, χ₁ (u : ZMod q) * starRingEnd ℂ (χ₁ (u : ZMod q)) =
        ∑ _u : (ZMod q)ˣ, (1 : ℂ) := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, char_unit_norm_one]
      norm_num
    rw [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, ZMod.card_units_eq_totient]
  · rw [if_neg heq]
    have hne1 : χ₁ * χ₂⁻¹ ≠ 1 := by
      intro h1
      exact heq (eq_of_mul_inv_eq_one h1)
    have hsum_z : ∑ z : ZMod q, (χ₁ * χ₂⁻¹) z = 0 :=
      MulChar.sum_eq_zero_of_ne_one hne1
    have hunit_sum : ∑ u : (ZMod q)ˣ, (χ₁ * χ₂⁻¹) (u : ZMod q) =
        ∑ z : ZMod q, (χ₁ * χ₂⁻¹) z := by
      symm
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun z : ZMod q => IsUnit z)]
      have h0 : ∑ z ∈ Finset.univ.filter (fun z : ZMod q => ¬ IsUnit z), (χ₁ * χ₂⁻¹) z = 0 :=
        Finset.sum_eq_zero fun z hz =>
          MulChar.map_nonunit (χ₁ * χ₂⁻¹) (Finset.mem_filter.mp hz).2
      rw [h0, add_zero]
      refine Finset.sum_bij (fun z hz => (Finset.mem_filter.mp hz).2.unit)
        (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro z₁ _ z₂ _ h; exact congr_arg Units.val h
      · intro u _
        exact ⟨(u : ZMod q), Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isUnit⟩, by ext; simp⟩
      · intro z _; simp
    have hrew2 : ∑ u : (ZMod q)ˣ, χ₁ (u : ZMod q) * starRingEnd ℂ (χ₂ (u : ZMod q)) =
        ∑ u : (ZMod q)ˣ, (χ₁ * χ₂⁻¹) (u : ZMod q) := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [char_unit_star_eq_inv]; rfl
    rw [hrew2, hunit_sum, hsum_z]

private lemma part1_core (q : ℕ) [NeZero q] (G Δ : DirichletCharacter ℂ q → ℂ)
    (hG : ∀ χ : DirichletCharacter ℂ q, ‖G χ‖ ^ 2 ≤ (q : ℝ)) :
    (∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
        ‖(1 / (Nat.totient q : ℂ)) *
            ∑ χ : DirichletCharacter ℂ q, G χ * χ (a : ZMod q) * Δ χ‖ ^ 2) =
      (1 / (Nat.totient q : ℝ)) *
        ∑ χ : DirichletCharacter ℂ q, ‖G χ‖ ^ 2 * ‖Δ χ‖ ^ 2 ∧
    (1 / (Nat.totient q : ℝ)) *
        ∑ χ : DirichletCharacter ℂ q, ‖G χ‖ ^ 2 * ‖Δ χ‖ ^ 2 ≤
      ((q : ℝ) / (Nat.totient q : ℝ)) *
        ∑ χ : DirichletCharacter ℂ q, ‖Δ χ‖ ^ 2 := by
  classical
  have hphi_pos : 0 < Nat.totient q := Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hphi_ne : (Nat.totient q : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hphi_pos)
  set S := (Finset.range q).filter (fun a => Nat.Coprime a q)
  have hsq_eq : ∀ a ∈ S,
      ((‖∑ χ : DirichletCharacter ℂ q, G χ * χ (a : ZMod q) * Δ χ‖ ^ 2 : ℝ) : ℂ) =
      ∑ χ₁ : DirichletCharacter ℂ q, ∑ χ₂ : DirichletCharacter ℂ q,
        (G χ₁ * Δ χ₁ * starRingEnd ℂ (G χ₂ * Δ χ₂)) *
          (χ₁ (a : ZMod q) * starRingEnd ℂ (χ₂ (a : ZMod q))) := by
    intro a _
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun χ₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun χ₂ _ => ?_
    simp only [map_mul]
    ring
  have hsumC : ((∑ a ∈ S, ‖∑ χ : DirichletCharacter ℂ q, G χ * χ (a : ZMod q) * Δ χ‖ ^ 2 : ℝ) : ℂ) =
      ((Nat.totient q : ℝ) * ∑ χ : DirichletCharacter ℂ q, ‖G χ‖ ^ 2 * ‖Δ χ‖ ^ 2 : ℝ) := by
    rw [Complex.ofReal_sum]
    rw [Finset.sum_congr rfl hsq_eq, Finset.sum_comm]
    push_cast
    calc
      ∑ χ₁ : DirichletCharacter ℂ q, ∑ a ∈ S, ∑ χ₂ : DirichletCharacter ℂ q,
          (G χ₁ * Δ χ₁ * starRingEnd ℂ (G χ₂ * Δ χ₂)) *
            (χ₁ (a : ZMod q) * starRingEnd ℂ (χ₂ (a : ZMod q)))
          = ∑ χ₁ : DirichletCharacter ℂ q, ∑ χ₂ : DirichletCharacter ℂ q,
            (G χ₁ * Δ χ₁ * starRingEnd ℂ (G χ₂ * Δ χ₂)) *
              ∑ a ∈ S, (χ₁ (a : ZMod q) * starRingEnd ℂ (χ₂ (a : ZMod q))) := by
            refine Finset.sum_congr rfl fun χ₁ _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun χ₂ _ => ?_
            rw [← Finset.mul_sum]
      _ = ∑ χ₁ : DirichletCharacter ℂ q,
            (G χ₁ * Δ χ₁ * starRingEnd ℂ (G χ₁ * Δ χ₁)) * (Nat.totient q : ℂ) := by
            refine Finset.sum_congr rfl fun χ₁ _ => ?_
            have hinner : ∑ χ₂ : DirichletCharacter ℂ q,
                (G χ₁ * Δ χ₁ * starRingEnd ℂ (G χ₂ * Δ χ₂)) *
                  ∑ a ∈ S, (χ₁ (a : ZMod q) * starRingEnd ℂ (χ₂ (a : ZMod q))) =
                (G χ₁ * Δ χ₁ * starRingEnd ℂ (G χ₁ * Δ χ₁)) * (Nat.totient q : ℂ) := by
              calc
                _ = ∑ χ₂ : DirichletCharacter ℂ q,
                    if χ₁ = χ₂ then (G χ₁ * Δ χ₁ * starRingEnd ℂ (G χ₂ * Δ χ₂)) * (Nat.totient q : ℂ)
                    else 0 := by
                  refine Finset.sum_congr rfl fun χ₂ _ => ?_
                  rw [char_orthog_sum]
                  split_ifs <;> simp
                _ = _ := by simp
            exact hinner
      _ = (Nat.totient q : ℂ) * ∑ χ : DirichletCharacter ℂ q,
            ((‖G χ‖ ^ 2 : ℝ) : ℂ) * ((‖Δ χ‖ ^ 2 : ℝ) : ℂ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun χ _ => ?_
            have hnorm : G χ * Δ χ * starRingEnd ℂ (G χ * Δ χ) =
                ((‖G χ‖ ^ 2 : ℝ) : ℂ) * ((‖Δ χ‖ ^ 2 : ℝ) : ℂ) := by
              rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_mul, mul_pow]
              push_cast; rfl
            rw [hnorm]; ring
    push_cast; rfl
  have hsumR : ∑ a ∈ S, ‖∑ χ : DirichletCharacter ℂ q, G χ * χ (a : ZMod q) * Δ χ‖ ^ 2 =
      (Nat.totient q : ℝ) * ∑ χ : DirichletCharacter ℂ q, ‖G χ‖ ^ 2 * ‖Δ χ‖ ^ 2 := by
    exact_mod_cast hsumC
  have heq : (∑ a ∈ S, ‖(1 / (Nat.totient q : ℂ)) *
        ∑ χ : DirichletCharacter ℂ q, G χ * χ (a : ZMod q) * Δ χ‖ ^ 2) =
      (1 / (Nat.totient q : ℝ)) * ∑ χ : DirichletCharacter ℂ q, ‖G χ‖ ^ 2 * ‖Δ χ‖ ^ 2 := by
    have hpull : ∀ a ∈ S,
        ‖(1 / (Nat.totient q : ℂ)) * ∑ χ : DirichletCharacter ℂ q, G χ * χ (a : ZMod q) * Δ χ‖ ^ 2 =
        (1 / (Nat.totient q : ℝ)) ^ 2 * ‖∑ χ : DirichletCharacter ℂ q, G χ * χ (a : ZMod q) * Δ χ‖ ^ 2 := by
      intro a _
      rw [norm_mul, mul_pow, norm_div, norm_one]
      have : ‖(Nat.totient q : ℂ)‖ = (Nat.totient q : ℝ) := by simp
      rw [this]
    rw [Finset.sum_congr rfl hpull, ← Finset.mul_sum, hsumR]
    field_simp
  refine ⟨heq, ?_⟩
  calc
    (1 / (Nat.totient q : ℝ)) * ∑ χ : DirichletCharacter ℂ q, ‖G χ‖ ^ 2 * ‖Δ χ‖ ^ 2
        ≤ (1 / (Nat.totient q : ℝ)) * ∑ χ : DirichletCharacter ℂ q, (q : ℝ) * ‖Δ χ‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun χ _ => ?_) (by positivity)
          exact mul_le_mul_of_nonneg_right (hG χ) (sq_nonneg _)
    _ = ((q : ℝ) / (Nat.totient q : ℝ)) * ∑ χ : DirichletCharacter ℂ q, ‖Δ χ‖ ^ 2 := by
          rw [← Finset.mul_sum]; ring

private lemma part2_core (Q r : ℕ) (N M L : ℝ) (J : ℕ → ℕ)
    (hQ : 1 ≤ Q) (hr : 2 ≤ r) (hN : 0 < N) (hM : 1 ≤ M) (hL : 0 < L)
    (hJ : ∀ q ∈ Finset.Icc 1 Q, ((2 : ℝ) ^ (J q)) ≤ 2 * (Q : ℝ) / (q : ℝ)) :
    (∑ q ∈ Finset.Icc 1 Q,
        (q : ℝ) ^ (-(1 : ℝ) / (r : ℝ)) *
          ((M * ((q : ℝ) * N * M ^ (-(r : ℝ)) * L ^ 2)) +
            ∑ j ∈ Finset.range (J q),
              (((2 : ℝ) ^ j * M ^ (-(r : ℝ))) ^ (-(1 : ℝ) / (r : ℝ))) *
                ((q : ℝ) * N * ((2 : ℝ) ^ j * M ^ (-(r : ℝ))) * L ^ 2))) ≤
      8 * (N * ((Q : ℝ) ^ (2 - (1 : ℝ) / (r : ℝ))) * L ^ 2) /
        (M ^ ((r : ℝ) - 1)) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hr_ge2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hM_pos : 0 < M := by linarith
  have hMr_pos : 0 < M ^ ((r : ℝ) - 1) := Real.rpow_pos_of_pos hM_pos _
  set α : ℝ := 1 - (1 : ℝ) / (r : ℝ)
  have hα_ge : (1 : ℝ) / 2 ≤ α := by
    dsimp only [α]
    have : (1 : ℝ) / (r : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hr_ge2
    linarith
  have hα_le1 : α ≤ 1 := by
    dsimp only [α]; linarith [div_pos (one_pos (α := ℝ)) hr_pos]
  set ρ : ℝ := (2 : ℝ) ^ α
  have hρ_gt : (4 : ℝ) / 3 < ρ := by
    have h1 : (2 : ℝ) ^ ((1 : ℝ) / 2) ≤ ρ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hα_ge
    have h2 : ((4 : ℝ) / 3) ^ 2 < ((2 : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]
      norm_num
    have h3 : (4 : ℝ) / 3 < (2 : ℝ) ^ ((1 : ℝ) / 2) := by nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) ((1 : ℝ) / 2)]
    linarith
  have hM_neg : M * M ^ (-(r : ℝ)) = 1 / M ^ ((r : ℝ) - 1) := by
    calc
      M * M ^ (-(r : ℝ)) = M ^ (1 : ℝ) * M ^ (-(r : ℝ)) := by rw [Real.rpow_one]
      _ = M ^ (1 + (-(r : ℝ))) := (Real.rpow_add hM_pos _ _).symm
      _ = M ^ (-((r : ℝ) - 1)) := by congr 1; ring
      _ = 1 / M ^ ((r : ℝ) - 1) := by rw [Real.rpow_neg (le_of_lt hM_pos), one_div]
  have hM_pow : (M ^ (-(r : ℝ))) ^ (-(1 : ℝ) / (r : ℝ)) * M ^ (-(r : ℝ)) = 1 / M ^ ((r : ℝ) - 1) := by
    have h1 : (M ^ (-(r : ℝ))) ^ (-(1 : ℝ) / (r : ℝ)) = M := by
      rw [← Real.rpow_mul (le_of_lt hM_pos)]
      have : -(r : ℝ) * (-(1 : ℝ) / (r : ℝ)) = 1 := by field_simp
      rw [this, Real.rpow_one]
    rw [h1, hM_neg]
  have hq_term : ∀ q ∈ Finset.Icc 1 Q,
      (q : ℝ) ^ (-(1 : ℝ) / (r : ℝ)) *
        ((M * ((q : ℝ) * N * M ^ (-(r : ℝ)) * L ^ 2)) +
          ∑ j ∈ Finset.range (J q),
            (((2 : ℝ) ^ j * M ^ (-(r : ℝ))) ^ (-(1 : ℝ) / (r : ℝ))) *
              ((q : ℝ) * N * ((2 : ℝ) ^ j * M ^ (-(r : ℝ))) * L ^ 2)) ≤
      7 * (N * (Q : ℝ) ^ α * L ^ 2 / M ^ ((r : ℝ) - 1)) := by
    intro q hq
    rcases Finset.mem_Icc.mp hq with ⟨hq1, hqQ⟩
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hq_α : (q : ℝ) ^ (-(1 : ℝ) / (r : ℝ)) * (q : ℝ) = (q : ℝ) ^ α := by
      calc
        (q : ℝ) ^ (-(1 : ℝ) / (r : ℝ)) * (q : ℝ)
            = (q : ℝ) ^ (-(1 : ℝ) / (r : ℝ)) * (q : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = (q : ℝ) ^ (-(1 : ℝ) / (r : ℝ) + 1) := (Real.rpow_add hq_pos _ _).symm
        _ = (q : ℝ) ^ α := by congr 1; dsimp only [α]; ring
    have hcenter : (q : ℝ) ^ (-(1 : ℝ) / (r : ℝ)) * (M * ((q : ℝ) * N * M ^ (-(r : ℝ)) * L ^ 2)) =
        (q : ℝ) ^ α * (N * L ^ 2 / M ^ ((r : ℝ) - 1)) := by
      calc
        _ = ((q : ℝ) ^ (-(1 : ℝ) / (r : ℝ)) * (q : ℝ)) * (N * (M * M ^ (-(r : ℝ))) * L ^ 2) := by ring
        _ = (q : ℝ) ^ α * (N * (1 / M ^ ((r : ℝ) - 1)) * L ^ 2) := by rw [hq_α, hM_neg]
        _ = _ := by ring
    have hdyadic : ∀ j ∈ Finset.range (J q),
        (q : ℝ) ^ (-(1 : ℝ) / (r : ℝ)) *
          ((((2 : ℝ) ^ j * M ^ (-(r : ℝ))) ^ (-(1 : ℝ) / (r : ℝ))) *
            ((q : ℝ) * N * ((2 : ℝ) ^ j * M ^ (-(r : ℝ))) * L ^ 2)) =
        (q : ℝ) ^ α * (N * L ^ 2 / M ^ ((r : ℝ) - 1)) * ρ ^ j := by
      intro j _
      have h2_nn : (0 : ℝ) ≤ (2 : ℝ) ^ j := by positivity
      have hM_nn : (0 : ℝ) ≤ M ^ (-(r : ℝ)) := Real.rpow_nonneg (le_of_lt hM_pos) _
      rw [Real.mul_rpow h2_nn hM_nn]
      have h2p : ((2 : ℝ) ^ j) ^ (-(1 : ℝ) / (r : ℝ)) * (2 : ℝ) ^ j = ρ ^ j := by
        dsimp only [ρ]
        rw [← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
            ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
            ← Real.rpow_natCast ((2 : ℝ) ^ α) j, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1; dsimp only [α]; ring
      calc
        _ = ((q : ℝ) ^ (-(1 : ℝ) / (r : ℝ)) * (q : ℝ)) *
            (N * ((M ^ (-(r : ℝ))) ^ (-(1 : ℝ) / (r : ℝ)) * M ^ (-(r : ℝ))) * L ^ 2) *
            (((2 : ℝ) ^ j) ^ (-(1 : ℝ) / (r : ℝ)) * (2 : ℝ) ^ j) := by ring
        _ = (q : ℝ) ^ α * (N * (1 / M ^ ((r : ℝ) - 1)) * L ^ 2) * ρ ^ j := by
            rw [hq_α, hM_pow, h2p]
        _ = _ := by ring
    rw [mul_add, Finset.mul_sum, hcenter, Finset.sum_congr rfl hdyadic, ← Finset.mul_sum]
    have hgeom : ∑ j ∈ Finset.range (J q), ρ ^ j ≤ 6 * ((Q : ℝ) / (q : ℝ)) ^ α := by
      have hg := geom_sum_mul ρ (J q)
      have hρ1 : (1 : ℝ) / 3 ≤ ρ - 1 := by linarith
      have hρJ_le : ρ ^ (J q) ≤ (2 * (Q : ℝ) / (q : ℝ)) ^ α := by
        dsimp only [ρ]
        rw [← Real.rpow_natCast ((2 : ℝ) ^ α), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
            mul_comm α, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
        exact Real.rpow_le_rpow (by positivity) (hJ q hq) (by linarith)
      have h2α : (2 : ℝ) ^ α ≤ 2 := by
        calc (2 : ℝ) ^ α ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hα_le1
        _ = 2 := Real.rpow_one 2
      have hmul : (∑ j ∈ Finset.range (J q), ρ ^ j) * (ρ - 1) ≤ ρ ^ (J q) := by linarith
      have hsum_nn : 0 ≤ ∑ j ∈ Finset.range (J q), ρ ^ j :=
        Finset.sum_nonneg fun j _ => pow_nonneg (by linarith) j
      have hstep1 : ∑ j ∈ Finset.range (J q), ρ ^ j ≤ 3 * ρ ^ (J q) := by nlinarith
      calc
        ∑ j ∈ Finset.range (J q), ρ ^ j ≤ 3 * (2 * (Q : ℝ) / (q : ℝ)) ^ α := by linarith
        _ = 3 * ((2 : ℝ) ^ α * ((Q : ℝ) / (q : ℝ)) ^ α) := by
            rw [show 2 * (Q : ℝ) / (q : ℝ) = 2 * ((Q : ℝ) / (q : ℝ)) by ring,
                Real.mul_rpow (by norm_num) (by positivity)]
        _ ≤ 3 * (2 * ((Q : ℝ) / (q : ℝ)) ^ α) := by
            have := Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ (Q : ℝ) / (q : ℝ)) α
            nlinarith
        _ = 6 * ((Q : ℝ) / (q : ℝ)) ^ α := by ring
    have hq_le_Q : (q : ℝ) ^ α ≤ (Q : ℝ) ^ α :=
      Real.rpow_le_rpow (le_of_lt hq_pos) (by exact_mod_cast hqQ) (by linarith)
    have hcancel : (q : ℝ) ^ α * ((Q : ℝ) / (q : ℝ)) ^ α = (Q : ℝ) ^ α := by
      rw [Real.div_rpow (le_of_lt hQ_pos) (le_of_lt hq_pos)]
      have : (q : ℝ) ^ α ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hq_pos _)
      field_simp
    have hfactor_nn : 0 ≤ N * L ^ 2 / M ^ ((r : ℝ) - 1) := by positivity
    calc
      (q : ℝ) ^ α * (N * L ^ 2 / M ^ ((r : ℝ) - 1)) +
          (q : ℝ) ^ α * (N * L ^ 2 / M ^ ((r : ℝ) - 1)) * ∑ j ∈ Finset.range (J q), ρ ^ j
          ≤ (Q : ℝ) ^ α * (N * L ^ 2 / M ^ ((r : ℝ) - 1)) +
            (q : ℝ) ^ α * (N * L ^ 2 / M ^ ((r : ℝ) - 1)) * (6 * ((Q : ℝ) / (q : ℝ)) ^ α) := by
            have t1 := mul_le_mul_of_nonneg_right hq_le_Q hfactor_nn
            have t2 := mul_le_mul_of_nonneg_left hgeom
              (mul_nonneg (Real.rpow_nonneg (le_of_lt hq_pos) α) hfactor_nn)
            linarith
      _ = 7 * (N * (Q : ℝ) ^ α * L ^ 2 / M ^ ((r : ℝ) - 1)) := by
            have : (q : ℝ) ^ α * (N * L ^ 2 / M ^ ((r : ℝ) - 1)) * (6 * ((Q : ℝ) / (q : ℝ)) ^ α) =
                6 * ((q : ℝ) ^ α * ((Q : ℝ) / (q : ℝ)) ^ α) * (N * L ^ 2 / M ^ ((r : ℝ) - 1)) := by ring
            rw [this, hcancel]; ring
  calc
    _ ≤ ∑ _q ∈ Finset.Icc 1 Q, 7 * (N * (Q : ℝ) ^ α * L ^ 2 / M ^ ((r : ℝ) - 1)) :=
        Finset.sum_le_sum hq_term
    _ = 7 * (N * ((Q : ℝ) * (Q : ℝ) ^ α) * L ^ 2) / M ^ ((r : ℝ) - 1) := by
        simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
        have : (Q + 1 - 1 : ℕ) = Q := by omega
        rw [this]; ring
    _ = 7 * (N * (Q : ℝ) ^ (2 - (1 : ℝ) / (r : ℝ)) * L ^ 2) / M ^ ((r : ℝ) - 1) := by
        have hQpow : (Q : ℝ) * (Q : ℝ) ^ α = (Q : ℝ) ^ (2 - (1 : ℝ) / (r : ℝ)) := by
          calc
            (Q : ℝ) * (Q : ℝ) ^ α = (Q : ℝ) ^ (1 : ℝ) * (Q : ℝ) ^ α := by rw [Real.rpow_one]
            _ = (Q : ℝ) ^ (1 + α) := (Real.rpow_add hQ_pos _ _).symm
            _ = (Q : ℝ) ^ (2 - (1 : ℝ) / (r : ℝ)) := by congr 1; dsimp only [α]; ring
        rw [hQpow]
    _ ≤ 8 * (N * (Q : ℝ) ^ (2 - (1 : ℝ) / (r : ℝ)) * L ^ 2) / M ^ ((r : ℝ) - 1) := by
        have hnn : 0 ≤ N * (Q : ℝ) ^ (2 - (1 : ℝ) / (r : ℝ)) * L ^ 2 / M ^ ((r : ℝ) - 1) := by
          positivity
        have h7 : 7 * (N * (Q : ℝ) ^ (2 - (1 : ℝ) / (r : ℝ)) * L ^ 2) / M ^ ((r : ℝ) - 1) =
            7 * (N * (Q : ℝ) ^ (2 - (1 : ℝ) / (r : ℝ)) * L ^ 2 / M ^ ((r : ℝ) - 1)) := by ring
        have h8 : 8 * (N * (Q : ℝ) ^ (2 - (1 : ℝ) / (r : ℝ)) * L ^ 2) / M ^ ((r : ℝ) - 1) =
            8 * (N * (Q : ℝ) ^ (2 - (1 : ℝ) / (r : ℝ)) * L ^ 2 / M ^ ((r : ℝ) - 1)) := by ring
        linarith

private lemma part3_core (r : ℕ) (σ : ℝ) (hr : 2 ≤ r) (hσ : 0 < σ) :
    (2 * (r : ℝ) - 1) / ((r : ℝ) ^ 2) < 5 / (2 * ((r : ℝ) + 1)) ∧
    (∀ (L : ℝ), 1 ≤ L →
      let Q := L ^ (1 / σ)
      let M := L ^ (5 / (2 * ((r : ℝ) + 1) * σ) + 2 / ((r : ℝ) + 1))
      Q ^ ((5 : ℝ) / 2) * L ^ 2 / M ^ (r + 1) = 1 ∧
      (r = 2 → σ = 1 / 2 →
        (L ^ ((5 : ℝ) / 2)) ^ 2 = (L ^ (2 : ℝ)) ^ ((3 : ℝ) / 2) * L ^ 2 ∧
        (L ^ ((3 : ℝ) / 2)) ^ 2 = L * L ^ 2)) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have h1 : (2 * (r : ℝ) - 1) / ((r : ℝ) ^ 2) < 5 / (2 * ((r : ℝ) + 1)) := by
    rw [div_lt_div_iff₀ (pow_pos hr_pos 2) (by linarith)]
    nlinarith [sq_nonneg ((r : ℝ) - 1)]
  refine ⟨h1, ?_⟩
  intro L hL1
  dsimp only
  have hL_pos : 0 < L := by linarith
  have hL_nn : 0 ≤ L := le_of_lt hL_pos
  have hr1_ne : (r : ℝ) + 1 ≠ 0 := by linarith
  have hσ_ne : σ ≠ 0 := ne_of_gt hσ
  refine ⟨?_, ?_⟩
  · have hnum : (L ^ (1 / σ)) ^ ((5 : ℝ) / 2) * L ^ 2 = L ^ (5 / (2 * σ) + 2) := by
      rw [← Real.rpow_mul hL_nn, ← Real.rpow_natCast L 2, ← Real.rpow_add hL_pos]
      congr 1; push_cast; ring
    have hden : (L ^ (5 / (2 * ((r : ℝ) + 1) * σ) + 2 / ((r : ℝ) + 1))) ^ (r + 1) =
        L ^ (5 / (2 * σ) + 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL_nn]
      congr 1; push_cast; field_simp
    rw [hnum, hden, div_self (ne_of_gt (Real.rpow_pos_of_pos hL_pos _))]
  · intro _ _
    constructor
    · rw [← Real.rpow_natCast (L ^ ((5 : ℝ) / 2)) 2, ← Real.rpow_mul hL_nn,
          ← Real.rpow_mul hL_nn, ← Real.rpow_natCast L 2, ← Real.rpow_add hL_pos]
      congr 1; norm_num
    · rw [← Real.rpow_natCast (L ^ ((3 : ℝ) / 2)) 2, ← Real.rpow_mul hL_nn]
      calc
        L ^ ((3 : ℝ) / 2 * ((2 : ℕ) : ℝ)) = L ^ ((1 : ℝ) + (2 : ℝ)) := by congr 1; norm_num
        _ = L ^ (1 : ℝ) * L ^ (2 : ℝ) := Real.rpow_add hL_pos _ _
        _ = L * L ^ 2 := by rw [Real.rpow_one, Real.rpow_two]

theorem Conjectures.Goldbach.RoughMajorArcCharacterVarianceAndPowerSchedule : (by
  classical
  exact
    (∀ (q : ℕ) [NeZero q] (G Δ : DirichletCharacter ℂ q → ℂ),
      (∀ χ : DirichletCharacter ℂ q, ‖G χ‖ ^ 2 ≤ (q : ℝ)) →
      (∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          ‖(1 / (Nat.totient q : ℂ)) *
              ∑ χ : DirichletCharacter ℂ q, G χ * χ (a : ZMod q) * Δ χ‖ ^ 2) =
        (1 / (Nat.totient q : ℝ)) *
          ∑ χ : DirichletCharacter ℂ q, ‖G χ‖ ^ 2 * ‖Δ χ‖ ^ 2 ∧
      (1 / (Nat.totient q : ℝ)) *
          ∑ χ : DirichletCharacter ℂ q, ‖G χ‖ ^ 2 * ‖Δ χ‖ ^ 2 ≤
        ((q : ℝ) / (Nat.totient q : ℝ)) *
          ∑ χ : DirichletCharacter ℂ q, ‖Δ χ‖ ^ 2) ∧
    (∀ (Q r : ℕ) (N M L : ℝ) (J : ℕ → ℕ),
      1 ≤ Q → 2 ≤ r → 0 < N → 1 ≤ M → 0 < L →
      (∀ q ∈ Finset.Icc 1 Q,
        ((2 : ℝ) ^ (J q)) ≤ 2 * (Q : ℝ) / (q : ℝ)) →
      (∑ q ∈ Finset.Icc 1 Q,
          (q : ℝ) ^ (-(1 : ℝ) / (r : ℝ)) *
            ((M * ((q : ℝ) * N * M ^ (-(r : ℝ)) * L ^ 2)) +
              ∑ j ∈ Finset.range (J q),
                (((2 : ℝ) ^ j * M ^ (-(r : ℝ))) ^ (-(1 : ℝ) / (r : ℝ))) *
                  ((q : ℝ) * N * ((2 : ℝ) ^ j * M ^ (-(r : ℝ))) * L ^ 2))) ≤
        8 * (N * ((Q : ℝ) ^ (2 - (1 : ℝ) / (r : ℝ))) * L ^ 2) /
          (M ^ ((r : ℝ) - 1))) ∧
    (∀ (r : ℕ) (σ : ℝ),
      2 ≤ r → 0 < σ →
      (2 * (r : ℝ) - 1) / ((r : ℝ) ^ 2) < 5 / (2 * ((r : ℝ) + 1)) ∧
      (∀ (L : ℝ), 1 ≤ L →
        let Q := L ^ (1 / σ)
        let M := L ^ (5 / (2 * ((r : ℝ) + 1) * σ) + 2 / ((r : ℝ) + 1))
        Q ^ ((5 : ℝ) / 2) * L ^ 2 / M ^ (r + 1) = 1 ∧
        (r = 2 → σ = 1 / 2 →
          (L ^ ((5 : ℝ) / 2)) ^ 2 = (L ^ (2 : ℝ)) ^ ((3 : ℝ) / 2) * L ^ 2 ∧
          (L ^ ((3 : ℝ) / 2)) ^ 2 = L * L ^ 2)))) := by
  classical
  exact ⟨@part1_core, part2_core, part3_core⟩
