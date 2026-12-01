import New.Congruences.FirstOrder.TrianglePrimes

/-!
# Odd-class estimates at a fixed auxiliary parameter

The selected-principal-ray route only needs arithmetic estimates at parameters
whose auxiliary modulus supports the chosen construction. These proofs extract
the quantitative assembly without requiring an arithmetic supplier at every modulus.
The exponent is uniform in the tower stage, weight range and coefficient prime.
-/

open New Patching Function Finset Fintype Filter PadicInt WellFoundedLT OddPart

/-- A polynomial bound at one parameter supplies its uniform odd-class exponent. -/
theorem ERH.oddClassesAtParameter_of_polyBound (k : Type) [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] (P : New.Parameters k) {A B : ℕ}
    (h_poly : ∀ (s t' : ℕ),
      ∃ X : ℕ, X ≠ 0 ∧
        Real.log X ≤ (A : ℝ) *
          ((Module.finrank ℚ (P.E s) : ℝ) + t' +
            Real.log ((NumberField.discr (P.E s)).natAbs : ℕ) + 2) ^ B ∧
        ∀ (ℓ : ℕ) [New.ThePrime ℓ], ∀ᶠ O : New.CoeffRing ℓ in Filter.atTop,
          ∀ e < t', ∀ ν : ℕ,
            Module.length O (New.Selmer.shaOdd ℓ (P.E s) O e ν) ≤
              IsDiscreteValuationRing.addVal O X) :
    ∃ C : ℕ, ∀ (s t' : ℕ),
      ∃ X : ℕ, X ≠ 0 ∧
        Real.log X ≤ ((P.q₁ s * P.d + t' + 3 : ℕ) : ℝ) ^ C ∧
        ∀ (ℓ : ℕ) [New.ThePrime ℓ], ∀ᶠ O : New.CoeffRing ℓ in Filter.atTop,
          ∀ e < t', ∀ ν : ℕ,
            Module.length O (New.Selmer.shaOdd ℓ (P.E s) O e ν) ≤
              IsDiscreteValuationRing.addVal O X := by
  let nk : ℕ := Module.finrank ℚ k
  let dk : ℕ := (NumberField.discr k).natAbs
  let K : ℕ := 2 * nk * (dk + 1) + 2 * nk + 3
  refine ⟨A + K * B + 2 * B + 1, fun s t' ↦ ?_⟩
  obtain ⟨X, hX_ne, hX_log, hX_odd⟩ := h_poly s t'
  refine ⟨X, hX_ne, ?_, hX_odd⟩
  set y : ℕ := P.q₁ s * P.d + t' + 3
  have hy_ge2 : 2 ≤ y := by omega
  have h_deg : Module.finrank ℚ (P.E s) ≤ 2 * nk * P.q₁ s := by
    have h_inf := P.numInfPlaces_E s
    have h_fr : Module.finrank ℚ (P.E s) = 2 * New.Core.numInfPlaces (P.E s) :=
      New.finrank_eq_two_mul_card_infinitePlace (P.E s)
    have h_ab : Module.finrank (New.abelianSubfield k) k ≤ nk := by
      have h_mul := Module.finrank_mul_finrank ℚ (New.abelianSubfield k) k
      have h_pos : 0 < Module.finrank ℚ (New.abelianSubfield k) := Module.finrank_pos
      nlinarith
    have h_tot : P.q₀.totient ≤ P.q₀ := Nat.totient_le P.q₀
    rw [h_fr, h_inf]
    calc 2 * (Module.finrank (New.abelianSubfield k) k * (New.towerDeg s * P.q₀.totient))
        ≤ 2 * (nk * (New.towerDeg s * P.q₀)) := by gcongr
      _ = 2 * nk * P.q₁ s := by rw [New.Parameters.q₁]; ring
  have h_discr_dvd : (NumberField.discr (P.E s)).natAbs ∣
      (P.diffBound s) ^ Module.finrank ℚ (P.E s) := by
    rw [← NumberField.absNorm_differentIdeal (P.E s) (NumberField.RingOfIntegers (P.E s)),
      ← NumberField.RingOfIntegers.rank, ← Ideal.absNorm_span_natCast]
    exact Ideal.absNorm_dvd_absNorm_of_le (Ideal.span_le.mpr
      (Set.singleton_subset_iff.mpr (P.diffBound_mem_differentIdeal (s := s))))
  have h_discr_le : ((NumberField.discr (P.E s)).natAbs : ℝ) ≤
      (P.diffBound s : ℝ) ^ Module.finrank ℚ (P.E s) := by
    have h_pos : 0 < (P.diffBound s) ^ Module.finrank ℚ (P.E s) :=
      pow_pos (NeZero.pos _) _
    exact_mod_cast Nat.le_of_dvd h_pos h_discr_dvd
  have h_log_discr : Real.log ((NumberField.discr (P.E s)).natAbs : ℕ) ≤
      (2 * nk * (dk + 1) : ℝ) * (y : ℝ) ^ 2 := by
    have h_diff_pos : (0 : ℝ) < P.diffBound s := mod_cast NeZero.pos (P.diffBound s)
    have h_log_diff : Real.log (P.diffBound s : ℝ) ≤ (P.diffBound s : ℝ) :=
      (Real.log_le_iff_le_exp h_diff_pos).2 ((Real.add_one_le_exp _).trans' (by linarith))
    have h_diff_le : (P.diffBound s : ℝ) ≤ (dk : ℝ) * (y : ℝ) := by
      have h_qd : P.q₁ s * P.d ≤ y := by omega
      have h_eq : (P.diffBound s : ℝ) = (dk : ℝ) * (P.q₁ s * P.d : ℕ) := by
        simp [New.Parameters.diffBound, dk]
      rw [h_eq]
      gcongr
    have h_deg_le : (Module.finrank ℚ (P.E s) : ℝ) ≤ (2 * nk : ℝ) * (y : ℝ) := by
      have hq₁_le : P.q₁ s ≤ y := by
        have hd1 : 1 ≤ P.d := P.d_prime.one_lt.le
        have h1 : P.q₁ s ≤ P.q₁ s * P.d := Nat.le_mul_of_pos_right _ hd1
        omega
      exact_mod_cast h_deg.trans (Nat.mul_le_mul_left (2 * nk) hq₁_le)
    have h_discr_pos : (0 : ℝ) < (NumberField.discr (P.E s)).natAbs :=
      mod_cast Int.natAbs_pos.2 (NumberField.discr_ne_zero (P.E s))
    have h_log_diff_nonneg : 0 ≤ Real.log (P.diffBound s : ℝ) :=
      Real.log_nonneg (mod_cast NeZero.one_le)
    calc Real.log ((NumberField.discr (P.E s)).natAbs : ℕ)
        ≤ Real.log ((P.diffBound s : ℝ) ^ Module.finrank ℚ (P.E s)) :=
          Real.log_le_log h_discr_pos h_discr_le
      _ = (Module.finrank ℚ (P.E s) : ℝ) * Real.log (P.diffBound s : ℝ) := Real.log_pow _ _
      _ ≤ ((2 * nk : ℝ) * (y : ℝ)) * ((dk : ℝ) * (y : ℝ)) := by
          gcongr
          exact h_log_diff.trans h_diff_le
      _ ≤ (2 * nk * (dk + 1) : ℝ) * (y : ℝ) ^ 2 := by
          have : (0 : ℝ) ≤ (2 * nk : ℝ) * (y : ℝ) ^ 2 := by positivity
          nlinarith
  have h_base : (Module.finrank ℚ (P.E s) : ℝ) + t' +
      Real.log ((NumberField.discr (P.E s)).natAbs : ℕ) + 2 ≤ (K : ℝ) * (y : ℝ) ^ 2 := by
    have h_deg_le : (Module.finrank ℚ (P.E s) : ℝ) ≤ (2 * nk : ℝ) * (y : ℝ) ^ 2 := by
      have hq₁_le : P.q₁ s ≤ y := by
        have h1 : P.q₁ s ≤ P.q₁ s * P.d := Nat.le_mul_of_pos_right _ P.d_prime.pos
        omega
      have hy_sq : (y : ℝ) ≤ (y : ℝ) ^ 2 := by
        have hy1 : (1 : ℝ) ≤ y := by exact_mod_cast (by omega : 1 ≤ y)
        nlinarith
      calc (Module.finrank ℚ (P.E s) : ℝ) ≤ (2 * nk : ℝ) * (y : ℝ) := by
            exact_mod_cast h_deg.trans (Nat.mul_le_mul_left (2 * nk) hq₁_le)
        _ ≤ (2 * nk : ℝ) * (y : ℝ) ^ 2 := by gcongr
    have ht_le : (t' : ℝ) + 2 ≤ 3 * (y : ℝ) ^ 2 := by
      have ht_y : (t' : ℝ) ≤ y := by exact_mod_cast (by omega : t' ≤ y)
      have hy1 : (1 : ℝ) ≤ y := by exact_mod_cast (by omega : 1 ≤ y)
      nlinarith
    have hK_eq : (K : ℝ) = 2 * nk * (dk + 1) + 2 * nk + 3 := by
      dsimp only [K]; push_cast; ring
    rw [hK_eq]
    linarith
  have h_nat_pow (n : ℕ) : (n : ℝ) ≤ (y : ℝ) ^ n := by
    have h2 : (2 : ℝ) ^ n ≤ (y : ℝ) ^ n := pow_le_pow_left₀ (by norm_num) (mod_cast hy_ge2) n
    have hn : (n : ℝ) ≤ (2 : ℝ) ^ n := mod_cast Nat.lt_two_pow_self.le
    exact hn.trans h2
  have h_discr_nonneg : 0 ≤ Real.log ((NumberField.discr (P.E s)).natAbs : ℕ) :=
    Real.log_nonneg (mod_cast Int.natAbs_pos.2 (NumberField.discr_ne_zero (P.E s)))
  have h_sum_nonneg : 0 ≤ (Module.finrank ℚ (P.E s) : ℝ) + t' +
      Real.log ((NumberField.discr (P.E s)).natAbs : ℕ) + 2 := by positivity
  calc Real.log X
      ≤ (A : ℝ) * ((Module.finrank ℚ (P.E s) : ℝ) + t' +
          Real.log ((NumberField.discr (P.E s)).natAbs : ℕ) + 2) ^ B := hX_log
    _ ≤ (A : ℝ) * ((K : ℝ) * (y : ℝ) ^ 2) ^ B := by gcongr
    _ = (A : ℝ) * (K : ℝ) ^ B * (y : ℝ) ^ (2 * B) := by rw [mul_pow, ← pow_mul, mul_assoc]
    _ ≤ (y : ℝ) ^ A * ((y : ℝ) ^ K) ^ B * (y : ℝ) ^ (2 * B) := by
        gcongr
        · exact h_nat_pow A
        · exact h_nat_pow K
    _ = (y : ℝ) ^ (A + K * B + 2 * B) := by rw [← pow_mul, ← pow_add, ← pow_add]
    _ ≤ (y : ℝ) ^ (A + K * B + 2 * B + 1) :=
        pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ y)) (Nat.le_succ _)


/-- Assemble the dyadic annihilator and odd-prime length estimates at one parameter. -/
theorem ERH.oddClassesAtParameter_of_two_and_odd_bounds (k : Type) [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] (P : New.Parameters k) {A₁ B₁ : ℕ}
    (h_arith : ∀ (s t' : ℕ),
      ∃ Y : ℕ → ℕ,
        (∀ e ∈ Finset.Ioo 0 t', Y e ≠ 0) ∧
        (∀ e ∈ Finset.Ioo 0 t', Real.log (Y e) ≤ (A₁ : ℝ) *
          ((Module.finrank ℚ (P.E s) : ℝ) + t' +
            Real.log ((NumberField.discr (P.E s)).natAbs : ℕ) + 2) ^ B₁) ∧
        (∀ [New.ThePrime 2], ∀ e ∈ Finset.Ioo 0 t', ∀ᶠ O : New.CoeffRing 2 in Filter.atTop,
          ∀ ν b₀ : ℕ, ∃ b ≥ b₀,
            ∀ φ ∈ New.OddPart.layerTwistedHoms 2 (P.E s) O e ν b, Y e • φ = 0) ∧
        (∀ (ℓ : ℕ) [New.ThePrime ℓ], ℓ ≠ 2 → ∀ e ∈ Finset.Ioo 0 t',
          ∀ᶠ O : New.CoeffRing ℓ in Filter.atTop, ∀ ν b₀ : ℕ, ∃ b ≥ b₀,
            Module.length O (New.OddPart.layerTwistedHoms ℓ (P.E s) O e ν b) ≤
              IsDiscreteValuationRing.addVal O (Y e))) :
    ∃ C : ℕ, ∀ (s t' : ℕ),
      ∃ X : ℕ, X ≠ 0 ∧
        Real.log X ≤ ((P.q₁ s * P.d + t' + 3 : ℕ) : ℝ) ^ C ∧
        ∀ (ℓ : ℕ) [New.ThePrime ℓ], ∀ᶠ O : New.CoeffRing ℓ in Filter.atTop,
          ∀ e < t', ∀ ν : ℕ,
            Module.length O (New.Selmer.shaOdd ℓ (P.E s) O e ν) ≤
              IsDiscreteValuationRing.addVal O X := by
  classical
  refine ERH.oddClassesAtParameter_of_polyBound k P (A := 2 + A₁ + 6 * (1 + 2 * A₁))
    (B := max 2 (max (B₁ + 1) (2 + B₁))) fun s t' ↦ ?_
  obtain ⟨ι, _, p, h_card_le, h_detect⟩ := New.OddPart.exists_detecting_points_mod_two (P.E s)
  obtain ⟨Y, hY_ne, hY_log, h_two, h_odd⟩ := h_arith s t'
  let g₂ : ℕ := Fintype.card ι
  let M₂ : ℕ := (Finset.Ioo 0 t').sup fun e ↦ 1 + padicValNat 2 (Y e)
  let P_odd : ℕ := ∏ e ∈ Finset.Ioo 0 t', Y e
  let X : ℕ := NumberField.classNumber (P.E s) * P_odd * 2 ^ (g₂ * M₂)
  have hP_odd_ne : P_odd ≠ 0 := Finset.prod_ne_zero_iff.2 hY_ne
  have hX_ne : X ≠ 0 :=
    mul_ne_zero (mul_ne_zero (NumberField.classNumber_ne_zero (P.E s)) hP_odd_ne)
      (pow_ne_zero _ two_ne_zero)
  refine ⟨X, hX_ne, ?_, ?_⟩
  · -- Size bound: `log X ≤ (2 + A₁ + A₀ * (1 + 2 * A₁)) * S ^ max 2 (max (B₁ + 1) (B₀ + B₁))`.
    set S : ℝ := (Module.finrank ℚ (P.E s) : ℝ) + t' +
      Real.log ((NumberField.discr (P.E s)).natAbs : ℕ) + 2
    have hD_ge1 : (1 : ℝ) ≤ (NumberField.discr (P.E s)).natAbs :=
      mod_cast Int.natAbs_pos.2 (NumberField.discr_ne_zero (P.E s))
    have h_logD_nonneg : 0 ≤ Real.log ((NumberField.discr (P.E s)).natAbs : ℕ) :=
      Real.log_nonneg hD_ge1
    have hS_ge2 : 2 ≤ S := by dsimp only [S]; linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ (P.E s)), Nat.cast_nonneg (α := ℝ) t']
    have hS_ge1 : 1 ≤ S := by linarith
    have h_log_hE : Real.log (NumberField.classNumber (P.E s)) ≤ 2 * S ^ 2 := by
      set dE : ℕ := Module.finrank ℚ (P.E s)
      have h_cl : (NumberField.classNumber (P.E s) : ℝ) ≤
          ((2 : ℝ) ^ dE * ((NumberField.discr (P.E s)).natAbs : ℝ)) ^ (dE + 1) := by
        simpa using (mod_cast New.classNumber_le (P.E s) : (NumberField.classNumber (P.E s) : ℝ) ≤
          (((2 ^ dE * (NumberField.discr (P.E s)).natAbs) ^ (dE + 1) : ℕ) : ℝ))
      have h_log2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      calc Real.log (NumberField.classNumber (P.E s))
          ≤ Real.log (((2 : ℝ) ^ dE * ((NumberField.discr (P.E s)).natAbs : ℝ)) ^ (dE + 1)) :=
            Real.log_le_log (mod_cast NumberField.classNumber_pos (P.E s)) h_cl
        _ = ((dE + 1 : ℕ) : ℝ) * (dE * Real.log 2 +
              Real.log ((NumberField.discr (P.E s)).natAbs : ℕ)) := by
            rw [Real.log_pow, Real.log_mul (by positivity) (by linarith), Real.log_pow]
        _ ≤ S * S := by
            have hdE1 : ((dE + 1 : ℕ) : ℝ) ≤ S := by
              dsimp only [S, dE]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) t']
            have h_inner : (dE : ℝ) * Real.log 2 +
                Real.log ((NumberField.discr (P.E s)).natAbs : ℕ) ≤ S := by
              have h1 : (dE : ℝ) * Real.log 2 ≤ dE := by nlinarith [Nat.cast_nonneg (α := ℝ) dE]
              dsimp only [S, dE]; linarith [Nat.cast_nonneg (α := ℝ) t']
            have h_inner_nn : 0 ≤ (dE : ℝ) * Real.log 2 +
                Real.log ((NumberField.discr (P.E s)).natAbs : ℕ) := by
              have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
              positivity
            nlinarith
        _ ≤ 2 * S ^ 2 := by nlinarith
    have h_log_Podd : Real.log P_odd ≤ (A₁ : ℝ) * S ^ (B₁ + 1) := by
      have h_sum : Real.log (P_odd : ℝ) = ∑ e ∈ Finset.Ioo 0 t', Real.log (Y e : ℝ) := by
        dsimp only [P_odd]
        rw [Nat.cast_prod, Real.log_prod (fun e he ↦ mod_cast hY_ne e he)]
      rw [h_sum]
      calc ∑ e ∈ Finset.Ioo 0 t', Real.log (Y e : ℝ)
          ≤ ∑ _e ∈ Finset.Ioo 0 t', (A₁ : ℝ) * S ^ B₁ := Finset.sum_le_sum hY_log
        _ = ((Finset.Ioo 0 t').card : ℝ) * ((A₁ : ℝ) * S ^ B₁) := by simp
        _ ≤ S * ((A₁ : ℝ) * S ^ B₁) := by
            gcongr
            have h_card_t : (Finset.Ioo 0 t').card ≤ t' := by
              rw [Nat.card_Ioo]; omega
            have htS : (t' : ℝ) ≤ S := by
              dsimp only [S]; linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ (P.E s))]
            exact (Nat.cast_le.2 h_card_t).trans htS
        _ = (A₁ : ℝ) * S ^ (B₁ + 1) := by rw [pow_succ]; ring
    have h_M₂_le : (M₂ : ℝ) * Real.log 2 ≤ (1 + 2 * (A₁ : ℝ)) * S ^ B₁ := by
      have h_log2_le1 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      have h_each (e : ℕ) (he : e ∈ Finset.Ioo 0 t') :
          ((1 + padicValNat 2 (Y e) : ℕ) : ℝ) * Real.log 2 ≤ (1 + 2 * (A₁ : ℝ)) * S ^ B₁ := by
        have h_val : (padicValNat 2 (Y e) : ℝ) * Real.log 2 ≤ Real.log (Y e) := by
          have h_dvd : 2 ^ padicValNat 2 (Y e) ∣ Y e := by
            rw [Nat.padicValNat_def]
            exact pow_multiplicity_dvd 2 (Y e)
          have h_le : ((2 ^ padicValNat 2 (Y e) : ℕ) : ℝ) ≤ (Y e : ℝ) :=
            mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (hY_ne e he)) h_dvd
          have h_log := Real.log_le_log (by positivity) h_le
          simpa [Real.log_pow] using h_log
        have h_S_pow : 1 ≤ S ^ B₁ := one_le_pow₀ hS_ge1
        push_cast
        have h_Ye := hY_log e he
        nlinarith
      by_cases h_empty : (Finset.Ioo 0 t').Nonempty
      · obtain ⟨e₀, he₀, h_eq⟩ := Finset.exists_mem_eq_sup (Finset.Ioo 0 t') h_empty
          (fun e ↦ 1 + padicValNat 2 (Y e))
        rw [show M₂ = 1 + padicValNat 2 (Y e₀) from h_eq]
        exact h_each e₀ he₀
      · have hM0 : M₂ = 0 := by
          simp [M₂, Finset.not_nonempty_iff_eq_empty.1 h_empty]
        rw [hM0]
        simp only [Nat.cast_zero, zero_mul]
        positivity
    have h_g2_le : (g₂ : ℝ) ≤ (6 : ℝ) * S ^ 2 := by
      refine h_card_le.trans ?_
      have h_le : (Module.finrank ℚ (P.E s) : ℝ) +
          Real.log ((NumberField.discr (P.E s)).natAbs : ℕ) + 2 ≤ S := by
        dsimp only [S]; linarith [Nat.cast_nonneg (α := ℝ) t']
      gcongr
    set Bmax : ℕ := max 2 (max (B₁ + 1) (2 + B₁))
    have h_p1 : S ^ 2 ≤ S ^ Bmax := pow_le_pow_right₀ hS_ge1 (le_max_left _ _)
    have h_p2 : S ^ (B₁ + 1) ≤ S ^ Bmax :=
      pow_le_pow_right₀ hS_ge1 ((le_max_left _ _).trans (le_max_right _ _))
    have h_p3 : S ^ (2 + B₁) ≤ S ^ Bmax :=
      pow_le_pow_right₀ hS_ge1 ((le_max_right _ _).trans (le_max_right _ _))
    have h_log_X : Real.log (X : ℝ) = Real.log (NumberField.classNumber (P.E s)) +
        Real.log P_odd + (g₂ : ℝ) * ((M₂ : ℝ) * Real.log 2) := by
      have h_cl_pos : (0 : ℝ) < NumberField.classNumber (P.E s) :=
        mod_cast NumberField.classNumber_pos (P.E s)
      have h_podd_pos : (0 : ℝ) < P_odd := mod_cast Nat.pos_of_ne_zero hP_odd_ne
      dsimp only [X]
      rw [Nat.cast_mul, Nat.cast_mul, Real.log_mul (by positivity) (by positivity),
        Real.log_mul h_cl_pos.ne' h_podd_pos.ne',
        Nat.cast_pow, Real.log_pow, Nat.cast_mul, mul_assoc]
      norm_cast
    rw [h_log_X]
    have h_dyad : (g₂ : ℝ) * ((M₂ : ℝ) * Real.log 2) ≤
        (6 : ℝ) * (1 + 2 * (A₁ : ℝ)) * S ^ (2 + B₁) := by
      calc (g₂ : ℝ) * ((M₂ : ℝ) * Real.log 2)
          ≤ ((6 : ℝ) * S ^ 2) * ((1 + 2 * (A₁ : ℝ)) * S ^ B₁) := by
            have h_nn : 0 ≤ (M₂ : ℝ) * Real.log 2 :=
              mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
            exact mul_le_mul h_g2_le h_M₂_le h_nn (by positivity)
        _ = (6 : ℝ) * (1 + 2 * (A₁ : ℝ)) * S ^ (2 + B₁) := by rw [pow_add]; ring
    calc Real.log (NumberField.classNumber (P.E s)) + Real.log P_odd +
            (g₂ : ℝ) * ((M₂ : ℝ) * Real.log 2)
        ≤ 2 * S ^ 2 + (A₁ : ℝ) * S ^ (B₁ + 1) +
            (6 : ℝ) * (1 + 2 * (A₁ : ℝ)) * S ^ (2 + B₁) := by linarith
      _ ≤ 2 * S ^ Bmax + (A₁ : ℝ) * S ^ Bmax +
            (6 : ℝ) * (1 + 2 * (A₁ : ℝ)) * S ^ Bmax := by gcongr
      _ = ((2 + A₁ + 6 * (1 + 2 * A₁) : ℕ) : ℝ) * S ^ Bmax := by push_cast; ring
  · -- Length bound at every prime `ℓ`.
    intro ℓ _
    by_cases hℓ2 : ℓ = 2
    · subst hℓ2
      have h_all : ∀ᶠ O : New.CoeffRing 2 in Filter.atTop, ∀ e ∈ Finset.Ioo 0 t',
          ∀ ν b₀ : ℕ, ∃ b ≥ b₀,
            ∀ φ ∈ New.OddPart.layerTwistedHoms 2 (P.E s) O e ν b, Y e • φ = 0 :=
        (Finset.Ioo 0 t').eventually_all.2 h_two
      refine h_all.mono fun O hO e het ν ↦ ?_
      obtain rfl | he0 := eq_or_ne e 0
      · exact (New.length_shaOdd_zero_le_addVal_classNumber (P.E s) 2 O ν).trans
          (IsDiscreteValuationRing.addVal_le_iff_dvd.2
            (Nat.cast_dvd_cast (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)))
      · have he_mem : e ∈ Finset.Ioo 0 t' := Finset.mem_Ioo.2 ⟨Nat.pos_of_ne_zero he0, het⟩
        have h_kill : ∀ z ∈ New.Selmer.shaOdd 2 (P.E s) O e ν, (2 * Y e) • z = 0 := fun z hz ↦ by
          obtain ⟨b₀, -, hb₀⟩ := New.OddPart.exists_layer_restrict_mem_layerTwistedHoms he0 hz
          obtain ⟨b, hbb₀, hb_kill⟩ := hO e he_mem ν b₀
          refine New.OddPart.two_mul_nsmul_eq_zero_of_forall_cyclotomicChar_eq_one he0 hz
            fun x hx ↦ ?_
          have hx_layer : x ∈ New.OddPart.layerKer 2 (P.E s) b := by
            have : NeZero (2 ^ b) := ⟨pow_ne_zero b two_ne_zero⟩
            have h_mod : New.cyclotomicCharMod (Γ := Gal(New.Ω / P.E s)) New.Ω (2 ^ b) x =
                Units.map (PadicInt.toZModPow (p := 2) b).toMonoidHom (New.cyclotomicChar New.Ω 2 x) := by
              rw [New.cyclotomicCharMod_prime_pow_eq]
              rfl
            change New.cyclotomicCharMod (Γ := Gal(New.Ω / P.E s)) New.Ω (2 ^ b) x = 1
            rw [h_mod, hx, map_one]
          exact congrFun (hb_kill _ (hb₀ b hbb₀)) ⟨x, hx_layer⟩
        have h_len := New.OddPart.length_shaOdd_two_le_of_detecting_mod_two
          h_kill p le_rfl h_detect
        -- Compare `addVal O ((2 * Y e) ^ g₂)` with `addVal O (X)` using `O` is a `2`-adic DVR:
        -- `2 * Y e = 2 ^ v₂(2 * Y e) * u` with `u` odd, hence a unit in `ℤ_[2]` and in `O`.
        have h_val_2Y : (2 * Y e).factorization 2 ≤ M₂ := by
          have h_fac2 : (2 * Y e).factorization 2 = 1 + (Y e).factorization 2 := by
            rw [Nat.factorization_mul two_ne_zero (hY_ne e he_mem), Finsupp.add_apply,
              Nat.Prime.factorization_self Nat.prime_two]
          rw [h_fac2, Nat.factorization_def (Y e) Nat.prime_two, ← Nat.padicValNat_def]
          exact Finset.le_sup (f := fun e' ↦ 1 + padicValNat 2 (Y e')) he_mem
        have h_ord_unit : IsUnit ((ordCompl[2] (2 * Y e) : ℕ) : ↑O) := by
          have h_not_dvd : ¬(2 ∣ ordCompl[2] (2 * Y e)) :=
            Nat.not_dvd_ordCompl Nat.prime_two (mul_ne_zero two_ne_zero (hY_ne e he_mem))
          have h_mod2 : ((ordCompl[2] (2 * Y e) : ℕ) : ZMod 2) = 1 := by
            have h_ne0 : ((ordCompl[2] (2 * Y e) : ℕ) : ZMod 2) ≠ 0 := by
              rwa [Ne, ZMod.natCast_eq_zero_iff]
            have h_or : ((ordCompl[2] (2 * Y e) : ℕ) : ZMod 2) = 0 ∨
                ((ordCompl[2] (2 * Y e) : ℕ) : ZMod 2) = 1 := by
              generalize ((ordCompl[2] (2 * Y e) : ℕ) : ZMod 2) = x
              fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl]
            exact h_or.resolve_left h_ne0
          have h_u2 : IsUnit ((ordCompl[2] (2 * Y e) : ℕ) : ℤ_[2]) :=
            IsUnit.of_map PadicInt.toZMod _ (by simp [h_mod2])
          simpa using h_u2.map (algebraMap ℤ_[2] ↑O)
        have h_dvd_X : (((2 * Y e) ^ g₂ : ℕ) : ↑O) ∣ (X : ↑O) := by
          have h_nat : 2 * Y e = 2 ^ (2 * Y e).factorization 2 * ordCompl[2] (2 * Y e) :=
            (Nat.ordProj_mul_ordCompl_eq_self (2 * Y e) 2).symm
          have h_pow_eq : (((2 * Y e) ^ g₂ : ℕ) : ↑O) =
              ((2 ^ (g₂ * (2 * Y e).factorization 2) : ℕ) : ↑O) *
                ((ordCompl[2] (2 * Y e) : ℕ) : ↑O) ^ g₂ := by
            conv_lhs => rw [h_nat]
            rw [Nat.cast_pow, Nat.cast_mul, mul_pow, Nat.cast_pow, ← pow_mul,
              mul_comm ((2 * Y e).factorization 2) g₂, Nat.cast_pow]
          obtain ⟨u_inv, hu_inv⟩ := (h_ord_unit.pow g₂).exists_right_inv
          obtain ⟨q, hq⟩ : ((2 ^ (g₂ * (2 * Y e).factorization 2) : ℕ) : ↑O) ∣ (X : ↑O) :=
            Nat.cast_dvd_cast ((Nat.pow_dvd_pow 2 (Nat.mul_le_mul_left g₂ h_val_2Y)).trans
              (dvd_mul_left _ _))
          exact ⟨u_inv * q, by
            rw [h_pow_eq, mul_assoc, ← mul_assoc _ u_inv, hu_inv, one_mul, hq]⟩
        exact h_len.trans (IsDiscreteValuationRing.addVal_le_iff_dvd.2 h_dvd_X)
    · have h_all : ∀ᶠ O : New.CoeffRing ℓ in Filter.atTop, ∀ e ∈ Finset.Ioo 0 t',
          ∀ ν b₀ : ℕ, ∃ b ≥ b₀,
            Module.length O (New.OddPart.layerTwistedHoms ℓ (P.E s) O e ν b) ≤
              IsDiscreteValuationRing.addVal O (Y e) :=
        (Finset.Ioo 0 t').eventually_all.2 (fun e he ↦ h_odd ℓ hℓ2 e he)
      refine h_all.mono fun O hO e het ν ↦ ?_
      obtain rfl | he0 := eq_or_ne e 0
      · exact (New.length_shaOdd_zero_le_addVal_classNumber (P.E s) ℓ O ν).trans
          (IsDiscreteValuationRing.addVal_le_iff_dvd.2
            (Nat.cast_dvd_cast (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)))
      · have he_mem : e ∈ Finset.Ioo 0 t' := Finset.mem_Ioo.2 ⟨Nat.pos_of_ne_zero he0, het⟩
        obtain ⟨b₀, -, hb₀⟩ :=
          New.OddPart.exists_length_shaOdd_le_length_layerTwistedHoms (ℓ := ℓ) (E := P.E s)
            (O := O) (ν := ν) hℓ2 he0
        obtain ⟨b, hbb₀, hb_le⟩ := hO e he_mem ν b₀
        exact ((hb₀ b hbb₀).trans hb_le).trans (IsDiscreteValuationRing.addVal_le_iff_dvd.2
          (Nat.cast_dvd_cast ((Finset.dvd_prod_of_mem Y he_mem).trans
            (dvd_mul_of_dvd_left (dvd_mul_left _ _) _))))

