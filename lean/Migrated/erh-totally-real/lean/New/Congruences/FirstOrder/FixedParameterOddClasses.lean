import New.Congruences.FirstOrder.OddClasses

/-!
# Brumer–Stark odd-class bounds at one physical parameter and stage

This is the pointwise arithmetic proof from `target2_oddClasses_of_brumerStark`.
Its two arithmetic hypotheses concern only `P.E s`. In particular it can be
used on a divisibility-cofinal collection of auxiliary moduli without claiming
the same construction works for arbitrary `Parameters`. It does not discharge
these two arithmetic hypotheses.
-/

noncomputable section

open NumberField Finset

/-- The actual finite-layer arithmetic estimates at one parameter and stage.
The uniform constants are 14 and 3, exactly as in the all-parameter proof. -/
theorem ERH.exists_two_and_odd_bounds_of_brumerStark_at
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : New.Parameters k) (s t' : ℕ)
    (hBS₂ : ∀ b : ℕ, ∀ [New.ThePrime 2],
      New.OddPart.LocalizedAnnihilationStatement 2 (P.E s) b)
    (hSBS : ∀ (ℓ : ℕ) [New.ThePrime ℓ], ℓ ≠ 2 → ∀ b : ℕ,
      New.OddPart.StrongBrumerStarkStatement ℓ (P.E s) b) :
    ∃ Y : ℕ → ℕ,
      (∀ e ∈ Finset.Ioo 0 t', Y e ≠ 0) ∧
      (∀ e ∈ Finset.Ioo 0 t', Real.log (Y e) ≤ (14 : ℝ) *
        ((Module.finrank ℚ (P.E s) : ℝ) + t' +
          Real.log ((NumberField.discr (P.E s)).natAbs : ℕ) + 2) ^ 3) ∧
      (∀ [New.ThePrime 2], ∀ e ∈ Finset.Ioo 0 t', ∀ᶠ O : New.CoeffRing 2 in Filter.atTop,
        ∀ ν b₀ : ℕ, ∃ b ≥ b₀,
          ∀ φ ∈ New.OddPart.layerTwistedHoms 2 (P.E s) O e ν b, Y e • φ = 0) ∧
      (∀ (ℓ : ℕ) [New.ThePrime ℓ], ℓ ≠ 2 → ∀ e ∈ Finset.Ioo 0 t',
        ∀ᶠ O : New.CoeffRing ℓ in Filter.atTop, ∀ ν b₀ : ℕ, ∃ b ≥ b₀,
          Module.length O (New.OddPart.layerTwistedHoms ℓ (P.E s) O e ν b) ≤
            IsDiscreteValuationRing.addVal O (Y e)) := by
  let hDR : ERH.DeligneRibetInput k := ERH.deligneRibetInput k
  classical
  set A_L : ℕ := 5
  set B_L : ℕ := 3
  set E := P.E s
  set S : ℝ := (Module.finrank ℚ E : ℝ) + t' + Real.log ((NumberField.discr E).natAbs : ℕ) + 2
  obtain ⟨ε, hε⟩ := New.OddPart.exists_isRelSymbol E 1
  have h_cc (ℓ : ℕ) [New.ThePrime ℓ] {η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ}
      (hη : New.OddPart.IsRelSymbol ℓ E η) (b : ℕ) (p : (ZMod (ℓ ^ b))ˣ × ℤˣ) :
      (∃ z : ℂ, New.IsDirichletValue (New.OddPart.classCoeff ℓ η b p) 0 z) ∧
      ∀ e ∈ Finset.Ioo 0 t',
        ∃ z : ℂ, New.IsDirichletValue (New.OddPart.classCoeff ℓ η b p) (-(e : ℂ)) z :=
    ⟨New.OddPart.exists_isDirichletValue_classCoeff hη b p 0, fun e _ ↦
      New.OddPart.exists_isDirichletValue_classCoeff hη b p (-(e : ℂ))⟩
  have h_rel (e : ℕ) (he : e ∈ Finset.Ioo 0 t') :
      ∃ Lc : ℂ, Lc ≠ 0 ∧
        New.IsDirichletValue (fun I ↦ ((New.OddPart.relChar ε e I : ℤ) : ℂ)) (-(e : ℂ)) Lc ∧
        ‖Lc‖ ≤ Real.exp ((A_L : ℝ) * S ^ B_L) := by
    have he0 : e ≠ 0 := (Finset.mem_Ioo.1 he).1.ne'
    have het : e < t' := (Finset.mem_Ioo.1 he).2
    obtain ⟨Lc, hLc⟩ := New.OddPart.exists_isDirichletValue_relChar hε e (-(e : ℂ))
    obtain ⟨h0, hle⟩ := New.OddPart.relChar_neg_natCast_ne_zero_and_norm_le hε he0 hLc
    refine ⟨Lc, h0, hLc, hle.trans ?_⟩
    set D : ℕ := (NumberField.discr E).natAbs
    set d : ℕ := Module.finrank ℚ (maximalRealSubfield E)
    have hD_pos : (1 : ℝ) ≤ D := mod_cast Int.natAbs_pos.2 (NumberField.discr_ne_zero E)
    have h_logD_nn : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg hD_pos
    have hS_ge2 : 2 ≤ S := by
      dsimp only [S]; linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ E), Nat.cast_nonneg (α := ℝ) t']
    have he1_le_S : ((e + 1 : ℕ) : ℝ) ≤ S := by
      have : ((e + 1 : ℕ) : ℝ) ≤ (t' : ℝ) := mod_cast het
      dsimp only [S]; linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ E)]
    have hd_le_S : (d : ℝ) ≤ S := by
      have hd_le : d ≤ Module.finrank ℚ E :=
        Nat.le_of_dvd Module.finrank_pos ⟨_, (Module.finrank_mul_finrank ℚ (maximalRealSubfield E) E).symm⟩
      have hd_r : (d : ℝ) ≤ Module.finrank ℚ E := mod_cast hd_le
      dsimp only [S]; linarith [Nat.cast_nonneg (α := ℝ) t']
    have h_deg_le_S : (Module.finrank ℚ E : ℝ) ≤ S := by
      dsimp only [S]; linarith [Nat.cast_nonneg (α := ℝ) t']
    have h_logD_le_S : Real.log (D : ℝ) ≤ S := by
      dsimp only [S]; linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ E), Nat.cast_nonneg (α := ℝ) t']
    have h_fac_le : ((e + 1).factorial : ℝ) ≤ Real.exp (((e + 1 : ℕ) : ℝ) * S) := by
      have h1 : ((e + 1).factorial : ℝ) ≤ (((e + 1 : ℕ) : ℝ)) ^ (e + 1) := by
        exact_mod_cast Nat.factorial_le_pow (e + 1)
      have h2 : (((e + 1 : ℕ) : ℝ)) ≤ Real.exp S :=
        he1_le_S.trans (by linarith [Real.add_one_le_exp S])
      calc ((e + 1).factorial : ℝ) ≤ (((e + 1 : ℕ) : ℝ)) ^ (e + 1) := h1
        _ ≤ (Real.exp S) ^ (e + 1) := pow_le_pow_left₀ (by positivity) h2 _
        _ = Real.exp (((e + 1 : ℕ) : ℝ) * S) := by rw [← Real.exp_nat_mul]
    have h_D_pow : (D : ℝ) ^ (e + 1) ≤ Real.exp (S ^ 2) := by
      rw [← Real.exp_log (show (0 : ℝ) < D by linarith), ← Real.exp_nat_mul]
      refine Real.exp_le_exp.2 ?_
      calc ((e + 1 : ℕ) : ℝ) * Real.log (D : ℝ) ≤ S * S :=
            mul_le_mul he1_le_S h_logD_le_S h_logD_nn (by linarith)
        _ = S ^ 2 := by ring
    have h_fac_pow : ((((e + 1).factorial : ℝ) ^ 2) ^ d) ≤ Real.exp (2 * S ^ 3) := by
      calc ((((e + 1).factorial : ℝ) ^ 2) ^ d)
          ≤ ((Real.exp (((e + 1 : ℕ) : ℝ) * S) ^ 2) ^ d) := by gcongr
        _ = Real.exp (2 * (d : ℝ) * (((e + 1 : ℕ) : ℝ) * S)) := by
            rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; push_cast; ring
        _ ≤ Real.exp (2 * S ^ 3) := by
            refine Real.exp_le_exp.2 ?_
            have h1 : (d : ℝ) * (((e + 1 : ℕ) : ℝ) * S) ≤ S * (S * S) := by
              refine mul_le_mul hd_le_S (mul_le_mul_of_nonneg_right he1_le_S (by linarith))
                (by positivity) (by linarith)
            nlinarith
    have h_exp_deg : Real.exp (2 * (Module.finrank ℚ E : ℝ)) ≤ Real.exp (2 * S) :=
      Real.exp_le_exp.2 (by linarith)
    calc (D : ℝ) ^ (e + 1) * (((e + 1).factorial : ℝ) ^ 2) ^ d * Real.exp (2 * (Module.finrank ℚ E : ℝ))
        ≤ Real.exp (S ^ 2) * Real.exp (2 * S ^ 3) * Real.exp (2 * S) := by gcongr
      _ = Real.exp (S ^ 2 + 2 * S ^ 3 + 2 * S) := by rw [← Real.exp_add, ← Real.exp_add]
      _ ≤ Real.exp ((A_L : ℝ) * S ^ B_L) := by
          refine Real.exp_le_exp.2 ?_
          dsimp only [A_L, B_L]
          push_cast
          nlinarith [sq_nonneg S]
  have h_one_notMem (v : New.FinPlace (maximalRealSubfield E)) :
      ((1 : ℕ) : 𝓞 (maximalRealSubfield E)) ∉ v.asIdeal :=
    New.OddPart.natCast_one_notMem v
  -- For each `e ∈ Ioo 0 t'`, construct `Y e` with size bound and per-prime `(g₁, μ)` valuation bound.
  have h_ex_Y (e : ℕ) (he : e ∈ Finset.Ioo 0 t') :
      ∃ Y : ℕ, Y ≠ 0 ∧
        Real.log (Y : ℝ) ≤ ((9 + A_L : ℕ) : ℝ) * S ^ max 3 B_L ∧
        (∀ [New.ThePrime 2], ∀ (O : Type) [CommRing O] [New.PadicIntegerRing O 2] (ν b₀ : ℕ),
          ∃ b ≥ b₀, ∀ φ ∈ New.OddPart.layerTwistedHoms 2 E O e ν b, Y • φ = 0) ∧
        (∀ (ℓ : ℕ) [New.ThePrime ℓ], ℓ ≠ 2 →
          ∀ (O : Type) [CommRing O] [New.PadicIntegerRing O ℓ] (ν b₀ : ℕ),
          ∃ b ≥ b₀, Module.length O (New.OddPart.layerTwistedHoms ℓ E O e ν b) ≤
            IsDiscreteValuationRing.addVal O (Y : O)) := by
    have he0 : e ≠ 0 := (Finset.mem_Ioo.1 he).1.ne'
    have het : e < t' := (Finset.mem_Ioo.1 he).2
    obtain ⟨Lc, hLc0, hLc, hLc_le⟩ := h_rel e he
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have : New.ThePrime 2 := ⟨⟩
    obtain ⟨η₂, hη₂⟩ := New.OddPart.exists_isRelSymbol E 2
    obtain ⟨L, hL0, hL_eq⟩ := New.OddPart.exists_rat_value_relChar_of_deligneRibet hη₂ hε he0
      (hDR.statement P s 2 0 e 0 he0) (fun p ↦ (h_cc 2 hη₂ 0 p).1) (fun p ↦ (h_cc 2 hη₂ 0 p).2 e he)
      hLc0 hLc
    have hL : New.IsDirichletValue (fun I ↦ ((New.OddPart.relChar ε e I : ℤ) : ℂ)) (-(e : ℂ)) (L : ℂ) :=
      hL_eq.symm ▸ hLc
    have hL_abs : |(L : ℝ)| ≤ Real.exp ((A_L : ℝ) * S ^ B_L) := by
      have h_n : ‖(L : ℂ)‖ = |(L : ℝ)| := by
        rw [← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]
      rwa [← h_n, hL_eq]
    obtain ⟨T₁, hT₁, hT₁_mem'⟩ := New.OddPart.exists_finset_relPrimes hε 1 e
    have hT₁_mem (v : New.FinPlace (maximalRealSubfield E)) :
        v.asIdeal ∈ T₁ ↔ (Odd e ∧ ε v.asIdeal = 0) := by
      rw [hT₁_mem' v]
      exact ⟨fun h ↦ h.resolve_left (h_one_notMem v), Or.inr⟩
    have h_sym (ℓ : ℕ) [New.ThePrime ℓ] : ∃ η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ,
        New.OddPart.IsRelSymbol ℓ E η ∧
        (∃ T : Finset (Ideal (𝓞 (maximalRealSubfield E))), (∀ P ∈ T, P.IsPrime ∧ P ≠ ⊥) ∧
          ∀ v : New.FinPlace (maximalRealSubfield E), v.asIdeal ∈ T ↔
            ((ℓ : 𝓞 (maximalRealSubfield E)) ∈ v.asIdeal ∨ (Odd e ∧ ε v.asIdeal = 0))) ∧
        (∀ p : (ZMod (ℓ ^ 0))ˣ × ℤˣ, ∃ z : ℂ, New.IsDirichletValue (New.OddPart.classCoeff ℓ η 0 p) 0 z) ∧
        (∀ p : (ZMod (ℓ ^ 0))ˣ × ℤˣ, ∃ z : ℂ, New.IsDirichletValue (New.OddPart.classCoeff ℓ η 0 p) (-(e : ℂ)) z) := by
      have : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
      obtain ⟨η, hη⟩ := New.OddPart.exists_isRelSymbol E ℓ
      obtain ⟨T, hT, hT_mem⟩ := New.OddPart.exists_finset_relPrimes hε ℓ e
      exact ⟨η, hη, ⟨T, hT, hT_mem⟩, fun p ↦ (h_cc ℓ hη 0 p).1, fun p ↦ (h_cc ℓ hη 0 p).2 e he⟩
    obtain ⟨Y, hY_ne, hY_le, hY_val⟩ := New.OddPart.exists_oddClassInt_of_deligneRibet hε he0
      (fun ℓ _ ↦ hDR.statement P s ℓ 0 e 0 he0) h_sym hT₁ hT₁_mem hL0 hL (Real.exp_pos _).le hL_abs
    refine ⟨Y, hY_ne, ?_, ?_, ?_⟩
    · -- `log Y ≤ (9 + A_L) * S ^ max 3 B_L`.
      set D : ℕ := (NumberField.discr E).natAbs
      set d : ℕ := Module.finrank ℚ (maximalRealSubfield E)
      have hD_pos : (1 : ℝ) ≤ D := mod_cast Int.natAbs_pos.2 (NumberField.discr_ne_zero E)
      have h_logD_nn : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg hD_pos
      have hS_ge2 : 2 ≤ S := by
        dsimp only [S]; linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ E), Nat.cast_nonneg (α := ℝ) t']
      have hS_ge1 : 1 ≤ S := by linarith
      have hd_le_S : (d : ℝ) ≤ S := by
        have hd_le : d ≤ Module.finrank ℚ E :=
          Nat.le_of_dvd Module.finrank_pos ⟨_, (Module.finrank_mul_finrank ℚ (maximalRealSubfield E) E).symm⟩
        have hd_r : (d : ℝ) ≤ Module.finrank ℚ E := mod_cast hd_le
        dsimp only [S]; linarith [Nat.cast_nonneg (α := ℝ) t']
      have he1_le_S : ((e + 1 : ℕ) : ℝ) ≤ S := by
        have : ((e + 1 : ℕ) : ℝ) ≤ (t' : ℝ) := mod_cast het
        dsimp only [S]; linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ E)]
      have h_logD1 : Real.log ((D : ℝ) + 1) ≤ S := by
        have h1 : (D : ℝ) + 1 ≤ 2 * (D : ℝ) := by linarith
        have h2 : Real.log ((D : ℝ) + 1) ≤ Real.log (2 * (D : ℝ)) :=
          Real.log_le_log (by linarith) h1
        rw [Real.log_mul (by norm_num) (by linarith)] at h2
        have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
        dsimp only [S]; linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ E), Nat.cast_nonneg (α := ℝ) t']
      have h_logD_le_S : Real.log (D : ℝ) ≤ S := by
        dsimp only [S]; linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ E), Nat.cast_nonneg (α := ℝ) t']
      have hY_pos : (0 : ℝ) < (Y : ℝ) := mod_cast Nat.pos_of_ne_zero hY_ne
      have h_base_pos : (0 : ℝ) < (((D + 1) ^ (8 * d) * D : ℕ) : ℝ) := by
        have : 0 < (D + 1) ^ (8 * d) * D := Nat.mul_pos (pow_pos (by omega) _) (Int.natAbs_pos.2 (NumberField.discr_ne_zero E))
        exact_mod_cast this
      have h_log_step : Real.log (Y : ℝ) ≤
          ((e + 1 : ℕ) : ℝ) * (8 * (d : ℝ) * Real.log ((D : ℝ) + 1) + Real.log (D : ℝ)) +
            (A_L : ℝ) * S ^ B_L := by
        have h1 := Real.log_le_log hY_pos hY_le
        rw [Real.log_mul (pow_pos h_base_pos _).ne' (Real.exp_pos _).ne', Real.log_pow, Real.log_exp] at h1
        have h2 : Real.log ((((D + 1) ^ (8 * d) * D : ℕ) : ℝ)) =
            8 * (d : ℝ) * Real.log ((D : ℝ) + 1) + Real.log (D : ℝ) := by
          push_cast
          rw [Real.log_mul (by positivity) (by linarith), Real.log_pow]
          push_cast; ring
        rwa [h2] at h1
      have h_inner_le : 8 * (d : ℝ) * Real.log ((D : ℝ) + 1) + Real.log (D : ℝ) ≤ 9 * S ^ 2 := by
        have h1 : 8 * (d : ℝ) * Real.log ((D : ℝ) + 1) ≤ 8 * S * S := by
          have : 0 ≤ Real.log ((D : ℝ) + 1) := Real.log_nonneg (by linarith)
          nlinarith [Nat.cast_nonneg (α := ℝ) d]
        nlinarith
      have h_prod_le : ((e + 1 : ℕ) : ℝ) *
          (8 * (d : ℝ) * Real.log ((D : ℝ) + 1) + Real.log (D : ℝ)) ≤ 9 * S ^ 3 := by
        have h_nn : 0 ≤ 8 * (d : ℝ) * Real.log ((D : ℝ) + 1) + Real.log (D : ℝ) := by
          have : 0 ≤ Real.log ((D : ℝ) + 1) := Real.log_nonneg (by linarith)
          positivity
        calc ((e + 1 : ℕ) : ℝ) * (8 * (d : ℝ) * Real.log ((D : ℝ) + 1) + Real.log (D : ℝ))
            ≤ S * (9 * S ^ 2) := mul_le_mul he1_le_S h_inner_le h_nn (by linarith)
          _ = 9 * S ^ 3 := by ring
      have h_p1 : S ^ 3 ≤ S ^ max 3 B_L := pow_le_pow_right₀ hS_ge1 (le_max_left _ _)
      have h_p2 : S ^ B_L ≤ S ^ max 3 B_L := pow_le_pow_right₀ hS_ge1 (le_max_right _ _)
      calc Real.log (Y : ℝ)
          ≤ 9 * S ^ 3 + (A_L : ℝ) * S ^ B_L := by linarith
        _ ≤ 9 * S ^ max 3 B_L + (A_L : ℝ) * S ^ max 3 B_L := by gcongr
        _ = ((9 + A_L : ℕ) : ℝ) * S ^ max 3 B_L := by push_cast; ring
    · intro _ O _ _ ν b₀
      obtain ⟨g₁, μ, hμ, hval⟩ := hY_val 2
      have : NeZero 2 := ⟨two_ne_zero⟩
      obtain ⟨T₂, hT₂, hT₂_mem⟩ := New.OddPart.exists_finset_relPrimes hε 2 e
      set Λ₂ : ℚ := (∏ P ∈ T₂, ((1 : ℚ) - (New.OddPart.relChar ε e P : ℚ) * (Ideal.absNorm P : ℚ) ^ e)) * L
      have hΛ₂_ne : Λ₂ ≠ 0 := mul_ne_zero (New.OddPart.prod_relEuler_ne_zero hε he0 hT₂) hL0
      have hΛ₂_val : New.IsDirichletValue (fun I ↦ ((η₂ I : ℤ) : ℂ) ^ (e + 1)) (-(e : ℂ)) (Λ₂ : ℂ) := by
        have h1 := New.OddPart.isDirichletValue_pow_of_relChar hη₂ hε hT₂ hT₂_mem hL
        convert h1 using 1; dsimp only [Λ₂]; push_cast; rfl
      exact New.OddPart.exists_nsmul_eq_zero_of_localizedAnnihilation_deligneRibet
        (fun b ↦ hBS₂ b)
        (fun b n ↦ hDR.statement P s 2 b e n he0) hη₂ (fun b p ↦ (h_cc 2 hη₂ b p).1)
        (fun b p ↦ (h_cc 2 hη₂ b p).2 e he) hΛ₂_val hΛ₂_ne g₁ hμ (hval hT₂ hT₂_mem) O ν b₀
    · intro ℓ _ hℓ2 O _ _ ν b₀
      obtain ⟨g₁, μ, hμ, hval⟩ := hY_val ℓ
      have : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
      obtain ⟨η, hη⟩ := New.OddPart.exists_isRelSymbol E ℓ
      obtain ⟨T, hT, hT_mem⟩ := New.OddPart.exists_finset_relPrimes hε ℓ e
      set Λ : ℚ := (∏ P ∈ T, ((1 : ℚ) - (New.OddPart.relChar ε e P : ℚ) * (Ideal.absNorm P : ℚ) ^ e)) * L
      have hΛ_ne : Λ ≠ 0 := mul_ne_zero (New.OddPart.prod_relEuler_ne_zero hε he0 hT) hL0
      have hΛ_val : New.IsDirichletValue (fun I ↦ ((η I : ℤ) : ℂ) ^ (e + 1)) (-(e : ℂ)) (Λ : ℂ) := by
        have h1 := New.OddPart.isDirichletValue_pow_of_relChar hη hε hT hT_mem hL
        convert h1 using 1; dsimp only [Λ]; push_cast; rfl
      exact New.OddPart.exists_length_layerTwistedHoms_le_of_strongBrumerStark hℓ2 he0
        (fun b ↦ hSBS ℓ hℓ2 b) (fun b n ↦ hDR.statement P s ℓ b e n he0) hη
        (fun b p ↦ (h_cc ℓ hη b p).1) (fun b p ↦ (h_cc ℓ hη b p).2 e he)
        hΛ_val hΛ_ne g₁ hμ (hval hT hT_mem) O ν b₀
  refine ⟨fun e ↦ if he : e ∈ Finset.Ioo 0 t' then (h_ex_Y e he).choose else 1, ?_, ?_, ?_, ?_⟩
  · intro e he
    simp only [he, ↓reduceDIte]
    exact (h_ex_Y e he).choose_spec.1
  · intro e he
    simp only [he, ↓reduceDIte]
    exact (h_ex_Y e he).choose_spec.2.1
  · intro _ e he
    simp only [he, ↓reduceDIte]
    exact Filter.Eventually.of_forall fun O ↦ (h_ex_Y e he).choose_spec.2.2.1 O
  · intro ℓ _ hℓ2 e he
    simp only [he, ↓reduceDIte]
    exact Filter.Eventually.of_forall fun O ↦ (h_ex_Y e he).choose_spec.2.2.2 ℓ hℓ2 O


end
