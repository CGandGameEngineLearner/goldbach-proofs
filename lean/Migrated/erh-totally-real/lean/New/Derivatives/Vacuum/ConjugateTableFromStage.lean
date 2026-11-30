import New.Derivatives.Vacuum.VacuumFromStage

/-!
# The mean of the conjugate readings of the vacuum, from one stage

The conjugate allowance `New.Parameters.exists_intVacuum_conjugate_allowance_of_linear_mean`
(`IntegralVacuum.lean`) asks, at a stage `s`, for a number field `K_v`, a table `v_emb` on its
embeddings that bounds the conjugates of the rational readings of the vacuum of a theta model, and
a number `C_lin ≥ 0` with mean of `v_emb` at most `C_lin * g_s` and
`([k:ℚ] (C_lin + 2 Γ) + Γ) / 64 ≤ q₁`. `C_lin` may depend on the stage.

`New.Parameters.exists_linear_mean_table_of_stage_bound` supplies these four hypotheses at every
stage from some stage on, from the same data as `hasIntegralVacuum_of_stage_bound`: theta models
with primitive readings and bounded conjugate readings at one stage `s₀`. The table is
`v_emb η = A - log ‖η β‖` with `β = c₀ / a` an algebraic integer (`c₀` the bounded integral scalar of
`exists_integral_bounded_vacuum_of_hostSection`, `a` the primitive scalar of the theta model) and
`A = g_s * 2 log (L q₁) + 4 q₁ log B₀`; `C_lin = 2 log (L q₁) + 4 q₀ log B₀` grows like `log q₁`.

* `New.sum_log_norm_nonneg_of_isIntegral`: a nonzero algebraic integer has nonnegative sum of
  logarithms of its conjugates;
* `New.Parameters.exists_mean_table_of_integral_bounded`: the table at one stage from a bounded
  integral scalar.
-/

open NumberField ComplexConjugate

noncomputable section

namespace New

/-- For a nonzero algebraic integer `x` of a number field `F ⊆ ℂ`, the sum of `log ‖η x‖` over the
complex embeddings `η` of `F` is nonnegative. -/
theorem sum_log_norm_nonneg_of_isIntegral {F : IntermediateField ℚ ℂ} [NumberField F] {x : F}
    (hx : IsIntegral ℤ x) (hx0 : x ≠ 0) : 0 ≤ ∑ η : F →ₐ[ℚ] ℂ, Real.log ‖η x‖ := by
  let x₀ : 𝓞 F := ⟨x, hx⟩
  have hx₀ : x₀ ≠ 0 := fun h ↦ hx0 (congrArg (fun y : 𝓞 F ↦ (y : F)) h)
  have h_norm_ne : Algebra.norm ℤ x₀ ≠ 0 := Algebra.norm_ne_zero_iff.2 hx₀
  have h_abs : (1 : ℝ) ≤ |(Algebra.norm ℤ x₀ : ℝ)| := by
    exact_mod_cast Int.one_le_abs h_norm_ne
  have h_prod : (1 : ℝ) ≤ ∏ η : F →ₐ[ℚ] ℂ, ‖η x‖ := by
    have h1 := congrArg norm (Algebra.norm_eq_prod_embeddings ℚ ℂ x)
    rw [norm_prod] at h1
    have h_coe : Algebra.norm ℚ x = (Algebra.norm ℤ x₀ : ℚ) := (Algebra.coe_norm_int x₀).symm
    rw [← h1, h_coe]
    simpa using h_abs
  rw [← Real.log_prod (fun η _ ↦ norm_ne_zero_iff.2 ((map_ne_zero η).2 hx0))]
  exact Real.log_nonneg h_prod

namespace Parameters

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

open Complex Finset Space WeilData Fintype stdLattice

variable {P : Parameters k}

/-- **The table of conjugate readings at one stage from a bounded integral scalar.** Let `M` be a
theta model of the stage `s` with primitive readings and `c₀ ≠ 0` a scalar such that `c₀ • vacElem`
has integral readings with all conjugates at most `exp A`. Then there are a number field `K_v ⊆ ℂ`
and a table `v_emb` on its embeddings, of mean at most `A`, bounding every conjugate of every
rational reading of the vacuum of `M`. -/
theorem exists_mean_table_of_integral_bounded {s : ℕ} (M : ERH.ThetaModel P s)
    (h_prim : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      ∃ γ : Unit → P.E s, ‖ιₚ (ratShift γ M.F_vac 0)‖ = 1)
    {c₀ : ℂ} (hc₀_ne : c₀ ≠ 0)
    (hc₀_int : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (x : Unit → 𝔸f (P.E s)),
      ‖ιₚ (c₀ * (stdSpace (P.E s) Unit).vacElem (finVec x))‖ ≤ 1)
    {A : ℝ} (hc₀_arch : ∀ (σ : ℂ ≃+* ℂ) (x : Unit → 𝔸f (P.E s)),
      ‖σ (c₀ * (stdSpace (P.E s) Unit).vacElem (finVec x))‖ ≤ Real.exp A) :
    ∃ (K_v : IntermediateField ℚ ℂ) (_ : NumberField K_v) (v_emb : (K_v →ₐ[ℚ] ℂ) → ℝ),
      New.avgOverComplexEmbs K_v v_emb ≤ A ∧
      ∀ (σ : ℂ ≃+* ℂ) (γ : Unit → P.E s),
        ‖σ (ratShift γ M.F_vac 0)‖ ≤
          Real.exp (v_emb (σ.toRingHom.comp K_v.val.toRingHom).toRatAlgHom) := by
  classical
  let V₁ : Space (P.E s) Unit 1 := stdSpace (P.E s) Unit
  have h_mem : M.a • V₁.vacElem ∈ V₁.finitePart :=
    SMulMemClass.smul_mem M.a V₁.vacElem_mem_finitePart
  have h_eth : entireTheta (M.a • V₁.vacElem) = M.F_vac := by
    ext z; simp [V₁, entireTheta, ERH.ThetaModel.F_vac, mul_div_assoc]
  have h_range : Set.range (fun x : Unit → 𝔸f (P.E s) ↦ (M.a • V₁.vacElem) (finVec x)) =
      Set.range (fun γ : Unit → P.E s ↦ ratShift γ M.F_vac 0) := by
    rw [← h_eth]
    exact V₁.range_apply_finVec_eq_range_ratShift_entireTheta h_mem
  have ha_unit (p : ℕ) [Fact p.Prime] [PadicPlace p] :
      ∃ x₀ : Unit → 𝔸f (P.E s), ‖ιₚ (M.a * V₁.vacElem (finVec x₀))‖ = 1 := by
    obtain ⟨γ, hγ⟩ := h_prim p
    obtain ⟨x₀, hx₀⟩ : ∃ x₀ : Unit → 𝔸f (P.E s),
        (M.a • V₁.vacElem) (finVec x₀) = ratShift γ M.F_vac 0 := h_range.symm.subset ⟨γ, rfl⟩
    exact ⟨x₀, by rw [← V₁.smul_apply, hx₀]; exact hγ⟩
  set β : ℂ := c₀ / M.a with hβ_def
  have hβ_ne : β ≠ 0 := div_ne_zero hc₀_ne M.ha_ne
  have hβ_le : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], ‖ιₚ β‖ ≤ 1 := fun p _ _ ↦
    Space.norm_div_le_one_of_primitive_at_place (E := P.E s) M.ha_ne (ha_unit p) (hc₀_int p)
  have hβ_int : IsIntegral ℤ β := New.isIntegral_of_forall_padicPlace_norm_le_one hβ_le
  let K_v : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {β}
  have hfd : FiniteDimensional ℚ K_v :=
    IntermediateField.adjoin.finiteDimensional (hβ_int.tower_top (A := ℚ))
  let _ : NumberField K_v := { to_finiteDimensional := hfd }
  have hβ_mem : β ∈ K_v := IntermediateField.mem_adjoin_simple_self ℚ β
  let βK : K_v := ⟨β, hβ_mem⟩
  have hβK_ne : βK ≠ 0 := fun h ↦ hβ_ne (congrArg Subtype.val h)
  have hβK_int : IsIntegral ℤ βK :=
    isIntegral_algebraMap_iff.1 (show IsIntegral ℤ (algebraMap K_v ℂ βK) from hβ_int)
  refine ⟨K_v, inferInstance, fun η ↦ A - Real.log ‖η βK‖, ?_, fun σ γ ↦ ?_⟩
  · have h_sum := New.sum_log_norm_nonneg_of_isIntegral hβK_int hβK_ne
    have h_eq : (fun η : K_v →ₐ[ℚ] ℂ ↦ A - Real.log ‖η βK‖) =
        (fun _ ↦ A) + fun η : K_v →ₐ[ℚ] ℂ ↦ (-1 : ℝ) * Real.log ‖η βK‖ := by
      funext η
      simp [sub_eq_add_neg]
    rw [h_eq, New.avgOverComplexEmbs_add, New.avgOverComplexEmbs_const,
      New.avgOverComplexEmbs_const_mul]
    have h_nn : 0 ≤ New.avgOverComplexEmbs K_v fun η ↦ Real.log ‖η βK‖ :=
      div_nonneg h_sum (Nat.cast_nonneg _)
    linarith
  · obtain ⟨x, hx⟩ : ∃ x : Unit → 𝔸f (P.E s),
        (M.a • V₁.vacElem) (finVec x) = ratShift γ M.F_vac 0 := h_range.symm.subset ⟨γ, rfl⟩
    have h_val : ratShift γ M.F_vac 0 = c₀ * V₁.vacElem (finVec x) / β := by
      rw [← hx, V₁.smul_apply, hβ_def]
      field_simp [M.ha_ne]
    have hσβ : 0 < ‖σ β‖ := norm_pos_iff.2 ((map_ne_zero σ).2 hβ_ne)
    have h_eval : (σ.toRingHom.comp K_v.val.toRingHom).toRatAlgHom βK = σ β := rfl
    change _ ≤ Real.exp (A - Real.log ‖(σ.toRingHom.comp K_v.val.toRingHom).toRatAlgHom βK‖)
    rw [h_val, map_div₀, norm_div, h_eval, Real.exp_sub, Real.exp_log hσβ]
    exact div_le_div_of_nonneg_right (hc₀_arch σ x) hσβ.le

/-- **The hypotheses of the conjugate allowance, from one stage.** Let `M` be a family of theta
models with primitive readings such that at one stage `s₀` all conjugates of all rational readings
of the vacuum are bounded by `M₀`. Then from some stage on there are, at every stage `s`, a number
field `K_v`, a table `v_emb` and a number `C_lin ≥ 0` with: mean of `v_emb` at most `C_lin * g_s`;
`v_emb` bounds the conjugates of the readings of the vacuum of `M s` (up to the Gaussian shell
term); and `([k:ℚ] (C_lin + 2 Γ) + Γ) / 64 ≤ q₁ s`. These are the hypotheses `h_avg`, `h_arch`,
`h_q₁` of `exists_intVacuum_conjugate_allowance_of_linear_mean`. -/
theorem exists_linear_mean_table_of_stage_bound (M : ∀ s : ℕ, ERH.ThetaModel P s)
    (h_prim : ∀ (s p : ℕ) [Fact p.Prime] [PadicPlace p],
      ∃ γ : Unit → P.E s, ‖ιₚ (ratShift γ (M s).F_vac 0)‖ = 1)
    (s₀ : ℕ) {M₀ : ℝ}
    (h_arch : ∀ (σ : ℂ ≃+* ℂ) (γ : Unit → P.E s₀), ‖σ (ratShift γ (M s₀).F_vac 0)‖ ≤ M₀) :
    ∃ s₁ : ℕ, ∀ s : ℕ, s₁ ≤ s →
      ∃ (K_v : IntermediateField ℚ ℂ) (_ : NumberField K_v) (v_emb : (K_v →ₐ[ℚ] ℂ) → ℝ)
        (C_lin : ℝ), 0 ≤ C_lin ∧
        New.avgOverComplexEmbs K_v v_emb ≤ C_lin * (Core.numInfPlaces (P.E s) : ℝ) ∧
        (∀ (σ : ℂ ≃+* ℂ) (γ : Unit → P.E s),
          ‖σ (ratShift γ (M s).F_vac 0)‖ ≤
            Real.exp (v_emb (σ.toRingHom.comp K_v.val.toRingHom).toRatAlgHom +
              ((Core.numInfPlaces (P.E s) : ℝ) + 1 / 2) *
                Real.log (1 / (1 - Real.exp (-ERH.VacuumDescent.uniformGaussianRate P / 4))))) ∧
        ((Module.finrank ℚ k : ℝ) *
            (C_lin + 2 * Real.log (1 / (1 - Real.exp (-ERH.VacuumDescent.uniformGaussianRate P / 4)))) +
          Real.log (1 / (1 - Real.exp (-ERH.VacuumDescent.uniformGaussianRate P / 4)))) / 64 ≤
          (P.q₁ s : ℝ) := by
  classical
  obtain ⟨S, ρ, hρ, h_int, h_arch'⟩ := exists_hostSection_of_thetaModel (M s₀) h_arch
  have hb₀ : 2 * Module.finrank P.F (P.E s₀) ≠ 0 := mul_ne_zero two_ne_zero Module.finrank_pos.ne'
  set B₀ : ℝ := max (M₀ ^ Module.finrank P.F (P.E s₀)) 1 with hB₀_def
  have hB₀ : 1 ≤ B₀ := le_max_right _ _
  set L : ℕ := (NumberField.discr k).natAbs * (2 * Module.finrank P.F (P.E s₀)) with hL_def
  have hL : 0 < L :=
    Nat.pos_of_ne_zero (mul_ne_zero (Int.natAbs_ne_zero.2 (NumberField.discr_ne_zero k)) hb₀)
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := Nat.one_le_cast.2 hL
  set Γ : ℝ := Real.log (1 / (1 - Real.exp (-ERH.VacuumDescent.uniformGaussianRate P / 4)))
    with hΓ_def
  have hΓ : 0 ≤ Γ := by
    have h_rate : 0 < ERH.VacuumDescent.uniformGaussianRate P :=
      ERH.VacuumDescent.uniformGaussianRate_pos P
    have h_lt1 : Real.exp (-ERH.VacuumDescent.uniformGaussianRate P / 4) < 1 :=
      Real.exp_lt_one_iff.2 (by linarith)
    have h_pos : 0 < 1 - Real.exp (-ERH.VacuumDescent.uniformGaussianRate P / 4) := sub_pos.2 h_lt1
    exact Real.log_nonneg ((one_le_div h_pos).2 (sub_lt_self 1 (Real.exp_pos _)).le)
  set d : ℝ := (Module.finrank ℚ k : ℝ) with hd_def
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.2 Module.finrank_pos
  have hd_pos : 0 < d := lt_of_lt_of_le one_pos hd1
  have hlogB : 0 ≤ Real.log B₀ := Real.log_nonneg hB₀
  have hlogL : 0 ≤ Real.log (L : ℝ) := Real.log_nonneg hL1
  have hlogd : 0 ≤ Real.log d := Real.log_nonneg hd1
  have hq₀ : (0 : ℝ) ≤ (P.q₀ : ℝ) := Nat.cast_nonneg _
  set K₀ : ℝ := 2 * d * Real.log d + 2 * d * Real.log (L : ℝ) +
    4 * d * (P.q₀ : ℝ) * Real.log B₀ + 2 * d * Γ + Γ with hK₀_def
  obtain ⟨s₁, hs₁⟩ : ∃ s₁ : ℕ, ∀ s : ℕ, s₁ ≤ s → K₀ / 62 ≤ (P.q₁ s : ℝ) := by
    refine ⟨⌈K₀ / 62⌉₊, fun s hs ↦ ?_⟩
    have h1 : 2 ^ (s + 1) ≤ P.q₁ s :=
      Nat.le_of_dvd (NeZero.pos _) (Parameters.two_pow_dvd_q₁ (P := P) (s := s))
    have h2 : s ≤ 2 ^ (s + 1) :=
      Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ s))
    calc K₀ / 62 ≤ (⌈K₀ / 62⌉₊ : ℝ) := Nat.le_ceil _
      _ ≤ (s : ℝ) := mod_cast hs
      _ ≤ (P.q₁ s : ℝ) := mod_cast h2.trans h1
  refine ⟨s₁, fun s hs ↦ ?_⟩
  obtain ⟨c₀, hc₀_ne, hc₀_int, hc₀_arch⟩ := exists_integral_bounded_vacuum_of_hostSection S hb₀ ρ hρ
    h_int (fun σ y ↦ (h_arch' σ y).trans (le_max_left _ _)) s
  set q : ℝ := (P.q₁ s : ℝ) with hq_def
  have hq1 : (1 : ℝ) ≤ q := Nat.one_le_cast.2 (NeZero.pos (P.q₁ s))
  have hq_pos : 0 < q := lt_of_lt_of_le one_pos hq1
  set g : ℝ := (Core.numInfPlaces (P.E s) : ℝ) with hg_def
  have hg : 0 ≤ g := Nat.cast_nonneg _
  have hLq1 : 1 ≤ (L : ℝ) * q := one_le_mul_of_one_le_of_one_le hL1 hq1
  have hLq_pos : 0 < (L : ℝ) * q := lt_of_lt_of_le one_pos hLq1
  -- The bound of the conjugates of `c₀ • vacElem`, as an exponential.
  have h_cast : ((((L * P.q₁ s) ^ 2) ^ card (InfinitePlace (P.E s) × Unit) : ℕ) : ℝ) =
      (((L : ℝ) * q) ^ 2) ^ card (InfinitePlace (P.E s) × Unit) := by
    rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_mul]
  have h_card : (card (InfinitePlace (P.E s) × Unit) : ℝ) = g := by
    simp [hg_def, Core.numInfPlaces]
  set A : ℝ := g * (2 * Real.log ((L : ℝ) * q)) + (4 * q) * Real.log B₀ with hA_def
  have hA : ((((L * P.q₁ s) ^ 2) ^ card (InfinitePlace (P.E s) × Unit) : ℕ) : ℝ) *
      B₀ ^ (4 * P.q₁ s) = Real.exp A := by
    have h_left : (((L : ℝ) * q) ^ 2) ^ card (InfinitePlace (P.E s) × Unit) =
        Real.exp ((card (InfinitePlace (P.E s) × Unit) : ℝ) * (2 * Real.log ((L : ℝ) * q))) := by
      have h2 : (2 : ℝ) * Real.log ((L : ℝ) * q) = ((2 : ℕ) : ℝ) * Real.log ((L : ℝ) * q) := by
        norm_num
      rw [Real.exp_nat_mul, h2, Real.exp_nat_mul, Real.exp_log hLq_pos]
    have h_right : B₀ ^ (4 * P.q₁ s) = Real.exp (4 * q * Real.log B₀) := by
      have h4 : (4 * q : ℝ) = ((4 * P.q₁ s : ℕ) : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_ofNat]
      rw [h4, Real.exp_nat_mul, Real.exp_log (lt_of_lt_of_le one_pos hB₀)]
    rw [h_cast, hA_def, Real.exp_add, ← h_card, h_left, h_right]
  obtain ⟨K_v, hK, v_emb, h_avg, h_archv⟩ := exists_mean_table_of_integral_bounded (M s)
    (h_prim s) hc₀_ne hc₀_int (A := A) (fun σ x ↦ hA ▸ hc₀_arch σ x)
  -- `q₁ ≤ q₀ g_s`.
  have hq_le : q ≤ (P.q₀ : ℝ) * g := by
    have h1 := P.numInfPlaces_E s
    have hf : 0 < Module.finrank (abelianSubfield k) k := Module.finrank_pos
    have hφ : 0 < P.q₀.totient := Nat.totient_pos.2 (NeZero.pos P.q₀)
    have h2 : towerDeg s ≤ Core.numInfPlaces (P.E s) := by
      rw [h1]
      calc towerDeg s = 1 * (towerDeg s * 1) := by ring
        _ ≤ Module.finrank (abelianSubfield k) k * (towerDeg s * P.q₀.totient) :=
            Nat.mul_le_mul hf (Nat.mul_le_mul_left _ hφ)
    have h3 : P.q₁ s ≤ P.q₀ * Core.numInfPlaces (P.E s) := Nat.mul_le_mul_left _ h2
    rw [hq_def, hg_def]
    exact_mod_cast h3
  set C_lin : ℝ := 2 * Real.log ((L : ℝ) * q) + 4 * (P.q₀ : ℝ) * Real.log B₀ with hC_def
  have hlogLq : 0 ≤ Real.log ((L : ℝ) * q) := Real.log_nonneg hLq1
  refine ⟨K_v, hK, v_emb, C_lin, by positivity, ?_, fun σ γ ↦ ?_, ?_⟩
  · refine h_avg.trans ?_
    have h1 : 4 * q * Real.log B₀ ≤ 4 * ((P.q₀ : ℝ) * g) * Real.log B₀ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq_le (by norm_num)) hlogB
    rw [hA_def, hC_def]
    linarith
  · exact (h_archv σ γ).trans (Real.exp_le_exp.2 (le_add_of_nonneg_right
      (mul_nonneg (by positivity) hΓ)))
  · have hK₀_le : K₀ ≤ 62 * q := by
      have := hs₁ s hs
      rw [div_le_iff₀ (by norm_num)] at this
      linarith
    have h_log_mul : Real.log ((L : ℝ) * q) = Real.log (L : ℝ) + Real.log q :=
      Real.log_mul (ne_of_gt (lt_of_lt_of_le one_pos hL1)) hq_pos.ne'
    have h_log_q : d * Real.log q ≤ q + d * Real.log d := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hq_pos hd_pos)
      rw [Real.log_div hq_pos.ne' hd_pos.ne'] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 hd_pos.le
      have h3 : d * (q / d - 1) = q - d := by field_simp
      rw [h3] at h2
      linarith
    rw [div_le_iff₀ (by norm_num), hC_def, h_log_mul]
    rw [hK₀_def] at hK₀_le
    nlinarith [h_log_q, hK₀_le, hΓ, hlogB, hq₀, hd_pos]

end Parameters

end New

end
