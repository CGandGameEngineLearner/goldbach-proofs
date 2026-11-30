import New.Derivatives.Vacuum.ConjugateTableFromStage
import New.Derivatives.Vacuum.StageConjugateBound
import New.Reduction.Data.AdmissibleData

/-!
# First-map torsion/vacuum bound from primitive vacuum data (`EF-PLAN-001` Lane Conjugation)

This file derives the first-map torsion/vacuum conjugate allowance (`h_torsion` and `hM_avg`)
required by `ERH.HasOneSidedConjugateDatumAt` / `ERH.HasOneSidedConjugateDatum` directly from
`carbon-17`'s primitive vacuum producers (`P.HasIntegralVacuum`, `ERH.HasScaledHostSection P`,
`Space.exists_norm_ringHom_ratShift_le`, and primitive `torsion_readings`), with **zero**
`ERH.ThetaModel` dependency, **zero** Bost–Moret-Bailly / Faltings-height dependency, and
**zero** import cycle with `ConjugateDatum.lean` (so `ConjugateDatum.lean` can import this file
directly):

* `New.Parameters.IsVacuumScale.norm_gal_ratShift_le`: translates `IsVacuumScale.norm_gal_le`
  onto rational shifts `ratShift γ (a • entireTheta vacElem) 0`.
* `New.Parameters.exists_hostSection_of_torsion_readings` and
  `New.Parameters.exists_hostSection_of_isVacuumScale`: `ERH.ThetaModel`-free host-section
  extraction at a single stage `s₀`, yielding `ERH.hasScaledHostSection_of_hasIntegralVacuum`.
* `New.Parameters.exists_mean_table_of_primitive_and_integral_bounded`: `ERH.ThetaModel`-free
  algebraic-integer log-mean table `v_emb η = A - log ‖η β‖` for any primitive scalar `a ≠ 0`.
* `New.Parameters.exists_linear_mean_table_of_scaledHostSection`: constructs the eventual-stage
  linear-mean conjugate table `(K_v, v_emb, C_lin)` from `ERH.HasScaledHostSection P` and any
  primitive stage scalars `(a, ha_ne, h_prim)`.
* `New.Parameters.exists_linear_mean_table_of_primitive_torsionReadings`: eliminates the
  archimedean stage bound completely via `Space.exists_norm_ringHom_ratShift_le` at stage `0`.
* `New.Parameters.exists_linear_mean_table_of_hasIntegralVacuum`: self-bootstraps
  `h_vac : P.HasIntegralVacuum` from stage `0`'s `exp (C q₁(0)²)` cap down to the eventual
  linear-in-`g_s` (`O(g_s log q₁)`) conjugate table directly for `P.vacuumScale s`.
* `ERH.FirstMapVacuumBound.exists_firstMap_allowance_of_hasIntegralVacuum`: full arbitrary-rank
  first-map operator bound `‖Λ (W.ϱ (finVec x) (W.ω (1, g) (P.intVacuum W))) y‖ ≤ exp (M_emb (σ|_K') |m|)`
  for EVERY profile `s₀`, EVERY stage `s ≥ s₁`, directly from `h_vac : P.HasIntegralVacuum`.
* `ERH.FirstMapVacuumBound.exists_firstMap_torsionBound_of_hasIntegralVacuum` and unconditional
  `ERH.FirstMapVacuumBound.exists_firstMap_torsionBound`: supplies the exact `(s₁, K_v, M_emb)`
  matching `ERH.ConjugateDatum.hasOneSidedConjugateDatumAt_of_rawShimura` and
  `ERH.ConjugateDatum.hasOneSidedConjugateDatumAt_of_oneTarget` with **zero** `ERH.ThetaModel`,
  **zero** `h_prim`, and **zero** `h_arch` hypotheses (decoupling `h_conj` completely from `TM`
  and `h_prim` for every `S : P.SourceProfile`).

Next consumer: `ERH.ConjugateDatum` (`ConjugateDatum.lean`, `carbon-5`),
`ERH.main_of_thetaModel_cubicalSections` (`EndpointInputs.lean`, `carbon-7`), and
`ERH.MarkedCotangent` (`MarkedCotangentHeight.lean`, `carbon-21`).
-/

open NumberField ComplexConjugate

noncomputable section

namespace New.Parameters

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

open Complex Finset Space WeilData ThetaTori Fintype stdLattice

/-- Every rational shift reading of an `IsVacuumScale` scalar satisfies the uniform stage conjugate
bound `exp (P.vacuumBoundConst * (P.q₁ s) ^ 2)`. -/
theorem IsVacuumScale.norm_gal_ratShift_le {P : Parameters k} {s : ℕ} {a : ℂ}
    (ha : P.IsVacuumScale s a) (σ : ℂ ≃+* ℂ) (γ : Unit → P.E s) :
    ‖σ (ratShift γ (a • (stdSpace (P.E s) Unit).entireTheta
      (stdSpace (P.E s) Unit).vacElem) 0)‖ ≤
      Real.exp (P.vacuumBoundConst * (P.q₁ s : ℝ) ^ 2) := by
  let V₁ : Space (P.E s) Unit 1 := stdSpace (P.E s) Unit
  have h_mem : a • V₁.vacElem ∈ V₁.finitePart :=
    SMulMemClass.smul_mem a V₁.vacElem_mem_finitePart
  have h_eth : entireTheta (a • V₁.vacElem) = a • V₁.entireTheta V₁.vacElem := by
    ext z; simp [V₁, entireTheta, mul_div_assoc]
  have h_range : Set.range (fun x : Unit → 𝔸f (P.E s) ↦ (a • V₁.vacElem) (finVec x)) =
      Set.range (fun γ : Unit → P.E s ↦ ratShift γ (a • V₁.entireTheta V₁.vacElem) 0) := by
    rw [← h_eth]
    exact V₁.range_apply_finVec_eq_range_ratShift_entireTheta h_mem
  obtain ⟨x, hx⟩ : ∃ x : Unit → 𝔸f (P.E s),
      (a • V₁.vacElem) (finVec x) = ratShift γ (a • V₁.entireTheta V₁.vacElem) 0 :=
    h_range.symm.subset ⟨γ, rfl⟩
  rw [← hx, V₁.smul_apply]
  exact ha.norm_gal_le σ x

/-- **`ERH.ThetaModel`-free host section at a single stage `s₀`:**
any nonzero rank-one vacuum scalar `a` at stage `s₀` whose rational shift readings are `p`-integral
at every prime and have all `Aut(ℂ)`-conjugates bounded by `M₀` yields a host theta section
`S : ERH.HostSection P (2 * [P.E s₀ : P.F])` and `ρ ≠ 0` with `p`-integral readings and conjugate
bound `M₀ ^ [P.E s₀ : P.F]`. -/
theorem exists_hostSection_of_torsion_readings {P : Parameters k} {s₀ : ℕ} {a : ℂ} (ha_ne : a ≠ 0)
    (h_tor : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (γ : Unit → P.E s₀),
      ‖ιₚ (ratShift γ (a • (stdSpace (P.E s₀) Unit).entireTheta
        (stdSpace (P.E s₀) Unit).vacElem) 0)‖ ≤ 1)
    {M₀ : ℝ}
    (h_arch : ∀ (σ : ℂ ≃+* ℂ) (γ : Unit → P.E s₀),
      ‖σ (ratShift γ (a • (stdSpace (P.E s₀) Unit).entireTheta
        (stdSpace (P.E s₀) Unit).vacElem) 0)‖ ≤ M₀) :
    ∃ (S : ERH.HostSection P (2 * Module.finrank P.F (P.E s₀))) (ρ : ℂ), ρ ≠ 0 ∧
      (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (y : P.F),
        ‖ιₚ (ρ * (fockForm (InfinitePlace k)).thetaShift (P.hostImage y) S.Θ 0)‖ ≤ 1) ∧
      ∀ (σ : ℂ ≃+* ℂ) (y : P.F),
        ‖σ (ρ * (fockForm (InfinitePlace k)).thetaShift (P.hostImage y) S.Θ 0)‖ ≤
          M₀ ^ Module.finrank P.F (P.E s₀) := by
  let F_a : (InfinitePlace (P.E s₀) × Unit → ℂ) → ℂ :=
    a • (stdSpace (P.E s₀) Unit).entireTheta (stdSpace (P.E s₀) Unit).vacElem
  have hθ : IsThetaFunction (idealLattice (P.E s₀) Unit) F_a :=
    (stdSpace (P.E s₀) Unit).isThetaFunction_iff.2 ⟨a, rfl⟩
  obtain ⟨t, ht, hρ⟩ := ERH.VacuumDescent.exists_twoTorsion_smul_vacElem_ne_zero
    (E := P.E s₀) (n := Unit) ha_ne
  change ratShift t F_a 0 ≠ 0 at hρ
  set G : (InfinitePlace (P.E s₀) × Unit → ℂ) → ℂ := ratShift t F_a with hG_def
  have hG : Differentiable ℂ G := differentiable_thetaShift _ _ hθ.differentiable
  have h_shift : ∀ x : 𝓞 P.F,
      signedShift (fun _ : Unit ↦ algebraMap P.F (P.E s₀) (((2 : ℕ) : P.F) * (x : P.F))) G = G := by
    intro x
    have hγ₀ : (fun _ : Unit ↦ algebraMap P.F (P.E s₀) (x : P.F)) ∈ idealLattice (P.E s₀) Unit := by
      rw [mem_idealLattice, mem_stdLattice]
      intro _
      have h_int : IsIntegral ℤ (algebraMap P.F (P.E s₀) (x : P.F)) :=
        x.isIntegral_coe.algebraMap
      exact finiteImage_coe_mem (⟨_, h_int⟩ : 𝓞 (P.E s₀))
    have h_eq : (fun _ : Unit ↦ algebraMap P.F (P.E s₀) (((2 : ℕ) : P.F) * (x : P.F))) =
        (2 : P.E s₀) • fun _ : Unit ↦ algebraMap P.F (P.E s₀) (x : P.F) := by
      funext _
      simp only [Pi.smul_apply, smul_eq_mul, map_mul, Nat.cast_ofNat, map_ofNat]
    rw [h_eq]
    exact signedShift_two_smul_ratShift hθ ht hγ₀
  refine ⟨ERH.HostSection.ofStage G hG hρ 2 h_shift, G 0 ^ Module.finrank P.F (P.E s₀),
    pow_ne_zero _ hρ, ?_, ?_⟩
  all_goals
    have h_val (y : P.F) : ∃ (ζ : ℂ) (γ : Unit → P.E s₀), IsOfFinOrder ζ ∧
        G 0 ^ Module.finrank P.F (P.E s₀) *
          (fockForm (InfinitePlace k)).thetaShift (P.hostImage y)
            (ERH.HostSection.ofStage G hG hρ 2 h_shift).Θ 0 =
        (ζ * ratShift γ F_a 0) ^ Module.finrank P.F (P.E s₀) := by
      set γ : Unit → P.E s₀ :=
        fun _ ↦ algebraMap P.F (P.E s₀) (y / (Module.finrank P.F (P.E s₀) : P.F))
      refine ⟨exp (Real.pi * I * ratRiemannForm γ t), γ + t, ?_, ?_⟩
      · rw [exp_ratRiemannForm]
        exact isOfFinOrder_ψf _
      · rw [ERH.HostSection.thetaShift_ofStage_zero, div_pow,
          mul_div_cancel₀ _ (pow_ne_zero _ hρ), hG_def, ratShift_ratShift]
        rfl
  · intro p _ _ y
    obtain ⟨ζ, γ, hζ, h⟩ := h_val y
    have h1 : ‖ιₚ ζ‖ = 1 := ((ιₚ : ℂ →* ℂ_[p]).isOfFinOrder hζ).norm_eq_one
    rw [h, map_pow, norm_pow, map_mul, norm_mul, h1, one_mul]
    exact pow_le_one₀ (norm_nonneg _) (h_tor p γ)
  · intro σ y
    obtain ⟨ζ, γ, hζ, h⟩ := h_val y
    have h1 : ‖σ ζ‖ = 1 := ((σ : ℂ →* ℂ).isOfFinOrder hζ).norm_eq_one
    rw [h, map_pow, norm_pow, map_mul, norm_mul, h1, one_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) (h_arch σ γ) _

/-- Any single-stage `P.IsVacuumScale s₀ a` yields a bounded `p`-integral host section. -/
theorem exists_hostSection_of_isVacuumScale {P : Parameters k} {s₀ : ℕ} {a : ℂ}
    (ha : P.IsVacuumScale s₀ a) :
    ∃ (S : ERH.HostSection P (2 * Module.finrank P.F (P.E s₀))) (ρ : ℂ), ρ ≠ 0 ∧
      (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (y : P.F),
        ‖ιₚ (ρ * (fockForm (InfinitePlace k)).thetaShift (P.hostImage y) S.Θ 0)‖ ≤ 1) ∧
      ∀ (σ : ℂ ≃+* ℂ) (y : P.F),
        ‖σ (ρ * (fockForm (InfinitePlace k)).thetaShift (P.hostImage y) S.Θ 0)‖ ≤
          (Real.exp (P.vacuumBoundConst * (P.q₁ s₀ : ℝ) ^ 2)) ^ Module.finrank P.F (P.E s₀) :=
  exists_hostSection_of_torsion_readings ha.ne_zero ha.torsion_readings ha.norm_gal_ratShift_le

/-- `P.HasIntegralVacuum` directly supplies `ERH.HasScaledHostSection P` via stage `0`. -/
theorem _root_.ERH.hasScaledHostSection_of_hasIntegralVacuum {P : Parameters k}
    (h_vac : P.HasIntegralVacuum) :
    ERH.HasScaledHostSection P := by
  obtain ⟨S, ρ, hρ, h_int, h_arch⟩ :=
    exists_hostSection_of_isVacuumScale (P.isVacuumScale_vacuumScale h_vac 0)
  exact ⟨2 * Module.finrank P.F (P.E 0), S, ρ, _,
    mul_ne_zero two_ne_zero Module.finrank_pos.ne', hρ, h_int, h_arch⟩

/-- **`ERH.ThetaModel`-free conjugate-reading mean table at a single stage `s`:**
given any nonzero primitive scalar `a` at stage `s` and an integral bounded scalar `c₀ ≠ 0` with
conjugate bound `exp A`, produces a number field `K_v ⊆ ℂ` and table `v_emb` of mean at most `A`
bounding every conjugate of every rational shift reading of `a • entireTheta vacElem`. -/
theorem exists_mean_table_of_primitive_and_integral_bounded {P : Parameters k} {s : ℕ}
    {a : ℂ} (ha_ne : a ≠ 0)
    (h_prim : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      ∃ γ : Unit → P.E s,
        ‖ιₚ (ratShift γ (a • (stdSpace (P.E s) Unit).entireTheta
          (stdSpace (P.E s) Unit).vacElem) 0)‖ = 1)
    {c₀ : ℂ} (hc₀_ne : c₀ ≠ 0)
    (hc₀_int : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (x : Unit → 𝔸f (P.E s)),
      ‖ιₚ (c₀ * (stdSpace (P.E s) Unit).vacElem (finVec x))‖ ≤ 1)
    {A : ℝ} (hc₀_arch : ∀ (σ : ℂ ≃+* ℂ) (x : Unit → 𝔸f (P.E s)),
      ‖σ (c₀ * (stdSpace (P.E s) Unit).vacElem (finVec x))‖ ≤ Real.exp A) :
    ∃ (K_v : IntermediateField ℚ ℂ) (_ : NumberField K_v) (v_emb : (K_v →ₐ[ℚ] ℂ) → ℝ),
      New.avgOverComplexEmbs K_v v_emb ≤ A ∧
      ∀ (σ : ℂ ≃+* ℂ) (γ : Unit → P.E s),
        ‖σ (ratShift γ (a • (stdSpace (P.E s) Unit).entireTheta
          (stdSpace (P.E s) Unit).vacElem) 0)‖ ≤
          Real.exp (v_emb (σ.toRingHom.comp K_v.val.toRingHom).toRatAlgHom) := by
  classical
  let V₁ : Space (P.E s) Unit 1 := stdSpace (P.E s) Unit
  let F_a : (InfinitePlace (P.E s) × Unit → ℂ) → ℂ := a • V₁.entireTheta V₁.vacElem
  have h_mem : a • V₁.vacElem ∈ V₁.finitePart :=
    SMulMemClass.smul_mem a V₁.vacElem_mem_finitePart
  have h_eth : entireTheta (a • V₁.vacElem) = F_a := by
    ext z; simp [V₁, F_a, entireTheta, mul_div_assoc]
  have h_range : Set.range (fun x : Unit → 𝔸f (P.E s) ↦ (a • V₁.vacElem) (finVec x)) =
      Set.range (fun γ : Unit → P.E s ↦ ratShift γ F_a 0) := by
    rw [← h_eth]
    exact V₁.range_apply_finVec_eq_range_ratShift_entireTheta h_mem
  have ha_unit (p : ℕ) [Fact p.Prime] [PadicPlace p] :
      ∃ x₀ : Unit → 𝔸f (P.E s), ‖ιₚ (a * V₁.vacElem (finVec x₀))‖ = 1 := by
    obtain ⟨γ, hγ⟩ := h_prim p
    obtain ⟨x₀, hx₀⟩ : ∃ x₀ : Unit → 𝔸f (P.E s),
        (a • V₁.vacElem) (finVec x₀) = ratShift γ F_a 0 := h_range.symm.subset ⟨γ, rfl⟩
    exact ⟨x₀, by rw [← V₁.smul_apply, hx₀]; exact hγ⟩
  set β : ℂ := c₀ / a with hβ_def
  have hβ_ne : β ≠ 0 := div_ne_zero hc₀_ne ha_ne
  have hβ_le : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], ‖ιₚ β‖ ≤ 1 := fun p _ _ ↦
    Space.norm_div_le_one_of_primitive_at_place (E := P.E s) ha_ne (ha_unit p) (hc₀_int p)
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
        (a • V₁.vacElem) (finVec x) = ratShift γ F_a 0 := h_range.symm.subset ⟨γ, rfl⟩
    have h_val : ratShift γ F_a 0 = c₀ * V₁.vacElem (finVec x) / β := by
      rw [← hx, V₁.smul_apply, hβ_def]
      field_simp [ha_ne]
    have hσβ : 0 < ‖σ β‖ := norm_pos_iff.2 ((map_ne_zero σ).2 hβ_ne)
    have h_eval : (σ.toRingHom.comp K_v.val.toRingHom).toRatAlgHom βK = σ β := rfl
    change _ ≤ Real.exp (A - Real.log ‖(σ.toRingHom.comp K_v.val.toRingHom).toRatAlgHom βK‖)
    rw [h_val, map_div₀, norm_div, h_eval, Real.exp_sub, Real.exp_log hσβ]
    exact div_le_div_of_nonneg_right (hc₀_arch σ x) hσβ.le

/-- **Eventual linear-mean conjugate table from `ERH.HasScaledHostSection P` and ANY primitive
stage scalars `(a, ha_ne, h_prim)` (ZERO `ERH.ThetaModel`):**
applies the Lagrange 4-square relative tight frame (`exists_integral_bounded_vacuum_of_hostSection`)
and algebraic-integer log-mean positivity (`exists_mean_table_of_primitive_and_integral_bounded`)
to produce `(K_v, v_emb, C_lin ≥ 0)` meeting the conservative allowance threshold from some stage
`s₁` on. -/
theorem exists_linear_mean_table_of_scaledHostSection {P : Parameters k}
    (h_host : ERH.HasScaledHostSection P)
    (a : ℕ → ℂ) (ha_ne : ∀ s : ℕ, a s ≠ 0)
    (h_prim : ∀ (s p : ℕ) [Fact p.Prime] [PadicPlace p],
      ∃ γ : Unit → P.E s,
        ‖ιₚ (ratShift γ (a s • (stdSpace (P.E s) Unit).entireTheta
          (stdSpace (P.E s) Unit).vacElem) 0)‖ = 1) :
    ∃ s₁ : ℕ, ∀ s : ℕ, s₁ ≤ s →
      ∃ (K_v : IntermediateField ℚ ℂ) (_ : NumberField K_v) (v_emb : (K_v →ₐ[ℚ] ℂ) → ℝ)
        (C_lin : ℝ), 0 ≤ C_lin ∧
        New.avgOverComplexEmbs K_v v_emb ≤ C_lin * (Core.numInfPlaces (P.E s) : ℝ) ∧
        (∀ (σ : ℂ ≃+* ℂ) (γ : Unit → P.E s),
          ‖σ (ratShift γ (a s • (stdSpace (P.E s) Unit).entireTheta
            (stdSpace (P.E s) Unit).vacElem) 0)‖ ≤
            Real.exp (v_emb (σ.toRingHom.comp K_v.val.toRingHom).toRatAlgHom +
              ((Core.numInfPlaces (P.E s) : ℝ) + 1 / 2) *
                Real.log (1 / (1 - Real.exp (-ERH.VacuumDescent.uniformGaussianRate P / 4))))) ∧
        ((Module.finrank ℚ k : ℝ) *
            (C_lin + 2 * Real.log (1 / (1 - Real.exp (-ERH.VacuumDescent.uniformGaussianRate P / 4)))) +
          Real.log (1 / (1 - Real.exp (-ERH.VacuumDescent.uniformGaussianRate P / 4)))) / 64 ≤
          (P.q₁ s : ℝ) := by
  classical
  obtain ⟨b₀, S, ρ, M_host, hb₀, hρ, h_int, h_arch'⟩ := h_host
  set B₀ : ℝ := max M_host 1 with hB₀_def
  have hB₀ : 1 ≤ B₀ := le_max_right _ _
  set L : ℕ := (NumberField.discr k).natAbs * b₀ with hL_def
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
  obtain ⟨K_v, hK, v_emb, h_avg, h_archv⟩ :=
    exists_mean_table_of_primitive_and_integral_bounded (ha_ne s) (h_prim s) hc₀_ne hc₀_int
      (A := A) (fun σ x ↦ hA ▸ hc₀_arch σ x)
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

/-- **Eventual linear-mean conjugate table from primitive `torsion_readings` alone**
(ZERO `ERH.ThetaModel`, ZERO archimedean stage bound — discharges the stage-`0` bound
unconditionally via `isIntegral_of_forall_padicPlace_norm_le_one` +
`Space.exists_norm_ringHom_ratShift_le`). -/
theorem exists_linear_mean_table_of_primitive_torsionReadings {P : Parameters k}
    (a : ℕ → ℂ) (ha_ne : ∀ s : ℕ, a s ≠ 0)
    (h_tor : ∀ (s p : ℕ) [Fact p.Prime] [PadicPlace p] (γ : Unit → P.E s),
      ‖ιₚ (ratShift γ (a s • (stdSpace (P.E s) Unit).entireTheta
        (stdSpace (P.E s) Unit).vacElem) 0)‖ ≤ 1)
    (h_prim : ∀ (s p : ℕ) [Fact p.Prime] [PadicPlace p],
      ∃ γ : Unit → P.E s,
        ‖ιₚ (ratShift γ (a s • (stdSpace (P.E s) Unit).entireTheta
          (stdSpace (P.E s) Unit).vacElem) 0)‖ = 1) :
    ∃ s₁ : ℕ, ∀ s : ℕ, s₁ ≤ s →
      ∃ (K_v : IntermediateField ℚ ℂ) (_ : NumberField K_v) (v_emb : (K_v →ₐ[ℚ] ℂ) → ℝ)
        (C_lin : ℝ), 0 ≤ C_lin ∧
        New.avgOverComplexEmbs K_v v_emb ≤ C_lin * (Core.numInfPlaces (P.E s) : ℝ) ∧
        (∀ (σ : ℂ ≃+* ℂ) (γ : Unit → P.E s),
          ‖σ (ratShift γ (a s • (stdSpace (P.E s) Unit).entireTheta
            (stdSpace (P.E s) Unit).vacElem) 0)‖ ≤
            Real.exp (v_emb (σ.toRingHom.comp K_v.val.toRingHom).toRatAlgHom +
              ((Core.numInfPlaces (P.E s) : ℝ) + 1 / 2) *
                Real.log (1 / (1 - Real.exp (-ERH.VacuumDescent.uniformGaussianRate P / 4))))) ∧
        ((Module.finrank ℚ k : ℝ) *
            (C_lin + 2 * Real.log (1 / (1 - Real.exp (-ERH.VacuumDescent.uniformGaussianRate P / 4)))) +
          Real.log (1 / (1 - Real.exp (-ERH.VacuumDescent.uniformGaussianRate P / 4)))) / 64 ≤
          (P.q₁ s : ℝ) := by
  obtain ⟨M₀, hM₀⟩ := (stdSpace (P.E 0) Unit).exists_norm_ringHom_ratShift_le (a 0)
    (fun γ ↦ ((New.isIntegral_of_forall_padicPlace_norm_le_one (fun p _ _ ↦ h_tor 0 p γ)).tower_top
      (A := ℚ)).isAlgebraic)
  obtain ⟨S, ρ, hρ, h_int, h_arch⟩ :=
    exists_hostSection_of_torsion_readings (ha_ne 0) (h_tor 0) (fun σ γ ↦ hM₀ (σ : ℂ →+* ℂ) γ)
  have h_host : ERH.HasScaledHostSection P :=
    ⟨2 * Module.finrank P.F (P.E 0), S, ρ, _,
      mul_ne_zero two_ne_zero Module.finrank_pos.ne', hρ, h_int, h_arch⟩
  exact exists_linear_mean_table_of_scaledHostSection h_host a ha_ne h_prim

/-- **Self-bootstrapping linear-mean conjugate table directly from `h_vac : P.HasIntegralVacuum`:**
extracts a host section from `P.vacuumScale 0` (whose conjugates are capped by the stage-`0`
constant `exp (P.vacuumBoundConst * q₁(0)²)`), lifts it along the tower via the Lagrange 4-square
relative tight frame, and divides by the primitive `P.vacuumScale s` at each stage `s ≥ s₁` to
obtain the linear-in-`g_s` (`O(g_s log q₁)`) conjugate table directly for `P.vacuumScale s`
(ZERO `ERH.ThetaModel`, ZERO `h_prim`, ZERO `M.a → P.vacuumScale s` unit transfer). -/
theorem exists_linear_mean_table_of_hasIntegralVacuum {P : Parameters k}
    (h_vac : P.HasIntegralVacuum) :
    ∃ s₁ : ℕ, ∀ s : ℕ, s₁ ≤ s →
      ∃ (K_v : IntermediateField ℚ ℂ) (_ : NumberField K_v) (v_emb : (K_v →ₐ[ℚ] ℂ) → ℝ)
        (C_lin : ℝ), 0 ≤ C_lin ∧
        New.avgOverComplexEmbs K_v v_emb ≤ C_lin * (Core.numInfPlaces (P.E s) : ℝ) ∧
        (∀ (σ : ℂ ≃+* ℂ) (γ : Unit → P.E s),
          ‖σ (ratShift γ (P.vacuumScale s • (stdSpace (P.E s) Unit).entireTheta
            (stdSpace (P.E s) Unit).vacElem) 0)‖ ≤
            Real.exp (v_emb (σ.toRingHom.comp K_v.val.toRingHom).toRatAlgHom +
              ((Core.numInfPlaces (P.E s) : ℝ) + 1 / 2) *
                Real.log (1 / (1 - Real.exp (-ERH.VacuumDescent.uniformGaussianRate P / 4))))) ∧
        ((Module.finrank ℚ k : ℝ) *
            (C_lin + 2 * Real.log (1 / (1 - Real.exp (-ERH.VacuumDescent.uniformGaussianRate P / 4)))) +
          Real.log (1 / (1 - Real.exp (-ERH.VacuumDescent.uniformGaussianRate P / 4)))) / 64 ≤
          (P.q₁ s : ℝ) :=
  exists_linear_mean_table_of_scaledHostSection
    (ERH.hasScaledHostSection_of_hasIntegralVacuum h_vac)
    P.vacuumScale
    (fun s ↦ (P.isVacuumScale_vacuumScale h_vac s).ne_zero)
    (fun s p _ _ ↦ (P.isVacuumScale_vacuumScale h_vac s).unit_reading p)

end New.Parameters

namespace ERH.FirstMapVacuumBound

open Complex NumberField New New.Space New.WeilData Fintype

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-- Conservative vacuum allowance table for `v_tot : (F →ₐ[ℚ] ℂ) → ℝ` at stage `s`, matching
`ERH.ConjugateDatum.conservativeVacuumTable` identically. -/
def vacuumTable (P : Parameters k) (s : ℕ) {F : IntermediateField ℚ ℂ}
    (v_tot : (F →ₐ[ℚ] ℂ) → ℝ) (emb : F →ₐ[ℚ] ℂ) (C : ℕ) : ℝ :=
  (C : ℝ) * v_tot emb +
    (2 * (Core.numInfPlaces (P.E s) : ℝ) * (C : ℝ) + (C : ℝ) / 2 + 1 / 2) *
      Real.log (1 / (1 - Real.exp (-ERH.VacuumDescent.uniformGaussianRate P / 4)))

/-- `64 ≤ P.constantBound` unconditionally for every totally real `k`. -/
lemma sixty_four_le_constantBound (P : Parameters k) : (64 : ℝ) ≤ P.constantBound := by
  have hd : (64 : ℝ) < P.d := mod_cast P.sixty_four_lt_d
  have h_sum : 0 ≤ ∑ w ∈ primitiveRoots P.q₀ ℂ,
      |Real.log ‖(Polynomial.cyclotomic P.q₀ ℂ).derivative.eval w‖| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  linarith [P.baseAndCyclotomic_le_constantBound, P.q₀.cast_nonneg (α := ℝ),
    (Module.finrank ℚ k).cast_nonneg (α := ℝ), (NumberField.discr k).natAbs.cast_nonneg (α := ℝ),
    (minkowskiNormBound k).cast_nonneg (α := ℝ), gainScalarConst_nonneg k]

/-- Mean bound for `vacuumTable` at all ranks `C : ℕ` (including `C = 0`). -/
theorem avgOverComplexEmbs_vacuumTable_le_allowance (P : Parameters k) (s : ℕ)
    {F : IntermediateField ℚ ℂ} [NumberField F] {v_tot : (F →ₐ[ℚ] ℂ) → ℝ}
    {C_lin : ℝ} (hClin_nn : 0 ≤ C_lin)
    (hv_avg : avgOverComplexEmbs F v_tot ≤ C_lin * (Core.numInfPlaces (P.E s) : ℝ))
    (h_stage :
      let Γ_u : ℝ := Real.log (1 / (1 - Real.exp (-ERH.VacuumDescent.uniformGaussianRate P / 4)))
      ((Module.finrank ℚ k : ℝ) * (C_lin + 2 * Γ_u) + Γ_u) / 64 ≤ (P.q₁ s : ℝ))
    (C : ℕ) :
    avgOverComplexEmbs F (fun emb ↦ vacuumTable P s v_tot emb C) ≤
      P.constantBound * (P.q₁ s * C + 1) ^ 2 := by
  rcases Nat.eq_zero_or_pos C with rfl | hC
  · have h_fun : (fun emb : F →ₐ[ℚ] ℂ ↦ vacuumTable P s v_tot emb 0) =
        fun _ ↦ (1 / 2 : ℝ) *
          Real.log (1 / (1 - Real.exp (-ERH.VacuumDescent.uniformGaussianRate P / 4))) := by
      ext emb; simp [vacuumTable]
    rw [h_fun, New.avgOverComplexEmbs_const]
    have hΓ_le := P.gaussianConst_le_constantBound
    have hΓ_nn : 0 ≤ Real.log (1 / (1 - Real.exp (-ERH.VacuumDescent.uniformGaussianRate P / 4))) := by
      have hsub : 0 < 1 - Real.exp (-ERH.VacuumDescent.uniformGaussianRate P / 4) :=
        sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith [ERH.VacuumDescent.uniformGaussianRate_pos P]))
      exact Real.log_nonneg ((one_le_div hsub).2 (sub_lt_self 1 (Real.exp_pos _)).le)
    simp only [Nat.cast_zero, mul_zero, zero_add, one_pow, mul_one]
    linarith
  · exact (ERH.VacuumDescent.avgOverComplexEmbs_conservative_vacuum_le_allowance P s F v_tot
      hClin_nn hv_avg C hC).2 (sixty_four_le_constantBound P) h_stage

/-- **Full arbitrary-rank first-map vacuum allowance directly from `h_vac : P.HasIntegralVacuum`:**
for every stage `s ≥ s₁`, supplies a finite Galois field `K'` and table `M_emb` meeting
`avg M_emb C ≤ P.constantBound * (P.q₁ s * C + 1) ^ 2` for every `C : ℕ`, AND the literal
first-map operator bound `‖Λ (W.ϱ (finVec x) (W.ω (1, g) (P.intVacuum W))) y‖ ≤ exp (M_emb (σ|_K') |m|)`
for every profile `s₀`, every rank `m`, and every first-map jet conjugation `Λ`. -/
theorem exists_firstMap_allowance_of_hasIntegralVacuum {P : Parameters k}
    (h_vac : P.HasIntegralVacuum) :
    ∃ s₁ : ℕ, ∀ s : ℕ, s₁ ≤ s →
      ∃ (K' : IntermediateField ℚ ℂ) (_ : NumberField K') (_ : IsGalois ℚ K')
        (M_emb : (K' →ₐ[ℚ] ℂ) → ℕ → ℝ),
        (∀ C : ℕ, avgOverComplexEmbs K' (fun η ↦ M_emb η C) ≤
          P.constantBound * ((P.q₁ s : ℝ) * (C : ℝ) + 1) ^ 2) ∧
        ∀ (σ : ℂ ≃+* ℂ)
          {E' : Type} [Field E'] [CMType E'] [WeilData E']
          (φE : P.E s ≃+* E') {σ₁ : ℂ ≃+* ℂ}
          (_ : ∀ z : ℂ, ‖σ z‖ = ‖σ₁ z‖)
          (e : P.Φ s ≃ InfinitePlace E')
          (b : (Ô E')ˣ)
          {a_rate : ℝ} (_ : ERH.VacuumDescent.uniformGaussianRate P ≤ a_rate)
          (_ : ∀ w : InfinitePlace E', a_rate ≤ Real.pi * (Φ w (WeilData.j : E')).im)
          {m : Type} [Fintype m] [DecidableEq m] {ε : m → ℤˣ}
          (W : Space (P.E s) m ε) [W.IsStd] (W' : Space E' m ε) [W'.IsStd]
          {s₀ : P.Φ s → ℂ} {t : InfinitePlace E' → ℂ}
          {Λ : 𝒮 W →ₛₗ[(σ₁ : ℂ →+* ℂ)] 𝒮 W'}
          (_ : W.IsJetConjugationToPi W' (σ₁ : ℂ →+* ℂ) e s₀ t
            ((AddMonoidHom.mulLeft b.val.val).comp (adeleMap φE.toRingHom).toAddMonoidHom) Λ)
          (x : m → 𝔸f (P.E s)) (g : Gf (P.E s) m) (y : m → 𝔸 E'),
          ‖Λ (W.ϱ (finVec x) (W.ω (1, g) (P.intVacuum W))) y‖ ≤
            Real.exp (M_emb (σ.toRingHom.comp K'.val.toRingHom).toRatAlgHom (card m)) := by
  obtain ⟨s₁, hs₁⟩ := Parameters.exists_linear_mean_table_of_hasIntegralVacuum h_vac
  refine ⟨s₁, fun s hs ↦ ?_⟩
  obtain ⟨K_v, hKv, v_emb, C_lin, hC_nn, hv_avg, hv_arch, h_q₁⟩ := hs₁ s hs
  have hs_vac := P.isVacuumScale_vacuumScale h_vac s
  obtain ⟨K', hK', hGal, M_emb, -, hM_avg, h_op⟩ :=
    Parameters.exists_intVacuum_conjugate_allowance_of_torsion_bound h_vac hs_vac.ne_zero
      hs_vac.torsion_readings hs_vac.unit_reading K_v v_emb hC_nn hv_avg hv_arch h_q₁
  exact ⟨K', hK', hGal, M_emb, hM_avg (sixty_four_le_constantBound P), h_op⟩

/-- **First-map torsion bound directly from `h_vac : P.HasIntegralVacuum`:**
for every stage `s ≥ s₁`, supplies `(K_v, M_emb)` meeting `hM_avg` for all `C : ℕ` together with
the exact rank-`C` torsion bound on `P.vacuumScale s • entireTheta vacElem` consumed by
`ERH.ConjugateDatum.hasOneSidedConjugateDatumAt_of_rawShimura` and
`ERH.ConjugateDatum.hasOneSidedConjugateDatumAt_of_oneTarget`. -/
theorem exists_firstMap_torsionBound_of_hasIntegralVacuum {P : Parameters k}
    (h_vac : P.HasIntegralVacuum) :
    ∃ s₁ : ℕ, ∀ s : ℕ, s₁ ≤ s →
      ∃ (K_v : IntermediateField ℚ ℂ) (_ : NumberField K_v)
        (M_emb : (K_v →ₐ[ℚ] ℂ) → ℕ → ℝ),
        (∀ C : ℕ, avgOverComplexEmbs K_v (fun emb ↦ M_emb emb C) ≤
          P.constantBound * (P.q₁ s * C + 1) ^ 2) ∧
        (∀ σ : ℂ ≃+* ℂ, ∃ M₁ : ℝ, 0 ≤ M₁ ∧
          (∀ γ : Unit → P.E s,
            ‖σ (ratShift γ (P.vacuumScale s • entireTheta (stdSpace (P.E s) Unit).vacElem) 0)‖ ≤ M₁) ∧
          ∀ C : ℕ, M₁ ^ C *
            Real.exp (((Core.numInfPlaces (P.E s) : ℝ) * C + 1 / 2) *
              Real.log (1 / (1 - Real.exp (-ERH.VacuumDescent.uniformGaussianRate P / 4)))) ≤
            Real.exp (M_emb (σ.toRingHom.comp K_v.val.toRingHom).toRatAlgHom C)) := by
  obtain ⟨s₁, hs₁⟩ := Parameters.exists_linear_mean_table_of_hasIntegralVacuum h_vac
  refine ⟨s₁, fun s hs ↦ ?_⟩
  obtain ⟨K_v, hKv, v_emb, C_lin, hC_nn, hv_avg, hv_arch, h_q₁⟩ := hs₁ s hs
  let Γ_u : ℝ := Real.log (1 / (1 - Real.exp (-ERH.VacuumDescent.uniformGaussianRate P / 4)))
  refine ⟨K_v, hKv, vacuumTable P s v_emb,
    fun C ↦ avgOverComplexEmbs_vacuumTable_le_allowance P s hC_nn hv_avg h_q₁ C,
    fun σ ↦ ?_⟩
  let emb : K_v →ₐ[ℚ] ℂ := (σ.toRingHom.comp K_v.val.toRingHom).toRatAlgHom
  refine ⟨Real.exp (v_emb emb + ((Core.numInfPlaces (P.E s) : ℝ) + 1 / 2) * Γ_u),
    (Real.exp_pos _).le, fun γ ↦ hv_arch σ γ, fun C ↦ ?_⟩
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  refine Real.exp_le_exp.2 (le_of_eq ?_)
  dsimp only [vacuumTable, Γ_u]
  ring

/-- **Unconditional guarded first-map torsion bound (`h_torsion` + `hM_avg`) for EVERY totally real
`k` and EVERY `P : Parameters k`:**
since `ERH.HasOneSidedConjugateDatumAt` guards its first-map vacuum bound by `P.HasIntegralVacuum →`,
splitting on `P.HasIntegralVacuum` and self-bootstrapping via
`exists_firstMap_torsionBound_of_hasIntegralVacuum` discharges `h_torsion` and `hM_avg`
unconditionally for all stages `s ≥ s₁` — with **zero** `ERH.ThetaModel`, **zero** `h_prim`,
**zero** `h_arch`, and **zero** `ThetaModelSection` hypotheses. -/
theorem exists_firstMap_torsionBound (P : Parameters k) :
    ∃ s₁ : ℕ, ∀ s : ℕ, s₁ ≤ s →
      ∃ (K_v : IntermediateField ℚ ℂ) (_ : NumberField K_v)
        (M_emb : (K_v →ₐ[ℚ] ℂ) → ℕ → ℝ),
        (∀ C : ℕ, avgOverComplexEmbs K_v (fun emb ↦ M_emb emb C) ≤
          P.constantBound * (P.q₁ s * C + 1) ^ 2) ∧
        (P.HasIntegralVacuum → ∀ σ : ℂ ≃+* ℂ, ∃ M₁ : ℝ, 0 ≤ M₁ ∧
          (∀ γ : Unit → P.E s,
            ‖σ (ratShift γ (P.vacuumScale s • entireTheta (stdSpace (P.E s) Unit).vacElem) 0)‖ ≤ M₁) ∧
          ∀ C : ℕ, M₁ ^ C *
            Real.exp (((Core.numInfPlaces (P.E s) : ℝ) * C + 1 / 2) *
              Real.log (1 / (1 - Real.exp (-ERH.VacuumDescent.uniformGaussianRate P / 4)))) ≤
            Real.exp (M_emb (σ.toRingHom.comp K_v.val.toRingHom).toRatAlgHom C)) := by
  by_cases h_vac : P.HasIntegralVacuum
  · obtain ⟨s₁, hs₁⟩ := exists_firstMap_torsionBound_of_hasIntegralVacuum h_vac
    refine ⟨s₁, fun s hs ↦ ?_⟩
    obtain ⟨K_v, hKv, M_emb, hM_avg, h_tor⟩ := hs₁ s hs
    exact ⟨K_v, hKv, M_emb, hM_avg, fun _ ↦ h_tor⟩
  · refine ⟨0, fun s _ ↦ ⟨(⊥ : IntermediateField ℚ ℂ), New.numberField_bot, fun _ _ ↦ 0,
      fun C ↦ ?_, fun hv ↦ (h_vac hv).elim⟩⟩
    rw [New.avgOverComplexEmbs_const]
    have h64 : (0 : ℝ) ≤ P.constantBound := le_trans (by norm_num) (sixty_four_le_constantBound P)
    positivity

end ERH.FirstMapVacuumBound

end
