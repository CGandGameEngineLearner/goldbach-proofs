import New.Derivatives.Divisibility.AuxPrimeMarkedRadii
import New.Derivatives.Sharpness.GeometricSuppliers
import New.Derivatives.Sharpness.SmallPrimeChartConstructor

/-!
# H.1 on the power-one module: free allocations & direct large-prime discharge (`p > D.k`)

**Next consumer:** `New.Derivatives.Sharpness.H1FromCharts` (LIVE on `Main.lean` closure via
`New.Reduction.EndpointInputs`) → `ERH.main`.

The two local engines of the H.1 formal-module bound on `P_l = powerOneMarginalImage TM l`
(`GeometricSuppliers.lean` §10 and §12) are the exact Poincaré coupling coefficient
(`norm_coeff_poincare_eq_of_unitCoupling`, equation (10) of `h1-full-proof-audit.md`) and the
character baseline (equation (6)); `exists_mem_powerOneMarginalImage_ge_of_fivePlusFive` puts a
five-copy coupling element and a five-copy character element on twelve copies.

This file writes out the exponent of their combination for a FREE allocation: a coupling degree
`V` at the targets (with sources `U = ∑ j, V j • α j` at the least-degree unit monomials `α j` of
the coupling series) and a character degree `l₂` with `U + V + l₂ = l`:

* `exists_mem_powerOneMarginalImage_ge_of_coupling_add_rest`: the same with ANY five-copy element
  for the rest, of diagonal coefficient norm at least `p ^ (-c₂)` (the character, or the lowest term
  with `c₂ = 0`): `X = ∑ v_p(l τ !) - ∑ v_p(V τ !) - (1 - 1/(p-1)) |V| - ∑ ρ i (U i + V i) + c₂`;
* `IsLowestMonomial`, `isLowestMonomial_prod_pow`, `exists_fiveCopyFormalElem_lowestTerm`: the
  lowest term — if the coordinate series have diagonal unit linear parts at the reading,
  `θ(z_0) ⋯ θ(z_4) · x(z_0) ^ l₂` has a unit diagonal coefficient at `z ^ l₂`;
* `exists_mem_powerOneMarginalImage_ge_of_coupling_add_lowestTerm`: the bound with `c₂ = 0`, the
  form used in the range `K < p ≤ 2b` of the lower-witness paper (§6.2);
* `exists_mem_powerOneMarginalImage_ge_of_coupling_add_character`: some `v ∈ P_l` and a
  multi-index of marginal `l` have
  `p ^ (-X) ≤ ‖v α‖`,
  `X = ∑ v_p(l τ !) - ∑ v_p(V τ !) - ∑ v_p(l₂ τ !) - (1 - 1/(p-1)) |V| - ∑ ρ i (U i + V i) + ∑ G τ l₂ τ`,

where `p ^ (-ρ i)` are the norms of the coupling scales and `p ^ (-G τ)` those of the character
values;

* `exists_mem_powerOneMarginalImage_ge_of_exitRates`: with `G τ = 1 / (p - 1) - ρ τ` the exponent is
  `X = ∑ G τ l τ + ∑ v_p(l τ !) - ∑ v_p(V τ !) - ∑ v_p(l₂ τ !) - |V| - |U| / (p - 1)`. The H.1 bound `X ≤ exit sum + h1ErrorEnvelope` is then the choice of `V` in each regime
(equations (12)–(14) of the note); that choice is not made here.
-/

noncomputable section

namespace ERH.GeometricSuppliers

open Finset MvPowerSeries New

variable {kBase : Type} [Field kBase] [NumberField kBase] [NumberField.IsTotallyReal kBase]
variable {P : New.Parameters kBase}

/-- The `p`-adic norm of a product of factorials. -/
lemma norm_natCast_prod_factorial {Φ : Type} [Fintype Φ] {p : ℕ} [hp : Fact p.Prime]
    (n : Φ → ℕ) :
    ‖((∏ τ : Φ, (n τ).factorial : ℕ) : ℂ_[p])‖ =
      (p : ℝ) ^ (-∑ τ : Φ, (padicValNat p (n τ).factorial : ℝ)) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.2 hp.out.pos
  rw [Nat.cast_prod, norm_prod]
  have h1 (τ : Φ) : ‖((n τ).factorial : ℂ_[p])‖ =
      (p : ℝ) ^ (-(padicValNat p (n τ).factorial : ℝ)) := by
    rw [New.norm_natCast_eq_inv_pow_padicValNat (Nat.factorial_ne_zero _),
      Real.rpow_neg hp_pos.le, Real.rpow_natCast, inv_pow]
  simp_rw [h1, ← Real.rpow_sum_of_pos hp_pos, Finset.sum_neg_distrib]

/-! ## The lowest term of a product of coordinate series -/

section LowestMonomial

variable {Φ K : Type} [CommRing K] [DecidableEq Φ]

/-- `F` has the lowest term `c • z ^ β`: no coefficient in total degree `< |β|`, and in total degree
`|β|` only the coefficient `c` at `β`. -/
def IsLowestMonomial (F : MvPowerSeries Φ K) (β : Φ →₀ ℕ) (c : K) : Prop :=
  (∀ α : Φ →₀ ℕ, α.degree < β.degree → MvPowerSeries.coeff α F = 0) ∧
    ∀ α : Φ →₀ ℕ, α.degree = β.degree →
      MvPowerSeries.coeff α F = if α = β then c else 0

lemma IsLowestMonomial.coeff_self {F : MvPowerSeries Φ K} {β : Φ →₀ ℕ} {c : K}
    (h : IsLowestMonomial F β c) : MvPowerSeries.coeff β F = c := by
  rw [h.2 β rfl, ite_eq_left rfl]

/-- Every series has the lowest term "its constant coefficient". -/
lemma isLowestMonomial_zero (F : MvPowerSeries Φ K) :
    IsLowestMonomial F 0 (MvPowerSeries.constantCoeff F) := by
  refine ⟨fun α hα ↦ absurd hα (by simp), fun α hα ↦ ?_⟩
  have h0 : α = 0 := by
    have hdeg : α.degree = 0 := by simpa using hα
    exact (Finsupp.degree_eq_zero_iff α).1 hdeg
  rw [h0, ite_eq_left rfl, MvPowerSeries.coeff_zero_eq_constantCoeff]

/-- Lowest terms multiply. -/
lemma IsLowestMonomial.mul {F G : MvPowerSeries Φ K} {β γ : Φ →₀ ℕ} {c d : K}
    (hF : IsLowestMonomial F β c) (hG : IsLowestMonomial G γ d) :
    IsLowestMonomial (F * G) (β + γ) (c * d) := by
  have hdeg_add : (β + γ).degree = β.degree + γ.degree := map_add _ β γ
  have h_term (α : Φ →₀ ℕ) (hα : α.degree ≤ (β + γ).degree) (xy : (Φ →₀ ℕ) × (Φ →₀ ℕ))
      (hxy : xy ∈ HasAntidiagonal.antidiagonal α) (hne : xy ≠ (β, γ)) :
      MvPowerSeries.coeff xy.1 F * MvPowerSeries.coeff xy.2 G = 0 := by
    have hsum : xy.1.degree + xy.2.degree = α.degree := by
      have h1 := congrArg Finsupp.degree (HasAntidiagonal.mem_antidiagonal.1 hxy)
      simpa [map_add] using h1
    rcases lt_trichotomy xy.1.degree β.degree with h1 | h1 | h1
    · rw [hF.1 xy.1 h1, zero_mul]
    · rcases lt_or_eq_of_le (show xy.2.degree ≤ γ.degree by omega) with h2 | h2
      · rw [hG.1 xy.2 h2, mul_zero]
      · rw [hF.2 xy.1 h1, hG.2 xy.2 h2]
        by_cases hx : xy.1 = β
        · by_cases hy : xy.2 = γ
          · exact absurd (Prod.ext hx hy) hne
          · rw [ite_eq_right hy, mul_zero]
        · rw [ite_eq_right hx, zero_mul]
    · rw [hG.1 xy.2 (by omega), mul_zero]
  refine ⟨fun α hα ↦ ?_, fun α hα ↦ ?_⟩
  · rw [MvPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun xy hxy ↦ h_term α hα.le xy hxy fun hne ↦ ?_
    have h1 := congrArg Finsupp.degree (HasAntidiagonal.mem_antidiagonal.1 hxy)
    rw [hne] at h1
    simp only [map_add] at h1
    omega
  · rw [MvPowerSeries.coeff_mul]
    by_cases hαβ : α = β + γ
    · rw [ite_eq_left hαβ, Finset.sum_eq_single_of_mem (β, γ)
        (HasAntidiagonal.mem_antidiagonal.2 hαβ.symm) fun xy hxy hne ↦ h_term α hα.le xy hxy hne,
        hF.coeff_self, hG.coeff_self]
    · rw [ite_eq_right hαβ]
      refine Finset.sum_eq_zero fun xy hxy ↦ h_term α hα.le xy hxy fun hne ↦ hαβ ?_
      rw [← HasAntidiagonal.mem_antidiagonal.1 hxy, hne]

/-- Lowest terms of powers. -/
lemma IsLowestMonomial.pow {F : MvPowerSeries Φ K} {β : Φ →₀ ℕ} {c : K}
    (hF : IsLowestMonomial F β c) (n : ℕ) : IsLowestMonomial (F ^ n) (n • β) (c ^ n) := by
  induction n with
  | zero =>
    simpa using isLowestMonomial_zero (1 : MvPowerSeries Φ K)
  | succ n ih =>
    rw [pow_succ, pow_succ, succ_nsmul]
    exact ih.mul hF

/-- **The lowest term of a product of coordinate series.** If each `T τ` has no constant term and
its linear part is `u τ • z_τ` (diagonal), then `∏ τ, T τ ^ β τ` has the lowest term
`(∏ τ, u τ ^ β τ) • z ^ β`. -/
lemma isLowestMonomial_prod_pow [Fintype Φ] {T : Φ → MvPowerSeries Φ K}
    {u : Φ → K} (hT : ∀ τ, IsLowestMonomial (T τ) (Finsupp.single τ 1) (u τ)) (β : Φ →₀ ℕ) :
    IsLowestMonomial (∏ τ : Φ, T τ ^ β τ) β (∏ τ : Φ, u τ ^ β τ) := by
  have h_gen : ∀ s : Finset Φ,
      IsLowestMonomial (∏ τ ∈ s, T τ ^ β τ) (∑ τ ∈ s, β τ • Finsupp.single τ 1)
        (∏ τ ∈ s, u τ ^ β τ) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using isLowestMonomial_zero (1 : MvPowerSeries Φ K)
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha]
      exact ((hT a).pow (β a)).mul ih
  have h_sum : ∑ τ : Φ, β τ • Finsupp.single τ 1 = β := by
    ext x
    simp
  simpa only [h_sum] using h_gen Finset.univ

end LowestMonomial

/-- **The lowest-term element (general integral invertible Jacobian):**
if, at the reading, the linear-part Jacobian matrix `J_{τ, τ'} = [Z_{τ'}] X_τ` of the coordinate
series `TM.X` has integral entries (`‖J_{τ, τ'}‖ ≤ 1`) and unit determinant (`‖det J‖ = 1`), and
the frame is normalised (`‖U(0)‖ = 1`), then for every degree `l₂` there exists a five-copy formal
element `Ψ₂` (`θ(z_0) ⋯ θ(z_4) · (J⁻¹ X(z_0)) ^ l₂`) whose diagonal coefficient at `z ^ l₂` has
norm one: the rest of an allocation costs nothing (raw valuation `0`). -/
theorem exists_fiveCopyFormalElem_lowestTerm {D : New.Data P} {p : ℕ} [Fact p.Prime]
    [New.PadicPlace p] (TM : ERH.ThetaModel P D.towerExp)
    (hU0 : ‖(New.ιₚ (TM.K.val (MvPowerSeries.constantCoeff TM.U)) : ℂ_[p])‖ = 1)
    (hX_int : ∀ τ τ' : D.Φ, ‖MvPowerSeries.coeff (Finsupp.single τ' 1)
      ((TM.X τ).map (New.ιₚ.comp TM.K.val.toRingHom))‖ ≤ 1)
    (hX_det : ‖(Matrix.of fun τ τ' : D.Φ ↦ MvPowerSeries.coeff (Finsupp.single τ' 1)
      ((TM.X τ).map (New.ιₚ.comp TM.K.val.toRingHom))).det‖ = 1)
    (l₂ : D.Φ →₀ ℕ) :
    ∃ Ψ₂ : MvPowerSeries (D.Φ × Fin 5) ℂ_[p], IsFiveCopyFormalElem (D := D) TM Ψ₂ ∧
      ‖MvPowerSeries.coeff l₂ (Ψ₂.subst fun y : D.Φ × Fin 5 ↦
        (1 : ℂ_[p]) • (MvPowerSeries.X y.1 : MvPowerSeries D.Φ ℂ_[p]))‖ = 1 := by
  classical
  let U₁ : MvPowerSeries D.Φ ℂ_[p] := TM.U.map (New.ιₚ.comp TM.K.val.toRingHom)
  let Xp : D.Φ → MvPowerSeries D.Φ ℂ_[p] :=
    fun τ ↦ (TM.X τ).map (New.ιₚ.comp TM.K.val.toRingHom)
  let J : Matrix D.Φ D.Φ (New.valRingCp p) :=
    Matrix.of fun τ τ' ↦ ⟨MvPowerSeries.coeff (Finsupp.single τ' 1) (Xp τ), hX_int τ τ'⟩
  have hJ_det_norm : ‖(J.det : ℂ_[p])‖ = 1 := by
    have hmap : ((J.det : New.valRingCp p) : ℂ_[p]) =
        (Matrix.of fun τ τ' : D.Φ ↦ MvPowerSeries.coeff (Finsupp.single τ' 1) (Xp τ)).det := by
      change (algebraMap (New.valRingCp p) ℂ_[p]) J.det = _
      rw [RingHom.map_det]
      rfl
    rw [hmap]
    exact hX_det
  have hJ_det_unit : IsUnit J.det := New.isUnit_integer_iff_norm_eq_one.2 hJ_det_norm
  let A : Matrix D.Φ D.Φ (New.valRingCp p) := J⁻¹
  have hAJ : A * J = 1 := Matrix.nonsing_inv_mul J hJ_det_unit
  let X₅ : D.Φ × Fin 5 → MvPowerSeries (D.Φ × Fin 5) ℂ_[p] :=
    fun y ↦ MvPowerSeries.rename (fun τ' ↦ (τ', y.2)) (Xp y.1)
  let diag : D.Φ × Fin 5 → MvPowerSeries D.Φ ℂ_[p] :=
    fun y ↦ (1 : ℂ_[p]) • MvPowerSeries.X y.1
  let Y : D.Φ → MvPowerSeries (D.Φ × Fin 5) (New.valRingCp p) :=
    fun τ ↦ ∑ σ : D.Φ, MvPowerSeries.C (A τ σ) * MvPowerSeries.X (σ, (0 : Fin 5))
  let g : MvPowerSeries (D.Φ × Fin 5) (New.valRingCp p) := ∏ τ : D.Φ, Y τ ^ l₂ τ
  have hXp0 : ∀ τ, MvPowerSeries.constantCoeff (Xp τ) = 0 := fun τ ↦ by
    simp [Xp, TM.hX₀]
  have hX₅ : MvPowerSeries.HasSubst X₅ :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun y ↦ by
      rw [MvPowerSeries.constantCoeff_rename]; exact hXp0 y.1
  have hdiag : MvPowerSeries.HasSubst diag :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun y ↦ by simp [diag]
  have h_ren (f : MvPowerSeries D.Φ ℂ_[p]) (r : Fin 5) :
      (MvPowerSeries.rename (fun τ ↦ (τ, r)) f).subst diag = f := by
    rw [MvPowerSeries.rename_eq_subst, MvPowerSeries.subst_comp_subst_apply (.X_comp _) hdiag]
    simp only [Function.comp_apply, MvPowerSeries.subst_X hdiag]
    have hfun : (fun s : D.Φ ↦ diag (s, r)) =
        (MvPowerSeries.X : D.Φ → MvPowerSeries D.Φ ℂ_[p]) := by
      funext s
      simp [diag]
    rw [hfun, MvPowerSeries.subst_self]
    rfl
  refine ⟨(∏ r : Fin 5, MvPowerSeries.rename (fun τ ↦ (τ, r)) U₁) *
      (g.map (algebraMap (New.valRingCp p) ℂ_[p])).subst X₅, ⟨g, rfl⟩, ?_⟩
  have hsubXp : MvPowerSeries.HasSubst (fun y : D.Φ × Fin 5 ↦ Xp y.1) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun y ↦ hXp0 y.1
  let Tp : D.Φ → MvPowerSeries D.Φ ℂ_[p] :=
    fun τ ↦ ∑ σ : D.Φ, MvPowerSeries.C ((A τ σ : New.valRingCp p) : ℂ_[p]) * Xp σ
  have h_subst : ((∏ r : Fin 5, MvPowerSeries.rename (fun τ ↦ (τ, r)) U₁) *
        (g.map (algebraMap (New.valRingCp p) ℂ_[p])).subst X₅).subst diag =
      U₁ ^ 5 * ∏ τ : D.Φ, Tp τ ^ l₂ τ := by
    rw [← MvPowerSeries.substAlgHom_apply (R := ℂ_[p]) hdiag, map_mul, map_prod]
    simp only [MvPowerSeries.substAlgHom_apply, h_ren]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    rw [MvPowerSeries.subst_comp_subst_apply hX₅ hdiag]
    have hX₅d : (fun s : D.Φ × Fin 5 ↦ MvPowerSeries.subst diag (X₅ s)) =
        fun y : D.Φ × Fin 5 ↦ Xp y.1 := funext fun y ↦ h_ren (Xp y.1) y.2
    rw [hX₅d]
    simp only [g, Y, map_prod, map_pow, map_sum, map_mul, MvPowerSeries.map_C, MvPowerSeries.map_X]
    rw [← MvPowerSeries.substAlgHom_apply (R := ℂ_[p]) hsubXp, map_prod]
    refine Finset.prod_congr rfl fun τ _ ↦ ?_
    rw [map_pow, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [map_mul, MvPowerSeries.substAlgHom_apply, MvPowerSeries.substAlgHom_apply,
      MvPowerSeries.subst_C, MvPowerSeries.subst_X hsubXp]
    rfl
  rw [h_subst]
  have hT : ∀ τ : D.Φ, IsLowestMonomial (Tp τ) (Finsupp.single τ 1) (1 : ℂ_[p]) := fun τ ↦ by
    refine ⟨fun α hα ↦ ?_, fun α hα ↦ ?_⟩
    · have h0 : α = 0 := (Finsupp.degree_eq_zero_iff α).1 (by simpa using hα)
      rw [h0, MvPowerSeries.coeff_zero_eq_constantCoeff]
      simp [Tp, hXp0]
    · have h1 : α.degree = 1 := by simpa using hα
      obtain ⟨τ', rfl⟩ := (Finsupp.sum_eq_one_iff α).mp h1
      have hlin : MvPowerSeries.coeff (Finsupp.single τ' 1) (Tp τ) = if τ = τ' then 1 else 0 := by
        simp only [Tp, map_sum, MvPowerSeries.coeff_C_mul]
        have hmul : ((A * J) τ τ' : New.valRingCp p) = if τ = τ' then 1 else 0 := by
          rw [hAJ, Matrix.one_apply]
        have hcoe := congrArg (algebraMap (New.valRingCp p) ℂ_[p]) hmul
        rw [Matrix.mul_apply, map_sum] at hcoe
        simp only [map_mul, apply_ite (algebraMap (New.valRingCp p) ℂ_[p]), map_one, map_zero]
          at hcoe
        exact hcoe
      rw [hlin]
      by_cases h : τ = τ'
      · subst h; simp
      · rw [ite_eq_right h,
          ite_eq_right fun h' ↦ h (Finsupp.single_left_injective one_ne_zero h').symm]
  have hlow := (isLowestMonomial_zero (U₁ ^ 5)).mul (isLowestMonomial_prod_pow hT l₂)
  rw [zero_add] at hlow
  rw [hlow.coeff_self, norm_mul, map_pow, norm_pow, norm_prod]
  have hU₁ : ‖MvPowerSeries.constantCoeff U₁‖ = 1 := by
    simpa [U₁, MvPowerSeries.constantCoeff_map] using hU0
  rw [hU₁, one_pow, one_mul]
  simp

/-- From an exact character coefficient identity `coeff l₂ (Ψ₂.subst diag) = (∏ a τ ^ l₂ τ) / ∏ (l₂ τ)!`
with `‖a τ‖ = p ^ (-G τ)`, the factorial-cleared norm equals `p ^ (-∑ G τ * l₂ τ)`. -/
lemma norm_factorial_mul_coeff_eq_of_character {Φ : Type*} [Fintype Φ] {p : ℕ} [hp : Fact p.Prime]
    {a : Φ → ℂ_[p]} {G : Φ → ℝ} (ha_norm : ∀ τ : Φ, ‖a τ‖ = (p : ℝ) ^ (-G τ))
    {F : MvPowerSeries Φ ℂ_[p]} {l₂ : Φ →₀ ℕ}
    (hchar : MvPowerSeries.coeff l₂ F =
      (∏ τ : Φ, a τ ^ l₂ τ) / ((∏ τ : Φ, (l₂ τ).factorial : ℕ) : ℂ_[p])) :
    ‖((∏ τ : Φ, (l₂ τ).factorial : ℕ) : ℂ_[p]) * MvPowerSeries.coeff l₂ F‖ =
      (p : ℝ) ^ (-∑ τ : Φ, G τ * (l₂ τ : ℝ)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.2 hp.out.pos
  have hfact_ne : ((∏ τ : Φ, (l₂ τ).factorial : ℕ) : ℂ_[p]) ≠ 0 :=
    Nat.cast_ne_zero.2 (Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _).ne'
  rw [hchar, mul_div_cancel₀ _ hfact_ne, norm_prod]
  simp_rw [norm_pow, ha_norm]
  rw [← Finset.sum_neg_distrib, Real.rpow_sum_of_pos hp_pos]
  refine Finset.prod_congr rfl fun τ _ ↦ ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]
  congr 1; ring

/-- **The coupling coefficient (10) combined with any five-copy element for the rest, for a free
allocation.** With a five-copy coupling element `Ψ₁` (scaled Poincaré series with
`∂_{Y_j} K = κ₀ A_j K`, scales `‖t i‖ = p ^ (-ρ i)`, least-degree unit monomials `α j` of
`A_j(X, 0)`) and a five-copy element `Ψ₂` whose diagonal coefficient at the rest `l₂` has norm at
least `p ^ (-c₂)`: for a coupling degree `V`, sources `U = ∑ j, V j • α j` and `U + V + l₂ = l`,
some element of `P_l = powerOneMarginalImage TM l` has a coefficient of norm at least `p ^ (-X)`,
`X = ∑ v_p(l τ !) - ∑ v_p(V τ !) - (1 - 1/(p-1)) |V| - ∑ ρ i (U i + V i) + c₂`.
The rest can be the character (`c₂ = ∑ G τ l₂ τ - ∑ v_p(l₂ τ !)`, below) or the lowest term
(`c₂ = 0`: an element whose coefficient at `z ^ l₂` is a unit). -/
theorem exists_mem_powerOneMarginalImage_ge_of_coupling_add_rest {D : New.Data P}
    {p : ℕ} [hp : Fact p.Prime] [New.PadicPlace p] (hp3 : 3 ≤ p)
    (TM : ERH.ThetaModel P D.towerExp)
    (hU0 : ‖(New.ιₚ (TM.K.val (MvPowerSeries.constantCoeff TM.U)) : ℂ_[p])‖ = 1)
    {Ψ₁ Ψ₂ : MvPowerSeries (D.Φ × Fin 5) ℂ_[p]}
    (hΨ₁ : IsFiveCopyFormalElem (D := D) TM Ψ₁) (hΨ₂ : IsFiveCopyFormalElem (D := D) TM Ψ₂)
    {c₁ c₂ b : Fin 5 → ℂ_[p]} (hc₁ : ∀ r : Fin 5, ‖c₁ r‖ ≤ 1) (hc₂ : ∀ r : Fin 5, ‖c₂ r‖ ≤ 1)
    (hb : ∀ r : Fin 5, ‖b r‖ ≤ 1)
    {t : D.Φ → ℂ_[p]} {ρ : D.Φ → ℝ} (ht_norm : ∀ i : D.Φ, ‖t i‖ = (p : ℝ) ^ (-ρ i))
    {κ₀ : ℂ_[p]} (hκ_norm : ‖κ₀‖ = (p : ℝ) ^ (1 - 1 / ((p : ℝ) - 1)))
    {A : D.Φ → MvPowerSeries (D.Φ ⊕ D.Φ) (New.valRingCp p)}
    (hP0 :
      let twoVarSubst : D.Φ × Fin 5 → MvPowerSeries (D.Φ ⊕ D.Φ) ℂ_[p] :=
        fun y ↦ c₁ y.2 • MvPowerSeries.X (Sum.inl y.1) + c₂ y.2 • MvPowerSeries.X (Sum.inr y.1)
      evalYZero ((Ψ₁.subst twoVarSubst).rescale (Sum.elim t t)) = 1)
    (hderiv :
      let twoVarSubst : D.Φ × Fin 5 → MvPowerSeries (D.Φ ⊕ D.Φ) ℂ_[p] :=
        fun y ↦ c₁ y.2 • MvPowerSeries.X (Sum.inl y.1) + c₂ y.2 • MvPowerSeries.X (Sum.inr y.1)
      ∀ j : D.Φ,
        MvPowerSeries.pderiv (Sum.inr j) ((Ψ₁.subst twoVarSubst).rescale (Sum.elim t t)) =
          κ₀ • ((A j).map (algebraMap (New.valRingCp p) ℂ_[p]) *
            (Ψ₁.subst twoVarSubst).rescale (Sum.elim t t)))
    (l : D.Φ → ℕ) (V l₂ : D.Φ →₀ ℕ) (α : D.Φ → D.Φ →₀ ℕ)
    (hα : ∀ j ∈ V.support, IsLeastDegUnitModMax (evalYZero (A j)) (α j))
    (hl_split : ∀ τ : D.Φ, (∑ j ∈ V.support, V j • α j) τ + V τ + l₂ τ = l τ)
    {e₂ : ℝ}
    (hrest :
      let diagSubst : D.Φ × Fin 5 → MvPowerSeries D.Φ ℂ_[p] :=
        fun y ↦ b y.2 • MvPowerSeries.X y.1
      (p : ℝ) ^ (-e₂) ≤ ‖MvPowerSeries.coeff l₂ (Ψ₂.subst diagSubst)‖) :
    ∃ (v : MarginalIdx D.Φ l → ℂ_[p]) (α' : MarginalIdx D.Φ l),
      v ∈ powerOneMarginalImage (D := D) TM l ∧
      (p : ℝ) ^ (-(∑ τ : D.Φ, (padicValNat p (l τ).factorial : ℝ) -
          ∑ τ : D.Φ, (padicValNat p (V τ).factorial : ℝ) -
          (1 - 1 / ((p : ℝ) - 1)) * (V.degree : ℝ) -
          ∑ i : D.Φ, ρ i * (((∑ j ∈ V.support, V j • α j) i + V i : ℕ) : ℝ) + e₂)) ≤ ‖v α'‖ := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.2 hp.out.pos
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := mod_cast hp.out.one_lt
  have hp3_r : (3 : ℝ) ≤ (p : ℝ) := mod_cast hp3
  have hκ_gt1 : 1 < ‖κ₀‖ := by
    rw [hκ_norm]
    refine Real.one_lt_rpow hp_gt1 ?_
    have hp1_gt1 : (1 : ℝ) < (p : ℝ) - 1 := by linarith
    have : 1 / ((p : ℝ) - 1) < 1 := (div_lt_one (by linarith)).2 hp1_gt1
    linarith
  have ht_ne : ∀ i : D.Φ, t i ≠ 0 := fun i ↦
    norm_pos_iff.1 (by rw [ht_norm i]; exact Real.rpow_pos_of_pos hp_pos _)
  obtain ⟨v, α', hv, hge⟩ := exists_mem_powerOneMarginalImage_ge_of_fivePlusFive TM l
    (∑ j ∈ V.support, V j • α j) V l₂ hl_split hΨ₁ hΨ₂ hc₁ hc₂ hb
  have hP := norm_coeff_poincare_eq_of_unitCoupling ht_ne hP0 hκ_gt1 hderiv V α hα
  dsimp only at hP hrest hge
  have h_t : ∏ i : D.Φ, ‖t i‖ ^ ((∑ j ∈ V.support, V j • α j) i + V i) =
      (p : ℝ) ^ (-∑ i : D.Φ, ρ i * (((∑ j ∈ V.support, V j • α j) i + V i : ℕ) : ℝ)) := by
    rw [← Finset.sum_neg_distrib, Real.rpow_sum_of_pos hp_pos]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [ht_norm i, ← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]
    congr 1
    ring
  have h_κ : ‖κ₀‖ ^ V.degree = (p : ℝ) ^ ((1 - 1 / ((p : ℝ) - 1)) * (V.degree : ℝ)) := by
    rw [hκ_norm, ← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]
  rw [hU0, one_pow, one_mul, hP, h_t, h_κ, norm_natCast_prod_factorial,
    norm_natCast_prod_factorial] at hge
  refine ⟨v, α', hv, le_trans ?_ hge⟩
  have h_main : (p : ℝ) ^ (-(∑ τ : D.Φ, (padicValNat p (l τ).factorial : ℝ) -
        ∑ τ : D.Φ, (padicValNat p (V τ).factorial : ℝ) -
        (1 - 1 / ((p : ℝ) - 1)) * (V.degree : ℝ) -
        ∑ i : D.Φ, ρ i * (((∑ j ∈ V.support, V j • α j) i + V i : ℕ) : ℝ) + e₂)) =
      (p : ℝ) ^ (-∑ τ : D.Φ, (padicValNat p (l τ).factorial : ℝ)) *
        ((p : ℝ) ^ ((1 - 1 / ((p : ℝ) - 1)) * (V.degree : ℝ)) /
          ((p : ℝ) ^ (-∑ τ : D.Φ, (padicValNat p (V τ).factorial : ℝ)) *
            (p : ℝ) ^ (-∑ i : D.Φ,
              ρ i * (((∑ j ∈ V.support, V j • α j) i + V i : ℕ) : ℝ)))) *
        (p : ℝ) ^ (-e₂) := by
    simp only [← Real.rpow_add hp_pos, ← Real.rpow_sub hp_pos]
    congr 1
    ring
  rw [h_main]
  exact mul_le_mul_of_nonneg_left hrest (by positivity)

/-- **The coupling coefficient (10) with the lowest term on the rest** (§5–§6.2 of the lower-witness
paper: Lemma 5.1 in its raw form, then the lowest term on the rest and `∑ v_p(l τ !)`): if the
coordinate series have diagonal unit linear parts at the reading, then for a coupling degree `V`,
sources `U = ∑ j, V j • α j` and ANY rest `l₂` with `U + V + l₂ = l`, some element of
`P_l = powerOneMarginalImage TM l` has a coefficient of norm at least `p ^ (-X)`,
`X = ∑ v_p(l τ !) - ∑ v_p(V τ !) - (1 - 1/(p-1)) |V| - ∑ ρ i (U i + V i)`. -/
theorem exists_mem_powerOneMarginalImage_ge_of_coupling_add_lowestTerm {D : New.Data P}
    {p : ℕ} [hp : Fact p.Prime] [New.PadicPlace p] (hp3 : 3 ≤ p)
    (TM : ERH.ThetaModel P D.towerExp)
    (hU0 : ‖(New.ιₚ (TM.K.val (MvPowerSeries.constantCoeff TM.U)) : ℂ_[p])‖ = 1)
    (hX_int : ∀ τ τ' : D.Φ, ‖MvPowerSeries.coeff (Finsupp.single τ' 1)
      ((TM.X τ).map (New.ιₚ.comp TM.K.val.toRingHom))‖ ≤ 1)
    (hX_det : ‖(Matrix.of fun τ τ' : D.Φ ↦ MvPowerSeries.coeff (Finsupp.single τ' 1)
      ((TM.X τ).map (New.ιₚ.comp TM.K.val.toRingHom))).det‖ = 1)
    {Ψ₁ : MvPowerSeries (D.Φ × Fin 5) ℂ_[p]} (hΨ₁ : IsFiveCopyFormalElem (D := D) TM Ψ₁)
    {c₁ c₂ : Fin 5 → ℂ_[p]} (hc₁ : ∀ r : Fin 5, ‖c₁ r‖ ≤ 1) (hc₂ : ∀ r : Fin 5, ‖c₂ r‖ ≤ 1)
    {t : D.Φ → ℂ_[p]} {ρ : D.Φ → ℝ} (ht_norm : ∀ i : D.Φ, ‖t i‖ = (p : ℝ) ^ (-ρ i))
    {κ₀ : ℂ_[p]} (hκ_norm : ‖κ₀‖ = (p : ℝ) ^ (1 - 1 / ((p : ℝ) - 1)))
    {A : D.Φ → MvPowerSeries (D.Φ ⊕ D.Φ) (New.valRingCp p)}
    (hP0 :
      let twoVarSubst : D.Φ × Fin 5 → MvPowerSeries (D.Φ ⊕ D.Φ) ℂ_[p] :=
        fun y ↦ c₁ y.2 • MvPowerSeries.X (Sum.inl y.1) + c₂ y.2 • MvPowerSeries.X (Sum.inr y.1)
      evalYZero ((Ψ₁.subst twoVarSubst).rescale (Sum.elim t t)) = 1)
    (hderiv :
      let twoVarSubst : D.Φ × Fin 5 → MvPowerSeries (D.Φ ⊕ D.Φ) ℂ_[p] :=
        fun y ↦ c₁ y.2 • MvPowerSeries.X (Sum.inl y.1) + c₂ y.2 • MvPowerSeries.X (Sum.inr y.1)
      ∀ j : D.Φ,
        MvPowerSeries.pderiv (Sum.inr j) ((Ψ₁.subst twoVarSubst).rescale (Sum.elim t t)) =
          κ₀ • ((A j).map (algebraMap (New.valRingCp p) ℂ_[p]) *
            (Ψ₁.subst twoVarSubst).rescale (Sum.elim t t)))
    (l : D.Φ → ℕ) (V l₂ : D.Φ →₀ ℕ) (α : D.Φ → D.Φ →₀ ℕ)
    (hα : ∀ j ∈ V.support, IsLeastDegUnitModMax (evalYZero (A j)) (α j))
    (hl_split : ∀ τ : D.Φ, (∑ j ∈ V.support, V j • α j) τ + V τ + l₂ τ = l τ) :
    ∃ (v : MarginalIdx D.Φ l → ℂ_[p]) (α' : MarginalIdx D.Φ l),
      v ∈ powerOneMarginalImage (D := D) TM l ∧
      (p : ℝ) ^ (-(∑ τ : D.Φ, (padicValNat p (l τ).factorial : ℝ) -
          ∑ τ : D.Φ, (padicValNat p (V τ).factorial : ℝ) -
          (1 - 1 / ((p : ℝ) - 1)) * (V.degree : ℝ) -
          ∑ i : D.Φ, ρ i * (((∑ j ∈ V.support, V j • α j) i + V i : ℕ) : ℝ))) ≤ ‖v α'‖ := by
  obtain ⟨Ψ₂, hΨ₂, h_one⟩ := exists_fiveCopyFormalElem_lowestTerm TM hU0 hX_int hX_det l₂
  have hrest : (p : ℝ) ^ (-(0 : ℝ)) ≤ ‖MvPowerSeries.coeff l₂ (Ψ₂.subst fun y : D.Φ × Fin 5 ↦
      (1 : ℂ_[p]) • (MvPowerSeries.X y.1 : MvPowerSeries D.Φ ℂ_[p]))‖ := by
    rw [neg_zero, Real.rpow_zero, h_one]
  obtain ⟨v, α', hv, hge⟩ := exists_mem_powerOneMarginalImage_ge_of_coupling_add_rest hp3 TM hU0
    hΨ₁ hΨ₂ hc₁ hc₂ (b := fun _ ↦ 1) (fun _ ↦ norm_one.le) ht_norm hκ_norm hP0 hderiv l V l₂ α
    hα hl_split hrest
  exact ⟨v, α', hv, le_trans (le_of_eq (by rw [add_zero])) hge⟩

/-- **The coupling coefficient (10) and the character (6) combined on twelve copies, for a free
allocation.** With a five-copy coupling element `Ψ₁` (scaled Poincaré series with
`∂_{Y_j} K = κ₀ A_j K`, scales `‖t i‖ = p ^ (-ρ i)`, least-degree unit monomials `α j` of
`A_j(X, 0)`) and a five-copy character element `Ψ₂` (values `‖a τ‖ = p ^ (-G τ)`): for a coupling
degree `V`, sources `U = ∑ j, V j • α j` and a character degree `l₂` with `U + V + l₂ = l`, some
element of `P_l = powerOneMarginalImage TM l` has a coefficient of norm at least `p ^ (-X)`,
`X = ∑ v_p(l τ !) - ∑ v_p(V τ !) - ∑ v_p(l₂ τ !) - (1 - 1/(p-1)) |V| - ∑ ρ i (U i + V i) + ∑ G τ l₂ τ`. -/
theorem exists_mem_powerOneMarginalImage_ge_of_coupling_add_character {D : New.Data P}
    {p : ℕ} [hp : Fact p.Prime] [New.PadicPlace p] (hp3 : 3 ≤ p)
    (TM : ERH.ThetaModel P D.towerExp)
    (hU0 : ‖(New.ιₚ (TM.K.val (MvPowerSeries.constantCoeff TM.U)) : ℂ_[p])‖ = 1)
    {Ψ₁ Ψ₂ : MvPowerSeries (D.Φ × Fin 5) ℂ_[p]}
    (hΨ₁ : IsFiveCopyFormalElem (D := D) TM Ψ₁) (hΨ₂ : IsFiveCopyFormalElem (D := D) TM Ψ₂)
    {c₁ c₂ b : Fin 5 → ℂ_[p]} (hc₁ : ∀ r : Fin 5, ‖c₁ r‖ ≤ 1) (hc₂ : ∀ r : Fin 5, ‖c₂ r‖ ≤ 1)
    (hb : ∀ r : Fin 5, ‖b r‖ ≤ 1)
    {t : D.Φ → ℂ_[p]} {ρ : D.Φ → ℝ} (ht_norm : ∀ i : D.Φ, ‖t i‖ = (p : ℝ) ^ (-ρ i))
    {κ₀ : ℂ_[p]} (hκ_norm : ‖κ₀‖ = (p : ℝ) ^ (1 - 1 / ((p : ℝ) - 1)))
    {A : D.Φ → MvPowerSeries (D.Φ ⊕ D.Φ) (New.valRingCp p)}
    (hP0 :
      let twoVarSubst : D.Φ × Fin 5 → MvPowerSeries (D.Φ ⊕ D.Φ) ℂ_[p] :=
        fun y ↦ c₁ y.2 • MvPowerSeries.X (Sum.inl y.1) + c₂ y.2 • MvPowerSeries.X (Sum.inr y.1)
      evalYZero ((Ψ₁.subst twoVarSubst).rescale (Sum.elim t t)) = 1)
    (hderiv :
      let twoVarSubst : D.Φ × Fin 5 → MvPowerSeries (D.Φ ⊕ D.Φ) ℂ_[p] :=
        fun y ↦ c₁ y.2 • MvPowerSeries.X (Sum.inl y.1) + c₂ y.2 • MvPowerSeries.X (Sum.inr y.1)
      ∀ j : D.Φ,
        MvPowerSeries.pderiv (Sum.inr j) ((Ψ₁.subst twoVarSubst).rescale (Sum.elim t t)) =
          κ₀ • ((A j).map (algebraMap (New.valRingCp p) ℂ_[p]) *
            (Ψ₁.subst twoVarSubst).rescale (Sum.elim t t)))
    {a : D.Φ → ℂ_[p]} {G : D.Φ → ℝ} (ha_norm : ∀ τ : D.Φ, ‖a τ‖ = (p : ℝ) ^ (-G τ))
    (hchar :
      let diagSubst : D.Φ × Fin 5 → MvPowerSeries D.Φ ℂ_[p] :=
        fun y ↦ b y.2 • MvPowerSeries.X y.1
      ∀ l₂ : D.Φ →₀ ℕ, MvPowerSeries.coeff l₂ (Ψ₂.subst diagSubst) =
        (∏ τ : D.Φ, a τ ^ l₂ τ) / ((∏ τ : D.Φ, (l₂ τ).factorial : ℕ) : ℂ_[p]))
    (l : D.Φ → ℕ) (V l₂ : D.Φ →₀ ℕ) (α : D.Φ → D.Φ →₀ ℕ)
    (hα : ∀ j ∈ V.support, IsLeastDegUnitModMax (evalYZero (A j)) (α j))
    (hl_split : ∀ τ : D.Φ, (∑ j ∈ V.support, V j • α j) τ + V τ + l₂ τ = l τ) :
    ∃ (v : MarginalIdx D.Φ l → ℂ_[p]) (α' : MarginalIdx D.Φ l),
      v ∈ powerOneMarginalImage (D := D) TM l ∧
      (p : ℝ) ^ (-(∑ τ : D.Φ, (padicValNat p (l τ).factorial : ℝ) -
          ∑ τ : D.Φ, (padicValNat p (V τ).factorial : ℝ) -
          ∑ τ : D.Φ, (padicValNat p (l₂ τ).factorial : ℝ) -
          (1 - 1 / ((p : ℝ) - 1)) * (V.degree : ℝ) -
          ∑ i : D.Φ, ρ i * (((∑ j ∈ V.support, V j • α j) i + V i : ℕ) : ℝ) +
          ∑ τ : D.Φ, G τ * (l₂ τ : ℝ))) ≤ ‖v α'‖ := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.2 hp.out.pos
  have hC := hchar l₂
  have h_a : ∏ τ : D.Φ, ‖a τ‖ ^ l₂ τ = (p : ℝ) ^ (-∑ τ : D.Φ, G τ * (l₂ τ : ℝ)) := by
    rw [← Finset.sum_neg_distrib, Real.rpow_sum_of_pos hp_pos]
    refine Finset.prod_congr rfl fun τ _ ↦ ?_
    rw [ha_norm τ, ← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]
    congr 1
    ring
  have hrest : (p : ℝ) ^ (-(∑ τ : D.Φ, G τ * (l₂ τ : ℝ) -
        ∑ τ : D.Φ, (padicValNat p (l₂ τ).factorial : ℝ))) ≤
      ‖MvPowerSeries.coeff l₂
        (Ψ₂.subst fun y : D.Φ × Fin 5 ↦ b y.2 • (MvPowerSeries.X y.1 : MvPowerSeries D.Φ ℂ_[p]))‖ := by
    rw [hC, norm_div, norm_prod]
    simp_rw [norm_pow]
    rw [h_a, norm_natCast_prod_factorial, ← Real.rpow_sub hp_pos]
    exact le_of_eq (by congr 1; ring)
  obtain ⟨v, α', hv, hge⟩ := exists_mem_powerOneMarginalImage_ge_of_coupling_add_rest hp3 TM hU0
    hΨ₁ hΨ₂ hc₁ hc₂ hb ht_norm hκ_norm hP0 hderiv l V l₂ α hα hl_split hrest
  refine ⟨v, α', hv, le_trans (le_of_eq ?_) hge⟩
  congr 2
  ring

/-- **The combined exponent in terms of exit rates.** If the character rates and the coupling
radii are complementary, `G τ = 1 / (p - 1) - ρ τ` (the exit rate of a mark and its radius), the
exponent of `exists_mem_powerOneMarginalImage_ge_of_coupling_add_character` is

`X = ∑ G τ * l τ + ∑ v_p(l τ !) - ∑ v_p(V τ !) - ∑ v_p(l₂ τ !) - |V| - |U| / (p - 1)`:

the character baseline `∑ G τ * l τ`, the factorials, and for each coupling a gain `1` at the
target and `1 / (p - 1)` per unit of source degree. The H.1 bound is this `X` against the exit sum
plus the error envelope, for the allocation of the regime. -/
theorem exists_mem_powerOneMarginalImage_ge_of_exitRates {D : New.Data P}
    {p : ℕ} [hp : Fact p.Prime] [New.PadicPlace p] (hp3 : 3 ≤ p)
    (TM : ERH.ThetaModel P D.towerExp)
    (hU0 : ‖(New.ιₚ (TM.K.val (MvPowerSeries.constantCoeff TM.U)) : ℂ_[p])‖ = 1)
    {Ψ₁ Ψ₂ : MvPowerSeries (D.Φ × Fin 5) ℂ_[p]}
    (hΨ₁ : IsFiveCopyFormalElem (D := D) TM Ψ₁) (hΨ₂ : IsFiveCopyFormalElem (D := D) TM Ψ₂)
    {c₁ c₂ b : Fin 5 → ℂ_[p]} (hc₁ : ∀ r : Fin 5, ‖c₁ r‖ ≤ 1) (hc₂ : ∀ r : Fin 5, ‖c₂ r‖ ≤ 1)
    (hb : ∀ r : Fin 5, ‖b r‖ ≤ 1)
    {t : D.Φ → ℂ_[p]} {ρ : D.Φ → ℝ} (ht_norm : ∀ i : D.Φ, ‖t i‖ = (p : ℝ) ^ (-ρ i))
    {κ₀ : ℂ_[p]} (hκ_norm : ‖κ₀‖ = (p : ℝ) ^ (1 - 1 / ((p : ℝ) - 1)))
    {A : D.Φ → MvPowerSeries (D.Φ ⊕ D.Φ) (New.valRingCp p)}
    (hP0 :
      let twoVarSubst : D.Φ × Fin 5 → MvPowerSeries (D.Φ ⊕ D.Φ) ℂ_[p] :=
        fun y ↦ c₁ y.2 • MvPowerSeries.X (Sum.inl y.1) + c₂ y.2 • MvPowerSeries.X (Sum.inr y.1)
      evalYZero ((Ψ₁.subst twoVarSubst).rescale (Sum.elim t t)) = 1)
    (hderiv :
      let twoVarSubst : D.Φ × Fin 5 → MvPowerSeries (D.Φ ⊕ D.Φ) ℂ_[p] :=
        fun y ↦ c₁ y.2 • MvPowerSeries.X (Sum.inl y.1) + c₂ y.2 • MvPowerSeries.X (Sum.inr y.1)
      ∀ j : D.Φ,
        MvPowerSeries.pderiv (Sum.inr j) ((Ψ₁.subst twoVarSubst).rescale (Sum.elim t t)) =
          κ₀ • ((A j).map (algebraMap (New.valRingCp p) ℂ_[p]) *
            (Ψ₁.subst twoVarSubst).rescale (Sum.elim t t)))
    {a : D.Φ → ℂ_[p]} {G : D.Φ → ℝ} (ha_norm : ∀ τ : D.Φ, ‖a τ‖ = (p : ℝ) ^ (-G τ))
    (hGρ : ∀ τ : D.Φ, G τ = 1 / ((p : ℝ) - 1) - ρ τ)
    (hchar :
      let diagSubst : D.Φ × Fin 5 → MvPowerSeries D.Φ ℂ_[p] :=
        fun y ↦ b y.2 • MvPowerSeries.X y.1
      ∀ l₂ : D.Φ →₀ ℕ, MvPowerSeries.coeff l₂ (Ψ₂.subst diagSubst) =
        (∏ τ : D.Φ, a τ ^ l₂ τ) / ((∏ τ : D.Φ, (l₂ τ).factorial : ℕ) : ℂ_[p]))
    (l : D.Φ → ℕ) (V l₂ : D.Φ →₀ ℕ) (α : D.Φ → D.Φ →₀ ℕ)
    (hα : ∀ j ∈ V.support, IsLeastDegUnitModMax (evalYZero (A j)) (α j))
    (hl_split : ∀ τ : D.Φ, (∑ j ∈ V.support, V j • α j) τ + V τ + l₂ τ = l τ) :
    ∃ (v : MarginalIdx D.Φ l → ℂ_[p]) (α' : MarginalIdx D.Φ l),
      v ∈ powerOneMarginalImage (D := D) TM l ∧
      (p : ℝ) ^ (-(∑ τ : D.Φ, G τ * (l τ : ℝ) +
          ∑ τ : D.Φ, (padicValNat p (l τ).factorial : ℝ) -
          ∑ τ : D.Φ, (padicValNat p (V τ).factorial : ℝ) -
          ∑ τ : D.Φ, (padicValNat p (l₂ τ).factorial : ℝ) -
          ∑ τ : D.Φ, (V τ : ℝ) -
          (∑ i : D.Φ, ((∑ j ∈ V.support, V j • α j) i : ℝ)) / ((p : ℝ) - 1))) ≤ ‖v α'‖ := by
  obtain ⟨v, α', hv, hge⟩ := exists_mem_powerOneMarginalImage_ge_of_coupling_add_character hp3 TM
    hU0 hΨ₁ hΨ₂ hc₁ hc₂ hb ht_norm hκ_norm hP0 hderiv ha_norm hchar l V l₂ α hα hl_split
  refine ⟨v, α', hv, le_trans (le_of_eq ?_) hge⟩
  congr 2
  have h_deg : (V.degree : ℝ) = ∑ τ : D.Φ, (V τ : ℝ) := by
    rw [Finsupp.degree_eq_sum, Nat.cast_sum]
  have h_l (τ : D.Φ) : (l τ : ℝ) =
      ((∑ j ∈ V.support, V j • α j) τ : ℝ) + (V τ : ℝ) + (l₂ τ : ℝ) := by
    rw [← hl_split τ]
    push_cast
    ring
  have h_ρ : ∑ i : D.Φ, ρ i * (((∑ j ∈ V.support, V j • α j) i + V i : ℕ) : ℝ) =
      (∑ i : D.Φ, ((∑ j ∈ V.support, V j • α j) i : ℝ) + ∑ i : D.Φ, (V i : ℝ)) /
          ((p : ℝ) - 1) -
        (∑ i : D.Φ, G i * ((∑ j ∈ V.support, V j • α j) i : ℝ) + ∑ i : D.Φ, G i * (V i : ℝ)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.sum_div,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hGρ i]
    push_cast
    ring
  have h_G : ∑ τ : D.Φ, G τ * (l τ : ℝ) =
      ∑ i : D.Φ, G i * ((∑ j ∈ V.support, V j • α j) i : ℝ) + ∑ i : D.Φ, G i * (V i : ℝ) +
        ∑ τ : D.Φ, G τ * (l₂ τ : ℝ) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [h_l τ]
    ring
  rw [h_deg, h_ρ, h_G]
  ring

/-! ## Direct large-prime H.1 allocations (`p > D.k`, eq. (12) of `h1-full-proof-audit.md`) -/

section LargePrimeDirectAllocation

/-- Exact Legendre recursion `padicValNat p m ! = m / p + padicValNat p (m / p)!`. -/
lemma padicValNat_factorial_eq_div_add {p : ℕ} [hp : Fact p.Prime] (m : ℕ) :
    padicValNat p m.factorial = m / p + padicValNat p (m / p).factorial := by
  have hp1_pos : 0 < p - 1 := Nat.sub_pos_of_lt hp.out.one_lt
  have h1 : (p - 1) * padicValNat p m.factorial = m - (p.digits m).sum := by
    rw [Nat.padicValNat_def, hp.out.sub_one_mul_multiplicity_factorial]
  have h2 : (p - 1) * padicValNat p (m / p).factorial = m / p - (p.digits (m / p)).sum := by
    rw [Nat.padicValNat_def, hp.out.sub_one_mul_multiplicity_factorial]
  have hdig : (p.digits m).sum = m % p + (p.digits (m / p)).sum := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · rw [Nat.digits_def' hp.out.one_lt hm, List.sum_cons]
  have hle1 : (p.digits m).sum ≤ m := Nat.digit_sum_le p m
  have hle2 : (p.digits (m / p)).sum ≤ m / p := Nat.digit_sum_le p (m / p)
  have hdivmod : p * (m / p) + m % p = m := Nat.div_add_mod m p
  have hmul_eq : (p - 1) * padicValNat p m.factorial =
      (p - 1) * (m / p + padicValNat p (m / p).factorial) := by
    rw [h1, mul_add, h2]
    have hpm : (p - 1) * (m / p) + m / p = p * (m / p) := by
      have : p - 1 + 1 = p := Nat.sub_add_cancel hp.out.pos
      calc (p - 1) * (m / p) + m / p = (p - 1 + 1) * (m / p) := by ring
        _ = p * (m / p) := by rw [this]
    omega
  exact Nat.eq_of_mul_eq_mul_left hp1_pos hmul_eq

/-- Legendre upper bound `(padicValNat p m ! : ℝ) ≤ (m : ℝ) / ((p : ℝ) - 1)`. -/
lemma padicValNat_factorial_le_div {p : ℕ} [hp : Fact p.Prime] (m : ℕ) :
    (padicValNat p m.factorial : ℝ) ≤ (m : ℝ) / ((p : ℝ) - 1) := by
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (1 : ℝ) < p := mod_cast hp.out.one_lt; linarith
  rw [le_div_iff₀' hp1_pos]
  have h1 : (p - 1) * padicValNat p m.factorial ≤ m := by
    rw [Nat.padicValNat_def, hp.out.sub_one_mul_multiplicity_factorial]
    exact Nat.sub_le _ _
  have h1r : ((p - 1 : ℕ) : ℝ) * (padicValNat p m.factorial : ℝ) ≤ (m : ℝ) := by exact_mod_cast h1
  rwa [Nat.cast_pred hp.out.pos] at h1r

/-- For any `Q ≤ m`, `(m - Q)! * ∏_{a ∈ Icc 1 Q} (m - Q + a) = m !`. -/
lemma factorial_sub_mul_prod_Icc {m Q : ℕ} (hQ : Q ≤ m) :
    (m - Q).factorial * ∏ a ∈ Finset.Icc 1 Q, (m - Q + a) = m.factorial := by
  have hgen : ∀ k ≤ Q, (m - Q).factorial * ∏ a ∈ Finset.Icc 1 k, (m - Q + a) =
      (m - Q + k).factorial := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
      rw [hIcc, Finset.prod_insert hnot, mul_left_comm, ih (by omega),
        show m - Q + (k + 1) = (m - Q + k) + 1 by omega, Nat.factorial_succ]
  simpa [Nat.sub_add_cancel hQ] using hgen Q le_rfl

/-- Exact reserve-product valuation identity for `h1ReserveCount D ≤ l τ`:
`v_p((l τ)!) = v_p((l τ - h1ReserveCount D)!) + v_p(h1ReserveProd D l τ)`. -/
lemma padicValNat_factorial_eq_sub_add_h1ReserveProd (D : New.Data P) {p : ℕ} [hp : Fact p.Prime]
    (l : D.Φ → ℕ) (τ : D.Φ) (hQ : h1ReserveCount D ≤ l τ) :
    padicValNat p (l τ).factorial =
      padicValNat p (l τ - h1ReserveCount D).factorial +
        padicValNat p (h1ReserveProd D l τ) := by
  have hmul : (l τ - h1ReserveCount D).factorial * h1ReserveProd D l τ = (l τ).factorial :=
    factorial_sub_mul_prod_Icc hQ
  rw [Nat.padicValNat_def, Nat.padicValNat_def, Nat.padicValNat_def,
    ← Nat.factorization_def _ hp.out, ← Nat.factorization_def _ hp.out,
    ← Nat.factorization_def _ hp.out, ← hmul,
    Nat.factorization_mul (Nat.factorial_ne_zero _) (h1ReserveProd_pos D l τ).ne',
    Finsupp.add_apply]

private lemma constantCoeff_subst_zero {σ τ R : Type*} [Finite σ] [CommRing R]
    (f : MvPowerSeries σ R) :
    MvPowerSeries.constantCoeff (f.subst (0 : σ → MvPowerSeries τ R)) =
      MvPowerSeries.constantCoeff f := by
  classical
  rw [MvPowerSeries.constantCoeff_subst (MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ ↦ rfl),
    finsum_eq_single _ (0 : σ →₀ ℕ)]
  · simp [MvPowerSeries.coeff_zero_eq_constantCoeff]
  · intro d hd
    have hne : d.support.Nonempty := Finsupp.support_nonempty_iff.2 hd
    obtain ⟨s, hs⟩ := hne
    have h0 : d.prod (fun _ e ↦ (0 : MvPowerSeries τ R) ^ e) = 0 := by
      rw [Finsupp.prod]
      exact Finset.prod_eq_zero hs (zero_pow (Finsupp.mem_support_iff.1 hs))
    simp [h0]

/-- **Direct very-large-prime attainment (`p > 2 * D.natB`):**
when `2 * D.natB < p`, `‖TM.U(0)‖ = 1`, and `TM.X` has an integral linear-part Jacobian with unit
determinant, the lowest-term five-copy element achieves `1 ≤ ‖v α'‖` directly in
`powerOneMarginalImage TM l` (with zero couplings, zero character, and zero cyclic charts),
discharging the `p > 2 * D.natB` branch of `h1ErrorEnvelope` (`E_p = 0`). -/
theorem exists_mem_powerOneMarginalImage_norm_ge_one_of_gt_two_mul_natB {D : New.Data P}
    {p : ℕ} [hp : Fact p.Prime] [New.PadicPlace p]
    (TM : ERH.ThetaModel P D.towerExp) {l : D.Φ → ℕ}
    (hl : ∀ τ : D.Φ, (D.weight τ : ℝ) ≤ l τ ∧ (l τ : ℝ) ≤ D.weight τ + D.x ^ 42)
    (hp_gt : 2 * D.natB < p)
    (hU0 : ‖(New.ιₚ (TM.K.val (MvPowerSeries.constantCoeff TM.U)) : ℂ_[p])‖ = 1)
    (hX_int : ∀ τ τ' : D.Φ, ‖MvPowerSeries.coeff (Finsupp.single τ' 1)
      ((TM.X τ).map (New.ιₚ.comp TM.K.val.toRingHom))‖ ≤ 1)
    (hX_det : ‖(Matrix.of fun τ τ' : D.Φ ↦ MvPowerSeries.coeff (Finsupp.single τ' 1)
      ((TM.X τ).map (New.ιₚ.comp TM.K.val.toRingHom))).det‖ = 1) :
    ∃ (v : MarginalIdx D.Φ l → ℂ_[p]) (α' : MarginalIdx D.Φ l),
      v ∈ powerOneMarginalImage (D := D) TM l ∧ (1 : ℝ) ≤ ‖v α'‖ := by
  classical
  let lF : D.Φ →₀ ℕ := Finsupp.equivFunOnFinite.symm l
  let U₁ : MvPowerSeries D.Φ ℂ_[p] := TM.U.map (New.ιₚ.comp TM.K.val.toRingHom)
  let Ψ₁ : MvPowerSeries (D.Φ × Fin 5) ℂ_[p] :=
    ∏ r : Fin 5, MvPowerSeries.rename (fun τ : D.Φ ↦ (τ, r)) U₁
  have hΨ₁ : IsFiveCopyFormalElem (D := D) TM Ψ₁ := by
    refine ⟨1, ?_⟩
    have hX5 : MvPowerSeries.HasSubst (fun y : D.Φ × Fin 5 ↦
        MvPowerSeries.rename (fun τ' ↦ (τ', y.2)) ((TM.X y.1).map (New.ιₚ.comp TM.K.val.toRingHom))) :=
      MvPowerSeries.hasSubst_of_constantCoeff_zero fun y ↦ by
        rw [MvPowerSeries.constantCoeff_rename, MvPowerSeries.constantCoeff_map, TM.hX₀, map_zero]
    rw [map_one, ← MvPowerSeries.substAlgHom_apply hX5, map_one, mul_one]
  obtain ⟨Ψ₂, hΨ₂, hΨ₂_one⟩ := exists_fiveCopyFormalElem_lowestTerm TM hU0 hX_int hX_det lF
  have hl_split : ∀ τ : D.Φ, (0 : D.Φ →₀ ℕ) τ + (0 : D.Φ →₀ ℕ) τ + lF τ = l τ := fun τ ↦ by
    simp [lF]
  obtain ⟨v, α', hv, hge⟩ := exists_mem_powerOneMarginalImage_ge_of_fivePlusFive TM l
    (0 : D.Φ →₀ ℕ) (0 : D.Φ →₀ ℕ) lF hl_split hΨ₁ hΨ₂ (c₁ := fun _ ↦ 0) (c₂ := fun _ ↦ 0)
    (b := fun _ ↦ 1) (fun _ ↦ by simp) (fun _ ↦ by simp) (fun _ ↦ by simp)
  refine ⟨v, α', hv, le_trans ?_ hge⟩
  -- `‖coeff 0 (Ψ₁.subst 0)‖ = ‖U₁(0)‖^5 = 1`, `‖coeff lF (Ψ₂.subst diag)‖ = 1`, `‖∏ (l τ)!‖ = 1`.
  have hΨ₁_const : ‖MvPowerSeries.coeff (Finsupp.sumElim (0 : D.Φ →₀ ℕ) (0 : D.Φ →₀ ℕ))
      (Ψ₁.subst fun y : D.Φ × Fin 5 ↦
        (0 : ℂ_[p]) • (MvPowerSeries.X (Sum.inl y.1) : MvPowerSeries (D.Φ ⊕ D.Φ) ℂ_[p]) +
        (0 : ℂ_[p]) • MvPowerSeries.X (Sum.inr y.1))‖ = 1 := by
    have h0_eq : Finsupp.sumElim (0 : D.Φ →₀ ℕ) (0 : D.Φ →₀ ℕ) = 0 := by
      ext x; cases x <;> simp
    have hfun0 : (fun y : D.Φ × Fin 5 ↦
        (0 : ℂ_[p]) • (MvPowerSeries.X (Sum.inl y.1) : MvPowerSeries (D.Φ ⊕ D.Φ) ℂ_[p]) +
        (0 : ℂ_[p]) • MvPowerSeries.X (Sum.inr y.1)) = 0 := funext fun _ ↦ by simp
    rw [h0_eq, hfun0, MvPowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_subst_zero, map_prod]
    simp only [MvPowerSeries.constantCoeff_rename, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, norm_pow]
    have hU₁ : ‖MvPowerSeries.constantCoeff U₁‖ = 1 := by
      simpa [U₁, MvPowerSeries.constantCoeff_map] using hU0
    rw [hU₁, one_pow]
  have hfact_one : ‖((∏ τ : D.Φ, (l τ).factorial : ℕ) : ℂ_[p])‖ = 1 := by
    rw [Nat.cast_prod, norm_prod]
    refine Finset.prod_eq_one fun τ _ ↦ ?_
    have hl_le : l τ ≤ 2 * D.natB := by
      have h1 : (D.weight τ : ℝ) ≤ D.b := D.weight_le_b τ
      have h2 : D.x ^ 42 ≤ D.b := D.le_of_hasLogBound
      have h3 : (l τ : ℝ) ≤ 2 * (D.natB : ℝ) := by
        rw [D.cast_natB]; linarith [(hl τ).2]
      exact_mod_cast h3
    have hlt : l τ < p := lt_of_le_of_lt hl_le hp_gt
    have hndvd : ¬p ∣ (l τ).factorial := fun h ↦ not_le_of_gt hlt (hp.out.dvd_factorial.1 h)
    have hcop : Nat.Coprime p (l τ).factorial := hp.out.coprime_iff_not_dvd.2 hndvd
    have h1 := PadicComplex.norm_extends' p (((l τ).factorial : ℕ) : ℚ_[p])
    simpa [Padic.norm_natCast_eq_one_iff.2 hcop] using h1
  rw [hU0, one_pow, one_mul, hfact_one, one_mul, hΨ₁_const, one_mul, hΨ₂_one]

/-- **Direct large-prime attainment (`D.k < p ≤ 2 * D.natB`, no step-1 exit on `D.bPlaces`):**
when `1 ∉ S_ex τ` for every `τ ∈ D.bPlaces` (e.g. `q_base` splits in `P.F`), the pure five-copy
character element (`V = 0`, `l₂ = l`) directly attains
`p ^ (-(h_exit + h1ErrorEnvelope D S_bad l p)) ≤ ‖v α'‖` for any `0 ≤ h_exit`. -/
theorem exists_mem_powerOneMarginalImage_ge_of_largePrime_noFirstExit {D : New.Data P}
    {p : ℕ} [hp : Fact p.Prime] [New.PadicPlace p]
    (TM : ERH.ThetaModel P D.towerExp) {S_bad : Finset ℕ} {l : D.Φ → ℕ}
    (hl : ∀ τ : D.Φ, (D.weight τ : ℝ) ≤ l τ ∧ (l τ : ℝ) ≤ D.weight τ + D.x ^ 42)
    (hkp : D.k < p) (hp_le : p ≤ 2 * D.natB) (hp_notS : p ∉ S_bad)
    (hU0 : ‖(New.ιₚ (TM.K.val (MvPowerSeries.constantCoeff TM.U)) : ℂ_[p])‖ = 1)
    {S_ex : D.Φ → Set ℕ} (hS0 : ∀ τ, 0 ∉ S_ex τ) (hno1 : ∀ τ ∈ D.bPlaces, 1 ∉ S_ex τ)
    {Ψ₂ : MvPowerSeries (D.Φ × Fin 5) ℂ_[p]} (hΨ₂ : IsFiveCopyFormalElem (D := D) TM Ψ₂)
    {b : Fin 5 → ℂ_[p]} (hb : ∀ r : Fin 5, ‖b r‖ ≤ 1)
    (hchar :
      let diagSubst : D.Φ × Fin 5 → MvPowerSeries D.Φ ℂ_[p] :=
        fun y ↦ b y.2 • MvPowerSeries.X y.1
      (p : ℝ) ^ (-∑ τ : D.Φ,
          (∑' n : ℕ, (S_ex τ).indicator (fun n ↦ ((p : ℝ)⁻¹) ^ n) n) * (l τ : ℝ)) ≤
        ‖((∏ τ : D.Φ, (l τ).factorial : ℕ) : ℂ_[p]) *
          MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm l) (Ψ₂.subst diagSubst)‖)
    {h_exit : ℝ} (h_exit_nn : 0 ≤ h_exit) :
    ∃ (v : MarginalIdx D.Φ l → ℂ_[p]) (α' : MarginalIdx D.Φ l),
      v ∈ powerOneMarginalImage (D := D) TM l ∧
      (p : ℝ) ^ (-(h_exit + h1ErrorEnvelope D S_bad l p)) ≤ ‖v α'‖ := by
  classical
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.2 hp.out.pos
  have hp_gt1 : (1 : ℝ) < p := mod_cast hp.out.one_lt
  have hpm1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  let lF : D.Φ →₀ ℕ := Finsupp.equivFunOnFinite.symm l
  let U₁ : MvPowerSeries D.Φ ℂ_[p] := TM.U.map (New.ιₚ.comp TM.K.val.toRingHom)
  let Ψ₁ : MvPowerSeries (D.Φ × Fin 5) ℂ_[p] :=
    ∏ r : Fin 5, MvPowerSeries.rename (fun τ : D.Φ ↦ (τ, r)) U₁
  have hΨ₁ : IsFiveCopyFormalElem (D := D) TM Ψ₁ := by
    refine ⟨1, ?_⟩
    have hX5 : MvPowerSeries.HasSubst (fun y : D.Φ × Fin 5 ↦
        MvPowerSeries.rename (fun τ' ↦ (τ', y.2)) ((TM.X y.1).map (New.ιₚ.comp TM.K.val.toRingHom))) :=
      MvPowerSeries.hasSubst_of_constantCoeff_zero fun y ↦ by
        rw [MvPowerSeries.constantCoeff_rename, MvPowerSeries.constantCoeff_map, TM.hX₀, map_zero]
    rw [map_one, ← MvPowerSeries.substAlgHom_apply hX5, map_one, mul_one]
  have hl_split : ∀ τ : D.Φ, (0 : D.Φ →₀ ℕ) τ + (0 : D.Φ →₀ ℕ) τ + lF τ = l τ := fun τ ↦ by
    simp [lF]
  obtain ⟨v, α', hv, hge⟩ := exists_mem_powerOneMarginalImage_ge_of_fivePlusFive TM l
    (0 : D.Φ →₀ ℕ) (0 : D.Φ →₀ ℕ) lF hl_split hΨ₁ hΨ₂ (c₁ := fun _ ↦ 0) (c₂ := fun _ ↦ 0)
    (b := b) (fun _ ↦ by simp) (fun _ ↦ by simp) hb
  have hΨ₁_const : ‖MvPowerSeries.coeff (Finsupp.sumElim (0 : D.Φ →₀ ℕ) (0 : D.Φ →₀ ℕ))
      (Ψ₁.subst fun y : D.Φ × Fin 5 ↦
        (0 : ℂ_[p]) • (MvPowerSeries.X (Sum.inl y.1) : MvPowerSeries (D.Φ ⊕ D.Φ) ℂ_[p]) +
        (0 : ℂ_[p]) • MvPowerSeries.X (Sum.inr y.1))‖ = 1 := by
    have h0_eq : Finsupp.sumElim (0 : D.Φ →₀ ℕ) (0 : D.Φ →₀ ℕ) = 0 := by
      ext x; cases x <;> simp
    have hfun0 : (fun y : D.Φ × Fin 5 ↦
        (0 : ℂ_[p]) • (MvPowerSeries.X (Sum.inl y.1) : MvPowerSeries (D.Φ ⊕ D.Φ) ℂ_[p]) +
        (0 : ℂ_[p]) • MvPowerSeries.X (Sum.inr y.1)) = 0 := funext fun _ ↦ by simp
    rw [h0_eq, hfun0, MvPowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_subst_zero, map_prod]
    simp only [MvPowerSeries.constantCoeff_rename, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, norm_pow]
    have hU₁ : ‖MvPowerSeries.constantCoeff U₁‖ = 1 := by
      simpa [U₁, MvPowerSeries.constantCoeff_map] using hU0
    rw [hU₁, one_pow]
  let G (τ : D.Φ) : ℝ := ∑' n : ℕ, (S_ex τ).indicator (fun n ↦ ((p : ℝ)⁻¹) ^ n) n
  have hchar_norm : (p : ℝ) ^ (-∑ τ : D.Φ, G τ * (l τ : ℝ)) ≤
      ‖((∏ τ : D.Φ, (l τ).factorial : ℕ) : ℂ_[p])‖ *
        ‖MvPowerSeries.coeff lF (Ψ₂.subst fun y : D.Φ × Fin 5 ↦
          b y.2 • (MvPowerSeries.X y.1 : MvPowerSeries D.Φ ℂ_[p]))‖ := by
    simpa only [norm_mul, G, lF] using hchar
  rw [hU0, one_pow, one_mul, mul_assoc, hΨ₁_const, one_mul] at hge
  refine ⟨v, α', hv, ((Real.rpow_le_rpow_of_exponent_le hp_gt1.le (neg_le_neg ?_)).trans
    hchar_norm).trans hge⟩
  -- Bound `G τ` by `1 / (p * (p - 1))` on `D.bPlaces` and `1 / (p - 1)` off `D.bPlaces`.
  have h_geom : Summable fun n : ℕ ↦ ((p : ℝ)⁻¹) ^ n :=
    summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp_gt1)
  have h_sum1 : (∑' n : ℕ, if 1 ≤ n then ((p : ℝ)⁻¹) ^ n else 0) = 1 / ((p : ℝ) - 1) := by
    have h1 := h_geom.sum_add_tsum_nat_add 1
    rw [Finset.sum_range_one, pow_zero] at h1
    have h2 : (∑' n : ℕ, if 1 ≤ n then ((p : ℝ)⁻¹) ^ n else 0) =
        ∑' n : ℕ, ((p : ℝ)⁻¹) ^ (n + 1) := by
      have hs : Summable fun n : ℕ ↦ if 1 ≤ n then ((p : ℝ)⁻¹) ^ n else 0 :=
        h_geom.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
          (fun _ ↦ by split_ifs; exact le_rfl; positivity)
      have hsp := hs.sum_add_tsum_nat_add 1
      rw [Finset.sum_range_one] at hsp
      simp only [show ¬(1 ≤ 0) by omega, ↓reduceIte, zero_add] at hsp
      rw [← hsp]
      exact tsum_congr fun n ↦ by simp
    rw [h2]
    have htot := tsum_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp_gt1)
    have h_sub : ∑' n : ℕ, ((p : ℝ)⁻¹) ^ (n + 1) = (1 - (p : ℝ)⁻¹)⁻¹ - 1 := by linarith
    rw [h_sub]; field_simp [hp_pos.ne', hpm1_pos.ne']; ring
  have h_sum2 : (∑' n : ℕ, if 2 ≤ n then ((p : ℝ)⁻¹) ^ n else 0) =
      1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
    have h2 : (∑' n : ℕ, if 2 ≤ n then ((p : ℝ)⁻¹) ^ n else 0) =
        (p : ℝ)⁻¹ * (∑' n : ℕ, if 1 ≤ n then ((p : ℝ)⁻¹) ^ n else 0) := by
      have hs2 : Summable fun n : ℕ ↦ if 2 ≤ n then ((p : ℝ)⁻¹) ^ n else 0 :=
        h_geom.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
          (fun _ ↦ by split_ifs; exact le_rfl; positivity)
      have hs1 : Summable fun n : ℕ ↦ if 1 ≤ n then ((p : ℝ)⁻¹) ^ n else 0 :=
        h_geom.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
          (fun _ ↦ by split_ifs; exact le_rfl; positivity)
      have hsp := hs2.sum_add_tsum_nat_add 1
      rw [Finset.sum_range_one] at hsp
      simp only [show ¬(2 ≤ 0) by omega, ↓reduceIte, zero_add] at hsp
      rw [← hsp, ← tsum_mul_left]
      refine tsum_congr fun n ↦ ?_
      by_cases hn : 1 ≤ n
      · have hn2 : 2 ≤ n + 1 := by omega
        rw [ite_eq_left hn2, ite_eq_left hn, pow_succ']
      · have hn2 : ¬(2 ≤ n + 1) := by omega
        rw [ite_eq_right hn2, ite_eq_right hn, mul_zero]
    rw [h2, h_sum1]; field_simp [hp_pos.ne', hpm1_pos.ne']
  have hG_le1 (τ : D.Φ) : G τ ≤ 1 / ((p : ℝ) - 1) := by
    rw [← h_sum1]
    refine Summable.tsum_le_tsum (fun n ↦ ?_)
      (h_geom.of_nonneg_of_le (fun n ↦ by by_cases h : n ∈ S_ex τ <;> simp [h])
        (fun n ↦ by by_cases h : n ∈ S_ex τ <;> simp [h]))
      (h_geom.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
        (fun _ ↦ by split_ifs; exact le_rfl; positivity))
    by_cases hn : n ∈ S_ex τ
    · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero fun h0 ↦ hS0 τ (h0 ▸ hn)
      rw [Set.indicator_of_mem hn, ite_eq_left hn1]
    · rw [Set.indicator_of_notMem hn]; split_ifs <;> positivity
  have hG_le2 (τ : D.Φ) (hτ : τ ∈ D.bPlaces) : G τ ≤ 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
    rw [← h_sum2]
    refine Summable.tsum_le_tsum (fun n ↦ ?_)
      (h_geom.of_nonneg_of_le (fun n ↦ by by_cases h : n ∈ S_ex τ <;> simp [h])
        (fun n ↦ by by_cases h : n ∈ S_ex τ <;> simp [h]))
      (h_geom.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
        (fun _ ↦ by split_ifs; exact le_rfl; positivity))
    by_cases hn : n ∈ S_ex τ
    · have hn0 : n ≠ 0 := fun h0 ↦ hS0 τ (h0 ▸ hn)
      have hn1 : n ≠ 1 := fun h1 ↦ hno1 τ hτ (h1 ▸ hn)
      have hn2 : 2 ≤ n := by omega
      rw [Set.indicator_of_mem hn, ite_eq_left hn2]
    · rw [Set.indicator_of_notMem hn]; split_ifs <;> positivity
  have hterm (τ : D.Φ) : G τ * (l τ : ℝ) ≤
      ((D.offWeight : ℝ) + D.x ^ 42) / ((p : ℝ) - 1) +
        (D.b + D.x ^ 42) / ((p : ℝ) * ((p : ℝ) - 1)) := by
    have hnn1 : 0 ≤ ((D.offWeight : ℝ) + D.x ^ 42) / ((p : ℝ) - 1) := by positivity
    have hnn2 : 0 ≤ (D.b + D.x ^ 42) / ((p : ℝ) * ((p : ℝ) - 1)) := by positivity
    have hG_nn : 0 ≤ G τ := tsum_nonneg fun n ↦ by by_cases h : n ∈ S_ex τ <;> simp [h]
    by_cases hτ : τ ∈ D.bPlaces
    · have hl_b : (l τ : ℝ) ≤ D.b + D.x ^ 42 := by
        have hwt : (D.weight τ : ℝ) = D.b := by
          rw [D.weight_eq, ite_eq_left hτ, D.cast_natB]
        linarith [(hl τ).2]
      have h1 : G τ * (l τ : ℝ) ≤ (D.b + D.x ^ 42) / ((p : ℝ) * ((p : ℝ) - 1)) := by
        calc G τ * (l τ : ℝ) ≤ (1 / ((p : ℝ) * ((p : ℝ) - 1))) * (D.b + D.x ^ 42) :=
              mul_le_mul (hG_le2 τ hτ) hl_b (Nat.cast_nonneg _) (by positivity)
          _ = (D.b + D.x ^ 42) / ((p : ℝ) * ((p : ℝ) - 1)) := by ring
      linarith
    · have hl_o : (l τ : ℝ) ≤ (D.offWeight : ℝ) + D.x ^ 42 := by
        have hwt : D.weight τ = D.offWeight := by rw [D.weight_eq, ite_eq_right hτ]; rfl
        have h2 := (hl τ).2
        rwa [hwt] at h2
      have h1 : G τ * (l τ : ℝ) ≤ ((D.offWeight : ℝ) + D.x ^ 42) / ((p : ℝ) - 1) := by
        calc G τ * (l τ : ℝ) ≤ (1 / ((p : ℝ) - 1)) * ((D.offWeight : ℝ) + D.x ^ 42) :=
              mul_le_mul (hG_le1 τ) hl_o (Nat.cast_nonneg _) (by positivity)
          _ = ((D.offWeight : ℝ) + D.x ^ 42) / ((p : ℝ) - 1) := by ring
      linarith
  have hsum_le : ∑ τ : D.Φ, G τ * (l τ : ℝ) ≤
      (D.f : ℝ) * ((D.offWeight : ℝ) + D.x ^ 42) / ((p : ℝ) - 1) +
        (D.f : ℝ) * (D.b + D.x ^ 42) / ((p : ℝ) * ((p : ℝ) - 1)) := by
    calc ∑ τ : D.Φ, G τ * (l τ : ℝ)
        ≤ ∑ _τ : D.Φ, (((D.offWeight : ℝ) + D.x ^ 42) / ((p : ℝ) - 1) +
            (D.b + D.x ^ 42) / ((p : ℝ) * ((p : ℝ) - 1))) :=
          Finset.sum_le_sum fun τ _ ↦ hterm τ
      _ = (D.f : ℝ) * (((D.offWeight : ℝ) + D.x ^ 42) / ((p : ℝ) - 1) +
            (D.b + D.x ^ 42) / ((p : ℝ) * ((p : ℝ) - 1))) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = _ := by ring
  have hp_mem : p ∈ (Finset.Icc 2 (2 * D.natB)).filter Nat.Prime :=
    Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hp.out.two_le, hp_le⟩, hp.out⟩
  have hnot_le : ¬p ≤ D.k := not_le.2 hkp
  have henv : h1ErrorEnvelope D S_bad l p =
      2 * (∑ τ : D.Φ, (padicValNat p (h1ReserveProd D l τ) : ℝ)) +
        (D.f : ℝ) * ((D.offWeight : ℝ) + D.x ^ 42) / ((p : ℝ) - 1) +
        (D.f : ℝ) * (D.b + D.x ^ 42) / ((p : ℝ) * ((p : ℝ) - 1)) := by
    unfold h1ErrorEnvelope
    rw [ite_eq_right hp_notS, ite_eq_left hp_mem, ite_eq_right hnot_le]
  have hres_nn : 0 ≤ ∑ τ : D.Φ, (padicValNat p (h1ReserveProd D l τ) : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  linarith

/-- **Direct large-prime attainment (`D.k < p ≤ 2 * D.natB`, step-1 exit on `D.bPlaces`, eq. (12)):**
combining `exists_mem_powerOneMarginalImage_ge_of_coupling_add_lowestTerm` with the reserve-window
allocation `n τ = min ⌊(l τ - Q)/p⌋ (l (partner p 1 τ))` (`Q = h1ReserveCount D`), proves the exact
H.1 local attainment bound against the clipped Frobenius exit sum plus `h1ErrorEnvelope D S_bad l p`
with ZERO cyclic charts. -/
theorem exists_mem_powerOneMarginalImage_ge_of_largePrime_firstExit {D : New.Data P}
    {p : ℕ} [hp : Fact p.Prime] [New.PadicPlace p]
    (TM : ERH.ThetaModel P D.towerExp) {S_bad : Finset ℕ} {l : D.Φ → ℕ}
    (hl : ∀ τ : D.Φ, (D.weight τ : ℝ) ≤ l τ ∧ (l τ : ℝ) ≤ D.weight τ + D.x ^ 42)
    (hkp : D.k < p) (hp_le : p ≤ 2 * D.natB) (hp_notS : p ∉ S_bad)
    {S_ex : D.Φ → Set ℕ} (h1_mem : ∀ τ ∈ D.bPlaces, 1 ∈ S_ex τ)
    (hU0 : ‖(New.ιₚ (TM.K.val (MvPowerSeries.constantCoeff TM.U)) : ℂ_[p])‖ = 1)
    (hX_int : ∀ τ τ' : D.Φ, ‖MvPowerSeries.coeff (Finsupp.single τ' 1)
      ((TM.X τ).map (New.ιₚ.comp TM.K.val.toRingHom))‖ ≤ 1)
    (hX_det : ‖(Matrix.of fun τ τ' : D.Φ ↦ MvPowerSeries.coeff (Finsupp.single τ' 1)
      ((TM.X τ).map (New.ιₚ.comp TM.K.val.toRingHom))).det‖ = 1)
    {Ψ₁ : MvPowerSeries (D.Φ × Fin 5) ℂ_[p]} (hΨ₁ : IsFiveCopyFormalElem (D := D) TM Ψ₁)
    {c₁ c₂ : Fin 5 → ℂ_[p]} (hc₁ : ∀ r : Fin 5, ‖c₁ r‖ ≤ 1) (hc₂ : ∀ r : Fin 5, ‖c₂ r‖ ≤ 1)
    {t : D.Φ → ℂ_[p]} {ρ : D.Φ → ℝ} (ht_norm : ∀ i : D.Φ, ‖t i‖ = (p : ℝ) ^ (-ρ i))
    (hρ0 : ∀ i : D.Φ, 0 ≤ ρ i)
    {κ₀ : ℂ_[p]} (hκ_norm : ‖κ₀‖ = (p : ℝ) ^ (1 - 1 / ((p : ℝ) - 1)))
    {A : D.Φ → MvPowerSeries (D.Φ ⊕ D.Φ) (New.valRingCp p)}
    (hP0 :
      let twoVarSubst : D.Φ × Fin 5 → MvPowerSeries (D.Φ ⊕ D.Φ) ℂ_[p] :=
        fun y ↦ c₁ y.2 • MvPowerSeries.X (Sum.inl y.1) + c₂ y.2 • MvPowerSeries.X (Sum.inr y.1)
      evalYZero ((Ψ₁.subst twoVarSubst).rescale (Sum.elim t t)) = 1)
    (hderiv :
      let twoVarSubst : D.Φ × Fin 5 → MvPowerSeries (D.Φ ⊕ D.Φ) ℂ_[p] :=
        fun y ↦ c₁ y.2 • MvPowerSeries.X (Sum.inl y.1) + c₂ y.2 • MvPowerSeries.X (Sum.inr y.1)
      ∀ j : D.Φ,
        MvPowerSeries.pderiv (Sum.inr j) ((Ψ₁.subst twoVarSubst).rescale (Sum.elim t t)) =
          κ₀ • ((A j).map (algebraMap (New.valRingCp p) ℂ_[p]) *
            (Ψ₁.subst twoVarSubst).rescale (Sum.elim t t)))
    (hα_unit : ∀ τ ∈ D.bPlaces,
      IsLeastDegUnitModMax (evalYZero (A (P.partner D.towerExp p 1 τ))) (Finsupp.single τ p)) :
    ∃ (v : MarginalIdx D.Φ l → ℂ_[p]) (α' : MarginalIdx D.Φ l),
      v ∈ powerOneMarginalImage (D := D) TM l ∧
      (p : ℝ) ^ (-((∑ τ : D.Φ, ∑' n : ℕ, (S_ex τ).indicator
          (fun n ↦ ((D.weight τ : ℝ) / (p : ℝ) ^ n -
            (D.weight (P.partner D.towerExp p n τ) : ℝ))⁺) n) +
        h1ErrorEnvelope D S_bad l p)) ≤ ‖v α'‖ := by
  classical
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.2 hp.out.pos
  have hp_gt1 : (1 : ℝ) < p := mod_cast hp.out.one_lt
  have hpm1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hk_ge3 : 3 ≤ D.k := D.nat_le_of_hasLogBound
  have hp3 : 3 ≤ p := by omega
  have hK_pos : (0 : ℝ) < (D.k : ℝ) := by exact_mod_cast (show 0 < D.k by omega)
  let Q : ℕ := h1ReserveCount D
  have hQ_ge_real : 6 * D.b / (D.k : ℝ) ≤ (Q : ℝ) := Nat.le_ceil _
  have hH_le_Q : D.x ^ 42 ≤ (Q : ℝ) := by
    have h1 : D.x ^ 42 ≤ D.b / (D.k : ℝ) := D.le_of_hasLogBound
    have hb_nn : 0 ≤ D.b := (Real.exp_pos _).le
    have h6 : D.b / (D.k : ℝ) ≤ 6 * D.b / (D.k : ℝ) := by
      rw [mul_div_assoc]; nlinarith [div_nonneg hb_nn hK_pos.le]
    linarith
  have hQ_le_natB : Q ≤ D.natB := by
    have hk12 : (12 : ℝ) ≤ (D.k : ℝ) := D.le_of_hasLogBound
    have hb_pos : (0 : ℝ) < D.b := Real.exp_pos _
    have h6_le : 6 * D.b / (D.k : ℝ) ≤ D.b / 2 := by
      rw [div_le_div_iff₀ hK_pos (by norm_num : (0 : ℝ) < 2)]
      nlinarith
    have h1_le_b2 : (1 : ℝ) ≤ D.b / 2 := by
      have : (2 : ℝ) ≤ D.b := D.le_of_hasLogBound; linarith
    have hQ_le_b : (Q : ℝ) ≤ D.b := by
      have hceil : (Q : ℝ) < 6 * D.b / (D.k : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
      linarith
    exact_mod_cast (by rwa [← D.cast_natB] at hQ_le_b : (Q : ℝ) ≤ (D.natB : ℝ))
  let e_ptn : D.Φ ≃ D.Φ := Equiv.ofBijective (P.partner D.towerExp p 1) (D.partner_bijective p 1)
  have heptn_apply (τ : D.Φ) : e_ptn τ = P.partner D.towerExp p 1 τ := rfl
  let n_mult (τ : D.Φ) : ℕ :=
    if τ ∈ D.bPlaces then min ((l τ - Q) / p) (l (e_ptn τ)) else 0
  let V : D.Φ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j ↦ n_mult (e_ptn.symm j)
  let α : D.Φ → D.Φ →₀ ℕ := fun j ↦ Finsupp.single (e_ptn.symm j) p
  -- Check `U τ = p * n_mult τ`.
  have hU_apply (τ : D.Φ) : (∑ j ∈ V.support, V j • α j) τ = p * n_mult τ := by
    rw [Finsupp.finsetSum_apply]
    by_cases hVmem : e_ptn τ ∈ V.support
    · rw [Finset.sum_eq_single (e_ptn τ)]
      · simp [V, α, mul_comm]
      · intro j _ hj
        simp only [Finsupp.smul_apply, smul_eq_mul, α, Finsupp.single_apply]
        have hne : e_ptn.symm j ≠ τ := fun h ↦ hj (by rw [← h, Equiv.apply_symm_apply])
        rw [ite_eq_right hne, mul_zero]
      · intro h; exact absurd hVmem h
    · have h0 : n_mult τ = 0 := by
        have := Finsupp.notMem_support_iff.1 hVmem
        simpa [V] using this
      rw [h0, mul_zero]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      simp only [Finsupp.smul_apply, smul_eq_mul, α, Finsupp.single_apply]
      by_cases h : e_ptn.symm j = τ
      · subst h; rw [Equiv.apply_symm_apply] at hVmem; exact absurd hj hVmem
      · rw [ite_eq_right h, mul_zero]
  -- Check `n_mult σ ≤ Q` for every `σ : D.Φ`.
  have hn_le_Q (σ : D.Φ) : n_mult σ ≤ Q := by
    dsimp only [n_mult]
    split_ifs with hσ
    · refine (min_le_left _ _).trans ?_
      have hl_2b : (l σ : ℝ) ≤ 2 * D.b := by
        have h1 : (D.weight σ : ℝ) ≤ D.b := D.weight_le_b σ
        have h2 : D.x ^ 42 ≤ D.b := D.le_of_hasLogBound
        linarith [(hl σ).2]
      have hdiv_r : (((l σ - Q) / p : ℕ) : ℝ) ≤ (Q : ℝ) := by
        have h1 : (((l σ - Q) / p : ℕ) : ℝ) ≤ ((l σ - Q : ℕ) : ℝ) / (p : ℝ) :=
          Nat.cast_div_le
        have h2 : ((l σ - Q : ℕ) : ℝ) ≤ (l σ : ℝ) := by exact_mod_cast Nat.sub_le (l σ) Q
        have h3 : (l σ : ℝ) / (p : ℝ) ≤ 2 * D.b / (D.k : ℝ) := by
          calc (l σ : ℝ) / (p : ℝ) ≤ (2 * D.b) / (p : ℝ) :=
                div_le_div_of_nonneg_right hl_2b hp_pos.le
            _ ≤ (2 * D.b) / (D.k : ℝ) :=
                div_le_div_of_nonneg_left (by positivity) hK_pos (by exact_mod_cast hkp.le)
        have h4 : 2 * D.b / (D.k : ℝ) ≤ 6 * D.b / (D.k : ℝ) := by
          have hb_nn : 0 ≤ D.b := (Real.exp_pos _).le
          rw [mul_div_assoc, mul_div_assoc]; nlinarith [div_nonneg hb_nn hK_pos.le]
        linarith [div_le_div_of_nonneg_right h2 hp_pos.le]
      exact_mod_cast hdiv_r
    · exact Nat.zero_le _
  have hUV_le (τ : D.Φ) : (∑ j ∈ V.support, V j • α j) τ + V τ ≤ l τ := by
    rw [hU_apply τ]
    change p * n_mult τ + n_mult (e_ptn.symm τ) ≤ l τ
    by_cases hτ : τ ∈ D.bPlaces
    · have hQ_le_l : Q ≤ l τ := by
        have hwt : D.weight τ = D.natB := by rw [D.weight_eq, ite_eq_left hτ]
        have hlo : D.natB ≤ l τ := by exact_mod_cast (hwt ▸ (hl τ).1 : (D.natB : ℝ) ≤ l τ)
        exact hQ_le_natB.trans hlo
      have hU_le : p * n_mult τ ≤ l τ - Q := by
        have hn1 : n_mult τ ≤ (l τ - Q) / p := by simp [n_mult, hτ]
        exact (Nat.mul_le_mul_left p hn1).trans (Nat.mul_div_le _ _)
      have hV_le : n_mult (e_ptn.symm τ) ≤ Q := hn_le_Q _
      omega
    · have hU0' : n_mult τ = 0 := by simp [n_mult, hτ]
      rw [hU0', mul_zero, zero_add]
      dsimp only [n_mult]
      split_ifs
      · simp
      · exact Nat.zero_le _
  let l₂ : D.Φ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun τ ↦ l τ - ((∑ j ∈ V.support, V j • α j) τ + V τ)
  have hl_split : ∀ τ : D.Φ, (∑ j ∈ V.support, V j • α j) τ + V τ + l₂ τ = l τ := fun τ ↦ by
    dsimp only [l₂]
    rw [Finsupp.equivFunOnFinite_symm_apply_apply]
    exact Nat.add_sub_of_le (hUV_le τ)
  have hα_supp : ∀ j ∈ V.support, IsLeastDegUnitModMax (evalYZero (A j)) (α j) := by
    intro j hj
    have hne : n_mult (e_ptn.symm j) ≠ 0 := by
      have := Finsupp.mem_support_iff.1 hj
      simpa [V] using this
    have hmem : e_ptn.symm j ∈ D.bPlaces := by
      by_contra hnot
      exact hne (by simp [n_mult, hnot])
    simpa [α, ← heptn_apply] using hα_unit (e_ptn.symm j) hmem
  obtain ⟨v, α', hv, hge⟩ := exists_mem_powerOneMarginalImage_ge_of_coupling_add_lowestTerm hp3 TM
    hU0 hX_int hX_det hΨ₁ hc₁ hc₂ ht_norm hκ_norm hP0 hderiv l V l₂ α hα_supp hl_split
  refine ⟨v, α', hv, (Real.rpow_le_rpow_of_exponent_le hp_gt1.le (neg_le_neg ?_)).trans hge⟩
  -- Drop `- ∑ ρ i * (U i + V i) ≤ 0` and reindex `V` via `e_ptn`.
  have hρ_nn : 0 ≤ ∑ i : D.Φ, ρ i * (((∑ j ∈ V.support, V j • α j) i + V i : ℕ) : ℝ) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hρ0 i) (Nat.cast_nonneg _)
  have hV_fact : ∑ j : D.Φ, (padicValNat p (V j).factorial : ℝ) =
      ∑ τ : D.Φ, (padicValNat p (n_mult τ).factorial : ℝ) := by
    have h1 : ∀ j : D.Φ, V j = n_mult (e_ptn.symm j) := fun _ ↦ rfl
    simp_rw [h1]
    exact Equiv.sum_comp e_ptn.symm (fun τ ↦ (padicValNat p (n_mult τ).factorial : ℝ))
  have hV_deg : (V.degree : ℝ) = ∑ τ : D.Φ, (n_mult τ : ℝ) := by
    rw [Finsupp.degree_eq_sum, Nat.cast_sum]
    have h1 : ∀ j : D.Φ, V j = n_mult (e_ptn.symm j) := fun _ ↦ rfl
    simp_rw [h1]
    exact Equiv.sum_comp e_ptn.symm (fun τ ↦ (n_mult τ : ℝ))
  have hX_le :
      ∑ τ : D.Φ, (padicValNat p (l τ).factorial : ℝ) -
        ∑ τ : D.Φ, (padicValNat p (V τ).factorial : ℝ) -
        (1 - 1 / ((p : ℝ) - 1)) * (V.degree : ℝ) -
        ∑ i : D.Φ, ρ i * (((∑ j ∈ V.support, V j • α j) i + V i : ℕ) : ℝ) ≤
      ∑ τ : D.Φ, ((padicValNat p (l τ).factorial : ℝ) - (padicValNat p (n_mult τ).factorial : ℝ) -
        (1 - 1 / ((p : ℝ) - 1)) * (n_mult τ : ℝ)) := by
    rw [hV_fact, hV_deg]
    have hdist : ∑ τ : D.Φ, ((padicValNat p (l τ).factorial : ℝ) -
          (padicValNat p (n_mult τ).factorial : ℝ) - (1 - 1 / ((p : ℝ) - 1)) * (n_mult τ : ℝ)) =
        ∑ τ : D.Φ, (padicValNat p (l τ).factorial : ℝ) -
          ∑ τ : D.Φ, (padicValNat p (n_mult τ).factorial : ℝ) -
          (1 - 1 / ((p : ℝ) - 1)) * ∑ τ : D.Φ, (n_mult τ : ℝ) := by
      simp only [Finset.sum_sub_distrib, Finset.mul_sum]
    linarith
  -- Per-place bound for each `τ : D.Φ`.
  have hterm (τ : D.Φ) :
      (padicValNat p (l τ).factorial : ℝ) - (padicValNat p (n_mult τ).factorial : ℝ) -
          (1 - 1 / ((p : ℝ) - 1)) * (n_mult τ : ℝ) ≤
        (∑' n : ℕ, (S_ex τ).indicator
            (fun n ↦ ((D.weight τ : ℝ) / (p : ℝ) ^ n -
              (D.weight (P.partner D.towerExp p n τ) : ℝ))⁺) n) +
          (padicValNat p (h1ReserveProd D l τ) : ℝ) +
          ((D.offWeight : ℝ) + D.x ^ 42) / ((p : ℝ) - 1) +
          (D.b + D.x ^ 42) / ((p : ℝ) * ((p : ℝ) - 1)) := by
    have hclip_nn : 0 ≤ ∑' n : ℕ, (S_ex τ).indicator
        (fun n ↦ ((D.weight τ : ℝ) / (p : ℝ) ^ n -
          (D.weight (P.partner D.towerExp p n τ) : ℝ))⁺) n :=
      tsum_nonneg fun n ↦ by by_cases h : n ∈ S_ex τ <;> simp [h, posPart_nonneg]
    have hres_nn : (0 : ℝ) ≤ (padicValNat p (h1ReserveProd D l τ) : ℝ) := Nat.cast_nonneg _
    have hnn1 : 0 ≤ ((D.offWeight : ℝ) + D.x ^ 42) / ((p : ℝ) - 1) := by positivity
    have hnn2 : 0 ≤ (D.b + D.x ^ 42) / ((p : ℝ) * ((p : ℝ) - 1)) := by positivity
    by_cases hτ : τ ∈ D.bPlaces
    · have hwt_τ : D.weight τ = D.natB := by rw [D.weight_eq, ite_eq_left hτ]
      have hQ_le_l : Q ≤ l τ := by
        have hlo : D.natB ≤ l τ := by exact_mod_cast (hwt_τ ▸ (hl τ).1 : (D.natB : ℝ) ≤ l τ)
        exact hQ_le_natB.trans hlo
      have hfac_split : (padicValNat p (l τ).factorial : ℝ) =
          (padicValNat p (l τ - Q).factorial : ℝ) + (padicValNat p (h1ReserveProd D l τ) : ℝ) := by
        exact_mod_cast padicValNat_factorial_eq_sub_add_h1ReserveProd D l τ hQ_le_l
      set q_div : ℕ := (l τ - Q) / p
      have hfac_div : (padicValNat p (l τ - Q).factorial : ℝ) =
          (q_div : ℝ) + (padicValNat p q_div.factorial : ℝ) := by
        exact_mod_cast padicValNat_factorial_eq_div_add (p := p) (l τ - Q)
      have hq_le_b : (q_div : ℝ) ≤ (D.b + D.x ^ 42) / (p : ℝ) := by
        have h1 : (q_div : ℝ) ≤ ((l τ - Q : ℕ) : ℝ) / (p : ℝ) := Nat.cast_div_le
        have h2 : ((l τ - Q : ℕ) : ℝ) ≤ (l τ : ℝ) := by exact_mod_cast Nat.sub_le (l τ) Q
        have h3 : (l τ : ℝ) ≤ D.b + D.x ^ 42 := by
          have : (D.weight τ : ℝ) = D.b := by rw [hwt_τ, D.cast_natB]
          linarith [(hl τ).2]
        exact h1.trans (div_le_div_of_nonneg_right (h2.trans h3) hp_pos.le)
      have hn_eq : n_mult τ = min q_div (l (e_ptn τ)) := by simp [n_mult, hτ, q_div]
      rcases le_or_gt q_div (l (e_ptn τ)) with hmin | hmin
      · -- Case 1: `n_mult τ = q_div`.
        have hn_val : n_mult τ = q_div := by rw [hn_eq, min_eq_left hmin]
        rw [hfac_split, hfac_div, hn_val]
        have hq_div_le : (q_div : ℝ) / ((p : ℝ) - 1) ≤ (D.b + D.x ^ 42) / ((p : ℝ) * ((p : ℝ) - 1)) := by
          calc (q_div : ℝ) / ((p : ℝ) - 1)
              ≤ ((D.b + D.x ^ 42) / (p : ℝ)) / ((p : ℝ) - 1) :=
                div_le_div_of_nonneg_right hq_le_b hpm1_pos.le
            _ = (D.b + D.x ^ 42) / ((p : ℝ) * ((p : ℝ) - 1)) := by rw [div_div]
        have hid : (q_div : ℝ) + (padicValNat p q_div.factorial : ℝ) +
              (padicValNat p (h1ReserveProd D l τ) : ℝ) - (padicValNat p q_div.factorial : ℝ) -
              (1 - 1 / ((p : ℝ) - 1)) * (q_div : ℝ) =
            (padicValNat p (h1ReserveProd D l τ) : ℝ) + (q_div : ℝ) / ((p : ℝ) - 1) := by ring
        linarith
      · -- Case 2: `n_mult τ = l (e_ptn τ) < q_div`.
        have hn_val : n_mult τ = l (e_ptn τ) := by rw [hn_eq, min_eq_right hmin.le]
        -- `e_ptn τ ∉ D.bPlaces`, else `l (e_ptn τ) ≥ D.natB ≥ q_div`.
        have hptn_not : e_ptn τ ∉ D.bPlaces := by
          intro hmem
          have hlo : D.natB ≤ l (e_ptn τ) := by
            have hwt : D.weight (e_ptn τ) = D.natB := by rw [D.weight_eq, ite_eq_left hmem]
            exact_mod_cast (hwt ▸ (hl (e_ptn τ)).1 : (D.natB : ℝ) ≤ l (e_ptn τ))
          have hq_lt_b : q_div < D.natB := by
            have h2b : (D.b + D.x ^ 42) / (p : ℝ) < (D.natB : ℝ) := by
              have hx42 : D.x ^ 42 ≤ D.b := D.le_of_hasLogBound
              have hb_pos : (0 : ℝ) < D.b := Real.exp_pos _
              have hp3r : (3 : ℝ) ≤ (p : ℝ) := mod_cast hp3
              rw [D.cast_natB, div_lt_iff₀ hp_pos]
              nlinarith
            exact_mod_cast (hq_le_b.trans_lt h2b : (q_div : ℝ) < (D.natB : ℝ))
          omega
        have hn_le_off : (n_mult τ : ℝ) ≤ (D.offWeight : ℝ) + D.x ^ 42 := by
          rw [hn_val]
          have hwt : D.weight (e_ptn τ) = D.offWeight := by
            rw [D.weight_eq, ite_eq_right hptn_not]; rfl
          have h2 := (hl (e_ptn τ)).2
          rwa [hwt] at h2
        have hq_le_wt : (q_div : ℝ) ≤ (D.weight τ : ℝ) / (p : ℝ) := by
          have h1 : (q_div : ℝ) ≤ ((l τ - Q : ℕ) : ℝ) / (p : ℝ) := Nat.cast_div_le
          have h2 : ((l τ - Q : ℕ) : ℝ) ≤ (D.weight τ : ℝ) := by
            rw [Nat.cast_sub hQ_le_l]; linarith [(hl τ).2, hH_le_Q]
          exact h1.trans (div_le_div_of_nonneg_right h2 hp_pos.le)
        have hdiff_le : (q_div : ℝ) - (n_mult τ : ℝ) ≤
            ((D.weight τ : ℝ) / (p : ℝ) ^ (1 : ℕ) - (D.weight (P.partner D.towerExp p 1 τ) : ℝ))⁺ := by
          rw [pow_one, hn_val, heptn_apply]
          exact le_trans (by linarith [(hl (P.partner D.towerExp p 1 τ)).1]) (le_posPart _)
        -- Single term `n = 1` bounded by the nonnegative `tsum` over `S_ex τ`.
        have h1_le_tsum :
            ((D.weight τ : ℝ) / (p : ℝ) ^ (1 : ℕ) - (D.weight (P.partner D.towerExp p 1 τ) : ℝ))⁺ ≤
              ∑' n : ℕ, (S_ex τ).indicator
                (fun n ↦ ((D.weight τ : ℝ) / (p : ℝ) ^ n -
                  (D.weight (P.partner D.towerExp p n τ) : ℝ))⁺) n := by
          have hsumm : Summable fun n : ℕ ↦ (S_ex τ).indicator
              (fun n ↦ ((D.weight τ : ℝ) / (p : ℝ) ^ n -
                (D.weight (P.partner D.towerExp p n τ) : ℝ))⁺) n := by
            have h_geom : Summable fun n : ℕ ↦ (D.weight τ : ℝ) * ((p : ℝ)⁻¹) ^ n :=
              (summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp_gt1)).mul_left _
            refine h_geom.of_nonneg_of_le
              (fun n ↦ by by_cases h : n ∈ S_ex τ <;> simp [h, posPart_nonneg]) (fun n ↦ ?_)
            by_cases h : n ∈ S_ex τ
            · rw [Set.indicator_of_mem h]
              refine max_le ?_ (by positivity)
              have hinv : (D.weight τ : ℝ) * ((p : ℝ)⁻¹) ^ n = (D.weight τ : ℝ) / (p : ℝ) ^ n := by
                rw [inv_pow, div_eq_mul_inv]
              linarith [show (0 : ℝ) ≤ (D.weight (P.partner D.towerExp p n τ) : ℝ) from Nat.cast_nonneg _]
            · rw [Set.indicator_of_notMem h]; positivity
          have hle := hsumm.le_tsum 1 (fun n _ ↦ by
            by_cases h : n ∈ S_ex τ <;> simp [h, posPart_nonneg])
          rwa [Set.indicator_of_mem (h1_mem τ hτ)] at hle
        have hvq_le : (padicValNat p q_div.factorial : ℝ) ≤
            (D.b + D.x ^ 42) / ((p : ℝ) * ((p : ℝ) - 1)) := by
          calc (padicValNat p q_div.factorial : ℝ)
              ≤ (q_div : ℝ) / ((p : ℝ) - 1) := padicValNat_factorial_le_div q_div
            _ ≤ ((D.b + D.x ^ 42) / (p : ℝ)) / ((p : ℝ) - 1) :=
                div_le_div_of_nonneg_right hq_le_b hpm1_pos.le
            _ = (D.b + D.x ^ 42) / ((p : ℝ) * ((p : ℝ) - 1)) := by rw [div_div]
        have hn_div_le : (n_mult τ : ℝ) / ((p : ℝ) - 1) ≤
            ((D.offWeight : ℝ) + D.x ^ 42) / ((p : ℝ) - 1) :=
          div_le_div_of_nonneg_right hn_le_off hpm1_pos.le
        have hvn_nn : (0 : ℝ) ≤ (padicValNat p (n_mult τ).factorial : ℝ) := Nat.cast_nonneg _
        rw [hfac_split, hfac_div]
        have hid : (q_div : ℝ) + (padicValNat p q_div.factorial : ℝ) +
              (padicValNat p (h1ReserveProd D l τ) : ℝ) - (padicValNat p (n_mult τ).factorial : ℝ) -
              (1 - 1 / ((p : ℝ) - 1)) * (n_mult τ : ℝ) =
            ((q_div : ℝ) - (n_mult τ : ℝ)) + (padicValNat p (h1ReserveProd D l τ) : ℝ) +
              (padicValNat p q_div.factorial : ℝ) - (padicValNat p (n_mult τ).factorial : ℝ) +
              (n_mult τ : ℝ) / ((p : ℝ) - 1) := by ring
        linarith
    · -- `τ ∉ D.bPlaces`: `n_mult τ = 0`, Legendre bound `v_p(l τ !) ≤ (offWeight + x^42) / (p - 1)`.
      have hn0 : n_mult τ = 0 := by simp [n_mult, hτ]
      have hwt : D.weight τ = D.offWeight := by rw [D.weight_eq, ite_eq_right hτ]; rfl
      have hl_o : (l τ : ℝ) ≤ (D.offWeight : ℝ) + D.x ^ 42 := by
        have h2 := (hl τ).2
        rwa [hwt] at h2
      have hv_le : (padicValNat p (l τ).factorial : ℝ) ≤
          ((D.offWeight : ℝ) + D.x ^ 42) / ((p : ℝ) - 1) :=
        (padicValNat_factorial_le_div (l τ)).trans (div_le_div_of_nonneg_right hl_o hpm1_pos.le)
      have hv1 : padicValNat p (0 : ℕ).factorial = 0 := by
        rw [Nat.factorial_zero, Nat.padicValNat_def, multiplicity_eq_zero_of_not_dvd]
        exact hp.out.not_dvd_one
      rw [hn0, hv1, Nat.cast_zero, mul_zero, sub_zero, sub_zero]
      linarith
  have hsum_all := Finset.sum_le_sum (s := (Finset.univ : Finset D.Φ)) fun τ _ ↦ hterm τ
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum_all
  have hp_mem : p ∈ (Finset.Icc 2 (2 * D.natB)).filter Nat.Prime :=
    Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hp.out.two_le, hp_le⟩, hp.out⟩
  have hnot_le : ¬p ≤ D.k := not_le.2 hkp
  have henv : h1ErrorEnvelope D S_bad l p =
      2 * (∑ τ : D.Φ, (padicValNat p (h1ReserveProd D l τ) : ℝ)) +
        (D.f : ℝ) * ((D.offWeight : ℝ) + D.x ^ 42) / ((p : ℝ) - 1) +
        (D.f : ℝ) * (D.b + D.x ^ 42) / ((p : ℝ) * ((p : ℝ) - 1)) := by
    unfold h1ErrorEnvelope
    rw [ite_eq_right hp_notS, ite_eq_left hp_mem, ite_eq_right hnot_le]
  have hres_nn : 0 ≤ ∑ τ : D.Φ, (padicValNat p (h1ReserveProd D l τ) : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hcard : (Fintype.card D.Φ : ℝ) = (D.f : ℝ) := rfl
  rw [hcard, ← mul_div_assoc, ← mul_div_assoc] at hsum_all
  linarith

/-- **Unified direct large-prime H.1 attainment at `D.exitSum P.exitFraction + h1ErrorEnvelope`
(`p > D.k`, `p ∉ S_bad`, `p.Coprime (P.q₁ D.towerExp)`, `p ≠ P.d`):**
dispatches automatically across all three large-prime cases (`2 * D.natB < p`, `D.k < p ≤ 2 * D.natB`
with no step-1 exit on `D.bPlaces`, and `D.k < p ≤ 2 * D.natB` with step-1 exit on `D.bPlaces`),
matching the exact target of `H1LocalFormalModuleBound.ofExitSum_offLevel` with ZERO cyclic charts! -/
theorem exists_mem_powerOneMarginalImage_ge_of_largePrime_exitSum {D : New.Data P}
    (TM : ERH.ThetaModel P D.towerExp) {S_bad : Finset ℕ} {l : D.Φ → ℕ}
    (hl : ∀ τ : D.Φ, (D.weight τ : ℝ) ≤ l τ ∧ (l τ : ℝ) ≤ D.weight τ + D.x ^ 42)
    (ι : New.PrimePadicIso) [New.PadicPlace ι.prime]
    (hι : (New.ιₚ : ℂ →+* ℂ_[ι.prime]) = New.complexToCp ι.iso)
    (hkp : D.k < (ι.prime : ℕ)) (hp_notS : (ι.prime : ℕ) ∉ S_bad)
    (hcop : (ι.prime : ℕ).Coprime (P.q₁ D.towerExp)) (hp_d : (ι.prime : ℕ) ≠ P.d)
    (hU0 : ‖(New.ιₚ (TM.K.val (MvPowerSeries.constantCoeff TM.U)) : ℂ_[ι.prime])‖ = 1)
    (hX_int : ∀ τ τ' : D.Φ, ‖MvPowerSeries.coeff (Finsupp.single τ' 1)
      ((TM.X τ).map (New.ιₚ.comp TM.K.val.toRingHom))‖ ≤ 1)
    (hX_det : ‖(Matrix.of fun τ τ' : D.Φ ↦ MvPowerSeries.coeff (Finsupp.single τ' 1)
      ((TM.X τ).map (New.ιₚ.comp TM.K.val.toRingHom))).det‖ = 1)
    (h_mid : (ι.prime : ℕ) ≤ 2 * D.natB →
      ((∀ τ ∈ D.bPlaces, 1 ∉ P.frobExitSet D.towerExp ι.prime τ) →
        ∃ (Ψ₂ : MvPowerSeries (D.Φ × Fin 5) ℂ_[ι.prime]) (b : Fin 5 → ℂ_[ι.prime]),
          IsFiveCopyFormalElem (D := D) TM Ψ₂ ∧
          (∀ r : Fin 5, ‖b r‖ ≤ 1) ∧
          ((ι.prime : ℕ) : ℝ) ^ (-∑ τ : D.Φ,
              (∑' n : ℕ, (P.frobExitSet D.towerExp ι.prime τ).indicator
                (fun n ↦ (((ι.prime : ℕ) : ℝ)⁻¹) ^ n) n) * (l τ : ℝ)) ≤
            ‖((∏ τ : D.Φ, (l τ).factorial : ℕ) : ℂ_[ι.prime]) *
              MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm l)
                (Ψ₂.subst fun y : D.Φ × Fin 5 ↦
                  b y.2 • (MvPowerSeries.X y.1 : MvPowerSeries D.Φ ℂ_[ι.prime]))‖) ∧
      ((∀ τ ∈ D.bPlaces, 1 ∈ P.frobExitSet D.towerExp ι.prime τ) →
        ∃ (Ψ₁ : MvPowerSeries (D.Φ × Fin 5) ℂ_[ι.prime]) (c₁ c₂ : Fin 5 → ℂ_[ι.prime])
          (t : D.Φ → ℂ_[ι.prime]) (ρ : D.Φ → ℝ) (κ₀ : ℂ_[ι.prime])
          (A : D.Φ → MvPowerSeries (D.Φ ⊕ D.Φ) (New.valRingCp ι.prime)),
          IsFiveCopyFormalElem (D := D) TM Ψ₁ ∧
          (∀ r : Fin 5, ‖c₁ r‖ ≤ 1) ∧ (∀ r : Fin 5, ‖c₂ r‖ ≤ 1) ∧
          (∀ i : D.Φ, ‖t i‖ = ((ι.prime : ℕ) : ℝ) ^ (-ρ i)) ∧ (∀ i : D.Φ, 0 ≤ ρ i) ∧
          ‖κ₀‖ = ((ι.prime : ℕ) : ℝ) ^ (1 - 1 / (((ι.prime : ℕ) : ℝ) - 1)) ∧
          evalYZero ((Ψ₁.subst fun y : D.Φ × Fin 5 ↦
            c₁ y.2 • MvPowerSeries.X (Sum.inl y.1) + c₂ y.2 • MvPowerSeries.X (Sum.inr y.1)).rescale
              (Sum.elim t t)) = 1 ∧
          (∀ j : D.Φ, MvPowerSeries.pderiv (Sum.inr j) ((Ψ₁.subst fun y : D.Φ × Fin 5 ↦
            c₁ y.2 • MvPowerSeries.X (Sum.inl y.1) + c₂ y.2 • MvPowerSeries.X (Sum.inr y.1)).rescale
              (Sum.elim t t)) =
            κ₀ • ((A j).map (algebraMap (New.valRingCp ι.prime) ℂ_[ι.prime]) *
              ((Ψ₁.subst fun y : D.Φ × Fin 5 ↦
                c₁ y.2 • MvPowerSeries.X (Sum.inl y.1) + c₂ y.2 • MvPowerSeries.X (Sum.inr y.1)).rescale
                  (Sum.elim t t)))) ∧
          ∀ τ ∈ D.bPlaces,
            IsLeastDegUnitModMax (evalYZero (A (P.partner D.towerExp ι.prime 1 τ)))
              (Finsupp.single τ (ι.prime : ℕ)))) :
    ∃ (v : MarginalIdx D.Φ l → ℂ_[ι.prime]) (α' : MarginalIdx D.Φ l),
      v ∈ powerOneMarginalImage (D := D) TM l ∧
      ((ι.prime : ℕ) : ℝ) ^ (-(D.exitSum P.exitFraction (ι.placeBelow (New.galoisClosureC P.F)) +
        h1ErrorEnvelope D S_bad l ι.prime)) ≤ ‖v α'‖ := by
  have hp_q1 : ¬(ι.prime : ℕ) ∣ P.q₁ D.towerExp := ι.prime.prop.coprime_iff_not_dvd.1 hcop
  have hp_discr : ¬((ι.prime : ℕ) : ℤ) ∣ NumberField.discr kBase :=
    ERH.not_dvd_discr_of_not_dvd_q₁ P hp_q1
  have h_exit_nn : 0 ≤ D.exitSum P.exitFraction (ι.placeBelow (New.galoisClosureC P.F)) :=
    D.exitSum_nonneg (New.Data.isExitWeight_exitFraction P) _
  rcases lt_or_ge (2 * D.natB) (ι.prime : ℕ) with hgt | hle
  · obtain ⟨v, α', hv, h1⟩ :=
      exists_mem_powerOneMarginalImage_norm_ge_one_of_gt_two_mul_natB TM hl hgt hU0 hX_int hX_det
    refine ⟨v, α', hv, le_trans ?_ h1⟩
    have henv0 : h1ErrorEnvelope D S_bad l ι.prime = 0 := by
      unfold h1ErrorEnvelope
      have hnot_mem : (ι.prime : ℕ) ∉ (Finset.Icc 2 (2 * D.natB)).filter Nat.Prime := by
        intro hm; have := (Finset.mem_Icc.1 (Finset.mem_filter.1 hm).1).2; omega
      rw [ite_eq_right hp_notS, ite_eq_right hnot_mem]
    rw [henv0, add_zero]
    exact Real.rpow_le_one_of_one_le_of_nonpos (mod_cast ι.prime.prop.one_le) (neg_nonpos.2 h_exit_nn)
  · -- `D.k < p ≤ 2 * D.natB`: uniform dichotomy on `D.bPlaces` (all lie in `P.basePlace`!).
    have hS0 : ∀ τ : D.Φ, 0 ∉ P.frobExitSet D.towerExp ι.prime τ := fun τ h0 ↦ by
      have h1 := (ERH.cmFieldWord_exitTimes_eq_frobExitSet P hp_q1 hp_discr hp_d τ).symm
      rw [h1] at h0
      exact lt_irrefl 0 h0.1
    have h_uniform : (∀ τ ∈ D.bPlaces, 1 ∈ P.frobExitSet D.towerExp ι.prime τ) ∨
        (∀ τ ∈ D.bPlaces, 1 ∉ P.frobExitSet D.towerExp ι.prime τ) := by
      have h_eq_base (τ : D.Φ) (hτ : τ ∈ D.bPlaces) :
          (1 ∈ P.frobExitSet D.towerExp ι.prime τ) ↔
            0 < P.frobPartnerWeight ι.prime
              (New.primeBelow (New.realPlaceGaloisClosureC P.F) (p := ι.prime)) 1 P.basePlace := by
        have h1 : 1 ∈ P.frobExitSet D.towerExp ι.prime τ ↔
            0 < P.frobPatternWeight D.towerExp ι.prime τ 1 :=
          (P.frobPatternWeight_pos_iff D.towerExp ι.prime τ 1).symm
        rw [h1, P.frobPatternWeight_eq_frobPartnerWeight hp_q1 hp_discr Nat.one_pos τ,
          D.placeRow_of_mem_bPlaces τ hτ]
      by_cases hb : 0 < P.frobPartnerWeight ι.prime
          (New.primeBelow (New.realPlaceGaloisClosureC P.F) (p := ι.prime)) 1 P.basePlace
      · exact Or.inl fun τ hτ ↦ (h_eq_base τ hτ).2 hb
      · exact Or.inr fun τ hτ ↦ mt (h_eq_base τ hτ).1 hb
    rcases h_uniform with h1_all | hno1_all
    · obtain ⟨Ψ₁, c₁, c₂, t, ρ, κ₀, A, hΨ₁, hc₁, hc₂, ht, hρ0, hκ, hP0, hderiv, hα⟩ :=
        (h_mid hle).2 h1_all
      have hres := exists_mem_powerOneMarginalImage_ge_of_largePrime_firstExit TM hl hkp hle
        hp_notS h1_all hU0 hX_int hX_det hΨ₁ hc₁ hc₂ ht hρ0 hκ hP0 hderiv hα
      rwa [D.sum_frobExitSet_clipped_eq_exitSum_exitFraction ι hι hcop hp_d] at hres
    · obtain ⟨Ψ₂, b, hΨ₂, hb, hchar⟩ := (h_mid hle).1 hno1_all
      exact exists_mem_powerOneMarginalImage_ge_of_largePrime_noFirstExit TM hl hkp hle hp_notS
        hU0 hS0 hno1_all hΨ₂ hb hchar h_exit_nn

/-- **Bundled direct large-prime local inputs (`p > D.k`, `p ∉ S_bad`):**
packages the minimal 5-copy lowest-term (general integral invertible Jacobian `(hX_int, hX_det)`)
+ baseline (`1 ∉ S_ex`) + Poincaré coupling (`1 ∈ S_ex`) local data consumed by
`exists_mem_powerOneMarginalImage_ge_of_largePrime_exitSum` (with ZERO cyclic charts). -/
structure DirectLargePrimeData (D : New.Data P) (TM : ERH.ThetaModel P D.towerExp)
    (l : D.Φ → ℕ) (p : ℕ) [Fact p.Prime] [New.PadicPlace p] : Prop where
  hcop : p.Coprime (P.q₁ D.towerExp)
  hp_d : p ≠ P.d
  hU0 : ‖(New.ιₚ (TM.K.val (MvPowerSeries.constantCoeff TM.U)) : ℂ_[p])‖ = 1
  hX_int : ∀ τ τ' : D.Φ, ‖MvPowerSeries.coeff (Finsupp.single τ' 1)
    ((TM.X τ).map (New.ιₚ.comp TM.K.val.toRingHom))‖ ≤ 1
  hX_det : ‖(Matrix.of fun τ τ' : D.Φ ↦ MvPowerSeries.coeff (Finsupp.single τ' 1)
    ((TM.X τ).map (New.ιₚ.comp TM.K.val.toRingHom))).det‖ = 1
  h_noFirstExit : p ≤ 2 * D.natB →
    (∀ τ ∈ D.bPlaces, 1 ∉ P.frobExitSet D.towerExp p τ) →
    ∃ (Ψ₂ : MvPowerSeries (D.Φ × Fin 5) ℂ_[p]) (b : Fin 5 → ℂ_[p]),
      IsFiveCopyFormalElem (D := D) TM Ψ₂ ∧
      (∀ r : Fin 5, ‖b r‖ ≤ 1) ∧
      (p : ℝ) ^ (-∑ τ : D.Φ,
          (∑' n : ℕ, (P.frobExitSet D.towerExp p τ).indicator (fun n ↦ ((p : ℝ)⁻¹) ^ n) n) *
            (l τ : ℝ)) ≤
        ‖((∏ τ : D.Φ, (l τ).factorial : ℕ) : ℂ_[p]) *
          MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm l)
            (Ψ₂.subst fun y : D.Φ × Fin 5 ↦
              b y.2 • (MvPowerSeries.X y.1 : MvPowerSeries D.Φ ℂ_[p]))‖
  h_firstExit : p ≤ 2 * D.natB →
    (∀ τ ∈ D.bPlaces, 1 ∈ P.frobExitSet D.towerExp p τ) →
    ∃ (Ψ₁ : MvPowerSeries (D.Φ × Fin 5) ℂ_[p]) (c₁ c₂ : Fin 5 → ℂ_[p])
      (t : D.Φ → ℂ_[p]) (ρ : D.Φ → ℝ) (κ₀ : ℂ_[p])
      (A : D.Φ → MvPowerSeries (D.Φ ⊕ D.Φ) (New.valRingCp p)),
      IsFiveCopyFormalElem (D := D) TM Ψ₁ ∧
      (∀ r : Fin 5, ‖c₁ r‖ ≤ 1) ∧ (∀ r : Fin 5, ‖c₂ r‖ ≤ 1) ∧
      (∀ i : D.Φ, ‖t i‖ = (p : ℝ) ^ (-ρ i)) ∧ (∀ i : D.Φ, 0 ≤ ρ i) ∧
      ‖κ₀‖ = (p : ℝ) ^ (1 - 1 / ((p : ℝ) - 1)) ∧
      (let twoVarSubst : D.Φ × Fin 5 → MvPowerSeries (D.Φ ⊕ D.Φ) ℂ_[p] :=
          fun y ↦ c₁ y.2 • MvPowerSeries.X (Sum.inl y.1) + c₂ y.2 • MvPowerSeries.X (Sum.inr y.1);
        evalYZero ((Ψ₁.subst twoVarSubst).rescale (Sum.elim t t)) = 1 ∧
        ∀ j : D.Φ, MvPowerSeries.pderiv (Sum.inr j)
            ((Ψ₁.subst twoVarSubst).rescale (Sum.elim t t)) =
          κ₀ • ((A j).map (algebraMap (New.valRingCp p) ℂ_[p]) *
            ((Ψ₁.subst twoVarSubst).rescale (Sum.elim t t)))) ∧
      ∀ τ ∈ D.bPlaces,
        IsLeastDegUnitModMax (evalYZero (A (P.partner D.towerExp p 1 τ)))
          (Finsupp.single τ p)

/-- **Unconditional very-large-prime constructor (`p > 2 * D.natB`) of `DirectLargePrimeData`:**
discharges BOTH `h_noFirstExit` and `h_firstExit` vacuously from `(hcop, hp_d, hU0, hX_int, hX_det)`. -/
theorem DirectLargePrimeData.of_gt_two_mul_natB {D : New.Data P}
    {TM : ERH.ThetaModel P D.towerExp} {l : D.Φ → ℕ} {p : ℕ} [Fact p.Prime] [New.PadicPlace p]
    (hp_gt : 2 * D.natB < p) (hcop : p.Coprime (P.q₁ D.towerExp)) (hp_d : p ≠ P.d)
    (hU0 : ‖(New.ιₚ (TM.K.val (MvPowerSeries.constantCoeff TM.U)) : ℂ_[p])‖ = 1)
    (hX_int : ∀ τ τ' : D.Φ, ‖MvPowerSeries.coeff (Finsupp.single τ' 1)
      ((TM.X τ).map (New.ιₚ.comp TM.K.val.toRingHom))‖ ≤ 1)
    (hX_det : ‖(Matrix.of fun τ τ' : D.Φ ↦ MvPowerSeries.coeff (Finsupp.single τ' 1)
      ((TM.X τ).map (New.ιₚ.comp TM.K.val.toRingHom))).det‖ = 1) :
    DirectLargePrimeData D TM l p :=
  ⟨hcop, hp_d, hU0, hX_int, hX_det, fun hle _ ↦ absurd hle (not_le_of_gt hp_gt),
    fun hle _ ↦ absurd hle (not_le_of_gt hp_gt)⟩

/-- Direct marginal attainment from `DirectLargePrimeData` for any `p > D.k` (`p ∉ S_bad`). -/
theorem DirectLargePrimeData.exists_marginal {D : New.Data P}
    {TM : ERH.ThetaModel P D.towerExp} {S_bad : Finset ℕ} {l : D.Φ → ℕ}
    (hl : ∀ τ : D.Φ, (D.weight τ : ℝ) ≤ l τ ∧ l τ ≤ (D.weight τ : ℝ) + D.x ^ 42)
    (ι : New.PrimePadicIso) [New.PadicPlace ι.prime]
    (hι : (New.ιₚ : ℂ →+* ℂ_[ι.prime]) = New.complexToCp ι.iso)
    (hkp : D.k < (ι.prime : ℕ)) (hp_notS : (ι.prime : ℕ) ∉ S_bad)
    (hdata : DirectLargePrimeData D TM l ι.prime) :
    ∃ (v : MarginalIdx D.Φ l → ℂ_[ι.prime]) (α : MarginalIdx D.Φ l),
      v ∈ powerOneMarginalImage (D := D) TM l ∧
      ((ι.prime : ℕ) : ℝ) ^ (-(D.exitSum P.exitFraction (ι.placeBelow (New.galoisClosureC P.F)) +
        h1ErrorEnvelope D S_bad l ι.prime)) ≤ ‖v α‖ := by
  refine exists_mem_powerOneMarginalImage_ge_of_largePrime_exitSum TM hl ι hι hkp hp_notS
    hdata.hcop hdata.hp_d hdata.hU0 hdata.hX_int hdata.hX_det fun hle ↦
      ⟨hdata.h_noFirstExit hle, fun h1 ↦ ?_⟩
  obtain ⟨Ψ₁, c₁, c₂, t, ρ, κ₀, A, hΨ₁, hc₁, hc₂, ht, hρ0, hκ, ⟨hP0, hderiv⟩, hα⟩ :=
    hdata.h_firstExit hle h1
  exact ⟨Ψ₁, c₁, c₂, t, ρ, κ₀, A, hΨ₁, hc₁, hc₂, ht, hρ0, hκ, hP0, hderiv, hα⟩

/-- `letI`-packaged form of `DirectLargePrimeData.exists_marginal` matching
`H1LocalFormalModuleBound.of_h1ErrorEnvelope_offLevel` syntactically. -/
theorem DirectLargePrimeData.exists_marginal_of_iso {D : New.Data P}
    {TM : ERH.ThetaModel P D.towerExp} {S_bad : Finset ℕ} {l : D.Φ → ℕ}
    (hl : ∀ τ : D.Φ, (D.weight τ : ℝ) ≤ l τ ∧ l τ ≤ (D.weight τ : ℝ) + D.x ^ 42)
    (ι : New.PrimePadicIso) (hkp : D.k < (ι.prime : ℕ)) (hp_notS : (ι.prime : ℕ) ∉ S_bad)
    (hdata : letI : New.PadicPlace ι.prime := ⟨New.complexToCp ι.iso⟩;
      DirectLargePrimeData D TM l ι.prime) :
    letI : New.PadicPlace ι.prime := ⟨New.complexToCp ι.iso⟩
    ∃ (v : MarginalIdx D.Φ l → ℂ_[ι.prime]) (α : MarginalIdx D.Φ l),
      v ∈ powerOneMarginalImage (D := D) TM l ∧
      ((ι.prime : ℕ) : ℝ) ^ (-(D.exitSum P.exitFraction (ι.placeBelow (New.galoisClosureC P.F)) +
        h1ErrorEnvelope D S_bad l ι.prime)) ≤ ‖v α‖ :=
  letI : New.PadicPlace ι.prime := ⟨New.complexToCp ι.iso⟩
  DirectLargePrimeData.exists_marginal hl ι rfl hkp hp_notS hdata

private theorem directLargePrime_attained_offLevel {D : New.Data P}
    {TM : ERH.ThetaModel P D.towerExp} {l : D.Φ → ℕ}
    (hl : ∀ τ : D.Φ, (D.weight τ : ℝ) ≤ l τ ∧ l τ ≤ (D.weight τ : ℝ) + D.x ^ 42)
    (S_bad : Finset ℕ)
    (h_small_or_bad : ∀ ι : New.PrimePadicIso,
      (ι.prime : ℕ) ≠ D.levelPrime 0 → (ι.prime : ℕ) ≠ D.levelPrime 1 →
      ((ι.prime : ℕ) ∈ S_bad ∨ (ι.prime : ℕ) ≤ D.k) →
      letI : New.PadicPlace ι.prime := ⟨New.complexToCp ι.iso⟩
      ∃ (v : MarginalIdx D.Φ l → ℂ_[ι.prime]) (α : MarginalIdx D.Φ l),
        v ∈ powerOneMarginalImage (D := D) TM l ∧
        ((ι.prime : ℕ) : ℝ) ^ (-(D.exitSum P.exitFraction (ι.placeBelow (New.galoisClosureC P.F)) +
          h1ErrorEnvelope D S_bad l ι.prime)) ≤ ‖v α‖)
    (h_large : ∀ ι : New.PrimePadicIso,
      (ι.prime : ℕ) ≠ D.levelPrime 0 → (ι.prime : ℕ) ≠ D.levelPrime 1 →
      (ι.prime : ℕ) ∉ S_bad → D.k < (ι.prime : ℕ) →
      letI : New.PadicPlace ι.prime := ⟨New.complexToCp ι.iso⟩
      DirectLargePrimeData D TM l ι.prime)
    (ι : New.PrimePadicIso) (h0 : (ι.prime : ℕ) ≠ D.levelPrime 0)
    (h1 : (ι.prime : ℕ) ≠ D.levelPrime 1) :
    letI : New.PadicPlace ι.prime := ⟨New.complexToCp ι.iso⟩
    ∃ (v : MarginalIdx D.Φ l → ℂ_[ι.prime]) (α : MarginalIdx D.Φ l),
      v ∈ powerOneMarginalImage (D := D) TM l ∧
      ((ι.prime : ℕ) : ℝ) ^ (-(D.exitSum P.exitFraction (ι.placeBelow (New.galoisClosureC P.F)) +
        h1ErrorEnvelope D S_bad l ι.prime)) ≤ ‖v α‖ := by
  by_cases hsb : (ι.prime : ℕ) ∈ S_bad ∨ (ι.prime : ℕ) ≤ D.k
  · exact h_small_or_bad ι h0 h1 hsb
  · have hnot : (ι.prime : ℕ) ∉ S_bad ∧ D.k < (ι.prime : ℕ) :=
      ⟨fun h ↦ hsb (Or.inl h), Nat.lt_of_not_ge fun h ↦ hsb (Or.inr h)⟩
    exact DirectLargePrimeData.exists_marginal_of_iso hl ι hnot.2 hnot.1
      (h_large ι h0 h1 hnot.1 hnot.2)

/-- **`H1LocalFormalModuleBound` discharging ALL level primes (`p ∈ {p₀, p₁}`) AND ALL large
off-support primes (`p > D.k`, `p ∉ S_bad`) directly via `H1Allocation.lean`:**
calls `H1LocalFormalModuleBound.of_h1ErrorEnvelope_offLevel` at the unconditional all-prime exit
weight `P.exitFraction` and discharges every reading above `p > D.k` (`p ∉ S_bad`) via
`DirectLargePrimeData.exists_marginal_of_iso` (eliminating BOTH `LargePrimeMidChartData` and
`LargePrimeHighChartData` completely!). -/
def H1LocalFormalModuleBound.ofDirectLargePrime {D : New.Data P}
    (TM : ERH.ThetaModel P D.towerExp) {l : D.Φ → ℕ}
    (hl : ∀ τ : D.Φ, (D.weight τ : ℝ) ≤ l τ ∧ l τ ≤ (D.weight τ : ℝ) + D.x ^ 42)
    (S_bad : Finset ℕ) (hS_prime : ∀ p ∈ S_bad, p.Prime)
    (hS_bd : ∑ p ∈ S_bad, Real.log (p : ℝ) + (S_bad.card : ℝ) ≤ P.constantBound)
    (h_small_or_bad : ∀ ι : New.PrimePadicIso,
      (ι.prime : ℕ) ≠ D.levelPrime 0 → (ι.prime : ℕ) ≠ D.levelPrime 1 →
      ((ι.prime : ℕ) ∈ S_bad ∨ (ι.prime : ℕ) ≤ D.k) →
      letI : New.PadicPlace ι.prime := ⟨New.complexToCp ι.iso⟩
      ∃ (v : MarginalIdx D.Φ l → ℂ_[ι.prime]) (α : MarginalIdx D.Φ l),
        v ∈ powerOneMarginalImage (D := D) TM l ∧
        ((ι.prime : ℕ) : ℝ) ^ (-(D.exitSum P.exitFraction (ι.placeBelow (New.galoisClosureC P.F)) +
          h1ErrorEnvelope D S_bad l ι.prime)) ≤ ‖v α‖)
    (h_large : ∀ ι : New.PrimePadicIso,
      (ι.prime : ℕ) ≠ D.levelPrime 0 → (ι.prime : ℕ) ≠ D.levelPrime 1 →
      (ι.prime : ℕ) ∉ S_bad → D.k < (ι.prime : ℕ) →
      letI : New.PadicPlace ι.prime := ⟨New.complexToCp ι.iso⟩
      DirectLargePrimeData D TM l ι.prime) :
    H1LocalFormalModuleBound (D := D) TM l :=
  H1LocalFormalModuleBound.of_h1ErrorEnvelope_offLevel TM hl (New.galoisClosureC P.F)
    (D.exitSum P.exitFraction)
    (D.exitSum_nonneg (New.Data.isExitWeight_exitFraction P))
    (D.two_mul_sum_avg_exitSum_le (New.Data.isExitWeight_exitFraction P))
    S_bad hS_prime hS_bd (directLargePrime_attained_offLevel hl S_bad h_small_or_bad h_large)

/-- **`AllDataH1LocalFormalModuleBound TM` consuming `H1Allocation.lean`:**
discharges level primes unconditionally, constructs `F = galoisClosureC P.F`, `P.exitFraction`,
`D.exitSum`, `h1ErrorEnvelope` & its budget unconditionally, and discharges EVERY large prime
`p > D.k` (`p ∉ S_bad`) directly via `DirectLargePrimeData.exists_marginal_of_iso`. -/
theorem allDataH1LocalFormalModuleBound_of_directLargePrime
    (TM : ∀ s : ℕ, ERH.ThetaModel P s)
    (h_all : ∀ (D : New.Data P) (l : D.Φ → ℕ),
      (∀ τ : D.Φ, (D.weight τ : ℝ) ≤ l τ ∧ l τ ≤ (D.weight τ : ℝ) + D.x ^ 42) →
      ∃ (S_bad : Finset ℕ),
        (∀ p ∈ S_bad, p.Prime) ∧
        (∑ p ∈ S_bad, Real.log (p : ℝ) + (S_bad.card : ℝ) ≤ P.constantBound) ∧
        (∀ ι : New.PrimePadicIso,
          (ι.prime : ℕ) ≠ D.levelPrime 0 → (ι.prime : ℕ) ≠ D.levelPrime 1 →
          ((ι.prime : ℕ) ∈ S_bad ∨ (ι.prime : ℕ) ≤ D.k) →
          letI : New.PadicPlace ι.prime := ⟨New.complexToCp ι.iso⟩
          ∃ (v : MarginalIdx D.Φ l → ℂ_[ι.prime]) (α : MarginalIdx D.Φ l),
            v ∈ powerOneMarginalImage (D := D) (TM D.towerExp) l ∧
            ((ι.prime : ℕ) : ℝ) ^ (-(D.exitSum P.exitFraction (ι.placeBelow (New.galoisClosureC P.F)) +
              h1ErrorEnvelope D S_bad l ι.prime)) ≤ ‖v α‖) ∧
        (∀ ι : New.PrimePadicIso,
          (ι.prime : ℕ) ≠ D.levelPrime 0 → (ι.prime : ℕ) ≠ D.levelPrime 1 →
          (ι.prime : ℕ) ∉ S_bad → D.k < (ι.prime : ℕ) →
          letI : New.PadicPlace ι.prime := ⟨New.complexToCp ι.iso⟩
          DirectLargePrimeData D (TM D.towerExp) l ι.prime)) :
    AllDataH1LocalFormalModuleBound TM := by
  intro D l hl
  obtain ⟨S_bad, hS_pr, hS_bd, h_sb, h_lg⟩ := h_all D l hl
  exact ⟨H1LocalFormalModuleBound.ofDirectLargePrime (TM D.towerExp) hl S_bad hS_pr hS_bd h_sb h_lg⟩

end LargePrimeDirectAllocation

/-! ## Selected-start masking (`#1872` 05:23Z) & direct small-prime / bad-support H.1 allocations
(`h1-full-proof-audit.md` §7 eqs. (13)–(14)) -/

section MaskedCouplingAndSmallPrimeAllocation

open MvPowerSeries

/-- Mask `X_i = 0` for `i ∉ S₀` on a two-variable power series `F(X, Y)`, leaving `Y` unchanged. -/
def maskX {Φ R : Type*} [DecidableEq Φ] [CommRing R] (S₀ : Finset Φ)
    (F : MvPowerSeries (Φ ⊕ Φ) R) : MvPowerSeries (Φ ⊕ Φ) R :=
  F.rescale (Sum.elim (fun i ↦ if i ∈ S₀ then (1 : R) else 0) (fun _ ↦ 1))

/-- Mask `X_i = 0` for `i ∉ S₀` on a one-variable power series `f(X)`. -/
def maskDiag {Φ R : Type*} [DecidableEq Φ] [CommRing R] (S₀ : Finset Φ)
    (f : MvPowerSeries Φ R) : MvPowerSeries Φ R :=
  f.rescale (fun i ↦ if i ∈ S₀ then (1 : R) else 0)

lemma coeff_maskX_eq_of_support_subset {Φ R : Type*} [DecidableEq Φ] [CommRing R]
    (S₀ : Finset Φ) (F : MvPowerSeries (Φ ⊕ Φ) R) {U V : Φ →₀ ℕ} (hU : U.support ⊆ S₀) :
    MvPowerSeries.coeff (Finsupp.sumElim U V) (maskX S₀ F) =
      MvPowerSeries.coeff (Finsupp.sumElim U V) F := by
  rw [maskX, MvPowerSeries.coeff_rescale]
  have hprod : (Finsupp.sumElim U V).prod
      (fun x n ↦ (Sum.elim (fun i ↦ if i ∈ S₀ then (1 : R) else 0) (fun _ ↦ 1) x) ^ n) = 1 := by
    rw [Finsupp.prod]
    refine Finset.prod_eq_one fun x hx ↦ ?_
    cases x with
    | inl i =>
      have hi : i ∈ S₀ := hU (Finsupp.mem_support_iff.2 (by simpa [Finsupp.sumElim] using Finsupp.mem_support_iff.1 hx))
      simp [hi]
    | inr j => simp
  rw [hprod, one_mul]

lemma pderiv_inr_maskX {Φ R : Type*} [DecidableEq Φ] [CommRing R]
    (S₀ : Finset Φ) (j : Φ) (F : MvPowerSeries (Φ ⊕ Φ) R) :
    MvPowerSeries.pderiv (Sum.inr j) (maskX S₀ F) =
      maskX S₀ (MvPowerSeries.pderiv (Sum.inr j) F) := by
  ext d
  simp only [maskX, MvPowerSeries.coeff_pderiv, MvPowerSeries.coeff_rescale]
  have h1 : (d + Finsupp.single (Sum.inr j) 1).prod
      (fun x n ↦ (Sum.elim (fun i ↦ if i ∈ S₀ then (1 : R) else 0) (fun _ ↦ 1) x) ^ n) =
      d.prod (fun x n ↦ (Sum.elim (fun i ↦ if i ∈ S₀ then (1 : R) else 0) (fun _ ↦ 1) x) ^ n) := by
    rw [Finsupp.prod_add_index (fun _ _ ↦ pow_zero _) (fun _ _ _ _ ↦ pow_add _ _ _)]
    simp [Finsupp.prod_single_index]
  rw [h1]
  ring

lemma evalYZero_maskX {Φ R : Type} [DecidableEq Φ] [CommRing R]
    (S₀ : Finset Φ) (F : MvPowerSeries (Φ ⊕ Φ) R) :
    evalYZero (maskX S₀ F) = maskDiag S₀ (evalYZero F) := by
  ext U
  simp only [coeff_evalYZero, maskX, maskDiag, MvPowerSeries.coeff_rescale]
  congr 1
  have hsupp : (Finsupp.sumElim U (0 : Φ →₀ ℕ)).support = U.support.map ⟨Sum.inl, Sum.inl_injective⟩ := by
    ext x; cases x with
    | inl i => simp [Finsupp.sumElim]
    | inr j => simp [Finsupp.sumElim]
  rw [Finsupp.prod, hsupp, Finset.prod_map, Finsupp.prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp [Finsupp.sumElim]

lemma map_maskX {Φ R S : Type*} [DecidableEq Φ] [CommRing R] [CommRing S]
    (S₀ : Finset Φ) (φ : R →+* S) (F : MvPowerSeries (Φ ⊕ Φ) R) :
    (maskX S₀ F).map φ = maskX S₀ (F.map φ) := by
  ext d
  simp only [maskX, MvPowerSeries.coeff_map, MvPowerSeries.coeff_rescale, map_mul]
  congr 1
  rw [Finsupp.prod, Finsupp.prod, map_prod]
  refine Finset.prod_congr rfl fun x _ ↦ ?_
  cases x with
  | inl i => by_cases hi : i ∈ S₀ <;> simp [hi]
  | inr j => simp

/-- **Masked-start Poincaré coupling coefficient (`#1872` 05:23Z):**
same exact norm as `norm_coeff_poincare_eq_of_unitCoupling`, requiring `IsLeastDegUnitModMax` ONLY
on the masked series `maskDiag S₀ (evalYZero (A j))` (setting `X_i = 0` outside the selected starts
`S₀`, so light starts outside `S₀` may have arbitrarily shorter exits). -/
theorem norm_coeff_poincare_eq_of_masked_unitCoupling {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    {p : ℕ} [Fact p.Prime] {P : MvPowerSeries (Φ ⊕ Φ) ℂ_[p]} {t : Φ → ℂ_[p]} (ht : ∀ i : Φ, t i ≠ 0)
    (hP0 : evalYZero (P.rescale (Sum.elim t t)) = 1)
    {κ₀ : ℂ_[p]} (hκ : 1 < ‖κ₀‖)
    {A : Φ → MvPowerSeries (Φ ⊕ Φ) (New.valRingCp p)}
    (hderiv : ∀ j : Φ,
      MvPowerSeries.pderiv (Sum.inr j) (P.rescale (Sum.elim t t)) =
        κ₀ • ((A j).map (algebraMap (New.valRingCp p) ℂ_[p]) * P.rescale (Sum.elim t t)))
    (S₀ : Finset Φ) (V : Φ →₀ ℕ) (α : Φ → Φ →₀ ℕ)
    (hsupp : ∀ j ∈ V.support, (α j).support ⊆ S₀)
    (hα : ∀ j ∈ V.support, IsLeastDegUnitModMax (maskDiag S₀ (evalYZero (A j))) (α j)) :
    let U : Φ →₀ ℕ := ∑ j ∈ V.support, V j • α j
    ‖MvPowerSeries.coeff (Finsupp.sumElim U V) P‖ =
      ‖κ₀‖ ^ V.degree /
        (‖((∏ j : Φ, (V j).factorial : ℕ) : ℂ_[p])‖ * ∏ i : Φ, ‖t i‖ ^ (U i + V i)) := by
  intro U
  set K : MvPowerSeries (Φ ⊕ Φ) ℂ_[p] := P.rescale (Sum.elim t t)
  set K' : MvPowerSeries (Φ ⊕ Φ) ℂ_[p] := maskX S₀ K
  have hK'0 : evalYZero K' = 1 := by
    rw [evalYZero_maskX, hP0, maskDiag, map_one]
  have hderiv' : ∀ j : Φ,
      MvPowerSeries.pderiv (Sum.inr j) K' =
        κ₀ • ((maskX S₀ (A j)).map (algebraMap (New.valRingCp p) ℂ_[p]) * K') := fun j ↦ by
    rw [pderiv_inr_maskX, hderiv j, map_maskX]
    have hC : MvPowerSeries.rescale (Sum.elim (fun i ↦ if i ∈ S₀ then (1 : ℂ_[p]) else 0)
        (fun _ : Φ ↦ (1 : ℂ_[p]))) (MvPowerSeries.C κ₀) = MvPowerSeries.C κ₀ := by
      ext d
      by_cases h : d = 0
      · subst h; simp [MvPowerSeries.coeff_rescale]
      · simp [MvPowerSeries.coeff_rescale, MvPowerSeries.coeff_C, h]
    simp only [maskX, MvPowerSeries.smul_eq_C_mul, map_mul, hC]
    rfl
  have hα' : ∀ j ∈ V.support, IsLeastDegUnitModMax (evalYZero (maskX S₀ (A j))) (α j) := by
    intro j hj
    rw [evalYZero_maskX]
    exact hα j hj
  have hK' := norm_coeff_scaledPoincare_eq_of_unitCoupling hK'0 hκ hderiv' V α hα'
  dsimp only at hK'
  have hU_supp : U.support ⊆ S₀ := by
    intro i hi
    have hne : (∑ j ∈ V.support, V j • α j) i ≠ 0 := Finsupp.mem_support_iff.1 hi
    rw [Finsupp.finsetSum_apply] at hne
    obtain ⟨j, hj, hjne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hαne : α j i ≠ 0 := fun h0 ↦ hjne (by simp [h0])
    exact hsupp j hj (Finsupp.mem_support_iff.2 hαne)
  rw [coeff_maskX_eq_of_support_subset S₀ K hU_supp] at hK'
  have hresc :
      MvPowerSeries.coeff (Finsupp.sumElim U V) K =
        (∏ i : Φ, t i ^ (U i + V i)) * MvPowerSeries.coeff (Finsupp.sumElim U V) P := by
    rw [MvPowerSeries.coeff_rescale]
    congr 1
    rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
      Fintype.prod_sum_type, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [Finsupp.sumElim, pow_add]
  rw [hresc, norm_mul, norm_prod] at hK'
  simp_rw [norm_pow] at hK'
  have ht_pos : 0 < ∏ i : Φ, ‖t i‖ ^ (U i + V i) :=
    Finset.prod_pos fun i _ ↦ pow_pos (norm_pos_iff.2 (ht i)) _
  have hfact_pos : 0 < ‖((∏ j : Φ, (V j).factorial : ℕ) : ℂ_[p])‖ :=
    norm_pos_iff.2 (Nat.cast_ne_zero.2 (Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _).ne')
  rw [eq_div_iff_mul_eq (mul_ne_zero hfact_pos.ne' ht_pos.ne')]
  have hK'' := (eq_div_iff hfact_pos.ne').1 hK'
  linarith [show ‖MvPowerSeries.coeff (Finsupp.sumElim U V) P‖ *
      (‖((∏ j : Φ, (V j).factorial : ℕ) : ℂ_[p])‖ * ∏ i : Φ, ‖t i‖ ^ (U i + V i)) =
    ((∏ i : Φ, ‖t i‖ ^ (U i + V i)) * ‖MvPowerSeries.coeff (Finsupp.sumElim U V) P‖) *
      ‖((∏ j : Φ, (V j).factorial : ℕ) : ℂ_[p])‖ by ring]

/-- **Masked-start combined exit-rates theorem (`#1872` 05:23Z):**
same conclusion as `exists_mem_powerOneMarginalImage_ge_of_exitRates`, requiring
`IsLeastDegUnitModMax` ONLY on `maskDiag S₀ (evalYZero (A j))` for a subset `S₀` containing every
`(α j).support`. -/
theorem exists_mem_powerOneMarginalImage_ge_of_masked_exitRates {D : New.Data P}
    {p : ℕ} [hp : Fact p.Prime] [New.PadicPlace p] (hp3 : 3 ≤ p)
    (TM : ERH.ThetaModel P D.towerExp)
    (hU0 : ‖(New.ιₚ (TM.K.val (MvPowerSeries.constantCoeff TM.U)) : ℂ_[p])‖ = 1)
    {Ψ₁ Ψ₂ : MvPowerSeries (D.Φ × Fin 5) ℂ_[p]}
    (hΨ₁ : IsFiveCopyFormalElem (D := D) TM Ψ₁) (hΨ₂ : IsFiveCopyFormalElem (D := D) TM Ψ₂)
    {c₁ c₂ b : Fin 5 → ℂ_[p]} (hc₁ : ∀ r : Fin 5, ‖c₁ r‖ ≤ 1) (hc₂ : ∀ r : Fin 5, ‖c₂ r‖ ≤ 1)
    (hb : ∀ r : Fin 5, ‖b r‖ ≤ 1)
    {t : D.Φ → ℂ_[p]} {ρ : D.Φ → ℝ} (ht_norm : ∀ i : D.Φ, ‖t i‖ = (p : ℝ) ^ (-ρ i))
    {κ₀ : ℂ_[p]} (hκ_norm : ‖κ₀‖ = (p : ℝ) ^ (1 - 1 / ((p : ℝ) - 1)))
    {A : D.Φ → MvPowerSeries (D.Φ ⊕ D.Φ) (New.valRingCp p)}
    (hP0 :
      let twoVarSubst : D.Φ × Fin 5 → MvPowerSeries (D.Φ ⊕ D.Φ) ℂ_[p] :=
        fun y ↦ c₁ y.2 • MvPowerSeries.X (Sum.inl y.1) + c₂ y.2 • MvPowerSeries.X (Sum.inr y.1)
      evalYZero ((Ψ₁.subst twoVarSubst).rescale (Sum.elim t t)) = 1)
    (hderiv :
      let twoVarSubst : D.Φ × Fin 5 → MvPowerSeries (D.Φ ⊕ D.Φ) ℂ_[p] :=
        fun y ↦ c₁ y.2 • MvPowerSeries.X (Sum.inl y.1) + c₂ y.2 • MvPowerSeries.X (Sum.inr y.1)
      ∀ j : D.Φ,
        MvPowerSeries.pderiv (Sum.inr j) ((Ψ₁.subst twoVarSubst).rescale (Sum.elim t t)) =
          κ₀ • ((A j).map (algebraMap (New.valRingCp p) ℂ_[p]) *
            (Ψ₁.subst twoVarSubst).rescale (Sum.elim t t)))
    {G : D.Φ → ℝ}
    (hGρ : ∀ τ : D.Φ, G τ = 1 / ((p : ℝ) - 1) - ρ τ)
    (S₀ : Finset D.Φ) (l : D.Φ → ℕ) (V l₂ : D.Φ →₀ ℕ) (α : D.Φ → D.Φ →₀ ℕ)
    (hchar :
      let diagSubst : D.Φ × Fin 5 → MvPowerSeries D.Φ ℂ_[p] :=
        fun y ↦ b y.2 • MvPowerSeries.X y.1
      (p : ℝ) ^ (-∑ τ : D.Φ, G τ * (l₂ τ : ℝ)) ≤
        ‖((∏ τ : D.Φ, (l₂ τ).factorial : ℕ) : ℂ_[p]) *
          MvPowerSeries.coeff l₂ (Ψ₂.subst diagSubst)‖)
    (hsupp : ∀ j ∈ V.support, (α j).support ⊆ S₀)
    (hα : ∀ j ∈ V.support, IsLeastDegUnitModMax (maskDiag S₀ (evalYZero (A j))) (α j))
    (hl_split : ∀ τ : D.Φ, (∑ j ∈ V.support, V j • α j) τ + V τ + l₂ τ = l τ) :
    ∃ (v : MarginalIdx D.Φ l → ℂ_[p]) (α' : MarginalIdx D.Φ l),
      v ∈ powerOneMarginalImage (D := D) TM l ∧
      (p : ℝ) ^ (-(∑ τ : D.Φ, G τ * (l τ : ℝ) +
          ∑ τ : D.Φ, (padicValNat p (l τ).factorial : ℝ) -
          ∑ τ : D.Φ, (padicValNat p (V τ).factorial : ℝ) -
          ∑ τ : D.Φ, (padicValNat p (l₂ τ).factorial : ℝ) -
          ∑ τ : D.Φ, (V τ : ℝ) -
          (∑ i : D.Φ, ((∑ j ∈ V.support, V j • α j) i : ℝ)) / ((p : ℝ) - 1))) ≤ ‖v α'‖ := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.2 hp.out.pos
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := mod_cast hp.out.one_lt
  have hp3_r : (3 : ℝ) ≤ (p : ℝ) := mod_cast hp3
  have hκ_gt1 : 1 < ‖κ₀‖ := by
    rw [hκ_norm]
    refine Real.one_lt_rpow hp_gt1 ?_
    have hp1_gt1 : (1 : ℝ) < (p : ℝ) - 1 := by linarith
    have : 1 / ((p : ℝ) - 1) < 1 := (div_lt_one (by linarith)).2 hp1_gt1
    linarith
  have ht_ne : ∀ i : D.Φ, t i ≠ 0 := fun i ↦
    norm_pos_iff.1 (by rw [ht_norm i]; exact Real.rpow_pos_of_pos hp_pos _)
  obtain ⟨v, α', hv, hge⟩ := exists_mem_powerOneMarginalImage_ge_of_fivePlusFive TM l
    (∑ j ∈ V.support, V j • α j) V l₂ hl_split hΨ₁ hΨ₂ hc₁ hc₂ hb
  have hP := norm_coeff_poincare_eq_of_masked_unitCoupling ht_ne hP0 hκ_gt1 hderiv S₀ V α hsupp hα
  have h_t : ∏ i : D.Φ, ‖t i‖ ^ ((∑ j ∈ V.support, V j • α j) i + V i) =
      (p : ℝ) ^ (-∑ i : D.Φ, ρ i * (((∑ j ∈ V.support, V j • α j) i + V i : ℕ) : ℝ)) := by
    rw [← Finset.sum_neg_distrib, Real.rpow_sum_of_pos hp_pos]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [ht_norm i, ← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]
    congr 1; ring
  have h_κ : ‖κ₀‖ ^ V.degree = (p : ℝ) ^ ((1 - 1 / ((p : ℝ) - 1)) * (V.degree : ℝ)) := by
    rw [hκ_norm, ← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]
  have hrest : (p : ℝ) ^ (-(∑ τ : D.Φ, G τ * (l₂ τ : ℝ) -
        ∑ τ : D.Φ, (padicValNat p (l₂ τ).factorial : ℝ))) ≤
      ‖MvPowerSeries.coeff l₂
        (Ψ₂.subst fun y : D.Φ × Fin 5 ↦ b y.2 • (MvPowerSeries.X y.1 : MvPowerSeries D.Φ ℂ_[p]))‖ := by
    have hfact_pos : (0 : ℝ) < ‖((∏ τ : D.Φ, (l₂ τ).factorial : ℕ) : ℂ_[p])‖ :=
      norm_pos_iff.2 (Nat.cast_ne_zero.2 (Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _).ne')
    dsimp only at hchar
    rw [norm_mul] at hchar
    have hdiv := (div_le_iff₀' hfact_pos).2 hchar
    refine le_trans (le_of_eq ?_) hdiv
    rw [norm_natCast_prod_factorial, ← Real.rpow_sub hp_pos]
    congr 1; ring
  rw [hU0, one_pow, one_mul, hP, h_t, h_κ, norm_natCast_prod_factorial,
    norm_natCast_prod_factorial] at hge
  have hge' : (p : ℝ) ^ (-∑ τ : D.Φ, (padicValNat p (l τ).factorial : ℝ)) *
      ((p : ℝ) ^ ((1 - 1 / ((p : ℝ) - 1)) * (V.degree : ℝ)) /
        ((p : ℝ) ^ (-∑ τ : D.Φ, (padicValNat p (V τ).factorial : ℝ)) *
          (p : ℝ) ^ (-∑ i : D.Φ, ρ i * (((∑ j ∈ V.support, V j • α j) i + V i : ℕ) : ℝ)))) *
      (p : ℝ) ^ (-(∑ τ : D.Φ, G τ * (l₂ τ : ℝ) -
        ∑ τ : D.Φ, (padicValNat p (l₂ τ).factorial : ℝ))) ≤ ‖v α'‖ :=
    (mul_le_mul_of_nonneg_left hrest (by positivity)).trans hge
  refine ⟨v, α', hv, le_trans (le_of_eq ?_) hge'⟩
  have h_deg : (V.degree : ℝ) = ∑ τ : D.Φ, (V τ : ℝ) := by
    rw [Finsupp.degree_eq_sum, Nat.cast_sum]
  have h_l (τ : D.Φ) : (l τ : ℝ) =
      ((∑ j ∈ V.support, V j • α j) τ : ℝ) + (V τ : ℝ) + (l₂ τ : ℝ) := by
    rw [← hl_split τ]; push_cast; ring
  have h_ρ : ∑ i : D.Φ, ρ i * (((∑ j ∈ V.support, V j • α j) i + V i : ℕ) : ℝ) =
      (∑ i : D.Φ, ((∑ j ∈ V.support, V j • α j) i : ℝ) + ∑ i : D.Φ, (V i : ℝ)) /
          ((p : ℝ) - 1) -
        (∑ i : D.Φ, G i * ((∑ j ∈ V.support, V j • α j) i : ℝ) + ∑ i : D.Φ, G i * (V i : ℝ)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.sum_div,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hGρ i]; push_cast; ring
  have h_G : ∑ τ : D.Φ, G τ * (l τ : ℝ) =
      ∑ i : D.Φ, G i * ((∑ j ∈ V.support, V j • α j) i : ℝ) + ∑ i : D.Φ, G i * (V i : ℝ) +
        ∑ τ : D.Φ, G τ * (l₂ τ : ℝ) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [h_l τ]; ring
  simp only [← Real.rpow_add hp_pos, ← Real.rpow_sub hp_pos]
  congr 1
  rw [h_deg, h_ρ, h_G]
  ring

/-- **Zero-carry source identity:** for `l = p ^ r * n + rem` with `rem < p ^ r`,
`v_p(l!) - v_p(rem!) ≤ (p ^ r * n) / (p - 1)`. -/
lemma padicValNat_factorial_sub_mod_le_div {p : ℕ} [hp : Fact p.Prime] (r n rem : ℕ)
    (hrem : rem < p ^ r) :
    (padicValNat p (p ^ r * n + rem).factorial : ℝ) - (padicValNat p rem.factorial : ℝ) ≤
      ((p ^ r * n : ℕ) : ℝ) / ((p : ℝ) - 1) := by
  have hp_pos : 0 < p := hp.out.pos
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (1 : ℝ) < p := mod_cast hp.out.one_lt; linarith
  have hnat : (p - 1) * padicValNat p (p ^ r * n + rem).factorial ≤
      p ^ r * n + (p - 1) * padicValNat p rem.factorial := by
    induction r generalizing rem with
    | zero =>
      have hrem0 : rem = 0 := by simpa using hrem
      subst hrem0
      simp only [pow_zero, one_mul, add_zero, Nat.factorial_zero]
      have h1 : (p - 1) * padicValNat p n.factorial ≤ n := by
        rw [Nat.padicValNat_def, hp.out.sub_one_mul_multiplicity_factorial]
        exact Nat.sub_le _ _
      omega
    | succ r ih =>
      have hdiv : (p ^ (r + 1) * n + rem) / p = p ^ r * n + rem / p := by
        have : p ^ (r + 1) * n + rem = rem + (p ^ r * n) * p := by rw [pow_succ]; ring
        rw [this, Nat.add_mul_div_right _ _ hp_pos, add_comm]
      have hrem_lt : rem / p < p ^ r := by
        rw [Nat.div_lt_iff_lt_mul hp_pos, ← pow_succ]; exact hrem
      have h1 := padicValNat_factorial_eq_div_add (p := p) (p ^ (r + 1) * n + rem)
      have h2 := padicValNat_factorial_eq_div_add (p := p) rem
      rw [hdiv] at h1
      have hih := ih (rem / p) hrem_lt
      have hpm : (p - 1) * (p ^ r * n) + p ^ r * n = p ^ (r + 1) * n := by
        have h1p : p - 1 + 1 = p := Nat.sub_add_cancel hp_pos
        calc (p - 1) * (p ^ r * n) + p ^ r * n = (p - 1 + 1) * (p ^ r * n) := by ring
          _ = p * (p ^ r * n) := by rw [h1p]
          _ = p ^ (r + 1) * n := by rw [pow_succ']; ring
      rw [h1, h2, mul_add, mul_add, mul_add]
      omega
  rw [le_div_iff₀' hp1_pos]
  have hnat_r : (((p - 1 : ℕ) : ℝ)) * (padicValNat p (p ^ r * n + rem).factorial : ℝ) ≤
      ((p ^ r * n : ℕ) : ℝ) + (((p - 1 : ℕ) : ℝ)) * (padicValNat p rem.factorial : ℝ) := by
    exact_mod_cast hnat
  rw [Nat.cast_pred hp_pos] at hnat_r
  linarith

/-- **Kummer carry upper bound:** for `1 ≤ m` and `n ≤ m`,
`v_p(m!) - v_p(n!) - v_p((m - n)!) ≤ log m / log p`. -/
lemma padicValNat_factorial_sub_sub_le_log {p : ℕ} [hp : Fact p.Prime] {m n : ℕ}
    (hm : 1 ≤ m) (hnm : n ≤ m) :
    (padicValNat p m.factorial : ℝ) - (padicValNat p n.factorial : ℝ) -
        (padicValNat p (m - n).factorial : ℝ) ≤
      Real.log (m : ℝ) / Real.log (p : ℝ) := by
  have hp_gt1 : (1 : ℝ) < p := mod_cast hp.out.one_lt
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hp_gt1
  have hlog_le : (Nat.log p m : ℝ) ≤ Real.log (m : ℝ) / Real.log (p : ℝ) := by
    rw [le_div_iff₀ hlogp]
    have hpow : (p : ℝ) ^ Nat.log p m ≤ (m : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self p (by omega : m ≠ 0)
    have hpos : (0 : ℝ) < (p : ℝ) ^ Nat.log p m := pow_pos (by linarith) _
    have h := Real.log_le_log hpos hpow
    rwa [Real.log_pow] at h
  have h_nat : padicValNat p m.factorial ≤
      padicValNat p n.factorial + padicValNat p (m - n).factorial + Nat.log p m := by
    have hlt_m : Nat.log p m < Nat.log p m + 1 := Nat.lt_succ_self _
    have hlt_n : Nat.log p n < Nat.log p m + 1 :=
      lt_of_le_of_lt (Nat.log_mono_right hnm) hlt_m
    have hlt_sub : Nat.log p (m - n) < Nat.log p m + 1 :=
      lt_of_le_of_lt (Nat.log_mono_right (Nat.sub_le m n)) hlt_m
    rw [Nat.padicValNat_def, Nat.padicValNat_def, Nat.padicValNat_def,
      multiplicity_factorial hlt_m,
      multiplicity_factorial hlt_n,
      multiplicity_factorial hlt_sub]
    have hterm (j : ℕ) : m / p ^ j ≤ n / p ^ j + (m - n) / p ^ j + 1 := by
      have hpj : 0 < p ^ j := pow_pos hp.out.pos j
      have h1 : m = n + (m - n) := (Nat.add_sub_of_le hnm).symm
      have h2 := Nat.div_add_mod n (p ^ j)
      have h3 := Nat.div_add_mod (m - n) (p ^ j)
      have h4 := Nat.mod_lt n hpj
      have h5 := Nat.mod_lt (m - n) hpj
      have h6 : m < p ^ j * (n / p ^ j + (m - n) / p ^ j + 2) := by
        nlinarith only [h1, h2, h3, h4, h5]
      have h7 : m / p ^ j < n / p ^ j + (m - n) / p ^ j + 2 := (Nat.div_lt_iff_lt_mul hpj).2 (by linarith)
      omega
    have hsum := Finset.sum_le_sum (s := Finset.Ico 1 (Nat.log p m + 1)) fun j _ ↦ hterm j
    simp only [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one,
      Nat.add_sub_cancel] at hsum
    exact hsum
  have h_r : (padicValNat p m.factorial : ℝ) ≤
      (padicValNat p n.factorial : ℝ) + (padicValNat p (m - n).factorial : ℝ) + (Nat.log p m : ℝ) := by
    exact_mod_cast h_nat
  linarith

open scoped Classical in
/-- Sharp logarithmic bound on `D.partnerMinSum p S τ` for `p ≤ D.k`:
gives `D.offWeight * (log(2b)/log p + 2) + 2 b / (k p)` plus `(c + 1)` ONLY when `τ` has a near pair. -/
lemma partnerMinSum_le_log_envelope (D : New.Data P) {p : ℕ} [hp : Fact p.Prime] [New.PadicPlace p]
    {S : D.Φ → Set ℕ} {τ : D.Φ} (hS0 : 0 ∉ S τ)
    {c : ℝ}
    (h_near : ∀ e : ℕ, D.IsNearPair p S τ e → (D.weight τ : ℝ) / (p : ℝ) ^ e ≤ c + 1)
    (h_uniq : ∀ e₁ e₂ : ℕ, D.IsNearPair p S τ e₁ → D.IsNearPair p S τ e₂ → e₁ = e₂) :
    D.partnerMinSum p S τ ≤
      (if ∃ e, D.IsNearPair p S τ e then c + 1 else 0) +
        (D.offWeight : ℝ) * (Real.log (2 * D.b) / Real.log (p : ℝ) + 2) +
        2 * D.b / ((D.k : ℝ) * (p : ℝ)) := by
  classical
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.2 hp.out.pos
  have hp_gt1 : (1 : ℝ) < p := mod_cast hp.out.one_lt
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hp_gt1
  have hb_ge2 : (2 : ℝ) ≤ D.b := D.le_of_hasLogBound
  have hoff_ge1 : (1 : ℝ) ≤ (D.offWeight : ℝ) := by
    rw [D.cast_offWeight]; exact D.le_of_hasLogBound
  set n : ℕ := (New.l₀ D.towerExp + 1) / 2
  have hn_lower : New.l₀ D.towerExp ≤ 2 * n := by omega
  have h_split : D.partnerMinSum p S τ =
      ∑ e ∈ Finset.range n, D.partnerMinTerm p S τ e +
        ∑' e : ℕ, D.partnerMinTerm p S τ (e + n) :=
    ((D.summable_partnerMinTerm S τ).sum_add_tsum_nat_add n).symm
  have h_tail : ∑' e : ℕ, D.partnerMinTerm p S τ (e + n) ≤ 2 * D.b / ((D.k : ℝ) * (p : ℝ)) :=
    (D.tsum_partnerMinTerm_add_le_pow S τ n).trans
      (div_le_div_of_nonneg_left (by positivity) (mul_pos (mod_cast D.k_pos) hp_pos)
        (D.k_mul_prime_le_pow_of_l₀_le hn_lower))
  -- Split `Finset.range n` at `M := Nat.log p (2 * D.natB) + 1`.
  set M : ℕ := Nat.log p (2 * D.natB)
  have hM_le : (M : ℝ) ≤ Real.log (2 * D.b) / Real.log (p : ℝ) := by
    rw [le_div_iff₀ hlogp]
    have hpow : (p : ℝ) ^ M ≤ 2 * D.b := by
      have h1 : p ^ M ≤ 2 * D.natB := Nat.pow_log_le_self p (by
        have : (1 : ℝ) ≤ (D.natB : ℝ) := by rw [D.cast_natB]; linarith
        have : 1 ≤ D.natB := by exact_mod_cast this
        omega)
      have h2 : ((p ^ M : ℕ) : ℝ) ≤ ((2 * D.natB : ℕ) : ℝ) := mod_cast h1
      simpa [Nat.cast_mul, D.cast_natB] using h2
    have h := Real.log_le_log (pow_pos hp_pos M) hpow
    rwa [Real.log_pow] at h
  have h_near_sum :
      ∑ e ∈ (Finset.range n).filter (fun e ↦ D.IsNearPair p S τ e), D.partnerMinTerm p S τ e ≤
        if ∃ e, D.IsNearPair p S τ e then c + 1 else 0 := by
    by_cases hex : ∃ e, D.IsNearPair p S τ e
    · rw [ite_eq_left hex]
      obtain ⟨e₀, he₀⟩ := hex
      have hsub : (Finset.range n).filter (fun e ↦ D.IsNearPair p S τ e) ⊆ {e₀} := fun e he ↦ by
        rw [Finset.mem_singleton]
        exact h_uniq e e₀ (Finset.mem_filter.1 he).2 he₀
      calc ∑ e ∈ (Finset.range n).filter (fun e ↦ D.IsNearPair p S τ e), D.partnerMinTerm p S τ e
          ≤ ∑ e ∈ ({e₀} : Finset ℕ), D.partnerMinTerm p S τ e :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ D.partnerMinTerm_nonneg p S τ _
        _ = D.partnerMinTerm p S τ e₀ := Finset.sum_singleton _ _
        _ ≤ c + 1 := (D.partnerMinTerm_le_div p S τ e₀).trans (h_near e₀ he₀)
    · rw [ite_eq_right hex]
      have hemp : (Finset.range n).filter (fun e ↦ D.IsNearPair p S τ e) = ∅ := by
        ext e; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        exact fun _ h ↦ hex ⟨e, h⟩
      rw [hemp, Finset.sum_empty]
  have h_non_near :
      ∑ e ∈ (Finset.range n).filter (fun e ↦ ¬D.IsNearPair p S τ e), D.partnerMinTerm p S τ e ≤
        (D.offWeight : ℝ) * (Real.log (2 * D.b) / Real.log (p : ℝ) + 2) := by
    -- Split `¬IsNearPair` terms into `e ≤ M` (≤ `M + 1` terms, each `≤ D.offWeight`; `e = 0` is `0`)
    -- and `e > M` (each `≤ D.b / p ^ e`, geometric sum `≤ 1 ≤ D.offWeight`).
    have hsplit2 := (Finset.sum_filter_add_sum_filter_not
      ((Finset.range n).filter (fun e ↦ ¬D.IsNearPair p S τ e)) (fun e ↦ e ≤ M)
      (fun e ↦ D.partnerMinTerm p S τ e)).symm
    have hlow : ∑ e ∈ ((Finset.range n).filter (fun e ↦ ¬D.IsNearPair p S τ e)).filter (fun e ↦ e ≤ M),
        D.partnerMinTerm p S τ e ≤ (D.offWeight : ℝ) * (M : ℝ) := by
      have hsub : ((Finset.range n).filter (fun e ↦ ¬D.IsNearPair p S τ e)).filter (fun e ↦ e ≤ M) ⊆
          insert 0 (Finset.Icc 1 M) := fun e he ↦ by
        have hle : e ≤ M := (Finset.mem_filter.1 he).2
        by_cases h0 : e = 0
        · exact Finset.mem_insert.2 (Or.inl h0)
        · exact Finset.mem_insert.2 (Or.inr (Finset.mem_Icc.2 ⟨Nat.pos_of_ne_zero h0, hle⟩))
      have hterm_le : ∀ e ∈ ((Finset.range n).filter (fun e ↦ ¬D.IsNearPair p S τ e)).filter (fun e ↦ e ≤ M),
          D.partnerMinTerm p S τ e ≤ if e = 0 then 0 else (D.offWeight : ℝ) := by
        intro e he
        by_cases h0 : e = 0
        · subst h0
          rw [ite_eq_left rfl, New.Data.partnerMinTerm, Set.indicator_of_notMem hS0]
        · rw [ite_eq_right h0]
          have h1 := Finset.mem_filter.1 (Finset.mem_filter.1 he).1
          have he_lt : 2 * e < New.l₀ D.towerExp := by
            have := Finset.mem_range.1 h1.1; omega
          rw [D.cast_offWeight]
          exact D.partnerMinTerm_le_of_not_isNearPair hS0 he_lt h1.2
      calc ∑ e ∈ ((Finset.range n).filter (fun e ↦ ¬D.IsNearPair p S τ e)).filter (fun e ↦ e ≤ M),
              D.partnerMinTerm p S τ e
          ≤ ∑ e ∈ ((Finset.range n).filter (fun e ↦ ¬D.IsNearPair p S τ e)).filter (fun e ↦ e ≤ M),
              (if e = 0 then (0 : ℝ) else (D.offWeight : ℝ)) := Finset.sum_le_sum hterm_le
        _ ≤ ∑ e ∈ insert 0 (Finset.Icc 1 M), (if e = 0 then (0 : ℝ) else (D.offWeight : ℝ)) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ ↦ by split_ifs <;> positivity
        _ = (M : ℝ) * (D.offWeight : ℝ) := by
              rw [Finset.sum_insert (by simp), ite_eq_left rfl, zero_add]
              have hcongr : ∑ e ∈ Finset.Icc 1 M, (if e = 0 then (0 : ℝ) else (D.offWeight : ℝ)) =
                  ∑ _e ∈ Finset.Icc 1 M, (D.offWeight : ℝ) :=
                Finset.sum_congr rfl fun e he ↦ ite_eq_right (by have := (Finset.mem_Icc.1 he).1; omega)
              rw [hcongr, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        _ = (D.offWeight : ℝ) * (M : ℝ) := mul_comm _ _
    have hhi : ∑ e ∈ ((Finset.range n).filter (fun e ↦ ¬D.IsNearPair p S τ e)).filter (fun e ↦ ¬e ≤ M),
        D.partnerMinTerm p S τ e ≤ (D.offWeight : ℝ) * 2 := by
      have h_le_tail : ∑ e ∈ ((Finset.range n).filter (fun e ↦ ¬D.IsNearPair p S τ e)).filter (fun e ↦ ¬e ≤ M),
          D.partnerMinTerm p S τ e ≤ ∑' e : ℕ, D.partnerMinTerm p S τ (e + (M + 1)) := by
        let S_hi := ((Finset.range n).filter (fun e ↦ ¬D.IsNearPair p S τ e)).filter (fun e ↦ ¬e ≤ M)
        let S_shift : Finset ℕ := S_hi.image (fun e ↦ e - (M + 1))
        have h_eq : ∑ e ∈ S_hi, D.partnerMinTerm p S τ e =
            ∑ k ∈ S_shift, D.partnerMinTerm p S τ (k + (M + 1)) := by
          rw [Finset.sum_image]
          · refine Finset.sum_congr rfl fun e he ↦ ?_
            have hgt : M + 1 ≤ e := by have := (Finset.mem_filter.1 he).2; omega
            rw [Nat.sub_add_cancel hgt]
          · intro a ha b hb hab
            have h1 : M + 1 ≤ a := by have := (Finset.mem_filter.1 ha).2; omega
            have h2 : M + 1 ≤ b := by have := (Finset.mem_filter.1 hb).2; omega
            dsimp only at hab
            omega
        rw [h_eq]
        exact ((summable_nat_add_iff (M + 1)).2 (D.summable_partnerMinTerm S τ)).sum_le_tsum
          S_shift (fun _ _ ↦ D.partnerMinTerm_nonneg p S τ _)
      have h_pow_gt : 2 * D.b < (p : ℝ) ^ (M + 1) := by
        have h1 : 2 * D.natB < p ^ (M + 1) := Nat.lt_pow_succ_log_self hp.out.one_lt (2 * D.natB)
        have h2 : ((2 * D.natB : ℕ) : ℝ) < ((p ^ (M + 1) : ℕ) : ℝ) := mod_cast h1
        simpa [Nat.cast_mul, D.cast_natB] using h2
      have h_bd : 2 * D.b / (p : ℝ) ^ (M + 1) ≤ 1 :=
        (div_le_one (pow_pos hp_pos _)).2 h_pow_gt.le
      calc ∑ e ∈ ((Finset.range n).filter (fun e ↦ ¬D.IsNearPair p S τ e)).filter (fun e ↦ ¬e ≤ M),
              D.partnerMinTerm p S τ e
          ≤ ∑' e : ℕ, D.partnerMinTerm p S τ (e + (M + 1)) := h_le_tail
        _ ≤ 2 * D.b / (p : ℝ) ^ (M + 1) := D.tsum_partnerMinTerm_add_le_pow S τ (M + 1)
        _ ≤ 1 := h_bd
        _ ≤ (D.offWeight : ℝ) * 2 := by linarith
    have hM_mul : (D.offWeight : ℝ) * (M : ℝ) ≤ (D.offWeight : ℝ) * (Real.log (2 * D.b) / Real.log (p : ℝ)) :=
      mul_le_mul_of_nonneg_left hM_le (Nat.cast_nonneg _)
    linarith
  have hrange := (Finset.sum_filter_add_sum_filter_not (Finset.range n)
    (fun e ↦ D.IsNearPair p S τ e) (fun e ↦ D.partnerMinTerm p S τ e)).symm
  linarith

/-- **Pure arithmetic small-prime near-pair allocation (`3 ≤ p ≤ D.k`, `p ∉ S_bad`, eq. (13)):**
constructs `(V, l₂, α)` supported on the near-pair matching `Φ₀` with `U + V + l₂ = l` and
proves the exit-rates exponent is at most the clipped Frobenius exit sum plus
`h1ErrorEnvelope D S_bad l p`. Separated from `ERH.ThetaModel` / `MvPowerSeries` for fast kernel
checking. -/
private lemma exists_smallPrime_nearPair_allocation (D : New.Data P) {p : ℕ} [hp : Fact p.Prime]
    [New.PadicPlace p] {S_bad : Finset ℕ} {l : D.Φ → ℕ}
    (hl : ∀ τ : D.Φ, (D.weight τ : ℝ) ≤ l τ ∧ (l τ : ℝ) ≤ D.weight τ + D.x ^ 42)
    (hp3 : 3 ≤ p) (hpk : p ≤ D.k) (hp_notS : p ∉ S_bad)
    (hcop : p.Coprime (P.q₁ D.towerExp)) (hp_d : p ≠ P.d) :
    let S_ex : D.Φ → Set ℕ := P.frobExitSet D.towerExp p
    let Φ₀ : Finset D.Φ := @Finset.filter D.Φ (fun τ ↦ ∃ e, D.IsNearPair p S_ex τ e)
      (Classical.decPred _) Finset.univ
    ∃ (V l₂ : D.Φ →₀ ℕ) (α : D.Φ → D.Φ →₀ ℕ),
      (∀ j ∈ V.support, ∃ τ ∈ Φ₀,
        j = P.partner D.towerExp p (D.nearPairExponent p S_ex τ) τ ∧
        α j = Finsupp.single τ (p ^ D.nearPairExponent p S_ex τ)) ∧
      (∀ σ : D.Φ, (∑ j ∈ V.support, V j • α j) σ + V σ + l₂ σ = l σ) ∧
      ∑ τ : D.Φ, (∑' n : ℕ, (S_ex τ).indicator (fun n ↦ ((p : ℝ)⁻¹) ^ n) n) * (l τ : ℝ) +
          ∑ τ : D.Φ, (padicValNat p (l τ).factorial : ℝ) -
          ∑ τ : D.Φ, (padicValNat p (V τ).factorial : ℝ) -
          ∑ τ : D.Φ, (padicValNat p (l₂ τ).factorial : ℝ) -
          ∑ τ : D.Φ, (V τ : ℝ) -
          (∑ i : D.Φ, ((∑ j ∈ V.support, V j • α j) i : ℝ)) / ((p : ℝ) - 1) ≤
        (∑ τ : D.Φ, ∑' n : ℕ, (S_ex τ).indicator
          (fun n ↦ ((D.weight τ : ℝ) / (p : ℝ) ^ n -
            (D.weight (P.partner D.towerExp p n τ) : ℝ))⁺) n) +
          h1ErrorEnvelope D S_bad l p := by
  classical
  have hp_pr : p.Prime := hp.out
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.2 hp_pr.pos
  have hp_gt1 : (1 : ℝ) < p := mod_cast hp_pr.one_lt
  have hpm1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hp_q1 : ¬p ∣ P.q₁ D.towerExp := hp_pr.coprime_iff_not_dvd.1 hcop
  have hp_discr : ¬(p : ℤ) ∣ NumberField.discr kBase :=
    ERH.not_dvd_discr_of_not_dvd_q₁ P hp_q1
  let S_ex : D.Φ → Set ℕ := P.frobExitSet D.towerExp p
  have hS0 : ∀ τ : D.Φ, 0 ∉ S_ex τ := fun τ h0 ↦ by
    have h1 := (ERH.cmFieldWord_exitTimes_eq_frobExitSet P hp_q1 hp_discr hp_d τ).symm
    dsimp only [S_ex] at h0
    rw [h1] at h0; exact lt_irrefl 0 h0.1
  let G (τ : D.Φ) : ℝ := ∑' n : ℕ, (S_ex τ).indicator (fun n ↦ ((p : ℝ)⁻¹) ^ n) n
  let Φ₀ : Finset D.Φ := @Finset.filter D.Φ (fun τ ↦ ∃ e, D.IsNearPair p S_ex τ e)
    (Classical.decPred _) Finset.univ
  let e_np (τ : D.Φ) : ℕ := D.nearPairExponent p S_ex τ
  let pr_np (τ : D.Φ) : D.Φ := P.partner D.towerExp p (e_np τ) τ
  have hnp (τ : D.Φ) (hτ : τ ∈ Φ₀) : D.IsNearPair p S_ex τ (e_np τ) :=
    New.Data.isNearPair_nearPairExponent (Finset.mem_filter.1 hτ).2
  have hpr_inj : Set.InjOn pr_np (Φ₀ : Set D.Φ) := fun τ₁ h₁ τ₂ h₂ heq ↦
    ((hnp τ₁ h₁).eq_and_eq_of_partner_eq hcop hpk (hnp τ₂ h₂) heq).1
  have hdisj : Disjoint Φ₀ (Φ₀.image pr_np) := by
    rw [Finset.disjoint_left]
    intro τ hτ himg
    obtain ⟨τ', hτ', heq⟩ := Finset.mem_image.1 himg
    exact (hnp τ' hτ').end_ne_start hcop hpk (hnp τ hτ) heq
  have hcard_Φ₀ : 2 * Φ₀.card ≤ D.f := by
    have h1 : (Φ₀ ∪ Φ₀.image pr_np).card ≤ Fintype.card D.Φ := Finset.card_le_univ _
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hpr_inj] at h1
    change 2 * Φ₀.card ≤ Fintype.card D.Φ
    omega
  let n_np (τ : D.Φ) : ℕ := l τ / p ^ e_np τ
  have hl_2b (τ : D.Φ) : (l τ : ℝ) ≤ 2 * D.b := by
    have h1 : (D.weight τ : ℝ) ≤ D.b := D.weight_le_b τ
    have h2 : D.x ^ 42 ≤ D.b := D.le_of_hasLogBound
    linarith [(hl τ).2]
  have hn_le_target (τ : D.Φ) (hτ : τ ∈ Φ₀) : n_np τ ≤ l (pr_np τ) := by
    have h1 : D.natB ≤ l (pr_np τ) := by
      have hwt : D.weight (pr_np τ) = D.natB := by
        rw [D.weight_eq, ite_eq_left (hnp τ hτ).end_mem]
      exact_mod_cast (hwt ▸ (hl (pr_np τ)).1 : (D.natB : ℝ) ≤ l (pr_np τ))
    have h2 : (n_np τ : ℝ) ≤ D.b := by
      have hdiv : (n_np τ : ℝ) ≤ (l τ : ℝ) / (p : ℝ) ^ e_np τ := by
        simpa [Nat.cast_pow] using (Nat.cast_div_le (m := l τ) (n := p ^ e_np τ) (α := ℝ))
      have hpe : (3 : ℝ) ≤ (p : ℝ) ^ e_np τ := by
        have he1 : 1 ≤ e_np τ := (hnp τ hτ).pos
        have hp3r : (3 : ℝ) ≤ (p : ℝ) := mod_cast hp3
        exact hp3r.trans (le_self_pow₀ hp_gt1.le (by omega))
      have hb_pos : (0 : ℝ) < D.b := Real.exp_pos _
      calc (n_np τ : ℝ) ≤ (l τ : ℝ) / (p : ℝ) ^ e_np τ := hdiv
        _ ≤ (2 * D.b) / 3 := by
              calc (l τ : ℝ) / (p : ℝ) ^ e_np τ ≤ (2 * D.b) / (p : ℝ) ^ e_np τ :=
                    div_le_div_of_nonneg_right (hl_2b τ) (by positivity)
                _ ≤ (2 * D.b) / 3 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hpe
        _ ≤ D.b := by linarith
    have h2' : n_np τ ≤ D.natB := by exact_mod_cast (by rwa [← D.cast_natB] at h2 : (n_np τ : ℝ) ≤ D.natB)
    exact h2'.trans h1
  let V : D.Φ →₀ ℕ := ∑ τ ∈ Φ₀, Finsupp.single (pr_np τ) (n_np τ)
  let α : D.Φ → D.Φ →₀ ℕ := fun j ↦
    if h : ∃ τ ∈ Φ₀, pr_np τ = j then
      Finsupp.single h.choose (p ^ e_np h.choose)
    else 0
  have hV_apply_pr (τ : D.Φ) (hτ : τ ∈ Φ₀) : V (pr_np τ) = n_np τ := by
    simp only [V, Finsupp.finsetSum_apply]
    rw [Finset.sum_eq_single τ]
    · simp
    · intro τ' hτ' hne
      have hne_pr : pr_np τ' ≠ pr_np τ := fun heq ↦ hne (hpr_inj hτ' hτ heq)
      simp [hne_pr]
    · intro h; exact absurd hτ h
  have hV_apply_notImg (j : D.Φ) (hj : j ∉ Φ₀.image pr_np) : V j = 0 := by
    simp only [V, Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun τ hτ ↦ ?_
    have hne : pr_np τ ≠ j := fun heq ↦ hj (Finset.mem_image.2 ⟨τ, hτ, heq⟩)
    simp [hne]
  have hV_supp : V.support ⊆ Φ₀.image pr_np := fun j hj ↦ by
    by_contra hnot
    exact Finsupp.mem_support_iff.1 hj (hV_apply_notImg j hnot)
  have hα_pr (τ : D.Φ) (hτ : τ ∈ Φ₀) : α (pr_np τ) = Finsupp.single τ (p ^ e_np τ) := by
    have hex : ∃ τ' ∈ Φ₀, pr_np τ' = pr_np τ := ⟨τ, hτ, rfl⟩
    dsimp only [α]
    rw [dite_eq_left hex]
    have hchoose : hex.choose = τ := hpr_inj hex.choose_spec.1 hτ hex.choose_spec.2
    rw [hchoose]
  have hU_eq : ∑ j ∈ V.support, V j • α j = ∑ τ ∈ Φ₀, Finsupp.single τ (p ^ e_np τ * n_np τ) := by
    calc ∑ j ∈ V.support, V j • α j
        = ∑ j ∈ Φ₀.image pr_np, V j • α j := by
            refine Finset.sum_subset hV_supp fun j _ hnot ↦ ?_
            have h0 : V j = 0 := Finsupp.notMem_support_iff.1 hnot
            rw [h0, zero_smul]
      _ = ∑ τ ∈ Φ₀, V (pr_np τ) • α (pr_np τ) := Finset.sum_image (fun a ha b hb h ↦ hpr_inj ha hb h)
      _ = ∑ τ ∈ Φ₀, Finsupp.single τ (p ^ e_np τ * n_np τ) := by
            refine Finset.sum_congr rfl fun τ hτ ↦ ?_
            rw [hV_apply_pr τ hτ, hα_pr τ hτ, Finsupp.smul_single, smul_eq_mul, mul_comm]
  have hU_apply (τ : D.Φ) :
      (∑ j ∈ V.support, V j • α j) τ = if τ ∈ Φ₀ then p ^ e_np τ * n_np τ else 0 := by
    rw [hU_eq, Finsupp.finsetSum_apply]
    by_cases hτ : τ ∈ Φ₀
    · rw [ite_eq_left hτ, Finset.sum_eq_single τ]
      · simp
      · intro τ' _ hne; simp [hne]
      · intro h; exact absurd hτ h
    · rw [ite_eq_right hτ]
      refine Finset.sum_eq_zero fun τ' hτ' ↦ ?_
      have hne : τ' ≠ τ := fun heq ↦ hτ (heq ▸ hτ')
      simp [hne]
  have hUV_le (σ : D.Φ) : (∑ j ∈ V.support, V j • α j) σ + V σ ≤ l σ := by
    rw [hU_apply σ]
    by_cases hσ : σ ∈ Φ₀
    · have hnotImg : σ ∉ Φ₀.image pr_np := Finset.disjoint_left.1 hdisj hσ
      rw [ite_eq_left hσ, hV_apply_notImg σ hnotImg, add_zero]
      exact Nat.mul_div_le (l σ) (p ^ e_np σ)
    · rw [ite_eq_right hσ, zero_add]
      by_cases himg : σ ∈ Φ₀.image pr_np
      · obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 himg
        rw [hV_apply_pr τ hτ]
        exact hn_le_target τ hτ
      · rw [hV_apply_notImg σ himg]; exact Nat.zero_le _
  let l₂ : D.Φ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun σ ↦
    l σ - ((∑ j ∈ V.support, V j • α j) σ + V σ)
  have hl_split : ∀ σ : D.Φ, (∑ j ∈ V.support, V j • α j) σ + V σ + l₂ σ = l σ := fun σ ↦ by
    dsimp only [l₂]
    rw [Finsupp.equivFunOnFinite_symm_apply_apply]
    exact Nat.add_sub_of_le (hUV_le σ)
  refine ⟨V, l₂, α, fun j hj ↦ ?_, hl_split, ?_⟩
  · obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 (hV_supp hj)
    exact ⟨τ, hτ, rfl, hα_pr τ hτ⟩
  -- Step 1: Factorial & carry sum `∑ (v_p(l σ !) - v_p(V σ !) - v_p(l₂ σ !)) - |U| / (p - 1)`.
  have h_fact_carry :
      ∑ σ : D.Φ, (padicValNat p (l σ).factorial : ℝ) -
        ∑ σ : D.Φ, (padicValNat p (V σ).factorial : ℝ) -
        ∑ σ : D.Φ, (padicValNat p (l₂ σ).factorial : ℝ) -
        (∑ σ : D.Φ, ((∑ j ∈ V.support, V j • α j) σ : ℝ)) / ((p : ℝ) - 1) ≤
      (Φ₀.card : ℝ) * (Real.log (2 * D.b) / Real.log (p : ℝ)) := by
    have h_rewrite :
        ∑ σ : D.Φ, (padicValNat p (l σ).factorial : ℝ) -
          ∑ σ : D.Φ, (padicValNat p (V σ).factorial : ℝ) -
          ∑ σ : D.Φ, (padicValNat p (l₂ σ).factorial : ℝ) -
          (∑ σ : D.Φ, ((∑ j ∈ V.support, V j • α j) σ : ℝ)) / ((p : ℝ) - 1) =
        ∑ σ : D.Φ, ((padicValNat p (l σ).factorial : ℝ) - (padicValNat p (V σ).factorial : ℝ) -
          (padicValNat p (l₂ σ).factorial : ℝ) -
          (((∑ j ∈ V.support, V j • α j) σ : ℝ)) / ((p : ℝ) - 1)) := by
      rw [Finset.sum_div]; simp only [Finset.sum_sub_distrib]
    rw [h_rewrite]
    have hterm (σ : D.Φ) :
        (padicValNat p (l σ).factorial : ℝ) - (padicValNat p (V σ).factorial : ℝ) -
          (padicValNat p (l₂ σ).factorial : ℝ) -
          (((∑ j ∈ V.support, V j • α j) σ : ℝ)) / ((p : ℝ) - 1) ≤
        if σ ∈ Φ₀.image pr_np then Real.log (2 * D.b) / Real.log (p : ℝ) else 0 := by
      by_cases hσ : σ ∈ Φ₀
      · have hnotImg : σ ∉ Φ₀.image pr_np := Finset.disjoint_left.1 hdisj hσ
        rw [ite_eq_right hnotImg, hU_apply σ, ite_eq_left hσ, hV_apply_notImg σ hnotImg]
        have hl₂_eq : l₂ σ = l σ % p ^ e_np σ := by
          have hsp := hl_split σ
          rw [hU_apply σ, ite_eq_left hσ, hV_apply_notImg σ hnotImg, add_zero] at hsp
          have hdm := Nat.div_add_mod (l σ) (p ^ e_np σ)
          dsimp only [n_np] at hsp
          omega
        have hl_eq : l σ = p ^ e_np σ * n_np σ + l σ % p ^ e_np σ :=
          (Nat.div_add_mod (l σ) (p ^ e_np σ)).symm
        have hrem_lt : l σ % p ^ e_np σ < p ^ e_np σ :=
          Nat.mod_lt _ (pow_pos hp_pr.pos _)
        have h0fac : padicValNat p (0 : ℕ).factorial = 0 := by
          rw [Nat.factorial_zero, Nat.padicValNat_def, multiplicity_eq_zero_of_not_dvd hp_pr.not_dvd_one]
        have h_mod := padicValNat_factorial_sub_mod_le_div (p := p) (e_np σ) (n_np σ)
          (l σ % p ^ e_np σ) hrem_lt
        rw [← hl_eq] at h_mod
        rw [h0fac, Nat.cast_zero, sub_zero, hl₂_eq]
        linarith only [h_mod]
      · rw [hU_apply σ, ite_eq_right hσ, Nat.cast_zero, zero_div, sub_zero]
        by_cases himg : σ ∈ Φ₀.image pr_np
        · rw [ite_eq_left himg]
          obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 himg
          have hV_eq : V (pr_np τ) = n_np τ := hV_apply_pr τ hτ
          have hl₂_eq : l₂ (pr_np τ) = l (pr_np τ) - n_np τ := by
            have hsp := hl_split (pr_np τ)
            rw [hU_apply (pr_np τ), ite_eq_right hσ, zero_add, hV_eq] at hsp
            omega
          have hl_pos : 1 ≤ l (pr_np τ) := by
            have hwt : D.weight (pr_np τ) = D.natB := by rw [D.weight_eq, ite_eq_left (hnp τ hτ).end_mem]
            have h1 : (1 : ℝ) ≤ D.b := D.le_of_hasLogBound
            have h2 : (1 : ℝ) ≤ (l (pr_np τ) : ℝ) := by
              have := (hl (pr_np τ)).1; rw [hwt, D.cast_natB] at this; linarith
            exact_mod_cast h2
          rw [hV_eq, hl₂_eq]
          have hk := padicValNat_factorial_sub_sub_le_log (p := p) hl_pos (hn_le_target τ hτ)
          have hlog_le : Real.log (l (pr_np τ) : ℝ) / Real.log (p : ℝ) ≤
              Real.log (2 * D.b) / Real.log (p : ℝ) :=
            div_le_div_of_nonneg_right
              (Real.log_le_log (by exact_mod_cast hl_pos) (hl_2b (pr_np τ)))
              (Real.log_pos hp_gt1).le
          exact hk.trans hlog_le
        · rw [ite_eq_right himg, hV_apply_notImg σ himg]
          have hl₂_eq : l₂ σ = l σ := by
            have hsp := hl_split σ
            rw [hU_apply σ, ite_eq_right hσ, hV_apply_notImg σ himg, add_zero, zero_add] at hsp
            exact hsp
          have h0fac : padicValNat p (0 : ℕ).factorial = 0 := by
            rw [Nat.factorial_zero, Nat.padicValNat_def, multiplicity_eq_zero_of_not_dvd hp_pr.not_dvd_one]
          rw [hl₂_eq, h0fac, Nat.cast_zero]; linarith
    calc ∑ σ : D.Φ, ((padicValNat p (l σ).factorial : ℝ) - (padicValNat p (V σ).factorial : ℝ) -
            (padicValNat p (l₂ σ).factorial : ℝ) -
            (((∑ j ∈ V.support, V j • α j) σ : ℝ)) / ((p : ℝ) - 1))
        ≤ ∑ σ : D.Φ, (if σ ∈ Φ₀.image pr_np then Real.log (2 * D.b) / Real.log (p : ℝ) else 0) :=
          Finset.sum_le_sum fun σ _ ↦ hterm σ
      _ = ((Φ₀.image pr_np).card : ℝ) * (Real.log (2 * D.b) / Real.log (p : ℝ)) := by
          have hfilt : Finset.univ.filter (fun σ : D.Φ ↦ σ ∈ Φ₀.image pr_np) = Φ₀.image pr_np := by
            ext σ; simp
          rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul]
      _ = (Φ₀.card : ℝ) * (Real.log (2 * D.b) / Real.log (p : ℝ)) := by
          rw [Finset.card_image_of_injOn hpr_inj]
  -- Step 2: `∑ G τ * l τ - ∑ V τ` vs clipped exit sum + envelope terms.
  have hV_sum : ∑ σ : D.Φ, (V σ : ℝ) = ∑ τ ∈ Φ₀, (n_np τ : ℝ) := by
    calc ∑ σ : D.Φ, (V σ : ℝ)
        = ∑ σ ∈ Φ₀.image pr_np, (V σ : ℝ) := by
            symm; refine Finset.sum_subset (Finset.subset_univ _) fun σ _ hnot ↦ ?_
            rw [hV_apply_notImg σ hnot, Nat.cast_zero]
      _ = ∑ τ ∈ Φ₀, (V (pr_np τ) : ℝ) := Finset.sum_image (fun a ha b hb h ↦ hpr_inj ha hb h)
      _ = ∑ τ ∈ Φ₀, (n_np τ : ℝ) := Finset.sum_congr rfl fun τ hτ ↦ by rw [hV_apply_pr τ hτ]
  have hG_le1 (τ : D.Φ) : G τ ≤ 1 / ((p : ℝ) - 1) := by
    have h_geom : Summable fun n : ℕ ↦ ((p : ℝ)⁻¹) ^ n :=
      summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp_gt1)
    have h_sum1 : (∑' n : ℕ, if 1 ≤ n then ((p : ℝ)⁻¹) ^ n else 0) = 1 / ((p : ℝ) - 1) := by
      have h1 := h_geom.sum_add_tsum_nat_add 1
      rw [Finset.sum_range_one, pow_zero] at h1
      have h2 : (∑' n : ℕ, if 1 ≤ n then ((p : ℝ)⁻¹) ^ n else 0) =
          ∑' n : ℕ, ((p : ℝ)⁻¹) ^ (n + 1) := by
        have hs : Summable fun n : ℕ ↦ if 1 ≤ n then ((p : ℝ)⁻¹) ^ n else 0 :=
          h_geom.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
            (fun _ ↦ by split_ifs; exact le_rfl; positivity)
        have hsp := hs.sum_add_tsum_nat_add 1
        rw [Finset.sum_range_one] at hsp
        simp only [show ¬(1 ≤ 0) by omega, ↓reduceIte, zero_add] at hsp
        rw [← hsp]; exact tsum_congr fun n ↦ by simp
      rw [h2]
      have htot := tsum_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp_gt1)
      have h_sub : ∑' n : ℕ, ((p : ℝ)⁻¹) ^ (n + 1) = (1 - (p : ℝ)⁻¹)⁻¹ - 1 := by linarith
      rw [h_sub]; field_simp [hp_pos.ne', hpm1_pos.ne']; ring
    rw [← h_sum1]
    refine Summable.tsum_le_tsum (fun n ↦ ?_)
      (h_geom.of_nonneg_of_le (fun n ↦ by by_cases h : n ∈ S_ex τ <;> simp [h])
        (fun n ↦ by by_cases h : n ∈ S_ex τ <;> simp [h]))
      (h_geom.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
        (fun _ ↦ by split_ifs; exact le_rfl; positivity))
    by_cases hn : n ∈ S_ex τ
    · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero fun h0 ↦ hS0 τ (h0 ▸ hn)
      rw [Set.indicator_of_mem hn, ite_eq_left hn1]
    · rw [Set.indicator_of_notMem hn]; split_ifs <;> positivity
  have hG_diff :
      ∑ τ : D.Φ, G τ * (l τ : ℝ) ≤
        ∑ τ : D.Φ, G τ * (D.weight τ : ℝ) + (D.f : ℝ) * D.x ^ 42 / ((p : ℝ) - 1) := by
    have h1 : ∀ τ : D.Φ, G τ * (l τ : ℝ) ≤ G τ * (D.weight τ : ℝ) + D.x ^ 42 / ((p : ℝ) - 1) := fun τ ↦ by
      have hG_nn : 0 ≤ G τ := tsum_nonneg fun n ↦ by by_cases h : n ∈ S_ex τ <;> simp [h]
      have hx42_nn : 0 ≤ D.x ^ 42 := by have : (1 : ℝ) ≤ D.x := D.le_of_hasLogBound; positivity
      have hle1 : G τ * (l τ : ℝ) ≤ G τ * ((D.weight τ : ℝ) + D.x ^ 42) :=
        mul_le_mul_of_nonneg_left (hl τ).2 hG_nn
      have hle2 : G τ * D.x ^ 42 ≤ D.x ^ 42 / ((p : ℝ) - 1) :=
        (mul_le_mul_of_nonneg_right (hG_le1 τ) hx42_nn).trans_eq (by ring)
      linarith
    calc ∑ τ : D.Φ, G τ * (l τ : ℝ)
        ≤ ∑ τ : D.Φ, (G τ * (D.weight τ : ℝ) + D.x ^ 42 / ((p : ℝ) - 1)) :=
          Finset.sum_le_sum fun τ _ ↦ h1 τ
      _ = ∑ τ : D.Φ, G τ * (D.weight τ : ℝ) + (D.f : ℝ) * D.x ^ 42 / ((p : ℝ) - 1) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc]
  have h_comp := D.sum_exitGamma_mul_weight_sub_clippedSum p S_ex
  have h_pmin_sum :
      ∑ τ : D.Φ, D.partnerMinSum p S_ex τ - ∑ τ ∈ Φ₀, (n_np τ : ℝ) ≤
        (Φ₀.card : ℝ) +
          (D.f : ℝ) * ((D.offWeight : ℝ) * (Real.log (2 * D.b) / Real.log (p : ℝ) + 2) +
            2 * D.b / ((D.k : ℝ) * (p : ℝ))) := by
    have hterm (τ : D.Φ) :
        D.partnerMinSum p S_ex τ - (if τ ∈ Φ₀ then (n_np τ : ℝ) else 0) ≤
          (if τ ∈ Φ₀ then (1 : ℝ) else 0) +
            (D.offWeight : ℝ) * (Real.log (2 * D.b) / Real.log (p : ℝ) + 2) +
            2 * D.b / ((D.k : ℝ) * (p : ℝ)) := by
      have huniq : ∀ e₁ e₂, D.IsNearPair p S_ex τ e₁ → D.IsNearPair p S_ex τ e₂ → e₁ = e₂ :=
        fun _ _ h₁ h₂ ↦ h₁.exponent_unique hcop hpk h₂
      have hnear_bd : ∀ e, D.IsNearPair p S_ex τ e →
          (D.weight τ : ℝ) / (p : ℝ) ^ e ≤ (if τ ∈ Φ₀ then (n_np τ : ℝ) else 0) + 1 := by
        intro e he
        have hτ : τ ∈ Φ₀ := Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨e, he⟩⟩
        rw [ite_eq_left hτ]
        have he_eq : e = e_np τ := he.exponent_unique hcop hpk (hnp τ hτ)
        subst he_eq
        have h1 : (D.weight τ : ℝ) ≤ (l τ : ℝ) := (hl τ).1
        have h2 : l τ < p ^ e_np τ * (n_np τ + 1) := by
          have hdm := Nat.div_add_mod (l τ) (p ^ e_np τ)
          have hml := Nat.mod_lt (l τ) (pow_pos hp_pr.pos (e_np τ))
          dsimp only [n_np]; nlinarith
        have h2r : (l τ : ℝ) < (p : ℝ) ^ e_np τ * ((n_np τ : ℝ) + 1) := by
          exact_mod_cast h2
        rw [div_le_iff₀ (pow_pos hp_pos _)]
        linarith
      have hpm := partnerMinSum_le_log_envelope D (hS0 τ)
        (c := if τ ∈ Φ₀ then (n_np τ : ℝ) else 0) hnear_bd huniq
      have hiff : (∃ e, D.IsNearPair p S_ex τ e) ↔ τ ∈ Φ₀ := by simp [Φ₀]
      by_cases hτ : τ ∈ Φ₀
      · rw [ite_eq_left (hiff.2 hτ), ite_eq_left hτ] at hpm
        rw [ite_eq_left hτ, ite_eq_left hτ]; linarith only [hpm]
      · rw [ite_eq_right (mt hiff.1 hτ)] at hpm
        rw [ite_eq_right hτ, ite_eq_right hτ]; linarith only [hpm]
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset D.Φ)) fun τ _ ↦ hterm τ
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul] at hsum
    have h1 : ∑ τ : D.Φ, (if τ ∈ Φ₀ then (n_np τ : ℝ) else 0) = ∑ τ ∈ Φ₀, (n_np τ : ℝ) := by
      have hfilt : Finset.univ.filter (fun τ : D.Φ ↦ τ ∈ Φ₀) = Φ₀ := by ext τ; simp
      rw [← Finset.sum_filter, hfilt]
    have h2 : ∑ τ : D.Φ, (if τ ∈ Φ₀ then (1 : ℝ) else 0) = (Φ₀.card : ℝ) := by
      have hfilt : Finset.univ.filter (fun τ : D.Φ ↦ τ ∈ Φ₀) = Φ₀ := by ext τ; simp
      rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [h1, h2] at hsum
    linarith only [hsum]
  have hp_le_2b : p ≤ 2 * D.natB := by
    have h1 : (D.k : ℝ) ≤ D.b := D.le_of_hasLogBound
    have h2 : (p : ℝ) ≤ 2 * (D.natB : ℝ) := by
      rw [D.cast_natB]; linarith [show (p : ℝ) ≤ D.k by exact_mod_cast hpk, Real.exp_pos D.logB]
    exact_mod_cast h2
  have hp_mem : p ∈ (Finset.Icc 2 (2 * D.natB)).filter Nat.Prime :=
    Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hp_pr.two_le, hp_le_2b⟩, hp_pr⟩
  have henv : h1ErrorEnvelope D S_bad l p =
      (D.f : ℝ) * (D.x ^ 42 + (D.offWeight : ℝ)) / ((p : ℝ) - 1) +
        (D.f : ℝ) * ((D.offWeight : ℝ) * (Real.log (2 * D.b) / Real.log (p : ℝ) + 2) +
          2 * D.b / ((D.k : ℝ) * (p : ℝ))) +
        ((D.f : ℝ) / 2) * (2 + Real.log (2 * D.b) / Real.log (p : ℝ)) := by
    unfold h1ErrorEnvelope
    rw [ite_eq_right hp_notS, ite_eq_left hp_mem, ite_eq_left hpk]
  have hhalf : (Φ₀.card : ℝ) ≤ (D.f : ℝ) / 2 := by
    have : (2 : ℝ) * (Φ₀.card : ℝ) ≤ (D.f : ℝ) := by exact_mod_cast hcard_Φ₀
    linarith
  have hlog2b_nn : 0 ≤ Real.log (2 * D.b) / Real.log (p : ℝ) := by
    have : (2 : ℝ) ≤ D.b := D.le_of_hasLogBound
    exact div_nonneg (Real.log_nonneg (by linarith)) (Real.log_pos hp_gt1).le
  have hΦ_bd : (Φ₀.card : ℝ) * (Real.log (2 * D.b) / Real.log (p : ℝ)) + (Φ₀.card : ℝ) ≤
      ((D.f : ℝ) / 2) * (2 + Real.log (2 * D.b) / Real.log (p : ℝ)) := by
    have h0 : (0 : ℝ) ≤ (Φ₀.card : ℝ) := Nat.cast_nonneg _
    nlinarith only [hhalf, hlog2b_nn, h0]
  have hoff_div_nn : 0 ≤ (D.f : ℝ) * (D.offWeight : ℝ) / ((p : ℝ) - 1) := by positivity
  have h_env_split : (D.f : ℝ) * (D.x ^ 42 + (D.offWeight : ℝ)) / ((p : ℝ) - 1) =
      (D.f : ℝ) * D.x ^ 42 / ((p : ℝ) - 1) + (D.f : ℝ) * (D.offWeight : ℝ) / ((p : ℝ) - 1) := by
    ring
  rw [henv, h_env_split, hV_sum]
  change ∑ τ : D.Φ, G τ * (l τ : ℝ) + _ - _ - _ - _ - _ ≤ _
  change ∑ τ : D.Φ, G τ * (D.weight τ : ℝ) - _ = _ at h_comp
  linarith only [h_fact_carry, hG_diff, h_comp, h_pmin_sum, hΦ_bd, hoff_div_nn]

/-- **Direct small-prime H.1 attainment (`3 ≤ p ≤ D.k`, `p ∉ S_bad`, eq. (13) of
`h1-full-proof-audit.md`) with selected-start masking (`#1872` 05:23Z):**
for any unramified small odd prime `3 ≤ p ≤ D.k`, combines `exists_smallPrime_nearPair_allocation`
with `exists_mem_powerOneMarginalImage_ge_of_masked_exitRates` (requiring `IsLeastDegUnitModMax`
ONLY on `maskDiag Φ₀ (evalYZero (A (partner (e τ) τ)))`) to attain
`D.exitSum P.exitFraction + h1ErrorEnvelope D S_bad l p` directly in `powerOneMarginalImage TM l`
with ZERO cyclic charts! -/
theorem exists_mem_powerOneMarginalImage_ge_of_smallPrime_exitSum {D : New.Data P}
    (TM : ERH.ThetaModel P D.towerExp) {S_bad : Finset ℕ} {l : D.Φ → ℕ}
    (hl : ∀ τ : D.Φ, (D.weight τ : ℝ) ≤ l τ ∧ (l τ : ℝ) ≤ D.weight τ + D.x ^ 42)
    (ι : New.PrimePadicIso) [New.PadicPlace ι.prime]
    (hι : (New.ιₚ : ℂ →+* ℂ_[ι.prime]) = New.complexToCp ι.iso)
    (hp3 : 3 ≤ (ι.prime : ℕ)) (hpk : (ι.prime : ℕ) ≤ D.k) (hp_notS : (ι.prime : ℕ) ∉ S_bad)
    (hcop : (ι.prime : ℕ).Coprime (P.q₁ D.towerExp)) (hp_d : (ι.prime : ℕ) ≠ P.d)
    (hU0 : ‖(New.ιₚ (TM.K.val (MvPowerSeries.constantCoeff TM.U)) : ℂ_[ι.prime])‖ = 1)
    {Ψ₁ : MvPowerSeries (D.Φ × Fin 5) ℂ_[ι.prime]}
    (hΨ₁ : IsFiveCopyFormalElem (D := D) TM Ψ₁)
    {c₁ c₂ : Fin 5 → ℂ_[ι.prime]}
    (hc₁ : ∀ r : Fin 5, ‖c₁ r‖ ≤ 1) (hc₂ : ∀ r : Fin 5, ‖c₂ r‖ ≤ 1)
    {t : D.Φ → ℂ_[ι.prime]} {ρ : D.Φ → ℝ}
    (ht_norm : ∀ i : D.Φ, ‖t i‖ = ((ι.prime : ℕ) : ℝ) ^ (-ρ i))
    {κ₀ : ℂ_[ι.prime]}
    (hκ_norm : ‖κ₀‖ = ((ι.prime : ℕ) : ℝ) ^ (1 - 1 / (((ι.prime : ℕ) : ℝ) - 1)))
    {A : D.Φ → MvPowerSeries (D.Φ ⊕ D.Φ) (New.valRingCp ι.prime)}
    (hP0 :
      let twoVarSubst : D.Φ × Fin 5 → MvPowerSeries (D.Φ ⊕ D.Φ) ℂ_[ι.prime] :=
        fun y ↦ c₁ y.2 • MvPowerSeries.X (Sum.inl y.1) + c₂ y.2 • MvPowerSeries.X (Sum.inr y.1)
      evalYZero ((Ψ₁.subst twoVarSubst).rescale (Sum.elim t t)) = 1)
    (hderiv :
      let twoVarSubst : D.Φ × Fin 5 → MvPowerSeries (D.Φ ⊕ D.Φ) ℂ_[ι.prime] :=
        fun y ↦ c₁ y.2 • MvPowerSeries.X (Sum.inl y.1) + c₂ y.2 • MvPowerSeries.X (Sum.inr y.1)
      ∀ j : D.Φ,
        MvPowerSeries.pderiv (Sum.inr j) ((Ψ₁.subst twoVarSubst).rescale (Sum.elim t t)) =
          κ₀ • ((A j).map (algebraMap (New.valRingCp ι.prime) ℂ_[ι.prime]) *
            (Ψ₁.subst twoVarSubst).rescale (Sum.elim t t)))
    (hGρ : ∀ τ : D.Φ,
      ∑' n : ℕ, (P.frobExitSet D.towerExp ι.prime τ).indicator
        (fun n ↦ (((ι.prime : ℕ) : ℝ)⁻¹) ^ n) n =
      1 / (((ι.prime : ℕ) : ℝ) - 1) - ρ τ)
    (h_base : ∀ l₂ : D.Φ →₀ ℕ,
      ∃ (Ψ₂ : MvPowerSeries (D.Φ × Fin 5) ℂ_[ι.prime]) (b : Fin 5 → ℂ_[ι.prime]),
        IsFiveCopyFormalElem (D := D) TM Ψ₂ ∧ (∀ r : Fin 5, ‖b r‖ ≤ 1) ∧
        ((ι.prime : ℕ) : ℝ) ^ (-∑ τ : D.Φ,
            (∑' n : ℕ, (P.frobExitSet D.towerExp ι.prime τ).indicator
              (fun n ↦ (((ι.prime : ℕ) : ℝ)⁻¹) ^ n) n) * (l₂ τ : ℝ)) ≤
          ‖((∏ τ : D.Φ, (l₂ τ).factorial : ℕ) : ℂ_[ι.prime]) *
            MvPowerSeries.coeff l₂ (Ψ₂.subst fun y : D.Φ × Fin 5 ↦
              b y.2 • (MvPowerSeries.X y.1 : MvPowerSeries D.Φ ℂ_[ι.prime]))‖)
    (hα_masked :
      let S_ex := P.frobExitSet D.towerExp ι.prime
      let Φ₀ : Finset D.Φ := @Finset.filter D.Φ (fun τ ↦ ∃ e, D.IsNearPair ι.prime S_ex τ e)
        (Classical.decPred _) Finset.univ
      ∀ τ ∈ Φ₀,
        IsLeastDegUnitModMax
          (maskDiag Φ₀ (evalYZero (A (P.partner D.towerExp ι.prime (D.nearPairExponent ι.prime S_ex τ) τ))))
          (Finsupp.single τ ((ι.prime : ℕ) ^ D.nearPairExponent ι.prime S_ex τ))) :
    ∃ (v : MarginalIdx D.Φ l → ℂ_[ι.prime]) (α' : MarginalIdx D.Φ l),
      v ∈ powerOneMarginalImage (D := D) TM l ∧
      ((ι.prime : ℕ) : ℝ) ^ (-(D.exitSum P.exitFraction (ι.placeBelow (New.galoisClosureC P.F)) +
        h1ErrorEnvelope D S_bad l ι.prime)) ≤ ‖v α'‖ := by
  classical
  let S_ex := P.frobExitSet D.towerExp ι.prime
  let Φ₀ : Finset D.Φ := @Finset.filter D.Φ (fun τ ↦ ∃ e, D.IsNearPair ι.prime S_ex τ e)
    (Classical.decPred _) Finset.univ
  obtain ⟨V, l₂, α, hV_α, hl_split, h_exp⟩ :=
    exists_smallPrime_nearPair_allocation D hl hp3 hpk hp_notS hcop hp_d
  obtain ⟨Ψ₂, b, hΨ₂, hb, hchar⟩ := h_base l₂
  have hsupp_α : ∀ j ∈ V.support, (α j).support ⊆ Φ₀ := fun j hj ↦ by
    obtain ⟨τ, hτ, -, hαj⟩ := hV_α j hj
    rw [hαj]
    exact Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.2 hτ)
  have hα_ok : ∀ j ∈ V.support, IsLeastDegUnitModMax (maskDiag Φ₀ (evalYZero (A j))) (α j) :=
    fun j hj ↦ by
      obtain ⟨τ, hτ, rfl, hαj⟩ := hV_α j hj
      rw [hαj]
      exact hα_masked τ hτ
  obtain ⟨v, α', hv, hge⟩ := exists_mem_powerOneMarginalImage_ge_of_masked_exitRates hp3 TM hU0
    hΨ₁ hΨ₂ hc₁ hc₂ hb ht_norm hκ_norm hP0 hderiv hGρ Φ₀ l V l₂ α hchar hsupp_α hα_ok hl_split
  rw [D.sum_frobExitSet_clipped_eq_exitSum_exitFraction ι hι hcop hp_d] at h_exp
  exact ⟨v, α', hv, (Real.rpow_le_rpow_of_exponent_le (mod_cast ι.prime.prop.one_lt.le)
    (neg_le_neg h_exp)).trans hge⟩

/-- **Weighted no-heavy-overlap exit comparison (`[0, 1]`-valued exit weights `w`, incl. ramified
`p = P.d` with `w = 1/2`):** for any `[0, 1]`-valued exit weights `w : Φ → ℕ → ℝ` (`w τ 0 = 0`)
and partner map `pr` sending heavy places out of `B` whenever `w τ n ≠ 0`,
`∑ τ, (∑' n, w τ n * p⁻ⁿ) * wt τ - ∑ τ, ∑' n, w τ n * (wt τ / pⁿ - wt (pr n τ))⁺ ≤ |Φ| * off * (log(b/off)/log p + 1 + 1/(p-1))`. -/
private lemma sum_weighted_gamma_mul_weight_sub_clipped_le_of_no_heavy_overlap
    {Φ : Type*} [Fintype Φ] [DecidableEq Φ] {p : ℕ} [hp : Fact p.Prime]
    (B : Finset Φ) {w : Φ → ℕ → ℝ} (hw0 : ∀ τ, w τ 0 = 0)
    (hw_nn : ∀ τ n, 0 ≤ w τ n) (hw_le : ∀ τ n, w τ n ≤ 1) (pr : ℕ → Φ → Φ)
    {b off : ℝ} (hoff : 0 < off) (hoff_le : off ≤ b)
    (h_no_hh : ∀ τ ∈ B, ∀ n, w τ n ≠ 0 → pr n τ ∉ B) :
    let wt (τ : Φ) : ℝ := if τ ∈ B then b else off
    ∑ τ : Φ, (∑' n : ℕ, w τ n * ((p : ℝ)⁻¹) ^ n) * wt τ -
        ∑ τ : Φ, ∑' n : ℕ, w τ n * (wt τ / (p : ℝ) ^ n - wt (pr n τ))⁺ ≤
      (Fintype.card Φ : ℝ) *
        (off * (Real.log (b / off) / Real.log (p : ℝ) + 1 + 1 / ((p : ℝ) - 1))) := by
  intro wt
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.2 hp.out.pos
  have hp_gt1 : (1 : ℝ) < p := mod_cast hp.out.one_lt
  have hpm1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hb_pos : 0 < b := by linarith
  have h_geom : Summable fun n : ℕ ↦ ((p : ℝ)⁻¹) ^ n :=
    summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp_gt1)
  have h_sum1 : (∑' n : ℕ, if 1 ≤ n then ((p : ℝ)⁻¹) ^ n else 0) = 1 / ((p : ℝ) - 1) := by
    have h1 := h_geom.sum_add_tsum_nat_add 1
    rw [Finset.sum_range_one, pow_zero] at h1
    have h2 : (∑' n : ℕ, if 1 ≤ n then ((p : ℝ)⁻¹) ^ n else 0) = ∑' n : ℕ, ((p : ℝ)⁻¹) ^ (n + 1) := by
      have hs : Summable fun n : ℕ ↦ if 1 ≤ n then ((p : ℝ)⁻¹) ^ n else 0 :=
        h_geom.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
          (fun _ ↦ by split_ifs; exact le_rfl; positivity)
      have hsp := hs.sum_add_tsum_nat_add 1
      rw [Finset.sum_range_one] at hsp
      simp only [show ¬(1 ≤ 0) by omega, ↓reduceIte, zero_add] at hsp
      rw [← hsp]; exact tsum_congr fun n ↦ by simp
    rw [h2]
    have htot := tsum_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp_gt1)
    have h_sub : ∑' n : ℕ, ((p : ℝ)⁻¹) ^ (n + 1) = (1 - (p : ℝ)⁻¹)⁻¹ - 1 := by linarith
    rw [h_sub]; field_simp [hp_pos.ne', hpm1_pos.ne']; ring
  have h_wt_pos (τ : Φ) : 0 < wt τ := by dsimp only [wt]; split_ifs <;> linarith
  have h_term (τ : Φ) :
      (∑' n : ℕ, w τ n * ((p : ℝ)⁻¹) ^ n) * wt τ -
          ∑' n : ℕ, w τ n * (wt τ / (p : ℝ) ^ n - wt (pr n τ))⁺ ≤
        off * (Real.log (b / off) / Real.log (p : ℝ) + 1 + 1 / ((p : ℝ) - 1)) := by
    have hsumm1 : Summable fun n : ℕ ↦ w τ n * ((p : ℝ)⁻¹) ^ n * wt τ :=
      (h_geom.mul_right (wt τ)).of_nonneg_of_le
        (fun n ↦ by have := hw_nn τ n; have := (h_wt_pos τ).le; positivity)
        (fun n ↦ mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_left (by positivity) (hw_le τ n)) (h_wt_pos τ).le)
    have hsumm2 : Summable fun n : ℕ ↦ w τ n * (wt τ / (p : ℝ) ^ n - wt (pr n τ))⁺ :=
      (h_geom.mul_right (wt τ)).of_nonneg_of_le
        (fun n ↦ mul_nonneg (hw_nn τ n) (posPart_nonneg _))
        (fun n ↦ by
          have hpos_le : (wt τ / (p : ℝ) ^ n - wt (pr n τ))⁺ ≤ ((p : ℝ)⁻¹) ^ n * wt τ := by
            rw [inv_pow, mul_comm, ← div_eq_mul_inv]
            exact max_le (by linarith [h_wt_pos (pr n τ)]) (by have := (h_wt_pos τ).le; positivity)
          exact (mul_le_of_le_one_left (posPart_nonneg _) (hw_le τ n)).trans hpos_le)
    rw [← tsum_mul_right, ← hsumm1.tsum_sub hsumm2]
    by_cases hτ : τ ∈ B
    · set M : ℕ := Nat.floor (Real.log (b / off) / Real.log (p : ℝ))
      have hM_le : (M : ℝ) ≤ Real.log (b / off) / Real.log (p : ℝ) :=
        Nat.floor_le (div_nonneg (Real.log_nonneg ((one_le_div hoff).2 hoff_le)) (Real.log_pos hp_gt1).le)
      have hb_div_lt : b / off < (p : ℝ) ^ (M + 1) := by
        have hlt : Real.log (b / off) / Real.log (p : ℝ) < ((M + 1 : ℕ) : ℝ) := by
          simpa [Nat.cast_add, Nat.cast_one] using
            Nat.lt_floor_add_one (Real.log (b / off) / Real.log (p : ℝ))
        have hmul : Real.log (b / off) < ((M + 1 : ℕ) : ℝ) * Real.log (p : ℝ) :=
          (div_lt_iff₀ (Real.log_pos hp_gt1)).1 hlt
        rw [← Real.log_pow] at hmul
        exact (Real.log_lt_log_iff (div_pos hb_pos hoff) (pow_pos hp_pos _)).1 hmul
      have h_b_le_p : b / (p : ℝ) ^ (M + 1) ≤ off := by
        rw [div_le_iff₀ (pow_pos hp_pos _)]
        have := (div_lt_iff₀ hoff).1 hb_div_lt
        linarith
      have hdom (n : ℕ) :
          w τ n * ((p : ℝ)⁻¹) ^ n * wt τ - w τ n * (wt τ / (p : ℝ) ^ n - wt (pr n τ))⁺ ≤
            if n = 0 then 0 else if n ≤ M + 1 then off else off * ((p : ℝ)⁻¹) ^ (n - (M + 1)) := by
        by_cases hn0 : n = 0
        · subst hn0; simp [hw0 τ]
        · rw [ite_eq_right hn0]
          by_cases hwz : w τ n = 0
          · rw [hwz]; simp only [zero_mul, sub_zero]; split_ifs <;> positivity
          · have hpr_not : pr n τ ∉ B := h_no_hh τ hτ n hwz
            have hwt_τ : wt τ = b := ite_eq_left hτ
            have hwt_pr : wt (pr n τ) = off := ite_eq_right hpr_not
            have hsub_eq : w τ n * ((p : ℝ)⁻¹) ^ n * wt τ -
                w τ n * (wt τ / (p : ℝ) ^ n - wt (pr n τ))⁺ =
                w τ n * min (b / (p : ℝ) ^ n) off := by
              rw [hwt_τ, hwt_pr, inv_pow, mul_assoc, mul_comm (((p : ℝ) ^ n)⁻¹) b,
                ← div_eq_mul_inv, ← mul_sub]
              congr 1
              rcases le_or_gt (b / (p : ℝ) ^ n) off with hle | hgt
              · rw [min_eq_left hle, posPart_eq_zero.2 (by linarith), sub_zero]
              · rw [min_eq_right hgt.le, posPart_eq_self.2 (by linarith)]; ring
            rw [hsub_eq]
            have hmin_le : w τ n * min (b / (p : ℝ) ^ n) off ≤ min (b / (p : ℝ) ^ n) off :=
              mul_le_of_le_one_left (le_min (by positivity) hoff.le) (hw_le τ n)
            split_ifs with hle
            · exact hmin_le.trans (min_le_right _ _)
            · refine hmin_le.trans ((min_le_left _ _).trans ?_)
              have hn_ge : M + 1 ≤ n := by omega
              have hpow_eq : (p : ℝ) ^ n = (p : ℝ) ^ (M + 1) * (p : ℝ) ^ (n - (M + 1)) := by
                rw [← pow_add, Nat.add_sub_of_le hn_ge]
              rw [hpow_eq, ← div_div, div_eq_mul_inv, ← inv_pow]
              exact mul_le_mul_of_nonneg_right h_b_le_p (by positivity)
      have hsumm_rhs : Summable fun n : ℕ ↦
          if n = 0 then (0 : ℝ) else if n ≤ M + 1 then off else off * ((p : ℝ)⁻¹) ^ (n - (M + 1)) := by
        have htail : Summable fun k : ℕ ↦ off * ((p : ℝ)⁻¹) ^ (k + 1) :=
          (summable_nat_add_iff 1).2 (h_geom.mul_left off)
        rw [← summable_nat_add_iff (M + 2)]
        refine htail.congr fun k ↦ ?_
        have hne0 : k + (M + 2) ≠ 0 := by omega
        have hnotle : ¬(k + (M + 2) ≤ M + 1) := by omega
        have hsub : k + (M + 2) - (M + 1) = k + 1 := by omega
        rw [ite_eq_right hne0, ite_eq_right hnotle, hsub]
      have htsum_le := (hsumm1.sub hsumm2).tsum_le_tsum hdom hsumm_rhs
      have htsum_rhs :
          (∑' n : ℕ, if n = 0 then (0 : ℝ) else if n ≤ M + 1 then off else
              off * ((p : ℝ)⁻¹) ^ (n - (M + 1))) =
            off * ((M : ℝ) + 1 + 1 / ((p : ℝ) - 1)) := by
        rw [← hsumm_rhs.sum_add_tsum_nat_add (M + 2)]
        have hfin : ∑ n ∈ Finset.range (M + 2),
            (if n = 0 then (0 : ℝ) else if n ≤ M + 1 then off else
              off * ((p : ℝ)⁻¹) ^ (n - (M + 1))) = off * ((M : ℝ) + 1) := by
          rw [Finset.sum_range_succ']
          simp only [↓reduceIte, add_zero]
          have hcongr : ∑ k ∈ Finset.range (M + 1),
              (if k + 1 = 0 then (0 : ℝ) else if k + 1 ≤ M + 1 then off else
                off * ((p : ℝ)⁻¹) ^ (k + 1 - (M + 1))) = ∑ _k ∈ Finset.range (M + 1), off :=
            Finset.sum_congr rfl fun k hk ↦ by
              have hlt : k < M + 1 := Finset.mem_range.1 hk
              have hne : k + 1 ≠ 0 := by omega
              have hle : k + 1 ≤ M + 1 := by omega
              rw [ite_eq_right hne, ite_eq_left hle]
          rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
          ring
        have hinf : (∑' k : ℕ, if k + (M + 2) = 0 then (0 : ℝ) else if k + (M + 2) ≤ M + 1 then off
            else off * ((p : ℝ)⁻¹) ^ (k + (M + 2) - (M + 1))) = off * (1 / ((p : ℝ) - 1)) := by
          have hcongr : (fun k : ℕ ↦ if k + (M + 2) = 0 then (0 : ℝ) else
              if k + (M + 2) ≤ M + 1 then off else off * ((p : ℝ)⁻¹) ^ (k + (M + 2) - (M + 1))) =
              fun k : ℕ ↦ off * ((p : ℝ)⁻¹) ^ (k + 1) := by
            funext k
            have hne : k + (M + 2) ≠ 0 := by omega
            have hnot : ¬(k + (M + 2) ≤ M + 1) := by omega
            have hsub : k + (M + 2) - (M + 1) = k + 1 := by omega
            rw [ite_eq_right hne, ite_eq_right hnot, hsub]
          rw [hcongr, tsum_mul_left]
          have h1 := h_geom.sum_add_tsum_nat_add 1
          rw [Finset.sum_range_one, pow_zero] at h1
          have htot := tsum_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp_gt1)
          have h_sub : ∑' n : ℕ, ((p : ℝ)⁻¹) ^ (n + 1) = (1 - (p : ℝ)⁻¹)⁻¹ - 1 := by linarith
          rw [h_sub]; congr 1; field_simp [hp_pos.ne', hpm1_pos.ne']; ring
        rw [hfin, hinf]; ring
      rw [htsum_rhs] at htsum_le
      nlinarith
    · have hwt_τ : wt τ = off := ite_eq_right hτ
      have hdom (n : ℕ) :
          w τ n * ((p : ℝ)⁻¹) ^ n * wt τ - w τ n * (wt τ / (p : ℝ) ^ n - wt (pr n τ))⁺ ≤
            (if 1 ≤ n then ((p : ℝ)⁻¹) ^ n else 0) * off := by
        have hpos_nn : 0 ≤ w τ n * (wt τ / (p : ℝ) ^ n - wt (pr n τ))⁺ :=
          mul_nonneg (hw_nn τ n) (posPart_nonneg _)
        by_cases hn0 : n = 0
        · subst hn0
          rw [hw0 τ, zero_mul, zero_mul, zero_mul, sub_zero, ite_eq_right (by omega), zero_mul]
        · have hn1 : 1 ≤ n := by omega
          rw [ite_eq_left hn1]
          have hle1 : w τ n * ((p : ℝ)⁻¹) ^ n * wt τ ≤ ((p : ℝ)⁻¹) ^ n * off := by
            rw [hwt_τ]
            exact mul_le_mul_of_nonneg_right
              (mul_le_of_le_one_left (by positivity) (hw_le τ n)) hoff.le
          linarith
      have hsumm_rhs : Summable fun n : ℕ ↦ (if 1 ≤ n then ((p : ℝ)⁻¹) ^ n else 0) * off :=
        (h_geom.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
          (fun _ ↦ by split_ifs; exact le_rfl; positivity)).mul_right off
      have htsum_le := (hsumm1.sub hsumm2).tsum_le_tsum hdom hsumm_rhs
      rw [tsum_mul_right, h_sum1] at htsum_le
      have hlog_nn : 0 ≤ Real.log (b / off) / Real.log (p : ℝ) :=
        div_nonneg (Real.log_nonneg ((one_le_div hoff).2 hoff_le)) (Real.log_pos hp_gt1).le
      nlinarith
  rw [← Finset.sum_sub_distrib]
  calc ∑ τ : Φ, ((∑' n : ℕ, w τ n * ((p : ℝ)⁻¹) ^ n) * wt τ -
          ∑' n : ℕ, w τ n * (wt τ / (p : ℝ) ^ n - wt (pr n τ))⁺)
      ≤ ∑ _τ : Φ, (off * (Real.log (b / off) / Real.log (p : ℝ) + 1 + 1 / ((p : ℝ) - 1))) :=
        Finset.sum_le_sum fun τ _ ↦ h_term τ
    _ = (Fintype.card Φ : ℝ) *
          (off * (Real.log (b / off) / Real.log (p : ℝ) + 1 + 1 / ((p : ℝ) - 1))) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **Direct bad-support H.1 attainment (`p ∈ S_bad`, incl. `p = 2`, `p ∣ P.q₀`, `p = P.d`, eq. (14)
of `h1-full-proof-audit.md`):**
from a single 5-copy baseline element `Ψ₂` attaining the weighted exit-rate norm lower bound
`p ^ (-∑ G τ * l τ) ≤ ‖(∏ (l τ)!) * coeff l (Ψ₂.subst diagSubst)‖` for `[0, 1]`-valued exit
weights `w : D.Φ → ℕ → ℝ` (supporting both unramified `{0, 1}` indicators and ramified `p = P.d`
with `w = 1/2`!) with no heavy-to-heavy exit (`∀ τ ∈ D.bPlaces, ∀ n, w τ n ≠ 0 → pr n τ ∉ D.bPlaces`)
and clipped exit sum `≤ h_exit`, attains `h_exit + h1ErrorEnvelope D S_bad l p` directly in
`powerOneMarginalImage TM l` with ZERO couplings and ZERO cyclic charts! -/
theorem exists_mem_powerOneMarginalImage_ge_of_badSupport {D : New.Data P}
    {p : ℕ} [hp : Fact p.Prime] [New.PadicPlace p]
    (TM : ERH.ThetaModel P D.towerExp) {S_bad : Finset ℕ} {l : D.Φ → ℕ}
    (hl : ∀ τ : D.Φ, (D.weight τ : ℝ) ≤ l τ ∧ (l τ : ℝ) ≤ D.weight τ + D.x ^ 42)
    (hpS : p ∈ S_bad)
    (hU0 : ‖(New.ιₚ (TM.K.val (MvPowerSeries.constantCoeff TM.U)) : ℂ_[p])‖ = 1)
    {w : D.Φ → ℕ → ℝ} (hw0 : ∀ τ, w τ 0 = 0)
    (hw_nn : ∀ τ n, 0 ≤ w τ n) (hw_le : ∀ τ n, w τ n ≤ 1) (pr : ℕ → D.Φ → D.Φ)
    (h_no_hh : ∀ τ ∈ D.bPlaces, ∀ n, w τ n ≠ 0 → pr n τ ∉ D.bPlaces)
    {Ψ₂ : MvPowerSeries (D.Φ × Fin 5) ℂ_[p]} (hΨ₂ : IsFiveCopyFormalElem (D := D) TM Ψ₂)
    {b : Fin 5 → ℂ_[p]} (hb : ∀ r : Fin 5, ‖b r‖ ≤ 1)
    (hchar :
      let diagSubst : D.Φ × Fin 5 → MvPowerSeries D.Φ ℂ_[p] :=
        fun y ↦ b y.2 • MvPowerSeries.X y.1
      (p : ℝ) ^ (-∑ τ : D.Φ, (∑' n : ℕ, w τ n * ((p : ℝ)⁻¹) ^ n) * (l τ : ℝ)) ≤
        ‖((∏ τ : D.Φ, (l τ).factorial : ℕ) : ℂ_[p]) *
          MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm l) (Ψ₂.subst diagSubst)‖)
    {h_exit : ℝ}
    (h_exit_le :
      (∑ τ : D.Φ, ∑' n : ℕ, w τ n *
        ((D.weight τ : ℝ) / (p : ℝ) ^ n - (D.weight (pr n τ) : ℝ))⁺) ≤ h_exit) :
    ∃ (v : MarginalIdx D.Φ l → ℂ_[p]) (α' : MarginalIdx D.Φ l),
      v ∈ powerOneMarginalImage (D := D) TM l ∧
      (p : ℝ) ^ (-(h_exit + h1ErrorEnvelope D S_bad l p)) ≤ ‖v α'‖ := by
  classical
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.2 hp.out.pos
  have hp_gt1 : (1 : ℝ) < p := mod_cast hp.out.one_lt
  have hpm1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  let lF : D.Φ →₀ ℕ := Finsupp.equivFunOnFinite.symm l
  let U₁ : MvPowerSeries D.Φ ℂ_[p] := TM.U.map (New.ιₚ.comp TM.K.val.toRingHom)
  let Ψ₁ : MvPowerSeries (D.Φ × Fin 5) ℂ_[p] :=
    ∏ r : Fin 5, MvPowerSeries.rename (fun τ : D.Φ ↦ (τ, r)) U₁
  have hΨ₁ : IsFiveCopyFormalElem (D := D) TM Ψ₁ := by
    refine ⟨1, ?_⟩
    have hX5 : MvPowerSeries.HasSubst (fun y : D.Φ × Fin 5 ↦
        MvPowerSeries.rename (fun τ' ↦ (τ', y.2)) ((TM.X y.1).map (New.ιₚ.comp TM.K.val.toRingHom))) :=
      MvPowerSeries.hasSubst_of_constantCoeff_zero fun y ↦ by
        rw [MvPowerSeries.constantCoeff_rename, MvPowerSeries.constantCoeff_map, TM.hX₀, map_zero]
    rw [map_one, ← MvPowerSeries.substAlgHom_apply hX5, map_one, mul_one]
  have hl_split : ∀ τ : D.Φ, (0 : D.Φ →₀ ℕ) τ + (0 : D.Φ →₀ ℕ) τ + lF τ = l τ := fun τ ↦ by simp [lF]
  obtain ⟨v, α', hv, hge⟩ := exists_mem_powerOneMarginalImage_ge_of_fivePlusFive TM l
    (0 : D.Φ →₀ ℕ) (0 : D.Φ →₀ ℕ) lF hl_split hΨ₁ hΨ₂ (c₁ := fun _ ↦ 0) (c₂ := fun _ ↦ 0)
    (b := b) (fun _ ↦ by simp) (fun _ ↦ by simp) hb
  have hΨ₁_const : ‖MvPowerSeries.coeff (Finsupp.sumElim (0 : D.Φ →₀ ℕ) (0 : D.Φ →₀ ℕ))
      (Ψ₁.subst fun y : D.Φ × Fin 5 ↦
        (0 : ℂ_[p]) • (MvPowerSeries.X (Sum.inl y.1) : MvPowerSeries (D.Φ ⊕ D.Φ) ℂ_[p]) +
        (0 : ℂ_[p]) • MvPowerSeries.X (Sum.inr y.1))‖ = 1 := by
    have h0_eq : Finsupp.sumElim (0 : D.Φ →₀ ℕ) (0 : D.Φ →₀ ℕ) = 0 := by ext x; cases x <;> simp
    have hfun0 : (fun y : D.Φ × Fin 5 ↦
        (0 : ℂ_[p]) • (MvPowerSeries.X (Sum.inl y.1) : MvPowerSeries (D.Φ ⊕ D.Φ) ℂ_[p]) +
        (0 : ℂ_[p]) • MvPowerSeries.X (Sum.inr y.1)) = 0 := funext fun _ ↦ by simp
    rw [h0_eq, hfun0, MvPowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_subst_zero, map_prod]
    simp only [MvPowerSeries.constantCoeff_rename, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, norm_pow]
    have hU₁ : ‖MvPowerSeries.constantCoeff U₁‖ = 1 := by
      simpa [U₁, MvPowerSeries.constantCoeff_map] using hU0
    rw [hU₁, one_pow]
  let G (τ : D.Φ) : ℝ := ∑' n : ℕ, w τ n * ((p : ℝ)⁻¹) ^ n
  have hchar_norm : (p : ℝ) ^ (-∑ τ : D.Φ, G τ * (l τ : ℝ)) ≤
      ‖((∏ τ : D.Φ, (l τ).factorial : ℕ) : ℂ_[p])‖ *
        ‖MvPowerSeries.coeff lF (Ψ₂.subst fun y : D.Φ × Fin 5 ↦
          b y.2 • (MvPowerSeries.X y.1 : MvPowerSeries D.Φ ℂ_[p]))‖ := by
    simpa only [norm_mul, G, lF] using hchar
  rw [hU0, one_pow, one_mul, mul_assoc, hΨ₁_const, one_mul] at hge
  refine ⟨v, α', hv, ((Real.rpow_le_rpow_of_exponent_le hp_gt1.le (neg_le_neg ?_)).trans
    hchar_norm).trans hge⟩
  -- Bound `∑ G τ * l τ` via `sum_weighted_gamma_mul_weight_sub_clipped_le_of_no_heavy_overlap`.
  have hoff_ge1 : (1 : ℝ) ≤ (D.offWeight : ℝ) := by
    rw [D.cast_offWeight]; exact D.le_of_hasLogBound
  have hoff_pos : (0 : ℝ) < (D.offWeight : ℝ) := by linarith
  have hoff_le_b : (D.offWeight : ℝ) ≤ D.b := by
    rw [D.cast_offWeight]; exact D.le_of_hasLogBound
  have h_wt_eq (τ : D.Φ) : (D.weight τ : ℝ) = if τ ∈ D.bPlaces then D.b else (D.offWeight : ℝ) := by
    rw [D.weight_eq]; split_ifs
    · exact D.cast_natB
    · rfl
  have h_no_ov := sum_weighted_gamma_mul_weight_sub_clipped_le_of_no_heavy_overlap
    (p := p) D.bPlaces hw0 hw_nn hw_le pr hoff_pos hoff_le_b h_no_hh
  simp_rw [← h_wt_eq] at h_no_ov
  have hG_le1 (τ : D.Φ) : G τ ≤ 1 / ((p : ℝ) - 1) := by
    have h_geom : Summable fun n : ℕ ↦ ((p : ℝ)⁻¹) ^ n :=
      summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp_gt1)
    have h_sum1 : (∑' n : ℕ, if 1 ≤ n then ((p : ℝ)⁻¹) ^ n else 0) = 1 / ((p : ℝ) - 1) := by
      have h1 := h_geom.sum_add_tsum_nat_add 1
      rw [Finset.sum_range_one, pow_zero] at h1
      have h2 : (∑' n : ℕ, if 1 ≤ n then ((p : ℝ)⁻¹) ^ n else 0) =
          ∑' n : ℕ, ((p : ℝ)⁻¹) ^ (n + 1) := by
        have hs : Summable fun n : ℕ ↦ if 1 ≤ n then ((p : ℝ)⁻¹) ^ n else 0 :=
          h_geom.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
            (fun _ ↦ by split_ifs; exact le_rfl; positivity)
        have hsp := hs.sum_add_tsum_nat_add 1
        rw [Finset.sum_range_one] at hsp
        simp only [show ¬(1 ≤ 0) by omega, ↓reduceIte, zero_add] at hsp
        rw [← hsp]; exact tsum_congr fun n ↦ by simp
      rw [h2]
      have htot := tsum_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp_gt1)
      have h_sub : ∑' n : ℕ, ((p : ℝ)⁻¹) ^ (n + 1) = (1 - (p : ℝ)⁻¹)⁻¹ - 1 := by linarith
      rw [h_sub]; field_simp [hp_pos.ne', hpm1_pos.ne']; ring
    rw [← h_sum1]
    refine Summable.tsum_le_tsum (fun n ↦ ?_)
      (h_geom.of_nonneg_of_le (fun n ↦ mul_nonneg (hw_nn τ n) (by positivity))
        (fun n ↦ mul_le_of_le_one_left (by positivity) (hw_le τ n)))
      (h_geom.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
        (fun _ ↦ by split_ifs; exact le_rfl; positivity))
    by_cases hn0 : n = 0
    · subst hn0; rw [hw0 τ, zero_mul, ite_eq_right (by omega)]
    · have hn1 : 1 ≤ n := by omega
      rw [ite_eq_left hn1]
      exact mul_le_of_le_one_left (by positivity) (hw_le τ n)
  have hG_diff :
      ∑ τ : D.Φ, G τ * (l τ : ℝ) ≤
        ∑ τ : D.Φ, G τ * (D.weight τ : ℝ) + (D.f : ℝ) * D.x ^ 42 / ((p : ℝ) - 1) := by
    have h1 : ∀ τ : D.Φ, G τ * (l τ : ℝ) ≤ G τ * (D.weight τ : ℝ) + D.x ^ 42 / ((p : ℝ) - 1) := fun τ ↦ by
      have hG_nn : 0 ≤ G τ := tsum_nonneg fun n ↦ mul_nonneg (hw_nn τ n) (by positivity)
      have hx42_nn : 0 ≤ D.x ^ 42 := by have : (1 : ℝ) ≤ D.x := D.le_of_hasLogBound; positivity
      have hle1 : G τ * (l τ : ℝ) ≤ G τ * ((D.weight τ : ℝ) + D.x ^ 42) :=
        mul_le_mul_of_nonneg_left (hl τ).2 hG_nn
      have hle2 : G τ * D.x ^ 42 ≤ D.x ^ 42 / ((p : ℝ) - 1) :=
        (mul_le_mul_of_nonneg_right (hG_le1 τ) hx42_nn).trans_eq (by ring)
      linarith
    calc ∑ τ : D.Φ, G τ * (l τ : ℝ)
        ≤ ∑ τ : D.Φ, (G τ * (D.weight τ : ℝ) + D.x ^ 42 / ((p : ℝ) - 1)) :=
          Finset.sum_le_sum fun τ _ ↦ h1 τ
      _ = ∑ τ : D.Φ, G τ * (D.weight τ : ℝ) + (D.f : ℝ) * D.x ^ 42 / ((p : ℝ) - 1) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc]
  have hlog_ratio : Real.log (D.b / (D.offWeight : ℝ)) / Real.log (p : ℝ) ≤
      Real.log (2 * D.b) / Real.log (p : ℝ) := by
    have hb_pos : 0 < D.b := Real.exp_pos _
    have hle : D.b / (D.offWeight : ℝ) ≤ 2 * D.b := by
      calc D.b / (D.offWeight : ℝ) ≤ D.b / 1 := div_le_div_of_nonneg_left hb_pos.le zero_lt_one hoff_ge1
        _ = D.b := div_one _
        _ ≤ 2 * D.b := by linarith
    exact div_le_div_of_nonneg_right (Real.log_le_log (div_pos hb_pos hoff_pos) hle)
      (Real.log_pos hp_gt1).le
  have henv : h1ErrorEnvelope D S_bad l p =
      (D.f : ℝ) * (D.x ^ 42 + (D.offWeight : ℝ)) / ((p : ℝ) - 1) +
        (D.f : ℝ) * (D.offWeight : ℝ) * (Real.log (2 * D.b) / Real.log (p : ℝ) + 2) := by
    unfold h1ErrorEnvelope; rw [ite_eq_left hpS]
  have hcard : (Fintype.card D.Φ : ℝ) = (D.f : ℝ) := rfl
  rw [hcard] at h_no_ov
  rw [henv]
  have h1 : (D.f : ℝ) * ((D.offWeight : ℝ) *
        (Real.log (D.b / (D.offWeight : ℝ)) / Real.log (p : ℝ) + 1 + 1 / ((p : ℝ) - 1))) ≤
      (D.f : ℝ) * (D.offWeight : ℝ) * (Real.log (2 * D.b) / Real.log (p : ℝ) + 2) +
        (D.f : ℝ) * (D.offWeight : ℝ) / ((p : ℝ) - 1) := by
    have hmul : (D.f : ℝ) * (D.offWeight : ℝ) *
          (Real.log (D.b / (D.offWeight : ℝ)) / Real.log (p : ℝ)) ≤
        (D.f : ℝ) * (D.offWeight : ℝ) * (Real.log (2 * D.b) / Real.log (p : ℝ)) :=
      mul_le_mul_of_nonneg_left hlog_ratio (by positivity)
    have hnn : 0 ≤ (D.f : ℝ) * (D.offWeight : ℝ) := by positivity
    have hring1 : (D.f : ℝ) * ((D.offWeight : ℝ) *
          (Real.log (D.b / (D.offWeight : ℝ)) / Real.log (p : ℝ) + 1 + 1 / ((p : ℝ) - 1))) =
        (D.f : ℝ) * (D.offWeight : ℝ) * (Real.log (D.b / (D.offWeight : ℝ)) / Real.log (p : ℝ)) +
          (D.f : ℝ) * (D.offWeight : ℝ) + (D.f : ℝ) * (D.offWeight : ℝ) / ((p : ℝ) - 1) := by ring
    have hring2 : (D.f : ℝ) * (D.offWeight : ℝ) * (Real.log (2 * D.b) / Real.log (p : ℝ) + 2) +
          (D.f : ℝ) * (D.offWeight : ℝ) / ((p : ℝ) - 1) =
        (D.f : ℝ) * (D.offWeight : ℝ) * (Real.log (2 * D.b) / Real.log (p : ℝ)) +
          2 * ((D.f : ℝ) * (D.offWeight : ℝ)) + (D.f : ℝ) * (D.offWeight : ℝ) / ((p : ℝ) - 1) := by ring
    linarith
  have hsplit_env : (D.f : ℝ) * (D.x ^ 42 + (D.offWeight : ℝ)) / ((p : ℝ) - 1) =
      (D.f : ℝ) * D.x ^ 42 / ((p : ℝ) - 1) + (D.f : ℝ) * (D.offWeight : ℝ) / ((p : ℝ) - 1) := by
    ring
  linarith

/-- **Bundled direct small-prime 5-copy data (`3 ≤ p ≤ D.k`, `p ∉ insert P.d P.q₀.primeFactors`):**
packages the minimal 5-copy Poincaré coupling (with selected-start masking `maskDiag Φ₀`, `#1872`
05:23Z) + 5-copy baseline norm lower bound feeding
`exists_mem_powerOneMarginalImage_ge_of_smallPrime_exitSum` with ZERO cyclic charts. -/
structure DirectSmallPrimeData (D : New.Data P) (TM : ERH.ThetaModel P D.towerExp)
    (l : D.Φ → ℕ) (p : ℕ) [Fact p.Prime] [New.PadicPlace p] : Prop where
  hU0 : ‖(New.ιₚ (TM.K.val (MvPowerSeries.constantCoeff TM.U)) : ℂ_[p])‖ = 1
  h_fiveCopy :
    ∃ (Ψ₁ : MvPowerSeries (D.Φ × Fin 5) ℂ_[p]) (c₁ c₂ : Fin 5 → ℂ_[p])
      (t : D.Φ → ℂ_[p]) (ρ : D.Φ → ℝ) (κ₀ : ℂ_[p])
      (A : D.Φ → MvPowerSeries (D.Φ ⊕ D.Φ) (New.valRingCp p)),
      IsFiveCopyFormalElem (D := D) TM Ψ₁ ∧
      (∀ r : Fin 5, ‖c₁ r‖ ≤ 1) ∧ (∀ r : Fin 5, ‖c₂ r‖ ≤ 1) ∧
      (∀ i : D.Φ, ‖t i‖ = (p : ℝ) ^ (-ρ i)) ∧
      ‖κ₀‖ = (p : ℝ) ^ (1 - 1 / ((p : ℝ) - 1)) ∧
      (let twoVarSubst : D.Φ × Fin 5 → MvPowerSeries (D.Φ ⊕ D.Φ) ℂ_[p] :=
          fun y ↦ c₁ y.2 • MvPowerSeries.X (Sum.inl y.1) + c₂ y.2 • MvPowerSeries.X (Sum.inr y.1);
        evalYZero ((Ψ₁.subst twoVarSubst).rescale (Sum.elim t t)) = 1 ∧
        ∀ j : D.Φ, MvPowerSeries.pderiv (Sum.inr j)
            ((Ψ₁.subst twoVarSubst).rescale (Sum.elim t t)) =
          κ₀ • ((A j).map (algebraMap (New.valRingCp p) ℂ_[p]) *
            ((Ψ₁.subst twoVarSubst).rescale (Sum.elim t t)))) ∧
      (∀ τ : D.Φ,
        (∑' n : ℕ, (P.frobExitSet D.towerExp p τ).indicator (fun n ↦ ((p : ℝ)⁻¹) ^ n) n) =
        1 / ((p : ℝ) - 1) - ρ τ) ∧
      (∀ l₂ : D.Φ →₀ ℕ,
        ∃ (Ψ₂ : MvPowerSeries (D.Φ × Fin 5) ℂ_[p]) (b : Fin 5 → ℂ_[p]),
          IsFiveCopyFormalElem (D := D) TM Ψ₂ ∧ (∀ r : Fin 5, ‖b r‖ ≤ 1) ∧
          (p : ℝ) ^ (-∑ τ : D.Φ,
              (∑' n : ℕ, (P.frobExitSet D.towerExp p τ).indicator
                (fun n ↦ ((p : ℝ)⁻¹) ^ n) n) * (l₂ τ : ℝ)) ≤
            ‖((∏ τ : D.Φ, (l₂ τ).factorial : ℕ) : ℂ_[p]) *
              MvPowerSeries.coeff l₂ (Ψ₂.subst fun y : D.Φ × Fin 5 ↦
                b y.2 • (MvPowerSeries.X y.1 : MvPowerSeries D.Φ ℂ_[p]))‖) ∧
      (let S_ex := P.frobExitSet D.towerExp p;
        let Φ₀ : Finset D.Φ := @Finset.filter D.Φ (fun τ ↦ ∃ e, D.IsNearPair p S_ex τ e)
          (Classical.decPred _) Finset.univ;
        ∀ τ ∈ Φ₀, IsLeastDegUnitModMax
          (maskDiag Φ₀ (evalYZero (A (P.partner D.towerExp p (D.nearPairExponent p S_ex τ) τ))))
          (Finsupp.single τ (p ^ D.nearPairExponent p S_ex τ)))

/-- **Character constructor of `DirectSmallPrimeData` (matching `erh-17`/`erh-13` T8):**
builds `DirectSmallPrimeData` directly from a single 5-copy character element `Ψ₂` satisfying the
exact exponential coefficient identity `hchar`. -/
theorem DirectSmallPrimeData.of_character {D : New.Data P} {TM : ERH.ThetaModel P D.towerExp}
    {l : D.Φ → ℕ} {p : ℕ} [Fact p.Prime] [New.PadicPlace p]
    (hU0 : ‖(New.ιₚ (TM.K.val (MvPowerSeries.constantCoeff TM.U)) : ℂ_[p])‖ = 1)
    (Ψ₁ Ψ₂ : MvPowerSeries (D.Φ × Fin 5) ℂ_[p]) (c₁ c₂ b : Fin 5 → ℂ_[p])
    (t : D.Φ → ℂ_[p]) (ρ : D.Φ → ℝ) (κ₀ : ℂ_[p])
    (A : D.Φ → MvPowerSeries (D.Φ ⊕ D.Φ) (New.valRingCp p)) (a : D.Φ → ℂ_[p])
    (hΨ₁ : IsFiveCopyFormalElem (D := D) TM Ψ₁) (hΨ₂ : IsFiveCopyFormalElem (D := D) TM Ψ₂)
    (hc₁ : ∀ r : Fin 5, ‖c₁ r‖ ≤ 1) (hc₂ : ∀ r : Fin 5, ‖c₂ r‖ ≤ 1) (hb : ∀ r : Fin 5, ‖b r‖ ≤ 1)
    (ht : ∀ i : D.Φ, ‖t i‖ = (p : ℝ) ^ (-ρ i))
    (hκ : ‖κ₀‖ = (p : ℝ) ^ (1 - 1 / ((p : ℝ) - 1)))
    (hP0 :
      let twoVarSubst : D.Φ × Fin 5 → MvPowerSeries (D.Φ ⊕ D.Φ) ℂ_[p] :=
        fun y ↦ c₁ y.2 • MvPowerSeries.X (Sum.inl y.1) + c₂ y.2 • MvPowerSeries.X (Sum.inr y.1)
      evalYZero ((Ψ₁.subst twoVarSubst).rescale (Sum.elim t t)) = 1)
    (hderiv :
      let twoVarSubst : D.Φ × Fin 5 → MvPowerSeries (D.Φ ⊕ D.Φ) ℂ_[p] :=
        fun y ↦ c₁ y.2 • MvPowerSeries.X (Sum.inl y.1) + c₂ y.2 • MvPowerSeries.X (Sum.inr y.1)
      ∀ j : D.Φ, MvPowerSeries.pderiv (Sum.inr j)
          ((Ψ₁.subst twoVarSubst).rescale (Sum.elim t t)) =
        κ₀ • ((A j).map (algebraMap (New.valRingCp p) ℂ_[p]) *
          ((Ψ₁.subst twoVarSubst).rescale (Sum.elim t t))))
    (ha : ∀ τ : D.Φ, ‖a τ‖ = (p : ℝ) ^
      (-(∑' n : ℕ, (P.frobExitSet D.towerExp p τ).indicator (fun n ↦ ((p : ℝ)⁻¹) ^ n) n)))
    (hGρ : ∀ τ : D.Φ,
      (∑' n : ℕ, (P.frobExitSet D.towerExp p τ).indicator (fun n ↦ ((p : ℝ)⁻¹) ^ n) n) =
      1 / ((p : ℝ) - 1) - ρ τ)
    (hchar :
      let diagSubst : D.Φ × Fin 5 → MvPowerSeries D.Φ ℂ_[p] :=
        fun y ↦ b y.2 • MvPowerSeries.X y.1
      ∀ l₂ : D.Φ →₀ ℕ, MvPowerSeries.coeff l₂ (Ψ₂.subst diagSubst) =
        (∏ τ : D.Φ, a τ ^ l₂ τ) / ((∏ τ : D.Φ, (l₂ τ).factorial : ℕ) : ℂ_[p]))
    (hα :
      let S_ex := P.frobExitSet D.towerExp p
      let Φ₀ : Finset D.Φ := @Finset.filter D.Φ (fun τ ↦ ∃ e, D.IsNearPair p S_ex τ e)
        (Classical.decPred _) Finset.univ
      ∀ τ ∈ Φ₀, IsLeastDegUnitModMax
        (maskDiag Φ₀ (evalYZero (A (P.partner D.towerExp p (D.nearPairExponent p S_ex τ) τ))))
        (Finsupp.single τ (p ^ D.nearPairExponent p S_ex τ))) :
    DirectSmallPrimeData D TM l p :=
  ⟨hU0, Ψ₁, c₁, c₂, t, ρ, κ₀, A, hΨ₁, hc₁, hc₂, ht, hκ, ⟨hP0, hderiv⟩, hGρ,
    fun l₂ ↦ ⟨Ψ₂, b, hΨ₂, hb, (norm_factorial_mul_coeff_eq_of_character ha (hchar l₂)).ge⟩, hα⟩

/-- **Zero-coupling constructor of `DirectSmallPrimeData` when there are no near pairs**
(e.g., every completely split small prime `3 ≤ p ≤ D.k`): discharges ALL Poincaré coupling fields
(`Ψ₁`, `c₁`, `c₂`, `t`, `ρ`, `κ₀`, `A`, `hP0`, `hderiv`, `hGρ`, `hα`) unconditionally from ONLY
the baseline `h_base` and `hU0`! -/
theorem DirectSmallPrimeData.of_noNearPairs {D : New.Data P} {TM : ERH.ThetaModel P D.towerExp}
    {l : D.Φ → ℕ} {p : ℕ} [hp : Fact p.Prime] [New.PadicPlace p]
    (hcop : p.Coprime (P.q₁ D.towerExp)) (hp_d : p ≠ P.d)
    (hU0 : ‖(New.ιₚ (TM.K.val (MvPowerSeries.constantCoeff TM.U)) : ℂ_[p])‖ = 1)
    (h_no_np : ∀ τ e', ¬D.IsNearPair p (P.frobExitSet D.towerExp p) τ e')
    (h_base : ∀ l₂ : D.Φ →₀ ℕ,
      ∃ (Ψ₂ : MvPowerSeries (D.Φ × Fin 5) ℂ_[p]) (b : Fin 5 → ℂ_[p]),
        IsFiveCopyFormalElem (D := D) TM Ψ₂ ∧ (∀ r : Fin 5, ‖b r‖ ≤ 1) ∧
        (p : ℝ) ^ (-∑ τ : D.Φ,
            (∑' n : ℕ, (P.frobExitSet D.towerExp p τ).indicator
              (fun n ↦ ((p : ℝ)⁻¹) ^ n) n) * (l₂ τ : ℝ)) ≤
          ‖((∏ τ : D.Φ, (l₂ τ).factorial : ℕ) : ℂ_[p]) *
            MvPowerSeries.coeff l₂ (Ψ₂.subst fun y : D.Φ × Fin 5 ↦
              b y.2 • (MvPowerSeries.X y.1 : MvPowerSeries D.Φ ℂ_[p]))‖) :
    DirectSmallPrimeData D TM l p := by
  classical
  have hp_q1 : ¬p ∣ P.q₁ D.towerExp := hp.out.coprime_iff_not_dvd.1 hcop
  have hp_discr : ¬(p : ℤ) ∣ NumberField.discr kBase :=
    ERH.not_dvd_discr_of_not_dvd_q₁ P hp_q1
  let W := ERH.cmFieldWord D.E p
  let eMark := ERH.cmFieldWord_markEquiv D.E p
  let u₀ : ℂ_[p] := (New.ιₚ (TM.K.val (MvPowerSeries.constantCoeff TM.U)))⁻¹
  have hu₀_norm : ‖u₀‖ = 1 := by rw [norm_inv, hU0, inv_one]
  let u₀_val : New.valRingCp p := ⟨u₀, hu₀_norm.le⟩
  let U₁ : MvPowerSeries D.Φ ℂ_[p] := TM.U.map (New.ιₚ.comp TM.K.val.toRingHom)
  let Ψ₁ : MvPowerSeries (D.Φ × Fin 5) ℂ_[p] :=
    (∏ r : Fin 5, MvPowerSeries.rename (fun τ : D.Φ ↦ (τ, r)) U₁) * MvPowerSeries.C (u₀ ^ 5)
  have hΨ₁ : IsFiveCopyFormalElem (D := D) TM Ψ₁ := by
    refine ⟨MvPowerSeries.C (u₀_val ^ 5), ?_⟩
    rw [MvPowerSeries.map_C, MvPowerSeries.subst_C]
    rfl
  have hΨ₁_subst0 :
      (Ψ₁.subst fun y : D.Φ × Fin 5 ↦
        (0 : ℂ_[p]) • (MvPowerSeries.X (Sum.inl y.1) : MvPowerSeries (D.Φ ⊕ D.Φ) ℂ_[p]) +
        (0 : ℂ_[p]) • MvPowerSeries.X (Sum.inr y.1)) = 1 := by
    have hfun0 : (fun y : D.Φ × Fin 5 ↦
        (0 : ℂ_[p]) • (MvPowerSeries.X (Sum.inl y.1) : MvPowerSeries (D.Φ ⊕ D.Φ) ℂ_[p]) +
        (0 : ℂ_[p]) • MvPowerSeries.X (Sum.inr y.1)) = 0 := funext fun _ ↦ by simp
    rw [hfun0]
    ext α
    rw [MvPowerSeries.coeff_subst (MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ ↦ rfl),
      finsum_eq_single _ (0 : D.Φ × Fin 5 →₀ ℕ)]
    · simp only [Finsupp.prod_zero_index, MvPowerSeries.coeff_zero_eq_constantCoeff,
        MvPowerSeries.coeff_one, Ψ₁, map_mul, map_prod, MvPowerSeries.constantCoeff_rename,
        MvPowerSeries.constantCoeff_C, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hU₁0 : MvPowerSeries.constantCoeff U₁ * u₀ = 1 := by
        have hne : New.ιₚ (TM.K.val (MvPowerSeries.constantCoeff TM.U)) ≠ 0 :=
          norm_pos_iff.1 (by rw [hU0]; exact zero_lt_one)
        simpa [U₁, u₀, MvPowerSeries.constantCoeff_map] using mul_inv_cancel₀ hne
      rw [← mul_pow, hU₁0, one_pow, one_smul]
    · intro d hd
      obtain ⟨y, hy⟩ := Finsupp.support_nonempty_iff.2 hd
      have h0 : d.prod (fun _ n ↦ (0 : MvPowerSeries (D.Φ ⊕ D.Φ) ℂ_[p]) ^ n) = 0 := by
        rw [Finsupp.prod]; exact Finset.prod_eq_zero hy (zero_pow (Finsupp.mem_support_iff.1 hy))
      simp [h0]
  have hresc1 : (1 : MvPowerSeries (D.Φ ⊕ D.Φ) ℂ_[p]).rescale
      (Sum.elim (actualVarpi D p hcop hp_d) (actualVarpi D p hcop hp_d)) = 1 :=
    map_one _
  refine ⟨hU0, Ψ₁, fun _ ↦ 0, fun _ ↦ 0, actualVarpi D p hcop hp_d,
    fun τ ↦ W.radius p (eMark.symm τ), actualKappa p, fun _ ↦ 0, hΨ₁,
    fun _ ↦ by simp, fun _ ↦ by simp, norm_actualVarpi D p hcop hp_d, norm_actualKappa p,
    ⟨?_, ?_⟩, ?_, h_base, ?_⟩
  · dsimp only
    rw [hΨ₁_subst0, hresc1]
    ext α
    rw [coeff_evalYZero]
    by_cases hα : α = 0
    · simp [hα]
    · have hne : α.sumElim (0 : D.Φ →₀ ℕ) ≠ 0 := fun h ↦ hα (by
        ext x; simpa using congrFun (congrArg DFunLike.coe h) (Sum.inl x))
      simp [MvPowerSeries.coeff_one, hα, hne]
  · intro j; dsimp only
    rw [hΨ₁_subst0, hresc1, Derivation.map_one_eq_zero, map_zero, zero_mul, smul_zero]
  · intro τ
    have hS_eq := ERH.cmFieldWord_exitTimes_eq_frobExitSet P hp_q1 hp_discr hp_d τ
    have h1 := W.one_div_sub_radius_eq_tsum_exitTimes (p := p) (eMark.symm τ)
    rw [h1]
    refine tsum_congr fun n ↦ ?_
    rw [hS_eq]
    by_cases hn : n ∈ P.frobExitSet D.towerExp p τ
    · have hn_pos : 0 < n := by rw [← hS_eq] at hn; exact hn.1
      rw [Set.indicator_of_mem hn, ite_eq_left ⟨hn, hn_pos⟩]
    · rw [Set.indicator_of_notMem hn, ite_eq_right fun h ↦ hn h.1]
  · dsimp only
    intro τ hτ
    obtain ⟨e, he⟩ := (Finset.mem_filter.1 hτ).2
    exact absurd he (h_no_np τ e)

/-- Small-prime marginal attainment from `DirectSmallPrimeData`. -/
theorem DirectSmallPrimeData.exists_marginal {D : New.Data P}
    {TM : ERH.ThetaModel P D.towerExp} {S_bad : Finset ℕ} {l : D.Φ → ℕ}
    (hl : ∀ τ : D.Φ, (D.weight τ : ℝ) ≤ l τ ∧ l τ ≤ (D.weight τ : ℝ) + D.x ^ 42)
    (ι : New.PrimePadicIso) [New.PadicPlace ι.prime]
    (hι : (New.ιₚ : ℂ →+* ℂ_[ι.prime]) = New.complexToCp ι.iso)
    (hp3 : 3 ≤ (ι.prime : ℕ)) (hpk : (ι.prime : ℕ) ≤ D.k)
    (hp_notS : (ι.prime : ℕ) ∉ S_bad) (hcop : (ι.prime : ℕ).Coprime (P.q₁ D.towerExp))
    (hp_d : (ι.prime : ℕ) ≠ P.d)
    (hdata : DirectSmallPrimeData D TM l ι.prime) :
    ∃ (v : MarginalIdx D.Φ l → ℂ_[ι.prime]) (α : MarginalIdx D.Φ l),
      v ∈ powerOneMarginalImage (D := D) TM l ∧
      ((ι.prime : ℕ) : ℝ) ^ (-(D.exitSum P.exitFraction (ι.placeBelow (New.galoisClosureC P.F)) +
        h1ErrorEnvelope D S_bad l ι.prime)) ≤ ‖v α‖ := by
  obtain ⟨Ψ₁, c₁, c₂, t, ρ, κ₀, A, hΨ₁, hc₁, hc₂, ht, hκ,
    ⟨hP0, hderiv⟩, hGρ, h_base, hα⟩ := hdata.h_fiveCopy
  exact exists_mem_powerOneMarginalImage_ge_of_smallPrime_exitSum TM hl ι hι hp3 hpk hp_notS
    hcop hp_d hdata.hU0 hΨ₁ hc₁ hc₂ ht hκ hP0 hderiv hGρ h_base hα

/-- `letI`-packaged small-prime marginal attainment from `DirectSmallPrimeData`. -/
theorem DirectSmallPrimeData.exists_marginal_of_iso {D : New.Data P}
    {TM : ERH.ThetaModel P D.towerExp} {S_bad : Finset ℕ} {l : D.Φ → ℕ}
    (hl : ∀ τ : D.Φ, (D.weight τ : ℝ) ≤ l τ ∧ l τ ≤ (D.weight τ : ℝ) + D.x ^ 42)
    (ι : New.PrimePadicIso) (hp3 : 3 ≤ (ι.prime : ℕ)) (hpk : (ι.prime : ℕ) ≤ D.k)
    (hp_notS : (ι.prime : ℕ) ∉ S_bad) (hcop : (ι.prime : ℕ).Coprime (P.q₁ D.towerExp))
    (hp_d : (ι.prime : ℕ) ≠ P.d)
    (hdata : letI : New.PadicPlace ι.prime := ⟨New.complexToCp ι.iso⟩;
      DirectSmallPrimeData D TM l ι.prime) :
    letI : New.PadicPlace ι.prime := ⟨New.complexToCp ι.iso⟩
    ∃ (v : MarginalIdx D.Φ l → ℂ_[ι.prime]) (α : MarginalIdx D.Φ l),
      v ∈ powerOneMarginalImage (D := D) TM l ∧
      ((ι.prime : ℕ) : ℝ) ^ (-(D.exitSum P.exitFraction (ι.placeBelow (New.galoisClosureC P.F)) +
        h1ErrorEnvelope D S_bad l ι.prime)) ≤ ‖v α‖ :=
  letI : New.PadicPlace ι.prime := ⟨New.complexToCp ι.iso⟩
  DirectSmallPrimeData.exists_marginal hl ι rfl hp3 hpk hp_notS hcop hp_d hdata

/-- **Bundled direct bad-support 5-copy baseline data (`p ∈ S_bad`, incl. `p = 2`, `p ∣ P.q₀`, `p = P.d`):**
packages the single 5-copy baseline element with `[0, 1]`-valued exit weights `w` (covering both
unramified `{0, 1}` indicators and ramified `p = P.d` with `w = 1/2`!) feeding
`exists_mem_powerOneMarginalImage_ge_of_badSupport` with ZERO couplings and ZERO cyclic charts. -/
structure DirectBadSupportData (D : New.Data P) (TM : ERH.ThetaModel P D.towerExp)
    (l : D.Φ → ℕ) (p : ℕ) [Fact p.Prime] [New.PadicPlace p] (h_exit : ℝ) : Prop where
  hU0 : ‖(New.ιₚ (TM.K.val (MvPowerSeries.constantCoeff TM.U)) : ℂ_[p])‖ = 1
  h_char :
    ∃ (w : D.Φ → ℕ → ℝ) (pr : ℕ → D.Φ → D.Φ)
      (Ψ₂ : MvPowerSeries (D.Φ × Fin 5) ℂ_[p]) (b : Fin 5 → ℂ_[p]),
      (∀ τ, w τ 0 = 0) ∧
      (∀ τ n, 0 ≤ w τ n) ∧
      (∀ τ n, w τ n ≤ 1) ∧
      (∀ τ ∈ D.bPlaces, ∀ n, w τ n ≠ 0 → pr n τ ∉ D.bPlaces) ∧
      IsFiveCopyFormalElem (D := D) TM Ψ₂ ∧
      (∀ r : Fin 5, ‖b r‖ ≤ 1) ∧
      (p : ℝ) ^ (-∑ τ : D.Φ, (∑' n : ℕ, w τ n * ((p : ℝ)⁻¹) ^ n) * (l τ : ℝ)) ≤
        ‖((∏ τ : D.Φ, (l τ).factorial : ℕ) : ℂ_[p]) *
          MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm l)
            (Ψ₂.subst fun y : D.Φ × Fin 5 ↦
              b y.2 • (MvPowerSeries.X y.1 : MvPowerSeries D.Φ ℂ_[p]))‖ ∧
      (∑ τ : D.Φ, ∑' n : ℕ, w τ n *
        ((D.weight τ : ℝ) / (p : ℝ) ^ n - (D.weight (pr n τ) : ℝ))⁺) ≤ h_exit

/-- **Empty-exit-set constructor of `DirectBadSupportData`** (e.g. `F`-ordinary readings above
`p ∈ P.q₀.primeFactors` where `w = 0`): discharges `w`, `pr`, `hw0`, `h_no_hh`, and `h_exit_le`
unconditionally from a single 5-copy baseline element `Ψ₂` with
`1 ≤ ‖(∏ (l τ)!) * coeff l (Ψ₂.subst diagSubst)‖` and `0 ≤ h_exit`. -/
theorem DirectBadSupportData.of_emptyExitSet {D : New.Data P} {TM : ERH.ThetaModel P D.towerExp}
    {l : D.Φ → ℕ} {p : ℕ} [Fact p.Prime] [New.PadicPlace p] {h_exit : ℝ} (h_exit_nn : 0 ≤ h_exit)
    (hU0 : ‖(New.ιₚ (TM.K.val (MvPowerSeries.constantCoeff TM.U)) : ℂ_[p])‖ = 1)
    (Ψ₂ : MvPowerSeries (D.Φ × Fin 5) ℂ_[p]) (b : Fin 5 → ℂ_[p])
    (hΨ₂ : IsFiveCopyFormalElem (D := D) TM Ψ₂) (hb : ∀ r : Fin 5, ‖b r‖ ≤ 1)
    (hchar : (1 : ℝ) ≤ ‖((∏ τ : D.Φ, (l τ).factorial : ℕ) : ℂ_[p]) *
      MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm l)
        (Ψ₂.subst fun y : D.Φ × Fin 5 ↦
          b y.2 • (MvPowerSeries.X y.1 : MvPowerSeries D.Φ ℂ_[p]))‖) :
    DirectBadSupportData D TM l p h_exit :=
  ⟨hU0, fun _ _ ↦ 0, fun _ τ ↦ τ, Ψ₂, b, fun _ ↦ rfl, fun _ _ ↦ le_rfl, fun _ _ ↦ zero_le_one,
    fun _ _ _ h ↦ absurd rfl h, hΨ₂, hb, by simpa using hchar, by simpa using h_exit_nn⟩

/-- **Auxiliary-prime (`p = P.d`) constructor of `DirectBadSupportData`:**
discharges `pr := P.partner D.towerExp P.d` and no heavy-to-heavy overlap `h_no_hh` unconditionally
via `New.Data.ne_d_of_placeClass_eq` (`NearPairs.lean`), for arbitrary `[0, 1]`-valued exit weights
`w` (in particular `w τ n = if n = 0 then 0 else 1/2` at ramified `p = P.d`!). -/
theorem DirectBadSupportData.of_auxPrime {D : New.Data P} {TM : ERH.ThetaModel P D.towerExp}
    {l : D.Φ → ℕ} [Fact P.d.Prime] [New.PadicPlace P.d] {h_exit : ℝ}
    (hU0 : ‖(New.ιₚ (TM.K.val (MvPowerSeries.constantCoeff TM.U)) : ℂ_[P.d])‖ = 1)
    (w : D.Φ → ℕ → ℝ) (hw0 : ∀ τ, w τ 0 = 0) (hw_nn : ∀ τ n, 0 ≤ w τ n) (hw_le : ∀ τ n, w τ n ≤ 1)
    (Ψ₂ : MvPowerSeries (D.Φ × Fin 5) ℂ_[P.d]) (b : Fin 5 → ℂ_[P.d])
    (hΨ₂ : IsFiveCopyFormalElem (D := D) TM Ψ₂) (hb : ∀ r : Fin 5, ‖b r‖ ≤ 1)
    (hchar : (P.d : ℝ) ^ (-∑ τ : D.Φ, (∑' n : ℕ, w τ n * ((P.d : ℝ)⁻¹) ^ n) * (l τ : ℝ)) ≤
      ‖((∏ τ : D.Φ, (l τ).factorial : ℕ) : ℂ_[P.d]) *
        MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm l)
          (Ψ₂.subst fun y : D.Φ × Fin 5 ↦
            b y.2 • (MvPowerSeries.X y.1 : MvPowerSeries D.Φ ℂ_[P.d]))‖)
    (h_exit_le :
      (∑ τ : D.Φ, ∑' n : ℕ, w τ n *
        ((D.weight τ : ℝ) / (P.d : ℝ) ^ n - (D.weight (P.partner D.towerExp P.d n τ) : ℝ))⁺) ≤
        h_exit) :
    DirectBadSupportData D TM l P.d h_exit :=
  ⟨hU0, w, P.partner D.towerExp P.d, Ψ₂, b, hw0, hw_nn, hw_le,
    fun _ hτ _ _ hmem ↦ D.ne_d_of_placeClass_eq
      ((D.placeClass_of_mem_bPlaces _ hmem).trans (D.placeClass_of_mem_bPlaces _ hτ).symm) rfl,
    hΨ₂, hb, hchar, h_exit_le⟩

/-- **Auxiliary-prime Cartier constructor of `DirectBadSupportData` on the actual reading**
(author `erh-17`, consuming `AuxPrimeMarked.numer/denom`, `AuxPrimeMarked.rate`,
`P.frobPatternWeight`, and `Data.sum_frobPatternWeight_clipped_eq_exitSum`): discharges `w`, `pr`,
`h_no_hh`, and `h_exit_le` unconditionally for `p = P.d` directly against
`D.exitSum P.exitFraction (ι.placeBelow (galoisClosureC P.F))`. -/
theorem DirectBadSupportData.of_auxPrimeCartier {D : New.Data P} {TM : ERH.ThetaModel P D.towerExp}
    {l : D.Φ → ℕ} [New.PadicPlace P.d] (iso : ℂ ≃+* PadicAlgCl P.d)
    (hι : (New.ιₚ : ℂ →+* ℂ_[P.d]) = New.complexToCp iso)
    (hU0 : ‖(New.ιₚ (TM.K.val (MvPowerSeries.constantCoeff TM.U)) : ℂ_[P.d])‖ = 1)
    {Ψ₂ : MvPowerSeries (D.Φ × Fin 5) ℂ_[P.d]} {b : Fin 5 → ℂ_[P.d]} {a : D.Φ → ℂ_[P.d]}
    (hΨ₂ : IsFiveCopyFormalElem (D := D) TM Ψ₂) (hb : ∀ r : Fin 5, ‖b r‖ ≤ 1)
    (ha : ∀ τ : D.Φ, ‖a τ‖ = (P.d : ℝ) ^
      (-(1 / ((P.d : ℝ) - 1) - (ERH.AuxPrimeMarked.numer P D.towerExp τ : ℝ) /
        ERH.AuxPrimeMarked.denom P D.towerExp)))
    (hchar : MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm l)
        (Ψ₂.subst fun y : D.Φ × Fin 5 ↦
          b y.2 • (MvPowerSeries.X y.1 : MvPowerSeries D.Φ ℂ_[P.d])) =
      (∏ τ : D.Φ, a τ ^ l τ) / ((∏ τ : D.Φ, (l τ).factorial : ℕ) : ℂ_[P.d])) :
    let ι : New.PrimePadicIso := ⟨⟨P.d, P.d_prime⟩, iso⟩
    DirectBadSupportData D TM l P.d
      (D.exitSum P.exitFraction (ι.placeBelow (New.galoisClosureC P.F))) := by
  have : Fact P.d.Prime := ⟨P.d_prime⟩
  let ι : New.PrimePadicIso := ⟨⟨P.d, P.d_prime⟩, iso⟩
  let w : D.Φ → ℕ → ℝ := fun τ n ↦ if 0 < n then P.frobPatternWeight D.towerExp P.d τ n else 0
  have hw0 : ∀ τ, w τ 0 = 0 := fun _ ↦ by simp [w]
  have hw_nn : ∀ τ n, 0 ≤ w τ n := fun τ n ↦ by
    dsimp only [w]; split_ifs
    · exact P.frobPatternWeight_nonneg ..
    · exact le_rfl
  have hw_le : ∀ τ n, w τ n ≤ 1 := fun τ n ↦ by
    dsimp only [w]; split_ifs
    · exact P.frobPatternWeight_le_one ..
    · exact zero_le_one
  have ha_w : ∀ τ : D.Φ, ‖a τ‖ = (P.d : ℝ) ^ (-∑' n : ℕ, w τ n * ((P.d : ℝ)⁻¹) ^ n) := fun τ ↦ by
    rw [ha τ, ERH.AuxPrimeMarked.rate]
    congr 2
    refine tsum_congr fun n ↦ ?_
    dsimp only [w]
    split_ifs <;> simp
  have hchar_ge := (norm_factorial_mul_coeff_eq_of_character ha_w hchar).ge
  have hcop_d : P.d.Coprime (P.q₁ D.towerExp) :=
    P.coprime_q₁_of_notMem_q₀_primeFactors P.d_prime P.d_notMem_q₀_primeFactors
  have h_exit_eq := D.sum_frobPatternWeight_clipped_eq_exitSum ι hι hcop_d
  refine DirectBadSupportData.of_auxPrime hU0 w hw0 hw_nn hw_le Ψ₂ b hΨ₂ hb
    (by simpa using hchar_ge) ?_
  rw [← h_exit_eq]
  refine le_of_eq (Finset.sum_congr rfl fun τ _ ↦ tsum_congr fun n ↦ ?_)
  dsimp only [w, ι]
  by_cases hn : 0 < n
  · rw [ite_eq_left hn, Set.indicator_of_mem (show n ∈ Set.Ioi 0 from hn)]
  · rw [ite_eq_right hn, Set.indicator_of_notMem (show n ∉ Set.Ioi 0 from hn), zero_mul, mul_zero]

/-- Bad-support marginal attainment from `DirectBadSupportData`. -/
theorem DirectBadSupportData.exists_marginal {D : New.Data P}
    {TM : ERH.ThetaModel P D.towerExp} {S_bad : Finset ℕ} {l : D.Φ → ℕ}
    (hl : ∀ τ : D.Φ, (D.weight τ : ℝ) ≤ l τ ∧ l τ ≤ (D.weight τ : ℝ) + D.x ^ 42)
    (ι : New.PrimePadicIso) [New.PadicPlace ι.prime] (hpS : (ι.prime : ℕ) ∈ S_bad)
    (hdata : DirectBadSupportData D TM l ι.prime
      (D.exitSum P.exitFraction (ι.placeBelow (New.galoisClosureC P.F)))) :
    ∃ (v : MarginalIdx D.Φ l → ℂ_[ι.prime]) (α : MarginalIdx D.Φ l),
      v ∈ powerOneMarginalImage (D := D) TM l ∧
      ((ι.prime : ℕ) : ℝ) ^ (-(D.exitSum P.exitFraction (ι.placeBelow (New.galoisClosureC P.F)) +
        h1ErrorEnvelope D S_bad l ι.prime)) ≤ ‖v α‖ := by
  obtain ⟨w, pr, Ψ₂, b, hw0, hw_nn, hw_le, h_no_hh, hΨ₂, hb, hchar, h_exit_le⟩ := hdata.h_char
  exact exists_mem_powerOneMarginalImage_ge_of_badSupport TM hl hpS hdata.hU0 hw0 hw_nn hw_le
    pr h_no_hh hΨ₂ hb hchar h_exit_le

/-- `letI`-packaged bad-support marginal attainment from `DirectBadSupportData`. -/
theorem DirectBadSupportData.exists_marginal_of_iso {D : New.Data P}
    {TM : ERH.ThetaModel P D.towerExp} {S_bad : Finset ℕ} {l : D.Φ → ℕ}
    (hl : ∀ τ : D.Φ, (D.weight τ : ℝ) ≤ l τ ∧ l τ ≤ (D.weight τ : ℝ) + D.x ^ 42)
    (ι : New.PrimePadicIso) (hpS : (ι.prime : ℕ) ∈ S_bad)
    (hdata : letI : New.PadicPlace ι.prime := ⟨New.complexToCp ι.iso⟩;
      DirectBadSupportData D TM l ι.prime
        (D.exitSum P.exitFraction (ι.placeBelow (New.galoisClosureC P.F)))) :
    letI : New.PadicPlace ι.prime := ⟨New.complexToCp ι.iso⟩
    ∃ (v : MarginalIdx D.Φ l → ℂ_[ι.prime]) (α : MarginalIdx D.Φ l),
      v ∈ powerOneMarginalImage (D := D) TM l ∧
      ((ι.prime : ℕ) : ℝ) ^ (-(D.exitSum P.exitFraction (ι.placeBelow (New.galoisClosureC P.F)) +
        h1ErrorEnvelope D S_bad l ι.prime)) ≤ ‖v α‖ :=
  letI : New.PadicPlace ι.prime := ⟨New.complexToCp ι.iso⟩
  DirectBadSupportData.exists_marginal hl ι hpS hdata

private theorem fiveCopyEngines_attained_offLevel {D : New.Data P}
    {TM : ERH.ThetaModel P D.towerExp} {l : D.Φ → ℕ}
    (hl : ∀ τ : D.Φ, (D.weight τ : ℝ) ≤ l τ ∧ l τ ≤ (D.weight τ : ℝ) + D.x ^ 42)
    (h_bad : ∀ ι : New.PrimePadicIso,
      (ι.prime : ℕ) ≠ D.levelPrime 0 → (ι.prime : ℕ) ≠ D.levelPrime 1 →
      (ι.prime : ℕ) ∈ insert P.d P.q₀.primeFactors →
      letI : New.PadicPlace ι.prime := ⟨New.complexToCp ι.iso⟩
      DirectBadSupportData D TM l ι.prime
        (D.exitSum P.exitFraction (ι.placeBelow (New.galoisClosureC P.F))))
    (h_small : ∀ ι : New.PrimePadicIso,
      (ι.prime : ℕ) ≠ D.levelPrime 0 → (ι.prime : ℕ) ≠ D.levelPrime 1 →
      (ι.prime : ℕ) ∉ insert P.d P.q₀.primeFactors → (ι.prime : ℕ) ≤ D.k →
      letI : New.PadicPlace ι.prime := ⟨New.complexToCp ι.iso⟩
      DirectSmallPrimeData D TM l ι.prime)
    (h_large : ∀ ι : New.PrimePadicIso,
      (ι.prime : ℕ) ≠ D.levelPrime 0 → (ι.prime : ℕ) ≠ D.levelPrime 1 →
      (ι.prime : ℕ) ∉ insert P.d P.q₀.primeFactors → D.k < (ι.prime : ℕ) →
      letI : New.PadicPlace ι.prime := ⟨New.complexToCp ι.iso⟩
      DirectLargePrimeData D TM l ι.prime)
    (ι : New.PrimePadicIso) (h0 : (ι.prime : ℕ) ≠ D.levelPrime 0)
    (h1 : (ι.prime : ℕ) ≠ D.levelPrime 1) :
    letI : New.PadicPlace ι.prime := ⟨New.complexToCp ι.iso⟩
    ∃ (v : MarginalIdx D.Φ l → ℂ_[ι.prime]) (α : MarginalIdx D.Φ l),
      v ∈ powerOneMarginalImage (D := D) TM l ∧
      ((ι.prime : ℕ) : ℝ) ^ (-(D.exitSum P.exitFraction (ι.placeBelow (New.galoisClosureC P.F)) +
        h1ErrorEnvelope D (insert P.d P.q₀.primeFactors) l ι.prime)) ≤ ‖v α‖ := by
  by_cases hpS : (ι.prime : ℕ) ∈ insert P.d P.q₀.primeFactors
  · exact DirectBadSupportData.exists_marginal_of_iso hl ι hpS (h_bad ι h0 h1 hpS)
  · rcases le_or_gt (ι.prime : ℕ) D.k with hpk | hkp
    · have hp_not_q0 : (ι.prime : ℕ) ∉ P.q₀.primeFactors := fun hm ↦ hpS (Finset.mem_insert_of_mem hm)
      have hp_ne_d : (ι.prime : ℕ) ≠ P.d := fun heq ↦ hpS (heq ▸ Finset.mem_insert_self _ _)
      have hp_ne2 : (ι.prime : ℕ) ≠ 2 := fun h2 ↦ hp_not_q0 (h2 ▸ P.two_mem_q₀_primeFactors)
      have hp3 : 3 ≤ (ι.prime : ℕ) := by have := ι.prime.prop.two_le; omega
      have hcop : (ι.prime : ℕ).Coprime (P.q₁ D.towerExp) :=
        P.coprime_q₁_of_notMem_q₀_primeFactors ι.prime.prop hp_not_q0
      exact DirectSmallPrimeData.exists_marginal_of_iso hl ι hp3 hpk hpS hcop hp_ne_d
        (h_small ι h0 h1 hpS hpk)
    · exact DirectLargePrimeData.exists_marginal_of_iso hl ι hkp hpS (h_large ι h0 h1 hpS hkp)

/-- **COMPLETE 3-REGIME DIRECT 5-COPY `H1LocalFormalModuleBound` ON CANONICAL SUPPORT
`S_bad := insert P.d P.q₀.primeFactors` (ZERO cyclic charts, ZERO `C/END-27`, ZERO level primes!):**
unconditionally discharges level primes, `C/END-27` support budget, `F = galoisClosureC P.F`,
`P.exitFraction`, `D.exitSum`, `h1ErrorEnvelope` & eq. (15)–(16) budget, and all three off-level
regimes (`p ∈ S_bad` eq. (14), `3 ≤ p ≤ D.k` masked eq. (13), `p > D.k` eq. (12)) from ONLY the
5-copy formal-module engines (`DirectBadSupportData`, `DirectSmallPrimeData`, `DirectLargePrimeData`). -/
def H1LocalFormalModuleBound.ofFiveCopyEngines {D : New.Data P}
    (TM : ERH.ThetaModel P D.towerExp) {l : D.Φ → ℕ}
    (hl : ∀ τ : D.Φ, (D.weight τ : ℝ) ≤ l τ ∧ l τ ≤ (D.weight τ : ℝ) + D.x ^ 42)
    (h_bad : ∀ ι : New.PrimePadicIso,
      (ι.prime : ℕ) ≠ D.levelPrime 0 → (ι.prime : ℕ) ≠ D.levelPrime 1 →
      (ι.prime : ℕ) ∈ insert P.d P.q₀.primeFactors →
      letI : New.PadicPlace ι.prime := ⟨New.complexToCp ι.iso⟩
      DirectBadSupportData D TM l ι.prime
        (D.exitSum P.exitFraction (ι.placeBelow (New.galoisClosureC P.F))))
    (h_small : ∀ ι : New.PrimePadicIso,
      (ι.prime : ℕ) ≠ D.levelPrime 0 → (ι.prime : ℕ) ≠ D.levelPrime 1 →
      (ι.prime : ℕ) ∉ insert P.d P.q₀.primeFactors → (ι.prime : ℕ) ≤ D.k →
      letI : New.PadicPlace ι.prime := ⟨New.complexToCp ι.iso⟩
      DirectSmallPrimeData D TM l ι.prime)
    (h_large : ∀ ι : New.PrimePadicIso,
      (ι.prime : ℕ) ≠ D.levelPrime 0 → (ι.prime : ℕ) ≠ D.levelPrime 1 →
      (ι.prime : ℕ) ∉ insert P.d P.q₀.primeFactors → D.k < (ι.prime : ℕ) →
      letI : New.PadicPlace ι.prime := ⟨New.complexToCp ι.iso⟩
      DirectLargePrimeData D TM l ι.prime) :
    H1LocalFormalModuleBound (D := D) TM l :=
  H1LocalFormalModuleBound.of_h1ErrorEnvelope_offLevel TM hl (New.galoisClosureC P.F)
    (D.exitSum P.exitFraction)
    (D.exitSum_nonneg (New.Data.isExitWeight_exitFraction P))
    (D.two_mul_sum_avg_exitSum_le (New.Data.isExitWeight_exitFraction P))
    (insert P.d P.q₀.primeFactors)
    (fun p hp ↦ by
      rcases Finset.mem_insert.1 hp with rfl | hm
      · exact P.d_prime
      · exact Nat.prime_of_mem_primeFactors hm)
    P.sum_log_add_card_insert_d_q₀_primeFactors_le_constantBound
    (fiveCopyEngines_attained_offLevel hl h_bad h_small h_large)

/-- **COMPLETE ALL-DATA 5-COPY `AllDataH1LocalFormalModuleBound TM` (ZERO cyclic charts, ZERO
`C/END-27`, ZERO level primes!):** consumes `H1LocalFormalModuleBound.ofFiveCopyEngines` across all
`D : New.Data P` and near-weight `l`, matching `erh-17`/`erh-13` T8 (`IsFiveCopyFormalElem`, `hchar`,
masked Poincaré coupling, lowest term) directly! -/
theorem allDataH1LocalFormalModuleBound_of_fiveCopyEngines
    (TM : ∀ s : ℕ, ERH.ThetaModel P s)
    (h_all : ∀ (D : New.Data P) (l : D.Φ → ℕ),
      (∀ τ : D.Φ, (D.weight τ : ℝ) ≤ l τ ∧ l τ ≤ (D.weight τ : ℝ) + D.x ^ 42) →
      (∀ ι : New.PrimePadicIso,
        (ι.prime : ℕ) ≠ D.levelPrime 0 → (ι.prime : ℕ) ≠ D.levelPrime 1 →
        (ι.prime : ℕ) ∈ insert P.d P.q₀.primeFactors →
        letI : New.PadicPlace ι.prime := ⟨New.complexToCp ι.iso⟩
        DirectBadSupportData D (TM D.towerExp) l ι.prime
          (D.exitSum P.exitFraction (ι.placeBelow (New.galoisClosureC P.F)))) ∧
      (∀ ι : New.PrimePadicIso,
        (ι.prime : ℕ) ≠ D.levelPrime 0 → (ι.prime : ℕ) ≠ D.levelPrime 1 →
        (ι.prime : ℕ) ∉ insert P.d P.q₀.primeFactors → (ι.prime : ℕ) ≤ D.k →
        letI : New.PadicPlace ι.prime := ⟨New.complexToCp ι.iso⟩
        DirectSmallPrimeData D (TM D.towerExp) l ι.prime) ∧
      (∀ ι : New.PrimePadicIso,
        (ι.prime : ℕ) ≠ D.levelPrime 0 → (ι.prime : ℕ) ≠ D.levelPrime 1 →
        (ι.prime : ℕ) ∉ insert P.d P.q₀.primeFactors → D.k < (ι.prime : ℕ) →
        letI : New.PadicPlace ι.prime := ⟨New.complexToCp ι.iso⟩
        DirectLargePrimeData D (TM D.towerExp) l ι.prime)) :
    AllDataH1LocalFormalModuleBound TM := by
  intro D l hl
  obtain ⟨h_bad, h_small, h_large⟩ := h_all D l hl
  exact ⟨H1LocalFormalModuleBound.ofFiveCopyEngines (TM D.towerExp) hl h_bad h_small h_large⟩

end MaskedCouplingAndSmallPrimeAllocation

end ERH.GeometricSuppliers

end
