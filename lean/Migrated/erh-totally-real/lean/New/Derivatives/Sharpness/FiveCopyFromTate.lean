import New.Derivatives.Sharpness.H1Allocation
import New.Derivatives.Sharpness.H1CubicalCharacterBridge
import New.Derivatives.Sharpness.FirstExitFromPoincare
import Lib.GroupScheme.Tate.CpCharacterValuation
import Lib.GroupScheme.Tate.LieVariableBridge
import Lib.GroupScheme.Tate.UnitCouplingOfPoincare

/-!
# Bridging T8 (`FiveCopyFromCube`, `PoincareDerivative`, `FirstExitFromPoincare`, `Lib.GroupScheme.Tate`) into `H1Allocation`

**Next consumer:** `New.Derivatives.Sharpness.All` (LIVE on `Main.lean`), `carbon-10` off-level
`H1FormalModuleAttainment`, and `ERH.lowerWitness_of_thetaModel_geometricSuppliers`
(`New.Reduction.EndpointInputs`, `C/END-28`).

## Contents

1. **§1. Formal Character → Exponential Coefficient Identity (all primes `p`, incl. `p = 2`):**
   - `expLinearSeries`: explicit multivariate exponential `l ↦ (∏ a_τ^{l τ}) / (∏ (l τ)!)`
     satisfying `expLinearSeries a ^ n = (expLinearSeries a).rescale (fun _ ↦ n)`.
   - `eq_of_rescale_p_eq_pow`: uniqueness of a normalized series `F(0) = 1` with `F(p Z) = F(Z)^p`
     from its linear part `a τ = coeff (single τ 1) F`.
   - `coeff_subst_formalCharacter_eq`: for any integral formal character `χ ∈ (valRingCp p)[[Φ]]`
     (`constantCoeff χ = 1`, `χ.subst Sp = χ ^ p`) pulled back along a formal exponential `X₁`
     linearizing `Sp` (`(Sp.map coe).subst X₁ = X₁.rescale p`), EVERY coefficient satisfies
     `coeff l ((χ.map coe).subst X₁) = (∏ τ, a τ ^ l τ) / (∏ τ, (l τ)!)`, where
     `a τ = ∑ z, coeff (single z 1) (χ.map coe) * coeff (single τ 1) (X₁ z)` — the exact
     linear pairing `⟨dχ, V_{·, τ}⟩` output by
     `Tate.CpCharacterValuation.norm_dlog_character_of_eigenbasis_Cp` (eq. (5))!
   - `exists_fiveCopy_of_formalCharacter`: combines `exists_fiveCopy_of_integral`
     (`FiveCopyFromCube.lean`) with `coeff_subst_formalCharacter_eq` to produce the 5-copy element
     `(Ψ₂, b)` attaining exact derivative norm `p ^ (-∑ γ τ * l₂ τ)` simultaneously for ALL `l₂`.

2. **§2. Direct 5-Copy Engine Constructors from `HasCubicalFrameAt` + T8:**
   - `DirectBadSupportData.of_cubicalFrame_formalCharacter` &
     `DirectBadSupportData.of_cubicalFrame_auxPrimeCartier_formalCharacter` (all
     `p ∈ insert P.d P.q₀.primeFactors`, arbitrary `[0, 1]` exit weights `w`, incl. `p = P.d`).
   - `DirectSmallPrimeData.of_cubicalFrame_poincare_and_formalCharacter` &
     `DirectSmallPrimeData.of_cubicalFrame_noNearPairs_formalCharacter` (`3 ≤ p ≤ D.k`).
   - `DirectLargePrimeData.of_cubicalFrame_formalCharacter` (`p > D.k`, consuming
     `firstExit_of_cubicalFrame` for first-exit and `exists_fiveCopy_of_formalCharacter` for no-first-exit).
   - `allDataH1LocalFormalModuleBound_of_cubicalFrame_tate`: unified 3-regime assembly producing
     `AllDataH1LocalFormalModuleBound TM` directly for `ERH.lowerWitness_of_thetaModel_geometricSuppliers`.
-/

noncomputable section

open scoped Classical
open MvPowerSeries Finset Nat

namespace ERH.GeometricSuppliers

/-! ## §1. Formal character → exponential coefficient identity -/

section FormalCharacter

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ]

/-- Explicit multivariate exponential series `exp(∑ τ, a τ * X τ)` over `ℂ_[p]`:
`coeff l (expLinearSeries a) = (∏ τ, a τ ^ l τ) / (∏ τ, (l τ)!)`. -/
def expLinearSeries {p : ℕ} [Fact p.Prime] (a : Φ → ℂ_[p]) : MvPowerSeries Φ ℂ_[p] :=
  fun l ↦ (∏ τ : Φ, a τ ^ l τ) / ((∏ τ : Φ, (l τ).factorial : ℕ) : ℂ_[p])

omit [DecidableEq Φ] in
lemma coeff_expLinearSeries {p : ℕ} [Fact p.Prime] (a : Φ → ℂ_[p]) (l : Φ →₀ ℕ) :
    MvPowerSeries.coeff l (expLinearSeries a) =
      (∏ τ : Φ, a τ ^ l τ) / ((∏ τ : Φ, (l τ).factorial : ℕ) : ℂ_[p]) := rfl

omit [DecidableEq Φ] in
lemma constantCoeff_expLinearSeries {p : ℕ} [Fact p.Prime] (a : Φ → ℂ_[p]) :
    MvPowerSeries.constantCoeff (expLinearSeries a) = 1 := by
  change (∏ τ : Φ, a τ ^ (0 : Φ →₀ ℕ) τ) / ((∏ τ : Φ, ((0 : Φ →₀ ℕ) τ).factorial : ℕ) : ℂ_[p]) = 1
  simp

lemma coeff_single_expLinearSeries {p : ℕ} [Fact p.Prime] (a : Φ → ℂ_[p]) (τ : Φ) :
    MvPowerSeries.coeff (Finsupp.single τ 1) (expLinearSeries a) = a τ := by
  rw [coeff_expLinearSeries]
  have hnum : (∏ σ : Φ, a σ ^ (Finsupp.single τ 1) σ) = a τ := by
    rw [Finset.prod_eq_single τ]
    · simp
    · intro σ _ hσ; rw [Finsupp.single_eq_of_ne hσ, pow_zero]
    · intro h; exact absurd (Finset.mem_univ τ) h
  have hden : (∏ σ : Φ, ((Finsupp.single τ 1) σ).factorial) = 1 := by
    refine Finset.prod_eq_one fun σ _ ↦ ?_
    by_cases hσ : σ = τ
    · subst hσ; simp
    · rw [Finsupp.single_eq_of_ne hσ]; simp
  rw [hnum, hden, Nat.cast_one, div_one]

/-- Addition formula `exp(c₁ ∑ a_τ X_τ) * exp(c₂ ∑ a_τ X_τ) = exp((c₁ + c₂) ∑ a_τ X_τ)`. -/
lemma rescale_expLinearSeries_mul {p : ℕ} [Fact p.Prime] (a : Φ → ℂ_[p]) (c₁ c₂ : ℂ_[p]) :
    (expLinearSeries a).rescale (fun _ ↦ c₁) * (expLinearSeries a).rescale (fun _ ↦ c₂) =
      (expLinearSeries a).rescale (fun _ ↦ c₁ + c₂) := by
  ext l
  rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_rescale]
  have hprod_c (c : ℂ_[p]) (m : Φ →₀ ℕ) :
      (m.prod fun _ k ↦ c ^ k) = c ^ m.degree := by
    rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]
  have hprod_split (c : ℂ_[p]) (m : Φ →₀ ℕ) :
      (m.prod fun _ k ↦ c ^ k) * MvPowerSeries.coeff m (expLinearSeries a) =
        ∏ τ : Φ, (c * a τ) ^ m τ / ((m τ).factorial : ℂ_[p]) := by
    rw [coeff_expLinearSeries, hprod_c, Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum,
      Nat.cast_prod, ← mul_div_assoc, ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun τ _ ↦ ?_
    rw [mul_pow]
  have hlhs :
      ∑ x ∈ Finset.HasAntidiagonal.antidiagonal l,
          MvPowerSeries.coeff x.1 ((expLinearSeries a).rescale fun _ ↦ c₁) *
            MvPowerSeries.coeff x.2 ((expLinearSeries a).rescale fun _ ↦ c₂) =
        ∑ f ∈ Fintype.piFinset (fun τ : Φ ↦ Finset.range (l τ + 1)),
          ∏ τ : Φ, ((c₁ * a τ) ^ f τ / ((f τ).factorial : ℂ_[p])) *
            ((c₂ * a τ) ^ (l τ - f τ) / (((l τ - f τ)).factorial : ℂ_[p])) := by
    refine Finset.sum_bij (fun x _ τ ↦ x.1 τ) ?_ ?_ ?_ ?_
    · intro x hx
      refine Fintype.mem_piFinset.2 fun τ ↦ Finset.mem_range.2 ?_
      have hadd := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
      have hτ : x.1 τ + x.2 τ = l τ := congrFun (congrArg DFunLike.coe hadd) τ
      omega
    · intro x₁ hx₁ x₂ hx₂ heq
      have h1 : x₁.1 = x₂.1 := Finsupp.ext fun τ ↦ congrFun heq τ
      have ha1 := Finset.HasAntidiagonal.mem_antidiagonal.1 hx₁
      have ha2 := Finset.HasAntidiagonal.mem_antidiagonal.1 hx₂
      have h2 : x₁.2 = x₂.2 := Finsupp.ext fun τ ↦ by
        have e1 : x₁.1 τ + x₁.2 τ = l τ := congrFun (congrArg DFunLike.coe ha1) τ
        have e2 : x₂.1 τ + x₂.2 τ = l τ := congrFun (congrArg DFunLike.coe ha2) τ
        have e3 : x₁.1 τ = x₂.1 τ := congrFun heq τ
        omega
      exact Prod.ext h1 h2
    · intro f hf
      let m₁ : Φ →₀ ℕ := Finsupp.equivFunOnFinite.symm f
      let m₂ : Φ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun τ ↦ l τ - f τ
      refine ⟨(m₁, m₂), Finset.HasAntidiagonal.mem_antidiagonal.2 (Finsupp.ext fun τ ↦ ?_),
        funext fun τ ↦ rfl⟩
      have hle : f τ ≤ l τ := Nat.lt_succ_iff.1 (Finset.mem_range.1 (Fintype.mem_piFinset.1 hf τ))
      change f τ + (l τ - f τ) = l τ
      omega
    · intro x hx
      rw [MvPowerSeries.coeff_rescale, MvPowerSeries.coeff_rescale, hprod_split c₁ x.1,
        hprod_split c₂ x.2, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun τ _ ↦ ?_
      have hadd := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
      have hτ : x.1 τ + x.2 τ = l τ := congrFun (congrArg DFunLike.coe hadd) τ
      rw [show x.2 τ = l τ - x.1 τ by omega]
  have hprod_sum :
      ∑ f ∈ Fintype.piFinset (fun τ : Φ ↦ Finset.range (l τ + 1)),
          ∏ τ : Φ, ((c₁ * a τ) ^ f τ / ((f τ).factorial : ℂ_[p])) *
            ((c₂ * a τ) ^ (l τ - f τ) / (((l τ - f τ)).factorial : ℂ_[p])) =
        ∏ τ : Φ, ∑ k ∈ Finset.range (l τ + 1),
          ((c₁ * a τ) ^ k / (k.factorial : ℂ_[p])) *
            ((c₂ * a τ) ^ (l τ - k) / (((l τ - k)).factorial : ℂ_[p])) :=
    (Finset.prod_univ_sum (t := fun τ : Φ ↦ Finset.range (l τ + 1))
      (f := fun τ k ↦ ((c₁ * a τ) ^ k / (k.factorial : ℂ_[p])) *
        ((c₂ * a τ) ^ (l τ - k) / (((l τ - k)).factorial : ℂ_[p])))).symm
  rw [hlhs, hprod_sum, hprod_split (c₁ + c₂) l]
  refine Finset.prod_congr rfl fun τ _ ↦ ?_
  have hfact_ne : ((l τ).factorial : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  rw [add_mul, add_pow, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hle : k ≤ l τ := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  have hk_ne : (k.factorial : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hsub_ne : ((l τ - k).factorial : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hch : (((l τ).choose k : ℕ) : ℂ_[p]) * ((k.factorial : ℂ_[p]) * ((l τ - k).factorial : ℂ_[p])) =
      ((l τ).factorial : ℂ_[p]) := by
    have h := congrArg (Nat.cast (R := ℂ_[p])) (Nat.choose_mul_factorial_mul_factorial hle)
    push_cast at h
    linear_combination h
  field_simp [hfact_ne, hk_ne, hsub_ne]
  linear_combination (c₁ * a τ) ^ k * (c₂ * a τ) ^ (l τ - k) * hch.symm

/-- Power formula `exp(∑ a_τ X_τ) ^ n = exp(n • ∑ a_τ X_τ)`. -/
lemma expLinearSeries_pow {p : ℕ} [Fact p.Prime] (a : Φ → ℂ_[p]) (n : ℕ) :
    expLinearSeries a ^ n = (expLinearSeries a).rescale (fun _ ↦ (n : ℂ_[p])) := by
  induction n with
  | zero =>
    ext l
    rw [pow_zero, MvPowerSeries.coeff_one, MvPowerSeries.coeff_rescale]
    by_cases hl : l = 0
    · subst hl; simp [constantCoeff_expLinearSeries]
    · obtain ⟨τ, hτ⟩ := Finsupp.support_nonempty_iff.2 hl
      have h0 : (l.prod fun _ k ↦ (0 : ℂ_[p]) ^ k) = 0 := by
        rw [Finsupp.prod]
        exact Finset.prod_eq_zero hτ (zero_pow (Finsupp.mem_support_iff.1 hτ))
      simp [hl, h0]
  | succ n ih =>
    have h1 : (expLinearSeries a).rescale (fun _ ↦ (1 : ℂ_[p])) = expLinearSeries a := by
      ext l; rw [MvPowerSeries.coeff_rescale]; simp
    calc expLinearSeries a ^ (n + 1)
        = (expLinearSeries a).rescale (fun _ ↦ (n : ℂ_[p])) *
            (expLinearSeries a).rescale (fun _ ↦ (1 : ℂ_[p])) := by rw [pow_succ, ih, h1]
      _ = (expLinearSeries a).rescale (fun _ ↦ ((n + 1 : ℕ) : ℂ_[p])) := by
            rw [rescale_expLinearSeries_mul, Nat.cast_add, Nat.cast_one]

omit [Fintype Φ] [DecidableEq Φ] in
/-- **Uniqueness of `F(p Z) = F(Z) ^ p` (all primes `p`, incl. `p = 2`):**
any two series `F, G ∈ ℂ_[p][[Φ]]` with `F(0) = G(0) = 1`, identical linear coefficients, and
`F(p Z) = F(Z)^p`, `G(p Z) = G(Z)^p` are equal! -/
theorem eq_of_rescale_p_eq_pow {p : ℕ} [hp : Fact p.Prime]
    {F G : MvPowerSeries Φ ℂ_[p]}
    (hF0 : MvPowerSeries.constantCoeff F = 1) (hG0 : MvPowerSeries.constantCoeff G = 1)
    (hFG1 : ∀ τ : Φ, MvPowerSeries.coeff (Finsupp.single τ 1) F =
      MvPowerSeries.coeff (Finsupp.single τ 1) G)
    (hFp : F.rescale (fun _ ↦ (p : ℂ_[p])) = F ^ p)
    (hGp : G.rescale (fun _ ↦ (p : ℂ_[p])) = G ^ p) :
    F = G := by
  have hdiff : ∀ d : ℕ, ∀ l : Φ →₀ ℕ, l.degree ≤ d → MvPowerSeries.coeff l (F - G) = 0 := by
    intro d
    induction d with
    | zero =>
      intro l hl
      have hl0 : l = 0 := (Finsupp.degree_eq_zero_iff l).1 (by omega)
      subst hl0; rw [map_sub, MvPowerSeries.coeff_zero_eq_constantCoeff, hF0, hG0, sub_self]
    | succ d ih =>
      intro l hl
      by_cases hle : l.degree ≤ d
      · exact ih l hle
      · have hdeg : l.degree = d + 1 := by omega
        by_cases h1 : d = 0
        · subst h1
          obtain ⟨τ, rfl⟩ := (Finsupp.sum_eq_one_iff l).mp (show l.sum (fun _ n ↦ n) = 1 from hdeg)
          rw [map_sub, hFG1 τ, sub_self]
        · have hge2 : 2 ≤ d + 1 := by omega
          have hsub_eq : (F - G).rescale (fun _ ↦ (p : ℂ_[p])) =
              (F - G) * ∑ k ∈ Finset.range p, F ^ k * G ^ (p - 1 - k) := by
            rw [map_sub, hFp, hGp]
            simpa [mul_comm] using (geom_sum₂_mul F G p).symm
          have hc := congrArg (MvPowerSeries.coeff l) hsub_eq
          rw [MvPowerSeries.coeff_rescale, Finsupp.prod, Finset.prod_pow_eq_pow_sum,
            ← Finsupp.degree_apply, hdeg, MvPowerSeries.coeff_mul] at hc
          have hsum_eq :
              ∑ x ∈ Finset.HasAntidiagonal.antidiagonal l,
                MvPowerSeries.coeff x.1 (F - G) *
                  MvPowerSeries.coeff x.2 (∑ k ∈ Finset.range p, F ^ k * G ^ (p - 1 - k)) =
              (p : ℂ_[p]) * MvPowerSeries.coeff l (F - G) := by
            rw [Finset.sum_eq_single (l, (0 : Φ →₀ ℕ))]
            · rw [MvPowerSeries.coeff_zero_eq_constantCoeff, map_sum]
              have hconst : ∑ k ∈ Finset.range p, MvPowerSeries.constantCoeff (F ^ k * G ^ (p - 1 - k)) =
                  (p : ℂ_[p]) := by
                have hterm : ∀ k ∈ Finset.range p,
                    MvPowerSeries.constantCoeff (F ^ k * G ^ (p - 1 - k)) = 1 := fun k _ ↦ by
                  rw [map_mul, map_pow, map_pow, hF0, hG0, one_pow, one_pow, mul_one]
                rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
              rw [hconst, mul_comm]
            · intro x hx hne
              have hxsum : x.1.degree + x.2.degree = d + 1 := by
                rw [← map_add Finsupp.degree, Finset.HasAntidiagonal.mem_antidiagonal.1 hx, hdeg]
              by_cases hx2 : x.2 = 0
              · exfalso
                have hx1 : x.1 = l := by
                  have h := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
                  rw [hx2, add_zero] at h; exact h
                exact hne (Prod.ext hx1 hx2)
              · have hx2_pos : 0 < x.2.degree := Nat.pos_of_ne_zero fun h0 ↦
                  hx2 ((Finsupp.degree_eq_zero_iff x.2).1 h0)
                rw [ih x.1 (by omega), zero_mul]
            · intro hnot
              exfalso
              exact hnot (Finset.HasAntidiagonal.mem_antidiagonal.2 (add_zero l))
          rw [hsum_eq] at hc
          have hfac : ((p : ℂ_[p]) ^ (d + 1) - (p : ℂ_[p])) * MvPowerSeries.coeff l (F - G) = 0 := by
            linear_combination hc
          have hfac_ne : (p : ℂ_[p]) ^ (d + 1) - (p : ℂ_[p]) ≠ 0 := by
            intro h0
            have hnorm := congrArg norm (sub_eq_zero.1 h0)
            rw [norm_pow, New.norm_p_eq_inv (p := p)] at hnorm
            have hinv_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (mod_cast hp.out.one_lt)
            have hinv_pos : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 hp.out.pos)
            have hlt : ((p : ℝ)⁻¹) ^ (d + 1) < (p : ℝ)⁻¹ := by
              calc ((p : ℝ)⁻¹) ^ (d + 1) ≤ ((p : ℝ)⁻¹) ^ 2 :=
                    pow_le_pow_of_le_one hinv_pos.le hinv_lt.le hge2
                _ < ((p : ℝ)⁻¹) ^ 1 := pow_lt_pow_right_of_lt_one₀ hinv_pos hinv_lt (by omega)
                _ = (p : ℝ)⁻¹ := pow_one _
            linarith
          exact (mul_eq_zero.1 hfac).resolve_left hfac_ne
  ext l
  exact sub_eq_zero.1 (hdiff l.degree l le_rfl)

/-- **Linear-coefficient chain rule for `((χ.map coe).subst X₁)`:**
`coeff (single τ 1) ((χ.map coe).subst X₁) = ∑ z, coeff (single z 1) (χ.map coe) * coeff (single τ 1) (X₁ z)`,
matching the exact linear pairing `⟨dχ, V_{·, τ}⟩` of
`Tate.CpCharacterValuation.norm_dlog_character_of_eigenbasis_Cp`! -/
lemma coeff_single_subst_of_constantCoeff_zero {R : Type*} [CommRing R]
    {X₁ : Φ → MvPowerSeries Φ R} (hX0 : ∀ z, MvPowerSeries.constantCoeff (X₁ z) = 0)
    (F : MvPowerSeries Φ R) (τ : Φ) :
    MvPowerSeries.coeff (Finsupp.single τ 1) (F.subst X₁) =
      ∑ z : Φ, MvPowerSeries.coeff (Finsupp.single z 1) F *
        MvPowerSeries.coeff (Finsupp.single τ 1) (X₁ z) := by
  have hXs : MvPowerSeries.HasSubst X₁ := MvPowerSeries.hasSubst_of_constantCoeff_zero hX0
  have hdeg_lt : ∀ (β : Φ →₀ ℕ), 1 < β.degree →
      MvPowerSeries.coeff (Finsupp.single τ 1) (β.prod fun z e ↦ X₁ z ^ e) = 0 := by
    intro β hβ
    have hpow0 : ∀ (z : Φ) (n : ℕ) (γ : Φ →₀ ℕ), γ.degree < n →
        MvPowerSeries.coeff γ (X₁ z ^ n) = 0 := by
      intro z n
      induction n with
      | zero => intro γ hγ; omega
      | succ n ih =>
        intro γ hγ
        rw [pow_succ, MvPowerSeries.coeff_mul]
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        have hsum : x.1.degree + x.2.degree = γ.degree := by
          rw [← map_add Finsupp.degree, Finset.HasAntidiagonal.mem_antidiagonal.1 hx]
        by_cases hx2 : x.2 = 0
        · rw [hx2, MvPowerSeries.coeff_zero_eq_constantCoeff, hX0 z, mul_zero]
        · have hx2_pos : 0 < x.2.degree := Nat.pos_of_ne_zero fun h0 ↦
            hx2 ((Finsupp.degree_eq_zero_iff x.2).1 h0)
          rw [ih x.1 (by omega), zero_mul]
    have hprod0 : ∀ (β' γ : Φ →₀ ℕ), γ.degree < β'.degree →
        MvPowerSeries.coeff γ (β'.prod fun z e ↦ X₁ z ^ e) = 0 := by
      intro β'
      induction β' using Finsupp.induction with
      | zero => intro γ hγ; simp at hγ
      | single_add s e b' hs he ihb =>
        intro γ hγ
        rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
          Finsupp.prod_single_index (h := fun z e' ↦ X₁ z ^ e') (pow_zero _), MvPowerSeries.coeff_mul]
        have hdeg_add : (Finsupp.single s e + b').degree = e + b'.degree := by
          rw [map_add, Finsupp.degree_single]
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        have hsum : x.1.degree + x.2.degree = γ.degree := by
          rw [← map_add Finsupp.degree, Finset.HasAntidiagonal.mem_antidiagonal.1 hx]
        by_cases hx1 : x.1.degree < e
        · rw [hpow0 s e x.1 hx1, zero_mul]
        · rw [ihb x.2 (by omega), mul_zero]
    exact hprod0 β (Finsupp.single τ 1) (by simpa using hβ)
  rw [MvPowerSeries.coeff_subst hXs,
    finsum_eq_sum_of_support_subset _ (s := Finset.univ.image fun z : Φ ↦ Finsupp.single z 1)]
  · rw [Finset.sum_image (fun a _ b _ h ↦ Finsupp.single_left_injective one_ne_zero h)]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [Finsupp.prod_single_index (h := fun s e ↦ X₁ s ^ e) (pow_zero _), pow_one, smul_eq_mul]
  · intro β hβ
    rw [Function.mem_support] at hβ
    by_cases hβ0 : β = 0
    · exfalso; subst hβ0
      rw [Finsupp.prod_zero_index, MvPowerSeries.coeff_one,
        ite_eq_right (Finsupp.single_ne_zero.2 one_ne_zero), smul_zero] at hβ
      exact hβ rfl
    · by_cases hgt : 1 < β.degree
      · exfalso; exact hβ (by rw [hdeg_lt β hgt, smul_zero])
      · have hdeg1 : β.degree = 1 := by
          have hpos : 0 < β.degree := Nat.pos_of_ne_zero fun h0 ↦
            hβ0 ((Finsupp.degree_eq_zero_iff β).1 h0)
          omega
        obtain ⟨z, rfl⟩ := (Finsupp.sum_eq_one_iff β).mp (show β.sum (fun _ n ↦ n) = 1 from hdeg1)
        exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨z, Finset.mem_univ z, rfl⟩)

/-- **Formal Character → Exponential Coefficient Theorem (all primes `p`, incl. `p = 2`):**
for ANY integral formal character `χ ∈ (valRingCp p)[[Φ]]` (`constantCoeff χ = 1`, `χ.subst Sp = χ^p`)
and ANY formal exponential `X₁` linearizing `Sp` (`(Sp.map coe).subst X₁ = X₁.rescale p`):
`((χ.map coe).subst X₁) = expLinearSeries a`, where `a τ = ∑ z, coeff (single z 1) (χ.map coe) * coeff (single τ 1) (X₁ z)`! -/
theorem subst_formalCharacter_eq_expLinearSeries {p : ℕ} [Fact p.Prime]
    {X₁ : Φ → MvPowerSeries Φ ℂ_[p]} (hX0 : ∀ z, MvPowerSeries.constantCoeff (X₁ z) = 0)
    {Sp : Φ → MvPowerSeries Φ (New.valRingCp p)} (hSp0 : ∀ z, MvPowerSeries.constantCoeff (Sp z) = 0)
    (hX₁_p : ∀ z : Φ,
      ((Sp z).map (algebraMap (New.valRingCp p) ℂ_[p])).subst X₁ =
        (X₁ z).rescale (fun _ ↦ (p : ℂ_[p])))
    {χ : MvPowerSeries Φ (New.valRingCp p)}
    (hχ0 : MvPowerSeries.constantCoeff χ = 1)
    (hχp : χ.subst Sp = χ ^ p) :
    (χ.map (algebraMap (New.valRingCp p) ℂ_[p])).subst X₁ =
      expLinearSeries (fun τ : Φ ↦
        ∑ z : Φ, MvPowerSeries.coeff (Finsupp.single z 1)
          (χ.map (algebraMap (New.valRingCp p) ℂ_[p])) *
          MvPowerSeries.coeff (Finsupp.single τ 1) (X₁ z)) := by
  let ιR : New.valRingCp p →+* ℂ_[p] := algebraMap (New.valRingCp p) ℂ_[p]
  let F : MvPowerSeries Φ ℂ_[p] := (χ.map ιR).subst X₁
  let a : Φ → ℂ_[p] := fun τ ↦
    ∑ z : Φ, MvPowerSeries.coeff (Finsupp.single z 1) (χ.map ιR) *
      MvPowerSeries.coeff (Finsupp.single τ 1) (X₁ z)
  have hXs : MvPowerSeries.HasSubst X₁ := MvPowerSeries.hasSubst_of_constantCoeff_zero hX0
  have hSps : MvPowerSeries.HasSubst Sp := MvPowerSeries.hasSubst_of_constantCoeff_zero hSp0
  have hSpCp_s : MvPowerSeries.HasSubst (fun z ↦ (Sp z).map ιR) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun z ↦ by
      rw [MvPowerSeries.constantCoeff_map, hSp0 z, map_zero]
  have hF0 : MvPowerSeries.constantCoeff F = 1 := by
    rw [MvPowerSeries.constantCoeff_subst hXs, finsum_eq_single _ (0 : Φ →₀ ℕ)]
    · simp [hχ0]
    · intro d hd
      obtain ⟨z, hz⟩ := Finsupp.support_nonempty_iff.2 hd
      have h0 : MvPowerSeries.constantCoeff (d.prod fun s e ↦ X₁ s ^ e) = 0 := by
        rw [Finsupp.prod, map_prod]
        exact Finset.prod_eq_zero hz (by rw [map_pow, hX0 z, zero_pow (Finsupp.mem_support_iff.1 hz)])
      rw [h0, smul_zero]
  have hFp : F.rescale (fun _ ↦ (p : ℂ_[p])) = F ^ p := by
    have h1 : F.rescale (fun _ ↦ (p : ℂ_[p])) =
        (χ.map ιR).subst (fun z ↦ (X₁ z).rescale (fun _ ↦ (p : ℂ_[p]))) := by
      dsimp only [F]
      rw [MvPowerSeries.rescale_eq_subst,
        MvPowerSeries.subst_comp_subst_apply hXs (.smul_X _)]
      congr 1; funext z; rw [MvPowerSeries.rescale_eq_subst]
    rw [h1, show (fun z ↦ (X₁ z).rescale (fun _ ↦ (p : ℂ_[p]))) =
        fun z ↦ ((Sp z).map ιR).subst X₁ from funext fun z ↦ (hX₁_p z).symm,
      ← MvPowerSeries.subst_comp_subst_apply hSpCp_s hXs,
      ← MvPowerSeries.map_subst hSps χ, hχp, map_pow,
      ← MvPowerSeries.substAlgHom_apply hXs, map_pow, MvPowerSeries.substAlgHom_apply]
  refine eq_of_rescale_p_eq_pow hF0 (constantCoeff_expLinearSeries a) (fun τ ↦ ?_) hFp
    (expLinearSeries_pow a p).symm
  rw [coeff_single_subst_of_constantCoeff_zero hX0, coeff_single_expLinearSeries]

/-- **Five-Copy Formal Character Attainment (consumes `FiveCopyFromCube.exists_fiveCopy_of_integral`):**
given `HasCubicalFrameAt TM p`, `hU0`, multiplication-by-`p` `Sp` linearized by `TM.X`, and an
integral character `χ` (`constantCoeff χ = 1`, `χ.subst Sp = χ^p`) whose linear pairing with `TM.X`
has norm `p ^ (-γ τ)`, produces a single 5-copy element `(Ψ₂, b)` attaining
`‖(∏ (l₂ τ)!) * coeff l₂ (Ψ₂.subst diagSubst)‖ = p ^ (-∑ γ τ * l₂ τ)` for EVERY `l₂ : D.Φ →₀ ℕ`! -/
theorem exists_fiveCopy_of_formalCharacter {kBase : Type} [Field kBase] [NumberField kBase]
    [NumberField.IsTotallyReal kBase] {P : New.Parameters kBase} {D : New.Data P}
    (TM : ERH.ThetaModel P D.towerExp) {p : ℕ} [Fact p.Prime] [New.PadicPlace p]
    (hU0 : ‖(New.ιₚ (TM.K.val (MvPowerSeries.constantCoeff TM.U)) : ℂ_[p])‖ = 1)
    (H : HasCubicalFrameAt TM p)
    {Sp : D.Φ → MvPowerSeries D.Φ (New.valRingCp p)}
    (hSp0 : ∀ z, MvPowerSeries.constantCoeff (Sp z) = 0)
    (hX₁_p : ∀ z : D.Φ,
      ((Sp z).map (algebraMap (New.valRingCp p) ℂ_[p])).subst
          (fun τ ↦ (TM.X τ).map (New.ιₚ.comp TM.K.val.toRingHom)) =
        ((TM.X z).map (New.ιₚ.comp TM.K.val.toRingHom)).rescale (fun _ ↦ (p : ℂ_[p])))
    {χ : MvPowerSeries D.Φ (New.valRingCp p)}
    (hχ0 : MvPowerSeries.constantCoeff χ = 1)
    (hχp : χ.subst Sp = χ ^ p)
    {γ : D.Φ → ℝ}
    (hγ : ∀ τ : D.Φ,
      ‖∑ z : D.Φ, MvPowerSeries.coeff (Finsupp.single z 1)
          (χ.map (algebraMap (New.valRingCp p) ℂ_[p])) *
          MvPowerSeries.coeff (Finsupp.single τ 1)
            ((TM.X z).map (New.ιₚ.comp TM.K.val.toRingHom))‖ =
        (p : ℝ) ^ (-γ τ)) :
    ∃ (Ψ₂ : MvPowerSeries (D.Φ × Fin 5) ℂ_[p]) (b : Fin 5 → ℂ_[p]),
      IsFiveCopyFormalElem (D := D) TM Ψ₂ ∧
      (∀ r : Fin 5, ‖b r‖ ≤ 1) ∧
      ∀ l₂ : D.Φ →₀ ℕ,
        ‖((∏ τ : D.Φ, (l₂ τ).factorial : ℕ) : ℂ_[p]) *
          MvPowerSeries.coeff l₂ (Ψ₂.subst fun y : D.Φ × Fin 5 ↦
            b y.2 • (MvPowerSeries.X y.1 : MvPowerSeries D.Φ ℂ_[p]))‖ =
        (p : ℝ) ^ (-∑ τ : D.Φ, γ τ * (l₂ τ : ℝ)) := by
  obtain ⟨Ψ₂, b, hΨ₂, hb, hdiag⟩ := exists_fiveCopy_of_integral TM hU0 H χ
  refine ⟨Ψ₂, b, hΨ₂, hb, fun l₂ ↦ ?_⟩
  rw [hdiag, subst_formalCharacter_eq_expLinearSeries (constantCoeff_coord_map TM) hSp0 hX₁_p hχ0 hχp]
  exact norm_factorial_mul_coeff_eq_of_character hγ (coeff_expLinearSeries _ l₂)

end FormalCharacter

/-! ## §2. Direct 5-copy engine constructors from `HasCubicalFrameAt` + T8 -/

section CubicalEngines

variable {kBase : Type} [Field kBase] [NumberField kBase] [NumberField.IsTotallyReal kBase]
variable {P : New.Parameters kBase}

/-- **Direct Bad-Support Constructor from `HasCubicalFrameAt` + Formal Character (`p ∈ S_bad`,
incl. `p = 2`, `p ∣ P.q₀`, `p = P.d` with fractional `[0, 1]` exit weights `w`):**
discharges `DirectBadSupportData D TM l p h_exit` directly from `HasCubicalFrameAt TM p` and an
integral formal character `χ` whose linear pairing with `TM.X` has norm
`p ^ (-∑' n, w τ n * p⁻ⁿ)`. -/
theorem DirectBadSupportData.of_cubicalFrame_formalCharacter {D : New.Data P}
    (TM : ERH.ThetaModel P D.towerExp) {l : D.Φ → ℕ} {p : ℕ} [Fact p.Prime] [New.PadicPlace p]
    {h_exit : ℝ}
    (hU0 : ‖(New.ιₚ (TM.K.val (MvPowerSeries.constantCoeff TM.U)) : ℂ_[p])‖ = 1)
    (H : HasCubicalFrameAt TM p)
    {w : D.Φ → ℕ → ℝ} (hw0 : ∀ τ, w τ 0 = 0) (hw_nn : ∀ τ n, 0 ≤ w τ n)
    (hw_le : ∀ τ n, w τ n ≤ 1) (pr : ℕ → D.Φ → D.Φ)
    (h_no_hh : ∀ τ ∈ D.bPlaces, ∀ n, w τ n ≠ 0 → pr n τ ∉ D.bPlaces)
    (h_exit_le :
      (∑ τ : D.Φ, ∑' n : ℕ, w τ n *
        ((D.weight τ : ℝ) / (p : ℝ) ^ n - (D.weight (pr n τ) : ℝ))⁺) ≤ h_exit)
    {Sp : D.Φ → MvPowerSeries D.Φ (New.valRingCp p)}
    (hSp0 : ∀ z, MvPowerSeries.constantCoeff (Sp z) = 0)
    (hX₁_p : ∀ z : D.Φ,
      ((Sp z).map (algebraMap (New.valRingCp p) ℂ_[p])).subst
          (fun τ ↦ (TM.X τ).map (New.ιₚ.comp TM.K.val.toRingHom)) =
        ((TM.X z).map (New.ιₚ.comp TM.K.val.toRingHom)).rescale (fun _ ↦ (p : ℂ_[p])))
    {χ : MvPowerSeries D.Φ (New.valRingCp p)}
    (hχ0 : MvPowerSeries.constantCoeff χ = 1) (hχp : χ.subst Sp = χ ^ p)
    (hγ : ∀ τ : D.Φ,
      ‖∑ z : D.Φ, MvPowerSeries.coeff (Finsupp.single z 1)
          (χ.map (algebraMap (New.valRingCp p) ℂ_[p])) *
          MvPowerSeries.coeff (Finsupp.single τ 1)
            ((TM.X z).map (New.ιₚ.comp TM.K.val.toRingHom))‖ =
        (p : ℝ) ^ (-(∑' n : ℕ, w τ n * ((p : ℝ)⁻¹) ^ n))) :
    DirectBadSupportData D TM l p h_exit := by
  obtain ⟨Ψ₂, b, hΨ₂, hb, hnorm⟩ :=
    exists_fiveCopy_of_formalCharacter TM hU0 H hSp0 hX₁_p hχ0 hχp hγ
  exact ⟨hU0, w, pr, Ψ₂, b, hw0, hw_nn, hw_le, h_no_hh, hΨ₂, hb,
    (hnorm (Finsupp.equivFunOnFinite.symm l)).ge, h_exit_le⟩

/-- **Direct Small-Prime Constructor from `HasCubicalFrameAt` + Poincaré Derivative + Formal Character
(`3 ≤ p ≤ D.k`, `p ∉ insert P.d P.q₀.primeFactors`):**
discharges ALL fields of `DirectSmallPrimeData D TM l p` from:
1. `HasCubicalFrameAt TM p` (`FiveCopyFromCube.lean`),
2. integral scaled log-derivatives `N j` of `TM.U` whose masked `evalYZero` has least-degree unit
   `Z_τ ^ (p ^ e_τ)` on near-pair starts `τ ∈ Φ₀` (`PoincareDerivative.lean` + `Tate.LieVariableBridge`),
3. an integral formal character `(Sp, χ)` whose linear pairing with `TM.X` attains the exit rate
   `p ^ (-∑' n, indicator (frobExitSet τ) p⁻ⁿ)` (`Tate.CpCharacterValuation`). -/
theorem DirectSmallPrimeData.of_cubicalFrame_poincare_and_formalCharacter {D : New.Data P}
    (TM : ERH.ThetaModel P D.towerExp) {l : D.Φ → ℕ} {p : ℕ} [Fact p.Prime] [New.PadicPlace p]
    (hU0 : ‖(New.ιₚ (TM.K.val (MvPowerSeries.constantCoeff TM.U)) : ℂ_[p])‖ = 1)
    (H : HasCubicalFrameAt TM p)
    {t : D.Φ → ℂ_[p]} {ρ : D.Φ → ℝ} (ht : ∀ i, ‖t i‖ = (p : ℝ) ^ (-ρ i))
    {κ₀ : ℂ_[p]} (hκ : ‖κ₀‖ = (p : ℝ) ^ (1 - 1 / ((p : ℝ) - 1)))
    (hGρ : ∀ τ : D.Φ,
      (∑' n : ℕ, (P.frobExitSet D.towerExp p τ).indicator (fun n ↦ ((p : ℝ)⁻¹) ^ n) n) =
        1 / ((p : ℝ) - 1) - ρ τ)
    {Lg : D.Φ → MvPowerSeries D.Φ ℂ_[p]}
    (hLg : ∀ j, Lg j * TM.U.map (New.ιₚ.comp TM.K.val.toRingHom) =
      MvPowerSeries.pderiv j (TM.U.map (New.ιₚ.comp TM.K.val.toRingHom)))
    {N : D.Φ → MvPowerSeries D.Φ (New.valRingCp p)}
    (hN : ∀ j, (N j).map (algebraMap (New.valRingCp p) ℂ_[p]) =
      MvPowerSeries.C (κ₀⁻¹ * t j) *
        MvPowerSeries.rescale t (Lg j - MvPowerSeries.C (MvPowerSeries.constantCoeff (Lg j))))
    (hunit :
      let S_ex := P.frobExitSet D.towerExp p
      let Φ₀ : Finset D.Φ := @Finset.filter D.Φ (fun τ ↦ ∃ e, D.IsNearPair p S_ex τ e)
        (Classical.decPred _) Finset.univ
      ∀ τ ∈ Φ₀, IsLeastDegUnitModMax
        (maskDiag Φ₀ (N (P.partner D.towerExp p (D.nearPairExponent p S_ex τ) τ)))
        (Finsupp.single τ (p ^ D.nearPairExponent p S_ex τ)))
    {Sp : D.Φ → MvPowerSeries D.Φ (New.valRingCp p)}
    (hSp0 : ∀ z, MvPowerSeries.constantCoeff (Sp z) = 0)
    (hX₁_p : ∀ z : D.Φ,
      ((Sp z).map (algebraMap (New.valRingCp p) ℂ_[p])).subst
          (fun τ ↦ (TM.X τ).map (New.ιₚ.comp TM.K.val.toRingHom)) =
        ((TM.X z).map (New.ιₚ.comp TM.K.val.toRingHom)).rescale (fun _ ↦ (p : ℂ_[p])))
    {χ : MvPowerSeries D.Φ (New.valRingCp p)}
    (hχ0 : MvPowerSeries.constantCoeff χ = 1) (hχp : χ.subst Sp = χ ^ p)
    (hγ : ∀ τ : D.Φ,
      ‖∑ z : D.Φ, MvPowerSeries.coeff (Finsupp.single z 1)
          (χ.map (algebraMap (New.valRingCp p) ℂ_[p])) *
          MvPowerSeries.coeff (Finsupp.single τ 1)
            ((TM.X z).map (New.ιₚ.comp TM.K.val.toRingHom))‖ =
        (p : ℝ) ^ (-(∑' n : ℕ, (P.frobExitSet D.towerExp p τ).indicator
          (fun n ↦ ((p : ℝ)⁻¹) ^ n) n))) :
    DirectSmallPrimeData D TM l p := by
  obtain ⟨Ψ₁, c₁, c₂, hΨ₁, hc₁, hc₂, hK, -⟩ := exists_fiveCopy_poincare TM hU0 H
  have hU0' : (New.ιₚ (TM.K.val (MvPowerSeries.constantCoeff TM.U)) : ℂ_[p]) ≠ 0 := fun h ↦ by
    rw [h, norm_zero] at hU0; exact zero_ne_one hU0
  have hU : MvPowerSeries.constantCoeff (TM.U.map (New.ιₚ.comp TM.K.val.toRingHom) :
      MvPowerSeries D.Φ ℂ_[p]) ≠ 0 := by
    rw [MvPowerSeries.constantCoeff_map]; exact hU0'
  have hκ0 : κ₀ ≠ 0 := fun h ↦ by
    rw [h, norm_zero] at hκ
    exact (Real.rpow_pos_of_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _).ne hκ
  obtain ⟨A, hP0, hderiv, hA⟩ := exists_derivative_of_poincare hU hK hLg t hκ0 hN
  obtain ⟨Ψ₂, b, hΨ₂, hb, hnorm⟩ :=
    exists_fiveCopy_of_formalCharacter TM hU0 H hSp0 hX₁_p hχ0 hχp hγ
  refine ⟨hU0, Ψ₁, c₁, c₂, t, ρ, κ₀, A, hΨ₁, hc₁, hc₂, ht, hκ, ⟨hP0, hderiv⟩, hGρ,
    fun l₂ ↦ ⟨Ψ₂, b, hΨ₂, hb, (hnorm l₂).ge⟩, ?_⟩
  dsimp only
  intro τ hτ
  rw [hA]
  exact hunit τ hτ

/-- **Direct Large-Prime Constructor from `HasCubicalFrameAt` + `firstExit_of_cubicalFrame` +
Formal Character (`p > D.k`, `p ∉ insert P.d P.q₀.primeFactors`):**
consumes `FirstExitFromPoincare.firstExit_of_cubicalFrame` directly on the first-exit branch and
`exists_fiveCopy_of_formalCharacter` directly on the no-first-exit branch! -/
theorem DirectLargePrimeData.of_cubicalFrame_formalCharacter {D : New.Data P}
    (TM : ERH.ThetaModel P D.towerExp) {l : D.Φ → ℕ} {p : ℕ} [Fact p.Prime] [New.PadicPlace p]
    (hcop : p.Coprime (P.q₁ D.towerExp)) (hp_d : p ≠ P.d)
    (hU0 : ‖(New.ιₚ (TM.K.val (MvPowerSeries.constantCoeff TM.U)) : ℂ_[p])‖ = 1)
    (hX_int : ∀ τ τ' : D.Φ, ‖MvPowerSeries.coeff (Finsupp.single τ' 1)
      ((TM.X τ).map (New.ιₚ.comp TM.K.val.toRingHom))‖ ≤ 1)
    (hX_det : ‖(Matrix.of fun τ τ' : D.Φ ↦ MvPowerSeries.coeff (Finsupp.single τ' 1)
      ((TM.X τ).map (New.ιₚ.comp TM.K.val.toRingHom))).det‖ = 1)
    (h_no1 : p ≤ 2 * D.natB → (∀ τ ∈ D.bPlaces, 1 ∉ P.frobExitSet D.towerExp p τ) →
      HasCubicalFrameAt TM p ∧
      ∃ (Sp : D.Φ → MvPowerSeries D.Φ (New.valRingCp p))
        (χ : MvPowerSeries D.Φ (New.valRingCp p)),
        (∀ z, MvPowerSeries.constantCoeff (Sp z) = 0) ∧
        (∀ z : D.Φ,
          ((Sp z).map (algebraMap (New.valRingCp p) ℂ_[p])).subst
              (fun τ ↦ (TM.X τ).map (New.ιₚ.comp TM.K.val.toRingHom)) =
            ((TM.X z).map (New.ιₚ.comp TM.K.val.toRingHom)).rescale (fun _ ↦ (p : ℂ_[p]))) ∧
        MvPowerSeries.constantCoeff χ = 1 ∧ χ.subst Sp = χ ^ p ∧
        ∀ τ : D.Φ,
          ‖∑ z : D.Φ, MvPowerSeries.coeff (Finsupp.single z 1)
              (χ.map (algebraMap (New.valRingCp p) ℂ_[p])) *
              MvPowerSeries.coeff (Finsupp.single τ 1)
                ((TM.X z).map (New.ιₚ.comp TM.K.val.toRingHom))‖ =
            (p : ℝ) ^ (-(∑' n : ℕ, (P.frobExitSet D.towerExp p τ).indicator
              (fun n ↦ ((p : ℝ)⁻¹) ^ n) n)))
    (h_1 : p ≤ 2 * D.natB → (∀ τ ∈ D.bPlaces, 1 ∈ P.frobExitSet D.towerExp p τ) →
      HasCubicalFrameAt TM p ∧
      ∃ (t : D.Φ → ℂ_[p]) (ρ : D.Φ → ℝ) (κ₀ : ℂ_[p])
        (Lg : D.Φ → MvPowerSeries D.Φ ℂ_[p])
        (N : D.Φ → MvPowerSeries D.Φ (New.valRingCp p)),
        (∀ i, ‖t i‖ = (p : ℝ) ^ (-ρ i)) ∧ (∀ i, 0 ≤ ρ i) ∧
        ‖κ₀‖ = (p : ℝ) ^ (1 - 1 / ((p : ℝ) - 1)) ∧
        (∀ j, Lg j * TM.U.map (New.ιₚ.comp TM.K.val.toRingHom) =
          MvPowerSeries.pderiv j (TM.U.map (New.ιₚ.comp TM.K.val.toRingHom))) ∧
        (∀ j, (N j).map (algebraMap (New.valRingCp p) ℂ_[p]) =
          MvPowerSeries.C (κ₀⁻¹ * t j) *
            MvPowerSeries.rescale t (Lg j - MvPowerSeries.C (MvPowerSeries.constantCoeff (Lg j)))) ∧
        ∀ τ ∈ D.bPlaces,
          IsLeastDegUnitModMax (N (P.partner D.towerExp p 1 τ)) (Finsupp.single τ p)) :
    DirectLargePrimeData D TM l p := by
  refine ⟨hcop, hp_d, hU0, hX_int, hX_det, fun hle hno ↦ ?_, fun hle h1 ↦ ?_⟩
  · obtain ⟨H, Sp, χ, hSp0, hX₁_p, hχ0, hχp, hγ⟩ := h_no1 hle hno
    obtain ⟨Ψ₂, b, hΨ₂, hb, hnorm⟩ :=
      exists_fiveCopy_of_formalCharacter TM hU0 H hSp0 hX₁_p hχ0 hχp hγ
    exact ⟨Ψ₂, b, hΨ₂, hb, (hnorm (Finsupp.equivFunOnFinite.symm l)).ge⟩
  · obtain ⟨H, t, ρ, κ₀, Lg, N, ht, hρ, hκ, hLg, hN, hunit⟩ := h_1 hle h1
    exact firstExit_of_cubicalFrame TM hU0 H ht hρ hκ hLg hN hunit

/-- **Zero-coupling small-prime constructor from `HasCubicalFrameAt` + Formal Character** (e.g.
every completely split small prime `3 ≤ p ≤ D.k`): discharges ALL Poincaré coupling fields
unconditionally via `DirectSmallPrimeData.of_noNearPairs` + `exists_fiveCopy_of_formalCharacter`. -/
theorem DirectSmallPrimeData.of_cubicalFrame_noNearPairs_formalCharacter {D : New.Data P}
    (TM : ERH.ThetaModel P D.towerExp) {l : D.Φ → ℕ} {p : ℕ} [Fact p.Prime] [New.PadicPlace p]
    (hcop : p.Coprime (P.q₁ D.towerExp)) (hp_d : p ≠ P.d)
    (hU0 : ‖(New.ιₚ (TM.K.val (MvPowerSeries.constantCoeff TM.U)) : ℂ_[p])‖ = 1)
    (h_no_np : ∀ τ e', ¬D.IsNearPair p (P.frobExitSet D.towerExp p) τ e')
    (H : HasCubicalFrameAt TM p)
    {Sp : D.Φ → MvPowerSeries D.Φ (New.valRingCp p)}
    (hSp0 : ∀ z, MvPowerSeries.constantCoeff (Sp z) = 0)
    (hX₁_p : ∀ z : D.Φ,
      ((Sp z).map (algebraMap (New.valRingCp p) ℂ_[p])).subst
          (fun τ ↦ (TM.X τ).map (New.ιₚ.comp TM.K.val.toRingHom)) =
        ((TM.X z).map (New.ιₚ.comp TM.K.val.toRingHom)).rescale (fun _ ↦ (p : ℂ_[p])))
    {χ : MvPowerSeries D.Φ (New.valRingCp p)}
    (hχ0 : MvPowerSeries.constantCoeff χ = 1) (hχp : χ.subst Sp = χ ^ p)
    (hγ : ∀ τ : D.Φ,
      ‖∑ z : D.Φ, MvPowerSeries.coeff (Finsupp.single z 1)
          (χ.map (algebraMap (New.valRingCp p) ℂ_[p])) *
          MvPowerSeries.coeff (Finsupp.single τ 1)
            ((TM.X z).map (New.ιₚ.comp TM.K.val.toRingHom))‖ =
        (p : ℝ) ^ (-(∑' n : ℕ, (P.frobExitSet D.towerExp p τ).indicator
          (fun n ↦ ((p : ℝ)⁻¹) ^ n) n))) :
    DirectSmallPrimeData D TM l p := by
  obtain ⟨Ψ₂, b, hΨ₂, hb, hnorm⟩ :=
    exists_fiveCopy_of_formalCharacter TM hU0 H hSp0 hX₁_p hχ0 hχp hγ
  exact DirectSmallPrimeData.of_noNearPairs hcop hp_d hU0 h_no_np
    fun l₂ ↦ ⟨Ψ₂, b, hΨ₂, hb, (hnorm l₂).ge⟩

/-- **Auxiliary-prime (`p = P.d`) constructor from `HasCubicalFrameAt` + Formal Character:**
discharges `pr := P.partner D.towerExp P.d`, fractional exit weights `w := P.frobPatternWeight`
(`= 1/2` at ramified `p = P.d`), `h_no_hh`, AND exact exit-sum equality `h_exit_le`
unconditionally via `DirectBadSupportData.of_auxPrimeCartier` + `exists_fiveCopy_of_integral` +
`subst_formalCharacter_eq_expLinearSeries`! -/
theorem DirectBadSupportData.of_cubicalFrame_auxPrimeCartier_formalCharacter {D : New.Data P}
    (TM : ERH.ThetaModel P D.towerExp) {l : D.Φ → ℕ}
    [New.PadicPlace P.d] (iso : ℂ ≃+* PadicAlgCl P.d)
    (hι : (New.ιₚ : ℂ →+* ℂ_[P.d]) = New.complexToCp iso)
    (hU0 : ‖(New.ιₚ (TM.K.val (MvPowerSeries.constantCoeff TM.U)) : ℂ_[P.d])‖ = 1)
    (H : HasCubicalFrameAt TM P.d)
    {Sp : D.Φ → MvPowerSeries D.Φ (New.valRingCp P.d)}
    (hSp0 : ∀ z, MvPowerSeries.constantCoeff (Sp z) = 0)
    (hX₁_p : ∀ z : D.Φ,
      ((Sp z).map (algebraMap (New.valRingCp P.d) ℂ_[P.d])).subst
          (fun τ ↦ (TM.X τ).map (New.ιₚ.comp TM.K.val.toRingHom)) =
        ((TM.X z).map (New.ιₚ.comp TM.K.val.toRingHom)).rescale (fun _ ↦ (P.d : ℂ_[P.d])))
    {χ : MvPowerSeries D.Φ (New.valRingCp P.d)}
    (hχ0 : MvPowerSeries.constantCoeff χ = 1) (hχp : χ.subst Sp = χ ^ P.d)
    (ha : ∀ τ : D.Φ,
      ‖∑ z : D.Φ, MvPowerSeries.coeff (Finsupp.single z 1)
          (χ.map (algebraMap (New.valRingCp P.d) ℂ_[P.d])) *
          MvPowerSeries.coeff (Finsupp.single τ 1)
            ((TM.X z).map (New.ιₚ.comp TM.K.val.toRingHom))‖ =
        (P.d : ℝ) ^ (-(1 / ((P.d : ℝ) - 1) - (ERH.AuxPrimeMarked.numer P D.towerExp τ : ℝ) /
          ERH.AuxPrimeMarked.denom P D.towerExp))) :
    let ι : New.PrimePadicIso := ⟨⟨P.d, P.d_prime⟩, iso⟩
    DirectBadSupportData D TM l P.d
      (D.exitSum P.exitFraction (ι.placeBelow (New.galoisClosureC P.F))) := by
  have : Fact P.d.Prime := ⟨P.d_prime⟩
  obtain ⟨Ψ₂, b, hΨ₂, hb, hdiag⟩ := exists_fiveCopy_of_integral TM hU0 H χ
  refine DirectBadSupportData.of_auxPrimeCartier iso hι hU0 hΨ₂ hb ha ?_
  rw [hdiag, subst_formalCharacter_eq_expLinearSeries (constantCoeff_coord_map TM) hSp0 hX₁_p hχ0 hχp]
  exact coeff_expLinearSeries _ (Finsupp.equivFunOnFinite.symm l)

/-- **Unified 3-Regime T8 Cubical-Frame → `AllDataH1LocalFormalModuleBound TM` Assembly:**
assembles `DirectBadSupportData.of_cubicalFrame_formalCharacter`,
`DirectSmallPrimeData.of_cubicalFrame_poincare_and_formalCharacter`, and
`DirectLargePrimeData.of_cubicalFrame` directly into `AllDataH1LocalFormalModuleBound TM` (via
`allDataH1LocalFormalModuleBound_of_fiveCopyEngines`), feeding directly into
`ERH.lowerWitness_of_thetaModel_geometricSuppliers` (`New.Reduction.EndpointInputs`) with ZERO
cyclic charts, ZERO `C/END-27`, and ZERO level primes! -/
theorem allDataH1LocalFormalModuleBound_of_cubicalFrame_tate
    (TM : ∀ s : ℕ, ERH.ThetaModel P s)
    (h_all : ∀ (D : New.Data P) (l : D.Φ → ℕ),
      (∀ τ : D.Φ, (D.weight τ : ℝ) ≤ l τ ∧ l τ ≤ (D.weight τ : ℝ) + D.x ^ 42) →
      (∀ ι : New.PrimePadicIso,
        (ι.prime : ℕ) ≠ D.levelPrime 0 → (ι.prime : ℕ) ≠ D.levelPrime 1 →
        (ι.prime : ℕ) ∈ insert P.d P.q₀.primeFactors →
        letI : New.PadicPlace ι.prime := ⟨New.complexToCp ι.iso⟩
        ‖(New.ιₚ ((TM D.towerExp).K.val (MvPowerSeries.constantCoeff (TM D.towerExp).U)) : ℂ_[ι.prime])‖ = 1 ∧
        HasCubicalFrameAt (TM D.towerExp) ι.prime ∧
        ∃ (w : D.Φ → ℕ → ℝ) (pr : ℕ → D.Φ → D.Φ)
          (Sp : D.Φ → MvPowerSeries D.Φ (New.valRingCp ι.prime))
          (χ : MvPowerSeries D.Φ (New.valRingCp ι.prime)),
          (∀ τ, w τ 0 = 0) ∧ (∀ τ n, 0 ≤ w τ n) ∧ (∀ τ n, w τ n ≤ 1) ∧
          (∀ τ ∈ D.bPlaces, ∀ n, w τ n ≠ 0 → pr n τ ∉ D.bPlaces) ∧
          (∑ τ : D.Φ, ∑' n : ℕ, w τ n *
            ((D.weight τ : ℝ) / ((ι.prime : ℕ) : ℝ) ^ n - (D.weight (pr n τ) : ℝ))⁺) ≤
            D.exitSum P.exitFraction (ι.placeBelow (New.galoisClosureC P.F)) ∧
          (∀ z, MvPowerSeries.constantCoeff (Sp z) = 0) ∧
          (∀ z : D.Φ,
            ((Sp z).map (algebraMap (New.valRingCp ι.prime) ℂ_[ι.prime])).subst
                (fun τ ↦ ((TM D.towerExp).X τ).map (New.ιₚ.comp (TM D.towerExp).K.val.toRingHom)) =
              (((TM D.towerExp).X z).map (New.ιₚ.comp (TM D.towerExp).K.val.toRingHom)).rescale
                (fun _ ↦ ((ι.prime : ℕ) : ℂ_[ι.prime]))) ∧
          MvPowerSeries.constantCoeff χ = 1 ∧ χ.subst Sp = χ ^ (ι.prime : ℕ) ∧
          ∀ τ : D.Φ,
            ‖∑ z : D.Φ, MvPowerSeries.coeff (Finsupp.single z 1)
                (χ.map (algebraMap (New.valRingCp ι.prime) ℂ_[ι.prime])) *
                MvPowerSeries.coeff (Finsupp.single τ 1)
                  (((TM D.towerExp).X z).map (New.ιₚ.comp (TM D.towerExp).K.val.toRingHom))‖ =
              ((ι.prime : ℕ) : ℝ) ^ (-(∑' n : ℕ, w τ n * (((ι.prime : ℕ) : ℝ)⁻¹) ^ n))) ∧
      (∀ ι : New.PrimePadicIso,
        (ι.prime : ℕ) ≠ D.levelPrime 0 → (ι.prime : ℕ) ≠ D.levelPrime 1 →
        (ι.prime : ℕ) ∉ insert P.d P.q₀.primeFactors → (ι.prime : ℕ) ≤ D.k →
        letI : New.PadicPlace ι.prime := ⟨New.complexToCp ι.iso⟩
        ‖(New.ιₚ ((TM D.towerExp).K.val (MvPowerSeries.constantCoeff (TM D.towerExp).U)) : ℂ_[ι.prime])‖ = 1 ∧
        HasCubicalFrameAt (TM D.towerExp) ι.prime ∧
        ∃ (t : D.Φ → ℂ_[ι.prime]) (ρ : D.Φ → ℝ) (κ₀ : ℂ_[ι.prime])
          (Lg : D.Φ → MvPowerSeries D.Φ ℂ_[ι.prime])
          (N : D.Φ → MvPowerSeries D.Φ (New.valRingCp ι.prime))
          (Sp : D.Φ → MvPowerSeries D.Φ (New.valRingCp ι.prime))
          (χ : MvPowerSeries D.Φ (New.valRingCp ι.prime)),
          (∀ i, ‖t i‖ = ((ι.prime : ℕ) : ℝ) ^ (-ρ i)) ∧
          ‖κ₀‖ = ((ι.prime : ℕ) : ℝ) ^ (1 - 1 / (((ι.prime : ℕ) : ℝ) - 1)) ∧
          (∀ τ : D.Φ,
            (∑' n : ℕ, (P.frobExitSet D.towerExp ι.prime τ).indicator
              (fun n ↦ (((ι.prime : ℕ) : ℝ)⁻¹) ^ n) n) =
              1 / (((ι.prime : ℕ) : ℝ) - 1) - ρ τ) ∧
          (∀ j, Lg j * (TM D.towerExp).U.map (New.ιₚ.comp (TM D.towerExp).K.val.toRingHom) =
            MvPowerSeries.pderiv j ((TM D.towerExp).U.map (New.ιₚ.comp (TM D.towerExp).K.val.toRingHom))) ∧
          (∀ j, (N j).map (algebraMap (New.valRingCp ι.prime) ℂ_[ι.prime]) =
            MvPowerSeries.C (κ₀⁻¹ * t j) *
              MvPowerSeries.rescale t (Lg j - MvPowerSeries.C (MvPowerSeries.constantCoeff (Lg j)))) ∧
          (let S_ex := P.frobExitSet D.towerExp ι.prime;
            let Φ₀ : Finset D.Φ := @Finset.filter D.Φ (fun τ ↦ ∃ e, D.IsNearPair ι.prime S_ex τ e)
              (Classical.decPred _) Finset.univ;
            ∀ τ ∈ Φ₀, IsLeastDegUnitModMax
              (maskDiag Φ₀ (N (P.partner D.towerExp ι.prime (D.nearPairExponent ι.prime S_ex τ) τ)))
              (Finsupp.single τ ((ι.prime : ℕ) ^ D.nearPairExponent ι.prime S_ex τ))) ∧
          (∀ z, MvPowerSeries.constantCoeff (Sp z) = 0) ∧
          (∀ z : D.Φ,
            ((Sp z).map (algebraMap (New.valRingCp ι.prime) ℂ_[ι.prime])).subst
                (fun τ ↦ ((TM D.towerExp).X τ).map (New.ιₚ.comp (TM D.towerExp).K.val.toRingHom)) =
              (((TM D.towerExp).X z).map (New.ιₚ.comp (TM D.towerExp).K.val.toRingHom)).rescale
                (fun _ ↦ ((ι.prime : ℕ) : ℂ_[ι.prime]))) ∧
          MvPowerSeries.constantCoeff χ = 1 ∧ χ.subst Sp = χ ^ (ι.prime : ℕ) ∧
          ∀ τ : D.Φ,
            ‖∑ z : D.Φ, MvPowerSeries.coeff (Finsupp.single z 1)
                (χ.map (algebraMap (New.valRingCp ι.prime) ℂ_[ι.prime])) *
                MvPowerSeries.coeff (Finsupp.single τ 1)
                  (((TM D.towerExp).X z).map (New.ιₚ.comp (TM D.towerExp).K.val.toRingHom))‖ =
              ((ι.prime : ℕ) : ℝ) ^ (-(∑' n : ℕ, (P.frobExitSet D.towerExp ι.prime τ).indicator
                (fun n ↦ (((ι.prime : ℕ) : ℝ)⁻¹) ^ n) n))) ∧
      (∀ ι : New.PrimePadicIso,
        (ι.prime : ℕ) ≠ D.levelPrime 0 → (ι.prime : ℕ) ≠ D.levelPrime 1 →
        (ι.prime : ℕ) ∉ insert P.d P.q₀.primeFactors → D.k < (ι.prime : ℕ) →
        letI : New.PadicPlace ι.prime := ⟨New.complexToCp ι.iso⟩
        ‖(New.ιₚ ((TM D.towerExp).K.val (MvPowerSeries.constantCoeff (TM D.towerExp).U)) : ℂ_[ι.prime])‖ = 1 ∧
        (∀ τ τ' : D.Φ, ‖MvPowerSeries.coeff (Finsupp.single τ' 1)
          (((TM D.towerExp).X τ).map (New.ιₚ.comp (TM D.towerExp).K.val.toRingHom))‖ ≤ 1) ∧
        ‖(Matrix.of fun τ τ' : D.Φ ↦ MvPowerSeries.coeff (Finsupp.single τ' 1)
          (((TM D.towerExp).X τ).map (New.ιₚ.comp (TM D.towerExp).K.val.toRingHom))).det‖ = 1 ∧
        ((ι.prime : ℕ) ≤ 2 * D.natB →
          (∀ τ ∈ D.bPlaces, 1 ∉ P.frobExitSet D.towerExp ι.prime τ) →
          HasCubicalFrameAt (TM D.towerExp) ι.prime ∧
          ∃ (Sp : D.Φ → MvPowerSeries D.Φ (New.valRingCp ι.prime))
            (χ : MvPowerSeries D.Φ (New.valRingCp ι.prime)),
            (∀ z, MvPowerSeries.constantCoeff (Sp z) = 0) ∧
            (∀ z : D.Φ,
              ((Sp z).map (algebraMap (New.valRingCp ι.prime) ℂ_[ι.prime])).subst
                  (fun τ ↦ ((TM D.towerExp).X τ).map (New.ιₚ.comp (TM D.towerExp).K.val.toRingHom)) =
                (((TM D.towerExp).X z).map (New.ιₚ.comp (TM D.towerExp).K.val.toRingHom)).rescale
                  (fun _ ↦ ((ι.prime : ℕ) : ℂ_[ι.prime]))) ∧
            MvPowerSeries.constantCoeff χ = 1 ∧ χ.subst Sp = χ ^ (ι.prime : ℕ) ∧
            ∀ τ : D.Φ,
              ‖∑ z : D.Φ, MvPowerSeries.coeff (Finsupp.single z 1)
                  (χ.map (algebraMap (New.valRingCp ι.prime) ℂ_[ι.prime])) *
                  MvPowerSeries.coeff (Finsupp.single τ 1)
                    (((TM D.towerExp).X z).map (New.ιₚ.comp (TM D.towerExp).K.val.toRingHom))‖ =
                ((ι.prime : ℕ) : ℝ) ^ (-(∑' n : ℕ, (P.frobExitSet D.towerExp ι.prime τ).indicator
                  (fun n ↦ (((ι.prime : ℕ) : ℝ)⁻¹) ^ n) n))) ∧
        ((ι.prime : ℕ) ≤ 2 * D.natB →
          (∀ τ ∈ D.bPlaces, 1 ∈ P.frobExitSet D.towerExp ι.prime τ) →
          HasCubicalFrameAt (TM D.towerExp) ι.prime ∧
          ∃ (t : D.Φ → ℂ_[ι.prime]) (ρ : D.Φ → ℝ) (κ₀ : ℂ_[ι.prime])
            (Lg : D.Φ → MvPowerSeries D.Φ ℂ_[ι.prime])
            (N : D.Φ → MvPowerSeries D.Φ (New.valRingCp ι.prime)),
            (∀ i, ‖t i‖ = ((ι.prime : ℕ) : ℝ) ^ (-ρ i)) ∧ (∀ i, 0 ≤ ρ i) ∧
            ‖κ₀‖ = ((ι.prime : ℕ) : ℝ) ^ (1 - 1 / (((ι.prime : ℕ) : ℝ) - 1)) ∧
            (∀ j, Lg j * (TM D.towerExp).U.map (New.ιₚ.comp (TM D.towerExp).K.val.toRingHom) =
              MvPowerSeries.pderiv j ((TM D.towerExp).U.map (New.ιₚ.comp (TM D.towerExp).K.val.toRingHom))) ∧
            (∀ j, (N j).map (algebraMap (New.valRingCp ι.prime) ℂ_[ι.prime]) =
              MvPowerSeries.C (κ₀⁻¹ * t j) *
                MvPowerSeries.rescale t (Lg j - MvPowerSeries.C (MvPowerSeries.constantCoeff (Lg j)))) ∧
            ∀ τ ∈ D.bPlaces,
              IsLeastDegUnitModMax (N (P.partner D.towerExp ι.prime 1 τ))
                (Finsupp.single τ (ι.prime : ℕ))))) :
    AllDataH1LocalFormalModuleBound TM := by
  refine allDataH1LocalFormalModuleBound_of_fiveCopyEngines TM fun D l hl ↦ ?_
  obtain ⟨h_bad, h_small, h_large⟩ := h_all D l hl
  refine ⟨fun ι h0 h1 hpS ↦ ?_, fun ι h0 h1 hp_notS hpk ↦ ?_, fun ι h0 h1 hp_notS hkp ↦ ?_⟩
  · let : New.PadicPlace ι.prime := ⟨New.complexToCp ι.iso⟩
    obtain ⟨hU0, H, w, pr, Sp, χ, hw0, hw_nn, hw_le, h_no_hh, h_exit_le,
      hSp0, hX₁_p, hχ0, hχp, hγ⟩ := h_bad ι h0 h1 hpS
    exact DirectBadSupportData.of_cubicalFrame_formalCharacter (TM D.towerExp)
      hU0 H hw0 hw_nn hw_le pr h_no_hh h_exit_le hSp0 hX₁_p hχ0 hχp hγ
  · let : New.PadicPlace ι.prime := ⟨New.complexToCp ι.iso⟩
    obtain ⟨hU0, H, t, ρ, κ₀, Lg, N, Sp, χ, ht, hκ, hGρ, hLg, hN, hunit,
      hSp0, hX₁_p, hχ0, hχp, hγ⟩ := h_small ι h0 h1 hp_notS hpk
    exact DirectSmallPrimeData.of_cubicalFrame_poincare_and_formalCharacter (TM D.towerExp)
      hU0 H ht hκ hGρ hLg hN hunit hSp0 hX₁_p hχ0 hχp hγ
  · let : New.PadicPlace ι.prime := ⟨New.complexToCp ι.iso⟩
    have hp_not_q0 : (ι.prime : ℕ) ∉ P.q₀.primeFactors := fun hm ↦ hp_notS (Finset.mem_insert_of_mem hm)
    have hp_ne_d : (ι.prime : ℕ) ≠ P.d := fun heq ↦ hp_notS (heq ▸ Finset.mem_insert_self _ _)
    have hcop : (ι.prime : ℕ).Coprime (P.q₁ D.towerExp) :=
      P.coprime_q₁_of_notMem_q₀_primeFactors ι.prime.prop hp_not_q0
    obtain ⟨hU0, hX_int, hX_det, h_no1, h_1⟩ := h_large ι h0 h1 hp_notS hkp
    exact DirectLargePrimeData.of_cubicalFrame_formalCharacter (TM D.towerExp) hcop hp_ne_d
      hU0 hX_int hX_det h_no1 h_1

end CubicalEngines

/-! ## §3. Direct proof-term bridges from `Lib.GroupScheme.Tate.{LieVariableBridge,CpCharacterValuation}` -/

section TateBridges

/-- **Norm-bounds → integral `IsLeastDegUnitModMax`:** converts the 3-part norm conclusion of
`Tate.LieVariableBridge.isLeastDegUnit_all_variables` directly into an integral series
`N : MvPowerSeries Φ (valRingCp p)` satisfying `IsLeastDegUnitModMax N α`. -/
theorem exists_integral_and_isLeastDegUnitModMax_of_norm_bounds
    {Φ : Type} [Fintype Φ] {p : ℕ} [Fact p.Prime] {F : MvPowerSeries Φ ℂ_[p]} {α : Φ →₀ ℕ}
    (hint : ∀ a : Φ →₀ ℕ, ‖MvPowerSeries.coeff a F‖ ≤ 1)
    (hunit : ‖MvPowerSeries.coeff α F‖ = 1)
    (hstrict : ∀ β : Φ →₀ ℕ, β.degree ≤ α.degree → β ≠ α → ‖MvPowerSeries.coeff β F‖ < 1) :
    ∃ N : MvPowerSeries Φ (New.valRingCp p),
      N.map (algebraMap (New.valRingCp p) ℂ_[p]) = F ∧ IsLeastDegUnitModMax N α := by
  let N : MvPowerSeries Φ (New.valRingCp p) := fun a ↦ ⟨MvPowerSeries.coeff a F, hint a⟩
  refine ⟨N, ?_, hunit, hstrict⟩
  ext a
  rw [MvPowerSeries.coeff_map]
  rfl

/-- **Masking preserves `IsLeastDegUnitModMax` on any subset `S₀` containing `α.support`:**
bridges the full-variable `IsLeastDegUnitModMax N (single τ (p^e))` from
`Tate.LieVariableBridge.isLeastDegUnit_all_variables` directly into the masked hypothesis
`IsLeastDegUnitModMax (maskDiag Φ₀ N) (single τ (p^e))` of `DirectSmallPrimeData`. -/
theorem IsLeastDegUnitModMax.maskDiag_of_support_subset
    {Φ : Type} [Fintype Φ] [DecidableEq Φ] {p : ℕ} [Fact p.Prime]
    {N : MvPowerSeries Φ (New.valRingCp p)} {α : Φ →₀ ℕ} {S₀ : Finset Φ}
    (hN : IsLeastDegUnitModMax N α) (hsupp : α.support ⊆ S₀) :
    IsLeastDegUnitModMax (maskDiag S₀ N) α := by
  have hcoeff_mask (β : Φ →₀ ℕ) :
      MvPowerSeries.coeff β (maskDiag S₀ N) = if β.support ⊆ S₀ then MvPowerSeries.coeff β N else 0 := by
    rw [maskDiag, MvPowerSeries.coeff_rescale]
    by_cases hsub : β.support ⊆ S₀
    · rw [ite_eq_left hsub]
      have hprod : (β.prod fun i n ↦ (if i ∈ S₀ then (1 : New.valRingCp p) else 0) ^ n) = 1 := by
        rw [Finsupp.prod]
        refine Finset.prod_eq_one fun i hi ↦ ?_
        rw [ite_eq_left (hsub hi), one_pow]
      rw [hprod, one_mul]
    · rw [ite_eq_right hsub]
      have hex : ∃ i ∈ β.support, i ∉ S₀ := by
        by_contra h; push Not at h; exact hsub fun i hi ↦ h i hi
      obtain ⟨i, hi, hi_not⟩ := hex
      have hprod : (β.prod fun j n ↦ (if j ∈ S₀ then (1 : New.valRingCp p) else 0) ^ n) = 0 := by
        rw [Finsupp.prod]
        refine Finset.prod_eq_zero hi ?_
        rw [ite_eq_right hi_not, zero_pow (Finsupp.mem_support_iff.1 hi)]
      rw [hprod, zero_mul]
  refine ⟨?_, fun β hdeg hne ↦ ?_⟩
  · rw [hcoeff_mask α, ite_eq_left hsupp]
    exact hN.1
  · rw [hcoeff_mask β]
    split_ifs
    · exact hN.2 β hdeg hne
    · simp

/-- **Proof-term consumption of `Tate.LieVariableBridge.isLeastDegUnit_all_variables`:**
directly invokes `Tate.LieVariableBridge.isLeastDegUnit_all_variables` over `K = ℂ_[p]` and packages
its output as an integral series `N : MvPowerSeries ι (New.valRingCp p)` satisfying
`IsLeastDegUnitModMax N (Finsupp.single (emb (Tate.OccupiedRows.top s₀)) (p ^ dd))`, ready for
`FirstExitFromPoincare.firstExit_of_cubicalFrame` and
`DirectSmallPrimeData.of_cubicalFrame_poincare_and_formalCharacter`. -/
theorem exists_integral_and_isLeastDegUnitModMax_of_lieVariableBridge
    {p h : ℕ} [Fact p.Prime] {dbar : ℕ → ℕ}
    {ι τ' : Type} [Fintype ι] [DecidableEq ι] [Finite τ']
    {t : ℕ → ℂ_[p]} {π0 : ℂ_[p]}
    (hlam : ∀ x : _root_.Tate.LeadingCoefficient.Coord h dbar, _root_.Tate.ScaledMulPi.lam t π0 x ≠ 0)
    {Sp Sεy : ι → MvPowerSeries ι ℂ_[p]}
    (hSp0 : ∀ i, MvPowerSeries.constantCoeff (Sp i) = 0)
    (hSεy0 : ∀ i, MvPowerSeries.constantCoeff (Sεy i) = 0)
    {Φc : _root_.Tate.LeadingCoefficient.Coord h dbar ⊕ τ' → MvPowerSeries ι ℂ_[p]}
    {Ψc : ι → MvPowerSeries (_root_.Tate.LeadingCoefficient.Coord h dbar ⊕ τ') ℂ_[p]}
    (hΦ0 : ∀ z, MvPowerSeries.constantCoeff (Φc z) = 0)
    (hΨ0 : ∀ j, MvPowerSeries.constantCoeff (Ψc j) = 0)
    (hΨΦ : ∀ j, (Ψc j).subst Φc = MvPowerSeries.X j)
    {ζy : ℂ_[p]} (hζn : ‖ζy‖ = 1)
    (hE : _root_.Tate.FormalInverse.conj Φc Ψc Sεy =
      _root_.Tate.DiagonalCommutant.diag
        (Sum.elim (fun x : _root_.Tate.LeadingCoefficient.Coord h dbar ↦ ζy ^ p ^ (x.1 : ℕ)) fun _ ↦ 0))
    {Xe : ι → MvPowerSeries ι ℂ_[p]}
    (hXe0 : ∀ i, MvPowerSeries.constantCoeff (Xe i) = 0)
    (hXp : ∀ i, (Sp i).subst Xe = MvPowerSeries.rescale (fun _ : ι ↦ (p : ℂ_[p])) (Xe i))
    {emb : _root_.Tate.LeadingCoefficient.Coord h dbar → ι} (hemb : Function.Injective emb)
    {ev : ι → ℂ_[p]}
    (hev1 : ∀ x, ev (emb x) = ζy ^ p ^ (x.1 : ℕ))
    (hev0 : ∀ i, i ∉ Set.range emb → ev i = 0)
    (hXε : ∀ i, (Sεy i).subst Xe = MvPowerSeries.rescale ev (Xe i))
    {m : _root_.Tate.LeadingCoefficient.Coord h dbar → ℂ_[p]} (hm : ∀ x, ‖m x‖ = 1)
    (hlinM : ∀ x i, MvPowerSeries.coeff (Finsupp.single i 1) ((Φc (Sum.inl x)).subst Xe) =
      if i = emb x then m x else 0)
    {tL : ι → ℂ_[p]} (htlam : ∀ x, ‖tL (emb x)‖ = ‖_root_.Tate.ScaledMulPi.lam t π0 x‖)
    (hXt : ∀ i a, ‖MvPowerSeries.coeff a (MvPowerSeries.rescale tL (Xe i))‖ ≤ 1)
    {hy : MvPowerSeries ι ℂ_[p]} {s₀ : _root_.Tate.OccupiedRows.Occ h dbar} {dd : ℕ}
    (hg : ∀ a, ‖MvPowerSeries.coeff a
      (hy.subst Sεy - MvPowerSeries.C (ζy ^ p ^ (((s₀.1 : ℕ) + dd) % h)) * hy)‖ ≤ 1)
    {cj c' : ℂ_[p]} (hc' : ‖c'‖ = ‖cj * (p : ℂ_[p])‖) (hcjp : ‖cj * (p : ℂ_[p])‖ < 1)
    (hconcl : ∀ Eg : _root_.Tate.LeadingCoefficient.Coord h dbar →
        MvPowerSeries (_root_.Tate.LeadingCoefficient.Coord h dbar) ℂ_[p],
      (∀ x, MvPowerSeries.constantCoeff (Eg x) = 0) →
      (∀ x x', MvPowerSeries.coeff (Finsupp.single x' 1) (Eg x) = if x' = x then 1 else 0) →
      (∀ x, (_root_.Tate.ScaledMulPi.scaled t π0
          (_root_.Tate.DiagonalCommutant.restr (_root_.Tate.FormalInverse.conj Φc Ψc Sp)) x).subst Eg =
        (Eg x).subst (fun x' ↦ MvPowerSeries.C (p : ℂ_[p]) * MvPowerSeries.X x')) →
      (∀ a, ‖MvPowerSeries.coeff a (MvPowerSeries.C (cj * (p : ℂ_[p])) *
        (MvPowerSeries.rescale (_root_.Tate.ScaledMulPi.lam t π0)
          ((hy.subst Ψc).subst _root_.Tate.DiagonalCommutant.slice :
            MvPowerSeries (_root_.Tate.LeadingCoefficient.Coord h dbar) ℂ_[p])).subst Eg)‖ ≤ 1) ∧
      ‖MvPowerSeries.coeff (Finsupp.single (_root_.Tate.OccupiedRows.top s₀) (p ^ dd))
        (MvPowerSeries.C (cj * (p : ℂ_[p])) *
          (MvPowerSeries.rescale (_root_.Tate.ScaledMulPi.lam t π0)
            ((hy.subst Ψc).subst _root_.Tate.DiagonalCommutant.slice :
              MvPowerSeries (_root_.Tate.LeadingCoefficient.Coord h dbar) ℂ_[p])).subst Eg)‖ = 1 ∧
      ∀ β : _root_.Tate.LeadingCoefficient.Coord h dbar →₀ ℕ,
        β.degree ≤ (Finsupp.single (_root_.Tate.OccupiedRows.top s₀) (p ^ dd)).degree →
        β ≠ Finsupp.single (_root_.Tate.OccupiedRows.top s₀) (p ^ dd) →
        ‖MvPowerSeries.coeff β (MvPowerSeries.C (cj * (p : ℂ_[p])) *
          (MvPowerSeries.rescale (_root_.Tate.ScaledMulPi.lam t π0)
            ((hy.subst Ψc).subst _root_.Tate.DiagonalCommutant.slice :
              MvPowerSeries (_root_.Tate.LeadingCoefficient.Coord h dbar) ℂ_[p])).subst Eg)‖ < 1) :
    ∃ N : MvPowerSeries ι (New.valRingCp p),
      N.map (algebraMap (New.valRingCp p) ℂ_[p]) =
        MvPowerSeries.C c' * MvPowerSeries.rescale tL (hy.subst Xe) ∧
      IsLeastDegUnitModMax N (Finsupp.single (emb (_root_.Tate.OccupiedRows.top s₀)) (p ^ dd)) := by
  obtain ⟨hint, hunit, hstrict⟩ :=
    _root_.Tate.LieVariableBridge.isLeastDegUnit_all_variables hlam hSp0 hSεy0 hΦ0 hΨ0 hΨΦ hζn hE
      hXe0 hXp hemb hev1 hev0 hXε hm hlinM htlam hXt hg hc' hcjp hconcl
  exact exists_integral_and_isLeastDegUnitModMax_of_norm_bounds hint hunit hstrict

/-- **Proof-term consumption of `Tate.CpCharacterValuation.norm_dlog_character_of_eigenbasis_Cp`:**
directly invokes `Tate.CpCharacterValuation.norm_dlog_character_of_eigenbasis_Cp` when the column
`k` of the eigenbasis `V` equals the linear part `z ↦ coeff (single τ 1) (X₁ z)` of `TM.X` and
`‖⟨d hgen s, V_{·, k}⟩‖ = 1`, yielding the EXACT norm identity `‖∑ z, coeff (single z 1) (χ.map coe) * coeff (single τ 1) (X₁ z)‖ = p ^ (-(1/(p - 1) - ρ_s))`
consumed by `exists_fiveCopy_of_formalCharacter`! -/
theorem norm_dlog_character_pairing_of_eigenbasis_Cp
    {p h ram : ℕ} [Fact p.Prime] {d : ℕ → ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (hh : 0 < h) (hram : 0 < ram)
    {Sε Sπ Sp : ι → MvPowerSeries ι (New.valRingCp p)}
    (hSε0 : ∀ i, MvPowerSeries.constantCoeff (Sε i) = 0)
    (hSπ0 : ∀ i, MvPowerSeries.constantCoeff (Sπ i) = 0)
    (hSp0 : ∀ i, MvPowerSeries.constantCoeff (Sp i) = 0)
    (hεq : _root_.Tate.CpCharacterValuation.iterR Sε (p ^ h) = Sε)
    (hπε : ∀ i, (Sπ i).subst Sε = (Sε i).subst Sπ)
    (hpε : ∀ i, (Sp i).subst Sε = (Sε i).subst Sp)
    (hpπ : ∀ i, (Sp i).subst Sπ = (Sπ i).subst Sp)
    (hSplin : ∀ i j, MvPowerSeries.coeff (Finsupp.single j 1) (Sp i) =
      if j = i then (p : New.valRingCp p) else 0)
    {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ (p ^ h - 1))
    {hgen : Fin h → MvPowerSeries ι (New.valRingCp p)}
    (hgen0 : ∀ s, MvPowerSeries.constantCoeff (hgen s) = 0)
    (hhom : ∀ s : Fin h,
      (_root_.Tate.CpCharacterValuation.mapFam hgen s).subst (_root_.Tate.CpCharacterValuation.mapFam Sε) =
        MvPowerSeries.C (ζ ^ p ^ (s : ℕ)) * _root_.Tate.CpCharacterValuation.mapFam hgen s)
    {κ : Type*} [Fintype κ] [DecidableEq κ] {V : Matrix ι κ ℂ_[p]} {W : Matrix κ ι ℂ_[p]}
    (hVW : V * W = 1) (hWV : W * V = 1) {lab : κ → Option (Fin h)} {θ : κ → ℂ_[p]}
    (hεV : _root_.Tate.FormalInverse.jac (_root_.Tate.CpCharacterValuation.mapFam Sε) * V =
      V * Matrix.diagonal (_root_.Tate.EigenbasisFacts.eig ζ (fun s : Fin h ↦ p ^ (s : ℕ)) lab))
    (hπV : _root_.Tate.FormalInverse.jac (_root_.Tate.CpCharacterValuation.mapFam Sπ) * V =
      V * Matrix.diagonal θ)
    (hcard : ∀ s : Fin h, (Finset.univ.filter fun k ↦ lab k = some s).card = d s)
    (hθ : ∀ k, lab k ≠ none → ‖θ k‖ = (p : ℝ) ^ (-(1 / (ram : ℝ))))
    {𝒩 : Set (Matrix ι ι ℂ_[p])}
    (hK1 : ∀ ℓ : ι → ℂ_[p], (∀ z, ‖ℓ z‖ ≤ 1) → ∃ c : Fin h → ℂ_[p], (∀ s, ‖c s‖ ≤ 1) ∧
      ∃ (m : ℕ) (n : Fin m → Matrix ι ι ℂ_[p]) (ℓs : Fin m → ι → ℂ_[p]), (∀ j, n j ∈ 𝒩) ∧
        (∀ j z, ‖ℓs j z‖ ≤ 1) ∧
        ℓ = ∑ s, c s • _root_.Tate.ParamsJacobian.grad (_root_.Tate.CpCharacterValuation.mapFam hgen s) +
          ∑ j, Matrix.vecMul (ℓs j) (n j))
    (hK2 : ∀ n ∈ 𝒩, ∀ s : Fin h, ∃ B : Matrix ι ι ℂ_[p], (∀ i j, ‖B i j‖ ≤ 1) ∧
      n * _root_.Tate.CyclicBasis.proj
          (_root_.Tate.FormalInverse.jac (_root_.Tate.CpCharacterValuation.mapFam Sε)) ζ (p ^ h) (p ^ (s : ℕ)) =
        B * _root_.Tate.CyclicBasis.proj
          (_root_.Tate.FormalInverse.jac (_root_.Tate.CpCharacterValuation.mapFam Sε)) ζ (p ^ h) (p ^ (s : ℕ)) *
          _root_.Tate.FormalInverse.jac (_root_.Tate.CpCharacterValuation.mapFam Sπ))
    {χ : MvPowerSeries ι (New.valRingCp p)} (hχ0 : MvPowerSeries.constantCoeff χ = 1)
    (hχp : χ.subst Sp = χ ^ p)
    {ξ : ι → ℂ_[p]} (hξ : ∀ z, ‖ξ z‖ < 1)
    (hξπ : ∀ i, _root_.Tate.Evaluation.eval ξ (_root_.Tate.CpCharacterValuation.mapFam Sπ i) = 0)
    (hξε : ∀ i, _root_.Tate.Evaluation.eval ξ
      (_root_.Tate.LimitEndomorphism.iter (_root_.Tate.CpCharacterValuation.mapFam Sε) (p ^ h - 1) i) = ξ i)
    (hxs : ∀ s : Fin h, 0 < d s →
      ‖_root_.Tate.Evaluation.eval ξ (_root_.Tate.CpCharacterValuation.mapFam hgen s)‖ =
        (p : ℝ) ^ (-((New.CarryWeight.radius p h (_root_.Tate.CarryWeightMinimum.rowCost d ram) (s : ℕ) : ℚ) : ℝ)))
    {ζp : ℂ_[p]} (hζp1 : ζp ≠ 1) (hζpp : ζp ^ p = 1)
    (hχξ : _root_.Tate.Evaluation.eval ξ (MvPowerSeries.map (algebraMap (New.valRingCp p) ℂ_[p]) χ) = ζp)
    (k : κ) (s : Fin h) (hk : lab k = some s)
    (hgen_unit : ‖∑ z : ι, MvPowerSeries.coeff (Finsupp.single z 1)
      (_root_.Tate.CpCharacterValuation.mapFam hgen s) * V z k‖ = 1) :
    ‖∑ z : ι, MvPowerSeries.coeff (Finsupp.single z 1)
        (MvPowerSeries.map (algebraMap (New.valRingCp p) ℂ_[p]) χ) * V z k‖ =
      (p : ℝ) ^ (-(1 / ((p : ℝ) - 1) -
        ((New.CarryWeight.radius p h (_root_.Tate.CarryWeightMinimum.rowCost d ram) (s : ℕ) : ℚ) : ℝ))) := by
  rw [_root_.Tate.CpCharacterValuation.norm_dlog_character_of_eigenbasis_Cp hh hram hSε0 hSπ0 hSp0
      hεq hπε hpε hpπ hSplin hζ hgen0 hhom hVW hWV hεV hπV hcard hθ hK1 hK2 hχ0 hχp
      hξ hξπ hξε hxs hζp1 hζpp hχξ k s hk, hgen_unit, one_mul]

end TateBridges

end ERH.GeometricSuppliers

end
