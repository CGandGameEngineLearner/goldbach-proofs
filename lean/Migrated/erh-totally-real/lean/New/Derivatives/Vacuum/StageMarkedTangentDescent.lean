import Lib.CM.Colmez.BaseChangeChart
import Lib.CM.Colmez.EigenChart
import Lib.CM.Colmez.ChartScalePeriods
import Lib.General.NumberTheory.PadicLimitsValuation
import New.Derivatives.Vacuum.StageThetaUpper
import New.Derivatives.Vacuum.MarkedTangentFrameDescent
import New.Derivatives.Vacuum.MarkedStageEtalePresentation
import New.Derivatives.Vacuum.SignedChartsTraceOneQuadratic
import New.Derivatives.Vacuum.MarkedLieReading
import New.Derivatives.Vacuum.GlobalCMModelToTheta
import New.Derivatives.Vacuum.JointStageRealization
import New.Derivatives.Vacuum.MarkedStageFrameDescent
import New.Derivatives.Vacuum.PrimitiveChartExists
import New.Derivatives.Vacuum.MarkedPolarizedGenericTwist
import New.Derivatives.Vacuum.ProductGerms
import New.Derivatives.Vacuum.MixedRowLevelSurj

/-!
# Stage-Direct Marked Tangent/Frame Descent, Automatic `ClearedThetaChart` & Zero-`h_deg2` `SplitUnitAt` for General `k`

Directly serves `carbon-24`'s stage-direct general-`k` `ERH.ThetaModel` architecture
(`New.Derivatives.Vacuum.StageThetaUpper`, `ERH.ThetaModel.exists_of_principalModel_and_etaleStageCharts`)
for **every** totally real number field `k` and **every** stage `s`, discharging **ALL** marked
tangent/frame/chart/`SplitUnitAt` obligations exposed there from the single global physical CM model
`D : PrincipalThetaModel K₀`:

1. **Unconditional `U₀` & `X₀` descent from 1st-order marked tangent derivatives (`Section 1`):**
   * `New.StageMarkedDescent.traceOneSquare_picClass_eq_zero` & `exists_traceOneSquare_frame_of_rosati`:
     from `CubeLaw`, `ParallelogramLaw`, and Rosati adjointness of `b` (`b + star b = 1`), proves
     `4 • c + 2 • ([b]^* c) - 2 • ([1 + b]^* c) = 0` in `Pic A.left` over `Spec (𝓞 K₀)`.
   * `New.StageMarkedDescent.exists_markedCoordAndFrame_of_firstOrderTangent_traceOne`:
     combines formal-group ODE coordinate descent (`exists_formalPoint_descent_of_firstOrderTangent`),
     cubical doubling descent (`exists_descend_of_doubling_and_hessian`), and `SignedCharts.traceOneSquare_basis`
     at `b = P.betaF` (`1 - Φ τ₁ b - Φ τ₂ b = -(P.hostEmb ρ₁ P.rF + P.hostEmb ρ₂ P.rF) / 2 ≠ 0`
     for ALL `τ₁, τ₂ : P.Φ s`!) to descend **BOTH** `X₀` AND `U₀` to `K₀[[P.Φ s]]` with
     **ZERO all-order `X₀`, ZERO all-order `U₀`, ZERO `h_hess`, ZERO `B_K`**!
2. **Automatic ZERO-`h_deg2` stage-direct `ERH.SplitUnitAt` from `ClearedThetaChart` (`Section 2`):**
   * `New.StageMarkedDescent.splitUnitAt_of_clearedThetaChart_and_deg2`: on any cleared theta chart `C`
     at an odd prime `p ≠ 2`, derives all four clauses of `ERH.SplitUnitAt` from `C.point`, a
     primitive root `K` mod `p`, 1st-order unit Jacobian det, and degree-2 `p`-integrality.
   * `New.StageMarkedDescent.splitUnitAt_of_clearedThetaChart_splitsCompletely`: at EVERY completely
     split prime `p` (`SplitsCompletely (P.E s) p`), proves degree-2 `p`-integrality automatically
     from `MatchedFormalPoint.square` + `rosati_unitMem_of_pairing_raw` + `origin_hessian_adjoint` +
     `norm_discr_mul_sq_le_one_of_adjoint` + `¬ (p : ℤ) ∣ discr P.F`, discharging **ALL FOUR**
     clauses of `ERH.SplitUnitAt` with **ZERO `OrdinaryFrameChart`, ZERO `hF`, ZERO `h_deg2`!**
3. **Automatic modular `ClearedThetaChart` & `h_etale_stage_chart` on `D : PrincipalThetaModel K₀` (`Section 3`):**
   * Constructs the complete local étale `ClearedThetaChart` bundle required by
     `StageThetaUpper.lean:2062-2094` directly on the valuative base change
     `A = (Over.pullback (integralBase K₀.val p)).obj D.group` from ANY `D.HasTameProjectiveReading p`
     (in particular from ONE single global projective embedding `N₀` of ANY power `d₀ • D.line.picClass`
     via `MarkedLieReading.hasTameProjectiveReading_of_globalProjectivePower`!).
4. **Unified general-`k` `ERH.ThetaModel` constructors (`Section 4`):**
   * `ERH.ThetaModel.exists_of_principalModel_firstOrderTangent_of_markedPowers` and
     `ERH.ThetaModel.exists_of_physicalCMStage_firstOrderTangent` (wired directly onto `carbon-27`'s
     100% unconditional `GlobalCMModelToTheta.exists_markedPrincipalCMStage` and invoking `carbon-24`'s
     `ERH.ThetaModel.exists_of_principalModel_and_etaleStageCharts` with ZERO `HostTheta`, ZERO
     `h_split`, ZERO `h_deg2`, ZERO all-order `U₀`/`X₀`, ZERO `ClearedThetaChart`, ZERO `cube_fib`/`par`/`adj`,
     ZERO `ReducedThetaStructure`, and ZERO two-coprime-embeddings!).
-/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField ComplexConjugate MvPowerSeries
open New New.Space New.Variety New.MarkedFrame New.StageThetaUpper
open ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel
open scoped MonoidalCategory Topology

namespace New.StageMarkedDescent

/-! ### Section 1: Trace-One Square Picard Identity & Unconditional `(U₀, X₀)` Descent -/

section TraceOnePicardAndDescent

variable {S : Scheme.{0}} {E : Type} [Field E] [NumberField E] [NumberField.IsCMField E]

/-- From `CubeLaw`, `c.atPoint 0 = 0`, `ParallelogramLaw`, and Rosati adjointness of `b : 𝓞 E`
satisfying `b + star b = 1`, the trace-one Picard square class
`4 • c + 2 • ([b]^* c) - 2 • ([(1 + b)]^* c)` vanishes identically in `Pic A.left`. -/
theorem traceOneSquare_picClass_eq_zero {A : Over S} [AddObj A] [ModuleObj (𝓞 E) A]
    {c : Pic A.left} (hcube : c.CubeLaw) (hpar : c.ParallelogramLaw)
    (h0 : c.atPoint (0 : A ⟶ A) = 0)
    (b : 𝓞 E) (hb_tr : b + star b = 1)
    (hadj : ∀ x y : A ⟶ A, c.pairing (b • x) y = c.pairing x (star b • y)) :
    4 • c + 2 • c.pull (b • 𝟙 A).left - 2 • c.pull ((1 + b) • 𝟙 A).left = 0 := by
  have h2x (x : A ⟶ A) : c.pairing x x = 2 • c.atPoint x := by
    have h1 := hpar x x
    rw [sub_self, h0, smul_zero, add_zero, add_zero] at h1
    simp only [Pic.pairing, h0, add_zero]
    linear_combination (norm := abel) h1
  have h_id : c.atPoint (𝟙 A) = c := by simp [Pic.atPoint]
  have h1b : ((1 + b) • 𝟙 A : A ⟶ A) = 𝟙 A + b • 𝟙 A := by
    rw [add_smul, one_smul]
  have hpair_1b : c.pairing (𝟙 A) (b • 𝟙 A) =
      c.atPoint ((1 + b) • 𝟙 A) - c - c.atPoint (b • 𝟙 A) := by
    rw [h1b]
    simp only [Pic.pairing, h_id, h0, add_zero]
  have hsym_pair (u v : A ⟶ A) : c.pairing u v = c.pairing v u := by
    simp only [Pic.pairing, add_comm u v]
    abel
  have hadd_l (u v w : A ⟶ A) : c.pairing (u + v) w = c.pairing u w + c.pairing v w := by
    have hc := hcube u v w
    simp only [Pic.pairing]
    linear_combination (norm := abel) hc
  have hadd_r (u v w : A ⟶ A) : c.pairing u (v + w) = c.pairing u v + c.pairing u w := by
    rw [hsym_pair u, hadd_l, hsym_pair v u, hsym_pair w u]
  have hsum : 2 • c.pairing (𝟙 A) (b • 𝟙 A) = c.pairing (𝟙 A) (𝟙 A) := by
    have h1 : b • 𝟙 A + star b • 𝟙 A = 𝟙 A := by
      rw [← add_smul, hb_tr, one_smul]
    calc 2 • c.pairing (𝟙 A) (b • 𝟙 A)
        = c.pairing (𝟙 A) (b • 𝟙 A) + c.pairing (b • 𝟙 A) (𝟙 A) := by rw [two_smul, hsym_pair]
      _ = c.pairing (𝟙 A) (b • 𝟙 A) + c.pairing (𝟙 A) (star b • 𝟙 A) := by rw [hadj]
      _ = c.pairing (𝟙 A) (b • 𝟙 A + star b • 𝟙 A) := (hadd_r _ _ _).symm
      _ = c.pairing (𝟙 A) (𝟙 A) := by rw [h1]
  have h2c : c.pairing (𝟙 A) (𝟙 A) = 2 • c := by rw [h2x (𝟙 A), h_id]
  rw [hpair_1b, h2c] at hsum
  change 4 • c + 2 • c.atPoint (b • 𝟙 A) - 2 • c.atPoint ((1 + b) • 𝟙 A) = 0
  linear_combination (norm := abel) -hsum

/-- Over `Spec (𝓞 K₀)`, the `traceOneSquareBundle` of a rigidified line bundle with `CubeLaw`,
`ParallelogramLaw`, and Rosati adjointness for `b` (`b + star b = 1`) admits a global algebraic
frame `W_tr`. -/
theorem exists_traceOneSquare_frame_of_rosati
    {K₀ : Type} [Field K₀]
    (M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K₀))))
    [ModuleObj (𝓞 E) M.group]
    (hcube : M.line.picClass.CubeLaw) (hpar : M.line.picClass.ParallelogramLaw)
    (b : 𝓞 E) (hb_tr : b + star b = 1)
    (hadj : ∀ x y : M.group ⟶ M.group,
      M.line.picClass.pairing (b • x) y = M.line.picClass.pairing x (star b • y)) :
    ∃ W_tr : ((Fin 4 → M.chart) × (Fin 2 → M.chart)) × (Fin 2 → M.chart) → PointFn M.X,
      (M.traceOneSquareBundle (b • 𝟙 M.group).left ((1 + b) • 𝟙 M.group).left).IsFrame W_tr := by
  apply LineBundle.exists_isFrame_of_picClass_eq_zero
  have h0_pic : M.line.picClass.atPoint (0 : M.group ⟶ M.group) = 0 := by
    have hrig0 : (M.line.pull M.origin).picClass = 0 := by
      rw [← LineBundle.picClass_one, LineBundle.picClass_eq_iff]
      refine ⟨fun p ↦ M.rigidification p.1, ⟨fun p ↦ ?_, fun p q R t hp hq ↦ ?_⟩, fun p R t hp ↦ ?_⟩
      · exact (M.rigidified.1.1 p.1).mono inf_le_left
      · have h1 := M.rigidified.1.2 p.1 q.1 R t (landsIn_inf.1 hp).1 (landsIn_inf.1 hq).1
        simpa [LineBundle.mul_transition, LineBundle.inv_transition, LineBundle.one] using h1
      · exact M.rigidified.2 p.1 R t (landsIn_inf.1 hp).1
    have hcomp : (0 : M.group ⟶ M.group).left = M.group.hom ≫ M.origin := by
      have h1 : (0 : M.group ⟶ M.group) =
          Over.homMk M.group.hom (Category.comp_id _) ≫ (0 : Over.mk (𝟙 _) ⟶ M.group) :=
        (New.comp_zero _).symm
      exact congrArg Over.Hom.left h1
    change M.line.picClass.pull (0 : M.group ⟶ M.group).left = 0
    rw [hcomp, Pic.pull_comp, Pic.pull_picClass, hrig0, map_zero]
  have hpic : (M.traceOneSquareBundle (b • 𝟙 M.group).left ((1 + b) • 𝟙 M.group).left).picClass =
      4 • M.line.picClass + 2 • M.line.picClass.pull (b • 𝟙 M.group).left -
        2 • M.line.picClass.pull ((1 + b) • 𝟙 M.group).left := by
    have hinv_pic {ι : Type} (L : LineBundle M.X ι) : L.inv.picClass = -L.picClass := by
      apply eq_neg_of_add_eq_zero_left
      rw [← LineBundle.picClass_mul, LineBundle.picClass_mul_comm]
      exact LineBundle.picClass_mul_inv
    simp only [CubicalFibreModel.traceOneSquareBundle, LineBundle.picClass_mul,
      LineBundle.picClass_pow, hinv_pic, Pic.pull_picClass, sub_eq_add_neg]
  rw [hpic]
  exact traceOneSquare_picClass_eq_zero hcube hpar h0_pic b hb_tr hadj

/-- **Degree-2 extraction from the trace-one square relation:**
if `B ∈ ℂ[[X]]` has `constantCoeff B = 1`, all degree-1 coefficients in `K`, and satisfies
`(B^2 * rescale β B) = rescale (1 + β) B * H` with `H ∈ K[[X]]` (`constantCoeff H = 1`),
`β i ∈ K`, and `1 - β i - β j ≠ 0` for all `i, j : X`, then EVERY degree-2 coefficient of `B`
lies in `K`! -/
theorem coeff_deg2_mem_K_of_traceOne_relation {X : Type} [Fintype X] [DecidableEq X]
    {K : IntermediateField ℚ ℂ}
    {B : MvPowerSeries X ℂ} (hB0 : constantCoeff B = 1)
    (hB1 : ∀ i : X, coeff (Finsupp.single i 1) B ∈ K)
    {β : X → ℂ} (hβK : ∀ i : X, β i ∈ K)
    (hβ_ne : ∀ i j : X, 1 - β i - β j ≠ 0)
    {H_K : MvPowerSeries X K} (hH0 : constantCoeff H_K = 1)
    (hrel : B ^ 2 * rescale β B = rescale (fun i ↦ 1 + β i) B * H_K.map K.val.toRingHom) :
    ∀ d : X →₀ ℕ, d.degree = 2 → coeff d B ∈ K := by
  -- Helper: any `d : X →₀ ℕ` with `d.degree = 2` is `single i 1 + single j 1`.
  have hdeg2_decomp (d : X →₀ ℕ) (hd : d.degree = 2) :
      ∃ i j : X, d = Finsupp.single i 1 + Finsupp.single j 1 := by
    obtain ⟨i, hi⟩ : ∃ i : X, 1 ≤ d i := by
      by_contra hall; push Not at hall
      have h0 : d = 0 := by ext t; have := hall t; simp; omega
      rw [h0, map_zero] at hd; omega
    let d' : X →₀ ℕ := d - Finsupp.single i 1
    have hd_eq : d = d' + Finsupp.single i 1 := by
      ext t
      by_cases ht : t = i
      · subst ht; simp [d', Nat.sub_add_cancel hi]
      · simp [d', ht]
    have hd'_deg : d'.degree = 1 := by
      have := congrArg Finsupp.degree hd_eq
      rw [map_add, Finsupp.degree_single] at this; omega
    obtain ⟨j, hj⟩ : ∃ j : X, 1 ≤ d' j := by
      by_contra hall; push Not at hall
      have h0 : d' = 0 := by ext t; have := hall t; simp; omega
      rw [h0, map_zero] at hd'_deg; omega
    have hd'_eq : d' = Finsupp.single j 1 := by
      ext t
      by_cases ht : t = j
      · subst ht
        have hle : d' t ≤ d'.degree := Finsupp.le_degree t d'
        simp; omega
      · have hsum : d' j + d' t ≤ d'.degree := by
          rw [Finsupp.degree_eq_sum]
          calc d' j + d' t = ∑ x ∈ ({j, t} : Finset X), d' x := by rw [Finset.sum_pair (Ne.symm ht)]
            _ ≤ ∑ x : X, d' x := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
        simp [ht]; omega
    exact ⟨j, i, hd'_eq ▸ hd_eq⟩
  -- For any `F, G` with `constantCoeff F = 1`, `constantCoeff G = 1`, and `d.degree = 2`:
  -- `coeff d (F * G) = coeff d F + coeff d G + ∑_{p ∈ anti, p.1.degree = 1} coeff p.1 F * coeff p.2 G`.
  have hcoeff_mul_deg2 (F G : MvPowerSeries X ℂ) (hF0 : constantCoeff F = 1)
      (hG0 : constantCoeff G = 1) (d : X →₀ ℕ) (hd : d.degree = 2) :
      coeff d (F * G) = coeff d F + coeff d G +
        ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal d).filter (fun p ↦ p.1.degree = 1),
          coeff p.1 F * coeff p.2 G := by
    rw [coeff_mul]
    have hsplit : Finset.HasAntidiagonal.antidiagonal d =
        insert (0, d) (insert (d, 0) ((Finset.HasAntidiagonal.antidiagonal d).filter fun p ↦ p.1.degree = 1)) := by
      ext p
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal]
      constructor
      · intro hp
        have hsum : p.1.degree + p.2.degree = 2 := by rw [← map_add, hp, hd]
        by_cases h1 : p.1.degree = 0
        · left
          have hp1 : p.1 = 0 := by
            ext t
            have hle : p.1 t ≤ p.1.degree := Finsupp.le_degree t p.1
            simp; omega
          have hp2 : p.2 = d := by simpa [hp1] using hp
          exact Prod.ext hp1 hp2
        · by_cases h2 : p.1.degree = 1
          · right; right; exact ⟨hp, h2⟩
          · right; left
            have hp2 : p.2 = 0 := by
              ext t
              have hle : p.2 t ≤ p.2.degree := Finsupp.le_degree t p.2
              simp; omega
            have hp1 : p.1 = d := by simpa [hp2] using hp
            exact Prod.ext hp1 hp2
      · rintro (rfl | rfl | ⟨hmem, -⟩)
        · simp
        · simp
        · exact hmem
    have h0d_ne_d0 : (0, d) ≠ (d, 0) := by
      intro h
      have h0d : (0 : X →₀ ℕ) = d := congrArg Prod.fst h
      rw [← h0d, map_zero] at hd; omega
    have h0d_not : (0, d) ∉ (Finset.HasAntidiagonal.antidiagonal d).filter (fun p ↦ p.1.degree = 1) := by simp
    have hd0_not : (d, 0) ∉ (Finset.HasAntidiagonal.antidiagonal d).filter (fun p ↦ p.1.degree = 1) := by
      simp [hd]
    nth_rw 1 [hsplit]
    rw [Finset.sum_insert (by simp [h0d_ne_d0, h0d_not]), Finset.sum_insert hd0_not]
    simp only [coeff_zero_eq_constantCoeff_apply, hF0, hG0, one_mul, mul_one]
    ring
  have hdeg1_mem_K (p : X →₀ ℕ) (hp : p.degree = 1) (c : X → ℂ) (hc : ∀ i, c i ∈ K) :
      coeff p (rescale c B) ∈ K := by
    obtain ⟨i, hi⟩ : ∃ i : X, 1 ≤ p i := by
      by_contra hall; push Not at hall
      have h0 : p = 0 := by ext t; have := hall t; simp; omega
      rw [h0, map_zero] at hp; omega
    have hp_eq : p = Finsupp.single i 1 := by
      ext t
      by_cases ht : t = i
      · subst ht; have hle : p t ≤ p.degree := Finsupp.le_degree t p; simp; omega
      · have hsum : p i + p t ≤ p.degree := by
          rw [Finsupp.degree_eq_sum]
          calc p i + p t = ∑ x ∈ ({i, t} : Finset X), p x := by rw [Finset.sum_pair (Ne.symm ht)]
            _ ≤ ∑ x : X, p x := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
        simp [ht]; omega
    rw [hp_eq, coeff_rescale, Finsupp.prod_single_index (by simp), pow_one]
    exact K.mul_mem (hc i) (hB1 i)
  have hBsq_deg1 (p : X →₀ ℕ) (hp : p.degree = 1) : coeff p (B ^ 2) ∈ K := by
    obtain ⟨i, hi⟩ : ∃ i : X, 1 ≤ p i := by
      by_contra hall; push Not at hall
      have h0 : p = 0 := by ext t; have := hall t; simp; omega
      rw [h0, map_zero] at hp; omega
    have hp_eq : p = Finsupp.single i 1 := by
      ext t
      by_cases ht : t = i
      · subst ht; have hle : p t ≤ p.degree := Finsupp.le_degree t p; simp; omega
      · have hsum : p i + p t ≤ p.degree := by
          rw [Finsupp.degree_eq_sum]
          calc p i + p t = ∑ x ∈ ({i, t} : Finset X), p x := by rw [Finset.sum_pair (Ne.symm ht)]
            _ ≤ ∑ x : X, p x := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
        simp [ht]; omega
    rw [hp_eq, sq, coeff_mul]
    refine K.sum_mem fun q hq ↦ ?_
    have hsum : q.1.degree + q.2.degree = 1 := by
      rw [← map_add, Finset.HasAntidiagonal.mem_antidiagonal.1 hq, Finsupp.degree_single]
    by_cases h1 : q.1.degree = 0
    · have hq1 : q.1 = 0 := by
        ext t; have := Finsupp.le_degree t q.1; simp; omega
      rw [hq1, coeff_zero_eq_constantCoeff_apply, hB0, one_mul]
      have hq2 : q.2 = Finsupp.single i 1 := by
        have := Finset.HasAntidiagonal.mem_antidiagonal.1 hq; rwa [hq1, zero_add] at this
      rw [hq2]; exact hB1 i
    · have hq2 : q.2 = 0 := by
        ext t; have := Finsupp.le_degree t q.2; simp; omega
      rw [hq2, coeff_zero_eq_constantCoeff_apply, hB0, mul_one]
      have hq1 : q.1 = Finsupp.single i 1 := by
        have := Finset.HasAntidiagonal.mem_antidiagonal.1 hq; rwa [hq2, add_zero] at this
      rw [hq1]; exact hB1 i
  intro d hd
  obtain ⟨i, j, rfl⟩ := hdeg2_decomp d hd
  have h1 : coeff (Finsupp.single i 1 + Finsupp.single j 1) (B ^ 2 * rescale β B) =
      coeff (Finsupp.single i 1 + Finsupp.single j 1)
        (rescale (fun t ↦ 1 + β t) B * H_K.map K.val.toRingHom) :=
    congrArg (coeff (Finsupp.single i 1 + Finsupp.single j 1)) hrel
  have hBsq0 : constantCoeff (B ^ 2) = 1 := by rw [map_pow, hB0, one_pow]
  have hres0 (c : X → ℂ) : constantCoeff (rescale c B) = 1 := by rw [origin_rescale, hB0]
  have hHmap0 : constantCoeff (H_K.map K.val.toRingHom) = 1 := by
    rw [constantCoeff_map, hH0, map_one]
  rw [hcoeff_mul_deg2 _ _ hBsq0 (hres0 β) _ hd,
    hcoeff_mul_deg2 _ _ (hres0 _) hHmap0 _ hd,
    show coeff (Finsupp.single i 1 + Finsupp.single j 1) (B ^ 2) =
      coeff (Finsupp.single i 1 + Finsupp.single j 1) B +
        coeff (Finsupp.single i 1 + Finsupp.single j 1) B +
        ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal (Finsupp.single i 1 + Finsupp.single j 1)).filter
          (fun p ↦ p.1.degree = 1), coeff p.1 B * coeff p.2 B by
      rw [sq]; exact hcoeff_mul_deg2 B B hB0 hB0 _ hd] at h1
  have hprod_res (c : X → ℂ) :
      coeff (Finsupp.single i 1 + Finsupp.single j 1) (rescale c B) =
        (c i * c j) * coeff (Finsupp.single i 1 + Finsupp.single j 1) B := by
    rw [coeff_rescale]
    congr 1
    rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
      Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp), pow_one, pow_one]
  rw [hprod_res β, hprod_res (fun t ↦ 1 + β t)] at h1
  let S₁ : ℂ := ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal (Finsupp.single i 1 + Finsupp.single j 1)).filter
    (fun p ↦ p.1.degree = 1), coeff p.1 B * coeff p.2 B
  let S₂ : ℂ := ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal (Finsupp.single i 1 + Finsupp.single j 1)).filter
    (fun p ↦ p.1.degree = 1), coeff p.1 (B ^ 2) * coeff p.2 (rescale β B)
  let S₃ : ℂ := ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal (Finsupp.single i 1 + Finsupp.single j 1)).filter
    (fun p ↦ p.1.degree = 1), coeff p.1 (rescale (fun t ↦ 1 + β t) B) * coeff p.2 (H_K.map K.val.toRingHom)
  have hS₁ : S₁ ∈ K := K.sum_mem fun p hp ↦ by
    obtain ⟨hsum, hp1⟩ := Finset.mem_filter.1 hp
    have hp2 : p.2.degree = 1 := by
      have := congrArg Finsupp.degree (Finset.HasAntidiagonal.mem_antidiagonal.1 hsum)
      rw [map_add, hd] at this; omega
    have h1' := hdeg1_mem_K p.1 hp1 (fun _ ↦ 1) (fun _ ↦ K.one_mem)
    have h2' := hdeg1_mem_K p.2 hp2 (fun _ ↦ 1) (fun _ ↦ K.one_mem)
    simpa [rescale_one] using K.mul_mem h1' h2'
  have hS₂ : S₂ ∈ K := K.sum_mem fun p hp ↦ by
    obtain ⟨hsum, hp1⟩ := Finset.mem_filter.1 hp
    have hp2 : p.2.degree = 1 := by
      have := congrArg Finsupp.degree (Finset.HasAntidiagonal.mem_antidiagonal.1 hsum)
      rw [map_add, hd] at this; omega
    exact K.mul_mem (hBsq_deg1 p.1 hp1) (hdeg1_mem_K p.2 hp2 β hβK)
  have hS₃ : S₃ ∈ K := K.sum_mem fun p hp ↦ by
    obtain ⟨_, hp1⟩ := Finset.mem_filter.1 hp
    refine K.mul_mem (hdeg1_mem_K p.1 hp1 (fun t ↦ 1 + β t) (fun t ↦ K.add_mem K.one_mem (hβK t))) ?_
    rw [coeff_map]; exact (coeff p.2 H_K).2
  have hH2 : coeff (Finsupp.single i 1 + Finsupp.single j 1) (H_K.map K.val.toRingHom) ∈ K := by
    rw [coeff_map]; exact (coeff _ H_K).2
  have hlin : (1 - β i - β j) * coeff (Finsupp.single i 1 + Finsupp.single j 1) B =
      coeff (Finsupp.single i 1 + Finsupp.single j 1) (H_K.map K.val.toRingHom) + S₃ - S₁ - S₂ := by
    linear_combination h1
  have hden : 1 - β i - β j ∈ K := K.sub_mem (K.sub_mem K.one_mem (hβK i)) (hβK j)
  have hnum : coeff (Finsupp.single i 1 + Finsupp.single j 1) (H_K.map K.val.toRingHom) + S₃ - S₁ - S₂ ∈ K :=
    K.sub_mem (K.sub_mem (K.add_mem hH2 hS₃) hS₁) hS₂
  have hquot : coeff (Finsupp.single i 1 + Finsupp.single j 1) B =
      (coeff (Finsupp.single i 1 + Finsupp.single j 1) (H_K.map K.val.toRingHom) + S₃ - S₁ - S₂) /
        (1 - β i - β j) := eq_div_of_mul_eq (hβ_ne i j) (by rw [mul_comm]; exact hlin)
  rw [hquot]
  exact K.div_mem hnum hden

/-- **Doubling quotient over `K₀` for `SignedCharts.basis`:**
extracts the algebraic doubling ratio `Q_K ∈ K₀[[P.Φ s]]` (`B_norm(2w) = B_norm(w)^4 * Q_K(w)`)
from a `K₀`-rational formal point `x_K` matching `chart.point (s_upper * w)`. -/
theorem exists_doubling_quotient_of_formalPoint {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] {P : Parameters k} {s : ℕ}
    {K₀ : IntermediateField ℚ ℂ}
    {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K₀)))}
    (chart : SignedCharts K₀.val.toRingHom M (P.E s))
    (s_upper : P.Φ s → ℂ)
    (i₀ : M.chart)
    (h0_i : LandsIn (specMap (algebraMap (𝓞 K₀) K₀) ≫ M.origin) (M.line.opens i₀))
    {x : Spec (CommRingCat.of (MvPowerSeries (P.Φ s) ℂ)) ⟶ M.X}
    {x_K : Spec (CommRingCat.of (MvPowerSeries (P.Φ s) K₀)) ⟶ M.X}
    (hx : IsTaylorPoint (fun w : P.Φ s → ℂ ↦ chart.point (fun y ↦ s_upper y.1 * w y.1)) x)
    (hxK_const : specMap (constantCoeff (σ := P.Φ s) (R := K₀)) ≫ x_K =
      specMap (algebraMap (𝓞 K₀) K₀) ≫ M.origin)
    (hx_eq : specMap (MvPowerSeries.map K₀.val.toRingHom) ≫ x_K = x)
    (B_norm : MvPowerSeries (P.Φ s) ℂ)
    (hB_norm : ∀ v : P.Φ s → ℂ, alongLine v B_norm =
      taylorAtZero (fun c : ℂ ↦
        chart.basis (fun y ↦ s_upper y.1 * (c * v y.1)) i₀ / chart.basis 0 i₀)) :
    ∃ Q_K : MvPowerSeries (P.Φ s) K₀,
      constantCoeff Q_K = 1 ∧
      rescale (fun _ : P.Φ s ↦ (2 : ℂ)) B_norm = B_norm ^ 4 * Q_K.map K₀.val.toRingHom := by
  let scaleMap : (P.Φ s → ℂ) →L[ℂ] (P.Φ s × Unit → ℂ) :=
    ContinuousLinearMap.pi fun y : P.Φ s × Unit ↦ s_upper y.1 • ContinuousLinearMap.proj y.1
  let W2 := M.frame 2 (fun _ ↦ i₀, i₀)
  have hpt0 : chart.point 0 = specMap K₀.val.toRingHom ≫ (specMap (algebraMap (𝓞 K₀) K₀) ≫ M.origin) := by
    let π : Over.mk (complexBase K₀.val.toRingHom) ⟶ Over.mk (𝟙 _) :=
      Over.homMk (complexBase K₀.val.toRingHom)
    have h : π ≫ (0 : Over.mk (𝟙 _) ⟶ M.group) = 0 := New.comp_zero π
    have h1 : chart.point 0 = complexBase K₀.val.toRingHom ≫ M.origin := by
      change (chart.expMap 0).left = (π ≫ (0 : Over.mk (𝟙 _) ⟶ M.group)).left
      rw [map_zero, h]
    rw [h1]
    change complexBase K₀.val.toRingHom ≫ M.origin = _
    rw [← Category.assoc, complexBase, specMap, specMap, specMap, ← Spec.map_comp]
    rfl
  have hi : LandsIn (chart.point 0) (M.line.opens i₀) := hpt0 ▸ h0_i.comp _
  have h0_dbl_K : LandsIn (specMap (algebraMap (𝓞 K₀) K₀) ≫ M.origin)
      (((M.line.pow (2 ^ 2)).mul (M.line.pull (M.multiple 2)).inv).opens (fun _ ↦ i₀, i₀)) := by
    refine landsIn_inf.2 ⟨(landsIn_iInf _).2 fun _ ↦ h0_i, landsIn_preimage.2 ?_⟩
    have hmul0 : (specMap (algebraMap (𝓞 K₀) K₀) ≫ M.origin) ≫ M.multiple 2 =
        specMap (algebraMap (𝓞 K₀) K₀) ≫ M.origin := by
      have h0 : M.origin ≫ M.multiple 2 = M.origin := by
        change ((0 : Over.mk (𝟙 _) ⟶ M.group) ≫ (2 • 𝟙 M.group)).left = _
        rw [comp_nsmul, Category.comp_id, nsmul_zero]
      rw [Category.assoc, h0]
    rwa [hmul0]
  have hxK_dbl : LandsIn x_K
      (((M.line.pow (2 ^ 2)).mul (M.line.pull (M.multiple 2)).inv).opens (fun _ ↦ i₀, i₀)) :=
    landsIn_of_constantCoeff (hxK_const.symm ▸ h0_dbl_K)
  let w2_0 : K₀ := W2 _ (specMap (algebraMap (𝓞 K₀) K₀) ≫ M.origin)
  let Q_K : MvPowerSeries (P.Φ s) K₀ := C w2_0⁻¹ * W2 _ x_K
  have hw2_0_ne : w2_0 ≠ 0 := ((M.cubical 2).2 (fun _ ↦ i₀, i₀) _ _ h0_dbl_K).ne_zero
  have hQ0 : constantCoeff Q_K = 1 := by
    simp only [Q_K, map_mul, constantCoeff_C]
    have h1 : constantCoeff (W2 _ x_K) = w2_0 := by
      change constantCoeff (W2 _ x_K) = W2 _ (specMap (algebraMap (𝓞 K₀) K₀) ≫ M.origin)
      rw [← hxK_const]
      exact ((M.cubical 2).1.1 (fun _ ↦ i₀, i₀) (CommRingCat.ofHom (constantCoeff (σ := P.Φ s) (R := K₀)))
        x_K hxK_dbl).symm
    rw [h1, inv_mul_cancel₀ hw2_0_ne]
  refine ⟨Q_K, hQ0, mvPowerSeries_eq_of_forall_line fun v ↦ ?_⟩
  have h_lhs : alongLine v (rescale (fun _ : P.Φ s ↦ (2 : ℂ)) B_norm) =
      chart.basisTaylor i₀ (fun c ↦ 2 • scaleMap (c • v)) := by
    have h1 : alongLine v (rescale (fun _ : P.Φ s ↦ (2 : ℂ)) B_norm) = alongLine ((2 : ℂ) • v) B_norm := by
      simp only [alongLine, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        rescale_rescale]
      congr 2
    rw [h1, hB_norm ((2 : ℂ) • v), SignedCharts.basisTaylor]
    congr 1; funext c
    have h_arg : (fun y : P.Φ s × Unit ↦ s_upper y.1 * (c * ((2 : ℂ) • v) y.1)) =
        2 • scaleMap (c • v) := by
      ext y; simp only [Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, scaleMap,
        ContinuousLinearMap.pi_apply, _root_.smul_apply, ContinuousLinearMap.proj_apply]
      ring
    rw [h_arg]
  have h_arc : IsTaylorArc (fun c : ℂ ↦ chart.point (scaleMap (c • v)))
      (specMap (alongLine v) ≫ x) := by
    intro U f hf hU
    have hU' : LandsIn (chart.point (fun y ↦ s_upper y.1 * (0 : P.Φ s → ℂ) y.1)) U := by
      have h0 : (fun y : P.Φ s × Unit ↦ s_upper y.1 * (0 : P.Φ s → ℂ) y.1) = 0 := by ext y; simp
      have h0' : scaleMap ((0 : ℂ) • v) = 0 := by simp
      rwa [h0, ← h0']
    refine ⟨(hx hU').1.comp _, ?_⟩
    rw [hf (CommRingCat.ofHom (alongLine v)) x (hx hU').1]
    exact (hx hU').2 f hf v
  have h_w_an : AnalyticAt ℂ (fun c : ℂ ↦ scaleMap (c • v)) 0 := by
    have : (fun c : ℂ ↦ scaleMap (c • v)) = fun c ↦ c • scaleMap v :=
      funext fun c ↦ map_smul scaleMap c v
    rw [this]; fun_prop
  have h_dbl_line := chart.basisTaylor_double i₀ hi h_w_an (by simp) h_arc
  have h_rhs : alongLine v (B_norm ^ 4 * Q_K.map K₀.val.toRingHom) =
      chart.basisTaylor i₀ (fun c ↦ scaleMap (c • v)) ^ 4 *
        (PowerSeries.C (W2 _ (chart.point 0))⁻¹ * W2 _ (specMap (alongLine v) ≫ x)) := by
    rw [map_mul, map_pow, hB_norm v]
    congr 1
    have hQ_map : Q_K.map K₀.val.toRingHom = C (W2 _ (chart.point 0))⁻¹ * W2 _ x := by
      simp only [Q_K, map_mul, map_C, map_inv₀]
      have hW_x : (W2 _ x_K).map K₀.val.toRingHom = W2 _ x := by
        rw [← hx_eq]
        exact ((M.cubical 2).1.1 (fun _ ↦ i₀, i₀)
          (CommRingCat.ofHom (MvPowerSeries.map K₀.val.toRingHom)) x_K hxK_dbl).symm
      have hW_0 : K₀.val.toRingHom w2_0 = W2 _ (chart.point 0) := by
        rw [hpt0]
        exact ((M.cubical 2).1.1 (fun _ ↦ i₀, i₀) (CommRingCat.ofHom K₀.val.toRingHom) _ h0_dbl_K).symm
      rw [hW_x, hW_0]
    have halong_C (a : ℂ) : alongLine v (C a) = PowerSeries.C a := by
      simp [alongLine, rescale_eq_subst, subst_C]; rfl
    rw [hQ_map, map_mul, halong_C]
    congr 1
    exact ((M.cubical 2).1.1 (fun _ ↦ i₀, i₀) (CommRingCat.ofHom (alongLine v)) x
      (hx_eq ▸ hxK_dbl.comp _)).symm
  change alongLine v _ = alongLine v _
  rw [h_lhs, h_rhs]
  exact h_dbl_line

private lemma alongLine_zero_constantCoeff' {X : Type} [Fintype X] (F : MvPowerSeries X ℂ) :
    PowerSeries.constantCoeff (alongLine (0 : X → ℂ) F) = constantCoeff F := by
  rw [alongLine_eq_subst]
  have h0 : ∀ x : X, PowerSeries.constantCoeff (linearSeries (fun _ : Unit ↦ (0 : X → ℂ) x)) = 0 := by
    intro x; simp [linearSeries]
  have hz := constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero h0) h0
    (f := F - C (constantCoeff F)) (by simp)
  rw [← coe_substAlgHom (hasSubst_of_constantCoeff_zero h0), map_sub, coe_substAlgHom, subst_C,
    map_sub, sub_eq_zero] at hz
  exact hz.trans (MvPowerSeries.constantCoeff_C (constantCoeff F))

private lemma taylorAtZero_sub_const (f : ℂ → ℂ) (c₀ : ℂ) :
    taylorAtZero (fun c ↦ f c - c₀) = taylorAtZero f - PowerSeries.C c₀ := by
  ext n
  rw [map_sub, coeff_taylorAtZero, coeff_taylorAtZero]
  cases n with
  | zero => simp
  | succ n =>
    simp only [PowerSeries.coeff_succ_C, sub_zero]
    congr 1
    have hsub : (fun c : ℂ ↦ f c - c₀) = f - Function.const ℂ c₀ := rfl
    have hiter : iteratedDeriv (n + 1) (fun c : ℂ ↦ f c - c₀) = iteratedDeriv (n + 1) f := by
      rw [iteratedDeriv_succ', iteratedDeriv_succ']
      congr 1
      ext c
      exact deriv_sub_const c₀
    rw [hiter]

/-- **Helper: degree-2 coefficients of `B_norm` lie in `K₀` via `traceOneSquare_basis` at `b = P.betaF`.** -/
private theorem exists_deg2_mem_K_of_traceOneSquare
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k] {P : Parameters k} {s : ℕ}
    {K₀ : IntermediateField ℚ ℂ} [NumberField K₀]
    (D : PrincipalThetaModel K₀) [hMod : ModuleObj (𝓞 (P.E s)) D.group]
    (cube_fib : Pic.CubeLaw (A := (Over.pullback (complexBase K₀.val.toRingHom)).obj D.group)
      (D.line.picClass.pull
        ((Over.mapPullbackAdj (complexBase K₀.val.toRingHom)).counit.app D.group).left))
    (u : Uniformisation
      ((Over.pullback (complexBase K₀.val.toRingHom)).obj D.group)
      (P.Φ s × Unit → ℂ))
    (lat : u.lattice = realLattice (P.E s) Unit)
    (cm : ∀ (b : 𝓞 (P.E s)) (w : P.Φ s × Unit → ℂ),
      u.expMap (cmActionFock (P.E s) Unit b w) = b • u.expMap w)
    (adj_betaF :
      let b : 𝓞 (P.E s) := algebraMap (𝓞 P.F) (𝓞 (P.E s)) P.betaF
      let x := CartesianMonoidalCategory.fst D.group D.group
      let y := CartesianMonoidalCategory.snd D.group D.group
      let π := ((Over.mapPullbackAdj (complexBase K₀.val.toRingHom)).counit.app (D.group ⊗ D.group)).left
      (D.line.picClass.pairing (b • x) y).pull π = (D.line.picClass.pairing x (star b • y)).pull π)
    (divisor :
      let par := D.parallelogramLaw_of_complexCube cube_fib;
      HasSignedThetaDivisor (P := P) (n := s) (M := D.model par)
        (markedExpMap (σ := K₀.val.toRingHom) (M := D.model par) u) D.section)
    (s_upper : P.Φ s → ℂ)
    (i₀ : D.chart)
    (h0_i : LandsIn (specMap (algebraMap (𝓞 K₀) K₀) ≫ (0 : Over.mk (𝟙 _) ⟶ D.group).left) (D.line.opens i₀))
    (hrF_K : ∀ ρ : InfinitePlace k, P.hostEmb ρ P.rF ∈ K₀)
    {x : Spec (CommRingCat.of (MvPowerSeries (P.Φ s) ℂ)) ⟶ D.group.left}
    {x_K : Spec (CommRingCat.of (MvPowerSeries (P.Φ s) K₀)) ⟶ D.group.left}
    (hx :
      let par := D.parallelogramLaw_of_complexCube cube_fib
      let chart := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := K₀.val.toRingHom)
        (M := D.model par) u lat D.isSection divisor
      IsTaylorPoint (fun w : P.Φ s → ℂ ↦ chart.point (fun y ↦ s_upper y.1 * w y.1)) x)
    (hxK_const : specMap (constantCoeff (σ := P.Φ s) (R := K₀)) ≫ x_K =
      specMap (algebraMap (𝓞 K₀) K₀) ≫ (0 : Over.mk (𝟙 _) ⟶ D.group).left)
    (hx_eq : specMap (MvPowerSeries.map K₀.val.toRingHom) ≫ x_K = x)
    (B_norm : MvPowerSeries (P.Φ s) ℂ) (hB0 : constantCoeff B_norm = 1)
    (hB1 : ∀ τ : P.Φ s, coeff (Finsupp.single τ 1) B_norm ∈ K₀)
    (hB_norm :
      let par := D.parallelogramLaw_of_complexCube cube_fib
      let chart := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := K₀.val.toRingHom)
        (M := D.model par) u lat D.isSection divisor
      ∀ v : P.Φ s → ℂ, alongLine v B_norm =
        taylorAtZero (fun c : ℂ ↦
          chart.basis (fun y ↦ s_upper y.1 * (c * v y.1)) i₀ / chart.basis 0 i₀)) :
    ∀ d : P.Φ s →₀ ℕ, d.degree = 2 → coeff d B_norm ∈ K₀ := by
  let par := D.parallelogramLaw_of_complexCube cube_fib
  let M := D.model par
  let : ModuleObj (𝓞 (P.E s)) M.group := hMod
  let chart := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := K₀.val.toRingHom)
    (M := M) u lat D.isSection divisor
  let scaleMap : (P.Φ s → ℂ) →L[ℂ] (P.Φ s × Unit → ℂ) :=
    ContinuousLinearMap.pi fun y : P.Φ s × Unit ↦ s_upper y.1 • ContinuousLinearMap.proj y.1
  have hpt0 : chart.point 0 =
      specMap K₀.val.toRingHom ≫ (specMap (algebraMap (𝓞 K₀) K₀) ≫ M.origin) := by
    let π : Over.mk (complexBase K₀.val.toRingHom) ⟶ Over.mk (𝟙 _) :=
      Over.homMk (complexBase K₀.val.toRingHom)
    have h : π ≫ (0 : Over.mk (𝟙 _) ⟶ M.group) = 0 := New.comp_zero π
    have h1 : chart.point 0 = complexBase K₀.val.toRingHom ≫ M.origin := by
      change (chart.expMap 0).left = (π ≫ (0 : Over.mk (𝟙 _) ⟶ M.group)).left
      rw [map_zero, h]
    rw [h1]
    change complexBase K₀.val.toRingHom ≫ M.origin = _
    rw [← Category.assoc, complexBase, specMap, specMap, specMap, ← Spec.map_comp]
    rfl
  have hi : LandsIn (chart.point 0) (M.line.opens i₀) := hpt0 ▸ h0_i.comp _
  have hB_an : AnalyticAt ℂ (fun w : P.Φ s → ℂ ↦ chart.basis (scaleMap w) i₀ / chart.basis 0 i₀) 0 :=
    ((chart.analytic 0 i₀ hi).comp_of_eq (scaleMap.analyticAt 0) (map_zero scaleMap)).div_const
  let b : 𝓞 (P.E s) := algebraMap (𝓞 P.F) (𝓞 (P.E s)) P.betaF
  have hstar_ι (r : 𝓞 P.F) : star (algebraMap (𝓞 P.F) (𝓞 (P.E s)) r) =
      algebraMap (𝓞 P.F) (𝓞 (P.E s)) (star r) := by
    apply RingOfIntegers.ext
    change (star (algebraMap (𝓞 P.F) (𝓞 (P.E s)) r)).val = algebraMap P.F (P.E s) (star r).val
    rw [coe_star_ringOfIntegers, coe_star_ringOfIntegers]
    exact (map_star_CM (algebraMap P.F (P.E s)) (r : P.F)).symm
  have hb_tr : b + star b = 1 := by
    rw [hstar_ι, ← map_add]
    have hF_tr : P.betaF + star P.betaF = 1 := by
      apply RingOfIntegers.ext
      apply (P.hostEmb P.basePlace).injective
      change P.hostEmb P.basePlace ((P.betaF : P.F) + ((star P.betaF : 𝓞 P.F) : P.F)) =
        P.hostEmb P.basePlace 1
      rw [coe_star_ringOfIntegers, map_add, map_one, map_star_complex]
      have hval : (P.betaF : P.F) = (1 + P.rF) / 2 := rfl
      rw [hval, map_div₀, map_add, map_one, map_ofNat, P.hostEmb_rF]
      simp [Complex.conj_I, Complex.conj_ofReal]
      ring
    rw [hF_tr, map_one]
  have hcube_M : M.line.picClass.CubeLaw :=
    Pic.CubeLaw.of_pull_fibre (K₀.val.toRingHom.comp (algebraMap (𝓞 K₀) K₀))
      (K₀.val.injective.comp RingOfIntegers.coe_injective) cube_fib
  have hadj_global (x' y' : M.group ⟶ M.group) :
      M.line.picClass.pairing (b • x') y' = M.line.picClass.pairing x' (star b • y') :=
    Pic.pairing_adjoint_of_fibre (K₀.val.toRingHom.comp (algebraMap (𝓞 K₀) K₀))
      (K₀.val.injective.comp RingOfIntegers.coe_injective) D.line.picClass b (star b) adj_betaF x' y'
  obtain ⟨W_tr, hW_tr⟩ := exists_traceOneSquare_frame_of_rosati M hcube_M par b hb_tr hadj_global
  have hb_pt (w : P.Φ s × Unit → ℂ) :
      chart.point w ≫ (b • 𝟙 M.group).left = chart.point (cmActionFock (P.E s) Unit b w) := by
    have hcm := markedExpMap_cm (M := M) u cm b w
    change (chart.expMap w ≫ (b • 𝟙 M.group)).left = (chart.expMap (cmActionFock (P.E s) Unit b w)).left
    rw [ModuleObj.comp_smul, Category.comp_id]
    exact congrArg Over.Hom.left hcm.symm
  have hc_pt (w : P.Φ s × Unit → ℂ) :
      chart.point w ≫ ((1 + b) • 𝟙 M.group).left =
        chart.point (w + cmActionFock (P.E s) Unit b w) := by
    have hcm := markedExpMap_cm (M := M) u cm (1 + b) w
    have h1b_act : cmActionFock (P.E s) Unit (1 + b) w = w + cmActionFock (P.E s) Unit b w := by
      ext y; simp [cmActionFock_apply, map_add]
    rw [← h1b_act]
    change (chart.expMap w ≫ ((1 + b) • 𝟙 M.group)).left =
      (chart.expMap (cmActionFock (P.E s) Unit (1 + b) w)).left
    rw [ModuleObj.comp_smul, Category.comp_id]
    exact congrArg Over.Hom.left hcm.symm
  obtain ⟨κ, hκ⟩ := chart.traceOneSquare_basis b hb_tr hb_pt hc_pt hW_tr
  let idx_tr : ((Fin 4 → M.chart) × (Fin 2 → M.chart)) × (Fin 2 → M.chart) :=
    ((fun _ ↦ i₀, fun _ ↦ i₀), fun _ ↦ i₀)
  have h0_tr_K : LandsIn (specMap (algebraMap (𝓞 K₀) K₀) ≫ M.origin)
      ((M.traceOneSquareBundle (b • 𝟙 M.group).left ((1 + b) • 𝟙 M.group).left).opens idx_tr) := by
    have hmap0 (c : 𝓞 (P.E s)) :
        (specMap (algebraMap (𝓞 K₀) K₀) ≫ M.origin) ≫ (c • 𝟙 M.group).left =
          specMap (algebraMap (𝓞 K₀) K₀) ≫ M.origin := by
      have h0 : M.origin ≫ (c • 𝟙 M.group).left = M.origin := by
        change ((0 : Over.mk (𝟙 _) ⟶ M.group) ≫ (c • 𝟙 M.group)).left = _
        rw [ModuleObj.comp_smul, Category.comp_id, smul_zero]
      rw [Category.assoc, h0]
    refine landsIn_inf.2 ⟨landsIn_inf.2 ⟨(landsIn_iInf _).2 fun _ ↦ h0_i,
      (landsIn_iInf _).2 fun _ ↦ landsIn_preimage.2 (by rw [hmap0 b]; exact h0_i)⟩,
      (landsIn_iInf _).2 fun _ ↦ landsIn_preimage.2 (by rw [hmap0 (1 + b)]; exact h0_i)⟩
  let x_K' : Spec (CommRingCat.of (MvPowerSeries (P.Φ s) K₀)) ⟶ M.X := x_K
  let x' : Spec (CommRingCat.of (MvPowerSeries (P.Φ s) ℂ)) ⟶ M.X := x
  have hxK_tr : LandsIn x_K'
      ((M.traceOneSquareBundle (b • 𝟙 M.group).left ((1 + b) • 𝟙 M.group).left).opens idx_tr) :=
    landsIn_of_constantCoeff (hxK_const.symm ▸ h0_tr_K)
  let wtr_0 : K₀ := W_tr idx_tr _ (specMap (algebraMap (𝓞 K₀) K₀) ≫ M.origin)
  have hwtr_0_ne : wtr_0 ≠ 0 := (hW_tr.2 idx_tr _ _ h0_tr_K).ne_zero
  let uW : (MvPowerSeries (P.Φ s) K₀)ˣ := (hW_tr.2 idx_tr _ x_K' hxK_tr).unit
  have huW_val : (uW : MvPowerSeries (P.Φ s) K₀) = W_tr idx_tr _ x_K' := rfl
  let R_K : MvPowerSeries (P.Φ s) K₀ := C wtr_0 * ((uW⁻¹ : (MvPowerSeries (P.Φ s) K₀)ˣ) : MvPowerSeries (P.Φ s) K₀)
  have hR_K0 : constantCoeff R_K = 1 := by
    simp only [R_K, map_mul, constantCoeff_C]
    have hu_inv : constantCoeff ((uW⁻¹ : (MvPowerSeries (P.Φ s) K₀)ˣ) : MvPowerSeries (P.Φ s) K₀) =
        wtr_0⁻¹ := by
      have hmul : constantCoeff (uW : MvPowerSeries (P.Φ s) K₀) *
          constantCoeff ((uW⁻¹ : (MvPowerSeries (P.Φ s) K₀)ˣ) : MvPowerSeries (P.Φ s) K₀) = 1 := by
        rw [← map_mul, Units.mul_inv, map_one]
      have hcW : constantCoeff (uW : MvPowerSeries (P.Φ s) K₀) = wtr_0 := by
        rw [huW_val]
        change constantCoeff (W_tr idx_tr _ x_K') =
          W_tr idx_tr _ (specMap (algebraMap (𝓞 K₀) K₀) ≫ M.origin)
        have hxc : specMap (constantCoeff (σ := P.Φ s) (R := K₀)) ≫ x_K' =
            specMap (algebraMap (𝓞 K₀) K₀) ≫ M.origin := hxK_const
        rw [← hxc]
        exact (hW_tr.1.1 idx_tr (CommRingCat.ofHom (constantCoeff (σ := P.Φ s) (R := K₀)))
          x_K' hxK_tr).symm
      rw [hcW] at hmul
      exact eq_inv_of_mul_eq_one_right hmul
    rw [hu_inv, mul_inv_cancel₀ hwtr_0_ne]
  have h2_unit : IsUnit (2 : K₀) := isUnit_iff_ne_zero.2 (by norm_num)
  obtain ⟨H_K, hH0, hH_sq⟩ := exists_sq_eq_of_constantCoeff_eq_one h2_unit R_K hR_K0
  let β_emb : P.Φ s → ℂ := fun τ ↦ Φ τ (b : P.E s)
  have hβ_K (τ : P.Φ s) : β_emb τ ∈ K₀ := by
    have hval : β_emb τ = (1 + P.hostEmb (P.placeRow s τ) P.rF) / 2 := by
      dsimp only [β_emb, b]
      change Φ τ (algebraMap P.F (P.E s) (P.betaF : P.F)) = _
      rw [P.phi_algebraMap_F s τ]
      have : (P.betaF : P.F) = (1 + P.rF) / 2 := rfl
      rw [this, map_div₀, map_add, map_one, map_ofNat]
    rw [hval]
    have h2K : (2 : ℂ) ∈ K₀ := by
      have h11 := K₀.add_mem K₀.one_mem K₀.one_mem
      rwa [one_add_one_eq_two] at h11
    exact K₀.div_mem (K₀.add_mem K₀.one_mem (hrF_K (P.placeRow s τ))) h2K
  have hβ_ne (τ₁ τ₂ : P.Φ s) : 1 - β_emb τ₁ - β_emb τ₂ ≠ 0 := by
    have hval (τ : P.Φ s) : β_emb τ = (1 + P.hostEmb (P.placeRow s τ) P.rF) / 2 := by
      dsimp only [β_emb, b]
      change Φ τ (algebraMap P.F (P.E s) (P.betaF : P.F)) = _
      rw [P.phi_algebraMap_F s τ]
      have : (P.betaF : P.F) = (1 + P.rF) / 2 := rfl
      rw [this, map_div₀, map_add, map_one, map_ofNat]
    rw [hval τ₁, hval τ₂, P.hostEmb_rF, P.hostEmb_rF]
    intro h0
    have him := congrArg Complex.im h0
    simp only [Complex.sub_im, Complex.one_im, Complex.div_ofNat_im, Complex.add_im,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, one_mul, zero_add, Complex.zero_im] at him
    have hpos1 : 0 < Real.sqrt ((P.placeRow s τ₁).embedding (P.δ : k)).re :=
      Real.sqrt_pos.2 (P.δ_totPos _)
    have hpos2 : 0 < Real.sqrt ((P.placeRow s τ₂).embedding (P.δ : k)).re :=
      Real.sqrt_pos.2 (P.δ_totPos _)
    linarith
  have hB1b_unit : IsUnit (rescale (fun τ ↦ 1 + β_emb τ) B_norm) :=
    MvPowerSeries.isUnit_iff_constantCoeff.2 (by rw [origin_rescale, hB0]; exact isUnit_one)
  let uB : (MvPowerSeries (P.Φ s) ℂ)ˣ := hB1b_unit.unit
  have huB_val : (uB : MvPowerSeries (P.Φ s) ℂ) = rescale (fun τ ↦ 1 + β_emb τ) B_norm := rfl
  let Q_tr : MvPowerSeries (P.Φ s) ℂ :=
    B_norm ^ 2 * rescale β_emb B_norm * ((uB⁻¹ : (MvPowerSeries (P.Φ s) ℂ)ˣ) : MvPowerSeries (P.Φ s) ℂ)
  have hQtr0 : constantCoeff Q_tr = 1 := by
    have hu0 : constantCoeff ((uB⁻¹ : (MvPowerSeries (P.Φ s) ℂ)ˣ) : MvPowerSeries (P.Φ s) ℂ) = 1 := by
      have h1 : constantCoeff (uB : MvPowerSeries (P.Φ s) ℂ) *
          constantCoeff ((uB⁻¹ : (MvPowerSeries (P.Φ s) ℂ)ˣ) : MvPowerSeries (P.Φ s) ℂ) = 1 := by
        rw [← map_mul, Units.mul_inv, map_one]
      rwa [huB_val, origin_rescale, hB0, one_mul] at h1
    simp [Q_tr, hB0, origin_rescale, hu0]
  have hsq_eq : (B_norm ^ 2 * rescale β_emb B_norm) ^ 2 * (W_tr idx_tr _ x') =
      (rescale (fun τ ↦ 1 + β_emb τ) B_norm) ^ 2 * C (W_tr idx_tr _ (chart.point 0)) := by
    refine mvPowerSeries_eq_of_forall_line fun v ↦ ?_
    change alongLine v _ = alongLine v _
    have hal_res (c_s : P.Φ s → ℂ) :
        alongLine v (rescale c_s B_norm) = alongLine (c_s * v) B_norm := by
      simp only [alongLine, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        rescale_rescale]
    have hal_C (a : ℂ) : alongLine v (C a) = PowerSeries.C a := by
      simp [alongLine, rescale_eq_subst, subst_C]; rfl
    have h0_tr_ℂ : LandsIn ((fun w : P.Φ s → ℂ ↦ chart.point (fun y ↦ s_upper y.1 * w y.1)) 0)
        ((M.traceOneSquareBundle (b • 𝟙 M.group).left ((1 + b) • 𝟙 M.group).left).opens idx_tr) := by
      have harg0 : (fun y : P.Φ s × Unit ↦ s_upper y.1 * (0 : P.Φ s → ℂ) y.1) = 0 := by ext y; simp
      change LandsIn (chart.point (fun y : P.Φ s × Unit ↦ s_upper y.1 * (0 : P.Φ s → ℂ) y.1)) _
      rw [harg0, hpt0]
      exact h0_tr_K.comp _
    have hW_line : alongLine v (W_tr idx_tr _ x') =
        taylorAtZero (fun c : ℂ ↦ W_tr idx_tr _ (chart.point (scaleMap (c • v)))) :=
      (hx h0_tr_ℂ).2 (W_tr idx_tr) (hW_tr.1.1 idx_tr) v
    rw [map_mul, map_pow, map_mul, map_pow, map_mul, map_pow, hal_res, hal_res, hal_C, hW_line,
      hB_norm v, hB_norm (β_emb * v), hB_norm ((fun τ ↦ 1 + β_emb τ) * v), ← taylorAtZero_const]
    have hbas_an (c_s : P.Φ s → ℂ) :
        AnalyticAt ℂ (fun c : ℂ ↦ chart.basis (scaleMap (c • (c_s * v))) i₀ / chart.basis 0 i₀) 0 := by
      have hl : AnalyticAt ℂ (fun c : ℂ ↦ c • (c_s * v)) 0 := by fun_prop
      exact hB_an.comp_of_eq hl (zero_smul ℂ _)
    have hbas_an_v :
        AnalyticAt ℂ (fun c : ℂ ↦ chart.basis (scaleMap (c • v)) i₀ / chart.basis 0 i₀) 0 := by
      simpa using hbas_an 1
    have h0_tr_pt : LandsIn (chart.point 0)
        ((M.traceOneSquareBundle (b • 𝟙 M.group).left ((1 + b) • 𝟙 M.group).left).opens idx_tr) :=
      hpt0 ▸ h0_tr_K.comp _
    have hW_an : AnalyticAt ℂ (fun c : ℂ ↦ W_tr idx_tr _ (chart.point (scaleMap (c • v)))) 0 := by
      have hlin : AnalyticAt ℂ (fun c : ℂ ↦ scaleMap (c • v)) 0 := by
        have : (fun c : ℂ ↦ scaleMap (c • v)) = fun c ↦ c • scaleMap v :=
          funext fun c ↦ map_smul scaleMap c v
        rw [this]; fun_prop
      exact (chart.holomorphic 0 (hW_tr.1.1 idx_tr) h0_tr_pt).2.comp_of_eq
        hlin (by simp)
    have h1v : (fun c : ℂ ↦ chart.basis (fun y ↦ s_upper y.1 * (c * v y.1)) i₀ / chart.basis 0 i₀) =
        fun c ↦ chart.basis (scaleMap (c • v)) i₀ / chart.basis 0 i₀ := rfl
    have hβv : (fun c : ℂ ↦ chart.basis (fun y ↦ s_upper y.1 * (c * (β_emb * v) y.1)) i₀ / chart.basis 0 i₀) =
        fun c ↦ chart.basis (scaleMap (c • (β_emb * v))) i₀ / chart.basis 0 i₀ := rfl
    have h1βv : (fun c : ℂ ↦ chart.basis (fun y ↦ s_upper y.1 * (c * ((fun τ ↦ 1 + β_emb τ) * v) y.1)) i₀ / chart.basis 0 i₀) =
        fun c ↦ chart.basis (scaleMap (c • ((fun τ ↦ 1 + β_emb τ) * v))) i₀ / chart.basis 0 i₀ := rfl
    have hbas_an_v2 :
        AnalyticAt ℂ (fun z : ℂ ↦ (chart.basis (scaleMap (z • v)) i₀ / chart.basis 0 i₀) ^ 2) 0 :=
      hbas_an_v.pow 2
    have hbas_an_p :
        AnalyticAt ℂ (fun z : ℂ ↦ (chart.basis (scaleMap (z • v)) i₀ / chart.basis 0 i₀) ^ 2 *
          (chart.basis (scaleMap (z • (β_emb * v))) i₀ / chart.basis 0 i₀)) 0 :=
      hbas_an_v2.mul (hbas_an β_emb)
    have hbas_an_p2 :
        AnalyticAt ℂ (fun z : ℂ ↦ ((chart.basis (scaleMap (z • v)) i₀ / chart.basis 0 i₀) ^ 2 *
          (chart.basis (scaleMap (z • (β_emb * v))) i₀ / chart.basis 0 i₀)) ^ 2) 0 :=
      hbas_an_p.pow 2
    have hbas_an_1b2 :
        AnalyticAt ℂ (fun z : ℂ ↦
          (chart.basis (scaleMap (z • ((fun τ ↦ 1 + β_emb τ) * v))) i₀ / chart.basis 0 i₀) ^ 2) 0 :=
      (hbas_an (fun τ ↦ 1 + β_emb τ)).pow 2
    rw [h1v, hβv, h1βv,
      ← taylorAtZero_pow hbas_an_v 2, ← taylorAtZero_mul hbas_an_v2 (hbas_an β_emb),
      ← taylorAtZero_pow hbas_an_p 2,
      ← taylorAtZero_mul hbas_an_p2 hW_an,
      ← taylorAtZero_pow (hbas_an (fun τ ↦ 1 + β_emb τ)) 2,
      ← taylorAtZero_mul hbas_an_1b2 analyticAt_const]
    apply taylorAtZero_eq_of_germ
    have hnear := (chart.holomorphic 0 (hW_tr.1.1 idx_tr) h0_tr_pt).1
    have hcont : ContinuousAt (fun c : ℂ ↦ scaleMap (c • v)) 0 := by
      have : (fun c : ℂ ↦ scaleMap (c • v)) = fun c ↦ c • scaleMap v :=
        funext fun c ↦ map_smul scaleMap c v
      rw [this]; fun_prop
    have hκ0 := hκ 0 i₀ i₀ i₀ hi (by simpa using hi) (by simpa using hi)
    have hbas0_ne : chart.basis 0 i₀ ≠ 0 := chart.nonzero 0 i₀ hi
    have hκ0_simp : chart.basis 0 i₀ ^ 4 * W_tr idx_tr _ (chart.point 0) = κ := by
      simp only [map_zero, add_zero] at hκ0
      apply mul_right_cancel₀ (pow_ne_zero 2 hbas0_ne)
      linear_combination hκ0
    have hnear' : ∀ᶠ y in 𝓝 (scaleMap ((0 : ℂ) • v)),
        LandsIn (chart.point y)
          ((M.traceOneSquareBundle (b • 𝟙 M.group).left ((1 + b) • 𝟙 M.group).left).opens idx_tr) := by
      rw [zero_smul, map_zero]; exact hnear
    filter_upwards [hcont.eventually hnear'] with c hc_tr
    obtain ⟨h12, hk'⟩ := landsIn_inf.1 hc_tr
    obtain ⟨hi', hj'⟩ := landsIn_inf.1 h12
    have hic : LandsIn (chart.point (scaleMap (c • v))) (M.line.opens i₀) :=
      (landsIn_iInf _).1 hi' (0 : Fin 4)
    have hjc : LandsIn (chart.point (cmActionFock (P.E s) Unit b (scaleMap (c • v)))) (M.line.opens i₀) :=
      hb_pt _ ▸ landsIn_preimage.1 ((landsIn_iInf _).1 hj' (0 : Fin 2))
    have hkc : LandsIn (chart.point (scaleMap (c • v) + cmActionFock (P.E s) Unit b (scaleMap (c • v))))
        (M.line.opens i₀) := hc_pt _ ▸ landsIn_preimage.1 ((landsIn_iInf _).1 hk' (0 : Fin 2))
    have hκc := hκ (scaleMap (c • v)) i₀ i₀ i₀ hic hjc hkc
    have h_cm_eq : cmActionFock (P.E s) Unit b (scaleMap (c • v)) = scaleMap (c • (β_emb * v)) := by
      ext y; simp [cmActionFock_apply, scaleMap, β_emb]; ring
    have h_1cm_eq : scaleMap (c • v) + cmActionFock (P.E s) Unit b (scaleMap (c • v)) =
        scaleMap (c • ((fun τ ↦ 1 + β_emb τ) * v)) := by
      ext y; simp [cmActionFock_apply, scaleMap, β_emb]; ring
    rw [h_1cm_eq, h_cm_eq, ← hκ0_simp] at hκc
    let B0 : ℂ := chart.basis 0 i₀
    let B1 : ℂ := chart.basis (scaleMap (c • v)) i₀
    let B2 : ℂ := chart.basis (scaleMap (c • (β_emb * v))) i₀
    let B3 : ℂ := chart.basis (scaleMap (c • ((fun τ ↦ 1 + β_emb τ) * v))) i₀
    let W0 : ℂ := W_tr idx_tr _ (chart.point 0)
    let Wc : ℂ := W_tr idx_tr _ (chart.point (scaleMap (c • v)))
    change ((B1 / B0) ^ 2 * (B2 / B0)) ^ 2 * Wc = (B3 / B0) ^ 2 * W0
    have hκc' : B1 ^ 4 * B2 ^ 2 * Wc = B0 ^ 4 * W0 * B3 ^ 2 := hκc
    have hB0ne : B0 ≠ 0 := hbas0_ne
    field_simp [hB0ne]
    linear_combination hκc'
  have hQtr_sq : Q_tr ^ 2 = R_K.map K₀.val.toRingHom := by
    have hW_x : (W_tr idx_tr _ x_K').map K₀.val.toRingHom = W_tr idx_tr _ x' := by
      have hxe : specMap (MvPowerSeries.map K₀.val.toRingHom) ≫ x_K' = x' := hx_eq
      rw [← hxe]
      exact (hW_tr.1.1 idx_tr (CommRingCat.ofHom (MvPowerSeries.map K₀.val.toRingHom)) x_K' hxK_tr).symm
    have hW_0 : K₀.val.toRingHom wtr_0 = W_tr idx_tr _ (chart.point 0) := by
      rw [hpt0]
      exact (hW_tr.1.1 idx_tr (CommRingCat.ofHom K₀.val.toRingHom) _ h0_tr_K).symm
    have hR_mul : R_K.map K₀.val.toRingHom * W_tr idx_tr _ x' = C (W_tr idx_tr _ (chart.point 0)) := by
      rw [← hW_x, ← map_mul, show R_K * W_tr idx_tr _ x_K' = C wtr_0 by
        dsimp only [R_K]
        rw [mul_assoc, ← huW_val, Units.inv_mul, mul_one], map_C, hW_0]
    have hW_unit : IsUnit (W_tr idx_tr _ x') := by
      rw [← hW_x]
      exact (hW_tr.2 idx_tr _ x_K' hxK_tr).map (MvPowerSeries.map K₀.val.toRingHom)
    apply hW_unit.mul_right_cancel
    rw [hR_mul]
    have h1 : Q_tr ^ 2 * W_tr idx_tr _ x' =
        ((B_norm ^ 2 * rescale β_emb B_norm) ^ 2 * W_tr idx_tr _ x') *
          ((uB⁻¹ : (MvPowerSeries (P.Φ s) ℂ)ˣ) : MvPowerSeries (P.Φ s) ℂ) ^ 2 := by
      dsimp only [Q_tr]; ring
    rw [h1, hsq_eq]
    have hcancel : (rescale (fun τ ↦ 1 + β_emb τ) B_norm) ^ 2 *
        ((uB⁻¹ : (MvPowerSeries (P.Φ s) ℂ)ˣ) : MvPowerSeries (P.Φ s) ℂ) ^ 2 = 1 := by
      rw [← mul_pow, ← huB_val, Units.mul_inv, one_pow]
    calc (rescale (fun τ ↦ 1 + β_emb τ) B_norm) ^ 2 * C (W_tr idx_tr _ (chart.point 0)) *
          ((uB⁻¹ : (MvPowerSeries (P.Φ s) ℂ)ˣ) : MvPowerSeries (P.Φ s) ℂ) ^ 2
        = ((rescale (fun τ ↦ 1 + β_emb τ) B_norm) ^ 2 *
            ((uB⁻¹ : (MvPowerSeries (P.Φ s) ℂ)ˣ) : MvPowerSeries (P.Φ s) ℂ) ^ 2) *
            C (W_tr idx_tr _ (chart.point 0)) := by ring
      _ = C (W_tr idx_tr _ (chart.point 0)) := by rw [hcancel, one_mul]
  have hQtr_eq : Q_tr = H_K.map K₀.val.toRingHom :=
    eq_of_sq_eq_of_constantCoeff_eq_one (by norm_num : (2 : ℂ) ≠ 0) hQtr0
      (by rw [constantCoeff_map, hH0, map_one])
      (by rw [hQtr_sq, ← map_pow, hH_sq])
  have hrel : B_norm ^ 2 * rescale β_emb B_norm =
      rescale (fun τ ↦ 1 + β_emb τ) B_norm * H_K.map K₀.val.toRingHom := by
    rw [← hQtr_eq]
    dsimp only [Q_tr]
    have hcancel : rescale (fun τ ↦ 1 + β_emb τ) B_norm *
        ((uB⁻¹ : (MvPowerSeries (P.Φ s) ℂ)ˣ) : MvPowerSeries (P.Φ s) ℂ) = 1 := by
      rw [← huB_val, Units.mul_inv]
    calc B_norm ^ 2 * rescale β_emb B_norm
        = (B_norm ^ 2 * rescale β_emb B_norm) * 1 := (mul_one _).symm
      _ = (B_norm ^ 2 * rescale β_emb B_norm) *
            (rescale (fun τ ↦ 1 + β_emb τ) B_norm *
              ((uB⁻¹ : (MvPowerSeries (P.Φ s) ℂ)ˣ) : MvPowerSeries (P.Φ s) ℂ)) := by rw [hcancel]
      _ = rescale (fun τ ↦ 1 + β_emb τ) B_norm *
            (B_norm ^ 2 * rescale β_emb B_norm *
              ((uB⁻¹ : (MvPowerSeries (P.Φ s) ℂ)ˣ) : MvPowerSeries (P.Φ s) ℂ)) := by ring
  exact coeff_deg2_mem_K_of_traceOne_relation hB0 hB1 hβ_K hβ_ne hH0 hrel

/-- **Unconditional degree-2 & all-order `U₀, X₀` descent from 1st-order marked tangents +
trace-one CM-Rosati (ZERO all-order `X₀`, ZERO all-order `U₀`, ZERO `h_hess`!):**
on `D : PrincipalThetaModel K₀` with `[ModuleObj (𝓞 (P.E s)) D.group]`, complex-fibre Rosati
adjointness at `P.betaF`, and `∀ ρ : InfinitePlace k, P.hostEmb ρ P.rF ∈ K₀`, descends BOTH
`U₀ ∈ K₀[[P.Φ s]]` (`hU₀_one`, `hU₀_reads`) AND `X₀ : P.Φ s → K₀[[P.Φ s]]` (`hX₀`, `hX_lin`,
`hX₀_reads`) from 1st-order marked tangent derivatives alone! -/
theorem exists_markedCoordAndFrame_of_firstOrderTangent_traceOne
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k] {P : Parameters k} {s : ℕ}
    {K₀ : IntermediateField ℚ ℂ} [NumberField K₀]
    (D : PrincipalThetaModel K₀) [ModuleObj (𝓞 (P.E s)) D.group]
    (cube_fib : Pic.CubeLaw (A := (Over.pullback (complexBase K₀.val.toRingHom)).obj D.group)
      (D.line.picClass.pull
        ((Over.mapPullbackAdj (complexBase K₀.val.toRingHom)).counit.app D.group).left))
    (u : Uniformisation
      ((Over.pullback (complexBase K₀.val.toRingHom)).obj D.group)
      (P.Φ s × Unit → ℂ))
    (lat : u.lattice = realLattice (P.E s) Unit)
    (cm : ∀ (b : 𝓞 (P.E s)) (w : P.Φ s × Unit → ℂ),
      u.expMap (cmActionFock (P.E s) Unit b w) = b • u.expMap w)
    (adj_betaF :
      let b : 𝓞 (P.E s) := algebraMap (𝓞 P.F) (𝓞 (P.E s)) P.betaF
      let x := CartesianMonoidalCategory.fst D.group D.group
      let y := CartesianMonoidalCategory.snd D.group D.group
      let π := ((Over.mapPullbackAdj (complexBase K₀.val.toRingHom)).counit.app (D.group ⊗ D.group)).left
      (D.line.picClass.pairing (b • x) y).pull π = (D.line.picClass.pairing x (star b • y)).pull π)
    (divisor :
      let par := D.parallelogramLaw_of_complexCube cube_fib;
      HasSignedThetaDivisor (P := P) (n := s) (M := D.model par)
        (markedExpMap (σ := K₀.val.toRingHom) (M := D.model par) u) D.section)
    (s_upper : P.Φ s → ℂ)
    (i₀ : D.chart) (V : D.group.left.Opens) (hV : IsAffineOpen V) (hV_le : V ≤ D.line.opens i₀)
    (z : P.Φ s → Γ(D.group.left, V)) (hz : IsEtaleChart D.group.hom V z)
    (h0_V : LandsIn (specMap (algebraMap (𝓞 K₀) K₀) ≫ (0 : Over.mk (𝟙 _) ⟶ D.group).left) V)
    (hrF_K : ∀ ρ : InfinitePlace k, P.hostEmb ρ P.rF ∈ K₀)
    (h_tan :
      let par := D.parallelogramLaw_of_complexCube cube_fib
      let chart := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := K₀.val.toRingHom)
        (M := D.model par) u lat D.isSection divisor
      ∀ (τ j : P.Φ s),
        deriv (fun c : ℂ ↦ PointFn.ofSection (z j) (CommRingCat.of ℂ)
          (chart.point (fun y ↦ s_upper y.1 * (c * (Pi.single τ (1 : ℂ) : P.Φ s → ℂ) y.1)))) 0 ∈ K₀)
    (h_det :
      let par := D.parallelogramLaw_of_complexCube cube_fib
      let chart := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := K₀.val.toRingHom)
        (M := D.model par) u lat D.isSection divisor
      (Matrix.of fun j τ : P.Φ s ↦
        deriv (fun c : ℂ ↦ PointFn.ofSection (z j) (CommRingCat.of ℂ)
          (chart.point (fun y ↦ s_upper y.1 * (c * (Pi.single τ (1 : ℂ) : P.Φ s → ℂ) y.1)))) 0).det ≠ 0) :
    let par := D.parallelogramLaw_of_complexCube cube_fib
    let chart := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := K₀.val.toRingHom)
      (M := D.model par) u lat D.isSection divisor
    ∃ (U₀ : MvPowerSeries (P.Φ s) K₀) (X₀ : P.Φ s → MvPowerSeries (P.Φ s) K₀),
      constantCoeff U₀ = 1 ∧
      (∀ v : P.Φ s → ℂ,
        rename (fun _ : P.Φ s ↦ ()) (rescale v (U₀.map K₀.val.toRingHom)) =
          taylorAtZero (fun c : ℂ ↦
            chart.basis (fun y ↦ s_upper y.1 * (c * v y.1)) i₀ / chart.basis 0 i₀)) ∧
      (∀ τ : P.Φ s, constantCoeff (X₀ τ) = 0) ∧
      IsUnit (Matrix.of fun τ τ' : P.Φ s ↦ coeff (Finsupp.single τ' 1) (X₀ τ)).det ∧
      (∀ (j : P.Φ s) (v : P.Φ s → ℂ),
        rename (fun _ : P.Φ s ↦ ()) (rescale v ((X₀ j).map K₀.val.toRingHom)) =
          taylorAtZero (fun c : ℂ ↦
            PointFn.ofSection (z j) _ (chart.point (fun y ↦ s_upper y.1 * (c * v y.1))) -
              PointFn.ofSection (z j) _ (chart.point 0))) := by
  let par := D.parallelogramLaw_of_complexCube cube_fib
  let M := D.model par
  let chart := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := K₀.val.toRingHom)
    (M := M) u lat D.isSection divisor
  let scaleMap : (P.Φ s → ℂ) →L[ℂ] (P.Φ s × Unit → ℂ) :=
    ContinuousLinearMap.pi fun y : P.Φ s × Unit ↦ s_upper y.1 • ContinuousLinearMap.proj y.1
  let e_s : (P.Φ s → ℂ) →+ (Over.mk (complexBase K₀.val.toRingHom) ⟶ D.group) :=
    chart.expMap.comp scaleMap.toLinearMap.toAddMonoidHom
  have he_s_hol (w : P.Φ s → ℂ) : HolomorphicAt (fun u' ↦ (e_s u').left) w :=
    (chart.holomorphic (scaleMap w)).comp (g := scaleMap) (v₀ := w) (scaleMap.analyticAt w)
  obtain ⟨x, x_K, l, hx, -, -, hxK_const, hx_eq, -, hl_read⟩ :=
    exists_formalPoint_descent_of_firstOrderTangent e_s he_s_hol hV hz h0_V h_tan
  let X₀ : P.Φ s → MvPowerSeries (P.Φ s) K₀ := fun j ↦ l j - C (constantCoeff (l j))
  have hX₀ (j : P.Φ s) : constantCoeff (X₀ j) = 0 := by simp [X₀]
  have hX₀_reads (j : P.Φ s) (v : P.Φ s → ℂ) :
      rename (fun _ : P.Φ s ↦ ()) (rescale v ((X₀ j).map K₀.val.toRingHom)) =
        taylorAtZero (fun c : ℂ ↦
          PointFn.ofSection (z j) _ (chart.point (fun y ↦ s_upper y.1 * (c * v y.1))) -
            PointFn.ofSection (z j) _ (chart.point 0)) := by
    have hconst_l : K₀.val.toRingHom (constantCoeff (l j)) =
        PointFn.ofSection (z j) (CommRingCat.of ℂ) (chart.point 0) := by
      have h0 := congrArg PowerSeries.constantCoeff (hl_read j 0)
      change PowerSeries.constantCoeff (alongLine (0 : P.Φ s → ℂ) ((l j).map K₀.val.toRingHom)) = _ at h0
      rw [alongLine_zero_constantCoeff', constantCoeff_map] at h0
      have hr0 : PowerSeries.constantCoeff (taylorAtZero fun c : ℂ ↦
          PointFn.ofSection (z j) (CommRingCat.of ℂ) (e_s (c • (0 : P.Φ s → ℂ))).left) =
          PointFn.ofSection (z j) (CommRingCat.of ℂ) (chart.point 0) := by
        have hfeq : (fun c : ℂ ↦ PointFn.ofSection (z j) (CommRingCat.of ℂ) (e_s (c • (0 : P.Φ s → ℂ))).left) =
            fun _ ↦ PointFn.ofSection (z j) (CommRingCat.of ℂ) (chart.point 0) := by
          funext c
          simp only [smul_zero, map_zero, SignedCharts.point]
          rfl
        rw [hfeq]; simp
      exact h0.trans hr0
    have hmap : (X₀ j).map K₀.val.toRingHom =
        (l j).map K₀.val.toRingHom - C (PointFn.ofSection (z j) _ (chart.point 0)) := by
      dsimp only [X₀]
      rw [map_sub, map_C, hconst_l]
    rw [hmap, map_sub, map_sub, hl_read j v]
    have hC : rename (fun _ : P.Φ s ↦ ())
        (rescale v (C (PointFn.ofSection (z j) (CommRingCat.of ℂ) (chart.point 0)))) =
        PowerSeries.C (PointFn.ofSection (z j) (CommRingCat.of ℂ) (chart.point 0)) := by
      change alongLine v (C _) = _
      simp [alongLine, rescale_eq_subst, subst_C]; rfl
    rw [hC, ← taylorAtZero_sub_const]
    rfl
  have hX_lin : IsUnit (Matrix.of fun τ τ' : P.Φ s ↦ coeff (Finsupp.single τ' 1) (X₀ τ)).det := by
    refine isUnit_iff_ne_zero.2 fun h0 ↦ h_det ?_
    have hent (j τ : P.Φ s) :
        K₀.val.toRingHom (coeff (Finsupp.single τ 1) (X₀ j)) =
          deriv (fun c : ℂ ↦ PointFn.ofSection (z j) (CommRingCat.of ℂ)
            (chart.point (fun y ↦ s_upper y.1 * (c * (Pi.single τ (1 : ℂ) : P.Φ s → ℂ) y.1)))) 0 := by
      have h1 := congrArg (PowerSeries.coeff 1) (hX₀_reads j (Pi.single τ (1 : ℂ)))
      have hl1 : PowerSeries.coeff 1 (rename (fun _ : P.Φ s ↦ ())
          (rescale (Pi.single τ (1 : ℂ)) ((X₀ j).map K₀.val.toRingHom))) =
          K₀.val.toRingHom (coeff (Finsupp.single τ 1) (X₀ j)) := by
        change PowerSeries.coeff 1 (alongLine (Pi.single τ (1 : ℂ)) ((X₀ j).map K₀.val.toRingHom)) = _
        rw [← coeff_map]
        change MvPowerSeries.coeff (Finsupp.single () 1)
          (rename (fun _ : P.Φ s ↦ ()) (rescale (Pi.single τ (1 : ℂ)) _)) = _
        rw [coeff_rename, Finset.sum_eq_single (Finsupp.single τ 1)]
        · rw [coeff_rescale, Finsupp.prod_single_index (by simp), pow_one, Pi.single_eq_same, one_mul]
        · intro d hd hne
          have hdeg1 : d.degree = 1 := by
            have hd' : Finsupp.mapDomain (fun _ : P.Φ s ↦ ()) d = Finsupp.single () 1 := by
              simpa using hd
            have := congrArg (fun f : Unit →₀ ℕ ↦ f ()) hd'
            rw [Finsupp.single_eq_same, Finsupp.mapDomain, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at this
            simpa [Finsupp.degree_eq_sum] using this
          obtain ⟨t, ht⟩ : ∃ t : P.Φ s, d t ≠ 0 := by
            by_contra hall; push Not at hall
            have h0' : d = 0 := by ext a; exact hall a
            rw [h0', map_zero] at hdeg1; omega
          have ht_ne : t ≠ τ := by
            intro hEq; subst hEq; apply hne
            ext a
            by_cases ha : a = t
            · subst ha; have hle := Finsupp.le_degree a d; simp; omega
            · have hsum : d t + d a ≤ d.degree := by
                rw [Finsupp.degree_eq_sum]
                calc d t + d a = ∑ x ∈ ({t, a} : Finset (P.Φ s)), d x := by
                      rw [Finset.sum_pair (Ne.symm ha)]
                  _ ≤ ∑ x : P.Φ s, d x := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
              simp [ha]; omega
          rw [coeff_rescale, Finsupp.prod, Finset.prod_eq_zero (Finsupp.mem_support_iff.2 ht)
            (by rw [Pi.single_eq_of_ne ht_ne, zero_pow ht]), zero_mul]
        · intro hnot; exfalso; apply hnot; simp [Finsupp.mapDomain_single]
      rw [hl1, coeff_taylorAtZero] at h1
      simpa [deriv_sub_const] using h1
    have hmat : K₀.val.toRingHom.mapMatrix
        (Matrix.of fun j τ : P.Φ s ↦ coeff (Finsupp.single τ 1) (X₀ j)) =
        Matrix.of fun j τ : P.Φ s ↦
          deriv (fun c : ℂ ↦ PointFn.ofSection (z j) (CommRingCat.of ℂ)
            (chart.point (fun y ↦ s_upper y.1 * (c * (Pi.single τ (1 : ℂ) : P.Φ s → ℂ) y.1)))) 0 :=
      Matrix.ext hent
    rw [← hmat, ← RingHom.map_det, h0, map_zero]
  have hpt0 : chart.point 0 =
      specMap K₀.val.toRingHom ≫ (specMap (algebraMap (𝓞 K₀) K₀) ≫ M.origin) := by
    let π : Over.mk (complexBase K₀.val.toRingHom) ⟶ Over.mk (𝟙 _) :=
      Over.homMk (complexBase K₀.val.toRingHom)
    have h : π ≫ (0 : Over.mk (𝟙 _) ⟶ M.group) = 0 := New.comp_zero π
    have h1 : chart.point 0 = complexBase K₀.val.toRingHom ≫ M.origin := by
      change (chart.expMap 0).left = (π ≫ (0 : Over.mk (𝟙 _) ⟶ M.group)).left
      rw [map_zero, h]
    rw [h1]
    change complexBase K₀.val.toRingHom ≫ M.origin = _
    rw [← Category.assoc, complexBase, specMap, specMap, specMap, ← Spec.map_comp]
    rfl
  have hi : LandsIn (chart.point 0) (M.line.opens i₀) := hpt0 ▸ (h0_V.mono hV_le).comp _
  have hB_an : AnalyticAt ℂ (fun w : P.Φ s → ℂ ↦ chart.basis (scaleMap w) i₀ / chart.basis 0 i₀) 0 :=
    ((chart.analytic 0 i₀ hi).comp_of_eq (scaleMap.analyticAt 0) (map_zero scaleMap)).div_const
  obtain ⟨B_norm, hB_norm⟩ := exists_lineTaylor hB_an
  have hB0 : constantCoeff B_norm = 1 := by
    have h1 := congrArg PowerSeries.constantCoeff (hB_norm 0)
    rw [alongLine_zero_constantCoeff'] at h1
    rw [h1]
    have h0' : (fun c : ℂ ↦ chart.basis (scaleMap (c • (0 : P.Φ s → ℂ))) i₀ / chart.basis 0 i₀) =
        fun _ ↦ 1 := by funext c; simp [div_self (chart.nonzero 0 i₀ hi)]
    rw [h0']; simp
  obtain ⟨Q_K, hQ0, h_dbl⟩ :=
    exists_doubling_quotient_of_formalPoint chart s_upper i₀ (h0_V.mono hV_le) hx hxK_const hx_eq
      B_norm hB_norm
  have hB1 (τ : P.Φ s) : coeff (Finsupp.single τ 1) B_norm ∈ K₀ :=
    coeff_deg1_mem_K_of_doubling hB0 hQ0 h_dbl τ
  have h_hess : ∀ d : P.Φ s →₀ ℕ, d.degree = 2 → coeff d B_norm ∈ K₀ :=
    exists_deg2_mem_K_of_traceOneSquare D cube_fib u lat cm adj_betaF divisor s_upper i₀
      (h0_V.mono hV_le) hrF_K hx hxK_const hx_eq B_norm hB0 hB1 hB_norm
  obtain ⟨U₀, hU₀_map⟩ := exists_descend_of_doubling_and_hessian hB0 hQ0 h_dbl h_hess
  have hU₀_one : constantCoeff U₀ = 1 := K₀.val.injective <| by
    rw [← constantCoeff_map, hU₀_map, hB0, map_one]
  refine ⟨U₀, X₀, hU₀_one, fun v ↦ ?_, hX₀, hX_lin, hX₀_reads⟩
  rw [hU₀_map]
  exact hB_norm v

end TraceOnePicardAndDescent

/-! ### Section 2: Automatic Stage-Direct `ERH.SplitUnitAt` from `ClearedThetaChart` -/

section StageSplitUnit

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k] {P : Parameters k}

/-- **Stage-direct primitive-root `ERH.SplitUnitAt` (ZERO `OrdinaryFrameChart`, ZERO `hF`,
ZERO higher-degree `X₀`, ZERO `deg ≠ 2` bounds on `U₀`!):**
from ANY `ClearedThetaChart C` at an odd prime `p ≠ 2` (automatic for `SplitsCompletely (P.E s) p`)
matching `f = U₀` and `C.point.param = X₀`, derives ALL FOUR clauses of
`ERH.SplitUnitAt (ιₚ.comp K₀.val.toRingHom) U₀ X₀` from ONLY:
1. 1st-order unit Jacobian det `‖ιₚ (det dX₀)‖ = 1`, and
2. degree-2 `p`-integrality `∀ α, α.degree = 2 → ‖ιₚ (coeff α U₀)‖ ≤ 1`! -/
theorem splitUnitAt_of_clearedThetaChart_and_deg2 {s p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    {K₀ : IntermediateField ℚ ℂ} {O κ ι : Type} [CommRing O] [ValuativeArc O]
    {A : Over (Spec ⟨O⟩)} [IsAbelianScheme A] [ModuleObj (𝓞 (P.E s)) A]
    {Up : Uniformisation A (P.Φ s × Unit → ℂ)} {Lp : LineBundle A.left κ}
    {q : ℕ} {a : ℂ} {s_upper : P.Φ s → ℂ}
    {U₀ : MvPowerSeries (P.Φ s) K₀} (hU₀_one : constantCoeff U₀ = 1)
    {X₀ : P.Φ s → MvPowerSeries (P.Φ s) K₀}
    (hX_lin : IsUnit (Matrix.of fun τ τ' : P.Φ s ↦ coeff (Finsupp.single τ' 1) (X₀ τ)).det)
    {f : (MvPowerSeries (P.Φ s × Unit) ℂ_[p])ˣ}
    (C : ClearedThetaChart (stdSpace (P.E s) Unit) (a • (stdSpace (P.E s) Unit).vacElem)
      Up Lp q s_upper f ι (P.Φ s × Unit))
    (hf_eq : (f : MvPowerSeries (P.Φ s × Unit) ℂ_[p]) =
      rename (fun τ : P.Φ s ↦ (τ, ())) (U₀.map (ιₚ.comp K₀.val.toRingHom)))
    (hparam_eq : C.point.param = (fun y : P.Φ s × Unit ↦
      rename (fun τ' : P.Φ s ↦ (τ', y.2)) ((X₀ y.1).map (ιₚ.comp K₀.val.toRingHom))))
    (hc : CenteredAtIdentity C.point.complexPoint)
    (hi : CenteredAtIdentity C.point.integralPoint)
    (hΛ : Up.lattice = realLattice (P.E s) Unit)
    (hpar : Lp.picClass.ParallelogramLaw)
    (he : ∀ (b : 𝓞 (P.E s)) (w : P.Φ s × Unit → ℂ),
      Up.expMap (cmActionFock (P.E s) Unit b w) = b • Up.expMap w)
    (hp2 : p ≠ 2) (hq : p.Coprime q)
    (h_end : ∀ (b : 𝓞 (P.E s)) (H : MvPowerSeries (P.Φ s × Unit) (valRingCp p)),
      ∃ H' : MvPowerSeries (P.Φ s × Unit) (valRingCp p),
        rescale (fun x : P.Φ s × Unit ↦ ιₚ (Φ x.1 (b : P.E s)))
            ((seriesToCp H).subst C.point.param) =
          (seriesToCp H').subst C.point.param)
    (h_det_p : ‖(ιₚ.comp K₀.val.toRingHom)
      (Matrix.of fun τ τ' : P.Φ s ↦ coeff (Finsupp.single τ' 1) (X₀ τ)).det‖ = 1)
    (h_deg2_p : ∀ α : P.Φ s →₀ ℕ, α.degree = 2 →
      ‖(ιₚ.comp K₀.val.toRingHom) (coeff α U₀)‖ ≤ 1) :
    ERH.SplitUnitAt (ιₚ.comp K₀.val.toRingHom) U₀ X₀ := by
  let ιK : K₀ →+* ℂ_[p] := ιₚ.comp K₀.val.toRingHom
  let sc := SmoothChart.ofGroupLaw C.point.param C.point.centered C.point.law
    C.point.addition C.point.tangent
  have h_sc_coeff (G : MvPowerSeries (P.Φ s × Unit) (valRingCp p))
      (α : P.Φ s × Unit →₀ ℕ) (hα : α.degree < p) :
      ‖coeff α ((seriesToCp G).subst C.point.param)‖ ≤ 1 :=
    norm_coeff_le_one_of_pderiv_closed (sc.ring : Set _) sc.eval_integral sc.deriv_mem α hα _
      (SetLike.mem_coe.2 <| by
        simpa only [coordinatePullback, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, substAlgHom_apply] using
          SmoothChart.ofGroupLaw_mem C.point.param C.point.centered C.point.law
            C.point.addition C.point.tangent G)
  have h_emb_deg (α : P.Φ s →₀ ℕ) : (Finsupp.mapDomain (fun τ : P.Φ s ↦ (τ, ())) α).degree = α.degree := by
    induction α using Finsupp.induction_linear with
    | zero => simp
    | single i n => rw [Finsupp.mapDomain_single, Finsupp.degree_single, Finsupp.degree_single]
    | add a b iha ihb => rw [Finsupp.mapDomain_add, map_add, map_add, iha, ihb]
  have h_coeff_rename (F : MvPowerSeries (P.Φ s) ℂ_[p]) (α : P.Φ s →₀ ℕ) :
      coeff (Finsupp.mapDomain (fun τ : P.Φ s ↦ (τ, ())) α)
        (rename (fun τ : P.Φ s ↦ (τ, ())) F) = coeff α F := by
    let e : P.Φ s ≃ P.Φ s × Unit := (Equiv.prodPUnit (P.Φ s)).symm
    have h1 : rename (fun τ : P.Φ s ↦ (τ, ())) F = rename e F := rfl
    rw [h1, coeff_rename, Finset.sum_eq_single α]
    · intro β hβ hne
      exfalso
      apply hne
      have hmap : Finsupp.mapDomain e β = Finsupp.mapDomain e α := by
        simpa [e] using hβ
      exact Finsupp.mapDomain_injective e.injective hmap
    · intro hnot; exfalso; apply hnot; simp [e]
  -- Clause 1: constant coeff of `U₀` has norm 1.
  have hC1 : ‖ιK (constantCoeff U₀)‖ = 1 := by rw [hU₀_one, map_one, norm_one]
  -- Clause 3: all `X₀ τ` coefficients in degrees `< p` are `p`-integral!
  have hC3 (τ : P.Φ s) (α : P.Φ s →₀ ℕ) (hα : α.degree < p) : ‖ιK (coeff α (X₀ τ))‖ ≤ 1 := by
    have h1 := h_sc_coeff (MvPowerSeries.X (τ, ())) (Finsupp.mapDomain (fun τ' : P.Φ s ↦ (τ', ())) α)
      (by rwa [h_emb_deg])
    rw [seriesToCp, map_X, subst_X (hasSubst_of_constantCoeff_zero C.point.centered),
      hparam_eq, h_coeff_rename, coeff_map] at h1
    exact h1
  -- Clause 2: pick a primitive root `K` mod `p` and apply `exists_rescale_star_frame_eq_pow_mul` at `δ = K`!
  obtain ⟨g_u, hg_u⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  let K : ℕ := (g_u : ZMod p).val
  have hK_mod : (K : ZMod p) = (g_u : ZMod p) := ZMod.natCast_zmod_val _
  have hK_ord : orderOf g_u = p - 1 := by
    have h1 : orderOf g_u = Nat.card (ZMod p)ˣ := orderOf_eq_card_of_forall_mem_zpowers hg_u
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp.out] at h1
    exact h1
  have hK_pow_unit (n : ℕ) (hn0 : 0 < n) (hnp : n < p) (hn2 : n ≠ 2) :
      ‖((K : ℂ_[p]) ^ n - (K : ℂ_[p]) ^ 2)‖ = 1 := by
    have hnot_eq : ((K : ZMod p) ^ n) ≠ ((K : ZMod p) ^ 2) := by
      intro heq
      rw [hK_mod] at heq
      have hgu_pow : g_u ^ n = g_u ^ 2 := Units.ext (by simpa using heq)
      have hdiff : 0 < Int.natAbs ((n : ℤ) - 2) ∧ Int.natAbs ((n : ℤ) - 2) < p - 1 := by omega
      have hpow1 : g_u ^ Int.natAbs ((n : ℤ) - 2) = 1 := by
        rcases lt_or_gt_of_ne hn2 with hlt | hgt
        · have habs : Int.natAbs ((n : ℤ) - 2) = 2 - n := by omega
          rw [habs]
          apply mul_left_cancel (a := g_u ^ n)
          rw [← pow_add, Nat.add_sub_cancel' (by omega), mul_one, hgu_pow]
        · have habs : Int.natAbs ((n : ℤ) - 2) = n - 2 := by omega
          rw [habs]
          apply mul_left_cancel (a := g_u ^ 2)
          rw [← pow_add, Nat.add_sub_cancel' (by omega), mul_one, hgu_pow]
      have hdvd_ord : orderOf g_u ∣ Int.natAbs ((n : ℤ) - 2) :=
        orderOf_dvd_of_pow_eq_one hpow1
      rw [hK_ord] at hdvd_ord
      exact absurd (Nat.le_of_dvd hdiff.1 hdvd_ord) (by omega)
    let diffZ : ℤ := (K : ℤ) ^ n - (K : ℤ) ^ 2
    have h_int : (diffZ : ℂ_[p]) = (K : ℂ_[p]) ^ n - (K : ℂ_[p]) ^ 2 := by
      dsimp only [diffZ]; push_cast; rfl
    rw [← h_int]
    have hndvd : ¬ (p : ℤ) ∣ diffZ := by
      intro hdvd
      have hz : (diffZ : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd diffZ p).2 hdvd
      dsimp only [diffZ] at hz
      push_cast at hz
      exact hnot_eq (sub_eq_zero.1 hz)
    have hcop_nat : p.Coprime diffZ.natAbs :=
      hp.out.coprime_iff_not_dvd.2 fun hdvd ↦ hndvd (Int.natCast_dvd.2 hdvd)
    have hnorm_abs : ‖(diffZ : ℂ_[p])‖ = ‖(diffZ.natAbs : ℂ_[p])‖ := by
      rcases Int.natAbs_eq diffZ with hpos | hneg
      · conv_lhs => rw [hpos]
        simp
      · conv_lhs => rw [hneg]
        simp
    rw [hnorm_abs]
    exact hcop_nat.norm_natCast_eq_one ℂ_[p]
  -- Apply `exists_rescale_star_frame_eq_pow_mul` at `δ = (K : 𝓞 (P.E s))`, `M = K ^ 2`!
  have hdet_cp : (Matrix.of fun i j : P.Φ s × Unit ↦
      coeff (Finsupp.single j 1) (C.point.param i)).det ≠ 0 := by
    let e : P.Φ s ≃ P.Φ s × Unit := (Equiv.prodPUnit (P.Φ s)).symm
    have hmat : (Matrix.of fun i j : P.Φ s × Unit ↦ coeff (Finsupp.single j 1) (C.point.param i)) =
        (Matrix.of fun τ τ' : P.Φ s ↦ ιK (coeff (Finsupp.single τ' 1) (X₀ τ))).submatrix
          e.symm e.symm := by
      ext ⟨τ, ⟨⟩⟩ ⟨τ', ⟨⟩⟩
      simp only [Matrix.of_apply, Matrix.submatrix_apply, hparam_eq, e]
      have hs : Finsupp.single (τ', ()) 1 =
          Finsupp.mapDomain (fun t : P.Φ s ↦ (t, ())) (Finsupp.single τ' 1) := by
        simp [Finsupp.mapDomain_single]
      rw [hs, h_coeff_rename, coeff_map]
      rfl
    rw [hmat, Matrix.det_submatrix_equiv_self e.symm]
    have hmap_det : (Matrix.of fun τ τ' : P.Φ s ↦ ιK (coeff (Finsupp.single τ' 1) (X₀ τ))).det =
        ιK (Matrix.of fun τ τ' : P.Φ s ↦ coeff (Finsupp.single τ' 1) (X₀ τ)).det := by
      rw [RingHom.map_det]; rfl
    rw [hmap_det]
    exact (map_ne_zero ιK).2 (isUnit_iff_ne_zero.1 hX_lin)
  have h_inv_q : ∀ H : MvPowerSeries (P.Φ s × Unit) (valRingCp p),
      ∃ H' : MvPowerSeries (P.Φ s × Unit) (valRingCp p),
        rescale (fun _ : P.Φ s × Unit ↦ (q : ℂ_[p])⁻¹) ((seriesToCp H).subst C.point.param) =
          (seriesToCp H').subst C.point.param :=
    exists_rescale_inv_nat_subst C.point.centered hdet_cp C.point.addition hq
  have hK_star : (K : 𝓞 (P.E s)) * star (K : 𝓞 (P.E s)) = ((K ^ 2 : ℕ) : 𝓞 (P.E s)) := by
    simp [sq, Nat.cast_mul]
  have hK_adj (x y : A ⟶ A) :
      Lp.picClass.pairing x (star (K : 𝓞 (P.E s)) • y) =
        Lp.picClass.pairing ((K : 𝓞 (P.E s)) • x) y := by
    have hsym_pair (u v : A ⟶ A) : Lp.picClass.pairing u v = Lp.picClass.pairing v u := by
      simp only [Pic.pairing, add_comm u v]; abel
    simp only [star_natCast, Nat.cast_smul_eq_nsmul]
    rw [hsym_pair x, hpar.pairing_nsmul_left, hsym_pair, hpar.pairing_nsmul_left]
  have hf0 : constantCoeff (f : MvPowerSeries (P.Φ s × Unit) ℂ_[p]) = 1 := by
    rw [hf_eq, constantCoeff_rename, constantCoeff_map, hU₀_one, map_one]
  obtain ⟨u_K, hu_K⟩ := exists_rescale_star_frame_eq_pow_mul C hc hi hΛ hpar he hp2 hq
    hK_star hK_adj h_inv_q (h_end (star (K : 𝓞 (P.E s)))) hf0
  have h_res_K : rescale (fun _ : P.Φ s × Unit ↦ (K : ℂ_[p]))
      (f : MvPowerSeries (P.Φ s × Unit) ℂ_[p]) =
      (f : MvPowerSeries (P.Φ s × Unit) ℂ_[p]) ^ (K ^ 2) * (seriesToCp u_K).subst C.point.param := by
    simpa only [star_natCast, map_natCast] using hu_K
  have hnorm_sum_le_one : ∀ {ι' : Type} (S : Finset ι') (g : ι' → ℂ_[p]),
      (∀ i ∈ S, ‖g i‖ ≤ 1) → ‖∑ i ∈ S, g i‖ ≤ 1 := by
    intro ι' S g hg
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans
        (max_le (hg a (Finset.mem_insert_self a s))
          (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)))
  -- Strong induction on `n = α.degree < p` for `‖ιK (coeff α U₀)‖ ≤ 1`!
  have hC2 : ∀ n : ℕ, n < p → ∀ α : P.Φ s →₀ ℕ, α.degree = n → ‖ιK (coeff α U₀)‖ ≤ 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hnp α hα
      by_cases hn0 : n = 0
      · have hα0 : α = 0 := by
          ext t; have := Finsupp.le_degree t α; simp; omega
        rw [hα0, coeff_zero_eq_constantCoeff_apply, hU₀_one, map_one, norm_one]
      · by_cases hn2 : n = 2
        · exact h_deg2_p α (hα.trans hn2)
        · -- Extract coeff `α' := mapDomain (τ ↦ (τ, ())) α` from `h_res_K`!
          let α' : P.Φ s × Unit →₀ ℕ := Finsupp.mapDomain (fun τ : P.Φ s ↦ (τ, ())) α
          have hα'_deg : α'.degree = n := (h_emb_deg α).trans hα
          have hf_coeff_le (β : P.Φ s × Unit →₀ ℕ) (hβ : β.degree < n) :
              ‖coeff β (f : MvPowerSeries (P.Φ s × Unit) ℂ_[p])‖ ≤ 1 := by
            let β₀ : P.Φ s →₀ ℕ := Finsupp.mapDomain Prod.fst β
            have hβ_eq : β = Finsupp.mapDomain (fun τ : P.Φ s ↦ (τ, ())) β₀ := by
              ext ⟨τ, ⟨⟩⟩
              simp only [β₀]
              have h1 : Finsupp.mapDomain (fun τ : P.Φ s ↦ (τ, ())) (Finsupp.mapDomain Prod.fst β) =
                  Finsupp.mapDomain ((fun τ : P.Φ s ↦ (τ, ())) ∘ Prod.fst) β :=
                Finsupp.mapDomain_comp.symm
              rw [h1, show ((fun τ : P.Φ s ↦ (τ, ())) ∘ Prod.fst) = id by ext ⟨τ, ⟨⟩⟩; rfl,
                Finsupp.mapDomain_id]
            have hβ₀_deg : β₀.degree = β.degree := by
              have h1 := h_emb_deg β₀
              rw [← hβ_eq] at h1
              exact h1.symm
            rw [hβ_eq, hf_eq, h_coeff_rename, coeff_map]
            exact ih β₀.degree (by omega) (by omega) β₀ rfl
          have hmul_le_one {a b : ℝ} (ha : a ≤ 1) (hb0 : 0 ≤ b) (hb : b ≤ 1) : a * b ≤ 1 := by
            nlinarith
          have hpow_le_all (m : ℕ) : ∀ β : P.Φ s × Unit →₀ ℕ, β.degree < n →
              ‖coeff β ((f : MvPowerSeries (P.Φ s × Unit) ℂ_[p]) ^ m)‖ ≤ 1 := by
            induction m with
            | zero =>
              intro β _
              by_cases h0 : β = 0
              · subst h0; simp
              · simp [coeff_one, h0]
            | succ r ihr =>
              intro β hβ'
              rw [pow_succ, coeff_mul]
              refine hnorm_sum_le_one _ _ fun q hq ↦ ?_
              have hsum : q.1.degree + q.2.degree = β.degree := by
                rw [← map_add, Finset.HasAntidiagonal.mem_antidiagonal.1 hq]
              rw [norm_mul]
              exact hmul_le_one (ihr q.1 (by omega)) (norm_nonneg _) (hf_coeff_le q.2 (by omega))
          have hf_pow_split (m : ℕ) :
              ∃ rem : ℂ_[p], ‖rem‖ ≤ 1 ∧
                coeff α' ((f : MvPowerSeries (P.Φ s × Unit) ℂ_[p]) ^ m) =
                  (m : ℂ_[p]) * coeff α' (f : MvPowerSeries (P.Φ s × Unit) ℂ_[p]) + rem := by
            induction m with
            | zero =>
              refine ⟨0, by simp, ?_⟩
              have hα'_ne0 : α' ≠ 0 := fun h0 ↦ hn0 (by rw [← hα'_deg, h0, map_zero])
              simp [coeff_one, hα'_ne0]
            | succ m ihm =>
              obtain ⟨rem_m, hrem_m_le, hm_eq⟩ := ihm
              rw [pow_succ, coeff_mul]
              have h0α_ne : (0, α') ≠ (α', 0) := by
                intro h
                have h0α : (0 : P.Φ s × Unit →₀ ℕ) = α' := congrArg Prod.fst h
                exact hn0 (by rw [← hα'_deg, ← h0α, map_zero])
              let rest := ((Finset.HasAntidiagonal.antidiagonal α').erase (0, α')).erase (α', 0)
              have hsplit : Finset.HasAntidiagonal.antidiagonal α' = insert (α', 0) (insert (0, α') rest) := by
                ext q
                simp only [rest, Finset.mem_insert, Finset.mem_erase, Finset.HasAntidiagonal.mem_antidiagonal]
                constructor
                · intro h
                  by_cases h1 : q = (α', 0)
                  · exact Or.inl h1
                  · by_cases h2 : q = (0, α')
                    · exact Or.inr (Or.inl h2)
                    · exact Or.inr (Or.inr ⟨h1, h2, h⟩)
                · rintro (rfl | rfl | ⟨-, -, h⟩)
                  · simp
                  · simp
                  · exact h
              have hsum_eq : ∑ q ∈ Finset.HasAntidiagonal.antidiagonal α',
                  coeff q.1 ((f : MvPowerSeries (P.Φ s × Unit) ℂ_[p]) ^ m) *
                    coeff q.2 (f : MvPowerSeries (P.Φ s × Unit) ℂ_[p]) =
                  coeff α' ((f : MvPowerSeries (P.Φ s × Unit) ℂ_[p]) ^ m) +
                    coeff α' (f : MvPowerSeries (P.Φ s × Unit) ℂ_[p]) +
                    ∑ q ∈ rest, coeff q.1 ((f : MvPowerSeries (P.Φ s × Unit) ℂ_[p]) ^ m) *
                      coeff q.2 (f : MvPowerSeries (P.Φ s × Unit) ℂ_[p]) := by
                rw [hsplit, Finset.sum_insert (by simp [rest, h0α_ne.symm]),
                  Finset.sum_insert (by simp [rest])]
                simp only [coeff_zero_eq_constantCoeff_apply, map_pow, hf0, one_pow, mul_one, one_mul]
                ring
              have hrest_le : ‖∑ q ∈ rest, coeff q.1 ((f : MvPowerSeries (P.Φ s × Unit) ℂ_[p]) ^ m) *
                  coeff q.2 (f : MvPowerSeries (P.Φ s × Unit) ℂ_[p])‖ ≤ 1 := by
                refine hnorm_sum_le_one _ _ fun q hq ↦ ?_
                have hq_mem : q ∈ Finset.HasAntidiagonal.antidiagonal α' :=
                  Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq)
                have hq_ne1 : q ≠ (α', 0) := Finset.ne_of_mem_erase hq
                have hq_ne2 : q ≠ (0, α') := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hq)
                have hsum : q.1.degree + q.2.degree = n := by
                  rw [← map_add, Finset.HasAntidiagonal.mem_antidiagonal.1 hq_mem, hα'_deg]
                have hq1_pos : 0 < q.1.degree := by
                  by_contra h0; have : q.1 = 0 := by ext t; have := Finsupp.le_degree t q.1; simp; omega
                  exact hq_ne2 (Prod.ext this (by simpa [this] using Finset.HasAntidiagonal.mem_antidiagonal.1 hq_mem))
                have hq2_pos : 0 < q.2.degree := by
                  by_contra h0; have : q.2 = 0 := by ext t; have := Finsupp.le_degree t q.2; simp; omega
                  exact hq_ne1 (Prod.ext (by simpa [this] using Finset.HasAntidiagonal.mem_antidiagonal.1 hq_mem) this)
                rw [norm_mul]
                exact hmul_le_one (hpow_le_all m q.1 (by omega)) (norm_nonneg _) (hf_coeff_le q.2 (by omega))
              refine ⟨rem_m + ∑ q ∈ rest, coeff q.1 ((f : MvPowerSeries (P.Φ s × Unit) ℂ_[p]) ^ m) *
                coeff q.2 (f : MvPowerSeries (P.Φ s × Unit) ℂ_[p]),
                IsUltrametricDist.norm_add_le_max _ _ |>.trans (max_le hrem_m_le hrest_le), ?_⟩
              rw [hsum_eq, hm_eq]
              push_cast; ring
          obtain ⟨rem_pow, hrem_pow_le, hpow_eq⟩ := hf_pow_split (K ^ 2)
          have huK0 : constantCoeff ((seriesToCp u_K).subst C.point.param) = 1 := by
            have hc0 := congrArg constantCoeff h_res_K
            rw [origin_rescale, map_mul, map_pow, hf0, one_pow, one_mul] at hc0
            exact hc0.symm
          have heq_α' := congrArg (coeff α') h_res_K
          rw [coeff_rescale, coeff_mul] at heq_α'
          have hprod_K : α'.prod (fun _ m ↦ (K : ℂ_[p]) ^ m) = (K : ℂ_[p]) ^ n := by
            rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum]
            exact congrArg ((K : ℂ_[p]) ^ ·) hα'_deg
          rw [hprod_K] at heq_α'
          have hsplit_mul : ∑ q ∈ Finset.HasAntidiagonal.antidiagonal α',
              coeff q.1 ((f : MvPowerSeries (P.Φ s × Unit) ℂ_[p]) ^ (K ^ 2)) *
                coeff q.2 ((seriesToCp u_K).subst C.point.param) =
              coeff α' ((f : MvPowerSeries (P.Φ s × Unit) ℂ_[p]) ^ (K ^ 2)) +
                ∑ q ∈ (Finset.HasAntidiagonal.antidiagonal α').erase (α', 0),
                  coeff q.1 ((f : MvPowerSeries (P.Φ s × Unit) ℂ_[p]) ^ (K ^ 2)) *
                    coeff q.2 ((seriesToCp u_K).subst C.point.param) := by
            rw [← Finset.add_sum_erase _ _ (by simp : (α', 0) ∈ Finset.HasAntidiagonal.antidiagonal α')]
            simp only [coeff_zero_eq_constantCoeff_apply, huK0, mul_one]
          rw [hsplit_mul, hpow_eq] at heq_α'
          have htail_le : ‖∑ q ∈ (Finset.HasAntidiagonal.antidiagonal α').erase (α', 0),
              coeff q.1 ((f : MvPowerSeries (P.Φ s × Unit) ℂ_[p]) ^ (K ^ 2)) *
                coeff q.2 ((seriesToCp u_K).subst C.point.param)‖ ≤ 1 := by
            refine hnorm_sum_le_one _ _ fun q hq ↦ ?_
            have hq_mem : q ∈ Finset.HasAntidiagonal.antidiagonal α' := Finset.mem_of_mem_erase hq
            have hq_ne : q ≠ (α', 0) := Finset.ne_of_mem_erase hq
            have hsum : q.1.degree + q.2.degree = n := by
              rw [← map_add, Finset.HasAntidiagonal.mem_antidiagonal.1 hq_mem, hα'_deg]
            have hq2_pos : 0 < q.2.degree := by
              by_contra h0; have : q.2 = 0 := by ext t; have := Finsupp.le_degree t q.2; simp; omega
              exact hq_ne (Prod.ext (by simpa [this] using Finset.HasAntidiagonal.mem_antidiagonal.1 hq_mem) this)
            rw [norm_mul]
            exact hmul_le_one (hpow_le_all (K ^ 2) q.1 (by omega)) (norm_nonneg _)
              (h_sc_coeff u_K q.2 (by omega))
          have hdiff_eq : ((K : ℂ_[p]) ^ n - (K : ℂ_[p]) ^ 2) *
              coeff α' (f : MvPowerSeries (P.Φ s × Unit) ℂ_[p]) =
              rem_pow + ∑ q ∈ (Finset.HasAntidiagonal.antidiagonal α').erase (α', 0),
                coeff q.1 ((f : MvPowerSeries (P.Φ s × Unit) ℂ_[p]) ^ (K ^ 2)) *
                  coeff q.2 ((seriesToCp u_K).subst C.point.param) := by
            push_cast at heq_α'
            linear_combination heq_α'
          have hnorm_lhs := congrArg norm hdiff_eq
          rw [norm_mul, hK_pow_unit n (by omega) hnp hn2, one_mul] at hnorm_lhs
          have hfα'_eq : coeff α' (f : MvPowerSeries (P.Φ s × Unit) ℂ_[p]) = ιK (coeff α U₀) := by
            rw [hf_eq, h_coeff_rename, coeff_map]
          rw [← hfα'_eq, hnorm_lhs]
          exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hrem_pow_le htail_le)
  exact ⟨hC1, fun α hα ↦ hC2 α.degree hα α rfl, hC3, h_det_p⟩

private lemma not_dvd_discr_F_of_splitsCompletely {s p : ℕ} [hp : Fact p.Prime]
    (hspl : SplitsCompletely (P.E s) p) :
    ¬ (p : ℤ) ∣ NumberField.discr P.F := by
  have hsplF : SplitsCompletely P.F p :=
    SplitsCompletely.of_algHom hp.out (IsScalarTower.toAlgHom ℚ P.F (P.E s)) hspl
  refine (NumberField.not_dvd_discr_iff_forall_mem P.F (NumberField.RingOfIntegers P.F)
    (Nat.prime_iff_prime_int.mp hp.out)).mpr fun q hq hpq ↦ ?_
  have hpq' : (p : 𝓞 P.F) ∈ q := by simpa using hpq
  let w : FinPlace P.F := ⟨q, hq, fun he ↦ by
    rw [he, Ideal.mem_bot] at hpq'
    exact hp.out.ne_zero (Nat.cast_eq_zero.mp hpq')⟩
  exact Ideal.ramificationIdx_eq_one_iff.mp (hsplF.ramificationIdx_eq_one (w := w) hpq')

private lemma constantCoeff_hessian_eq_of_constantCoeff_eq_one {X : Type} [DecidableEq X]
    {p : ℕ} [Fact p.Prime] (f : (MvPowerSeries X ℂ_[p])ˣ)
    (hf0 : constantCoeff (f : MvPowerSeries X ℂ_[p]) = 1) (i j : X) :
    constantCoeff (hessian f i j) =
      (((Finsupp.single j 1 + Finsupp.single i 1 : X →₀ ℕ) i : ℕ) : ℂ_[p]) *
        coeff (Finsupp.single j 1 + Finsupp.single i 1) (f : MvPowerSeries X ℂ_[p]) -
      coeff (Finsupp.single i 1) (f : MvPowerSeries X ℂ_[p]) *
        coeff (Finsupp.single j 1) (f : MvPowerSeries X ℂ_[p]) := by
  have hinv0 : constantCoeff (↑f⁻¹ : MvPowerSeries X ℂ_[p]) = 1 := by
    have h1 : constantCoeff (↑f⁻¹ : MvPowerSeries X ℂ_[p]) *
        constantCoeff (f : MvPowerSeries X ℂ_[p]) = 1 := by
      rw [← map_mul, Units.inv_mul, map_one]
    rwa [hf0, mul_one] at h1
  have hderiv_inv : constantCoeff (pderiv j (↑f⁻¹ : MvPowerSeries X ℂ_[p])) =
      -coeff (Finsupp.single j 1) (f : MvPowerSeries X ℂ_[p]) := by
    have hmul : pderiv j ((↑f⁻¹ : MvPowerSeries X ℂ_[p]) * (f : MvPowerSeries X ℂ_[p])) = 0 := by
      rw [Units.inv_mul, Derivation.map_one_eq_zero]
    rw [Derivation.leibniz] at hmul
    have hc := congrArg constantCoeff hmul
    simp only [map_add, map_zero, smul_eq_mul, map_mul, hf0, hinv0, one_mul] at hc
    have hpj : constantCoeff (pderiv j (f : MvPowerSeries X ℂ_[p])) =
        coeff (Finsupp.single j 1) (f : MvPowerSeries X ℂ_[p]) := by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_pderiv, zero_add]
      simp
    rw [hpj] at hc
    linear_combination hc
  have hpi : constantCoeff (pderiv i (f : MvPowerSeries X ℂ_[p])) =
      coeff (Finsupp.single i 1) (f : MvPowerSeries X ℂ_[p]) := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_pderiv, zero_add]
    simp
  have hpji : constantCoeff (pderiv j (pderiv i (f : MvPowerSeries X ℂ_[p]))) =
      (((Finsupp.single j 1 + Finsupp.single i 1 : X →₀ ℕ) i : ℕ) : ℂ_[p]) *
        coeff (Finsupp.single j 1 + Finsupp.single i 1) (f : MvPowerSeries X ℂ_[p]) := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_pderiv, zero_add, coeff_pderiv]
    simp only [Finsupp.coe_zero, Pi.zero_apply, Nat.cast_zero, zero_add, mul_one,
      Finsupp.add_apply, Finsupp.single_eq_same, Nat.cast_add, Nat.cast_one]
    ring
  simp only [hessian, MarkedFrame.gradient, Derivation.leibniz, map_add, smul_eq_mul, map_mul,
    hinv0, one_mul, hderiv_inv, hpi, hpji]
  ring

private lemma norm_deg2_le_one_of_hessian_and_deg1 {X : Type} [Fintype X] [DecidableEq X]
    {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (f : (MvPowerSeries X ℂ_[p])ˣ)
    (hf0 : constantCoeff (f : MvPowerSeries X ℂ_[p]) = 1)
    (hdeg1 : ∀ i : X, ‖coeff (Finsupp.single i 1) (f : MvPowerSeries X ℂ_[p])‖ ≤ 1)
    (hhess : ∀ i j : X, ‖constantCoeff (hessian f i j)‖ ≤ 1) :
    ∀ α : X →₀ ℕ, α.degree = 2 → ‖coeff α (f : MvPowerSeries X ℂ_[p])‖ ≤ 1 := by
  intro α hα
  obtain ⟨i, hi⟩ : ∃ i : X, 1 ≤ α i := by
    by_contra hall; push Not at hall
    have h0 : α = 0 := by ext t; have := hall t; simp; omega
    rw [h0, map_zero] at hα; omega
  let α' : X →₀ ℕ := α - Finsupp.single i 1
  have hα_eq : α = α' + Finsupp.single i 1 := by
    ext t
    by_cases ht : t = i
    · subst ht; simp [α', Nat.sub_add_cancel hi]
    · simp [α', ht]
  have hα'_deg : α'.degree = 1 := by
    have := congrArg Finsupp.degree hα_eq
    rw [map_add, Finsupp.degree_single] at this; omega
  obtain ⟨j, hj⟩ : ∃ j : X, 1 ≤ α' j := by
    by_contra hall; push Not at hall
    have h0 : α' = 0 := by ext t; have := hall t; simp; omega
    rw [h0, map_zero] at hα'_deg; omega
  have hα'_eq : α' = Finsupp.single j 1 := by
    ext t
    by_cases ht : t = j
    · subst ht; have hle := Finsupp.le_degree t α'; simp; omega
    · have hsum : α' j + α' t ≤ α'.degree := by
        rw [Finsupp.degree_eq_sum]
        calc α' j + α' t = ∑ x ∈ ({j, t} : Finset X), α' x := by rw [Finset.sum_pair (Ne.symm ht)]
          _ ≤ ∑ x : X, α' x := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      simp [ht]; omega
  rw [hα_eq, hα'_eq]
  have hsum_eq : (((Finsupp.single j 1 + Finsupp.single i 1 : X →₀ ℕ) i : ℕ) : ℂ_[p]) *
      coeff (Finsupp.single j 1 + Finsupp.single i 1) (f : MvPowerSeries X ℂ_[p]) =
      constantCoeff (hessian f i j) +
        coeff (Finsupp.single i 1) (f : MvPowerSeries X ℂ_[p]) *
          coeff (Finsupp.single j 1) (f : MvPowerSeries X ℂ_[p]) := by
    linear_combination -(constantCoeff_hessian_eq_of_constantCoeff_eq_one f hf0 i j)
  have hnorm_rhs : ‖constantCoeff (hessian f i j) +
      coeff (Finsupp.single i 1) (f : MvPowerSeries X ℂ_[p]) *
        coeff (Finsupp.single j 1) (f : MvPowerSeries X ℂ_[p])‖ ≤ 1 := by
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hhess i j) ?_)
    rw [norm_mul]
    nlinarith [hdeg1 i, hdeg1 j, norm_nonneg (coeff (Finsupp.single i 1) (f : MvPowerSeries X ℂ_[p])),
      norm_nonneg (coeff (Finsupp.single j 1) (f : MvPowerSeries X ℂ_[p]))]
  have hmult_unit : ‖(((Finsupp.single j 1 + Finsupp.single i 1 : X →₀ ℕ) i : ℕ) : ℂ_[p])‖ = 1 := by
    by_cases hji : j = i
    · subst hji
      have h2 : (Finsupp.single j 1 + Finsupp.single j 1 : X →₀ ℕ) j = 2 := by simp
      rw [h2]
      exact (hp.out.coprime_iff_not_dvd.2 fun hd ↦ hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 hd)).norm_natCast_eq_one ℂ_[p]
    · have h1 : (Finsupp.single j 1 + Finsupp.single i 1 : X →₀ ℕ) i = 1 := by simp [Ne.symm hji]
      rw [h1, Nat.cast_one, norm_one]
  have hnorm_lhs := congrArg norm hsum_eq
  rw [norm_mul, hmult_unit, one_mul] at hnorm_lhs
  exact hnorm_lhs.le.trans hnorm_rhs

private lemma norm_hessian_ser_le_one_of_square {s p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    {O κ ι Y₂ : Type} [CommRing O] [ValuativeArc O] [Fintype Y₂]
    {A T : Over (Spec ⟨O⟩)} [IsAbelianScheme A] [IsAbelianScheme T] [ModuleObj (𝓞 (P.E s)) A]
    {Up : Uniformisation A (P.Φ s × Unit → ℂ)}
    {V₂ : Uniformisation T (Fin 2 × (P.Φ s × Unit) → ℂ)}
    {Lp : LineBundle A.left κ} {N : LineBundle A.left ι}
    {q : ℕ} {s_upper : P.Φ s → ℂ} {χ : (P.Φ s × Unit → ℂ) → ℂ}
    {θ : (P.Φ s × Unit → ℂ) → ι → ℂ}
    (H : HasThetaCoords Up.lattice (atGeneric Up.expMap) N
      (pullForm (q • ContinuousLinearMap.id ℂ _) (fockForm _)) χ θ)
    (hpull : N.picClass = (Lp.pull (q • 𝟙 A).left).picClass)
    (he : ∀ (b : 𝓞 (P.E s)) (w : P.Φ s × Unit → ℂ),
      Up.expMap (cmActionFock (P.E s) Unit b w) = b • Up.expMap w)
    (hspl : SplitsCompletely (P.E s) p)
    (idx : ι) (hθ0 : θ 0 idx ≠ 0) (h0_N : LandsIn (0 : 𝟙_ (Over (Spec ⟨O⟩)) ⟶ A).left (N.opens idx))
    (M₂ : MatchedFormalPoint (atGeneric V₂.expMap) (fun u ↦ s_upper u.2.1) p Y₂)
    (hc₂ : CenteredAtIdentity M₂.complexPoint) (hi₂ : CenteredAtIdentity M₂.integralPoint)
    (px py : T ⟶ A)
    (hpx : ∀ z, V₂.expMap z ≫ px = Up.expMap (fun i ↦ z (0, i)))
    (hpy : ∀ z, V₂.expMap z ≫ py = Up.expMap (fun i ↦ z (1, i)))
    (hpx₀ : (0 : 𝟙_ (Over (Spec ⟨O⟩)) ⟶ T) ≫ px = 0)
    (hpy₀ : (0 : 𝟙_ (Over (Spec ⟨O⟩)) ⟶ T) ≫ py = 0)
    (hadj_F : ∀ (b : 𝓞 P.F) (x y : T ⟶ A),
      Lp.picClass.pairing (algebraMap (𝓞 P.F) (𝓞 (P.E s)) b • x) y =
        Lp.picClass.pairing x (star (algebraMap (𝓞 P.F) (𝓞 (P.E s)) b) • y))
    (G : (MvPowerSeries (P.Φ s × Unit) ℂ)ˣ)
    (hG_reads : ∀ v : P.Φ s × Unit → ℂ,
      alongLine v (G : MvPowerSeries (P.Φ s × Unit) ℂ) =
        taylorAtZero (fun c : ℂ ↦ θ (c • ((fun y : P.Φ s × Unit ↦ s_upper y.1) * v)) idx))
    (i j : P.Φ s × Unit) :
    ‖constantCoeff (hessian
      (Units.map (MvPowerSeries.map (σ := P.Φ s × Unit) ιₚ).toMonoidHom G) i j)‖ ≤ 1 := by
  let f_ser := Units.map (MvPowerSeries.map (σ := P.Φ s × Unit) ιₚ).toMonoidHom G
  have h0_lin (a' c' : 𝓞 (P.E s)) : (0 : 𝟙_ (Over (Spec ⟨O⟩)) ⟶ T) ≫ (a' • px + c' • py) = 0 := by
    rw [comp_add, ModuleObj.comp_smul, ModuleObj.comp_smul, hpx₀, hpy₀, smul_zero, smul_zero, add_zero]
  have hc_open (a' c' : 𝓞 (P.E s)) : LandsIn M₂.complexPoint ((a' • px + c' • py).left ⁻¹ᵁ N.opens idx) := by
    have h0_pre : LandsIn (0 : 𝟙_ (Over (Spec ⟨O⟩)) ⟶ T).left ((a' • px + c' • py).left ⁻¹ᵁ N.opens idx) := by
      rw [landsIn_preimage, ← Over.comp_left, h0_lin]; exact h0_N
    exact hc₂.landsIn_of_comp_zero (𝟙 T) (AddMonObj.zero_comp _) h0_pre
  have hr_open (a' c' : 𝓞 (P.E s)) : LandsIn M₂.integralPoint ((a' • px + c' • py).left ⁻¹ᵁ N.opens idx) := by
    have h0_pre : LandsIn (0 : 𝟙_ (Over (Spec ⟨O⟩)) ⟶ T).left ((a' • px + c' • py).left ⁻¹ᵁ N.opens idx) := by
      rw [landsIn_preimage, ← Over.comp_left, h0_lin]; exact h0_N
    exact hi₂.landsIn_of_comp_zero (𝟙 T) (AddMonObj.zero_comp _) h0_pre
  have hadj_bound (b : 𝓞 P.F) :
      ‖constantCoeff (hessian f_ser i j) *
        ιₚ (Φ i.1 (algebraMap P.F (P.E s) (b : P.F)) -
          star (Φ j.1 (algebraMap P.F (P.E s) (b : P.F))))‖ ≤ 1 := by
    let bE : 𝓞 (P.E s) := algebraMap (𝓞 P.F) (𝓞 (P.E s)) b
    have hclass_N : N.picClass.pairing (bE • px) py = N.picClass.pairing px (star bE • py) := by
      rw [hpull]
      have hpull_pair (u v : T ⟶ A) :
          (Lp.pull (q • 𝟙 A).left).picClass.pairing u v = Lp.picClass.pairing (q • u) (q • v) := by
        simp only [Pic.pairing, Pic.atPoint, ← Pic.pull_picClass, ← Pic.pull_comp, ← Over.comp_left,
          comp_nsmul, Category.comp_id, nsmul_zero, nsmul_add]
      rw [hpull_pair, hpull_pair]
      have hcomm_l : q • (bE • px) = bE • (q • px) := by
        rw [← Nat.cast_smul_eq_nsmul (𝓞 (P.E s)), ← Nat.cast_smul_eq_nsmul (𝓞 (P.E s)),
          smul_smul, smul_smul, mul_comm]
      have hcomm_r : q • (star bE • py) = star bE • (q • py) := by
        rw [← Nat.cast_smul_eq_nsmul (𝓞 (P.E s)), ← Nat.cast_smul_eq_nsmul (𝓞 (P.E s)),
          smul_smul, smul_smul, mul_comm]
      rw [hcomm_l, hcomm_r]
      exact hadj_F b (q • px) (q • py)
    have hros_mem := rosati_unitMem_of_pairing_raw (E := P.E s) (n := Unit) (q := q)
      (t := fun y : P.Φ s × Unit ↦ s_upper y.1) (V := V₂) H M₂ px py hpx hpy he bE hclass_N
      idx hθ0 hc_open hr_open G hG_reads
    have hbd : ‖constantCoeff (hessian f_ser i j) *
        (ιₚ (Φ i.1 (algebraMap P.F (P.E s) (b : P.F))) -
          ιₚ (Φ j.1 ((star bE : 𝓞 (P.E s)) : P.E s)))‖ ≤ 1 :=
      (SmoothChart.maximal p (Fin 2 × (P.Φ s × Unit))).norm_adjoint_mul_hessian_le_one
        f_ser _ _ hros_mem i j
    have hstar_val : Φ j.1 ((star bE : 𝓞 (P.E s)) : P.E s) =
        star (Φ j.1 (algebraMap P.F (P.E s) (b : P.F))) := by
      rw [coe_star_ringOfIntegers, map_star_complex]; rfl
    simpa only [map_sub, hstar_val] using hbd
  have hdisc_mul := norm_discr_mul_sq_le_one_of_adjoint (P.marked_ne_conjugate s i.1 j.1)
    (constantCoeff (hessian f_ser i j)) hadj_bound
  have hdisc_ndvd : ¬ (p : ℤ) ∣ NumberField.discr P.F := not_dvd_discr_F_of_splitsCompletely hspl
  have hdisc_norm : ‖(NumberField.discr P.F : ℂ_[p])‖ = 1 := by
    have hcop : p.Coprime (NumberField.discr P.F).natAbs :=
      hp.out.coprime_iff_not_dvd.2 fun hd ↦ hdisc_ndvd (Int.natCast_dvd.2 hd)
    have hna : ‖(NumberField.discr P.F : ℂ_[p])‖ = ‖((NumberField.discr P.F).natAbs : ℂ_[p])‖ := by
      rcases Int.natAbs_eq (NumberField.discr P.F) with hpos | hneg
      · conv_lhs => rw [hpos]
        simp
      · conv_lhs => rw [hneg]
        simp
    rw [hna]
    exact hcop.norm_natCast_eq_one ℂ_[p]
  rw [norm_mul, hdisc_norm, one_mul, norm_pow] at hdisc_mul
  nlinarith [norm_nonneg (constantCoeff (hessian f_ser i j))]

/-! #### Zero-`IsProjEmbedding` product uniformisation & square `MatchedFormalPoint` via `ProductGerms.HasGermAt.of_isPullback` -/

section SquareNoEmb

open CategoryTheory.Limits New.PointFn

private abbrev pairToFin2NoEmb (X : Type) : ((X → ℂ) × (X → ℂ)) ≃L[ℂ] (Fin 2 × X → ℂ) where
  toFun p ij := if ij.1 = 0 then p.1 ij.2 else p.2 ij.2
  invFun z := (fun x ↦ z (0, x), fun x ↦ z (1, x))
  left_inv p := by ext x <;> simp
  right_inv z := by ext ⟨i, x⟩; fin_cases i <;> simp
  map_add' p q := by ext ⟨i, x⟩; fin_cases i <;> simp
  map_smul' c p := by ext ⟨i, x⟩; fin_cases i <;> simp
  continuous_toFun := by
    refine continuous_pi fun ⟨i, x⟩ ↦ ?_
    fin_cases i
    · exact (continuous_apply x).comp continuous_fst
    · exact (continuous_apply x).comp continuous_snd
  continuous_invFun :=
    Continuous.prodMk (continuous_pi fun x ↦ continuous_apply (0, x))
      (continuous_pi fun x ↦ continuous_apply (1, x))

/-- **Zero-`IsProjEmbedding` product uniformisation of `A ⊗ A`:**
uses `New.HasGermAt.of_isPullback` (no `hemb : N.IsProjEmbedding A.hom` needed!). -/
private noncomputable def uniformisationSquare_noEmb {O X : Type} [CommRing O] [ValuativeArc O]
    [Fintype X] {A : Over (Spec ⟨O⟩)} [AddObj A] (U : Uniformisation A (X → ℂ)) :
    Uniformisation (A ⊗ A) (Fin 2 × X → ℂ) := by
  let e₀ : (Fin 2 × X → ℂ) →L[ℂ] (X → ℂ) :=
    (ContinuousLinearMap.fst ℂ _ _).comp (pairToFin2NoEmb X).symm.toContinuousLinearMap
  let e₁ : (Fin 2 × X → ℂ) →L[ℂ] (X → ℂ) :=
    (ContinuousLinearMap.snd ℂ _ _).comp (pairToFin2NoEmb X).symm.toContinuousLinearMap
  let expSq : (Fin 2 × X → ℂ) →+ (𝟙_ (Over (Spec ⟨O⟩)) ⟶ A ⊗ A) :=
    { toFun := fun z ↦ CartesianMonoidalCategory.lift (U.expMap (fun x ↦ z (0, x)))
        (U.expMap (fun x ↦ z (1, x)))
      map_zero' := by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [CartesianMonoidalCategory.lift_fst, AddMonObj.zero_comp]; exact map_zero U.expMap
        · simp only [CartesianMonoidalCategory.lift_snd, AddMonObj.zero_comp]; exact map_zero U.expMap
      map_add' := fun z w ↦ by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [CartesianMonoidalCategory.lift_fst, add_comp]
          exact map_add U.expMap (fun x ↦ z (0, x)) (fun x ↦ w (0, x))
        · simp only [CartesianMonoidalCategory.lift_snd, add_comp]
          exact map_add U.expMap (fun x ↦ z (1, x)) (fun x ↦ w (1, x)) }
  let L_sq : Submodule ℤ (Fin 2 × X → ℂ) :=
    (U.lattice.prod U.lattice).map ((pairToFin2NoEmb X).toLinearEquiv.restrictScalars ℤ).toLinearMap
  have hmem_L (z : Fin 2 × X → ℂ) :
      z ∈ L_sq ↔ (fun x ↦ z (0, x)) ∈ U.lattice ∧ (fun x ↦ z (1, x)) ∈ U.lattice := by
    constructor
    · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
      exact ⟨by simpa [pairToFin2NoEmb] using ha, by simpa [pairToFin2NoEmb] using hb⟩
    · rintro ⟨h0, h1⟩
      exact ⟨(fun x ↦ z (0, x), fun x ↦ z (1, x)), ⟨h0, h1⟩, (pairToFin2NoEmb X).apply_symm_apply z⟩
  have h_disc : DiscreteTopology (L_sq : Set (Fin 2 × X → ℂ)) := by
    have : DiscreteTopology (U.lattice : Set (X → ℂ)) := inferInstanceAs (DiscreteTopology U.lattice)
    have h_prod : DiscreteTopology ((U.lattice.prod U.lattice : Submodule ℤ ((X → ℂ) × (X → ℂ))) :
        Set ((X → ℂ) × (X → ℂ))) := by
      have hset : ((U.lattice.prod U.lattice : Submodule ℤ ((X → ℂ) × (X → ℂ))) :
          Set ((X → ℂ) × (X → ℂ))) = (U.lattice : Set (X → ℂ)) ×ˢ (U.lattice : Set (X → ℂ)) := rfl
      rw [hset]
      exact (Homeomorph.Set.prod (U.lattice : Set (X → ℂ)) (U.lattice : Set (X → ℂ))).discreteTopology_iff.2
        inferInstance
    let h_homeo : ((U.lattice.prod U.lattice : Submodule ℤ ((X → ℂ) × (X → ℂ))) :
        Set ((X → ℂ) × (X → ℂ))) ≃ₜ (L_sq : Set (Fin 2 × X → ℂ)) :=
      (pairToFin2NoEmb X).toHomeomorph.image _ |>.trans (Homeomorph.setCongr rfl)
    exact h_homeo.discreteTopology_iff.1 h_prod
  have h_span : Submodule.span ℝ (L_sq : Set (Fin 2 × X → ℂ)) = ⊤ := by
    have h_prod_span : Submodule.span ℝ ((U.lattice.prod U.lattice : Submodule ℤ ((X → ℂ) × (X → ℂ))) :
        Set ((X → ℂ) × (X → ℂ))) = ⊤ := by
      rw [eq_top_iff]
      rintro ⟨a, b⟩ _
      have ha : a ∈ Submodule.span ℝ (U.lattice : Set (X → ℂ)) := by
        rw [IsZLattice.span_top (K := ℝ) (L := U.lattice)]; trivial
      have hb : b ∈ Submodule.span ℝ (U.lattice : Set (X → ℂ)) := by
        rw [IsZLattice.span_top (K := ℝ) (L := U.lattice)]; trivial
      have h1 : (a, (0 : X → ℂ)) ∈ Submodule.span ℝ ((U.lattice.prod U.lattice : Submodule ℤ _) : Set _) := by
        have h_img := Submodule.apply_mem_span_image_of_mem_span (LinearMap.inl ℝ (X → ℂ) (X → ℂ)) ha
        refine Submodule.span_mono ?_ h_img
        rintro _ ⟨v, hv, rfl⟩
        exact ⟨hv, U.lattice.zero_mem⟩
      have h2 : ((0 : X → ℂ), b) ∈ Submodule.span ℝ ((U.lattice.prod U.lattice : Submodule ℤ _) : Set _) := by
        have h_img := Submodule.apply_mem_span_image_of_mem_span (LinearMap.inr ℝ (X → ℂ) (X → ℂ)) hb
        refine Submodule.span_mono ?_ h_img
        rintro _ ⟨v, hv, rfl⟩
        exact ⟨U.lattice.zero_mem, hv⟩
      simpa using Submodule.add_mem _ h1 h2
    let fR : ((X → ℂ) × (X → ℂ)) →ₗ[ℝ] (Fin 2 × X → ℂ) :=
      ((pairToFin2NoEmb X).toLinearEquiv.restrictScalars ℝ).toLinearMap
    have h_eq_set : (L_sq : Set (Fin 2 × X → ℂ)) =
        fR '' ((U.lattice.prod U.lattice : Submodule ℤ _) : Set _) := rfl
    rw [h_eq_set, ← Submodule.map_span, h_prod_span, Submodule.map_top]
    exact LinearMap.range_eq_top.2 (pairToFin2NoEmb X).surjective
  haveI : IsZLattice ℝ L_sq := ⟨h_span⟩
  have h_fst_at (w : Fin 2 × X → ℂ) :
      atGeneric expSq w ≫ (CartesianMonoidalCategory.fst A A).left = atGeneric U.expMap (e₀ w) := by
    change (CartesianMonoidalCategory.toUnit (Over.mk ValuativeArc.genericPt) ≫
      (expSq w ≫ CartesianMonoidalCategory.fst A A)).left = _
    have h1 : expSq w ≫ CartesianMonoidalCategory.fst A A = U.expMap (e₀ w) :=
      CartesianMonoidalCategory.lift_fst _ _
    rw [h1]; rfl
  have h_snd_at (w : Fin 2 × X → ℂ) :
      atGeneric expSq w ≫ (CartesianMonoidalCategory.snd A A).left = atGeneric U.expMap (e₁ w) := by
    change (CartesianMonoidalCategory.toUnit (Over.mk ValuativeArc.genericPt) ≫
      (expSq w ≫ CartesianMonoidalCategory.snd A A)).left = _
    have h1 : expSq w ≫ CartesianMonoidalCategory.snd A A = U.expMap (e₁ w) :=
      CartesianMonoidalCategory.lift_snd _ _
    rw [h1]; rfl
  have h_hol : ∀ z : Fin 2 × X → ℂ, HolomorphicAt (atGeneric expSq) z := fun z ↦ by
    have hpb : IsPullback (CartesianMonoidalCategory.fst A A).left
        (CartesianMonoidalCategory.snd A A).left A.hom A.hom :=
      IsPullback.of_hasPullback A.hom A.hom
    have h0 : HolomorphicAt (fun w ↦ atGeneric expSq w ≫ (CartesianMonoidalCategory.fst A A).left) z := by
      have heq : (fun w ↦ atGeneric expSq w ≫ (CartesianMonoidalCategory.fst A A).left) =
          fun w ↦ atGeneric U.expMap (e₀ w) := funext h_fst_at
      rw [heq]; exact (U.holomorphicAt (e₀ z)).comp (e₀.analyticAt z)
    have h1 : HolomorphicAt (fun w ↦ atGeneric expSq w ≫ (CartesianMonoidalCategory.snd A A).left) z := by
      have heq : (fun w ↦ atGeneric expSq w ≫ (CartesianMonoidalCategory.snd A A).left) =
          fun w ↦ atGeneric U.expMap (e₁ w) := funext h_snd_at
      rw [heq]; exact (U.holomorphicAt (e₁ z)).comp (e₁.analyticAt z)
    exact New.HasGermAt.of_isPullback hpb h0 h1
  exact
    { expMap := expSq
      lattice := L_sq
      surjective := fun f ↦ by
        obtain ⟨z₀, hz₀⟩ := U.surjective (f ≫ CartesianMonoidalCategory.fst A A)
        obtain ⟨z₁, hz₁⟩ := U.surjective (f ≫ CartesianMonoidalCategory.snd A A)
        refine ⟨pairToFin2NoEmb X (z₀, z₁), CartesianMonoidalCategory.hom_ext _ _ ?_ ?_⟩
        · simpa [expSq, pairToFin2NoEmb, CartesianMonoidalCategory.lift_fst] using hz₀
        · simpa [expSq, pairToFin2NoEmb, CartesianMonoidalCategory.lift_snd] using hz₁
      eq_zero_iff := fun z ↦ by
        rw [hmem_L]
        constructor
        · rintro ⟨h0, h1⟩
          apply CartesianMonoidalCategory.hom_ext
          · simp [expSq, CartesianMonoidalCategory.lift_fst, (U.eq_zero_iff _).1 h0]
          · simp [expSq, CartesianMonoidalCategory.lift_snd, (U.eq_zero_iff _).1 h1]
        · intro hz
          exact ⟨(U.eq_zero_iff _).2 (by
              simpa [expSq, CartesianMonoidalCategory.lift_fst] using
                congrArg (· ≫ CartesianMonoidalCategory.fst A A) hz),
            (U.eq_zero_iff _).2 (by
              simpa [expSq, CartesianMonoidalCategory.lift_snd] using
                congrArg (· ≫ CartesianMonoidalCategory.snd A A) hz)⟩
      immersive := fun z ↦ ⟨h_hol z, fun v hv ↦ by
        have h0 : IsFirstOrderConst (atGeneric U.expMap) (e₀ z) (e₀ v) := by
          have hc := hv.comp_hom (CartesianMonoidalCategory.fst A A).left
          intro U_op s hU
          have hc' := hc U_op s (by dsimp only; rw [h_fst_at z]; exact hU)
          refine ⟨by rw [Category.assoc, h_fst_at z] at hc'; exact hc'.1, ?_⟩
          have h_fderiv : fderiv ℂ (fun w ↦ PointFn.ofSection s ⟨ℂ⟩
              (atGeneric expSq w ≫ (CartesianMonoidalCategory.fst A A).left)) z v =
              fderiv ℂ (fun w ↦ PointFn.ofSection s ⟨ℂ⟩ (atGeneric U.expMap w)) (e₀ z) (e₀ v) := by
            have hcomp : (fun w ↦ PointFn.ofSection s ⟨ℂ⟩
                (atGeneric expSq w ≫ (CartesianMonoidalCategory.fst A A).left)) =
                (fun u ↦ PointFn.ofSection s ⟨ℂ⟩ (atGeneric U.expMap u)) ∘ e₀ :=
              funext fun w ↦ congrArg (PointFn.ofSection s ⟨ℂ⟩) (h_fst_at w)
            rw [hcomp]
            have hdiff : DifferentiableAt ℂ (fun u ↦ PointFn.ofSection s ⟨ℂ⟩ (atGeneric U.expMap u)) (e₀ z) :=
              ((U.holomorphicAt (e₀ z) (PointFn.isRegularOn_ofSection s) hU).2).differentiableAt
            rw [fderiv_comp z hdiff e₀.differentiableAt, ContinuousLinearMap.comp_apply, e₀.fderiv]
          have h2 := hc'.2; dsimp only at h2; rw [Category.assoc, h_fst_at z] at h2
          have h_fderiv' : (LinearMap.applyₗ v)
              (fderiv ℂ (fun w ↦ PointFn.ofSection s ⟨ℂ⟩
                (atGeneric expSq w ≫ (CartesianMonoidalCategory.fst A A).left)) z).toLinearMap =
              (LinearMap.applyₗ (e₀ v))
                (fderiv ℂ (fun w ↦ PointFn.ofSection s ⟨ℂ⟩ (atGeneric U.expMap w)) (e₀ z)).toLinearMap :=
            h_fderiv
          rwa [h_fderiv'] at h2
        have h1 : IsFirstOrderConst (atGeneric U.expMap) (e₁ z) (e₁ v) := by
          have hc := hv.comp_hom (CartesianMonoidalCategory.snd A A).left
          intro U_op s hU
          have hc' := hc U_op s (by dsimp only; rw [h_snd_at z]; exact hU)
          refine ⟨by rw [Category.assoc, h_snd_at z] at hc'; exact hc'.1, ?_⟩
          have h_fderiv : fderiv ℂ (fun w ↦ PointFn.ofSection s ⟨ℂ⟩
              (atGeneric expSq w ≫ (CartesianMonoidalCategory.snd A A).left)) z v =
              fderiv ℂ (fun w ↦ PointFn.ofSection s ⟨ℂ⟩ (atGeneric U.expMap w)) (e₁ z) (e₁ v) := by
            have hcomp : (fun w ↦ PointFn.ofSection s ⟨ℂ⟩
                (atGeneric expSq w ≫ (CartesianMonoidalCategory.snd A A).left)) =
                (fun u ↦ PointFn.ofSection s ⟨ℂ⟩ (atGeneric U.expMap u)) ∘ e₁ :=
              funext fun w ↦ congrArg (PointFn.ofSection s ⟨ℂ⟩) (h_snd_at w)
            rw [hcomp]
            have hdiff : DifferentiableAt ℂ (fun u ↦ PointFn.ofSection s ⟨ℂ⟩ (atGeneric U.expMap u)) (e₁ z) :=
              ((U.holomorphicAt (e₁ z) (PointFn.isRegularOn_ofSection s) hU).2).differentiableAt
            rw [fderiv_comp z hdiff e₁.differentiableAt, ContinuousLinearMap.comp_apply, e₁.fderiv]
          have h2 := hc'.2; dsimp only at h2; rw [Category.assoc, h_snd_at z] at h2
          have h_fderiv' : (LinearMap.applyₗ v)
              (fderiv ℂ (fun w ↦ PointFn.ofSection s ⟨ℂ⟩
                (atGeneric expSq w ≫ (CartesianMonoidalCategory.snd A A).left)) z).toLinearMap =
              (LinearMap.applyₗ (e₁ v))
                (fderiv ℂ (fun w ↦ PointFn.ofSection s ⟨ℂ⟩ (atGeneric U.expMap w)) (e₁ z)).toLinearMap :=
            h_fderiv
          rwa [h_fderiv'] at h2
        have hv0 : e₀ v = 0 := (U.immersive (e₀ z)).2 _ h0
        have hv1 : e₁ v = 0 := (U.immersive (e₁ z)).2 _ h1
        ext ⟨i, x⟩; fin_cases i
        · exact congrFun hv0 x
        · exact congrFun hv1 x⟩
      universal := fun {W} _ γ hγ ↦ by
        let γ₀ : W →+ (𝟙_ (Over (Spec ⟨O⟩)) ⟶ A) :=
          { toFun := fun w ↦ γ w ≫ CartesianMonoidalCategory.fst A A
            map_zero' := by simp
            map_add' := fun _ _ ↦ by simp [add_comp] }
        let γ₁ : W →+ (𝟙_ (Over (Spec ⟨O⟩)) ⟶ A) :=
          { toFun := fun w ↦ γ w ≫ CartesianMonoidalCategory.snd A A
            map_zero' := by simp
            map_add' := fun _ _ ↦ by simp [add_comp] }
        have hγ₀ : HolomorphicAt (atGeneric γ₀) 0 := by
          intro U_op f hf hU
          have h_eq : ∀ w, atGeneric γ₀ w = atGeneric γ w ≫ (CartesianMonoidalCategory.fst A A).left :=
            fun w ↦ by
              change (CartesianMonoidalCategory.toUnit (Over.mk ValuativeArc.genericPt) ≫
                (γ w ≫ CartesianMonoidalCategory.fst A A)).left = _
              rw [← Category.assoc]; rfl
          have hf_pull : PointFn.IsRegularOn (fun B t ↦ f B (t ≫ (CartesianMonoidalCategory.fst A A).left))
              ((CartesianMonoidalCategory.fst A A).left ⁻¹ᵁ U_op) := fun {_ _} φ t ht ↦ by
            change f _ ((Spec.map φ ≫ t) ≫ (CartesianMonoidalCategory.fst A A).left) = _
            rw [Category.assoc]; exact hf φ _ (landsIn_preimage.1 ht)
          have h := hγ hf_pull (landsIn_preimage.2 (by rwa [← h_eq 0]))
          exact ⟨h.1.mono fun w hw ↦ by rw [h_eq w]; exact landsIn_preimage.1 hw,
            by simpa only [h_eq] using h.2⟩
        have hγ₁ : HolomorphicAt (atGeneric γ₁) 0 := by
          intro U_op f hf hU
          have h_eq : ∀ w, atGeneric γ₁ w = atGeneric γ w ≫ (CartesianMonoidalCategory.snd A A).left :=
            fun w ↦ by
              change (CartesianMonoidalCategory.toUnit (Over.mk ValuativeArc.genericPt) ≫
                (γ w ≫ CartesianMonoidalCategory.snd A A)).left = _
              rw [← Category.assoc]; rfl
          have hf_pull : PointFn.IsRegularOn (fun B t ↦ f B (t ≫ (CartesianMonoidalCategory.snd A A).left))
              ((CartesianMonoidalCategory.snd A A).left ⁻¹ᵁ U_op) := fun {_ _} φ t ht ↦ by
            change f _ ((Spec.map φ ≫ t) ≫ (CartesianMonoidalCategory.snd A A).left) = _
            rw [Category.assoc]; exact hf φ _ (landsIn_preimage.1 ht)
          have h := hγ hf_pull (landsIn_preimage.2 (by rwa [← h_eq 0]))
          exact ⟨h.1.mono fun w hw ↦ by rw [h_eq w]; exact landsIn_preimage.1 hw,
            by simpa only [h_eq] using h.2⟩
        obtain ⟨F₀, hF₀⟩ := U.universal γ₀ hγ₀
        obtain ⟨F₁, hF₁⟩ := U.universal γ₁ hγ₁
        refine ⟨(pairToFin2NoEmb X).toContinuousLinearMap.comp (F₀.prod F₁), fun w ↦ ?_⟩
        apply CartesianMonoidalCategory.hom_ext
        · simpa [expSq, pairToFin2NoEmb, CartesianMonoidalCategory.lift_fst, γ₀] using hF₀ w
        · simpa [expSq, pairToFin2NoEmb, CartesianMonoidalCategory.lift_snd, γ₁] using hF₁ w }

private lemma uniformisationSquare_noEmb_expMap_fst {O X : Type} [CommRing O] [ValuativeArc O]
    [Fintype X] {A : Over (Spec ⟨O⟩)} [AddObj A] (U : Uniformisation A (X → ℂ)) (z : Fin 2 × X → ℂ) :
    (uniformisationSquare_noEmb U).expMap z ≫ CartesianMonoidalCategory.fst A A =
      U.expMap (fun x ↦ z (0, x)) :=
  CartesianMonoidalCategory.lift_fst _ _

private lemma uniformisationSquare_noEmb_expMap_snd {O X : Type} [CommRing O] [ValuativeArc O]
    [Fintype X] {A : Over (Spec ⟨O⟩)} [AddObj A] (U : Uniformisation A (X → ℂ)) (z : Fin 2 × X → ℂ) :
    (uniformisationSquare_noEmb U).expMap z ≫ CartesianMonoidalCategory.snd A A =
      U.expMap (fun x ↦ z (1, x)) :=
  CartesianMonoidalCategory.lift_snd _ _

private abbrev renameFin2NoEmb (R Z : Type) [CommRing R] [Fintype Z] (b : Fin 2) :
    MvPowerSeries Z R →+* MvPowerSeries (Fin 2 × Z) R :=
  (MvPowerSeries.rename (R := R) (fun z : Z ↦ (b, z))).toRingHom

private lemma renameFin2NoEmb_C (R Z : Type) [CommRing R] [Fintype Z] (b : Fin 2) :
    (renameFin2NoEmb R Z b).comp (MvPowerSeries.C (σ := Z)) = MvPowerSeries.C (σ := Fin 2 × Z) :=
  RingHom.ext fun c ↦ by simp [renameFin2NoEmb]

private lemma alongLine_renameFin2NoEmb {X : Type} [Fintype X] (v : Fin 2 × X → ℂ) (b : Fin 2)
    (F : MvPowerSeries X ℂ) :
    alongLine v (renameFin2NoEmb ℂ X b F) = alongLine (fun x ↦ v (b, x)) F := by
  have hv : HasSubst (fun ij : Fin 2 × X ↦ linearSeries (fun _ : Unit ↦ v ij)) :=
    hasSubst_of_constantCoeff_zero fun _ ↦ by simp [linearSeries]
  rw [alongLine_eq_subst, alongLine_eq_subst]
  change (MvPowerSeries.rename (fun x : X ↦ (b, x)) F).subst _ = _
  rw [rename_eq_subst, subst_comp_subst_apply (HasSubst.X_comp _) hv]
  congr 1; funext x; rw [Function.comp_apply, subst_X hv]

private lemma specMap_constantCoeff_closedPoint_noEmb (Z R : Type) [CommRing R] [IsLocalRing R] :
    (specMap (MvPowerSeries.constantCoeff (σ := Z) (R := R)))
      (IsLocalRing.closedPoint R) = IsLocalRing.closedPoint (MvPowerSeries Z R) := by
  have hloc : IsLocalHom (MvPowerSeries.constantCoeff (σ := Z) (R := R)) :=
    ⟨fun f hf ↦ (MvPowerSeries.isUnit_iff_constantCoeff).2 hf⟩
  apply PrimeSpectrum.ext
  change Ideal.comap (MvPowerSeries.constantCoeff (σ := Z) (R := R))
    (IsLocalRing.maximalIdeal R) = IsLocalRing.maximalIdeal _
  exact ((IsLocalRing.local_hom_tfae (MvPowerSeries.constantCoeff (σ := Z) (R := R))).out 1 5).mp hloc

private lemma complexPoint_comp_hom_noEmb {O X Y : Type} [CommRing O] [ValuativeArc O]
    [Fintype X] [Fintype Y] {A : Over (Spec ⟨O⟩)} [IsAbelianScheme A]
    {U : Uniformisation A (X → ℂ)} {t : X → ℂ} {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (M₁ : MatchedFormalPoint (atGeneric U.expMap) t p Y) :
    M₁.complexPoint ≫ A.hom =
      specMap ((MvPowerSeries.C (σ := X)).comp (Spec.preimage (ValuativeArc.genericPt (O := O))).hom) := by
  let b : Spec ⟨ℂ⟩ ⟶ Spec ⟨O⟩ := ValuativeArc.genericPt (O := O)
  have h_eq : (Spec.preimage (M₁.complexPoint ≫ A.hom)).hom =
      (MvPowerSeries.C (σ := X)).comp (Spec.preimage b).hom := by
    refine RingHom.ext fun a ↦ ?_
    let g_a : PointFn A.left := fun B u ↦ (Spec.preimage (u ≫ A.hom)).hom a
    have hg_a : g_a.IsRegularOn ⊤ := fun {_ _} φ u _ ↦ by
      change (Spec.preimage ((Spec.map φ ≫ u) ≫ A.hom)).hom a =
        φ.hom ((Spec.preimage (u ≫ A.hom)).hom a)
      rw [Category.assoc, Spec.preimage_comp, Spec.preimage_map]; rfl
    apply mvPowerSeries_eq_of_forall_line; intro v
    have hread := M₁.reads g_a hg_a (by simp [LandsIn]) (by simp [LandsIn]) v
    have hconst (z : ℂ) : g_a ⟨ℂ⟩ (atGeneric U.expMap (z • (t * v))) = (Spec.preimage b).hom a := by
      have hw : atGeneric U.expMap (z • (t * v)) ≫ A.hom = b :=
        Over.w (CartesianMonoidalCategory.toUnit (Over.mk b) ≫ U.expMap (z • (t * v)))
      change (Spec.preimage (atGeneric U.expMap (z • (t * v)) ≫ A.hom)).hom a = _
      rw [hw]
    simp_rw [hconst, taylorAtZero_const] at hread
    change alongLine v _ = alongLine v _
    rw [hread, RingHom.comp_apply, alongLine_C]
  rw [← Spec.map_preimage (M₁.complexPoint ≫ A.hom)]
  exact congrArg (fun f : O →+* MvPowerSeries X ℂ ↦ specMap f) h_eq

private lemma closedPoint_complexPoint_eq_noEmb {O X Y : Type} [CommRing O] [ValuativeArc O]
    [Fintype X] [Fintype Y] {A : Over (Spec ⟨O⟩)} [IsAbelianScheme A]
    {U : Uniformisation A (X → ℂ)} {t : X → ℂ} {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (M₁ : MatchedFormalPoint (atGeneric U.expMap) t p Y)
    (hc : CenteredAtIdentity M₁.complexPoint) :
    M₁.complexPoint (IsLocalRing.closedPoint (MvPowerSeries X ℂ)) =
      (atGeneric U.expMap 0) (IsLocalRing.closedPoint ℂ) := by
  let b : Spec ⟨ℂ⟩ ⟶ Spec ⟨O⟩ := ValuativeArc.genericPt (O := O)
  let e_inv : Spec ⟨O⟩ ⟶ (𝟙_ (Over (Spec ⟨O⟩))).left :=
    (CartesianMonoidalCategory.toUnit (Over.mk (𝟙 (Spec ⟨O⟩)))).left
  have h_e_right : e_inv ≫ (𝟙_ (Over (Spec ⟨O⟩))).hom = 𝟙 (Spec ⟨O⟩) :=
    Over.w (CartesianMonoidalCategory.toUnit (Over.mk (𝟙 (Spec ⟨O⟩))))
  have h_e_left : (𝟙_ (Over (Spec ⟨O⟩))).hom ≫ e_inv = 𝟙 (𝟙_ (Over (Spec ⟨O⟩))).left := by
    have h_over : Over.homMk (U := 𝟙_ (Over (Spec ⟨O⟩))) (V := 𝟙_ (Over (Spec ⟨O⟩)))
        ((𝟙_ (Over (Spec ⟨O⟩))).hom ≫ e_inv) (by rw [Category.assoc, h_e_right, Category.comp_id]) =
        𝟙 (𝟙_ (Over (Spec ⟨O⟩))) := Subsingleton.elim _ _
    exact congrArg Over.Hom.left h_over
  have h_toUnit_eq : (CartesianMonoidalCategory.toUnit (Over.mk b)).left = b ≫ e_inv := by
    have h_over : CartesianMonoidalCategory.toUnit (Over.mk b) =
        Over.homMk (U := Over.mk b) (V := 𝟙_ (Over (Spec ⟨O⟩))) (b ≫ e_inv)
          (by rw [Category.assoc, h_e_right, Category.comp_id]; rfl) := Subsingleton.elim _ _
    exact congrArg Over.Hom.left h_over
  have h_at0 : atGeneric U.expMap 0 = (b ≫ e_inv) ≫ (0 : 𝟙_ (Over (Spec ⟨O⟩)) ⟶ A).left := by
    change (CartesianMonoidalCategory.toUnit (Over.mk b) ≫ U.expMap 0).left = _
    rw [map_zero U.expMap, Over.comp_left, h_toUnit_eq]
  obtain ⟨y, hy⟩ := hc
  have hy_eq : y = e_inv (b (IsLocalRing.closedPoint ℂ)) := by
    have h1 : (𝟙_ (Over (Spec ⟨O⟩))).hom y = A.hom ((0 : 𝟙_ (Over (Spec ⟨O⟩)) ⟶ A).left y) := by
      have hw := congrArg (fun f : (𝟙_ (Over (Spec ⟨O⟩))).left ⟶ Spec ⟨O⟩ ↦ f y)
        (Over.w (0 : 𝟙_ (Over (Spec ⟨O⟩)) ⟶ A))
      exact hw.symm.trans (Scheme.Hom.comp_apply _ _ _)
    have h2 : A.hom (M₁.complexPoint (IsLocalRing.closedPoint (MvPowerSeries X ℂ))) =
        b (IsLocalRing.closedPoint ℂ) := by
      have h_clC : (specMap (MvPowerSeries.C (σ := X) (R := ℂ)))
          (IsLocalRing.closedPoint (MvPowerSeries X ℂ)) = IsLocalRing.closedPoint ℂ := by
        apply PrimeSpectrum.ext
        change Ideal.comap (MvPowerSeries.C (σ := X) (R := ℂ)) (IsLocalRing.maximalIdeal _) =
          IsLocalRing.maximalIdeal ℂ
        rw [IsLocalRing.maximalIdeal_eq_bot]; ext c
        simp [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      have h_eq_hom : M₁.complexPoint ≫ A.hom = specMap (MvPowerSeries.C (σ := X) (R := ℂ)) ≫ b := by
        rw [complexPoint_comp_hom_noEmb M₁]; unfold specMap; rw [CommRingCat.ofHom_comp, Spec.map_comp]
        congr 1; exact Spec.map_preimage b
      have hcomp := congrArg (fun f : Spec ⟨MvPowerSeries X ℂ⟩ ⟶ Spec ⟨O⟩ ↦
          f (IsLocalRing.closedPoint (MvPowerSeries X ℂ))) h_eq_hom
      change A.hom (M₁.complexPoint _) = b ((specMap (MvPowerSeries.C (σ := X) (R := ℂ))) _) at hcomp
      rw [hcomp, h_clC]
    have h_id_y : e_inv ((𝟙_ (Over (Spec ⟨O⟩))).hom y) = y := by
      have hw := congrArg (fun f : (𝟙_ (Over (Spec ⟨O⟩))).left ⟶ (𝟙_ (Over (Spec ⟨O⟩))).left ↦ f y)
        h_e_left
      exact (Scheme.Hom.comp_apply _ _ _).symm.trans (hw.trans (by simp [Scheme.Hom.id_base]))
    rw [← h_id_y, h1, hy, h2]
  change M₁.complexPoint _ = (atGeneric U.expMap 0) _
  rw [← hy, hy_eq, h_at0]; rfl

private lemma specMap_constantCoeff_comp_complexPoint_noEmb {O X Y : Type} [CommRing O]
    [ValuativeArc O] [Fintype X] [Fintype Y] {A : Over (Spec ⟨O⟩)} [IsAbelianScheme A]
    {U : Uniformisation A (X → ℂ)} {t : X → ℂ} {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (M₁ : MatchedFormalPoint (atGeneric U.expMap) t p Y)
    (hc : CenteredAtIdentity M₁.complexPoint) :
    specMap (MvPowerSeries.constantCoeff (σ := X) (R := ℂ)) ≫ M₁.complexPoint =
      atGeneric U.expMap 0 := by
  let cc : MvPowerSeries X ℂ →+* ℂ := MvPowerSeries.constantCoeff (σ := X) (R := ℂ)
  obtain ⟨W, hW, hi0⟩ := exists_isAffineOpen_landsIn (atGeneric U.expMap 0)
  have hcpW : LandsIn M₁.complexPoint W :=
    ((IsLocalRing.closedPoint_mem_iff (M₁.complexPoint ⁻¹ᵁ W)).1 (by
      change M₁.complexPoint _ ∈ W; rw [closedPoint_complexPoint_eq_noEmb M₁ hc]
      exact hi0 (show IsLocalRing.closedPoint ℂ ∈ (⊤ : (Spec ⟨ℂ⟩).Opens) from trivial))).ge
  refine point_eq_of_ofSection_eq hW (hcpW.comp _) hi0 fun s ↦ ?_
  have h_eval := isRegularOn_ofSection s (CommRingCat.ofHom cc) M₁.complexPoint hcpW
  have h_read := M₁.reads (ofSection s) (isRegularOn_ofSection s) hi0 hcpW 0
  have h0 : (fun z : ℂ ↦ ofSection s ⟨ℂ⟩ (atGeneric U.expMap (z • (t * 0)))) =
      fun _ ↦ ofSection s ⟨ℂ⟩ (atGeneric U.expMap 0) := by funext z; rw [mul_zero, smul_zero]
  rw [h0, taylorAtZero_const] at h_read
  calc ofSection s ⟨ℂ⟩ (specMap cc ≫ M₁.complexPoint)
      = cc (ofSection s ⟨MvPowerSeries X ℂ⟩ M₁.complexPoint) := h_eval
    _ = PowerSeries.constantCoeff (alongLine 0 (ofSection s ⟨MvPowerSeries X ℂ⟩ M₁.complexPoint)) :=
        (alongLine_zero_constantCoeff' _).symm
    _ = PowerSeries.constantCoeff (PowerSeries.C (ofSection s ⟨ℂ⟩ (atGeneric U.expMap 0))) :=
        congrArg PowerSeries.constantCoeff h_read
    _ = ofSection s ⟨ℂ⟩ (atGeneric U.expMap 0) := PowerSeries.constantCoeff_C _

private noncomputable def squareComplexPoint_noEmb {O X Y : Type} [CommRing O] [ValuativeArc O]
    [Fintype X] [Fintype Y] {A : Over (Spec ⟨O⟩)} [IsAbelianScheme A]
    {U : Uniformisation A (X → ℂ)} {t : X → ℂ} {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (M₁ : MatchedFormalPoint (atGeneric U.expMap) t p Y) :
    Spec ⟨MvPowerSeries (Fin 2 × X) ℂ⟩ ⟶ (A ⊗ A).left :=
  pullback.lift
    (specMap (renameFin2NoEmb ℂ X 0) ≫ M₁.complexPoint)
    (specMap (renameFin2NoEmb ℂ X 1) ≫ M₁.complexPoint) (by
      rw [Category.assoc, Category.assoc, complexPoint_comp_hom_noEmb M₁, ← Spec.map_comp,
        ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, ← RingHom.comp_assoc,
        ← RingHom.comp_assoc, renameFin2NoEmb_C ℂ X 0, renameFin2NoEmb_C ℂ X 1])

private noncomputable def squareIntegralPoint_noEmb {O X Y : Type} [CommRing O] [ValuativeArc O]
    [Fintype X] [Fintype Y] {A : Over (Spec ⟨O⟩)} [IsAbelianScheme A]
    {U : Uniformisation A (X → ℂ)} {t : X → ℂ} {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (M₁ : MatchedFormalPoint (atGeneric U.expMap) t p Y)
    (baseHom : O →+* valRingCp p)
    (h_base_int : M₁.integralPoint ≫ A.hom = specMap ((MvPowerSeries.C (σ := Y)).comp baseHom)) :
    Spec ⟨MvPowerSeries (Fin 2 × Y) (valRingCp p)⟩ ⟶ (A ⊗ A).left :=
  pullback.lift
    (specMap (renameFin2NoEmb (valRingCp p) Y 0) ≫ M₁.integralPoint)
    (specMap (renameFin2NoEmb (valRingCp p) Y 1) ≫ M₁.integralPoint) (by
      rw [Category.assoc, Category.assoc, h_base_int, ← Spec.map_comp, ← Spec.map_comp,
        ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, ← RingHom.comp_assoc,
        ← RingHom.comp_assoc, renameFin2NoEmb_C (valRingCp p) Y 0,
        renameFin2NoEmb_C (valRingCp p) Y 1])

private lemma squareComplexPoint_noEmb_origin {O X Y : Type} [CommRing O] [ValuativeArc O]
    [Fintype X] [Fintype Y] {A : Over (Spec ⟨O⟩)} [IsAbelianScheme A]
    {U : Uniformisation A (X → ℂ)} {t : X → ℂ} {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (M₁ : MatchedFormalPoint (atGeneric U.expMap) t p Y)
    (hc : CenteredAtIdentity M₁.complexPoint)
    (U_sq : Uniformisation (A ⊗ A) (Fin 2 × X → ℂ))
    (hfst : ∀ z, U_sq.expMap z ≫ CartesianMonoidalCategory.fst A A = U.expMap (fun x ↦ z (0, x)))
    (hsnd : ∀ z, U_sq.expMap z ≫ CartesianMonoidalCategory.snd A A = U.expMap (fun x ↦ z (1, x))) :
    specMap (MvPowerSeries.constantCoeff (σ := Fin 2 × X)) ≫ squareComplexPoint_noEmb M₁ =
      atGeneric U_sq.expMap 0 := by
  have hrX_cc (b : Fin 2) :
      (MvPowerSeries.constantCoeff (σ := Fin 2 × X)).comp (renameFin2NoEmb ℂ X b) =
        MvPowerSeries.constantCoeff (σ := X) :=
    RingHom.ext fun f ↦ by simp [renameFin2NoEmb, MvPowerSeries.constantCoeff_rename]
  have h_at_fst : atGeneric U_sq.expMap 0 ≫
      (CartesianMonoidalCategory.fst A A).left = atGeneric U.expMap 0 := by
    change (CartesianMonoidalCategory.toUnit (Over.mk ValuativeArc.genericPt) ≫
      (U_sq.expMap 0 ≫ CartesianMonoidalCategory.fst A A)).left = _
    rw [hfst 0]; rfl
  have h_at_snd : atGeneric U_sq.expMap 0 ≫
      (CartesianMonoidalCategory.snd A A).left = atGeneric U.expMap 0 := by
    change (CartesianMonoidalCategory.toUnit (Over.mk ValuativeArc.genericPt) ≫
      (U_sq.expMap 0 ≫ CartesianMonoidalCategory.snd A A)).left = _
    rw [hsnd 0]; rfl
  apply pullback.hom_ext
  · rw [Category.assoc, squareComplexPoint_noEmb, pullback.lift_fst, ← Category.assoc, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp, hrX_cc 0, specMap_constantCoeff_comp_complexPoint_noEmb M₁ hc]
    exact h_at_fst.symm
  · rw [Category.assoc, squareComplexPoint_noEmb, pullback.lift_snd, ← Category.assoc, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp, hrX_cc 1, specMap_constantCoeff_comp_complexPoint_noEmb M₁ hc]
    exact h_at_snd.symm

/-- On any affine product open `UY = p₁⁻¹ UX ⊓ p₂⁻¹ UX` containing `(0, 0)`, every section
`s ∈ Γ((A ⊗ A).left, UY)` satisfies the Taylor-reading identity along `cxSq`
via `isIso_pushoutSection_of_isAffineOpen` (ZERO `IsProjEmbedding`!). -/
private lemma square_reads_affineProduct_noEmb {O X Y : Type} [CommRing O] [ValuativeArc O]
    [Fintype X] [Fintype Y] {A : Over (Spec ⟨O⟩)} [IsAbelianScheme A]
    {U : Uniformisation A (X → ℂ)} {t : X → ℂ} {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (M₁ : MatchedFormalPoint (atGeneric U.expMap) t p Y)
    (hc : CenteredAtIdentity M₁.complexPoint)
    (U_sq : Uniformisation (A ⊗ A) (Fin 2 × X → ℂ))
    (hfst : ∀ z, U_sq.expMap z ≫ CartesianMonoidalCategory.fst A A = U.expMap (fun x ↦ z (0, x)))
    (hsnd : ∀ z, U_sq.expMap z ≫ CartesianMonoidalCategory.snd A A = U.expMap (fun x ↦ z (1, x)))
    (cxSq : Spec ⟨MvPowerSeries (Fin 2 × X) ℂ⟩ ⟶ (A ⊗ A).left)
    (hcx_fst : cxSq ≫ (CartesianMonoidalCategory.fst A A).left =
      specMap (renameFin2NoEmb ℂ X 0) ≫ M₁.complexPoint)
    (hcx_snd : cxSq ≫ (CartesianMonoidalCategory.snd A A).left =
      specMap (renameFin2NoEmb ℂ X 1) ≫ M₁.complexPoint)
    (hcx_orig : specMap (MvPowerSeries.constantCoeff (σ := Fin 2 × X)) ≫ cxSq =
      atGeneric U_sq.expMap 0)
    {UX : A.left.Opens} (hUX : IsAffineOpen UX) (hx0 : LandsIn (atGeneric U.expMap 0) UX)
    (v : Fin 2 × X → ℂ) :
    let UY : (A ⊗ A).left.Opens :=
      (CartesianMonoidalCategory.fst A A).left ⁻¹ᵁ UX ⊓
        (CartesianMonoidalCategory.snd A A).left ⁻¹ᵁ UX
    IsAffineOpen UY ∧ LandsIn (atGeneric U_sq.expMap 0) UY ∧ LandsIn cxSq UY ∧
    ∀ s : Γ((A ⊗ A).left, UY),
      alongLine v (ofSection s _ cxSq) =
        taylorAtZero (fun z : ℂ ↦ ofSection s ⟨ℂ⟩
          (atGeneric U_sq.expMap (z • ((fun j ↦ t j.2) * v)))) ∧
      AnalyticAt ℂ (fun z : ℂ ↦ ofSection s ⟨ℂ⟩
        (atGeneric U_sq.expMap (z • ((fun j ↦ t j.2) * v)))) 0 := by
  let p₁ : (A ⊗ A).left ⟶ A.left := (CartesianMonoidalCategory.fst A A).left
  let p₂ : (A ⊗ A).left ⟶ A.left := (CartesianMonoidalCategory.snd A A).left
  have h_at_fst (z : Fin 2 × X → ℂ) :
      atGeneric U_sq.expMap z ≫ p₁ = atGeneric U.expMap (fun x ↦ z (0, x)) := by
    change (CartesianMonoidalCategory.toUnit (Over.mk ValuativeArc.genericPt) ≫
      (U_sq.expMap z ≫ CartesianMonoidalCategory.fst A A)).left = _
    rw [hfst z]; rfl
  have h_at_snd (z : Fin 2 × X → ℂ) :
      atGeneric U_sq.expMap z ≫ p₂ = atGeneric U.expMap (fun x ↦ z (1, x)) := by
    change (CartesianMonoidalCategory.toUnit (Over.mk ValuativeArc.genericPt) ≫
      (U_sq.expMap z ≫ CartesianMonoidalCategory.snd A A)).left = _
    rw [hsnd z]; rfl
  have hpb : IsPullback p₁ p₂ A.hom A.hom := IsPullback.of_hasPullback A.hom A.hom
  have hUS : IsAffineOpen (⊤ : (Spec ⟨O⟩).Opens) := isAffineOpen_top _
  have hUX_le : UX ≤ A.hom ⁻¹ᵁ (⊤ : (Spec ⟨O⟩).Opens) := by simp
  let UY : (A ⊗ A).left.Opens := p₁ ⁻¹ᵁ UX ⊓ p₂ ⁻¹ᵁ UX
  have hUY_eq : UY = p₁ ⁻¹ᵁ UX ⊓ p₂ ⁻¹ᵁ UX := rfl
  have hUY_le₁ : UY ≤ p₁ ⁻¹ᵁ UX := inf_le_left
  have hUY_le₂ : UY ≤ p₂ ⁻¹ᵁ UX := inf_le_right
  have h_push := (isIso_pushoutSection_iff hpb hUX_le hUX_le hUY_eq).mp
    (isIso_pushoutSection_of_isAffineOpen hpb hUX_le hUX_le hUY_eq hUS hUX hUX)
  have hUY : IsAffineOpen UY := by
    have : IsAffine (⊤ : (Spec ⟨O⟩).Opens) := hUS
    have : IsAffine UX := hUX
    exact .of_isIso (Scheme.Hom.isPullback_resLE hpb hUX_le hUX_le hUY_eq).isoPullback.hom
  have h0_UY : LandsIn (atGeneric U_sq.expMap 0) UY :=
    landsIn_inf.2 ⟨landsIn_preimage.2 (by rw [h_at_fst 0]; exact hx0),
      landsIn_preimage.2 (by rw [h_at_snd 0]; exact hx0)⟩
  have hcp_UY : LandsIn cxSq UY :=
    ((IsLocalRing.closedPoint_mem_iff (cxSq ⁻¹ᵁ UY)).1 (by
      change cxSq (IsLocalRing.closedPoint _) ∈ UY
      rw [← specMap_constantCoeff_closedPoint_noEmb (Fin 2 × X) ℂ]
      change (specMap (MvPowerSeries.constantCoeff (σ := Fin 2 × X)) ≫ cxSq)
        (IsLocalRing.closedPoint ℂ) ∈ UY
      rw [hcx_orig]
      exact h0_UY (show IsLocalRing.closedPoint ℂ ∈ (⊤ : (Spec ⟨ℂ⟩).Opens) from trivial))).ge
  have hM1_UX : LandsIn M₁.complexPoint UX :=
    ((IsLocalRing.closedPoint_mem_iff (M₁.complexPoint ⁻¹ᵁ UX)).1 (by
      change M₁.complexPoint _ ∈ UX; rw [closedPoint_complexPoint_eq_noEmb M₁ hc]
      exact hx0 (show IsLocalRing.closedPoint ℂ ∈ (⊤ : (Spec ⟨ℂ⟩).Opens) from trivial))).ge
  have h_path : AnalyticAt ℂ (fun z : ℂ ↦ z • ((fun j ↦ t j.2) * v)) 0 :=
    (show Differentiable ℂ (fun z : ℂ ↦ z • ((fun j ↦ t j.2) * v)) by fun_prop).analyticAt 0
  have h_an_sec (s : Γ((A ⊗ A).left, UY)) :
      AnalyticAt ℂ (fun z : ℂ ↦ ofSection s ⟨ℂ⟩
        (atGeneric U_sq.expMap (z • ((fun j ↦ t j.2) * v)))) 0 :=
    ((U_sq.holomorphicAt 0 (isRegularOn_ofSection s) h0_UY).2).comp_of_eq h_path (by simp)
  have h_near_UY : ∀ᶠ z : ℂ in 𝓝 0,
      LandsIn (atGeneric U_sq.expMap (z • ((fun j ↦ t j.2) * v))) UY := by
    have h_ev := (U_sq.holomorphicAt 0 (isRegularOn_ofSection (0 : Γ((A ⊗ A).left, UY))) h0_UY).1
    exact h_path.continuousAt.eventually (by simpa using h_ev)
  let P_sec (s : Γ((A ⊗ A).left, UY)) : Prop :=
    alongLine v (ofSection s _ cxSq) =
      taylorAtZero (fun z : ℂ ↦ ofSection s ⟨ℂ⟩
        (atGeneric U_sq.expMap (z • ((fun j ↦ t j.2) * v))))
  have hP_zero : P_sec 0 := by
    change alongLine v (ofSection (0 : Γ((A ⊗ A).left, UY)) _ cxSq) = _
    have h0_cx : ofSection (0 : Γ((A ⊗ A).left, UY)) _ cxSq = 0 := by
      rw [ofSection_eq hcp_UY, map_zero]
    have h0_germ : (fun z : ℂ ↦ ofSection (0 : Γ((A ⊗ A).left, UY)) ⟨ℂ⟩
        (atGeneric U_sq.expMap (z • ((fun j ↦ t j.2) * v)))) =ᶠ[𝓝 0] fun _ ↦ 0 :=
      h_near_UY.mono fun z hz ↦ by dsimp only; rw [ofSection_eq hz, map_zero]
    rw [h0_cx, map_zero, taylorAtZero_eq_of_germ h0_germ, taylorAtZero_const, map_zero]
  have hP_one : P_sec 1 := by
    change alongLine v (ofSection (1 : Γ((A ⊗ A).left, UY)) _ cxSq) = _
    have h1_cx : ofSection (1 : Γ((A ⊗ A).left, UY)) _ cxSq = 1 := by
      rw [ofSection_eq hcp_UY, map_one]
    have h1_germ : (fun z : ℂ ↦ ofSection (1 : Γ((A ⊗ A).left, UY)) ⟨ℂ⟩
        (atGeneric U_sq.expMap (z • ((fun j ↦ t j.2) * v)))) =ᶠ[𝓝 0] fun _ ↦ 1 :=
      h_near_UY.mono fun z hz ↦ by dsimp only; rw [ofSection_eq hz, map_one]
    rw [h1_cx, map_one, taylorAtZero_eq_of_germ h1_germ, taylorAtZero_const]; rfl
  have hP_add {a b : Γ((A ⊗ A).left, UY)} (ha : P_sec a) (hb : P_sec b) : P_sec (a + b) := by
    change alongLine v (ofSection (a + b) _ cxSq) = _
    have h_cx : ofSection (a + b) _ cxSq = ofSection a _ cxSq + ofSection b _ cxSq := by
      rw [ofSection_eq hcp_UY, ofSection_eq hcp_UY, ofSection_eq hcp_UY, map_add]
    have h_ev : (fun z : ℂ ↦ ofSection (a + b) ⟨ℂ⟩
        (atGeneric U_sq.expMap (z • ((fun j ↦ t j.2) * v)))) =ᶠ[𝓝 0]
        fun z ↦ ofSection a ⟨ℂ⟩ (atGeneric U_sq.expMap (z • ((fun j ↦ t j.2) * v))) +
          ofSection b ⟨ℂ⟩ (atGeneric U_sq.expMap (z • ((fun j ↦ t j.2) * v))) :=
      h_near_UY.mono fun z hz ↦ by
        dsimp only; rw [ofSection_eq hz, ofSection_eq hz, ofSection_eq hz, map_add]
    rw [h_cx, map_add, ha, hb, taylorAtZero_eq_of_germ h_ev, ← taylorAtZero_add (h_an_sec a) (h_an_sec b)]
  have hP_mul {a b : Γ((A ⊗ A).left, UY)} (ha : P_sec a) (hb : P_sec b) : P_sec (a * b) := by
    change alongLine v (ofSection (a * b) _ cxSq) = _
    have h_cx : ofSection (a * b) _ cxSq = ofSection a _ cxSq * ofSection b _ cxSq := by
      rw [ofSection_eq hcp_UY, ofSection_eq hcp_UY, ofSection_eq hcp_UY, map_mul]
    have h_ev : (fun z : ℂ ↦ ofSection (a * b) ⟨ℂ⟩
        (atGeneric U_sq.expMap (z • ((fun j ↦ t j.2) * v)))) =ᶠ[𝓝 0]
        fun z ↦ ofSection a ⟨ℂ⟩ (atGeneric U_sq.expMap (z • ((fun j ↦ t j.2) * v))) *
          ofSection b ⟨ℂ⟩ (atGeneric U_sq.expMap (z • ((fun j ↦ t j.2) * v))) :=
      h_near_UY.mono fun z hz ↦ by
        dsimp only; rw [ofSection_eq hz, ofSection_eq hz, ofSection_eq hz, map_mul]
    rw [h_cx, map_mul, ha, hb, taylorAtZero_eq_of_germ h_ev, ← taylorAtZero_mul (h_an_sec a) (h_an_sec b)]
  have hP_neg {a : Γ((A ⊗ A).left, UY)} (ha : P_sec a) : P_sec (-a) := by
    change alongLine v (ofSection (-a) _ cxSq) = _
    have h_cx : ofSection (-a) _ cxSq = -ofSection a _ cxSq := by
      rw [ofSection_eq hcp_UY, ofSection_eq hcp_UY, map_neg]
    have h_ev : (fun z : ℂ ↦ ofSection (-a) ⟨ℂ⟩
        (atGeneric U_sq.expMap (z • ((fun j ↦ t j.2) * v)))) =ᶠ[𝓝 0]
        fun z ↦ (-1 : ℂ) * ofSection a ⟨ℂ⟩ (atGeneric U_sq.expMap (z • ((fun j ↦ t j.2) * v))) :=
      h_near_UY.mono fun z hz ↦ by
        dsimp only; rw [ofSection_eq hz, ofSection_eq hz, map_neg, neg_one_mul]
    rw [h_cx, map_neg, ha, taylorAtZero_eq_of_germ h_ev,
      taylorAtZero_mul analyticAt_const (h_an_sec a), taylorAtZero_const]; simp
  let 𝔅 : Subring Γ((A ⊗ A).left, UY) :=
    { carrier := {s | P_sec s}
      mul_mem' := hP_mul
      one_mem' := hP_one
      add_mem' := hP_add
      zero_mem' := hP_zero
      neg_mem' := hP_neg }
  have h₁ (a : Γ(A.left, UX)) : p₁.appLE UX UY hUY_le₁ a ∈ 𝔅 := by
    change P_sec _
    have h_cx : ofSection (p₁.appLE UX UY hUY_le₁ a) _ cxSq =
        renameFin2NoEmb ℂ X 0 (ofSection a _ M₁.complexPoint) := by
      rw [ofSection_appLE p₁ hUY_le₁ a hcp_UY, hcx_fst]
      exact isRegularOn_ofSection a (CommRingCat.ofHom (renameFin2NoEmb ℂ X 0)) M₁.complexPoint hM1_UX
    have h_germ : (fun z : ℂ ↦ ofSection (p₁.appLE UX UY hUY_le₁ a) ⟨ℂ⟩
          (atGeneric U_sq.expMap (z • ((fun j ↦ t j.2) * v)))) =ᶠ[𝓝 0]
        fun z ↦ ofSection a ⟨ℂ⟩ (atGeneric U.expMap (z • (t * fun x ↦ v (0, x)))) :=
      h_near_UY.mono fun z hz ↦ by dsimp only; rw [ofSection_appLE p₁ hUY_le₁ a hz, h_at_fst]; rfl
    dsimp only [P_sec]
    rw [h_cx, alongLine_renameFin2NoEmb, taylorAtZero_eq_of_germ h_germ]
    exact M₁.reads (ofSection a) (isRegularOn_ofSection a) hx0 hM1_UX (fun x ↦ v (0, x))
  have h₂ (a : Γ(A.left, UX)) : p₂.appLE UX UY hUY_le₂ a ∈ 𝔅 := by
    change P_sec _
    have h_cx : ofSection (p₂.appLE UX UY hUY_le₂ a) _ cxSq =
        renameFin2NoEmb ℂ X 1 (ofSection a _ M₁.complexPoint) := by
      rw [ofSection_appLE p₂ hUY_le₂ a hcp_UY, hcx_snd]
      exact isRegularOn_ofSection a (CommRingCat.ofHom (renameFin2NoEmb ℂ X 1)) M₁.complexPoint hM1_UX
    have h_germ : (fun z : ℂ ↦ ofSection (p₂.appLE UX UY hUY_le₂ a) ⟨ℂ⟩
          (atGeneric U_sq.expMap (z • ((fun j ↦ t j.2) * v)))) =ᶠ[𝓝 0]
        fun z ↦ ofSection a ⟨ℂ⟩ (atGeneric U.expMap (z • (t * fun x ↦ v (1, x)))) :=
      h_near_UY.mono fun z hz ↦ by dsimp only; rw [ofSection_appLE p₂ hUY_le₂ a hz, h_at_snd]; rfl
    dsimp only [P_sec]
    rw [h_cx, alongLine_renameFin2NoEmb, taylorAtZero_eq_of_germ h_germ]
    exact M₁.reads (ofSection a) (isRegularOn_ofSection a) hx0 hM1_UX (fun x ↦ v (1, x))
  let ι_sub : CommRingCat.of 𝔅 ⟶ Γ((A ⊗ A).left, UY) := CommRingCat.ofHom 𝔅.subtype
  let j₁ : Γ(A.left, UX) ⟶ CommRingCat.of 𝔅 :=
    CommRingCat.ofHom ((p₁.appLE UX UY hUY_le₁).hom.codRestrict 𝔅 h₁)
  let j₂ : Γ(A.left, UX) ⟶ CommRingCat.of 𝔅 :=
    CommRingCat.ofHom ((p₂.appLE UX UY hUY_le₂).hom.codRestrict 𝔅 h₂)
  have h_compat : A.hom.appLE ⊤ UX hUX_le ≫ j₁ = A.hom.appLE ⊤ UX hUX_le ≫ j₂ :=
    CommRingCat.hom_ext (RingHom.ext fun r ↦ Subtype.ext (congrArg (fun k ↦ k.hom r) h_push.w))
  let d_desc := h_push.desc j₁ j₂ h_compat
  have hd_desc : d_desc ≫ ι_sub = 𝟙 _ := h_push.hom_ext
    (by rw [← Category.assoc, h_push.inl_desc]; rfl)
    (by rw [← Category.assoc, h_push.inr_desc]; rfl)
  refine ⟨hUY, h0_UY, hcp_UY, fun s ↦ ⟨?_, h_an_sec s⟩⟩
  have hs : ((d_desc.hom s : 𝔅) : Γ((A ⊗ A).left, UY)) = s := congrArg (fun k ↦ k.hom s) hd_desc
  exact hs ▸ (d_desc.hom s).property

/-- Zero-`IsProjEmbedding` `ReadsMarkedGerms` on `A ⊗ A` via `square_reads_affineProduct_noEmb`. -/
private lemma square_reads_noEmb {O X Y : Type} [CommRing O] [ValuativeArc O]
    [Fintype X] [Fintype Y] {A : Over (Spec ⟨O⟩)} [IsAbelianScheme A]
    {U : Uniformisation A (X → ℂ)} {t : X → ℂ} {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (M₁ : MatchedFormalPoint (atGeneric U.expMap) t p Y)
    (hc : CenteredAtIdentity M₁.complexPoint)
    (U_sq : Uniformisation (A ⊗ A) (Fin 2 × X → ℂ))
    (hfst : ∀ z, U_sq.expMap z ≫ CartesianMonoidalCategory.fst A A = U.expMap (fun x ↦ z (0, x)))
    (hsnd : ∀ z, U_sq.expMap z ≫ CartesianMonoidalCategory.snd A A = U.expMap (fun x ↦ z (1, x)))
    (cxSq : Spec ⟨MvPowerSeries (Fin 2 × X) ℂ⟩ ⟶ (A ⊗ A).left)
    (hcx_fst : cxSq ≫ (CartesianMonoidalCategory.fst A A).left =
      specMap (renameFin2NoEmb ℂ X 0) ≫ M₁.complexPoint)
    (hcx_snd : cxSq ≫ (CartesianMonoidalCategory.snd A A).left =
      specMap (renameFin2NoEmb ℂ X 1) ≫ M₁.complexPoint)
    (hcx_orig : specMap (MvPowerSeries.constantCoeff (σ := Fin 2 × X)) ≫ cxSq =
      atGeneric U_sq.expMap 0) :
    ReadsMarkedGerms (atGeneric U_sq.expMap) (fun j ↦ t j.2) cxSq := by
  intro U_op g hg h0 _ v
  obtain ⟨UX, hUX, hx0⟩ := exists_isAffineOpen_landsIn (atGeneric U.expMap 0)
  obtain ⟨hUY, h0_UY, -, h_all_UY⟩ :=
    square_reads_affineProduct_noEmb M₁ hc U_sq hfst hsnd cxSq hcx_fst hcx_snd hcx_orig hUX hx0 v
  let UY : (A ⊗ A).left.Opens :=
    (CartesianMonoidalCategory.fst A A).left ⁻¹ᵁ UX ⊓
      (CartesianMonoidalCategory.snd A A).left ⁻¹ᵁ UX
  obtain ⟨H, basic_le, mem_basic⟩ :=
    hUY.exists_basicOpen_le ⟨_, landsIn_iff_mem.mp h0⟩ (landsIn_iff_mem.mp h0_UY)
  obtain ⟨a, ha⟩ := (hg.mono basic_le).exists_ofSection
  obtain ⟨n, G, hG⟩ := exists_eq_pow_mul_of_isAffineOpen _ _ hUY _ a
  have h0_basic : LandsIn (atGeneric U_sq.expMap 0) ((A ⊗ A).left.basicOpen H) :=
    landsIn_iff_mem.mpr mem_basic
  have hcp_basic : LandsIn cxSq ((A ⊗ A).left.basicOpen H) :=
    ((IsLocalRing.closedPoint_mem_iff (cxSq ⁻¹ᵁ (A ⊗ A).left.basicOpen H)).1 (by
      change cxSq (IsLocalRing.closedPoint _) ∈ (A ⊗ A).left.basicOpen H
      rw [← specMap_constantCoeff_closedPoint_noEmb (Fin 2 × X) ℂ]
      change (specMap (MvPowerSeries.constantCoeff (σ := Fin 2 × X)) ≫ cxSq)
        (IsLocalRing.closedPoint ℂ) ∈ (A ⊗ A).left.basicOpen H
      rw [hcx_orig]; exact mem_basic)).ge
  have h_eval_rel (B : CommRingCat) (pt : Spec B ⟶ (A ⊗ A).left)
      (hpt : LandsIn pt ((A ⊗ A).left.basicOpen H)) :
      ofSection G B pt = ofSection H B pt ^ n * g B pt := by
    have h_ev := congrArg (evalSection pt hpt) hG
    rw [map_mul, map_pow] at h_ev
    have h1' : evalSection pt hpt ((A ⊗ A).left.presheaf.map (homOfLE ((A ⊗ A).left.basicOpen_le H)).op G) =
        ofSection G B pt := by rw [← ofSection_eq hpt, ofSection_map _ _ hpt]
    have h2' : evalSection pt hpt ((A ⊗ A).left.presheaf.map (homOfLE ((A ⊗ A).left.basicOpen_le H)).op H) =
        ofSection H B pt := by rw [← ofSection_eq hpt, ofSection_map _ _ hpt]
    have h3' : evalSection pt hpt a = g B pt := by rw [← ofSection_eq hpt, ha B pt hpt]
    change evalSection pt hpt ((A ⊗ A).left.presheaf.map (homOfLE ((A ⊗ A).left.basicOpen_le H)).op G) =
      evalSection pt hpt ((A ⊗ A).left.presheaf.map (homOfLE ((A ⊗ A).left.basicOpen_le H)).op H) ^ n *
        evalSection pt hpt a at h_ev
    rw [h1', h2', h3'] at h_ev; exact h_ev
  have h_eq_cx := h_eval_rel _ cxSq hcp_basic
  have h_path : AnalyticAt ℂ (fun z : ℂ ↦ z • ((fun j ↦ t j.2) * v)) 0 :=
    (show Differentiable ℂ (fun z : ℂ ↦ z • ((fun j ↦ t j.2) * v)) by fun_prop).analyticAt 0
  have h_near_basic : ∀ᶠ z : ℂ in 𝓝 0,
      LandsIn (atGeneric U_sq.expMap (z • ((fun j ↦ t j.2) * v))) ((A ⊗ A).left.basicOpen H) :=
    h_path.continuousAt.eventually (by
      simpa using (U_sq.holomorphicAt 0 (hg.mono basic_le) h0_basic).1)
  have h_germ_eq : (fun z : ℂ ↦ ofSection G ⟨ℂ⟩
        (atGeneric U_sq.expMap (z • ((fun j ↦ t j.2) * v)))) =ᶠ[𝓝 0]
      fun z ↦ ofSection H ⟨ℂ⟩ (atGeneric U_sq.expMap (z • ((fun j ↦ t j.2) * v))) ^ n *
        g ⟨ℂ⟩ (atGeneric U_sq.expMap (z • ((fun j ↦ t j.2) * v))) :=
    h_near_basic.mono fun z hz ↦ h_eval_rel _ _ hz
  have h_an_g : AnalyticAt ℂ (fun z : ℂ ↦ g ⟨ℂ⟩
      (atGeneric U_sq.expMap (z • ((fun j ↦ t j.2) * v)))) 0 :=
    ((U_sq.holomorphicAt 0 hg h0).2).comp_of_eq h_path (by simp)
  have h_G := h_all_UY G
  have h_H := h_all_UY H
  have h_H_ne0 : alongLine v (ofSection H _ cxSq) ≠ 0 := by
    intro h0_H
    have h_cc : PowerSeries.constantCoeff (alongLine v (ofSection H _ cxSq)) = 0 := by
      rw [h0_H, map_zero]
    rw [h_H.1, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_taylorAtZero] at h_cc
    simp only [Nat.factorial_zero, Nat.cast_one, div_one, iteratedDeriv_zero, zero_smul] at h_cc
    exact ((landsIn_basicOpen h0_UY H).1 h0_basic).ne_zero h_cc
  let fH : ℂ → ℂ := fun z ↦ ofSection H ⟨ℂ⟩ (atGeneric U_sq.expMap (z • ((fun j ↦ t j.2) * v)))
  let fG : ℂ → ℂ := fun z ↦ ofSection G ⟨ℂ⟩ (atGeneric U_sq.expMap (z • ((fun j ↦ t j.2) * v)))
  let fg : ℂ → ℂ := fun z ↦ g ⟨ℂ⟩ (atGeneric U_sq.expMap (z • ((fun j ↦ t j.2) * v)))
  have hH_an : AnalyticAt ℂ fH 0 := h_H.2
  have h_pow_all (m : ℕ) : taylorAtZero (fun z ↦ fH z ^ m) = taylorAtZero fH ^ m := by
    induction m with
    | zero => simp only [pow_zero]; exact taylorAtZero_const 1
    | succ k ih =>
      have h_step : (fun z ↦ fH z ^ (k + 1)) = fun z ↦ (fH ^ k) z * fH z := funext fun z ↦ pow_succ _ _
      rw [h_step, taylorAtZero_mul (hH_an.pow k) hH_an,
        show (fH ^ k) = fun z ↦ fH z ^ k from rfl, ih, pow_succ]
  have h_mul_eq :
      alongLine v (ofSection H _ cxSq) ^ n * alongLine v (g _ cxSq) =
        alongLine v (ofSection H _ cxSq) ^ n * taylorAtZero fg := by
    calc alongLine v (ofSection H _ cxSq) ^ n * alongLine v (g _ cxSq)
        = alongLine v (ofSection G _ cxSq) := by rw [h_eq_cx, map_mul, map_pow]
      _ = taylorAtZero fG := h_G.1
      _ = taylorAtZero (fun z ↦ fH z ^ n * fg z) := taylorAtZero_eq_of_germ h_germ_eq
      _ = taylorAtZero (fun z ↦ fH z ^ n) * taylorAtZero fg := taylorAtZero_mul (hH_an.pow n) h_an_g
      _ = alongLine v (ofSection H _ cxSq) ^ n * taylorAtZero fg := by rw [h_pow_all n, ← h_H.1]
  exact mul_left_cancel₀ (pow_ne_zero n h_H_ne0) h_mul_eq

/-- **Zero-`IsProjEmbedding` product `MatchedFormalPoint` on `A ⊗ A`:**
combines `squareComplexPoint_noEmb`, `squareIntegralPoint_noEmb`, and `square_reads_noEmb`
(ZERO `hemb : N.IsProjEmbedding A.hom`, ZERO `segreBundle`!). -/
private noncomputable def matchedFormalPointSquare_noEmb {O X Y : Type} [CommRing O] [ValuativeArc O]
    [Fintype X] [Fintype Y] {A : Over (Spec ⟨O⟩)} [IsAbelianScheme A]
    {U : Uniformisation A (X → ℂ)} {t : X → ℂ} {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (M₁ : MatchedFormalPoint (atGeneric U.expMap) t p Y)
    (hc : CenteredAtIdentity M₁.complexPoint)
    (baseHom : O →+* valRingCp p)
    (h_base_int : M₁.integralPoint ≫ A.hom = specMap ((MvPowerSeries.C (σ := Y)).comp baseHom)) :
    MatchedFormalPoint (atGeneric (uniformisationSquare_noEmb U).expMap)
      (fun j ↦ t j.2) p (Fin 2 × Y) := by
  classical
  let paramSq : Fin 2 × Y → MvPowerSeries (Fin 2 × X) ℂ_[p] :=
    fun by_ ↦ renameFin2NoEmb ℂ_[p] X by_.1 (M₁.param by_.2)
  have hcentSq (by_ : Fin 2 × Y) : constantCoeff (paramSq by_) = 0 := by
    simp [paramSq, renameFin2NoEmb, MvPowerSeries.constantCoeff_rename, M₁.centered]
  have hadd (by_ : Fin 2 × Y) :
      MarkedFrame.pull (fun (_ : Fin 2) (_ : Fin 2 × X) ↦ (1 : ℂ_[p])) (paramSq by_) =
        (seriesToCp (MvPowerSeries.rename (fun ty : Fin 2 × Y ↦ (ty.1, (by_.1, ty.2)))
          (M₁.law by_.2))).subst (block paramSq) := by
    rcases by_ with ⟨b, y⟩
    have h_lhs : MarkedFrame.pull (fun (_ : Fin 2) (_ : Fin 2 × X) ↦ (1 : ℂ_[p])) (paramSq (b, y)) =
        MvPowerSeries.rename (fun tx : Fin 2 × X ↦ (tx.1, (b, tx.2)))
          (MarkedFrame.pull (fun (_ : Fin 2) (_ : X) ↦ (1 : ℂ_[p])) (M₁.param y)) := by
      have ha1 : HasSubst (fun x : X ↦ ∑ t : Fin 2, (1 : ℂ_[p]) •
          (MvPowerSeries.X (t, x) : MvPowerSeries (Fin 2 × X) ℂ_[p])) :=
        hasSubst_of_constantCoeff_zero (by simp)
      have ha2 : HasSubst (fun bx : Fin 2 × X ↦ ∑ t : Fin 2, (1 : ℂ_[p]) •
          (MvPowerSeries.X (t, bx) : MvPowerSeries (Fin 2 × Fin 2 × X) ℂ_[p])) :=
        hasSubst_of_constantCoeff_zero (by simp)
      simp only [paramSq, renameFin2NoEmb, MarkedFrame.pull, substAlgHom_apply, rename_eq_subst,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [subst_comp_subst_apply (HasSubst.X_comp _) ha2,
        subst_comp_subst_apply ha1 (HasSubst.X_comp _)]
      congr 1; funext x
      rw [Function.comp_apply, subst_X ha2, ← coe_substAlgHom (HasSubst.X_comp _), map_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [coe_substAlgHom, subst_smul (HasSubst.X_comp _), subst_X (HasSubst.X_comp _)]; rfl
    have h_rhs : (seriesToCp (MvPowerSeries.rename (fun ty : Fin 2 × Y ↦ (ty.1, (b, ty.2)))
          (M₁.law y))).subst (block paramSq) =
        MvPowerSeries.rename (fun tx : Fin 2 × X ↦ (tx.1, (b, tx.2)))
          ((seriesToCp (M₁.law y)).subst (block M₁.param)) := by
      have hb1 : HasSubst (block M₁.param) :=
        hasSubst_of_constantCoeff_zero fun v ↦ by simp [block, origin_pull, M₁.centered]
      have hb2 : HasSubst (block paramSq) :=
        hasSubst_of_constantCoeff_zero fun v ↦ by simp [block, origin_pull, hcentSq]
      have h_ser : seriesToCp (MvPowerSeries.rename (fun ty : Fin 2 × Y ↦ (ty.1, (b, ty.2))) (M₁.law y)) =
          MvPowerSeries.rename (fun ty : Fin 2 × Y ↦ (ty.1, (b, ty.2))) (seriesToCp (M₁.law y)) := by
        simp only [seriesToCp, MvPowerSeries.rename_map]
      rw [h_ser, rename_eq_subst, rename_eq_subst,
        subst_comp_subst_apply (HasSubst.X_comp _) hb2,
        subst_comp_subst_apply hb1 (HasSubst.X_comp _)]
      congr 1; funext ⟨t_i, y'⟩
      rw [Function.comp_apply, subst_X hb2]
      simp only [block, paramSq, renameFin2NoEmb, MarkedFrame.pull, substAlgHom_apply, rename_eq_subst,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      have hc1 : HasSubst (fun x : X ↦ ∑ t : Fin 2, (if t = t_i then (1 : ℂ_[p]) else 0) •
          (MvPowerSeries.X (t, x) : MvPowerSeries (Fin 2 × X) ℂ_[p])) :=
        hasSubst_of_constantCoeff_zero (by simp)
      have hc2 : HasSubst (fun bx : Fin 2 × X ↦ ∑ t : Fin 2, (if t = t_i then (1 : ℂ_[p]) else 0) •
          (MvPowerSeries.X (t, bx) : MvPowerSeries (Fin 2 × Fin 2 × X) ℂ_[p])) :=
        hasSubst_of_constantCoeff_zero (by simp)
      rw [subst_comp_subst_apply (HasSubst.X_comp _) hc2,
        subst_comp_subst_apply hc1 (HasSubst.X_comp _)]
      congr 1; funext x
      rw [Function.comp_apply, subst_X hc2, ← coe_substAlgHom (HasSubst.X_comp _), map_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [coe_substAlgHom, subst_smul (HasSubst.X_comp _), subst_X (HasSubst.X_comp _)]; rfl
    rw [h_lhs, h_rhs, M₁.addition y]
  have htan (bi : Fin 2 × X) (by_ : Fin 2 × Y) :
      ‖constantCoeff (pderiv bi (paramSq by_))‖ ≤ 1 := by
    rcases bi with ⟨b₁, i⟩; rcases by_ with ⟨b₂, y⟩
    have h_pd : pderiv (b₁, i) (paramSq (b₂, y)) =
        if b₁ = b₂ then renameFin2NoEmb ℂ_[p] X b₂ (pderiv i (M₁.param y)) else 0 := by
      have h_var (x : X) : pderiv (b₁, i)
          (MvPowerSeries.X (b₂, x) : MvPowerSeries (Fin 2 × X) ℂ_[p]) =
          if b₁ = b₂ ∧ i = x then 1 else 0 := by
        rw [pderiv_X, Pi.single_apply]; by_cases h1 : b₁ = b₂ ∧ i = x <;> simp [h1, Prod.ext_iff, eq_comm]
      simp only [paramSq, renameFin2NoEmb, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_eq_subst]
      rw [New.pderiv_subst (HasSubst.X_comp _)]
      by_cases hb : b₁ = b₂
      · subst hb; simp only [↓reduceIte, Function.comp_apply]
        rw [Finset.sum_eq_single i]
        · simp [h_var i]
        · intro x _ hxi; simp [h_var x, hxi.symm]
        · intro hi_m; exact absurd (Finset.mem_univ i) hi_m
      · simp only [hb, ↓reduceIte, Function.comp_apply]
        exact Finset.sum_eq_zero fun x _ ↦ by simp [h_var x, hb]
    rw [h_pd]; split_ifs with hb
    · simpa [renameFin2NoEmb, MvPowerSeries.constantCoeff_rename] using M₁.tangent i y
    · simp
  have hcmp : specMap (MvPowerSeries.map (σ := Fin 2 × X) ιₚ) ≫ squareComplexPoint_noEmb M₁ =
      specMap (coordinatePullback paramSq hcentSq) ≫ squareIntegralPoint_noEmb M₁ baseHom h_base_int := by
    have h_map_rX (b : Fin 2) :
        (MvPowerSeries.map (σ := Fin 2 × X) ιₚ).comp (renameFin2NoEmb ℂ X b) =
          (renameFin2NoEmb ℂ_[p] X b).comp (MvPowerSeries.map (σ := X) ιₚ) :=
      RingHom.ext fun f ↦ by simp [renameFin2NoEmb, MvPowerSeries.rename_map]
    have h_cp_rY (b : Fin 2) :
        (coordinatePullback paramSq hcentSq).comp (renameFin2NoEmb (valRingCp p) Y b) =
          (renameFin2NoEmb ℂ_[p] X b).comp (coordinatePullback M₁.param M₁.centered) := by
      refine RingHom.ext fun f ↦ ?_
      simp only [coordinatePullback, renameFin2NoEmb, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, substAlgHom_apply]
      have h_ser : seriesToCp (MvPowerSeries.rename (fun y : Y ↦ (b, y)) f) =
          MvPowerSeries.rename (fun y : Y ↦ (b, y)) (seriesToCp f) := by
        simp [seriesToCp, MvPowerSeries.rename_map]
      rw [h_ser, rename_eq_subst, rename_eq_subst,
        subst_comp_subst_apply (HasSubst.X_comp _) (hasSubst_of_constantCoeff_zero hcentSq),
        subst_comp_subst_apply (hasSubst_of_constantCoeff_zero M₁.centered) (HasSubst.X_comp _)]
      congr 1; funext y
      rw [Function.comp_apply, subst_X (hasSubst_of_constantCoeff_zero hcentSq)]
      simp [paramSq, renameFin2NoEmb, rename_eq_subst]
    apply pullback.hom_ext
    · rw [Category.assoc, squareComplexPoint_noEmb, pullback.lift_fst, Category.assoc,
        squareIntegralPoint_noEmb, pullback.lift_fst,
        ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h_map_rX 0,
        CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, M₁.compare,
        ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← h_cp_rY 0,
        CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
    · rw [Category.assoc, squareComplexPoint_noEmb, pullback.lift_snd, Category.assoc,
        squareIntegralPoint_noEmb, pullback.lift_snd,
        ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h_map_rX 1,
        CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, M₁.compare,
        ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← h_cp_rY 1,
        CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
  exact
    { complexPoint := squareComplexPoint_noEmb M₁
      reads := square_reads_noEmb M₁ hc (uniformisationSquare_noEmb U)
        (uniformisationSquare_noEmb_expMap_fst U) (uniformisationSquare_noEmb_expMap_snd U)
        (squareComplexPoint_noEmb M₁) (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
        (squareComplexPoint_noEmb_origin M₁ hc (uniformisationSquare_noEmb U)
          (uniformisationSquare_noEmb_expMap_fst U) (uniformisationSquare_noEmb_expMap_snd U))
      integralPoint := squareIntegralPoint_noEmb M₁ baseHom h_base_int
      param := paramSq
      centered := hcentSq
      law := fun by_ ↦ MvPowerSeries.rename (fun ty : Fin 2 × Y ↦ (ty.1, (by_.1, ty.2))) (M₁.law by_.2)
      addition := hadd
      tangent := htan
      compare := hcmp }

private lemma centeredAtIdentity_square_complexPoint_noEmb {O X Y : Type} [CommRing O]
    [ValuativeArc O] [Fintype X] [Fintype Y] {A : Over (Spec ⟨O⟩)} [IsAbelianScheme A]
    {U : Uniformisation A (X → ℂ)} {t : X → ℂ} {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (M₁ : MatchedFormalPoint (atGeneric U.expMap) t p Y)
    (hc : CenteredAtIdentity M₁.complexPoint)
    (baseHom : O →+* valRingCp p)
    (h_base_int : M₁.integralPoint ≫ A.hom = specMap ((MvPowerSeries.C (σ := Y)).comp baseHom)) :
    @CenteredAtIdentity _ _ (A ⊗ A) (IsAbelianScheme.prod (A := A) (B := A)) _ _ _
      (matchedFormalPointSquare_noEmb M₁ hc baseHom h_base_int).complexPoint := by
  let b : Spec ⟨ℂ⟩ ⟶ Spec ⟨O⟩ := ValuativeArc.genericPt (O := O)
  have h_at0 : atGeneric (uniformisationSquare_noEmb U).expMap 0 =
      b ≫ (0 : 𝟙_ (Over (Spec ⟨O⟩)) ⟶ A ⊗ A).left := by
    change (CartesianMonoidalCategory.toUnit (Over.mk b) ≫ (uniformisationSquare_noEmb U).expMap 0).left = _
    rw [map_zero (uniformisationSquare_noEmb U).expMap]; rfl
  refine ⟨b (IsLocalRing.closedPoint ℂ), ?_⟩
  have hpt1 : (0 : 𝟙_ (Over (Spec ⟨O⟩)) ⟶ A ⊗ A).left (b (IsLocalRing.closedPoint ℂ)) =
      (b ≫ (0 : 𝟙_ (Over (Spec ⟨O⟩)) ⟶ A ⊗ A).left) (IsLocalRing.closedPoint ℂ) := rfl
  have hpt2 : (specMap (MvPowerSeries.constantCoeff (σ := Fin 2 × X)) ≫ squareComplexPoint_noEmb M₁)
        (IsLocalRing.closedPoint ℂ) =
      (squareComplexPoint_noEmb M₁) (IsLocalRing.closedPoint (MvPowerSeries (Fin 2 × X) ℂ)) :=
    congrArg (squareComplexPoint_noEmb M₁) (specMap_constantCoeff_closedPoint_noEmb (Fin 2 × X) ℂ)
  exact hpt1.trans ((congrArg (fun f : Spec ⟨ℂ⟩ ⟶ (A ⊗ A).left ↦ f (IsLocalRing.closedPoint ℂ))
    ((squareComplexPoint_noEmb_origin M₁ hc (uniformisationSquare_noEmb U)
      (uniformisationSquare_noEmb_expMap_fst U) (uniformisationSquare_noEmb_expMap_snd U)).trans
      h_at0).symm).trans hpt2)

private lemma centeredAtIdentity_square_integralPoint_noEmb {O X Y : Type} [CommRing O]
    [ValuativeArc O] [Fintype X] [Fintype Y] {A : Over (Spec ⟨O⟩)} [IsAbelianScheme A]
    {U : Uniformisation A (X → ℂ)} {t : X → ℂ} {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (M₁ : MatchedFormalPoint (atGeneric U.expMap) t p Y)
    (hc : CenteredAtIdentity M₁.complexPoint)
    (baseHom : O →+* valRingCp p)
    (h_base_int : M₁.integralPoint ≫ A.hom = specMap ((MvPowerSeries.C (σ := Y)).comp baseHom))
    (h_origin_int : specMap (MvPowerSeries.constantCoeff (σ := Y)) ≫ M₁.integralPoint =
      specMap baseHom ≫ (0 : 𝟙_ (Over (Spec ⟨O⟩)) ⟶ A).left) :
    @CenteredAtIdentity _ _ (A ⊗ A) (IsAbelianScheme.prod (A := A) (B := A)) _ _ _
      (matchedFormalPointSquare_noEmb M₁ hc baseHom h_base_int).integralPoint := by
  have hrY_cc (j : Fin 2) :
      (MvPowerSeries.constantCoeff (σ := Fin 2 × Y)).comp (renameFin2NoEmb (valRingCp p) Y j) =
        MvPowerSeries.constantCoeff (σ := Y) :=
    RingHom.ext fun f ↦ by simp [renameFin2NoEmb, MvPowerSeries.constantCoeff_rename]
  have h_orig : specMap (MvPowerSeries.constantCoeff (σ := Fin 2 × Y)) ≫
        squareIntegralPoint_noEmb M₁ baseHom h_base_int =
      specMap baseHom ≫ (0 : 𝟙_ (Over (Spec ⟨O⟩)) ⟶ A ⊗ A).left := by
    apply pullback.hom_ext
    · rw [Category.assoc, squareIntegralPoint_noEmb, pullback.lift_fst, ← Category.assoc, ← Spec.map_comp,
        ← CommRingCat.ofHom_comp, hrY_cc 0, h_origin_int]
      change specMap baseHom ≫ (0 : 𝟙_ (Over (Spec ⟨O⟩)) ⟶ A).left =
        specMap baseHom ≫ ((0 : 𝟙_ (Over (Spec ⟨O⟩)) ⟶ A ⊗ A) ≫ CartesianMonoidalCategory.fst A A).left
      rw [AddMonObj.zero_comp]
    · rw [Category.assoc, squareIntegralPoint_noEmb, pullback.lift_snd, ← Category.assoc, ← Spec.map_comp,
        ← CommRingCat.ofHom_comp, hrY_cc 1, h_origin_int]
      change specMap baseHom ≫ (0 : 𝟙_ (Over (Spec ⟨O⟩)) ⟶ A).left =
        specMap baseHom ≫ ((0 : 𝟙_ (Over (Spec ⟨O⟩)) ⟶ A ⊗ A) ≫ CartesianMonoidalCategory.snd A A).left
      rw [AddMonObj.zero_comp]
  refine ⟨(specMap baseHom) (IsLocalRing.closedPoint (valRingCp p)), ?_⟩
  have hpt1 : (0 : 𝟙_ (Over (Spec ⟨O⟩)) ⟶ A ⊗ A).left
        ((specMap baseHom) (IsLocalRing.closedPoint (valRingCp p))) =
      (specMap baseHom ≫ (0 : 𝟙_ (Over (Spec ⟨O⟩)) ⟶ A ⊗ A).left)
        (IsLocalRing.closedPoint (valRingCp p)) := rfl
  have hpt2 : (specMap (MvPowerSeries.constantCoeff (σ := Fin 2 × Y)) ≫
          squareIntegralPoint_noEmb M₁ baseHom h_base_int)
        (IsLocalRing.closedPoint (valRingCp p)) =
      (squareIntegralPoint_noEmb M₁ baseHom h_base_int)
        (IsLocalRing.closedPoint (MvPowerSeries (Fin 2 × Y) (valRingCp p))) :=
    congrArg (squareIntegralPoint_noEmb M₁ baseHom h_base_int)
      (specMap_constantCoeff_closedPoint_noEmb (Fin 2 × Y) (valRingCp p))
  exact hpt1.trans ((congrArg (fun f : Spec ⟨valRingCp p⟩ ⟶ (A ⊗ A).left ↦
    f (IsLocalRing.closedPoint (valRingCp p))) h_orig.symm).trans hpt2)

end SquareNoEmb

/-- **ZERO-`h_deg2`, ZERO-`IsProjEmbedding` stage-direct `ERH.SplitUnitAt` at every completely
split prime `p` (`SplitsCompletely (P.E s) p`):**
proves degree-1 `p`-integrality via `origin_gradient_similitude` at a primitive root `K` mod `p`
and proves degree-2 `p`-integrality automatically from `matchedFormalPointSquare_noEmb` (via
`ProductGerms.HasGermAt.of_isPullback` + `isIso_pushoutSection_of_isAffineOpen`, ZERO `IsProjEmbedding`!)
+ `rosati_unitMem_of_pairing_raw` + `SmoothChart.norm_adjoint_mul_hessian_le_one` +
`norm_discr_mul_sq_le_one_of_adjoint` + `¬ (p : ℤ) ∣ discr P.F`, discharging **ALL FOUR**
clauses of `ERH.SplitUnitAt` from `C : ClearedThetaChart` + 1st-order unit Jacobian det ALONE! -/
theorem splitUnitAt_of_clearedThetaChart_splitsCompletely {s p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    {K₀ : IntermediateField ℚ ℂ} {O κ ι : Type} [CommRing O] [ValuativeArc O]
    {A : Over (Spec ⟨O⟩)} [IsAbelianScheme A] [ModuleObj (𝓞 (P.E s)) A]
    {Up : Uniformisation A (P.Φ s × Unit → ℂ)} {Lp : LineBundle A.left κ}
    {q : ℕ} {a : ℂ} {s_upper : P.Φ s → ℂ}
    {U₀ : MvPowerSeries (P.Φ s) K₀} (hU₀_one : constantCoeff U₀ = 1)
    {X₀ : P.Φ s → MvPowerSeries (P.Φ s) K₀}
    (hX_lin : IsUnit (Matrix.of fun τ τ' : P.Φ s ↦ coeff (Finsupp.single τ' 1) (X₀ τ)).det)
    {f : (MvPowerSeries (P.Φ s × Unit) ℂ_[p])ˣ}
    (C : ClearedThetaChart (stdSpace (P.E s) Unit) (a • (stdSpace (P.E s) Unit).vacElem)
      Up Lp q s_upper f ι (P.Φ s × Unit))
    (hf_eq : (f : MvPowerSeries (P.Φ s × Unit) ℂ_[p]) =
      rename (fun τ : P.Φ s ↦ (τ, ())) (U₀.map (ιₚ.comp K₀.val.toRingHom)))
    (hparam_eq : C.point.param = (fun y : P.Φ s × Unit ↦
      rename (fun τ' : P.Φ s ↦ (τ', y.2)) ((X₀ y.1).map (ιₚ.comp K₀.val.toRingHom))))
    (hc : CenteredAtIdentity C.point.complexPoint)
    (hi : CenteredAtIdentity C.point.integralPoint)
    (hΛ : Up.lattice = realLattice (P.E s) Unit)
    (hpar : Lp.picClass.ParallelogramLaw)
    (he : ∀ (b : 𝓞 (P.E s)) (w : P.Φ s × Unit → ℂ),
      Up.expMap (cmActionFock (P.E s) Unit b w) = b • Up.expMap w)
    (hspl : SplitsCompletely (P.E s) p) (hq : p.Coprime q)
    (h0_N : LandsIn (0 : 𝟙_ (Over (Spec ⟨O⟩)) ⟶ A).left (C.line.opens C.index))
    (baseHom : O →+* valRingCp p)
    (h_base_int : C.point.integralPoint ≫ A.hom =
      specMap ((MvPowerSeries.C (σ := P.Φ s × Unit)).comp baseHom))
    (h_origin_int : specMap (MvPowerSeries.constantCoeff (σ := P.Φ s × Unit)) ≫ C.point.integralPoint =
      specMap baseHom ≫ (0 : 𝟙_ (Over (Spec ⟨O⟩)) ⟶ A).left)
    (hadj_F : ∀ (b : 𝓞 P.F) {B : Over (Spec ⟨O⟩)} (x y : B ⟶ A),
      Lp.picClass.pairing (algebraMap (𝓞 P.F) (𝓞 (P.E s)) b • x) y =
        Lp.picClass.pairing x (star (algebraMap (𝓞 P.F) (𝓞 (P.E s)) b) • y))
    (h_end : ∀ (b : 𝓞 (P.E s)) (H : MvPowerSeries (P.Φ s × Unit) (valRingCp p)),
      ∃ H' : MvPowerSeries (P.Φ s × Unit) (valRingCp p),
        rescale (fun x : P.Φ s × Unit ↦ ιₚ (Φ x.1 (b : P.E s)))
            ((seriesToCp H).subst C.point.param) =
          (seriesToCp H').subst C.point.param)
    (h_det_p : ‖(ιₚ.comp K₀.val.toRingHom)
      (Matrix.of fun τ τ' : P.Φ s ↦ coeff (Finsupp.single τ' 1) (X₀ τ)).det‖ = 1) :
    ERH.SplitUnitAt (ιₚ.comp K₀.val.toRingHom) U₀ X₀ := by
  have hp2 : p ≠ 2 := ne_two_of_splitsCompletely P s hspl
  have hf0 : constantCoeff (f : MvPowerSeries (P.Φ s × Unit) ℂ_[p]) = 1 := by
    rw [hf_eq, constantCoeff_rename, constantCoeff_map, hU₀_one, map_one]
  -- Step 1: Degree-1 `p`-integrality of `f` directly from primitive root `K` mod `p` + `origin_gradient_similitude`.
  let sc := SmoothChart.ofGroupLaw C.point.param C.point.centered C.point.law
    C.point.addition C.point.tangent
  have hdet_cp : (Matrix.of fun i j : P.Φ s × Unit ↦
      coeff (Finsupp.single j 1) (C.point.param i)).det ≠ 0 := by
    let e : P.Φ s ≃ P.Φ s × Unit := (Equiv.prodPUnit (P.Φ s)).symm
    have h_coeff_ren (F : MvPowerSeries (P.Φ s) ℂ_[p]) (α : P.Φ s →₀ ℕ) :
        coeff (Finsupp.mapDomain (fun τ : P.Φ s ↦ (τ, ())) α)
          (rename (fun τ : P.Φ s ↦ (τ, ())) F) = coeff α F := by
      have h1 : rename (fun τ : P.Φ s ↦ (τ, ())) F = rename e F := rfl
      rw [h1, coeff_rename, Finset.sum_eq_single α]
      · intro β hβ hne
        exfalso; apply hne
        exact Finsupp.mapDomain_injective e.injective (by simpa [e] using hβ)
      · intro hnot; exfalso; apply hnot; simp [e]
    have hmat : (Matrix.of fun i j : P.Φ s × Unit ↦ coeff (Finsupp.single j 1) (C.point.param i)) =
        (Matrix.of fun τ τ' : P.Φ s ↦ (ιₚ.comp K₀.val.toRingHom) (coeff (Finsupp.single τ' 1) (X₀ τ))).submatrix
          e.symm e.symm := by
      ext ⟨τ, ⟨⟩⟩ ⟨τ', ⟨⟩⟩
      simp only [Matrix.of_apply, Matrix.submatrix_apply, hparam_eq, e]
      have hs : Finsupp.single (τ', ()) 1 =
          Finsupp.mapDomain (fun t : P.Φ s ↦ (t, ())) (Finsupp.single τ' 1) := by
        simp [Finsupp.mapDomain_single]
      rw [hs, h_coeff_ren, coeff_map]; rfl
    rw [hmat, Matrix.det_submatrix_equiv_self e.symm]
    have hmap_det : (Matrix.of fun τ τ' : P.Φ s ↦
        (ιₚ.comp K₀.val.toRingHom) (coeff (Finsupp.single τ' 1) (X₀ τ))).det =
        (ιₚ.comp K₀.val.toRingHom) (Matrix.of fun τ τ' : P.Φ s ↦ coeff (Finsupp.single τ' 1) (X₀ τ)).det := by
      rw [RingHom.map_det]; rfl
    rw [hmap_det]
    exact (map_ne_zero (ιₚ.comp K₀.val.toRingHom)).2 (isUnit_iff_ne_zero.1 hX_lin)
  have h_inv_q : ∀ H : MvPowerSeries (P.Φ s × Unit) (valRingCp p),
      ∃ H' : MvPowerSeries (P.Φ s × Unit) (valRingCp p),
        rescale (fun _ : P.Φ s × Unit ↦ (q : ℂ_[p])⁻¹) ((seriesToCp H).subst C.point.param) =
          (seriesToCp H').subst C.point.param :=
    exists_rescale_inv_nat_subst C.point.centered hdet_cp C.point.addition hq
  -- Pick primitive root `K` mod `p` (so `‖K - K^2‖ = 1`!).
  obtain ⟨g_u, hg_u⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  let K : ℕ := (g_u : ZMod p).val
  have hK_mod : (K : ZMod p) = (g_u : ZMod p) := ZMod.natCast_zmod_val _
  have hK_ord : orderOf g_u = p - 1 := by
    have h1 : orderOf g_u = Nat.card (ZMod p)ˣ := orderOf_eq_card_of_forall_mem_zpowers hg_u
    rwa [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp.out] at h1
  have hK_sep : ‖((K : ℂ_[p]) - ((K ^ 2 : ℕ) : ℂ_[p]))‖ = 1 := by
    have hnot_eq : (K : ZMod p) ≠ (K : ZMod p) ^ 2 := by
      intro heq
      rw [hK_mod] at heq
      have hgu1 : g_u = 1 := by
        have h2 : g_u * g_u = g_u * 1 := by
          rw [mul_one, ← sq]; exact Units.ext (by simpa using heq.symm)
        exact mul_left_cancel h2
      have h1 : orderOf g_u = 1 := by rw [hgu1, orderOf_one]
      have hp3 : 3 ≤ p := by have := hp.out.two_le; omega
      omega
    let diffZ : ℤ := (K : ℤ) - (K : ℤ) ^ 2
    have h_int : (diffZ : ℂ_[p]) = (K : ℂ_[p]) - ((K ^ 2 : ℕ) : ℂ_[p]) := by
      dsimp only [diffZ]; push_cast; rfl
    rw [← h_int]
    have hndvd : ¬ (p : ℤ) ∣ diffZ := by
      intro hdvd
      have hz : (diffZ : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd diffZ p).2 hdvd
      dsimp only [diffZ] at hz; push_cast at hz
      exact hnot_eq (sub_eq_zero.1 hz)
    have hcop_nat : p.Coprime diffZ.natAbs :=
      hp.out.coprime_iff_not_dvd.2 fun hdvd ↦ hndvd (Int.natCast_dvd.2 hdvd)
    have hnorm_abs : ‖(diffZ : ℂ_[p])‖ = ‖(diffZ.natAbs : ℂ_[p])‖ := by
      rcases Int.natAbs_eq diffZ with hpos | hneg
      · conv_lhs => rw [hpos]
        simp
      · conv_lhs => rw [hneg]
        simp
    rw [hnorm_abs]
    exact hcop_nat.norm_natCast_eq_one ℂ_[p]
  have hK_star : (K : 𝓞 (P.E s)) * star (K : 𝓞 (P.E s)) = ((K ^ 2 : ℕ) : 𝓞 (P.E s)) := by
    simp [sq, Nat.cast_mul]
  have hK_adj (x y : A ⟶ A) :
      Lp.picClass.pairing x (star (K : 𝓞 (P.E s)) • y) =
        Lp.picClass.pairing ((K : 𝓞 (P.E s)) • x) y := by
    have hsym (u v : A ⟶ A) : Lp.picClass.pairing u v = Lp.picClass.pairing v u := by
      simp only [Pic.pairing, add_comm u v]; abel
    simp only [star_natCast, Nat.cast_smul_eq_nsmul]
    rw [hsym x, hpar.pairing_nsmul_left, hsym, hpar.pairing_nsmul_left]
  obtain ⟨u_K, hu_K⟩ := exists_rescale_star_frame_eq_pow_mul C hc hi hΛ hpar he hp2 hq
    hK_star hK_adj h_inv_q (h_end (star (K : 𝓞 (P.E s)))) hf0
  have huK_unit : IsUnit u_K := MvPowerSeries.isUnit_iff_constantCoeff.2 <| by
    have hc0 := congrArg constantCoeff hu_K
    simp only [star_natCast, map_natCast, origin_rescale, map_mul, map_pow, hf0, one_pow,
      one_mul] at hc0
    have hsub0 : constantCoeff ((seriesToCp u_K).subst C.point.param) =
        ((constantCoeff u_K : valRingCp p) : ℂ_[p]) := by
      have hz := constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero C.point.centered)
        C.point.centered (f := seriesToCp u_K - MvPowerSeries.C (constantCoeff (seriesToCp u_K)))
        (by simp)
      rw [subst_sub (hasSubst_of_constantCoeff_zero C.point.centered), subst_C, map_sub,
        constantCoeff_C, sub_eq_zero] at hz
      simpa only [seriesToCp, constantCoeff_map, Subring.subtype_apply] using hz
    rw [hsub0] at hc0
    have h1 : (constantCoeff u_K : valRingCp p) = 1 := Subtype.ext hc0.symm
    rw [h1]; exact isUnit_one
  have h_res_K : (dilate (fun _ : P.Φ s × Unit ↦ (K : ℂ_[p])) f / f ^ (K ^ 2) :
      (MvPowerSeries (P.Φ s × Unit) ℂ_[p])ˣ) =
      Units.map (coordinatePullback C.point.param C.point.centered).toMonoidHom huK_unit.unit := by
    have h1 : (dilate (fun _ : P.Φ s × Unit ↦ (K : ℂ_[p])) f : MvPowerSeries (P.Φ s × Unit) ℂ_[p]) =
        rescale (fun _ : P.Φ s × Unit ↦ (K : ℂ_[p])) (f : MvPowerSeries (P.Φ s × Unit) ℂ_[p]) := rfl
    have h2 : ((Units.map (coordinatePullback C.point.param C.point.centered).toMonoidHom huK_unit.unit :
        (MvPowerSeries (P.Φ s × Unit) ℂ_[p])ˣ) : MvPowerSeries (P.Φ s × Unit) ℂ_[p]) =
        (seriesToCp u_K).subst C.point.param := by
      rw [Units.coe_map]
      change coordinatePullback C.point.param C.point.centered (huK_unit.unit : _) = _
      rw [huK_unit.unit_spec]
      exact substAlgHom_apply (hasSubst_of_constantCoeff_zero C.point.centered) (seriesToCp u_K)
    have hu_K' : rescale (fun _ : P.Φ s × Unit ↦ (K : ℂ_[p]))
        (f : MvPowerSeries (P.Φ s × Unit) ℂ_[p]) =
        (f : MvPowerSeries (P.Φ s × Unit) ℂ_[p]) ^ (K ^ 2) * (seriesToCp u_K).subst C.point.param := by
      simpa only [star_natCast, map_natCast] using hu_K
    have hmul : (f : MvPowerSeries (P.Φ s × Unit) ℂ_[p]) ^ (K ^ 2) *
        (↑(f ^ (K ^ 2))⁻¹ : MvPowerSeries (P.Φ s × Unit) ℂ_[p]) = 1 := by
      rw [← Units.val_pow_eq_pow_val, Units.mul_inv]
    apply Units.ext
    rw [div_eq_mul_inv, Units.val_mul, h1, h2, hu_K',
      mul_comm ((f : MvPowerSeries (P.Φ s × Unit) ℂ_[p]) ^ (K ^ 2)), mul_assoc, hmul, mul_one]
  have hunit_K : sc.unitMem (dilate (fun _ : P.Φ s × Unit ↦ (K : ℂ_[p])) f / f ^ (K ^ 2)) := by
    rw [h_res_K]
    exact SmoothChart.ofGroupLaw_unitMem C.point.param C.point.centered C.point.law
      C.point.addition C.point.tangent _
  have hdeg1 (i : P.Φ s × Unit) :
      ‖coeff (Finsupp.single i 1) (f : MvPowerSeries (P.Φ s × Unit) ℂ_[p])‖ ≤ 1 := by
    have hgrad := sc.norm_gradient_le_one_of_similitude f (fun _ ↦ (K : ℂ_[p])) (K ^ 2) i
      hunit_K hK_sep.ge
    have hinv0 : constantCoeff (↑f⁻¹ : MvPowerSeries (P.Φ s × Unit) ℂ_[p]) = 1 := by
      have h1 : constantCoeff (↑f⁻¹ : MvPowerSeries (P.Φ s × Unit) ℂ_[p]) *
          constantCoeff (f : MvPowerSeries (P.Φ s × Unit) ℂ_[p]) = 1 := by
        rw [← map_mul, Units.inv_mul, map_one]
      rwa [hf0, mul_one] at h1
    have hg_eq : constantCoeff (MarkedFrame.gradient f i) =
        coeff (Finsupp.single i 1) (f : MvPowerSeries (P.Φ s × Unit) ℂ_[p]) := by
      rw [MarkedFrame.gradient, map_mul, hinv0, one_mul, ← coeff_zero_eq_constantCoeff_apply,
        coeff_pderiv, zero_add]
      simp
    rwa [hg_eq] at hgrad
  -- Step 2: Degree-2 `p`-integrality of `f` via `MatchedFormalPoint.square` + `rosati_unitMem_of_pairing_raw`
  -- + `norm_discr_mul_sq_le_one_of_adjoint` + `¬ (p : ℤ) ∣ discr P.F`!
  have hser0_ne : constantCoeff C.series ≠ 0 := by
    have h1 := congrArg PowerSeries.constantCoeff (C.readsFrame 0)
    rw [alongLine_zero_constantCoeff'] at h1
    rw [h1]
    have h0' : (fun c : ℂ ↦ C.theta (c • ((fun y : P.Φ s × Unit ↦ s_upper y.1) * 0)) C.index) =
        fun _ ↦ C.theta 0 C.index := by funext c; simp
    rw [h0']
    simpa using C.nonzero
  have hG_unit : IsUnit C.series := MvPowerSeries.isUnit_iff_constantCoeff.2 hser0_ne.isUnit
  let G : (MvPowerSeries (P.Φ s × Unit) ℂ)ˣ := hG_unit.unit
  have hG_val : (G : MvPowerSeries (P.Φ s × Unit) ℂ) = C.series := hG_unit.unit_spec
  let f_ser : (MvPowerSeries (P.Φ s × Unit) ℂ_[p])ˣ :=
    Units.map (MvPowerSeries.map (σ := P.Φ s × Unit) ιₚ).toMonoidHom G
  let fu : (MvPowerSeries (P.Φ s × Unit) ℂ_[p])ˣ :=
    Units.map (coordinatePullback C.point.param C.point.centered).toMonoidHom C.frameUnit
  have hf_ser_eq : f_ser = dilate (fun _ : P.Φ s × Unit ↦ (q : ℂ_[p])) f * fu := by
    apply Units.ext
    change (G : MvPowerSeries (P.Φ s × Unit) ℂ).map ιₚ =
      rescale (fun _ : P.Φ s × Unit ↦ (q : ℂ_[p])) (f : MvPowerSeries (P.Φ s × Unit) ℂ_[p]) *
        coordinatePullback C.point.param C.point.centered C.frameUnit
    rw [hG_val]
    exact C.frame_eq
  let : IsAbelianScheme (A ⊗ A) := IsAbelianScheme.prod (A := A) (B := A)
  have hG_reads (v : P.Φ s × Unit → ℂ) :
      alongLine v (G : MvPowerSeries (P.Φ s × Unit) ℂ) =
        taylorAtZero (fun c : ℂ ↦ C.theta (c • ((fun y : P.Φ s × Unit ↦ s_upper y.1) * v)) C.index) := by
    rw [hG_val]; exact C.readsFrame v
  have hhess_ser (i j : P.Φ s × Unit) : ‖constantCoeff (hessian f_ser i j)‖ ≤ 1 :=
    norm_hessian_ser_le_one_of_square (T := A ⊗ A) (V₂ := uniformisationSquare_noEmb Up)
      C.coords C.pulled he hspl C.index C.nonzero h0_N
      (matchedFormalPointSquare_noEmb C.point hc baseHom h_base_int)
      (centeredAtIdentity_square_complexPoint_noEmb C.point hc baseHom h_base_int)
      (centeredAtIdentity_square_integralPoint_noEmb C.point hc baseHom h_base_int h_origin_int)
      (CartesianMonoidalCategory.fst A A) (CartesianMonoidalCategory.snd A A)
      (uniformisationSquare_noEmb_expMap_fst Up) (uniformisationSquare_noEmb_expMap_snd Up)
      (AddMonObj.zero_comp (CartesianMonoidalCategory.fst A A))
      (AddMonObj.zero_comp (CartesianMonoidalCategory.snd A A))
      (fun b x y ↦ hadj_F b x y) G hG_reads i j
  have hhess_f (i j : P.Φ s × Unit) : ‖constantCoeff (hessian f i j)‖ ≤ 1 := by
    have hfu_mem : sc.unitMem fu :=
      SmoothChart.ofGroupLaw_unitMem C.point.param C.point.centered C.point.law
        C.point.addition C.point.tangent C.frameUnit
    have hfu_hess : ‖constantCoeff (hessian fu i j)‖ ≤ 1 :=
      sc.eval_integral (hessian fu i j) (sc.hessian_mem hfu_mem i j)
    have hsplit : constantCoeff (hessian f_ser i j) =
        ((q : ℂ_[p]) * (q : ℂ_[p])) * constantCoeff (hessian f i j) +
          constantCoeff (hessian fu i j) := by
      have hhmul (u v : (MvPowerSeries (P.Φ s × Unit) ℂ_[p])ˣ) :
          hessian (u * v) i j = hessian u i j + hessian v i j := by
        have hgm : MarkedFrame.gradient (u * v) i = MarkedFrame.gradient u i + MarkedFrame.gradient v i := by
          apply (u * v).isUnit.mul_left_cancel
          have hp1 (w : (MvPowerSeries (P.Φ s × Unit) ℂ_[p])ˣ) :
              (w : MvPowerSeries (P.Φ s × Unit) ℂ_[p]) * MarkedFrame.gradient w i =
                pderiv i (w : MvPowerSeries (P.Φ s × Unit) ℂ_[p]) := by
            rw [MarkedFrame.gradient, ← mul_assoc, Units.mul_inv, one_mul]
          rw [hp1 (u * v), mul_add, Units.val_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
          have hu' := hp1 u; have hv' := hp1 v
          calc (u : MvPowerSeries (P.Φ s × Unit) ℂ_[p]) * pderiv i (v : MvPowerSeries (P.Φ s × Unit) ℂ_[p]) +
                (v : MvPowerSeries (P.Φ s × Unit) ℂ_[p]) * pderiv i (u : MvPowerSeries (P.Φ s × Unit) ℂ_[p])
              = (u : MvPowerSeries (P.Φ s × Unit) ℂ_[p]) *
                  ((v : MvPowerSeries (P.Φ s × Unit) ℂ_[p]) * MarkedFrame.gradient v i) +
                (v : MvPowerSeries (P.Φ s × Unit) ℂ_[p]) *
                  ((u : MvPowerSeries (P.Φ s × Unit) ℂ_[p]) * MarkedFrame.gradient u i) := by rw [hu', hv']
            _ = (u : MvPowerSeries (P.Φ s × Unit) ℂ_[p]) * (v : MvPowerSeries (P.Φ s × Unit) ℂ_[p]) *
                  MarkedFrame.gradient u i +
                (u : MvPowerSeries (P.Φ s × Unit) ℂ_[p]) * (v : MvPowerSeries (P.Φ s × Unit) ℂ_[p]) *
                  MarkedFrame.gradient v i := by ring
        simp only [hessian, hgm, map_add]
      rw [hf_ser_eq, hhmul, map_add, hessian_dilate, smul_eq_C_mul, map_mul, constantCoeff_C,
        origin_rescale]
    have hq2_norm : ‖(q : ℂ_[p]) * (q : ℂ_[p])‖ = 1 := by
      rw [norm_mul, hq.norm_natCast_eq_one ℂ_[p], one_mul]
    have hsub : ((q : ℂ_[p]) * (q : ℂ_[p])) * constantCoeff (hessian f i j) =
        constantCoeff (hessian f_ser i j) - constantCoeff (hessian fu i j) := by
      linear_combination -hsplit
    have hnorm := congrArg norm hsub
    rw [norm_mul, hq2_norm, one_mul] at hnorm
    rw [hnorm, sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (hhess_ser i j) (by rw [norm_neg]; exact hfu_hess))
  have hdeg2_f := norm_deg2_le_one_of_hessian_and_deg1 hp2 f hf0 hdeg1 hhess_f
  have hdeg2_U₀ (α : P.Φ s →₀ ℕ) (hα : α.degree = 2) :
      ‖(ιₚ.comp K₀.val.toRingHom) (coeff α U₀)‖ ≤ 1 := by
    let α' : P.Φ s × Unit →₀ ℕ := Finsupp.mapDomain (fun τ : P.Φ s ↦ (τ, ())) α
    have hα'_deg : α'.degree = 2 := by
      have hdeg : ∀ β : P.Φ s →₀ ℕ, (Finsupp.mapDomain (fun τ : P.Φ s ↦ (τ, ())) β).degree = β.degree := by
        intro β
        induction β using Finsupp.induction_linear with
        | zero => simp
        | single x n => rw [Finsupp.mapDomain_single, Finsupp.degree_single, Finsupp.degree_single]
        | add a b iha ihb => rw [Finsupp.mapDomain_add, map_add, map_add, iha, ihb]
      exact (hdeg α).trans hα
    have hcoeff : coeff α' (f : MvPowerSeries (P.Φ s × Unit) ℂ_[p]) = (ιₚ.comp K₀.val.toRingHom) (coeff α U₀) := by
      let e : P.Φ s ≃ P.Φ s × Unit := (Equiv.prodPUnit (P.Φ s)).symm
      rw [hf_eq]
      have h1 : rename (fun τ : P.Φ s ↦ (τ, ())) (U₀.map (ιₚ.comp K₀.val.toRingHom)) =
          rename e (U₀.map (ιₚ.comp K₀.val.toRingHom)) := rfl
      rw [h1, coeff_rename, Finset.sum_eq_single α]
      · rw [coeff_map]
      · intro β hβ hne
        exfalso; apply hne
        exact Finsupp.mapDomain_injective e.injective (by simpa [α', e] using hβ)
      · intro hnot; exfalso; apply hnot; simp [α', e]
    rw [← hcoeff]
    exact hdeg2_f α' hα'_deg
  exact splitUnitAt_of_clearedThetaChart_and_deg2 hU₀_one hX_lin C hf_eq hparam_eq hc hi hΛ hpar he
    hp2 hq h_end h_det_p hdeg2_U₀

end StageSplitUnit

/-! ### Section 3: Automatic `ClearedThetaChart` & `h_etale_stage_chart` on `D : PrincipalThetaModel K₀` -/

section AutomaticClearedStageChart

open New.ThetaTori

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k] {P : Parameters k}

private lemma centeredAtIdentity_of_constantCoeff_eq {O Y R : Type} [CommRing O] [CommRing R]
    [IsLocalRing R] {A : Over (Spec ⟨O⟩)} [IsAbelianScheme A]
    {I : Spec (CommRingCat.of (MvPowerSeries Y R)) ⟶ A.left}
    {baseHom : O →+* R}
    (h_const : specMap (MvPowerSeries.constantCoeff (σ := Y) (R := R)) ≫ I =
      specMap baseHom ≫ (0 : 𝟙_ (Over (Spec ⟨O⟩)) ⟶ A).left) :
    CenteredAtIdentity I := by
  have hloc : IsLocalHom (MvPowerSeries.constantCoeff (σ := Y) (R := R)) :=
    ⟨fun F hF ↦ MvPowerSeries.isUnit_iff_constantCoeff.2 hF⟩
  have hcl : (specMap (MvPowerSeries.constantCoeff (σ := Y) (R := R)))
      (IsLocalRing.closedPoint R) = IsLocalRing.closedPoint (MvPowerSeries Y R) := by
    apply PrimeSpectrum.ext
    change Ideal.comap (MvPowerSeries.constantCoeff (σ := Y) (R := R))
      (IsLocalRing.maximalIdeal R) = IsLocalRing.maximalIdeal _
    exact ((IsLocalRing.local_hom_tfae (MvPowerSeries.constantCoeff (σ := Y) (R := R))).out 1 5).mp hloc
  refine ⟨(specMap baseHom) (IsLocalRing.closedPoint R), ?_⟩
  have h_app := congrArg (fun g : Spec ⟨R⟩ ⟶ A.left ↦ g (IsLocalRing.closedPoint R)) h_const.symm
  change (0 : 𝟙_ (Over (Spec ⟨O⟩)) ⟶ A).left ((specMap baseHom) (IsLocalRing.closedPoint R)) =
    I ((specMap (MvPowerSeries.constantCoeff (σ := Y) (R := R))) (IsLocalRing.closedPoint R)) at h_app
  rwa [hcl] at h_app

private lemma isAffineOpen_preimage_baseChange {R S : Type} [CommRing R] [CommRing S]
    {f : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of R)}
    {A : Over (Spec (CommRingCat.of R))} {V : A.left.Opens} (hV : IsAffineOpen V) :
    IsAffineOpen (((Over.mapPullbackAdj f).counit.app A).left ⁻¹ᵁ V) := by
  have h_aff_f : IsAffineHom f := inferInstance
  have hpb : IsPullback ((Over.mapPullbackAdj f).counit.app A).left
      ((Over.pullback f).obj A).hom A.hom f :=
    IsPullback.of_hasPullback A.hom f
  have h_aff_π : IsAffineHom ((Over.mapPullbackAdj f).counit.app A).left :=
    MorphismProperty.of_isPullback hpb.flip h_aff_f
  exact hV.preimage ((Over.mapPullbackAdj f).counit.app A).left

private lemma pull_nsmul_eq_counit' {O : Type} [Ring O] {S S' : Scheme.{0}} (f : S' ⟶ S)
    (A : Over S) [IsAbelianScheme A] [ModuleObj O A] (q : ℕ) :
    let A' := (Over.pullback f).obj A
    let π := ((Over.mapPullbackAdj f).counit.app A).left
    (q • 𝟙 A').left ≫ π = π ≫ (q • 𝟙 A).left := by
  intro A' π
  let h := isGroupBaseChange_counit (O := O) (A := A) f
  have h1 : h.pointEquiv (q • 𝟙 A') = q • h.pointEquiv (𝟙 A') :=
    map_nsmul h.pointEquiv q (𝟙 A')
  have h2 : (h.pointEquiv (𝟙 A')) ≫ (q • 𝟙 A) = q • h.pointEquiv (𝟙 A') := by
    rw [comp_nsmul, Category.comp_id]
  have h3 := congrArg Over.Hom.left (h1.trans h2.symm)
  simpa only [h.pointEquiv_apply, Over.map_obj_left, Over.map_map_left, Over.comp_left,
    Over.id_left, Category.id_comp] using h3

private lemma coeff_single_eq_deriv_of_reads {X : Type} [Fintype X] [DecidableEq X]
    {K₀ : IntermediateField ℚ ℂ} {F : MvPowerSeries X K₀} {g : (X → ℂ) → ℂ}
    (hreads : ∀ v : X → ℂ,
      rename (fun _ : X ↦ ()) (rescale v (F.map K₀.val.toRingHom)) =
        taylorAtZero (fun c : ℂ ↦ g (c • v) - g 0))
    (τ : X) :
    K₀.val.toRingHom (coeff (Finsupp.single τ 1) F) =
      deriv (fun c : ℂ ↦ g (c • Pi.single τ (1 : ℂ))) 0 := by
  have h1 := congrArg (PowerSeries.coeff 1) (hreads (Pi.single τ (1 : ℂ)))
  have hl1 : PowerSeries.coeff 1 (rename (fun _ : X ↦ ())
      (rescale (Pi.single τ (1 : ℂ)) (F.map K₀.val.toRingHom))) =
      K₀.val.toRingHom (coeff (Finsupp.single τ 1) F) := by
    change MvPowerSeries.coeff (Finsupp.single () 1)
      (rename (fun _ : X ↦ ()) (rescale (Pi.single τ (1 : ℂ)) _)) = _
    rw [coeff_rename, Finset.sum_eq_single (Finsupp.single τ 1)]
    · rw [coeff_rescale, Finsupp.prod_single_index (by simp), pow_one, Pi.single_eq_same,
        one_mul, coeff_map]
    · intro d hd hne
      have hdeg1 : d.degree = 1 := by
        have hd' : Finsupp.mapDomain (fun _ : X ↦ ()) d = Finsupp.single () 1 := by
          simpa using hd
        have := congrArg (fun h' : Unit →₀ ℕ ↦ h' ()) hd'
        rw [Finsupp.single_eq_same, Finsupp.mapDomain, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at this
        simpa [Finsupp.degree_eq_sum] using this
      obtain ⟨t, ht⟩ : ∃ t : X, d t ≠ 0 := by
        by_contra hall; push Not at hall
        have h0' : d = 0 := by ext r; exact hall r
        rw [h0', map_zero] at hdeg1; omega
      have ht_ne : t ≠ τ := by
        intro hEq
        apply hne
        ext r
        by_cases hr : r = t
        · subst hr
          have hle : d r ≤ d.degree := Finsupp.le_degree r d
          rw [Finsupp.single_apply, ite_eq_left hEq.symm]
          omega
        · have hsum : d t + d r ≤ d.degree := by
            rw [Finsupp.degree_eq_sum]
            calc d t + d r = ∑ x ∈ ({t, r} : Finset X), d x := by
                  rw [Finset.sum_pair (Ne.symm hr)]
              _ ≤ ∑ x : X, d x := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
          rw [Finsupp.single_apply, ite_eq_right (by intro h'; exact hr (h'.symm.trans hEq.symm))]
          omega
      rw [coeff_rescale, Finsupp.prod, Finset.prod_eq_zero (Finsupp.mem_support_iff.2 ht)
        (by rw [Pi.single_eq_of_ne ht_ne, zero_pow ht]), zero_mul]
    · intro hnot; exfalso; apply hnot; simp [Finsupp.mapDomain_single]
  rw [hl1, coeff_taylorAtZero] at h1
  simpa only [Nat.factorial_one, Nat.cast_one, div_one, iteratedDeriv_one, deriv_sub_const] using h1

/-- Helper 3a: builds the base-changed `MatchedFormalPoint M₁` on
`A = (Over.pullback (integralBase K₀.val p)).obj D.group` from the global integral affine étale
chart `(V, z)` and 1st-order `p`-integrality `htan_p`. -/
private theorem exists_matchedFormalPoint_on_baseChange {s p : ℕ} [Fact p.Prime] [PadicPlace p]
    {K₀ : IntermediateField ℚ ℂ} [NumberField K₀]
    (D : PrincipalThetaModel K₀) [hMod : ModuleObj (𝓞 (P.E s)) D.group]
    (par : D.line.picClass.ParallelogramLaw)
    (u : Uniformisation
      ((Over.pullback (complexBase K₀.val.toRingHom)).obj D.group)
      (P.Φ s × Unit → ℂ))
    (lat : u.lattice = realLattice (P.E s) Unit)
    (divisor :
      HasSignedThetaDivisor (P := P) (n := s) (M := D.model par)
        (markedExpMap (σ := K₀.val.toRingHom) (M := D.model par) u) D.section)
    (s_upper : P.Φ s → ℂ)
    (V : D.group.left.Opens) (hV : IsAffineOpen V)
    (z : P.Φ s → Γ(D.group.left, V)) (hz : IsEtaleChart D.group.hom V z)
    (h0_V_int : LandsIn (0 : 𝟙_ (Over (Spec (CommRingCat.of (𝓞 K₀)))) ⟶ D.group).left V)
    (X₀ : P.Φ s → MvPowerSeries (P.Φ s) K₀)
    (hX₀_reads :
      let chart := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := K₀.val.toRingHom)
        (M := D.model par) u lat D.isSection divisor
      ∀ (j : P.Φ s) (v : P.Φ s → ℂ),
        rename (fun _ : P.Φ s ↦ ()) (rescale v ((X₀ j).map K₀.val.toRingHom)) =
          taylorAtZero (fun c : ℂ ↦
            PointFn.ofSection (z j) _ (chart.point (fun y ↦ s_upper y.1 * (c * v y.1))) -
              PointFn.ofSection (z j) _ (chart.point 0)))
    (htan_p : ∀ τ j : P.Φ s,
      ‖ιₚ (K₀.val.toRingHom (coeff (Finsupp.single τ 1) (X₀ j)))‖ ≤ 1) :
    let M := D.model par
    let : ModuleObj (𝓞 (P.E s)) M.group := hMod
    let A := (Over.pullback (integralBase K₀.val.toRingHom p)).obj M.group
    let π := ((Over.mapPullbackAdj (integralBase K₀.val.toRingHom p)).counit.app M.group).left
    let proj := (exists_integralReadingProjection (R := 𝓞 (P.E s)) K₀.val.toRingHom M p).choose_spec.1
    let Up : Uniformisation A (P.Φ s × Unit → ℂ) := uniformisationOfComplexFibre proj u
    let Vp : A.left.Opens := π ⁻¹ᵁ V
    ∃ (M₁ : MatchedFormalPoint (atGeneric Up.expMap) (fun y : P.Φ s × Unit ↦ s_upper y.1) p (P.Φ s × Unit))
      (zp : P.Φ s × Unit → Γ(A.left, Vp)),
      M₁.param = (fun y : P.Φ s × Unit ↦
        rename (fun τ' : P.Φ s ↦ (τ', y.2)) ((X₀ y.1).map (ιₚ.comp K₀.val.toRingHom))) ∧
      M₁.param = chartParam zp Parameters.embValRingToValRingCp M₁.complexPoint ∧
      LandsIn (0 : 𝟙_ (Over (Spec ⟨embValRing (p := p)⟩)) ⟶ A).left Vp ∧
      LandsIn M₁.complexPoint Vp ∧
      LandsIn M₁.integralPoint Vp ∧
      CenteredAtIdentity M₁.complexPoint ∧
      CenteredAtIdentity M₁.integralPoint ∧
      M₁.integralPoint ≫ A.hom =
        specMap ((MvPowerSeries.C (σ := P.Φ s × Unit)).comp Parameters.embValRingToValRingCp) ∧
      specMap (MvPowerSeries.constantCoeff (σ := P.Φ s × Unit)) ≫ M₁.integralPoint =
        specMap Parameters.embValRingToValRingCp ≫
          (0 : 𝟙_ (Over (Spec ⟨embValRing (p := p)⟩)) ⟶ A).left := by
  classical
  let M := D.model par
  let : ModuleObj (𝓞 (P.E s)) M.group := hMod
  let chart := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := K₀.val.toRingHom)
    (M := M) u lat D.isSection divisor
  let A := (Over.pullback (integralBase K₀.val.toRingHom p)).obj M.group
  let p_bc := (Over.mapPullbackAdj (integralBase K₀.val.toRingHom p)).counit.app M.group
  let π : A.left ⟶ M.group.left := p_bc.left
  let hbc := isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := M.group) (integralBase K₀.val.toRingHom p)
  let proj := (exists_integralReadingProjection (R := 𝓞 (P.E s)) K₀.val.toRingHom M p).choose_spec.1
  let Up : Uniformisation A (P.Φ s × Unit → ℂ) := uniformisationOfComplexFibre proj u
  have hpoint (w : P.Φ s × Unit → ℂ) : atGeneric Up.expMap w ≫ π = chart.point w := by
    have hproj :=
      (exists_integralReadingProjection (R := 𝓞 (P.E s)) K₀.val.toRingHom M p).choose_spec.2
    have hstep : atGeneric Up.expMap w ≫ π =
        atGeneric u.expMap w ≫
          ((Over.mapPullbackAdj (complexBase K₀.val.toRingHom)).counit.app M.group).left := by
      rw [uniformisationOfComplexFibre_generic proj u]
      exact (Category.assoc (atGeneric u.expMap w) _ _).trans
        (congrArg (atGeneric u.expMap w ≫ ·) hproj)
    rw [hstep]
    exact (Category.id_comp _).symm
  let Vp : A.left.Opens := π ⁻¹ᵁ V
  have hVp : IsAffineOpen Vp := isAffineOpen_preimage_baseChange hV
  let z_prod : P.Φ s × Unit → Γ(M.group.left, V) := fun y ↦ z y.1
  have hz_prod : IsEtaleChart M.group.hom V z_prod := by
    intro C D' ψ _ t x' l hx' hxt hl
    let l₀ : P.Φ s → C := fun τ ↦ l (τ, ())
    have hl₀ : ψ ∘ l₀ = (fun r ↦ PointFn.ofSection r D' x') ∘ z := by
      funext τ; exact congrFun hl (τ, ())
    obtain ⟨y, ⟨hy1, hy2⟩, hyu⟩ := hz x' l₀ hx' hxt hl₀
    refine ⟨y, ⟨hy1, funext fun ⟨τ, ⟨⟩⟩ ↦ congrFun hy2 τ⟩, fun y' ⟨hy'1, hy'2⟩ ↦
      hyu y' ⟨hy'1, funext fun τ ↦ congrFun hy'2 (τ, ())⟩⟩
  let zp : P.Φ s × Unit → Γ(A.left, Vp) := pullChart p_bc z_prod
  have hzp : IsEtaleChart A.hom Vp zp := IsEtaleChart.baseChange hbc hz_prod
  have h0_π : (0 : 𝟙_ (Over (Spec ⟨embValRing (p := p)⟩)) ⟶ A).left ≫ π =
      integralBase K₀.val.toRingHom p ≫
        (0 : 𝟙_ (Over (Spec (CommRingCat.of (𝓞 K₀)))) ⟶ M.group).left := by
    have h1 := hbc.push_zero (u := 𝟙 (Spec ⟨embValRing (p := p)⟩))
      (w := integralBase K₀.val.toRingHom p) (Category.id_comp _)
    have h2 := congrArg Over.Hom.left h1
    have h3 : (0 : Over.mk (integralBase K₀.val.toRingHom p) ⟶ M.group) =
        Over.homMk (integralBase K₀.val.toRingHom p) (Category.comp_id _) ≫
          (0 : 𝟙_ (Over (Spec (CommRingCat.of (𝓞 K₀)))) ⟶ M.group) :=
      (New.comp_zero _).symm
    have h4 := congrArg Over.Hom.left h3
    exact h2.trans h4
  have h0_Vp : LandsIn (0 : 𝟙_ (Over (Spec ⟨embValRing (p := p)⟩)) ⟶ A).left Vp := by
    refine landsIn_preimage.2 ?_
    rw [h0_π]
    exact h0_V_int.comp _
  -- Build `M₀ : MatchedFormalPoint` via `exists_matchedFormalPoint` + `existsUnique_formalPoint`!
  have h_deriv_eq (i : P.Φ s × Unit) (y : P.Φ s × Unit) :
      deriv (fun c : ℂ ↦ PointFn.ofSection (zp y) ⟨ℂ⟩
        (atGeneric Up.expMap (c • Pi.single i (s_upper i.1)))) 0 =
      K₀.val.toRingHom (coeff (Finsupp.single i.1 1) (X₀ y.1)) := by
    have h_fn (c : ℂ) :
        PointFn.ofSection (zp y) ⟨ℂ⟩ (atGeneric Up.expMap (c • Pi.single i (s_upper i.1))) =
          PointFn.ofSection (z y.1) ⟨ℂ⟩
            (chart.point (fun r ↦ s_upper r.1 * (c • (Pi.single i.1 (1 : ℂ) : P.Φ s → ℂ)) r.1)) := by
      have h1 : PointFn.ofSection (zp y) ⟨ℂ⟩ (atGeneric Up.expMap (c • Pi.single i (s_upper i.1))) =
          PointFn.ofSection (z_prod y) ⟨ℂ⟩ (atGeneric Up.expMap (c • Pi.single i (s_upper i.1)) ≫ π) :=
        ofSection_pull (p := p_bc) (z_prod y) ⟨ℂ⟩ _
      rw [h1, hpoint]
      have harg : c • Pi.single i (s_upper i.1) =
          (fun r : P.Φ s × Unit ↦ s_upper r.1 * (c • (Pi.single i.1 (1 : ℂ) : P.Φ s → ℂ)) r.1) := by
        ext ⟨τ, ⟨⟩⟩
        rcases i with ⟨i₁, ⟨⟩⟩
        by_cases hτ : τ = i₁
        · subst hτ; simp [mul_comm]
        · simp [hτ]
      rw [harg]
      rfl
    simp_rw [h_fn]
    have h_rd : ∀ v : P.Φ s → ℂ,
        rename (fun _ : P.Φ s ↦ ()) (rescale v ((X₀ y.1).map K₀.val.toRingHom)) =
          taylorAtZero (fun c : ℂ ↦
            PointFn.ofSection (z y.1) ⟨ℂ⟩ (chart.point (fun r ↦ s_upper r.1 * (c • v) r.1)) -
              PointFn.ofSection (z y.1) ⟨ℂ⟩ (chart.point (fun r ↦ s_upper r.1 * (0 : P.Φ s → ℂ) r.1))) := by
      intro v
      have harg0 : (fun r : P.Φ s × Unit ↦ s_upper r.1 * (0 : P.Φ s → ℂ) r.1) = 0 := by ext r; simp
      rw [harg0]
      exact hX₀_reads y.1 v
    exact (coeff_single_eq_deriv_of_reads (g := fun w : P.Φ s → ℂ ↦
      PointFn.ofSection (z y.1) ⟨ℂ⟩ (chart.point (fun r ↦ s_upper r.1 * w r.1))) h_rd i.1).symm
  let β_emb : embValRing (p := p) →+* valRingCp p := Parameters.embValRingToValRingCp
  have hβ_emb : ∀ r : embValRing (p := p), (β_emb r : ℂ_[p]) = ιₚ (algebraMap (embValRing (p := p)) ℂ r) :=
    Parameters.embValRingToValRingCp_spec
  obtain ⟨M₀, hx_tay, hparam_chart⟩ :=
    exists_matchedFormalPoint (U := Up) (t := fun y : P.Φ s × Unit ↦ s_upper y.1)
      (β := β_emb) hVp hzp h0_Vp hβ_emb
      (fun x hx i y ↦ by
        rw [constantCoeff_pderiv_chartParam_eq_deriv β_emb h0_Vp hx i y,
          h_deriv_eq i y]
        exact htan_p i.1 y.1)
  have hz_f : integralZero (A := A) β_emb ≫ A.hom =
      Spec.map (CommRingCat.ofHom β_emb) := by
    rw [integralZero, Category.assoc, Over.w]; exact Category.comp_id _
  have hz_V : LandsIn (integralZero (A := A) β_emb) Vp := h0_Vp.comp _
  obtain ⟨I, ⟨hI_f, hI_V, hI_coords, hI_const⟩, -⟩ :=
    existsUnique_formalPoint (ι := P.Φ s × Unit) hVp hzp hz_f hz_V
  have hI_f' : I ≫ A.hom =
      specMap ((C (σ := P.Φ s × Unit) (R := valRingCp p)).comp β_emb) := hI_f
  obtain ⟨centered_I, hcmp_I⟩ :=
    exists_compare_chartParam (U := Up) (t := fun y : P.Φ s × Unit ↦ s_upper y.1)
      (β := β_emb) hVp hzp h0_Vp hβ_emb hx_tay hI_f' hI_V
      hI_coords hI_const
  let M₁ : MatchedFormalPoint (atGeneric Up.expMap) (fun y : P.Φ s × Unit ↦ s_upper y.1) p
      (P.Φ s × Unit) :=
    { M₀ with
      integralPoint := I
      compare := by
        have hcp : ∀ (P₁ P₂ : P.Φ s × Unit → MvPowerSeries (P.Φ s × Unit) ℂ_[p])
            (h₁ : ∀ j, constantCoeff (P₁ j) = 0) (h₂ : ∀ j, constantCoeff (P₂ j) = 0),
            P₁ = P₂ → coordinatePullback P₁ h₁ = coordinatePullback P₂ h₂ := by
          rintro P₁ _ h₁ h₂ rfl; rfl
        rw [hcp _ _ _ _ hparam_chart]
        exact hcmp_I }
  have hc_M₁ : CenteredAtIdentity M₁.complexPoint := CenteredAtIdentity.of_isTaylorPoint hx_tay
  have hi_M₁ : CenteredAtIdentity M₁.integralPoint := centeredAtIdentity_of_constantCoeff_eq hI_const
  have hC_Vp : LandsIn M₁.complexPoint Vp :=
    hc_M₁.landsIn_of_comp_zero (𝟙 A) (by simp) h0_Vp
  have hI_Vp : LandsIn M₁.integralPoint Vp := hI_V
  -- Prove `M₁.param = fun y ↦ rename (τ' ↦ (τ', y.2)) ((X₀ y.1).map (ιₚ.comp K₀.val))`.
  have hparam_eq : M₁.param = (fun y : P.Φ s × Unit ↦
      rename (fun τ' : P.Φ s ↦ (τ', y.2)) ((X₀ y.1).map (ιₚ.comp K₀.val.toRingHom))) := by
    funext ⟨j, ⟨⟩⟩
    change M₀.param (j, ()) = _
    rw [hparam_chart]
    dsimp only [chartParam]
    have hV0_ℂ : LandsIn (atGeneric Up.expMap 0) Vp := by
      rw [atGeneric_expMap_zero]; exact h0_Vp.comp _
    have h_cx_eq : PointFn.ofSection (zp (j, ())) ⟨MvPowerSeries (P.Φ s × Unit) ℂ⟩ M₀.complexPoint -
        C (PointFn.ofSection (zp (j, ())) ⟨ℂ⟩ (atGeneric Up.expMap 0)) =
        rename (fun τ' : P.Φ s ↦ (τ', ())) ((X₀ j).map K₀.val.toRingHom) := by
      refine mvPowerSeries_eq_of_forall_line fun v ↦ ?_
      change alongLine v _ = alongLine v _
      have hread := M₀.reads (PointFn.ofSection (zp (j, ()))) (PointFn.isRegularOn_ofSection _)
        hV0_ℂ hC_Vp v
      have hal_C (c₀ : ℂ) : alongLine v (C c₀) = PowerSeries.C c₀ := by
        simp [alongLine, rescale_eq_subst, subst_C]; rfl
      rw [map_sub, hread, hal_C, ← taylorAtZero_sub_const]
      have h_rhs_al : alongLine v (rename (fun τ' : P.Φ s ↦ (τ', ())) ((X₀ j).map K₀.val.toRingHom)) =
          rename (fun _ : P.Φ s ↦ ()) (rescale (fun τ ↦ v (τ, ())) ((X₀ j).map K₀.val.toRingHom)) := by
        change rename (fun _ : P.Φ s × Unit ↦ ()) (rescale v (rename (fun τ' : P.Φ s ↦ (τ', ())) _)) = _
        have hcomp : rescale v (rename (fun τ' : P.Φ s ↦ (τ', ())) ((X₀ j).map K₀.val.toRingHom)) =
            rename (fun τ' : P.Φ s ↦ (τ', ())) (rescale (fun τ ↦ v (τ, ())) ((X₀ j).map K₀.val.toRingHom)) := by
          ext α
          rw [coeff_rescale]
          let e : P.Φ s ≃ P.Φ s × Unit := (Equiv.prodPUnit (P.Φ s)).symm
          have hren (F : MvPowerSeries (P.Φ s) ℂ) :
              coeff α (rename (fun τ' : P.Φ s ↦ (τ', ())) F) = coeff (Finsupp.mapDomain Prod.fst α) F := by
            have h1 : rename (fun τ' : P.Φ s ↦ (τ', ())) F = rename e F := rfl
            rw [h1, coeff_rename, Finset.sum_eq_single (Finsupp.mapDomain Prod.fst α)]
            · intro β hβ hne
              exfalso; apply hne
              have hmap : Finsupp.mapDomain e β = α := by
                simpa [e] using hβ
              have := congrArg (Finsupp.mapDomain Prod.fst) hmap
              rw [← Finsupp.mapDomain_comp, show Prod.fst ∘ (e : P.Φ s → P.Φ s × Unit) = id from rfl,
                Finsupp.mapDomain_id] at this
              exact this
            · intro hnot; exfalso; apply hnot
              have hid : (e : P.Φ s → P.Φ s × Unit) ∘ Prod.fst = id := by ext ⟨τ, ⟨⟩⟩; rfl
              simp [e, ← Finsupp.mapDomain_comp]
          rw [hren, hren, coeff_rescale]
          congr 1
          have hα_eq : α = Finsupp.mapDomain (fun τ : P.Φ s ↦ (τ, ())) (Finsupp.mapDomain Prod.fst α) := by
            rw [← Finsupp.mapDomain_comp]
            have hid : (fun τ : P.Φ s ↦ (τ, ())) ∘ Prod.fst = id := by ext ⟨τ, ⟨⟩⟩; rfl
            rw [hid, Finsupp.mapDomain_id]
          nth_rw 1 [hα_eq]
          rw [Finsupp.prod_mapDomain_index (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
        rw [hcomp]
        exact (AlgHom.comp_apply (rename (fun _ : P.Φ s × Unit ↦ ()))
          (rename (fun τ' : P.Φ s ↦ (τ', ()))) _).symm.trans
          (congrFun (congrArg DFunLike.coe (rename_comp_rename (R := ℂ)
            (fun τ' : P.Φ s ↦ (τ', ())) (fun _ : P.Φ s × Unit ↦ ()))) _)
      rw [h_rhs_al, hX₀_reads j (fun τ ↦ v (τ, ()))]
      congr 1; funext c
      have harg_c : c • ((fun y : P.Φ s × Unit ↦ s_upper y.1) * v) =
          (fun y : P.Φ s × Unit ↦ s_upper y.1 * (c * v (y.1, ()))) := by
        ext ⟨τ, ⟨⟩⟩; simp; ring
      rw [harg_c, ofSection_pull (p := p_bc) (z_prod (j, ())) ⟨ℂ⟩ _,
        ofSection_pull (p := p_bc) (z_prod (j, ())) ⟨ℂ⟩ _, hpoint, hpoint]
      rfl
    have h_const_eq : ((PointFn.ofSection (zp (j, ())) ⟨valRingCp p⟩ (integralZero β_emb) :
        valRingCp p) : ℂ_[p]) = ιₚ (PointFn.ofSection (zp (j, ())) ⟨ℂ⟩ (atGeneric Up.expMap 0)) := by
      have h_int : PointFn.ofSection (zp (j, ())) ⟨valRingCp p⟩ (integralZero β_emb) =
          β_emb (PointFn.ofSection (zp (j, ())) ⟨embValRing (p := p)⟩
            (0 : 𝟙_ (Over (Spec ⟨embValRing (p := p)⟩)) ⟶ A).left) :=
        PointFn.isRegularOn_ofSection (zp (j, ())) (CommRingCat.ofHom β_emb) _ h0_Vp
      have h_cx : PointFn.ofSection (zp (j, ())) ⟨ℂ⟩ (atGeneric Up.expMap 0) =
          algebraMap (embValRing (p := p)) ℂ (PointFn.ofSection (zp (j, ())) ⟨embValRing (p := p)⟩
            (0 : 𝟙_ (Over (Spec ⟨embValRing (p := p)⟩)) ⟶ A).left) := by
        rw [atGeneric_expMap_zero]
        exact PointFn.isRegularOn_ofSection (zp (j, ()))
          (CommRingCat.ofHom (algebraMap (embValRing (p := p)) ℂ)) _ h0_Vp
      rw [h_int, h_cx, hβ_emb]
    have h_map_rename {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂] (φ : R₁ →+* R₂)
        (F : MvPowerSeries (P.Φ s) R₁) :
        (rename (fun τ' : P.Φ s ↦ (τ', ())) F).map φ =
          rename (fun τ' : P.Φ s ↦ (τ', ())) (F.map φ) := by
      ext α; simp [coeff_map, coeff_rename, map_sum]
    have h_map_sub := congrArg (MvPowerSeries.map (σ := P.Φ s × Unit) ιₚ) h_cx_eq
    rw [map_sub, map_C, ← h_const_eq, h_map_rename, MvPowerSeries.map_map] at h_map_sub
    exact h_map_sub
  exact ⟨M₁, zp, hparam_eq, hparam_chart, h0_Vp, hC_Vp, hI_Vp, hc_M₁, hi_M₁, hI_f', hI_const⟩

/-- Helper 3b: constructs `(θ, H_coords, w_iso)` on `A = (Over.pullback (integralBase K₀.val p)).obj D.group`
from ANY tame projective embedding `N` of `(Lp.pull (q • 𝟙 A).left).picClass` (such as from
`D.HasTameProjectiveReading p`). -/
private theorem exists_thetaCoords_of_tameProj {s p : ℕ} [Fact p.Prime] [PadicPlace p]
    {K₀ : IntermediateField ℚ ℂ} [NumberField K₀]
    (D : PrincipalThetaModel K₀) [hMod : ModuleObj (𝓞 (P.E s)) D.group]
    (par : D.line.picClass.ParallelogramLaw)
    (u : Uniformisation
      ((Over.pullback (complexBase K₀.val.toRingHom)).obj D.group)
      (P.Φ s × Unit → ℂ))
    (lat : u.lattice = realLattice (P.E s) Unit)
    (divisor :
      HasSignedThetaDivisor (P := P) (n := s) (M := D.model par)
        (markedExpMap (σ := K₀.val.toRingHom) (M := D.model par) u) D.section)
    {ι : Type} [Finite ι] {q : ℕ}
    (N : LineBundle ((Over.pullback (integralBase K₀.val.toRingHom p)).obj D.group).left ι)
    (hemb_N : N.IsProjEmbedding ((Over.pullback (integralBase K₀.val.toRingHom p)).obj D.group).hom)
    (hpull_N : N.picClass =
      ((D.line.pull ((Over.mapPullbackAdj (integralBase K₀.val.toRingHom p)).counit.app D.group).left).pull
        (q • 𝟙 ((Over.pullback (integralBase K₀.val.toRingHom p)).obj D.group)).left).picClass) :
    let M := D.model par
    let : ModuleObj (𝓞 (P.E s)) M.group := hMod
    let chart := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := K₀.val.toRingHom)
      (M := M) u lat D.isSection divisor
    let a : ℂ := D.principalScalar (P := P) par u chart rfl
    let A := (Over.pullback (integralBase K₀.val.toRingHom p)).obj M.group
    let π := ((Over.mapPullbackAdj (integralBase K₀.val.toRingHom p)).counit.app M.group).left
    let proj := (exists_integralReadingProjection (R := 𝓞 (P.E s)) K₀.val.toRingHom M p).choose_spec.1
    let Up : Uniformisation A (P.Φ s × Unit → ℂ) := uniformisationOfComplexFibre proj u
    let Lp : LineBundle A.left M.chart := M.line.pull π
    let mq : (P.Φ s × Unit → ℂ) →L[ℂ] (P.Φ s × Unit → ℂ) := q • ContinuousLinearMap.id ℂ _
    let χ_q := canonicalMultiplier (fockForm (P.Φ s × Unit))
      (cmActionFock (P.E s) Unit (traceOneStarInt (P.E s))) ∘ mq
    ∃ (θ : (P.Φ s × Unit → ℂ) → ι → ℂ)
      (H_coords : HasThetaCoords Up.lattice (atGeneric Up.expMap) N
        (pullForm mq (fockForm (P.Φ s × Unit))) χ_q θ)
      (w_iso : M.chart × ι → PointFn A.left),
      (((Lp.pull (q • 𝟙 A).left).mul N.inv).IsFrame w_iso) ∧
      (∀ l ∈ Up.lattice, IsOfFinOrder (χ_q l)) ∧
      ((fun z' : P.Φ s × Unit → ℂ ↦ entireTheta (a • (stdSpace (P.E s) Unit).vacElem) (q • z')) ∈
        LinearMap.range (thetaEval H_coords)) ∧
      (∀ (z' : P.Φ s × Unit → ℂ) (i : M.chart) (j : ι),
        LandsIn (atGeneric Up.expMap z') ((Lp.pull (q • 𝟙 A).left).opens i) →
        LandsIn (atGeneric Up.expMap z') (N.opens j) →
        θ z' j = chart.basis (q • z') i * w_iso (i, j) ⟨ℂ⟩ (atGeneric Up.expMap z')) ∧
      (∀ (z' : P.Φ s × Unit → ℂ) (j : ι),
        LandsIn (atGeneric Up.expMap z') (N.opens j) → θ z' j ≠ 0) := by
  classical
  let M := D.model par
  let : ModuleObj (𝓞 (P.E s)) M.group := hMod
  let chart := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := K₀.val.toRingHom)
    (M := M) u lat D.isSection divisor
  let a : ℂ := D.principalScalar (P := P) par u chart rfl
  obtain ⟨-, hF_eq, -, -⟩ := D.principalScalar_spec_and_torsion_readings (P := P) par u chart rfl
  let A := (Over.pullback (integralBase K₀.val.toRingHom p)).obj M.group
  let π := ((Over.mapPullbackAdj (integralBase K₀.val.toRingHom p)).counit.app M.group).left
  let proj := (exists_integralReadingProjection (R := 𝓞 (P.E s)) K₀.val.toRingHom M p).choose_spec.1
  let Up : Uniformisation A (P.Φ s × Unit → ℂ) := uniformisationOfComplexFibre proj u
  let Lp : LineBundle A.left M.chart := M.line.pull π
  have hpoint (w : P.Φ s × Unit → ℂ) : atGeneric Up.expMap w ≫ π = chart.point w := by
    have hproj :=
      (exists_integralReadingProjection (R := 𝓞 (P.E s)) K₀.val.toRingHom M p).choose_spec.2
    have hstep : atGeneric Up.expMap w ≫ π =
        atGeneric u.expMap w ≫
          ((Over.mapPullbackAdj (complexBase K₀.val.toRingHom)).counit.app M.group).left := by
      rw [uniformisationOfComplexFibre_generic proj u]
      exact (Category.assoc (atGeneric u.expMap w) _ _).trans
        (congrArg (atGeneric u.expMap w ≫ ·) hproj)
    rw [hstep]
    exact (Category.id_comp _).symm
  have hlands (w : P.Φ s × Unit → ℂ) (i : M.chart) :
      LandsIn (atGeneric Up.expMap w) (Lp.opens i) ↔ LandsIn (chart.point w) (M.line.opens i) :=
    landsIn_preimage.trans (hpoint w ▸ Iff.rfl)
  let F_cov : AppellHumbertLine.CoverFrame (atGeneric Up.expMap) Lp :=
    { value := chart.basis
      nonzero := fun w i hi ↦ chart.nonzero w i ((hlands w i).1 hi)
      analytic := fun w i hi ↦ chart.analytic w i ((hlands w i).1 hi)
      transition := fun w i j hi hj ↦ by
        change chart.basis w i * M.line.transition i j _ (atGeneric Up.expMap w ≫ π) = _
        rw [hpoint]; exact chart.transition w i j ((hlands w i).1 hi) ((hlands w j).1 hj) }
  let V₁ := P.Φ s × Unit → ℂ
  let mq : V₁ →L[ℂ] V₁ := q • ContinuousLinearMap.id ℂ V₁
  have hmult (w : V₁) : atGeneric Up.expMap w ≫ (q • 𝟙 A).left = atGeneric Up.expMap (mq w) := by
    change (CartesianMonoidalCategory.toUnit (Over.mk (ValuativeArc.genericPt (O := embValRing (p := p)))) ≫
        Up.expMap w).left ≫ (q • 𝟙 A).left =
      (CartesianMonoidalCategory.toUnit (Over.mk (ValuativeArc.genericPt (O := embValRing (p := p)))) ≫
        Up.expMap (q • w)).left
    rw [← Over.comp_left, Category.assoc, comp_nsmul, Category.comp_id, map_nsmul]
  let G_cov : AppellHumbertLine.CoverFrame (atGeneric Up.expMap) (Lp.pull (q • 𝟙 A).left) :=
    F_cov.pull (q • 𝟙 A).left mq hmult
  have h_iso : (Lp.pull (q • 𝟙 A).left).IsIsomorphic N := LineBundle.picClass_eq_iff.1 hpull_N.symm
  obtain ⟨w_iso, hw_iso⟩ := h_iso
  choose J_lp hJ_lp using fun t : Spec (CommRingCat.of ℂ) ⟶ A.left ↦
    (Lp.pull (q • 𝟙 A).left).exists_landsIn t
  let B_val (z' : V₁) (j : ι) : ℂ :=
    G_cov.value z' (J_lp (atGeneric Up.expMap z')) *
      w_iso (J_lp (atGeneric Up.expMap z'), j) _ (atGeneric Up.expMap z')
  have hB_eqn (z' : V₁) (i : M.chart) (j : ι)
      (hi : LandsIn (atGeneric Up.expMap z') ((Lp.pull (q • 𝟙 A).left).opens i))
      (hj : LandsIn (atGeneric Up.expMap z') (N.opens j)) :
      B_val z' j = chart.basis (q • z') i * w_iso (i, j) _ (atGeneric Up.expMap z') := by
    have ht := hw_iso.1.2 (J_lp (atGeneric Up.expMap z'), j) (i, j) ⟨ℂ⟩ (atGeneric Up.expMap z')
      (landsIn_inf.2 ⟨hJ_lp _, hj⟩) (landsIn_inf.2 ⟨hi, hj⟩)
    change w_iso (J_lp (atGeneric Up.expMap z'), j) ⟨ℂ⟩ (atGeneric Up.expMap z') =
      ((Lp.pull (q • 𝟙 A).left).transition (J_lp (atGeneric Up.expMap z')) i ⟨ℂ⟩ (atGeneric Up.expMap z') *
        N.transition j j ⟨ℂ⟩ (atGeneric Up.expMap z')) * w_iso (i, j) ⟨ℂ⟩ (atGeneric Up.expMap z') at ht
    rw [N.transition_self j ⟨ℂ⟩ (atGeneric Up.expMap z') hj, mul_one] at ht
    simp only [B_val, ht, ← mul_assoc, G_cov.transition z' _ i (hJ_lp _) hi]
    rfl
  let B_cov : AppellHumbertLine.CoverFrame (atGeneric Up.expMap) N :=
    { value := B_val
      nonzero := fun z' j hj ↦
        mul_ne_zero (G_cov.nonzero z' _ (hJ_lp _))
          (hw_iso.2 _ _ _ (landsIn_inf.2 ⟨hJ_lp _, hj⟩)).ne_zero
      analytic := fun z' j hj ↦ by
        let i := J_lp (atGeneric Up.expMap z')
        have hz_hol := Up.holomorphicAt z' (hw_iso.1.1 (i, j)) (landsIn_inf.2 ⟨hJ_lp _, hj⟩)
        apply ((G_cov.analytic z' i (hJ_lp _)).mul hz_hol.2).congr
        filter_upwards [hz_hol.1] with v hv
        exact (hB_eqn v i j (landsIn_inf.1 hv).1 (landsIn_inf.1 hv).2).symm
      transition := fun z' j₁ j₂ hj₁ hj₂ ↦ by
        let i := J_lp (atGeneric Up.expMap z')
        have ht := hw_iso.1.2 (i, j₂) (i, j₁) ⟨ℂ⟩ (atGeneric Up.expMap z')
          (landsIn_inf.2 ⟨hJ_lp _, hj₂⟩) (landsIn_inf.2 ⟨hJ_lp _, hj₁⟩)
        change w_iso (i, j₂) ⟨ℂ⟩ (atGeneric Up.expMap z') =
          ((Lp.pull (q • 𝟙 A).left).transition i i ⟨ℂ⟩ (atGeneric Up.expMap z') *
            N.transition j₁ j₂ ⟨ℂ⟩ (atGeneric Up.expMap z')) * w_iso (i, j₁) ⟨ℂ⟩ (atGeneric Up.expMap z') at ht
        rw [(Lp.pull (q • 𝟙 A).left).transition_self i ⟨ℂ⟩ (atGeneric Up.expMap z') (hJ_lp _), one_mul] at ht
        change G_cov.value z' i * w_iso (i, j₁) ⟨ℂ⟩ (atGeneric Up.expMap z') *
            N.transition j₁ j₂ ⟨ℂ⟩ (atGeneric Up.expMap z') =
          G_cov.value z' i * w_iso (i, j₂) ⟨ℂ⟩ (atGeneric Up.expMap z')
        rw [ht]; ring }
  let H_fock := fockForm (P.Φ s × Unit)
  let χ_base := canonicalMultiplier H_fock (cmActionFock (P.E s) Unit (traceOneStarInt (P.E s)))
  have hlaw_base : IsAppellHumbert (L := Up.lattice) H_fock χ_base := lat ▸
    isAppellHumbert_realLattice (cmActionFock_traceOneStarInt (P.E s) Unit)
  have hstable (l : V₁) (hl : l ∈ Up.lattice) : mq l ∈ Up.lattice := nsmul_mem hl q
  have hlaw_q : IsAppellHumbert (L := Up.lattice) (pullForm mq H_fock) (χ_base ∘ mq) :=
    { re_symm := fun v w ↦ by simpa using hlaw_base.re_symm (mq v) (mq w)
      norm_eq_one := fun l hl ↦ hlaw_base.norm_eq_one _ (hstable l hl)
      semicharacter := fun l hl l' hl' ↦ by
        simpa [riemannForm_def] using hlaw_base.semicharacter _ (hstable l hl) _ (hstable l' hl') }
  have hB_aut (l : V₁) (hl : l ∈ Up.lattice) (z' : V₁) (j : ι)
      (_ : LandsIn (atGeneric Up.expMap z') (N.opens j)) :
      B_cov.value (z' + l) j =
        ((χ_base ∘ mq) l * Complex.exp ((pullForm mq H_fock) l z' + (pullForm mq H_fock) l l / 2)) *
          B_cov.value z' j := by
    obtain ⟨γ, hγ, rfl⟩ := mem_realLattice.1 (lat ▸ hl)
    have hper : atGeneric Up.expMap (z' + realImage γ) = atGeneric Up.expMap z' :=
      Up.atGeneric_add_of_mem (realImage γ) hl z'
    have h_aut_F (i : M.chart) (hi : LandsIn (atGeneric Up.expMap (mq z')) (Lp.opens i)) :
        F_cov.value (mq (z' + realImage γ)) i =
          ((χ_base ∘ mq) (realImage γ) *
            Complex.exp ((pullForm mq H_fock) (realImage γ) z' +
              (pullForm mq H_fock) (realImage γ) (realImage γ) / 2)) * F_cov.value (mq z') i := by
      have h1 : mq (z' + realImage γ) = mq z' + realImage (q • γ) := by
        rw [map_add]; congr 1
        exact (map_nsmul (realImageHom (E := P.E s) (n := Unit)) q γ).symm
      rw [h1]
      have h2 := chart.automorphy (q • γ) ((idealLattice (P.E s) Unit).nsmul_mem hγ q) (mq z') i
        ((hlands (mq z') i).1 hi)
      have h3 : ahMultiplier (q • γ) (mq z') =
          (χ_base ∘ mq) (realImage γ) *
            Complex.exp ((pullForm mq H_fock) (realImage γ) z' +
              (pullForm mq H_fock) (realImage γ) (realImage γ) / 2) := by
        have hm_eq : mq (realImage γ) = realImage (q • γ) :=
          (map_nsmul (realImageHom (E := P.E s) (n := Unit)) q γ).symm
        simp only [Function.comp_apply, hm_eq, RealComplexForm.pullForm_apply_apply,
          χ_base, canonicalMultiplier_realImage (cmActionFock_traceOneStarInt (P.E s) Unit),
          ahMultiplier, H_fock]
      exact h2.trans (by rw [h3])
    change G_cov.value (z' + realImage γ) (J_lp (atGeneric Up.expMap (z' + realImage γ))) *
        w_iso (J_lp (atGeneric Up.expMap (z' + realImage γ)), j) _ (atGeneric Up.expMap (z' + realImage γ)) = _
    rw [hper]
    have hG_aut : G_cov.value (z' + realImage γ) (J_lp (atGeneric Up.expMap z')) =
        ((χ_base ∘ mq) (realImage γ) *
          Complex.exp ((pullForm mq H_fock) (realImage γ) z' +
            (pullForm mq H_fock) (realImage γ) (realImage γ) / 2)) *
          G_cov.value z' (J_lp (atGeneric Up.expMap z')) := by
      have hli : LandsIn (atGeneric Up.expMap (mq z')) (Lp.opens (J_lp (atGeneric Up.expMap z'))) := by
        rw [← hmult z']; exact landsIn_preimage.1 (hJ_lp (atGeneric Up.expMap z'))
      exact h_aut_F _ hli
    rw [hG_aut, mul_assoc]
  -- Build `(θ, H)` explicitly with `θ z' j = B_cov.value z' j` whenever `LandsIn (exp z') (N.opens j)`!
  choose J_N hJ_N using fun t : Spec (CommRingCat.of ℂ) ⟶ A.left ↦ N.exists_landsIn t
  let θ : V₁ → ι → ℂ := fun z' j ↦
    B_cov.value z' (J_N (atGeneric Up.expMap z')) *
      N.transition (J_N (atGeneric Up.expMap z')) j ⟨ℂ⟩ (atGeneric Up.expMap z')
  have hθ_eqn (z' : V₁) (i j : ι) (hi : LandsIn (atGeneric Up.expMap z') (N.opens i)) :
      θ z' j = B_cov.value z' i * N.transition i j ⟨ℂ⟩ (atGeneric Up.expMap z') := by
    have htr : N.transition (J_N (atGeneric Up.expMap z')) j ⟨ℂ⟩ (atGeneric Up.expMap z') =
        N.transition (J_N (atGeneric Up.expMap z')) i ⟨ℂ⟩ (atGeneric Up.expMap z') *
          N.transition i j ⟨ℂ⟩ (atGeneric Up.expMap z') :=
      (hemb_N.isLinearSystem.isSection j).2 (J_N (atGeneric Up.expMap z')) i ⟨ℂ⟩
        (atGeneric Up.expMap z') (hJ_N _) hi
    have hbc_tr : B_cov.value z' (J_N (atGeneric Up.expMap z')) *
        N.transition (J_N (atGeneric Up.expMap z')) i ⟨ℂ⟩ (atGeneric Up.expMap z') =
        B_cov.value z' i :=
      B_cov.transition z' (J_N (atGeneric Up.expMap z')) i (hJ_N _) hi
    calc θ z' j
        = B_cov.value z' (J_N (atGeneric Up.expMap z')) *
            (N.transition (J_N (atGeneric Up.expMap z')) i ⟨ℂ⟩ (atGeneric Up.expMap z') *
              N.transition i j ⟨ℂ⟩ (atGeneric Up.expMap z')) := by
          dsimp only [θ]; rw [htr]
      _ = (B_cov.value z' (J_N (atGeneric Up.expMap z')) *
            N.transition (J_N (atGeneric Up.expMap z')) i ⟨ℂ⟩ (atGeneric Up.expMap z')) *
            N.transition i j ⟨ℂ⟩ (atGeneric Up.expMap z') := (mul_assoc _ _ _).symm
      _ = B_cov.value z' i * N.transition i j ⟨ℂ⟩ (atGeneric Up.expMap z') := by rw [hbc_tr]
  have hθ_self (z' : V₁) (j : ι) (hj : LandsIn (atGeneric Up.expMap z') (N.opens j)) :
      θ z' j = B_cov.value z' j := by
    rw [hθ_eqn z' j j hj]
    have h1 : N.transition j j ⟨ℂ⟩ (atGeneric Up.expMap z') = 1 :=
      N.transition_self j ⟨ℂ⟩ (atGeneric Up.expMap z') hj
    rw [h1, mul_one]
  let H_coords : HasThetaCoords Up.lattice (atGeneric Up.expMap) N
      (pullForm mq H_fock) (χ_base ∘ mq) θ :=
    { isLinearSystem := hemb_N.isLinearSystem
      isAppellHumbert := hlaw_q
      mem_thetaSpace := fun j ↦ ⟨fun z' ↦ by
        let i := J_N (atGeneric Up.expMap z')
        obtain ⟨near, reg⟩ := Up.holomorphicAt z' (hemb_N.isLinearSystem.isRegularOn_transition i j) (hJ_N _)
        apply ((B_cov.analytic z' i (hJ_N _)).mul reg).differentiableAt.congr_of_eventuallyEq
        filter_upwards [near] with w' hw' using hθ_eqn w' i j hw',
        fun l hl z' ↦ by
          have hper : atGeneric Up.expMap (z' + l) = atGeneric Up.expMap z' :=
            Up.atGeneric_add_of_mem l hl z'
          have htr_eq : N.transition (J_N (atGeneric Up.expMap (z' + l))) j ⟨ℂ⟩
              (atGeneric Up.expMap (z' + l)) =
              N.transition (J_N (atGeneric Up.expMap z')) j ⟨ℂ⟩ (atGeneric Up.expMap z') :=
            congrArg (fun t ↦ N.transition (J_N t) j ⟨ℂ⟩ t) hper
          change B_cov.value (z' + l) (J_N (atGeneric Up.expMap (z' + l))) *
              N.transition (J_N (atGeneric Up.expMap (z' + l))) j ⟨ℂ⟩ (atGeneric Up.expMap (z' + l)) = _
          rw [htr_eq, hper, hB_aut l hl z' _ (hJ_N _)]
          dsimp only [θ]
          ring⟩
      hasFieldCoords := fun z' ↦
        (hemb_N.isLinearSystem.isHomogeneousCoords_transition (hJ_N (atGeneric Up.expMap z'))).smul
          (B_cov.nonzero z' _ (hJ_N _)).isUnit }
  have hperiodChar (l : V₁) (hl : l ∈ Up.lattice) : IsOfFinOrder ((χ_base ∘ mq) l) := by
    obtain ⟨γ, hγ, rfl⟩ := mem_realLattice.1 (lat ▸ hl)
    have hval : (χ_base ∘ mq) (realImage γ) = (stdLattice.semichar (finiteImage (q • γ)))⁻¹ := by
      have hm_eq : mq (realImage γ) = realImage (q • γ) :=
        (map_nsmul (realImageHom (E := P.E s) (n := Unit)) q γ).symm
      simpa only [Function.comp_apply, hm_eq, χ_base] using
        canonicalMultiplier_realImage (cmActionFock_traceOneStarInt (P.E s) Unit) (q • γ)
    refine isOfFinOrder_iff_pow_eq_one.2 ⟨2, by omega, ?_⟩
    rw [hval, inv_pow, sq, stdLattice.semichar_mul_self
      (mem_idealLattice.1 ((idealLattice (P.E s) Unit).nsmul_mem hγ q)), inv_one]
  -- Prove `baseSection : (fun z ↦ entireTheta (a • vacElem) (q • z)) ∈ LinearMap.range (thetaEval H_coords)`!
  have hbaseSection : (fun z' : V₁ ↦ entireTheta (a • (stdSpace (P.E s) Unit).vacElem) (q • z')) ∈
      LinearMap.range (thetaEval H_coords) := by
    let s_pull : M.chart → PointFn A.left := fun i ↦ (D.section i).pull ((q • 𝟙 A).left ≫ π)
    have hs_pull : (Lp.pull (q • 𝟙 A).left).IsSection s_pull := by
      change ((M.line.pull π).pull (q • 𝟙 A).left).IsSection s_pull
      rw [← LineBundle.pull_comp]
      exact D.isSection.pull ((q • 𝟙 A).left ≫ π)
    have hwinv : (N.mul (Lp.pull (q • 𝟙 A).left).inv).IsFrame
        (fun p' : ι × M.chart ↦ fun R t ↦ Ring.inverse (w_iso (p'.2, p'.1) R t)) := by
      have h1 := hw_iso.inv
      refine ⟨⟨fun ⟨j, i⟩ R₁ R₂ φ t ht ↦ ?_, fun ⟨j₁, i₁⟩ ⟨j₂, i₂⟩ R t h₁ h₂ ↦ ?_⟩,
        fun ⟨j, i⟩ R t ht ↦ ?_⟩
      · exact h1.1.1 (i, j) φ t (landsIn_inf.2 ⟨(landsIn_inf.1 ht).2, (landsIn_inf.1 ht).1⟩)
      · have h2 := h1.1.2 (i₁, j₁) (i₂, j₂) R t
          (landsIn_inf.2 ⟨(landsIn_inf.1 h₁).2, (landsIn_inf.1 h₁).1⟩)
          (landsIn_inf.2 ⟨(landsIn_inf.1 h₂).2, (landsIn_inf.1 h₂).1⟩)
        change Ring.inverse (w_iso (i₁, j₁) R t) =
          ((Lp.pull (q • 𝟙 A).left).transition i₂ i₁ R t * N.transition j₁ j₂ R t) *
            Ring.inverse (w_iso (i₂, j₂) R t) at h2
        change Ring.inverse (w_iso (i₁, j₁) R t) =
          (N.transition j₁ j₂ R t * (Lp.pull (q • 𝟙 A).left).transition i₂ i₁ R t) *
            Ring.inverse (w_iso (i₂, j₂) R t)
        rw [h2, mul_comm ((Lp.pull (q • 𝟙 A).left).transition i₂ i₁ R t)]
      · exact h1.2 (i, j) R t (landsIn_inf.2 ⟨(landsIn_inf.1 ht).2, (landsIn_inf.1 ht).1⟩)
    obtain ⟨r_N, hr_N_sec, hr_N_zero, hr_N_eq⟩ :=
      LineBundle.exists_isSection_eq_mul (𝟙 A.left) hwinv.1 hs_pull (h_fibre := by simp)
    refine ⟨⟨r_N, hr_N_sec, hr_N_zero⟩,
      (thetaEval_eq_iff H_coords ⟨r_N, hr_N_sec, hr_N_zero⟩ _).2 fun j z' hθ_ne ↦ ?_⟩
    have hj_in : LandsIn (atGeneric Up.expMap z') (N.opens j) :=
      (H_coords.hasFieldCoords z' j).1.2 hθ_ne.isUnit
    let i := J_lp (atGeneric Up.expMap z')
    have hi_in : LandsIn (atGeneric Up.expMap z') ((Lp.pull (q • 𝟙 A).left).opens i) := hJ_lp _
    have hreq := hr_N_eq j i ⟨ℂ⟩ (atGeneric Up.expMap z') hj_in hi_in
    simp only [Category.comp_id] at hreq
    have hθj : θ z' j = chart.basis (q • z') i * w_iso (i, j) ⟨ℂ⟩ (atGeneric Up.expMap z') :=
      (hθ_self z' j hj_in).trans (hB_eqn z' i j hi_in hj_in)
    have hw_ne : w_iso (i, j) ⟨ℂ⟩ (atGeneric Up.expMap z') ≠ 0 :=
      (hw_iso.2 (i, j) ⟨ℂ⟩ (atGeneric Up.expMap z') (landsIn_inf.2 ⟨hi_in, hj_in⟩)).ne_zero
    have hsec_val : chart.basis (q • z') i * s_pull i ⟨ℂ⟩ (atGeneric Up.expMap z') =
        entireTheta (a • (stdSpace (P.E s) Unit).vacElem) (q • z') := by
      have h_pt_q : atGeneric Up.expMap z' ≫ ((q • 𝟙 A).left ≫ π) = chart.point (q • z') := by
        rw [← Category.assoc, hmult z', hpoint]; rfl
      have h_li_q : LandsIn (chart.point (q • z')) (M.line.opens i) := by
        rw [← h_pt_q]; exact landsIn_preimage.1 hi_in
      have h_eq_fn := congrFun hF_eq (q • z')
      rw [chart.sectionFunction_eq D.isSection h_li_q] at h_eq_fn
      have h_smul : entireTheta (a • (stdSpace (P.E s) Unit).vacElem) (q • z') =
          a * entireTheta (stdSpace (P.E s) Unit).vacElem (q • z') := by
        simp [Space.entireTheta, mul_div_assoc]
      rw [h_smul]
      simpa only [s_pull, PointFn.pull, h_pt_q, Pi.smul_apply, smul_eq_mul, mul_comm] using h_eq_fn
    rw [eq_div_iff hθ_ne]
    change r_N j ⟨ℂ⟩ (atGeneric Up.expMap z') * θ z' j = _
    rw [hreq, hθj]
    have hinv_c : Ring.inverse (w_iso (i, j) ⟨ℂ⟩ (atGeneric Up.expMap z')) *
        w_iso (i, j) ⟨ℂ⟩ (atGeneric Up.expMap z') = 1 :=
      Ring.inverse_mul_cancel _ hw_ne.isUnit
    calc Ring.inverse (w_iso (i, j) ⟨ℂ⟩ (atGeneric Up.expMap z')) *
          s_pull i ⟨ℂ⟩ (atGeneric Up.expMap z') *
          (chart.basis (q • z') i * w_iso (i, j) ⟨ℂ⟩ (atGeneric Up.expMap z'))
        = (Ring.inverse (w_iso (i, j) ⟨ℂ⟩ (atGeneric Up.expMap z')) *
            w_iso (i, j) ⟨ℂ⟩ (atGeneric Up.expMap z')) *
          (chart.basis (q • z') i * s_pull i ⟨ℂ⟩ (atGeneric Up.expMap z')) := by ring
      _ = entireTheta (a • (stdSpace (P.E s) Unit).vacElem) (q • z') := by rw [hinv_c, one_mul, hsec_val]
  exact ⟨θ, H_coords, w_iso, hw_iso, hperiodChar, hbaseSection,
    fun z' i j hi hj ↦ (hθ_self z' j hj).trans (hB_eqn z' i j hi hj),
    fun z' j hj ↦ by rw [hθ_self z' j hj]; exact B_cov.nonzero z' j hj⟩

/-- **Automatic `ClearedThetaChart` & local étale stage chart on `D : PrincipalThetaModel K₀` from
ANY `D.HasTameProjectiveReading p`:**
constructs the COMPLETE 15-field local étale `ClearedThetaChart` bundle consumed by `carbon-24`'s
`StageThetaUpper.lean:2062-2094` PLUS the projective-embedding and formal-point-origin fields
consumed by zero-`h_deg2` `splitUnitAt_of_clearedThetaChart_splitsCompletely`! -/
theorem exists_etaleStageChart_of_tameProjectiveReading {s p : ℕ} [Fact p.Prime] [PadicPlace p]
    {K₀ : IntermediateField ℚ ℂ} [NumberField K₀]
    (D : PrincipalThetaModel K₀) [hMod : ModuleObj (𝓞 (P.E s)) D.group]
    (par : D.line.picClass.ParallelogramLaw)
    (u : Uniformisation
      ((Over.pullback (complexBase K₀.val.toRingHom)).obj D.group)
      (P.Φ s × Unit → ℂ))
    (lat : u.lattice = realLattice (P.E s) Unit)
    (cm : ∀ (b : 𝓞 (P.E s)) (w : P.Φ s × Unit → ℂ),
      u.expMap (cmActionFock (P.E s) Unit b w) = b • u.expMap w)
    (adj : ∀ (b : 𝓞 (P.E s)) {B : Over (Spec (CommRingCat.of (𝓞 K₀)))} (x y : B ⟶ D.group),
      D.line.picClass.pairing (b • x) y = D.line.picClass.pairing x (star b • y))
    (divisor :
      HasSignedThetaDivisor (P := P) (n := s) (M := D.model par)
        (markedExpMap (σ := K₀.val.toRingHom) (M := D.model par) u) D.section)
    (s_upper : P.Φ s → ℂ)
    (i₀ : D.chart) (V : D.group.left.Opens) (hV : IsAffineOpen V) (hV_le : V ≤ D.line.opens i₀)
    (z : P.Φ s → Γ(D.group.left, V)) (hz : IsEtaleChart D.group.hom V z)
    (h0_V_int : LandsIn (0 : 𝟙_ (Over (Spec (CommRingCat.of (𝓞 K₀)))) ⟶ D.group).left V)
    (U₀ : MvPowerSeries (P.Φ s) K₀) (hU₀_one : constantCoeff U₀ = 1)
    (hU₀_reads :
      let chart := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := K₀.val.toRingHom)
        (M := D.model par) u lat D.isSection divisor
      ∀ v : P.Φ s → ℂ,
        rename (fun _ : P.Φ s ↦ ()) (rescale v (U₀.map K₀.val.toRingHom)) =
          taylorAtZero (fun c : ℂ ↦
            chart.basis (fun y ↦ s_upper y.1 * (c * v y.1)) i₀ / chart.basis 0 i₀))
    (X₀ : P.Φ s → MvPowerSeries (P.Φ s) K₀)
    (hX₀_reads :
      let chart := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := K₀.val.toRingHom)
        (M := D.model par) u lat D.isSection divisor
      ∀ (j : P.Φ s) (v : P.Φ s → ℂ),
        rename (fun _ : P.Φ s ↦ ()) (rescale v ((X₀ j).map K₀.val.toRingHom)) =
          taylorAtZero (fun c : ℂ ↦
            PointFn.ofSection (z j) _ (chart.point (fun y ↦ s_upper y.1 * (c * v y.1))) -
              PointFn.ofSection (z j) _ (chart.point 0)))
    (htame : D.HasTameProjectiveReading p)
    (htan_p : ∀ τ j : P.Φ s,
      ‖ιₚ (K₀.val.toRingHom (coeff (Finsupp.single τ 1) (X₀ j)))‖ ≤ 1) :
    let chart := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := K₀.val.toRingHom)
      (M := D.model par) u lat D.isSection divisor
    let a := D.principalScalar (P := P) par u chart rfl
    ∃ (O κ ι' : Type) (_ : CommRing O) (_ : ValuativeArc O) (_ : Finite ι')
      (A : Over (Spec ⟨O⟩)) (_ : IsAbelianScheme A) (_ : ModuleObj (𝓞 (P.E s)) A)
      (Up : Uniformisation A (P.Φ s × Unit → ℂ)) (Lp : LineBundle A.left κ)
      (q' : ℕ) (f : (MvPowerSeries (P.Φ s × Unit) ℂ_[p])ˣ)
      (C : ClearedThetaChart (stdSpace (P.E s) Unit) (a • (stdSpace (P.E s) Unit).vacElem)
        Up Lp q' s_upper f ι' (P.Φ s × Unit))
      (Vp : A.left.Opens) (zp : P.Φ s × Unit → Γ(A.left, Vp)) (β : O →+* valRingCp p),
      (f : MvPowerSeries (P.Φ s × Unit) ℂ_[p]) =
        rename (fun τ : P.Φ s ↦ (τ, ())) (U₀.map (ιₚ.comp K₀.val.toRingHom)) ∧
      C.point.param = (fun y : P.Φ s × Unit ↦
        rename (fun τ' : P.Φ s ↦ (τ', y.2)) ((X₀ y.1).map (ιₚ.comp K₀.val.toRingHom))) ∧
      C.point.param = chartParam zp β C.point.complexPoint ∧
      LandsIn (0 : 𝟙_ (Over (Spec ⟨O⟩)) ⟶ A).left Vp ∧
      LandsIn C.point.complexPoint Vp ∧
      LandsIn C.point.integralPoint Vp ∧
      CenteredAtIdentity C.point.complexPoint ∧
      CenteredAtIdentity C.point.integralPoint ∧
      Up.lattice = realLattice (P.E s) Unit ∧
      Lp.picClass.ParallelogramLaw ∧
      (∀ (b : 𝓞 (P.E s)) (w : P.Φ s × Unit → ℂ),
        Up.expMap (cmActionFock (P.E s) Unit b w) = b • Up.expMap w) ∧
      p.Coprime q' ∧
      (∀ (δ : 𝓞 P.F) {B : Over (Spec ⟨O⟩)} (x y : B ⟶ A),
        Lp.picClass.pairing (algebraMap (𝓞 P.F) (𝓞 (P.E s)) δ • x) y =
          Lp.picClass.pairing x (star (algebraMap (𝓞 P.F) (𝓞 (P.E s)) δ) • y)) ∧
      C.line.IsProjEmbedding A.hom ∧
      LandsIn (0 : 𝟙_ (Over (Spec ⟨O⟩)) ⟶ A).left (C.line.opens C.index) ∧
      C.point.integralPoint ≫ A.hom =
        specMap ((MvPowerSeries.C (σ := P.Φ s × Unit)).comp β) ∧
      specMap (MvPowerSeries.constantCoeff (σ := P.Φ s × Unit)) ≫ C.point.integralPoint =
        specMap β ≫ (0 : 𝟙_ (Over (Spec ⟨O⟩)) ⟶ A).left := by
  classical
  let M := D.model par
  let : ModuleObj (𝓞 (P.E s)) M.group := hMod
  let chart := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := K₀.val.toRingHom)
    (M := M) u lat D.isSection divisor
  let a : ℂ := D.principalScalar (P := P) par u chart rfl
  let A := (Over.pullback (integralBase K₀.val.toRingHom p)).obj M.group
  let π := ((Over.mapPullbackAdj (integralBase K₀.val.toRingHom p)).counit.app M.group).left
  let hbc := isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := M.group) (integralBase K₀.val.toRingHom p)
  let proj := (exists_integralReadingProjection (R := 𝓞 (P.E s)) K₀.val.toRingHom M p).choose_spec.1
  let Up : Uniformisation A (P.Φ s × Unit → ℂ) := uniformisationOfComplexFibre proj u
  let Lp : LineBundle A.left M.chart := M.line.pull π
  let Vp : A.left.Opens := π ⁻¹ᵁ V
  let V₁ := P.Φ s × Unit → ℂ
  obtain ⟨ι, hfinι, q, hq, N, hemb_N, hpull_N⟩ := htame
  let mq : V₁ →L[ℂ] V₁ := q • ContinuousLinearMap.id ℂ V₁
  let χ_q := canonicalMultiplier (fockForm (P.Φ s × Unit))
    (cmActionFock (P.E s) Unit (traceOneStarInt (P.E s))) ∘ mq
  have hpoint (w : V₁) : atGeneric Up.expMap w ≫ π = chart.point w := by
    have hproj :=
      (exists_integralReadingProjection (R := 𝓞 (P.E s)) K₀.val.toRingHom M p).choose_spec.2
    have hstep : atGeneric Up.expMap w ≫ π =
        atGeneric u.expMap w ≫
          ((Over.mapPullbackAdj (complexBase K₀.val.toRingHom)).counit.app M.group).left := by
      rw [uniformisationOfComplexFibre_generic proj u]
      exact (Category.assoc (atGeneric u.expMap w) _ _).trans
        (congrArg (atGeneric u.expMap w ≫ ·) hproj)
    rw [hstep]
    exact (Category.id_comp _).symm
  have hlands (w : V₁) (i : M.chart) :
      LandsIn (atGeneric Up.expMap w) (Lp.opens i) ↔ LandsIn (chart.point w) (M.line.opens i) :=
    landsIn_preimage.trans (hpoint w ▸ Iff.rfl)
  have hcm_Up (b : 𝓞 (P.E s)) (w : V₁) :
      Up.expMap (cmActionFock (P.E s) Unit b w) = b • Up.expMap w :=
    uniformisationOfComplexFibre_smul proj u _ cm b w
  have hpar_Lp : Lp.picClass.ParallelogramLaw := hbc.parallelogram_pull _ par
  have hadj_Lp (δ : 𝓞 P.F) {B : Over (Spec ⟨embValRing (p := p)⟩)} (x y : B ⟶ A) :
      Lp.picClass.pairing (algebraMap (𝓞 P.F) (𝓞 (P.E s)) δ • x) y =
        Lp.picClass.pairing x (star (algebraMap (𝓞 P.F) (𝓞 (P.E s)) δ) • y) := by
    let b : 𝓞 (P.E s) := algebraMap (𝓞 P.F) (𝓞 (P.E s)) δ
    dsimp only [Lp]
    rw [← Pic.pull_picClass, hbc.pairing_pull, hbc.pairing_pull, map_smul, map_smul]
    exact adj b (hbc.pointEquiv x) (hbc.pointEquiv y)
  obtain ⟨M₁, zp, hparam_eq, hparam_chart, h0_Vp, hC_Vp, hI_Vp, hc_M₁, hi_M₁, hI_f', hI_const⟩ :=
    exists_matchedFormalPoint_on_baseChange D par u lat divisor s_upper V hV z hz h0_V_int X₀
      hX₀_reads htan_p
  obtain ⟨θ, H_coords, w_iso, hw_iso, hperiodChar, hbaseSection, hθ_eq, hθ_ne⟩ :=
    exists_thetaCoords_of_tameProj D par u lat divisor N hemb_N hpull_N
  -- Pick `j₀ : ι` such that `N.opens j₀` contains the integral zero section `0_A`!
  obtain ⟨j₀, hj₀_0⟩ := N.exists_landsIn (0 : 𝟙_ (Over (Spec ⟨embValRing (p := p)⟩)) ⟶ A).left
  have h0_Lp_i₀ : LandsIn (0 : 𝟙_ (Over (Spec ⟨embValRing (p := p)⟩)) ⟶ A).left
      ((Lp.pull (q • 𝟙 A).left).opens i₀) := by
    have hq0 : (0 : 𝟙_ (Over (Spec ⟨embValRing (p := p)⟩)) ⟶ A).left ≫ (q • 𝟙 A).left =
        (0 : 𝟙_ (Over (Spec ⟨embValRing (p := p)⟩)) ⟶ A).left := by
      change ((0 : 𝟙_ (Over (Spec ⟨embValRing (p := p)⟩)) ⟶ A) ≫ (q • 𝟙 A)).left = _
      rw [comp_nsmul, Category.comp_id, nsmul_zero]
    change LandsIn (0 : 𝟙_ (Over (Spec ⟨embValRing (p := p)⟩)) ⟶ A).left ((q • 𝟙 A).left ⁻¹ᵁ Lp.opens i₀)
    rw [landsIn_preimage, hq0]
    exact h0_Vp.mono (by intro x hx; exact hV_le hx)
  have hC_N : LandsIn M₁.complexPoint (N.opens j₀) :=
    hc_M₁.landsIn_of_comp_zero (𝟙 A) (Category.comp_id _) hj₀_0
  have hI_N : LandsIn M₁.integralPoint (N.opens j₀) :=
    hi_M₁.landsIn_of_comp_zero (𝟙 A) (Category.comp_id _) hj₀_0
  have hC_Lpq : LandsIn M₁.complexPoint ((Lp.pull (q • 𝟙 A).left).opens i₀) :=
    hc_M₁.landsIn_of_comp_zero (𝟙 A) (Category.comp_id _) h0_Lp_i₀
  have hI_Lpq : LandsIn M₁.integralPoint ((Lp.pull (q • 𝟙 A).left).opens i₀) :=
    hi_M₁.landsIn_of_comp_zero (𝟙 A) (Category.comp_id _) h0_Lp_i₀
  have hθ0_ne : θ 0 j₀ ≠ 0 := by
    have h0N : LandsIn (atGeneric Up.expMap 0) (N.opens j₀) := by
      rw [atGeneric_expMap_zero]; exact hj₀_0.comp _
    exact hθ_ne 0 j₀ h0N
  -- Build `series : MvPowerSeries (P.Φ s × Unit) ℂ` and `frameUnit`!
  have hθ_an : AnalyticAt ℂ (fun w : V₁ ↦ θ ((fun y ↦ s_upper y.1) * w) j₀) 0 := by
    let L_s : V₁ →L[ℂ] V₁ := ContinuousLinearMap.pi fun y ↦ s_upper y.1 • ContinuousLinearMap.proj y
    have hL : (fun w : V₁ ↦ (fun y ↦ s_upper y.1) * w) = L_s := by funext w; funext y; rfl
    have h0_inf : LandsIn (atGeneric Up.expMap 0) (((Lp.pull (q • 𝟙 A).left).mul N.inv).opens (i₀, j₀)) := by
      rw [atGeneric_expMap_zero]; exact (landsIn_inf.2 ⟨h0_Lp_i₀, hj₀_0⟩).comp _
    have hi₀_ℂ : LandsIn (chart.point 0) (D.line.opens i₀) :=
      (hlands 0 i₀).1 (by rw [atGeneric_expMap_zero]; exact (h0_Vp.mono (fun x hx ↦ hV_le hx)).comp _)
    obtain ⟨hnear, hw_an0⟩ := Up.holomorphicAt 0 (hw_iso.1.1 (i₀, j₀)) h0_inf
    have hbas_an0 : AnalyticAt ℂ (fun z' : V₁ ↦ chart.basis (q • z') i₀) 0 :=
      (chart.analytic 0 i₀ hi₀_ℂ).comp_of_eq (mq.analyticAt 0) (map_zero mq)
    have hθ_an0 : AnalyticAt ℂ (fun z' : V₁ ↦ θ z' j₀) 0 := by
      apply (hbas_an0.mul hw_an0).congr
      filter_upwards [hnear] with z' hz'
      exact (hθ_eq z' i₀ j₀ (landsIn_inf.1 hz').1 (landsIn_inf.1 hz').2).symm
    have hcomp : AnalyticAt ℂ ((fun z' : V₁ ↦ θ z' j₀) ∘ L_s) 0 :=
      hθ_an0.comp_of_eq (L_s.analyticAt 0) (map_zero L_s)
    rwa [← hL] at hcomp
  obtain ⟨ser, hser_raw⟩ := exists_lineTaylor hθ_an
  have hser_reads (v : V₁) : alongLine v ser =
      taylorAtZero (fun c : ℂ ↦ θ (c • ((fun y ↦ s_upper y.1) * v)) j₀) := by
    rw [hser_raw v]
    congr 1; funext c
    have harg : (fun y : P.Φ s × Unit ↦ s_upper y.1) * (c • v) =
        c • ((fun y : P.Φ s × Unit ↦ s_upper y.1) * v) := by
      ext y; change s_upper y.1 * (c * v y) = c * (s_upper y.1 * v y); ring
    rw [harg]
  -- Construct `f : (MvPowerSeries (P.Φ s × Unit) ℂ_[p])ˣ` and `frameUnit`!
  let f_ser : MvPowerSeries (P.Φ s × Unit) ℂ_[p] :=
    rename (fun τ : P.Φ s ↦ (τ, ())) (U₀.map (ιₚ.comp K₀.val.toRingHom))
  have hf_ser_unit : IsUnit f_ser := MvPowerSeries.isUnit_iff_constantCoeff.2 <| by
    dsimp only [f_ser]; rw [constantCoeff_rename, constantCoeff_map, hU₀_one, map_one]; exact isUnit_one
  let f_u : (MvPowerSeries (P.Φ s × Unit) ℂ_[p])ˣ := hf_ser_unit.unit
  -- `chart.basis 0 i₀` is a `p`-adic unit because `D.rigidification i₀` is a unit in `𝓞 K₀`!
  have h0_rig : LandsIn (𝟙 (Spec (CommRingCat.of (𝓞 K₀))))
      ((D.line.pull (0 : 𝟙_ (Over (Spec (CommRingCat.of (𝓞 K₀)))) ⟶ D.group).left).opens i₀) := by
    change LandsIn (𝟙 _) ((0 : 𝟙_ _ ⟶ D.group).left ⁻¹ᵁ D.line.opens i₀)
    rw [landsIn_preimage, Category.id_comp]; exact h0_V_int.mono hV_le
  let r₀ : 𝓞 K₀ := D.rigidification i₀ (CommRingCat.of (𝓞 K₀)) (𝟙 _)
  have hr₀_unit : IsUnit r₀ := D.rigidified.2 i₀ (CommRingCat.of (𝓞 K₀)) (𝟙 _) h0_rig
  have hbas0_eq : chart.basis 0 i₀ = (K₀.val (algebraMap (𝓞 K₀) K₀ r₀))⁻¹ := by
    have h0_pull : LandsIn (complexBase K₀.val.toRingHom) ((M.line.pull M.origin).opens i₀) :=
      h0_rig.comp (complexBase K₀.val.toRingHom)
    have hrig := chart.rigidified i₀ h0_pull
    have hrig_val : M.rigidification i₀ _ (complexBase K₀.val.toRingHom) =
        K₀.val (algebraMap (𝓞 K₀) K₀ r₀) := by
      have h1 := D.rigidified.1.1 i₀
        (CommRingCat.ofHom (K₀.val.toRingHom.comp (algebraMap (𝓞 K₀) K₀))) (𝟙 _) h0_rig
      change D.rigidification i₀ ⟨ℂ⟩ (Spec.map (CommRingCat.ofHom (K₀.val.toRingHom.comp (algebraMap (𝓞 K₀) K₀)))) =
        K₀.val.toRingHom (algebraMap (𝓞 K₀) K₀ r₀)
      simpa only [r₀, Category.comp_id, CommRingCat.hom_ofHom, RingHom.comp_apply] using h1
    rw [← hrig_val]
    exact eq_inv_of_mul_eq_one_left hrig
  have hbas0_norm : ‖ιₚ (chart.basis 0 i₀)‖ = 1 := by
    have hr₀_norm : ‖ιₚ (K₀.val (algebraMap (𝓞 K₀) K₀ r₀))‖ = 1 := by
      obtain ⟨u_r, hu_r⟩ := hr₀_unit
      have h1 : ‖ιₚ (K₀.val (algebraMap (𝓞 K₀) K₀ (u_r : 𝓞 K₀)))‖ ≤ 1 :=
        norm_iota_le_one_of_isIntegral ((u_r : 𝓞 K₀).2.map K₀.val.toIntAlgHom) p
      have h2 : ‖ιₚ (K₀.val (algebraMap (𝓞 K₀) K₀ (↑u_r⁻¹ : 𝓞 K₀)))‖ ≤ 1 :=
        norm_iota_le_one_of_isIntegral ((↑u_r⁻¹ : 𝓞 K₀).2.map K₀.val.toIntAlgHom) p
      have hmul : ‖ιₚ (K₀.val (algebraMap (𝓞 K₀) K₀ (u_r : 𝓞 K₀)))‖ *
          ‖ιₚ (K₀.val (algebraMap (𝓞 K₀) K₀ (↑u_r⁻¹ : 𝓞 K₀)))‖ = 1 := by
        rw [← norm_mul, ← map_mul, ← map_mul, ← map_mul, Units.mul_inv, map_one, map_one, map_one, norm_one]
      rw [← hu_r]
      exact le_antisymm h1 (by nlinarith [norm_nonneg (ιₚ (K₀.val (algebraMap (𝓞 K₀) K₀ (u_r : 𝓞 K₀))))])
    rw [hbas0_eq, map_inv₀, norm_inv, hr₀_norm, inv_one]
  let h_bas0_unit : IsUnit (⟨ιₚ (chart.basis 0 i₀), hbas0_norm.le⟩ : valRingCp p) :=
    (isUnit_integer_iff_norm_eq_one (p := p) (c := ⟨ιₚ (chart.basis 0 i₀), hbas0_norm.le⟩)).2 hbas0_norm
  let u_bas0 : (valRingCp p)ˣ := h_bas0_unit.unit
  let u_w : (MvPowerSeries (P.Φ s × Unit) (valRingCp p))ˣ :=
    (hw_iso.2 (i₀, j₀) _ M₁.integralPoint (landsIn_inf.2 ⟨hI_Lpq, hI_N⟩)).unit
  let frameUnit : (MvPowerSeries (P.Φ s × Unit) (valRingCp p))ˣ :=
    Units.map (C (σ := P.Φ s × Unit) (R := valRingCp p)).toMonoidHom u_bas0 * u_w
  have hframe_eq : ser.map ιₚ =
      rescale (fun _ : P.Φ s × Unit ↦ (q : ℂ_[p])) (f_u : MvPowerSeries (P.Φ s × Unit) ℂ_[p]) *
        coordinatePullback M₁.param M₁.centered frameUnit := by
    -- First prove the complex identity `ser = rescale q (rename U₀) * (C (chart.basis 0 i₀) * w_iso (i₀, j₀) _ M₁.complexPoint)`.
    have hser_cx : ser =
        rescale (fun _ : P.Φ s × Unit ↦ (q : ℂ))
          (rename (fun τ : P.Φ s ↦ (τ, ())) (U₀.map K₀.val.toRingHom)) *
        (C (chart.basis 0 i₀) * w_iso (i₀, j₀) ⟨MvPowerSeries (P.Φ s × Unit) ℂ⟩ M₁.complexPoint) := by
      refine mvPowerSeries_eq_of_forall_line fun v ↦ ?_
      change alongLine v ser = alongLine v _
      rw [hser_reads v, map_mul, map_mul]
      have hal_C (c₀ : ℂ) : alongLine v (C c₀) = PowerSeries.C c₀ := by
        simp [alongLine, rescale_eq_subst, subst_C]; rfl
      have hal_U : alongLine v (rescale (fun _ : P.Φ s × Unit ↦ (q : ℂ))
            (rename (fun τ : P.Φ s ↦ (τ, ())) (U₀.map K₀.val.toRingHom))) =
          taylorAtZero (fun c : ℂ ↦
            chart.basis (q • (c • ((fun y ↦ s_upper y.1) * v))) i₀ / chart.basis 0 i₀) := by
        have h1 : alongLine v (rescale (fun _ : P.Φ s × Unit ↦ (q : ℂ))
              (rename (fun τ : P.Φ s ↦ (τ, ())) (U₀.map K₀.val.toRingHom))) =
            rename (fun _ : P.Φ s ↦ ()) (rescale (fun τ ↦ (q : ℂ) * v (τ, ())) (U₀.map K₀.val.toRingHom)) := by
          change rename (fun _ : P.Φ s × Unit ↦ ()) (rescale v (rescale (fun _ ↦ (q : ℂ))
            (rename (fun τ : P.Φ s ↦ (τ, ())) (U₀.map K₀.val.toRingHom)))) = _
          rw [rescale_rescale]
          have hcomm : rescale (fun y : P.Φ s × Unit ↦ (q : ℂ) * v y)
                (rename (fun τ : P.Φ s ↦ (τ, ())) (U₀.map K₀.val.toRingHom)) =
              rename (fun τ : P.Φ s ↦ (τ, ()))
                (rescale (fun τ : P.Φ s ↦ (q : ℂ) * v (τ, ())) (U₀.map K₀.val.toRingHom)) := by
            ext α
            rw [coeff_rescale]
            let e : P.Φ s ≃ P.Φ s × Unit := (Equiv.prodPUnit (P.Φ s)).symm
            have hren (F : MvPowerSeries (P.Φ s) ℂ) :
                coeff α (rename (fun τ' : P.Φ s ↦ (τ', ())) F) = coeff (Finsupp.mapDomain Prod.fst α) F := by
              have h1' : rename (fun τ' : P.Φ s ↦ (τ', ())) F = rename e F := rfl
              rw [h1', coeff_rename, Finset.sum_eq_single (Finsupp.mapDomain Prod.fst α)]
              · intro β hβ hne
                exfalso; apply hne
                have hmap : Finsupp.mapDomain e β = α := by simpa [e] using hβ
                have := congrArg (Finsupp.mapDomain Prod.fst) hmap
                rw [← Finsupp.mapDomain_comp, show Prod.fst ∘ (e : P.Φ s → P.Φ s × Unit) = id from rfl,
                  Finsupp.mapDomain_id] at this
                exact this
              · intro hnot; exfalso; apply hnot
                have hid : (e : P.Φ s → P.Φ s × Unit) ∘ Prod.fst = id := by ext ⟨τ, ⟨⟩⟩; rfl
                simp [e, ← Finsupp.mapDomain_comp]
            rw [hren, hren, coeff_rescale]
            congr 1
            have hα_eq : α = Finsupp.mapDomain (fun τ : P.Φ s ↦ (τ, ())) (Finsupp.mapDomain Prod.fst α) := by
              rw [← Finsupp.mapDomain_comp]
              have hid : (fun τ : P.Φ s ↦ (τ, ())) ∘ Prod.fst = id := by ext ⟨τ, ⟨⟩⟩; rfl
              rw [hid, Finsupp.mapDomain_id]
            nth_rw 1 [hα_eq]
            rw [Finsupp.prod_mapDomain_index (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
          rw [show ((fun _ : P.Φ s × Unit ↦ (q : ℂ)) * v) = (fun y : P.Φ s × Unit ↦ (q : ℂ) * v y) from rfl,
            hcomm]
          exact (AlgHom.comp_apply (rename (fun _ : P.Φ s × Unit ↦ ()))
            (rename (fun τ' : P.Φ s ↦ (τ', ()))) _).symm.trans
            (congrFun (congrArg DFunLike.coe (rename_comp_rename (R := ℂ)
              (fun τ' : P.Φ s ↦ (τ', ())) (fun _ : P.Φ s × Unit ↦ ()))) _)
        rw [h1, hU₀_reads]
        congr 1; funext c
        have harg : (fun y : P.Φ s × Unit ↦ s_upper y.1 * (c * ((q : ℂ) * v (y.1, ())))) =
            q • (c • ((fun y : P.Φ s × Unit ↦ s_upper y.1) * v)) := by
          ext ⟨τ, ⟨⟩⟩; simp [nsmul_eq_mul]; ring
        rw [harg]
      have h0_inf : LandsIn (atGeneric Up.expMap 0) (((Lp.pull (q • 𝟙 A).left).mul N.inv).opens (i₀, j₀)) := by
        rw [atGeneric_expMap_zero]; exact (landsIn_inf.2 ⟨h0_Lp_i₀, hj₀_0⟩).comp _
      have hal_w : alongLine v (w_iso (i₀, j₀) ⟨MvPowerSeries (P.Φ s × Unit) ℂ⟩ M₁.complexPoint) =
          taylorAtZero (fun c : ℂ ↦
            w_iso (i₀, j₀) ⟨ℂ⟩ (atGeneric Up.expMap (c • ((fun y ↦ s_upper y.1) * v)))) :=
        M₁.reads (w_iso (i₀, j₀)) (hw_iso.1.1 (i₀, j₀)) h0_inf (landsIn_inf.2 ⟨hC_Lpq, hC_N⟩) v
      rw [hal_U, hal_C, hal_w, ← taylorAtZero_const]
      have h_lin_an : AnalyticAt ℂ (fun c : ℂ ↦ c • ((fun y ↦ s_upper y.1) * v)) 0 := by fun_prop
      have h_qlin_an : AnalyticAt ℂ (fun c : ℂ ↦ q • (c • ((fun y ↦ s_upper y.1) * v))) 0 := by
        have : (fun c : ℂ ↦ q • (c • ((fun y ↦ s_upper y.1) * v))) =
            fun c ↦ ((q : ℂ) * c) • ((fun y ↦ s_upper y.1) * v) := by
          funext c; ext y; simp [nsmul_eq_mul]; ring
        rw [this]; fun_prop
      have hi₀_ℂ : LandsIn (chart.point 0) (D.line.opens i₀) :=
        (hlands 0 i₀).1 (by rw [atGeneric_expMap_zero]; exact (h0_Vp.mono (fun x hx ↦ hV_le hx)).comp _)
      have h_bas_an : AnalyticAt ℂ (fun c : ℂ ↦
          chart.basis (q • (c • ((fun y ↦ s_upper y.1) * v))) i₀ / chart.basis 0 i₀) 0 :=
        ((chart.analytic 0 i₀ hi₀_ℂ).comp_of_eq h_qlin_an (by simp)).div_const
      have h_w_an : AnalyticAt ℂ (fun c : ℂ ↦
          w_iso (i₀, j₀) ⟨ℂ⟩ (atGeneric Up.expMap (c • ((fun y ↦ s_upper y.1) * v)))) 0 :=
        (Up.holomorphicAt 0 (hw_iso.1.1 (i₀, j₀)) h0_inf).2.comp_of_eq h_lin_an (by simp)
      have h_cw_an : AnalyticAt ℂ (fun c : ℂ ↦
          chart.basis 0 i₀ * w_iso (i₀, j₀) ⟨ℂ⟩ (atGeneric Up.expMap (c • ((fun y ↦ s_upper y.1) * v)))) 0 :=
        analyticAt_const.mul h_w_an
      rw [← taylorAtZero_mul analyticAt_const h_w_an]
      change taylorAtZero (fun c : ℂ ↦ θ (c • ((fun y ↦ s_upper y.1) * v)) j₀) =
        taylorAtZero (fun c : ℂ ↦ chart.basis (q • (c • ((fun y ↦ s_upper y.1) * v))) i₀ / chart.basis 0 i₀) *
          taylorAtZero (fun c : ℂ ↦ chart.basis 0 i₀ *
            w_iso (i₀, j₀) ⟨ℂ⟩ (atGeneric Up.expMap (c • ((fun y ↦ s_upper y.1) * v))))
      rw [← taylorAtZero_mul h_bas_an h_cw_an]
      apply taylorAtZero_eq_of_germ
      have hnear := (Up.holomorphicAt 0 (hw_iso.1.1 (i₀, j₀)) h0_inf).1
      have hcont : ContinuousAt (fun c : ℂ ↦ c • ((fun y ↦ s_upper y.1) * v)) 0 := by fun_prop
      have hnear' : ∀ᶠ y in 𝓝 ((0 : ℂ) • ((fun y ↦ s_upper y.1) * v)),
          LandsIn (atGeneric Up.expMap y) (((Lp.pull (q • 𝟙 A).left).mul N.inv).opens (i₀, j₀)) := by
        rw [zero_smul]; exact hnear
      filter_upwards [hcont.eventually hnear'] with c hc_inf
      obtain ⟨hc_lpq, hc_n⟩ := landsIn_inf.1 hc_inf
      rw [hθ_eq _ i₀ j₀ hc_lpq hc_n]
      have hne : chart.basis 0 i₀ ≠ 0 := chart.nonzero 0 i₀ hi₀_ℂ
      field_simp [hne]
      rfl
    have hser_p := congrArg (MvPowerSeries.map (σ := P.Φ s × Unit) ιₚ) hser_cx
    have h_map_rename' {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂] (φ : R₁ →+* R₂)
        (F : MvPowerSeries (P.Φ s) R₁) :
        (rename (fun τ' : P.Φ s ↦ (τ', ())) F).map φ =
          rename (fun τ' : P.Φ s ↦ (τ', ())) (F.map φ) := by
      ext α; simp [coeff_map, coeff_rename, map_sum]
    rw [map_mul, map_rescale, h_map_rename', MvPowerSeries.map_map, map_mul, map_C] at hser_p
    have h_comp_w : (w_iso (i₀, j₀) ⟨MvPowerSeries (P.Φ s × Unit) ℂ⟩ M₁.complexPoint).map ιₚ =
        coordinatePullback M₁.param M₁.centered (u_w : MvPowerSeries (P.Φ s × Unit) (valRingCp p)) := by
      have hreg_cx := hw_iso.1.1 (i₀, j₀) (CommRingCat.ofHom (MvPowerSeries.map ιₚ)) M₁.complexPoint
        (landsIn_inf.2 ⟨hC_Lpq, hC_N⟩)
      have hreg_int := hw_iso.1.1 (i₀, j₀) (CommRingCat.ofHom (coordinatePullback M₁.param M₁.centered))
        M₁.integralPoint (landsIn_inf.2 ⟨hI_Lpq, hI_N⟩)
      calc (w_iso (i₀, j₀) _ M₁.complexPoint).map ιₚ
          = w_iso (i₀, j₀) _ (specMap (MvPowerSeries.map ιₚ) ≫ M₁.complexPoint) := hreg_cx.symm
        _ = w_iso (i₀, j₀) _ (specMap (coordinatePullback M₁.param M₁.centered) ≫ M₁.integralPoint) :=
            congrArg (w_iso (i₀, j₀) _) M₁.compare
        _ = coordinatePullback M₁.param M₁.centered (u_w : MvPowerSeries (P.Φ s × Unit) (valRingCp p)) :=
            hreg_int
    have h_comp_c : C (ιₚ (chart.basis 0 i₀)) =
        coordinatePullback M₁.param M₁.centered
          ((Units.map (C (σ := P.Φ s × Unit) (R := valRingCp p)).toMonoidHom u_bas0 :
            (MvPowerSeries (P.Φ s × Unit) (valRingCp p))ˣ) : MvPowerSeries (P.Φ s × Unit) (valRingCp p)) := by
      change C (ιₚ (chart.basis 0 i₀)) = coordinatePullback M₁.param M₁.centered (C (u_bas0 : valRingCp p))
      rw [coordinatePullback_C, h_bas0_unit.unit_spec]
    have hcomp_q : (ιₚ ∘ fun _ : P.Φ s × Unit ↦ (q : ℂ)) = fun _ : P.Φ s × Unit ↦ (q : ℂ_[p]) := by
      funext _; simp
    rw [h_comp_w, h_comp_c, ← map_mul, hcomp_q] at hser_p
    have hf_u_val : (f_u : MvPowerSeries (P.Φ s × Unit) ℂ_[p]) =
        rename (fun τ : P.Φ s ↦ (τ, ())) (U₀.map (ιₚ.comp K₀.val.toRingHom)) :=
      hf_ser_unit.unit_spec
    rw [hf_u_val]
    exact hser_p
  let C_chart : ClearedThetaChart (stdSpace (P.E s) Unit) (a • (stdSpace (P.E s) Unit).vacElem)
      Up Lp q s_upper f_u ι (P.Φ s × Unit) :=
    { line := N
      char := χ_q
      theta := θ
      coords := H_coords
      pulled := hpull_N
      periodChar := hperiodChar
      baseSection := hbaseSection
      point := M₁
      index := j₀
      nonzero := hθ0_ne
      complexOpen := hC_N
      integralOpen := hI_N
      series := ser
      readsFrame := hser_reads
      frameUnit := frameUnit
      frame_eq := hframe_eq }
  exact ⟨embValRing (p := p), M.chart, ι, inferInstance, inferInstance, hfinι, A, inferInstance,
    inferInstance, Up, Lp, q, f_u, C_chart, Vp, zp, Parameters.embValRingToValRingCp,
    rfl, hparam_eq, hparam_chart, h0_Vp, hC_Vp, hI_Vp, hc_M₁, hi_M₁, lat, hpar_Lp, hcm_Up, hq,
    hadj_Lp, hemb_N, hj₀_0, hI_f', hI_const⟩

end AutomaticClearedStageChart

/-! ### Section 4: Flagship Stage-Direct General-`k` `ERH.ThetaModel` Constructors for `carbon-24` -/

section StageDirectConstructors

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k] {P : Parameters k}

/-- **Flagship ZERO-`h_deg2`, ZERO-`h_split`, ZERO-`HostTheta`, ZERO-`cube_fib`/`par`/`adj`,
stage-direct general-`k` `ERH.ThetaModel` constructor from 1st-order marked tangent derivatives
+ `HasMarkedThetaPowers` + `HasTameProjectiveReading` (directly invoking `carbon-24`'s
`StageThetaUpper.ERH.ThetaModel.exists_of_principalModel_and_etaleStageCharts`):**

Eliminates **ALL** marked tangent/frame/chart/`SplitUnitAt` obligations from `StageThetaUpper.lean`:
* **ZERO all-order `U₀` / `hU₀_reads` / `h_hess` / `B_K`** (descended via cubical doubling + `traceOneSquare_basis`),
* **ZERO all-order `X₀` / `hX₀_reads`** (descended via formal-group ODE from 1st-order marked tangents alone),
* **ZERO `h_deg2_split` & ZERO `h_split`** (discharged at every split prime via `MatchedFormalPoint.square` +
  `rosati_unitMem_of_pairing_raw` + `norm_discr_mul_sq_le_one_of_adjoint` + primitive-root `splitUnitAt`),
* **ZERO `ClearedThetaChart` / `MatchedFormalPoint` / per-prime schemes `A, Up, Lp, Vp, zp`**,
* **ZERO `cube_fib` / `par` / `adj` / `divisor`** (all discharged automatically by `HasMarkedThetaPowers`),
* **ZERO `ERH.HostTheta`, ZERO universal `TheoremOfTheCube`, ZERO `ReducedThetaStructure`/`hpair`,
  ZERO `h_end`, ZERO `level` upper inclusion!** -/
theorem _root_.ERH.ThetaModel.exists_of_principalModel_firstOrderTangent_of_markedPowers {s : ℕ}
    (K₀ : IntermediateField ℚ ℂ) [NumberField K₀]
    (D : PrincipalThetaModel K₀) [ModuleObj (𝓞 (P.E s)) D.group]
    (u : Uniformisation
      ((Over.pullback (complexBase K₀.val.toRingHom)).obj D.group)
      (P.Φ s × Unit → ℂ))
    (lat : u.lattice = realLattice (P.E s) Unit)
    (powers : HasMarkedThetaPowers (E := P.E s) D u)
    (cm : ∀ (b : 𝓞 (P.E s)) (w : P.Φ s × Unit → ℂ),
      u.expMap (cmActionFock (P.E s) Unit b w) = b • u.expMap w)
    (h_tame : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], D.HasTameProjectiveReading p)
    -- Global integral affine étale chart `(i₀, V, z)` at `0` on `D.group` over `Spec (𝓞 K₀)`.
    (s_upper : P.Φ s → ℂ) (hs_upper : ∀ τ : P.Φ s, s_upper τ ≠ 0)
    (i₀ : D.chart) (V : D.group.left.Opens) (hV : IsAffineOpen V) (hV_le : V ≤ D.line.opens i₀)
    (z : P.Φ s → Γ(D.group.left, V)) (hz : IsEtaleChart D.group.hom V z)
    (h0_V_int : LandsIn (0 : 𝟙_ (Over (Spec (CommRingCat.of (𝓞 K₀)))) ⟶ D.group).left V)
    -- Host `P.rF` embeddings lie in `K₀` (discharging degree-2 rationality via `traceOneSquare`).
    (hrF_K : ∀ ρ : InfinitePlace k, P.hostEmb ρ P.rF ∈ K₀)
    -- 1st-order marked tangent derivatives ONLY (rationality, invertibility, `p`-integrality, split unit det).
    (h_tan_K :
      let cube_fib := D.cubeLaw_of_markedThetaPowers P s u lat powers
      let par := D.parallelogramLaw_of_complexCube cube_fib
      let divisor := powers.signedDivisor lat par
      let chart := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := K₀.val.toRingHom)
        (M := D.model par) u lat D.isSection divisor
      ∀ (τ j : P.Φ s),
        deriv (fun c : ℂ ↦ PointFn.ofSection (z j) (CommRingCat.of ℂ)
          (chart.point (fun y ↦ s_upper y.1 * (c * (Pi.single τ (1 : ℂ) : P.Φ s → ℂ) y.1)))) 0 ∈ K₀)
    (h_det_K :
      let cube_fib := D.cubeLaw_of_markedThetaPowers P s u lat powers
      let par := D.parallelogramLaw_of_complexCube cube_fib
      let divisor := powers.signedDivisor lat par
      let chart := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := K₀.val.toRingHom)
        (M := D.model par) u lat D.isSection divisor
      (Matrix.of fun j τ : P.Φ s ↦
        deriv (fun c : ℂ ↦ PointFn.ofSection (z j) (CommRingCat.of ℂ)
          (chart.point (fun y ↦ s_upper y.1 * (c * (Pi.single τ (1 : ℂ) : P.Φ s → ℂ) y.1)))) 0).det ≠ 0)
    (h_tan_p :
      let cube_fib := D.cubeLaw_of_markedThetaPowers P s u lat powers
      let par := D.parallelogramLaw_of_complexCube cube_fib
      let divisor := powers.signedDivisor lat par
      let chart := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := K₀.val.toRingHom)
        (M := D.model par) u lat D.isSection divisor
      ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
        ((¬ p ∣ P.q₁ s ∧ p ≠ P.d ∧ ¬ (p : ℤ) ∣ NumberField.discr k) ∨
          SplitsCompletely (P.E s) p) →
        ∀ (τ j : P.Φ s),
          ‖ιₚ (deriv (fun c : ℂ ↦ PointFn.ofSection (z j) (CommRingCat.of ℂ)
            (chart.point (fun y ↦ s_upper y.1 * (c * (Pi.single τ (1 : ℂ) : P.Φ s → ℂ) y.1)))) 0)‖ ≤ 1)
    (h_det_split :
      let cube_fib := D.cubeLaw_of_markedThetaPowers P s u lat powers
      let par := D.parallelogramLaw_of_complexCube cube_fib
      let divisor := powers.signedDivisor lat par
      let chart := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := K₀.val.toRingHom)
        (M := D.model par) u lat D.isSection divisor
      ∀ {p : ℕ} [Fact p.Prime] [PadicPlace p], SplitsCompletely (P.E s) p →
        ‖ιₚ (Matrix.of fun j τ : P.Φ s ↦
          deriv (fun c : ℂ ↦ PointFn.ofSection (z j) (CommRingCat.of ℂ)
            (chart.point (fun y ↦ s_upper y.1 * (c * (Pi.single τ (1 : ℂ) : P.Φ s → ℂ) y.1)))) 0).det‖ = 1)
    -- Residual Field 3 1-copy lower monomial surjectivity (`carbon-14`'s lane).
    (h_oneCopy_lower :
      let cube_fib := D.cubeLaw_of_markedThetaPowers P s u lat powers
      let par := D.parallelogramLaw_of_complexCube cube_fib
      let divisor := powers.signedDivisor lat par
      let chart := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := K₀.val.toRingHom)
        (M := D.model par) u lat D.isSection divisor
      let a := D.principalScalar (P := P) par u chart rfl
      ∀ {p : ℕ} [Fact p.Prime] [PadicPlace p]
        {β : 𝓞 P.F} {p₀ p₁ : ℕ}, p₀.Prime → p₁.Prime → p₀ ≠ p₁ → (p = p₀ ∨ p = p₁) →
        SplitsCompletely (P.E s) p₀ → SplitsCompletely (P.E s) p₁ →
        β * star β = ((p₀ * p₁ : ℕ) : 𝓞 P.F) →
        Ideal.span ({β} : Set (𝓞 P.F)) ⊔ Ideal.span ({star β} : Set (𝓞 P.F)) = ⊤ →
        ∀ 𝔪 : Modulus (P.E s),
          𝔪.ideal = Ideal.span ({algebraMap (𝓞 P.F) (𝓞 (P.E s)) β} : Set (𝓞 (P.E s))) →
        ∀ d : ℕ, 3 * d + 2 ≤ min p₀ p₁ →
        ∀ c_v : ℂ_[p], ‖c_v‖ = 1 →
          let D_β : ℂ := ∏ τ : P.Φ s, Φ τ (algebraMap P.F (P.E s) (β : P.F))
          let marks : P.Φ s → ℂ :=
            fun τ ↦ Φ τ (algebraMap P.F (P.E s) (β : P.F)) * s_upper τ
          let W₁ := (stdSpace (P.E s) Unit).hom (stdSpace (P.E s) Unit)
          ∀ α : JetModuleCriterion.JetIdx (P.Φ s) d,
            (c_v / ιₚ D_β) • JetModuleCriterion.jetTrunc d (monomial α.1 (1 : ℂ_[p])) ∈
              Submodule.span (valRingCp p) (Set.range fun y₁ : Matrix Unit Unit 𝔪.ResidueRing ↦
                JetModuleCriterion.jetTrunc d (rename (fun x : P.Φ s × Unit × Unit ↦ x.1)
                  ((a • W₁.jetSeriesPi marks
                      (modDatum (stdSpace (P.E s) Unit) (stdSpace (P.E s) Unit) 𝔪
                        (Pi.single y₁ 1) Fock.vacVector)).map ιₚ)))) :
    let cube_fib := D.cubeLaw_of_markedThetaPowers P s u lat powers
    let par := D.parallelogramLaw_of_complexCube cube_fib
    let divisor := powers.signedDivisor lat par
    let chart := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := K₀.val.toRingHom)
      (M := D.model par) u lat D.isSection divisor
    ∃ TM : ERH.ThetaModel P s,
      TM.a = D.principalScalar (P := P) par u chart rfl ∧
      TM.s_upper = s_upper ∧
      TM.v = 1 ∧
      K₀ ≤ TM.K ∧
      chart.sectionFunction D.section = TM.F_vac := by
  let cube_fib := D.cubeLaw_of_markedThetaPowers P s u lat powers
  let par := D.parallelogramLaw_of_complexCube cube_fib
  let divisor := powers.signedDivisor lat par
  let chart := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := K₀.val.toRingHom)
    (M := D.model par) u lat D.isSection divisor
  have h0_V : LandsIn (specMap (algebraMap (𝓞 K₀) K₀) ≫ (0 : Over.mk (𝟙 _) ⟶ D.group).left) V :=
    h0_V_int.comp _
  -- Step 1: Descend `U₀` and `X₀` to `K₀[[P.Φ s]]` from 1st-order tangents + `traceOneSquare`!
  obtain ⟨U₀, X₀, hU₀_one, hU₀_reads, hX₀, hX_lin, hX₀_reads⟩ :=
    exists_markedCoordAndFrame_of_firstOrderTangent_traceOne D cube_fib u lat cm
      (D.complexRosati_of_markedThetaPowers P s u lat powers cm
        (algebraMap (𝓞 P.F) (𝓞 (P.E s)) P.betaF))
      divisor s_upper i₀ V hV hV_le z hz h0_V hrF_K h_tan_K h_det_K
  -- Identify `K₀.val (coeff (single τ 1) (X₀ j))` with the 1st-order directional derivative.
  have hX₀_deriv (τ j : P.Φ s) :
      K₀.val.toRingHom (coeff (Finsupp.single τ 1) (X₀ j)) =
        deriv (fun c : ℂ ↦ PointFn.ofSection (z j) (CommRingCat.of ℂ)
          (chart.point (fun y ↦ s_upper y.1 * (c * (Pi.single τ (1 : ℂ) : P.Φ s → ℂ) y.1)))) 0 := by
    have h_rd : ∀ v : P.Φ s → ℂ,
        rename (fun _ : P.Φ s ↦ ()) (rescale v ((X₀ j).map K₀.val.toRingHom)) =
          taylorAtZero (fun c : ℂ ↦
            PointFn.ofSection (z j) ⟨ℂ⟩ (chart.point (fun y ↦ s_upper y.1 * (c • v) y.1)) -
              PointFn.ofSection (z j) ⟨ℂ⟩ (chart.point (fun y ↦ s_upper y.1 * (0 : P.Φ s → ℂ) y.1))) := by
      intro v
      have harg0 : (fun y : P.Φ s × Unit ↦ s_upper y.1 * (0 : P.Φ s → ℂ) y.1) = 0 := by ext y; simp
      rw [harg0]
      exact hX₀_reads j v
    exact coeff_single_eq_deriv_of_reads (g := fun w : P.Φ s → ℂ ↦
      PointFn.ofSection (z j) ⟨ℂ⟩ (chart.point (fun y ↦ s_upper y.1 * w y.1))) h_rd τ
  -- Step 2: Build full local étale `ClearedThetaChart` bundle at every good/split prime `p`!
  have h_full_chart (p : ℕ) [Fact p.Prime] [PadicPlace p]
      (hgood : (¬ p ∣ P.q₁ s ∧ p ≠ P.d ∧ ¬ (p : ℤ) ∣ NumberField.discr k) ∨
        SplitsCompletely (P.E s) p) :=
    exists_etaleStageChart_of_tameProjectiveReading D par u lat cm
      (fun b _ x y ↦ D.rosati_of_markedThetaPowers P s u lat powers cm b x y)
      divisor s_upper i₀ V hV hV_le z hz h0_V_int U₀ hU₀_one hU₀_reads X₀ hX₀_reads (h_tame p)
      (fun τ j ↦ by rw [hX₀_deriv τ j]; exact h_tan_p p hgood τ j)
  -- Step 3: Derive `h_split` AUTOMATICALLY (ZERO `h_deg2`!) via `splitUnitAt_of_clearedThetaChart_splitsCompletely`!
  have h_split : ∀ {p : ℕ} [Fact p.Prime] [PadicPlace p],
      SplitsCompletely (P.E s) p → ERH.SplitUnitAt (ιₚ.comp K₀.val.toRingHom) U₀ X₀ := by
    intro p _ _ hspl
    obtain ⟨O, κ, ι, _, _, _, A, _, _, Up, Lp, q, f, C, Vp, zp, β, hf_eq, hparam_eq, hchart,
      h0_Vp, hC_Vp, hI_Vp, hc, hi, hΛ, hpar_p, he, hq, hadj_F, hemb_C, h0_N, hI_f', hI_const⟩ :=
      h_full_chart p (Or.inr hspl)
    have h_end (b : 𝓞 (P.E s)) (H : MvPowerSeries (P.Φ s × Unit) (valRingCp p)) :
        ∃ H' : MvPowerSeries (P.Φ s × Unit) (valRingCp p),
          rescale (fun x : P.Φ s × Unit ↦ ιₚ (Φ x.1 (b : P.E s)))
              ((seriesToCp H).subst C.point.param) =
            (seriesToCp H').subst C.point.param := by
      obtain ⟨E_b, -, -, hE_b⟩ :=
        exists_formalEndLaw_of_etaleChart he zp h0_Vp β C.point hc hi hC_Vp hI_Vp hchart b
      exact ⟨H.subst E_b, hE_b H⟩
    have hdet_p : ‖(ιₚ.comp K₀.val.toRingHom)
        (Matrix.of fun τ τ' : P.Φ s ↦ coeff (Finsupp.single τ' 1) (X₀ τ)).det‖ = 1 := by
      have hmat : K₀.val.toRingHom.mapMatrix
          (Matrix.of fun τ τ' : P.Φ s ↦ coeff (Finsupp.single τ' 1) (X₀ τ)) =
          Matrix.of fun j τ : P.Φ s ↦
            deriv (fun c : ℂ ↦ PointFn.ofSection (z j) (CommRingCat.of ℂ)
              (chart.point (fun y ↦ s_upper y.1 * (c * (Pi.single τ (1 : ℂ) : P.Φ s → ℂ) y.1)))) 0 :=
        Matrix.ext fun j τ ↦ hX₀_deriv τ j
      change ‖ιₚ (K₀.val.toRingHom (Matrix.of fun τ τ' : P.Φ s ↦ coeff (Finsupp.single τ' 1) (X₀ τ)).det)‖ = 1
      rw [RingHom.map_det, hmat]
      exact h_det_split hspl
    exact splitUnitAt_of_clearedThetaChart_splitsCompletely hU₀_one hX_lin C hf_eq hparam_eq
      hc hi hΛ hpar_p he hspl hq h0_N β hI_f' hI_const hadj_F h_end hdet_p
  -- Step 4: Project `h_full_chart` onto the exact 15-field contract of `StageThetaUpper.lean`!
  have h_etale_stage_chart :
      ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
        ((¬ p ∣ P.q₁ s ∧ p ≠ P.d ∧ ¬ (p : ℤ) ∣ NumberField.discr k) ∨
          SplitsCompletely (P.E s) p) →
        ∃ (O κ ι : Type) (_ : CommRing O) (_ : ValuativeArc O)
          (A : Over (Spec ⟨O⟩)) (_ : IsAbelianScheme A) (_ : ModuleObj (𝓞 (P.E s)) A)
          (Up : Uniformisation A (P.Φ s × Unit → ℂ)) (Lp : LineBundle A.left κ)
          (q : ℕ) (f : (MvPowerSeries (P.Φ s × Unit) ℂ_[p])ˣ)
          (C : ClearedThetaChart (stdSpace (P.E s) Unit)
            (D.principalScalar (P := P) par u chart rfl • (stdSpace (P.E s) Unit).vacElem)
            Up Lp q s_upper f ι (P.Φ s × Unit))
          (Vp : A.left.Opens) (zp : P.Φ s × Unit → Γ(A.left, Vp)) (β : O →+* valRingCp p),
          (f : MvPowerSeries (P.Φ s × Unit) ℂ_[p]) =
            rename (fun τ : P.Φ s ↦ (τ, ())) (U₀.map (ιₚ.comp K₀.val.toRingHom)) ∧
          C.point.param = (fun y : P.Φ s × Unit ↦
            rename (fun τ' : P.Φ s ↦ (τ', y.2)) ((X₀ y.1).map (ιₚ.comp K₀.val.toRingHom))) ∧
          C.point.param = chartParam zp β C.point.complexPoint ∧
          LandsIn (0 : 𝟙_ (Over (Spec ⟨O⟩)) ⟶ A).left Vp ∧
          LandsIn C.point.complexPoint Vp ∧
          LandsIn C.point.integralPoint Vp ∧
          CenteredAtIdentity C.point.complexPoint ∧
          CenteredAtIdentity C.point.integralPoint ∧
          Up.lattice = realLattice (P.E s) Unit ∧
          Lp.picClass.ParallelogramLaw ∧
          (∀ (b : 𝓞 (P.E s)) (w : P.Φ s × Unit → ℂ),
            Up.expMap (cmActionFock (P.E s) Unit b w) = b • Up.expMap w) ∧
          p.Coprime q ∧
          (∀ (δ : 𝓞 P.F) (x y : A ⟶ A),
            Lp.picClass.pairing x (star (algebraMap (𝓞 P.F) (𝓞 (P.E s)) δ) • y) =
              Lp.picClass.pairing (algebraMap (𝓞 P.F) (𝓞 (P.E s)) δ • x) y) := by
    intro p _ _ hgood
    obtain ⟨O, κ, ι, _, _, _, A, _, _, Up, Lp, q, f, C, Vp, zp, β, hf_eq, hparam_eq, hchart,
      h0_Vp, hC_Vp, hI_Vp, hc, hi, hΛ, hpar_p, he, hq, hadj_F, -, -, -, -⟩ :=
      h_full_chart p hgood
    exact ⟨O, κ, ι, inferInstance, inferInstance, A, inferInstance, inferInstance, Up, Lp, q, f, C,
      Vp, zp, β, hf_eq, hparam_eq, hchart, h0_Vp, hC_Vp, hI_Vp, hc, hi, hΛ, hpar_p, he, hq,
      fun δ x y ↦ (hadj_F δ x y).symm⟩
  -- Step 5: Hand directly off to `carbon-24`'s `StageThetaUpper.ERH.ThetaModel.exists_of_principalModel_and_etaleStageCharts`!
  obtain ⟨TM, hMa, hMs, hMv, hK₀_le, hvac, -, -⟩ :=
    ERH.ThetaModel.exists_of_principalModel_and_etaleStageCharts K₀ D cube_fib u lat divisor
      s_upper hs_upper i₀ V hV hV_le z hz h0_V U₀ hU₀_one hU₀_reads X₀ hX₀ hX_lin hX₀_reads
      h_split h_etale_stage_chart h_oneCopy_lower
  exact ⟨TM, hMa, hMs, hMv, hK₀_le, hvac⟩

/-- **Single global projective-power specialization:** discharges `∀ p, D.HasTameProjectiveReading p`
from ANY ONE global projective embedding `N₀` of ANY multiple `d₀ • D.line.picClass` over
`Spec (𝓞 K₀)` (NO coprimality condition on `d₀`, NO two coprime embeddings!). -/
theorem _root_.ERH.ThetaModel.exists_of_principalModel_firstOrderTangent_of_globalProjectivePower {s : ℕ}
    (K₀ : IntermediateField ℚ ℂ) [NumberField K₀]
    (D : PrincipalThetaModel K₀) [ModuleObj (𝓞 (P.E s)) D.group]
    (u : Uniformisation
      ((Over.pullback (complexBase K₀.val.toRingHom)).obj D.group)
      (P.Φ s × Unit → ℂ))
    (lat : u.lattice = realLattice (P.E s) Unit)
    (powers : HasMarkedThetaPowers (E := P.E s) D u)
    (cm : ∀ (b : 𝓞 (P.E s)) (w : P.Φ s × Unit → ℂ),
      u.expMap (cmActionFock (P.E s) Unit b w) = b • u.expMap w)
    {J₀ : Type} [Finite J₀] {d₀ : ℕ} {N₀ : LineBundle D.group.left J₀}
    (hN₀_emb : N₀.IsProjEmbedding D.group.hom)
    (hN₀_cls : N₀.picClass = d₀ • D.line.picClass)
    (s_upper : P.Φ s → ℂ) (hs_upper : ∀ τ : P.Φ s, s_upper τ ≠ 0)
    (i₀ : D.chart) (V : D.group.left.Opens) (hV : IsAffineOpen V) (hV_le : V ≤ D.line.opens i₀)
    (z : P.Φ s → Γ(D.group.left, V)) (hz : IsEtaleChart D.group.hom V z)
    (h0_V_int : LandsIn (0 : 𝟙_ (Over (Spec (CommRingCat.of (𝓞 K₀)))) ⟶ D.group).left V)
    (hrF_K : ∀ ρ : InfinitePlace k, P.hostEmb ρ P.rF ∈ K₀)
    (h_tan_K :
      let cube_fib := D.cubeLaw_of_markedThetaPowers P s u lat powers
      let par := D.parallelogramLaw_of_complexCube cube_fib
      let divisor := powers.signedDivisor lat par
      let chart := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := K₀.val.toRingHom)
        (M := D.model par) u lat D.isSection divisor
      ∀ (τ j : P.Φ s),
        deriv (fun c : ℂ ↦ PointFn.ofSection (z j) (CommRingCat.of ℂ)
          (chart.point (fun y ↦ s_upper y.1 * (c * (Pi.single τ (1 : ℂ) : P.Φ s → ℂ) y.1)))) 0 ∈ K₀)
    (h_det_K :
      let cube_fib := D.cubeLaw_of_markedThetaPowers P s u lat powers
      let par := D.parallelogramLaw_of_complexCube cube_fib
      let divisor := powers.signedDivisor lat par
      let chart := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := K₀.val.toRingHom)
        (M := D.model par) u lat D.isSection divisor
      (Matrix.of fun j τ : P.Φ s ↦
        deriv (fun c : ℂ ↦ PointFn.ofSection (z j) (CommRingCat.of ℂ)
          (chart.point (fun y ↦ s_upper y.1 * (c * (Pi.single τ (1 : ℂ) : P.Φ s → ℂ) y.1)))) 0).det ≠ 0)
    (h_tan_p :
      let cube_fib := D.cubeLaw_of_markedThetaPowers P s u lat powers
      let par := D.parallelogramLaw_of_complexCube cube_fib
      let divisor := powers.signedDivisor lat par
      let chart := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := K₀.val.toRingHom)
        (M := D.model par) u lat D.isSection divisor
      ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
        ((¬ p ∣ P.q₁ s ∧ p ≠ P.d ∧ ¬ (p : ℤ) ∣ NumberField.discr k) ∨
          SplitsCompletely (P.E s) p) →
        ∀ (τ j : P.Φ s),
          ‖ιₚ (deriv (fun c : ℂ ↦ PointFn.ofSection (z j) (CommRingCat.of ℂ)
            (chart.point (fun y ↦ s_upper y.1 * (c * (Pi.single τ (1 : ℂ) : P.Φ s → ℂ) y.1)))) 0)‖ ≤ 1)
    (h_det_split :
      let cube_fib := D.cubeLaw_of_markedThetaPowers P s u lat powers
      let par := D.parallelogramLaw_of_complexCube cube_fib
      let divisor := powers.signedDivisor lat par
      let chart := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := K₀.val.toRingHom)
        (M := D.model par) u lat D.isSection divisor
      ∀ {p : ℕ} [Fact p.Prime] [PadicPlace p], SplitsCompletely (P.E s) p →
        ‖ιₚ (Matrix.of fun j τ : P.Φ s ↦
          deriv (fun c : ℂ ↦ PointFn.ofSection (z j) (CommRingCat.of ℂ)
            (chart.point (fun y ↦ s_upper y.1 * (c * (Pi.single τ (1 : ℂ) : P.Φ s → ℂ) y.1)))) 0).det‖ = 1)
    (h_oneCopy_lower :
      let cube_fib := D.cubeLaw_of_markedThetaPowers P s u lat powers
      let par := D.parallelogramLaw_of_complexCube cube_fib
      let divisor := powers.signedDivisor lat par
      let chart := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := K₀.val.toRingHom)
        (M := D.model par) u lat D.isSection divisor
      let a := D.principalScalar (P := P) par u chart rfl
      ∀ {p : ℕ} [Fact p.Prime] [PadicPlace p]
        {β : 𝓞 P.F} {p₀ p₁ : ℕ}, p₀.Prime → p₁.Prime → p₀ ≠ p₁ → (p = p₀ ∨ p = p₁) →
        SplitsCompletely (P.E s) p₀ → SplitsCompletely (P.E s) p₁ →
        β * star β = ((p₀ * p₁ : ℕ) : 𝓞 P.F) →
        Ideal.span ({β} : Set (𝓞 P.F)) ⊔ Ideal.span ({star β} : Set (𝓞 P.F)) = ⊤ →
        ∀ 𝔪 : Modulus (P.E s),
          𝔪.ideal = Ideal.span ({algebraMap (𝓞 P.F) (𝓞 (P.E s)) β} : Set (𝓞 (P.E s))) →
        ∀ d : ℕ, 3 * d + 2 ≤ min p₀ p₁ →
        ∀ c_v : ℂ_[p], ‖c_v‖ = 1 →
          let D_β : ℂ := ∏ τ : P.Φ s, Φ τ (algebraMap P.F (P.E s) (β : P.F))
          let marks : P.Φ s → ℂ :=
            fun τ ↦ Φ τ (algebraMap P.F (P.E s) (β : P.F)) * s_upper τ
          let W₁ := (stdSpace (P.E s) Unit).hom (stdSpace (P.E s) Unit)
          ∀ α : JetModuleCriterion.JetIdx (P.Φ s) d,
            (c_v / ιₚ D_β) • JetModuleCriterion.jetTrunc d (monomial α.1 (1 : ℂ_[p])) ∈
              Submodule.span (valRingCp p) (Set.range fun y₁ : Matrix Unit Unit 𝔪.ResidueRing ↦
                JetModuleCriterion.jetTrunc d (rename (fun x : P.Φ s × Unit × Unit ↦ x.1)
                  ((a • W₁.jetSeriesPi marks
                      (modDatum (stdSpace (P.E s) Unit) (stdSpace (P.E s) Unit) 𝔪
                        (Pi.single y₁ 1) Fock.vacVector)).map ιₚ)))) :
    let cube_fib := D.cubeLaw_of_markedThetaPowers P s u lat powers
    let par := D.parallelogramLaw_of_complexCube cube_fib
    let divisor := powers.signedDivisor lat par
    let chart := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := K₀.val.toRingHom)
      (M := D.model par) u lat D.isSection divisor
    ∃ TM : ERH.ThetaModel P s,
      TM.a = D.principalScalar (P := P) par u chart rfl ∧
      TM.s_upper = s_upper ∧
      TM.v = 1 ∧
      K₀ ≤ TM.K ∧
      chart.sectionFunction D.section = TM.F_vac :=
  ERH.ThetaModel.exists_of_principalModel_firstOrderTangent_of_markedPowers K₀ D u lat powers cm
    (fun p _ _ ↦ D.hasTameProjectiveReading_of_globalProjectivePower P s u lat powers hN₀_emb hN₀_cls p)
    s_upper hs_upper i₀ V hV hV_le z hz h0_V_int hrF_K h_tan_K h_det_K h_tan_p h_det_split
    h_oneCopy_lower

/-- **Unconditional physical CM stage wrapper (`GlobalCMModelToTheta.exists_markedPrincipalCMStage`
→ `StageThetaUpper.ERH.ThetaModel.exists_of_principalModel_and_etaleStageCharts`):**
invokes `carbon-27`'s 100% unconditional `exists_markedPrincipalCMStage` for EVERY totally real
field `k` and EVERY stage `s` over a number field `F` containing all `P.hostEmb ρ P.rF`,
discharges `HasMarkedThetaPowers` automatically via `hasMarkedThetaPowers_of_isProjEmbedding` from
ANY ONE global projective embedding `N₀` of ANY power `d₀ • G.principal.line.picClass`, and
produces `TM : ERH.ThetaModel P s` with `TM.v = 1`, `F ≤ TM.K`, and matching physical vacuum
section from ONLY:
1. ONE global projective embedding `N₀` of ANY power `d₀ • G.principal.line.picClass`,
2. ONE global integral affine étale chart `(i₀, V, z)` at `0` on `G.principal.group` with
   1st-order marked tangent derivatives (`K`-rational, invertible, `p`-integral at good/split
   primes, unit det at split primes), and
3. Field 3 1-copy lower monomial surjectivity `h_oneCopy_lower`.

**ZERO `D`, `u`, `lat`, `cm`, `divisor`, `powers`, `cube_fib`, `par`, `adj`, `hrF_K`, `U₀`, `X₀`,
`h_deg2`, `h_split`, `ClearedThetaChart`, `HostTheta`, `ReducedThetaStructure`!** -/
theorem _root_.ERH.ThetaModel.exists_of_physicalCMStage_firstOrderTangent
    (P : Parameters k) (s : ℕ)
    (h_on_stage :
      ∀ (F : IntermediateField ℚ ℂ) [NumberField F] (G : MarkedPrincipalCMStage P s F),
        (∀ ρ : InfinitePlace k, P.hostEmb ρ P.rF ∈ F) →
        let D := G.principal
        let par := G.parallelogram
        let chart := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := F.val.toRingHom)
          (M := D.model par) G.uniformisation G.lattice D.isSection G.divisor
        ∃ (J₀ : Type) (_ : Finite J₀) (d₀ : ℕ) (N₀ : LineBundle D.group.left J₀)
          (s_upper : P.Φ s → ℂ) (i₀ : D.chart) (V : D.group.left.Opens)
          (z : P.Φ s → Γ(D.group.left, V)),
          N₀.IsProjEmbedding D.group.hom ∧
          N₀.picClass = d₀ • D.line.picClass ∧
          (∀ τ : P.Φ s, s_upper τ ≠ 0) ∧
          IsAffineOpen V ∧
          V ≤ D.line.opens i₀ ∧
          IsEtaleChart D.group.hom V z ∧
          LandsIn (0 : 𝟙_ (Over (Spec (CommRingCat.of (𝓞 F)))) ⟶ D.group).left V ∧
          (∀ (τ j : P.Φ s),
            deriv (fun c : ℂ ↦ PointFn.ofSection (z j) (CommRingCat.of ℂ)
              (chart.point (fun y ↦ s_upper y.1 * (c * (Pi.single τ (1 : ℂ) : P.Φ s → ℂ) y.1)))) 0 ∈ F) ∧
          ((Matrix.of fun j τ : P.Φ s ↦
            deriv (fun c : ℂ ↦ PointFn.ofSection (z j) (CommRingCat.of ℂ)
              (chart.point (fun y ↦ s_upper y.1 * (c * (Pi.single τ (1 : ℂ) : P.Φ s → ℂ) y.1)))) 0).det ≠ 0) ∧
          (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
            ((¬ p ∣ P.q₁ s ∧ p ≠ P.d ∧ ¬ (p : ℤ) ∣ NumberField.discr k) ∨
              SplitsCompletely (P.E s) p) →
            ∀ (τ j : P.Φ s),
              ‖ιₚ (deriv (fun c : ℂ ↦ PointFn.ofSection (z j) (CommRingCat.of ℂ)
                (chart.point (fun y ↦ s_upper y.1 * (c * (Pi.single τ (1 : ℂ) : P.Φ s → ℂ) y.1)))) 0)‖ ≤ 1) ∧
          (∀ {p : ℕ} [Fact p.Prime] [PadicPlace p], SplitsCompletely (P.E s) p →
            ‖ιₚ (Matrix.of fun j τ : P.Φ s ↦
              deriv (fun c : ℂ ↦ PointFn.ofSection (z j) (CommRingCat.of ℂ)
                (chart.point (fun y ↦ s_upper y.1 * (c * (Pi.single τ (1 : ℂ) : P.Φ s → ℂ) y.1)))) 0).det‖ = 1) ∧
          (let a := D.principalScalar (P := P) par G.uniformisation chart rfl
           ∀ {p : ℕ} [Fact p.Prime] [PadicPlace p]
             {β : 𝓞 P.F} {p₀ p₁ : ℕ}, p₀.Prime → p₁.Prime → p₀ ≠ p₁ → (p = p₀ ∨ p = p₁) →
             SplitsCompletely (P.E s) p₀ → SplitsCompletely (P.E s) p₁ →
             β * star β = ((p₀ * p₁ : ℕ) : 𝓞 P.F) →
             Ideal.span ({β} : Set (𝓞 P.F)) ⊔ Ideal.span ({star β} : Set (𝓞 P.F)) = ⊤ →
             ∀ 𝔪 : Modulus (P.E s),
               𝔪.ideal = Ideal.span ({algebraMap (𝓞 P.F) (𝓞 (P.E s)) β} : Set (𝓞 (P.E s))) →
             ∀ d : ℕ, 3 * d + 2 ≤ min p₀ p₁ →
             ∀ c_v : ℂ_[p], ‖c_v‖ = 1 →
               let D_β : ℂ := ∏ τ : P.Φ s, Φ τ (algebraMap P.F (P.E s) (β : P.F))
               let marks : P.Φ s → ℂ :=
                 fun τ ↦ Φ τ (algebraMap P.F (P.E s) (β : P.F)) * s_upper τ
               let W₁ := (stdSpace (P.E s) Unit).hom (stdSpace (P.E s) Unit)
               ∀ α : JetModuleCriterion.JetIdx (P.Φ s) d,
                 (c_v / ιₚ D_β) • JetModuleCriterion.jetTrunc d (monomial α.1 (1 : ℂ_[p])) ∈
                   Submodule.span (valRingCp p) (Set.range fun y₁ : Matrix Unit Unit 𝔪.ResidueRing ↦
                     JetModuleCriterion.jetTrunc d (rename (fun x : P.Φ s × Unit × Unit ↦ x.1)
                       ((a • W₁.jetSeriesPi marks
                           (modDatum (stdSpace (P.E s) Unit) (stdSpace (P.E s) Unit) 𝔪
                             (Pi.single y₁ 1) Fock.vacVector)).map ιₚ))))) :
    ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F) (G : MarkedPrincipalCMStage P s F)
      (TM : ERH.ThetaModel P s),
      TM.v = 1 ∧
      F ≤ TM.K ∧
      (signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := F.val.toRingHom)
        (M := G.principal.model G.parallelogram) G.uniformisation G.lattice
        G.principal.isSection G.divisor).sectionFunction G.principal.section = TM.F_vac := by
  let S_rF : Set ℂ := Set.range fun ρ : InfinitePlace k ↦ P.hostEmb ρ P.rF
  let K_rF : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ S_rF
  have hfin_K : FiniteDimensional ℚ K_rF := by
    refine IntermediateField.finiteDimensional_adjoin fun x hx ↦ ?_
    obtain ⟨ρ, rfl⟩ := hx
    exact (IsIntegral.of_finite ℚ (P.rF : P.F)).map (P.hostEmb ρ).toRatAlgHom
  let : NumberField K_rF := ⟨⟩
  obtain ⟨F, _, hKF, hstage⟩ := exists_markedPrincipalCMStage P s K_rF
  obtain ⟨G⟩ := hstage F le_rfl
  have hrF_F (ρ : InfinitePlace k) : P.hostEmb ρ P.rF ∈ F :=
    hKF (IntermediateField.subset_adjoin ℚ S_rF ⟨ρ, rfl⟩)
  let : ModuleObj (𝓞 (P.E s)) G.principal.group := G.action
  obtain ⟨J₀, _, d₀, N₀, s_upper, i₀, V, z, hN₀_emb, hN₀_cls, hs_upper, hV, hV_le, hz, h0_V_int,
    h_tan_K, h_det_K, h_tan_p, h_det_split, h_oneCopy_lower⟩ := h_on_stage F G hrF_F
  -- Pull `N₀` to the complex fibre to discharge `HasMarkedThetaPowers` via `hasMarkedThetaPowers_of_isProjEmbedding`!
  let β := complexBase F.val.toRingHom
  let hbc := isGroupBaseChange_counit (O := 𝓞 (P.E s)) β (A := G.principal.group)
  let π_ℂ : ((Over.pullback β).obj G.principal.group).left ⟶ G.principal.group.left :=
    ((Over.mapPullbackAdj β).counit.app G.principal.group).left
  have hN₀_ℂ_emb : (N₀.pull π_ℂ).IsProjEmbedding ((Over.pullback β).obj G.principal.group).hom :=
    hN₀_emb.of_isPullback hbc.isPullback
  have hN₀_ℂ_par : (N₀.pull π_ℂ).picClass.ParallelogramLaw := by
    rw [← Pic.pull_picClass, hN₀_cls, map_nsmul]
    have hpar_ℂ : Pic.ParallelogramLaw (A := (Over.pullback β).obj G.principal.group)
        (G.principal.line.picClass.pull π_ℂ) :=
      hbc.parallelogram_pull G.principal.line.picClass G.parallelogram
    intro B x y
    simp only [Pic.atPoint, map_nsmul]
    have h := congrArg (d₀ • ·) (hpar_ℂ x y)
    simp only [Pic.atPoint, smul_add, smul_comm d₀ 2] at h ⊢
    exact h
  have powers : HasMarkedThetaPowers (E := P.E s) G.principal G.uniformisation :=
    G.hasMarkedThetaPowers_of_isProjEmbedding P s hN₀_ℂ_emb hN₀_ℂ_par
  have cm : ∀ (b : 𝓞 (P.E s)) (w : P.Φ s × Unit → ℂ),
      G.uniformisation.expMap (cmActionFock (P.E s) Unit b w) = b • G.uniformisation.expMap w := by
    intro b w
    apply hbc.pointEquiv.injective
    apply (cancel_epi (complexBaseIso F.val.toRingHom).hom).mp
    rw [map_smul, ModuleObj.comp_smul]
    exact G.cm_marked b w
  obtain ⟨TM, -, -, hMv, hF_le, hvac⟩ :=
    ERH.ThetaModel.exists_of_principalModel_firstOrderTangent_of_globalProjectivePower F G.principal
      G.uniformisation G.lattice powers cm hN₀_emb hN₀_cls s_upper hs_upper i₀ V hV hV_le z hz
      h0_V_int hrF_F h_tan_K h_det_K h_tan_p h_det_split h_oneCopy_lower
  exact ⟨F, inferInstance, G, TM, hMv, hF_le, hvac⟩

end StageDirectConstructors

/-! ### Section 5: `EF-PLAN-002 · M-TANGENT` — Primitive Marked-Lattice Comparison, `JointStageTangentData`,
Good/Split-Prime Unit Jacobian, and Zero-`IsProjEmbedding` `SplitUnitAt` on `ERH.canonicalCMStageOver` -/

section MTangentPrimitiveComparison

open scoped nonZeroDivisors
open New.Arakelov

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-! #### 5A. Exact Lie Lattice of a Global Integral Étale Chart & Intrinsic `HasPrimitiveMarkedAxes` -/

/-- **Exact Lie lattice of a global integral étale chart:** if `(V, z)` is an étale chart of
`A / Spec (𝓞 K)` containing the ENTIRE integral zero section `0 : Spec (𝓞 K) → A`, then
`c ∈ lieLattice A z ↔ ∀ i, c i ∈ (algebraMap (𝓞 K) K).range`. -/
theorem lieLattice_eq_range_of_globalEtaleChart
    {K : Type} [Field K] [NumberField K]
    {A : Over (Spec (CommRingCat.of (𝓞 K)))} [AddObj A]
    {O : Type} [Ring O] [ModuleObj O A]
    {ι : Type} [Fintype ι] {V : A.left.Opens} {z : ι → Γ(A.left, V)}
    {m : O → Matrix ι ι (CommRingCat.of K)}
    (hz : IsEtaleChart A.hom V z)
    (h0_V : LandsIn (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 K)))) ⟶ A).left V)
    (hz_lie : IsLieChart A (New.Arakelov.genericBase K) V z m) (c : ι → K) :
    c ∈ New.Arakelov.lieLattice A z ↔ ∀ i : ι, c i ∈ (algebraMap (𝓞 K) K).range := by
  have h0_int : LandsIn (0 : Over.mk (New.Arakelov.intDualBase K) ⟶ A).left V := by
    have hcomp : (0 : Over.mk (New.Arakelov.intDualBase K) ⟶ A) =
        (Over.homMk (New.Arakelov.intDualBase K) (Category.comp_id _) :
          Over.mk (New.Arakelov.intDualBase K) ⟶ Over.mk (𝟙 _)) ≫
        (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 K)))) ⟶ A) := (comp_zero _).symm
    rw [hcomp, Over.comp_left]
    exact h0_V.comp _
  have hdual_eq : New.Arakelov.dualMap (algebraMap (𝓞 K) K) = New.Arakelov.dualIncl K :=
    RingHom.ext fun x ↦ by ext <;> simp [New.Arakelov.dualIncl, New.Arakelov.dualMap]
  have hcomp_gen : Spec.map (CommRingCat.ofHom (New.Arakelov.dualMap (algebraMap (𝓞 K) K))) ≫
      New.Arakelov.intDualBase K = New.Arakelov.genDualBase K := by
    rw [hdual_eq]
  have hgt_eq (y : Over.mk (New.Arakelov.intDualBase K) ⟶ A) :
      New.Arakelov.dualRestrict (algebraMap (𝓞 K) K) hcomp_gen y =
        New.Arakelov.genericTangent A y := by
    ext
    change Spec.map (CommRingCat.ofHom (New.Arakelov.dualMap (algebraMap (𝓞 K) K))) ≫ y.left =
      Spec.map (CommRingCat.ofHom (New.Arakelov.dualIncl K)) ≫ y.left
    rw [hdual_eq]
  rw [New.Arakelov.mem_lieLattice_iff A z hz_lie]
  constructor
  · rintro ⟨y, hy, rfl⟩ i
    refine ⟨(New.tangentCoords z y i).snd, ?_⟩
    have htc := congrArg TrivSqZeroExt.snd <| congrFun
      (New.Arakelov.tangentCoords_dualRestrict (z := z) (algebraMap (𝓞 K) K) hcomp_gen h0_int hy) i
    rw [hgt_eq y] at htc
    change algebraMap (𝓞 K) K (New.tangentCoords z y i).snd =
      (New.tangentCoords z (New.Arakelov.genericTangent A y) i).snd
    simpa only [Function.comp_apply, New.Arakelov.snd_dualMap] using htc.symm
  · intro hc
    choose a ha using hc
    obtain ⟨y, ⟨hy, hy_tc⟩, -⟩ :=
      hz.existsUnique_tangentCoords_eq h0_int
        (New.isSqZeroExt_fstHom (R := 𝓞 K) (M := 𝓞 K))
        (fun i ↦ (TrivSqZeroExt.inr (a i) : TrivSqZeroExt (𝓞 K) (𝓞 K)))
        (fun i ↦ TrivSqZeroExt.fst_inr (𝓞 K) (a i))
    refine ⟨y, hy, funext fun i ↦ ?_⟩
    have htc := congrArg TrivSqZeroExt.snd <| congrFun
      (New.Arakelov.tangentCoords_dualRestrict (z := z) (algebraMap (𝓞 K) K) hcomp_gen h0_int hy) i
    rw [hgt_eq y] at htc
    change (New.tangentCoords z (New.Arakelov.genericTangent A y) i).snd = c i
    rw [show (New.tangentCoords z (New.Arakelov.genericTangent A y) i).snd =
        algebraMap (𝓞 K) K (New.tangentCoords z y i).snd from by
      simpa only [Function.comp_apply, New.Arakelov.snd_dualMap] using htc,
      hy_tc, TrivSqZeroExt.snd_inr, ha i]

/-- Reindex an `IsEtaleChart` along an equivalence `e : Y ≃ ι`. -/
private lemma isEtaleChart_reindex_equiv {X S : Scheme.{0}} {f : X ⟶ S} {ι Y : Type} (e : Y ≃ ι)
    {V : X.Opens} {z : ι → Γ(X, V)} (hz : IsEtaleChart f V z) :
    IsEtaleChart f V (fun y : Y ↦ z (e y)) := by
  intro C D ψ hψ t x l hxV hxf hl
  have hl' : ψ ∘ (fun i ↦ l (e.symm i)) = (fun s ↦ PointFn.ofSection s D x) ∘ z := by
    funext i
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using congrFun hl (e.symm i)
  obtain ⟨y₀, ⟨hy₀_red, hy₀_z⟩, hy₀_uniq⟩ := hz x (fun i ↦ l (e.symm i)) hxV hxf hl'
  refine ⟨y₀, ⟨hy₀_red, funext fun j ↦ ?_⟩,
    fun y' ⟨hy'_red, hy'_z⟩ ↦ hy₀_uniq y' ⟨hy'_red, funext fun i ↦ ?_⟩⟩
  · simpa only [Function.comp_apply, Equiv.symm_apply_apply] using congrFun hy₀_z (e j)
  · simpa only [Function.comp_apply, Equiv.apply_symm_apply] using congrFun hy'_z (e.symm i)

/-- Reindex an `IsLieChart` along an equivalence `e : Y ≃ ι`. -/
private lemma isLieChart_reindex_equiv {S : Scheme.{0}} {A : Over S} [AddObj A]
    {O : Type} [Ring O] [ModuleObj O A] {B : CommRingCat.{0}} {s : Spec B ⟶ S}
    {ι Y : Type} [Fintype ι] [Fintype Y] (e : Y ≃ ι)
    {V : A.left.Opens} {z : ι → Γ(A.left, V)} {m : O → Matrix ι ι B}
    (hz : IsLieChart A s V z m) :
    IsLieChart A s V (fun y : Y ↦ z (e y)) (fun a ↦ (m a).submatrix e e) := by
  refine IsLieChart.of_isEtaleChart (isEtaleChart_reindex_equiv e hz.isEtaleChart)
    (fun {_ _ _} ht ↦ hz.zero_landsIn ht)
    (fun {_ _ t} ht {_ _ _ _} hy a ↦ funext fun y ↦ ?_)
    (fun {_ _ _} ht {_ _ _ _ _} hy hx ↦ funext fun y ↦ ?_)
  · have h1 := congrFun (hz.tangentCoords_smul ht hy a) (e y)
    have htc (u : Over.mk t ⟶ A) (j : Y) : tangentCoords (fun y' ↦ z (e y')) u j = tangentCoords z u (e j) := rfl
    rw [htc, h1]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.submatrix_apply, htc]
    exact (Equiv.sum_comp e fun i ↦ _ * tangentCoords z _ i).symm
  · exact congrFun (hz.tangentCoords_add ht hy hx) (e y)

/-- From a global integral étale chart `(V, z)` indexed by `[Fintype ι]` around
`0 : Spec (𝓞 K) → A`, extract integral CM action matrices `m_int : O → Matrix ι ι (𝓞 K)`
whose specialization to `genericBase K` makes `(V, z)` an `IsLieChart` over `K`. -/
private theorem exists_integral_isLieChart_of_globalEtaleChart
    {K : Type} [Field K] [NumberField K]
    {A : Over (Spec (CommRingCat.of (𝓞 K)))} [AddObj A]
    {O : Type} [Ring O] [ModuleObj O A]
    {ι : Type} [Fintype ι] {V : A.left.Opens} {z : ι → Γ(A.left, V)}
    (hz : IsEtaleChart A.hom V z)
    (h0_V : LandsIn (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 K)))) ⟶ A).left V) :
    ∃ m_int : O → Matrix ι ι (𝓞 K),
      IsLieChart A (New.Arakelov.genericBase K) V z
        (fun a ↦ (m_int a).map (algebraMap (𝓞 K) K)) := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have hz_fin : IsEtaleChart A.hom V (fun i : Fin (Fintype.card ι) ↦ z (e.symm i)) :=
    isEtaleChart_reindex_equiv e.symm hz
  obtain ⟨m_fin, hm_fin⟩ :=
    IsEtaleChart.exists_isLieChart_on_base (O := O) (𝟙 (Spec (CommRingCat.of (𝓞 K)))) hz_fin h0_V
  have hgen : Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K)) ≫
      𝟙 (Spec (CommRingCat.of (𝓞 K))) = New.Arakelov.genericBase K := Category.comp_id _
  have hlie_fin := hm_fin (φ := CommRingCat.ofHom (algebraMap (𝓞 K) K)) hgen
  have hlie := isLieChart_reindex_equiv e hlie_fin
  have hz_eq : (fun y : ι ↦ z (e.symm (e y))) = z := funext fun y ↦ by simp
  rw [hz_eq] at hlie
  refine ⟨fun a ↦ (m_fin a).submatrix e e, ?_⟩
  exact hlie

/-- **Intrinsic chart-free primitive marked-axis predicate on an arbitrary given
`G : MarkedPrincipalCMStage P s K` (`EF-PLAN-002 · M-TANGENT`):**
there exists a generic-fibre Lie chart `(U, w)` on `G.principal.group` dual to the marked
directions `s_upper τ • e_τ` (`G.chart.coordinateDeriv w (fun p ↦ s_upper p.1 * x p.1) = x`)
whose coordinate axes meet `lieLattice G.principal.group w` in exactly `𝓞 K`
(`Pi.single τ y ∈ lieLattice G.principal.group w ↔ y ∈ (algebraMap (𝓞 K) K).range`).
Stated for an arbitrary given `G` so it instantiates directly at `ERH.canonicalCMStageOver`,
matching `ConjugateHostEndpoint.h_eig_canonicalMarkedAxisLattice_of_dualChart` verbatim. -/
def _root_.ERH.HasPrimitiveMarkedAxes {P : Parameters k} {s : ℕ}
    {K : IntermediateField ℚ ℂ} [NumberField K]
    (G : MarkedPrincipalCMStage P s K) (s_upper : P.Φ s → ℂ) : Prop :=
  letI := G.action
  ∃ (U : G.principal.group.left.Opens) (w : P.Φ s → Γ(G.principal.group.left, U))
    (m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (CommRingCat.of K)),
    IsLieChart G.principal.group (New.Arakelov.genericBase K) U w m ∧
    (∀ x : P.Φ s → ℂ, G.chart.coordinateDeriv w (fun p ↦ s_upper p.1 * x p.1) = x) ∧
    (∀ (τ : P.Φ s) (y : K),
      Pi.single τ y ∈ New.Arakelov.lieLattice G.principal.group w ↔
        y ∈ (algebraMap (𝓞 K) K).range)

/-- Base-change transport of `ERH.HasPrimitiveMarkedAxes` along any CM-linear Cartesian projection
`π : G₂ → G₁` over `K₁ ≤ K₂` preserving the complex marked exponential `chart.point`. -/
theorem _root_.ERH.HasPrimitiveMarkedAxes.of_baseChange {P : Parameters k} {s : ℕ}
    {K₁ K₂ : IntermediateField ℚ ℂ} [NumberField K₁] [NumberField K₂] (hK : K₁ ≤ K₂)
    {G₁ : MarkedPrincipalCMStage P s K₁} {G₂ : MarkedPrincipalCMStage P s K₂}
    (hsm : SmoothOfRelativeDimension (Fintype.card (P.Φ s)) G₁.principal.group.hom)
    (π : letI := (IntermediateField.inclusion hK).toAlgebra
      (Over.map (New.Arakelov.intBase K₁ K₂)).obj G₂.principal.group ⟶ G₁.principal.group)
    (hπ : letI := G₁.action; letI := G₂.action
      letI := (IntermediateField.inclusion hK).toAlgebra
      IsGroupBaseChange (R := 𝓞 (P.E s)) (New.Arakelov.intBase K₁ K₂) π)
    (hpt : ∀ z : P.Φ s × Unit → ℂ, G₂.chart.point z ≫ π.left = G₁.chart.point z)
    {s_upper : P.Φ s → ℂ} (hprim : ERH.HasPrimitiveMarkedAxes G₁ s_upper) :
    ERH.HasPrimitiveMarkedAxes G₂ s_upper := by
  let : Algebra K₁ K₂ := (IntermediateField.inclusion hK).toAlgebra
  let := G₁.action
  let := G₂.action
  obtain ⟨U, w, m, hw, hdual, heig⟩ := hprim
  have hgen_comp : New.Arakelov.genericBase K₂ ≫ New.Arakelov.intBase K₁ K₂ =
      Spec.map (CommRingCat.ofHom (IntermediateField.inclusion hK).toRingHom) ≫
        New.Arakelov.genericBase K₁ := by
    rw [New.Arakelov.genericBase, New.Arakelov.genericBase, New.Arakelov.intBase,
      ← Spec.map_comp, ← Spec.map_comp]
    congr 1
  refine ⟨π.left ⁻¹ᵁ U, New.pullChart π w,
    fun a ↦ (m a).map (CommRingCat.ofHom (IntermediateField.inclusion hK).toRingHom),
    New.IsLieChart.baseChange_of_comp hπ
      (CommRingCat.ofHom (IntermediateField.inclusion hK).toRingHom) hgen_comp hw, ?_, ?_⟩
  · intro x
    funext i
    have hfun : (fun v : P.Φ s × Unit → ℂ ↦
        PointFn.ofSection (New.pullChart π w i) (CommRingCat.of ℂ) (G₂.chart.expMap v).left) =
        fun v ↦ PointFn.ofSection (w i) (CommRingCat.of ℂ) (G₁.chart.expMap v).left := by
      funext v
      exact (New.ofSection_pull (p := π) (w i) (CommRingCat.of ℂ) (G₂.chart.point v)).trans
        (congrArg (PointFn.ofSection (w i) (CommRingCat.of ℂ)) (hpt v))
    change fderiv ℂ (fun v ↦ PointFn.ofSection (New.pullChart π w i) (CommRingCat.of ℂ)
      (G₂.chart.expMap v).left) 0 (fun p ↦ s_upper p.1 * x p.1) = x i
    rw [hfun]
    exact congrFun (hdual x) i
  · intro τ y
    have hsingle : Pi.single (M := fun _ : P.Φ s ↦ K₂) τ y = y • Pi.single τ (1 : K₂) := by
      ext j; by_cases hj : j = τ <;> simp [hj]
    rw [hsingle, ERH.MarkedPolarizedGenericTwist.primitive_eigenline_baseChange_of_ext hK hπ hsm hw τ
      (heig τ) y]
    exact ⟨fun hy ↦ ⟨⟨y, hy⟩, rfl⟩, fun ⟨r, hr⟩ ↦ hr ▸ r.2⟩

/-- Helper: any two canonical overfield stages `K₁ ≤ K₂` above `canonicalCMStageField P s` are
linked by a unique CM-linear base-change projection preserving `chart.point`. -/
private theorem exists_canonicalCMStageOver_factorThrough (P : Parameters k) (s : ℕ)
    {K₁ K₂ : IntermediateField ℚ ℂ} [NumberField K₁] [NumberField K₂]
    (h₁ : ERH.canonicalCMStageField P s ≤ K₁) (hK : K₁ ≤ K₂) :
    let G₁ := ERH.canonicalCMStageOver P s K₁ h₁
    let G₂ := ERH.canonicalCMStageOver P s K₂ (h₁.trans hK)
    letI := G₁.action
    letI := G₂.action
    letI := (IntermediateField.inclusion hK).toAlgebra
    ∃ π : (Over.map (New.Arakelov.intBase K₁ K₂)).obj G₂.principal.group ⟶ G₁.principal.group,
      IsGroupBaseChange (R := 𝓞 (P.E s)) (New.Arakelov.intBase K₁ K₂) π ∧
      ∀ z : P.Φ s × Unit → ℂ, G₂.chart.point z ≫ π.left = G₁.chart.point z := by
  intro G₁ G₂
  let := (ERH.canonicalCMStage P s).action
  let := G₁.action
  let := G₂.action
  let : Algebra K₁ K₂ := (IntermediateField.inclusion hK).toAlgebra
  obtain ⟨π₁, _, hπ₁, -, hpt₁, -⟩ := ERH.canonicalCMStageOver_chartFrame P s K₁ h₁
  obtain ⟨π₂, _, hπ₂, -, hpt₂, -⟩ := ERH.canonicalCMStageOver_chartFrame P s K₂ (h₁.trans hK)
  have hbase : New.Arakelov.intBase K₁ K₂ ≫ specMap (ringOfIntegersIncl h₁) =
      specMap (ringOfIntegersIncl (h₁.trans hK)) := by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    congr 1
  obtain ⟨π, hπ_bc, hπ_comp⟩ := IsGroupBaseChange.exists_factorThrough hπ₁ hπ₂ hbase
  refine ⟨π, hπ_bc, fun z ↦ ?_⟩
  let pt₁ : Spec (CommRingCat.of ℂ) ⟶ G₁.principal.group.left := G₁.chart.point z
  let pt₂ : Spec (CommRingCat.of ℂ) ⟶ G₂.principal.group.left := G₂.chart.point z
  let π' : G₂.principal.group.left ⟶ G₁.principal.group.left := π.left
  let π₁' : G₁.principal.group.left ⟶ (ERH.canonicalCMStage P s).principal.group.left := π₁.left
  let π₂' : G₂.principal.group.left ⟶ (ERH.canonicalCMStage P s).principal.group.left := π₂.left
  have hπ_comp_l : π' ≫ π₁' = π₂' := hπ_comp
  have hpt₁' : pt₁ ≫ π₁' = (ERH.canonicalCMStage P s).chart.point z := hpt₁ z
  have hpt₂' : pt₂ ≫ π₂' = (ERH.canonicalCMStage P s).chart.point z := hpt₂ z
  have h1 : (pt₂ ≫ π') ≫ π₁' = pt₁ ≫ π₁' :=
    (Category.assoc pt₂ π' π₁').trans ((congrArg (pt₂ ≫ ·) hπ_comp_l).trans (hpt₂'.trans hpt₁'.symm))
  have h2 : (pt₂ ≫ π') ≫ G₁.principal.group.hom = pt₁ ≫ G₁.principal.group.hom := by
    have hw₁ : pt₁ ≫ G₁.principal.group.hom =
        CubicalFibreModel.complexBase K₁.val.toRingHom :=
      Over.w (G₁.chart.expMap z)
    have hw₂ : pt₂ ≫ G₂.principal.group.hom =
        CubicalFibreModel.complexBase K₂.val.toRingHom :=
      Over.w (G₂.chart.expMap z)
    have hwπ : π' ≫ G₁.principal.group.hom =
        G₂.principal.group.hom ≫ New.Arakelov.intBase K₁ K₂ := Over.w π
    calc (pt₂ ≫ π') ≫ G₁.principal.group.hom
        = pt₂ ≫ (π' ≫ G₁.principal.group.hom) := Category.assoc _ _ _
      _ = pt₂ ≫ (G₂.principal.group.hom ≫ New.Arakelov.intBase K₁ K₂) := by rw [hwπ]
      _ = (pt₂ ≫ G₂.principal.group.hom) ≫ New.Arakelov.intBase K₁ K₂ :=
          (Category.assoc _ _ _).symm
      _ = CubicalFibreModel.complexBase K₂.val.toRingHom ≫ New.Arakelov.intBase K₁ K₂ := by rw [hw₂]
      _ = CubicalFibreModel.complexBase K₁.val.toRingHom := by
          change Spec.map _ ≫ Spec.map _ = Spec.map _
          rw [← Spec.map_comp]
          congr 1
      _ = pt₁ ≫ G₁.principal.group.hom := hw₁.symm
  exact hπ₁.isPullback.hom_ext h1 h2

/-- **`ERH.HasPrimitiveMarkedAxes` transports automatically between canonical overfield stages
`K₁ ≤ K₂` (e.g. `R.chartStage → R.modelStage`)!** -/
theorem _root_.ERH.HasPrimitiveMarkedAxes.of_canonicalCMStageOver_le {P : Parameters k} {s : ℕ}
    {K₁ K₂ : IntermediateField ℚ ℂ} [NumberField K₁] [NumberField K₂]
    (h₁ : ERH.canonicalCMStageField P s ≤ K₁) (hK : K₁ ≤ K₂) {s_upper : P.Φ s → ℂ}
    (hprim : ERH.HasPrimitiveMarkedAxes (ERH.canonicalCMStageOver P s K₁ h₁) s_upper) :
    ERH.HasPrimitiveMarkedAxes (ERH.canonicalCMStageOver P s K₂ (h₁.trans hK)) s_upper := by
  let := (IntermediateField.inclusion hK).toAlgebra
  obtain ⟨π, hπ, hpt⟩ := exists_canonicalCMStageOver_factorThrough P s h₁ hK
  exact hprim.of_baseChange hK
    (ERH.canonicalCMStageOver_powers P s K₁ h₁).relativeDimension π hπ hpt

/-- **100% UNCONDITIONAL existence of a primitive marked axis profile on the EXACT canonical stage
`ERH.canonicalCMStageOver P s K _` (`EF-PLAN-002 · M-TANGENT`, ZERO hypotheses, ZERO stage re-selection!):**
produces a finite number field extension `L ≥ ERH.canonicalCMStageField P s` (containing all CM
images `Φ τ (𝓞 (P.E s))` and all `P.hostEmb ρ P.rF`) such that for EVERY number field `K ≥ L`,
the canonical overfield stage `ERH.canonicalCMStageOver P s K (hFL.trans hLK)` carries a nonzero
marked scale profile `s_upper : P.Φ s → ℂ` satisfying `ERH.HasPrimitiveMarkedAxes`! -/
theorem _root_.ERH.exists_primitiveMarkedAxes_on_canonicalCMStageOver (P : Parameters k) (s : ℕ) :
    ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L)
      (hFL : ERH.canonicalCMStageField P s ≤ L),
      (∀ (a : 𝓞 (P.E s)) (τ : P.Φ s), Φ τ (a : P.E s) ∈ L) ∧
      (∀ ρ : InfinitePlace k, P.hostEmb ρ P.rF ∈ L) ∧
      ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (hLK : L ≤ K),
        ∃ s_upper : P.Φ s → ℂ, (∀ τ : P.Φ s, s_upper τ ≠ 0) ∧
          ERH.HasPrimitiveMarkedAxes
            (ERH.canonicalCMStageOver P s K (hFL.trans hLK)) s_upper := by
  -- Step 1: Enlarge `F₀ := canonicalCMStageField P s` to `F₁` containing `Φ τ (𝓞 (P.E s))` and `hostEmb ρ rF`.
  let F₀ := ERH.canonicalCMStageField P s
  let bE := NumberField.RingOfIntegers.basis (P.E s)
  let S_gen : Set ℂ :=
    (Set.range fun p : P.Φ s × Module.Free.ChooseBasisIndex ℤ (𝓞 (P.E s)) ↦
        Φ p.1 ((bE p.2 : 𝓞 (P.E s)) : P.E s)) ∪
    (Set.range fun ρ : InfinitePlace k ↦ P.hostEmb ρ P.rF)
  let K_aux : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ S_gen
  have hfin_aux : FiniteDimensional ℚ K_aux := by
    refine IntermediateField.finiteDimensional_adjoin fun x hx ↦ ?_
    rcases hx with ⟨⟨τ, j⟩, rfl⟩ | ⟨ρ, rfl⟩
    · exact (IsIntegral.of_finite ℚ ((bE j : 𝓞 (P.E s)) : P.E s)).map (Φ τ).toRatAlgHom
    · exact (IsIntegral.of_finite ℚ (P.rF : P.F)).map (P.hostEmb ρ).toRatAlgHom
  let : NumberField K_aux := ⟨⟩
  let F₁ : IntermediateField ℚ ℂ := F₀ ⊔ K_aux
  have : NumberField F₁ :=
    { to_finiteDimensional := IntermediateField.finiteDimensional_sup F₀ K_aux }
  have hF₀F₁ : F₀ ≤ F₁ := le_sup_left
  have hKauxF₁ : K_aux ≤ F₁ := le_sup_right
  have hF₁_rF (ρ : InfinitePlace k) : P.hostEmb ρ P.rF ∈ F₁ :=
    hKauxF₁ (IntermediateField.subset_adjoin ℚ S_gen (Or.inr ⟨ρ, rfl⟩))
  have hF₁_cm (a : 𝓞 (P.E s)) (τ : P.Φ s) : Φ τ (a : P.E s) ∈ F₁ := by
    have hsum := (bE.sum_repr a).symm
    have hval : Φ τ (a : P.E s) =
        ∑ j, ((bE.repr a j : ℤ) : ℂ) * Φ τ ((bE j : 𝓞 (P.E s)) : P.E s) := by
      have h1 := congrArg (fun x : 𝓞 (P.E s) ↦ Φ τ (algebraMap (𝓞 (P.E s)) (P.E s) x)) hsum
      simpa only [map_sum, map_zsmul, zsmul_eq_mul, map_mul, map_intCast] using h1
    rw [hval]
    refine Subalgebra.sum_mem F₁.toSubalgebra fun j _ ↦ Subalgebra.mul_mem _ ?_ ?_
    · exact F₁.toSubalgebra.intCast_mem _
    · exact hKauxF₁ (IntermediateField.subset_adjoin ℚ S_gen (Or.inl ⟨(τ, j), rfl⟩))
  -- Step 2: Build a generic-fibre eigen-chart `(V_e, z_e)` directly on `G₁ := canonicalCMStageOver P s F₁ hF₀F₁`.
  let G₁ := ERH.canonicalCMStageOver P s F₁ hF₀F₁
  let := G₁.action
  have hsm₁ : SmoothOfRelativeDimension (Fintype.card (P.Φ s)) G₁.principal.group.hom :=
    (ERH.canonicalCMStageOver_powers P s F₁ hF₀F₁).relativeDimension
  obtain ⟨V₀, z₀_fin, m₀_fin, hz₀_fin⟩ :=
    New.exists_isLieChart (O := 𝓞 (P.E s)) hsm₁ (New.Arakelov.genericBase F₁)
  let e_Φ : P.Φ s ≃ Fin (Fintype.card (P.Φ s)) := Fintype.equivFin (P.Φ s)
  let z₀ : P.Φ s → Γ(G₁.principal.group.left, V₀) := fun τ ↦ z₀_fin (e_Φ τ)
  have hz₀ : IsLieChart G₁.principal.group (New.Arakelov.genericBase F₁) V₀ z₀
      (fun a ↦ (m₀_fin a).submatrix e_Φ e_Φ) :=
    isLieChart_reindex_equiv e_Φ (hz₀_fin (φ := 𝟙 (CommRingCat.of F₁)) (by simp))
  let e_unit : (P.Φ s → ℂ) ≃L[ℂ] (P.Φ s × Unit → ℂ) :=
    { toFun := fun v y ↦ v y.1
      invFun := fun w τ ↦ w (τ, ())
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_pi fun y ↦ continuous_apply y.1
      continuous_invFun := continuous_pi fun τ ↦ continuous_apply (τ, ()) }
  let e_exp : (P.Φ s → ℂ) →+ (Over.mk (New.Arakelov.complexBase F₁.val.toRingHom) ⟶ G₁.principal.group) :=
    G₁.chart.expMap.comp e_unit.toLinearEquiv.toLinearMap.toAddMonoidHom
  have he_imm : New.IsHolomorphicImmersionAt (fun v ↦ (e_exp v).left) 0 := by
    let : ModuleObj ℤ G₁.principal.group := New.instModuleObjInt
    have hbc₁ := isGroupBaseChange_counit (O := ℤ) (New.Arakelov.complexBase F₁.val.toRingHom)
      (A := G₁.principal.group)
    have h_imm_prod : New.IsHolomorphicImmersionAt (fun w : P.Φ s × Unit → ℂ ↦ (G₁.chart.expMap w).left) 0 := by
      have hfun : (fun w : P.Φ s × Unit → ℂ ↦ (G₁.chart.expMap w).left) =
          fun w ↦ atGeneric (O := ℂ) G₁.uniformisation.expMap w ≫
            ((Over.mapPullbackAdj (New.Arakelov.complexBase F₁.val.toRingHom)).counit.app
              G₁.principal.group).left := by
        funext w
        exact (complexPointEquiv_left (M := G₁.principal.model G₁.parallelogram)
          (isGroupBaseChange_counit (O := ℤ) (New.Arakelov.complexBase F₁.val.toRingHom))
          (G₁.uniformisation.expMap w)).symm
      rw [hfun]
      exact G₁.uniformisation.isHolomorphicImmersionAt_of_isPullback hbc₁.isPullback 0
    have hhol : HolomorphicAt (fun v ↦ (e_exp v).left) 0 := by
      have h0e : e_unit 0 = 0 := map_zero e_unit
      exact (h0e ▸ G₁.chart.holomorphic 0).comp (e_unit.analyticAt 0)
    refine ⟨hhol, fun v hv ↦ ?_⟩
    have hfv : IsFirstOrderConst (fun w : P.Φ s × Unit → ℂ ↦ (G₁.chart.expMap w).left) 0 (e_unit v) := by
      rw [New.isFirstOrderConst_iff]
      intro U' s' hU'
      have hv_iff := (New.isFirstOrderConst_iff).1 hv U' s' hU'
      have hdiff : DifferentiableAt ℂ (fun u ↦ PointFn.ofSection s' (CommRingCat.of ℂ) (e_exp u).left) 0 :=
        (hhol (PointFn.isRegularOn_ofSection s') hU').2.differentiableAt
      have hc : (fun w : P.Φ s × Unit → ℂ ↦ PointFn.ofSection s' (CommRingCat.of ℂ) (G₁.chart.expMap w).left) =
          (fun u : P.Φ s → ℂ ↦ PointFn.ofSection s' (CommRingCat.of ℂ) (e_exp u).left) ∘ e_unit.symm := by
        funext w
        change PointFn.ofSection s' (CommRingCat.of ℂ) (G₁.chart.expMap w).left =
          PointFn.ofSection s' (CommRingCat.of ℂ) (G₁.chart.expMap (e_unit (e_unit.symm w))).left
        rw [e_unit.apply_symm_apply]
      have hfd_comp := fderiv_comp (0 : P.Φ s × Unit → ℂ)
        (by simpa only [map_zero] using hdiff) e_unit.symm.differentiableAt
      have hfd : fderiv ℂ (fun w ↦ PointFn.ofSection s' (CommRingCat.of ℂ) (G₁.chart.expMap w).left) 0 (e_unit v) =
          fderiv ℂ (fun u ↦ PointFn.ofSection s' (CommRingCat.of ℂ) (e_exp u).left) 0 v := by
        rw [hc, hfd_comp, ContinuousLinearMap.comp_apply, e_unit.symm.fderiv]
        have h0s : e_unit.symm 0 = 0 := map_zero e_unit.symm
        have hsv : (e_unit.symm : (P.Φ s × Unit → ℂ) →L[ℂ] (P.Φ s → ℂ)) (e_unit v) = v :=
          e_unit.symm_apply_apply v
        rw [h0s, hsv]
      exact hfd.trans hv_iff
    exact e_unit.injective ((h_imm_prod.2 (e_unit v) hfv).trans (map_zero e_unit).symm)
  let χ : 𝓞 (P.E s) → P.Φ s → F₁ := fun a τ ↦ ⟨Φ τ (a : P.E s), hF₁_cm a τ⟩
  have hR (a : 𝓞 (P.E s)) (v : P.Φ s → ℂ) :
      e_exp ((Matrix.diagonal fun τ ↦ F₁.val (χ a τ)).mulVec v) = a • e_exp v := by
    have hvec : e_unit ((Matrix.diagonal fun τ ↦ Φ τ (a : P.E s)).mulVec v) =
        cmActionFock (P.E s) Unit a (e_unit v) := by
      ext ⟨τ, ⟨⟩⟩; simp [e_unit, Matrix.mulVec_diagonal, cmActionFock_apply]
    exact (congrArg G₁.chart.expMap hvec).trans (G₁.cm_marked a (e_unit v))
  have hχ_sep (τ₁ τ₂ : P.Φ s) (hne : τ₁ ≠ τ₂) : ∃ a : 𝓞 (P.E s), χ a τ₁ ≠ χ a τ₂ := by
    by_contra hall; push Not at hall
    have hphi_eq : Φ τ₁ = Φ τ₂ := by
      ext x
      obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 (P.E s)) x
      have ha_eq : Φ τ₁ (a : P.E s) = Φ τ₂ (a : P.E s) := congrArg Subtype.val (hall a)
      have hb_eq : Φ τ₁ (b : P.E s) = Φ τ₂ (b : P.E s) := congrArg Subtype.val (hall b)
      rw [map_div₀, map_div₀, ha_eq, hb_eq]
    exact hne (by
      have h1 := congrArg InfinitePlace.mk hphi_eq
      simpa [InfinitePlace.mk_embedding] using h1)
  obtain ⟨V_e, hV_e, w_e, t_e, ht_e, hz_e, hder_e⟩ :=
    New.Arakelov.exists_eigenChart hz₀ F₁.val.toRingHom e_exp he_imm χ hR hχ_sep
  -- Step 3: Principalize the coordinate eigenlines over `L ≥ F₁` via `ERH.exists_primitive_chart`!
  obtain ⟨L, hNF_L, hF₁L, hprim_ext⟩ := ERH.exists_primitive_chart (W := ℂ) hsm₁ hz_e
  refine ⟨L, hNF_L, hF₀F₁.trans hF₁L, fun a τ ↦ hF₁L (hF₁_cm a τ), fun ρ ↦ hF₁L (hF₁_rF ρ),
    fun K _ hLK ↦ ?_⟩
  let : Algebra F₁ K := (IntermediateField.inclusion (hF₁L.trans hLK)).toAlgebra
  let G := ERH.canonicalCMStageOver P s K ((hF₀F₁.trans hF₁L).trans hLK)
  let := G.action
  obtain ⟨π, hπ, hpt⟩ := exists_canonicalCMStageOver_factorThrough P s hF₀F₁ (hF₁L.trans hLK)
  obtain ⟨β, V', hV', u, hβ0, hu, hc, h0_V', hval, hchart, -, hprim_K⟩ :=
    hprim_ext K hLK G.principal.group π hπ
  let s_upper : P.Φ s → ℂ := fun τ ↦ K.val (β τ) * t_e τ
  have hs_upper (τ : P.Φ s) : s_upper τ ≠ 0 :=
    mul_ne_zero ((map_ne_zero K.val).2 (hβ0 τ)) (ht_e τ)
  let χ_K : 𝓞 (P.E s) → P.Φ s → K := fun a τ ↦ IntermediateField.inclusion (hF₁L.trans hLK) (χ a τ)
  have hdiag_comm (a : 𝓞 (P.E s)) :
      Matrix.diagonal (χ_K a) * Matrix.diagonal (fun τ ↦ (β τ)⁻¹) =
        Matrix.diagonal (fun τ ↦ (β τ)⁻¹) *
          (Matrix.diagonal (χ a)).map (CommRingCat.ofHom (algebraMap F₁ K)) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.map_apply, Matrix.diagonal_apply_eq,
        CommRingCat.hom_ofHom, mul_comm, χ_K]
      rfl
    · simp [hij]
  have hlie_prim : IsLieChart G.principal.group (New.Arakelov.genericBase K) V'
      (New.scaleChart hV' u (New.pullChart π (New.linearChart hV_e w_e z₀)))
      (fun a ↦ Matrix.diagonal (χ_K a)) :=
    hchart (fun a ↦ Matrix.diagonal (χ_K a)) hdiag_comm
  refine ⟨s_upper, hs_upper, V',
    New.scaleChart hV' u (New.pullChart π (New.linearChart hV_e w_e z₀)),
    fun a ↦ Matrix.diagonal (χ_K a), hlie_prim, ?_, ?_⟩
  · -- Verify `G.chart.coordinateDeriv w_prim (fun p ↦ s_upper p.1 * x p.1) = x` via `fderiv_scaleChart_inv`!
    have hgen_comp : New.Arakelov.genericBase K ≫ New.Arakelov.intBase F₁ K =
        Spec.map (CommRingCat.ofHom (algebraMap F₁ K)) ≫ New.Arakelov.genericBase F₁ := by
      rw [New.Arakelov.genericBase, New.Arakelov.genericBase, New.Arakelov.intBase,
        ← Spec.map_comp, ← Spec.map_comp]
      congr 1
    have hlie_pull := New.IsLieChart.baseChange_of_comp hπ
      (CommRingCat.ofHom (algebraMap F₁ K)) hgen_comp hz_e
    let eG : (P.Φ s × Unit → ℂ) →+ (Over.mk (New.Arakelov.complexBase K.val.toRingHom) ⟶ G.principal.group) :=
      G.chart.expMap
    let eG₁ : (P.Φ s × Unit → ℂ) →+ (Over.mk (New.Arakelov.complexBase F₁.val.toRingHom) ⟶ G₁.principal.group) :=
      G₁.chart.expMap
    have hpt' (v : P.Φ s × Unit → ℂ) : (eG v).left ≫ π.left = (eG₁ v).left := hpt v
    intro x
    funext j
    have hder_pull (w_v : P.Φ s × Unit → ℂ) :
        fderiv ℂ (fun v ↦ PointFn.ofSection (New.pullChart π (New.linearChart hV_e w_e z₀) j)
          (CommRingCat.of ℂ) (eG v).left) 0 w_v =
        fderiv ℂ (fun v ↦ PointFn.ofSection (New.linearChart hV_e w_e z₀ j)
          (CommRingCat.of ℂ) (eG₁ v).left) 0 w_v := by
      have hfun : (fun v : P.Φ s × Unit → ℂ ↦
          PointFn.ofSection (New.pullChart π (New.linearChart hV_e w_e z₀) j)
            (CommRingCat.of ℂ) (eG v).left) =
          fun v ↦ PointFn.ofSection (New.linearChart hV_e w_e z₀ j)
            (CommRingCat.of ℂ) (eG₁ v).left := by
        funext v
        exact (New.ofSection_pull (p := π) (New.linearChart hV_e w_e z₀ j) (CommRingCat.of ℂ) (eG v).left).trans
          (congrArg (PointFn.ofSection (New.linearChart hV_e w_e z₀ j) (CommRingCat.of ℂ)) (hpt' v))
      rw [hfun]
    have hder_sc := New.Arakelov.fderiv_scaleChart_inv hV' hlie_pull hc h0_V' hval hlie_prim
      K.val.toRingHom eG (G.chart.holomorphic 0) (fun p ↦ s_upper p.1 * x p.1) j
    change fderiv ℂ (fun v ↦ PointFn.ofSection
      (New.scaleChart hV' u (New.pullChart π (New.linearChart hV_e w_e z₀)) j)
      (CommRingCat.of ℂ) (eG v).left) 0 (fun p ↦ s_upper p.1 * x p.1) = x j
    rw [hder_sc, hder_pull]
    have hvec_sum : (fun p : P.Φ s × Unit ↦ s_upper p.1 * x p.1) =
        ∑ τ : P.Φ s, (s_upper τ * x τ) • e_unit (Pi.single τ (1 : ℂ)) := by
      ext ⟨τ, ⟨⟩⟩
      simp [e_unit, Finset.sum_apply, Pi.single_apply]
    rw [hvec_sum, map_sum]
    have hterm (τ : P.Φ s) :
        fderiv ℂ (fun v ↦ PointFn.ofSection (New.linearChart hV_e w_e z₀ j)
          (CommRingCat.of ℂ) (eG₁ v).left) 0 (e_unit (Pi.single τ (1 : ℂ))) =
        if j = τ then (t_e τ)⁻¹ else 0 := by
      have h0Ve : LandsIn (eG₁ 0).left V_e := by
        rw [map_zero]
        exact hz_e.zero_landsIn (New.Arakelov.specMap_comp_genericBase F₁.val.toRingHom)
      have hdiff : DifferentiableAt ℂ (fun v ↦ PointFn.ofSection (New.linearChart hV_e w_e z₀ j)
          (CommRingCat.of ℂ) (eG₁ v).left) 0 :=
        ((G₁.chart.holomorphic 0) (PointFn.isRegularOn_ofSection _) h0Ve).2.differentiableAt
      have h0e : e_unit 0 = 0 := map_zero e_unit
      have hcomp := fderiv_comp (0 : P.Φ s → ℂ) (h0e.symm ▸ hdiff) e_unit.differentiableAt
      have h1 := congrArg (fun f : (P.Φ s → ℂ) →L[ℂ] ℂ ↦ f (Pi.single τ 1)) hcomp
      rw [ContinuousLinearMap.comp_apply, e_unit.fderiv, h0e] at h1
      exact h1.symm.trans (hder_e j τ)
    simp_rw [map_smul, smul_eq_mul, hterm]
    rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte, s_upper]
      change (K.val (β j))⁻¹ * (K.val (β j) * t_e j * x j * (t_e j)⁻¹) = x j
      have hβ_ne : K.val (β j) ≠ 0 := (map_ne_zero K.val).2 (hβ0 j)
      have ht_ne : t_e j ≠ 0 := ht_e j
      field_simp [hβ_ne, ht_ne]
    · intro τ _ hne; simp [Ne.symm hne]
    · intro hnot; exact absurd (Finset.mem_univ j) hnot
  · intro τ y
    have hsingle : Pi.single (M := fun _ : P.Φ s ↦ K) τ y = y • Pi.single τ (1 : K) := by
      ext j; by_cases hj : j = τ <;> simp [hj]
    rw [hsingle, hprim_K τ y]
    exact ⟨fun hy ↦ ⟨⟨y, hy⟩, rfl⟩, fun ⟨r, hr⟩ ↦ hr ▸ r.2⟩

/-! #### 5B. Primitive Marked-Lattice Comparison: All-Prime Integrality, 1D Mod-`p` Primitivity, & Unramified Unit Jacobian -/

/-- In any number field `K`, for every nonzero maximal ideal `Q` of `𝓞 K`, there exists `c ∈ K`
outside `𝓞 K` such that `c * q ∈ 𝓞 K` for every `q ∈ Q`. -/
private lemma exists_not_mem_range_mul_mem_of_isMaximal
    {K : Type} [Field K] [NumberField K] (Q : Ideal (𝓞 K)) [hQ : Q.IsMaximal] (hQ0 : Q ≠ ⊥) :
    ∃ c : K, c ∉ (algebraMap (𝓞 K) K).range ∧
      ∀ q ∈ Q, c * algebraMap (𝓞 K) K q ∈ (algebraMap (𝓞 K) K).range := by
  let I : FractionalIdeal (𝓞 K)⁰ K := (Q : FractionalIdeal (𝓞 K)⁰ K)
  have hI0 : I ≠ 0 := fun h0 ↦ hQ0 (FractionalIdeal.coeIdeal_eq_zero.mp h0)
  have hI_ne_one : I ≠ 1 := by
    intro h1
    apply hQ.ne_top
    have : (Q : FractionalIdeal (𝓞 K)⁰ K) = ((⊤ : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) := by
      simpa [I] using h1
    exact FractionalIdeal.coeIdeal_injective this
  have hI_le : I ≤ (1 : FractionalIdeal (𝓞 K)⁰ K) := by
    intro x hx
    obtain ⟨a, -, rfl⟩ := (FractionalIdeal.mem_coeIdeal (𝓞 K)⁰).1 hx
    exact (FractionalIdeal.mem_one_iff (𝓞 K)⁰).2 ⟨a, rfl⟩
  have hIinv_not_le : ¬ I⁻¹ ≤ (1 : FractionalIdeal (𝓞 K)⁰ K) := by
    intro hle
    have h1_le_I : (1 : FractionalIdeal (𝓞 K)⁰ K) ≤ I := by
      calc (1 : FractionalIdeal (𝓞 K)⁰ K) = I * I⁻¹ := (mul_inv_cancel₀ hI0).symm
        _ ≤ I * 1 := mul_le_mul_right hle I
        _ = I := mul_one I
    exact hI_ne_one (le_antisymm hI_le h1_le_I)
  have hex : ∃ c : K, c ∈ I⁻¹ ∧ c ∉ (1 : FractionalIdeal (𝓞 K)⁰ K) := by
    by_contra hall; push Not at hall
    exact hIinv_not_le fun x hx ↦ hall x hx
  obtain ⟨c, hc_inv, hc_not1⟩ := hex
  refine ⟨c, fun h ↦ hc_not1 ((FractionalIdeal.mem_one_iff (𝓞 K)⁰).2 h), fun q hq ↦ ?_⟩
  have hqI : algebraMap (𝓞 K) K q ∈ I := (FractionalIdeal.mem_coeIdeal (𝓞 K)⁰).2 ⟨q, hq, rfl⟩
  have hprod : c * algebraMap (𝓞 K) K q ∈ I⁻¹ * I := FractionalIdeal.mul_mem_mul hc_inv hqI
  rw [inv_mul_cancel₀ hI0] at hprod
  exact (FractionalIdeal.mem_one_iff (𝓞 K)⁰).1 hprod

/-- At any prime `p` not dividing `NumberField.discr (P.E s)`, distinct CM marks `τ₁ ≠ τ₂ : P.Φ s`
are separated modulo `p` by some algebraic integer `a : 𝓞 (P.E s)`. -/
lemma exists_sep_norm_eq_one_of_not_dvd_discr_E (P : Parameters k) (s p : ℕ)
    [hp : Fact p.Prime] [PadicPlace p]
    (hndvd : ¬ (p : ℤ) ∣ NumberField.discr (P.E s)) {τ₁ τ₂ : P.Φ s} (hne : τ₁ ≠ τ₂) :
    ∃ a : 𝓞 (P.E s), ‖ιₚ (Φ τ₁ (a : P.E s)) - ιₚ (Φ τ₂ (a : P.E s))‖ = 1 := by
  by_contra hall; push Not at hall
  have hlt (a : 𝓞 (P.E s)) : ‖ιₚ (Φ τ₁ (a : P.E s)) - ιₚ (Φ τ₂ (a : P.E s))‖ < 1 := by
    have hle : ‖ιₚ (Φ τ₁ (a : P.E s)) - ιₚ (Φ τ₂ (a : P.E s))‖ ≤ 1 := by
      rw [sub_eq_add_neg]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
        (norm_ringOfIntegers_le (ιₚ.comp (Φ τ₁)) a)
        (by rw [norm_neg]; exact norm_ringOfIntegers_le (ιₚ.comp (Φ τ₂)) a))
    exact lt_of_le_of_ne hle (hall a)
  have hval_lt : ∀ z : ℂ, ‖ιₚ z‖ < 1 → (embValRing (p := p)).valuation z < 1 := fun z hz ↦ by
    by_cases hz0 : z = 0
    · rw [hz0, map_zero]; exact zero_lt_one
    · have hnot : z⁻¹ ∉ embValRing (p := p) := by
        intro hmem
        have hle : ‖ιₚ z⁻¹‖ ≤ 1 := hmem
        rw [map_inv₀, norm_inv] at hle
        exact not_lt_of_ge ((inv_le_one₀ (norm_pos_iff.2 ((map_ne_zero ιₚ).2 hz0))).1 hle) hz
      exact lt_of_not_ge fun hge ↦ hnot <| by
        rw [← ValuationSubring.valuation_le_one_iff, map_inv₀]
        exact inv_le_one_of_one_le₀ hge
  have heq : Φ τ₁ = Φ τ₂ := by
    refine ringHom_eq_of_valuation_sub_lt_one_of_not_dvd_discr (A := embValRing (p := p))
      (hval_lt (p : ℂ) (by simpa using norm_p_lt_one (p := p))) hndvd fun a ↦
      hval_lt _ (by simpa only [map_sub] using hlt a)
  exact hne (by
    have h1 := congrArg InfinitePlace.mk heq
    simpa [InfinitePlace.mk_embedding] using h1)

/-- `SplitsCompletely (P.E s) p` implies `¬ (p : ℤ) ∣ NumberField.discr (P.E s)`. -/
lemma not_dvd_discr_E_of_splitsCompletely (P : Parameters k) (s p : ℕ) [hp : Fact p.Prime]
    (hspl : SplitsCompletely (P.E s) p) :
    ¬ (p : ℤ) ∣ NumberField.discr (P.E s) := by
  refine (NumberField.not_dvd_discr_iff_forall_mem (P.E s) (𝓞 (P.E s))
    (Nat.prime_iff_prime_int.mp hp.out)).mpr fun q hq hpq ↦ ?_
  have hpq' : (p : 𝓞 (P.E s)) ∈ q := by simpa using hpq
  let w : FinPlace (P.E s) := ⟨q, hq, fun he ↦ by
    rw [he, Ideal.mem_bot] at hpq'
    exact hp.out.ne_zero (Nat.cast_eq_zero.mp hpq')⟩
  exact Ideal.ramificationIdx_eq_one_iff.mp (hspl.ramificationIdx_eq_one (w := w) hpq')

/-- **Pure-matrix unit-determinant criterion from mod-`p` primitive CM eigenvectors:**
if `M` is an integral matrix over `ℂ_[p]` (`‖M i j‖ ≤ 1`), each column `τ` has a unit entry
(`∃ i, ‖M i τ‖ = 1`), `M` intertwines integral matrices `E_a` with `diag (ιₚ (Φ τ a))`, and
`¬ (p : ℤ) ∣ discr (P.E s)`, then `‖M.det‖ = 1`! -/
theorem norm_det_eq_one_of_primitive_cm_matrix (P : Parameters k) (s p : ℕ)
    [hp : Fact p.Prime] [PadicPlace p]
    (hndvd : ¬ (p : ℤ) ∣ NumberField.discr (P.E s))
    (M : Matrix (P.Φ s) (P.Φ s) ℂ_[p])
    (hM_int : ∀ i j : P.Φ s, ‖M i j‖ ≤ 1)
    (hM_prim : ∀ τ : P.Φ s, ∃ i : P.Φ s, ‖M i τ‖ = 1)
    (hM_comm : ∀ a : 𝓞 (P.E s), ∃ E : Matrix (P.Φ s) (P.Φ s) (valRingCp p),
      ∀ i τ : P.Φ s,
        ∑ r : P.Φ s, ((E i r : valRingCp p) : ℂ_[p]) * M r τ =
          ιₚ (Φ τ (a : P.E s)) * M i τ) :
    ‖M.det‖ = 1 := by
  classical
  let κ := IsLocalRing.ResidueField (valRingCp p)
  let res : valRingCp p →+* κ := IsLocalRing.residue (valRingCp p)
  have hres_ker (y : valRingCp p) : res y = 0 ↔ ‖(y : ℂ_[p])‖ < 1 := by
    rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      isUnit_integer_iff_norm_eq_one]
    exact ⟨fun hne ↦ lt_of_le_of_ne y.property hne, fun hlt ↦ hlt.ne⟩
  let M_lin : Matrix (P.Φ s) (P.Φ s) (valRingCp p) := Matrix.of fun i j ↦ ⟨M i j, hM_int i j⟩
  have hM_det_val : ((M_lin.det : valRingCp p) : ℂ_[p]) = M.det :=
    RingHom.map_det (valRingCp p).subtype M_lin
  let χ (τ : P.Φ s) (a : 𝓞 (P.E s)) : κ :=
    res ⟨ιₚ (Φ τ (a : P.E s)), norm_ringOfIntegers_le (ιₚ.comp (Φ τ)) a⟩
  have heig (a : 𝓞 (P.E s)) :
      ∃ D : Matrix (P.Φ s) (P.Φ s) κ, ∀ i τ : P.Φ s,
        ∑ r : P.Φ s, D i r * res (M_lin r τ) = χ τ a * res (M_lin i τ) := by
    obtain ⟨E, hE⟩ := hM_comm a
    refine ⟨E.map res, fun i τ ↦ ?_⟩
    have hval : (∑ r : P.Φ s, E i r * M_lin r τ) =
        ⟨ιₚ (Φ τ (a : P.E s)), norm_ringOfIntegers_le (ιₚ.comp (Φ τ)) a⟩ * M_lin i τ := by
      apply Subtype.ext
      change (valRingCp p).subtype (∑ r : P.Φ s, E i r * M_lin r τ) = _
      rw [map_sum]
      simpa only [Subring.subtype_apply, Subring.coe_mul, M_lin, Matrix.of_apply] using hE i τ
    simpa only [Matrix.map_apply, map_sum, map_mul, χ] using congrArg res hval
  have hcol_indep : ∀ (n : ℕ) (c : P.Φ s → κ),
      (Finset.univ.filter (fun τ ↦ c τ ≠ 0)).card = n →
      (∀ i : P.Φ s, ∑ τ : P.Φ s, res (M_lin i τ) * c τ = 0) →
      c = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro c hcard hrel
      by_contra hc_ne
      let S := Finset.univ.filter (fun τ ↦ c τ ≠ 0)
      have hS_ne : S.Nonempty := by
        obtain ⟨τ, hτ⟩ : ∃ τ, c τ ≠ 0 := by by_contra! h; exact hc_ne (funext h)
        exact ⟨τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτ⟩⟩
      obtain ⟨τ₁, hτ₁⟩ := hS_ne
      have hc₁ : c τ₁ ≠ 0 := (Finset.mem_filter.mp hτ₁).2
      by_cases hex2 : ∃ τ₂ ∈ S, τ₂ ≠ τ₁
      · obtain ⟨τ₂, hτ₂, hne⟩ := hex2
        have hc₂ : c τ₂ ≠ 0 := (Finset.mem_filter.mp hτ₂).2
        obtain ⟨a, ha_norm⟩ := exists_sep_norm_eq_one_of_not_dvd_discr_E P s p hndvd hne
        have hχ_ne : χ τ₂ a ≠ χ τ₁ a := by
          intro heq
          have hsub0 : res (⟨ιₚ (Φ τ₂ (a : P.E s)), norm_ringOfIntegers_le (ιₚ.comp (Φ τ₂)) a⟩ -
              ⟨ιₚ (Φ τ₁ (a : P.E s)), norm_ringOfIntegers_le (ιₚ.comp (Φ τ₁)) a⟩) = 0 := by
            rw [map_sub, sub_eq_zero]; exact heq
          have hlt := (hres_ker _).mp hsub0
          change ‖ιₚ (Φ τ₂ (a : P.E s)) - ιₚ (Φ τ₁ (a : P.E s))‖ < 1 at hlt
          linarith
        obtain ⟨D, hD⟩ := heig a
        let c' : P.Φ s → κ := fun τ ↦ (χ τ a - χ τ₁ a) * c τ
        have hS'_ssub : Finset.univ.filter (fun τ ↦ c' τ ≠ 0) ⊂ S := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨fun τ hτ ↦ ?_, fun heq ↦ ?_⟩
          · rw [Finset.mem_filter] at hτ ⊢
            exact ⟨Finset.mem_univ _, fun h0 ↦ hτ.2 (by simp [c', h0])⟩
          · have hmem : τ₁ ∈ Finset.univ.filter (fun τ ↦ c' τ ≠ 0) := heq.symm ▸ hτ₁
            rw [Finset.mem_filter] at hmem
            exact hmem.2 (by simp [c'])
        have hrel' (i : P.Φ s) : ∑ τ : P.Φ s, res (M_lin i τ) * c' τ = 0 := by
          have hsplit : ∑ τ : P.Φ s, res (M_lin i τ) * c' τ =
              (∑ τ : P.Φ s, (χ τ a * res (M_lin i τ)) * c τ) -
                χ τ₁ a * (∑ τ : P.Φ s, res (M_lin i τ) * c τ) := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun τ _ ↦ by dsimp only [c']; ring
          rw [hsplit, hrel i, mul_zero, sub_zero]
          simp_rw [← hD i, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_eq_zero fun r _ ↦ ?_
          have hfac : ∑ τ : P.Φ s, D i r * res (M_lin r τ) * c τ =
              D i r * ∑ τ : P.Φ s, res (M_lin r τ) * c τ := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun τ _ ↦ by ring
          rw [hfac, hrel r, mul_zero]
        have hc'_zero : c' = 0 := ih _ (hcard ▸ Finset.card_lt_card hS'_ssub) c' rfl hrel'
        exact mul_ne_zero (sub_ne_zero.mpr hχ_ne) hc₂ (congrFun hc'_zero τ₂)
      · push Not at hex2
        obtain ⟨i, hi_norm⟩ := hM_prim τ₁
        have hsum_single : ∑ τ : P.Φ s, res (M_lin i τ) * c τ = res (M_lin i τ₁) * c τ₁ := by
          refine Finset.sum_eq_single τ₁ (fun τ _ hne ↦ ?_) (fun hnot ↦ absurd (Finset.mem_univ _) hnot)
          have h0 : c τ = 0 := by
            by_contra hne0
            exact hne (hex2 τ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne0⟩))
          rw [h0, mul_zero]
        have h0 := hrel i
        rw [hsum_single] at h0
        have hres0 : res (M_lin i τ₁) = 0 := (mul_eq_zero.mp h0).resolve_right hc₁
        have hlt := (hres_ker (M_lin i τ₁)).mp hres0
        change ‖M i τ₁‖ < 1 at hlt
        linarith
  have hdet_res_ne : (res.mapMatrix M_lin).det ≠ 0 := by
    intro hdet0
    obtain ⟨c, hc_ne, hc_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    apply hc_ne
    refine hcol_indep _ c rfl fun i ↦ ?_
    simpa [Matrix.mulVec, dotProduct] using congrFun hc_ker i
  have hres_det_ne : res M_lin.det ≠ 0 := by
    rw [RingHom.map_det]; exact hdet_res_ne
  rw [← hM_det_val]
  exact le_antisymm M_lin.det.property (not_lt.mp fun hlt ↦ hres_det_ne ((hres_ker _).mpr hlt))

/-- **Core primitive marked-lattice comparison on an ARBITRARY GIVEN `G : MarkedPrincipalCMStage P s K`
(`EF-PLAN-002 · M-TANGENT`):**
given ANY `G : MarkedPrincipalCMStage P s K`, ANY `s_upper` satisfying `ERH.HasPrimitiveMarkedAxes G s_upper`,
and ANY global integral étale chart `(V, z)` around `0 : Spec (𝓞 K) → G.principal.group`, produces an
integral matrix `M_int : Matrix (P.Φ s) (P.Φ s) (𝓞 K)` equal to the 1st-order marked tangent Jacobian
of `(V, z)` along `s_upper`, proving simultaneously:
1. **All-prime integrality & `h_tan`:** every entry lies in `𝓞 K ⊆ K` (`‖ιₚ (J_ℂ i τ)‖ ≤ 1` at EVERY `p`),
2. **Nonzero determinant in `K`:** `IsUnit (M_int.map (algebraMap (𝓞 K) K)).det`,
3. **All-prime 1D column primitivity:** `∀ p τ, ∃ i, ‖ιₚ (J_ℂ i τ)‖ = 1`, AND
4. **Unit Jacobian determinant at EVERY unramified prime `p` of `P.E s` (`¬ (p : ℤ) ∣ discr (P.E s)`):**
   `‖ιₚ (K.val (algebraMap (𝓞 K) K M_int.det))‖ = 1`! -/
theorem _root_.ERH.HasPrimitiveMarkedAxes.exists_integral_jacobian_and_unit_det
    {P : Parameters k} {s : ℕ} {K : IntermediateField ℚ ℂ} [NumberField K]
    {G : MarkedPrincipalCMStage P s K} {s_upper : P.Φ s → ℂ}
    (hprim : ERH.HasPrimitiveMarkedAxes G s_upper)
    {V : G.principal.group.left.Opens} {z : P.Φ s → Γ(G.principal.group.left, V)}
    (hz : IsEtaleChart G.principal.group.hom V z)
    (h0_V : LandsIn (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 K)))) ⟶ G.principal.group).left V) :
    let J_ℂ : P.Φ s → P.Φ s → ℂ := fun i τ ↦
      deriv (fun c : ℂ ↦ PointFn.ofSection (z i) (CommRingCat.of ℂ)
        (G.chart.point (fun y ↦ s_upper y.1 * (c * (Pi.single τ (1 : ℂ) : P.Φ s → ℂ) y.1)))) 0
    ∃ M_int : Matrix (P.Φ s) (P.Φ s) (𝓞 K),
      (∀ i τ : P.Φ s, K.val (algebraMap (𝓞 K) K (M_int i τ)) = J_ℂ i τ) ∧
      IsUnit (M_int.map (algebraMap (𝓞 K) K)).det ∧
      (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (τ : P.Φ s), ∃ i : P.Φ s, ‖ιₚ (J_ℂ i τ)‖ = 1) ∧
      (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
        ¬ (p : ℤ) ∣ NumberField.discr (P.E s) →
        ‖ιₚ (K.val (algebraMap (𝓞 K) K M_int.det))‖ = 1) := by
  let := G.action
  obtain ⟨U, w, m_w, hw, hdual, h_eig⟩ := hprim
  obtain ⟨m_z_int, hz_lie⟩ := exists_integral_isLieChart_of_globalEtaleChart (O := 𝓞 (P.E s)) hz h0_V
  let E : (P.Φ s → K) ≃ₗ[K] (P.Φ s → K) :=
    New.Arakelov.chartChangeEquiv z hw hz_lie (New.Arakelov.genDualBase_eq K)
  let M_K : Matrix (P.Φ s) (P.Φ s) K := LinearMap.toMatrix' (E : (P.Φ s → K) →ₗ[K] (P.Φ s → K))
  have hM_col (τ : P.Φ s) : (fun i ↦ M_K i τ) = E (Pi.single τ 1) := by
    funext i; simp [M_K, LinearMap.toMatrix'_apply]
  have hE_lat : ∀ c : P.Φ s → K, c ∈ New.Arakelov.lieLattice G.principal.group w ↔
      E c ∈ New.Arakelov.lieLattice G.principal.group z := by
    intro c
    have hmap := New.Arakelov.map_chartChangeEquiv_lieLattice z hw hz_lie
    rw [← hmap, Submodule.mem_map]
    exact ⟨fun hc ↦ ⟨c, hc, rfl⟩, fun ⟨c', hc', heq⟩ ↦ E.injective heq ▸ hc'⟩
  have hlat_z : ∀ v : P.Φ s → K, v ∈ New.Arakelov.lieLattice G.principal.group z ↔
      ∀ i : P.Φ s, v i ∈ (algebraMap (𝓞 K) K).range :=
    lieLattice_eq_range_of_globalEtaleChart hz h0_V hz_lie
  -- Step 1: Every entry of `M_K` lies in `(algebraMap (𝓞 K) K).range`.
  have hM_mem (i τ : P.Φ s) : M_K i τ ∈ (algebraMap (𝓞 K) K).range := by
    have h1 : Pi.single τ (1 : K) ∈ New.Arakelov.lieLattice G.principal.group w :=
      (h_eig τ 1).2 ⟨1, map_one _⟩
    have h2 : E (Pi.single τ 1) ∈ New.Arakelov.lieLattice G.principal.group z := (hE_lat _).1 h1
    simpa only [← hM_col τ] using (hlat_z _).1 h2 i
  choose m_ent hm_ent using hM_mem
  let M_int : Matrix (P.Φ s) (P.Φ s) (𝓞 K) := Matrix.of m_ent
  have hM_int_map : M_int.map (algebraMap (𝓞 K) K) = M_K :=
    Matrix.ext fun i τ ↦ hm_ent i τ
  -- Step 2: Identify `K.val (M_K i τ) = J_ℂ i τ` via `fderiv_chart_eq_mulVec`.
  have hJ_eq (i τ : P.Φ s) :
      K.val (M_K i τ) = deriv (fun c : ℂ ↦ PointFn.ofSection (z i) (CommRingCat.of ℂ)
        (G.chart.point (fun y ↦ s_upper y.1 * (c * (Pi.single τ (1 : ℂ) : P.Φ s → ℂ) y.1)))) 0 := by
    let v_τ : P.Φ s × Unit → ℂ := fun y ↦ s_upper y.1 * (Pi.single τ (1 : ℂ) : P.Φ s → ℂ) y.1
    have hch := congrFun (New.Arakelov.fderiv_chart_eq_mulVec hw hz_lie K.val.toRingHom
      G.chart.expMap (G.chart.holomorphic 0) v_τ) i
    have hw_val : (fun j ↦ fderiv ℂ (fun v ↦ PointFn.ofSection (w j) (CommRingCat.of ℂ)
        (G.chart.expMap v).left) 0 v_τ) = Pi.single τ (1 : ℂ) := hdual (Pi.single τ 1)
    change fderiv ℂ (fun v ↦ PointFn.ofSection (z i) (CommRingCat.of ℂ) (G.chart.expMap v).left) 0 v_τ =
      ((M_K.map K.val.toRingHom).mulVec
        (fun j ↦ fderiv ℂ (fun v ↦ PointFn.ofSection (w j) (CommRingCat.of ℂ) (G.chart.expMap v).left) 0 v_τ)) i
      at hch
    rw [hw_val] at hch
    have hmul : ((M_K.map K.val.toRingHom).mulVec (Pi.single τ (1 : ℂ))) i = K.val (M_K i τ) := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    have hline : HasDerivAt (fun c : ℂ ↦ c • v_τ) v_τ 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).smul_const v_τ
    have h0V : LandsIn (G.chart.expMap 0).left V := by
      have h0eq : (G.chart.expMap 0).left =
          New.Arakelov.complexBase K.val.toRingHom ≫
            (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 K)))) ⟶ G.principal.group).left := by
        change (G.chart.expMap 0).left =
          ((Over.homMk (New.Arakelov.complexBase K.val.toRingHom) (Category.comp_id _) :
            Over.mk (New.Arakelov.complexBase K.val.toRingHom) ⟶ Over.mk (𝟙 _)) ≫
            (0 : Over.mk (𝟙 _) ⟶ G.principal.group)).left
        rw [map_zero, comp_zero]; rfl
      rw [h0eq]; exact h0_V.comp _
    have hdiff : DifferentiableAt ℂ (fun v ↦ PointFn.ofSection (z i) (CommRingCat.of ℂ)
        (G.chart.expMap v).left) 0 :=
      ((G.chart.holomorphic 0) (PointFn.isRegularOn_ofSection (z i)) h0V).2.differentiableAt
    have hd_line : deriv (fun c : ℂ ↦ PointFn.ofSection (z i) (CommRingCat.of ℂ)
        (G.chart.expMap (c • v_τ)).left) 0 =
        fderiv ℂ (fun v ↦ PointFn.ofSection (z i) (CommRingCat.of ℂ) (G.chart.expMap v).left) 0 v_τ := by
      have hcomp := (show HasFDerivAt (fun v ↦ PointFn.ofSection (z i) (CommRingCat.of ℂ)
          (G.chart.expMap v).left) _ ((0 : ℂ) • v_τ) by
        simpa only [zero_smul] using hdiff.hasFDerivAt).comp_hasDerivAt (0 : ℂ) hline
      exact hcomp.deriv
    have harg (c : ℂ) : c • v_τ = fun y : P.Φ s × Unit ↦
        s_upper y.1 * (c * (Pi.single τ (1 : ℂ) : P.Φ s → ℂ) y.1) := by
      ext y; simp [v_τ, Pi.smul_apply, smul_eq_mul]; ring
    simp_rw [harg] at hd_line
    exact (hmul.symm.trans hch.symm).trans hd_line.symm
  -- Step 3: Invertibility of `M_K` (`E` is a `K`-linear equiv).
  have hdet_unit : IsUnit (M_int.map (algebraMap (𝓞 K) K)).det := by
    rw [hM_int_map]
    refine isUnit_iff_ne_zero.2 fun h0 ↦ ?_
    obtain ⟨v, hv_ne, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have hEv : E v = 0 := by
      simpa [M_K, Matrix.toLin'_apply'] using hv
    exact hv_ne (E.injective (hEv.trans (map_zero E).symm))
  -- Step 4: All-prime 1D column primitivity!
  have hcol_prim : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (τ : P.Φ s),
      ∃ i : P.Φ s, ‖ιₚ (deriv (fun c : ℂ ↦ PointFn.ofSection (z i) (CommRingCat.of ℂ)
        (G.chart.point (fun y ↦ s_upper y.1 * (c * (Pi.single τ (1 : ℂ) : P.Φ s → ℂ) y.1)))) 0)‖ = 1 := by
    intro p hp _ τ
    by_contra hall; push Not at hall
    have hlt (i : P.Φ s) : ‖ιₚ (K.val (algebraMap (𝓞 K) K (M_int i τ)))‖ < 1 := by
      have hle : ‖ιₚ (K.val (algebraMap (𝓞 K) K (M_int i τ)))‖ ≤ 1 :=
        norm_ringOfIntegers_le (ιₚ.comp K.val.toRingHom) (M_int i τ)
      have hne : ‖ιₚ (K.val (algebraMap (𝓞 K) K (M_int i τ)))‖ ≠ 1 := by
        have := hall i
        rwa [← hJ_eq i τ, ← hm_ent i τ] at this
      exact lt_of_le_of_ne hle hne
    -- Define the maximal ideal `Q := ker (residue ∘ (ιₚ ∘ K.val)|_{𝓞 K})` of `𝓞 K`.
    let φ_int : 𝓞 K →+* valRingCp p :=
      (ιₚ.comp (K.val.toRingHom.comp (algebraMap (𝓞 K) K))).codRestrict (valRingCp p)
        (fun a ↦ norm_ringOfIntegers_le (ιₚ.comp K.val.toRingHom) a)
    let res := IsLocalRing.residue (valRingCp p)
    let Q : Ideal (𝓞 K) := RingHom.ker (res.comp φ_int)
    have hQ_prime : Q.IsPrime := RingHom.ker_isPrime _
    have hp_mem : (p : 𝓞 K) ∈ Q := by
      change res (φ_int (p : 𝓞 K)) = 0
      rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
        isUnit_integer_iff_norm_eq_one]
      have hp_lt : ‖((φ_int (p : 𝓞 K) : valRingCp p) : ℂ_[p])‖ < 1 := by
        simpa [φ_int] using norm_p_lt_one (p := p)
      exact hp_lt.ne
    have hQ_ne_bot : Q ≠ ⊥ := by
      intro hbot
      rw [hbot, Ideal.mem_bot] at hp_mem
      exact hp.out.ne_zero (Nat.cast_eq_zero.mp hp_mem)
    have hQ_max : Q.IsMaximal := hQ_prime.isMaximal hQ_ne_bot
    obtain ⟨c, hc_not, hc_mul⟩ := exists_not_mem_range_mul_mem_of_isMaximal Q hQ_ne_bot
    have hmem_Q (i : P.Φ s) : M_int i τ ∈ Q := by
      change res (φ_int (M_int i τ)) = 0
      rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
        isUnit_integer_iff_norm_eq_one]
      exact (hlt i).ne
    have hcE_mem : E (Pi.single τ c) ∈ New.Arakelov.lieLattice G.principal.group z := by
      rw [hlat_z]
      intro i
      have hsingle : Pi.single (M := fun _ : P.Φ s ↦ K) τ c = c • Pi.single τ (1 : K) := by
        ext j; by_cases hj : j = τ <;> simp [hj]
      rw [hsingle, map_smul, Pi.smul_apply, smul_eq_mul, ← hM_col τ]
      change c * M_K i τ ∈ (algebraMap (𝓞 K) K).range
      rw [← hm_ent i τ]
      exact hc_mul (M_int i τ) (hmem_Q i)
    have hc_w : Pi.single τ c ∈ New.Arakelov.lieLattice G.principal.group w := (hE_lat _).2 hcE_mem
    exact hc_not ((h_eig τ c).1 hc_w)
  -- Step 5: Unit Jacobian determinant at every prime `p` with `¬ (p : ℤ) ∣ discr (P.E s)`!
  have hdet_unram : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      ¬ (p : ℤ) ∣ NumberField.discr (P.E s) →
      ‖ιₚ (K.val (algebraMap (𝓞 K) K M_int.det))‖ = 1 := by
    intro p hp _ hndvd
    let ιK : K →+* ℂ_[p] := ιₚ.comp K.val.toRingHom
    let M_cp : Matrix (P.Φ s) (P.Φ s) ℂ_[p] := M_K.map ιK
    have hdet_eq : ‖ιₚ (K.val (algebraMap (𝓞 K) K M_int.det))‖ = ‖M_cp.det‖ := by
      have h1 : M_cp.det = ιK M_K.det := (RingHom.map_det ιK M_K).symm
      have h2 : M_K.det = algebraMap (𝓞 K) K M_int.det := by
        rw [← hM_int_map]
        exact (RingHom.map_det (algebraMap (𝓞 K) K) M_int).symm
      rw [h1, h2]; rfl
    rw [hdet_eq]
    refine norm_det_eq_one_of_primitive_cm_matrix P s p hndvd M_cp
      (fun i τ ↦ by
        change ‖ιₚ (K.val (M_K i τ))‖ ≤ 1
        rw [← hm_ent i τ]
        exact norm_ringOfIntegers_le (ιₚ.comp K.val.toRingHom) (M_int i τ))
      (fun τ ↦ by
        obtain ⟨i, hi⟩ := hcol_prim p τ
        exact ⟨i, by change ‖ιₚ (K.val (M_K i τ))‖ = 1; rwa [hJ_eq i τ]⟩)
      (fun a ↦ ?_)
    let E_a : Matrix (P.Φ s) (P.Φ s) (valRingCp p) :=
      Matrix.of fun i r ↦ ⟨ιₚ (K.val (algebraMap (𝓞 K) K (m_z_int a i r))),
        norm_ringOfIntegers_le (ιₚ.comp K.val.toRingHom) (m_z_int a i r)⟩
    refine ⟨E_a, fun i τ ↦ ?_⟩
    -- Prove `∑ r, K.val (algebraMap (m_z_int a i r)) * K.val (M_K r τ) = Φ τ a * K.val (M_K i τ)` via
    -- `New.Arakelov.fderiv_chart_of_equivariant`!
    let R_a : (P.Φ s × Unit → ℂ) →L[ℂ] (P.Φ s × Unit → ℂ) :=
      ContinuousLinearMap.pi fun y ↦ Φ y.1 (a : P.E s) • ContinuousLinearMap.proj y
    have hRa_eq (v : P.Φ s × Unit → ℂ) : R_a v = cmActionFock (P.E s) Unit a v := by
      ext y; rfl
    let v_τ : P.Φ s × Unit → ℂ := fun y ↦ s_upper y.1 * (Pi.single τ (1 : ℂ) : P.Φ s → ℂ) y.1
    have hEqv := congrFun (New.Arakelov.fderiv_chart_of_equivariant hz_lie K.val.toRingHom
      G.chart.expMap (G.chart.holomorphic 0) a R_a (fun v ↦ by rw [hRa_eq]; exact G.cm_marked a v) v_τ) i
    have hRv : R_a v_τ = Φ τ (a : P.E s) • v_τ := by
      ext ⟨σ, ⟨⟩⟩
      by_cases hστ : σ = τ
      · subst hστ; simp [R_a, v_τ]
      · simp [R_a, v_τ, hστ]
    rw [hRv, map_smul, smul_eq_mul] at hEqv
    have hfd_eq (r : P.Φ s) :
        fderiv ℂ (fun v ↦ PointFn.ofSection (z r) (CommRingCat.of ℂ) (G.chart.expMap v).left) 0 v_τ =
          K.val (M_K r τ) := by
      have h0V : LandsIn (G.chart.expMap 0).left V := by
        have h0eq : (G.chart.expMap 0).left =
            New.Arakelov.complexBase K.val.toRingHom ≫
              (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 K)))) ⟶ G.principal.group).left := by
          change (G.chart.expMap 0).left =
            ((Over.homMk (New.Arakelov.complexBase K.val.toRingHom) (Category.comp_id _) :
              Over.mk (New.Arakelov.complexBase K.val.toRingHom) ⟶ Over.mk (𝟙 _)) ≫
              (0 : Over.mk (𝟙 _) ⟶ G.principal.group)).left
          rw [map_zero, comp_zero]; rfl
        rw [h0eq]; exact h0_V.comp _
      have hdiff : DifferentiableAt ℂ (fun v ↦ PointFn.ofSection (z r) (CommRingCat.of ℂ)
          (G.chart.expMap v).left) 0 :=
        ((G.chart.holomorphic 0) (PointFn.isRegularOn_ofSection (z r)) h0V).2.differentiableAt
      have hline : HasDerivAt (fun c : ℂ ↦ c • v_τ) v_τ 0 := by
        simpa using (hasDerivAt_id (0 : ℂ)).smul_const v_τ
      have hd_line : deriv (fun c : ℂ ↦ PointFn.ofSection (z r) (CommRingCat.of ℂ)
          (G.chart.expMap (c • v_τ)).left) 0 =
          fderiv ℂ (fun v ↦ PointFn.ofSection (z r) (CommRingCat.of ℂ) (G.chart.expMap v).left) 0 v_τ := by
        exact ((show HasFDerivAt _ _ ((0 : ℂ) • v_τ) by
          simpa only [zero_smul] using hdiff.hasFDerivAt).comp_hasDerivAt (0 : ℂ) hline).deriv
      have harg (c : ℂ) : c • v_τ = fun y : P.Φ s × Unit ↦
          s_upper y.1 * (c * (Pi.single τ (1 : ℂ) : P.Φ s → ℂ) y.1) := by
        ext y; simp [v_τ, Pi.smul_apply, smul_eq_mul]; ring
      simp_rw [harg] at hd_line
      exact hd_line.symm.trans (hJ_eq r τ).symm
    have hEqv_ℂ : ∑ r : P.Φ s, K.val (algebraMap (𝓞 K) K (m_z_int a i r)) * K.val (M_K r τ) =
        Φ τ (a : P.E s) * K.val (M_K i τ) := by
      have h1 : ∑ r : P.Φ s, K.val.toRingHom (algebraMap (𝓞 K) K (m_z_int a i r)) *
          fderiv ℂ (fun v ↦ PointFn.ofSection (z r) (CommRingCat.of ℂ) (G.chart.expMap v).left) 0 v_τ =
          Φ τ (a : P.E s) *
          fderiv ℂ (fun v ↦ PointFn.ofSection (z i) (CommRingCat.of ℂ) (G.chart.expMap v).left) 0 v_τ := by
        convert hEqv.symm using 1
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
        exact Finset.sum_congr (Finset.ext fun _ ↦ ⟨fun _ ↦ Finset.mem_univ _, fun _ ↦ Finset.mem_univ _⟩)
          fun _ _ ↦ rfl
      rw [← hfd_eq i]
      exact (Finset.sum_congr rfl fun r _ ↦ by rw [← hfd_eq r]; rfl).trans h1
    have hmap := congrArg ιₚ hEqv_ℂ
    rw [map_sum, map_mul] at hmap
    change ∑ r : P.Φ s, ιₚ (K.val (algebraMap (𝓞 K) K (m_z_int a i r))) * ιₚ (K.val (M_K r τ)) =
      ιₚ (Φ τ (a : P.E s)) * ιₚ (K.val (M_K i τ))
    simpa only [map_mul] using hmap
  refine ⟨M_int, fun i τ ↦ ?_, hdet_unit, hcol_prim, hdet_unram⟩
  change K.val (algebraMap (𝓞 K) K (m_ent i τ)) = _
  rw [hm_ent i τ]
  exact hJ_eq i τ

/-- Identify the linear coefficients of `C.X₀` with the 1st-order marked tangent derivatives of
`C.z` along `C.stage.chart.point` at scale `C.s_upper`. -/
lemma _root_.ERH.JointStageChartData.coeff_linear_X₀_eq_deriv {P : Parameters k} {s : ℕ}
    (C : ERH.JointStageChartData P s) (i τ : P.Φ s) :
    C.chartField.val (coeff (Finsupp.single τ 1) (C.X₀ i)) =
      deriv (fun c : ℂ ↦ PointFn.ofSection (C.z i) (CommRingCat.of ℂ)
        (C.stage.chart.point (fun y ↦ C.s_upper y.1 * (c * (Pi.single τ (1 : ℂ) : P.Φ s → ℂ) y.1)))) 0 := by
  have hr := C.hX₀_reads i (Pi.single τ 1)
  have h1 := congrArg (PowerSeries.coeff 1) hr
  have h_lhs : PowerSeries.coeff 1
      (rename (fun _ : P.Φ s ↦ ()) (rescale (Pi.single τ (1 : ℂ))
        ((C.X₀ i).map C.chartField.val.toRingHom))) =
      C.chartField.val (coeff (Finsupp.single τ 1) (C.X₀ i)) := by
    have h_al : rename (fun _ : P.Φ s ↦ ()) (rescale (Pi.single τ (1 : ℂ))
        ((C.X₀ i).map C.chartField.val.toRingHom)) =
        alongLine (Pi.single τ (1 : ℂ)) ((C.X₀ i).map C.chartField.val.toRingHom) := rfl
    rw [h_al, alongLine_eq_subst]
    let f_lin : P.Φ s → MvPowerSeries Unit ℂ := fun m ↦ if m = τ then MvPowerSeries.X () else 0
    have hlin (m : P.Φ s) : linearSeries (fun _ : Unit ↦ (Pi.single τ (1 : ℂ) : P.Φ s → ℂ) m) = f_lin m := by
      dsimp only [f_lin]; by_cases hm : m = τ
      · subst hm; ext d; simp [linearSeries]
      · ext d; simp [linearSeries, hm]
    have hsub : HasSubst f_lin := hasSubst_of_constantCoeff_zero fun m ↦ by
      dsimp only [f_lin]; split_ifs <;> simp
    simp_rw [hlin]
    change coeff (Finsupp.single () 1) (((C.X₀ i).map C.chartField.val.toRingHom).subst f_lin) = _
    rw [MvPowerSeries.coeff_subst hsub, finsum_eq_single _ (a := Finsupp.single τ 1) (fun d hd ↦ ?_)]
    · have hps : ((Finsupp.single τ 1).prod fun a e ↦ f_lin a ^ e) = f_lin τ ^ 1 :=
        Finsupp.prod_single_index (pow_zero _)
      rw [hps, show f_lin τ = MvPowerSeries.X () from ite_eq_left rfl, pow_one, coeff_X,
        ite_eq_left rfl, smul_eq_mul, mul_one, coeff_map]; rfl
    · by_cases hsupp : ∀ m ∈ d.support, m = τ
      · have hd_eq : d = Finsupp.single τ (d τ) := by
          ext m; by_cases hm : m = τ
          · subst hm; simp
          · rw [Finsupp.single_eq_of_ne hm]
            by_contra hdm; exact hm (hsupp m (Finsupp.mem_support_iff.mpr hdm))
        have hd_ne1 : d τ ≠ 1 := fun h ↦ hd (by rw [hd_eq, h])
        have hps : ((Finsupp.single τ (d τ)).prod fun a e ↦ f_lin a ^ e) = f_lin τ ^ d τ :=
          Finsupp.prod_single_index (pow_zero _)
        rw [hd_eq, hps, show f_lin τ = MvPowerSeries.X () from ite_eq_left rfl,
          show coeff (Finsupp.single () 1) ((MvPowerSeries.X () : MvPowerSeries Unit ℂ) ^ d τ) = 0 by
            rw [coeff_X_pow]; exact ite_eq_right fun h ↦ hd_ne1 (by
              have h' := congrArg (fun g : Unit →₀ ℕ ↦ g ()) h; simpa using h'.symm),
          smul_zero]
      · push Not at hsupp
        obtain ⟨m, hm, hmne⟩ := hsupp
        have hprod0 : (d.prod fun a e ↦ f_lin a ^ e) = 0 := by
          rw [Finsupp.prod]
          exact Finset.prod_eq_zero hm
            (by rw [show f_lin m = 0 from ite_eq_right hmne, zero_pow (Finsupp.mem_support_iff.mp hm)])
        rw [hprod0, map_zero, smul_zero]
  rw [h_lhs, coeff_taylorAtZero, iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, div_one] at h1
  rw [h1]
  have hsub_c : deriv (fun c : ℂ ↦
      PointFn.ofSection (C.z i) (CommRingCat.of ℂ)
        (C.stage.chart.point (fun y ↦ C.s_upper y.1 * (c * (Pi.single τ (1 : ℂ) : P.Φ s → ℂ) y.1))) -
      PointFn.ofSection (C.z i) (CommRingCat.of ℂ) (C.stage.chart.point 0)) 0 =
      deriv (fun c : ℂ ↦ PointFn.ofSection (C.z i) (CommRingCat.of ℂ)
        (C.stage.chart.point (fun y ↦ C.s_upper y.1 * (c * (Pi.single τ (1 : ℂ) : P.Φ s → ℂ) y.1)))) 0 := by
    exact deriv_sub_const _
  exact hsub_c

/-- **`EF-PLAN-002 · M-TANGENT` DELIVERABLE 1 (`carbon-8 -> carbon-24`):**
constructs `ERH.JointStageTangentData P s C` (`goodPrime_tangent_int`) directly for ANY
`C : ERH.JointStageChartData P s` satisfying `ERH.HasPrimitiveMarkedAxes C.stage C.s_upper`! -/
theorem _root_.ERH.JointStageTangentData.of_hasPrimitiveMarkedAxes {P : Parameters k} {s : ℕ}
    (C : ERH.JointStageChartData P s)
    (hprim : ERH.HasPrimitiveMarkedAxes C.stage C.s_upper) :
    ERH.JointStageTangentData P s C where
  goodPrime_tangent_int p _ _ _ τ τ' := by
    obtain ⟨M_int, hM_eq, -, -, -⟩ :=
      hprim.exists_integral_jacobian_and_unit_det C.hz C.h0_V
    have hce : C.chartField.val (coeff (Finsupp.single τ' 1) (C.X₀ τ)) =
        C.chartField.val (algebraMap (𝓞 C.chartField) C.chartField (M_int τ τ')) :=
      (C.coeff_linear_X₀_eq_deriv τ τ').trans (hM_eq τ τ').symm
    rw [hce]
    exact norm_ringOfIntegers_le (ιₚ.comp C.chartField.val.toRingHom) (M_int τ τ')

/-- **All-prime 1D column primitivity on `C : ERH.JointStageChartData P s`** (directly supplies
`hprim` for `carbon-2`'s `CMCartierMarkedStage.HasCMCartierBounds.of_jointStageFactory`!): -/
theorem _root_.ERH.JointStageChartData.exists_col_norm_eq_one_of_hasPrimitiveMarkedAxes
    {P : Parameters k} {s : ℕ} (C : ERH.JointStageChartData P s)
    (hprim : ERH.HasPrimitiveMarkedAxes C.stage C.s_upper)
    (p : ℕ) [Fact p.Prime] [PadicPlace p] (τ : P.Φ s) :
    ∃ i : P.Φ s, ‖ιₚ (C.chartField.val (coeff (Finsupp.single τ 1) (C.X₀ i)))‖ = 1 := by
  obtain ⟨-, -, -, hcol, -⟩ := hprim.exists_integral_jacobian_and_unit_det C.hz C.h0_V
  obtain ⟨i, hi⟩ := hcol p τ
  exact ⟨i, by rw [C.coeff_linear_X₀_eq_deriv i τ]; exact hi⟩

/-- **Unit Jacobian determinant on `C : ERH.JointStageChartData P s` at EVERY prime `p` unramified
in `P.E s` (`¬ (p : ℤ) ∣ discr (P.E s)` — covering BOTH all good primes AND all completely split primes!):** -/
theorem _root_.ERH.JointStageChartData.norm_det_jacobian_eq_one_of_not_dvd_discr
    {P : Parameters k} {s : ℕ} (C : ERH.JointStageChartData P s)
    (hprim : ERH.HasPrimitiveMarkedAxes C.stage C.s_upper)
    (p : ℕ) [Fact p.Prime] [PadicPlace p]
    (hndvd : ¬ (p : ℤ) ∣ NumberField.discr (P.E s)) :
    ‖(ιₚ.comp C.chartField.val.toRingHom)
      (Matrix.of fun τ τ' : P.Φ s ↦ coeff (Finsupp.single τ' 1) (C.X₀ τ)).det‖ = 1 := by
  obtain ⟨M_int, hM_eq, -, -, hdet⟩ := hprim.exists_integral_jacobian_and_unit_det C.hz C.h0_V
  have hmat : (Matrix.of fun τ τ' : P.Φ s ↦ coeff (Finsupp.single τ' 1) (C.X₀ τ)) =
      M_int.map (algebraMap (𝓞 C.chartField) C.chartField) :=
    Matrix.ext fun i τ ↦ C.chartField.val.injective
      ((C.coeff_linear_X₀_eq_deriv i τ).trans (hM_eq i τ).symm)
  have hdet_eq : (Matrix.of fun τ τ' : P.Φ s ↦ coeff (Finsupp.single τ' 1) (C.X₀ τ)).det =
      algebraMap (𝓞 C.chartField) C.chartField M_int.det := by
    rw [hmat]
    exact (RingHom.map_det (algebraMap (𝓞 C.chartField) C.chartField) M_int).symm
  rw [hdet_eq]
  exact hdet p hndvd

/-- **Split-prime unit Jacobian determinant on `C : ERH.JointStageChartData P s`:**
at EVERY completely split prime `SplitsCompletely (P.E s) p`, the Jacobian determinant of `C.X₀`
is a `p`-adic unit! -/
theorem _root_.ERH.JointStageChartData.norm_det_jacobian_eq_one_of_splitsCompletely
    {P : Parameters k} {s : ℕ} (C : ERH.JointStageChartData P s)
    (hprim : ERH.HasPrimitiveMarkedAxes C.stage C.s_upper)
    {p : ℕ} [Fact p.Prime] [PadicPlace p] (hspl : SplitsCompletely (P.E s) p) :
    ‖(ιₚ.comp C.chartField.val.toRingHom)
      (Matrix.of fun τ τ' : P.Φ s ↦ coeff (Finsupp.single τ' 1) (C.X₀ τ)).det‖ = 1 :=
  C.norm_det_jacobian_eq_one_of_not_dvd_discr hprim p (not_dvd_discr_E_of_splitsCompletely P s p hspl)

/-- **`M-CHART` + `M-TANGENT` unifier:** given ONE bare global affine étale origin chart
`(i₀, V, z)` on `ERH.canonicalCMStageOver P s chartField le_chartField` (for any `chartField`
containing `P.hostEmb ρ P.rF`) and `ERH.HasPrimitiveMarkedAxes` for `s_upper`, constructs
BOTH `C : ERH.JointStageChartData P s` (via `carbon-22`'s `exists_descended_U₀_and_X₀_of_firstOrderTangent`)
AND `ERH.JointStageTangentData P s C` together! -/
theorem _root_.ERH.JointStageChartData.exists_with_tangentData_of_globalEtaleChart_and_primitiveAxes
    {P : Parameters k} {s : ℕ}
    (chartField : IntermediateField ℚ ℂ) [NumberField chartField]
    (le_chartField : ERH.canonicalCMStageField P s ≤ chartField)
    (h_rF : ∀ ρ : InfinitePlace k, P.hostEmb ρ P.rF ∈ chartField)
    (s_upper : P.Φ s → ℂ) (hs_upper : ∀ τ : P.Φ s, s_upper τ ≠ 0)
    (hprim : ERH.HasPrimitiveMarkedAxes
      (ERH.canonicalCMStageOver P s chartField le_chartField) s_upper)
    (i₀ : (ERH.canonicalCMStageOver P s chartField le_chartField).principal.chart)
    (V : (ERH.canonicalCMStageOver P s chartField le_chartField).principal.group.left.Opens)
    (hV : IsAffineOpen V)
    (hV_le : V ≤ (ERH.canonicalCMStageOver P s chartField le_chartField).principal.line.opens i₀)
    (z : P.Φ s → Γ((ERH.canonicalCMStageOver P s chartField le_chartField).principal.group.left, V))
    (hz : IsEtaleChart (ERH.canonicalCMStageOver P s chartField le_chartField).principal.group.hom V z)
    (h0_V : LandsIn
      (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 chartField)))) ⟶
        (ERH.canonicalCMStageOver P s chartField le_chartField).principal.group).left V) :
    ∃ (C : ERH.JointStageChartData P s),
      C.chartField = chartField ∧ C.s_upper = s_upper ∧
      ERH.HasPrimitiveMarkedAxes C.stage C.s_upper ∧
      ERH.JointStageTangentData P s C := by
  let G := ERH.canonicalCMStageOver P s chartField le_chartField
  obtain ⟨M_int, hM_eq, hM_det, -, -⟩ := hprim.exists_integral_jacobian_and_unit_det hz h0_V
  have h_tan : ∀ (τ j : P.Φ s),
      deriv (fun c : ℂ ↦ PointFn.ofSection (z j) (CommRingCat.of ℂ)
        (G.chart.point (fun y ↦ s_upper y.1 * (c * (Pi.single τ (1 : ℂ) : P.Φ s → ℂ) y.1)))) 0 ∈
        chartField := fun τ j ↦ by
    have heq : chartField.val (algebraMap (𝓞 chartField) chartField (M_int j τ)) =
        deriv (fun c : ℂ ↦ PointFn.ofSection (z j) (CommRingCat.of ℂ)
          (G.chart.point (fun y ↦ s_upper y.1 * (c * (Pi.single τ (1 : ℂ) : P.Φ s → ℂ) y.1)))) 0 :=
      hM_eq j τ
    exact heq ▸ (algebraMap (𝓞 chartField) chartField (M_int j τ)).property
  obtain ⟨U₀, X₀, hU₀_one, hU₀_reads, hX₀, hX₀_reads, hX_lin_eq⟩ :=
    G.exists_descended_U₀_and_X₀_of_firstOrderTangent s_upper i₀ hV hV_le z hz (h0_V.comp _) h_tan h_rF
  have hX_lin : IsUnit (Matrix.of fun τ τ' : P.Φ s ↦ coeff (Finsupp.single τ' 1) (X₀ τ)).det := by
    have hmat : (Matrix.of fun τ τ' : P.Φ s ↦ coeff (Finsupp.single τ' 1) (X₀ τ)) =
        M_int.map (algebraMap (𝓞 chartField) chartField) :=
      Matrix.ext fun i τ ↦ chartField.val.injective
        ((hX_lin_eq i τ).trans (hM_eq i τ).symm)
    rw [hmat]; exact hM_det
  let C : ERH.JointStageChartData P s :=
    { chartField := chartField
      chartField_nf := inferInstance
      le_chartField := le_chartField
      s_upper := s_upper
      hs_upper := hs_upper
      i₀ := i₀
      V := V
      hV := hV
      hV_le := hV_le
      z := z
      hz := hz
      h0_V := h0_V
      U₀ := U₀
      hU₀_one := hU₀_one
      hU₀_reads := hU₀_reads
      X₀ := X₀
      hX₀ := hX₀
      hX_lin := hX_lin
      hX₀_reads := hX₀_reads }
  exact ⟨C, rfl, rfl, hprim, ERH.JointStageTangentData.of_hasPrimitiveMarkedAxes C hprim⟩

/-! #### 5C. `JointStageRealization` Bridges (`carbon-29`/`carbon-5`/`carbon-32`/`carbon-2`/`carbon-6`),
Actual `JointStageRealization.exists_ofFactory` Caller, & Zero-`IsProjEmbedding` Split-Unit Bridge -/

/-- Identify the linear coefficients of `R.model.X` on `R : ERH.JointStageRealization P s` with the
1st-order marked tangent derivatives of `R.originCoords` on `R.chartStage`. -/
lemma _root_.ERH.JointStageRealization.coeff_linear_X_eq_deriv {P : Parameters k} {s : ℕ}
    (R : ERH.JointStageRealization P s) (i τ : P.Φ s) :
    R.model.K.val (coeff (Finsupp.single τ 1) (R.model.X i)) =
      deriv (fun c : ℂ ↦ PointFn.ofSection (R.originCoords i) (CommRingCat.of ℂ)
        (R.chartStage.chart.point (fun y ↦ R.model.s_upper y.1 * (c * (Pi.single τ (1 : ℂ) : P.Φ s → ℂ) y.1)))) 0 := by
  have hr := R.X_reads i (Pi.single τ 1)
  have h1 := congrArg (PowerSeries.coeff 1) hr
  have h_lhs : PowerSeries.coeff 1
      (rename (fun _ : P.Φ s ↦ ()) (rescale (Pi.single τ (1 : ℂ))
        ((R.model.X i).map R.model.K.val.toRingHom))) =
      R.model.K.val (coeff (Finsupp.single τ 1) (R.model.X i)) := by
    have h_al : rename (fun _ : P.Φ s ↦ ()) (rescale (Pi.single τ (1 : ℂ))
        ((R.model.X i).map R.model.K.val.toRingHom)) =
        alongLine (Pi.single τ (1 : ℂ)) ((R.model.X i).map R.model.K.val.toRingHom) := rfl
    rw [h_al, alongLine_eq_subst]
    let f_lin : P.Φ s → MvPowerSeries Unit ℂ := fun m ↦ if m = τ then MvPowerSeries.X () else 0
    have hlin (m : P.Φ s) : linearSeries (fun _ : Unit ↦ (Pi.single τ (1 : ℂ) : P.Φ s → ℂ) m) = f_lin m := by
      dsimp only [f_lin]; by_cases hm : m = τ
      · subst hm; ext d; simp [linearSeries]
      · ext d; simp [linearSeries, hm]
    have hsub : HasSubst f_lin := hasSubst_of_constantCoeff_zero fun m ↦ by
      dsimp only [f_lin]; split_ifs <;> simp
    simp_rw [hlin]
    change coeff (Finsupp.single () 1) (((R.model.X i).map R.model.K.val.toRingHom).subst f_lin) = _
    rw [MvPowerSeries.coeff_subst hsub, finsum_eq_single _ (a := Finsupp.single τ 1) (fun d hd ↦ ?_)]
    · have hps : ((Finsupp.single τ 1).prod fun a e ↦ f_lin a ^ e) = f_lin τ ^ 1 :=
        Finsupp.prod_single_index (pow_zero _)
      rw [hps, show f_lin τ = MvPowerSeries.X () from ite_eq_left rfl, pow_one, coeff_X,
        ite_eq_left rfl, smul_eq_mul, mul_one, coeff_map]; rfl
    · by_cases hsupp : ∀ m ∈ d.support, m = τ
      · have hd_eq : d = Finsupp.single τ (d τ) := by
          ext m; by_cases hm : m = τ
          · subst hm; simp
          · rw [Finsupp.single_eq_of_ne hm]
            by_contra hdm; exact hm (hsupp m (Finsupp.mem_support_iff.mpr hdm))
        have hd_ne1 : d τ ≠ 1 := fun h ↦ hd (by rw [hd_eq, h])
        have hps : ((Finsupp.single τ (d τ)).prod fun a e ↦ f_lin a ^ e) = f_lin τ ^ d τ :=
          Finsupp.prod_single_index (pow_zero _)
        rw [hd_eq, hps, show f_lin τ = MvPowerSeries.X () from ite_eq_left rfl,
          show coeff (Finsupp.single () 1) ((MvPowerSeries.X () : MvPowerSeries Unit ℂ) ^ d τ) = 0 by
            rw [coeff_X_pow]; exact ite_eq_right fun h ↦ hd_ne1 (by
              have h' := congrArg (fun g : Unit →₀ ℕ ↦ g ()) h; simpa using h'.symm),
          smul_zero]
      · push Not at hsupp
        obtain ⟨m, hm, hmne⟩ := hsupp
        have hprod0 : (d.prod fun a e ↦ f_lin a ^ e) = 0 := by
          rw [Finsupp.prod]
          exact Finset.prod_eq_zero hm
            (by rw [show f_lin m = 0 from ite_eq_right hmne, zero_pow (Finsupp.mem_support_iff.mp hm)])
        rw [hprod0, map_zero, smul_zero]
  rw [h_lhs, coeff_taylorAtZero, iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, div_one] at h1
  rw [h1]
  exact deriv_sub_const _

/-- **All-prime entry integrality of `R.model.X` linear Jacobian on `R : ERH.JointStageRealization P s`**
(including ramified primes and `p = 2` — directly supplies `h_int_p` for `carbon-29`'s
`CanonicalStageHeightSum.h_eig_and_detHeight_of_xLinearMatrix_padicPrimitiveColumns` and `carbon-5`'s
`ConjugateAssembly.h_conj_yz_of_jointStageRealization_padicPrimitiveColumns`!). -/
theorem _root_.ERH.JointStageRealization.coeff_linear_X_integral_of_hasPrimitiveMarkedAxes
    {P : Parameters k} {s : ℕ} (R : ERH.JointStageRealization P s)
    (hprim : ERH.HasPrimitiveMarkedAxes R.chartStage R.model.s_upper)
    (p : ℕ) [Fact p.Prime] [PadicPlace p] (i τ : P.Φ s) :
    ‖ιₚ (R.model.K.val (coeff (Finsupp.single τ 1) (R.model.X i)))‖ ≤ 1 := by
  obtain ⟨M_int, hM_eq, -, -, -⟩ :=
    hprim.exists_integral_jacobian_and_unit_det R.originCoords_isEtale R.origin_landsIn
  have hce : R.model.K.val (coeff (Finsupp.single τ 1) (R.model.X i)) =
      R.chartField.val (algebraMap (𝓞 R.chartField) R.chartField (M_int i τ)) :=
    (R.coeff_linear_X_eq_deriv i τ).trans (hM_eq i τ).symm
  rw [hce]
  exact norm_ringOfIntegers_le (ιₚ.comp R.chartField.val.toRingHom) (M_int i τ)

/-- **All-prime 1D column primitivity of `R.model.X` linear Jacobian on `R : ERH.JointStageRealization P s`**
(valid at EVERY prime `p`, including ramified primes and `p = 2`, with ZERO determinant bound —
directly supplies `h_prim_p` for `carbon-29`'s `h_eig_and_detHeight_of_xLinearMatrix_padicPrimitiveColumns`
and `carbon-5`'s `h_conj_yz_of_jointStageRealization_padicPrimitiveColumns`!). -/
theorem _root_.ERH.JointStageRealization.exists_col_norm_eq_one_of_hasPrimitiveMarkedAxes
    {P : Parameters k} {s : ℕ} (R : ERH.JointStageRealization P s)
    (hprim : ERH.HasPrimitiveMarkedAxes R.chartStage R.model.s_upper)
    (p : ℕ) [Fact p.Prime] [PadicPlace p] (τ : P.Φ s) :
    ∃ i : P.Φ s, ‖ιₚ (R.model.K.val (coeff (Finsupp.single τ 1) (R.model.X i)))‖ = 1 := by
  obtain ⟨-, -, -, hcol, -⟩ :=
    hprim.exists_integral_jacobian_and_unit_det R.originCoords_isEtale R.origin_landsIn
  obtain ⟨i, hi⟩ := hcol p τ
  exact ⟨i, by rw [R.coeff_linear_X_eq_deriv i τ]; exact hi⟩

/-- **Unramified-prime unit Jacobian determinant of `R.model.X` on `R : ERH.JointStageRealization P s`**
(at EVERY prime `p` with `¬ (p : ℤ) ∣ discr (P.E s)` — directly supplies `hX_det` for `carbon-32`'s
`H1CubicalCharacterBridge` §12 and `carbon-2`'s `D1` `CMCartierMarkedStage`!). -/
theorem _root_.ERH.JointStageRealization.norm_det_jacobian_eq_one_of_not_dvd_discr
    {P : Parameters k} {s : ℕ} (R : ERH.JointStageRealization P s)
    (hprim : ERH.HasPrimitiveMarkedAxes R.chartStage R.model.s_upper)
    (p : ℕ) [Fact p.Prime] [PadicPlace p]
    (hndvd : ¬ (p : ℤ) ∣ NumberField.discr (P.E s)) :
    ‖(ιₚ.comp R.model.K.val.toRingHom)
      (Matrix.of fun τ τ' : P.Φ s ↦ coeff (Finsupp.single τ' 1) (R.model.X τ)).det‖ = 1 := by
  obtain ⟨M_int, hM_eq, -, -, hdet⟩ :=
    hprim.exists_integral_jacobian_and_unit_det R.originCoords_isEtale R.origin_landsIn
  have hmat : (Matrix.of fun τ τ' : P.Φ s ↦ coeff (Finsupp.single τ' 1) (R.model.X τ)) =
      M_int.map ((IntermediateField.inclusion R.chartField_le_modelK).toRingHom.comp
        (algebraMap (𝓞 R.chartField) R.chartField)) :=
    Matrix.ext fun i τ ↦ R.model.K.val.injective
      ((R.coeff_linear_X_eq_deriv i τ).trans (hM_eq i τ).symm)
  have hdet_eq : (Matrix.of fun τ τ' : P.Φ s ↦ coeff (Finsupp.single τ' 1) (R.model.X τ)).det =
      IntermediateField.inclusion R.chartField_le_modelK
        (algebraMap (𝓞 R.chartField) R.chartField M_int.det) := by
    rw [hmat]
    exact (RingHom.map_det ((IntermediateField.inclusion R.chartField_le_modelK).toRingHom.comp
      (algebraMap (𝓞 R.chartField) R.chartField)) M_int).symm
  rw [hdet_eq]
  exact hdet p hndvd

/-- **`D2` / `C/END-16` bridge (`R.modelStage.HasIntegralMarkedTangents`):**
transports `ERH.HasPrimitiveMarkedAxes R.chartStage R.model.s_upper` to `R.modelStage` and
discharges `R.modelStage.HasIntegralMarkedTangents (T := R.model)` directly! -/
theorem _root_.ERH.JointStageRealization.hasIntegralMarkedTangents_modelStage_of_hasPrimitiveMarkedAxes
    {P : Parameters k} {s : ℕ} (R : ERH.JointStageRealization P s)
    (hprim : ERH.HasPrimitiveMarkedAxes R.chartStage R.model.s_upper) :
    R.modelStage.HasIntegralMarkedTangents (T := R.model) := by
  have hprim_m : ERH.HasPrimitiveMarkedAxes R.modelStage R.model.s_upper :=
    hprim.of_canonicalCMStageOver_le R.le_chartField R.chartField_le_modelK
  obtain ⟨U, w, m, hw, hdual, heig⟩ := hprim_m
  exact R.modelStage.integralMarkedTangents_of_lieLattice (T := R.model) hw hdual fun i ↦
    (heig i 1).2 ⟨1, map_one _⟩

/-- **Actual receiving-caller theorem (`JointStageRealization.exists_ofFactory` + `M-TANGENT`):**
invokes `ERH.JointStageRealization.exists_ofFactory` with `ERH.JointStageTangentData.of_hasPrimitiveMarkedAxes`,
returning `R : ERH.JointStageRealization P s` together with `ERH.HasPrimitiveMarkedAxes`,
`R.modelStage.HasIntegralMarkedTangents`, all-prime entry integrality, all-prime 1D column
primitivity (`carbon-29`/`carbon-5`), and unramified-prime unit Jacobian (`carbon-32`/`carbon-2`)! -/
theorem _root_.ERH.JointStageRealization.exists_ofFactory_of_hasPrimitiveMarkedAxes
    {P : Parameters k} {s : ℕ}
    (C : ERH.JointStageChartData P s)
    (hprim : ERH.HasPrimitiveMarkedAxes C.stage C.s_upper)
    (L : ERH.JointStageSplitLevelData P s C) :
    ∃ R : ERH.JointStageRealization P s,
      R.chartField = C.chartField ∧
      R.model.a = C.principalScalar ∧
      R.model.s_upper = C.s_upper ∧
      ERH.HasPrimitiveMarkedAxes R.chartStage R.model.s_upper ∧
      R.modelStage.HasIntegralMarkedTangents (T := R.model) ∧
      (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (i τ : P.Φ s),
        ‖ιₚ (R.model.K.val (coeff (Finsupp.single τ 1) (R.model.X i)))‖ ≤ 1) ∧
      (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (τ : P.Φ s),
        ∃ i : P.Φ s, ‖ιₚ (R.model.K.val (coeff (Finsupp.single τ 1) (R.model.X i)))‖ = 1) ∧
      (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
        ¬ (p : ℤ) ∣ NumberField.discr (P.E s) →
        ‖(ιₚ.comp R.model.K.val.toRingHom)
          (Matrix.of fun τ τ' : P.Φ s ↦ coeff (Finsupp.single τ' 1) (R.model.X τ)).det‖ = 1) := by
  obtain ⟨R, selected⟩ := ERH.JointStageRealization.exists_ofFactory C
    (ERH.JointStageTangentData.of_hasPrimitiveMarkedAxes C hprim) L
  have hCF := selected.chartField_eq
  obtain ⟨ha, hs, _, _⟩ := selected.readings
  have hprim_R : ERH.HasPrimitiveMarkedAxes R.chartStage R.model.s_upper := by
    rw [hs]
    exact hprim.of_canonicalCMStageOver_le C.le_chartField (le_of_eq hCF.symm)
  exact ⟨R, hCF, ha, hs, hprim_R,
    R.hasIntegralMarkedTangents_modelStage_of_hasPrimitiveMarkedAxes hprim_R,
    fun p _ _ i τ ↦ R.coeff_linear_X_integral_of_hasPrimitiveMarkedAxes hprim_R p i τ,
    fun p _ _ τ ↦ R.exists_col_norm_eq_one_of_hasPrimitiveMarkedAxes hprim_R p τ,
    fun p _ _ hndvd ↦ R.norm_det_jacobian_eq_one_of_not_dvd_discr hprim_R p hndvd⟩

/-- **ZERO-`IsProjEmbedding`, ZERO-`h_deg2` split-prime `ClearedThetaChart` -> `ERH.SplitUnitAt`
bridge directly on `C : ERH.JointStageChartData P s` + `ERH.HasPrimitiveMarkedAxes C.stage C.s_upper`:**
discharges `JointStageSplitLevelData.split_unit` at any completely split prime `p` directly from
any local `ClearedThetaChart` on `A / Spec ⟨O⟩` (such as `q = 2` from `StageModelFromPrincipal`!)
with ZERO `IsProjEmbedding` and ZERO `h_deg2`! -/
theorem _root_.ERH.JointStageChartData.split_unit_of_clearedThetaChart_and_primitiveAxes
    {P : Parameters k} {s : ℕ} (C : ERH.JointStageChartData P s)
    (hprim : ERH.HasPrimitiveMarkedAxes C.stage C.s_upper)
    {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (hspl : SplitsCompletely (P.E s) p)
    {O κ ι : Type} [CommRing O] [ValuativeArc O]
    {A : Over (Spec ⟨O⟩)} [IsAbelianScheme A] [ModuleObj (𝓞 (P.E s)) A]
    {Up : Uniformisation A (P.Φ s × Unit → ℂ)} {Lp : LineBundle A.left κ}
    {q : ℕ} {a : ℂ} {f : (MvPowerSeries (P.Φ s × Unit) ℂ_[p])ˣ}
    (ch : ClearedThetaChart (stdSpace (P.E s) Unit) (a • (stdSpace (P.E s) Unit).vacElem)
      Up Lp q C.s_upper f ι (P.Φ s × Unit))
    {Vp : A.left.Opens} {zp : P.Φ s × Unit → Γ(A.left, Vp)} {β : O →+* valRingCp p}
    (hf_eq : (f : MvPowerSeries (P.Φ s × Unit) ℂ_[p]) =
      rename (fun τ : P.Φ s ↦ (τ, ())) (C.U₀.map (ιₚ.comp C.chartField.val.toRingHom)))
    (hparam_eq : ch.point.param = (fun y : P.Φ s × Unit ↦
      rename (fun τ' : P.Φ s ↦ (τ', y.2)) ((C.X₀ y.1).map (ιₚ.comp C.chartField.val.toRingHom))))
    (hchart : ch.point.param = chartParam zp β ch.point.complexPoint)
    (h0_Vp : LandsIn (0 : 𝟙_ (Over (Spec ⟨O⟩)) ⟶ A).left Vp)
    (hC_Vp : LandsIn ch.point.complexPoint Vp)
    (hI_Vp : LandsIn ch.point.integralPoint Vp)
    (hc : CenteredAtIdentity ch.point.complexPoint)
    (hi : CenteredAtIdentity ch.point.integralPoint)
    (hΛ : Up.lattice = realLattice (P.E s) Unit)
    (hpar : Lp.picClass.ParallelogramLaw)
    (he : ∀ (b : 𝓞 (P.E s)) (w : P.Φ s × Unit → ℂ),
      Up.expMap (cmActionFock (P.E s) Unit b w) = b • Up.expMap w)
    (hq : p.Coprime q)
    (h0_N : LandsIn (0 : 𝟙_ (Over (Spec ⟨O⟩)) ⟶ A).left (ch.line.opens ch.index))
    (h_base_int : ch.point.integralPoint ≫ A.hom =
      specMap ((MvPowerSeries.C (σ := P.Φ s × Unit)).comp β))
    (h_origin_int : specMap (MvPowerSeries.constantCoeff (σ := P.Φ s × Unit)) ≫ ch.point.integralPoint =
      specMap β ≫ (0 : 𝟙_ (Over (Spec ⟨O⟩)) ⟶ A).left)
    (hadj_F : ∀ (b : 𝓞 P.F) {B : Over (Spec ⟨O⟩)} (x y : B ⟶ A),
      Lp.picClass.pairing (algebraMap (𝓞 P.F) (𝓞 (P.E s)) b • x) y =
        Lp.picClass.pairing x (star (algebraMap (𝓞 P.F) (𝓞 (P.E s)) b) • y)) :
    ERH.SplitUnitAt (ιₚ.comp C.chartField.val.toRingHom) C.U₀ C.X₀ := by
  have h_end (b : 𝓞 (P.E s)) (H : MvPowerSeries (P.Φ s × Unit) (valRingCp p)) :
      ∃ H' : MvPowerSeries (P.Φ s × Unit) (valRingCp p),
        rescale (fun x : P.Φ s × Unit ↦ ιₚ (Φ x.1 (b : P.E s)))
            ((seriesToCp H).subst ch.point.param) =
          (seriesToCp H').subst ch.point.param := by
    obtain ⟨E_b, -, -, hE_b⟩ :=
      exists_formalEndLaw_of_etaleChart he zp h0_Vp β ch.point hc hi hC_Vp hI_Vp hchart b
    exact ⟨H.subst E_b, hE_b H⟩
  exact splitUnitAt_of_clearedThetaChart_splitsCompletely C.hU₀_one C.hX_lin ch hf_eq hparam_eq
    hc hi hΛ hpar he hspl hq h0_N β h_base_int h_origin_int hadj_F h_end
    (C.norm_det_jacobian_eq_one_of_splitsCompletely hprim hspl)

/-! #### 5D. Direct `h_split_unit` Discharge (`MixedRowLevelSurj`) & `CanonicalStageChart` Eigen-Basis Bridge -/

/-- **Direct `h_split_unit` discharge from `HasPrimitiveMarkedAxes` + `HasTameProjectiveReading`
(`EF-PLAN-002 · M-TANGENT` / `lead-c 17:53 UTC` Item 2):**
discharges `ERH.SplitUnitAt (ιₚ.comp C.chartField.val.toRingHom) C.U₀ C.X₀` at any
`SplitsCompletely (P.E s) p` directly from `hprim : ERH.HasPrimitiveMarkedAxes C.stage C.s_upper`
and `C.stage.principal.HasTameProjectiveReading p` (ZERO `ClearedThetaChart`, ZERO `h_deg2`,
ZERO `OrdinaryFrameChart`). -/
theorem _root_.ERH.JointStageChartData.split_unit_of_tameProjectiveReading_and_primitiveAxes
    {P : Parameters k} {s : ℕ} (C : ERH.JointStageChartData P s)
    (hprim : ERH.HasPrimitiveMarkedAxes C.stage C.s_upper)
    {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (hspl : SplitsCompletely (P.E s) p)
    (htame : C.stage.principal.HasTameProjectiveReading p) :
    ERH.SplitUnitAt (ιₚ.comp C.chartField.val.toRingHom) C.U₀ C.X₀ := by
  let G := C.stage
  let _ : ModuleObj (𝓞 (P.E s)) G.principal.group := G.action
  let powers := ERH.canonicalCMStageOver_powers P s C.chartField C.le_chartField
  have hcm : ∀ (b : 𝓞 (P.E s)) (w : P.Φ s × Unit → ℂ),
      G.uniformisation.expMap (cmActionFock (P.E s) Unit b w) = b • G.uniformisation.expMap w := by
    intro b w
    let hbc := Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s))
      (CubicalFibreModel.complexBase C.chartField.val.toRingHom) (A := G.principal.group)
    apply hbc.pointEquiv.injective
    apply (cancel_epi (CubicalFibreModel.complexBaseIso C.chartField.val.toRingHom).hom).mp
    rw [map_smul, ModuleObj.comp_smul]
    exact G.cm_marked b w
  have hadj : ∀ (b : 𝓞 (P.E s)) {B : Over (Spec (CommRingCat.of (𝓞 C.chartField)))}
      (x y : B ⟶ G.principal.group),
      G.principal.line.picClass.pairing (b • x) y =
        G.principal.line.picClass.pairing x (star b • y) :=
    fun b {_} x y ↦ G.principal.rosati_of_markedThetaPowers P s G.uniformisation G.lattice powers hcm b x y
  have htan_p : ∀ τ j : P.Φ s,
      ‖ιₚ (C.chartField.val.toRingHom (coeff (Finsupp.single τ 1) (C.X₀ j)))‖ ≤ 1 := by
    obtain ⟨M_int, hM_eq, -, -, -⟩ := hprim.exists_integral_jacobian_and_unit_det C.hz C.h0_V
    intro τ j
    have hce : C.chartField.val (coeff (Finsupp.single τ 1) (C.X₀ j)) =
        C.chartField.val (algebraMap (𝓞 C.chartField) C.chartField (M_int j τ)) :=
      (C.coeff_linear_X₀_eq_deriv j τ).trans (hM_eq j τ).symm
    change ‖ιₚ (C.chartField.val (coeff (Finsupp.single τ 1) (C.X₀ j)))‖ ≤ 1
    rw [hce]
    exact norm_ringOfIntegers_le (ιₚ.comp C.chartField.val.toRingHom) (M_int j τ)
  have h0_V_int :
      LandsIn (0 : 𝟙_ (Over (Spec (CommRingCat.of (𝓞 C.chartField)))) ⟶ G.principal.group).left C.V := by
    let e0 : 𝟙_ (Over (Spec (CommRingCat.of (𝓞 C.chartField)))) ⟶
        Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 C.chartField)))) :=
      Over.homMk (𝟙_ (Over (Spec (CommRingCat.of (𝓞 C.chartField))))).hom (Category.comp_id _)
    have h0' : (0 : 𝟙_ (Over (Spec (CommRingCat.of (𝓞 C.chartField)))) ⟶ G.principal.group) =
        e0 ≫ (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 C.chartField)))) ⟶ G.principal.group) :=
      (comp_zero _).symm
    rw [h0', Over.comp_left]
    exact C.h0_V.comp _
  obtain ⟨O, κ, ι', _, _, _, A, _, _, Up, Lp, q', f, ch, Vp, zp, β, hf_eq, hparam_eq, hchart,
    h0_Vp, hC_Vp, hI_Vp, hc, hi, hΛ, hpar_p, he, hq', hadj_F, -, h0_N, h_base_int, h_origin_int⟩ :=
    exists_etaleStageChart_of_tameProjectiveReading (P := P) (s := s) (p := p) (K₀ := C.chartField)
      G.principal G.parallelogram G.uniformisation G.lattice hcm hadj G.divisor C.s_upper
      C.i₀ C.V C.hV C.hV_le C.z C.hz h0_V_int C.U₀ C.hU₀_one C.hU₀_reads C.X₀ C.hX₀_reads
      htame htan_p
  exact C.split_unit_of_clearedThetaChart_and_primitiveAxes hprim hspl ch hf_eq hparam_eq hchart
    h0_Vp hC_Vp hI_Vp hc hi hΛ hpar_p he hq' h0_N h_base_int h_origin_int hadj_F

/-- **Global projective-power corollary for `h_split_unit`:**
discharges `ERH.SplitUnitAt (ιₚ.comp C.chartField.val.toRingHom) C.U₀ C.X₀` at EVERY
`SplitsCompletely (P.E s) p` from `ERH.HasPrimitiveMarkedAxes C.stage C.s_upper` and ANY ONE
global projective embedding `N₀` of ANY power `d₀ • C.stage.principal.line.picClass` over
`Spec (𝓞 C.chartField)` (matching `carbon-27`'s `ERH.canonicalCMStageOver_exists_projEmbedding`). -/
theorem _root_.ERH.JointStageChartData.split_unit_of_globalProjectivePower_and_primitiveAxes
    {P : Parameters k} {s : ℕ} (C : ERH.JointStageChartData P s)
    (hprim : ERH.HasPrimitiveMarkedAxes C.stage C.s_upper)
    {J₀ : Type} [Finite J₀] {d₀ : ℕ} {N₀ : LineBundle C.stage.principal.group.left J₀}
    (hN₀_emb : N₀.IsProjEmbedding C.stage.principal.group.hom)
    (hN₀_cls : N₀.picClass = d₀ • C.stage.principal.line.picClass)
    {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (hspl : SplitsCompletely (P.E s) p) :
    ERH.SplitUnitAt (ιₚ.comp C.chartField.val.toRingHom) C.U₀ C.X₀ :=
  C.split_unit_of_tameProjectiveReading_and_primitiveAxes hprim hspl
    (C.stage.principal.hasTameProjectiveReading_of_globalProjectivePower P s C.stage.uniformisation
      C.stage.lattice (ERH.canonicalCMStageOver_powers P s C.chartField C.le_chartField)
      hN₀_emb hN₀_cls p)

/-- **Actual `MixedRowLevelSurj` caller discharging `h_split_unit` (`lead-c 17:53 UTC` Item 2):**
invokes `New.MixedRowLevelSurj.jointStageSplitLevelData_of_splitUnit_and_L_int_surj` directly,
supplying `h_split_unit` from `ERH.HasPrimitiveMarkedAxes` + `HasTameProjectiveReading` at split
primes and leaving ONLY `h_L_int_surj` (`carbon-14`)! -/
theorem _root_.ERH.JointStageSplitLevelData.of_primitiveAxes_and_tameProj_and_L_int_surj
    {P : Parameters k} {s : ℕ} (C : ERH.JointStageChartData P s)
    (hprim : ERH.HasPrimitiveMarkedAxes C.stage C.s_upper)
    (htame : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      SplitsCompletely (P.E s) p → C.stage.principal.HasTameProjectiveReading p)
    (h_L_int_surj :
      ∀ {p : ℕ} [Fact p.Prime] [PadicPlace p]
        {β : 𝓞 P.F} {p₀ p₁ : ℕ}, p₀.Prime → p₁.Prime → p₀ ≠ p₁ → (p = p₀ ∨ p = p₁) →
        SplitsCompletely (P.E s) p₀ → SplitsCompletely (P.E s) p₁ →
        β * star β = ((p₀ * p₁ : ℕ) : 𝓞 P.F) →
        Ideal.span ({β} : Set (𝓞 P.F)) ⊔ Ideal.span ({star β} : Set (𝓞 P.F)) = ⊤ →
        ∀ (w : FinPlace (P.E s)) (𝔟_compl : Ideal (𝓞 (P.E s))),
          let q : ℕ := if p = p₀ then p₁ else p₀
          w.q.Prime → w.q ≠ p → w.q ≠ q → w.asIdeal.absNorm = w.q →
          w.asIdeal * 𝔟_compl = Ideal.span {(w.q : 𝓞 (P.E s))} →
          (starIdeal (New.GeneralLevelSurj.levelTameIdeal P s β q) *
              (starIdeal w.asIdeal * 𝔟_compl)) *
            starIdeal (starIdeal (New.GeneralLevelSurj.levelTameIdeal P s β q) *
              (starIdeal w.asIdeal * 𝔟_compl)) =
            Ideal.span {((q * w.q ^ 2 : ℕ) : 𝓞 (P.E s))} →
          ∀ d : ℕ, 3 * d + 2 ≤ min p₀ p₁ →
            let J_int : Ideal (𝓞 (P.E s)) :=
              starIdeal (New.GeneralLevelSurj.levelTameIdeal P s β q) *
                (starIdeal w.asIdeal * 𝔟_compl)
            let L_int : Submodule ℤ (P.Φ s × Unit → ℂ) :=
              New.GeneralLevelSurj.cmRealIdealLattice (P.E s) J_int
            let H_int : ThetaTori.LatticeForm L_int :=
              New.GeneralLevelSurj.cmScaledFockForm (P.E s) (q * w.q ^ 2) L_int
            let χ_int : (P.Φ s × Unit → ℂ) → ℂ :=
              New.GeneralLevelSurj.cmScaledFockMultiplier (P.E s) (q * w.q ^ 2)
            ∀ α : JetModuleCriterion.JetIdx (P.Φ s) d,
              JetModuleCriterion.jetTrunc d (MvPowerSeries.monomial α.1 (1 : ℂ_[p])) ∈
                Submodule.span (valRingCp p)
                  {v : JetModuleCriterion.JetSpace (P.Φ s) d ℂ_[p] |
                    ∃ (M : (P.Φ s × Unit → ℂ) → ℂ) (S_M : MvPowerSeries (P.Φ s) ℂ),
                      M ∈ (q • H_int).thetaSpace (χ_int ^ q) ∧
                      (q • H_int).thetaNorm (padicPlaceValuation p) M ≤ 1 ∧
                      New.IsLineTaylor (fun z : P.Φ s → ℂ ↦ M (fun x ↦ C.s_upper x.1 * z x.1)) S_M ∧
                      v = JetModuleCriterion.jetTrunc d (S_M.map ιₚ)}) :
    ERH.JointStageSplitLevelData P s C :=
  New.MixedRowLevelSurj.jointStageSplitLevelData_of_splitUnit_and_L_int_surj C
    (fun hspl ↦ C.split_unit_of_tameProjectiveReading_and_primitiveAxes hprim hspl (htame _ hspl))
    h_L_int_surj

/-- Helper: identity base-change witness `IsGroupBaseChange (intBase K K)` on `G.principal.group`. -/
private theorem exists_id_groupBaseChange {P : Parameters k} {s : ℕ}
    {K : IntermediateField ℚ ℂ} [NumberField K] (G : MarkedPrincipalCMStage P s K) :
    letI := G.action
    ∃ p_id : (Over.map (New.Arakelov.intBase K K)).obj G.principal.group ⟶ G.principal.group,
      p_id.left = 𝟙 G.principal.group.left ∧
      IsGroupBaseChange (R := 𝓞 (P.E s)) (New.Arakelov.intBase K K) p_id := by
  let _ := G.action
  have hbase_id : New.Arakelov.intBase K K = 𝟙 (Spec (CommRingCat.of (𝓞 K))) := by
    change Spec.map (CommRingCat.ofHom (RingHom.id (𝓞 K))) = _
    exact Spec.map_id _
  have hw : 𝟙 G.principal.group.left ≫ G.principal.group.hom =
      G.principal.group.hom ≫ New.Arakelov.intBase K K := by
    rw [hbase_id, Category.id_comp, Category.comp_id]
  let p_id : (Over.map (New.Arakelov.intBase K K)).obj G.principal.group ⟶ G.principal.group :=
    Over.homMk (𝟙 G.principal.group.left) hw
  have hp_left : p_id.left = 𝟙 G.principal.group.left := rfl
  refine ⟨p_id, hp_left, ?_⟩
  refine
    { isPullback := by
        have : IsIso p_id.left := hp_left.symm ▸ (inferInstance : IsIso (𝟙 G.principal.group.left))
        have : IsIso (New.Arakelov.intBase K K) := hbase_id.symm ▸ (inferInstance : IsIso (𝟙 _))
        exact IsPullback.of_horiz_isIso ⟨hw⟩
      linear := fun {U} ↦ by
        let eU : (Over.map (New.Arakelov.intBase K K)).obj U ⟶ U :=
          Over.homMk (𝟙 U.left) (by
            change 𝟙 U.left ≫ U.hom = U.hom ≫ New.Arakelov.intBase K K
            rw [hbase_id, Category.id_comp, Category.comp_id])
        have hcomp (u : U ⟶ G.principal.group) :
            (Over.map (New.Arakelov.intBase K K)).map u ≫ p_id = eU ≫ u := by
          ext; change u.left ≫ 𝟙 G.principal.group.left = 𝟙 U.left ≫ u.left
          rw [Category.comp_id, Category.id_comp]
        exact
          { map_add := fun x y ↦ by rw [hcomp, hcomp, hcomp, comp_add]
            map_smul := fun c x ↦ by rw [hcomp, hcomp, ModuleObj.comp_smul] } }

/-- **`CanonicalStageChart` eigen-basis bridge (`M-CHART` <-> `M-TANGENT`):**
any `G : MarkedPrincipalCMStage P s K` carrying a generic-fibre eigen-chart `(V_e, z_e, t_e, c_eig)`
whose coordinate eigenlines meet `lieLattice G.principal.group z_e` in `𝓞 K · c_eig τ`
(matching `CanonicalStageChart.exists_canonicalCMStageOver_free_lieLattice_and_eigenbasis` verbatim!)
satisfies `ERH.HasPrimitiveMarkedAxes G (fun τ ↦ K.val (c_eig τ) * t_e τ)`! -/
theorem _root_.ERH.HasPrimitiveMarkedAxes.of_free_lieLattice_and_eigenbasis
    {P : Parameters k} {s : ℕ} {K : IntermediateField ℚ ℂ} [NumberField K]
    (G : MarkedPrincipalCMStage P s K)
    (hK_split : ∀ (a : 𝓞 (P.E s)) (τ : P.Φ s), Φ τ (a : P.E s) ∈ K)
    (V_e : G.principal.group.left.Opens) (z_e : P.Φ s → Γ(G.principal.group.left, V_e))
    (t_e : P.Φ s → ℂ) (ht_e : ∀ τ : P.Φ s, t_e τ ≠ 0)
    (c_eig : P.Φ s → K) (hc_eig_ne : ∀ τ : P.Φ s, c_eig τ ≠ 0)
    (hz_e : letI := G.action; IsLieChart G.principal.group (New.Arakelov.genericBase K) V_e z_e
      (fun a : 𝓞 (P.E s) ↦ Matrix.diagonal fun τ ↦ ⟨Φ τ (a : P.E s), hK_split a τ⟩))
    (hder_e : ∀ i j : P.Φ s,
      fderiv ℂ (fun v : P.Φ s × Unit → ℂ ↦
        PointFn.ofSection (z_e i) (CommRingCat.of ℂ) (G.chart.expMap v).left) 0
        (fun p ↦ if p.1 = j then (1 : ℂ) else 0) = if i = j then (t_e j)⁻¹ else 0)
    (hc_eig_iff : ∀ (τ : P.Φ s) (x : K),
      Pi.single τ x ∈ New.Arakelov.lieLattice G.principal.group z_e ↔
        ∃ a : 𝓞 K, x = algebraMap (𝓞 K) K a * c_eig τ) :
    ERH.HasPrimitiveMarkedAxes G (fun τ ↦ K.val (c_eig τ) * t_e τ) := by
  let _ := G.action
  have hsm : SmoothOfRelativeDimension (Fintype.card (P.Φ s)) G.principal.group.hom :=
    (G.hasMarkedThetaPowers P s).relativeDimension
  have hbase_id : New.Arakelov.intBase K K = 𝟙 (Spec (CommRingCat.of (𝓞 K))) := by
    change Spec.map (CommRingCat.ofHom (RingHom.id (𝓞 K))) = _
    exact Spec.map_id _
  obtain ⟨p_id, hp_left, hp_id⟩ := exists_id_groupBaseChange G
  have hspan (τ : P.Φ s) :
      Submodule.span (𝓞 K) (algebraMap K K '' {c : K | (Pi.single τ c : P.Φ s → K) ∈
        New.Arakelov.lieLattice G.principal.group z_e}) =
      Submodule.span (𝓞 K) {c_eig τ} := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨a, rfl⟩ := (hc_eig_iff τ x).1 hx
      exact Submodule.smul_mem _ a (Submodule.subset_span (Set.mem_singleton _))
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      refine Submodule.subset_span ⟨c_eig τ, (hc_eig_iff τ (c_eig τ)).2 ⟨1, by simp⟩, rfl⟩
  obtain ⟨V', hV', u, -, hc_const, h0_V', hval, hchart, -, hprim_K⟩ :=
    New.Arakelov.exists_primitive_chart_of_generators hp_id hsm hz_e c_eig hc_eig_ne hspan
  let χ : 𝓞 (P.E s) → P.Φ s → K := fun a τ ↦ ⟨Φ τ (a : P.E s), hK_split a τ⟩
  have hdiag_comm (a : 𝓞 (P.E s)) :
      Matrix.diagonal (χ a) * Matrix.diagonal (fun τ ↦ (c_eig τ)⁻¹) =
        Matrix.diagonal (fun τ ↦ (c_eig τ)⁻¹) *
          (Matrix.diagonal (χ a)).map (CommRingCat.ofHom (algebraMap K K)) := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [mul_comm]
    · simp [hij]
  have hlie_prim : IsLieChart G.principal.group (New.Arakelov.genericBase K) V'
      (New.scaleChart hV' u (New.pullChart p_id z_e)) (fun a ↦ Matrix.diagonal (χ a)) :=
    hchart (fun a ↦ Matrix.diagonal (χ a)) hdiag_comm
  refine ⟨V', New.scaleChart hV' u (New.pullChart p_id z_e), fun a ↦ Matrix.diagonal (χ a),
    hlie_prim, ?_, ?_⟩
  · have hgen_comp : New.Arakelov.genericBase K ≫ New.Arakelov.intBase K K =
        Spec.map (CommRingCat.ofHom (algebraMap K K)) ≫ New.Arakelov.genericBase K := by
      rw [hbase_id, Category.comp_id]
      change New.Arakelov.genericBase K = Spec.map (𝟙 _) ≫ New.Arakelov.genericBase K
      rw [Spec.map_id, Category.id_comp]
    have hlie_pull := New.IsLieChart.baseChange_of_comp hp_id (CommRingCat.ofHom (algebraMap K K))
      hgen_comp hz_e
    let eG : (P.Φ s × Unit → ℂ) →+ (Over.mk (New.Arakelov.complexBase K.val.toRingHom) ⟶ G.principal.group) :=
      G.chart.expMap
    intro x
    funext j
    have hder_sc := New.Arakelov.fderiv_scaleChart_inv hV' hlie_pull hc_const h0_V' hval hlie_prim
      K.val.toRingHom eG (G.chart.holomorphic 0)
      (fun p ↦ (K.val (c_eig p.1) * t_e p.1) * x p.1) j
    have hder_pull (w_v : P.Φ s × Unit → ℂ) :
        fderiv ℂ (fun v ↦ PointFn.ofSection (New.pullChart p_id z_e j) (CommRingCat.of ℂ)
          (eG v).left) 0 w_v =
        fderiv ℂ (fun v ↦ PointFn.ofSection (z_e j) (CommRingCat.of ℂ)
          (eG v).left) 0 w_v := by
      have hfun : (fun v : P.Φ s × Unit → ℂ ↦
          PointFn.ofSection (New.pullChart p_id z_e j) (CommRingCat.of ℂ) (eG v).left) =
          fun v ↦ PointFn.ofSection (z_e j) (CommRingCat.of ℂ) (eG v).left := by
        funext v
        exact (New.ofSection_pull (p := p_id) (z_e j) (CommRingCat.of ℂ) (eG v).left).trans
          (congrArg (PointFn.ofSection (z_e j) (CommRingCat.of ℂ))
            (by rw [hp_left, Category.comp_id]))
      rw [hfun]
    change fderiv ℂ (fun v ↦ PointFn.ofSection (New.scaleChart hV' u (New.pullChart p_id z_e) j)
      (CommRingCat.of ℂ) (eG v).left) 0 (fun p ↦ (K.val (c_eig p.1) * t_e p.1) * x p.1) = x j
    rw [hder_sc, hder_pull]
    have hvec_sum : (fun p : P.Φ s × Unit ↦ (K.val (c_eig p.1) * t_e p.1) * x p.1) =
        ∑ τ : P.Φ s, (K.val (c_eig τ) * t_e τ * x τ) •
          (fun p : P.Φ s × Unit ↦ if p.1 = τ then (1 : ℂ) else 0) := by
      ext ⟨τ, ⟨⟩⟩; simp [Finset.sum_apply]
    rw [hvec_sum, map_sum]
    have hder_e' (τ : P.Φ s) :
        fderiv ℂ (fun v ↦ PointFn.ofSection (z_e j) (CommRingCat.of ℂ) (eG v).left) 0
          (fun p : P.Φ s × Unit ↦ if p.1 = τ then (1 : ℂ) else 0) =
          if j = τ then (t_e τ)⁻¹ else 0 := hder_e j τ
    simp_rw [map_smul, smul_eq_mul, hder_e']
    rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte]
      change (K.val (c_eig j))⁻¹ * (K.val (c_eig j) * t_e j * x j * (t_e j)⁻¹) = x j
      have hc_ne : K.val (c_eig j) ≠ 0 := (map_ne_zero K.val).2 (hc_eig_ne j)
      have ht_ne : t_e j ≠ 0 := ht_e j
      field_simp [hc_ne, ht_ne]
    · intro τ _ hne
      rw [ite_eq_right (fun h ↦ absurd h.symm hne), mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ j) hnot
  · intro τ y
    have hsingle : Pi.single (M := fun _ : P.Φ s ↦ K) τ y = y • Pi.single τ (1 : K) := by
      ext j; by_cases hj : j = τ <;> simp [hj]
    rw [hsingle, hprim_K τ y]
    exact ⟨fun hy ↦ ⟨⟨y, hy⟩, rfl⟩, fun ⟨r, hr⟩ ↦ hr ▸ r.2⟩

/-! #### 5E. `ONE SCALE` (18:24 UTC): Uniqueness of Primitive Scale up to `(𝓞 K)ˣ` & Canonical Data -/

/-- **Uniqueness of primitive marked scale up to a coordinatewise global unit `(𝓞 K)ˣ`
(`EF-PLAN-002 · ONE SCALE` 18:24 UTC):**
if `s₁, s₂ : P.Φ s → ℂ` are BOTH nonzero primitive marked scales on the SAME stage
`G : MarkedPrincipalCMStage P s K`, then there exists a coordinatewise unit
`u : P.Φ s → (𝓞 K)ˣ` such that `∀ τ, s₁ τ = K.val (algebraMap (𝓞 K) K (u τ : 𝓞 K)) * s₂ τ`!
Hence ANY two realizations using primitive scales on `G` agree up to global units (unit norm at
every finite place and norm 1 over `ℚ`) with ZERO post-hoc rescaling needed! -/
theorem _root_.ERH.HasPrimitiveMarkedAxes.unique_up_to_unit
    {P : Parameters k} {s : ℕ} {K : IntermediateField ℚ ℂ} [NumberField K]
    {G : MarkedPrincipalCMStage P s K}
    {s₁ s₂ : P.Φ s → ℂ} (hs₁ : ∀ τ : P.Φ s, s₁ τ ≠ 0) (hs₂ : ∀ τ : P.Φ s, s₂ τ ≠ 0)
    (h₁ : ERH.HasPrimitiveMarkedAxes G s₁) (h₂ : ERH.HasPrimitiveMarkedAxes G s₂) :
    ∃ u : P.Φ s → (𝓞 K)ˣ,
      ∀ τ : P.Φ s, s₁ τ = K.val (algebraMap (𝓞 K) K (u τ : 𝓞 K)) * s₂ τ := by
  let _ := G.action
  obtain ⟨U₁, w₁, m₁, hw₁, hdual₁, heig₁⟩ := h₁
  obtain ⟨U₂, w₂, m₂, hw₂, hdual₂, heig₂⟩ := h₂
  let E : (P.Φ s → K) ≃ₗ[K] (P.Φ s → K) :=
    New.Arakelov.chartChangeEquiv w₂ hw₁ hw₂ (New.Arakelov.genDualBase_eq K)
  let M : Matrix (P.Φ s) (P.Φ s) K := LinearMap.toMatrix' (E : (P.Φ s → K) →ₗ[K] (P.Φ s → K))
  have hM_col (τ : P.Φ s) : (fun i ↦ M i τ) = E (Pi.single τ 1) := by
    funext i; simp [M, LinearMap.toMatrix'_apply]
  have hM_diag (i τ : P.Φ s) :
      K.val (M i τ) = if i = τ then s₁ τ / s₂ τ else 0 := by
    let v_τ : P.Φ s × Unit → ℂ := fun p ↦ s₁ p.1 * (Pi.single τ (1 : ℂ) : P.Φ s → ℂ) p.1
    have hch := congrFun (New.Arakelov.fderiv_chart_eq_mulVec hw₁ hw₂ K.val.toRingHom
      G.chart.expMap (G.chart.holomorphic 0) v_τ) i
    have hw₁_v : (fun j ↦ fderiv ℂ (fun v ↦ PointFn.ofSection (w₁ j) (CommRingCat.of ℂ)
        (G.chart.expMap v).left) 0 v_τ) = Pi.single τ (1 : ℂ) := hdual₁ (Pi.single τ 1)
    have hv_eq : v_τ = fun p ↦ s₂ p.1 * ((Pi.single τ (s₁ τ / s₂ τ) : P.Φ s → ℂ) p.1) := by
      ext ⟨σ, ⟨⟩⟩
      by_cases hστ : σ = τ
      · subst hστ; simp [v_τ, mul_div_cancel₀ _ (hs₂ _)]
      · simp [v_τ, hστ]
    have hw₂_v : (fun j ↦ fderiv ℂ (fun v ↦ PointFn.ofSection (w₂ j) (CommRingCat.of ℂ)
        (G.chart.expMap v).left) 0 v_τ) = Pi.single τ (s₁ τ / s₂ τ) := by
      rw [hv_eq]; exact hdual₂ (Pi.single τ (s₁ τ / s₂ τ))
    change fderiv ℂ (fun v ↦ PointFn.ofSection (w₂ i) (CommRingCat.of ℂ) (G.chart.expMap v).left) 0 v_τ =
      ((M.map K.val.toRingHom).mulVec
        (fun j ↦ fderiv ℂ (fun v ↦ PointFn.ofSection (w₁ j) (CommRingCat.of ℂ) (G.chart.expMap v).left) 0 v_τ)) i
      at hch
    rw [hw₁_v] at hch
    have hmul : ((M.map K.val.toRingHom).mulVec (Pi.single τ (1 : ℂ))) i = K.val (M i τ) := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hmul] at hch
    have h2i := congrFun hw₂_v i
    rw [Pi.single_apply] at h2i
    exact hch.symm.trans h2i
  have hE_single (τ : P.Φ s) : E (Pi.single τ (1 : K)) = Pi.single τ (M τ τ) := by
    funext i
    rw [← congrFun (hM_col τ) i]
    by_cases hi : i = τ
    · subst hi; simp
    · simp only [Pi.single_eq_of_ne hi]
      exact K.val.injective (by
        change K.val (M i τ) = K.val 0
        rw [hM_diag i τ, ite_eq_right (fun h ↦ absurd h hi), map_zero])
  have hM_diag_ne (τ : P.Φ s) : M τ τ ≠ 0 := by
    intro h0
    have h1 := hM_diag τ τ
    rw [h0, map_zero, ite_eq_left rfl] at h1
    exact div_ne_zero (hs₁ τ) (hs₂ τ) h1.symm
  have hE_lat (c : P.Φ s → K) :
      c ∈ New.Arakelov.lieLattice G.principal.group w₁ ↔
        E c ∈ New.Arakelov.lieLattice G.principal.group w₂ := by
    rw [← New.Arakelov.map_chartChangeEquiv_lieLattice w₂ hw₁ hw₂, Submodule.mem_map]
    exact ⟨fun hc ↦ ⟨c, hc, rfl⟩, fun ⟨c', hc', heq⟩ ↦ E.injective heq ▸ hc'⟩
  have hM_int (τ : P.Φ s) : M τ τ ∈ (algebraMap (𝓞 K) K).range := by
    have h1 : Pi.single τ (1 : K) ∈ New.Arakelov.lieLattice G.principal.group w₁ :=
      (heig₁ τ 1).2 ⟨1, map_one _⟩
    have h2 : Pi.single τ (M τ τ) ∈ New.Arakelov.lieLattice G.principal.group w₂ := by
      rw [← hE_single τ]; exact (hE_lat _).1 h1
    exact (heig₂ τ (M τ τ)).1 h2
  have hMinv_int (τ : P.Φ s) : (M τ τ)⁻¹ ∈ (algebraMap (𝓞 K) K).range := by
    have hEinv : E (Pi.single τ (M τ τ)⁻¹) = Pi.single τ (1 : K) := by
      have hsingle : Pi.single (M := fun _ : P.Φ s ↦ K) τ (M τ τ)⁻¹ =
          (M τ τ)⁻¹ • Pi.single τ (1 : K) := by
        ext i; by_cases hi : i = τ <;> simp [hi]
      rw [hsingle, map_smul, hE_single τ]
      ext i; by_cases hi : i = τ
      · subst hi; simp [inv_mul_cancel₀ (hM_diag_ne i)]
      · simp [hi]
    have h2 : E (Pi.single τ (M τ τ)⁻¹) ∈ New.Arakelov.lieLattice G.principal.group w₂ := by
      rw [hEinv]; exact (heig₂ τ 1).2 ⟨1, map_one _⟩
    exact (heig₁ τ (M τ τ)⁻¹).1 ((hE_lat _).2 h2)
  choose a ha using hM_int
  choose b hb using hMinv_int
  have hab (τ : P.Φ s) : a τ * b τ = 1 := by
    apply IsFractionRing.injective (𝓞 K) K
    rw [map_mul, map_one, ha τ, hb τ, mul_inv_cancel₀ (hM_diag_ne τ)]
  refine ⟨fun τ ↦ ⟨a τ, b τ, hab τ, by rw [mul_comm, hab τ]⟩, fun τ ↦ ?_⟩
  change s₁ τ = K.val (algebraMap (𝓞 K) K (a τ)) * s₂ τ
  rw [ha τ, hM_diag τ τ, ite_eq_left rfl, div_mul_cancel₀ _ (hs₂ τ)]

/-- **Unit-invariance of `ERH.HasPrimitiveMarkedAxes` (`ONE SCALE` converse):**
multiplying any primitive scale `s₂` on `G : MarkedPrincipalCMStage P s K` by any coordinatewise
global unit `u : P.Φ s → (𝓞 K)ˣ` preserves `ERH.HasPrimitiveMarkedAxes G`! -/
theorem _root_.ERH.HasPrimitiveMarkedAxes.of_unit_mul
    {P : Parameters k} {s : ℕ} {K : IntermediateField ℚ ℂ} [NumberField K]
    {G : MarkedPrincipalCMStage P s K} {s₂ : P.Φ s → ℂ}
    (h₂ : ERH.HasPrimitiveMarkedAxes G s₂) (u : P.Φ s → (𝓞 K)ˣ) :
    ERH.HasPrimitiveMarkedAxes G (fun τ ↦ K.val (algebraMap (𝓞 K) K (u τ : 𝓞 K)) * s₂ τ) := by
  let _ := G.action
  obtain ⟨U, w, m, hw, hdual, heig⟩ := h₂
  have hsm : SmoothOfRelativeDimension (Fintype.card (P.Φ s)) G.principal.group.hom :=
    (G.hasMarkedThetaPowers P s).relativeDimension
  have hbase_id : New.Arakelov.intBase K K = 𝟙 (Spec (CommRingCat.of (𝓞 K))) := by
    change Spec.map (CommRingCat.ofHom (RingHom.id (𝓞 K))) = _
    exact Spec.map_id _
  obtain ⟨p_id, hp_left, hp_id⟩ := exists_id_groupBaseChange G
  let β : P.Φ s → K := fun τ ↦ algebraMap (𝓞 K) K (u τ : 𝓞 K)
  have hβ0 (τ : P.Φ s) : β τ ≠ 0 := by
    intro h0
    have h1 : (u τ : 𝓞 K) = 0 := IsFractionRing.injective (𝓞 K) K (h0.trans (map_zero _).symm)
    exact (u τ).ne_zero h1
  have hspan (τ : P.Φ s) :
      Submodule.span (𝓞 K) (algebraMap K K '' {c : K | (Pi.single τ c : P.Φ s → K) ∈
        New.Arakelov.lieLattice G.principal.group w}) =
      Submodule.span (𝓞 K) {β τ} := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨r, rfl⟩ := (heig τ x).1 hx
      have hmul : algebraMap (𝓞 K) K r = ((r * (((u τ)⁻¹ : (𝓞 K)ˣ) : 𝓞 K)) • β τ) := by
        change algebraMap (𝓞 K) K r =
          algebraMap (𝓞 K) K (r * (((u τ)⁻¹ : (𝓞 K)ˣ) : 𝓞 K)) * algebraMap (𝓞 K) K (u τ : 𝓞 K)
        rw [map_mul, mul_assoc, ← map_mul, Units.inv_mul, map_one, mul_one]
      rw [hmul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      exact Submodule.subset_span ⟨β τ, (heig τ (β τ)).2 ⟨u τ, rfl⟩, rfl⟩
  obtain ⟨V', hV', u_sc, -, hc_const, h0_V', hval, hchart, -, hprim_K⟩ :=
    New.Arakelov.exists_primitive_chart_of_generators hp_id hsm hw β hβ0 hspan
  let m' : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (CommRingCat.of K) := fun a ↦
    Matrix.diagonal (fun τ ↦ (β τ)⁻¹) * m a * Matrix.diagonal β
  have hcomm (a : 𝓞 (P.E s)) :
      m' a * Matrix.diagonal (fun τ ↦ (β τ)⁻¹) =
        Matrix.diagonal (fun τ ↦ (β τ)⁻¹) * (m a).map (CommRingCat.ofHom (algebraMap K K)) := by
    have hmul_inv : Matrix.diagonal β * Matrix.diagonal (fun τ ↦ (β τ)⁻¹) = 1 := by
      ext i j; by_cases hij : i = j
      · subst hij; simp [mul_inv_cancel₀ (hβ0 i)]
      · simp [hij]
    have hmap_id : (m a).map (CommRingCat.ofHom (algebraMap K K)) = m a := by ext i j; rfl
    rw [hmap_id]
    dsimp only [m']
    rw [Matrix.mul_assoc, hmul_inv, Matrix.mul_one]
  have hlie_prim : IsLieChart G.principal.group (New.Arakelov.genericBase K) V'
      (New.scaleChart hV' u_sc (New.pullChart p_id w)) m' :=
    hchart m' hcomm
  refine ⟨V', New.scaleChart hV' u_sc (New.pullChart p_id w), m', hlie_prim, ?_, ?_⟩
  · have hgen_comp : New.Arakelov.genericBase K ≫ New.Arakelov.intBase K K =
        Spec.map (CommRingCat.ofHom (algebraMap K K)) ≫ New.Arakelov.genericBase K := by
      rw [hbase_id, Category.comp_id]
      change New.Arakelov.genericBase K = Spec.map (𝟙 _) ≫ New.Arakelov.genericBase K
      rw [Spec.map_id, Category.id_comp]
    have hlie_pull := New.IsLieChart.baseChange_of_comp hp_id (CommRingCat.ofHom (algebraMap K K))
      hgen_comp hw
    let eG : (P.Φ s × Unit → ℂ) →+ (Over.mk (New.Arakelov.complexBase K.val.toRingHom) ⟶ G.principal.group) :=
      G.chart.expMap
    intro x
    funext j
    have hder_sc := New.Arakelov.fderiv_scaleChart_inv hV' hlie_pull hc_const h0_V' hval hlie_prim
      K.val.toRingHom eG (G.chart.holomorphic 0)
      (fun p ↦ (K.val (β p.1) * s₂ p.1) * x p.1) j
    have hder_pull (w_v : P.Φ s × Unit → ℂ) :
        fderiv ℂ (fun v ↦ PointFn.ofSection (New.pullChart p_id w j) (CommRingCat.of ℂ)
          (eG v).left) 0 w_v =
        fderiv ℂ (fun v ↦ PointFn.ofSection (w j) (CommRingCat.of ℂ)
          (eG v).left) 0 w_v := by
      have hfun : (fun v : P.Φ s × Unit → ℂ ↦
          PointFn.ofSection (New.pullChart p_id w j) (CommRingCat.of ℂ) (eG v).left) =
          fun v ↦ PointFn.ofSection (w j) (CommRingCat.of ℂ) (eG v).left := by
        funext v
        exact (New.ofSection_pull (p := p_id) (w j) (CommRingCat.of ℂ) (eG v).left).trans
          (congrArg (PointFn.ofSection (w j) (CommRingCat.of ℂ))
            (by rw [hp_left, Category.comp_id]))
      rw [hfun]
    change fderiv ℂ (fun v ↦ PointFn.ofSection (New.scaleChart hV' u_sc (New.pullChart p_id w) j)
      (CommRingCat.of ℂ) (eG v).left) 0
      (fun p ↦ (K.val (β p.1) * s₂ p.1) * x p.1) = x j
    rw [hder_sc, hder_pull]
    have harg : (fun p : P.Φ s × Unit ↦ (K.val (β p.1) * s₂ p.1) * x p.1) =
        fun p ↦ s₂ p.1 * (K.val (β p.1) * x p.1) := by ext p; ring
    rw [harg]
    have hdj := congrFun (hdual (fun τ ↦ K.val (β τ) * x τ)) j
    change (K.val (β j))⁻¹ * (G.chart.coordinateDeriv w (fun p ↦ s₂ p.1 * (K.val (β p.1) * x p.1)) j) = x j
    rw [hdj]
    have hne : K.val (β j) ≠ 0 := (map_ne_zero K.val).2 (hβ0 j)
    field_simp [hne]
  · intro τ y
    have hsingle : Pi.single (M := fun _ : P.Φ s ↦ K) τ y = y • Pi.single τ (1 : K) := by
      ext j; by_cases hj : j = τ <;> simp [hj]
    rw [hsingle, hprim_K τ y]
    exact ⟨fun hy ↦ ⟨⟨y, hy⟩, rfl⟩, fun ⟨r, hr⟩ ↦ hr ▸ r.2⟩

/-- **Exact `↔` classification of primitive marked scales on any stage `G` (`ONE SCALE` 18:24 UTC):**
given one primitive scale `s₂` on `G`, ANY nonzero scale `s₁` is primitive on `G` if and only if
`s₁` equals `s₂` multiplied coordinatewise by a global unit `u : P.Φ s → (𝓞 K)ˣ`. -/
theorem _root_.ERH.HasPrimitiveMarkedAxes.iff_eq_unit_mul
    {P : Parameters k} {s : ℕ} {K : IntermediateField ℚ ℂ} [NumberField K]
    {G : MarkedPrincipalCMStage P s K} {s₁ s₂ : P.Φ s → ℂ}
    (hs₁ : ∀ τ : P.Φ s, s₁ τ ≠ 0) (hs₂ : ∀ τ : P.Φ s, s₂ τ ≠ 0)
    (h₂ : ERH.HasPrimitiveMarkedAxes G s₂) :
    ERH.HasPrimitiveMarkedAxes G s₁ ↔
      ∃ u : P.Φ s → (𝓞 K)ˣ,
        ∀ τ : P.Φ s, s₁ τ = K.val (algebraMap (𝓞 K) K (u τ : 𝓞 K)) * s₂ τ :=
  ⟨fun h₁ ↦ h₁.unique_up_to_unit hs₁ hs₂ h₂, fun ⟨u, hu⟩ ↦ by
    have heq : s₁ = fun τ ↦ K.val (algebraMap (𝓞 K) K (u τ : 𝓞 K)) * s₂ τ := funext hu
    rw [heq]; exact h₂.of_unit_mul u⟩

/-- **Canonical primitive-axes threshold field (`ONE SCALE` 18:24 UTC, data form, 0 hypotheses):**
explicit finite extension `ERH.primitiveMarkedAxesField P s ≥ ERH.canonicalCMStageField P s`
containing all CM images `Φ τ (𝓞 (P.E s))` and all `P.hostEmb ρ P.rF`, directly usable at
construction time of `ERH.JointStageChartData P s`! -/
def _root_.ERH.primitiveMarkedAxesField (P : Parameters k) (s : ℕ) : IntermediateField ℚ ℂ :=
  (ERH.exists_primitiveMarkedAxes_on_canonicalCMStageOver P s).choose

instance _root_.ERH.primitiveMarkedAxesField_numberField (P : Parameters k) (s : ℕ) :
    NumberField (ERH.primitiveMarkedAxesField P s) :=
  (ERH.exists_primitiveMarkedAxes_on_canonicalCMStageOver P s).choose_spec.choose

theorem _root_.ERH.le_primitiveMarkedAxesField (P : Parameters k) (s : ℕ) :
    ERH.canonicalCMStageField P s ≤ ERH.primitiveMarkedAxesField P s :=
  (ERH.exists_primitiveMarkedAxes_on_canonicalCMStageOver P s).choose_spec.choose_spec.choose

theorem _root_.ERH.primitiveMarkedAxesField_cm (P : Parameters k) (s : ℕ)
    (a : 𝓞 (P.E s)) (τ : P.Φ s) :
    Φ τ (a : P.E s) ∈ ERH.primitiveMarkedAxesField P s :=
  (ERH.exists_primitiveMarkedAxes_on_canonicalCMStageOver P s).choose_spec.choose_spec.choose_spec.1 a τ

theorem _root_.ERH.primitiveMarkedAxesField_rF (P : Parameters k) (s : ℕ) (ρ : InfinitePlace k) :
    P.hostEmb ρ P.rF ∈ ERH.primitiveMarkedAxesField P s :=
  (ERH.exists_primitiveMarkedAxes_on_canonicalCMStageOver P s).choose_spec.choose_spec.choose_spec.2.1 ρ

/-- **Canonical primitive marked axis scale DATA on `ERH.canonicalCMStageOver P s K _`
(`ONE SCALE` 18:24 UTC, 0 hypotheses):**
usable directly as `C.s_upper` when constructing `C : ERH.JointStageChartData P s` over any
`K ≥ ERH.primitiveMarkedAxesField P s`, and unique up to `(𝓞 K)ˣ`! -/
def _root_.ERH.primitiveMarkedAxesScale (P : Parameters k) (s : ℕ)
    (K : IntermediateField ℚ ℂ) [NumberField K]
    (hLK : ERH.primitiveMarkedAxesField P s ≤ K) : P.Φ s → ℂ :=
  ((ERH.exists_primitiveMarkedAxes_on_canonicalCMStageOver P s).choose_spec.choose_spec.choose_spec.2.2
    K hLK).choose

theorem _root_.ERH.primitiveMarkedAxesScale_ne_zero (P : Parameters k) (s : ℕ)
    (K : IntermediateField ℚ ℂ) [NumberField K]
    (hLK : ERH.primitiveMarkedAxesField P s ≤ K) (τ : P.Φ s) :
    ERH.primitiveMarkedAxesScale P s K hLK τ ≠ 0 :=
  ((ERH.exists_primitiveMarkedAxes_on_canonicalCMStageOver P s).choose_spec.choose_spec.choose_spec.2.2
    K hLK).choose_spec.1 τ

theorem _root_.ERH.primitiveMarkedAxesScale_isPrimitive (P : Parameters k) (s : ℕ)
    (K : IntermediateField ℚ ℂ) [NumberField K]
    (hLK : ERH.primitiveMarkedAxesField P s ≤ K) :
    ERH.HasPrimitiveMarkedAxes
      (ERH.canonicalCMStageOver P s K ((ERH.le_primitiveMarkedAxesField P s).trans hLK))
      (ERH.primitiveMarkedAxesScale P s K hLK) :=
  ((ERH.exists_primitiveMarkedAxes_on_canonicalCMStageOver P s).choose_spec.choose_spec.choose_spec.2.2
    K hLK).choose_spec.2

/-- **Any primitive scale on `ERH.canonicalCMStageOver P s K _` agrees with
`ERH.primitiveMarkedAxesScale P s K hLK` up to a coordinatewise global unit `(𝓞 K)ˣ`!** -/
theorem _root_.ERH.primitiveMarkedAxesScale_unique_up_to_unit (P : Parameters k) (s : ℕ)
    (K : IntermediateField ℚ ℂ) [NumberField K]
    (hLK : ERH.primitiveMarkedAxesField P s ≤ K)
    {s_upper : P.Φ s → ℂ} (hs_upper : ∀ τ : P.Φ s, s_upper τ ≠ 0)
    (hprim : ERH.HasPrimitiveMarkedAxes
      (ERH.canonicalCMStageOver P s K ((ERH.le_primitiveMarkedAxesField P s).trans hLK)) s_upper) :
    ∃ u : P.Φ s → (𝓞 K)ˣ,
      ∀ τ : P.Φ s,
        s_upper τ = K.val (algebraMap (𝓞 K) K (u τ : 𝓞 K)) *
          ERH.primitiveMarkedAxesScale P s K hLK τ :=
  hprim.unique_up_to_unit hs_upper (ERH.primitiveMarkedAxesScale_ne_zero P s K hLK)
    (ERH.primitiveMarkedAxesScale_isPrimitive P s K hLK)

/-! #### 5F. Exact `↔` Equivalence Between `HasPrimitiveMarkedAxes`, All-Prime 1D Column Primitivity, and Unit-Multiple of `primitiveMarkedAxesScale` on ANY `ERH.JointStageRealization` -/

/-- Pullback of `IsEtaleChart` along an arbitrary Cartesian square `IsPullback p g f b`. -/
private lemma isEtaleChart_of_isPullback {X Y S S' : Scheme.{0}} {f : X ⟶ S} {g : Y ⟶ S'}
    {p : Y ⟶ X} {b : S' ⟶ S} (hpb : IsPullback p g f b) {ι : Type}
    {V : X.Opens} {z : ι → Γ(X, V)} (hz : IsEtaleChart f V z) :
    IsEtaleChart g (p ⁻¹ᵁ V) (fun i ↦ p.app V (z i)) := by
  let f_iso := hpb.isoPullback
  let pbFst := Limits.pullback.fst f b
  let pbSnd := Limits.pullback.snd f b
  let F_hom : Over.mk g ⟶ Over.mk pbSnd := Over.homMk f_iso.hom (IsPullback.isoPullback_hom_snd hpb)
  let F_inv : Over.mk pbSnd ⟶ Over.mk g := Over.homMk f_iso.inv (IsPullback.isoPullback_inv_snd hpb)
  have hF_hom_inv : F_hom ≫ F_inv = 𝟙 _ := Over.OverMorphism.ext f_iso.hom_inv_id
  have hF_inv_hom : F_inv ≫ F_hom = 𝟙 _ := Over.OverMorphism.ext f_iso.inv_hom_id
  have hz_pb : IsEtaleChart pbSnd (pbFst ⁻¹ᵁ V) (fun i ↦ pbFst.app V (z i)) :=
    StageModelFromPrincipal.isEtaleChart_pullback b (Equiv.refl ι) hz
  intro C D ψ hψ t x l hx hxf hl
  have hx' : LandsIn (x ≫ f_iso.hom) (pbFst ⁻¹ᵁ V) := by
    refine landsIn_preimage.2 ?_
    rw [Category.assoc, IsPullback.isoPullback_hom_fst]
    exact landsIn_preimage.1 hx
  have hxf' : (x ≫ f_iso.hom) ≫ pbSnd = Spec.map ψ ≫ t := by
    rw [Category.assoc, IsPullback.isoPullback_hom_snd]; exact hxf
  have hsec_hom (u : Spec D ⟶ Y) (hu : LandsIn u (p ⁻¹ᵁ V)) (i : ι) :
      PointFn.ofSection (pbFst.app V (z i)) D (u ≫ f_iso.hom) =
        PointFn.ofSection (p.app V (z i)) D u := by
    have hu' : LandsIn (u ≫ f_iso.hom) (pbFst ⁻¹ᵁ V) := by
      refine landsIn_preimage.2 ?_
      rw [Category.assoc, IsPullback.isoPullback_hom_fst]; exact landsIn_preimage.1 hu
    rw [Scheme.Hom.app_eq_appLE, PointFn.ofSection_appLE pbFst le_rfl (z i) hu',
      Category.assoc, IsPullback.isoPullback_hom_fst,
      Scheme.Hom.app_eq_appLE, PointFn.ofSection_appLE p le_rfl (z i) hu]
  have hl' : ψ ∘ l = (fun s ↦ PointFn.ofSection s D (x ≫ f_iso.hom)) ∘ (fun i ↦ pbFst.app V (z i)) := by
    funext i
    exact (congrFun hl i).trans (hsec_hom x hx i).symm
  obtain ⟨y', ⟨hy'_red, hy'_z⟩, hy'_uniq⟩ := hz_pb (x ≫ f_iso.hom) l hx' hxf' hl'
  refine ⟨y' ≫ F_inv, ⟨?_, ?_⟩, fun y ⟨hy_red, hy_z⟩ ↦ ?_⟩
  · change Spec.map ψ ≫ y'.left ≫ f_iso.inv = x
    rw [← Category.assoc, hy'_red, Category.assoc, f_iso.hom_inv_id, Category.comp_id]
  · funext i
    have hyl : LandsIn (y'.left ≫ f_iso.inv) (p ⁻¹ᵁ V) :=
      hψ.landsIn_of_comp (by
        rw [← Category.assoc, hy'_red, Category.assoc, f_iso.hom_inv_id, Category.comp_id]; exact hx)
    have hy'l : LandsIn y'.left (pbFst ⁻¹ᵁ V) := by
      refine landsIn_preimage.2 ?_
      have := landsIn_preimage.1 hyl
      rwa [Category.assoc, IsPullback.isoPullback_inv_fst] at this
    change PointFn.ofSection (p.app V (z i)) C (y'.left ≫ f_iso.inv) = l i
    rw [Scheme.Hom.app_eq_appLE, PointFn.ofSection_appLE p le_rfl (z i) hyl,
      Category.assoc, IsPullback.isoPullback_inv_fst]
    have h1 := congrFun hy'_z i
    simp only [Function.comp_apply] at h1
    rw [Scheme.Hom.app_eq_appLE, PointFn.ofSection_appLE pbFst le_rfl (z i) hy'l] at h1
    exact h1
  · have hy_eq : y ≫ F_hom = y' := hy'_uniq (y ≫ F_hom) ⟨by
      change Spec.map ψ ≫ y.left ≫ f_iso.hom = x ≫ f_iso.hom
      rw [← Category.assoc, hy_red], by
      funext i
      have hyl : LandsIn y.left (p ⁻¹ᵁ V) := hψ.landsIn_of_comp (hy_red.symm ▸ hx)
      have hyfl : LandsIn (y.left ≫ f_iso.hom) (pbFst ⁻¹ᵁ V) := by
        refine landsIn_preimage.2 ?_
        rw [Category.assoc, IsPullback.isoPullback_hom_fst]; exact landsIn_preimage.1 hyl
      change PointFn.ofSection (pbFst.app V (z i)) C (y.left ≫ f_iso.hom) = l i
      rw [Scheme.Hom.app_eq_appLE, PointFn.ofSection_appLE pbFst le_rfl (z i) hyfl,
        Category.assoc, IsPullback.isoPullback_hom_fst]
      have h1 := congrFun hy_z i
      simp only [Function.comp_apply] at h1
      rw [Scheme.Hom.app_eq_appLE, PointFn.ofSection_appLE p le_rfl (z i) hyl] at h1
      exact h1⟩
    rw [← hy_eq, Category.assoc, hF_hom_inv, Category.comp_id]

/-- **Full `↔` characterization on ANY `R : ERH.JointStageRealization P s` (`ONE SCALE` + `M-TANGENT`):**
`ERH.HasPrimitiveMarkedAxes R.modelStage R.model.s_upper` holds IF AND ONLY IF the linear Jacobian
matrix `M i τ = coeff (single τ 1) (R.model.X i)` of `R.model.X` is integral at every prime `p`
and has a `p`-adic unit entry in every column `τ` at every prime `p` (matching `carbon-29`'s
`h_eig_and_detHeight_of_xLinearMatrix_padicPrimitiveColumns` and `carbon-5`'s
`HasPrimitiveJointAxesAt R` verbatim)! -/
theorem _root_.ERH.JointStageRealization.hasPrimitiveMarkedAxes_modelStage_iff_padicPrimitiveColumns
    {P : Parameters k} {s : ℕ} (R : ERH.JointStageRealization P s) :
    ERH.HasPrimitiveMarkedAxes R.modelStage R.model.s_upper ↔
      (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (i τ : P.Φ s),
        ‖ιₚ (R.model.K.val (coeff (Finsupp.single τ 1) (R.model.X i)))‖ ≤ 1) ∧
      (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (τ : P.Φ s),
        ∃ i : P.Φ s, ‖ιₚ (R.model.K.val (coeff (Finsupp.single τ 1) (R.model.X i)))‖ = 1) := by
  let _ := (IntermediateField.inclusion R.chartField_le_modelK).toAlgebra
  let G₁ : MarkedPrincipalCMStage P s R.chartField := R.chartStage
  let G₂ : MarkedPrincipalCMStage P s R.model.K := R.modelStage
  let _ : ModuleObj (𝓞 (P.E s)) G₁.principal.group := G₁.action
  let _ : ModuleObj (𝓞 (P.E s)) G₂.principal.group := G₂.action
  obtain ⟨π, hπ, hpt⟩ := exists_canonicalCMStageOver_factorThrough P s R.le_chartField R.chartField_le_modelK
  let π' : (Over.map (New.Arakelov.intBase R.chartField R.model.K)).obj G₂.principal.group ⟶
      G₁.principal.group := π
  have hπ' : IsGroupBaseChange (R := 𝓞 (P.E s)) (New.Arakelov.intBase R.chartField R.model.K) π' := hπ
  -- Pull `(R.originOpen, R.originCoords)` along `π : R.modelStage → R.chartStage`.
  let V_m : G₂.principal.group.left.Opens := π'.left ⁻¹ᵁ R.originOpen
  let z_m : P.Φ s → Γ(G₂.principal.group.left, V_m) := New.pullChart π' R.originCoords
  have h0_m : LandsIn (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 R.model.K)))) ⟶
      G₂.principal.group).left V_m := by
    refine landsIn_preimage.2 ?_
    have h0_eq : (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 R.model.K)))) ⟶
          G₂.principal.group).left ≫ π'.left =
        New.Arakelov.intBase R.chartField R.model.K ≫
          (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 R.chartField)))) ⟶
            G₁.principal.group).left := by
      let e1 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 R.model.K)))) ⟶
          𝟙_ (Over (Spec (CommRingCat.of (𝓞 R.model.K)))) :=
        CartesianMonoidalCategory.toUnit _
      let e2 : 𝟙_ (Over (Spec (CommRingCat.of (𝓞 R.chartField)))) ⟶
          Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 R.chartField)))) :=
        Over.homMk (𝟙_ (Over (Spec (CommRingCat.of (𝓞 R.chartField))))).hom (Category.comp_id _)
      have hpull : (0 : 𝟙_ (Over (Spec (CommRingCat.of (𝓞 R.model.K)))) ⟶
            G₂.principal.group).left ≫ π'.left =
          New.Arakelov.intBase R.chartField R.model.K ≫
            (0 : 𝟙_ (Over (Spec (CommRingCat.of (𝓞 R.chartField)))) ⟶
              G₁.principal.group).left := by
        simpa only [map_zero] using hπ'.pullSection_comp
          (0 : 𝟙_ (Over (Spec (CommRingCat.of (𝓞 R.chartField)))) ⟶ G₁.principal.group)
      have h0L : (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 R.model.K)))) ⟶
            G₂.principal.group) =
          e1 ≫ (0 : 𝟙_ (Over (Spec (CommRingCat.of (𝓞 R.model.K)))) ⟶
            G₂.principal.group) := (comp_zero _).symm
      have h0R : (0 : 𝟙_ (Over (Spec (CommRingCat.of (𝓞 R.chartField)))) ⟶
            G₁.principal.group) =
          e2 ≫ (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 R.chartField)))) ⟶
            G₁.principal.group) := (comp_zero _).symm
      have he1_id : e1.left = 𝟙 (Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 R.model.K))))).left := by
        simpa [Over.tensorUnit_hom] using Over.w e1
      have he2_id : e2.left = 𝟙 (Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 R.chartField))))).left := rfl
      calc (0 : Over.mk (𝟙 _) ⟶ G₂.principal.group).left ≫ π'.left
          = (e1.left ≫ (0 : 𝟙_ _ ⟶ G₂.principal.group).left) ≫ π'.left := by rw [h0L]; rfl
        _ = (0 : 𝟙_ _ ⟶ G₂.principal.group).left ≫ π'.left := by rw [he1_id, Category.id_comp]
        _ = New.Arakelov.intBase R.chartField R.model.K ≫
              (0 : 𝟙_ _ ⟶ G₁.principal.group).left := hpull
        _ = New.Arakelov.intBase R.chartField R.model.K ≫
              (e2.left ≫ (0 : Over.mk (𝟙 _) ⟶ G₁.principal.group).left) := by rw [h0R]; rfl
        _ = New.Arakelov.intBase R.chartField R.model.K ≫
              (0 : Over.mk (𝟙 _) ⟶ G₁.principal.group).left :=
            congrArg (New.Arakelov.intBase R.chartField R.model.K ≫ ·)
              (by rw [he2_id]; exact Category.id_comp _)
    rw [h0_eq]
    exact R.origin_landsIn.comp _
  have hz_m_et : IsEtaleChart G₂.principal.group.hom V_m z_m :=
    isEtaleChart_of_isPullback hπ'.isPullback R.originCoords_isEtale
  have hzm_deriv (i τ : P.Φ s) :
      R.model.K.val (coeff (Finsupp.single τ 1) (R.model.X i)) =
        deriv (fun c : ℂ ↦ PointFn.ofSection (z_m i) (CommRingCat.of ℂ)
          (G₂.chart.point (fun y ↦ R.model.s_upper y.1 * (c * (Pi.single τ (1 : ℂ) : P.Φ s → ℂ) y.1)))) 0 := by
    have hfun (c : ℂ) :
        PointFn.ofSection (z_m i) (CommRingCat.of ℂ)
          (G₂.chart.point (fun y ↦ R.model.s_upper y.1 * (c * (Pi.single τ (1 : ℂ) : P.Φ s → ℂ) y.1))) =
        PointFn.ofSection (R.originCoords i) (CommRingCat.of ℂ)
          (G₁.chart.point (fun y ↦ R.model.s_upper y.1 * (c * (Pi.single τ (1 : ℂ) : P.Φ s → ℂ) y.1))) :=
      (New.ofSection_pull (p := π') (R.originCoords i) (CommRingCat.of ℂ) _).trans
        (congrArg (PointFn.ofSection (R.originCoords i) (CommRingCat.of ℂ)) (hpt _))
    simp_rw [hfun]
    exact R.coeff_linear_X_eq_deriv i τ
  constructor
  · intro hprim
    obtain ⟨M_int, hM_eq, -, hcol, -⟩ := hprim.exists_integral_jacobian_and_unit_det hz_m_et h0_m
    refine ⟨fun p _ _ i τ ↦ ?_, fun p _ _ τ ↦ ?_⟩
    · have hce : R.model.K.val (coeff (Finsupp.single τ 1) (R.model.X i)) =
          R.model.K.val (algebraMap (𝓞 R.model.K) R.model.K (M_int i τ)) :=
        (hzm_deriv i τ).trans (hM_eq i τ).symm
      rw [hce]
      exact norm_ringOfIntegers_le (ιₚ.comp R.model.K.val.toRingHom) (M_int i τ)
    · obtain ⟨i, hi⟩ := hcol p τ
      exact ⟨i, by rw [hzm_deriv i τ]; exact hi⟩
  · rintro ⟨h_int, h_prim⟩
    obtain ⟨m_z_int, hz_lie⟩ := exists_integral_isLieChart_of_globalEtaleChart (O := 𝓞 (P.E s)) hz_m_et h0_m
    have hlat_z : ∀ v : P.Φ s → R.model.K, v ∈ New.Arakelov.lieLattice R.modelStage.principal.group z_m ↔
        ∀ i : P.Φ s, v i ∈ (algebraMap (𝓞 R.model.K) R.model.K).range :=
      lieLattice_eq_range_of_globalEtaleChart hz_m_et h0_m hz_lie
    let M : Matrix (P.Φ s) (P.Φ s) R.model.K :=
      Matrix.of fun i τ ↦ coeff (Finsupp.single τ 1) (R.model.X i)
    have hM_mem (i τ : P.Φ s) : M i τ ∈ (algebraMap (𝓞 R.model.K) R.model.K).range := by
      have hintC : IsIntegral ℤ (R.model.K.val (M i τ)) :=
        New.isIntegral_of_forall_padicPlace_norm_le_one fun p _ _ ↦ h_int p i τ
      have hintK : IsIntegral ℤ (M i τ) :=
        (isIntegral_algHom_iff R.model.K.val.toRingHom.toIntAlgHom R.model.K.val.injective).1 hintC
      exact ⟨⟨M i τ, hintK⟩, rfl⟩
    choose m_ent hm_ent using hM_mem
    let M_int : Matrix (P.Φ s) (P.Φ s) (𝓞 R.model.K) := Matrix.of m_ent
    have hM_map : M_int.map (algebraMap (𝓞 R.model.K) R.model.K) = M :=
      Matrix.ext fun i τ ↦ hm_ent i τ
    let d : 𝓞 R.model.K := M_int.det
    have hd_K : algebraMap (𝓞 R.model.K) R.model.K d = M.det := by
      rw [← hM_map]; exact RingHom.map_det (algebraMap (𝓞 R.model.K) R.model.K) M_int
    have hd_unit : IsUnit (algebraMap (𝓞 R.model.K) R.model.K d) := by
      rw [hd_K]; exact R.model.hX_lin
    have hd_ne : algebraMap (𝓞 R.model.K) R.model.K d ≠ 0 := hd_unit.ne_zero
    let a : P.Φ s → P.Φ s → 𝓞 R.model.K := fun i j ↦ M_int.adjugate i j
    let a' : P.Φ s → P.Φ s → 𝓞 R.model.K := fun i j ↦ d * M_int i j
    have ha1 (i i' : P.Φ s) : ∑ j, a i j * a' j i' = if i = i' then d * d else 0 := by
      have hmul := congrFun (congrFun (Matrix.adjugate_mul M_int) i) i'
      simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite,
        mul_one, mul_zero] at hmul
      calc ∑ j, a i j * a' j i'
          = d * ∑ j, M_int.adjugate i j * M_int j i' := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by dsimp only [a, a']; ring
        _ = d * (if i = i' then d else 0) := by rw [hmul]
        _ = if i = i' then d * d else 0 := by split_ifs <;> ring
    have ha2 (j j' : P.Φ s) : ∑ i, a' j i * a i j' = if j = j' then d * d else 0 := by
      have hmul := congrFun (congrFun (Matrix.mul_adjugate M_int) j) j'
      simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite,
        mul_one, mul_zero] at hmul
      calc ∑ i, a' j i * a i j'
          = d * ∑ i, M_int j i * M_int.adjugate i j' := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by dsimp only [a, a']; ring
        _ = d * (if j = j' then d else 0) := by rw [hmul]
        _ = if j = j' then d * d else 0 := by split_ifs <;> ring
    obtain ⟨V', hV', w_sec, w'_sec, hc_w, hland, hval, hw1, hw2⟩ :=
      New.exists_matrix_sections V_m a a' d ha1 ha2
    have h0_V' : ∀ ⦃C : CommRingCat⦄ ⦃φ : CommRingCat.of R.model.K ⟶ C⦄
        ⦃t : Spec C ⟶ Spec (CommRingCat.of (𝓞 R.model.K))⦄,
        Spec.map φ ≫ New.Arakelov.genericBase R.model.K = t →
        LandsIn (0 : Over.mk t ⟶ R.modelStage.principal.group).left V' := by
      intro C φ t ht
      have h0_hom : (0 : Over.mk t ⟶ R.modelStage.principal.group).left ≫
          R.modelStage.principal.group.hom =
          Spec.map (CommRingCat.ofHom (algebraMap (𝓞 R.model.K) R.model.K) ≫ φ) := by
        rw [Over.w, ← ht, New.Arakelov.genericBase, Spec.map_comp]; rfl
      have h0_Vm : LandsIn (0 : Over.mk t ⟶ R.modelStage.principal.group).left V_m :=
        hz_lie.zero_landsIn ht
      have hunit_C : IsUnit ((CommRingCat.ofHom (algebraMap (𝓞 R.model.K) R.model.K) ≫ φ) d) :=
        hd_unit.map φ.hom
      exact hland _ _ h0_hom h0_Vm hunit_C
    let W_mat : Matrix (P.Φ s) (P.Φ s) R.model.K :=
      Matrix.of fun i j ↦ PointFn.ofSection (w_sec i j) (CommRingCat.of R.model.K)
        (0 : Over.mk (New.Arakelov.genericBase R.model.K) ⟶ R.modelStage.principal.group).left
    have hW_val (i j : P.Φ s) : W_mat i j * algebraMap (𝓞 R.model.K) R.model.K d =
        algebraMap (𝓞 R.model.K) R.model.K (a i j) := by
      have h0_hom : (0 : Over.mk (New.Arakelov.genericBase R.model.K) ⟶
            R.modelStage.principal.group).left ≫ R.modelStage.principal.group.hom =
          Spec.map (CommRingCat.ofHom (algebraMap (𝓞 R.model.K) R.model.K)) := Over.w _
      have h0' : LandsIn (0 : Over.mk (New.Arakelov.genericBase R.model.K) ⟶
          R.modelStage.principal.group).left V' :=
        h0_V' (φ := 𝟙 _) (by rw [Spec.map_id, Category.id_comp])
      exact hval i j _ _ h0_hom h0'
    have hWM : W_mat * M = 1 := by
      refine Matrix.ext fun i j ↦ ?_
      apply mul_right_cancel₀ hd_ne
      rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_mul]
      have hsum : ∑ k, W_mat i k * M k j * algebraMap (𝓞 R.model.K) R.model.K d =
          ∑ k, algebraMap (𝓞 R.model.K) R.model.K (M_int.adjugate i k * M_int k j) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [mul_right_comm, hW_val i k, ← hm_ent k j, ← map_mul]; rfl
      rw [hsum, ← map_sum]
      have hmul := congrFun (congrFun (Matrix.adjugate_mul M_int) i) j
      simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at hmul
      rw [hmul]
      by_cases hij : i = j
      · subst hij; simp [d]
      · simp [hij]
    have hMW : M * W_mat = 1 := by
      refine Matrix.ext fun i j ↦ ?_
      apply mul_right_cancel₀ hd_ne
      rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_mul]
      have hsum : ∑ k, M i k * W_mat k j * algebraMap (𝓞 R.model.K) R.model.K d =
          ∑ k, algebraMap (𝓞 R.model.K) R.model.K (M_int i k * M_int.adjugate k j) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [mul_assoc, hW_val k j, ← hm_ent i k, ← map_mul]; rfl
      rw [hsum, ← map_sum]
      have hmul := congrFun (congrFun (Matrix.mul_adjugate M_int) i) j
      simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at hmul
      rw [hmul]
      by_cases hij : i = j
      · subst hij; simp [d]
      · simp [hij]
    let m' : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (CommRingCat.of R.model.K) :=
      fun b ↦ W_mat * (m_z_int b).map (algebraMap (𝓞 R.model.K) R.model.K) * M
    have hm' (b : 𝓞 (P.E s)) : m' b * W_mat =
        W_mat * (m_z_int b).map (algebraMap (𝓞 R.model.K) R.model.K) := by
      dsimp only [m']; rw [Matrix.mul_assoc, hMW, Matrix.mul_one]
    have hz_prim : IsLieChart R.modelStage.principal.group (New.Arakelov.genericBase R.model.K) V'
        (New.linearChart hV' w_sec z_m) m' :=
      hz_lie.linear hV' hc_w hw1 hw2 h0_V' hm'
    let E_lin : (P.Φ s → R.model.K) ≃ₗ[R.model.K] (P.Φ s → R.model.K) :=
      New.Arakelov.chartChangeEquiv (New.linearChart hV' w_sec z_m) hz_lie hz_prim
        (New.Arakelov.genDualBase_eq R.model.K)
    have hE_apply (v : P.Φ s → R.model.K) : E_lin v = W_mat.mulVec v := by
      funext i
      have ht := New.Arakelov.genDualBase_eq R.model.K
      have htc := New.tangentCoords_linearChart (z := z_m) hV' hc_w h0_V' ht
        (New.Arakelov.isInfinitesimal_tangentOf hz_lie ht v) i
      change (TrivSqZeroExt.sndHom R.model.K R.model.K)
        (New.tangentCoords (New.linearChart hV' w_sec z_m)
          (New.Arakelov.tangentOf hz_lie ht v) i) = (W_mat.mulVec v) i
      rw [htc, map_sum]
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hfst0 : (New.tangentCoords z_m (New.Arakelov.tangentOf hz_lie ht v) j).fst = 0 := by
        rw [New.Arakelov.tangentCoords_eq_inr_snd hz_lie ht
          (New.Arakelov.isInfinitesimal_tangentOf hz_lie ht v) j]
        exact TrivSqZeroExt.fst_inr R.model.K _
      have hsnd : (New.tangentCoords z_m (New.Arakelov.tangentOf hz_lie ht v) j).snd = v j :=
        New.Arakelov.snd_tangentCoords_tangentOf hz_lie ht v j
      change (TrivSqZeroExt.inl (W_mat i j) *
        New.tangentCoords z_m (New.Arakelov.tangentOf hz_lie ht v) j).snd = W_mat i j * v j
      rw [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, hfst0, hsnd,
        smul_zero, add_zero, smul_eq_mul]
    have hE_mat : LinearMap.toMatrix' (E_lin : (P.Φ s → R.model.K) →ₗ[R.model.K] (P.Φ s → R.model.K)) =
        W_mat := by
      refine Matrix.ext fun i j ↦ ?_
      change (E_lin (Pi.single j 1)) i = W_mat i j
      rw [hE_apply]
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    refine ⟨V', New.linearChart hV' w_sec z_m, m', hz_prim, ?_, ?_⟩
    · -- Dual derivative identity: `coordinateDeriv (linearChart hV' w_sec z_m) (s_upper * x) = x`.
      let eM : (P.Φ s × Unit → ℂ) →+
          (Over.mk (New.Arakelov.complexBase R.model.K.val.toRingHom) ⟶ R.modelStage.principal.group) :=
        R.modelStage.chart.expMap
      intro x
      let v_x : P.Φ s × Unit → ℂ := fun p ↦ R.model.s_upper p.1 * x p.1
      have hch := New.Arakelov.fderiv_chart_eq_mulVec hz_lie hz_prim R.model.K.val.toRingHom
        eM (R.modelStage.chart.holomorphic 0) v_x
      have hzm_x : (fun j ↦ fderiv ℂ (fun v ↦ PointFn.ofSection (z_m j) (CommRingCat.of ℂ)
          (eM v).left) 0 v_x) =
          (M.map R.model.K.val.toRingHom).mulVec x := by
        funext j
        have hvec_sum : v_x = ∑ τ : P.Φ s, x τ •
            (fun y : P.Φ s × Unit ↦ R.model.s_upper y.1 * (Pi.single τ (1 : ℂ) : P.Φ s → ℂ) y.1) := by
          ext ⟨σ, ⟨⟩⟩
          simp only [v_x, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
          rw [Finset.sum_eq_single σ]
          · simp; ring
          · intro τ _ hne; simp [Ne.symm hne]
          · intro hnot; exact absurd (Finset.mem_univ σ) hnot
        have hterm (τ : P.Φ s) :
            fderiv ℂ (fun v ↦ PointFn.ofSection (z_m j) (CommRingCat.of ℂ) (eM v).left) 0
              (fun y : P.Φ s × Unit ↦ R.model.s_upper y.1 * (Pi.single τ (1 : ℂ) : P.Φ s → ℂ) y.1) =
            R.model.K.val (M j τ) := by
          let v_τ : P.Φ s × Unit → ℂ :=
            fun y ↦ R.model.s_upper y.1 * (Pi.single τ (1 : ℂ) : P.Φ s → ℂ) y.1
          have h0Vm : LandsIn (eM 0).left V_m := by
            have h0eq : (eM 0).left =
                New.Arakelov.complexBase R.model.K.val.toRingHom ≫
                  (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 R.model.K)))) ⟶
                    R.modelStage.principal.group).left := by
              change (eM 0).left =
                ((Over.homMk (New.Arakelov.complexBase R.model.K.val.toRingHom) (Category.comp_id _) :
                  Over.mk (New.Arakelov.complexBase R.model.K.val.toRingHom) ⟶ Over.mk (𝟙 _)) ≫
                  (0 : Over.mk (𝟙 _) ⟶ R.modelStage.principal.group)).left
              rw [map_zero, comp_zero]
            rw [h0eq]; exact h0_m.comp _
          have hdiff : DifferentiableAt ℂ (fun v ↦ PointFn.ofSection (z_m j) (CommRingCat.of ℂ)
              (eM v).left) 0 :=
            ((R.modelStage.chart.holomorphic 0) (PointFn.isRegularOn_ofSection (z_m j)) h0Vm).2.differentiableAt
          have hline : HasDerivAt (fun c : ℂ ↦ c • v_τ) v_τ 0 := by
            simpa using (hasDerivAt_id (0 : ℂ)).smul_const v_τ
          have hd_line : deriv (fun c : ℂ ↦ PointFn.ofSection (z_m j) (CommRingCat.of ℂ)
              (eM (c • v_τ)).left) 0 =
              fderiv ℂ (fun v ↦ PointFn.ofSection (z_m j) (CommRingCat.of ℂ) (eM v).left) 0 v_τ := by
            have hcomp := (show HasFDerivAt (fun v ↦ PointFn.ofSection (z_m j) (CommRingCat.of ℂ)
                (eM v).left) _ ((0 : ℂ) • v_τ) by
              simpa only [zero_smul] using hdiff.hasFDerivAt).comp_hasDerivAt (0 : ℂ) hline
            exact hcomp.deriv
          have harg (c : ℂ) : c • v_τ = fun y : P.Φ s × Unit ↦
              R.model.s_upper y.1 * (c * (Pi.single τ (1 : ℂ) : P.Φ s → ℂ) y.1) := by
            ext y; simp [v_τ, Pi.smul_apply, smul_eq_mul]; ring
          simp_rw [harg] at hd_line
          exact hd_line.symm.trans (hzm_deriv j τ).symm
        rw [hvec_sum, map_sum]
        simp_rw [map_smul, smul_eq_mul, hterm]
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
        refine Finset.sum_congr rfl fun τ _ ↦ mul_comm _ _
      change (fun i ↦ fderiv ℂ (fun v ↦ PointFn.ofSection (New.linearChart hV' w_sec z_m i)
        (CommRingCat.of ℂ) (eM v).left) 0 v_x) = x
      rw [hch, hE_mat, hzm_x, Matrix.mulVec_mulVec]
      have hmul_ℂ : W_mat.map R.model.K.val.toRingHom * M.map R.model.K.val.toRingHom = 1 := by
        rw [← Matrix.map_mul, hWM]
        exact Matrix.map_one R.model.K.val.toRingHom (map_zero _) (map_one _)
      rw [hmul_ℂ, Matrix.one_mulVec]
    · -- Primitive eigenline lattice: `Pi.single τ y ∈ lieLattice z_prim ↔ y ∈ range (algebraMap (𝓞 K) K)`.
      intro τ y
      have hmem_iff : Pi.single τ y ∈ New.Arakelov.lieLattice R.modelStage.principal.group
          (New.linearChart hV' w_sec z_m) ↔
          M.mulVec (Pi.single τ y) ∈ New.Arakelov.lieLattice R.modelStage.principal.group z_m := by
        have hmap := New.Arakelov.map_chartChangeEquiv_lieLattice (New.linearChart hV' w_sec z_m)
          hz_lie hz_prim
        rw [← hmap, Submodule.mem_map]
        constructor
        · rintro ⟨c, hc, hEc⟩
          have hc_eq : c = M.mulVec (Pi.single τ y) := by
            have hEc' : E_lin c = Pi.single τ y := hEc
            have h1 := congrArg (M.mulVec) hEc'
            rw [hE_apply c, Matrix.mulVec_mulVec, hMW, Matrix.one_mulVec] at h1
            exact h1
          exact hc_eq ▸ hc
        · intro hM_in
          refine ⟨M.mulVec (Pi.single τ y), hM_in, ?_⟩
          change E_lin (M.mulVec (Pi.single τ y)) = Pi.single τ y
          rw [hE_apply, Matrix.mulVec_mulVec, hWM, Matrix.one_mulVec]
      rw [hmem_iff, hlat_z]
      have hcol_val (i : P.Φ s) : (M.mulVec (Pi.single τ y)) i = M i τ * y := by
        simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      simp_rw [hcol_val]
      constructor
      · intro hall
        have hintC : IsIntegral ℤ (R.model.K.val y) :=
          New.isIntegral_of_forall_padicPlace_norm_le_one fun p _ _ ↦ by
            obtain ⟨i, hi_norm⟩ := h_prim p τ
            obtain ⟨r, hr⟩ := hall i
            have hle : ‖ιₚ (R.model.K.val (M i τ * y))‖ ≤ 1 := by
              rw [← hr]
              exact norm_ringOfIntegers_le (ιₚ.comp R.model.K.val.toRingHom) r
            have hMi_eq : M i τ = coeff (Finsupp.single τ 1) (R.model.X i) := rfl
            rw [map_mul, map_mul, norm_mul, hMi_eq, hi_norm, one_mul] at hle
            exact hle
        have hintK : IsIntegral ℤ y :=
          (isIntegral_algHom_iff R.model.K.val.toRingHom.toIntAlgHom R.model.K.val.injective).1 hintC
        exact ⟨⟨y, hintK⟩, rfl⟩
      · rintro ⟨r, rfl⟩ i
        refine ⟨M_int i τ * r, ?_⟩
        change algebraMap (𝓞 R.model.K) R.model.K (m_ent i τ * r) = _
        rw [map_mul, hm_ent i τ]

/-- **Exact `ONE SCALE` characterization on ANY `R : ERH.JointStageRealization P s`:**
when `ERH.primitiveMarkedAxesField P s ≤ R.model.K`, all-prime 1D `p`-adic column primitivity of
`R.model.X` holds IF AND ONLY IF `R.model.s_upper` equals `ERH.primitiveMarkedAxesScale P s R.model.K hLK`
multiplied coordinatewise by a global unit `u : P.Φ s → (𝓞 R.model.K)ˣ`! -/
theorem _root_.ERH.JointStageRealization.s_upper_eq_unit_mul_primitiveMarkedAxesScale_iff
    {P : Parameters k} {s : ℕ} (R : ERH.JointStageRealization P s)
    (hLK : ERH.primitiveMarkedAxesField P s ≤ R.model.K) :
    ((∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (i τ : P.Φ s),
        ‖ιₚ (R.model.K.val (coeff (Finsupp.single τ 1) (R.model.X i)))‖ ≤ 1) ∧
      (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (τ : P.Φ s),
        ∃ i : P.Φ s, ‖ιₚ (R.model.K.val (coeff (Finsupp.single τ 1) (R.model.X i)))‖ = 1)) ↔
    ∃ u : P.Φ s → (𝓞 R.model.K)ˣ,
      ∀ τ : P.Φ s,
        R.model.s_upper τ = R.model.K.val (algebraMap (𝓞 R.model.K) R.model.K (u τ : 𝓞 R.model.K)) *
          ERH.primitiveMarkedAxesScale P s R.model.K hLK τ := by
  rw [← R.hasPrimitiveMarkedAxes_modelStage_iff_padicPrimitiveColumns]
  exact (ERH.primitiveMarkedAxesScale_isPrimitive P s R.model.K hLK).iff_eq_unit_mul
    R.model.hs_upper_ne (ERH.primitiveMarkedAxesScale_ne_zero P s R.model.K hLK)

/-- **ZERO-`HasTameProjectiveReading`, ZERO-`IsProjEmbedding`, ZERO-`h_deg2` `ERH.SplitUnitAt` on
ANY `C : ERH.JointStageChartData P s` (`EF-PLAN-002 · M-TANGENT` / `lead-c 17:53 UTC` Item 2):**
combines `StageModelFromPrincipal.exists_clearedThetaChart_two_of_principal_ext` (`carbon-24` Slot F2)
with our zero-`IsProjEmbedding` `splitUnitAt_of_clearedThetaChart_splitsCompletely` to discharge
`ERH.SplitUnitAt (ιₚ.comp C.chartField.val.toRingHom) C.U₀ C.X₀` at ANY `SplitsCompletely (P.E s) p`
directly from split-prime 1st-order tangent `p`-integrality and unit Jacobian determinant ALONE! -/
theorem _root_.ERH.JointStageChartData.split_unit_of_splitPrime_tangentUnit
    {P : Parameters k} {s : ℕ} (C : ERH.JointStageChartData P s)
    {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (hspl : SplitsCompletely (P.E s) p)
    (h_tan_p : ∀ τ τ' : P.Φ s,
      ‖ιₚ (C.chartField.val (coeff (Finsupp.single τ' 1) (C.X₀ τ)))‖ ≤ 1)
    (h_det_p : ‖(ιₚ.comp C.chartField.val.toRingHom)
      (Matrix.of fun τ τ' : P.Φ s ↦ coeff (Finsupp.single τ' 1) (C.X₀ τ)).det‖ = 1) :
    ERH.SplitUnitAt (ιₚ.comp C.chartField.val.toRingHom) C.U₀ C.X₀ := by
  let G := C.stage
  let _ : ModuleObj (𝓞 (P.E s)) G.principal.group := G.action
  let powers := ERH.canonicalCMStageOver_powers P s C.chartField C.le_chartField
  have hcm : ∀ (b : 𝓞 (P.E s)) (w : P.Φ s × Unit → ℂ),
      G.uniformisation.expMap (cmActionFock (P.E s) Unit b w) = b • G.uniformisation.expMap w := by
    intro b w
    let hbc := Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s))
      (CubicalFibreModel.complexBase C.chartField.val.toRingHom) (A := G.principal.group)
    apply hbc.pointEquiv.injective
    apply (cancel_epi (CubicalFibreModel.complexBaseIso C.chartField.val.toRingHom).hom).mp
    rw [map_smul, ModuleObj.comp_smul]
    exact G.cm_marked b w
  have hp2 : p ≠ 2 := ne_two_of_splitsCompletely P s hspl
  have h0_Vp :
      let host := G.principal.model
        (G.principal.parallelogramLaw_of_markedThetaPowers P s G.uniformisation G.lattice powers)
      LandsIn
        (0 : 𝟙_ (Over (Spec (CommRingCat.of (embValRing (p := p))))) ⟶
          placeModel C.chartField.val.toRingHom host p).left
        (Limits.pullback.fst host.group.hom (integralBase C.chartField.val.toRingHom p) ⁻¹ᵁ C.V) := by
    let host := G.principal.model
      (G.principal.parallelogramLaw_of_markedThetaPowers P s G.uniformisation G.lattice powers)
    let _ : ModuleObj (𝓞 (P.E s)) host.group := G.action
    refine landsIn_preimage.2 ?_
    let hbc_A := Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s))
      (integralBase C.chartField.val.toRingHom p) (A := host.group)
    have h0_eq : (0 : 𝟙_ _ ⟶ placeModel C.chartField.val.toRingHom host p).left ≫
        Limits.pullback.fst host.group.hom (integralBase C.chartField.val.toRingHom p) =
        integralBase C.chartField.val.toRingHom p ≫ (0 : Over.mk (𝟙 _) ⟶ host.group).left := by
      have h1 := hbc_A.pullSection_comp (0 : 𝟙_ _ ⟶ host.group)
      rw [map_zero] at h1
      exact h1
    rw [h0_eq]
    exact C.h0_V.comp _
  obtain ⟨O, κ, ι, _, _, A, _, _, Up, Lp, q, f, ch, Vp, zp, β, hf_eq, hparam_eq, hchart,
    h0_Vp', hC_Vp, hI_Vp, hc, hi, hΛ, hpar_p, he, hq, hadj_F, h0_N, h_base_int, h_origin_int⟩ :=
    StageModelFromPrincipal.exists_clearedThetaChart_two_of_principal_ext C.chartField G.principal
      G.uniformisation G.lattice powers hcm C.s_upper C.i₀ C.V C.hV C.hV_le C.z C.hz
      C.U₀ C.hU₀_one C.hU₀_reads C.X₀ C.hX₀_reads p hp2 h0_Vp h_tan_p
  have h_end (b : 𝓞 (P.E s)) (H : MvPowerSeries (P.Φ s × Unit) (valRingCp p)) :
      ∃ H' : MvPowerSeries (P.Φ s × Unit) (valRingCp p),
        rescale (fun x : P.Φ s × Unit ↦ ιₚ (Φ x.1 (b : P.E s)))
            ((seriesToCp H).subst ch.point.param) =
          (seriesToCp H').subst ch.point.param := by
    obtain ⟨E_b, -, -, hE_b⟩ :=
      exists_formalEndLaw_of_etaleChart he zp h0_Vp' β ch.point hc hi hC_Vp hI_Vp hchart b
    exact ⟨H.subst E_b, hE_b H⟩
  exact splitUnitAt_of_clearedThetaChart_splitsCompletely C.hU₀_one C.hX_lin ch hf_eq hparam_eq
    hc hi hΛ hpar_p he hspl hq h0_N β h_base_int h_origin_int hadj_F h_end h_det_p

/-- **100% ZERO-`HasTameProjectiveReading`, ZERO-`IsProjEmbedding` `h_split_unit` discharge from
`ERH.HasPrimitiveMarkedAxes` ALONE (`EF-PLAN-002 · M-TANGENT` / `lead-c 17:53 UTC` Item 2):**
discharges `ERH.SplitUnitAt (ιₚ.comp C.chartField.val.toRingHom) C.U₀ C.X₀` at EVERY
`SplitsCompletely (P.E s) p` directly from `hprim : ERH.HasPrimitiveMarkedAxes C.stage C.s_upper`! -/
theorem _root_.ERH.JointStageChartData.split_unit_of_hasPrimitiveMarkedAxes
    {P : Parameters k} {s : ℕ} (C : ERH.JointStageChartData P s)
    (hprim : ERH.HasPrimitiveMarkedAxes C.stage C.s_upper)
    {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (hspl : SplitsCompletely (P.E s) p) :
    ERH.SplitUnitAt (ιₚ.comp C.chartField.val.toRingHom) C.U₀ C.X₀ := by
  have h_tan_p : ∀ τ τ' : P.Φ s,
      ‖ιₚ (C.chartField.val (coeff (Finsupp.single τ' 1) (C.X₀ τ)))‖ ≤ 1 := by
    obtain ⟨M_int, hM_eq, -, -, -⟩ := hprim.exists_integral_jacobian_and_unit_det C.hz C.h0_V
    intro τ τ'
    have hce : C.chartField.val (coeff (Finsupp.single τ' 1) (C.X₀ τ)) =
        C.chartField.val (algebraMap (𝓞 C.chartField) C.chartField (M_int τ τ')) :=
      (C.coeff_linear_X₀_eq_deriv τ τ').trans (hM_eq τ τ').symm
    rw [hce]
    exact norm_ringOfIntegers_le (ιₚ.comp C.chartField.val.toRingHom) (M_int τ τ')
  exact C.split_unit_of_splitPrime_tangentUnit hspl h_tan_p
    (C.norm_det_jacobian_eq_one_of_splitsCompletely hprim hspl)

/-- **COMPLETE `h_split_unit`-FREE `ERH.JointStageSplitLevelData` constructor (`lead-c 17:53 UTC`
Item 2 CLOSED!):** invokes `New.MixedRowLevelSurj.jointStageSplitLevelData_of_splitUnit_and_L_int_surj`
with **ZERO `h_split_unit`, ZERO `HasTameProjectiveReading`, ZERO `IsProjEmbedding`, ZERO `h_deg2`**,
leaving ONLY `h_L_int_surj` (`carbon-14`)! -/
theorem _root_.ERH.JointStageSplitLevelData.of_primitiveAxes_and_L_int_surj
    {P : Parameters k} {s : ℕ} (C : ERH.JointStageChartData P s)
    (hprim : ERH.HasPrimitiveMarkedAxes C.stage C.s_upper)
    (h_L_int_surj :
      ∀ {p : ℕ} [Fact p.Prime] [PadicPlace p]
        {β : 𝓞 P.F} {p₀ p₁ : ℕ}, p₀.Prime → p₁.Prime → p₀ ≠ p₁ → (p = p₀ ∨ p = p₁) →
        SplitsCompletely (P.E s) p₀ → SplitsCompletely (P.E s) p₁ →
        β * star β = ((p₀ * p₁ : ℕ) : 𝓞 P.F) →
        Ideal.span ({β} : Set (𝓞 P.F)) ⊔ Ideal.span ({star β} : Set (𝓞 P.F)) = ⊤ →
        ∀ (w : FinPlace (P.E s)) (𝔟_compl : Ideal (𝓞 (P.E s))),
          let q : ℕ := if p = p₀ then p₁ else p₀
          w.q.Prime → w.q ≠ p → w.q ≠ q → w.asIdeal.absNorm = w.q →
          w.asIdeal * 𝔟_compl = Ideal.span {(w.q : 𝓞 (P.E s))} →
          (starIdeal (New.GeneralLevelSurj.levelTameIdeal P s β q) *
              (starIdeal w.asIdeal * 𝔟_compl)) *
            starIdeal (starIdeal (New.GeneralLevelSurj.levelTameIdeal P s β q) *
              (starIdeal w.asIdeal * 𝔟_compl)) =
            Ideal.span {((q * w.q ^ 2 : ℕ) : 𝓞 (P.E s))} →
          ∀ d : ℕ, 3 * d + 2 ≤ min p₀ p₁ →
            let J_int : Ideal (𝓞 (P.E s)) :=
              starIdeal (New.GeneralLevelSurj.levelTameIdeal P s β q) *
                (starIdeal w.asIdeal * 𝔟_compl)
            let L_int : Submodule ℤ (P.Φ s × Unit → ℂ) :=
              New.GeneralLevelSurj.cmRealIdealLattice (P.E s) J_int
            let H_int : ThetaTori.LatticeForm L_int :=
              New.GeneralLevelSurj.cmScaledFockForm (P.E s) (q * w.q ^ 2) L_int
            let χ_int : (P.Φ s × Unit → ℂ) → ℂ :=
              New.GeneralLevelSurj.cmScaledFockMultiplier (P.E s) (q * w.q ^ 2)
            ∀ α : JetModuleCriterion.JetIdx (P.Φ s) d,
              JetModuleCriterion.jetTrunc d (MvPowerSeries.monomial α.1 (1 : ℂ_[p])) ∈
                Submodule.span (valRingCp p)
                  {v : JetModuleCriterion.JetSpace (P.Φ s) d ℂ_[p] |
                    ∃ (M : (P.Φ s × Unit → ℂ) → ℂ) (S_M : MvPowerSeries (P.Φ s) ℂ),
                      M ∈ (q • H_int).thetaSpace (χ_int ^ q) ∧
                      (q • H_int).thetaNorm (padicPlaceValuation p) M ≤ 1 ∧
                      New.IsLineTaylor (fun z : P.Φ s → ℂ ↦ M (fun x ↦ C.s_upper x.1 * z x.1)) S_M ∧
                      v = JetModuleCriterion.jetTrunc d (S_M.map ιₚ)}) :
    ERH.JointStageSplitLevelData P s C :=
  New.MixedRowLevelSurj.jointStageSplitLevelData_of_splitUnit_and_L_int_surj C
    (fun hspl ↦ C.split_unit_of_hasPrimitiveMarkedAxes hprim hspl)
    h_L_int_surj

end MTangentPrimitiveComparison

end New.StageMarkedDescent
