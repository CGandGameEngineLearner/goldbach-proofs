import New.Derivatives.Vacuum.ConjugateDatum
import New.Derivatives.Vacuum.CubicalFibreEvaluation
import New.Derivatives.Vacuum.EtaleMatchedPoint
import New.Derivatives.Vacuum.MarkedSectionTaylor
import New.Derivatives.Vacuum.SignedChartsTraceOneQuadratic
import New.Derivatives.Vacuum.TaylorPoint

/-!
# Geometric `SignedCharts` bridge into `ERH.ConjugateDatum.isRankOneVacuumJetConj_of_zeroOrder_and_cubicalRosati`

Connects two conjugate `CubicalFibreModel.SignedCharts` `C₁` (at `ι`) and `C₂` (at `σ ∘ ι`) with
`MarkedFrame.ReadsMarkedGerms` directly into `carbon-15` / `carbon-5`'s zero-order + cubical/Rosati
jet-conjugation engine (`ERH.ConjugateDatum.isRankOneVacuumJetConj_of_zeroOrder_and_cubicalRosati`,
`ConjugateDatum.lean`):

* `shiftedBasis`: the `thetaShift (-γ)`-shifted local analytic trivialisation of `M.line`.
* `signedCharts_power_basis_explicit`: explicit algebraic formula for the constant in
  `SignedCharts.power_basis N`.
* `shiftedBasis_pow_mul_frame`: exact Appell–Humbert exponential cancellation in
  `shiftedBasis C γ i z ^ (N ^ 2) * M.frame N (i, j) (C.point (z + realImage (-γ)))`.
* `exists_shiftedBasis_mul_section_eq_entireTheta`: section factorization matching
  `Space.entireTheta (V.ϱ (finVec (finiteImage γ)) V.vacElem)`.
* `signedCharts_basis_power_series_eq`, `signedCharts_shiftedBasis_power_series_eq`,
  `signedCharts_shiftedBasis_mul_section_series_eq`: `MvPowerSeries` line-evaluation bridges
  turning `SignedCharts` + `ReadsMarkedGerms` into the exact normalized power-series equations
  consumed by `isRankOneVacuumJetConj_of_zeroOrder_and_cubicalRosati`.
* `isRankOneVacuumJetConj_of_signedCharts`: end-to-end discharge of
  `ERH.IntrinsicWeil.IsRankOneVacuumJetConj` from two conjugate `SignedCharts` + `ReadsMarkedGerms`
  + ONE algebraic `P.rF` Rosati comparison + the 0-th-order scalar CM-reciprocity identity at
  Shimura-conjugate rational torsion points `γ'`.
-/

noncomputable section

namespace ERH.IntrinsicWeil

open scoped NumberField
open CategoryTheory AlgebraicGeometry New NumberField ERH.VacuumDescent

/-! ### Shifted holomorphic trivialisations on `SignedCharts` -/

/-- Shifted holomorphic trivialisation `shiftedBasis C γ i z := thetaShift (-γ) (C.basis · i) z`
at a rational torsion point `-γ : Unit → E`. -/
def shiftedBasis {K : Type} [Field K] [NumberField K] {ι : K →+* ℂ}
    {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}
    {E : Type} [Field E] [CMType E] [WeilData E]
    (C : CubicalFibreModel.SignedCharts ι M E)
    (γ : Unit → E) (i : M.chart) (z : InfinitePlace E × Unit → ℂ) : ℂ :=
  (fockForm (InfinitePlace E × Unit)).thetaShift (realImage (-γ)) (fun w ↦ C.basis w i) z

/-- Explicit algebraic formula for the constant in `SignedCharts.power_basis N` (`1 ≤ N`),
evaluated at any chart `j` covering the origin `C.point 0`. -/
theorem signedCharts_power_basis_explicit {K : Type} [Field K] [NumberField K] {ι : K →+* ℂ}
    {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}
    {E : Type} [Field E] [CMType E] [WeilData E]
    (C : CubicalFibreModel.SignedCharts ι M E)
    {N : ℕ} (hN : 1 ≤ N) {j : M.chart}
    (hj0 : LandsIn (C.point 0) (M.line.opens j))
    (z : InfinitePlace E × Unit → ℂ) (i : M.chart)
    (hi : LandsIn (C.point z) (M.line.opens i))
    (hj : LandsIn (C.point (N • z)) (M.line.opens j)) :
    C.basis z i ^ (N ^ 2) * M.frame N (fun _ ↦ i, j) _ (C.point z) =
      (C.basis 0 j ^ (N ^ 2 - 1) * M.frame N (fun _ ↦ j, j) _ (C.point 0)) *
        C.basis (N • z) j := by
  obtain ⟨c, hc⟩ := C.power_basis N
  have h0 := hc 0 j j hj0 (by simpa using hj0)
  have hne : C.basis 0 j ≠ 0 := C.nonzero 0 j hj0
  have hpow_split : C.basis 0 j ^ (N ^ 2) = C.basis 0 j ^ (N ^ 2 - 1) * C.basis 0 j := by
    have h1 : 1 ≤ N ^ 2 := by nlinarith
    conv_lhs => rw [← Nat.sub_add_cancel h1, pow_succ]
  have hc_eq : c = C.basis 0 j ^ (N ^ 2 - 1) * M.frame N (fun _ ↦ j, j) _ (C.point 0) := by
    rw [nsmul_zero] at h0
    rw [hpow_split, mul_right_comm] at h0
    exact (mul_right_cancel₀ hne h0).symm
  rw [← hc_eq]
  exact hc z i j hi hj

/-- **Exact exponential-cancelling `N²`-th power identity on `SignedCharts`:**
Whenever `l := (N : E) • (-γ) ∈ idealLattice E Unit` (`1 ≤ N`), the Appell–Humbert exponential
in `shiftedBasis C γ i z ^ (N ^ 2)` cancels `ahMultiplier l (N • z)` identically, leaving ONLY
the constant `C.basis 0 j ^ (N ^ 2 - 1) * M.frame N (j, j) (0) * semichar(l)⁻¹` times
`C.basis (N • z) j`. -/
theorem shiftedBasis_pow_mul_frame {K : Type} [Field K] [NumberField K] {ι : K →+* ℂ}
    {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}
    {E : Type} [Field E] [CMType E] [WeilData E]
    (C : CubicalFibreModel.SignedCharts ι M E)
    (γ : Unit → E) {N : ℕ} (hN : 1 ≤ N)
    (hl : (N : E) • (-γ) ∈ idealLattice E Unit)
    {j : M.chart} (hj0 : LandsIn (C.point 0) (M.line.opens j))
    (z : InfinitePlace E × Unit → ℂ) (i : M.chart)
    (hi : LandsIn (C.point (z + realImage (-γ))) (M.line.opens i))
    (hj : LandsIn (C.point (N • z)) (M.line.opens j)) :
    shiftedBasis C γ i z ^ (N ^ 2) *
        M.frame N (fun _ ↦ i, j) _ (C.point (z + realImage (-γ))) =
      (C.basis 0 j ^ (N ^ 2 - 1) * M.frame N (fun _ ↦ j, j) _ (C.point 0) *
        (stdLattice.semichar (E := E) (finiteImage ((N : E) • (-γ))))⁻¹) *
      C.basis (N • z) j := by
  let l : Unit → E := (N : E) • (-γ)
  have hreal_l : realImage l = N • realImage (-γ) := by
    rw [← cmDiag_realImage (N : E) (-γ)]
    ext x
    simp [nsmul_eq_mul]
  have hNz_eq : N • (z + realImage (-γ)) = N • z + realImage l := by
    rw [nsmul_add, hreal_l]
  have hpt_per : C.point (N • (z + realImage (-γ))) = C.point (N • z) := by
    rw [hNz_eq]
    change (C.expMap (N • z + realImage l)).left = (C.expMap (N • z)).left
    rw [map_add, C.period l hl, add_zero]
  have hpb := signedCharts_power_basis_explicit C hN hj0 (z + realImage (-γ)) i hi (hpt_per ▸ hj)
  have haut := C.automorphy l hl (N • z) j hj
  have hcmN : (N : E) * star (N : E) = ((N ^ 2 : ℕ) : E) := by
    simp [pow_two]
  have hcm_z : cmDiag (N : E) z = N • z := by
    ext x
    simp [nsmul_eq_mul]
  have hB1 : fockForm (InfinitePlace E × Unit) (realImage l) (N • z) =
      ((N ^ 2 : ℕ) : ℂ) * fockForm (InfinitePlace E × Unit) (realImage (-γ)) z := by
    rw [← cmDiag_realImage (N : E) (-γ), ← hcm_z,
      fockForm_cmDiag_eq_mul hcmN (realImage (-γ)) z]
  have hB2 : fockForm (InfinitePlace E × Unit) (realImage l) (realImage l) =
      ((N ^ 2 : ℕ) : ℂ) * fockForm (InfinitePlace E × Unit) (realImage (-γ)) (realImage (-γ)) := by
    rw [← cmDiag_realImage (N : E) (-γ),
      fockForm_cmDiag_eq_mul hcmN (realImage (-γ)) (realImage (-γ))]
  have hexp_cancel :
      Complex.exp (-(fockForm (InfinitePlace E × Unit) (realImage (-γ)) z +
          fockForm (InfinitePlace E × Unit) (realImage (-γ)) (realImage (-γ)) / 2)) ^ (N ^ 2) *
        Complex.exp (fockForm (InfinitePlace E × Unit) (realImage l) (N • z) +
          fockForm (InfinitePlace E × Unit) (realImage l) (realImage l) / 2) = 1 := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_add, hB1, hB2]
    have hzero :
        ((N ^ 2 : ℕ) : ℂ) * -(fockForm (InfinitePlace E × Unit) (realImage (-γ)) z +
          fockForm (InfinitePlace E × Unit) (realImage (-γ)) (realImage (-γ)) / 2) +
        (((N ^ 2 : ℕ) : ℂ) * fockForm (InfinitePlace E × Unit) (realImage (-γ)) z +
          ((N ^ 2 : ℕ) : ℂ) * fockForm (InfinitePlace E × Unit) (realImage (-γ)) (realImage (-γ)) / 2) = 0 := by
      ring
    rw [hzero, Complex.exp_zero]
  change (Complex.exp (-(fockForm (InfinitePlace E × Unit) (realImage (-γ)) z +
      fockForm (InfinitePlace E × Unit) (realImage (-γ)) (realImage (-γ)) / 2)) *
      C.basis (z + realImage (-γ)) i) ^ (N ^ 2) *
      M.frame N (fun _ ↦ i, j) _ (C.point (z + realImage (-γ))) = _
  rw [mul_pow, mul_assoc, hpb, hNz_eq, haut, ahMultiplier]
  calc
    Complex.exp (-(fockForm (InfinitePlace E × Unit) (realImage (-γ)) z +
        fockForm (InfinitePlace E × Unit) (realImage (-γ)) (realImage (-γ)) / 2)) ^ (N ^ 2) *
      ((C.basis 0 j ^ (N ^ 2 - 1) * M.frame N (fun _ ↦ j, j) _ (C.point 0)) *
        ((stdLattice.semichar (E := E) (finiteImage l))⁻¹ *
          Complex.exp (fockForm (InfinitePlace E × Unit) (realImage l) (N • z) +
            fockForm (InfinitePlace E × Unit) (realImage l) (realImage l) / 2) *
          C.basis (N • z) j))
      = (C.basis 0 j ^ (N ^ 2 - 1) * M.frame N (fun _ ↦ j, j) _ (C.point 0) *
          (stdLattice.semichar (E := E) (finiteImage l))⁻¹) *
        (Complex.exp (-(fockForm (InfinitePlace E × Unit) (realImage (-γ)) z +
            fockForm (InfinitePlace E × Unit) (realImage (-γ)) (realImage (-γ)) / 2)) ^ (N ^ 2) *
          Complex.exp (fockForm (InfinitePlace E × Unit) (realImage l) (N • z) +
            fockForm (InfinitePlace E × Unit) (realImage l) (realImage l) / 2)) *
        C.basis (N • z) j := by ring
    _ = (C.basis 0 j ^ (N ^ 2 - 1) * M.frame N (fun _ ↦ j, j) _ (C.point 0) *
          (stdLattice.semichar (E := E) (finiteImage l))⁻¹) *
        C.basis (N • z) j := by rw [hexp_cancel, mul_one]

/-- **Section factorization on `SignedCharts`:**
Every global section `S` of `M.line` satisfies `C.sectionFunction S = c • entireTheta vacElem`,
and for every rational `γ : Unit → E`, every chart `i`, and every `z` with
`C.point (z + realImage (-γ))` landing in `M.line.opens i`:
`shiftedBasis C γ i z * S i _ (C.point (z + realImage (-γ))) = c * entireTheta (V.ϱ (finVec (finiteImage γ)) vacElem) z`. -/
theorem exists_shiftedBasis_mul_section_eq_entireTheta {K : Type} [Field K] [NumberField K]
    {ι : K →+* ℂ} {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}
    {E : Type} [Field E] [CMType E] [WeilData E]
    (C : CubicalFibreModel.SignedCharts ι M E)
    {S : M.chart → PointFn M.X} (hS : M.line.IsSection S) :
    ∃ c : ℂ,
      C.sectionFunction S = c • Space.entireTheta (stdSpace E Unit).vacElem ∧
      ∀ (γ : Unit → E) (i : M.chart) (z : InfinitePlace E × Unit → ℂ),
        LandsIn (C.point (z + realImage (-γ))) (M.line.opens i) →
        shiftedBasis C γ i z * S i _ (C.point (z + realImage (-γ))) =
          c * Space.entireTheta
            ((stdSpace E Unit).ϱ (finVec (finiteImage γ)) (stdSpace E Unit).vacElem) z := by
  obtain ⟨c, hc⟩ := (stdSpace E Unit).isThetaFunction_iff.1 (C.isThetaFunction hS)
  refine ⟨c, hc.symm, fun γ i z hi ↦ ?_⟩
  have h1 : shiftedBasis C γ i z * S i _ (C.point (z + realImage (-γ))) =
      ratShift (-γ) (C.sectionFunction S) z := by
    change (Complex.exp (-(fockForm (InfinitePlace E × Unit) (realImage (-γ)) z +
        fockForm (InfinitePlace E × Unit) (realImage (-γ)) (realImage (-γ)) / 2)) *
        C.basis (z + realImage (-γ)) i) * S i _ (C.point (z + realImage (-γ))) =
      Complex.exp (-(fockForm (InfinitePlace E × Unit) (realImage (-γ)) z +
        fockForm (InfinitePlace E × Unit) (realImage (-γ)) (realImage (-γ)) / 2)) *
        C.sectionFunction S (z + realImage (-γ))
    rw [mul_assoc, C.sectionFunction_eq hS hi]
  rw [h1, ← hc, map_smul, Pi.smul_apply, smul_eq_mul, (stdSpace E Unit).entireTheta_rho γ]

/-- Every rational vector `γ : Unit → E` has a positive integer multiple `(N : E) • (-γ)` in
`idealLattice E Unit`. -/
theorem exists_pos_nat_smul_neg_mem_idealLattice {E : Type} [Field E] [CMType E] [WeilData E]
    (γ : Unit → E) :
    ∃ N : ℕ, 1 ≤ N ∧ (N : E) • (-γ) ∈ idealLattice E Unit := by
  have hnhds : (stdLattice E Unit : Set (Unit → 𝔸f E)) ∈ nhds (0 : Unit → 𝔸f E) :=
    (New.isOpen_intVectors (n := Unit) New.isOpen_Ô).mem_nhds (stdLattice E Unit).zero_mem
  obtain ⟨N, hN_pos, hN_mem⟩ :=
    exists_natCast_smul_mem_of_isCompact E
      (Set.finite_singleton (finiteImage (-γ))).isCompact hnhds
  refine ⟨N, Nat.succ_le_of_lt (Nat.pos_of_ne_zero hN_pos), ?_⟩
  rw [mem_idealLattice]
  have h1 := hN_mem (finiteImage (-γ)) rfl
  have heq : finiteImage ((N : E) • (-γ)) = (N : 𝔸f E) • finiteImage (-γ) := by
    funext i
    simp [finiteImage, Pi.smul_apply, smul_eq_mul, map_mul, map_natCast, mul_left_comm]
  rw [heq]
  exact h1

/-! ### Line-evaluation `MvPowerSeries` bridges for `SignedCharts` + `ReadsMarkedGerms` -/

private lemma alongLine_rescale_nat {X : Type} [Fintype X] (N : ℕ) (v : X → ℂ)
    (B : MvPowerSeries X ℂ) :
    New.MarkedFrame.alongLine v (B.rescale (fun _ ↦ (N : ℂ))) =
      New.MarkedFrame.alongLine (N • v) B := by
  simp only [New.MarkedFrame.alongLine, RingHom.comp_apply]
  have h1 : (B.rescale (fun _ ↦ (N : ℂ))).rescale v = B.rescale (N • v) := by
    ext m
    simp only [MvPowerSeries.coeff_rescale, Finsupp.prod]
    have hprod : ∏ x ∈ m.support, (N • v) x ^ m x =
        (∏ x ∈ m.support, (N : ℂ) ^ m x) * (∏ x ∈ m.support, v x ^ m x) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun x _ ↦ ?_
      rw [Pi.smul_apply, nsmul_eq_mul, mul_pow]
    rw [hprod]
    ring
  rw [h1]

private lemma alongLine_C {X : Type} [Fintype X] (v : X → ℂ) (c : ℂ) :
    New.MarkedFrame.alongLine v (MvPowerSeries.C c) = PowerSeries.C c := by
  rw [New.MarkedFrame.alongLine_eq_subst, MvPowerSeries.subst_C]
  rfl

private lemma taylorAtZero_pow {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    ∀ k : ℕ, taylorAtZero (fun z ↦ f z ^ k) = taylorAtZero f ^ k
  | 0 => by
    ext n
    simp only [pow_zero, coeff_taylorAtZero, iteratedDeriv_const]
    cases n with
    | zero => simp
    | succ n => simp
  | k + 1 => by
    simp only [pow_succ, ← taylorAtZero_pow hf k]
    exact taylorAtZero_mul (hf.pow k) hf

private lemma taylorAtZero_const_mul (c : ℂ) (f : ℂ → ℂ) :
    taylorAtZero (fun z ↦ c * f z) = PowerSeries.C c * taylorAtZero f := by
  ext n
  have h1 : (fun z ↦ c * f z) = c • f := rfl
  simp only [coeff_taylorAtZero, PowerSeries.coeff_C_mul, h1,
    iteratedDeriv_const_smul_field, smul_eq_mul, mul_div_assoc]

private lemma shiftedBasis_analyticAt {K : Type} [Field K] [NumberField K] {ι : K →+* ℂ}
    {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}
    {E : Type} [Field E] [CMType E] [WeilData E]
    (C : CubicalFibreModel.SignedCharts ι M E)
    (γ : Unit → E) (i : M.chart) (z : InfinitePlace E × Unit → ℂ)
    (hi : LandsIn (C.point (z + realImage (-γ))) (M.line.opens i)) :
    AnalyticAt ℂ (shiftedBasis C γ i) z := by
  have h_lin : AnalyticAt ℂ (fun w : InfinitePlace E × Unit → ℂ ↦
      fockForm (InfinitePlace E × Unit) (realImage (-γ)) w) z :=
    ((fockForm (InfinitePlace E × Unit)).toLinearMap (realImage (-γ))).toContinuousLinearMap.analyticAt z
  have h_exp : AnalyticAt ℂ (fun w : InfinitePlace E × Unit → ℂ ↦
      Complex.exp (-(fockForm (InfinitePlace E × Unit) (realImage (-γ)) w +
        fockForm (InfinitePlace E × Unit) (realImage (-γ)) (realImage (-γ)) / 2))) z :=
    ((h_lin.add analyticAt_const).neg).cexp
  have h_bas : AnalyticAt ℂ (fun w : InfinitePlace E × Unit → ℂ ↦
      C.basis (w + realImage (-γ)) i) z :=
    (C.analytic (z + realImage (-γ)) i hi).comp_of_eq
      ((analyticAt_id (𝕜 := ℂ) (z := z)).add analyticAt_const) rfl
  exact h_exp.mul h_bas

private lemma constantCoeff_eq_of_alongLine {X : Type} [Fintype X] {a : X → ℂ}
    {f : (X → ℂ) → ℂ} {F : MvPowerSeries X ℂ}
    (hF : ∀ v, New.MarkedFrame.alongLine v F = taylorAtZero (fun c : ℂ ↦ f (c • (a * v)))) :
    MvPowerSeries.constantCoeff F = f 0 := by
  have h0 := congrArg (PowerSeries.coeff 0) (hF 0)
  rw [coeff_taylorAtZero] at h0
  simp only [Nat.factorial_zero, Nat.cast_one, div_one, iteratedDeriv_zero, mul_zero, smul_zero] at h0
  have hcc : PowerSeries.coeff 0 (New.MarkedFrame.alongLine 0 F) = MvPowerSeries.constantCoeff F := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    change MvPowerSeries.constantCoeff
      ((MvPowerSeries.rename fun _ : X ↦ ()) ((MvPowerSeries.rescale 0) F)) = _
    rw [MvPowerSeries.constantCoeff_rename, ← MvPowerSeries.coeff_zero_eq_constantCoeff,
      MvPowerSeries.coeff_rescale]
    simp [MvPowerSeries.coeff_zero_eq_constantCoeff]
  exact hcc.symm.trans h0

/-- **Line-evaluation bridge for the origin frame cubical `N`-power series:**
Turns `signedCharts_power_basis_explicit` directly into the `MvPowerSeries` identity
`B ^ (N ^ 2) * M.frame N (j, j) x₀ = C d * B.rescale N`. -/
theorem signedCharts_basis_power_series_eq {K : Type} [Field K] [NumberField K] {ι : K →+* ℂ}
    {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}
    {E : Type} [Field E] [CMType E] [WeilData E]
    (C : CubicalFibreModel.SignedCharts ι M E)
    {N : ℕ} (hN : 1 ≤ N) {j : M.chart}
    (hj0 : LandsIn (C.point 0) (M.line.opens j))
    (a : InfinitePlace E → ℂ)
    (B : MvPowerSeries (InfinitePlace E × Unit) ℂ)
    (hB : ∀ v, New.MarkedFrame.alongLine v B =
      taylorAtZero (fun c : ℂ ↦ C.basis (c • ((fun p ↦ a p.1) * v)) j))
    (x₀ : Spec (CommRingCat.of (MvPowerSeries (InfinitePlace E × Unit) ℂ)) ⟶ M.X)
    (hx₀ : LandsIn x₀ (((M.line.pow (N ^ 2)).mul (M.line.pull (M.multiple N)).inv).opens
      (fun _ ↦ j, j)))
    (hread : New.MarkedFrame.ReadsMarkedGerms C.point (fun p ↦ a p.1) x₀) :
    B ^ (N ^ 2) * M.frame N (fun _ ↦ j, j) _ x₀ =
      MvPowerSeries.C (C.basis 0 j ^ (N ^ 2 - 1) * M.frame N (fun _ ↦ j, j) _ (C.point 0)) *
        B.rescale (fun _ ↦ (N : ℂ)) := by
  apply mvPowerSeries_eq_of_forall_line
  intro v
  change New.MarkedFrame.alongLine v _ = New.MarkedFrame.alongLine v _
  rw [map_mul, map_pow, map_mul, hB v, alongLine_rescale_nat, hB (N • v)]
  have hj_frame := C.frame_lands (N := N) (z := 0) hj0 (by simpa using hj0)
  rw [hread _ ((M.cubical N).1.1 (fun _ ↦ j, j)) hj_frame hx₀ v]
  let w : InfinitePlace E × Unit → ℂ := (fun p ↦ a p.1) * v
  have hp : AnalyticAt ℂ (fun c : ℂ ↦ c • w) 0 := by fun_prop
  have hbas : AnalyticAt ℂ (fun c : ℂ ↦ C.basis (c • w) j) 0 :=
    (C.analytic 0 j hj0).comp_of_eq hp (by simp)
  have hbas_pow : AnalyticAt ℂ (fun c : ℂ ↦ C.basis (c • w) j ^ (N ^ 2)) 0 := hbas.pow (N ^ 2)
  obtain ⟨hnear_f, ha_f⟩ := C.holomorphic 0 ((M.cubical N).1.1 (fun _ ↦ j, j)) hj_frame
  have hfr : AnalyticAt ℂ (fun c : ℂ ↦ M.frame N (fun _ ↦ j, j) _ (C.point (c • w))) 0 :=
    ha_f.comp_of_eq hp (by simp)
  rw [alongLine_C, ← taylorAtZero_pow hbas (N ^ 2), ← taylorAtZero_mul hbas_pow hfr,
    ← taylorAtZero_const_mul]
  apply New.MarkedFrame.taylorAtZero_eq_of_germ
  have hnear_j := (C.holomorphic 0 (New.PointFn.isRegularOn_ofSection 0) hj0).1
  have hcont : ContinuousAt (fun c : ℂ ↦ c • w) 0 := hp.continuousAt
  have hcontN : ContinuousAt (fun c : ℂ ↦ N • (c • w)) 0 := (by fun_prop : Continuous _).continuousAt
  filter_upwards [hcont.eventually (by simpa using hnear_j),
    hcontN.eventually (by simpa using hnear_j)] with c hci hcj
  have hmul_eq : c • ((fun p ↦ a p.1) * (N • v)) = N • (c • w) := by
    ext p
    simp [w, Pi.mul_apply, Pi.smul_apply, nsmul_eq_mul]
    ring
  rw [hmul_eq]
  exact signedCharts_power_basis_explicit C hN hj0 (c • w) j hci hcj

/-- **Line-evaluation bridge for the shifted-basis `N²`-power series at a rational torsion point `γ`:**
Turns `shiftedBasis_pow_mul_frame` directly into the `MvPowerSeries` identity
`G ^ (N ^ 2) * M.frame N (i, j) x_γ = C α * B.rescale N`. -/
theorem signedCharts_shiftedBasis_power_series_eq {K : Type} [Field K] [NumberField K]
    {ι : K →+* ℂ} {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}
    {E : Type} [Field E] [CMType E] [WeilData E]
    (C : CubicalFibreModel.SignedCharts ι M E)
    (γ : Unit → E) {N : ℕ} (hN : 1 ≤ N)
    (hl : (N : E) • (-γ) ∈ idealLattice E Unit)
    {i j : M.chart}
    (hi0 : LandsIn (C.point (realImage (-γ))) (M.line.opens i))
    (hj0 : LandsIn (C.point 0) (M.line.opens j))
    (a : InfinitePlace E → ℂ)
    (B G : MvPowerSeries (InfinitePlace E × Unit) ℂ)
    (hB : ∀ v, New.MarkedFrame.alongLine v B =
      taylorAtZero (fun c : ℂ ↦ C.basis (c • ((fun p ↦ a p.1) * v)) j))
    (hG : ∀ v, New.MarkedFrame.alongLine v G =
      taylorAtZero (fun c : ℂ ↦ shiftedBasis C γ i (c • ((fun p ↦ a p.1) * v))))
    (xγ : Spec (CommRingCat.of (MvPowerSeries (InfinitePlace E × Unit) ℂ)) ⟶ M.X)
    (hxγ : LandsIn xγ (((M.line.pow (N ^ 2)).mul (M.line.pull (M.multiple N)).inv).opens
      (fun _ ↦ i, j)))
    (hread : New.MarkedFrame.ReadsMarkedGerms
      (fun w ↦ C.point (w + realImage (-γ))) (fun p ↦ a p.1) xγ) :
    G ^ (N ^ 2) * M.frame N (fun _ ↦ i, j) _ xγ =
      MvPowerSeries.C (C.basis 0 j ^ (N ^ 2 - 1) * M.frame N (fun _ ↦ j, j) _ (C.point 0) *
        (stdLattice.semichar (E := E) (finiteImage ((N : E) • (-γ))))⁻¹) *
        B.rescale (fun _ ↦ (N : ℂ)) := by
  apply mvPowerSeries_eq_of_forall_line
  intro v
  change New.MarkedFrame.alongLine v _ = New.MarkedFrame.alongLine v _
  rw [map_mul, map_pow, map_mul, hG v, alongLine_rescale_nat, hB (N • v)]
  have hpt0 : C.point (N • realImage (-γ)) = C.point 0 := by
    have hreal_l : realImage ((N : E) • (-γ)) = N • realImage (-γ) := by
      rw [← cmDiag_realImage (N : E) (-γ)]
      ext x
      simp [nsmul_eq_mul]
    rw [← hreal_l]
    change (C.expMap (realImage ((N : E) • (-γ)))).left = (C.expMap 0).left
    rw [C.period _ hl, map_zero]
  have hfr0 : LandsIn (C.point (0 + realImage (-γ)))
      (((M.line.pow (N ^ 2)).mul (M.line.pull (M.multiple N)).inv).opens (fun _ ↦ i, j)) := by
    rw [zero_add]
    exact C.frame_lands hi0 (hpt0 ▸ hj0)
  rw [hread _ ((M.cubical N).1.1 (fun _ ↦ i, j)) hfr0 hxγ v]
  let w : InfinitePlace E × Unit → ℂ := (fun p ↦ a p.1) * v
  have hp : AnalyticAt ℂ (fun c : ℂ ↦ c • w) 0 := by fun_prop
  have hsh : AnalyticAt ℂ (fun c : ℂ ↦ shiftedBasis C γ i (c • w)) 0 :=
    (shiftedBasis_analyticAt C γ i 0 (by simpa using hi0)).comp_of_eq hp (by simp)
  have hsh_pow : AnalyticAt ℂ (fun c : ℂ ↦ shiftedBasis C γ i (c • w) ^ (N ^ 2)) 0 := hsh.pow (N ^ 2)
  obtain ⟨hnear_f, ha_f⟩ := C.holomorphic (realImage (-γ)) ((M.cubical N).1.1 (fun _ ↦ i, j))
    (by simpa using hfr0)
  have hfr : AnalyticAt ℂ
      (fun c : ℂ ↦ M.frame N (fun _ ↦ i, j) _ (C.point (c • w + realImage (-γ)))) 0 :=
    ha_f.comp_of_eq (hp.add analyticAt_const) (by simp)
  rw [alongLine_C, ← taylorAtZero_pow hsh (N ^ 2), ← taylorAtZero_mul hsh_pow hfr,
    ← taylorAtZero_const_mul]
  apply New.MarkedFrame.taylorAtZero_eq_of_germ
  have hnear_i := (C.holomorphic (realImage (-γ)) (New.PointFn.isRegularOn_ofSection 0) hi0).1
  have hnear_j := (C.holomorphic 0 (New.PointFn.isRegularOn_ofSection 0) hj0).1
  have hcont_i : ContinuousAt (fun c : ℂ ↦ c • w + realImage (-γ)) 0 :=
    (by fun_prop : Continuous _).continuousAt
  have hcont_j : ContinuousAt (fun c : ℂ ↦ N • (c • w)) 0 :=
    (by fun_prop : Continuous _).continuousAt
  filter_upwards [hcont_i.eventually (by simpa using hnear_i),
    hcont_j.eventually (by simpa using hnear_j)] with c hci hcj
  have hmul_eq : c • ((fun p ↦ a p.1) * (N • v)) = N • (c • w) := by
    ext p
    simp [w, Pi.mul_apply, Pi.smul_apply, nsmul_eq_mul]
    ring
  rw [hmul_eq]
  exact shiftedBasis_pow_mul_frame C γ hN hl hj0 (c • w) i hci hcj

private lemma constantCoeff_smul_mv {X : Type*} (c : ℂ) (F : MvPowerSeries X ℂ) :
    MvPowerSeries.constantCoeff (c • F) = c * MvPowerSeries.constantCoeff F := by
  rw [MvPowerSeries.smul_eq_C_mul, map_mul, MvPowerSeries.constantCoeff_C]

private lemma rescale_smul_mv {X : Type*} (a : X → ℂ) (c : ℂ) (F : MvPowerSeries X ℂ) :
    MvPowerSeries.rescale a (c • F) = c • MvPowerSeries.rescale a F := by
  ext m
  simp only [MvPowerSeries.coeff_rescale, MvPowerSeries.coeff_smul]
  ring

/-- **Constant-free normalized shifted-basis `N²`-power series (`B_norm ^ (N ^ 2) * F_norm = rescale N f`):**
Dividing `signedCharts_shiftedBasis_power_series_eq` by its constant term at `0` cancels ALL
constants (`C.basis 0 j`, `M.frame N (j, j) 0`, and `stdLattice.semichar`), producing the EXACT
normalized equation consumed by `ERH.ConjugateDatum.isRankOneVacuumJetConj_of_zeroOrder_and_cubicalRosati`. -/
theorem signedCharts_normalized_shiftedBasis_power_series_eq {K : Type} [Field K] [NumberField K]
    {ι : K →+* ℂ} {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}
    {E : Type} [Field E] [CMType E] [WeilData E]
    (C : CubicalFibreModel.SignedCharts ι M E)
    (γ : Unit → E) {N : ℕ} (hN : 1 ≤ N)
    (hl : (N : E) • (-γ) ∈ idealLattice E Unit)
    {i j : M.chart}
    (hi0 : LandsIn (C.point (realImage (-γ))) (M.line.opens i))
    (hj0 : LandsIn (C.point 0) (M.line.opens j))
    (a : InfinitePlace E → ℂ)
    (B G : MvPowerSeries (InfinitePlace E × Unit) ℂ)
    (hB : ∀ v, New.MarkedFrame.alongLine v B =
      taylorAtZero (fun c : ℂ ↦ C.basis (c • ((fun p ↦ a p.1) * v)) j))
    (hG : ∀ v, New.MarkedFrame.alongLine v G =
      taylorAtZero (fun c : ℂ ↦ shiftedBasis C γ i (c • ((fun p ↦ a p.1) * v))))
    (xγ : Spec (CommRingCat.of (MvPowerSeries (InfinitePlace E × Unit) ℂ)) ⟶ M.X)
    (hxγ : LandsIn xγ (((M.line.pow (N ^ 2)).mul (M.line.pull (M.multiple N)).inv).opens
      (fun _ ↦ i, j)))
    (hread : New.MarkedFrame.ReadsMarkedGerms
      (fun w ↦ C.point (w + realImage (-γ))) (fun p ↦ a p.1) xγ)
    (hq0 : MvPowerSeries.constantCoeff (M.frame N (fun _ ↦ i, j) _ xγ) ≠ 0) :
    let Q := M.frame N (fun _ ↦ i, j) _ xγ
    let B_norm : MvPowerSeries (InfinitePlace E × Unit) ℂ := (shiftedBasis C γ i 0)⁻¹ • G
    let F_norm : MvPowerSeries (InfinitePlace E × Unit) ℂ := (MvPowerSeries.constantCoeff Q)⁻¹ • Q
    let f_norm : MvPowerSeries (InfinitePlace E × Unit) ℂ := (C.basis 0 j)⁻¹ • B
    MvPowerSeries.constantCoeff B_norm = 1 ∧
    IsUnit F_norm ∧
    B_norm ^ (N ^ 2) * F_norm = MvPowerSeries.rescale (fun _ ↦ (N : ℂ)) f_norm := by
  let Q := M.frame N (fun _ ↦ i, j) _ xγ
  have hraw := signedCharts_shiftedBasis_power_series_eq C γ hN hl hi0 hj0 a B G hB hG xγ hxγ hread
  have hcB : MvPowerSeries.constantCoeff B = C.basis 0 j :=
    constantCoeff_eq_of_alongLine (f := fun z ↦ C.basis z j) hB
  have hcG : MvPowerSeries.constantCoeff G = shiftedBasis C γ i 0 :=
    constantCoeff_eq_of_alongLine hG
  have hg0 : shiftedBasis C γ i 0 ≠ 0 := by
    change Complex.exp _ * C.basis (0 + realImage (-γ)) i ≠ 0
    rw [zero_add]
    exact mul_ne_zero (Complex.exp_ne_zero _) (C.nonzero _ i hi0)
  have hb0 : C.basis 0 j ≠ 0 := C.nonzero 0 j hj0
  have hcc_raw := congrArg MvPowerSeries.constantCoeff hraw
  simp only [map_mul, map_pow, MvPowerSeries.constantCoeff_C, hcG] at hcc_raw
  have hres0 : MvPowerSeries.constantCoeff (B.rescale (fun _ ↦ (N : ℂ))) = C.basis 0 j := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff, MvPowerSeries.coeff_rescale]
    simp [MvPowerSeries.coeff_zero_eq_constantCoeff, hcB]
  rw [hres0] at hcc_raw
  let α : ℂ := C.basis 0 j ^ (N ^ 2 - 1) * M.frame N (fun _ ↦ j, j) _ (C.point 0) *
    (stdLattice.semichar (E := E) (finiteImage ((N : E) • (-γ))))⁻¹
  have hα_eq : shiftedBasis C γ i 0 ^ (N ^ 2) * MvPowerSeries.constantCoeff Q = α * C.basis 0 j :=
    hcc_raw
  have hB0 : MvPowerSeries.constantCoeff ((shiftedBasis C γ i 0)⁻¹ • G) = 1 := by
    rw [constantCoeff_smul_mv, hcG, inv_mul_cancel₀ hg0]
  have hF0 : MvPowerSeries.constantCoeff ((MvPowerSeries.constantCoeff Q)⁻¹ • Q) = 1 := by
    rw [constantCoeff_smul_mv, inv_mul_cancel₀ hq0]
  have hFu : IsUnit ((MvPowerSeries.constantCoeff Q)⁻¹ • Q) := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, hF0]; exact isUnit_one
  refine ⟨hB0, hFu, ?_⟩
  have hcoeff_eq :
      ((shiftedBasis C γ i 0)⁻¹ ^ (N ^ 2) * (MvPowerSeries.constantCoeff Q)⁻¹) * α =
        (C.basis 0 j)⁻¹ := by
    have h1 : (shiftedBasis C γ i 0 ^ (N ^ 2) * MvPowerSeries.constantCoeff Q) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hg0) hq0
    apply mul_left_cancel₀ h1
    calc
      (shiftedBasis C γ i 0 ^ (N ^ 2) * MvPowerSeries.constantCoeff Q) *
          (((shiftedBasis C γ i 0)⁻¹ ^ (N ^ 2) * (MvPowerSeries.constantCoeff Q)⁻¹) * α)
        = (shiftedBasis C γ i 0 ^ (N ^ 2) * (shiftedBasis C γ i 0)⁻¹ ^ (N ^ 2)) *
            (MvPowerSeries.constantCoeff Q * (MvPowerSeries.constantCoeff Q)⁻¹) * α := by ring
      _ = α := by rw [← mul_pow, mul_inv_cancel₀ hg0, one_pow, mul_inv_cancel₀ hq0, one_mul, one_mul]
      _ = (α * C.basis 0 j) * (C.basis 0 j)⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ hb0, mul_one]
      _ = (shiftedBasis C γ i 0 ^ (N ^ 2) * MvPowerSeries.constantCoeff Q) * (C.basis 0 j)⁻¹ := by
          rw [hα_eq]
  calc
    ((shiftedBasis C γ i 0)⁻¹ • G) ^ (N ^ 2) * ((MvPowerSeries.constantCoeff Q)⁻¹ • Q)
      = ((shiftedBasis C γ i 0)⁻¹ ^ (N ^ 2) * (MvPowerSeries.constantCoeff Q)⁻¹) •
          (G ^ (N ^ 2) * Q) := by
        rw [smul_pow, smul_mul_smul_comm]
    _ = ((shiftedBasis C γ i 0)⁻¹ ^ (N ^ 2) * (MvPowerSeries.constantCoeff Q)⁻¹) •
          (MvPowerSeries.C α * B.rescale (fun _ ↦ (N : ℂ))) := by rw [hraw]
    _ = (((shiftedBasis C γ i 0)⁻¹ ^ (N ^ 2) * (MvPowerSeries.constantCoeff Q)⁻¹) * α) •
          B.rescale (fun _ ↦ (N : ℂ)) := by
        rw [← MvPowerSeries.smul_eq_C_mul, smul_smul]
    _ = (C.basis 0 j)⁻¹ • B.rescale (fun _ ↦ (N : ℂ)) := by rw [hcoeff_eq]
    _ = MvPowerSeries.rescale (fun _ ↦ (N : ℂ)) ((C.basis 0 j)⁻¹ • B) :=
        (rescale_smul_mv _ _ _).symm

/-- **Line-evaluation bridge for the shifted section factorization at a rational torsion point `γ`:**
Turns `exists_shiftedBasis_mul_section_eq_entireTheta` directly into the `MvPowerSeries` identity
`G * S i x_γ = c • V.jetSeriesPi a (V.ϱ (finVec (finiteImage γ)) V.vacElem)`. -/
theorem signedCharts_shiftedBasis_mul_section_series_eq {K : Type} [Field K] [NumberField K]
    {ι : K →+* ℂ} {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}
    {E : Type} [Field E] [CMType E] [WeilData E]
    (C : CubicalFibreModel.SignedCharts ι M E)
    {S : M.chart → PointFn M.X} (hS : M.line.IsSection S)
    {c : ℂ} (hc : C.sectionFunction S = c • Space.entireTheta (stdSpace E Unit).vacElem)
    (γ : Unit → E) {i : M.chart}
    (hi0 : LandsIn (C.point (realImage (-γ))) (M.line.opens i))
    (a : InfinitePlace E → ℂ)
    (G : MvPowerSeries (InfinitePlace E × Unit) ℂ)
    (hG : ∀ v, New.MarkedFrame.alongLine v G =
      taylorAtZero (fun t : ℂ ↦ shiftedBasis C γ i (t • ((fun p ↦ a p.1) * v))))
    (xγ : Spec (CommRingCat.of (MvPowerSeries (InfinitePlace E × Unit) ℂ)) ⟶ M.X)
    (hxγ : LandsIn xγ (M.line.opens i))
    (hread : New.MarkedFrame.ReadsMarkedGerms
      (fun w ↦ C.point (w + realImage (-γ))) (fun p ↦ a p.1) xγ) :
    G * S i _ xγ =
      c • (stdSpace E Unit).jetSeriesPi a
        ((stdSpace E Unit).ϱ (finVec (finiteImage γ)) (stdSpace E Unit).vacElem) := by
  let V := stdSpace E Unit
  let φ : 𝒮 V := V.ϱ (finVec (finiteImage γ)) V.vacElem
  have hφ : φ ∈ V.finitePart := Space.rho_finVec_mem_finitePart _ V.vacElem_mem_finitePart
  apply mvPowerSeries_eq_of_forall_line
  intro v
  change New.MarkedFrame.alongLine v _ = New.MarkedFrame.alongLine v _
  rw [MvPowerSeries.smul_eq_C_mul, map_mul, map_mul, alongLine_C, hG v,
    hread _ (hS.1 i) (by simpa using hi0) hxγ v, New.MarkedFrame.alongLine_eq_subst,
    ← Space.taylor_line_eq_subst_jetSeriesPi hφ]
  let w : InfinitePlace E × Unit → ℂ := (fun p ↦ a p.1) * v
  have hp : AnalyticAt ℂ (fun t : ℂ ↦ t • w) 0 := by fun_prop
  have hsh : AnalyticAt ℂ (fun t : ℂ ↦ shiftedBasis C γ i (t • w)) 0 :=
    (shiftedBasis_analyticAt C γ i 0 (by simpa using hi0)).comp_of_eq hp (by simp)
  obtain ⟨hnear_s, ha_s⟩ := C.holomorphic (realImage (-γ)) (hS.1 i) hi0
  have hsec : AnalyticAt ℂ (fun t : ℂ ↦ S i _ (C.point (t • w + realImage (-γ)))) 0 :=
    ha_s.comp_of_eq (hp.add analyticAt_const) (by simp)
  rw [← taylorAtZero_mul hsh hsec, ← taylorAtZero_const_mul]
  apply New.MarkedFrame.taylorAtZero_eq_of_germ
  have hcont : ContinuousAt (fun t : ℂ ↦ t • w + realImage (-γ)) 0 :=
    (by fun_prop : Continuous _).continuousAt
  filter_upwards [hcont.eventually (by simpa using hnear_s)] with t ht
  have h_vec : (fun p : InfinitePlace E × Unit ↦ a p.1 * (t * v p)) = t • w := by
    ext p; simp [w, Pi.mul_apply, Pi.smul_apply]; ring
  rw [h_vec]
  have h1 : shiftedBasis C γ i (t • w) * S i _ (C.point (t • w + realImage (-γ))) =
      ratShift (-γ) (C.sectionFunction S) (t • w) := by
    change (Complex.exp (-(fockForm (InfinitePlace E × Unit) (realImage (-γ)) (t • w) +
        fockForm (InfinitePlace E × Unit) (realImage (-γ)) (realImage (-γ)) / 2)) *
        C.basis (t • w + realImage (-γ)) i) * S i _ (C.point (t • w + realImage (-γ))) =
      Complex.exp (-(fockForm (InfinitePlace E × Unit) (realImage (-γ)) (t • w) +
        fockForm (InfinitePlace E × Unit) (realImage (-γ)) (realImage (-γ)) / 2)) *
        C.sectionFunction S (t • w + realImage (-γ))
    rw [mul_assoc, C.sectionFunction_eq hS ht]
  rw [h1, hc, map_smul, Pi.smul_apply, smul_eq_mul, V.entireTheta_rho γ]

private lemma mul_cancel_scalar (a b z s : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) :
    a⁻¹ * (z * s) = (b / a) * z * (b⁻¹ * s) := by
  field_simp [ha, hb]

/-! ### End-to-end `SignedCharts` discharge of `ERH.IntrinsicWeil.IsRankOneVacuumJetConj` -/

/-- Canonical unit in `(MvPowerSeries X ℂ)ˣ` associated to any power series with constant term `1`
(proof-irrelevant in `h0`). -/
def unitOfConstantCoeffOne {X : Type*} (F : MvPowerSeries X ℂ)
    (h0 : MvPowerSeries.constantCoeff F = 1) : (MvPowerSeries X ℂ)ˣ :=
  (MvPowerSeries.isUnit_iff_constantCoeff.2 (h0.symm ▸ isUnit_one)).unit

private lemma unitOfConstantCoeffOne_val {X : Type*} (F : MvPowerSeries X ℂ)
    (h0 : MvPowerSeries.constantCoeff F = 1) : (unitOfConstantCoeffOne F h0).val = F :=
  IsUnit.unit_spec _

/-- **End-to-end geometric `SignedCharts` bridge into
`ERH.ConjugateDatum.isRankOneVacuumJetConj_of_zeroOrder_and_cubicalRosati`:**
Eliminates ALL power-series identities (`h_cub`, `h_cub'`, `hpow`, `hpow'`, `hJ`, `hJ'`, `hf0`,
`hf'0`, `hB0`, `hB'0`, `hFu`), ALL origin constants (`C.basis 0 j`, `M.frame N (j, j) 0`), AND
ALL `semichar` matching on `N • (-γ)` in favor of:
1. two conjugate `SignedCharts` `C₁` (at `ι`) and `C₂` (at `σ ∘ ι`) of a `CubicalFibreModel M`
   with a global section `S` nonzero on both fibres,
2. origin formal points `(x₀₁, x₀₂)` reading `C₁.point`/`C₂.point` with algebraic `N = 2` frame
   conjugation and ONE algebraic `P.rF` Rosati comparison on the normalized origin frames
   `f₁ = (C₁.basis 0 j)⁻¹ • B₁`, `f₂ = (C₂.basis 0 j)⁻¹ • B₂`, and
3. for every rational `γ : Unit → P.E s`, a Shimura-conjugate rational point `γ' : Unit → E'`
   in the same `stdLattice E' Unit` coset (`finiteImage γ - finiteImage γ' ∈ stdLattice E' Unit`)
   with compatible formal points `(xγ₁, xγ₂)` and the **0-th-order scalar CM-reciprocity identity**
   `σ (shiftedBasis C₁ γ i 0) = ζ(u', γ') * shiftedBasis C₂ γ' i 0`! -/
theorem isRankOneVacuumJetConj_of_signedCharts
    {k K : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    [Field K] [NumberField K]
    {P : Parameters k} {s : ℕ} {s₀ : P.Φ s → ℂ} (σ : ℂ ≃+* ℂ)
    [W : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding)]
    (hsd : ∀ z : 𝔸f (P.E s),
      σ (stdLattice.selfDualAddChar (P.E s) z) =
        @stdLattice.selfDualAddChar
          (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding) _ _ W z)
    (hsemi : ∀ z : 𝔸f (P.E s), z ∈ Ô (P.E s) →
      σ (stdLattice.semichar (E := P.E s) (fun _ : Unit ↦ z)) =
        @stdLattice.semichar
          (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding) Unit _ _ W _
          (fun _ : Unit ↦ z))
    {t : InfinitePlace (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding) → ℂ}
    {ι : K →+* ℂ} {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}
    (C₁ : CubicalFibreModel.SignedCharts ι M (P.E s))
    (C₂ : CubicalFibreModel.SignedCharts (σ.toRingHom.comp ι) M
      (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding))
    {S : M.chart → PointFn M.X} (hS : M.line.IsSection S)
    (hS₁_ne : C₁.sectionFunction S ≠ 0) (hS₂_ne : C₂.sectionFunction S ≠ 0)
    -- Origin chart, frame series `(B₁, B₂)`, `N = 2` algebraic frame conjugation, and `P.rF` Rosati
    {j : M.chart}
    (hj₁ : LandsIn (C₁.point 0) (M.line.opens j))
    (hj₂ : LandsIn (C₂.point 0) (M.line.opens j))
    {B₁ : MvPowerSeries (P.Φ s × Unit) ℂ}
    {B₂ : MvPowerSeries (InfinitePlace (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding) × Unit) ℂ}
    (hB₁ : ∀ v, New.MarkedFrame.alongLine v B₁ =
      taylorAtZero (fun c : ℂ ↦ C₁.basis (c • ((fun p ↦ s₀ p.1) * v)) j))
    (hB₂ : ∀ v, New.MarkedFrame.alongLine v B₂ =
      taylorAtZero (fun c : ℂ ↦ C₂.basis (c • ((fun p ↦ t p.1) * v)) j))
    (x₀₁ : Spec (CommRingCat.of (MvPowerSeries (P.Φ s × Unit) ℂ)) ⟶ M.X)
    (x₀₂ : Spec (CommRingCat.of
      (MvPowerSeries (InfinitePlace (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding) × Unit) ℂ)) ⟶ M.X)
    (hx₀₁ : LandsIn x₀₁ (((M.line.pow (2 ^ 2)).mul (M.line.pull (M.multiple 2)).inv).opens
      (fun _ ↦ j, j)))
    (hx₀₂ : LandsIn x₀₂ (((M.line.pow (2 ^ 2)).mul (M.line.pull (M.multiple 2)).inv).opens
      (fun _ ↦ j, j)))
    (hread₀₁ : New.MarkedFrame.ReadsMarkedGerms C₁.point (fun p ↦ s₀ p.1) x₀₁)
    (hread₀₂ : New.MarkedFrame.ReadsMarkedGerms C₂.point (fun p ↦ t p.1) x₀₂)
    (hcR₀₁ : MvPowerSeries.constantCoeff (M.frame 2 (fun _ ↦ j, j) _ x₀₁) ≠ 0)
    (hcR₀₂ : MvPowerSeries.constantCoeff (M.frame 2 (fun _ ↦ j, j) _ x₀₂) ≠ 0)
    (hR₀ :
      let e := placeEquivOfRingEquiv (P.E s) σ
      ((MvPowerSeries.constantCoeff (M.frame 2 (fun _ ↦ j, j) _ x₀₁))⁻¹ •
        M.frame 2 (fun _ ↦ j, j) _ x₀₁).map (σ : ℂ →+* ℂ) =
      ((MvPowerSeries.constantCoeff (M.frame 2 (fun _ ↦ j, j) _ x₀₂))⁻¹ •
        M.frame 2 (fun _ ↦ j, j) _ x₀₂).rename (Prod.map e.symm id))
    (h_rosati :
      let E' := WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding
      let e : P.Φ s ≃ InfinitePlace E' := placeEquivOfRingEquiv (P.E s) σ
      let rE : P.E s := algebraMap P.F (P.E s) P.rF
      let f₁ : (MvPowerSeries (P.Φ s × Unit) ℂ)ˣ :=
        unitOfConstantCoeffOne ((C₁.basis 0 j)⁻¹ • B₁) (by
          rw [constantCoeff_smul_mv, constantCoeff_eq_of_alongLine (f := fun z ↦ C₁.basis z j) hB₁,
            inv_mul_cancel₀ (C₁.nonzero 0 j hj₁)])
      let f₂ : (MvPowerSeries (InfinitePlace E' × Unit) ℂ)ˣ :=
        unitOfConstantCoeffOne ((C₂.basis 0 j)⁻¹ • B₂) (by
          rw [constantCoeff_smul_mv, constantCoeff_eq_of_alongLine (f := fun z ↦ C₂.basis z j) hB₂,
            inv_mul_cancel₀ (C₂.nonzero 0 j hj₂)])
      (ERH.PhysicalTransport.rosatiRatio f₁
        (fun i : P.Φ s × Unit ↦ Φ i.1 rE)
        (fun j : P.Φ s × Unit ↦ Φ j.1 (star rE))).val.map (σ : ℂ →+* ℂ) =
      (ERH.PhysicalTransport.rosatiRatio f₂
        (fun i : InfinitePlace E' × Unit ↦ Φ i.1 (rE : E'))
        (fun j : InfinitePlace E' × Unit ↦ Φ j.1 (star rE : E'))).val.rename
        (Prod.map id (Prod.map e.symm id)))
    -- Shimura-conjugate rational torsion points + algebraic section/frame + 0-th-order scalar law
    (h_tors :
      let E' := WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding
      let e : P.Φ s ≃ InfinitePlace E' := placeEquivOfRingEquiv (P.E s) σ
      let β : 𝔸f (P.E s) →+ 𝔸f E' := AddMonoidHom.id (𝔸f (P.E s))
      ∀ γ : Unit → P.E s,
        ∃ (γ' : Unit → E')
          (_ : β ∘ finiteImage γ - finiteImage γ' ∈ stdLattice E' Unit)
          (N : ℕ) (i : M.chart)
          (G₁ : MvPowerSeries (P.Φ s × Unit) ℂ)
          (G₂ : MvPowerSeries (InfinitePlace E' × Unit) ℂ)
          (xγ₁ : Spec (CommRingCat.of (MvPowerSeries (P.Φ s × Unit) ℂ)) ⟶ M.X)
          (xγ₂ : Spec (CommRingCat.of (MvPowerSeries (InfinitePlace E' × Unit) ℂ)) ⟶ M.X),
          1 ≤ N ∧
          (N : P.E s) • (-γ) ∈ idealLattice (P.E s) Unit ∧
          (N : E') • (-γ') ∈ idealLattice E' Unit ∧
          LandsIn (C₁.point (realImage (-γ))) (M.line.opens i) ∧
          LandsIn (C₂.point (realImage (-γ'))) (M.line.opens i) ∧
          (∀ v, New.MarkedFrame.alongLine v G₁ =
            taylorAtZero (fun c : ℂ ↦ shiftedBasis C₁ γ i (c • ((fun p ↦ s₀ p.1) * v)))) ∧
          (∀ v, New.MarkedFrame.alongLine v G₂ =
            taylorAtZero (fun c : ℂ ↦ shiftedBasis C₂ γ' i (c • ((fun p ↦ t p.1) * v)))) ∧
          LandsIn xγ₁ (M.line.opens i) ∧
          LandsIn xγ₂ (M.line.opens i) ∧
          LandsIn xγ₁ (((M.line.pow (N ^ 2)).mul (M.line.pull (M.multiple N)).inv).opens
            (fun _ ↦ i, j)) ∧
          LandsIn xγ₂ (((M.line.pow (N ^ 2)).mul (M.line.pull (M.multiple N)).inv).opens
            (fun _ ↦ i, j)) ∧
          New.MarkedFrame.ReadsMarkedGerms
            (fun w ↦ C₁.point (w + realImage (-γ))) (fun p ↦ s₀ p.1) xγ₁ ∧
          New.MarkedFrame.ReadsMarkedGerms
            (fun w ↦ C₂.point (w + realImage (-γ'))) (fun p ↦ t p.1) xγ₂ ∧
          MvPowerSeries.constantCoeff (M.frame N (fun _ ↦ i, j) _ xγ₁) ≠ 0 ∧
          MvPowerSeries.constantCoeff (M.frame N (fun _ ↦ i, j) _ xγ₂) ≠ 0 ∧
          ((MvPowerSeries.constantCoeff (M.frame N (fun _ ↦ i, j) _ xγ₁))⁻¹ •
            M.frame N (fun _ ↦ i, j) _ xγ₁).map (σ : ℂ →+* ℂ) =
          ((MvPowerSeries.constantCoeff (M.frame N (fun _ ↦ i, j) _ xγ₂))⁻¹ •
            M.frame N (fun _ ↦ i, j) _ xγ₂).rename (Prod.map e.symm id) ∧
          (S i _ xγ₁).map (σ : ℂ →+* ℂ) = (S i _ xγ₂).rename (Prod.map e.symm id) ∧
          σ (shiftedBasis C₁ γ i 0) =
            ((@stdLattice.selfDualAddChar E' _ _ W
              (stdLattice.half (E := E') *
                star (β ∘ finiteImage γ - finiteImage γ') ⬝ᵥ finiteImage γ') : ℂ)⁻¹ *
              (@stdLattice.semichar E' Unit _ _ W _
                (β ∘ finiteImage γ - finiteImage γ'))⁻¹) *
              shiftedBasis C₂ γ' i 0) :
    @IsRankOneVacuumJetConj k _ _ _ P s s₀ σ
      (CMType.conjBy σ).toPlaceEmbedding.Φ (CMType.conjBy σ).toPlaceEmbedding.mk_Φ
      (placeEquivOfRingEquiv (P.E s) σ) W t := by
  let E' := WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding
  let e : P.Φ s ≃ InfinitePlace E' := placeEquivOfRingEquiv (P.E s) σ
  obtain ⟨c₁, hc₁_eq, -⟩ := exists_shiftedBasis_mul_section_eq_entireTheta C₁ hS
  obtain ⟨c₂, hc₂_eq, -⟩ := exists_shiftedBasis_mul_section_eq_entireTheta C₂ hS
  have hc₁_ne : c₁ ≠ 0 := fun h0 ↦ hS₁_ne (by rw [hc₁_eq, h0, zero_smul])
  have hc₂_ne : c₂ ≠ 0 := fun h0 ↦ hS₂_ne (by rw [hc₂_eq, h0, zero_smul])
  have hf₁_cc : MvPowerSeries.constantCoeff ((C₁.basis 0 j)⁻¹ • B₁) = 1 := by
    rw [constantCoeff_smul_mv, constantCoeff_eq_of_alongLine (f := fun z ↦ C₁.basis z j) hB₁,
      inv_mul_cancel₀ (C₁.nonzero 0 j hj₁)]
  have hf₂_cc : MvPowerSeries.constantCoeff ((C₂.basis 0 j)⁻¹ • B₂) = 1 := by
    rw [constantCoeff_smul_mv, constantCoeff_eq_of_alongLine (f := fun z ↦ C₂.basis z j) hB₂,
      inv_mul_cancel₀ (C₂.nonzero 0 j hj₂)]
  let f₁ : (MvPowerSeries (P.Φ s × Unit) ℂ)ˣ := unitOfConstantCoeffOne ((C₁.basis 0 j)⁻¹ • B₁) hf₁_cc
  let f₂ : (MvPowerSeries (InfinitePlace E' × Unit) ℂ)ˣ :=
    unitOfConstantCoeffOne ((C₂.basis 0 j)⁻¹ • B₂) hf₂_cc
  have hf₁0 : MvPowerSeries.constantCoeff f₁.val = 1 := by
    rw [unitOfConstantCoeffOne_val]; exact hf₁_cc
  have hf₂0 : MvPowerSeries.constantCoeff f₂.val = 1 := by
    rw [unitOfConstantCoeffOne_val]; exact hf₂_cc
  -- Build normalized `N = 2` origin cubical multipliers `(g₁, g₂)` via `signedCharts_normalized_shiftedBasis_power_series_eq` at `γ = 0`
  have h0_mem₁ : (2 : P.E s) • (-(0 : Unit → P.E s)) ∈ idealLattice (P.E s) Unit := by
    simp
  have h0_mem₂ : (2 : E') • (-(0 : Unit → E')) ∈ idealLattice E' Unit := by
    simp
  have hsh0₁ (v : P.Φ s × Unit → ℂ) :
      New.MarkedFrame.alongLine v B₁ =
        taylorAtZero (fun c : ℂ ↦ shiftedBasis C₁ 0 j (c • ((fun p ↦ s₀ p.1) * v))) := by
    have hfun : shiftedBasis C₁ 0 j = fun w ↦ C₁.basis w j := by
      funext w
      change Complex.exp (-(fockForm _ (realImage (-0)) w +
        fockForm _ (realImage (-0)) (realImage (-0)) / 2)) * C₁.basis (w + realImage (-0)) j = _
      simp [neg_zero, realImage_zero]
    rw [hfun]
    exact hB₁ v
  have hsh0₂ (v : InfinitePlace E' × Unit → ℂ) :
      New.MarkedFrame.alongLine v B₂ =
        taylorAtZero (fun c : ℂ ↦ shiftedBasis C₂ 0 j (c • ((fun p ↦ t p.1) * v))) := by
    have hfun : shiftedBasis C₂ 0 j = fun w ↦ C₂.basis w j := by
      funext w
      change Complex.exp (-(fockForm _ (realImage (-0)) w +
        fockForm _ (realImage (-0)) (realImage (-0)) / 2)) * C₂.basis (w + realImage (-0)) j = _
      simp [neg_zero, realImage_zero]
    rw [hfun]
    exact hB₂ v
  have hread₀₁' : New.MarkedFrame.ReadsMarkedGerms
      (fun w ↦ C₁.point (w + realImage (-(0 : Unit → P.E s)))) (fun p ↦ s₀ p.1) x₀₁ := by
    intro U g hg h0 hx v
    have h := hread₀₁ (U := U) g hg (by simpa [neg_zero, realImage_zero] using h0) hx v
    simpa [neg_zero, realImage_zero] using h
  have hread₀₂' : New.MarkedFrame.ReadsMarkedGerms
      (fun w ↦ C₂.point (w + realImage (-(0 : Unit → E')))) (fun p ↦ t p.1) x₀₂ := by
    intro U g hg h0 hx v
    have h := hread₀₂ (U := U) g hg (by simpa [neg_zero, realImage_zero] using h0) hx v
    simpa [neg_zero, realImage_zero] using h
  obtain ⟨-, hF₀₁_u, hcub₁_mul⟩ := signedCharts_normalized_shiftedBasis_power_series_eq
    C₁ 0 (by omega : 1 ≤ 2) h0_mem₁ (by simpa [neg_zero, realImage_zero] using hj₁) hj₁ s₀ B₁ B₁ hB₁ hsh0₁ x₀₁ hx₀₁ hread₀₁' hcR₀₁
  obtain ⟨-, hF₀₂_u, hcub₂_mul⟩ := signedCharts_normalized_shiftedBasis_power_series_eq
    C₂ 0 (by omega : 1 ≤ 2) h0_mem₂ (by simpa [neg_zero, realImage_zero] using hj₂) hj₂ t B₂ B₂ hB₂ hsh0₂ x₀₂ hx₀₂ hread₀₂' hcR₀₂
  have hsh_eval₁ : shiftedBasis C₁ 0 j 0 = C₁.basis 0 j := by
    change Complex.exp (-(fockForm _ (realImage (-0)) 0 +
      fockForm _ (realImage (-0)) (realImage (-0)) / 2)) * C₁.basis (0 + realImage (-0)) j = _
    simp [neg_zero, realImage_zero]
  have hsh_eval₂ : shiftedBasis C₂ 0 j 0 = C₂.basis 0 j := by
    change Complex.exp (-(fockForm _ (realImage (-0)) 0 +
      fockForm _ (realImage (-0)) (realImage (-0)) / 2)) * C₂.basis (0 + realImage (-0)) j = _
    simp [neg_zero, realImage_zero]
  rw [hsh_eval₁] at hcub₁_mul
  rw [hsh_eval₂] at hcub₂_mul
  simp only [Nat.cast_ofNat] at hcub₁_mul hcub₂_mul
  let g₁ : MvPowerSeries (P.Φ s × Unit) ℂ := (hF₀₁_u.unit⁻¹ : (MvPowerSeries (P.Φ s × Unit) ℂ)ˣ).val
  let g₂ : MvPowerSeries (InfinitePlace E' × Unit) ℂ :=
    (hF₀₂_u.unit⁻¹ : (MvPowerSeries (InfinitePlace E' × Unit) ℂ)ˣ).val
  have hg₁_mul : g₁ * ((MvPowerSeries.constantCoeff (M.frame 2 (fun _ ↦ j, j) _ x₀₁))⁻¹ •
      M.frame 2 (fun _ ↦ j, j) _ x₀₁) = 1 := by
    rw [← hF₀₁_u.unit_spec]
    exact Units.inv_mul hF₀₁_u.unit
  have hg₂_mul : g₂ * ((MvPowerSeries.constantCoeff (M.frame 2 (fun _ ↦ j, j) _ x₀₂))⁻¹ •
      M.frame 2 (fun _ ↦ j, j) _ x₀₂) = 1 := by
    rw [← hF₀₂_u.unit_spec]
    exact Units.inv_mul hF₀₂_u.unit
  have h_cub₁ : f₁.val ^ 4 = g₁ * MvPowerSeries.rescale (fun _ ↦ (2 : ℂ)) f₁.val := by
    rw [unitOfConstantCoeffOne_val, show (4 : ℕ) = 2 ^ 2 from rfl, ← hcub₁_mul, mul_left_comm,
      hg₁_mul, mul_one]
  have h_cub₂ : f₂.val ^ 4 = g₂ * MvPowerSeries.rescale (fun _ ↦ (2 : ℂ)) f₂.val := by
    rw [unitOfConstantCoeffOne_val, show (4 : ℕ) = 2 ^ 2 from rfl, ← hcub₂_mul, mul_left_comm,
      hg₂_mul, mul_one]
  have hg : g₁.map (σ : ℂ →+* ℂ) = g₂.rename (Prod.map e.symm id) := by
    have hF_map_u : IsUnit (((MvPowerSeries.constantCoeff (M.frame 2 (fun _ ↦ j, j) _ x₀₁))⁻¹ •
        M.frame 2 (fun _ ↦ j, j) _ x₀₁).map (σ : ℂ →+* ℂ)) :=
      hF₀₁_u.map (MvPowerSeries.map (σ : ℂ →+* ℂ))
    refine hF_map_u.mul_right_cancel ?_
    have hL : g₁.map (σ : ℂ →+* ℂ) *
        (((MvPowerSeries.constantCoeff (M.frame 2 (fun _ ↦ j, j) _ x₀₁))⁻¹ •
          M.frame 2 (fun _ ↦ j, j) _ x₀₁).map (σ : ℂ →+* ℂ)) = 1 := by
      rw [← map_mul (MvPowerSeries.map (σ : ℂ →+* ℂ)), hg₁_mul, map_one]
    have hR : g₂.rename (Prod.map e.symm id) *
        (((MvPowerSeries.constantCoeff (M.frame 2 (fun _ ↦ j, j) _ x₀₁))⁻¹ •
          M.frame 2 (fun _ ↦ j, j) _ x₀₁).map (σ : ℂ →+* ℂ)) = 1 := by
      have hR₀' :
          ((MvPowerSeries.constantCoeff (M.frame 2 (fun _ ↦ j, j) _ x₀₁))⁻¹ •
            M.frame 2 (fun _ ↦ j, j) _ x₀₁).map (σ : ℂ →+* ℂ) =
          ((MvPowerSeries.constantCoeff (M.frame 2 (fun _ ↦ j, j) _ x₀₂))⁻¹ •
            M.frame 2 (fun _ ↦ j, j) _ x₀₂).rename (Prod.map e.symm id) := hR₀
      rw [hR₀', ← map_mul (MvPowerSeries.rename (Prod.map e.symm id)), hg₂_mul, map_one]
    exact hL.trans hR.symm
  refine ERH.ConjugateDatum.isRankOneVacuumJetConj_of_zeroOrder_and_cubicalRosati
    σ W hsd hsemi f₁ f₂ hf₁0 hf₂0 h_cub₁ h_cub₂ hg h_rosati (c := c₂ / σ c₁) fun γ ↦ ?_
  obtain ⟨γ', hu', N, i, G₁, G₂, xγ₁, xγ₂, hN, hl₁, hl₂, hi₁, hi₂, hG₁, hG₂, hxS₁, hxS₂,
    hxF₁, hxF₂, hread₁, hread₂, hcQ₁, hcQ₂, hQ_eq, hS_eq, hscalar⟩ := h_tors γ
  obtain ⟨hB₁0, hF₁_u, hpow₁⟩ := signedCharts_normalized_shiftedBasis_power_series_eq
    C₁ γ hN hl₁ hi₁ hj₁ s₀ B₁ G₁ hB₁ hG₁ xγ₁ hxF₁ hread₁ hcQ₁
  obtain ⟨hB₂0, -, hpow₂⟩ := signedCharts_normalized_shiftedBasis_power_series_eq
    C₂ γ' hN hl₂ hi₂ hj₂ t B₂ G₂ hB₂ hG₂ xγ₂ hxF₂ hread₂ hcQ₂
  have hpow₁' : ((shiftedBasis C₁ γ i 0)⁻¹ • G₁) ^ (N ^ 2) *
      ((MvPowerSeries.constantCoeff (M.frame N (fun _ ↦ i, j) _ xγ₁))⁻¹ •
        M.frame N (fun _ ↦ i, j) _ xγ₁) =
      MvPowerSeries.rescale (fun _ ↦ (N : ℂ)) f₁.val := by
    rw [unitOfConstantCoeffOne_val]
    exact hpow₁
  have hpow₂' : ((shiftedBasis C₂ γ' i 0)⁻¹ • G₂) ^ (N ^ 2) *
      ((MvPowerSeries.constantCoeff (M.frame N (fun _ ↦ i, j) _ xγ₂))⁻¹ •
        M.frame N (fun _ ↦ i, j) _ xγ₂) =
      MvPowerSeries.rescale (fun _ ↦ (N : ℂ)) f₂.val := by
    rw [unitOfConstantCoeffOne_val]
    exact hpow₂
  have hGS₁ := signedCharts_shiftedBasis_mul_section_series_eq C₁ hS hc₁_eq γ hi₁ s₀ G₁ hG₁
    xγ₁ hxS₁ hread₁
  have hGS₂ := signedCharts_shiftedBasis_mul_section_series_eq C₂ hS hc₂_eq γ' hi₂ t G₂ hG₂
    xγ₂ hxS₂ hread₂
  have hg₁0 : shiftedBasis C₁ γ i 0 ≠ 0 := by
    change Complex.exp _ * C₁.basis (0 + realImage (-γ)) i ≠ 0
    rw [zero_add]
    exact mul_ne_zero (Complex.exp_ne_zero _) (C₁.nonzero _ i hi₁)
  have hg₂0 : shiftedBasis C₂ γ' i 0 ≠ 0 := by
    change Complex.exp _ * C₂.basis (0 + realImage (-γ')) i ≠ 0
    rw [zero_add]
    exact mul_ne_zero (Complex.exp_ne_zero _) (C₂.nonzero _ i hi₂)
  have hJ₁ : (stdSpace (P.E s) Unit).jetSeriesPi s₀
      ((stdSpace (P.E s) Unit).ϱ (finVec (finiteImage γ)) (stdSpace (P.E s) Unit).vacElem) =
      (c₁⁻¹ * shiftedBasis C₁ γ i 0) • (((shiftedBasis C₁ γ i 0)⁻¹ • G₁) * S i _ xγ₁) := by
    rw [smul_mul_assoc, smul_smul, mul_assoc, mul_inv_cancel₀ hg₁0, mul_one, hGS₁, smul_smul,
      inv_mul_cancel₀ hc₁_ne, one_smul]
  have hJ₂ : (stdSpace E' Unit).jetSeriesPi t
      ((stdSpace E' Unit).ϱ (finVec (finiteImage γ')) (stdSpace E' Unit).vacElem) =
      (c₂⁻¹ * shiftedBasis C₂ γ' i 0) • (((shiftedBasis C₂ γ' i 0)⁻¹ • G₂) * S i _ xγ₂) := by
    rw [smul_mul_assoc, smul_smul, mul_assoc, mul_inv_cancel₀ hg₂0, mul_one, hGS₂, smul_smul,
      inv_mul_cancel₀ hc₂_ne, one_smul]
  refine ⟨γ', hu', N, by omega,
    (shiftedBasis C₁ γ i 0)⁻¹ • G₁, (shiftedBasis C₂ γ' i 0)⁻¹ • G₂,
    (MvPowerSeries.constantCoeff (M.frame N (fun _ ↦ i, j) _ xγ₁))⁻¹ • M.frame N (fun _ ↦ i, j) _ xγ₁,
    (MvPowerSeries.constantCoeff (M.frame N (fun _ ↦ i, j) _ xγ₂))⁻¹ • M.frame N (fun _ ↦ i, j) _ xγ₂,
    S i _ xγ₁, S i _ xγ₂,
    c₁⁻¹ * shiftedBasis C₁ γ i 0, c₂⁻¹ * shiftedBasis C₂ γ' i 0,
    hB₁0, hB₂0, hF₁_u, hQ_eq, hpow₁', hpow₂', hS_eq, hJ₁, hJ₂, ?_⟩
  rw [map_mul, map_inv₀, hscalar]
  exact mul_cancel_scalar (σ c₁) c₂ _ _ ((map_ne_zero (σ : ℂ →+* ℂ)).2 hc₁_ne) hc₂_ne

open New.Space in
/-- **Product-scheme-FREE (`A × A`-FREE, `h_rosati`-FREE) discharge of `IsRankOneVacuumJetConj`
directly from `SignedCharts` + `HasTraceOnePicardLaw` (`powers.1` on the flagship endpoint):**
Replaces the 2-variable `Fin 2 × X` Rosati hypothesis `h_rosati` and explicit `hR₀` in
`isRankOneVacuumJetConj_of_signedCharts` with `SignedChartsTraceOneQuadratic` (`exists_traceOneSquare_frame_of_hasTraceOnePicardLaw`
+ `SignedCharts.traceOneRatioPow_two_map_eq_rename`) and
`ERH.PhysicalTransport.isJetConjugateToPi_finVec_of_zeroOrder_and_cubicalTraceOne`! -/
theorem isRankOneVacuumJetConj_of_signedCharts_traceOne
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {K : Type} [Field K] [NumberField K]
    {P : Parameters k} {s : ℕ} {s₀ : P.Φ s → ℂ} (σ : ℂ ≃+* ℂ)
    (W : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding))
    (hsd : ∀ z : 𝔸f (P.E s),
      σ (stdLattice.selfDualAddChar (P.E s) z) =
        @stdLattice.selfDualAddChar
          (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding) _ _ W z)
    (hsemi : ∀ z : 𝔸f (P.E s), z ∈ Ô (P.E s) →
      σ (stdLattice.semichar (E := P.E s) (fun _ : Unit ↦ z)) =
        @stdLattice.semichar
          (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding) Unit _ _ W _
          (fun _ : Unit ↦ z))
    {t : InfinitePlace (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding) → ℂ}
    {ι : K →+* ℂ} {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}
    [New.ModuleObj (𝓞 (P.E s)) M.group]
    (u : New.Uniformisation ((Over.pullback (CubicalFibreModel.complexBase ι)).obj M.group)
      (P.Φ s × Unit → ℂ))
    (heq_u : ∀ z,
      let base := New.Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s))
        (CubicalFibreModel.complexBase ι) (A := M.group)
      let c := (Over.mapPullbackAdj (CubicalFibreModel.complexBase ι)).counit.app M.group
      u.expMap (cmActionFock (P.E s) Unit (traceOneStarInt (P.E s)) z) =
        u.expMap z ≫ base.pointEquiv.symm (c ≫ (traceOneStarInt (P.E s) • 𝟙 M.group)))
    (h_law : CubicalFibreModel.HasTraceOnePicardLaw (E := P.E s)
      (M.line.pull ((Over.mapPullbackAdj (CubicalFibreModel.complexBase ι)).counit.app M.group).left)
      (New.atGeneric (O := ℂ) u.expMap))
    (C₁ : CubicalFibreModel.SignedCharts ι M (P.E s))
    (C₂ : CubicalFibreModel.SignedCharts (σ.toRingHom.comp ι) M
      (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding))
    (hb_pt₁ : ∀ z, C₁.point z ≫ (traceOneStarInt (P.E s) • 𝟙 M.group).left =
      C₁.point (cmActionFock (P.E s) Unit (traceOneStarInt (P.E s)) z))
    (hc_pt₁ : ∀ z, C₁.point z ≫ ((1 + traceOneStarInt (P.E s)) • 𝟙 M.group).left =
      C₁.point (z + cmActionFock (P.E s) Unit (traceOneStarInt (P.E s)) z))
    (hb_pt₂ : ∀ z, C₂.point z ≫ (traceOneStarInt (P.E s) • 𝟙 M.group).left =
      C₂.point (cmActionFock (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding) Unit
        ⟨(traceOneStarInt (P.E s) : P.E s), (traceOneStarInt (P.E s)).2⟩ z))
    (hc_pt₂ : ∀ z, C₂.point z ≫ ((1 + traceOneStarInt (P.E s)) • 𝟙 M.group).left =
      C₂.point (z + cmActionFock (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding) Unit
        ⟨(traceOneStarInt (P.E s) : P.E s), (traceOneStarInt (P.E s)).2⟩ z))
    {S : M.chart → PointFn M.X} (hS : M.line.IsSection S)
    (hS₁_ne : C₁.sectionFunction S ≠ 0) (hS₂_ne : C₂.sectionFunction S ≠ 0)
    {j : M.chart}
    (hj₁ : LandsIn (C₁.point 0) (M.line.opens j))
    (hj₂ : LandsIn (C₂.point 0) (M.line.opens j))
    {B₁ : MvPowerSeries (P.Φ s × Unit) ℂ}
    {B₂ : MvPowerSeries (InfinitePlace (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding) × Unit) ℂ}
    (hB₁ : ∀ v, New.MarkedFrame.alongLine v B₁ =
      taylorAtZero (fun c : ℂ ↦ C₁.basis (c • ((fun p ↦ s₀ p.1) * v)) j))
    (hB₂ : ∀ v, New.MarkedFrame.alongLine v B₂ =
      taylorAtZero (fun c : ℂ ↦ C₂.basis (c • ((fun p ↦ t p.1) * v)) j))
    (x₀₁ : Spec (CommRingCat.of (MvPowerSeries (P.Φ s × Unit) ℂ)) ⟶ M.X)
    (x₀₂ : Spec (CommRingCat.of
      (MvPowerSeries (InfinitePlace (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding) × Unit) ℂ)) ⟶ M.X)
    (hx₀₁_cub : LandsIn x₀₁ (((M.line.pow (2 ^ 2)).mul (M.line.pull (M.multiple 2)).inv).opens
      (fun _ ↦ j, j)))
    (hx₀₂_cub : LandsIn x₀₂ (((M.line.pow (2 ^ 2)).mul (M.line.pull (M.multiple 2)).inv).opens
      (fun _ ↦ j, j)))
    (hx₀₁_tr : LandsIn x₀₁ ((M.traceOneSquareBundle (traceOneStarInt (P.E s) • 𝟙 M.group).left
      ((1 + traceOneStarInt (P.E s)) • 𝟙 M.group).left).opens ((fun _ ↦ j, fun _ ↦ j), fun _ ↦ j)))
    (hx₀₂_tr : LandsIn x₀₂ ((M.traceOneSquareBundle (traceOneStarInt (P.E s) • 𝟙 M.group).left
      ((1 + traceOneStarInt (P.E s)) • 𝟙 M.group).left).opens ((fun _ ↦ j, fun _ ↦ j), fun _ ↦ j)))
    (hread₀₁ : New.MarkedFrame.ReadsMarkedGerms C₁.point (fun p ↦ s₀ p.1) x₀₁)
    (hread₀₂ : New.MarkedFrame.ReadsMarkedGerms C₂.point (fun p ↦ t p.1) x₀₂)
    (hconj₀ :
      let e := placeEquivOfRingEquiv (P.E s) σ
      specMap (MvPowerSeries.map (σ : ℂ →+* ℂ)) ≫ x₀₁ =
        specMap (MvPowerSeries.rename (R := ℂ) (Prod.map e.symm id)).toRingHom ≫ x₀₂)
    (h_tors :
      let E' := WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding
      let e : P.Φ s ≃ InfinitePlace E' := placeEquivOfRingEquiv (P.E s) σ
      let β : 𝔸f (P.E s) →+ 𝔸f E' := AddMonoidHom.id (𝔸f (P.E s))
      ∀ γ : Unit → P.E s,
        ∃ (γ' : Unit → E')
          (_ : β ∘ finiteImage γ - finiteImage γ' ∈ stdLattice E' Unit)
          (N : ℕ) (i : M.chart)
          (G₁ : MvPowerSeries (P.Φ s × Unit) ℂ)
          (G₂ : MvPowerSeries (InfinitePlace E' × Unit) ℂ)
          (xγ₁ : Spec (CommRingCat.of (MvPowerSeries (P.Φ s × Unit) ℂ)) ⟶ M.X)
          (xγ₂ : Spec (CommRingCat.of (MvPowerSeries (InfinitePlace E' × Unit) ℂ)) ⟶ M.X),
          1 ≤ N ∧
          (N : P.E s) • (-γ) ∈ idealLattice (P.E s) Unit ∧
          (N : E') • (-γ') ∈ idealLattice E' Unit ∧
          LandsIn (C₁.point (realImage (-γ))) (M.line.opens i) ∧
          LandsIn (C₂.point (realImage (-γ'))) (M.line.opens i) ∧
          (∀ v, New.MarkedFrame.alongLine v G₁ =
            taylorAtZero (fun c : ℂ ↦ shiftedBasis C₁ γ i (c • ((fun p ↦ s₀ p.1) * v)))) ∧
          (∀ v, New.MarkedFrame.alongLine v G₂ =
            taylorAtZero (fun c : ℂ ↦ shiftedBasis C₂ γ' i (c • ((fun p ↦ t p.1) * v)))) ∧
          LandsIn xγ₁ (M.line.opens i) ∧
          LandsIn xγ₂ (M.line.opens i) ∧
          LandsIn xγ₁ (((M.line.pow (N ^ 2)).mul (M.line.pull (M.multiple N)).inv).opens
            (fun _ ↦ i, j)) ∧
          LandsIn xγ₂ (((M.line.pow (N ^ 2)).mul (M.line.pull (M.multiple N)).inv).opens
            (fun _ ↦ i, j)) ∧
          New.MarkedFrame.ReadsMarkedGerms
            (fun w ↦ C₁.point (w + realImage (-γ))) (fun p ↦ s₀ p.1) xγ₁ ∧
          New.MarkedFrame.ReadsMarkedGerms
            (fun w ↦ C₂.point (w + realImage (-γ'))) (fun p ↦ t p.1) xγ₂ ∧
          MvPowerSeries.constantCoeff (M.frame N (fun _ ↦ i, j) _ xγ₁) ≠ 0 ∧
          MvPowerSeries.constantCoeff (M.frame N (fun _ ↦ i, j) _ xγ₂) ≠ 0 ∧
          ((MvPowerSeries.constantCoeff (M.frame N (fun _ ↦ i, j) _ xγ₁))⁻¹ •
            M.frame N (fun _ ↦ i, j) _ xγ₁).map (σ : ℂ →+* ℂ) =
          ((MvPowerSeries.constantCoeff (M.frame N (fun _ ↦ i, j) _ xγ₂))⁻¹ •
            M.frame N (fun _ ↦ i, j) _ xγ₂).rename (Prod.map e.symm id) ∧
          (S i _ xγ₁).map (σ : ℂ →+* ℂ) = (S i _ xγ₂).rename (Prod.map e.symm id) ∧
          σ (shiftedBasis C₁ γ i 0) =
            ((@stdLattice.selfDualAddChar E' _ _ W
              (stdLattice.half (E := E') *
                star (β ∘ finiteImage γ - finiteImage γ') ⬝ᵥ finiteImage γ') : ℂ)⁻¹ *
              (@stdLattice.semichar E' Unit _ _ W _
                (β ∘ finiteImage γ - finiteImage γ'))⁻¹) *
              shiftedBasis C₂ γ' i 0) :
    @IsRankOneVacuumJetConj k _ _ _ P s s₀ σ
      (CMType.conjBy σ).toPlaceEmbedding.Φ (CMType.conjBy σ).toPlaceEmbedding.mk_Φ
      (placeEquivOfRingEquiv (P.E s) σ) W t := by
  let E' := WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding
  let e : P.Φ s ≃ InfinitePlace E' := placeEquivOfRingEquiv (P.E s) σ
  let : WeilData E' := W
  obtain ⟨W_tr, hW_tr⟩ :=
    CubicalFibreModel.exists_traceOneSquare_frame_of_hasTraceOnePicardLaw ι M u heq_u h_law
  obtain ⟨c₁, hc₁_eq, -⟩ := exists_shiftedBasis_mul_section_eq_entireTheta C₁ hS
  obtain ⟨c₂, hc₂_eq, -⟩ := exists_shiftedBasis_mul_section_eq_entireTheta C₂ hS
  have hc₁_ne : c₁ ≠ 0 := fun h0 ↦ hS₁_ne (by rw [hc₁_eq, h0, zero_smul])
  have hc₂_ne : c₂ ≠ 0 := fun h0 ↦ hS₂_ne (by rw [hc₂_eq, h0, zero_smul])
  have hf₁_cc : MvPowerSeries.constantCoeff ((C₁.basis 0 j)⁻¹ • B₁) = 1 := by
    rw [constantCoeff_smul_mv, constantCoeff_eq_of_alongLine (f := fun z ↦ C₁.basis z j) hB₁,
      inv_mul_cancel₀ (C₁.nonzero 0 j hj₁)]
  have hf₂_cc : MvPowerSeries.constantCoeff ((C₂.basis 0 j)⁻¹ • B₂) = 1 := by
    rw [constantCoeff_smul_mv, constantCoeff_eq_of_alongLine (f := fun z ↦ C₂.basis z j) hB₂,
      inv_mul_cancel₀ (C₂.nonzero 0 j hj₂)]
  let f₁ : (MvPowerSeries (P.Φ s × Unit) ℂ)ˣ := unitOfConstantCoeffOne ((C₁.basis 0 j)⁻¹ • B₁) hf₁_cc
  let f₂ : (MvPowerSeries (InfinitePlace E' × Unit) ℂ)ˣ :=
    unitOfConstantCoeffOne ((C₂.basis 0 j)⁻¹ • B₂) hf₂_cc
  have hf₁0 : MvPowerSeries.constantCoeff f₁.val = 1 := by
    rw [unitOfConstantCoeffOne_val]; exact hf₁_cc
  have hf₂0 : MvPowerSeries.constantCoeff f₂.val = 1 := by
    rw [unitOfConstantCoeffOne_val]; exact hf₂_cc
  have hf₁_al (v : P.Φ s × Unit → ℂ) : New.MarkedFrame.alongLine v f₁.val =
      taylorAtZero (fun c : ℂ ↦ C₁.basis (c • ((fun p ↦ s₀ p.1) * v)) j / C₁.basis 0 j) := by
    rw [unitOfConstantCoeffOne_val, MvPowerSeries.smul_eq_C_mul, map_mul, alongLine_C, hB₁ v,
      ← taylorAtZero_const_mul]
    congr 1; funext c; ring
  have hf₂_al (v : InfinitePlace E' × Unit → ℂ) : New.MarkedFrame.alongLine v f₂.val =
      taylorAtZero (fun c : ℂ ↦ C₂.basis (c • ((fun p ↦ t p.1) * v)) j / C₂.basis 0 j) := by
    rw [unitOfConstantCoeffOne_val, MvPowerSeries.smul_eq_C_mul, map_mul, alongLine_C, hB₂ v,
      ← taylorAtZero_const_mul]
    congr 1; funext c; ring
  have htr_eq := C₁.traceOneRatioPow_two_map_eq_rename σ C₂ (traceOneStarInt (P.E s))
    (by rw [star_traceOneStarInt]; ring) hb_pt₁ hc_pt₁ hb_pt₂ hc_pt₂ hW_tr hj₁ hj₂ s₀ t
    f₁ hf₁_al f₂ hf₂_al x₀₁ x₀₂ hx₀₁_tr hx₀₂_tr hread₀₁ hread₀₂ hconj₀
  have hcR₀₁ : MvPowerSeries.constantCoeff (M.frame 2 (fun _ ↦ j, j) _ x₀₁) ≠ 0 :=
    ((MvPowerSeries.isUnit_iff_constantCoeff).1 ((M.cubical 2).2 _ _ x₀₁ hx₀₁_cub)).ne_zero
  have hcR₀₂ : MvPowerSeries.constantCoeff (M.frame 2 (fun _ ↦ j, j) _ x₀₂) ≠ 0 :=
    ((MvPowerSeries.isUnit_iff_constantCoeff).1 ((M.cubical 2).2 _ _ x₀₂ hx₀₂_cub)).ne_zero
  have hR₀ :
      ((MvPowerSeries.constantCoeff (M.frame 2 (fun _ ↦ j, j) _ x₀₁))⁻¹ •
        M.frame 2 (fun _ ↦ j, j) _ x₀₁).map (σ : ℂ →+* ℂ) =
      ((MvPowerSeries.constantCoeff (M.frame 2 (fun _ ↦ j, j) _ x₀₂))⁻¹ •
        M.frame 2 (fun _ ↦ j, j) _ x₀₂).rename (Prod.map e.symm id) := by
    have ha := (M.cubical 2).1.1 (fun _ ↦ j, j)
      (CommRingCat.ofHom (MvPowerSeries.map (σ : ℂ →+* ℂ))) x₀₁ hx₀₁_cub
    have hb := (M.cubical 2).1.1 (fun _ ↦ j, j)
      (CommRingCat.ofHom (MvPowerSeries.rename (R := ℂ) (Prod.map e.symm id)).toRingHom) x₀₂ hx₀₂_cub
    change M.frame 2 (fun _ ↦ j, j) _ (specMap (MvPowerSeries.map (σ : ℂ →+* ℂ)) ≫ x₀₁) =
      (M.frame 2 (fun _ ↦ j, j) _ x₀₁).map (σ : ℂ →+* ℂ) at ha
    change M.frame 2 (fun _ ↦ j, j) _
        (specMap (MvPowerSeries.rename (R := ℂ) (Prod.map e.symm id)).toRingHom ≫ x₀₂) =
      (M.frame 2 (fun _ ↦ j, j) _ x₀₂).rename (Prod.map e.symm id) at hb
    have hF_conj : (M.frame 2 (fun _ ↦ j, j) _ x₀₁).map (σ : ℂ →+* ℂ) =
        (M.frame 2 (fun _ ↦ j, j) _ x₀₂).rename (Prod.map e.symm id) := by
      rw [← ha, hconj₀]; exact hb
    have hcc : σ (MvPowerSeries.constantCoeff (M.frame 2 (fun _ ↦ j, j) _ x₀₁)) =
        MvPowerSeries.constantCoeff (M.frame 2 (fun _ ↦ j, j) _ x₀₂) := by
      have hc := congrArg MvPowerSeries.constantCoeff hF_conj
      simpa only [MvPowerSeries.constantCoeff_map, MvPowerSeries.constantCoeff_rename,
        RingEquiv.coe_toRingHom] using hc
    rw [MvPowerSeries.smul_eq_C_mul, MvPowerSeries.smul_eq_C_mul, map_mul, map_mul,
      MvPowerSeries.map_C, MvPowerSeries.rename_C, hF_conj]
    change MvPowerSeries.C (σ (MvPowerSeries.constantCoeff (M.frame 2 (fun _ ↦ j, j) _ x₀₁))⁻¹) * _ = _
    rw [map_inv₀, hcc]
  -- Build normalized `N = 2` origin cubical multipliers `(g₁, g₂)` at `γ = 0`.
  have h0_mem₁ : (2 : P.E s) • (-(0 : Unit → P.E s)) ∈ idealLattice (P.E s) Unit := by simp
  have h0_mem₂ : (2 : E') • (-(0 : Unit → E')) ∈ idealLattice E' Unit := by simp
  have hsh0₁ (v : P.Φ s × Unit → ℂ) :
      New.MarkedFrame.alongLine v B₁ =
        taylorAtZero (fun c : ℂ ↦ shiftedBasis C₁ 0 j (c • ((fun p ↦ s₀ p.1) * v))) := by
    have hfun : shiftedBasis C₁ 0 j = fun w ↦ C₁.basis w j := by
      funext w
      change Complex.exp (-(fockForm _ (realImage (-0)) w +
        fockForm _ (realImage (-0)) (realImage (-0)) / 2)) * C₁.basis (w + realImage (-0)) j = _
      simp [neg_zero, realImage_zero]
    rw [hfun]; exact hB₁ v
  have hsh0₂ (v : InfinitePlace E' × Unit → ℂ) :
      New.MarkedFrame.alongLine v B₂ =
        taylorAtZero (fun c : ℂ ↦ shiftedBasis C₂ 0 j (c • ((fun p ↦ t p.1) * v))) := by
    have hfun : shiftedBasis C₂ 0 j = fun w ↦ C₂.basis w j := by
      funext w
      change Complex.exp (-(fockForm _ (realImage (-0)) w +
        fockForm _ (realImage (-0)) (realImage (-0)) / 2)) * C₂.basis (w + realImage (-0)) j = _
      simp [neg_zero, realImage_zero]
    rw [hfun]; exact hB₂ v
  have hread₀₁' : New.MarkedFrame.ReadsMarkedGerms
      (fun w ↦ C₁.point (w + realImage (-(0 : Unit → P.E s)))) (fun p ↦ s₀ p.1) x₀₁ := by
    intro U g hg h0 hx v
    simpa [neg_zero, realImage_zero] using
      hread₀₁ (U := U) g hg (by simpa [neg_zero, realImage_zero] using h0) hx v
  have hread₀₂' : New.MarkedFrame.ReadsMarkedGerms
      (fun w ↦ C₂.point (w + realImage (-(0 : Unit → E')))) (fun p ↦ t p.1) x₀₂ := by
    intro U g hg h0 hx v
    simpa [neg_zero, realImage_zero] using
      hread₀₂ (U := U) g hg (by simpa [neg_zero, realImage_zero] using h0) hx v
  obtain ⟨-, hF₀₁_u, hcub₁_mul⟩ := signedCharts_normalized_shiftedBasis_power_series_eq
    C₁ 0 (by omega : 1 ≤ 2) h0_mem₁ (by simpa [neg_zero, realImage_zero] using hj₁) hj₁
    s₀ B₁ B₁ hB₁ hsh0₁ x₀₁ hx₀₁_cub hread₀₁' hcR₀₁
  obtain ⟨-, hF₀₂_u, hcub₂_mul⟩ := signedCharts_normalized_shiftedBasis_power_series_eq
    C₂ 0 (by omega : 1 ≤ 2) h0_mem₂ (by simpa [neg_zero, realImage_zero] using hj₂) hj₂
    t B₂ B₂ hB₂ hsh0₂ x₀₂ hx₀₂_cub hread₀₂' hcR₀₂
  have hsh_eval₁ : shiftedBasis C₁ 0 j 0 = C₁.basis 0 j := by
    change Complex.exp (-(fockForm _ (realImage (-0)) 0 +
      fockForm _ (realImage (-0)) (realImage (-0)) / 2)) * C₁.basis (0 + realImage (-0)) j = _
    simp [neg_zero, realImage_zero]
  have hsh_eval₂ : shiftedBasis C₂ 0 j 0 = C₂.basis 0 j := by
    change Complex.exp (-(fockForm _ (realImage (-0)) 0 +
      fockForm _ (realImage (-0)) (realImage (-0)) / 2)) * C₂.basis (0 + realImage (-0)) j = _
    simp [neg_zero, realImage_zero]
  rw [hsh_eval₁] at hcub₁_mul
  rw [hsh_eval₂] at hcub₂_mul
  simp only [Nat.cast_ofNat] at hcub₁_mul hcub₂_mul
  let g₁ : MvPowerSeries (P.Φ s × Unit) ℂ := (hF₀₁_u.unit⁻¹ : (MvPowerSeries (P.Φ s × Unit) ℂ)ˣ).val
  let g₂ : MvPowerSeries (InfinitePlace E' × Unit) ℂ :=
    (hF₀₂_u.unit⁻¹ : (MvPowerSeries (InfinitePlace E' × Unit) ℂ)ˣ).val
  have hg₁_mul : g₁ * ((MvPowerSeries.constantCoeff (M.frame 2 (fun _ ↦ j, j) _ x₀₁))⁻¹ •
      M.frame 2 (fun _ ↦ j, j) _ x₀₁) = 1 := by
    rw [← hF₀₁_u.unit_spec]; exact Units.inv_mul hF₀₁_u.unit
  have hg₂_mul : g₂ * ((MvPowerSeries.constantCoeff (M.frame 2 (fun _ ↦ j, j) _ x₀₂))⁻¹ •
      M.frame 2 (fun _ ↦ j, j) _ x₀₂) = 1 := by
    rw [← hF₀₂_u.unit_spec]; exact Units.inv_mul hF₀₂_u.unit
  have h_cub₁ : f₁.val ^ 4 = g₁ * MvPowerSeries.rescale (fun _ ↦ (2 : ℂ)) f₁.val := by
    rw [unitOfConstantCoeffOne_val, show (4 : ℕ) = 2 ^ 2 from rfl, ← hcub₁_mul, mul_left_comm,
      hg₁_mul, mul_one]
  have h_cub₂ : f₂.val ^ 4 = g₂ * MvPowerSeries.rescale (fun _ ↦ (2 : ℂ)) f₂.val := by
    rw [unitOfConstantCoeffOne_val, show (4 : ℕ) = 2 ^ 2 from rfl, ← hcub₂_mul, mul_left_comm,
      hg₂_mul, mul_one]
  have hg : g₁.map (σ : ℂ →+* ℂ) = g₂.rename (Prod.map e.symm id) := by
    have hF_map_u : IsUnit (((MvPowerSeries.constantCoeff (M.frame 2 (fun _ ↦ j, j) _ x₀₁))⁻¹ •
        M.frame 2 (fun _ ↦ j, j) _ x₀₁).map (σ : ℂ →+* ℂ)) :=
      hF₀₁_u.map (MvPowerSeries.map (σ : ℂ →+* ℂ))
    refine hF_map_u.mul_right_cancel ?_
    have hL : g₁.map (σ : ℂ →+* ℂ) *
        (((MvPowerSeries.constantCoeff (M.frame 2 (fun _ ↦ j, j) _ x₀₁))⁻¹ •
          M.frame 2 (fun _ ↦ j, j) _ x₀₁).map (σ : ℂ →+* ℂ)) = 1 := by
      rw [← map_mul (MvPowerSeries.map (σ : ℂ →+* ℂ)), hg₁_mul, map_one]
    have hR : g₂.rename (Prod.map e.symm id) *
        (((MvPowerSeries.constantCoeff (M.frame 2 (fun _ ↦ j, j) _ x₀₁))⁻¹ •
          M.frame 2 (fun _ ↦ j, j) _ x₀₁).map (σ : ℂ →+* ℂ)) = 1 := by
      rw [hR₀, ← map_mul (MvPowerSeries.rename (Prod.map e.symm id)), hg₂_mul, map_one]
    exact hL.trans hR.symm
  refine ⟨(c₂ / σ c₁) • (stdSpace E' Unit).vacElem,
    (stdSpace E' Unit).finitePart.smul_mem _ Space.vacElem_mem_finitePart, ?_⟩
  let β_ad : 𝔸f (P.E s) →+ 𝔸f E' := AddMonoidHom.id (𝔸f (P.E s))
  have h_semi' {u_l : Unit → 𝔸f (P.E s)} (hu : u_l ∈ stdLattice (P.E s) Unit) :
      σ (stdLattice.semichar (E := P.E s) u_l) =
        @stdLattice.semichar E' Unit _ _ W _ (β_ad ∘ u_l) := by
    have hu_eq : u_l = fun _ : Unit ↦ u_l () := funext fun () ↦ rfl
    change σ (stdLattice.semichar (E := P.E s) u_l) = @stdLattice.semichar E' Unit _ _ W _ u_l
    rw [hu_eq]
    exact hsemi (u_l ()) (hu ())
  refine ERH.PhysicalTransport.isJetConjugateToPi_finVec_of_zeroOrder_and_cubicalTraceOne
    (stdSpace (P.E s) Unit) (stdSpace E' Unit) (σ := σ) (e := e) (s₀ := s₀) (t := t)
    (β_ad := β_ad) (fun hu ↦ hu) h_semi' (fun x y ↦ hsd _)
    2 (by decide) f₁ f₂ hf₁0 hf₂0 h_cub₁ h_cub₂ hg
    (β := fun p : P.Φ s × Unit ↦ Φ p.1 (traceOneStarInt (P.E s) : P.E s))
    (β' := fun q : InfinitePlace E' × Unit ↦ Φ q.1 ((traceOneStarInt (P.E s) : P.E s) : E'))
    (fun p ↦ CMType.conjBy_Phi σ p.1 (traceOneStarInt (P.E s) : P.E s))
    (fun p q ↦ ERH.PhysicalTransport.phi_star_traceOne_add_ne_one p.1 q.1)
    htr_eq (c := c₂ / σ c₁) fun γ ↦ ?_
  obtain ⟨γ', hu', N, i, G₁, G₂, xγ₁, xγ₂, hN, hl₁, hl₂, hi₁, hi₂, hG₁, hG₂, hxS₁, hxS₂,
    hxF₁, hxF₂, hread₁, hread₂, hcQ₁, hcQ₂, hQ_eq, hS_eq, hscalar⟩ := h_tors γ
  obtain ⟨hB₁0, hF₁_u, hpow₁⟩ := signedCharts_normalized_shiftedBasis_power_series_eq
    C₁ γ hN hl₁ hi₁ hj₁ s₀ B₁ G₁ hB₁ hG₁ xγ₁ hxF₁ hread₁ hcQ₁
  obtain ⟨hB₂0, -, hpow₂⟩ := signedCharts_normalized_shiftedBasis_power_series_eq
    C₂ γ' hN hl₂ hi₂ hj₂ t B₂ G₂ hB₂ hG₂ xγ₂ hxF₂ hread₂ hcQ₂
  have hpow₁' : ((shiftedBasis C₁ γ i 0)⁻¹ • G₁) ^ (N ^ 2) *
      ((MvPowerSeries.constantCoeff (M.frame N (fun _ ↦ i, j) _ xγ₁))⁻¹ •
        M.frame N (fun _ ↦ i, j) _ xγ₁) =
      MvPowerSeries.rescale (fun _ ↦ (N : ℂ)) f₁.val := by
    rw [unitOfConstantCoeffOne_val]; exact hpow₁
  have hpow₂' : ((shiftedBasis C₂ γ' i 0)⁻¹ • G₂) ^ (N ^ 2) *
      ((MvPowerSeries.constantCoeff (M.frame N (fun _ ↦ i, j) _ xγ₂))⁻¹ •
        M.frame N (fun _ ↦ i, j) _ xγ₂) =
      MvPowerSeries.rescale (fun _ ↦ (N : ℂ)) f₂.val := by
    rw [unitOfConstantCoeffOne_val]; exact hpow₂
  have hGS₁ := signedCharts_shiftedBasis_mul_section_series_eq C₁ hS hc₁_eq γ hi₁ s₀ G₁ hG₁
    xγ₁ hxS₁ hread₁
  have hGS₂ := signedCharts_shiftedBasis_mul_section_series_eq C₂ hS hc₂_eq γ' hi₂ t G₂ hG₂
    xγ₂ hxS₂ hread₂
  have hg₁0 : shiftedBasis C₁ γ i 0 ≠ 0 := by
    change Complex.exp _ * C₁.basis (0 + realImage (-γ)) i ≠ 0
    rw [zero_add]
    exact mul_ne_zero (Complex.exp_ne_zero _) (C₁.nonzero _ i hi₁)
  have hg₂0 : shiftedBasis C₂ γ' i 0 ≠ 0 := by
    change Complex.exp _ * C₂.basis (0 + realImage (-γ')) i ≠ 0
    rw [zero_add]
    exact mul_ne_zero (Complex.exp_ne_zero _) (C₂.nonzero _ i hi₂)
  have hJ₁ : (stdSpace (P.E s) Unit).jetSeriesPi s₀
      ((stdSpace (P.E s) Unit).ϱ (finVec (finiteImage γ)) (stdSpace (P.E s) Unit).vacElem) =
      (c₁⁻¹ * shiftedBasis C₁ γ i 0) • (((shiftedBasis C₁ γ i 0)⁻¹ • G₁) * S i _ xγ₁) := by
    rw [smul_mul_assoc, smul_smul, mul_assoc, mul_inv_cancel₀ hg₁0, mul_one, hGS₁, smul_smul,
      inv_mul_cancel₀ hc₁_ne, one_smul]
  have hJ₂ : (stdSpace E' Unit).jetSeriesPi t
      ((stdSpace E' Unit).ϱ (finVec (finiteImage γ')) (stdSpace E' Unit).vacElem) =
      (c₂⁻¹ * shiftedBasis C₂ γ' i 0) • (((shiftedBasis C₂ γ' i 0)⁻¹ • G₂) * S i _ xγ₂) := by
    rw [smul_mul_assoc, smul_smul, mul_assoc, mul_inv_cancel₀ hg₂0, mul_one, hGS₂, smul_smul,
      inv_mul_cancel₀ hc₂_ne, one_smul]
  refine ⟨γ', hu', N, by omega,
    (shiftedBasis C₁ γ i 0)⁻¹ • G₁, (shiftedBasis C₂ γ' i 0)⁻¹ • G₂,
    (MvPowerSeries.constantCoeff (M.frame N (fun _ ↦ i, j) _ xγ₁))⁻¹ • M.frame N (fun _ ↦ i, j) _ xγ₁,
    (MvPowerSeries.constantCoeff (M.frame N (fun _ ↦ i, j) _ xγ₂))⁻¹ • M.frame N (fun _ ↦ i, j) _ xγ₂,
    S i _ xγ₁, S i _ xγ₂,
    c₁⁻¹ * shiftedBasis C₁ γ i 0, c₂⁻¹ * shiftedBasis C₂ γ' i 0,
    hB₁0, hB₂0, hF₁_u, hQ_eq, hpow₁', hpow₂', hS_eq, hJ₁, hJ₂, ?_⟩
  rw [map_mul, map_inv₀, hscalar]
  exact mul_cancel_scalar (σ c₁) c₂ _ _ ((map_ne_zero (σ : ℂ →+* ℂ)).2 hc₁_ne) hc₂_ne

/-! ### Discharging all formal points, line Taylor series, and algebraic frame/section conjugations
from a SINGLE origin Taylor-point conjugation + pure 0-th-order torsion CM reciprocity -/

section ConjugateOriginReduction

open New.MarkedFrame
open scoped MonoidalCategory

/-- The ring isomorphism `MvPowerSeries (X × Unit) ℂ →+* MvPowerSeries (X' × Unit) ℂ` applying `σ`
to coefficients and renaming variables via `Prod.map e id`. -/
def seriesConjHom {X X' : Type} [Fintype X] [Fintype X'] (e : X ≃ X') (σ : ℂ ≃+* ℂ) :
    MvPowerSeries (X × Unit) ℂ →+* MvPowerSeries (X' × Unit) ℂ :=
  (MvPowerSeries.rename (Prod.map e id)).toRingHom.comp (MvPowerSeries.map (σ : ℂ →+* ℂ))

private lemma seriesConjHom_C {X X' : Type} [Fintype X] [Fintype X'] (e : X ≃ X') (σ : ℂ ≃+* ℂ)
    (c : ℂ) : seriesConjHom e σ (MvPowerSeries.C c) = MvPowerSeries.C (σ c) := by
  simp [seriesConjHom]

private lemma map_eq_rename_of_seriesConjHom_eq {X X' : Type} [Fintype X] [Fintype X']
    (e : X ≃ X') (σ : ℂ ≃+* ℂ)
    {F : MvPowerSeries (X × Unit) ℂ} {F' : MvPowerSeries (X' × Unit) ℂ}
    (h : seriesConjHom e σ F = F') :
    F.map (σ : ℂ →+* ℂ) = F'.rename (Prod.map e.symm id) := by
  rw [← h]
  change F.map (σ : ℂ →+* ℂ) =
    ((F.map (σ : ℂ →+* ℂ)).rename (Prod.map e id)).rename (Prod.map e.symm id)
  rw [MvPowerSeries.rename_eq_subst, MvPowerSeries.rename_eq_subst,
    MvPowerSeries.subst_comp_subst_apply (.X_comp _) (.X_comp _)]
  have hX : (fun x : X × Unit ↦ MvPowerSeries.subst (MvPowerSeries.X (R := ℂ) ∘ Prod.map e.symm id)
      ((MvPowerSeries.X (R := ℂ) ∘ Prod.map e id) x)) = MvPowerSeries.X (R := ℂ) := by
    funext ⟨x, u⟩
    simp [MvPowerSeries.subst_X (.X_comp _)]
  rw [hX, MvPowerSeries.subst_self]
  rfl

private lemma normalized_map_eq_rename_of_map_eq_rename {X X' : Type} [Fintype X] [Fintype X']
    (e : X ≃ X') (σ : ℂ ≃+* ℂ)
    {F : MvPowerSeries (X × Unit) ℂ} {F' : MvPowerSeries (X' × Unit) ℂ}
    (h : F.map (σ : ℂ →+* ℂ) = F'.rename (Prod.map e.symm id)) :
    ((MvPowerSeries.constantCoeff F)⁻¹ • F).map (σ : ℂ →+* ℂ) =
      ((MvPowerSeries.constantCoeff F')⁻¹ • F').rename (Prod.map e.symm id) := by
  have hcc : σ (MvPowerSeries.constantCoeff F) = MvPowerSeries.constantCoeff F' := by
    have h0 := congrArg MvPowerSeries.constantCoeff h
    rw [MvPowerSeries.constantCoeff_map, MvPowerSeries.constantCoeff_rename] at h0
    exact h0
  rw [MvPowerSeries.smul_eq_C_mul, MvPowerSeries.smul_eq_C_mul,
    map_mul (MvPowerSeries.map (σ : ℂ →+* ℂ)),
    map_mul (MvPowerSeries.rename (Prod.map e.symm id)),
    MvPowerSeries.map_C, MvPowerSeries.rename_C, h, map_inv₀]
  change MvPowerSeries.C (σ (MvPowerSeries.constantCoeff F))⁻¹ * _ = _
  rw [hcc]

private lemma regular_map_eq_rename_of_specMap_comp {X X' : Type} [Fintype X] [Fintype X']
    (e : X ≃ X') (σ : ℂ ≃+* ℂ) {S : Scheme.{0}} {U : S.Opens}
    {g : PointFn S} (hg : g.IsRegularOn U)
    {x₁ : Spec (CommRingCat.of (MvPowerSeries (X × Unit) ℂ)) ⟶ S}
    {x₂ : Spec (CommRingCat.of (MvPowerSeries (X' × Unit) ℂ)) ⟶ S}
    (hx₁ : LandsIn x₁ U)
    (hcomp : specMap (seriesConjHom e σ) ≫ x₁ = x₂) :
    (g _ x₁).map (σ : ℂ →+* ℂ) = (g _ x₂).rename (Prod.map e.symm id) := by
  apply map_eq_rename_of_seriesConjHom_eq e σ
  rw [← hcomp]
  exact (hg (CommRingCat.ofHom (seriesConjHom e σ)) x₁ hx₁).symm

private lemma analyticAt_scale_mul {X : Type} [Fintype X] (a : X → ℂ) :
    AnalyticAt ℂ (fun w : X → ℂ ↦ a * w) 0 :=
  (analyticAt_const (v := a)).mul (analyticAt_id (𝕜 := ℂ) (z := 0))

/-- Holomorphicity of `w ↦ C.point ((fun p ↦ a p.1) * w + z₀)` at `0` for any `SignedCharts`. -/
private lemma signedCharts_holomorphicAt_shift {K : Type} [Field K] [NumberField K] {ι : K →+* ℂ}
    {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}
    {E : Type} [Field E] [CMType E] [WeilData E]
    (C : CubicalFibreModel.SignedCharts ι M E)
    (a : InfinitePlace E → ℂ) (z₀ : InfinitePlace E × Unit → ℂ) :
    HolomorphicAt (fun w : InfinitePlace E × Unit → ℂ ↦
      C.point ((fun p ↦ a p.1) * w + z₀)) 0 := by
  have hlin : AnalyticAt ℂ (fun w : InfinitePlace E × Unit → ℂ ↦
      (fun p ↦ a p.1) * w + z₀) 0 :=
    (analyticAt_scale_mul (fun p : InfinitePlace E × Unit ↦ a p.1)).add analyticAt_const
  have hval : (fun p ↦ a p.1) * (0 : InfinitePlace E × Unit → ℂ) + z₀ = z₀ := by
    ext p; simp
  intro U g hg h0
  dsimp only at h0
  have h0' : LandsIn (C.point z₀) U := by rwa [hval] at h0
  obtain ⟨hnear, ha⟩ := C.holomorphic z₀ hg h0'
  refine ⟨hlin.continuousAt.tendsto.eventually (p := fun y ↦ LandsIn (C.point y) U) ?_,
    ha.comp_of_eq hlin hval⟩
  rwa [hval]

private lemma signedCharts_holomorphicAt_scale {K : Type} [Field K] [NumberField K] {ι : K →+* ℂ}
    {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}
    {E : Type} [Field E] [CMType E] [WeilData E]
    (C : CubicalFibreModel.SignedCharts ι M E) (a : InfinitePlace E → ℂ) :
    HolomorphicAt (fun w : InfinitePlace E × Unit → ℂ ↦ C.point ((fun p ↦ a p.1) * w)) 0 := by
  have heq : (fun w : InfinitePlace E × Unit → ℂ ↦ C.point ((fun p ↦ a p.1) * w + 0)) =
      fun w ↦ C.point ((fun p ↦ a p.1) * w) := funext fun w ↦ by rw [add_zero]
  exact heq ▸ signedCharts_holomorphicAt_shift C a 0

/-- Canonical unique `IsTaylorPoint` of `w ↦ C.point ((fun p ↦ a p.1) * w)` at the origin `0`. -/
def originTaylorPoint {K : Type} [Field K] [NumberField K] {ι : K →+* ℂ}
    {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}
    {E : Type} [Field E] [CMType E] [WeilData E]
    (C : CubicalFibreModel.SignedCharts ι M E) (a : InfinitePlace E → ℂ) :
    Spec (CommRingCat.of (MvPowerSeries (InfinitePlace E × Unit) ℂ)) ⟶ M.group.left :=
  (exists_isTaylorPoint (he := signedCharts_holomorphicAt_scale C a)).choose

theorem isTaylorPoint_originTaylorPoint {K : Type} [Field K] [NumberField K] {ι : K →+* ℂ}
    {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}
    {E : Type} [Field E] [CMType E] [WeilData E]
    (C : CubicalFibreModel.SignedCharts ι M E) (a : InfinitePlace E → ℂ) :
    IsTaylorPoint (fun w ↦ C.point ((fun p ↦ a p.1) * w)) (originTaylorPoint C a) :=
  (exists_isTaylorPoint (he := signedCharts_holomorphicAt_scale C a)).choose_spec


private lemma analyticAt_basis_scale {K : Type} [Field K] [NumberField K] {ι : K →+* ℂ}
    {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}
    {E : Type} [Field E] [CMType E] [WeilData E]
    (C : CubicalFibreModel.SignedCharts ι M E) (a : InfinitePlace E → ℂ)
    {j : M.chart} (hj0 : LandsIn (C.point 0) (M.line.opens j)) :
    AnalyticAt ℂ (fun w : InfinitePlace E × Unit → ℂ ↦ C.basis ((fun p ↦ a p.1) * w) j) 0 :=
  (C.analytic 0 j hj0).comp_of_eq (analyticAt_scale_mul (fun p : InfinitePlace E × Unit ↦ a p.1))
    (by simp)

/-- Canonical Taylor series of `w ↦ C.basis (a * w) j` at the origin `0`. -/
def originFrameSeries {K : Type} [Field K] [NumberField K] {ι : K →+* ℂ}
    {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}
    {E : Type} [Field E] [CMType E] [WeilData E]
    (C : CubicalFibreModel.SignedCharts ι M E) (a : InfinitePlace E → ℂ)
    {j : M.chart} (hj0 : LandsIn (C.point 0) (M.line.opens j)) :
    MvPowerSeries (InfinitePlace E × Unit) ℂ :=
  (exists_lineTaylor (analyticAt_basis_scale C a hj0)).choose

private lemma alongLine_originFrameSeries {K : Type} [Field K] [NumberField K] {ι : K →+* ℂ}
    {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}
    {E : Type} [Field E] [CMType E] [WeilData E]
    (C : CubicalFibreModel.SignedCharts ι M E) (a : InfinitePlace E → ℂ)
    {j : M.chart} (hj0 : LandsIn (C.point 0) (M.line.opens j))
    (v : InfinitePlace E × Unit → ℂ) :
    alongLine v (originFrameSeries C a hj0) =
      taylorAtZero (fun c : ℂ ↦ C.basis (c • ((fun p ↦ a p.1) * v)) j) := by
  refine ((exists_lineTaylor (analyticAt_basis_scale C a hj0)).choose_spec v).trans
    (congrArg taylorAtZero (funext fun c ↦ ?_))
  have hmul : (fun p : InfinitePlace E × Unit ↦ a p.1) * (c • v) =
      c • ((fun p ↦ a p.1) * v) := by
    ext p; simp [Pi.mul_apply, Pi.smul_apply]; ring
  rw [hmul]

private lemma constantCoeff_normalizedOriginFrame {K : Type} [Field K] [NumberField K] {ι : K →+* ℂ}
    {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}
    {E : Type} [Field E] [CMType E] [WeilData E]
    (C : CubicalFibreModel.SignedCharts ι M E) (a : InfinitePlace E → ℂ)
    {j : M.chart} (hj0 : LandsIn (C.point 0) (M.line.opens j)) :
    MvPowerSeries.constantCoeff ((C.basis 0 j)⁻¹ • originFrameSeries C a hj0) = 1 := by
  rw [constantCoeff_smul_mv,
    constantCoeff_eq_of_alongLine (f := fun z ↦ C.basis z j) (alongLine_originFrameSeries C a hj0),
    inv_mul_cancel₀ (C.nonzero 0 j hj0)]

/-- Canonical normalized origin frame unit `f = (C.basis 0 j)⁻¹ • originFrameSeries C a hj0`. -/
def normalizedOriginFrameUnit {K : Type} [Field K] [NumberField K] {ι : K →+* ℂ}
    {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}
    {E : Type} [Field E] [CMType E] [WeilData E]
    (C : CubicalFibreModel.SignedCharts ι M E) (a : InfinitePlace E → ℂ)
    {j : M.chart} (hj0 : LandsIn (C.point 0) (M.line.opens j)) :
    (MvPowerSeries (InfinitePlace E × Unit) ℂ)ˣ :=
  unitOfConstantCoeffOne ((C.basis 0 j)⁻¹ • originFrameSeries C a hj0)
    (constantCoeff_normalizedOriginFrame C a hj0)

private lemma originTaylorPoint_hom {K : Type} [Field K] [NumberField K] {ι : K →+* ℂ}
    {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}
    {E : Type} [Field E] [CMType E] [WeilData E]
    (C : CubicalFibreModel.SignedCharts ι M E) (a : InfinitePlace E → ℂ) :
    originTaylorPoint C a ≫ M.group.hom =
      specMap MvPowerSeries.C ≫ CubicalFibreModel.complexBase ι := by
  have h_comp := (isTaylorPoint_originTaylorPoint C a).comp_hom M.group.hom
  have h_eq : (fun w : InfinitePlace E × Unit → ℂ ↦
      C.point ((fun p ↦ a p.1) * w) ≫ M.group.hom) =
      fun _ ↦ CubicalFibreModel.complexBase ι :=
    funext fun w ↦ Over.w (C.expMap _)
  rw [h_eq] at h_comp
  exact h_comp.unique (isTaylorPoint_const (CubicalFibreModel.complexBase ι))

/-- **Group-translation construction of Taylor points on `CubicalFibreModel`:**
Translating `originTaylorPoint C a` by `C.expMap z₀` inside the abelian scheme `M.group` produces
the UNIQUE `IsTaylorPoint` of `w ↦ C.point ((fun p ↦ a p.1) * w + z₀)`. -/
theorem isTaylorPoint_translate_origin {K : Type} [Field K] [NumberField K] {ι : K →+* ℂ}
    {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}
    {E : Type} [Field E] [CMType E] [WeilData E]
    (C : CubicalFibreModel.SignedCharts ι M E) (a : InfinitePlace E → ℂ)
    (z₀ : InfinitePlace E × Unit → ℂ)
    (b : Spec (CommRingCat.of (MvPowerSeries (InfinitePlace E × Unit) ℂ)) ⟶
      Spec (CommRingCat.of (𝓞 K)))
    (x₀_over p_over : Over.mk b ⟶ M.group)
    (hx₀ : x₀_over.left = originTaylorPoint C a)
    (hp : p_over.left = specMap MvPowerSeries.C ≫ C.point z₀) :
    IsTaylorPoint (fun w ↦ C.point ((fun p ↦ a p.1) * w + z₀)) (x₀_over + p_over).left := by
  let E₁ (w : InfinitePlace E × Unit → ℂ) : Over.mk (CubicalFibreModel.complexBase ι) ⟶ M.group :=
    C.expMap ((fun p ↦ a p.1) * w)
  let E₂ : Over.mk (CubicalFibreModel.complexBase ι) ⟶ M.group := C.expMap z₀
  let Φ (w : InfinitePlace E × Unit → ℂ) : Spec (CommRingCat.of ℂ) ⟶ (M.group ⊗ M.group).left :=
    (CartesianMonoidalCategory.lift (E₁ w) E₂).left
  have hfst (w) : Φ w ≫ (CartesianMonoidalCategory.fst M.group M.group).left = (E₁ w).left := by
    rw [← Over.comp_left, CartesianMonoidalCategory.lift_fst]
  have hsnd (w) : Φ w ≫ (CartesianMonoidalCategory.snd M.group M.group).left = E₂.left := by
    rw [← Over.comp_left, CartesianMonoidalCategory.lift_snd]
  have hH : IsPullback (CartesianMonoidalCategory.fst M.group M.group).left
      (CartesianMonoidalCategory.snd M.group M.group).left M.group.hom M.group.hom :=
    IsPullback.of_hasPullback M.group.hom M.group.hom
  have hhol₁ : HolomorphicAt (fun w ↦ (E₁ w).left) 0 :=
    signedCharts_holomorphicAt_scale C a
  have hhol₂ : HolomorphicAt (fun _ : InfinitePlace E × Unit → ℂ ↦ E₂.left) 0 :=
    fun _ _ _ h0 ↦ ⟨Filter.Eventually.of_forall fun _ ↦ h0, analyticAt_const⟩
  have hΦ : HolomorphicAt Φ 0 :=
    HasGermAt.of_isPullback hH
      ((funext hfst : (fun w ↦ Φ w ≫ _) = _) ▸ hhol₁)
      ((funext hsnd : (fun w ↦ Φ w ≫ _) = _) ▸ hhol₂)
  obtain ⟨P, hP⟩ := exists_isTaylorPoint (he := hΦ)
  have hP₁ : P ≫ (CartesianMonoidalCategory.fst M.group M.group).left = x₀_over.left := by
    rw [hx₀]
    have h1 := hP.comp_hom (CartesianMonoidalCategory.fst M.group M.group).left
    have hfun : (fun w ↦ Φ w ≫ (CartesianMonoidalCategory.fst M.group M.group).left) =
        fun w ↦ C.point ((fun p ↦ a p.1) * w) := funext hfst
    rw [hfun] at h1
    exact h1.unique (isTaylorPoint_originTaylorPoint C a)
  have hP₂ : P ≫ (CartesianMonoidalCategory.snd M.group M.group).left = p_over.left := by
    rw [hp]
    have h2 := hP.comp_hom (CartesianMonoidalCategory.snd M.group M.group).left
    have hfun : (fun w ↦ Φ w ≫ (CartesianMonoidalCategory.snd M.group M.group).left) =
        fun _ ↦ C.point z₀ := funext hsnd
    rw [hfun] at h2
    exact h2.unique (isTaylorPoint_const (C.point z₀))
  have hP_add : P ≫ (AddMonObj.add : M.group ⊗ M.group ⟶ M.group).left = (x₀_over + p_over).left :=
    comp_add_left_eq_add x₀_over p_over P hP₁ hP₂
  have hT := hP.comp_hom (AddMonObj.add : M.group ⊗ M.group ⟶ M.group).left
  rw [hP_add] at hT
  have hadd_fun :
      (fun w ↦ Φ w ≫ (AddMonObj.add : M.group ⊗ M.group ⟶ M.group).left) =
      fun w ↦ C.point ((fun p ↦ a p.1) * w + z₀) := by
    funext w
    change (CartesianMonoidalCategory.lift (E₁ w) E₂ ≫ AddMonObj.add).left = _
    change (E₁ w + E₂).left = (C.expMap ((fun p ↦ a p.1) * w + z₀)).left
    rw [map_add]
  rwa [hadd_fun] at hT

/-- **Automatic torsion formal-point conjugation from origin formal-point conjugation + pointwise
torsion conjugation:**
If `specMap (seriesConjHom e σ) ≫ originTaylorPoint C₁ s₀ = originTaylorPoint C₂ t` and
`specMap (σ : ℂ →+* ℂ) ≫ C₁.point z₁ = C₂.point z₂`, then the translated Taylor points `x₁, x₂`
satisfy `specMap (seriesConjHom e σ) ≫ x₁ = x₂` automatically by group additivity on `M.group`! -/
theorem specMap_seriesConjHom_translate_eq {K : Type} [Field K] [NumberField K] {ι : K →+* ℂ}
    {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}
    {E₁ E₂ : Type} [Field E₁] [CMType E₁] [WeilData E₁] [Field E₂] [CMType E₂] [WeilData E₂]
    (e : InfinitePlace E₁ ≃ InfinitePlace E₂) (σ : ℂ ≃+* ℂ)
    (C₁ : CubicalFibreModel.SignedCharts ι M E₁)
    (C₂ : CubicalFibreModel.SignedCharts (σ.toRingHom.comp ι) M E₂)
    (a₁ : InfinitePlace E₁ → ℂ) (a₂ : InfinitePlace E₂ → ℂ)
    (h_orig : specMap (seriesConjHom e σ) ≫ originTaylorPoint C₁ a₁ = originTaylorPoint C₂ a₂)
    (z₁ : InfinitePlace E₁ × Unit → ℂ) (z₂ : InfinitePlace E₂ × Unit → ℂ)
    (h_pt : specMap (σ : ℂ →+* ℂ) ≫ C₁.point z₁ = C₂.point z₂) :
    ∃ (x₁ : Spec (CommRingCat.of (MvPowerSeries (InfinitePlace E₁ × Unit) ℂ)) ⟶ M.X)
      (x₂ : Spec (CommRingCat.of (MvPowerSeries (InfinitePlace E₂ × Unit) ℂ)) ⟶ M.X),
      IsTaylorPoint (fun w ↦ C₁.point ((fun p ↦ a₁ p.1) * w + z₁)) x₁ ∧
      IsTaylorPoint (fun w ↦ C₂.point ((fun p ↦ a₂ p.1) * w + z₂)) x₂ ∧
      specMap (seriesConjHom e σ) ≫ x₁ = x₂ := by
  let b₁ : Spec (CommRingCat.of (MvPowerSeries (InfinitePlace E₁ × Unit) ℂ)) ⟶
      Spec (CommRingCat.of (𝓞 K)) :=
    specMap MvPowerSeries.C ≫ CubicalFibreModel.complexBase ι
  let b₂ : Spec (CommRingCat.of (MvPowerSeries (InfinitePlace E₂ × Unit) ℂ)) ⟶
      Spec (CommRingCat.of (𝓞 K)) :=
    specMap MvPowerSeries.C ≫ CubicalFibreModel.complexBase (σ.toRingHom.comp ι)
  have hC_comm : specMap (seriesConjHom e σ) ≫ specMap MvPowerSeries.C =
      specMap MvPowerSeries.C ≫ specMap (σ : ℂ →+* ℂ) := by
    rw [← Spec.map_comp, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun c ↦ seriesConjHom_C e σ c))
  have hbase_comm : specMap (σ : ℂ →+* ℂ) ≫ CubicalFibreModel.complexBase ι =
      CubicalFibreModel.complexBase (σ.toRingHom.comp ι) := by
    rw [CubicalFibreModel.complexBase, CubicalFibreModel.complexBase, ← Spec.map_comp]
    rfl
  have hb_eq : specMap (seriesConjHom e σ) ≫ b₁ = b₂ := by
    dsimp only [b₁, b₂]
    rw [← Category.assoc, hC_comm, Category.assoc, hbase_comm]
  have hx₁_hom : originTaylorPoint C₁ a₁ ≫ M.group.hom = b₁ := originTaylorPoint_hom C₁ a₁
  have hx₂_hom : originTaylorPoint C₂ a₂ ≫ M.group.hom = b₂ := originTaylorPoint_hom C₂ a₂
  have hp₁_hom : (specMap MvPowerSeries.C ≫ C₁.point z₁) ≫ M.group.hom = b₁ := by
    rw [Category.assoc, show C₁.point z₁ ≫ M.group.hom = CubicalFibreModel.complexBase ι from
      Over.w (C₁.expMap z₁)]
  have hp₂_hom : (specMap MvPowerSeries.C ≫ C₂.point z₂) ≫ M.group.hom = b₂ := by
    rw [Category.assoc,
      show C₂.point z₂ ≫ M.group.hom = CubicalFibreModel.complexBase (σ.toRingHom.comp ι) from
        Over.w (C₂.expMap z₂)]
  let x₀₁_over : Over.mk b₁ ⟶ M.group := Over.homMk (originTaylorPoint C₁ a₁) hx₁_hom
  let x₀₂_over : Over.mk b₂ ⟶ M.group := Over.homMk (originTaylorPoint C₂ a₂) hx₂_hom
  let p₁_over : Over.mk b₁ ⟶ M.group := Over.homMk (specMap MvPowerSeries.C ≫ C₁.point z₁) hp₁_hom
  let p₂_over : Over.mk b₂ ⟶ M.group := Over.homMk (specMap MvPowerSeries.C ≫ C₂.point z₂) hp₂_hom
  refine ⟨(x₀₁_over + p₁_over).left, (x₀₂_over + p₂_over).left,
    isTaylorPoint_translate_origin C₁ a₁ z₁ b₁ x₀₁_over p₁_over rfl rfl,
    isTaylorPoint_translate_origin C₂ a₂ z₂ b₂ x₀₂_over p₂_over rfl rfl, ?_⟩
  let φ_over : Over.mk b₂ ⟶ Over.mk b₁ := Over.homMk (specMap (seriesConjHom e σ)) hb_eq
  have h1 : φ_over ≫ x₀₁_over = x₀₂_over := Over.OverMorphism.ext h_orig
  have h2 : φ_over ≫ p₁_over = p₂_over := by
    apply Over.OverMorphism.ext
    change specMap (seriesConjHom e σ) ≫ (specMap MvPowerSeries.C ≫ C₁.point z₁) =
      specMap MvPowerSeries.C ≫ C₂.point z₂
    rw [← Category.assoc, hC_comm, Category.assoc, h_pt]
  change (φ_over ≫ (x₀₁_over + p₁_over)).left = (x₀₂_over + p₂_over).left
  rw [AddMonObj.comp_add, h1, h2]

private lemma originPoint_conj_of_conjugateOrigin {K : Type} [Field K] [NumberField K] {ι : K →+* ℂ}
    {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}
    {E₁ E₂ : Type} [Field E₁] [CMType E₁] [WeilData E₁] [Field E₂] [CMType E₂] [WeilData E₂]
    (e : InfinitePlace E₁ ≃ InfinitePlace E₂) (σ : ℂ ≃+* ℂ)
    (C₁ : CubicalFibreModel.SignedCharts ι M E₁)
    (C₂ : CubicalFibreModel.SignedCharts (σ.toRingHom.comp ι) M E₂)
    (a₁ : InfinitePlace E₁ → ℂ) (a₂ : InfinitePlace E₂ → ℂ)
    (h_orig : specMap (seriesConjHom e σ) ≫ originTaylorPoint C₁ a₁ = originTaylorPoint C₂ a₂) :
    specMap (σ : ℂ →+* ℂ) ≫ C₁.point 0 = C₂.point 0 := by
  have h1 : specMap (MvPowerSeries.constantCoeff (σ := InfinitePlace E₁ × Unit) (R := ℂ)) ≫
      originTaylorPoint C₁ a₁ = C₁.point 0 := by
    simpa using (isTaylorPoint_originTaylorPoint C₁ a₁).constantCoeff_comp
  have h2 : specMap (MvPowerSeries.constantCoeff (σ := InfinitePlace E₂ × Unit) (R := ℂ)) ≫
      originTaylorPoint C₂ a₂ = C₂.point 0 := by
    simpa using (isTaylorPoint_originTaylorPoint C₂ a₂).constantCoeff_comp
  have hcc : specMap (MvPowerSeries.constantCoeff (σ := InfinitePlace E₂ × Unit) (R := ℂ)) ≫
      specMap (seriesConjHom e σ) =
      specMap (σ : ℂ →+* ℂ) ≫
        specMap (MvPowerSeries.constantCoeff (σ := InfinitePlace E₁ × Unit) (R := ℂ)) := by
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    ext F
    simp [seriesConjHom, MvPowerSeries.constantCoeff_rename, MvPowerSeries.constantCoeff_map]
  have h3 := congrArg (specMap (MvPowerSeries.constantCoeff (σ := InfinitePlace E₂ × Unit) (R := ℂ)) ≫ ·) h_orig
  rw [← Category.assoc, hcc, Category.assoc, h1, h2] at h3
  exact h3

private lemma landsIn_origin_of_conjugateOrigin {K : Type} [Field K] [NumberField K] {ι : K →+* ℂ}
    {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}
    {E₁ E₂ : Type} [Field E₁] [CMType E₁] [WeilData E₁] [Field E₂] [CMType E₂] [WeilData E₂]
    (e : InfinitePlace E₁ ≃ InfinitePlace E₂) (σ : ℂ ≃+* ℂ)
    (C₁ : CubicalFibreModel.SignedCharts ι M E₁)
    (C₂ : CubicalFibreModel.SignedCharts (σ.toRingHom.comp ι) M E₂)
    (a₁ : InfinitePlace E₁ → ℂ) (a₂ : InfinitePlace E₂ → ℂ)
    (h_orig : specMap (seriesConjHom e σ) ≫ originTaylorPoint C₁ a₁ = originTaylorPoint C₂ a₂)
    {j : M.chart} (hj₁ : LandsIn (C₁.point 0) (M.line.opens j)) :
    LandsIn (C₂.point 0) (M.line.opens j) :=
  originPoint_conj_of_conjugateOrigin e σ C₁ C₂ a₁ a₂ h_orig ▸ hj₁.comp _

private lemma readsMarkedGerms_of_isTaylorPoint_origin {K : Type} [Field K] [NumberField K] {ι : K →+* ℂ}
    {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}
    {E : Type} [Field E] [CMType E] [WeilData E]
    (C : CubicalFibreModel.SignedCharts ι M E) (a : InfinitePlace E → ℂ)
    {x : Spec (CommRingCat.of (MvPowerSeries (InfinitePlace E × Unit) ℂ)) ⟶ M.X}
    (hx : IsTaylorPoint (fun w ↦ C.point ((fun p ↦ a p.1) * w)) x) :
    New.MarkedFrame.ReadsMarkedGerms C.point (fun p ↦ a p.1) x := by
  intro U g hg h0 _ v
  have h0' : LandsIn (C.point ((fun p ↦ a p.1) * 0)) U := by simpa using h0
  refine ((hx h0').2 g hg v).trans (congrArg taylorAtZero (funext fun c ↦ ?_))
  have hmul : (fun p : InfinitePlace E × Unit ↦ a p.1) * (c • v) =
      c • ((fun p ↦ a p.1) * v) := by
    ext p; simp [Pi.mul_apply, Pi.smul_apply]; ring
  dsimp only
  rw [hmul]

private lemma readsMarkedGerms_of_isTaylorPoint_shift {K : Type} [Field K] [NumberField K] {ι : K →+* ℂ}
    {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}
    {E : Type} [Field E] [CMType E] [WeilData E]
    (C : CubicalFibreModel.SignedCharts ι M E) (a : InfinitePlace E → ℂ)
    (z₀ : InfinitePlace E × Unit → ℂ)
    {x : Spec (CommRingCat.of (MvPowerSeries (InfinitePlace E × Unit) ℂ)) ⟶ M.X}
    (hx : IsTaylorPoint (fun w ↦ C.point ((fun p ↦ a p.1) * w + z₀)) x) :
    New.MarkedFrame.ReadsMarkedGerms (fun w ↦ C.point (w + z₀)) (fun p ↦ a p.1) x := by
  intro U g hg h0 _ v
  have h0' : LandsIn (C.point ((fun p ↦ a p.1) * 0 + z₀)) U := by simpa using h0
  refine ((hx h0').2 g hg v).trans (congrArg taylorAtZero (funext fun c ↦ ?_))
  have hmul : (fun p : InfinitePlace E × Unit ↦ a p.1) * (c • v) =
      c • ((fun p ↦ a p.1) * v) := by
    ext p; simp [Pi.mul_apply, Pi.smul_apply]; ring
  dsimp only
  rw [hmul]

/-- **Minimal geometric CM-reciprocity constructor of `ERH.IntrinsicWeil.IsRankOneVacuumJetConj`:**
Eliminates ALL formal power series (`B₁, B₂, G₁, G₂`), ALL formal points (`x₀₁, x₀₂, xγ₁, xγ₂`),
ALL `ReadsMarkedGerms`, ALL `LandsIn`, ALL `N`, ALL nonvanishing `constantCoeff`, AND ALL algebraic
frame/section conjugation hypotheses (`hR₀, hQ_eq, hS_eq`) from `isRankOneVacuumJetConj_of_signedCharts`,
requiring ONLY:
1. TWO conjugate `SignedCharts` `C₁` (at `ι`) and `C₂` (at `σ ∘ ι`) on `M` with a global section `S`
   nonzero on both fibres,
2. ONE origin Taylor-point conjugation equation
   `specMap (seriesConjHom e σ) ≫ originTaylorPoint C₁ s₀ = originTaylorPoint C₂ t`,
3. ONE algebraic `P.rF` Rosati comparison on `(normalizedOriginFrameUnit C₁ s₀ hj₁, normalizedOriginFrameUnit C₂ t hj₂)`, and
4. PURE 0-th-order CM reciprocity at rational torsion points (`∃ γ'`, `finiteImage γ - finiteImage γ' ∈ stdLattice E' Unit`,
   pointwise scheme conjugation `specMap σ ≫ C₁.point (realImage (-γ)) = C₂.point (realImage (-γ'))`,
   and 0-th-order scalar conjugation `σ (shiftedBasis C₁ γ i 0) = ζ(u', γ') * shiftedBasis C₂ γ' i 0`)! -/
theorem isRankOneVacuumJetConj_of_signedCharts_conjugateOrigin
    {k K : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    [Field K] [NumberField K]
    {P : Parameters k} {s : ℕ} {s₀ : P.Φ s → ℂ} (σ : ℂ ≃+* ℂ)
    [W : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding)]
    (hsd : ∀ z : 𝔸f (P.E s),
      σ (stdLattice.selfDualAddChar (P.E s) z) =
        @stdLattice.selfDualAddChar
          (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding) _ _ W z)
    (hsemi : ∀ z : 𝔸f (P.E s), z ∈ Ô (P.E s) →
      σ (stdLattice.semichar (E := P.E s) (fun _ : Unit ↦ z)) =
        @stdLattice.semichar
          (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding) Unit _ _ W _
          (fun _ : Unit ↦ z))
    {t : InfinitePlace (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding) → ℂ}
    {ι : K →+* ℂ} {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}
    (C₁ : CubicalFibreModel.SignedCharts ι M (P.E s))
    (C₂ : CubicalFibreModel.SignedCharts (σ.toRingHom.comp ι) M
      (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding))
    {S : M.chart → PointFn M.X} (hS : M.line.IsSection S)
    (hS₁_ne : C₁.sectionFunction S ≠ 0) (hS₂_ne : C₂.sectionFunction S ≠ 0)
    -- (1) Origin tangent-frame conjugation
    (h_orig :
      let E' := WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding
      let e : P.Φ s ≃ InfinitePlace E' := placeEquivOfRingEquiv (P.E s) σ
      specMap (seriesConjHom e σ) ≫ originTaylorPoint C₁ s₀ =
        originTaylorPoint C₂ t)
    -- (2) ONE algebraic `P.rF` Rosati comparison at an origin chart `j`
    {j : M.chart} (hj₁ : LandsIn (C₁.point 0) (M.line.opens j))
    (h_rosati :
      let E' := WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding
      let e : P.Φ s ≃ InfinitePlace E' := placeEquivOfRingEquiv (P.E s) σ
      let rE : P.E s := algebraMap P.F (P.E s) P.rF
      (ERH.PhysicalTransport.rosatiRatio (normalizedOriginFrameUnit C₁ s₀ hj₁)
        (fun i : P.Φ s × Unit ↦ Φ i.1 rE)
        (fun j : P.Φ s × Unit ↦ Φ j.1 (star rE))).val.map (σ : ℂ →+* ℂ) =
      (ERH.PhysicalTransport.rosatiRatio
        (normalizedOriginFrameUnit C₂ t
          (landsIn_origin_of_conjugateOrigin e σ C₁ C₂ s₀ t h_orig hj₁))
        (fun i : InfinitePlace E' × Unit ↦ Φ i.1 (rE : E'))
        (fun j : InfinitePlace E' × Unit ↦ Φ j.1 (star rE : E'))).val.rename
        (Prod.map id (Prod.map e.symm id)))
    -- (3) Pure 0-th-order CM reciprocity at rational torsion points
    (h_cm_tor :
      let E' := WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding
      let β : 𝔸f (P.E s) →+ 𝔸f E' := AddMonoidHom.id (𝔸f (P.E s))
      ∀ γ : Unit → P.E s,
        ∃ (γ' : Unit → E')
          (_ : β ∘ finiteImage γ - finiteImage γ' ∈ stdLattice E' Unit)
          (i : M.chart),
          LandsIn (C₁.point (realImage (-γ))) (M.line.opens i) ∧
          specMap (σ : ℂ →+* ℂ) ≫ C₁.point (realImage (-γ)) = C₂.point (realImage (-γ')) ∧
          σ (shiftedBasis C₁ γ i 0) =
            ((@stdLattice.selfDualAddChar E' _ _ W
              (stdLattice.half (E := E') *
                star (β ∘ finiteImage γ - finiteImage γ') ⬝ᵥ finiteImage γ') : ℂ)⁻¹ *
              (@stdLattice.semichar E' Unit _ _ W _
                (β ∘ finiteImage γ - finiteImage γ'))⁻¹) *
              shiftedBasis C₂ γ' i 0) :
    @IsRankOneVacuumJetConj k _ _ _ P s s₀ σ
      (CMType.conjBy σ).toPlaceEmbedding.Φ (CMType.conjBy σ).toPlaceEmbedding.mk_Φ
      (placeEquivOfRingEquiv (P.E s) σ) W t := by
  let E' := WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding
  let e : P.Φ s ≃ InfinitePlace E' := placeEquivOfRingEquiv (P.E s) σ
  have hj₂ : LandsIn (C₂.point 0) (M.line.opens j) :=
    landsIn_origin_of_conjugateOrigin e σ C₁ C₂ s₀ t h_orig hj₁
  let B₁ := originFrameSeries C₁ s₀ hj₁
  let B₂ := originFrameSeries C₂ t hj₂
  have hB₁ := alongLine_originFrameSeries C₁ s₀ hj₁
  have hB₂ := alongLine_originFrameSeries C₂ t hj₂
  -- Origin Taylor points & automatic `N = 2` cubical frame nonvanishing + conjugation
  have hT₀₁ := isTaylorPoint_originTaylorPoint C₁ s₀
  have hT₀₂ := isTaylorPoint_originTaylorPoint C₂ t
  have hfr₀₁ : LandsIn (C₁.point 0)
      (((M.line.pow (2 ^ 2)).mul (M.line.pull (M.multiple 2)).inv).opens (fun _ ↦ j, j)) :=
    C₁.frame_lands hj₁ (by simpa using hj₁)
  have hfr₀₂ : LandsIn (C₂.point 0)
      (((M.line.pow (2 ^ 2)).mul (M.line.pull (M.multiple 2)).inv).opens (fun _ ↦ j, j)) :=
    C₂.frame_lands hj₂ (by simpa using hj₂)
  have hx₀₁ : LandsIn (originTaylorPoint C₁ s₀)
      (((M.line.pow (2 ^ 2)).mul (M.line.pull (M.multiple 2)).inv).opens (fun _ ↦ j, j)) :=
    (hT₀₁ (by simpa using hfr₀₁)).1
  have hx₀₂ : LandsIn (originTaylorPoint C₂ t)
      (((M.line.pow (2 ^ 2)).mul (M.line.pull (M.multiple 2)).inv).opens (fun _ ↦ j, j)) :=
    (hT₀₂ (by simpa using hfr₀₂)).1
  have hcR₀₁ : MvPowerSeries.constantCoeff (M.frame 2 (fun _ ↦ j, j) _ (originTaylorPoint C₁ s₀)) ≠ 0 :=
    (MvPowerSeries.isUnit_iff_constantCoeff.1 ((M.cubical 2).2 (fun _ ↦ j, j) _ _ hx₀₁)).ne_zero
  have hcR₀₂ : MvPowerSeries.constantCoeff (M.frame 2 (fun _ ↦ j, j) _ (originTaylorPoint C₂ t)) ≠ 0 :=
    (MvPowerSeries.isUnit_iff_constantCoeff.1 ((M.cubical 2).2 (fun _ ↦ j, j) _ _ hx₀₂)).ne_zero
  have hR₀_raw :
      (M.frame 2 (fun _ ↦ j, j) _ (originTaylorPoint C₁ s₀)).map (σ : ℂ →+* ℂ) =
      (M.frame 2 (fun _ ↦ j, j) _ (originTaylorPoint C₂ t)).rename (Prod.map e.symm id) :=
    regular_map_eq_rename_of_specMap_comp e σ ((M.cubical 2).1.1 (fun _ ↦ j, j)) hx₀₁ h_orig
  have hR₀ := normalized_map_eq_rename_of_map_eq_rename e σ hR₀_raw
  have hu₁_eq : normalizedOriginFrameUnit C₁ s₀ hj₁ =
      unitOfConstantCoeffOne ((C₁.basis 0 j)⁻¹ • B₁)
        (by rw [constantCoeff_smul_mv,
          constantCoeff_eq_of_alongLine (f := fun z ↦ C₁.basis z j) hB₁,
          inv_mul_cancel₀ (C₁.nonzero 0 j hj₁)]) :=
    Units.ext (by simp only [normalizedOriginFrameUnit, unitOfConstantCoeffOne_val, B₁])
  have hu₂_eq : normalizedOriginFrameUnit C₂ t hj₂ =
      unitOfConstantCoeffOne ((C₂.basis 0 j)⁻¹ • B₂)
        (by rw [constantCoeff_smul_mv,
          constantCoeff_eq_of_alongLine (f := fun z ↦ C₂.basis z j) hB₂,
          inv_mul_cancel₀ (C₂.nonzero 0 j hj₂)]) :=
    Units.ext (by simp only [normalizedOriginFrameUnit, unitOfConstantCoeffOne_val, B₂])
  have h_rosati' := h_rosati
  dsimp only at h_rosati'
  rw [hu₁_eq, hu₂_eq] at h_rosati'
  refine isRankOneVacuumJetConj_of_signedCharts σ hsd hsemi C₁ C₂ hS hS₁_ne hS₂_ne hj₁ hj₂
    hB₁ hB₂ (originTaylorPoint C₁ s₀) (originTaylorPoint C₂ t) hx₀₁ hx₀₂
    (readsMarkedGerms_of_isTaylorPoint_origin C₁ s₀ hT₀₁)
    (readsMarkedGerms_of_isTaylorPoint_origin C₂ t hT₀₂)
    hcR₀₁ hcR₀₂ hR₀ h_rosati' fun γ ↦ ?_
  obtain ⟨γ', hu', i, hi₁, hpt_γ, hscalar⟩ := h_cm_tor γ
  have hi₂ : LandsIn (C₂.point (realImage (-γ'))) (M.line.opens i) := hpt_γ ▸ hi₁.comp _
  obtain ⟨N₁, hN₁, hl₁_0⟩ := exists_pos_nat_smul_neg_mem_idealLattice (E := P.E s) γ
  obtain ⟨N₂, hN₂, hl₂_0⟩ := exists_pos_nat_smul_neg_mem_idealLattice (E := E') γ'
  let N : ℕ := N₁ * N₂
  have hN : 1 ≤ N := Nat.mul_pos hN₁ hN₂
  have hl₁ : (N : P.E s) • (-γ) ∈ idealLattice (P.E s) Unit := by
    have heq : (N : P.E s) • (-γ) = N₂ • ((N₁ : P.E s) • (-γ)) := by
      ext u; simp [N, mul_comm, mul_assoc, nsmul_eq_mul]
    rw [heq]
    exact (idealLattice (P.E s) Unit).nsmul_mem hl₁_0 N₂
  have hl₂ : (N : E') • (-γ') ∈ idealLattice E' Unit := by
    have heq : (N : E') • (-γ') = N₁ • ((N₂ : E') • (-γ')) := by
      ext u; simp [N, mul_assoc, nsmul_eq_mul]
    rw [heq]
    exact (idealLattice E' Unit).nsmul_mem hl₂_0 N₁
  -- Construct `G₁, G₂` via `TaylorPoint.exists_lineTaylor`
  have hanG₁ : AnalyticAt ℂ (fun w : P.Φ s × Unit → ℂ ↦
      shiftedBasis C₁ γ i ((fun p ↦ s₀ p.1) * w)) 0 :=
    (shiftedBasis_analyticAt C₁ γ i 0 (by simpa using hi₁)).comp_of_eq
      (analyticAt_scale_mul (fun p : P.Φ s × Unit ↦ s₀ p.1)) (by simp)
  obtain ⟨G₁, hG₁_0⟩ := exists_lineTaylor (hh := hanG₁)
  have hG₁ : ∀ v, alongLine v G₁ =
      taylorAtZero (fun c : ℂ ↦ shiftedBasis C₁ γ i (c • ((fun p ↦ s₀ p.1) * v))) := fun v ↦ by
    refine (hG₁_0 v).trans (congrArg taylorAtZero (funext fun c ↦ ?_))
    have : (fun p ↦ s₀ p.1) * (c • v) = c • ((fun p ↦ s₀ p.1) * v) := by
      ext p; simp [Pi.mul_apply, Pi.smul_apply]; ring
    rw [this]
  have hanG₂ : AnalyticAt ℂ (fun w : InfinitePlace E' × Unit → ℂ ↦
      shiftedBasis C₂ γ' i ((fun p ↦ t p.1) * w)) 0 :=
    (shiftedBasis_analyticAt C₂ γ' i 0 (by simpa using hi₂)).comp_of_eq
      (analyticAt_scale_mul (fun p : InfinitePlace E' × Unit ↦ t p.1)) (by simp)
  obtain ⟨G₂, hG₂_0⟩ := exists_lineTaylor (hh := hanG₂)
  have hG₂ : ∀ v, alongLine v G₂ =
      taylorAtZero (fun c : ℂ ↦ shiftedBasis C₂ γ' i (c • ((fun p ↦ t p.1) * v))) := fun v ↦ by
    refine (hG₂_0 v).trans (congrArg taylorAtZero (funext fun c ↦ ?_))
    have : (fun p ↦ t p.1) * (c • v) = c • ((fun p ↦ t p.1) * v) := by
      ext p; simp [Pi.mul_apply, Pi.smul_apply]; ring
    rw [this]
  -- Construct translated Taylor points `(xγ₁, xγ₂)` automatically from `h_orig` + `hpt_γ`!
  obtain ⟨xγ₁, xγ₂, hT₁, hT₂, hcomp_γ⟩ :=
    specMap_seriesConjHom_translate_eq e σ C₁ C₂ s₀ t h_orig (realImage (-γ)) (realImage (-γ')) hpt_γ
  have hxS₁ : LandsIn xγ₁ (M.line.opens i) := (hT₁ (by simpa using hi₁)).1
  have hxS₂ : LandsIn xγ₂ (M.line.opens i) := (hT₂ (by simpa using hi₂)).1
  have hptN₁ : C₁.point (N • realImage (-γ)) = C₁.point 0 := by
    have hreal : realImage ((N : P.E s) • (-γ)) = N • realImage (-γ) := by
      rw [← cmDiag_realImage (N : P.E s) (-γ)]; ext p; simp [nsmul_eq_mul]
    rw [← hreal]
    change (C₁.expMap _).left = (C₁.expMap 0).left
    rw [C₁.period _ hl₁, map_zero]
  have hptN₂ : C₂.point (N • realImage (-γ')) = C₂.point 0 := by
    have hreal : realImage ((N : E') • (-γ')) = N • realImage (-γ') := by
      rw [← cmDiag_realImage (N : E') (-γ')]; ext p; simp [nsmul_eq_mul]
    rw [← hreal]
    change (C₂.expMap _).left = (C₂.expMap 0).left
    rw [C₂.period _ hl₂, map_zero]
  have hfr₁ : LandsIn (C₁.point (realImage (-γ)))
      (((M.line.pow (N ^ 2)).mul (M.line.pull (M.multiple N)).inv).opens (fun _ ↦ i, j)) :=
    C₁.frame_lands hi₁ (hptN₁ ▸ hj₁)
  have hfr₂ : LandsIn (C₂.point (realImage (-γ')))
      (((M.line.pow (N ^ 2)).mul (M.line.pull (M.multiple N)).inv).opens (fun _ ↦ i, j)) :=
    C₂.frame_lands hi₂ (hptN₂ ▸ hj₂)
  have hxF₁ : LandsIn xγ₁
      (((M.line.pow (N ^ 2)).mul (M.line.pull (M.multiple N)).inv).opens (fun _ ↦ i, j)) :=
    (hT₁ (by simpa using hfr₁)).1
  have hxF₂ : LandsIn xγ₂
      (((M.line.pow (N ^ 2)).mul (M.line.pull (M.multiple N)).inv).opens (fun _ ↦ i, j)) :=
    (hT₂ (by simpa using hfr₂)).1
  have hcQ₁ : MvPowerSeries.constantCoeff (M.frame N (fun _ ↦ i, j) _ xγ₁) ≠ 0 :=
    (MvPowerSeries.isUnit_iff_constantCoeff.1 ((M.cubical N).2 (fun _ ↦ i, j) _ _ hxF₁)).ne_zero
  have hcQ₂ : MvPowerSeries.constantCoeff (M.frame N (fun _ ↦ i, j) _ xγ₂) ≠ 0 :=
    (MvPowerSeries.isUnit_iff_constantCoeff.1 ((M.cubical N).2 (fun _ ↦ i, j) _ _ hxF₂)).ne_zero
  have hQ_raw : (M.frame N (fun _ ↦ i, j) _ xγ₁).map (σ : ℂ →+* ℂ) =
      (M.frame N (fun _ ↦ i, j) _ xγ₂).rename (Prod.map e.symm id) :=
    regular_map_eq_rename_of_specMap_comp e σ ((M.cubical N).1.1 (fun _ ↦ i, j)) hxF₁ hcomp_γ
  have hS_eq : (S i _ xγ₁).map (σ : ℂ →+* ℂ) = (S i _ xγ₂).rename (Prod.map e.symm id) :=
    regular_map_eq_rename_of_specMap_comp e σ (hS.1 i) hxS₁ hcomp_γ
  exact ⟨γ', hu', N, i, G₁, G₂, xγ₁, xγ₂, hN, hl₁, hl₂, hi₁, hi₂, hG₁, hG₂, hxS₁, hxS₂,
    hxF₁, hxF₂,
    readsMarkedGerms_of_isTaylorPoint_shift C₁ s₀ (realImage (-γ)) hT₁,
    readsMarkedGerms_of_isTaylorPoint_shift C₂ t (realImage (-γ')) hT₂,
    hcQ₁, hcQ₂, normalized_map_eq_rename_of_map_eq_rename e σ hQ_raw, hS_eq, hscalar⟩

private lemma specMap_map_eq_rename_of_seriesConjHom {X X' : Type} [Fintype X] [Fintype X']
    (e : X ≃ X') (σ : ℂ ≃+* ℂ) {S : Scheme.{0}}
    {x₁ : Spec (CommRingCat.of (MvPowerSeries (X × Unit) ℂ)) ⟶ S}
    {x₂ : Spec (CommRingCat.of (MvPowerSeries (X' × Unit) ℂ)) ⟶ S}
    (h : specMap (seriesConjHom e σ) ≫ x₁ = x₂) :
    specMap (MvPowerSeries.map (σ : ℂ →+* ℂ)) ≫ x₁ =
      specMap (MvPowerSeries.rename (R := ℂ) (Prod.map e.symm id)).toRingHom ≫ x₂ := by
  have hcomp :
      (MvPowerSeries.rename (R := ℂ) (Prod.map e.symm id)).toRingHom.comp (seriesConjHom e σ) =
        MvPowerSeries.map (σ : ℂ →+* ℂ) :=
    RingHom.ext fun F ↦
      (map_eq_rename_of_seriesConjHom_eq e σ (F := F) (F' := seriesConjHom e σ F) rfl).symm
  have hspec :
      specMap (MvPowerSeries.rename (R := ℂ) (Prod.map e.symm id)).toRingHom ≫
          specMap (seriesConjHom e σ) =
        specMap (MvPowerSeries.map (σ : ℂ →+* ℂ)) := by
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext hcomp)
  calc
    specMap (MvPowerSeries.map (σ : ℂ →+* ℂ)) ≫ x₁
        = (specMap (MvPowerSeries.rename (R := ℂ) (Prod.map e.symm id)).toRingHom ≫
            specMap (seriesConjHom e σ)) ≫ x₁ := by rw [hspec]
    _ = specMap (MvPowerSeries.rename (R := ℂ) (Prod.map e.symm id)).toRingHom ≫
          (specMap (seriesConjHom e σ) ≫ x₁) := Category.assoc _ _ _
    _ = specMap (MvPowerSeries.rename (R := ℂ) (Prod.map e.symm id)).toRingHom ≫ x₂ := by rw [h]

open New.Space in
/-- **Minimal `h_rosati`-FREE, `A × A`-FREE, formal-point-FREE geometric CM-reciprocity constructor
of `ERH.IntrinsicWeil.IsRankOneVacuumJetConj`:**
Unifies `isRankOneVacuumJetConj_of_signedCharts_traceOne` (`SignedChartsTraceOneQuadratic`) with
`ConjugateOriginReduction` (`originTaylorPoint` + `specMap_seriesConjHom_translate_eq`),
eliminating ALL of `h_rosati`, `B₁, B₂, G₁, G₂`, `x₀₁, x₀₂, xγ₁, xγ₂`, `ReadsMarkedGerms`, `N`,
and all algebraic frame/section conjugation hypotheses simultaneously from `HasTraceOnePicardLaw`
(`powers.1`) + ONE origin Taylor-point conjugation + pure 0-th-order torsion CM reciprocity! -/
theorem isRankOneVacuumJetConj_of_signedCharts_conjugateOrigin_traceOne
    {k K : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    [Field K] [NumberField K]
    {P : Parameters k} {s : ℕ} {s₀ : P.Φ s → ℂ} (σ : ℂ ≃+* ℂ)
    [W : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding)]
    (hsd : ∀ z : 𝔸f (P.E s),
      σ (stdLattice.selfDualAddChar (P.E s) z) =
        @stdLattice.selfDualAddChar
          (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding) _ _ W z)
    (hsemi : ∀ z : 𝔸f (P.E s), z ∈ Ô (P.E s) →
      σ (stdLattice.semichar (E := P.E s) (fun _ : Unit ↦ z)) =
        @stdLattice.semichar
          (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding) Unit _ _ W _
          (fun _ : Unit ↦ z))
    {t : InfinitePlace (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding) → ℂ}
    {ι : K →+* ℂ} {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}
    [New.ModuleObj (𝓞 (P.E s)) M.group]
    (u : New.Uniformisation ((Over.pullback (CubicalFibreModel.complexBase ι)).obj M.group)
      (P.Φ s × Unit → ℂ))
    (heq_u : ∀ z,
      let base := New.Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s))
        (CubicalFibreModel.complexBase ι) (A := M.group)
      let c := (Over.mapPullbackAdj (CubicalFibreModel.complexBase ι)).counit.app M.group
      u.expMap (cmActionFock (P.E s) Unit (New.Space.traceOneStarInt (P.E s)) z) =
        u.expMap z ≫ base.pointEquiv.symm (c ≫ (New.Space.traceOneStarInt (P.E s) • 𝟙 M.group)))
    (h_law : CubicalFibreModel.HasTraceOnePicardLaw (E := P.E s)
      (M.line.pull ((Over.mapPullbackAdj (CubicalFibreModel.complexBase ι)).counit.app M.group).left)
      (New.atGeneric (O := ℂ) u.expMap))
    (C₁ : CubicalFibreModel.SignedCharts ι M (P.E s))
    (C₂ : CubicalFibreModel.SignedCharts (σ.toRingHom.comp ι) M
      (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding))
    (hb_pt₁ : ∀ z, C₁.point z ≫ (New.Space.traceOneStarInt (P.E s) • 𝟙 M.group).left =
      C₁.point (cmActionFock (P.E s) Unit (New.Space.traceOneStarInt (P.E s)) z))
    (hc_pt₁ : ∀ z, C₁.point z ≫ ((1 + New.Space.traceOneStarInt (P.E s)) • 𝟙 M.group).left =
      C₁.point (z + cmActionFock (P.E s) Unit (New.Space.traceOneStarInt (P.E s)) z))
    (hb_pt₂ : ∀ z, C₂.point z ≫ (New.Space.traceOneStarInt (P.E s) • 𝟙 M.group).left =
      C₂.point (cmActionFock (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding) Unit
        ⟨(New.Space.traceOneStarInt (P.E s) : P.E s), (New.Space.traceOneStarInt (P.E s)).2⟩ z))
    (hc_pt₂ : ∀ z, C₂.point z ≫ ((1 + New.Space.traceOneStarInt (P.E s)) • 𝟙 M.group).left =
      C₂.point (z + cmActionFock (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding) Unit
        ⟨(New.Space.traceOneStarInt (P.E s) : P.E s), (New.Space.traceOneStarInt (P.E s)).2⟩ z))
    {S : M.chart → PointFn M.X} (hS : M.line.IsSection S)
    (hS₁_ne : C₁.sectionFunction S ≠ 0) (hS₂_ne : C₂.sectionFunction S ≠ 0)
    -- (1) Origin tangent-frame conjugation
    (h_orig :
      let E' := WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding
      let e : P.Φ s ≃ InfinitePlace E' := placeEquivOfRingEquiv (P.E s) σ
      specMap (seriesConjHom e σ) ≫ originTaylorPoint C₁ s₀ =
        originTaylorPoint C₂ t)
    {j : M.chart} (hj₁ : LandsIn (C₁.point 0) (M.line.opens j))
    -- (2) Pure 0-th-order CM reciprocity at rational torsion points
    (h_cm_tor :
      let E' := WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding
      let β : 𝔸f (P.E s) →+ 𝔸f E' := AddMonoidHom.id (𝔸f (P.E s))
      ∀ γ : Unit → P.E s,
        ∃ (γ' : Unit → E')
          (_ : β ∘ finiteImage γ - finiteImage γ' ∈ stdLattice E' Unit)
          (i : M.chart),
          LandsIn (C₁.point (realImage (-γ))) (M.line.opens i) ∧
          specMap (σ : ℂ →+* ℂ) ≫ C₁.point (realImage (-γ)) = C₂.point (realImage (-γ')) ∧
          σ (shiftedBasis C₁ γ i 0) =
            ((@stdLattice.selfDualAddChar E' _ _ W
              (stdLattice.half (E := E') *
                star (β ∘ finiteImage γ - finiteImage γ') ⬝ᵥ finiteImage γ') : ℂ)⁻¹ *
              (@stdLattice.semichar E' Unit _ _ W _
                (β ∘ finiteImage γ - finiteImage γ'))⁻¹) *
              shiftedBasis C₂ γ' i 0) :
    @IsRankOneVacuumJetConj k _ _ _ P s s₀ σ
      (CMType.conjBy σ).toPlaceEmbedding.Φ (CMType.conjBy σ).toPlaceEmbedding.mk_Φ
      (placeEquivOfRingEquiv (P.E s) σ) W t := by
  let E' := WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding
  let e : P.Φ s ≃ InfinitePlace E' := placeEquivOfRingEquiv (P.E s) σ
  have hj₂ : LandsIn (C₂.point 0) (M.line.opens j) :=
    landsIn_origin_of_conjugateOrigin e σ C₁ C₂ s₀ t h_orig hj₁
  have hT₀₁ := isTaylorPoint_originTaylorPoint C₁ s₀
  have hT₀₂ := isTaylorPoint_originTaylorPoint C₂ t
  have hfr₀₁ : LandsIn (C₁.point 0)
      (((M.line.pow (2 ^ 2)).mul (M.line.pull (M.multiple 2)).inv).opens (fun _ ↦ j, j)) :=
    C₁.frame_lands hj₁ (by simpa using hj₁)
  have hfr₀₂ : LandsIn (C₂.point 0)
      (((M.line.pow (2 ^ 2)).mul (M.line.pull (M.multiple 2)).inv).opens (fun _ ↦ j, j)) :=
    C₂.frame_lands hj₂ (by simpa using hj₂)
  have hx₀₁_cub : LandsIn (originTaylorPoint C₁ s₀)
      (((M.line.pow (2 ^ 2)).mul (M.line.pull (M.multiple 2)).inv).opens (fun _ ↦ j, j)) :=
    (hT₀₁ (by simpa using hfr₀₁)).1
  have hx₀₂_cub : LandsIn (originTaylorPoint C₂ t)
      (((M.line.pow (2 ^ 2)).mul (M.line.pull (M.multiple 2)).inv).opens (fun _ ↦ j, j)) :=
    (hT₀₂ (by simpa using hfr₀₂)).1
  have htr₀₁ : LandsIn (C₁.point 0)
      ((M.traceOneSquareBundle (New.Space.traceOneStarInt (P.E s) • 𝟙 M.group).left
        ((1 + New.Space.traceOneStarInt (P.E s)) • 𝟙 M.group).left).opens
          ((fun _ ↦ j, fun _ ↦ j), fun _ ↦ j)) := by
    refine landsIn_inf.2 ⟨landsIn_inf.2 ⟨(landsIn_iInf _).2 fun _ ↦ hj₁,
      (landsIn_iInf _).2 fun _ ↦ landsIn_preimage.2 ?_⟩,
      (landsIn_iInf _).2 fun _ ↦ landsIn_preimage.2 ?_⟩
    · rw [hb_pt₁ 0, map_zero]; exact hj₁
    · rw [hc_pt₁ 0, map_zero, add_zero]; exact hj₁
  have htr₀₂ : LandsIn (C₂.point 0)
      ((M.traceOneSquareBundle (New.Space.traceOneStarInt (P.E s) • 𝟙 M.group).left
        ((1 + New.Space.traceOneStarInt (P.E s)) • 𝟙 M.group).left).opens
          ((fun _ ↦ j, fun _ ↦ j), fun _ ↦ j)) := by
    refine landsIn_inf.2 ⟨landsIn_inf.2 ⟨(landsIn_iInf _).2 fun _ ↦ hj₂,
      (landsIn_iInf _).2 fun _ ↦ landsIn_preimage.2 ?_⟩,
      (landsIn_iInf _).2 fun _ ↦ landsIn_preimage.2 ?_⟩
    · rw [hb_pt₂ 0, map_zero]; exact hj₂
    · rw [hc_pt₂ 0, map_zero, add_zero]; exact hj₂
  have hx₀₁_tr : LandsIn (originTaylorPoint C₁ s₀)
      ((M.traceOneSquareBundle (New.Space.traceOneStarInt (P.E s) • 𝟙 M.group).left
        ((1 + New.Space.traceOneStarInt (P.E s)) • 𝟙 M.group).left).opens
          ((fun _ ↦ j, fun _ ↦ j), fun _ ↦ j)) :=
    (hT₀₁ (by simpa using htr₀₁)).1
  have hx₀₂_tr : LandsIn (originTaylorPoint C₂ t)
      ((M.traceOneSquareBundle (New.Space.traceOneStarInt (P.E s) • 𝟙 M.group).left
        ((1 + New.Space.traceOneStarInt (P.E s)) • 𝟙 M.group).left).opens
          ((fun _ ↦ j, fun _ ↦ j), fun _ ↦ j)) :=
    (hT₀₂ (by simpa using htr₀₂)).1
  refine isRankOneVacuumJetConj_of_signedCharts_traceOne σ W hsd hsemi u heq_u h_law C₁ C₂
    hb_pt₁ hc_pt₁ hb_pt₂ hc_pt₂ hS hS₁_ne hS₂_ne hj₁ hj₂
    (alongLine_originFrameSeries C₁ s₀ hj₁) (alongLine_originFrameSeries C₂ t hj₂)
    (originTaylorPoint C₁ s₀) (originTaylorPoint C₂ t)
    hx₀₁_cub hx₀₂_cub hx₀₁_tr hx₀₂_tr
    (readsMarkedGerms_of_isTaylorPoint_origin C₁ s₀ hT₀₁)
    (readsMarkedGerms_of_isTaylorPoint_origin C₂ t hT₀₂)
    (specMap_map_eq_rename_of_seriesConjHom e σ h_orig) fun γ ↦ ?_
  obtain ⟨γ', hu', i, hi₁, hpt_γ, hscalar⟩ := h_cm_tor γ
  have hi₂ : LandsIn (C₂.point (realImage (-γ'))) (M.line.opens i) := hpt_γ ▸ hi₁.comp _
  obtain ⟨N₁, hN₁, hl₁_0⟩ := exists_pos_nat_smul_neg_mem_idealLattice (E := P.E s) γ
  obtain ⟨N₂, hN₂, hl₂_0⟩ := exists_pos_nat_smul_neg_mem_idealLattice (E := E') γ'
  let N : ℕ := N₁ * N₂
  have hN : 1 ≤ N := Nat.mul_pos hN₁ hN₂
  have hl₁ : (N : P.E s) • (-γ) ∈ idealLattice (P.E s) Unit := by
    have heq : (N : P.E s) • (-γ) = N₂ • ((N₁ : P.E s) • (-γ)) := by
      ext x; simp [N, mul_comm, mul_assoc, nsmul_eq_mul]
    rw [heq]
    exact (idealLattice (P.E s) Unit).nsmul_mem hl₁_0 N₂
  have hl₂ : (N : E') • (-γ') ∈ idealLattice E' Unit := by
    have heq : (N : E') • (-γ') = N₁ • ((N₂ : E') • (-γ')) := by
      ext x; simp [N, mul_assoc, nsmul_eq_mul]
    rw [heq]
    exact (idealLattice E' Unit).nsmul_mem hl₂_0 N₁
  have hanG₁ : AnalyticAt ℂ (fun w : P.Φ s × Unit → ℂ ↦
      shiftedBasis C₁ γ i ((fun p ↦ s₀ p.1) * w)) 0 :=
    (shiftedBasis_analyticAt C₁ γ i 0 (by simpa using hi₁)).comp_of_eq
      (analyticAt_scale_mul (fun p : P.Φ s × Unit ↦ s₀ p.1)) (by simp)
  obtain ⟨G₁, hG₁_0⟩ := exists_lineTaylor (hh := hanG₁)
  have hG₁ : ∀ v, alongLine v G₁ =
      taylorAtZero (fun c : ℂ ↦ shiftedBasis C₁ γ i (c • ((fun p ↦ s₀ p.1) * v))) := fun v ↦ by
    refine (hG₁_0 v).trans (congrArg taylorAtZero (funext fun c ↦ ?_))
    have : (fun p ↦ s₀ p.1) * (c • v) = c • ((fun p ↦ s₀ p.1) * v) := by
      ext p; simp [Pi.mul_apply, Pi.smul_apply]; ring
    rw [this]
  have hanG₂ : AnalyticAt ℂ (fun w : InfinitePlace E' × Unit → ℂ ↦
      shiftedBasis C₂ γ' i ((fun p ↦ t p.1) * w)) 0 :=
    (shiftedBasis_analyticAt C₂ γ' i 0 (by simpa using hi₂)).comp_of_eq
      (analyticAt_scale_mul (fun p : InfinitePlace E' × Unit ↦ t p.1)) (by simp)
  obtain ⟨G₂, hG₂_0⟩ := exists_lineTaylor (hh := hanG₂)
  have hG₂ : ∀ v, alongLine v G₂ =
      taylorAtZero (fun c : ℂ ↦ shiftedBasis C₂ γ' i (c • ((fun p ↦ t p.1) * v))) := fun v ↦ by
    refine (hG₂_0 v).trans (congrArg taylorAtZero (funext fun c ↦ ?_))
    have : (fun p ↦ t p.1) * (c • v) = c • ((fun p ↦ t p.1) * v) := by
      ext p; simp [Pi.mul_apply, Pi.smul_apply]; ring
    rw [this]
  obtain ⟨xγ₁, xγ₂, hT₁, hT₂, hcomp_γ⟩ :=
    specMap_seriesConjHom_translate_eq e σ C₁ C₂ s₀ t h_orig (realImage (-γ)) (realImage (-γ')) hpt_γ
  have hxS₁ : LandsIn xγ₁ (M.line.opens i) := (hT₁ (by simpa using hi₁)).1
  have hxS₂ : LandsIn xγ₂ (M.line.opens i) := (hT₂ (by simpa using hi₂)).1
  have hptN₁ : C₁.point (N • realImage (-γ)) = C₁.point 0 := by
    have hreal : realImage ((N : P.E s) • (-γ)) = N • realImage (-γ) := by
      rw [← cmDiag_realImage (N : P.E s) (-γ)]; ext p; simp [nsmul_eq_mul]
    rw [← hreal]
    change (C₁.expMap _).left = (C₁.expMap 0).left
    rw [C₁.period _ hl₁, map_zero]
  have hptN₂ : C₂.point (N • realImage (-γ')) = C₂.point 0 := by
    have hreal : realImage ((N : E') • (-γ')) = N • realImage (-γ') := by
      rw [← cmDiag_realImage (N : E') (-γ')]; ext p; simp [nsmul_eq_mul]
    rw [← hreal]
    change (C₂.expMap _).left = (C₂.expMap 0).left
    rw [C₂.period _ hl₂, map_zero]
  have hfr₁ : LandsIn (C₁.point (realImage (-γ)))
      (((M.line.pow (N ^ 2)).mul (M.line.pull (M.multiple N)).inv).opens (fun _ ↦ i, j)) :=
    C₁.frame_lands hi₁ (hptN₁ ▸ hj₁)
  have hfr₂ : LandsIn (C₂.point (realImage (-γ')))
      (((M.line.pow (N ^ 2)).mul (M.line.pull (M.multiple N)).inv).opens (fun _ ↦ i, j)) :=
    C₂.frame_lands hi₂ (hptN₂ ▸ hj₂)
  have hxF₁ : LandsIn xγ₁
      (((M.line.pow (N ^ 2)).mul (M.line.pull (M.multiple N)).inv).opens (fun _ ↦ i, j)) :=
    (hT₁ (by simpa using hfr₁)).1
  have hxF₂ : LandsIn xγ₂
      (((M.line.pow (N ^ 2)).mul (M.line.pull (M.multiple N)).inv).opens (fun _ ↦ i, j)) :=
    (hT₂ (by simpa using hfr₂)).1
  have hcQ₁ : MvPowerSeries.constantCoeff (M.frame N (fun _ ↦ i, j) _ xγ₁) ≠ 0 :=
    (MvPowerSeries.isUnit_iff_constantCoeff.1 ((M.cubical N).2 (fun _ ↦ i, j) _ _ hxF₁)).ne_zero
  have hcQ₂ : MvPowerSeries.constantCoeff (M.frame N (fun _ ↦ i, j) _ xγ₂) ≠ 0 :=
    (MvPowerSeries.isUnit_iff_constantCoeff.1 ((M.cubical N).2 (fun _ ↦ i, j) _ _ hxF₂)).ne_zero
  have hQ_raw : (M.frame N (fun _ ↦ i, j) _ xγ₁).map (σ : ℂ →+* ℂ) =
      (M.frame N (fun _ ↦ i, j) _ xγ₂).rename (Prod.map e.symm id) :=
    regular_map_eq_rename_of_specMap_comp e σ ((M.cubical N).1.1 (fun _ ↦ i, j)) hxF₁ hcomp_γ
  have hS_eq : (S i _ xγ₁).map (σ : ℂ →+* ℂ) = (S i _ xγ₂).rename (Prod.map e.symm id) :=
    regular_map_eq_rename_of_specMap_comp e σ (hS.1 i) hxS₁ hcomp_γ
  exact ⟨γ', hu', N, i, G₁, G₂, xγ₁, xγ₂, hN, hl₁, hl₂, hi₁, hi₂, hG₁, hG₂, hxS₁, hxS₂,
    hxF₁, hxF₂,
    readsMarkedGerms_of_isTaylorPoint_shift C₁ s₀ (realImage (-γ)) hT₁,
    readsMarkedGerms_of_isTaylorPoint_shift C₂ t (realImage (-γ')) hT₂,
    hcQ₁, hcQ₂, normalized_map_eq_rename_of_map_eq_rename e σ hQ_raw, hS_eq, hscalar⟩

end ConjugateOriginReduction

end ERH.IntrinsicWeil

end
