import Lib.Shimura.AbelianScheme.CubeDedekindUniqueness
import New.Derivatives.Vacuum.CubicalFibreEvaluation
import New.Derivatives.Vacuum.MarkedFormalTangent
import New.Derivatives.Vacuum.MarkedSectionTaylor
import New.Derivatives.Vacuum.PhysicalThetaTransport
import New.Derivatives.Vacuum.ProductGerms
import New.Derivatives.Vacuum.ProjectiveSignedThetaDivisor
import New.Derivatives.Vacuum.TaylorPoint
import New.Derivatives.Vacuum.TranslatedCubicalBasis

/-!
# Trace-One Picard Square Frame & Automatic Origin Quadratic-Coefficient Conjugation on `SignedCharts`

Connects the 1-variable `traceOneRatioPow` engine of `PhysicalThetaTransport.lean §10` directly to
`CubicalFibreModel.SignedCharts`, `HasTraceOnePicardLaw`, and `CubeDedekindUniqueness`, completely
eliminating both the `A × A` product-scheme Rosati hypothesis and the origin quadratic-coefficient
hypothesis `σ (coeff 2 basisTaylor) = coeff 2 basisTaylor'` from conjugate `SignedCharts`:

1. **`SignedCharts.traceOneSquare_basis` & `SignedCharts.traceOneSquare_normalized_eq`**:
   For ANY `b : 𝓞 E` with `b + star b = 1` (e.g. `traceOneStarInt E` or `P.betaF`), ANY `C : SignedCharts σ M E`
   intertwining `b` and `1 + b` (for ANY `W : WeilData E`, completely independent of `W.j`!), and ANY
   algebraic frame `W_tr` of
   `L_tr := ((M.line.pow 4).mul ((M.line.pull b_map).pow 2)).mul ((M.line.pull c_map).pow 2).inv`:
   both the Appell–Humbert exponentials (`4 + 2 b b̄ = 2 (1 + b)(1 + b̄)`) and the finite-adele
   semicharacters (`semichar² = 1`) cancel identically on every period `l ∈ idealLattice E Unit`,
   giving the exact constant-ratio identity on a neighborhood of `0`:
   `((C.basis z i / C.basis 0 i) ^ 2 * (C.basis (β z) i / C.basis 0 i) / (C.basis (z + β z) i / C.basis 0 i)) ^ 2 = W_tr _ (C.point 0) / W_tr _ (C.point z)`.
2. **`CubicalFibreModel.exists_traceOneSquare_frame_of_hasTraceOnePicardLaw`**:
   Descends `HasTraceOnePicardLaw` on the complex fibre (already present in `HasMarkedThetaPowers`)
   to a global algebraic frame `W_tr` of `L_tr` over `Spec (𝓞 K)` via
   `New.Pic.eq_zero_of_pull_abelian_fibre_eq_zero` (`CubeDedekindUniqueness.lean`) and
   `IsSeparatingFamily.hom_ext` — with ZERO extra hypotheses!
3. **`SignedCharts.coeff_two_basis_map_eq_of_traceOneSquare_frame`**:
   Combines (1) with `ERH.PhysicalTransport.coeff_two_taylorAtZero_map_eq_of_traceOneRatioPow_alongBasis`
   (`m = 2`) to deduce `σ (coeff 2 (taylorAtZero (fun z ↦ C₁.basis (z • (s₀ * v)) i / C₁.basis 0 i))) = coeff 2 (taylorAtZero (fun z ↦ C₂.basis (z • (t * v')) i / C₂.basis 0 i))`
   for EVERY `σ`-conjugate direction `(v, v')` from ONLY `coeff 1` & `coeff 2` conjugation of
   `W_tr` along the standard basis & pair rays `Pi.single p 1` and `Pi.single p 1 + Pi.single q 1`!
4. **`SignedCharts.traceOneRatioPow_two_series_eq`**:
   `MvPowerSeries` bridge turning `SignedCharts` + `ReadsMarkedGerms` + `W_tr` directly into the
   1-variable `traceOneRatioPow 2 f β` identity consumed by
   `ERH.PhysicalTransport.isJetConjugateToPi_finVec_of_zeroOrder_and_cubicalTraceOne`
   (eliminating `A × A` / `rosatiRatio` from `GeometricCMJetConjugation.lean`).
-/

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry NumberField New New.Space Filter Topology
open scoped NumberField

namespace ERH.VacuumDescent.CubicalFibreModel

/-- The trace-one Picard square bundle `L^4 ⊗ (b_map^* L)^2 ⊗ (c_map^* L)^{-2}` on `M.X`. -/
abbrev traceOneSquareBundle {B : Scheme.{0}} (M : CubicalFibreModel B)
    (b_map c_map : M.X ⟶ M.X) :
    New.LineBundle M.X (((Fin 4 → M.chart) × (Fin 2 → M.chart)) × (Fin 2 → M.chart)) :=
  ((M.line.pow 4).mul ((M.line.pull b_map).pow 2)).mul ((M.line.pull c_map).pow 2).inv

section TraceOneSquareBasis

variable {K : Type} [Field K] {σ : K →+* ℂ}
  {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}
  {E : Type} [Field E] [CMType E] [WeilData E]

local notation "V₁" => InfinitePlace E × Unit → ℂ

private lemma smul_mem_idealLattice_of_ringInt (c : 𝓞 E) {l : Unit → E}
    (hl : l ∈ idealLattice E Unit) : (c : E) • l ∈ idealLattice E Unit := by
  rw [mem_idealLattice] at hl ⊢
  intro i
  have h1 : finiteImage ((c : E) • l) i = algebraMap E (𝔸f E) (c : E) * finiteImage l i := by
    change (WeilData.α : (𝔸f E)ˣ)⁻¹.val * algebraMap E (𝔸f E) ((c : E) * l i) =
      algebraMap E (𝔸f E) (c : E) * ((WeilData.α : (𝔸f E)ˣ)⁻¹.val * algebraMap E (𝔸f E) (l i))
    rw [map_mul]
    ring
  rw [h1]
  exact (Ô E).mul_mem (algebraMap_mem_Ô.2 c.2) (hl i)

private lemma realImage_smul_ringInt (c : 𝓞 E) (l : Unit → E) :
    realImage ((c : E) • l) = cmActionFock E Unit c (realImage l) := by
  rw [← cmDiag_realImage (c : E) l]
  ext p
  simp [cmDiag, cmActionFock_apply]

private lemma ahMultiplier_traceOneSquare_eq (b : 𝓞 E) (hb_tr : b + star b = 1)
    (l : Unit → E) (hl : l ∈ idealLattice E Unit) (z : V₁) :
    ahMultiplier l z ^ 4 *
        ahMultiplier ((b : E) • l) (cmActionFock E Unit b z) ^ 2 =
      ahMultiplier (((1 + b : 𝓞 E) : E) • l) (z + cmActionFock E Unit b z) ^ 2 := by
  have h1 : l ∈ idealLattice E Unit := hl
  have h2 : (b : E) • l ∈ idealLattice E Unit := smul_mem_idealLattice_of_ringInt b hl
  have h3 : ((1 + b : 𝓞 E) : E) • l ∈ idealLattice E Unit :=
    smul_mem_idealLattice_of_ringInt (1 + b) hl
  have hsemi_sq {γ : Unit → E} (hγ : γ ∈ idealLattice E Unit) :
      ((stdLattice.semichar (E := E) (finiteImage γ) : ℂ)⁻¹) ^ 2 = 1 := by
    rw [inv_pow, sq, stdLattice.semichar_mul_self (mem_idealLattice.1 hγ), inv_one]
  have hsemi_four : ((stdLattice.semichar (E := E) (finiteImage l) : ℂ)⁻¹) ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hsemi_sq h1, one_pow]
  have hfock_id (u v : V₁) :
      4 * fockForm (InfinitePlace E × Unit) u v +
          2 * fockForm (InfinitePlace E × Unit) (cmActionFock E Unit b u) (cmActionFock E Unit b v) =
        2 * fockForm (InfinitePlace E × Unit) (u + cmActionFock E Unit b u)
          (v + cmActionFock E Unit b v) := by
    simp only [fockForm_apply, dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have htr_p : Φ p.1 (b : E) + star (Φ p.1 (b : E)) = 1 := by
      have h1' := congrArg (fun x : 𝓞 E ↦ Φ p.1 (x : E)) hb_tr
      simpa only [map_add, map_one, coe_star_ringOfIntegers, map_star_complex] using h1'
    simp only [Pi.add_apply, cmActionFock_apply, Pi.star_apply, star_add, star_mul']
    linear_combination -2 * (star (u p) * v p) * htr_p
  have hreal_b : realImage ((b : E) • l) = cmActionFock E Unit b (realImage l) :=
    realImage_smul_ringInt b l
  have hreal_1b : realImage (((1 + b : 𝓞 E) : E) • l) =
      realImage l + cmActionFock E Unit b (realImage l) := by
    rw [realImage_smul_ringInt (1 + b) l]
    ext p; simp [cmActionFock_apply, map_add]
  simp only [ahMultiplier, mul_pow, hsemi_four, hsemi_sq h2, hsemi_sq h3, one_mul,
    ← Complex.exp_nat_mul, ← Complex.exp_add, hreal_b, hreal_1b]
  congr 1
  have h_lin := hfock_id (realImage l) z
  have h_quad := hfock_id (realImage l) (realImage l)
  push_cast
  linear_combination h_lin + h_quad / 2

private lemma traceOneSquare_lands (C : SignedCharts σ M E)
    (b : 𝓞 E) {b_map c_map : M.X ⟶ M.X}
    (hb_pt : ∀ z, C.point z ≫ b_map = C.point (cmActionFock E Unit b z))
    (hc_pt : ∀ z, C.point z ≫ c_map = C.point (z + cmActionFock E Unit b z))
    {z : V₁} {i j k : M.chart}
    (hi : LandsIn (C.point z) (M.line.opens i))
    (hj : LandsIn (C.point (cmActionFock E Unit b z)) (M.line.opens j))
    (hk : LandsIn (C.point (z + cmActionFock E Unit b z)) (M.line.opens k)) :
    LandsIn (C.point z)
      ((M.traceOneSquareBundle b_map c_map).opens ((fun _ ↦ i, fun _ ↦ j), fun _ ↦ k)) := by
  refine landsIn_inf.2 ⟨landsIn_inf.2 ⟨(landsIn_iInf _).2 fun _ ↦ hi,
    (landsIn_iInf _).2 fun _ ↦ landsIn_preimage.2 (hb_pt z ▸ hj)⟩,
    (landsIn_iInf _).2 fun _ ↦ landsIn_preimage.2 (hc_pt z ▸ hk)⟩

/-- **Exact Appell–Humbert + `semichar² = 1` cancellation for the trace-one Picard square bundle on
ANY `SignedCharts` (`b + star b = 1`, independent of `WeilData.j`):**
On any `C : SignedCharts σ M E` intertwining `b_map` with `cmActionFock E Unit b` and `c_map` with
`id + cmActionFock E Unit b`, any algebraic frame `W_tr` of `M.traceOneSquareBundle b_map c_map`
satisfies `C.basis z i ^ 4 * C.basis (β z) j ^ 2 * W_tr _ (C.point z) = κ * C.basis (z + β z) k ^ 2`
for a single constant `κ : ℂ`. -/
theorem SignedCharts.traceOneSquare_basis (C : SignedCharts σ M E)
    (b : 𝓞 E) (hb_tr : b + star b = 1)
    {b_map c_map : M.X ⟶ M.X}
    (hb_pt : ∀ z, C.point z ≫ b_map = C.point (cmActionFock E Unit b z))
    (hc_pt : ∀ z, C.point z ≫ c_map = C.point (z + cmActionFock E Unit b z))
    {W_tr : ((Fin 4 → M.chart) × (Fin 2 → M.chart)) × (Fin 2 → M.chart) → PointFn M.X}
    (hW : (M.traceOneSquareBundle b_map c_map).IsFrame W_tr) :
    ∃ κ : ℂ, ∀ (z : V₁) (i j k : M.chart),
      LandsIn (C.point z) (M.line.opens i) →
      LandsIn (C.point (cmActionFock E Unit b z)) (M.line.opens j) →
      LandsIn (C.point (z + cmActionFock E Unit b z)) (M.line.opens k) →
      C.basis z i ^ 4 * C.basis (cmActionFock E Unit b z) j ^ 2 *
          W_tr ((fun _ ↦ i, fun _ ↦ j), fun _ ↦ k) _ (C.point z) =
        κ * C.basis (z + cmActionFock E Unit b z) k ^ 2 := by
  let β := cmActionFock E Unit b
  choose J hJ using fun z : V₁ ↦ M.line.exists_landsIn (C.point z)
  let f (z : V₁) (i j k : M.chart) : ℂ :=
    C.basis z i ^ 4 * C.basis (β z) j ^ 2 *
      W_tr ((fun _ ↦ i, fun _ ↦ j), fun _ ↦ k) _ (C.point z) / C.basis (z + β z) k ^ 2
  let G (z : V₁) : ℂ := f z (J z) (J (β z)) (J (z + β z))
  have hG (z : V₁) (i j k : M.chart)
      (hi : LandsIn (C.point z) (M.line.opens i))
      (hj : LandsIn (C.point (β z)) (M.line.opens j))
      (hk : LandsIn (C.point (z + β z)) (M.line.opens k)) : G z = f z i j k := by
    have hframe := hW.1.2 _ _ _ _
      (traceOneSquare_lands C b hb_pt hc_pt (hJ z) (hJ (β z)) (hJ (z + β z)))
      (traceOneSquare_lands C b hb_pt hc_pt hi hj hk)
    have hti := C.transition z (J z) i (hJ z) hi
    have htj := C.transition (β z) (J (β z)) j (hJ (β z)) hj
    have htk := C.transition (z + β z) k (J (z + β z)) hk (hJ (z + β z))
    simp only [New.LineBundle.mul_transition, New.LineBundle.inv_transition,
      New.LineBundle.pull_transition, New.LineBundle.pow, New.LineBundle.pi_transition,
      Pi.mul_apply, New.PointFn.pull, Pi.pow_apply, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, hb_pt, hc_pt] at hframe
    apply (div_eq_div_iff (pow_ne_zero 2 (C.nonzero _ _ (hJ (z + β z))))
      (pow_ne_zero 2 (C.nonzero _ _ hk))).2
    rw [hframe, ← hti, ← htj, ← htk]
    ring
  have hdiff : Differentiable ℂ G := by
    intro z
    let i := J z
    let j := J (β z)
    let k := J (z + β z)
    have hijk := traceOneSquare_lands C b hb_pt hc_pt (hJ z) (hJ (β z)) (hJ (z + β z))
    obtain ⟨hnear, ha⟩ := C.holomorphic z (hW.1.1 ((fun _ ↦ i, fun _ ↦ j), fun _ ↦ k)) hijk
    have hβ_an : AnalyticAt ℂ (fun w : V₁ ↦ β w) z := β.analyticAt z
    have h1β_an : AnalyticAt ℂ (fun w : V₁ ↦ w + β w) z := (analyticAt_id (𝕜 := ℂ)).add hβ_an
    have hβ_bas : AnalyticAt ℂ (fun w : V₁ ↦ C.basis (β w) j) z :=
      (C.analytic (β z) j (hJ (β z))).comp_of_eq hβ_an rfl
    have h1β_bas : AnalyticAt ℂ (fun w : V₁ ↦ C.basis (w + β w) k) z :=
      (C.analytic (z + β z) k (hJ (z + β z))).comp_of_eq h1β_an rfl
    have hd : DifferentiableAt ℂ (fun w ↦ f w i j k) z :=
      ((((C.analytic z i (hJ z)).pow 4).mul (hβ_bas.pow 2)).mul ha |>.div
        (h1β_bas.pow 2) (pow_ne_zero 2 (C.nonzero _ _ (hJ (z + β z))))).differentiableAt
    apply hd.congr_of_eventuallyEq
    have hnear_i := (C.holomorphic z (New.PointFn.isRegularOn_ofSection 0) (hJ z)).1
    filter_upwards [hnear, hnear_i] with w hw hiw
    obtain ⟨h12, hk'⟩ := landsIn_inf.1 hw
    obtain ⟨-, hj'⟩ := landsIn_inf.1 h12
    have hjw : LandsIn (C.point (β w)) (M.line.opens j) :=
      hb_pt w ▸ landsIn_preimage.1 ((landsIn_iInf _).1 hj' 0)
    have hkw : LandsIn (C.point (w + β w)) (M.line.opens k) :=
      hc_pt w ▸ landsIn_preimage.1 ((landsIn_iInf _).1 hk' 0)
    exact hG w i j k hiw hjw hkw
  have hper (l : Unit → E) (hl : l ∈ idealLattice E Unit) (z : V₁) :
      G (z + realImage l) = G z := by
    let i := J z
    let j := J (β z)
    let k := J (z + β z)
    have hl_b : (b : E) • l ∈ idealLattice E Unit := smul_mem_idealLattice_of_ringInt b hl
    have hl_1b : ((1 + b : 𝓞 E) : E) • l ∈ idealLattice E Unit :=
      smul_mem_idealLattice_of_ringInt (1 + b) hl
    have hβ_add : β (z + realImage l) = β z + realImage ((b : E) • l) := by
      rw [map_add, realImage_smul_ringInt b l]
    have h1β_add : (z + realImage l) + β (z + realImage l) =
        (z + β z) + realImage (((1 + b : 𝓞 E) : E) • l) := by
      rw [hβ_add, realImage_smul_ringInt (1 + b) l, realImage_smul_ringInt b l]
      ext p; simp [β, cmActionFock_apply, map_add]; ring
    have hi_per : C.point (z + realImage l) = C.point z := by
      simp [SignedCharts.point, C.period l hl]
    have hj_per : C.point (β (z + realImage l)) = C.point (β z) := by
      rw [hβ_add]; simp only [SignedCharts.point, map_add, C.period _ hl_b, add_zero]
    have hk_per : C.point ((z + realImage l) + β (z + realImage l)) = C.point (z + β z) := by
      rw [h1β_add]
      change (C.expMap ((z + β z) + realImage (((1 + b : 𝓞 E) : E) • l))).left =
        (C.expMap (z + β z)).left
      rw [map_add, C.period _ hl_1b, add_zero]
    rw [hG _ i j k (hi_per ▸ hJ z) (hj_per ▸ hJ (β z)) (hk_per ▸ hJ (z + β z)),
      hG _ i j k (hJ z) (hJ (β z)) (hJ (z + β z))]
    dsimp only [f]
    rw [hi_per, h1β_add, hβ_add,
      C.automorphy l hl z i (hJ z),
      C.automorphy _ hl_b (β z) j (hJ (β z)),
      C.automorphy _ hl_1b (z + β z) k (hJ (z + β z)),
      mul_pow, mul_pow, mul_pow]
    have hcancel := ahMultiplier_traceOneSquare_eq b hb_tr l hl z
    have hne : ahMultiplier (((1 + b : 𝓞 E) : E) • l) (z + β z) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (mul_ne_zero (inv_ne_zero (semichar_ne_zero _)) (Complex.exp_ne_zero _))
    calc (ahMultiplier l z ^ 4 * C.basis z i ^ 4) *
          (ahMultiplier ((b : E) • l) (β z) ^ 2 * C.basis (β z) j ^ 2) *
            W_tr ((fun _ ↦ i, fun _ ↦ j), fun _ ↦ k) _ (C.point z) /
          (ahMultiplier (((1 + b : 𝓞 E) : E) • l) (z + β z) ^ 2 * C.basis (z + β z) k ^ 2)
        = (ahMultiplier l z ^ 4 * ahMultiplier ((b : E) • l) (β z) ^ 2) *
            (C.basis z i ^ 4 * C.basis (β z) j ^ 2 *
              W_tr ((fun _ ↦ i, fun _ ↦ j), fun _ ↦ k) _ (C.point z)) /
          (ahMultiplier (((1 + b : 𝓞 E) : E) • l) (z + β z) ^ 2 * C.basis (z + β z) k ^ 2) := by ring
      _ = (ahMultiplier (((1 + b : 𝓞 E) : E) • l) (z + β z) ^ 2 *
            (C.basis z i ^ 4 * C.basis (β z) j ^ 2 *
              W_tr ((fun _ ↦ i, fun _ ↦ j), fun _ ↦ k) _ (C.point z))) /
          (ahMultiplier (((1 + b : 𝓞 E) : E) • l) (z + β z) ^ 2 * C.basis (z + β z) k ^ 2) := by
            rw [hcancel]
      _ = C.basis z i ^ 4 * C.basis (β z) j ^ 2 *
            W_tr ((fun _ ↦ i, fun _ ↦ j), fun _ ↦ k) _ (C.point z) / C.basis (z + β z) k ^ 2 := by
            rw [mul_div_mul_left _ _ hne]
  have hmem : G ∈ RealComplexForm.thetaSpace (L := realLattice E Unit) 1 0 := by
    refine ⟨hdiff, fun l hl z ↦ ?_⟩
    obtain ⟨γ, hγ, rfl⟩ := mem_realLattice.1 hl
    simpa using hper γ hγ z
  have hdata : IsAppellHumbert (L := realLattice E Unit) 0 1 := by simp [isAppellHumbert_iff]
  refine ⟨G 0, fun z i j k hi hj hk ↦ ?_⟩
  have hconst : G z = G 0 := by simpa using hdata.apply_smul_of_nonpos hmem z (by simp) 1
  exact (div_eq_iff (pow_ne_zero 2 (C.nonzero _ _ hk))).1 ((hG z i j k hi hj hk).symm.trans hconst)

/-- **Normalized neighborhood identity for the trace-one Picard square bundle on `SignedCharts`:**
For `g(z) := C.basis z i / C.basis 0 i` (`i` covering `C.point 0`), on a neighborhood of `0`:
`(g z ^ 2 * g (β z) / g (z + β z)) ^ 2 = W_tr _ (C.point 0) / W_tr _ (C.point z)`. -/
theorem SignedCharts.traceOneSquare_normalized_eq (C : SignedCharts σ M E)
    (b : 𝓞 E) (hb_tr : b + star b = 1)
    {b_map c_map : M.X ⟶ M.X}
    (hb_pt : ∀ z, C.point z ≫ b_map = C.point (cmActionFock E Unit b z))
    (hc_pt : ∀ z, C.point z ≫ c_map = C.point (z + cmActionFock E Unit b z))
    {W_tr : ((Fin 4 → M.chart) × (Fin 2 → M.chart)) × (Fin 2 → M.chart) → PointFn M.X}
    (hW : (M.traceOneSquareBundle b_map c_map).IsFrame W_tr)
    {i : M.chart} (hi0 : LandsIn (C.point 0) (M.line.opens i)) :
    ∀ᶠ z in 𝓝 (0 : V₁),
      ((C.basis z i / C.basis 0 i) ^ 2 * (C.basis (cmActionFock E Unit b z) i / C.basis 0 i) /
          (C.basis (z + cmActionFock E Unit b z) i / C.basis 0 i)) ^ 2 =
        W_tr ((fun _ ↦ i, fun _ ↦ i), fun _ ↦ i) _ (C.point 0) /
          W_tr ((fun _ ↦ i, fun _ ↦ i), fun _ ↦ i) _ (C.point z) := by
  obtain ⟨κ, hκ⟩ := C.traceOneSquare_basis b hb_tr hb_pt hc_pt hW
  have hi0_β : LandsIn (C.point (cmActionFock E Unit b 0)) (M.line.opens i) := by
    simpa only [map_zero] using hi0
  have hi0_1β : LandsIn (C.point (0 + cmActionFock E Unit b 0)) (M.line.opens i) := by
    simpa only [map_zero, add_zero] using hi0
  have h0 := hκ 0 i i i hi0 hi0_β hi0_1β
  simp only [map_zero, add_zero] at h0
  have hκ_eq : κ = C.basis 0 i ^ 4 * W_tr ((fun _ ↦ i, fun _ ↦ i), fun _ ↦ i) _ (C.point 0) := by
    have hne : C.basis 0 i ^ 2 ≠ 0 := pow_ne_zero 2 (C.nonzero 0 i hi0)
    have hmul : κ * C.basis 0 i ^ 2 =
        (C.basis 0 i ^ 4 * W_tr ((fun _ ↦ i, fun _ ↦ i), fun _ ↦ i) _ (C.point 0)) *
          C.basis 0 i ^ 2 := by
      rw [← h0]; ring
    exact mul_right_cancel₀ hne hmul
  have hijk0 := traceOneSquare_lands C b hb_pt hc_pt hi0 hi0_β hi0_1β
  have hnear_W := (C.holomorphic 0 (hW.1.1 ((fun _ ↦ i, fun _ ↦ i), fun _ ↦ i)) hijk0).1
  have hnear_i := (C.holomorphic 0 (New.PointFn.isRegularOn_ofSection 0) hi0).1
  filter_upwards [hnear_W, hnear_i] with z hzw hzi
  obtain ⟨h12, hk'⟩ := landsIn_inf.1 hzw
  obtain ⟨-, hj'⟩ := landsIn_inf.1 h12
  have hzj : LandsIn (C.point (cmActionFock E Unit b z)) (M.line.opens i) :=
    hb_pt z ▸ landsIn_preimage.1 ((landsIn_iInf _).1 hj' 0)
  have hzk : LandsIn (C.point (z + cmActionFock E Unit b z)) (M.line.opens i) :=
    hc_pt z ▸ landsIn_preimage.1 ((landsIn_iInf _).1 hk' 0)
  have hz_eq := hκ z i i i hzi hzj hzk
  rw [hκ_eq] at hz_eq
  have hb0_ne : C.basis 0 i ≠ 0 := C.nonzero 0 i hi0
  have hbk_ne : C.basis (z + cmActionFock E Unit b z) i ≠ 0 := C.nonzero _ i hzk
  have hWz_ne : W_tr ((fun _ ↦ i, fun _ ↦ i), fun _ ↦ i) _ (C.point z) ≠ 0 :=
    (hW.2 ((fun _ ↦ i, fun _ ↦ i), fun _ ↦ i) _ (C.point z) hzw).ne_zero
  field_simp [hb0_ne, hbk_ne, hWz_ne]
  linear_combination hz_eq

end TraceOneSquareBasis

section DedekindBaseFrameDescent

open New.Variety

/-- **Dedekind-base descent of a trace-one Picard frame from the complex fibre (`Spec ℂ` → `Spec (𝓞 K)`):**
On ANY `M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))` (`[Field K] [NumberField K]`) with
`[ModuleObj (𝓞 E) M.group]`, if the complex fibre line bundle `L_ℂ := M.line.pull π` satisfies
`2 • L_ℂ.picClass + L_ℂ.picClass.pull (b • 𝟙 A_ℂ).left = L_ℂ.picClass.pull ((1 + b) • 𝟙 A_ℂ).left`,
then `M.traceOneSquareBundle (b • 𝟙 M.group).left ((1 + b) • 𝟙 M.group).left` has a **global algebraic
frame `W_tr` over `Spec (𝓞 K)`** via `New.Pic.eq_zero_of_pull_abelian_fibre_eq_zero`! -/
theorem exists_traceOneSquare_frame_of_fibre_picClass
    {K : Type} [Field K] [NumberField K] (ι : K →+* ℂ)
    (M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K))))
    {E : Type} [Field E] [CMType E] [ModuleObj (𝓞 E) M.group] (b : 𝓞 E)
    (h_fib :
      let Y := (Over.pullback (complexBase ι)).obj M.group
      let π : Y.left ⟶ M.X := ((Over.mapPullbackAdj (complexBase ι)).counit.app M.group).left
      let base := isGroupBaseChange_counit (O := 𝓞 E) (complexBase ι) (A := M.group)
      let b_ℂ : Y.left ⟶ Y.left := (base.pointEquiv.symm (((Over.mapPullbackAdj (complexBase ι)).counit.app M.group) ≫ (b • 𝟙 M.group))).left
      let c_ℂ : Y.left ⟶ Y.left := (base.pointEquiv.symm (((Over.mapPullbackAdj (complexBase ι)).counit.app M.group) ≫ ((1 + b) • 𝟙 M.group))).left
      (M.line.pull π).picClass + (M.line.pull π).picClass +
        (M.line.pull π).picClass.pull b_ℂ = (M.line.pull π).picClass.pull c_ℂ) :
    ∃ W_tr, (M.traceOneSquareBundle (b • 𝟙 M.group).left ((1 + b) • 𝟙 M.group).left).IsFrame W_tr := by
  let j : 𝓞 K →+* ℂ := ι.comp (algebraMap (𝓞 K) K)
  have hj : Function.Injective j := ι.injective.comp (IsFractionRing.injective (𝓞 K) K)
  let Y := (Over.pullback (complexBase ι)).obj M.group
  let t := (Over.mapPullbackAdj (complexBase ι)).counit.app M.group
  let π : Y.left ⟶ M.X := t.left
  let base := isGroupBaseChange_counit (O := 𝓞 E) (complexBase ι) (A := M.group)
  let b_ℂ : Y ⟶ Y := base.pointEquiv.symm (t ≫ (b • 𝟙 M.group))
  let c_ℂ : Y ⟶ Y := base.pointEquiv.symm (t ≫ ((1 + b) • 𝟙 M.group))
  have hb_sq : b_ℂ.left ≫ π = π ≫ (b • 𝟙 M.group).left := by
    have h1 := base.pointEquiv.apply_symm_apply (t ≫ (b • 𝟙 M.group))
    exact congrArg CommaMorphism.left h1
  have hc_sq : c_ℂ.left ≫ π = π ≫ ((1 + b) • 𝟙 M.group).left := by
    have h1 := base.pointEquiv.apply_symm_apply (t ≫ ((1 + b) • 𝟙 M.group))
    exact congrArg CommaMorphism.left h1
  let Q : New.LineBundle M.X _ :=
    ((M.line.pow 2).mul (M.line.pull (b • 𝟙 M.group).left)).mul
      (M.line.pull ((1 + b) • 𝟙 M.group).left).inv
  have hQ_zero : Q.picClass.pull (0 : 𝟙_ (Over (Spec (CommRingCat.of (𝓞 K)))) ⟶ M.group).left = 0 := by
    change Q.picClass.pull M.origin = 0
    have h0_line : M.line.picClass.pull M.origin = 0 := by
      have h1 : (New.LineBundle.one : New.LineBundle (Spec (CommRingCat.of (𝓞 K))) Unit).IsFrame 1 := by
        simp [New.LineBundle.IsFrame, New.LineBundle.IsSection, New.PointFn.IsRegularOn]
      rw [← New.LineBundle.picClass_one, Pic.pull_picClass]
      exact New.LineBundle.picClass_eq_iff.2 ⟨_, M.rigidified.mul h1.inv⟩
    have h0_b : M.origin ≫ (b • 𝟙 M.group).left = M.origin := by
      have h1 : (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 K)))) ⟶ M.group) ≫ (b • 𝟙 M.group) = 0 := by
        rw [ModuleObj.comp_smul, Category.comp_id, smul_zero]
      exact congrArg CommaMorphism.left h1
    have h0_c : M.origin ≫ ((1 + b) • 𝟙 M.group).left = M.origin := by
      have h1 : (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 K)))) ⟶ M.group) ≫ ((1 + b) • 𝟙 M.group) = 0 := by
        rw [ModuleObj.comp_smul, Category.comp_id, smul_zero]
      exact congrArg CommaMorphism.left h1
    have hQ_cls : Q.picClass = 2 • M.line.picClass + M.line.picClass.pull (b • 𝟙 M.group).left +
        -(M.line.picClass.pull ((1 + b) • 𝟙 M.group).left) := by
      change (M.line.pow 2).picClass + (M.line.pull (b • 𝟙 M.group).left).picClass +
        -(M.line.pull ((1 + b) • 𝟙 M.group).left).picClass = _
      rw [New.LineBundle.picClass_pow, Pic.pull_picClass, Pic.pull_picClass]
    rw [hQ_cls, map_add, map_add, map_nsmul, map_neg, ← Pic.pull_comp, ← Pic.pull_comp, h0_b, h0_c,
      h0_line]
    simp
  have hQ_fib : Q.picClass.pull π = 0 := by
    have hQ_cls : Q.picClass = 2 • M.line.picClass + M.line.picClass.pull (b • 𝟙 M.group).left +
        -(M.line.picClass.pull ((1 + b) • 𝟙 M.group).left) := by
      change (M.line.pow 2).picClass + (M.line.pull (b • 𝟙 M.group).left).picClass +
        -(M.line.pull ((1 + b) • 𝟙 M.group).left).picClass = _
      rw [New.LineBundle.picClass_pow, Pic.pull_picClass, Pic.pull_picClass]
    rw [hQ_cls, map_add, map_add, map_nsmul, map_neg, ← Pic.pull_comp, ← Pic.pull_comp,
      ← hb_sq, ← hc_sq, Pic.pull_comp, Pic.pull_comp]
    have hf : (M.line.pull π).picClass + (M.line.pull π).picClass +
        (M.line.pull π).picClass.pull b_ℂ.left = (M.line.pull π).picClass.pull c_ℂ.left := h_fib
    rw [← Pic.pull_picClass] at hf
    rw [two_nsmul]
    linear_combination (norm := abel) hf
  have hQ_pic : Q.picClass = 0 :=
    New.Pic.eq_zero_of_pull_abelian_fibre_eq_zero j hj M.group
      (IsPullback.of_hasPullback M.group.hom (complexBase ι)) hQ_zero hQ_fib
  have hL_pic : (M.traceOneSquareBundle (b • 𝟙 M.group).left ((1 + b) • 𝟙 M.group).left).picClass = 0 := by
    have hQ_cls : Q.picClass = 2 • M.line.picClass + M.line.picClass.pull (b • 𝟙 M.group).left +
        -(M.line.picClass.pull ((1 + b) • 𝟙 M.group).left) := by
      change (M.line.pow 2).picClass + (M.line.pull (b • 𝟙 M.group).left).picClass +
        -(M.line.pull ((1 + b) • 𝟙 M.group).left).picClass = _
      rw [New.LineBundle.picClass_pow, Pic.pull_picClass, Pic.pull_picClass]
    have hL_cls : (M.traceOneSquareBundle (b • 𝟙 M.group).left ((1 + b) • 𝟙 M.group).left).picClass =
        4 • M.line.picClass + 2 • M.line.picClass.pull (b • 𝟙 M.group).left +
        -(2 • M.line.picClass.pull ((1 + b) • 𝟙 M.group).left) := by
      change (M.line.pow 4).picClass + ((M.line.pull (b • 𝟙 M.group).left).pow 2).picClass +
        -((M.line.pull ((1 + b) • 𝟙 M.group).left).pow 2).picClass = _
      rw [New.LineBundle.picClass_pow, New.LineBundle.picClass_pow, New.LineBundle.picClass_pow,
        Pic.pull_picClass, Pic.pull_picClass]
    have h2Q : (M.traceOneSquareBundle (b • 𝟙 M.group).left ((1 + b) • 𝟙 M.group).left).picClass =
        2 • Q.picClass := by
      rw [hL_cls, hQ_cls]
      module
    rw [h2Q, hQ_pic, smul_zero]
  exact New.LineBundle.exists_isFrame_of_picClass_eq_zero hL_pic

/-- **Direct Dedekind-base descent of `M.traceOneSquareBundle` from `HasTraceOnePicardLaw`**
(already supplied on `ERH.main_of_thetaModel_cubicalSections` by `powers.1 : HasMarkedThetaPowers.1`!):
requires ONLY `u.expMap` equivariance for `traceOneStarInt E` and `HasTraceOnePicardLaw` on `u` —
ZERO extra geometric hypotheses! -/
theorem exists_traceOneSquare_frame_of_hasTraceOnePicardLaw
    {K : Type} [Field K] [NumberField K] (ι : K →+* ℂ)
    (M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K))))
    {E : Type} [Field E] [CMType E] [WeilData E] [ModuleObj (𝓞 E) M.group]
    (u : Uniformisation ((Over.pullback (complexBase ι)).obj M.group) (InfinitePlace E × Unit → ℂ))
    (heq_b : ∀ z,
      let base := isGroupBaseChange_counit (O := 𝓞 E) (complexBase ι) (A := M.group)
      let t := (Over.mapPullbackAdj (complexBase ι)).counit.app M.group
      u.expMap (cmActionFock E Unit (traceOneStarInt E) z) =
        u.expMap z ≫ base.pointEquiv.symm (t ≫ (traceOneStarInt E • 𝟙 M.group)))
    (h_law : HasTraceOnePicardLaw (E := E)
      (M.line.pull ((Over.mapPullbackAdj (complexBase ι)).counit.app M.group).left)
      (atGeneric (O := ℂ) u.expMap)) :
    ∃ W_tr, (M.traceOneSquareBundle (traceOneStarInt E • 𝟙 M.group).left
      ((1 + traceOneStarInt E) • 𝟙 M.group).left).IsFrame W_tr := by
  let Y := (Over.pullback (complexBase ι)).obj M.group
  let t := (Over.mapPullbackAdj (complexBase ι)).counit.app M.group
  let π : Y.left ⟶ M.X := t.left
  let base := isGroupBaseChange_counit (O := 𝓞 E) (complexBase ι) (A := M.group)
  let b_ℂ : Y ⟶ Y := base.pointEquiv.symm (t ≫ (traceOneStarInt E • 𝟙 M.group))
  let c_ℂ : Y ⟶ Y := base.pointEquiv.symm (t ≫ ((1 + traceOneStarInt E) • 𝟙 M.group))
  have hc_eq : c_ℂ = 𝟙 Y + b_ℂ := by
    apply base.pointEquiv.injective
    rw [map_add, base.pointEquiv.apply_symm_apply, base.pointEquiv.apply_symm_apply]
    change t ≫ ((1 + traceOneStarInt E) • 𝟙 M.group) = t ≫ 𝟙 M.group + t ≫ (traceOneStarInt E • 𝟙 M.group)
    rw [add_smul, one_smul, comp_add]
  have heq_c (z : InfinitePlace E × Unit → ℂ) :
      u.expMap (z + cmActionFock E Unit (traceOneStarInt E) z) = u.expMap z ≫ c_ℂ := by
    rw [map_add, hc_eq, comp_add, Category.comp_id, heq_b z]
  obtain ⟨b_map, c_map, hb_map, hc_map, hpic⟩ := h_law
  -- Both `b_map` and `b_ℂ.left` (and `c_map` and `c_ℂ.left`) agree on every `ℂ`-point `atGeneric u.expMap z`.
  have hsep : IsSeparatingFamily (fun z ↦ atGeneric (O := ℂ) u.expMap z) := by
    have hdom : IsDominant (𝟙 (Spec (CommRingCat.of ℂ))) := inferInstance
    have hbase : IsDenseFamily (fun _ : Spec (CommRingCat.of ℂ) ↦ 𝟙 (Spec (CommRingCat.of ℂ))) := by
      convert hdom.denseRange
      exact congrArg _ (by subsingleton)
    refine ⟨GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian Y.hom,
      hbase.of_fibres Y.hom ?_⟩
    intro _ y hy
    obtain ⟨z, hz⟩ := u.surjective (Over.homMk y hy)
    exact ⟨z, by rw [atGeneric_eq]; exact congrArg CommaMorphism.left hz⟩
  have h_eq_hom (f g : Y.left ⟶ Y.left)
      (h_agree : ∀ z, atGeneric (O := ℂ) u.expMap z ≫ f = atGeneric (O := ℂ) u.expMap z ≫ g) :
      f = g := by
    let Y₀ : Over (Spec (CommRingCat.of ℤ)) := Over.mk (specZIsTerminal.from Y.left)
    have hsep_C : IsSeparated (specZIsTerminal.from (Spec (CommRingCat.of ℂ))) := by
      have hspec : specZIsTerminal.from (Spec (CommRingCat.of ℂ)) =
          Spec.map (CommRingCat.ofHom (Int.castRingHom ℂ)) := specZIsTerminal.hom_ext _ _
      rw [hspec]
      infer_instance
    have hsep_Y : IsSeparated Y₀.hom := by
      have hcomp : Y₀.hom = Y.hom ≫ specZIsTerminal.from (Spec (CommRingCat.of ℂ)) :=
        specZIsTerminal.hom_ext _ _
      rw [hcomp]
      infer_instance
    let f₀ : Y₀ ⟶ Y₀ := Over.homMk f (specZIsTerminal.hom_ext _ _)
    let g₀ : Y₀ ⟶ Y₀ := Over.homMk g (specZIsTerminal.hom_ext _ _)
    have h_over := IsSeparatingFamily.hom_ext (Z := InfinitePlace E × Unit → ℂ)
      (S := Spec (CommRingCat.of ℤ))
      (η := fun _ ↦ specZIsTerminal.from (Spec (CommRingCat.of ℂ)))
      (X := Y₀) (G := Y₀)
      (e := fun z ↦ Over.homMk (atGeneric (O := ℂ) u.expMap z) (specZIsTerminal.hom_ext _ _))
      hsep (f := f₀) (g := g₀) fun z ↦ by
        apply Over.OverMorphism.ext
        exact h_agree z
    exact congrArg CommaMorphism.left h_over
  have hb_eq : b_map = b_ℂ.left := by
    refine h_eq_hom b_map b_ℂ.left fun z ↦ ?_
    rw [← hb_map z, atGeneric_eq]
    exact congrArg CommaMorphism.left (heq_b z)
  have hc_eq' : c_map = c_ℂ.left := by
    refine h_eq_hom c_map c_ℂ.left fun z ↦ ?_
    rw [← hc_map z, atGeneric_eq]
    exact congrArg CommaMorphism.left (heq_c z)
  rw [hb_eq, hc_eq'] at hpic
  exact exists_traceOneSquare_frame_of_fibre_picClass ι M (traceOneStarInt E) hpic

end DedekindBaseFrameDescent

section AutomaticQuadraticConjugation

variable {K : Type} [Field K] {ι : K →+* ℂ}
  {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}
  {E : Type} [Field E] [CMType E] [WeilData E]

private lemma coeff_inv_powerSeries_map_eq (σ : ℂ ≃+* ℂ)
    {P P' Q Q' : PowerSeries ℂ}
    (hP'0 : PowerSeries.constantCoeff P' = 1)
    (hQP : Q * P = 1) (hQ'P' : Q' * P' = 1)
    (h_map : P.map (σ : ℂ →+* ℂ) = P') (k : ℕ) :
    σ (PowerSeries.coeff k Q) = PowerSeries.coeff k Q' := by
  have hP'_u : IsUnit P' := (PowerSeries.isUnit_iff_constantCoeff).2 (by rw [hP'0]; exact isUnit_one)
  have hQ_map : Q.map (σ : ℂ →+* ℂ) = Q' := by
    refine hP'_u.mul_right_cancel ?_
    rw [hQ'P', ← h_map, ← map_mul, hQP, map_one]
  have hc := congrArg (PowerSeries.coeff k) hQ_map
  simpa only [PowerSeries.coeff_map, RingEquiv.coe_toRingHom] using hc

private lemma taylorAtZero_mul_eq_one_of_germ' (f g : ℂ → ℂ)
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (hev : (fun z : ℂ ↦ f z * g z) =ᶠ[𝓝 0] (fun _ ↦ 1)) :
    New.taylorAtZero f * New.taylorAtZero g = 1 := by
  rw [← New.taylorAtZero_mul hf hg, New.MarkedFrame.taylorAtZero_eq_of_germ hev]
  ext n
  rw [New.coeff_taylorAtZero]
  cases n with
  | zero => simp
  | succ n => simp [iteratedDeriv_const]

private lemma traceOneSquare_taylor_mul_eq_one'
    {F : Type} [Field F] [CMType F] [WeilData F] {ι' : K →+* ℂ}
    {b_map c_map : M.X ⟶ M.X}
    {W_tr : ((Fin 4 → M.chart) × (Fin 2 → M.chart)) × (Fin 2 → M.chart) → PointFn M.X}
    (hW : (M.traceOneSquareBundle b_map c_map).IsFrame W_tr)
    {i : M.chart} (C : SignedCharts ι' M F) (c_b : 𝓞 F)
    (hb_p : ∀ z, C.point z ≫ b_map = C.point (cmActionFock F Unit c_b z))
    (hc_p : ∀ z, C.point z ≫ c_map = C.point (z + cmActionFock F Unit c_b z))
    (hi : LandsIn (C.point 0) (M.line.opens i))
    (hnorm : ∀ᶠ z in 𝓝 (0 : InfinitePlace F × Unit → ℂ),
      ((C.basis z i / C.basis 0 i) ^ 2 * (C.basis (cmActionFock F Unit c_b z) i / C.basis 0 i) /
          (C.basis (z + cmActionFock F Unit c_b z) i / C.basis 0 i)) ^ 2 =
        W_tr ((fun _ ↦ i, fun _ ↦ i), fun _ ↦ i) _ (C.point 0) /
          W_tr ((fun _ ↦ i, fun _ ↦ i), fun _ ↦ i) _ (C.point z))
    (sc : InfinitePlace F → ℂ) (dir : InfinitePlace F × Unit → ℂ) :
    let g (z : InfinitePlace F × Unit → ℂ) := C.basis z i / C.basis 0 i
    let β : InfinitePlace F × Unit → ℂ := fun p ↦ Φ p.1 (c_b : F)
    (New.taylorAtZero fun z : ℂ ↦
        (g (z • ((fun r ↦ sc r.1) * dir)) ^ 2 * g (z • ((fun r ↦ sc r.1) * (β * dir))) /
          g (z • ((fun r ↦ sc r.1) * ((fun r ↦ 1 + β r) * dir)))) ^ 2) *
      (New.taylorAtZero fun z : ℂ ↦
        W_tr ((fun _ ↦ i, fun _ ↦ i), fun _ ↦ i) _ (C.point (z • ((fun r ↦ sc r.1) * dir))) /
          W_tr ((fun _ ↦ i, fun _ ↦ i), fun _ ↦ i) _ (C.point 0)) = 1 := by
  intro g β
  let idx : ((Fin 4 → M.chart) × (Fin 2 → M.chart)) × (Fin 2 → M.chart) :=
    ((fun _ ↦ i, fun _ ↦ i), fun _ ↦ i)
  have hijk := traceOneSquare_lands C c_b hb_p hc_p hi (by simpa only [map_zero] using hi)
    (by simpa only [map_zero, add_zero] using hi)
  have hW0_ne : W_tr idx _ (C.point 0) ≠ 0 := (hW.2 _ _ _ hijk).ne_zero
  have hW_an_pt := (C.holomorphic 0 (hW.1.1 idx) hijk).2
  let w : InfinitePlace F × Unit → ℂ := (fun r ↦ sc r.1) * dir
  have h_path : AnalyticAt ℂ (fun z : ℂ ↦ z • w) 0 := analyticAt_id.smul analyticAt_const
  let fP : ℂ → ℂ := fun z ↦ W_tr idx _ (C.point (z • w)) / W_tr idx _ (C.point 0)
  let fQ : ℂ → ℂ := fun z ↦
    (g (z • w) ^ 2 * g (z • ((fun r ↦ sc r.1) * (β * dir))) /
      g (z • ((fun r ↦ sc r.1) * ((fun r ↦ 1 + β r) * dir)))) ^ 2
  have hP_an : AnalyticAt ℂ fP 0 := (hW_an_pt.comp_of_eq h_path (zero_smul _ _)).div_const
  have hg_an : AnalyticAt ℂ g 0 := (C.analytic 0 i hi).div_const
  have hQ_an : AnalyticAt ℂ fQ 0 :=
    ((((hg_an.comp_of_eq h_path (zero_smul _ _)).pow 2).mul
      (hg_an.comp_of_eq (analyticAt_id.smul analyticAt_const) (by simp))).div
      (hg_an.comp_of_eq (analyticAt_id.smul analyticAt_const) (by simp))
      (by simp [g, div_self (C.nonzero 0 i hi)])).pow 2
  refine taylorAtZero_mul_eq_one_of_germ' fQ fP hQ_an hP_an ?_
  have h_ev1 := h_path.continuousAt.eventually (by simpa only [zero_smul] using hnorm)
  have h_ev2 := hP_an.continuousAt.eventually_ne
    (show fP 0 ≠ 0 by simp only [fP, zero_smul, div_self hW0_ne]; exact one_ne_zero)
  filter_upwards [h_ev1, h_ev2] with z hz1 hz2
  have hcm1 : z • ((fun r ↦ sc r.1) * (β * dir)) = cmActionFock F Unit c_b (z • w) := by
    ext r; simp [w, β, cmActionFock_apply]; ring
  have hcm2 : z • ((fun r ↦ sc r.1) * ((fun r ↦ 1 + β r) * dir)) =
      z • w + cmActionFock F Unit c_b (z • w) := by
    ext r; simp [w, β, cmActionFock_apply]; ring
  dsimp only [fQ, fP]
  rw [hcm1, hcm2]
  change ((C.basis _ i / C.basis 0 i) ^ 2 * (C.basis _ i / C.basis 0 i) /
      (C.basis _ i / C.basis 0 i)) ^ 2 * _ = 1
  rw [hz1]
  have hWz_ne : W_tr idx _ (C.point (z • w)) ≠ 0 := fun h0 ↦ by simp [fP, h0] at hz2
  change (W_tr idx _ (C.point 0) / W_tr idx _ (C.point (z • w))) *
    (W_tr idx _ (C.point (z • w)) / W_tr idx _ (C.point 0)) = 1
  field_simp [hW0_ne, hWz_ne]

/-- **Automatic all-ray origin quadratic-coefficient conjugation on conjugate `SignedCharts` from
ONE trace-one Picard square frame `W_tr` (ZERO `A × A`, ZERO `h_deg1`, ZERO `MvPowerSeries`!):**
Directly discharges
`σ (PowerSeries.coeff 2 (taylorAtZero (fun z ↦ C₁.basis (z • (s₀ * v)) i / C₁.basis 0 i))) = PowerSeries.coeff 2 (taylorAtZero (fun z ↦ C₂.basis (z • (t * v')) i / C₂.basis 0 i))`
for EVERY `σ`-conjugate direction `(v, v')` (in particular every `ℕ`-valued ray `n`, `n ∘ e⁻¹`)
from `W_tr` conjugating along ONLY the basis & pair rays `Pi.single p 1` and
`Pi.single p 1 + Pi.single q 1`! -/
theorem SignedCharts.coeff_two_basis_map_eq_of_traceOneSquare_frame
    (σ : ℂ ≃+* ℂ)
    [WeilData (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding)]
    (C₁ : SignedCharts ι M E)
    (C₂ : SignedCharts (σ.toRingHom.comp ι) M
      (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding))
    (b : 𝓞 E) (hb_tr : b + star b = 1)
    (hb_ne : ∀ i j : InfinitePlace E, Φ i (b : E) + Φ j (b : E) ≠ 1)
    {b_map c_map : M.X ⟶ M.X}
    (hb_pt₁ : ∀ z, C₁.point z ≫ b_map = C₁.point (cmActionFock E Unit b z))
    (hc_pt₁ : ∀ z, C₁.point z ≫ c_map = C₁.point (z + cmActionFock E Unit b z))
    (hb_pt₂ : ∀ z, C₂.point z ≫ b_map =
      C₂.point (cmActionFock (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding) Unit
        ⟨(b : E), b.2⟩ z))
    (hc_pt₂ : ∀ z, C₂.point z ≫ c_map =
      C₂.point (z + cmActionFock (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding) Unit
        ⟨(b : E), b.2⟩ z))
    {W_tr : ((Fin 4 → M.chart) × (Fin 2 → M.chart)) × (Fin 2 → M.chart) → PointFn M.X}
    (hW : (M.traceOneSquareBundle b_map c_map).IsFrame W_tr)
    {i : M.chart}
    (hi₁ : LandsIn (C₁.point 0) (M.line.opens i))
    (hi₂ : LandsIn (C₂.point 0) (M.line.opens i))
    (s₀ : InfinitePlace E → ℂ)
    (t : InfinitePlace (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding) → ℂ)
    (hW_single :
      let E' := WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding
      let eU : InfinitePlace E × Unit ≃ InfinitePlace E' × Unit :=
        Equiv.prodCongr (placeEquivOfRingEquiv E σ) (Equiv.refl Unit)
      ∀ p : InfinitePlace E × Unit,
        (New.taylorAtZero fun z : ℂ ↦
          W_tr ((fun _ ↦ i, fun _ ↦ i), fun _ ↦ i) _ (C₁.point (z • ((fun r ↦ s₀ r.1) * Pi.single p 1))) /
            W_tr ((fun _ ↦ i, fun _ ↦ i), fun _ ↦ i) _ (C₁.point 0)).map (σ : ℂ →+* ℂ) =
        New.taylorAtZero fun z : ℂ ↦
          W_tr ((fun _ ↦ i, fun _ ↦ i), fun _ ↦ i) _ (C₂.point (z • ((fun r ↦ t r.1) * Pi.single (eU p) 1))) /
            W_tr ((fun _ ↦ i, fun _ ↦ i), fun _ ↦ i) _ (C₂.point 0))
    (hW_pair :
      let E' := WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding
      let eU : InfinitePlace E × Unit ≃ InfinitePlace E' × Unit :=
        Equiv.prodCongr (placeEquivOfRingEquiv E σ) (Equiv.refl Unit)
      ∀ p q : InfinitePlace E × Unit,
        (New.taylorAtZero fun z : ℂ ↦
          W_tr ((fun _ ↦ i, fun _ ↦ i), fun _ ↦ i) _
              (C₁.point (z • ((fun r ↦ s₀ r.1) * (Pi.single p 1 + Pi.single q 1)))) /
            W_tr ((fun _ ↦ i, fun _ ↦ i), fun _ ↦ i) _ (C₁.point 0)).map (σ : ℂ →+* ℂ) =
        New.taylorAtZero fun z : ℂ ↦
          W_tr ((fun _ ↦ i, fun _ ↦ i), fun _ ↦ i) _
              (C₂.point (z • ((fun r ↦ t r.1) * (Pi.single (eU p) 1 + Pi.single (eU q) 1)))) /
            W_tr ((fun _ ↦ i, fun _ ↦ i), fun _ ↦ i) _ (C₂.point 0))
    (v : InfinitePlace E × Unit → ℂ)
    (v' : InfinitePlace (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding) × Unit → ℂ)
    (hv : ∀ p, σ (v p) = v' (Prod.map (placeEquivOfRingEquiv E σ) id p)) :
    σ (PowerSeries.coeff 2 (New.taylorAtZero fun z : ℂ ↦
        C₁.basis (z • ((fun p ↦ s₀ p.1) * v)) i / C₁.basis 0 i)) =
      PowerSeries.coeff 2 (New.taylorAtZero fun z : ℂ ↦
        C₂.basis (z • ((fun q ↦ t q.1) * v')) i / C₂.basis 0 i) := by
  let E' := WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding
  let e : InfinitePlace E ≃ InfinitePlace E' := placeEquivOfRingEquiv E σ
  let eU : InfinitePlace E × Unit ≃ InfinitePlace E' × Unit := Equiv.prodCongr e (Equiv.refl Unit)
  let b' : 𝓞 E' := ⟨(b : E), b.2⟩
  have hb'_tr : b' + star b' = 1 := Subtype.ext (by
    change (b : E) + star (b : E) = 1
    exact congrArg Subtype.val hb_tr)
  let g₁ (z : InfinitePlace E × Unit → ℂ) : ℂ := C₁.basis z i / C₁.basis 0 i
  let g₂ (z : InfinitePlace E' × Unit → ℂ) : ℂ := C₂.basis z i / C₂.basis 0 i
  have hg₁_an : AnalyticAt ℂ g₁ 0 := (C₁.analytic 0 i hi₁).div_const
  have hg₂_an : AnalyticAt ℂ g₂ 0 := (C₂.analytic 0 i hi₂).div_const
  have hg₁0 : g₁ 0 = 1 := div_self (C₁.nonzero 0 i hi₁)
  have hg₂0 : g₂ 0 = 1 := div_self (C₂.nonzero 0 i hi₂)
  let β₁ : InfinitePlace E × Unit → ℂ := fun p ↦ Φ p.1 (b : E)
  let β₂ : InfinitePlace E' × Unit → ℂ := fun q ↦ Φ q.1 (b' : E')
  have hβ_eq (p : InfinitePlace E × Unit) : σ (β₁ p) = β₂ (eU p) :=
    CMType.conjBy_Phi σ p.1 (b : E)
  have hβ_ne (p q : InfinitePlace E × Unit) : β₁ p + β₁ q ≠ 1 := hb_ne p.1 q.1
  have hnorm₁ := C₁.traceOneSquare_normalized_eq b hb_tr hb_pt₁ hc_pt₁ hW hi₁
  have hnorm₂ := C₂.traceOneSquare_normalized_eq b' hb'_tr hb_pt₂ hc_pt₂ hW hi₂
  -- Helper: on any ray `(w, w')`, if the normalized `W_tr` Taylor series conjugates, then the
  -- reciprocal `g`-ratio Taylor series conjugates at every degree `k`.
  have h_recip (w : InfinitePlace E × Unit → ℂ) (w' : InfinitePlace E' × Unit → ℂ)
      (hW_ray :
        (New.taylorAtZero fun z : ℂ ↦
          W_tr ((fun _ ↦ i, fun _ ↦ i), fun _ ↦ i) _ (C₁.point (z • ((fun r ↦ s₀ r.1) * w))) /
            W_tr ((fun _ ↦ i, fun _ ↦ i), fun _ ↦ i) _ (C₁.point 0)).map (σ : ℂ →+* ℂ) =
        New.taylorAtZero fun z : ℂ ↦
          W_tr ((fun _ ↦ i, fun _ ↦ i), fun _ ↦ i) _ (C₂.point (z • ((fun r ↦ t r.1) * w'))) /
            W_tr ((fun _ ↦ i, fun _ ↦ i), fun _ ↦ i) _ (C₂.point 0)) (k : ℕ) :
      σ (PowerSeries.coeff k (New.taylorAtZero fun z : ℂ ↦
          (g₁ (z • ((fun r ↦ s₀ r.1) * w)) ^ 2 * g₁ (z • ((fun r ↦ s₀ r.1) * (β₁ * w))) /
            g₁ (z • ((fun r ↦ s₀ r.1) * ((fun r ↦ 1 + β₁ r) * w)))) ^ 2)) =
      PowerSeries.coeff k (New.taylorAtZero fun z : ℂ ↦
          (g₂ (z • ((fun r ↦ t r.1) * w')) ^ 2 * g₂ (z • ((fun r ↦ t r.1) * (β₂ * w'))) /
            g₂ (z • ((fun r ↦ t r.1) * ((fun r ↦ 1 + β₂ r) * w')))) ^ 2) := by
    let P := New.taylorAtZero fun z : ℂ ↦
      W_tr ((fun _ ↦ i, fun _ ↦ i), fun _ ↦ i) _ (C₁.point (z • ((fun r ↦ s₀ r.1) * w))) /
        W_tr ((fun _ ↦ i, fun _ ↦ i), fun _ ↦ i) _ (C₁.point 0)
    let P' := New.taylorAtZero fun z : ℂ ↦
      W_tr ((fun _ ↦ i, fun _ ↦ i), fun _ ↦ i) _ (C₂.point (z • ((fun r ↦ t r.1) * w'))) /
        W_tr ((fun _ ↦ i, fun _ ↦ i), fun _ ↦ i) _ (C₂.point 0)
    let Q := New.taylorAtZero fun z : ℂ ↦
      (g₁ (z • ((fun r ↦ s₀ r.1) * w)) ^ 2 * g₁ (z • ((fun r ↦ s₀ r.1) * (β₁ * w))) /
        g₁ (z • ((fun r ↦ s₀ r.1) * ((fun r ↦ 1 + β₁ r) * w)))) ^ 2
    let Q' := New.taylorAtZero fun z : ℂ ↦
      (g₂ (z • ((fun r ↦ t r.1) * w')) ^ 2 * g₂ (z • ((fun r ↦ t r.1) * (β₂ * w'))) /
        g₂ (z • ((fun r ↦ t r.1) * ((fun r ↦ 1 + β₂ r) * w')))) ^ 2
    have hijk₁ := traceOneSquare_lands C₁ b hb_pt₁ hc_pt₁ hi₁ (by simpa only [map_zero] using hi₁)
      (by simpa only [map_zero, add_zero] using hi₁)
    have hijk₂ := traceOneSquare_lands C₂ b' hb_pt₂ hc_pt₂ hi₂ (by simpa only [map_zero] using hi₂)
      (by simpa only [map_zero, add_zero] using hi₂)
    have hW₂0_ne : W_tr ((fun _ ↦ i, fun _ ↦ i), fun _ ↦ i) _ (C₂.point 0) ≠ 0 :=
      (hW.2 _ _ _ hijk₂).ne_zero
    have hP'0 : PowerSeries.constantCoeff P' = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff]
      dsimp only [P']
      rw [New.coeff_taylorAtZero]
      simp only [zero_smul, Nat.factorial_zero, Nat.cast_one, div_one, iteratedDeriv_zero]
      exact div_self hW₂0_ne
    have hQP : Q * P = 1 :=
      traceOneSquare_taylor_mul_eq_one' hW C₁ b hb_pt₁ hc_pt₁ hi₁ hnorm₁ s₀ w
    have hQ'P' : Q' * P' = 1 :=
      traceOneSquare_taylor_mul_eq_one' hW C₂ b' hb_pt₂ hc_pt₂ hi₂ hnorm₂ t w'
    exact coeff_inv_powerSeries_map_eq σ hP'0 hQP hQ'P' hW_ray k
  exact ERH.PhysicalTransport.coeff_two_taylorAtZero_map_eq_of_traceOneRatioPow_alongBasis
    σ eU 2 (by decide) hg₁_an hg₂_an hg₁0 hg₂0 (fun p ↦ s₀ p.1) (fun q ↦ t q.1)
    hβ_eq hβ_ne
    (fun p ↦ h_recip (Pi.single p 1) (Pi.single (eU p) 1) (hW_single p) 1)
    (fun p ↦ h_recip (Pi.single p 1) (Pi.single (eU p) 1) (hW_single p) 2)
    (fun p q ↦ h_recip (Pi.single p 1 + Pi.single q 1) (Pi.single (eU p) 1 + Pi.single (eU q) 1)
      (hW_pair p q) 2)
    v v' hv

/-- **End-to-end automatic quadratic-coefficient conjugation from `HasTraceOnePicardLaw` alone
(ZERO `W_tr`, ZERO `A × A`, ZERO `h_deg1`, ZERO `MvPowerSeries`!):**
Combines `exists_traceOneSquare_frame_of_hasTraceOnePicardLaw` (descending `HasTraceOnePicardLaw`
from `HasMarkedThetaPowers` to `Spec (𝓞 K)` via `CubeDedekindUniqueness`),
`ERH.PhysicalTransport.phi_star_traceOne_add_ne_one`, and
`SignedCharts.coeff_two_basis_map_eq_of_traceOneSquare_frame`.
Needs ONLY that regular functions near `0` conjugate along the standard basis & pair rays
`Pi.single p 1` and `Pi.single p 1 + Pi.single q 1` (immediately supplied by `CMTangentMarking`
/ conjugate `IsTaylorArc`s!). -/
theorem SignedCharts.coeff_two_basis_map_eq_of_hasTraceOnePicardLaw
    [NumberField K] (σ : ℂ ≃+* ℂ)
    [WeilData (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding)]
    [ModuleObj (𝓞 E) M.group]
    (u : Uniformisation ((Over.pullback (complexBase ι)).obj M.group) (InfinitePlace E × Unit → ℂ))
    (heq_u : ∀ z,
      let base := New.Variety.isGroupBaseChange_counit (O := 𝓞 E) (complexBase ι) (A := M.group)
      let t := (Over.mapPullbackAdj (complexBase ι)).counit.app M.group
      u.expMap (cmActionFock E Unit (traceOneStarInt E) z) =
        u.expMap z ≫ base.pointEquiv.symm (t ≫ (traceOneStarInt E • 𝟙 M.group)))
    (h_law : HasTraceOnePicardLaw (E := E)
      (M.line.pull ((Over.mapPullbackAdj (complexBase ι)).counit.app M.group).left)
      (atGeneric (O := ℂ) u.expMap))
    (C₁ : SignedCharts ι M E)
    (C₂ : SignedCharts (σ.toRingHom.comp ι) M
      (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding))
    (hb_pt₁ : ∀ z, C₁.point z ≫ (traceOneStarInt E • 𝟙 M.group).left =
      C₁.point (cmActionFock E Unit (traceOneStarInt E) z))
    (hc_pt₁ : ∀ z, C₁.point z ≫ ((1 + traceOneStarInt E) • 𝟙 M.group).left =
      C₁.point (z + cmActionFock E Unit (traceOneStarInt E) z))
    (hb_pt₂ : ∀ z, C₂.point z ≫ (traceOneStarInt E • 𝟙 M.group).left =
      C₂.point (cmActionFock (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding) Unit
        ⟨(traceOneStarInt E : E), (traceOneStarInt E).2⟩ z))
    (hc_pt₂ : ∀ z, C₂.point z ≫ ((1 + traceOneStarInt E) • 𝟙 M.group).left =
      C₂.point (z + cmActionFock (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding) Unit
        ⟨(traceOneStarInt E : E), (traceOneStarInt E).2⟩ z))
    {i : M.chart}
    (hi₁ : LandsIn (C₁.point 0) (M.line.opens i))
    (hi₂ : LandsIn (C₂.point 0) (M.line.opens i))
    (s₀ : InfinitePlace E → ℂ)
    (t : InfinitePlace (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding) → ℂ)
    (h_arc_single :
      let E' := WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding
      let eU : InfinitePlace E × Unit ≃ InfinitePlace E' × Unit :=
        Equiv.prodCongr (placeEquivOfRingEquiv E σ) (Equiv.refl Unit)
      ∀ (p : InfinitePlace E × Unit) {U : M.X.Opens} (g : PointFn M.X),
        g.IsRegularOn U → LandsIn (C₁.point 0) U → LandsIn (C₂.point 0) U →
        (New.taylorAtZero fun z : ℂ ↦
          g _ (C₁.point (z • ((fun r ↦ s₀ r.1) * Pi.single p 1)))).map (σ : ℂ →+* ℂ) =
        New.taylorAtZero fun z : ℂ ↦
          g _ (C₂.point (z • ((fun r ↦ t r.1) * Pi.single (eU p) 1))))
    (h_arc_pair :
      let E' := WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding
      let eU : InfinitePlace E × Unit ≃ InfinitePlace E' × Unit :=
        Equiv.prodCongr (placeEquivOfRingEquiv E σ) (Equiv.refl Unit)
      ∀ (p q : InfinitePlace E × Unit) {U : M.X.Opens} (g : PointFn M.X),
        g.IsRegularOn U → LandsIn (C₁.point 0) U → LandsIn (C₂.point 0) U →
        (New.taylorAtZero fun z : ℂ ↦
          g _ (C₁.point (z • ((fun r ↦ s₀ r.1) * (Pi.single p 1 + Pi.single q 1))))).map (σ : ℂ →+* ℂ) =
        New.taylorAtZero fun z : ℂ ↦
          g _ (C₂.point (z • ((fun r ↦ t r.1) * (Pi.single (eU p) 1 + Pi.single (eU q) 1)))))
    (v : InfinitePlace E × Unit → ℂ)
    (v' : InfinitePlace (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding) × Unit → ℂ)
    (hv : ∀ p, σ (v p) = v' (Prod.map (placeEquivOfRingEquiv E σ) id p)) :
    σ (PowerSeries.coeff 2 (New.taylorAtZero fun z : ℂ ↦
        C₁.basis (z • ((fun p ↦ s₀ p.1) * v)) i / C₁.basis 0 i)) =
      PowerSeries.coeff 2 (New.taylorAtZero fun z : ℂ ↦
        C₂.basis (z • ((fun q ↦ t q.1) * v')) i / C₂.basis 0 i) := by
  let E' := WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding
  let eU : InfinitePlace E × Unit ≃ InfinitePlace E' × Unit :=
    Equiv.prodCongr (placeEquivOfRingEquiv E σ) (Equiv.refl Unit)
  obtain ⟨W_tr, hW⟩ := exists_traceOneSquare_frame_of_hasTraceOnePicardLaw ι M u heq_u h_law
  have hb_tr : traceOneStarInt E + star (traceOneStarInt E) = 1 := by
    rw [star_traceOneStarInt]; ring
  have hb_ne (j₁ j₂ : InfinitePlace E) :
      Φ j₁ (traceOneStarInt E : E) + Φ j₂ (traceOneStarInt E : E) ≠ 1 :=
    ERH.PhysicalTransport.phi_star_traceOne_add_ne_one j₁ j₂
  let idx : ((Fin 4 → M.chart) × (Fin 2 → M.chart)) × (Fin 2 → M.chart) :=
    ((fun _ ↦ i, fun _ ↦ i), fun _ ↦ i)
  have hijk₁ : LandsIn (C₁.point 0)
      ((M.traceOneSquareBundle (traceOneStarInt E • 𝟙 M.group).left
        ((1 + traceOneStarInt E) • 𝟙 M.group).left).opens idx) :=
    traceOneSquare_lands C₁ (traceOneStarInt E) hb_pt₁ hc_pt₁ hi₁
      (by simpa only [map_zero] using hi₁) (by simpa only [map_zero, add_zero] using hi₁)
  have hijk₂ : LandsIn (C₂.point 0)
      ((M.traceOneSquareBundle (traceOneStarInt E • 𝟙 M.group).left
        ((1 + traceOneStarInt E) • 𝟙 M.group).left).opens idx) :=
    traceOneSquare_lands C₂ ⟨(traceOneStarInt E : E), (traceOneStarInt E).2⟩ hb_pt₂ hc_pt₂ hi₂
      (by simpa only [map_zero] using hi₂) (by simpa only [map_zero, add_zero] using hi₂)
  have h_div_map (w : InfinitePlace E × Unit → ℂ) (w' : InfinitePlace E' × Unit → ℂ)
      (h_ray :
        (New.taylorAtZero fun z : ℂ ↦ W_tr idx _ (C₁.point (z • ((fun r ↦ s₀ r.1) * w)))).map
            (σ : ℂ →+* ℂ) =
        New.taylorAtZero fun z : ℂ ↦ W_tr idx _ (C₂.point (z • ((fun r ↦ t r.1) * w')))) :
      (New.taylorAtZero fun z : ℂ ↦
        W_tr idx _ (C₁.point (z • ((fun r ↦ s₀ r.1) * w))) / W_tr idx _ (C₁.point 0)).map
          (σ : ℂ →+* ℂ) =
      New.taylorAtZero fun z : ℂ ↦
        W_tr idx _ (C₂.point (z • ((fun r ↦ t r.1) * w'))) / W_tr idx _ (C₂.point 0) := by
    have h0 : σ (W_tr idx _ (C₁.point 0)) = W_tr idx _ (C₂.point 0) := by
      have hc0 := congrArg (PowerSeries.coeff 0) h_ray
      rw [PowerSeries.coeff_map, New.coeff_taylorAtZero, New.coeff_taylorAtZero] at hc0
      simpa only [zero_smul, Nat.factorial_zero, Nat.cast_one, div_one, iteratedDeriv_zero,
        RingEquiv.coe_toRingHom] using hc0
    ext n
    rw [PowerSeries.coeff_map, New.coeff_taylorAtZero, New.coeff_taylorAtZero]
    have h_it (φ : ℂ → ℂ) (c : ℂ) :
        iteratedDeriv n (fun z : ℂ ↦ φ z / c) 0 = iteratedDeriv n φ 0 / c := by
      have h_eq : (fun z : ℂ ↦ φ z / c) = c⁻¹ • φ := funext fun z ↦ by simp [div_eq_inv_mul]
      rw [h_eq, iteratedDeriv_const_smul_field, smul_eq_mul, inv_mul_eq_div]
    rw [h_it, h_it]
    have hcn := congrArg (PowerSeries.coeff n) h_ray
    rw [PowerSeries.coeff_map, New.coeff_taylorAtZero, New.coeff_taylorAtZero] at hcn
    simp only [RingEquiv.coe_toRingHom] at hcn ⊢
    rw [map_div₀, map_div₀, map_natCast, h0]
    have hfac : ((n.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
    rw [map_div₀, map_natCast] at hcn
    have hnum : σ (iteratedDeriv n (fun z : ℂ ↦ W_tr idx _ (C₁.point (z • ((fun r ↦ s₀ r.1) * w)))) 0) =
        iteratedDeriv n (fun z : ℂ ↦ W_tr idx _ (C₂.point (z • ((fun r ↦ t r.1) * w')))) 0 :=
      (div_left_inj₀ hfac).1 hcn
    rw [hnum]
  exact C₁.coeff_two_basis_map_eq_of_traceOneSquare_frame σ C₂ (traceOneStarInt E) hb_tr hb_ne
    hb_pt₁ hc_pt₁ hb_pt₂ hc_pt₂ hW hi₁ hi₂ s₀ t
    (fun p ↦ h_div_map _ _ (h_arc_single p (W_tr idx) (hW.1.1 idx) hijk₁ hijk₂))
    (fun p q ↦ h_div_map _ _ (h_arc_pair p q (W_tr idx) (hW.1.1 idx) hijk₁ hijk₂))
    v v' hv

/-- **`MvPowerSeries` bridge for the 1-variable trace-one Picard square bundle on `SignedCharts`:**
Turns `SignedCharts` + `ReadsMarkedGerms` + `W_tr` directly into the `MvPowerSeries` identity
`(traceOneRatioPow 2 f β).val * ((constantCoeff (W_tr x₀))⁻¹ • W_tr x₀) = 1`. -/
theorem SignedCharts.traceOneRatioPow_two_series_eq
    (C : SignedCharts ι M E)
    (b : 𝓞 E) (hb_tr : b + star b = 1)
    {b_map c_map : M.X ⟶ M.X}
    (hb_pt : ∀ z, C.point z ≫ b_map = C.point (cmActionFock E Unit b z))
    (hc_pt : ∀ z, C.point z ≫ c_map = C.point (z + cmActionFock E Unit b z))
    {W_tr : ((Fin 4 → M.chart) × (Fin 2 → M.chart)) × (Fin 2 → M.chart) → PointFn M.X}
    (hW : (M.traceOneSquareBundle b_map c_map).IsFrame W_tr)
    {i : M.chart} (hi0 : LandsIn (C.point 0) (M.line.opens i))
    (a : InfinitePlace E → ℂ)
    (f : (MvPowerSeries (InfinitePlace E × Unit) ℂ)ˣ)
    (hf : ∀ v, New.MarkedFrame.alongLine v f.val =
      New.taylorAtZero (fun z : ℂ ↦ C.basis (z • ((fun p ↦ a p.1) * v)) i / C.basis 0 i))
    (x₀ : Spec (CommRingCat.of (MvPowerSeries (InfinitePlace E × Unit) ℂ)) ⟶ M.X)
    (hx₀ : LandsIn x₀ ((M.traceOneSquareBundle b_map c_map).opens
      ((fun _ ↦ i, fun _ ↦ i), fun _ ↦ i)))
    (hread : New.MarkedFrame.ReadsMarkedGerms C.point (fun p ↦ a p.1) x₀) :
    let idx : ((Fin 4 → M.chart) × (Fin 2 → M.chart)) × (Fin 2 → M.chart) :=
      ((fun _ ↦ i, fun _ ↦ i), fun _ ↦ i)
    let β : InfinitePlace E × Unit → ℂ := fun p ↦ Φ p.1 (b : E)
    (ERH.PhysicalTransport.traceOneRatioPow 2 f β).val *
        ((MvPowerSeries.constantCoeff (W_tr idx _ x₀))⁻¹ • W_tr idx _ x₀) = 1 := by
  let idx : ((Fin 4 → M.chart) × (Fin 2 → M.chart)) × (Fin 2 → M.chart) :=
    ((fun _ ↦ i, fun _ ↦ i), fun _ ↦ i)
  let β : InfinitePlace E × Unit → ℂ := fun p ↦ Φ p.1 (b : E)
  have hijk0 := traceOneSquare_lands C b hb_pt hc_pt hi0 (by simpa only [map_zero] using hi0)
    (by simpa only [map_zero, add_zero] using hi0)
  have hW0_ne : W_tr idx _ (C.point 0) ≠ 0 := (hW.2 idx _ (C.point 0) hijk0).ne_zero
  have hnorm := C.traceOneSquare_normalized_eq b hb_tr hb_pt hc_pt hW hi0
  have hcc_W : MvPowerSeries.constantCoeff (W_tr idx _ x₀) = W_tr idx _ (C.point 0) := by
    have h0 := congrArg (PowerSeries.coeff 0) (hread (W_tr idx) (hW.1.1 idx) hijk0 hx₀ 0)
    rw [New.coeff_taylorAtZero] at h0
    simp only [Nat.factorial_zero, Nat.cast_one, div_one, iteratedDeriv_zero, mul_zero,
      smul_zero] at h0
    have hcc : PowerSeries.coeff 0 (New.MarkedFrame.alongLine 0 (W_tr idx _ x₀)) =
        MvPowerSeries.constantCoeff (W_tr idx _ x₀) := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff]
      change MvPowerSeries.constantCoeff
        ((MvPowerSeries.rename fun _ : InfinitePlace E × Unit ↦ ())
          ((MvPowerSeries.rescale 0) (W_tr idx _ x₀))) = _
      rw [MvPowerSeries.constantCoeff_rename, ← MvPowerSeries.coeff_zero_eq_constantCoeff,
        MvPowerSeries.coeff_rescale]
      simp [MvPowerSeries.coeff_zero_eq_constantCoeff]
    exact hcc.symm.trans h0
  -- Check equality along every 1-variable line `v`.
  apply New.mvPowerSeries_eq_of_forall_line
  intro v
  have h_al_resc (d : InfinitePlace E × Unit → ℂ) (H : MvPowerSeries (InfinitePlace E × Unit) ℂ) :
      New.MarkedFrame.alongLine v (MvPowerSeries.rescale d H) =
        New.MarkedFrame.alongLine (d * v) H := by
    change MvPowerSeries.rename (fun _ ↦ ()) (MvPowerSeries.rescale v (MvPowerSeries.rescale d H)) = _
    refine congrArg (MvPowerSeries.rename fun _ ↦ ()) ?_
    ext α
    simp only [MvPowerSeries.coeff_rescale, Finsupp.prod]
    rw [← mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [Pi.mul_apply, mul_pow, mul_comm]
  have h_al_C (c : ℂ) : New.MarkedFrame.alongLine v (MvPowerSeries.C c) = PowerSeries.C c := by
    rw [New.MarkedFrame.alongLine_eq_subst, MvPowerSeries.subst_C]; rfl
  let A := New.MarkedFrame.alongLine v f.val
  let B := New.MarkedFrame.alongLine (β * v) f.val
  let D := New.MarkedFrame.alongLine ((fun r ↦ 1 + β r) * v) f.val
  let P := New.MarkedFrame.alongLine v ((MvPowerSeries.constantCoeff (W_tr idx _ x₀))⁻¹ • W_tr idx _ x₀)
  let Q := New.MarkedFrame.alongLine v (ERH.PhysicalTransport.traceOneRatioPow 2 f β).val
  have hQ_eq : Q * D ^ 2 = (A ^ 2 * B) ^ 2 := by
    have h_u : (ERH.PhysicalTransport.traceOneRatioPow 2 f β).val *
        (MvPowerSeries.rescale (fun r ↦ 1 + β r) f.val) ^ 2 =
        (f.val ^ 2 * MvPowerSeries.rescale β f.val) ^ 2 := by
      change ((ERH.PhysicalTransport.traceOneRatioPow 2 f β) *
        (Units.map (MvPowerSeries.rescale (fun r ↦ 1 + β r)).toMonoidHom f) ^ 2).val = _
      rw [ERH.PhysicalTransport.traceOneRatioPow, ← mul_pow, div_mul_cancel]
      rfl
    have h_al := congrArg (New.MarkedFrame.alongLine v) h_u
    simpa only [Q, A, B, D, map_mul, map_pow, h_al_resc] using h_al
  have hD_u : IsUnit (D ^ 2) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, map_pow, ← PowerSeries.coeff_zero_eq_constantCoeff]
    have hd0 : PowerSeries.coeff 0 D = 1 := by
      dsimp only [D]; rw [hf, New.coeff_taylorAtZero]
      simp [div_self (C.nonzero 0 i hi0)]
    rw [hd0, one_pow]
    exact isUnit_one
  change New.MarkedFrame.alongLine v
      ((ERH.PhysicalTransport.traceOneRatioPow 2 f β).val *
        ((MvPowerSeries.constantCoeff (W_tr idx _ x₀))⁻¹ • W_tr idx _ x₀)) =
    New.MarkedFrame.alongLine v 1
  rw [map_mul, map_one]
  change Q * P = 1
  refine hD_u.mul_right_cancel ?_
  rw [one_mul, mul_right_comm, hQ_eq]
  -- Now compare `(A ^ 2 * B) ^ 2 * P` with `D ^ 2` via `taylorAtZero_eq_of_germ`.
  have hP_eq : P = New.taylorAtZero (fun z : ℂ ↦
      W_tr idx _ (C.point (z • ((fun p ↦ a p.1) * v))) / W_tr idx _ (C.point 0)) := by
    dsimp only [P]
    rw [MvPowerSeries.smul_eq_C_mul, map_mul, h_al_C, hcc_W, hread (W_tr idx) (hW.1.1 idx) hijk0 hx₀ v]
    ext n
    rw [PowerSeries.coeff_C_mul, New.coeff_taylorAtZero, New.coeff_taylorAtZero]
    have h_it : iteratedDeriv n (fun z : ℂ ↦ W_tr idx _ (C.point (z • ((fun p ↦ a p.1) * v))) /
        W_tr idx _ (C.point 0)) 0 =
        (W_tr idx _ (C.point 0))⁻¹ *
          iteratedDeriv n (fun z : ℂ ↦ W_tr idx _ (C.point (z • ((fun p ↦ a p.1) * v)))) 0 := by
      have h_fn : (fun z : ℂ ↦ W_tr idx _ (C.point (z • ((fun p ↦ a p.1) * v))) /
          W_tr idx _ (C.point 0)) =
          (W_tr idx _ (C.point 0))⁻¹ • (fun z : ℂ ↦ W_tr idx _ (C.point (z • ((fun p ↦ a p.1) * v)))) :=
        funext fun z ↦ by simp [div_eq_inv_mul]
      rw [h_fn, iteratedDeriv_const_smul_field, smul_eq_mul]
    rw [h_it, mul_div_assoc]
  let g (z : InfinitePlace E × Unit → ℂ) := C.basis z i / C.basis 0 i
  have hg_an : AnalyticAt ℂ g 0 := (C.analytic 0 i hi0).div_const
  let φA (z : ℂ) := g (z • ((fun p ↦ a p.1) * v))
  let φB (z : ℂ) := g (z • ((fun p ↦ a p.1) * (β * v)))
  let φD (z : ℂ) := g (z • ((fun p ↦ a p.1) * ((fun r ↦ 1 + β r) * v)))
  let φP (z : ℂ) := W_tr idx _ (C.point (z • ((fun p ↦ a p.1) * v))) / W_tr idx _ (C.point 0)
  have hφA : AnalyticAt ℂ φA 0 := hg_an.comp_of_eq (analyticAt_id.smul analyticAt_const) (by simp)
  have hφB : AnalyticAt ℂ φB 0 := hg_an.comp_of_eq (analyticAt_id.smul analyticAt_const) (by simp)
  have hφD : AnalyticAt ℂ φD 0 := hg_an.comp_of_eq (analyticAt_id.smul analyticAt_const) (by simp)
  have hφP : AnalyticAt ℂ φP 0 :=
    ((C.holomorphic 0 (hW.1.1 idx) hijk0).2.comp_of_eq
      (analyticAt_id.smul analyticAt_const) (by simp)).div_const
  have h_sq_tay {φ : ℂ → ℂ} (hφ : AnalyticAt ℂ φ 0) :
      New.taylorAtZero φ ^ 2 = New.taylorAtZero (fun z ↦ φ z ^ 2) := by
    rw [sq, ← New.taylorAtZero_mul hφ hφ]; congr 1; ext z; ring
  have hL : (A ^ 2 * B) ^ 2 * P = New.taylorAtZero (fun z ↦ (φA z ^ 2 * φB z) ^ 2 * φP z) := by
    have hA' : A = New.taylorAtZero φA := hf v
    have hB' : B = New.taylorAtZero φB := hf (β * v)
    have hAB : (New.taylorAtZero fun z : ℂ ↦ φA z ^ 2) * New.taylorAtZero φB =
        New.taylorAtZero (fun z : ℂ ↦ φA z ^ 2 * φB z) :=
      (New.taylorAtZero_mul (hφA.pow 2) hφB).symm
    have hAB2 : New.taylorAtZero (fun z : ℂ ↦ φA z ^ 2 * φB z) ^ 2 =
        New.taylorAtZero (fun z : ℂ ↦ (φA z ^ 2 * φB z) ^ 2) :=
      h_sq_tay ((hφA.pow 2).mul hφB)
    rw [hA', hB', hP_eq, h_sq_tay hφA, hAB, hAB2]
    exact (New.taylorAtZero_mul (((hφA.pow 2).mul hφB).pow 2) hφP).symm
  have hR : D ^ 2 = New.taylorAtZero (fun z ↦ φD z ^ 2) := by
    have hD' : D = New.taylorAtZero φD := hf ((fun r ↦ 1 + β r) * v)
    rw [hD', h_sq_tay hφD]
  rw [hL, hR]
  apply New.MarkedFrame.taylorAtZero_eq_of_germ
  have hcont : ContinuousAt (fun z : ℂ ↦ z • ((fun p ↦ a p.1) * v)) 0 :=
    (analyticAt_id (𝕜 := ℂ).smul analyticAt_const).continuousAt
  have h_ev1 := hcont.eventually (by simpa only [zero_smul] using hnorm)
  have h_ev2 := hφP.continuousAt.eventually_ne
    (show φP 0 ≠ 0 by simp only [φP, zero_smul, div_self hW0_ne]; exact one_ne_zero)
  filter_upwards [h_ev1, h_ev2] with z hz1 hz2
  have hcm1 : z • ((fun p ↦ a p.1) * (β * v)) =
      cmActionFock E Unit b (z • ((fun p ↦ a p.1) * v)) := by
    ext p; simp [β, cmActionFock_apply]; ring
  have hcm2 : z • ((fun p ↦ a p.1) * ((fun r ↦ 1 + β r) * v)) =
      z • ((fun p ↦ a p.1) * v) + cmActionFock E Unit b (z • ((fun p ↦ a p.1) * v)) := by
    ext p; simp [β, cmActionFock_apply]; ring
  have hWz_ne : W_tr idx _ (C.point (z • ((fun p ↦ a p.1) * v))) ≠ 0 := by
    intro h0; simp [φP, h0] at hz2
  have hφD_ne : φD z ≠ 0 := by
    intro h0
    have h1 : ((C.basis (z • ((fun p ↦ a p.1) * v)) i / C.basis 0 i) ^ 2 *
        (C.basis (cmActionFock E Unit b (z • ((fun p ↦ a p.1) * v))) i / C.basis 0 i) /
        φD z) ^ 2 = W_tr idx _ (C.point 0) / W_tr idx _ (C.point (z • ((fun p ↦ a p.1) * v))) := by
      simpa only [φD, g, hcm2] using hz1
    rw [h0, div_zero, zero_pow (by decide)] at h1
    exact div_ne_zero hW0_ne hWz_ne h1.symm
  have hz1' : (φA z ^ 2 * φB z / φD z) ^ 2 = (φP z)⁻¹ := by
    simpa only [φA, φB, φD, φP, g, hcm1, hcm2, inv_div] using hz1
  rw [div_pow] at hz1'
  have hmul := congrArg (· * (φD z ^ 2 * φP z)) hz1'
  have hP_ne : φP z ≠ 0 := hz2
  have hD2_ne : φD z ^ 2 ≠ 0 := pow_ne_zero 2 hφD_ne
  field_simp [hP_ne, hD2_ne] at hmul ⊢
  linear_combination hmul

/-- **Conjugate `MvPowerSeries` trace-one ratio identity on conjugate `SignedCharts`:**
Directly produces `(traceOneRatioPow 2 f₁ β₁).val.map σ = (traceOneRatioPow 2 f₂ β₂).val.rename (Prod.map e.symm id)`
from conjugate origin formal points `(x₀₁, x₀₂)` on `M.X` itself (ZERO `A × A` product scheme!),
ready to feed `ERH.PhysicalTransport.isJetConjugateToPi_finVec_of_zeroOrder_and_cubicalTraceOne`. -/
theorem SignedCharts.traceOneRatioPow_two_map_eq_rename
    (σ : ℂ ≃+* ℂ)
    [WeilData (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding)]
    (C₁ : SignedCharts ι M E)
    (C₂ : SignedCharts (σ.toRingHom.comp ι) M
      (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding))
    (b : 𝓞 E) (hb_tr : b + star b = 1)
    {b_map c_map : M.X ⟶ M.X}
    (hb_pt₁ : ∀ z, C₁.point z ≫ b_map = C₁.point (cmActionFock E Unit b z))
    (hc_pt₁ : ∀ z, C₁.point z ≫ c_map = C₁.point (z + cmActionFock E Unit b z))
    (hb_pt₂ : ∀ z, C₂.point z ≫ b_map =
      C₂.point (cmActionFock (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding) Unit
        ⟨(b : E), b.2⟩ z))
    (hc_pt₂ : ∀ z, C₂.point z ≫ c_map =
      C₂.point (z + cmActionFock (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding) Unit
        ⟨(b : E), b.2⟩ z))
    {W_tr : ((Fin 4 → M.chart) × (Fin 2 → M.chart)) × (Fin 2 → M.chart) → PointFn M.X}
    (hW : (M.traceOneSquareBundle b_map c_map).IsFrame W_tr)
    {i : M.chart}
    (hi₁ : LandsIn (C₁.point 0) (M.line.opens i))
    (hi₂ : LandsIn (C₂.point 0) (M.line.opens i))
    (s₀ : InfinitePlace E → ℂ)
    (t : InfinitePlace (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding) → ℂ)
    (f₁ : (MvPowerSeries (InfinitePlace E × Unit) ℂ)ˣ)
    (hf₁ : ∀ v, New.MarkedFrame.alongLine v f₁.val =
      New.taylorAtZero (fun z : ℂ ↦ C₁.basis (z • ((fun p ↦ s₀ p.1) * v)) i / C₁.basis 0 i))
    (f₂ : (MvPowerSeries (InfinitePlace (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding) × Unit) ℂ)ˣ)
    (hf₂ : ∀ v, New.MarkedFrame.alongLine v f₂.val =
      New.taylorAtZero (fun z : ℂ ↦ C₂.basis (z • ((fun q ↦ t q.1) * v)) i / C₂.basis 0 i))
    (x₀₁ : Spec (CommRingCat.of (MvPowerSeries (InfinitePlace E × Unit) ℂ)) ⟶ M.X)
    (x₀₂ : Spec (CommRingCat.of
      (MvPowerSeries (InfinitePlace (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding) × Unit) ℂ)) ⟶ M.X)
    (hx₀₁ : LandsIn x₀₁ ((M.traceOneSquareBundle b_map c_map).opens ((fun _ ↦ i, fun _ ↦ i), fun _ ↦ i)))
    (hx₀₂ : LandsIn x₀₂ ((M.traceOneSquareBundle b_map c_map).opens ((fun _ ↦ i, fun _ ↦ i), fun _ ↦ i)))
    (hread₁ : New.MarkedFrame.ReadsMarkedGerms C₁.point (fun p ↦ s₀ p.1) x₀₁)
    (hread₂ : New.MarkedFrame.ReadsMarkedGerms C₂.point (fun q ↦ t q.1) x₀₂)
    (hconj :
      let e := placeEquivOfRingEquiv E σ
      specMap (MvPowerSeries.map (σ : ℂ →+* ℂ)) ≫ x₀₁ =
        specMap (MvPowerSeries.rename (R := ℂ) (Prod.map e.symm id)).toRingHom ≫ x₀₂) :
    let E' := WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding
    let e : InfinitePlace E ≃ InfinitePlace E' := placeEquivOfRingEquiv E σ
    (ERH.PhysicalTransport.traceOneRatioPow 2 f₁ (fun p ↦ Φ p.1 (b : E))).val.map (σ : ℂ →+* ℂ) =
      (ERH.PhysicalTransport.traceOneRatioPow 2 f₂ (fun q ↦ Φ q.1 ((b : E) : E'))).val.rename
        (Prod.map e.symm id) := by
  let E' := WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding
  let e : InfinitePlace E ≃ InfinitePlace E' := placeEquivOfRingEquiv E σ
  let b' : 𝓞 E' := ⟨(b : E), b.2⟩
  have hb'_tr : b' + star b' = 1 := Subtype.ext (by
    change (b : E) + star (b : E) = 1
    exact congrArg Subtype.val hb_tr)
  let idx : ((Fin 4 → M.chart) × (Fin 2 → M.chart)) × (Fin 2 → M.chart) :=
    ((fun _ ↦ i, fun _ ↦ i), fun _ ↦ i)
  have h1 := C₁.traceOneRatioPow_two_series_eq b hb_tr hb_pt₁ hc_pt₁ hW hi₁ s₀ f₁ hf₁ x₀₁ hx₀₁ hread₁
  have h2 := C₂.traceOneRatioPow_two_series_eq b' hb'_tr hb_pt₂ hc_pt₂ hW hi₂ t f₂ hf₂ x₀₂ hx₀₂ hread₂
  have hW_conj : (W_tr idx _ x₀₁).map (σ : ℂ →+* ℂ) = (W_tr idx _ x₀₂).rename (Prod.map e.symm id) := by
    have ha := hW.1.1 idx (CommRingCat.ofHom (MvPowerSeries.map (σ : ℂ →+* ℂ))) x₀₁ hx₀₁
    have hb := hW.1.1 idx
      (CommRingCat.ofHom (MvPowerSeries.rename (R := ℂ) (Prod.map e.symm id)).toRingHom) x₀₂ hx₀₂
    change W_tr idx _ (specMap (MvPowerSeries.map (σ : ℂ →+* ℂ)) ≫ x₀₁) =
      (W_tr idx _ x₀₁).map (σ : ℂ →+* ℂ) at ha
    change W_tr idx _ (specMap (MvPowerSeries.rename (R := ℂ) (Prod.map e.symm id)).toRingHom ≫ x₀₂) =
      (W_tr idx _ x₀₂).rename (Prod.map e.symm id) at hb
    rw [← ha, hconj]
    exact hb
  have hcc_eq : σ (MvPowerSeries.constantCoeff (W_tr idx _ x₀₁)) =
      MvPowerSeries.constantCoeff (W_tr idx _ x₀₂) := by
    have hc := congrArg MvPowerSeries.constantCoeff hW_conj
    simpa only [MvPowerSeries.constantCoeff_map, MvPowerSeries.constantCoeff_rename,
      RingEquiv.coe_toRingHom] using hc
  have hWnorm_conj :
      (((MvPowerSeries.constantCoeff (W_tr idx _ x₀₁))⁻¹ • W_tr idx _ x₀₁)).map (σ : ℂ →+* ℂ) =
      (((MvPowerSeries.constantCoeff (W_tr idx _ x₀₂))⁻¹ • W_tr idx _ x₀₂)).rename (Prod.map e.symm id) := by
    rw [MvPowerSeries.smul_eq_C_mul, MvPowerSeries.smul_eq_C_mul, map_mul, map_mul,
      MvPowerSeries.map_C, MvPowerSeries.rename_C, hW_conj]
    change MvPowerSeries.C (σ (MvPowerSeries.constantCoeff (W_tr idx _ x₀₁))⁻¹) * _ = _
    rw [map_inv₀, hcc_eq]
  have hW_u : IsUnit (((MvPowerSeries.constantCoeff (W_tr idx _ x₀₂))⁻¹ • W_tr idx _ x₀₂).rename
      (Prod.map e.symm id)) := by
    have hcc2 : MvPowerSeries.constantCoeff (W_tr idx _ x₀₂) ≠ 0 := by
      have hu := hW.2 idx _ x₀₂ hx₀₂
      exact ((MvPowerSeries.isUnit_iff_constantCoeff).1 hu).ne_zero
    rw [MvPowerSeries.isUnit_iff_constantCoeff, MvPowerSeries.constantCoeff_rename,
      MvPowerSeries.smul_eq_C_mul, map_mul, MvPowerSeries.constantCoeff_C, inv_mul_cancel₀ hcc2]
    exact isUnit_one
  refine hW_u.mul_right_cancel ?_
  have hL : (ERH.PhysicalTransport.traceOneRatioPow 2 f₁ (fun p ↦ Φ p.1 (b : E))).val.map (σ : ℂ →+* ℂ) *
      (((MvPowerSeries.constantCoeff (W_tr idx _ x₀₂))⁻¹ • W_tr idx _ x₀₂).rename (Prod.map e.symm id)) = 1 := by
    have hL0 := congrArg (MvPowerSeries.map (σ : ℂ →+* ℂ)) h1
    rw [map_mul, map_one, hWnorm_conj] at hL0
    exact hL0
  have hR : (ERH.PhysicalTransport.traceOneRatioPow 2 f₂ (fun q ↦ Φ q.1 ((b : E) : E'))).val.rename
        (Prod.map e.symm id) *
      (((MvPowerSeries.constantCoeff (W_tr idx _ x₀₂))⁻¹ • W_tr idx _ x₀₂).rename (Prod.map e.symm id)) = 1 := by
    have hR0 := congrArg (MvPowerSeries.rename (Prod.map e.symm id)) h2
    rw [map_mul, map_one] at hR0
    exact hR0
  exact hL.trans hR.symm

end AutomaticQuadraticConjugation

section UnconditionalTaylorSeriesAndFormalPoints

variable {K : Type} [Field K] {ι : K →+* ℂ}
  {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}
  {E : Type} [Field E] [CMType E] [WeilData E]

private lemma analyticAt_mul_scale {X : Type*} [Fintype X] (c : X → ℂ) :
    AnalyticAt ℂ (fun w : X → ℂ ↦ c * w) 0 := by
  let L : (X → ℂ) →L[ℂ] (X → ℂ) :=
    ContinuousLinearMap.pi fun p ↦ c p • ContinuousLinearMap.proj p
  have hL : (fun w : X → ℂ ↦ c * w) = L := funext fun w ↦ funext fun p ↦ by
    simp [L, Pi.mul_apply, smul_eq_mul]
  rw [hL]
  exact L.analyticAt 0

private lemma analyticAt_comp_add_const_pi {X : Type*} [Fintype X] (w₀ : X → ℂ)
    {f : (X → ℂ) → ℂ} (hf : AnalyticAt ℂ f w₀) :
    AnalyticAt ℂ (fun w : X → ℂ ↦ f (w + w₀)) 0 := by
  obtain ⟨p, r, hr⟩ := hf
  exact ⟨p, r, ⟨hr.r_le, hr.r_pos, fun hy ↦ by simpa only [zero_add, add_comm _ w₀] using hr.hasSum hy⟩⟩

/-- **Unconditional existence of the origin basis `MvPowerSeries` `B` on ANY `SignedCharts`:**
discharges `B₁, B₂, hB₁, hB₂` from `C.analytic 0 j hj` via `New.MarkedFrame.exists_lineTaylor`. -/
theorem SignedCharts.exists_basis_mvPowerSeries
    (C : SignedCharts ι M E) {j : M.chart} (hj : LandsIn (C.point 0) (M.line.opens j))
    (a : InfinitePlace E → ℂ) :
    ∃ B : MvPowerSeries (InfinitePlace E × Unit) ℂ,
      ∀ v : InfinitePlace E × Unit → ℂ,
        New.MarkedFrame.alongLine v B =
          New.taylorAtZero (fun c : ℂ ↦ C.basis (c • ((fun p ↦ a p.1) * v)) j) := by
  have han : AnalyticAt ℂ (fun w : InfinitePlace E × Unit → ℂ ↦
      C.basis ((fun p ↦ a p.1) * w) j) 0 :=
    (C.analytic 0 j hj).comp_of_eq
      (analyticAt_mul_scale (fun p : InfinitePlace E × Unit ↦ a p.1)) (mul_zero _)
  obtain ⟨B, hB⟩ := New.MarkedFrame.exists_lineTaylor han
  refine ⟨B, fun v ↦ (hB v).trans (congrArg New.taylorAtZero (funext fun c ↦ ?_))⟩
  exact congrArg (fun u ↦ C.basis u j) (funext fun p ↦ by
    simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]; ring)

/-- **Unconditional existence of the shifted basis `MvPowerSeries` `G` at ANY rational translate
`γ : Unit → E` on ANY `SignedCharts`:**
discharges `G₁, G₂, hG₁, hG₂` via `New.MarkedFrame.exists_lineTaylor`. -/
theorem SignedCharts.exists_thetaShift_basis_mvPowerSeries
    (C : SignedCharts ι M E) (γ : Unit → E) {i : M.chart}
    (hi : LandsIn (C.point (realImage (-γ))) (M.line.opens i))
    (a : InfinitePlace E → ℂ) :
    ∃ G : MvPowerSeries (InfinitePlace E × Unit) ℂ,
      ∀ v : InfinitePlace E × Unit → ℂ,
        New.MarkedFrame.alongLine v G =
          New.taylorAtZero (fun c : ℂ ↦
            (fockForm (InfinitePlace E × Unit)).thetaShift (realImage (-γ)) (fun w ↦ C.basis w i)
              (c • ((fun p ↦ a p.1) * v))) := by
  let L_fock : (InfinitePlace E × Unit → ℂ) →L[ℂ] ℂ :=
    ∑ p : InfinitePlace E × Unit,
      star (realImage (-γ) p) • ContinuousLinearMap.proj (R := ℂ) p
  have h_exp : AnalyticAt ℂ (fun w : InfinitePlace E × Unit → ℂ ↦
      Complex.exp (-(fockForm (InfinitePlace E × Unit) (realImage (-γ)) w +
        fockForm (InfinitePlace E × Unit) (realImage (-γ)) (realImage (-γ)) / 2))) 0 := by
    have hL : ∀ w : InfinitePlace E × Unit → ℂ,
        fockForm (InfinitePlace E × Unit) (realImage (-γ)) w = L_fock w := fun w ↦ by
      simp [L_fock, fockForm_apply, dotProduct, smul_eq_mul]
    simp_rw [hL]
    exact (((L_fock.analyticAt 0).add analyticAt_const).neg).cexp
  have h_bas : AnalyticAt ℂ (fun w : InfinitePlace E × Unit → ℂ ↦
      C.basis (w + realImage (-γ)) i) 0 :=
    analyticAt_comp_add_const_pi (realImage (-γ)) (C.analytic (realImage (-γ)) i hi)
  have hsh : AnalyticAt ℂ (fun w : InfinitePlace E × Unit → ℂ ↦
      (fockForm (InfinitePlace E × Unit)).thetaShift (realImage (-γ)) (fun u ↦ C.basis u i) w) 0 :=
    h_exp.mul h_bas
  have han : AnalyticAt ℂ (fun w : InfinitePlace E × Unit → ℂ ↦
      (fockForm (InfinitePlace E × Unit)).thetaShift (realImage (-γ)) (fun u ↦ C.basis u i)
        ((fun p ↦ a p.1) * w)) 0 :=
    hsh.comp_of_eq (analyticAt_mul_scale (fun p : InfinitePlace E × Unit ↦ a p.1)) (mul_zero _)
  obtain ⟨G, hG⟩ := New.MarkedFrame.exists_lineTaylor han
  refine ⟨G, fun v ↦ (hG v).trans (congrArg New.taylorAtZero (funext fun c ↦ ?_))⟩
  exact congrArg (fun u ↦
      (fockForm (InfinitePlace E × Unit)).thetaShift (realImage (-γ)) (fun w ↦ C.basis w i) u)
    (funext fun p ↦ by simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]; ring)

/-- **Unconditional existence of the Taylor formal point `x` at ANY shift `w₀` on ANY `SignedCharts`:**
discharges `x₀₁, x₀₂, xγ₁, xγ₂`, ALL `LandsIn x U` (for every open `U` containing `C.point w₀`),
AND `ReadsMarkedGerms` via `New.MarkedFrame.exists_isTaylorPoint`! -/
theorem SignedCharts.exists_isTaylorPoint_shifted
    (C : SignedCharts ι M E) (w₀ : InfinitePlace E × Unit → ℂ) (a : InfinitePlace E → ℂ) :
    ∃ x : Spec (CommRingCat.of (MvPowerSeries (InfinitePlace E × Unit) ℂ)) ⟶ M.X,
      New.MarkedFrame.IsTaylorPoint (fun w ↦ C.point ((fun p ↦ a p.1) * w + w₀)) x ∧
      (∀ U : M.X.Opens, LandsIn (C.point w₀) U → LandsIn x U) ∧
      New.MarkedFrame.ReadsMarkedGerms (fun w ↦ C.point (w + w₀)) (fun p ↦ a p.1) x := by
  let e_sh (w : InfinitePlace E × Unit → ℂ) := C.point (w + w₀)
  have hhol₀ : HolomorphicAt e_sh 0 := by
    intro U g hg h0
    have h0' : LandsIn (C.point w₀) U := by simpa only [e_sh, zero_add] using h0
    obtain ⟨hnear, han⟩ := C.holomorphic w₀ hg h0'
    have hcont : ContinuousAt (fun w : InfinitePlace E × Unit → ℂ ↦ w + w₀) 0 :=
      (continuous_id.add continuous_const).continuousAt
    refine ⟨hcont.eventually (by simpa only [zero_add] using hnear),
      analyticAt_comp_add_const_pi w₀ han⟩
  have hhol : HolomorphicAt (fun w : InfinitePlace E × Unit → ℂ ↦
      e_sh ((fun p ↦ a p.1) * w)) 0 := by
    intro U g hg h0
    have h0' : LandsIn (e_sh 0) U := by simpa only [mul_zero] using h0
    obtain ⟨hnear, han⟩ := hhol₀ hg h0'
    have hcont : ContinuousAt (fun w : InfinitePlace E × Unit → ℂ ↦
        (fun p ↦ a p.1) * w) 0 :=
      (continuous_const.mul continuous_id).continuousAt
    refine ⟨hcont.eventually (by simpa only [mul_zero] using hnear),
      han.comp_of_eq (analyticAt_mul_scale (fun p : InfinitePlace E × Unit ↦ a p.1)) (mul_zero _)⟩
  obtain ⟨x, hx⟩ := New.MarkedFrame.exists_isTaylorPoint _ hhol
  refine ⟨x, hx, fun U hU ↦ (hx (by
    have h0 : (fun w ↦ C.point ((fun p ↦ a p.1) * w + w₀)) 0 = C.point w₀ := by
      dsimp only; rw [mul_zero, zero_add]
    rw [h0]; exact hU)).1, ?_⟩
  exact hx.readsMarkedGerms (e := e_sh) (fun p ↦ a p.1)

private lemma mvPowerSeries_eq_of_forall_nat_line {X : Type*} [Fintype X]
    {S T : MvPowerSeries X ℂ}
    (h_line : ∀ n : X → ℕ,
      MvPowerSeries.rename (fun _ : X ↦ ()) (MvPowerSeries.rescale (fun i ↦ (n i : ℂ)) S) =
        MvPowerSeries.rename (fun _ : X ↦ ()) (MvPowerSeries.rescale (fun i ↦ (n i : ℂ)) T)) :
    S = T := by
  classical
  ext α
  let deg : (X →₀ ℕ) → Unit →₀ ℕ := Finsupp.mapDomain fun _ ↦ ()
  let A : Finset (X →₀ ℕ) :=
    (Filter.TendstoCofinite.finite_preimage_singleton deg (deg α)).toFinset
  have hα : α ∈ A := by simp [A]
  have h_eval (n : X → ℕ) (U : MvPowerSeries X ℂ) :
      (U.truncFinset ℂ A).eval (fun i ↦ (n i : ℂ)) =
        (MvPowerSeries.rename (fun _ : X ↦ ()) (MvPowerSeries.rescale (fun i ↦ (n i : ℂ)) U)).coeff
          (deg α) := by
    simp [A, deg, MvPowerSeries.truncFinset, MvPowerSeries.coeff_rename,
      MvPolynomial.eval_monomial, mul_comm]
  have h_trunc : S.truncFinset ℂ A = T.truncFinset ℂ A := by
    refine MvPolynomial.funext_set (fun _ ↦ Set.range (Nat.cast : ℕ → ℂ))
      (fun _ ↦ Set.infinite_range_of_injective Nat.cast_injective) fun x hx ↦ ?_
    choose n hn using fun i : X ↦ hx i (Set.mem_univ i)
    rw [← funext hn, h_eval, h_eval, h_line]
  rw [← MvPowerSeries.coeff_truncFinset_of_mem S hα, ← MvPowerSeries.coeff_truncFinset_of_mem T hα,
    h_trunc]

/-- **Conjugation of multivariate Taylor formal points from 1-variable `ℕ`-direction rays:**
if `x₁` and `x₂` are `IsTaylorPoint`s of `(e₁, a₁)` and `(e₂, a₂)` on the same scheme `S` with
`specMap σ ≫ e₁ 0 = e₂ 0`, then `specMap (MvPowerSeries.map σ) ≫ x₁ = specMap (MvPowerSeries.rename e.symm) ≫ x₂`
holds as soon as regular functions near `e₁ 0` conjugate along 1-variable `ℕ`-direction rays! -/
theorem isTaylorPoint_conjugate_of_forall_nat_line
    {X X' : Type} [Fintype X] [Fintype X'] {S : Scheme.{0}}
    (σ : ℂ ≃+* ℂ) (e : X ≃ X')
    {e₁ : (X → ℂ) → (Spec (CommRingCat.of ℂ) ⟶ S)}
    {e₂ : (X' → ℂ) → (Spec (CommRingCat.of ℂ) ⟶ S)}
    (a₁ : X → ℂ) (a₂ : X' → ℂ)
    {x₁ : Spec (CommRingCat.of (MvPowerSeries X ℂ)) ⟶ S}
    {x₂ : Spec (CommRingCat.of (MvPowerSeries X' ℂ)) ⟶ S}
    (hx₁ : New.MarkedFrame.IsTaylorPoint (fun w ↦ e₁ (a₁ * w)) x₁)
    (hx₂ : New.MarkedFrame.IsTaylorPoint (fun w ↦ e₂ (a₂ * w)) x₂)
    (h0 : specMap (σ : ℂ →+* ℂ) ≫ e₁ 0 = e₂ 0)
    (h_nat : ∀ {U : S.Opens} (g : PointFn S),
      g.IsRegularOn U → LandsIn (e₁ 0) U → LandsIn (e₂ 0) U →
      ∀ n : X → ℕ,
        (New.taylorAtZero fun c : ℂ ↦ g _ (e₁ (c • (a₁ * fun i ↦ (n i : ℂ))))).map (σ : ℂ →+* ℂ) =
        New.taylorAtZero fun c : ℂ ↦ g _ (e₂ (c • (a₂ * fun j ↦ (n (e.symm j) : ℂ))))) :
    specMap (MvPowerSeries.map (σ : ℂ →+* ℂ)) ≫ x₁ =
      specMap (MvPowerSeries.rename (R := ℂ) e.symm).toRingHom ≫ x₂ := by
  obtain ⟨U, hU, hu₁⟩ := exists_isAffineOpen_landsIn (e₁ 0)
  have hu₂ : LandsIn (e₂ 0) U := h0 ▸ hu₁.comp _
  have hx₁U : LandsIn x₁ U := (hx₁ (by simpa only [mul_zero] using hu₁)).1
  have hx₂U : LandsIn x₂ U := (hx₂ (by simpa only [mul_zero] using hu₂)).1
  refine PointFn.point_eq_of_ofSection_eq hU (hx₁U.comp _) (hx₂U.comp _) fun r ↦ ?_
  have hr₁ := PointFn.isRegularOn_ofSection r
    (CommRingCat.ofHom (MvPowerSeries.map (σ : ℂ →+* ℂ))) x₁ hx₁U
  have hr₂ := PointFn.isRegularOn_ofSection r
    (CommRingCat.ofHom (MvPowerSeries.rename (R := ℂ) e.symm).toRingHom) x₂ hx₂U
  change PointFn.ofSection r _ (specMap (MvPowerSeries.map (σ : ℂ →+* ℂ)) ≫ x₁) =
    (PointFn.ofSection r _ x₁).map (σ : ℂ →+* ℂ) at hr₁
  change PointFn.ofSection r _ (specMap (MvPowerSeries.rename (R := ℂ) e.symm).toRingHom ≫ x₂) =
    (PointFn.ofSection r _ x₂).rename e.symm at hr₂
  rw [hr₁, hr₂]
  refine mvPowerSeries_eq_of_forall_nat_line fun n ↦ ?_
  have hL : MvPowerSeries.rename (fun _ : X ↦ ())
      (MvPowerSeries.rescale (fun i ↦ (n i : ℂ)) ((PointFn.ofSection r _ x₁).map (σ : ℂ →+* ℂ))) =
      (New.MarkedFrame.alongLine (fun i ↦ (n i : ℂ)) (PointFn.ofSection r _ x₁)).map (σ : ℂ →+* ℂ) := by
    have h1 := ERH.PhysicalTransport.alongLine_map_eq_of_map_eq_rename σ (Equiv.refl X)
      (F := PointFn.ofSection r _ x₁) (F' := (PointFn.ofSection r _ x₁).map (σ : ℂ →+* ℂ))
      (by simp) (fun i ↦ (n i : ℂ)) (fun i ↦ (n i : ℂ)) (fun i ↦ by simp)
    exact h1.symm
  have hR : MvPowerSeries.rename (fun _ : X ↦ ())
      (MvPowerSeries.rescale (fun i ↦ (n i : ℂ)) ((PointFn.ofSection r _ x₂).rename e.symm)) =
      New.MarkedFrame.alongLine (fun j ↦ (n (e.symm j) : ℂ)) (PointFn.ofSection r _ x₂) := by
    have h1 := ERH.PhysicalTransport.alongLine_map_eq_of_map_eq_rename (RingEquiv.refl ℂ) e
      (F := (PointFn.ofSection r _ x₂).rename e.symm) (F' := PointFn.ofSection r _ x₂)
      (by ext α; simp)
      (fun i ↦ (n i : ℂ)) (fun j ↦ (n (e.symm j) : ℂ)) (fun i ↦ by simp)
    have hmap_id (F : MvPowerSeries Unit ℂ) : F.map (RingEquiv.refl ℂ : ℂ →+* ℂ) = F := by
      ext α; simp
    rw [hmap_id] at h1
    exact h1
  rw [hL, hR,
    hx₁.readsMarkedGerms a₁ (PointFn.ofSection r) (PointFn.isRegularOn_ofSection r) hu₁ hx₁U,
    hx₂.readsMarkedGerms a₂ (PointFn.ofSection r) (PointFn.isRegularOn_ofSection r) hu₂ hx₂U]
  exact h_nat (PointFn.ofSection r) (PointFn.isRegularOn_ofSection r) hu₁ hu₂ n

end UnconditionalTaylorSeriesAndFormalPoints

/-! ## §5. Zero-Order-to-Labelled-Jet Extension on Conjugate `SignedCharts` -/

section ZeroOrderToLabelledJetExtension

variable {K : Type} [Field K] [NumberField K] {ι : K →+* ℂ}
  {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}

omit [NumberField K] in
private lemma signedCharts_point_zero_eq' {E : Type} [Field E] [CMType E] [WeilData E]
    {η : K →+* ℂ} (C : SignedCharts η M E) : C.point 0 = complexBase η ≫ M.origin := by
  let q : Over.mk (complexBase η) ⟶ Over.mk (𝟙 _) := Over.homMk (complexBase η)
  have h : q ≫ (0 : Over.mk (𝟙 _) ⟶ M.group) = 0 := by simp
  change (C.expMap 0).left = (q ≫ (0 : Over.mk (𝟙 _) ⟶ M.group)).left
  rw [map_zero, h]

private lemma exists_pos_nat_smul_neg_mem_idealLattice' {E : Type} [Field E] [CMType E] [WeilData E]
    (γ : Unit → E) : ∃ N : ℕ, 1 ≤ N ∧ (N : E) • (-γ) ∈ idealLattice E Unit := by
  have hnhds : (stdLattice E Unit : Set (Unit → 𝔸f E)) ∈ nhds (0 : Unit → 𝔸f E) :=
    (New.isOpen_intVectors (n := Unit) New.isOpen_Ô).mem_nhds (stdLattice E Unit).zero_mem
  obtain ⟨N, hN_pos, hN_mem⟩ :=
    exists_natCast_smul_mem_of_isCompact E
      (Set.finite_singleton (finiteImage (-γ))).isCompact hnhds
  refine ⟨N, Nat.one_le_iff_ne_zero.2 hN_pos, mem_idealLattice.2 ?_⟩
  have h1 := hN_mem (finiteImage (-γ)) (Set.mem_singleton _)
  have heq : finiteImage ((N : E) • (-γ)) = (N : 𝔸f E) • finiteImage (-γ) := by
    funext u
    change (WeilData.α : (𝔸f E)ˣ)⁻¹.val * algebraMap E (𝔸f E) ((N : E) * (-γ u)) =
      (N : 𝔸f E) * ((WeilData.α : (𝔸f E)ˣ)⁻¹.val * algebraMap E (𝔸f E) (-γ u))
    rw [map_mul, map_natCast]
    ring
  rwa [heq]

omit [NumberField K] in
private lemma signedCharts_power_basis_explicit' {E : Type} [Field E] [CMType E] [WeilData E]
    {η : K →+* ℂ} (C : SignedCharts η M E) {N : ℕ} (hN : 1 ≤ N)
    {j : M.chart} (hj0 : LandsIn (C.point 0) (M.line.opens j))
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
    rw [nsmul_zero, hpow_split, mul_right_comm] at h0
    exact (mul_right_cancel₀ hne h0).symm
  rw [← hc_eq]
  exact hc z i j hi hj

omit [NumberField K] in
private lemma signedCharts_thetaShift_pow_mul_frame' {E : Type} [Field E] [CMType E] [WeilData E]
    {η : K →+* ℂ} (C : SignedCharts η M E)
    (γ : Unit → E) {N : ℕ} (hN : 1 ≤ N)
    (hl : (N : E) • (-γ) ∈ idealLattice E Unit)
    {j : M.chart} (hj0 : LandsIn (C.point 0) (M.line.opens j))
    (z : InfinitePlace E × Unit → ℂ) (i : M.chart)
    (hi : LandsIn (C.point (z + realImage (-γ))) (M.line.opens i))
    (hj : LandsIn (C.point (N • z)) (M.line.opens j)) :
    ((fockForm (InfinitePlace E × Unit)).thetaShift (realImage (-γ)) (fun w ↦ C.basis w i) z) ^ (N ^ 2) *
        M.frame N (fun _ ↦ i, j) _ (C.point (z + realImage (-γ))) =
      (C.basis 0 j ^ (N ^ 2 - 1) * M.frame N (fun _ ↦ j, j) _ (C.point 0) *
        (stdLattice.semichar (E := E) (finiteImage ((N : E) • (-γ))))⁻¹) *
      C.basis (N • z) j := by
  let l : Unit → E := (N : E) • (-γ)
  have hreal_l : realImage l = N • realImage (-γ) := by
    rw [← cmDiag_realImage (N : E) (-γ)]
    ext x; simp [nsmul_eq_mul]
  have hNz_eq : N • (z + realImage (-γ)) = N • z + realImage l := by
    rw [nsmul_add, hreal_l]
  have hpt_per : C.point (N • (z + realImage (-γ))) = C.point (N • z) := by
    rw [hNz_eq]
    change (C.expMap (N • z + realImage l)).left = (C.expMap (N • z)).left
    rw [map_add, C.period l hl, add_zero]
  have hpb := signedCharts_power_basis_explicit' C hN hj0 (z + realImage (-γ)) i hi (hpt_per ▸ hj)
  have haut := C.automorphy l hl (N • z) j hj
  have hcmN : (N : E) * star (N : E) = ((N ^ 2 : ℕ) : E) := by simp [pow_two]
  have hcm_z : cmDiag (N : E) z = N • z := by ext x; simp [nsmul_eq_mul]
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
    _ = _ := by rw [hexp_cancel, mul_one]

private lemma alongLine_rescale_nat' {X : Type} [Fintype X] (N : ℕ) (v : X → ℂ)
    (F : MvPowerSeries X ℂ) :
    New.MarkedFrame.alongLine v (MvPowerSeries.rescale (fun _ : X ↦ (N : ℂ)) F) =
      New.MarkedFrame.alongLine ((N : ℂ) • v) F := by
  change MvPowerSeries.rename (fun _ : X ↦ ())
      (MvPowerSeries.rescale v (MvPowerSeries.rescale (fun _ : X ↦ (N : ℂ)) F)) =
    MvPowerSeries.rename (fun _ : X ↦ ()) (MvPowerSeries.rescale ((N : ℂ) • v) F)
  rw [MvPowerSeries.rescale_rescale]
  have hmul : (fun _ : X ↦ (N : ℂ)) * v = (N : ℂ) • v := funext fun _ ↦ rfl
  rw [hmul]

private lemma constantCoeff_eq_of_alongLine' {X : Type} [Fintype X] {F : MvPowerSeries X ℂ}
    {f : (X → ℂ) → ℂ} {a : X → ℂ}
    (hF : ∀ v, New.MarkedFrame.alongLine v F = New.taylorAtZero (fun t : ℂ ↦ f (t • (a * v)))) :
    MvPowerSeries.constantCoeff F = f 0 := by
  have h := congrArg PowerSeries.constantCoeff (hF 0)
  rw [New.MarkedFrame.constantCoeff_alongLine, New.constantCoeff_taylorAtZero] at h
  simpa using h

private lemma constantCoeff_smul_mv' {X : Type} (c : ℂ) (F : MvPowerSeries X ℂ) :
    MvPowerSeries.constantCoeff (c • F) = c * MvPowerSeries.constantCoeff F := by
  rw [MvPowerSeries.smul_eq_C_mul, map_mul, MvPowerSeries.constantCoeff_C]

private lemma rescale_smul_mv' {X : Type} (a : X → ℂ) (c : ℂ) (F : MvPowerSeries X ℂ) :
    MvPowerSeries.rescale a (c • F) = c • MvPowerSeries.rescale a F := by
  ext α
  simp [MvPowerSeries.coeff_rescale]
  ring

private lemma taylorAtZero_pow' {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    ∀ k : ℕ, New.taylorAtZero (fun z ↦ f z ^ k) = New.taylorAtZero f ^ k
  | 0 => by simp [New.taylorAtZero_const]
  | k + 1 => by
    simp only [pow_succ, ← taylorAtZero_pow' hf k]
    exact New.taylorAtZero_mul (hf.pow k) hf

private lemma taylorAtZero_const_mul' (c : ℂ) (f : ℂ → ℂ) :
    New.taylorAtZero (fun z ↦ c * f z) = PowerSeries.C c * New.taylorAtZero f := by
  ext k
  simp [New.coeff_taylorAtZero, iteratedDeriv_const_mul_field, mul_div_assoc]

private lemma taylorAtZero_pow_mul_eq_const_mul' (f₁ f₂ f₃ : ℂ → ℂ) (c : ℂ) (k : ℕ)
    (hf₁ : AnalyticAt ℂ f₁ 0) (hf₂ : AnalyticAt ℂ f₂ 0)
    (hev : (fun z : ℂ ↦ f₁ z ^ k * f₂ z) =ᶠ[𝓝 0] (fun z : ℂ ↦ c * f₃ z)) :
    New.taylorAtZero f₁ ^ k * New.taylorAtZero f₂ = PowerSeries.C c * New.taylorAtZero f₃ := by
  have hk : AnalyticAt ℂ (fun z : ℂ ↦ f₁ z ^ k) 0 := hf₁.pow k
  rw [← taylorAtZero_pow' hf₁ k, ← New.taylorAtZero_mul hk hf₂, ← taylorAtZero_const_mul']
  exact New.MarkedFrame.taylorAtZero_eq_of_germ hev

omit [NumberField K] in
private lemma signedCharts_shifted_raw_pow_eq' {E : Type} [Field E] [CMType E] [WeilData E]
    {η : K →+* ℂ} (C : SignedCharts η M E)
    (γ : Unit → E) {N : ℕ} (hN : 1 ≤ N)
    (hl : (N : E) • (-γ) ∈ idealLattice E Unit)
    {i j : M.chart}
    (hi0 : LandsIn (C.point (realImage (-γ))) (M.line.opens i))
    (hj0 : LandsIn (C.point 0) (M.line.opens j))
    (a : InfinitePlace E → ℂ)
    (B G : MvPowerSeries (InfinitePlace E × Unit) ℂ)
    (hB : ∀ v, New.MarkedFrame.alongLine v B =
      New.taylorAtZero (fun c : ℂ ↦ C.basis (c • ((fun p ↦ a p.1) * v)) j))
    (hG : ∀ v, New.MarkedFrame.alongLine v G =
      New.taylorAtZero (fun c : ℂ ↦
        (fockForm (InfinitePlace E × Unit)).thetaShift (realImage (-γ)) (fun w ↦ C.basis w i)
          (c • ((fun p ↦ a p.1) * v))))
    (xγ : Spec (CommRingCat.of (MvPowerSeries (InfinitePlace E × Unit) ℂ)) ⟶ M.X)
    (hxγ : LandsIn xγ (((M.line.pow (N ^ 2)).mul (M.line.pull (M.multiple N)).inv).opens
      (fun _ ↦ i, j)))
    (hread : New.MarkedFrame.ReadsMarkedGerms
      (fun w ↦ C.point (w + realImage (-γ))) (fun p ↦ a p.1) xγ) :
    G ^ (N ^ 2) * M.frame N (fun _ ↦ i, j) _ xγ =
      MvPowerSeries.C (C.basis 0 j ^ (N ^ 2 - 1) * M.frame N (fun _ ↦ j, j) _ (C.point 0) *
        (stdLattice.semichar (E := E) (finiteImage ((N : E) • (-γ))))⁻¹) *
        MvPowerSeries.rescale (fun _ ↦ (N : ℂ)) B := by
  refine New.MarkedFrame.eq_of_forall_alongLine fun v ↦ ?_
  rw [map_mul, map_pow, map_mul, New.MarkedFrame.alongLine_C, alongLine_rescale_nat', hG v, hB]
  have hptN : C.point (N • realImage (-γ)) = C.point 0 := by
    have hreal : realImage ((N : E) • (-γ)) = N • realImage (-γ) := by
      rw [← cmDiag_realImage (N : E) (-γ)]; ext p; simp [nsmul_eq_mul]
    rw [← hreal]
    change (C.expMap _).left = (C.expMap 0).left
    rw [C.period _ hl, map_zero]
  have hfr0 : LandsIn (C.point (0 + realImage (-γ)))
      (((M.line.pow (N ^ 2)).mul (M.line.pull (M.multiple N)).inv).opens (fun _ ↦ i, j)) := by
    rw [zero_add]
    exact C.frame_lands hi0 (hptN ▸ hj0)
  rw [hread (M.frame N (fun _ ↦ i, j)) ((M.cubical N).1.1 (fun _ ↦ i, j)) hfr0 hxγ v]
  let w : InfinitePlace E × Unit → ℂ := (fun p ↦ a p.1) * v
  have hp : AnalyticAt ℂ (fun c : ℂ ↦ c • w) 0 := analyticAt_id.smul analyticAt_const
  let f₁ : ℂ → ℂ := fun c ↦
    (fockForm (InfinitePlace E × Unit)).thetaShift (realImage (-γ)) (fun u ↦ C.basis u i) (c • w)
  let f₂ : ℂ → ℂ := fun c ↦ M.frame N (fun _ ↦ i, j) _ (C.point (c • w + realImage (-γ)))
  let f₃ : ℂ → ℂ := fun c ↦ C.basis (c • ((fun p ↦ a p.1) * ((N : ℂ) • v))) j
  have h_sh_an : AnalyticAt ℂ f₁ 0 := by
    let L_fock : (InfinitePlace E × Unit → ℂ) →L[ℂ] ℂ :=
      ∑ p : InfinitePlace E × Unit,
        star (realImage (-γ) p) • ContinuousLinearMap.proj (R := ℂ) p
    have hL : ∀ u, fockForm (InfinitePlace E × Unit) (realImage (-γ)) u = L_fock u := fun u ↦ by
      simp [L_fock, fockForm_apply, dotProduct, smul_eq_mul]
    have h_exp : AnalyticAt ℂ (fun c : ℂ ↦
        Complex.exp (-(fockForm (InfinitePlace E × Unit) (realImage (-γ)) (c • w) +
          fockForm (InfinitePlace E × Unit) (realImage (-γ)) (realImage (-γ)) / 2))) 0 := by
      simp_rw [hL]
      exact ((((L_fock.analyticAt 0).comp_of_eq hp (zero_smul _ _)).add
        analyticAt_const).neg).cexp
    have h_bas : AnalyticAt ℂ (fun c : ℂ ↦ C.basis (c • w + realImage (-γ)) i) 0 :=
      (C.analytic (realImage (-γ)) i hi0).comp_of_eq (hp.add analyticAt_const) (by simp)
    exact h_exp.mul h_bas
  have h_fr_an : AnalyticAt ℂ f₂ 0 := by
    have h1 := (C.holomorphic (realImage (-γ)) ((M.cubical N).1.1 (fun _ ↦ i, j))
      (by simpa using hfr0)).2
    exact h1.comp_of_eq (hp.add analyticAt_const) (by simp)
  change New.taylorAtZero f₁ ^ (N ^ 2) * New.taylorAtZero f₂ = PowerSeries.C _ * New.taylorAtZero f₃
  refine taylorAtZero_pow_mul_eq_const_mul' f₁ f₂ f₃ _ (N ^ 2) h_sh_an h_fr_an ?_
  have hnear_i := (C.holomorphic (realImage (-γ)) (PointFn.isRegularOn_ofSection 0) hi0).1
  have hnear_j := (C.holomorphic 0 (PointFn.isRegularOn_ofSection 0) hj0).1
  have hcont_w : Continuous (fun c : ℂ ↦ c • w) := continuous_id.smul continuous_const
  have hcont_i : ContinuousAt (fun c : ℂ ↦ c • w + realImage (-γ)) 0 :=
    (hcont_w.add continuous_const).continuousAt
  have hcont_j : ContinuousAt (fun c : ℂ ↦ N • (c • w)) 0 :=
    (hcont_w.const_smul N).continuousAt
  filter_upwards [hcont_i.eventually (by simpa using hnear_i),
    hcont_j.eventually (by simpa using hnear_j)] with c hci hcj
  have hmul_eq : c • ((fun p ↦ a p.1) * ((N : ℂ) • v)) = N • (c • w) := by
    ext p; simp only [w, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul]; ring
  dsimp only [f₁, f₂, f₃]
  rw [hmul_eq]
  exact signedCharts_thetaShift_pow_mul_frame' C γ hN hl hj0 (c • w) i hci hcj

omit [NumberField K] in
private lemma signedCharts_normalized_shifted_pow_eq' {E : Type} [Field E] [CMType E] [WeilData E]
    {η : K →+* ℂ} (C : SignedCharts η M E)
    (γ : Unit → E) {N : ℕ} (hN : 1 ≤ N)
    (hl : (N : E) • (-γ) ∈ idealLattice E Unit)
    {i j : M.chart}
    (hi0 : LandsIn (C.point (realImage (-γ))) (M.line.opens i))
    (hj0 : LandsIn (C.point 0) (M.line.opens j))
    (a : InfinitePlace E → ℂ)
    (B G : MvPowerSeries (InfinitePlace E × Unit) ℂ)
    (hB : ∀ v, New.MarkedFrame.alongLine v B =
      New.taylorAtZero (fun c : ℂ ↦ C.basis (c • ((fun p ↦ a p.1) * v)) j))
    (hG : ∀ v, New.MarkedFrame.alongLine v G =
      New.taylorAtZero (fun c : ℂ ↦
        (fockForm (InfinitePlace E × Unit)).thetaShift (realImage (-γ)) (fun w ↦ C.basis w i)
          (c • ((fun p ↦ a p.1) * v))))
    (xγ : Spec (CommRingCat.of (MvPowerSeries (InfinitePlace E × Unit) ℂ)) ⟶ M.X)
    (hxγ : LandsIn xγ (((M.line.pow (N ^ 2)).mul (M.line.pull (M.multiple N)).inv).opens
      (fun _ ↦ i, j)))
    (hread : New.MarkedFrame.ReadsMarkedGerms
      (fun w ↦ C.point (w + realImage (-γ))) (fun p ↦ a p.1) xγ) :
    let Q := M.frame N (fun _ ↦ i, j) _ xγ
    let g₀ := (fockForm (InfinitePlace E × Unit)).thetaShift (realImage (-γ)) (fun w ↦ C.basis w i) 0
    MvPowerSeries.constantCoeff (g₀⁻¹ • G) = 1 ∧
    IsUnit ((MvPowerSeries.constantCoeff Q)⁻¹ • Q) ∧
    (g₀⁻¹ • G) ^ (N ^ 2) * ((MvPowerSeries.constantCoeff Q)⁻¹ • Q) =
      MvPowerSeries.rescale (fun _ ↦ (N : ℂ)) ((C.basis 0 j)⁻¹ • B) := by
  let Q := M.frame N (fun _ ↦ i, j) _ xγ
  let g₀ := (fockForm (InfinitePlace E × Unit)).thetaShift (realImage (-γ)) (fun w ↦ C.basis w i) 0
  have hq0 : MvPowerSeries.constantCoeff Q ≠ 0 :=
    (MvPowerSeries.isUnit_iff_constantCoeff.1 ((M.cubical N).2 (fun _ ↦ i, j) _ _ hxγ)).ne_zero
  let α : ℂ := C.basis 0 j ^ (N ^ 2 - 1) * M.frame N (fun _ ↦ j, j) _ (C.point 0) *
    (stdLattice.semichar (E := E) (finiteImage ((N : E) • (-γ))))⁻¹
  have hraw : G ^ (N ^ 2) * Q = MvPowerSeries.C α * MvPowerSeries.rescale (fun _ ↦ (N : ℂ)) B :=
    signedCharts_shifted_raw_pow_eq' C γ hN hl hi0 hj0 a B G hB hG xγ hxγ hread
  have hcB : MvPowerSeries.constantCoeff B = C.basis 0 j :=
    constantCoeff_eq_of_alongLine' (f := fun z ↦ C.basis z j) hB
  have hcG : MvPowerSeries.constantCoeff G = g₀ := constantCoeff_eq_of_alongLine' hG
  have hg0 : g₀ ≠ 0 := by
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
  have hB0 : MvPowerSeries.constantCoeff (g₀⁻¹ • G) = 1 := by
    rw [constantCoeff_smul_mv', hcG, inv_mul_cancel₀ hg0]
  have hF0 : MvPowerSeries.constantCoeff ((MvPowerSeries.constantCoeff Q)⁻¹ • Q) = 1 := by
    rw [constantCoeff_smul_mv', inv_mul_cancel₀ hq0]
  have hFu : IsUnit ((MvPowerSeries.constantCoeff Q)⁻¹ • Q) := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, hF0]; exact isUnit_one
  refine ⟨hB0, hFu, ?_⟩
  have hcoeff_eq : (g₀⁻¹ ^ (N ^ 2) * (MvPowerSeries.constantCoeff Q)⁻¹) * α = (C.basis 0 j)⁻¹ := by
    have h1 : (g₀ ^ (N ^ 2) * MvPowerSeries.constantCoeff Q) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hg0) hq0
    apply mul_left_cancel₀ h1
    calc
      (g₀ ^ (N ^ 2) * MvPowerSeries.constantCoeff Q) *
          ((g₀⁻¹ ^ (N ^ 2) * (MvPowerSeries.constantCoeff Q)⁻¹) * α)
        = (g₀ ^ (N ^ 2) * g₀⁻¹ ^ (N ^ 2)) *
            (MvPowerSeries.constantCoeff Q * (MvPowerSeries.constantCoeff Q)⁻¹) * α := by ring
      _ = α := by rw [← mul_pow, mul_inv_cancel₀ hg0, one_pow, mul_inv_cancel₀ hq0, one_mul, one_mul]
      _ = (α * C.basis 0 j) * (C.basis 0 j)⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hb0, mul_one]
      _ = (g₀ ^ (N ^ 2) * MvPowerSeries.constantCoeff Q) * (C.basis 0 j)⁻¹ := by rw [hcc_raw]
  calc
    (g₀⁻¹ • G) ^ (N ^ 2) * ((MvPowerSeries.constantCoeff Q)⁻¹ • Q)
      = (g₀⁻¹ ^ (N ^ 2) * (MvPowerSeries.constantCoeff Q)⁻¹) • (G ^ (N ^ 2) * Q) := by
        rw [smul_pow, smul_mul_smul_comm]
    _ = (g₀⁻¹ ^ (N ^ 2) * (MvPowerSeries.constantCoeff Q)⁻¹) •
          (MvPowerSeries.C α * B.rescale (fun _ ↦ (N : ℂ))) := by rw [hraw]
    _ = ((g₀⁻¹ ^ (N ^ 2) * (MvPowerSeries.constantCoeff Q)⁻¹) * α) •
          B.rescale (fun _ ↦ (N : ℂ)) := by rw [← MvPowerSeries.smul_eq_C_mul, smul_smul]
    _ = (C.basis 0 j)⁻¹ • B.rescale (fun _ ↦ (N : ℂ)) := by rw [hcoeff_eq]
    _ = MvPowerSeries.rescale (fun _ ↦ (N : ℂ)) ((C.basis 0 j)⁻¹ • B) :=
        (rescale_smul_mv' _ _ _).symm

omit [NumberField K] in
private lemma signedCharts_shifted_section_series_eq' {E : Type} [Field E] [CMType E] [WeilData E]
    {η : K →+* ℂ} (C : SignedCharts η M E)
    {S : M.chart → PointFn M.X} (hS : M.line.IsSection S)
    {c : ℂ} (hc : C.sectionFunction S = c • Space.entireTheta (stdSpace E Unit).vacElem)
    (γ : Unit → E) {i : M.chart}
    (hi0 : LandsIn (C.point (realImage (-γ))) (M.line.opens i))
    (a : InfinitePlace E → ℂ)
    (G : MvPowerSeries (InfinitePlace E × Unit) ℂ)
    (hG : ∀ v, New.MarkedFrame.alongLine v G =
      New.taylorAtZero (fun t : ℂ ↦
        (fockForm (InfinitePlace E × Unit)).thetaShift (realImage (-γ)) (fun w ↦ C.basis w i)
          (t • ((fun p ↦ a p.1) * v))))
    (xγ : Spec (CommRingCat.of (MvPowerSeries (InfinitePlace E × Unit) ℂ)) ⟶ M.X)
    (hxγ : LandsIn xγ (M.line.opens i))
    (hread : New.MarkedFrame.ReadsMarkedGerms
      (fun w ↦ C.point (w + realImage (-γ))) (fun p ↦ a p.1) xγ) :
    G * S i _ xγ =
      c • (stdSpace E Unit).jetSeriesPi a
        ((stdSpace E Unit).ϱ (finVec (finiteImage γ)) (stdSpace E Unit).vacElem) := by
  refine New.MarkedFrame.eq_of_forall_alongLine fun v ↦ ?_
  rw [map_mul, hG v, hread (S i) (hS.1 i) (by simpa using hi0) hxγ v,
    MvPowerSeries.smul_eq_C_mul, map_mul, New.MarkedFrame.alongLine_C,
    New.MarkedFrame.alongLine_eq_subst,
    ← Space.taylor_line_eq_subst_jetSeriesPi
      (Space.rho_finVec_mem_finitePart _ Space.vacElem_mem_finitePart) a v,
    ← taylorAtZero_const_mul']
  have h_sh_an : AnalyticAt ℂ (fun t : ℂ ↦
      (fockForm (InfinitePlace E × Unit)).thetaShift (realImage (-γ)) (fun w ↦ C.basis w i)
        (t • ((fun p ↦ a p.1) * v))) 0 := by
    let L_fock : (InfinitePlace E × Unit → ℂ) →L[ℂ] ℂ :=
      ∑ p : InfinitePlace E × Unit,
        star (realImage (-γ) p) • ContinuousLinearMap.proj (R := ℂ) p
    have hL : ∀ w, fockForm (InfinitePlace E × Unit) (realImage (-γ)) w = L_fock w := fun w ↦ by
      simp [L_fock, fockForm_apply, dotProduct, smul_eq_mul]
    have h_lin : AnalyticAt ℂ (fun t : ℂ ↦ t • ((fun p ↦ a p.1) * v)) 0 :=
      analyticAt_id.smul analyticAt_const
    have h_exp : AnalyticAt ℂ (fun t : ℂ ↦
        Complex.exp (-(fockForm (InfinitePlace E × Unit) (realImage (-γ))
            (t • ((fun p ↦ a p.1) * v)) +
          fockForm (InfinitePlace E × Unit) (realImage (-γ)) (realImage (-γ)) / 2))) 0 := by
      simp_rw [hL]
      exact ((((L_fock.analyticAt 0).comp_of_eq h_lin (zero_smul _ _)).add
        analyticAt_const).neg).cexp
    have h_bas : AnalyticAt ℂ (fun t : ℂ ↦
        C.basis (t • ((fun p ↦ a p.1) * v) + realImage (-γ)) i) 0 :=
      (C.analytic (realImage (-γ)) i hi0).comp_of_eq
        (h_lin.add analyticAt_const) (by simp)
    exact h_exp.mul h_bas
  have h_sec_an : AnalyticAt ℂ (fun t : ℂ ↦
      S i _ (C.point (t • ((fun p ↦ a p.1) * v) + realImage (-γ)))) 0 :=
    ((C.holomorphic (realImage (-γ)) (hS.1 i) hi0).2).comp_of_eq
      ((analyticAt_id.smul analyticAt_const).add analyticAt_const) (by simp)
  dsimp only
  rw [← New.taylorAtZero_mul h_sh_an h_sec_an]
  have h_ev : ∀ᶠ t : ℂ in nhds 0,
      LandsIn (C.point (t • ((fun p ↦ a p.1) * v) + realImage (-γ))) (M.line.opens i) := by
    have h_op := (C.holomorphic (realImage (-γ)) (hS.1 i) hi0).1
    have hcont : ContinuousAt (fun t : ℂ ↦ t • ((fun p ↦ a p.1) * v) + realImage (-γ)) 0 :=
      ((continuous_id.smul continuous_const).add continuous_const).continuousAt
    exact hcont.eventually (by simpa only [zero_smul, zero_add] using h_op)
  refine New.MarkedFrame.taylorAtZero_eq_of_germ ?_
  filter_upwards [h_ev] with t ht
  have hvec : (fun p : InfinitePlace E × Unit ↦ a p.1 * (t * v p)) =
      t • ((fun p ↦ a p.1) * v) := by
    ext p; simp [Pi.mul_apply, Pi.smul_apply]; ring
  rw [hvec]
  have h1 : (fockForm (InfinitePlace E × Unit)).thetaShift (realImage (-γ)) (fun w ↦ C.basis w i)
        (t • ((fun p ↦ a p.1) * v)) *
      S i _ (C.point (t • ((fun p ↦ a p.1) * v) + realImage (-γ))) =
      ratShift (-γ) (C.sectionFunction S) (t • ((fun p ↦ a p.1) * v)) := by
    change (Complex.exp _ * C.basis _ i) * S i _ (C.point _) =
      Complex.exp _ * C.sectionFunction S _
    rw [mul_assoc, C.sectionFunction_eq hS ht]
  rw [h1, hc, map_smul, Pi.smul_apply, smul_eq_mul, (stdSpace E Unit).entireTheta_rho γ]

omit [NumberField K] in
private lemma translate_isTaylorPoint_and_conj'
    {E₁ E₂ : Type} [Field E₁] [CMType E₁] [WeilData E₁] [Field E₂] [CMType E₂] [WeilData E₂]
    (σ : ℂ ≃+* ℂ) (e : InfinitePlace E₁ ≃ InfinitePlace E₂)
    (C₁ : SignedCharts ι M E₁) (C₂ : SignedCharts (σ.toRingHom.comp ι) M E₂)
    (a₁ : InfinitePlace E₁ → ℂ) (a₂ : InfinitePlace E₂ → ℂ)
    {x₀₁ : Spec (CommRingCat.of (MvPowerSeries (InfinitePlace E₁ × Unit) ℂ)) ⟶ M.X}
    {x₀₂ : Spec (CommRingCat.of (MvPowerSeries (InfinitePlace E₂ × Unit) ℂ)) ⟶ M.X}
    (hx₀₁ : New.MarkedFrame.IsTaylorPoint (fun w ↦ C₁.point ((fun p ↦ a₁ p.1) * w)) x₀₁)
    (hx₀₂ : New.MarkedFrame.IsTaylorPoint (fun w ↦ C₂.point ((fun p ↦ a₂ p.1) * w)) x₀₂)
    (hconj₀ : specMap (MvPowerSeries.map (σ : ℂ →+* ℂ)) ≫ x₀₁ =
      specMap (MvPowerSeries.rename (R := ℂ) (Prod.map e.symm id)).toRingHom ≫ x₀₂)
    (z₁ : InfinitePlace E₁ × Unit → ℂ) (z₂ : InfinitePlace E₂ × Unit → ℂ)
    (hpt : specMap (σ : ℂ →+* ℂ) ≫ C₁.point z₁ = C₂.point z₂) :
    ∃ (x₁ : Spec (CommRingCat.of (MvPowerSeries (InfinitePlace E₁ × Unit) ℂ)) ⟶ M.X)
      (x₂ : Spec (CommRingCat.of (MvPowerSeries (InfinitePlace E₂ × Unit) ℂ)) ⟶ M.X),
      New.MarkedFrame.IsTaylorPoint (fun w ↦ C₁.point ((fun p ↦ a₁ p.1) * w + z₁)) x₁ ∧
      New.MarkedFrame.IsTaylorPoint (fun w ↦ C₂.point ((fun p ↦ a₂ p.1) * w + z₂)) x₂ ∧
      specMap (MvPowerSeries.map (σ : ℂ →+* ℂ)) ≫ x₁ =
        specMap (MvPowerSeries.rename (R := ℂ) (Prod.map e.symm id)).toRingHom ≫ x₂ := by
  have mk_shift {E : Type} [Field E] [CMType E] [WeilData E] {η : K →+* ℂ}
      (C : SignedCharts η M E) (a : InfinitePlace E → ℂ) (z₀ : InfinitePlace E × Unit → ℂ)
      {x₀ : Spec (CommRingCat.of (MvPowerSeries (InfinitePlace E × Unit) ℂ)) ⟶ M.X}
      (hx₀ : New.MarkedFrame.IsTaylorPoint (fun w ↦ C.point ((fun p ↦ a p.1) * w)) x₀) :
      let b : Spec (CommRingCat.of (MvPowerSeries (InfinitePlace E × Unit) ℂ)) ⟶
        Spec (CommRingCat.of (𝓞 K)) := specMap MvPowerSeries.C ≫ complexBase η
      ∃ (x₀_over p_over : Over.mk b ⟶ M.group),
        x₀_over.left = x₀ ∧
        p_over.left = specMap MvPowerSeries.C ≫ C.point z₀ ∧
        New.MarkedFrame.IsTaylorPoint (fun w ↦ C.point ((fun p ↦ a p.1) * w + z₀))
          (x₀_over + p_over).left := by
    intro b
    have hx₀_hom : x₀ ≫ M.group.hom = b := by
      have hc := hx₀.comp_hom M.group.hom
      have hfun : (fun w : InfinitePlace E × Unit → ℂ ↦ C.point ((fun p ↦ a p.1) * w) ≫ M.group.hom) =
          fun _ ↦ complexBase η := funext fun w ↦ Over.w (C.expMap _)
      rw [hfun] at hc
      exact hc.unique (New.MarkedFrame.isTaylorPoint_const (complexBase η))
    have hp_hom : (specMap MvPowerSeries.C ≫ C.point z₀) ≫ M.group.hom = b := by
      rw [Category.assoc, show C.point z₀ ≫ M.group.hom = complexBase η from Over.w (C.expMap z₀)]
    let x₀_over : Over.mk b ⟶ M.group := Over.homMk x₀ hx₀_hom
    let p_over : Over.mk b ⟶ M.group := Over.homMk (specMap MvPowerSeries.C ≫ C.point z₀) hp_hom
    refine ⟨x₀_over, p_over, rfl, rfl, ?_⟩
    let E₁ (w : InfinitePlace E × Unit → ℂ) : Over.mk (complexBase η) ⟶ M.group :=
      C.expMap ((fun p ↦ a p.1) * w)
    let E₂ : Over.mk (complexBase η) ⟶ M.group := C.expMap z₀
    let Φp (w : InfinitePlace E × Unit → ℂ) : Spec (CommRingCat.of ℂ) ⟶ (M.group ⊗ M.group).left :=
      (CartesianMonoidalCategory.lift (E₁ w) E₂).left
    have hfst (w) : Φp w ≫ (CartesianMonoidalCategory.fst M.group M.group).left = (E₁ w).left := by
      rw [← Over.comp_left, CartesianMonoidalCategory.lift_fst]
    have hsnd (w) : Φp w ≫ (CartesianMonoidalCategory.snd M.group M.group).left = E₂.left := by
      rw [← Over.comp_left, CartesianMonoidalCategory.lift_snd]
    have hH : IsPullback (CartesianMonoidalCategory.fst M.group M.group).left
        (CartesianMonoidalCategory.snd M.group M.group).left M.group.hom M.group.hom :=
      IsPullback.of_hasPullback M.group.hom M.group.hom
    have hhol₁ : HolomorphicAt (fun w ↦ (E₁ w).left) 0 := by
      intro U g hg h0
      have h0' : LandsIn (C.point 0) U := by simpa only [E₁, mul_zero] using h0
      obtain ⟨hnear, han⟩ := C.holomorphic 0 hg h0'
      have hcont : ContinuousAt (fun w : InfinitePlace E × Unit → ℂ ↦ (fun p ↦ a p.1) * w) 0 :=
        (continuous_const.mul continuous_id).continuousAt
      refine ⟨hcont.eventually (by simpa only [mul_zero] using hnear),
        han.comp_of_eq (analyticAt_mul_scale (fun p : InfinitePlace E × Unit ↦ a p.1)) (mul_zero _)⟩
    have hhol₂ : HolomorphicAt (fun _ : InfinitePlace E × Unit → ℂ ↦ E₂.left) 0 :=
      fun _ _ _ h0 ↦ ⟨Filter.Eventually.of_forall fun _ ↦ h0, analyticAt_const⟩
    have hΦp : HolomorphicAt Φp 0 :=
      HasGermAt.of_isPullback hH
        ((funext hfst : (fun w ↦ Φp w ≫ _) = _) ▸ hhol₁)
        ((funext hsnd : (fun w ↦ Φp w ≫ _) = _) ▸ hhol₂)
    obtain ⟨P, hP⟩ := New.MarkedFrame.exists_isTaylorPoint (he := hΦp)
    have hP₁ : P ≫ (CartesianMonoidalCategory.fst M.group M.group).left = x₀_over.left := by
      have h1 := hP.comp_hom (CartesianMonoidalCategory.fst M.group M.group).left
      have hfun : (fun w ↦ Φp w ≫ (CartesianMonoidalCategory.fst M.group M.group).left) =
          fun w ↦ C.point ((fun p ↦ a p.1) * w) := funext hfst
      rw [hfun] at h1
      exact h1.unique hx₀
    have hP₂ : P ≫ (CartesianMonoidalCategory.snd M.group M.group).left = p_over.left := by
      have h2 := hP.comp_hom (CartesianMonoidalCategory.snd M.group M.group).left
      have hfun : (fun w ↦ Φp w ≫ (CartesianMonoidalCategory.snd M.group M.group).left) =
          fun _ ↦ C.point z₀ := funext hsnd
      rw [hfun] at h2
      exact h2.unique (New.MarkedFrame.isTaylorPoint_const (C.point z₀))
    have hP_hom : P ≫ (M.group ⊗ M.group).hom = b := by
      rw [← Over.w (CartesianMonoidalCategory.fst M.group M.group), ← Category.assoc, hP₁]
      exact Over.w x₀_over
    let P_over : Over.mk b ⟶ M.group ⊗ M.group := Over.homMk P hP_hom
    have hP_eq : P_over = CartesianMonoidalCategory.lift x₀_over p_over :=
      CartesianMonoidalCategory.hom_ext _ _
        (Over.OverMorphism.ext (by simpa [P_over] using hP₁))
        (Over.OverMorphism.ext (by simpa [P_over] using hP₂))
    have hP_add : P ≫ (AddMonObj.add : M.group ⊗ M.group ⟶ M.group).left = (x₀_over + p_over).left := by
      change (P_over ≫ AddMonObj.add).left = _
      rw [hP_eq]; rfl
    have hT := hP.comp_hom (AddMonObj.add : M.group ⊗ M.group ⟶ M.group).left
    rw [hP_add] at hT
    have hadd_fun :
        (fun w ↦ Φp w ≫ (AddMonObj.add : M.group ⊗ M.group ⟶ M.group).left) =
        fun w ↦ C.point ((fun p ↦ a p.1) * w + z₀) := by
      funext w
      change (CartesianMonoidalCategory.lift (E₁ w) E₂ ≫ AddMonObj.add).left = _
      change (E₁ w + E₂).left = (C.expMap ((fun p ↦ a p.1) * w + z₀)).left
      rw [map_add]
    rwa [hadd_fun] at hT
  obtain ⟨x₀₁_over, p₁_over, hx₁_l, hp₁_l, hT₁⟩ := mk_shift C₁ a₁ z₁ hx₀₁
  obtain ⟨x₀₂_over, p₂_over, hx₂_l, hp₂_l, hT₂⟩ := mk_shift C₂ a₂ z₂ hx₀₂
  refine ⟨(x₀₁_over + p₁_over).left, (x₀₂_over + p₂_over).left, hT₁, hT₂, ?_⟩
  let b₁ := specMap (MvPowerSeries.C (σ := InfinitePlace E₁ × Unit) (R := ℂ)) ≫ complexBase ι
  let b₂ := specMap (MvPowerSeries.C (σ := InfinitePlace E₂ × Unit) (R := ℂ)) ≫
    complexBase (σ.toRingHom.comp ι)
  let b₃ := specMap (MvPowerSeries.C (σ := InfinitePlace E₁ × Unit) (R := ℂ)) ≫
    complexBase (σ.toRingHom.comp ι)
  have hC_map : specMap (MvPowerSeries.map (σ : ℂ →+* ℂ)) ≫
      specMap (MvPowerSeries.C (σ := InfinitePlace E₁ × Unit) (R := ℂ)) =
      specMap (MvPowerSeries.C (σ := InfinitePlace E₁ × Unit) (R := ℂ)) ≫ specMap (σ : ℂ →+* ℂ) := by
    rw [← Spec.map_comp, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun c ↦ MvPowerSeries.map_C (σ : ℂ →+* ℂ) c))
  have hC_ren : specMap (MvPowerSeries.rename (R := ℂ) (Prod.map e.symm id)).toRingHom ≫
      specMap (MvPowerSeries.C (σ := InfinitePlace E₂ × Unit) (R := ℂ)) =
      specMap (MvPowerSeries.C (σ := InfinitePlace E₁ × Unit) (R := ℂ)) := by
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun c ↦ MvPowerSeries.rename_C (Prod.map e.symm id) c))
  have hbase_comm : specMap (σ : ℂ →+* ℂ) ≫ complexBase ι = complexBase (σ.toRingHom.comp ι) :=
    (Spec.map_comp _ _).symm
  have hb₁ : specMap (MvPowerSeries.map (σ : ℂ →+* ℂ)) ≫ b₁ = b₃ := by
    dsimp only [b₁, b₃]
    rw [← Category.assoc, hC_map, Category.assoc, hbase_comm]
  have hb₂ : specMap (MvPowerSeries.rename (R := ℂ) (Prod.map e.symm id)).toRingHom ≫ b₂ = b₃ := by
    dsimp only [b₂, b₃]
    rw [← Category.assoc, hC_ren]
  let φ₁ : Over.mk b₃ ⟶ Over.mk b₁ := Over.homMk (specMap (MvPowerSeries.map (σ : ℂ →+* ℂ))) hb₁
  let φ₂ : Over.mk b₃ ⟶ Over.mk b₂ :=
    Over.homMk (specMap (MvPowerSeries.rename (R := ℂ) (Prod.map e.symm id)).toRingHom) hb₂
  have h1 : φ₁ ≫ x₀₁_over = φ₂ ≫ x₀₂_over := Over.OverMorphism.ext (by
    change specMap (MvPowerSeries.map (σ : ℂ →+* ℂ)) ≫ x₀₁_over.left =
      specMap (MvPowerSeries.rename (R := ℂ) (Prod.map e.symm id)).toRingHom ≫ x₀₂_over.left
    rw [hx₁_l, hx₂_l, hconj₀])
  have h2 : φ₁ ≫ p₁_over = φ₂ ≫ p₂_over := Over.OverMorphism.ext (by
    change specMap (MvPowerSeries.map (σ : ℂ →+* ℂ)) ≫ p₁_over.left =
      specMap (MvPowerSeries.rename (R := ℂ) (Prod.map e.symm id)).toRingHom ≫ p₂_over.left
    rw [hp₁_l, hp₂_l, ← Category.assoc, hC_map, Category.assoc, hpt, ← Category.assoc, hC_ren])
  change (φ₁ ≫ (x₀₁_over + p₁_over)).left = (φ₂ ≫ (x₀₂_over + p₂_over)).left
  rw [AddMonObj.comp_add, AddMonObj.comp_add, h1, h2]

omit [NumberField K] in
private lemma regular_map_eq_rename' {X Y : Type} [Fintype X] [Fintype Y]
    (σ : ℂ ≃+* ℂ) (e : X ≃ Y) {g : PointFn M.X} {U : M.X.Opens} (hg : g.IsRegularOn U)
    {x₁ : Spec (CommRingCat.of (MvPowerSeries X ℂ)) ⟶ M.X}
    {x₂ : Spec (CommRingCat.of (MvPowerSeries Y ℂ)) ⟶ M.X}
    (hx₁ : LandsIn x₁ U) (hx₂ : LandsIn x₂ U)
    (hconj : specMap (MvPowerSeries.map (σ : ℂ →+* ℂ)) ≫ x₁ =
      specMap (MvPowerSeries.rename (R := ℂ) e.symm).toRingHom ≫ x₂) :
    (g _ x₁).map (σ : ℂ →+* ℂ) = (g _ x₂).rename e.symm := by
  have ha := hg (CommRingCat.ofHom (MvPowerSeries.map (σ : ℂ →+* ℂ))) x₁ hx₁
  have hb := hg (CommRingCat.ofHom (MvPowerSeries.rename (R := ℂ) e.symm).toRingHom) x₂ hx₂
  change g _ (specMap (MvPowerSeries.map (σ : ℂ →+* ℂ)) ≫ x₁) = (g _ x₁).map (σ : ℂ →+* ℂ) at ha
  change g _ (specMap (MvPowerSeries.rename (R := ℂ) e.symm).toRingHom ≫ x₂) =
    (g _ x₂).rename e.symm at hb
  rw [← ha, hconj, hb]

private lemma normalized_map_eq_rename' {X Y : Type} [Fintype X] [Fintype Y]
    (σ : ℂ ≃+* ℂ) (e : X ≃ Y) {F : MvPowerSeries X ℂ} {F' : MvPowerSeries Y ℂ}
    (h : F.map (σ : ℂ →+* ℂ) = F'.rename e.symm) :
    ((MvPowerSeries.constantCoeff F)⁻¹ • F).map (σ : ℂ →+* ℂ) =
      ((MvPowerSeries.constantCoeff F')⁻¹ • F').rename e.symm := by
  have hcc : σ (MvPowerSeries.constantCoeff F) = MvPowerSeries.constantCoeff F' := by
    have hc := congrArg MvPowerSeries.constantCoeff h
    simpa only [MvPowerSeries.constantCoeff_map, MvPowerSeries.constantCoeff_rename,
      RingEquiv.coe_toRingHom] using hc
  rw [MvPowerSeries.smul_eq_C_mul, MvPowerSeries.smul_eq_C_mul, map_mul, map_mul,
    MvPowerSeries.map_C, MvPowerSeries.rename_C, h]
  change MvPowerSeries.C (σ (MvPowerSeries.constantCoeff F)⁻¹) * _ = _
  rw [map_inv₀, hcc]

private lemma thetaShift_zero_apply' {V : Type*} [FinComplexSpace V] (H : RealComplexForm V)
    (f : V → ℂ) (w : V) : H.thetaShift 0 f w = f w := by
  simp [RealComplexForm.thetaShift_apply]

private lemma origin_isTaylorPoint_conj_of_firstOrder'
    {E : Type} [Field E] [CMType E] [WeilData E]
    (σ : ℂ ≃+* ℂ)
    [WeilData (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding)]
    (C₁ : SignedCharts ι M E)
    (C₂ : SignedCharts (σ.toRingHom.comp ι) M
      (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding))
    (s₀ : InfinitePlace E → ℂ)
    (t : InfinitePlace (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding) → ℂ)
    {x₀₁ : Spec (CommRingCat.of (MvPowerSeries (InfinitePlace E × Unit) ℂ)) ⟶ M.X}
    {x₀₂ : Spec (CommRingCat.of (MvPowerSeries
      (InfinitePlace (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding) × Unit) ℂ)) ⟶ M.X}
    (hx₀₁ : New.MarkedFrame.IsTaylorPoint (fun w ↦ C₁.point ((fun p ↦ s₀ p.1) * w)) x₀₁)
    (hx₀₂ : New.MarkedFrame.IsTaylorPoint (fun w ↦ C₂.point ((fun q ↦ t q.1) * w)) x₀₂)
    (h0 : specMap (σ : ℂ →+* ℂ) ≫ C₁.point 0 = C₂.point 0)
    (h_first :
      let E' := WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding
      let e : InfinitePlace E ≃ InfinitePlace E' := placeEquivOfRingEquiv E σ
      ∀ (n : InfinitePlace E × Unit → ℕ) (t₁ t₂),
        IsTaylorArc (fun z : ℂ ↦ C₁.point (z • ((fun p ↦ s₀ p.1) * fun p ↦ (n p : ℂ)))) t₁ →
        IsTaylorArc (fun z : ℂ ↦ C₂.point (z • ((fun q ↦ t q.1) * fun q ↦ (n (e.symm q.1, q.2) : ℂ)))) t₂ →
        specMap (FormalRay.trunc 2) ≫ specMap (PowerSeries.map σ.toRingHom) ≫ t₁ =
          specMap (FormalRay.trunc 2) ≫ t₂) :
    let e := placeEquivOfRingEquiv E σ
    specMap (MvPowerSeries.map (σ : ℂ →+* ℂ)) ≫ x₀₁ =
      specMap (MvPowerSeries.rename (R := ℂ) (Prod.map e.symm id)).toRingHom ≫ x₀₂ := by
  let E' := WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding
  let e : InfinitePlace E ≃ InfinitePlace E' := placeEquivOfRingEquiv E σ
  let eU : InfinitePlace E × Unit ≃ InfinitePlace E' × Unit := Equiv.prodCongr e (Equiv.refl Unit)
  refine isTaylorPoint_conjugate_of_forall_nat_line σ eU (fun p ↦ s₀ p.1) (fun q ↦ t q.1)
    hx₀₁ hx₀₂ h0 fun g hg hu₁ hu₂ n ↦ ?_
  let v₁ : InfinitePlace E × Unit → ℂ := (fun p ↦ s₀ p.1) * fun p ↦ (n p : ℂ)
  let v₂ : InfinitePlace E' × Unit → ℂ :=
    (fun q ↦ t q.1) * fun q ↦ (n (e.symm q.1, q.2) : ℂ)
  have h1_an : AnalyticAt ℂ (fun z : ℂ ↦ z • v₁) 0 := analyticAt_id.smul analyticAt_const
  have h2_an : AnalyticAt ℂ (fun z : ℂ ↦ z • v₂) 0 := analyticAt_id.smul analyticAt_const
  obtain ⟨t₁, ht₁⟩ := exists_taylorArc ((C₁.holomorphic ((0 : ℂ) • v₁)).comp (g := fun z : ℂ ↦ z • v₁) h1_an)
  obtain ⟨t₂, ht₂⟩ := exists_taylorArc ((C₂.holomorphic ((0 : ℂ) • v₂)).comp (g := fun z : ℂ ↦ z • v₂) h2_an)
  have hdbl₁ : ∀ z : ℂ, (2 * z) • v₁ = 2 • (z • v₁) := fun z ↦ by
    ext p; simp [two_mul, add_mul]
  have hdbl₂ : ∀ z : ℂ, (2 * z) • v₂ = 2 • (z • v₂) := fun z ↦ by
    ext q; simp [two_mul, add_mul]
  have harc := C₁.map_originTaylorArc_of_tangent σ.toRingHom C₂ hdbl₁ hdbl₂
    (zero_smul ℂ v₁) (zero_smul ℂ v₂) ht₁ ht₂ (h_first n t₁ t₂ ht₁ ht₂)
  have ht₁g := ht₁ _ g hg (by simpa only [zero_smul] using hu₁)
  have ht₂g := ht₂ _ g hg (by simpa only [zero_smul] using hu₂)
  have hreg := hg (CommRingCat.ofHom (PowerSeries.map σ.toRingHom)) t₁ ht₁g.1
  change g _ (specMap (PowerSeries.map σ.toRingHom) ≫ t₁) = PowerSeries.map σ.toRingHom (g _ t₁) at hreg
  rw [harc] at hreg
  exact (congrArg (PowerSeries.map σ.toRingHom) ht₁g.2).symm.trans (hreg.symm.trans ht₂g.2)

omit [NumberField K] in
private lemma origin_cubical_and_traceOne_of_firstOrder'
    {E : Type} [Field E] [CMType E] [WeilData E]
    (σ : ℂ ≃+* ℂ)
    [WeilData (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding)]
    (C₁ : SignedCharts ι M E)
    (C₂ : SignedCharts (σ.toRingHom.comp ι) M
      (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding))
    (b : 𝓞 E) (hb_tr : b + star b = 1)
    {b_map c_map : M.X ⟶ M.X}
    (hb_pt₁ : ∀ z, C₁.point z ≫ b_map = C₁.point (cmActionFock E Unit b z))
    (hc_pt₁ : ∀ z, C₁.point z ≫ c_map = C₁.point (z + cmActionFock E Unit b z))
    (hb_pt₂ : ∀ z, C₂.point z ≫ b_map =
      C₂.point (cmActionFock (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding) Unit
        ⟨(b : E), b.2⟩ z))
    (hc_pt₂ : ∀ z, C₂.point z ≫ c_map =
      C₂.point (z + cmActionFock (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding) Unit
        ⟨(b : E), b.2⟩ z))
    {W_tr : ((Fin 4 → M.chart) × (Fin 2 → M.chart)) × (Fin 2 → M.chart) → PointFn M.X}
    (hW : (M.traceOneSquareBundle b_map c_map).IsFrame W_tr)
    (s₀ : InfinitePlace E → ℂ)
    (t : InfinitePlace (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding) → ℂ)
    {j : M.chart} (hj₁ : LandsIn (C₁.point 0) (M.line.opens j))
    (hj₂ : LandsIn (C₂.point 0) (M.line.opens j))
    {B₁ : MvPowerSeries (InfinitePlace E × Unit) ℂ}
    {B₂ : MvPowerSeries (InfinitePlace (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding) × Unit) ℂ}
    (hB₁ : ∀ v, New.MarkedFrame.alongLine v B₁ =
      New.taylorAtZero (fun c : ℂ ↦ C₁.basis (c • ((fun p ↦ s₀ p.1) * v)) j))
    (hB₂ : ∀ v, New.MarkedFrame.alongLine v B₂ =
      New.taylorAtZero (fun c : ℂ ↦ C₂.basis (c • ((fun q ↦ t q.1) * v)) j))
    {x₀₁ : Spec (CommRingCat.of (MvPowerSeries (InfinitePlace E × Unit) ℂ)) ⟶ M.X}
    {x₀₂ : Spec (CommRingCat.of (MvPowerSeries
      (InfinitePlace (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding) × Unit) ℂ)) ⟶ M.X}
    (hx₀₁_lands : ∀ U : M.X.Opens, LandsIn (C₁.point 0) U → LandsIn x₀₁ U)
    (hx₀₂_lands : ∀ U : M.X.Opens, LandsIn (C₂.point 0) U → LandsIn x₀₂ U)
    (hread₀₁ : New.MarkedFrame.ReadsMarkedGerms C₁.point (fun p ↦ s₀ p.1) x₀₁)
    (hread₀₂ : New.MarkedFrame.ReadsMarkedGerms C₂.point (fun q ↦ t q.1) x₀₂)
    (hconj₀ :
      let e := placeEquivOfRingEquiv E σ
      specMap (MvPowerSeries.map (σ : ℂ →+* ℂ)) ≫ x₀₁ =
        specMap (MvPowerSeries.rename (R := ℂ) (Prod.map e.symm id)).toRingHom ≫ x₀₂) :
    let E' := WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding
    let e := placeEquivOfRingEquiv E σ
    ∃ (f₁ : (MvPowerSeries (InfinitePlace E × Unit) ℂ)ˣ)
      (f₂ : (MvPowerSeries (InfinitePlace E' × Unit) ℂ)ˣ)
      (g₁ : MvPowerSeries (InfinitePlace E × Unit) ℂ)
      (g₂ : MvPowerSeries (InfinitePlace E' × Unit) ℂ),
      f₁.val = (C₁.basis 0 j)⁻¹ • B₁ ∧
      f₂.val = (C₂.basis 0 j)⁻¹ • B₂ ∧
      MvPowerSeries.constantCoeff f₁.val = 1 ∧
      MvPowerSeries.constantCoeff f₂.val = 1 ∧
      f₁.val ^ 4 = g₁ * MvPowerSeries.rescale (fun _ ↦ (2 : ℂ)) f₁.val ∧
      f₂.val ^ 4 = g₂ * MvPowerSeries.rescale (fun _ ↦ (2 : ℂ)) f₂.val ∧
      g₁.map (σ : ℂ →+* ℂ) = g₂.rename (Prod.map e.symm id) ∧
      (ERH.PhysicalTransport.traceOneRatioPow 2 f₁ (fun p ↦ Φ p.1 (b : E))).val.map (σ : ℂ →+* ℂ) =
        (ERH.PhysicalTransport.traceOneRatioPow 2 f₂ (fun q ↦ Φ q.1 ((b : E) : E'))).val.rename
          (Prod.map e.symm id) := by
  let E' := WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding
  let e : InfinitePlace E ≃ InfinitePlace E' := placeEquivOfRingEquiv E σ
  let eU : InfinitePlace E × Unit ≃ InfinitePlace E' × Unit := Equiv.prodCongr e (Equiv.refl Unit)
  have hf₁_cc : MvPowerSeries.constantCoeff ((C₁.basis 0 j)⁻¹ • B₁) = 1 := by
    rw [constantCoeff_smul_mv', constantCoeff_eq_of_alongLine' (f := fun z ↦ C₁.basis z j) hB₁,
      inv_mul_cancel₀ (C₁.nonzero 0 j hj₁)]
  have hf₂_cc : MvPowerSeries.constantCoeff ((C₂.basis 0 j)⁻¹ • B₂) = 1 := by
    rw [constantCoeff_smul_mv', constantCoeff_eq_of_alongLine' (f := fun z ↦ C₂.basis z j) hB₂,
      inv_mul_cancel₀ (C₂.nonzero 0 j hj₂)]
  obtain ⟨f₁, hf₁_val⟩ := MvPowerSeries.isUnit_iff_constantCoeff.2 (hf₁_cc ▸ isUnit_one)
  obtain ⟨f₂, hf₂_val⟩ := MvPowerSeries.isUnit_iff_constantCoeff.2 (hf₂_cc ▸ isUnit_one)
  have hf₁0 : MvPowerSeries.constantCoeff f₁.val = 1 := hf₁_val.symm ▸ hf₁_cc
  have hf₂0 : MvPowerSeries.constantCoeff f₂.val = 1 := hf₂_val.symm ▸ hf₂_cc
  have hf₁_al (v : InfinitePlace E × Unit → ℂ) : New.MarkedFrame.alongLine v f₁.val =
      New.taylorAtZero (fun c : ℂ ↦ C₁.basis (c • ((fun p ↦ s₀ p.1) * v)) j / C₁.basis 0 j) := by
    rw [hf₁_val, MvPowerSeries.smul_eq_C_mul, map_mul, New.MarkedFrame.alongLine_C, hB₁ v,
      ← taylorAtZero_const_mul']
    congr 1; funext c; ring
  have hf₂_al (v : InfinitePlace E' × Unit → ℂ) : New.MarkedFrame.alongLine v f₂.val =
      New.taylorAtZero (fun c : ℂ ↦ C₂.basis (c • ((fun q ↦ t q.1) * v)) j / C₂.basis 0 j) := by
    rw [hf₂_val, MvPowerSeries.smul_eq_C_mul, map_mul, New.MarkedFrame.alongLine_C, hB₂ v,
      ← taylorAtZero_const_mul']
    congr 1; funext c; ring
  let idx_tr : ((Fin 4 → M.chart) × (Fin 2 → M.chart)) × (Fin 2 → M.chart) :=
    ((fun _ ↦ j, fun _ ↦ j), fun _ ↦ j)
  have htr_lands₁ : LandsIn (C₁.point 0) ((M.traceOneSquareBundle b_map c_map).opens idx_tr) :=
    landsIn_inf.2 ⟨landsIn_inf.2 ⟨(landsIn_iInf _).2 fun _ ↦ hj₁,
      (landsIn_iInf _).2 fun _ ↦ landsIn_preimage.2 (by simpa only [hb_pt₁, map_zero] using hj₁)⟩,
      (landsIn_iInf _).2 fun _ ↦ landsIn_preimage.2 (by simpa only [hc_pt₁, map_zero, add_zero] using hj₁)⟩
  have htr_lands₂ : LandsIn (C₂.point 0) ((M.traceOneSquareBundle b_map c_map).opens idx_tr) :=
    landsIn_inf.2 ⟨landsIn_inf.2 ⟨(landsIn_iInf _).2 fun _ ↦ hj₂,
      (landsIn_iInf _).2 fun _ ↦ landsIn_preimage.2 (by simpa only [hb_pt₂, map_zero] using hj₂)⟩,
      (landsIn_iInf _).2 fun _ ↦ landsIn_preimage.2 (by simpa only [hc_pt₂, map_zero, add_zero] using hj₂)⟩
  have h_tr := C₁.traceOneRatioPow_two_map_eq_rename σ C₂ b hb_tr hb_pt₁ hc_pt₁ hb_pt₂ hc_pt₂
    hW hj₁ hj₂ s₀ t f₁ hf₁_al f₂ hf₂_al x₀₁ x₀₂ (hx₀₁_lands _ htr_lands₁) (hx₀₂_lands _ htr_lands₂)
    hread₀₁ hread₀₂ hconj₀
  have hx₀₁_cub : LandsIn x₀₁ (((M.line.pow (2 ^ 2)).mul (M.line.pull (M.multiple 2)).inv).opens
      (fun _ ↦ j, j)) := hx₀₁_lands _ (C₁.frame_lands (N := 2) hj₁ (by simpa using hj₁))
  have hx₀₂_cub : LandsIn x₀₂ (((M.line.pow (2 ^ 2)).mul (M.line.pull (M.multiple 2)).inv).opens
      (fun _ ↦ j, j)) := hx₀₂_lands _ (C₂.frame_lands (N := 2) hj₂ (by simpa using hj₂))
  have hG0₁ : ∀ v, New.MarkedFrame.alongLine v B₁ = New.taylorAtZero (fun c : ℂ ↦
      (fockForm (InfinitePlace E × Unit)).thetaShift (realImage (-0)) (fun w ↦ C₁.basis w j)
        (c • ((fun p ↦ s₀ p.1) * v))) := fun v ↦ by
    simpa only [neg_zero, realImage_zero, thetaShift_zero_apply'] using hB₁ v
  have hG0₂ : ∀ v, New.MarkedFrame.alongLine v B₂ = New.taylorAtZero (fun c : ℂ ↦
      (fockForm (InfinitePlace E' × Unit)).thetaShift (realImage (-0)) (fun w ↦ C₂.basis w j)
        (c • ((fun q ↦ t q.1) * v))) := fun v ↦ by
    simpa only [neg_zero, realImage_zero, thetaShift_zero_apply'] using hB₂ v
  obtain ⟨-, hF₀₁_u, hcub₁_raw⟩ := signedCharts_normalized_shifted_pow_eq' C₁ 0 (N := 2) (by decide)
    (by simp) (by simpa only [neg_zero, realImage_zero] using hj₁) hj₁ s₀ B₁ B₁ hB₁ hG0₁ x₀₁
    hx₀₁_cub (fun {U} ↦ by simpa only [neg_zero, realImage_zero, add_zero] using hread₀₁ (U := U))
  obtain ⟨-, hF₀₂_u, hcub₂_raw⟩ := signedCharts_normalized_shifted_pow_eq' C₂ 0 (N := 2) (by decide)
    (by simp) (by simpa only [neg_zero, realImage_zero] using hj₂) hj₂ t B₂ B₂ hB₂ hG0₂ x₀₂
    hx₀₂_cub (fun {U} ↦ by simpa only [neg_zero, realImage_zero, add_zero] using hread₀₂ (U := U))
  obtain ⟨u₁, hu₁⟩ := hF₀₁_u
  obtain ⟨u₂, hu₂⟩ := hF₀₂_u
  simp only [neg_zero, realImage_zero, thetaShift_zero_apply', show (2 : ℕ) ^ 2 = 4 from rfl,
    Nat.cast_ofNat] at hcub₁_raw hcub₂_raw
  rw [← hf₁_val, ← hu₁] at hcub₁_raw
  rw [← hf₂_val, ← hu₂] at hcub₂_raw
  have hcub₁ : f₁.val ^ 4 = u₁⁻¹.val * MvPowerSeries.rescale (fun _ ↦ (2 : ℂ)) f₁.val := by
    calc f₁.val ^ 4 = u₁⁻¹.val * (f₁.val ^ 4 * u₁.val) := by
          rw [mul_left_comm, mul_comm u₁⁻¹.val, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
      _ = u₁⁻¹.val * MvPowerSeries.rescale (fun _ ↦ (2 : ℂ)) f₁.val := by rw [hcub₁_raw]
  have hcub₂ : f₂.val ^ 4 = u₂⁻¹.val * MvPowerSeries.rescale (fun _ ↦ (2 : ℂ)) f₂.val := by
    calc f₂.val ^ 4 = u₂⁻¹.val * (f₂.val ^ 4 * u₂.val) := by
          rw [mul_left_comm, mul_comm u₂⁻¹.val, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
      _ = u₂⁻¹.val * MvPowerSeries.rescale (fun _ ↦ (2 : ℂ)) f₂.val := by rw [hcub₂_raw]
  have hR₀_eq : u₁.val.map (σ : ℂ →+* ℂ) = u₂.val.rename eU.symm := by
    rw [hu₁, hu₂]
    exact normalized_map_eq_rename' σ eU
      (regular_map_eq_rename' σ eU ((M.cubical 2).1.1 (fun _ ↦ j, j)) hx₀₁_cub hx₀₂_cub hconj₀)
  have hg_eq : u₁⁻¹.val.map (σ : ℂ →+* ℂ) = u₂⁻¹.val.rename eU.symm := by
    have h1 : u₁⁻¹.val.map (σ : ℂ →+* ℂ) * u₂.val.rename eU.symm = 1 := by
      rw [← hR₀_eq, ← map_mul, show u₁⁻¹.val * u₁.val = 1 from congrArg Units.val (inv_mul_cancel u₁),
        map_one]
    have h2 : u₂.val.rename eU.symm * u₂⁻¹.val.rename eU.symm = 1 := by
      rw [← map_mul, show u₂.val * u₂⁻¹.val = 1 from congrArg Units.val (mul_inv_cancel u₂), map_one]
    exact left_inv_eq_right_inv h1 h2
  exact ⟨f₁, f₂, u₁⁻¹.val, u₂⁻¹.val, hf₁_val, hf₂_val, hf₁0, hf₂0, hcub₁, hcub₂, hg_eq, h_tr⟩

omit [NumberField K] in
private lemma exists_common_clear_nat'
    {E E' : Type} [Field E] [CMType E] [WeilData E] [Field E'] [CMType E'] [WeilData E']
    (γ : Unit → E) (γ' : Unit → E') :
    ∃ N : ℕ, 1 ≤ N ∧ (N : E) • (-γ) ∈ idealLattice E Unit ∧ (N : E') • (-γ') ∈ idealLattice E' Unit := by
  obtain ⟨N₁, hN₁, hl₁_0⟩ := exists_pos_nat_smul_neg_mem_idealLattice' (E := E) γ
  obtain ⟨N₂, hN₂, hl₂_0⟩ := exists_pos_nat_smul_neg_mem_idealLattice' (E := E') γ'
  refine ⟨N₁ * N₂, Nat.mul_pos hN₁ hN₂, ?_, ?_⟩
  · have heq : ((N₁ * N₂ : ℕ) : E) • (-γ) = N₂ • ((N₁ : E) • (-γ)) := by
      ext u; simp [mul_comm, mul_assoc, nsmul_eq_mul]
    rw [heq]; exact (idealLattice E Unit).nsmul_mem hl₁_0 N₂
  · have heq : ((N₁ * N₂ : ℕ) : E') • (-γ') = N₁ • ((N₂ : E') • (-γ')) := by
      ext u; simp [mul_assoc, nsmul_eq_mul]
    rw [heq]; exact (idealLattice E' Unit).nsmul_mem hl₂_0 N₁

omit [NumberField K] in
private lemma torsion_step_of_data'
    {E E' : Type} [Field E] [CMType E] [WeilData E] [Field E'] [CMType E'] [WeilData E']
    (σ : ℂ ≃+* ℂ) (e : InfinitePlace E ≃ InfinitePlace E')
    (C₁ : SignedCharts ι M E)
    (C₂ : SignedCharts (σ.toRingHom.comp ι) M E')
    {S : M.chart → PointFn M.X} (hS : M.line.IsSection S)
    {c₁ c₂ : ℂ} (hc₁_ne : c₁ ≠ 0) (hc₂_ne : c₂ ≠ 0)
    (hc₁_eq : c₁ • Space.entireTheta (stdSpace E Unit).vacElem = C₁.sectionFunction S)
    (hc₂_eq : c₂ • Space.entireTheta (stdSpace E' Unit).vacElem = C₂.sectionFunction S)
    (s₀ : InfinitePlace E → ℂ) (t : InfinitePlace E' → ℂ)
    {β_ad : 𝔸f E →+ 𝔸f E'}
    {j : M.chart} (hj₁ : LandsIn (C₁.point 0) (M.line.opens j))
    (hj₂ : LandsIn (C₂.point 0) (M.line.opens j))
    {B₁ : MvPowerSeries (InfinitePlace E × Unit) ℂ}
    {B₂ : MvPowerSeries (InfinitePlace E' × Unit) ℂ}
    (hB₁ : ∀ v, New.MarkedFrame.alongLine v B₁ =
      New.taylorAtZero (fun c : ℂ ↦ C₁.basis (c • ((fun p ↦ s₀ p.1) * v)) j))
    (hB₂ : ∀ v, New.MarkedFrame.alongLine v B₂ =
      New.taylorAtZero (fun c : ℂ ↦ C₂.basis (c • ((fun q ↦ t q.1) * v)) j))
    {f₁ : (MvPowerSeries (InfinitePlace E × Unit) ℂ)ˣ}
    {f₂ : (MvPowerSeries (InfinitePlace E' × Unit) ℂ)ˣ}
    (hf₁_val : f₁.val = (C₁.basis 0 j)⁻¹ • B₁)
    (hf₂_val : f₂.val = (C₂.basis 0 j)⁻¹ • B₂)
    (γ : Unit → E) (γ' : Unit → E')
    (N : ℕ) (hN : 1 ≤ N)
    (hl₁ : (N : E) • (-γ) ∈ idealLattice E Unit)
    (hl₂ : (N : E') • (-γ') ∈ idealLattice E' Unit)
    (i : M.chart)
    (hi₁ : LandsIn (C₁.point (realImage (-γ))) (M.line.opens i))
    (hi₂ : LandsIn (C₂.point (realImage (-γ'))) (M.line.opens i))
    (hpt_γ : specMap σ.toRingHom ≫ C₁.point (realImage (-γ)) = C₂.point (realImage (-γ')))
    (G₁ : MvPowerSeries (InfinitePlace E × Unit) ℂ)
    (G₂ : MvPowerSeries (InfinitePlace E' × Unit) ℂ)
    (hG₁ : ∀ v, New.MarkedFrame.alongLine v G₁ = New.taylorAtZero (fun c : ℂ ↦
      (fockForm (InfinitePlace E × Unit)).thetaShift (realImage (-γ)) (fun w ↦ C₁.basis w i)
        (c • ((fun p ↦ s₀ p.1) * v))))
    (hG₂ : ∀ v, New.MarkedFrame.alongLine v G₂ = New.taylorAtZero (fun c : ℂ ↦
      (fockForm (InfinitePlace E' × Unit)).thetaShift (realImage (-γ')) (fun w ↦ C₂.basis w i)
        (c • ((fun q ↦ t q.1) * v))))
    (xγ₁ : Spec (CommRingCat.of (MvPowerSeries (InfinitePlace E × Unit) ℂ)) ⟶ M.X)
    (xγ₂ : Spec (CommRingCat.of (MvPowerSeries (InfinitePlace E' × Unit) ℂ)) ⟶ M.X)
    (hT₁ : New.MarkedFrame.IsTaylorPoint (fun w ↦ C₁.point ((fun p ↦ s₀ p.1) * w + realImage (-γ))) xγ₁)
    (hT₂ : New.MarkedFrame.IsTaylorPoint (fun w ↦ C₂.point ((fun q ↦ t q.1) * w + realImage (-γ'))) xγ₂)
    (hconj_γ : specMap (MvPowerSeries.map (σ : ℂ →+* ℂ)) ≫ xγ₁ =
      specMap (MvPowerSeries.rename (R := ℂ) (Prod.map e.symm id)).toRingHom ≫ xγ₂)
    (hphase : SignedCharts.translatedLinePhase σ C₁ C₂ (-γ) (-γ') =
      (stdLattice.selfDualAddChar E'
        (stdLattice.half * star (β_ad ∘ finiteImage γ - finiteImage γ') ⬝ᵥ finiteImage γ') : ℂ)⁻¹ *
        (stdLattice.semichar (β_ad ∘ finiteImage γ - finiteImage γ'))⁻¹) :
    ∃ (B : MvPowerSeries (InfinitePlace E × Unit) ℂ)
      (B' : MvPowerSeries (InfinitePlace E' × Unit) ℂ)
      (F : MvPowerSeries (InfinitePlace E × Unit) ℂ)
      (F' : MvPowerSeries (InfinitePlace E' × Unit) ℂ)
      (S₁ : MvPowerSeries (InfinitePlace E × Unit) ℂ)
      (S₂ : MvPowerSeries (InfinitePlace E' × Unit) ℂ)
      (val val' : ℂ),
      MvPowerSeries.constantCoeff B = 1 ∧
      MvPowerSeries.constantCoeff B' = 1 ∧
      IsUnit F ∧
      F.map (σ : ℂ →+* ℂ) = F'.rename (Prod.map e.symm id) ∧
      B ^ (N ^ 2) * F = MvPowerSeries.rescale (fun _ ↦ (N : ℂ)) f₁.val ∧
      B' ^ (N ^ 2) * F' = MvPowerSeries.rescale (fun _ ↦ (N : ℂ)) f₂.val ∧
      S₁.map (σ : ℂ →+* ℂ) = S₂.rename (Prod.map e.symm id) ∧
      (stdSpace E Unit).jetSeriesPi s₀
        ((stdSpace E Unit).ϱ (finVec (finiteImage γ)) (stdSpace E Unit).vacElem) =
        val • (B * S₁) ∧
      (stdSpace E' Unit).jetSeriesPi t
        ((stdSpace E' Unit).ϱ (finVec (finiteImage γ')) (stdSpace E' Unit).vacElem) =
        val' • (B' * S₂) ∧
      σ val = ((σ c₁)⁻¹ * c₂) *
        ((stdLattice.selfDualAddChar E'
          (stdLattice.half * star (β_ad ∘ finiteImage γ - finiteImage γ') ⬝ᵥ finiteImage γ') : ℂ)⁻¹ *
          (stdLattice.semichar (β_ad ∘ finiteImage γ - finiteImage γ'))⁻¹) * val' := by
  let eU : InfinitePlace E × Unit ≃ InfinitePlace E' × Unit := Equiv.prodCongr e (Equiv.refl Unit)
  have hread_γ₁ : New.MarkedFrame.ReadsMarkedGerms
      (fun w ↦ C₁.point (w + realImage (-γ))) (fun p ↦ s₀ p.1) xγ₁ := by
    intro U g hg h0 _ v
    have h0' : LandsIn (C₁.point ((fun p ↦ s₀ p.1) * 0 + realImage (-γ))) U := by simpa using h0
    refine ((hT₁ h0').2 g hg v).trans (congrArg New.taylorAtZero (funext fun c ↦ ?_))
    have hmul : (fun p : InfinitePlace E × Unit ↦ s₀ p.1) * (c • v) =
        c • ((fun p ↦ s₀ p.1) * v) := by
      ext p; simp [Pi.mul_apply, Pi.smul_apply]; ring
    dsimp only; rw [hmul]
  have hread_γ₂ : New.MarkedFrame.ReadsMarkedGerms
      (fun w ↦ C₂.point (w + realImage (-γ'))) (fun q ↦ t q.1) xγ₂ := by
    intro U g hg h0 _ v
    have h0' : LandsIn (C₂.point ((fun q ↦ t q.1) * 0 + realImage (-γ'))) U := by simpa using h0
    refine ((hT₂ h0').2 g hg v).trans (congrArg New.taylorAtZero (funext fun c ↦ ?_))
    have hmul : (fun q : InfinitePlace E' × Unit ↦ t q.1) * (c • v) =
        c • ((fun q ↦ t q.1) * v) := by
      ext q; simp [Pi.mul_apply, Pi.smul_apply]; ring
    dsimp only; rw [hmul]
  have hxS₁ : LandsIn xγ₁ (M.line.opens i) := (hT₁ (by simpa only [mul_zero, zero_add] using hi₁)).1
  have hxS₂ : LandsIn xγ₂ (M.line.opens i) := (hT₂ (by simpa only [mul_zero, zero_add] using hi₂)).1
  have hptN₁ : C₁.point (N • realImage (-γ)) = C₁.point 0 := by
    have hreal : realImage ((N : E) • (-γ)) = N • realImage (-γ) := by
      rw [← cmDiag_realImage (N : E) (-γ)]; ext p; simp [nsmul_eq_mul]
    rw [← hreal]; change (C₁.expMap _).left = (C₁.expMap 0).left; rw [C₁.period _ hl₁, map_zero]
  have hptN₂ : C₂.point (N • realImage (-γ')) = C₂.point 0 := by
    have hreal : realImage ((N : E') • (-γ')) = N • realImage (-γ') := by
      rw [← cmDiag_realImage (N : E') (-γ')]; ext p; simp [nsmul_eq_mul]
    rw [← hreal]; change (C₂.expMap _).left = (C₂.expMap 0).left; rw [C₂.period _ hl₂, map_zero]
  have hxF₁ : LandsIn xγ₁ (((M.line.pow (N ^ 2)).mul (M.line.pull (M.multiple N)).inv).opens
      (fun _ ↦ i, j)) :=
    (hT₁ (by simpa only [mul_zero, zero_add] using C₁.frame_lands hi₁ (hptN₁ ▸ hj₁))).1
  have hxF₂ : LandsIn xγ₂ (((M.line.pow (N ^ 2)).mul (M.line.pull (M.multiple N)).inv).opens
      (fun _ ↦ i, j)) :=
    (hT₂ (by simpa only [mul_zero, zero_add] using C₂.frame_lands hi₂ (hptN₂ ▸ hj₂))).1
  obtain ⟨hB₁0, hF₁_u, hpow₁⟩ := signedCharts_normalized_shifted_pow_eq' C₁ γ hN hl₁ hi₁ hj₁ s₀
    B₁ G₁ hB₁ hG₁ xγ₁ hxF₁ hread_γ₁
  obtain ⟨hB₂0, _, hpow₂⟩ := signedCharts_normalized_shifted_pow_eq' C₂ γ' hN hl₂ hi₂ hj₂ t
    B₂ G₂ hB₂ hG₂ xγ₂ hxF₂ hread_γ₂
  rw [← hf₁_val] at hpow₁
  rw [← hf₂_val] at hpow₂
  have hF_eq : ((MvPowerSeries.constantCoeff (M.frame N (fun _ ↦ i, j) _ xγ₁))⁻¹ •
        M.frame N (fun _ ↦ i, j) _ xγ₁).map (σ : ℂ →+* ℂ) =
      ((MvPowerSeries.constantCoeff (M.frame N (fun _ ↦ i, j) _ xγ₂))⁻¹ •
        M.frame N (fun _ ↦ i, j) _ xγ₂).rename (Prod.map e.symm id) :=
    normalized_map_eq_rename' σ eU
      (regular_map_eq_rename' σ eU ((M.cubical N).1.1 (fun _ ↦ i, j)) hxF₁ hxF₂ hconj_γ)
  have hS_eq : (S i _ xγ₁).map (σ : ℂ →+* ℂ) = (S i _ xγ₂).rename (Prod.map e.symm id) :=
    regular_map_eq_rename' σ eU (hS.1 i) hxS₁ hxS₂ hconj_γ
  let g₁0 := (fockForm (InfinitePlace E × Unit)).thetaShift (realImage (-γ)) (fun w ↦ C₁.basis w i) 0
  let g₂0 := (fockForm (InfinitePlace E' × Unit)).thetaShift (realImage (-γ')) (fun w ↦ C₂.basis w i) 0
  have hg₁0_ne : g₁0 ≠ 0 := by
    change Complex.exp _ * C₁.basis (0 + realImage (-γ)) i ≠ 0
    rw [zero_add]; exact mul_ne_zero (Complex.exp_ne_zero _) (C₁.nonzero _ i hi₁)
  have hg₂0_ne : g₂0 ≠ 0 := by
    change Complex.exp _ * C₂.basis (0 + realImage (-γ')) i ≠ 0
    rw [zero_add]; exact mul_ne_zero (Complex.exp_ne_zero _) (C₂.nonzero _ i hi₂)
  have hJ₁ : (stdSpace E Unit).jetSeriesPi s₀
      ((stdSpace E Unit).ϱ (finVec (finiteImage γ)) (stdSpace E Unit).vacElem) =
      (c₁⁻¹ * g₁0) • ((g₁0⁻¹ • G₁) * S i _ xγ₁) := by
    have hmul := signedCharts_shifted_section_series_eq' C₁ hS hc₁_eq.symm γ hi₁ s₀ G₁ hG₁ xγ₁ hxS₁ hread_γ₁
    rw [smul_mul_assoc, smul_smul, mul_assoc, mul_inv_cancel₀ hg₁0_ne, mul_one, hmul, smul_smul,
      inv_mul_cancel₀ hc₁_ne, one_smul]
  have hJ₂ : (stdSpace E' Unit).jetSeriesPi t
      ((stdSpace E' Unit).ϱ (finVec (finiteImage γ')) (stdSpace E' Unit).vacElem) =
      (c₂⁻¹ * g₂0) • ((g₂0⁻¹ • G₂) * S i _ xγ₂) := by
    have hmul := signedCharts_shifted_section_series_eq' C₂ hS hc₂_eq.symm γ' hi₂ t G₂ hG₂ xγ₂ hxS₂ hread_γ₂
    rw [smul_mul_assoc, smul_smul, mul_assoc, mul_inv_cancel₀ hg₂0_ne, mul_one, hmul, smul_smul,
      inv_mul_cancel₀ hc₂_ne, one_smul]
  have hg₁_read : g₁0 = C₁.basisReading (-γ) i := by
    simp [g₁0, SignedCharts.basisReading, ratShift, RealComplexForm.thetaShift_apply]
  have hg₂_read : g₂0 = C₂.basisReading (-γ') i := by
    simp [g₂0, SignedCharts.basisReading, ratShift, RealComplexForm.thetaShift_apply]
  have hscalar : σ g₁0 =
      ((stdLattice.selfDualAddChar E'
        (stdLattice.half * star (β_ad ∘ finiteImage γ - finiteImage γ') ⬝ᵥ finiteImage γ') : ℂ)⁻¹ *
        (stdLattice.semichar (β_ad ∘ finiteImage γ - finiteImage γ'))⁻¹) * g₂0 := by
    have hdiv := SignedCharts.translatedLinePhase_eq_div σ C₁ C₂ (-γ) (-γ') hpt_γ hi₁
    rw [hphase] at hdiv
    rw [hg₁_read, hg₂_read]
    exact ((eq_div_iff (C₂.basisReading_ne_zero (-γ') hi₂)).1 hdiv).symm
  refine ⟨g₁0⁻¹ • G₁, g₂0⁻¹ • G₂,
    (MvPowerSeries.constantCoeff (M.frame N (fun _ ↦ i, j) _ xγ₁))⁻¹ • M.frame N (fun _ ↦ i, j) _ xγ₁,
    (MvPowerSeries.constantCoeff (M.frame N (fun _ ↦ i, j) _ xγ₂))⁻¹ • M.frame N (fun _ ↦ i, j) _ xγ₂,
    S i _ xγ₁, S i _ xγ₂, c₁⁻¹ * g₁0, c₂⁻¹ * g₂0,
    hB₁0, hB₂0, hF₁_u, hF_eq, hpow₁, hpow₂, hS_eq, hJ₁, hJ₂, ?_⟩
  rw [map_mul, map_inv₀, hscalar]
  have hmul_cancel (a b p y : ℂ) (hb : b ≠ 0) : a⁻¹ * (p * y) = (a⁻¹ * b) * p * (b⁻¹ * y) := by
    calc a⁻¹ * (p * y) = a⁻¹ * p * ((b * b⁻¹) * y) := by rw [mul_inv_cancel₀ hb, one_mul]; ring
      _ = (a⁻¹ * b) * p * (b⁻¹ * y) := by ring
  exact hmul_cancel (σ c₁) c₂ _ _ hc₂_ne

omit [NumberField K] in
private lemma torsion_step_of_origin_conj'
    {E E' : Type} [Field E] [CMType E] [WeilData E] [Field E'] [CMType E'] [WeilData E']
    (σ : ℂ ≃+* ℂ) (e : InfinitePlace E ≃ InfinitePlace E')
    (C₁ : SignedCharts ι M E)
    (C₂ : SignedCharts (σ.toRingHom.comp ι) M E')
    {S : M.chart → PointFn M.X} (hS : M.line.IsSection S)
    {c₁ c₂ : ℂ} (hc₁_ne : c₁ ≠ 0) (hc₂_ne : c₂ ≠ 0)
    (hc₁_eq : c₁ • Space.entireTheta (stdSpace E Unit).vacElem = C₁.sectionFunction S)
    (hc₂_eq : c₂ • Space.entireTheta (stdSpace E' Unit).vacElem = C₂.sectionFunction S)
    (s₀ : InfinitePlace E → ℂ) (t : InfinitePlace E' → ℂ)
    {β_ad : 𝔸f E →+ 𝔸f E'}
    {j : M.chart} (hj₁ : LandsIn (C₁.point 0) (M.line.opens j))
    (hj₂ : LandsIn (C₂.point 0) (M.line.opens j))
    {B₁ : MvPowerSeries (InfinitePlace E × Unit) ℂ}
    {B₂ : MvPowerSeries (InfinitePlace E' × Unit) ℂ}
    (hB₁ : ∀ v, New.MarkedFrame.alongLine v B₁ =
      New.taylorAtZero (fun c : ℂ ↦ C₁.basis (c • ((fun p ↦ s₀ p.1) * v)) j))
    (hB₂ : ∀ v, New.MarkedFrame.alongLine v B₂ =
      New.taylorAtZero (fun c : ℂ ↦ C₂.basis (c • ((fun q ↦ t q.1) * v)) j))
    {f₁ : (MvPowerSeries (InfinitePlace E × Unit) ℂ)ˣ}
    {f₂ : (MvPowerSeries (InfinitePlace E' × Unit) ℂ)ˣ}
    (hf₁_val : f₁.val = (C₁.basis 0 j)⁻¹ • B₁)
    (hf₂_val : f₂.val = (C₂.basis 0 j)⁻¹ • B₂)
    {x₀₁ : Spec (CommRingCat.of (MvPowerSeries (InfinitePlace E × Unit) ℂ)) ⟶ M.X}
    {x₀₂ : Spec (CommRingCat.of (MvPowerSeries (InfinitePlace E' × Unit) ℂ)) ⟶ M.X}
    (hx₀₁ : New.MarkedFrame.IsTaylorPoint (fun w ↦ C₁.point ((fun p ↦ s₀ p.1) * w)) x₀₁)
    (hx₀₂ : New.MarkedFrame.IsTaylorPoint (fun w ↦ C₂.point ((fun q ↦ t q.1) * w)) x₀₂)
    (hconj₀ : specMap (MvPowerSeries.map (σ : ℂ →+* ℂ)) ≫ x₀₁ =
      specMap (MvPowerSeries.rename (R := ℂ) (Prod.map e.symm id)).toRingHom ≫ x₀₂)
    (γ : Unit → E) (γ' : Unit → E')
    (hpt_γ : specMap σ.toRingHom ≫ C₁.point (realImage (-γ)) = C₂.point (realImage (-γ')))
    (hphase : SignedCharts.translatedLinePhase σ C₁ C₂ (-γ) (-γ') =
      (stdLattice.selfDualAddChar E'
        (stdLattice.half * star (β_ad ∘ finiteImage γ - finiteImage γ') ⬝ᵥ finiteImage γ') : ℂ)⁻¹ *
        (stdLattice.semichar (β_ad ∘ finiteImage γ - finiteImage γ'))⁻¹) :
    ∃ (N : ℕ) (_ : N ≠ 0)
      (B : MvPowerSeries (InfinitePlace E × Unit) ℂ)
      (B' : MvPowerSeries (InfinitePlace E' × Unit) ℂ)
      (F : MvPowerSeries (InfinitePlace E × Unit) ℂ)
      (F' : MvPowerSeries (InfinitePlace E' × Unit) ℂ)
      (S₁ : MvPowerSeries (InfinitePlace E × Unit) ℂ)
      (S₂ : MvPowerSeries (InfinitePlace E' × Unit) ℂ)
      (val val' : ℂ),
      MvPowerSeries.constantCoeff B = 1 ∧
      MvPowerSeries.constantCoeff B' = 1 ∧
      IsUnit F ∧
      F.map (σ : ℂ →+* ℂ) = F'.rename (Prod.map e.symm id) ∧
      B ^ (N ^ 2) * F = MvPowerSeries.rescale (fun _ ↦ (N : ℂ)) f₁.val ∧
      B' ^ (N ^ 2) * F' = MvPowerSeries.rescale (fun _ ↦ (N : ℂ)) f₂.val ∧
      S₁.map (σ : ℂ →+* ℂ) = S₂.rename (Prod.map e.symm id) ∧
      (stdSpace E Unit).jetSeriesPi s₀
        ((stdSpace E Unit).ϱ (finVec (finiteImage γ)) (stdSpace E Unit).vacElem) =
        val • (B * S₁) ∧
      (stdSpace E' Unit).jetSeriesPi t
        ((stdSpace E' Unit).ϱ (finVec (finiteImage γ')) (stdSpace E' Unit).vacElem) =
        val' • (B' * S₂) ∧
      σ val = ((σ c₁)⁻¹ * c₂) *
        ((stdLattice.selfDualAddChar E'
          (stdLattice.half * star (β_ad ∘ finiteImage γ - finiteImage γ') ⬝ᵥ finiteImage γ') : ℂ)⁻¹ *
          (stdLattice.semichar (β_ad ∘ finiteImage γ - finiteImage γ'))⁻¹) * val' := by
  obtain ⟨i, hi₁⟩ := M.line.exists_landsIn (C₁.point (realImage (-γ)))
  have hi₂ : LandsIn (C₂.point (realImage (-γ'))) (M.line.opens i) := hpt_γ ▸ hi₁.comp _
  obtain ⟨N, hN, hl₁, hl₂⟩ := exists_common_clear_nat' (E := E) (E' := E') γ γ'
  obtain ⟨G₁, hG₁⟩ := C₁.exists_thetaShift_basis_mvPowerSeries γ hi₁ s₀
  obtain ⟨G₂, hG₂⟩ := C₂.exists_thetaShift_basis_mvPowerSeries γ' hi₂ t
  obtain ⟨xγ₁, xγ₂, hT₁, hT₂, hconj_γ⟩ :=
    translate_isTaylorPoint_and_conj' σ e C₁ C₂ s₀ t hx₀₁ hx₀₂ hconj₀
      (realImage (-γ)) (realImage (-γ')) hpt_γ
  exact ⟨N, by omega, torsion_step_of_data' σ e C₁ C₂ hS hc₁_ne hc₂_ne hc₁_eq hc₂_eq s₀ t
    hj₁ hj₂ hB₁ hB₂ hf₁_val hf₂_val γ γ' N hN hl₁ hl₂ i hi₁ hi₂ hpt_γ
    G₁ G₂ hG₁ hG₂ xγ₁ xγ₂ hT₁ hT₂ hconj_γ hphase⟩

/-- **Zero-boilerplate zero-order-to-labelled-jet extension on conjugate `SignedCharts` (`EF-PLAN-002 · C-CONJ-JETS`):**
From ONLY:
1. Two conjugate `SignedCharts` `C₁` (at `ι`) and `C₂` (at `σ ∘ ι`) on the SAME polarized cubical
   model `M` over `Spec (𝓞 K)` with an existentially chosen `W : WeilData E'` and continuous
   `β_ad : 𝔸f E →+ 𝔸f E'` preserving `stdLattice`, `selfDualAddChar`, and `semichar`;
2. ONE global algebraic trace-one square frame `W_tr` for a non-resonant `b : 𝓞 E` (`b + star b = 1`,
   `∀ p q, Φ p b + Φ q b ≠ 1`);
3. A global section `S` nonzero on both fibres;
4. First-order origin tangent matching (`trunc 2` on `ℕ`-rays); AND
5. Zero-order torsion-centre and finite-phase matching (`translatedLinePhase`),

automatically constructs ALL multivariate origin/translated formal points, ALL normalized cubical
and trace-one frames, and proves ALL-order, ALL-adelic labelled jet conjugation
`∀ x : Unit → 𝔸f E, Space.IsJetConjugateToPi σ e s₀ t (V.ϱ (finVec x) vac) (V'.ϱ (finVec (β_ad ∘ x)) (c • vac'))`
with `c ≠ 0` — **ZERO `B₁/B₂/G₁/G₂/x₀/xγ/hread/hR₀/hQ_eq/hS_eq/h_rosati/hq`, ZERO `A × A`,
ZERO `uniformGaussianRate`, ZERO bottom-field descent!** -/
theorem SignedCharts.exists_isJetConjugateToPi_of_firstOrder_traceOne_and_divisionPhases
    {E : Type} [Field E] [CMType E] [WeilData E]
    (σ : ℂ ≃+* ℂ)
    [WeilData (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding)]
    (C₁ : SignedCharts ι M E)
    (C₂ : SignedCharts (σ.toRingHom.comp ι) M
      (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding))
    (b : 𝓞 E) (hb_tr : b + star b = 1)
    (hb_nonres : ∀ p q : InfinitePlace E, Φ p (b : E) + Φ q (b : E) ≠ 1)
    {b_map c_map : M.X ⟶ M.X}
    (hb_pt₁ : ∀ z, C₁.point z ≫ b_map = C₁.point (cmActionFock E Unit b z))
    (hc_pt₁ : ∀ z, C₁.point z ≫ c_map = C₁.point (z + cmActionFock E Unit b z))
    (hb_pt₂ : ∀ z, C₂.point z ≫ b_map =
      C₂.point (cmActionFock (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding) Unit
        ⟨(b : E), b.2⟩ z))
    (hc_pt₂ : ∀ z, C₂.point z ≫ c_map =
      C₂.point (z + cmActionFock (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding) Unit
        ⟨(b : E), b.2⟩ z))
    {W_tr : ((Fin 4 → M.chart) × (Fin 2 → M.chart)) × (Fin 2 → M.chart) → PointFn M.X}
    (hW : (M.traceOneSquareBundle b_map c_map).IsFrame W_tr)
    {S : M.chart → PointFn M.X} (hS : M.line.IsSection S)
    (hS₁_ne : C₁.sectionFunction S ≠ 0) (hS₂_ne : C₂.sectionFunction S ≠ 0)
    (s₀ : InfinitePlace E → ℂ)
    (t : InfinitePlace (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding) → ℂ)
    {β_ad : 𝔸f E →+ 𝔸f (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding)}
    (hβ_mem : ∀ {u : Unit → 𝔸f E}, u ∈ stdLattice E Unit →
      β_ad ∘ u ∈ stdLattice (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding) Unit)
    (h_semi : ∀ {u : Unit → 𝔸f E}, u ∈ stdLattice E Unit →
      σ (stdLattice.semichar u) = stdLattice.semichar (β_ad ∘ u))
    (h_cocycle : ∀ x y : Unit → 𝔸f E,
      σ (stdLattice.selfDualAddChar E (stdLattice.half * star y ⬝ᵥ x)) =
        stdLattice.selfDualAddChar (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding)
          (stdLattice.half * star (β_ad ∘ y) ⬝ᵥ (β_ad ∘ x)))
    (h_first :
      let E' := WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding
      let e : InfinitePlace E ≃ InfinitePlace E' := placeEquivOfRingEquiv E σ
      ∀ (n : InfinitePlace E × Unit → ℕ) (t₁ t₂),
        IsTaylorArc (fun z : ℂ ↦ C₁.point (z • ((fun p ↦ s₀ p.1) * fun p ↦ (n p : ℂ)))) t₁ →
        IsTaylorArc (fun z : ℂ ↦ C₂.point (z • ((fun q ↦ t q.1) * fun q ↦ (n (e.symm q.1, q.2) : ℂ)))) t₂ →
        specMap (FormalRay.trunc 2) ≫ specMap (PowerSeries.map σ.toRingHom) ≫ t₁ =
          specMap (FormalRay.trunc 2) ≫ t₂)
    (h_phases :
      let E' := WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding
      ∀ γ : Unit → E, ∃ γ' : Unit → E',
        let u := β_ad ∘ finiteImage γ - finiteImage γ'
        u ∈ stdLattice E' Unit ∧
        specMap σ.toRingHom ≫ C₁.point (realImage (-γ)) = C₂.point (realImage (-γ')) ∧
        SignedCharts.translatedLinePhase σ C₁ C₂ (-γ) (-γ') =
          (stdLattice.selfDualAddChar E' (stdLattice.half * star u ⬝ᵥ finiteImage γ') : ℂ)⁻¹ *
            (stdLattice.semichar u)⁻¹) :
    let E' := WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding
    let e : InfinitePlace E ≃ InfinitePlace E' := placeEquivOfRingEquiv E σ
    ∃ c : ℂ, c ≠ 0 ∧
      ∀ x : Unit → 𝔸f E,
        Space.IsJetConjugateToPi (σ : ℂ →+* ℂ) e s₀ t
          ((stdSpace E Unit).ϱ (finVec x) (stdSpace E Unit).vacElem)
          ((stdSpace E' Unit).ϱ (finVec (β_ad ∘ x)) (c • (stdSpace E' Unit).vacElem)) := by
  let E' := WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding
  let e : InfinitePlace E ≃ InfinitePlace E' := placeEquivOfRingEquiv E σ
  let eU : InfinitePlace E × Unit ≃ InfinitePlace E' × Unit := Equiv.prodCongr e (Equiv.refl Unit)
  -- Step 1: Origin formal points & all-order conjugation from 1st-order `h_first` + doubling
  obtain ⟨x₀₁, hx₀₁_raw, hx₀₁_lands, hread₀₁_raw⟩ := C₁.exists_isTaylorPoint_shifted 0 s₀
  obtain ⟨x₀₂, hx₀₂_raw, hx₀₂_lands, hread₀₂_raw⟩ := C₂.exists_isTaylorPoint_shifted 0 t
  have hx₀₁ : New.MarkedFrame.IsTaylorPoint (fun w ↦ C₁.point ((fun p ↦ s₀ p.1) * w)) x₀₁ :=
    fun {U} hU ↦ by simpa only [add_zero] using hx₀₁_raw (U := U) (by simpa only [add_zero] using hU)
  have hx₀₂ : New.MarkedFrame.IsTaylorPoint (fun w ↦ C₂.point ((fun q ↦ t q.1) * w)) x₀₂ :=
    fun {U} hU ↦ by simpa only [add_zero] using hx₀₂_raw (U := U) (by simpa only [add_zero] using hU)
  have hread₀₁ : New.MarkedFrame.ReadsMarkedGerms C₁.point (fun p ↦ s₀ p.1) x₀₁ :=
    fun {U} ↦ by simpa only [add_zero] using hread₀₁_raw (U := U)
  have hread₀₂ : New.MarkedFrame.ReadsMarkedGerms C₂.point (fun q ↦ t q.1) x₀₂ :=
    fun {U} ↦ by simpa only [add_zero] using hread₀₂_raw (U := U)
  have h0 : specMap (σ : ℂ →+* ℂ) ≫ C₁.point 0 = C₂.point 0 := by
    rw [signedCharts_point_zero_eq' C₁, signedCharts_point_zero_eq' C₂, ← Category.assoc,
      ← Spec.map_comp]
    rfl
  have hconj₀ : specMap (MvPowerSeries.map (σ : ℂ →+* ℂ)) ≫ x₀₁ =
      specMap (MvPowerSeries.rename (R := ℂ) eU.symm).toRingHom ≫ x₀₂ :=
    origin_isTaylorPoint_conj_of_firstOrder' σ C₁ C₂ s₀ t hx₀₁ hx₀₂ h0 h_first
  obtain ⟨j, hj₁⟩ := M.line.exists_landsIn (C₁.point 0)
  have hj₂ : LandsIn (C₂.point 0) (M.line.opens j) := h0 ▸ hj₁.comp _
  obtain ⟨B₁, hB₁⟩ := C₁.exists_basis_mvPowerSeries hj₁ s₀
  obtain ⟨B₂, hB₂⟩ := C₂.exists_basis_mvPowerSeries hj₂ t
  obtain ⟨f₁, f₂, g₁, g₂, hf₁_val, hf₂_val, hf₁0, hf₂0, hcub₁, hcub₂, hg_eq, h_tr⟩ :=
    origin_cubical_and_traceOne_of_firstOrder' σ C₁ C₂ b hb_tr hb_pt₁ hc_pt₁ hb_pt₂ hc_pt₂
      hW s₀ t hj₁ hj₂ hB₁ hB₂ hx₀₁_lands hx₀₂_lands hread₀₁ hread₀₂ hconj₀
  obtain ⟨c₁, hc₁_eq⟩ := (stdSpace E Unit).isThetaFunction_iff.1 (C₁.isThetaFunction hS)
  obtain ⟨c₂, hc₂_eq⟩ := (stdSpace E' Unit).isThetaFunction_iff.1 (C₂.isThetaFunction hS)
  have hc₁_ne : c₁ ≠ 0 := fun h0 ↦ hS₁_ne (by rw [← hc₁_eq, h0, zero_smul])
  have hc₂_ne : c₂ ≠ 0 := fun h0 ↦ hS₂_ne (by rw [← hc₂_eq, h0, zero_smul])
  refine ⟨(σ c₁)⁻¹ * c₂,
    mul_ne_zero (inv_ne_zero ((map_ne_zero (σ : ℂ →+* ℂ)).2 hc₁_ne)) hc₂_ne, ?_⟩
  refine ERH.PhysicalTransport.isJetConjugateToPi_finVec_of_zeroOrder_and_cubicalTraceOne
    (stdSpace E Unit) (stdSpace E' Unit) (σ := σ) (e := e) (s₀ := s₀) (t := t) (β_ad := β_ad)
    hβ_mem h_semi h_cocycle 2 (by decide) f₁ f₂ hf₁0 hf₂0 hcub₁ hcub₂ hg_eq
    (β := fun p : InfinitePlace E × Unit ↦ Φ p.1 (b : E))
    (β' := fun q : InfinitePlace E' × Unit ↦ Φ q.1 ((b : E) : E'))
    (fun p ↦ CMType.conjBy_Phi σ p.1 (b : E))
    (fun p q ↦ hb_nonres p.1 q.1) h_tr fun γ ↦ ?_
  obtain ⟨γ', hu', hpt_γ, hphase⟩ := h_phases γ
  exact ⟨γ', hu', torsion_step_of_origin_conj' σ e C₁ C₂ hS hc₁_ne hc₂_ne hc₁_eq hc₂_eq
    s₀ t hj₁ hj₂ hB₁ hB₂ hf₁_val hf₂_val hx₀₁ hx₀₂ hconj₀ γ γ' hpt_γ hphase⟩

/-- **`HasTraceOnePicardLaw` specialization of `exists_isJetConjugateToPi_of_firstOrder_traceOne_and_divisionPhases`:**
Automatically descends `HasTraceOnePicardLaw` (`powers.1` on the flagship endpoint) to a global
algebraic trace-one square frame over `Spec (𝓞 K)` via `exists_traceOneSquare_frame_of_hasTraceOnePicardLaw`,
discharging `b = traceOneStarInt E`, `hb_tr`, `hb_nonres`, and `W_tr` unconditionally! -/
theorem SignedCharts.exists_isJetConjugateToPi_of_hasTraceOnePicardLaw_firstOrder_and_divisionPhases
    {E : Type} [Field E] [CMType E] [WeilData E]
    (σ : ℂ ≃+* ℂ)
    [WeilData (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding)]
    [New.ModuleObj (𝓞 E) M.group]
    (u : New.Uniformisation ((Over.pullback (complexBase ι)).obj M.group)
      (InfinitePlace E × Unit → ℂ))
    (heq_u : ∀ z,
      let base := New.Variety.isGroupBaseChange_counit (O := 𝓞 E) (complexBase ι) (A := M.group)
      let c := (Over.mapPullbackAdj (complexBase ι)).counit.app M.group
      u.expMap (cmActionFock E Unit (traceOneStarInt E) z) =
        u.expMap z ≫ base.pointEquiv.symm (c ≫ (traceOneStarInt E • 𝟙 M.group)))
    (h_law : HasTraceOnePicardLaw (E := E)
      (M.line.pull ((Over.mapPullbackAdj (complexBase ι)).counit.app M.group).left)
      (New.atGeneric (O := ℂ) u.expMap))
    (C₁ : SignedCharts ι M E)
    (C₂ : SignedCharts (σ.toRingHom.comp ι) M
      (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding))
    (hb_pt₁ : ∀ z, C₁.point z ≫ (traceOneStarInt E • 𝟙 M.group).left =
      C₁.point (cmActionFock E Unit (traceOneStarInt E) z))
    (hc_pt₁ : ∀ z, C₁.point z ≫ ((1 + traceOneStarInt E) • 𝟙 M.group).left =
      C₁.point (z + cmActionFock E Unit (traceOneStarInt E) z))
    (hb_pt₂ : ∀ z, C₂.point z ≫ (traceOneStarInt E • 𝟙 M.group).left =
      C₂.point (cmActionFock (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding) Unit
        ⟨(traceOneStarInt E : E), (traceOneStarInt E).2⟩ z))
    (hc_pt₂ : ∀ z, C₂.point z ≫ ((1 + traceOneStarInt E) • 𝟙 M.group).left =
      C₂.point (z + cmActionFock (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding) Unit
        ⟨(traceOneStarInt E : E), (traceOneStarInt E).2⟩ z))
    {S : M.chart → PointFn M.X} (hS : M.line.IsSection S)
    (hS₁_ne : C₁.sectionFunction S ≠ 0) (hS₂_ne : C₂.sectionFunction S ≠ 0)
    (s₀ : InfinitePlace E → ℂ)
    (t : InfinitePlace (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding) → ℂ)
    {β_ad : 𝔸f E →+ 𝔸f (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding)}
    (hβ_mem : ∀ {u : Unit → 𝔸f E}, u ∈ stdLattice E Unit →
      β_ad ∘ u ∈ stdLattice (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding) Unit)
    (h_semi : ∀ {u : Unit → 𝔸f E}, u ∈ stdLattice E Unit →
      σ (stdLattice.semichar u) = stdLattice.semichar (β_ad ∘ u))
    (h_cocycle : ∀ x y : Unit → 𝔸f E,
      σ (stdLattice.selfDualAddChar E (stdLattice.half * star y ⬝ᵥ x)) =
        stdLattice.selfDualAddChar (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding)
          (stdLattice.half * star (β_ad ∘ y) ⬝ᵥ (β_ad ∘ x)))
    (h_first :
      let E' := WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding
      let e : InfinitePlace E ≃ InfinitePlace E' := placeEquivOfRingEquiv E σ
      ∀ (n : InfinitePlace E × Unit → ℕ) (t₁ t₂),
        IsTaylorArc (fun z : ℂ ↦ C₁.point (z • ((fun p ↦ s₀ p.1) * fun p ↦ (n p : ℂ)))) t₁ →
        IsTaylorArc (fun z : ℂ ↦ C₂.point (z • ((fun q ↦ t q.1) * fun q ↦ (n (e.symm q.1, q.2) : ℂ)))) t₂ →
        specMap (FormalRay.trunc 2) ≫ specMap (PowerSeries.map σ.toRingHom) ≫ t₁ =
          specMap (FormalRay.trunc 2) ≫ t₂)
    (h_phases :
      let E' := WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding
      ∀ γ : Unit → E, ∃ γ' : Unit → E',
        let u := β_ad ∘ finiteImage γ - finiteImage γ'
        u ∈ stdLattice E' Unit ∧
        specMap σ.toRingHom ≫ C₁.point (realImage (-γ)) = C₂.point (realImage (-γ')) ∧
        SignedCharts.translatedLinePhase σ C₁ C₂ (-γ) (-γ') =
          (stdLattice.selfDualAddChar E' (stdLattice.half * star u ⬝ᵥ finiteImage γ') : ℂ)⁻¹ *
            (stdLattice.semichar u)⁻¹) :
    let E' := WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding
    let e : InfinitePlace E ≃ InfinitePlace E' := placeEquivOfRingEquiv E σ
    ∃ c : ℂ, c ≠ 0 ∧
      ∀ x : Unit → 𝔸f E,
        Space.IsJetConjugateToPi (σ : ℂ →+* ℂ) e s₀ t
          ((stdSpace E Unit).ϱ (finVec x) (stdSpace E Unit).vacElem)
          ((stdSpace E' Unit).ϱ (finVec (β_ad ∘ x)) (c • (stdSpace E' Unit).vacElem)) := by
  obtain ⟨W_tr, hW_tr⟩ := exists_traceOneSquare_frame_of_hasTraceOnePicardLaw ι M u heq_u h_law
  exact C₁.exists_isJetConjugateToPi_of_firstOrder_traceOne_and_divisionPhases σ C₂
    (traceOneStarInt E) (by rw [star_traceOneStarInt]; ring)
    (fun p q ↦ ERH.PhysicalTransport.phi_star_traceOne_add_ne_one p q)
    hb_pt₁ hc_pt₁ hb_pt₂ hc_pt₂ hW_tr hS hS₁_ne hS₂_ne s₀ t
    hβ_mem h_semi h_cocycle h_first h_phases

/-- **All-order normalized & rigidified origin-frame germ conjugation from 1st-order tangent marking
+ `HasTraceOnePicardLaw` (`EF-PLAN-002 · C-CONJ-JETS` / `E-LOCAL-CUBE`):**
Constructs the origin basis `MvPowerSeries` `(B₁, B₂)` and normalized units `(f₁, f₂)` at any origin
chart `j` and proves:
1. `σ (C₁.basis 0 j) = C₂.basis 0 j` (arithmetic rigidification at `0`);
2. `f₁.val.map σ = f₂.val.rename (Prod.map e.symm id)` (all-order normalized origin frame); AND
3. `B₁.map σ = B₂.rename (Prod.map e.symm id)` (all-order unnormalized origin frame),
using ONLY the `N = 2` cubical identity + `HasTraceOnePicardLaw` (ZERO `A × A` product scheme,
ZERO `h_rosati`, ZERO higher-order tangent hypotheses). -/
theorem SignedCharts.exists_originFrame_conj_of_firstOrder_and_hasTraceOnePicardLaw
    {E : Type} [Field E] [CMType E] [WeilData E]
    (σ : ℂ ≃+* ℂ)
    [WeilData (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding)]
    [New.ModuleObj (𝓞 E) M.group]
    (u : New.Uniformisation ((Over.pullback (complexBase ι)).obj M.group)
      (InfinitePlace E × Unit → ℂ))
    (heq_u : ∀ z,
      let base := New.Variety.isGroupBaseChange_counit (O := 𝓞 E) (complexBase ι) (A := M.group)
      let c := (Over.mapPullbackAdj (complexBase ι)).counit.app M.group
      u.expMap (cmActionFock E Unit (traceOneStarInt E) z) =
        u.expMap z ≫ base.pointEquiv.symm (c ≫ (traceOneStarInt E • 𝟙 M.group)))
    (h_law : HasTraceOnePicardLaw (E := E)
      (M.line.pull ((Over.mapPullbackAdj (complexBase ι)).counit.app M.group).left)
      (New.atGeneric (O := ℂ) u.expMap))
    (C₁ : SignedCharts ι M E)
    (C₂ : SignedCharts (σ.toRingHom.comp ι) M
      (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding))
    (hb_pt₁ : ∀ z, C₁.point z ≫ (traceOneStarInt E • 𝟙 M.group).left =
      C₁.point (cmActionFock E Unit (traceOneStarInt E) z))
    (hc_pt₁ : ∀ z, C₁.point z ≫ ((1 + traceOneStarInt E) • 𝟙 M.group).left =
      C₁.point (z + cmActionFock E Unit (traceOneStarInt E) z))
    (hb_pt₂ : ∀ z, C₂.point z ≫ (traceOneStarInt E • 𝟙 M.group).left =
      C₂.point (cmActionFock (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding) Unit
        ⟨(traceOneStarInt E : E), (traceOneStarInt E).2⟩ z))
    (hc_pt₂ : ∀ z, C₂.point z ≫ ((1 + traceOneStarInt E) • 𝟙 M.group).left =
      C₂.point (z + cmActionFock (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding) Unit
        ⟨(traceOneStarInt E : E), (traceOneStarInt E).2⟩ z))
    (s₀ : InfinitePlace E → ℂ)
    (t : InfinitePlace (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding) → ℂ)
    {j : M.chart} (hj₁ : LandsIn (C₁.point 0) (M.line.opens j))
    (h_first :
      let E' := WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding
      let e : InfinitePlace E ≃ InfinitePlace E' := placeEquivOfRingEquiv E σ
      ∀ (n : InfinitePlace E × Unit → ℕ) (t₁ t₂),
        IsTaylorArc (fun z : ℂ ↦ C₁.point (z • ((fun p ↦ s₀ p.1) * fun p ↦ (n p : ℂ)))) t₁ →
        IsTaylorArc (fun z : ℂ ↦ C₂.point (z • ((fun q ↦ t q.1) * fun q ↦ (n (e.symm q.1, q.2) : ℂ)))) t₂ →
        specMap (FormalRay.trunc 2) ≫ specMap (PowerSeries.map σ.toRingHom) ≫ t₁ =
          specMap (FormalRay.trunc 2) ≫ t₂) :
    let E' := WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding
    let e : InfinitePlace E ≃ InfinitePlace E' := placeEquivOfRingEquiv E σ
    ∃ (B₁ : MvPowerSeries (InfinitePlace E × Unit) ℂ)
      (B₂ : MvPowerSeries (InfinitePlace E' × Unit) ℂ)
      (f₁ : (MvPowerSeries (InfinitePlace E × Unit) ℂ)ˣ)
      (f₂ : (MvPowerSeries (InfinitePlace E' × Unit) ℂ)ˣ),
      (∀ v, New.MarkedFrame.alongLine v B₁ =
        New.taylorAtZero (fun c : ℂ ↦ C₁.basis (c • ((fun p ↦ s₀ p.1) * v)) j)) ∧
      (∀ v, New.MarkedFrame.alongLine v B₂ =
        New.taylorAtZero (fun c : ℂ ↦ C₂.basis (c • ((fun q ↦ t q.1) * v)) j)) ∧
      f₁.val = (C₁.basis 0 j)⁻¹ • B₁ ∧
      f₂.val = (C₂.basis 0 j)⁻¹ • B₂ ∧
      MvPowerSeries.constantCoeff f₁.val = 1 ∧
      MvPowerSeries.constantCoeff f₂.val = 1 ∧
      σ (C₁.basis 0 j) = C₂.basis 0 j ∧
      f₁.val.map (σ : ℂ →+* ℂ) = f₂.val.rename (Prod.map e.symm id) ∧
      B₁.map (σ : ℂ →+* ℂ) = B₂.rename (Prod.map e.symm id) := by
  let E' := WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding
  let e : InfinitePlace E ≃ InfinitePlace E' := placeEquivOfRingEquiv E σ
  let eU : InfinitePlace E × Unit ≃ InfinitePlace E' × Unit := Equiv.prodCongr e (Equiv.refl Unit)
  obtain ⟨W_tr, hW_tr⟩ := exists_traceOneSquare_frame_of_hasTraceOnePicardLaw ι M u heq_u h_law
  obtain ⟨x₀₁, hx₀₁_raw, hx₀₁_lands, hread₀₁_raw⟩ := C₁.exists_isTaylorPoint_shifted 0 s₀
  obtain ⟨x₀₂, hx₀₂_raw, hx₀₂_lands, hread₀₂_raw⟩ := C₂.exists_isTaylorPoint_shifted 0 t
  have hx₀₁ : New.MarkedFrame.IsTaylorPoint (fun w ↦ C₁.point ((fun p ↦ s₀ p.1) * w)) x₀₁ :=
    fun {U} hU ↦ by simpa only [add_zero] using hx₀₁_raw (U := U) (by simpa only [add_zero] using hU)
  have hx₀₂ : New.MarkedFrame.IsTaylorPoint (fun w ↦ C₂.point ((fun q ↦ t q.1) * w)) x₀₂ :=
    fun {U} hU ↦ by simpa only [add_zero] using hx₀₂_raw (U := U) (by simpa only [add_zero] using hU)
  have hread₀₁ : New.MarkedFrame.ReadsMarkedGerms C₁.point (fun p ↦ s₀ p.1) x₀₁ :=
    fun {U} ↦ by simpa only [add_zero] using hread₀₁_raw (U := U)
  have hread₀₂ : New.MarkedFrame.ReadsMarkedGerms C₂.point (fun q ↦ t q.1) x₀₂ :=
    fun {U} ↦ by simpa only [add_zero] using hread₀₂_raw (U := U)
  have h0 : specMap (σ : ℂ →+* ℂ) ≫ C₁.point 0 = C₂.point 0 := by
    rw [signedCharts_point_zero_eq' C₁, signedCharts_point_zero_eq' C₂, ← Category.assoc,
      ← Spec.map_comp]
    rfl
  have hj₂ : LandsIn (C₂.point 0) (M.line.opens j) := h0 ▸ hj₁.comp _
  have hconj₀ : specMap (MvPowerSeries.map (σ : ℂ →+* ℂ)) ≫ x₀₁ =
      specMap (MvPowerSeries.rename (R := ℂ) eU.symm).toRingHom ≫ x₀₂ :=
    origin_isTaylorPoint_conj_of_firstOrder' σ C₁ C₂ s₀ t hx₀₁ hx₀₂ h0 h_first
  obtain ⟨B₁, hB₁⟩ := C₁.exists_basis_mvPowerSeries hj₁ s₀
  obtain ⟨B₂, hB₂⟩ := C₂.exists_basis_mvPowerSeries hj₂ t
  obtain ⟨f₁, f₂, g₁, g₂, hf₁_val, hf₂_val, hf₁0, hf₂0, hcub₁, hcub₂, hg_eq, h_tr⟩ :=
    origin_cubical_and_traceOne_of_firstOrder' σ C₁ C₂ (traceOneStarInt E)
      (by rw [star_traceOneStarInt]; ring) hb_pt₁ hc_pt₁ hb_pt₂ hc_pt₂ hW_tr s₀ t hj₁ hj₂ hB₁ hB₂
      hx₀₁_lands hx₀₂_lands hread₀₁ hread₀₂ hconj₀
  have hf_conj : f₁.val.map (σ : ℂ →+* ℂ) = f₂.val.rename (Prod.map e.symm id) :=
    ERH.PhysicalTransport.frameSeries_map_eq_rename_of_cubical_and_traceOneRatioPow
      σ eU 2 (by decide) f₁ f₂ hf₁0 hf₂0 hcub₁ hcub₂ hg_eq
      (fun p ↦ CMType.conjBy_Phi σ p.1 (traceOneStarInt E : E))
      (fun p q ↦ ERH.PhysicalTransport.phi_star_traceOne_add_ne_one p.1 q.1) h_tr
  have hbase : specMap σ.toRingHom ≫ complexBase ι = complexBase (σ.toRingHom.comp ι) :=
    (Spec.map_comp _ _).symm
  have hrig₁ : LandsIn (complexBase ι) ((M.line.pull M.origin).opens j) :=
    landsIn_preimage.mpr (signedCharts_point_zero_eq' C₁ ▸ hj₁)
  have hrig₂ : LandsIn (complexBase (σ.toRingHom.comp ι)) ((M.line.pull M.origin).opens j) :=
    hbase ▸ hrig₁.comp (specMap σ.toRingHom)
  have hnat := M.rigidified.1.1 j (CommRingCat.ofHom σ.toRingHom) (complexBase ι) hrig₁
  change M.rigidification j _ (specMap σ.toRingHom ≫ complexBase ι) = σ _ at hnat
  rw [hbase] at hnat
  have hval0 : σ (C₁.basis 0 j) = C₂.basis 0 j := by
    apply mul_right_cancel₀ ((M.rigidified.2 j _ _ hrig₂).ne_zero)
    rw [C₂.rigidified j hrig₂, hnat, ← map_mul, C₁.rigidified j hrig₁, map_one]
  have hB_conj : B₁.map (σ : ℂ →+* ℂ) = B₂.rename (Prod.map e.symm id) := by
    have h1 := hf_conj
    rw [hf₁_val, hf₂_val, MvPowerSeries.smul_eq_C_mul, MvPowerSeries.smul_eq_C_mul,
      map_mul, map_mul, MvPowerSeries.map_C, MvPowerSeries.rename_C] at h1
    change MvPowerSeries.C (σ (C₁.basis 0 j)⁻¹) * B₁.map (σ : ℂ →+* ℂ) =
      MvPowerSeries.C (C₂.basis 0 j)⁻¹ * B₂.rename (Prod.map e.symm id) at h1
    rw [map_inv₀, hval0] at h1
    exact mul_left_cancel₀ ((map_ne_zero MvPowerSeries.C).2 (inv_ne_zero (C₂.nonzero 0 j hj₂))) h1
  exact ⟨B₁, B₂, f₁, f₂, hB₁, hB₂, hf₁_val, hf₂_val, hf₁0, hf₂0, hval0, hf_conj, hB_conj⟩

/-- **All-order normalized torsion-translate germ conjugation from 1st-order tangent marking +
`HasTraceOnePicardLaw` + zero-order torsion-point equality (`EF-PLAN-002 · C-CONJ-JETS` /
`E-LOCAL-CUBE`):**
For ANY pair of conjugate rational torsion points `(γ, γ')` with
`specMap σ ≫ C₁.point (realImage (-γ)) = C₂.point (realImage (-γ'))`, automatically constructs the
shifted-basis series `(G₁, G₂)` at any chart `i` covering `C₁.point (realImage (-γ))` and proves
`((g₁0)⁻¹ • G₁).map σ = ((g₂0)⁻¹ • G₂).rename (Prod.map e.symm id)` via the `N²` integral cubical
germ identity (`B ^ (N ^ 2) * F = rescale N f`). -/
theorem SignedCharts.exists_shiftedTorsionFrame_conj_of_firstOrder_and_hasTraceOnePicardLaw
    {E : Type} [Field E] [CMType E] [WeilData E]
    (σ : ℂ ≃+* ℂ)
    [WeilData (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding)]
    [New.ModuleObj (𝓞 E) M.group]
    (u : New.Uniformisation ((Over.pullback (complexBase ι)).obj M.group)
      (InfinitePlace E × Unit → ℂ))
    (heq_u : ∀ z,
      let base := New.Variety.isGroupBaseChange_counit (O := 𝓞 E) (complexBase ι) (A := M.group)
      let c := (Over.mapPullbackAdj (complexBase ι)).counit.app M.group
      u.expMap (cmActionFock E Unit (traceOneStarInt E) z) =
        u.expMap z ≫ base.pointEquiv.symm (c ≫ (traceOneStarInt E • 𝟙 M.group)))
    (h_law : HasTraceOnePicardLaw (E := E)
      (M.line.pull ((Over.mapPullbackAdj (complexBase ι)).counit.app M.group).left)
      (New.atGeneric (O := ℂ) u.expMap))
    (C₁ : SignedCharts ι M E)
    (C₂ : SignedCharts (σ.toRingHom.comp ι) M
      (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding))
    (hb_pt₁ : ∀ z, C₁.point z ≫ (traceOneStarInt E • 𝟙 M.group).left =
      C₁.point (cmActionFock E Unit (traceOneStarInt E) z))
    (hc_pt₁ : ∀ z, C₁.point z ≫ ((1 + traceOneStarInt E) • 𝟙 M.group).left =
      C₁.point (z + cmActionFock E Unit (traceOneStarInt E) z))
    (hb_pt₂ : ∀ z, C₂.point z ≫ (traceOneStarInt E • 𝟙 M.group).left =
      C₂.point (cmActionFock (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding) Unit
        ⟨(traceOneStarInt E : E), (traceOneStarInt E).2⟩ z))
    (hc_pt₂ : ∀ z, C₂.point z ≫ ((1 + traceOneStarInt E) • 𝟙 M.group).left =
      C₂.point (z + cmActionFock (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding) Unit
        ⟨(traceOneStarInt E : E), (traceOneStarInt E).2⟩ z))
    (s₀ : InfinitePlace E → ℂ)
    (t : InfinitePlace (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding) → ℂ)
    (h_first :
      let E' := WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding
      let e : InfinitePlace E ≃ InfinitePlace E' := placeEquivOfRingEquiv E σ
      ∀ (n : InfinitePlace E × Unit → ℕ) (t₁ t₂),
        IsTaylorArc (fun z : ℂ ↦ C₁.point (z • ((fun p ↦ s₀ p.1) * fun p ↦ (n p : ℂ)))) t₁ →
        IsTaylorArc (fun z : ℂ ↦ C₂.point (z • ((fun q ↦ t q.1) * fun q ↦ (n (e.symm q.1, q.2) : ℂ)))) t₂ →
        specMap (FormalRay.trunc 2) ≫ specMap (PowerSeries.map σ.toRingHom) ≫ t₁ =
          specMap (FormalRay.trunc 2) ≫ t₂)
    (γ : Unit → E)
    (γ' : Unit → WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding)
    (hpt_γ : specMap σ.toRingHom ≫ C₁.point (realImage (-γ)) = C₂.point (realImage (-γ')))
    {i : M.chart} (hi₁ : LandsIn (C₁.point (realImage (-γ))) (M.line.opens i)) :
    let E' := WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding
    let e : InfinitePlace E ≃ InfinitePlace E' := placeEquivOfRingEquiv E σ
    let g₁0 := (fockForm (InfinitePlace E × Unit)).thetaShift (realImage (-γ)) (fun w ↦ C₁.basis w i) 0
    let g₂0 := (fockForm (InfinitePlace E' × Unit)).thetaShift (realImage (-γ')) (fun w ↦ C₂.basis w i) 0
    ∃ (G₁ : MvPowerSeries (InfinitePlace E × Unit) ℂ)
      (G₂ : MvPowerSeries (InfinitePlace E' × Unit) ℂ),
      (∀ v, New.MarkedFrame.alongLine v G₁ = New.taylorAtZero (fun c : ℂ ↦
        (fockForm (InfinitePlace E × Unit)).thetaShift (realImage (-γ)) (fun w ↦ C₁.basis w i)
          (c • ((fun p ↦ s₀ p.1) * v)))) ∧
      (∀ v, New.MarkedFrame.alongLine v G₂ = New.taylorAtZero (fun c : ℂ ↦
        (fockForm (InfinitePlace E' × Unit)).thetaShift (realImage (-γ')) (fun w ↦ C₂.basis w i)
          (c • ((fun q ↦ t q.1) * v)))) ∧
      (g₁0⁻¹ • G₁).map (σ : ℂ →+* ℂ) = (g₂0⁻¹ • G₂).rename (Prod.map e.symm id) := by
  let E' := WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding
  let e : InfinitePlace E ≃ InfinitePlace E' := placeEquivOfRingEquiv E σ
  let eU : InfinitePlace E × Unit ≃ InfinitePlace E' × Unit := Equiv.prodCongr e (Equiv.refl Unit)
  obtain ⟨j, hj₁⟩ := M.line.exists_landsIn (C₁.point 0)
  have h0 : specMap (σ : ℂ →+* ℂ) ≫ C₁.point 0 = C₂.point 0 := by
    rw [signedCharts_point_zero_eq' C₁, signedCharts_point_zero_eq' C₂, ← Category.assoc,
      ← Spec.map_comp]
    rfl
  have hj₂ : LandsIn (C₂.point 0) (M.line.opens j) := h0 ▸ hj₁.comp _
  have hi₂ : LandsIn (C₂.point (realImage (-γ'))) (M.line.opens i) := hpt_γ ▸ hi₁.comp _
  obtain ⟨B₁, B₂, f₁, f₂, hB₁, hB₂, hf₁_val, hf₂_val, -, -, -, hf_conj, -⟩ :=
    C₁.exists_originFrame_conj_of_firstOrder_and_hasTraceOnePicardLaw σ u heq_u h_law C₂
      hb_pt₁ hc_pt₁ hb_pt₂ hc_pt₂ s₀ t hj₁ h_first
  obtain ⟨x₀₁, hx₀₁_raw, -, -⟩ := C₁.exists_isTaylorPoint_shifted 0 s₀
  obtain ⟨x₀₂, hx₀₂_raw, -, -⟩ := C₂.exists_isTaylorPoint_shifted 0 t
  have hx₀₁ : New.MarkedFrame.IsTaylorPoint (fun w ↦ C₁.point ((fun p ↦ s₀ p.1) * w)) x₀₁ :=
    fun {U} hU ↦ by simpa only [add_zero] using hx₀₁_raw (U := U) (by simpa only [add_zero] using hU)
  have hx₀₂ : New.MarkedFrame.IsTaylorPoint (fun w ↦ C₂.point ((fun q ↦ t q.1) * w)) x₀₂ :=
    fun {U} hU ↦ by simpa only [add_zero] using hx₀₂_raw (U := U) (by simpa only [add_zero] using hU)
  have hconj₀ : specMap (MvPowerSeries.map (σ : ℂ →+* ℂ)) ≫ x₀₁ =
      specMap (MvPowerSeries.rename (R := ℂ) eU.symm).toRingHom ≫ x₀₂ :=
    origin_isTaylorPoint_conj_of_firstOrder' σ C₁ C₂ s₀ t hx₀₁ hx₀₂ h0 h_first
  obtain ⟨N, hN, hl₁, hl₂⟩ := exists_common_clear_nat' (E := E) (E' := E') γ γ'
  obtain ⟨G₁, hG₁⟩ := C₁.exists_thetaShift_basis_mvPowerSeries γ hi₁ s₀
  obtain ⟨G₂, hG₂⟩ := C₂.exists_thetaShift_basis_mvPowerSeries γ' hi₂ t
  obtain ⟨xγ₁, xγ₂, hT₁, hT₂, hconj_γ⟩ :=
    translate_isTaylorPoint_and_conj' σ e C₁ C₂ s₀ t hx₀₁ hx₀₂ hconj₀
      (realImage (-γ)) (realImage (-γ')) hpt_γ
  have hread_γ₁ : New.MarkedFrame.ReadsMarkedGerms
      (fun w ↦ C₁.point (w + realImage (-γ))) (fun p ↦ s₀ p.1) xγ₁ := by
    intro U g hg h0' _ v
    have h0'' : LandsIn (C₁.point ((fun p ↦ s₀ p.1) * 0 + realImage (-γ))) U := by simpa using h0'
    refine ((hT₁ h0'').2 g hg v).trans (congrArg New.taylorAtZero (funext fun c ↦ ?_))
    have hmul : (fun p : InfinitePlace E × Unit ↦ s₀ p.1) * (c • v) =
        c • ((fun p ↦ s₀ p.1) * v) := by
      ext p; simp [Pi.mul_apply, Pi.smul_apply]; ring
    dsimp only; rw [hmul]
  have hread_γ₂ : New.MarkedFrame.ReadsMarkedGerms
      (fun w ↦ C₂.point (w + realImage (-γ'))) (fun q ↦ t q.1) xγ₂ := by
    intro U g hg h0' _ v
    have h0'' : LandsIn (C₂.point ((fun q ↦ t q.1) * 0 + realImage (-γ'))) U := by simpa using h0'
    refine ((hT₂ h0'').2 g hg v).trans (congrArg New.taylorAtZero (funext fun c ↦ ?_))
    have hmul : (fun q : InfinitePlace E' × Unit ↦ t q.1) * (c • v) =
        c • ((fun q ↦ t q.1) * v) := by
      ext q; simp [Pi.mul_apply, Pi.smul_apply]; ring
    dsimp only; rw [hmul]
  have hptN₁ : C₁.point (N • realImage (-γ)) = C₁.point 0 := by
    have hreal : realImage ((N : E) • (-γ)) = N • realImage (-γ) := by
      rw [← cmDiag_realImage (N : E) (-γ)]; ext p; simp [nsmul_eq_mul]
    rw [← hreal]; change (C₁.expMap _).left = (C₁.expMap 0).left; rw [C₁.period _ hl₁, map_zero]
  have hptN₂ : C₂.point (N • realImage (-γ')) = C₂.point 0 := by
    have hreal : realImage ((N : E') • (-γ')) = N • realImage (-γ') := by
      rw [← cmDiag_realImage (N : E') (-γ')]; ext p; simp [nsmul_eq_mul]
    rw [← hreal]; change (C₂.expMap _).left = (C₂.expMap 0).left; rw [C₂.period _ hl₂, map_zero]
  have hxF₁ : LandsIn xγ₁ (((M.line.pow (N ^ 2)).mul (M.line.pull (M.multiple N)).inv).opens
      (fun _ ↦ i, j)) :=
    (hT₁ (by simpa only [mul_zero, zero_add] using C₁.frame_lands hi₁ (hptN₁ ▸ hj₁))).1
  have hxF₂ : LandsIn xγ₂ (((M.line.pow (N ^ 2)).mul (M.line.pull (M.multiple N)).inv).opens
      (fun _ ↦ i, j)) :=
    (hT₂ (by simpa only [mul_zero, zero_add] using C₂.frame_lands hi₂ (hptN₂ ▸ hj₂))).1
  obtain ⟨hB₁0, hF₁_u, hpow₁⟩ := signedCharts_normalized_shifted_pow_eq' C₁ γ hN hl₁ hi₁ hj₁ s₀
    B₁ G₁ hB₁ hG₁ xγ₁ hxF₁ hread_γ₁
  obtain ⟨hB₂0, _, hpow₂⟩ := signedCharts_normalized_shifted_pow_eq' C₂ γ' hN hl₂ hi₂ hj₂ t
    B₂ G₂ hB₂ hG₂ xγ₂ hxF₂ hread_γ₂
  rw [← hf₁_val] at hpow₁
  rw [← hf₂_val] at hpow₂
  have hF_eq : ((MvPowerSeries.constantCoeff (M.frame N (fun _ ↦ i, j) _ xγ₁))⁻¹ •
        M.frame N (fun _ ↦ i, j) _ xγ₁).map (σ : ℂ →+* ℂ) =
      ((MvPowerSeries.constantCoeff (M.frame N (fun _ ↦ i, j) _ xγ₂))⁻¹ •
        M.frame N (fun _ ↦ i, j) _ xγ₂).rename (Prod.map e.symm id) :=
    normalized_map_eq_rename' σ eU
      (regular_map_eq_rename' σ eU ((M.cubical N).1.1 (fun _ ↦ i, j)) hxF₁ hxF₂ hconj_γ)
  exact ⟨G₁, G₂, hG₁, hG₂,
    ERH.PhysicalTransport.normalizedTranslateFrame_map_eq_rename σ eU hf_conj
      hB₁0 hB₂0 (by omega) hF₁_u hF_eq hpow₁ hpow₂⟩

end ZeroOrderToLabelledJetExtension

end ERH.VacuumDescent.CubicalFibreModel
