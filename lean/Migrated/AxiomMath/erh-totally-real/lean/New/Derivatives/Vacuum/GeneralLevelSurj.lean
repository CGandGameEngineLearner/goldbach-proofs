import Lib.Shimura.GoodReduction.MultiplicativeNorm
import Lib.Shimura.ThetaNormality.NormalGeneration
import New.Derivatives.Sharpness.CubicalLevelSections
import New.Derivatives.Sharpness.EtaleLevelLine
import New.Derivatives.Sharpness.LevelElementLocalSize
import New.Derivatives.Sharpness.PhysicalLevelJetField
import New.Derivatives.Sharpness.PrincipalSectionLowerWitness
import New.Derivatives.Sharpness.TameIndicatorSections
import New.Derivatives.Sharpness.TameOrbitReduction
import New.Derivatives.Vacuum.GeneralThetaModel
import New.Derivatives.Vacuum.GlobalCMModelToTheta
import New.Derivatives.Vacuum.RatFieldThreeTangentBasis
import New.Derivatives.Vacuum.StandardDataProducts

/-!
# General-`k` Field 3 (`level`) for `ERH.ThetaModel`: Analytic Good Reduction, Mixed-Row CRT Weil-Schrödinger Package, `MarkedLevelSections` on `CubicalFibreModel`, and Analytic Prime-to-`p` Reduction

Supplies the general totally real number field `k` Field 3 (`level`) infrastructure on the shared
model consumed by `carbon-24`'s `GeneralThetaModel.lean` (EF-PLAN-001 · Lane Shared Model,
coordinating quotient/isogeny inputs with `erh-5`):

1. **Section 1 — Unconditional Analytic Good Reduction for Every CM Field `E`:**
   For any CM field `E`, any prime `p` splitting completely in `E`, any `q > 0`, any ideal
   `I ⊆ 𝓞 E` with `I * starIdeal I = (q)`, and any `m, k` prime to `p`:
   - `splitsCompletely_cmHalfPlaces_spec`: `S_p = {placeOfEmb (ιₚ ∘ Φ τ) | τ}` is a
     conjugate-disjoint CM-half of `finPlacesAbove E p` with `𝔓 * starIdeal 𝔓 = (p)` and
     `𝔓 ⊔ starIdeal 𝔓 = ⊤`;
   - `exists_expanding_cmInt_of_splitsCompletely`: constructs `π' ∈ 𝓞 E` with `π' * star π' = p^{2h}`
     so `‖Φ τ π'‖ = p^h > 1` uniformly at EVERY infinite place `τ` while `‖ιₚ (Φ τ (star π'))‖ = 1`;
   - `hasMultiplicativeNorm_nsmul_cmRealIdealLattice` and
     `hasGoodReduction_nsmul_cmRealIdealLattice` via `ThetaTori.hasMultiplicativeNorm_of_expanding`.

2. **Section 2 — General-`k` Mixed-Row Factorization `(βE) = I_A * I_B * I_q`, CRT Decomposition,
   and Unconditional Weil-Schrödinger Package:**
   - `mixedRow_level_factorization`: factors `Ideal.span {βE} = I_A * I_B * I_q` (pairwise coprime),
     proves `I_q * starIdeal I_q = (q)`, `I_q.absNorm = q^g`, `¬ p ∣ I_q.absNorm`,
     `I_A.absNorm = p ^ #(levelDefect β)`, `I_B.absNorm = p ^ #(levelDefect (star β))`, and
     `p ∈ I_A, I_B`;
   - `levelResidueCRT` & `exists_embValRing_unit_levelDet`: exact CRT ring equivalence
     `𝔪.ResidueRing ≃+* ((𝓞 E ⧸ I_A) × (𝓞 E ⧸ I_q)) × (𝓞 E ⧸ I_B)` and determinant unit
     `u : (embValRing p)ˣ` with `D_β = u * |P_wild × C_tame|`;
   - `linearIndependent_levelIndicator`, `levelIndicatorBasis`, `CRTWeilLevelBundle`,
     `crtWeilLevelBundle`, `CRTWeilLevelBundle.basis_eq_mean_action`, and
     `CRTWeilLevelBundle.coe_basis_eq_mean_finHeisenbergOp`: proves linear independence of
     `levelIndicator 𝔪` and constructs ALL 25+ character, orthogonality, label, Weil weight basis,
     Heisenberg action, vacuum (`c = 1`), eigen, distinct, phase, and permutation fields of
     `MarkedLevelSections` unconditionally for EVERY totally real `k` and EVERY mixed/pure `β`.

3. **Section 3 — General-`k` `MarkedLevelSections` on `CubicalFibreModel` & Delivery to
   `GeneralThetaModel`:**
   - `oneCopy_level_of_markedLevelSections`: discharges BOTH 1-copy upper integrality AND 1-copy
     lower monomial surjectivity (`ERH.ThetaModel.exists_ofHostThetaAndSection`'s `h_oneCopy_level`)
     from any `G : MarkedLevelSections 𝔪 p d a D_β marks` with `‖ιₚ G.c‖ = 1`;
   - `exists_markedLevelSections_of_levelSectionChart`, `descendedLevelLineOfEtaleQuotient`,
     `exists_markedLevelSections_of_descendedLevelLine`, and
     `exists_thetaModel_of_hostTheta_and_levelSectionChart`: connects the unconditional CRT /
     Weil-Schrödinger package directly to `DescendedLevelLine.ofEtaleKernel`,
     `LevelSectionChart.ofEtaleParameters`, and `carbon-24`'s
     `ERH.ThetaModel.exists_ofHostThetaAndSection`.

4. **Section 4 — General-`k` Per-Place Unit Rescaling, Pure-Row Analytic Reduction, and
   General-CM Degree-`< p` Taylor Integrality:**
   - `jetTrunc_monomial_mem_span_unit_rescale_pi`: per-place unit rescaling invariance for arbitrary
     `u : InfinitePlace E → ℂ` (`∀ τ, ‖ιₚ (u τ)‖ = 1`) and arbitrary per-place scale `s₀`;
   - `oneCopy_level_surj_of_primeToP_pureRow`: generalizes `StandardDataProducts.oneCopy_level_surj_of_primeToP`
     to arbitrary totally real `k`, arbitrary primitive `a`, and arbitrary per-place scale `s_upper`
     for all pure Case A / pure Case B level elements `β`;
    - `exists_taylor_int_of_thetaNorm_le_one_cm`: automatic degree-`< p` multivariate Taylor
      integrality in every prime-to-`p` degree `k` at arbitrary per-place scale `s_τ` for every CM
      field `E` via Section 1's unconditional `hasGoodReduction_nsmul_cmRealIdealLattice`.

5. **Section 5 — Shared-Model Field 3 Reductions (`exists_integral_weightSections_of_dualWildComponents`,
   Zero-Isogeny Pure Case B, `MarkedSectionPoints` Comparison, & `GlobalCMModelToTheta` Wiring):**
   - `CRTWeilLevelBundle.{action_basis, coe_action_eq_finHeisenbergOp}` &
     `exists_levelSpan_approx_tameVacuumShift`: full `(P_wild × C_tame)`-equivariance and uniform
     rational approximation across all of `levelIndicatorSpan 𝔪`;
   - `exists_integral_weightSections_of_dualWildComponents`: constructs ALL `|P_wild × C_tame × B_dual|`
     integral weight sections `w` and semilinear `generic` from ONLY the `|B_dual|` dual-wild vacuum
     components via `TameCubicalPullback.exists_pullback_shift`;
   - `exists_markedLevelSections_of_pureCaseB`, `markedOneJet_eq_jetFrameMap_of_markedSectionPoints`,
     and `exists_thetaModel_of_completed_models_and_levelSectionCharts` (wiring directly into
     `GlobalCMModelToTheta.exists_thetaModel_of_completed_models`).

6. **Section 6 — Canonical `P_wild` Kernel & Deck Action, Automatic `C_tame`-Eigenspace Basis
   Reduction, and End-to-End Wild-Fiber / Pure-Case-B `MarkedLevelSections`:**
   - `linearIndependent_of_block_eigenspaces` & `exists_reduced_sectionLift`: block
     simultaneous-eigenspace independence and `IsSectionLift`-exposing special-fibre specialization;
   - `isCoprime_starIdeal_levelWildIdeal_span_beta`, `exists_levelSpan_approx_tameVacuumShift_modBeta`,
     `smul_mem_idealLattice_of_star_kills_residue`, `exists_unit_ratShift_eq_smul_on_levelSpan`,
     `exists_wildKernel_hom_and_pullback_shift`, and `deckAction_perm_of_wildKernel`: constructs
     the canonical `O`-integral and `κ`-special-fibre `p`-torsion kernel homs `z_int`, `z_fib`
     from `starIdeal I_A ⊔ (βE) = ⊤` with exact `P_wild`-shift lifts and AUTOMATIC `G_line.action`
     permutation on the special fibre (`ExpChar κ p`, zero phase hypothesis);
   - `exists_tameEigenspace_basis_of_wildFiber_li`: `p • r` Heisenberg shifts split
     `(K_line.pull ι).H0 κ` into `|C_tame|` distinct simultaneous eigenspaces, reducing the full
     special-fibre basis `(b, hred)` to linear independence on ONLY the single `y = 1` wild fiber
     `P_wild × B_dual` + `finrank ≤ |𝔪.ResidueRing|`;
   - `exists_markedLevelSections_of_pureCaseB_vacComponents` &
     `exists_markedLevelSections_of_wildKernelQuotient_and_wildFiber`: end-to-end `MarkedLevelSections`
     constructors for Pure Case B (from ONLY `|B_dual|` reduced-LI vacuum components) and general
     mixed rows / Pure Case A (from the canonical `z_fib`-quotient + wild-fiber LI).
-/

noncomputable section

namespace New.GeneralLevelSurj

open NumberField RingOfIntegers Ideal Complex ComplexConjugate Fintype Finset Submodule Space
open IsDedekindDomain.HeightOneSpectrum
open scoped Pointwise NNReal nonZeroDivisors

/-! ## Section 1: Unconditional Analytic Good Reduction for Every CM Field `E` -/

section GeneralCMGoodReduction

variable {E : Type} [Field E] [CMType E] [WeilData E]

lemma smul_mem_idealMulLattice_of_mem {n : Type} {I : Ideal (𝓞 E)} {c : 𝓞 E} (hc : c ∈ I)
    {γ : n → E} (hγ : γ ∈ idealLattice E n) :
    (c : E) • γ ∈ idealMulLattice E n I := by
  intro i
  have hi : finiteImage γ i ∈ Ô E := mem_idealLattice.1 hγ i
  refine ⟨algebraMap (𝓞 E) (Ô E) c * ⟨finiteImage γ i, hi⟩,
    Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hc), ?_⟩
  simp
  rfl

lemma smul_idealLattice_le_idealMulLattice_cm {n : Type} {I : Ideal (𝓞 E)} {q : ℕ}
    (hq : (q : 𝓞 E) ∈ I) :
    (q : E) • idealLattice E n ≤ idealMulLattice E n I := by
  rintro _ ⟨γ, hγ, rfl⟩
  simpa using smul_mem_idealMulLattice_of_mem hq hγ

lemma mul_mem_idealMulLattice_cm {n : Type} {I : Ideal (𝓞 E)} (c : 𝓞 E)
    {γ : n → E} (hγ : γ ∈ idealMulLattice E n I) :
    (c : E) • γ ∈ idealMulLattice E n I := by
  intro i
  obtain ⟨a, ha, hax⟩ := hγ i
  refine ⟨algebraMap (𝓞 E) (Ô E) c * a, Ideal.mul_mem_left _ _ ha, ?_⟩
  simp [hax]
  rfl

/-- Real image of `idealMulLattice E Unit I` in `ℂ^{InfinitePlace E × Unit}`. -/
def cmRealIdealLattice (E : Type) [Field E] [CMType E] [WeilData E] (I : Ideal (𝓞 E)) :
    Submodule ℤ (InfinitePlace E × Unit → ℂ) :=
  ((idealMulLattice E Unit I).map realImageHom).toIntSubmodule

lemma cmRealIdealLattice_le_realLattice (I : Ideal (𝓞 E)) :
    cmRealIdealLattice E I ≤ realLattice E Unit := by
  rintro _ ⟨γ, hγ, rfl⟩
  exact ⟨γ, idealMulLattice_le_idealLattice I hγ, rfl⟩

lemma nsmul_realLattice_le_cmRealIdealLattice {I : Ideal (𝓞 E)} {q : ℕ} (hq : (q : 𝓞 E) ∈ I) :
    (q : ℤ) • realLattice E Unit ≤ cmRealIdealLattice E I := by
  rintro _ ⟨x, ⟨γ, hγ, rfl⟩, rfl⟩
  refine ⟨(q : E) • γ, smul_idealLattice_le_idealMulLattice_cm hq ⟨γ, hγ, rfl⟩, ?_⟩
  ext ⟨τ, u⟩
  change Φ τ ((q : E) * γ u) / (WeilData.scaleIdele E : 𝔸 E).1 τ =
    (q : ℤ) • (Φ τ (γ u) / (WeilData.scaleIdele E : 𝔸 E).1 τ)
  rw [map_mul, map_natCast, zsmul_eq_mul, Int.cast_natCast, mul_div_assoc]

/-- `cmRealIdealLattice E I` is a full-rank lattice whenever `(q : 𝓞 E) ∈ I` with `q ≠ 0`. -/
lemma isFullRankLattice_cmRealIdealLattice {I : Ideal (𝓞 E)} {q : ℕ}
    (hq_ne : q ≠ 0) (hq : (q : 𝓞 E) ∈ I) :
    IsFullRankLattice (cmRealIdealLattice E I) := by
  have hle : cmRealIdealLattice E I ≤ realLattice E Unit := cmRealIdealLattice_le_realLattice I
  have : DiscreteTopology (cmRealIdealLattice E I) :=
    DiscreteTopology.of_continuous_injective
      (f := Submodule.inclusion hle) (continuous_subtype_val.subtype_mk _)
      (Submodule.inclusion_injective hle)
  have : IsZLattice ℝ (cmRealIdealLattice E I) := by
    refine ⟨?_⟩
    rw [eq_top_iff, ← IsZLattice.span_top (K := ℝ) (L := realLattice E Unit), Submodule.span_le]
    intro x hx
    have hqx : (q : ℝ) • x ∈ cmRealIdealLattice E I := by
      have h1 : (q : ℤ) • x ∈ cmRealIdealLattice E I :=
        nsmul_realLattice_le_cmRealIdealLattice hq (Submodule.smul_mem_pointwise_smul x (q : ℤ) _ hx)
      have h2 : (q : ℝ) • x = (q : ℤ) • x := by
        ext i; simp [Complex.real_smul, zsmul_eq_mul]
      rwa [h2]
    have hq_r : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hq_ne
    have h_eq : x = (q : ℝ)⁻¹ • ((q : ℝ) • x) := by rw [smul_smul, inv_mul_cancel₀ hq_r, one_smul]
    rw [h_eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span hqx)
  infer_instance

/-- `m • L` is a full-rank lattice whenever `L` is a full-rank lattice and `m ≠ 0`. -/
lemma isFullRankLattice_nsmul_cm {V : Type*} [FinComplexSpace V] (L : Submodule ℤ V)
    [IsFullRankLattice L] {m : ℕ} (hm : m ≠ 0) :
    IsFullRankLattice ((m : ℤ) • L) := by
  have hle : (m : ℤ) • L ≤ L := by
    rintro _ ⟨x, hx, rfl⟩; exact L.smul_mem (m : ℤ) hx
  have : DiscreteTopology ↥((m : ℤ) • L) :=
    DiscreteTopology.of_continuous_injective
      (f := Submodule.inclusion hle) (continuous_subtype_val.subtype_mk _)
      (Submodule.inclusion_injective hle)
  have : IsZLattice ℝ ((m : ℤ) • L) := by
    refine ⟨?_⟩
    rw [eq_top_iff, ← IsZLattice.span_top (K := ℝ) (L := L), Submodule.span_le]
    intro x hx
    have hmx : (m : ℝ) • x ∈ (m : ℤ) • L := by
      have h1 : (m : ℤ) • x ∈ (m : ℤ) • L := Submodule.smul_mem_pointwise_smul x (m : ℤ) L hx
      have h2 : (m : ℝ) • x = (m : ℤ) • x := by
        rw [← Int.cast_natCast (R := ℝ), Int.cast_smul_eq_zsmul ℝ]
      rwa [h2]
    have hm_r : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm
    have h_eq : x = (m : ℝ)⁻¹ • ((m : ℝ) • x) := by rw [smul_smul, inv_mul_cancel₀ hm_r, one_smul]
    rw [h_eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span hmx)
  infer_instance

/-- The scaled Hermitian form `B_q := q⁻¹ • fockForm` on `ℂ^{InfinitePlace E × Unit}`. -/
def cmScaledFockForm (E : Type) [Field E] [CMType E] (q : ℕ)
    (L : Submodule ℤ (InfinitePlace E × Unit → ℂ)) :
    ThetaTori.LatticeForm L :=
  ((q : ℝ)⁻¹ : ℝ) • fockForm (InfinitePlace E × Unit)

omit [WeilData E] in
lemma cmScaledFockForm_apply (q : ℕ) (L : Submodule ℤ (InfinitePlace E × Unit → ℂ))
    (u v : InfinitePlace E × Unit → ℂ) :
    cmScaledFockForm E q L u v = ((q : ℝ)⁻¹ : ℝ) • (star u ⬝ᵥ v) := rfl

omit [WeilData E] in
lemma riemannForm_cmScaledFockForm (q : ℕ) (L : Submodule ℤ (InfinitePlace E × Unit → ℂ))
    (u v : InfinitePlace E × Unit → ℂ) :
    (cmScaledFockForm E q L).riemannForm u v =
      (q : ℝ)⁻¹ * (fockForm (InfinitePlace E × Unit)).riemannForm u v := by
  change ((((q : ℝ)⁻¹ : ℝ) • (star u ⬝ᵥ v) - ((q : ℝ)⁻¹ : ℝ) • (star v ⬝ᵥ u)).im) / (2 * Real.pi) =
    (q : ℝ)⁻¹ * ((star u ⬝ᵥ v - star v ⬝ᵥ u).im / (2 * Real.pi))
  rw [← smul_sub, Complex.smul_im, smul_eq_mul, mul_div_assoc]

omit [WeilData E] in
lemma nsmul_cmScaledFockForm {q : ℕ} (hq : q ≠ 0)
    (L : Submodule ℤ (InfinitePlace E × Unit → ℂ)) :
    (q : ℕ) • cmScaledFockForm E q L = fockForm (InfinitePlace E × Unit) := by
  ext u v
  simp only [_root_.smul_apply, nsmul_eq_mul, cmScaledFockForm_apply, fockForm_apply, Complex.real_smul]
  have hq_c : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hq
  have hcast : (((q : ℝ)⁻¹ : ℝ) : ℂ) = (q : ℂ)⁻¹ := by push_cast; rfl
  rw [hcast, ← mul_assoc, mul_inv_cancel₀ hq_c, one_mul]

/-- The canonical multiplier `χ_q` of `cmScaledFockForm E q` with `β = traceOneStarInt E`. -/
def cmScaledFockMultiplier (E : Type) [Field E] [CMType E] [WeilData E] (q : ℕ) :
    (InfinitePlace E × Unit → ℂ) → ℂ :=
  ThetaTori.canonicalMultiplier (cmScaledFockForm E q ⊥)
    (cmActionFock E Unit (traceOneStarInt E))

/-- `ratRiemannForm γ₁ γ₂` is divisible by `q` whenever `γ₁, γ₂ ∈ idealMulLattice E Unit I` and
`I * starIdeal I = Ideal.span {q}`. -/
lemma exists_int_ratRiemannForm_eq_mul_cm {I : Ideal (𝓞 E)} {q : ℕ} (hq : q ≠ 0)
    (hIq : I * starIdeal I = Ideal.span {(q : 𝓞 E)})
    {γ₁ γ₂ : Unit → E}
    (h₁ : γ₁ ∈ idealMulLattice E Unit I) (h₂ : γ₂ ∈ idealMulLattice E Unit I) :
    ∃ n : ℤ, (fockForm (InfinitePlace E × Unit)).riemannForm (realImage γ₁) (realImage γ₂) =
      (q : ℝ) * n := by
  have hq_E : (q : E) ≠ 0 := Nat.cast_ne_zero.2 hq
  obtain ⟨a₁, ha₁_mem, ha₁_eq⟩ := h₁ ()
  obtain ⟨a₂, ha₂_mem, ha₂_eq⟩ := h₂ ()
  have hstar_a₂ : star a₂ ∈ (starIdeal I).map (algebraMap (𝓞 E) (Ô E)) := by
    have h_map : ∀ x ∈ I.map (algebraMap (𝓞 E) (Ô E)),
        star x ∈ (starIdeal I).map (algebraMap (𝓞 E) (Ô E)) := by
      intro x hx
      refine Submodule.span_induction ?_ (by simp) (fun u v _ _ hu hv ↦ by
        rw [star_add]; exact add_mem hu hv) (fun r u _ hu ↦ by
        rw [smul_eq_mul, star_mul']; exact Ideal.mul_mem_left _ _ hu) hx
      rintro _ ⟨c, hc, rfl⟩
      have hsc : star c ∈ starIdeal I := mem_starIdeal_iff.2 (by simpa using hc)
      have h_eq : star (algebraMap (𝓞 E) (Ô E) c) = algebraMap (𝓞 E) (Ô E) (star c) := by
        apply Subtype.ext
        change star (algebraMap E (𝔸f E) (c : E)) = algebraMap E (𝔸f E) ((star c : 𝓞 E) : E)
        simp
      rw [h_eq]
      exact Ideal.mem_map_of_mem _ hsc
    exact h_map a₂ ha₂_mem
  have hprod_mem : star a₂ * a₁ ∈ (Ideal.span {(q : 𝓞 E)}).map (algebraMap (𝓞 E) (Ô E)) := by
    rw [← hIq, Ideal.map_mul, mul_comm]
    exact Ideal.mul_mem_mul hstar_a₂ ha₁_mem
  rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton] at hprod_mem
  obtain ⟨r, hr⟩ := hprod_mem
  have h_phase : ratPhase ((q : E)⁻¹ • γ₁) γ₂ = 1 := by
    rw [ratPhase_eq]
    have h_dot : star (finiteImage γ₂) ⬝ᵥ finiteImage ((q : E)⁻¹ • γ₁) = (r : 𝔸f E) := by
      simp only [dotProduct, Fintype.sum_unique, Pi.star_apply, finiteImage_smul_apply,
        ← ha₁_eq, ← ha₂_eq]
      have hr_val := congrArg Subtype.val hr
      change star (a₂ : 𝔸f E) * (a₁ : 𝔸f E) = algebraMap E (𝔸f E) (q : E) * (r : 𝔸f E) at hr_val
      have hq_inv : algebraMap E (𝔸f E) (q : E)⁻¹ * algebraMap E (𝔸f E) (q : E) = 1 := by
        rw [← map_mul, inv_mul_cancel₀ hq_E, map_one]
      calc star (a₂ : 𝔸f E) * (algebraMap E (𝔸f E) (q : E)⁻¹ * (a₁ : 𝔸f E))
          = algebraMap E (𝔸f E) (q : E)⁻¹ * (star (a₂ : 𝔸f E) * (a₁ : 𝔸f E)) := by ring
        _ = algebraMap E (𝔸f E) (q : E)⁻¹ * (algebraMap E (𝔸f E) (q : E) * (r : 𝔸f E)) := by
              rw [hr_val]
        _ = (r : 𝔸f E) := by rw [← mul_assoc, hq_inv, one_mul]
    rw [h_dot]
    exact stdLattice.selfDualAddChar_eq_one_of_mem r.2
  rw [ratPhase, Complex.exp_eq_one_iff] at h_phase
  obtain ⟨n, hn⟩ := h_phase
  refine ⟨n, ?_⟩
  have h_real : ratRiemannForm ((q : E)⁻¹ • γ₁) γ₂ = (n : ℝ) := by
    have h1 : (ratRiemannForm ((q : E)⁻¹ • γ₁) γ₂ : ℂ) = (n : ℂ) := by
      apply mul_left_cancel₀ two_pi_I_ne_zero
      linear_combination hn
    exact_mod_cast h1
  have h_smul : realImage ((q : E)⁻¹ • γ₁) = ((q : ℝ)⁻¹ : ℝ) • realImage γ₁ := by
    ext ⟨τ, u⟩
    simp only [realImage_apply, Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀, map_natCast,
      Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]
    ring
  have h_rf : ratRiemannForm ((q : E)⁻¹ • γ₁) γ₂ =
      (q : ℝ)⁻¹ * (fockForm (InfinitePlace E × Unit)).riemannForm (realImage γ₁) (realImage γ₂) := by
    rw [ratRiemannForm, h_smul, map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [h_rf] at h_real
  have hq_r : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hq
  field_simp [hq_r] at h_real ⊢
  linarith

/-- **`IsHermitianAction` of `𝓞 E` on `(cmRealIdealLattice E I, cmScaledFockForm E q)`**
for EVERY CM field `E`, with `β = traceOneStarInt E`. -/
lemma isHermitianAction_cmScaledFockForm {I : Ideal (𝓞 E)} {q : ℕ} (hq_pos : 0 < q)
    (hIq : I * starIdeal I = Ideal.span {(q : 𝓞 E)}) :
    ThetaTori.IsHermitianAction (cmRealIdealLattice E I)
      (cmScaledFockForm E q (cmRealIdealLattice E I))
      (cmActionFock E Unit) (traceOneStarInt E) where
  map_mem a := by
    rintro _ ⟨γ, hγ, rfl⟩
    change cmActionFock E Unit a (realImage γ) ∈ cmRealIdealLattice E I
    rw [cmActionFock_realImage]
    exact ⟨_, mul_mem_idealMulLattice_cm a hγ, rfl⟩
  conj_symm x y := by
    rw [cmScaledFockForm_apply, cmScaledFockForm_apply, Complex.real_smul, Complex.real_smul,
      map_mul, Complex.conj_ofReal]
    congr 1
    simp [dotProduct, map_sum, mul_comm]
  pos x hx := by
    rw [cmScaledFockForm_apply, Complex.smul_re, smul_eq_mul]
    exact mul_pos (inv_pos.2 (Nat.cast_pos.2 hq_pos))
      (by
        obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.1 hx
        simpa [dotProduct, normSq_apply] using
          Finset.sum_pos' (fun j _ ↦ normSq_nonneg (x j)) ⟨i, Finset.mem_univ i, normSq_pos.2 hi⟩)
  adjoint a x y := by
    rw [cmScaledFockForm_apply, cmScaledFockForm_apply]
    congr 1
    simp only [dotProduct, cmActionFock_apply, Pi.star_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h_st : star (Φ i.1 (a : E)) = Φ i.1 ((star a : 𝓞 E) : E) := by
      change star (Φ i.1 (a : E)) = Φ i.1 (star (a : E))
      exact (map_star_complex (Φ i.1) (a : E)).symm
    rw [star_mul', mul_comm (star (Φ i.1 (a : E))), mul_assoc, h_st]
  riemannForm_integral := by
    rintro _ ⟨γ₁, h₁, rfl⟩ _ ⟨γ₂, h₂, rfl⟩
    obtain ⟨n, hn⟩ := exists_int_ratRiemannForm_eq_mul_cm hq_pos.ne' hIq h₁ h₂
    refine ⟨n, ?_⟩
    have hq_r : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hq_pos.ne'
    change (cmScaledFockForm E q (cmRealIdealLattice E I)).riemannForm (realImage γ₁) (realImage γ₂) = _
    rw [riemannForm_cmScaledFockForm, hn, inv_mul_cancel_left₀ hq_r]
  star_eq_one_sub := star_traceOneStarInt E

/-- `cmScaledFockMultiplier E q ^ q` agrees with `(semichar (finiteImage γ))⁻¹` on `realImage γ`. -/
lemma cmScaledFockMultiplier_pow_q_eq_inv_semichar {q : ℕ} (hq_pos : 0 < q) (γ : Unit → E) :
    cmScaledFockMultiplier E q (realImage γ) ^ q =
      (stdLattice.semichar (finiteImage γ))⁻¹ := by
  have h_rf_q : (q : ℂ) * ((cmScaledFockForm E q ⊥).riemannForm
        (cmActionFock E Unit (traceOneStarInt E) (realImage γ)) (realImage γ) : ℂ) =
      ((fockForm (InfinitePlace E × Unit)).riemannForm
        (cmActionFock E Unit (traceOneStarInt E) (realImage γ)) (realImage γ) : ℂ) := by
    rw [riemannForm_cmScaledFockForm]
    push_cast
    rw [← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hq_pos.ne'), one_mul]
  rw [cmScaledFockMultiplier, ThetaTori.canonicalMultiplier, ← Complex.exp_nat_mul]
  have h_exp_eq : (q : ℂ) * (Real.pi * Complex.I *
      ((cmScaledFockForm E q ⊥).riemannForm
        (cmActionFock E Unit (traceOneStarInt E) (realImage γ)) (realImage γ) : ℂ)) =
      Real.pi * Complex.I * ((fockForm (InfinitePlace E × Unit)).riemannForm
        (cmActionFock E Unit (traceOneStarInt E) (realImage γ)) (realImage γ) : ℂ) := by
    linear_combination (Real.pi * Complex.I) * h_rf_q
  rw [h_exp_eq]
  exact canonicalMultiplier_realImage (cmActionFock_traceOneStarInt E Unit) γ

/-- **Exact degree-`q` transfer to `IsThetaFunction (idealMulLattice E Unit I)` for EVERY CM field `E`.** -/
lemma isThetaFunction_of_mem_thetaSpace_pow_q_cm {I : Ideal (𝓞 E)} {q : ℕ} (hq_pos : 0 < q)
    {F : (InfinitePlace E × Unit → ℂ) → ℂ}
    (hF : F ∈ ((q : ℕ) • cmScaledFockForm E q (cmRealIdealLattice E I)).thetaSpace
      (cmScaledFockMultiplier E q ^ q)) :
    IsThetaFunction (idealMulLattice E Unit I) F := by
  refine ⟨hF.1, fun γ hγ ↦ ?_⟩
  ext z
  have hl_mem : realImage γ ∈ cmRealIdealLattice E I := ⟨γ, hγ, rfl⟩
  have h_per := hF.2 (realImage γ) hl_mem z
  have h_qB_apply (u v : InfinitePlace E × Unit → ℂ) :
      ((q : ℕ) • cmScaledFockForm E q (cmRealIdealLattice E I)) u v =
        fockForm (InfinitePlace E × Unit) u v := by
    rw [nsmul_cmScaledFockForm hq_pos.ne']
  rw [h_qB_apply, h_qB_apply] at h_per
  have h_chi : (cmScaledFockMultiplier E q ^ q) (realImage γ) =
      (stdLattice.semichar (finiteImage γ))⁻¹ := by
    rw [Pi.pow_apply]
    exact cmScaledFockMultiplier_pow_q_eq_inv_semichar hq_pos γ
  rw [h_chi] at h_per
  have h_semi_ne : stdLattice.semichar (finiteImage γ) ≠ 0 := by
    rw [semichar_finiteImage_eq_exp]
    exact Complex.exp_ne_zero _
  change stdLattice.semichar (finiteImage γ) *
      (Complex.exp (-(fockForm (InfinitePlace E × Unit) (realImage γ) z +
        fockForm (InfinitePlace E × Unit) (realImage γ) (realImage γ) / 2)) *
        F (z + realImage γ)) = F z
  rw [h_per]
  set s_ch : ℂ := stdLattice.semichar (finiteImage γ)
  set w_exp : ℂ := fockForm (InfinitePlace E × Unit) (realImage γ) z +
    fockForm (InfinitePlace E × Unit) (realImage γ) (realImage γ) / 2
  have h_exp : Complex.exp (-w_exp) * Complex.exp w_exp = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  calc s_ch * (Complex.exp (-w_exp) * (s_ch⁻¹ * Complex.exp w_exp * F z))
      = (s_ch * s_ch⁻¹) * (Complex.exp (-w_exp) * Complex.exp w_exp) * F z := by ring
    _ = F z := by rw [mul_inv_cancel₀ h_semi_ne, h_exp, one_mul, one_mul]

/-- **Principal polarization for every CM field `E`:**
`(cmScaledFockForm E q (cmRealIdealLattice E I)).dualLattice = cmRealIdealLattice E I`. -/
lemma dualLattice_cmScaledFockForm_eq_self {I : Ideal (𝓞 E)} {q : ℕ} (hq_pos : 0 < q)
    (hIq : I * starIdeal I = Ideal.span {(q : 𝓞 E)}) :
    (cmScaledFockForm E q (cmRealIdealLattice E I)).dualLattice = cmRealIdealLattice E I := by
  have h_herm := isHermitianAction_cmScaledFockForm hq_pos hIq
  apply le_antisymm _ h_herm.isAppellHumbert.le_dualLattice
  intro x hx
  have hq_mem : (q : 𝓞 E) ∈ I :=
    (Ideal.mul_le_left (I := I) (J := starIdeal I)) (hIq ▸ Ideal.subset_span rfl)
  have h_qx_dual : ∀ γ₀ ∈ idealLattice E Unit,
      ∃ n : ℤ, (fockForm (InfinitePlace E × Unit)).riemannForm x (realImage γ₀) = n := by
    intro γ₀ hγ₀
    have hqγ₀ : (q : E) • γ₀ ∈ idealMulLattice E Unit I :=
      smul_idealLattice_le_idealMulLattice_cm hq_mem ⟨γ₀, hγ₀, rfl⟩
    obtain ⟨n, hn⟩ := hx (realImage ((q : E) • γ₀)) ⟨_, hqγ₀, rfl⟩
    refine ⟨n, ?_⟩
    have h_smul : realImage ((q : E) • γ₀) = (q : ℝ) • realImage γ₀ := by
      ext ⟨τ, u⟩
      simp only [realImage_apply, Pi.smul_apply, map_mul, map_natCast, smul_eq_mul,
        Complex.real_smul, Complex.ofReal_natCast]
      exact mul_div_assoc _ _ _
    have h_rf : (cmScaledFockForm E q (cmRealIdealLattice E I)).riemannForm x
        (realImage ((q : E) • γ₀)) =
        (fockForm (InfinitePlace E × Unit)).riemannForm x (realImage γ₀) := by
      rw [h_smul, map_smul, smul_eq_mul, riemannForm_cmScaledFockForm, ← mul_assoc,
        mul_inv_cancel₀ (Nat.cast_ne_zero.2 hq_pos.ne'), one_mul]
    rwa [← h_rf]
  have hx_real : x ∈ realLattice E Unit := by
    refine dualLattice_fockForm_le_realLattice
      (isAppellHumbert_realLattice (cmActionFock_traceOneStarInt E Unit)) ?_
    rintro _ ⟨γ₀, hγ₀, rfl⟩
    exact h_qx_dual γ₀ hγ₀
  obtain ⟨γ, hγ_lat, hx_eq⟩ := mem_realLattice.1 hx_real
  have hx_eq' : realImage γ = x := hx_eq
  subst hx_eq'
  refine ⟨γ, ?_, rfl⟩
  intro u
  have hu : u = () := Subsingleton.elim u ()
  subst hu
  have h_mem_qO (c : 𝓞 E) (hc : c ∈ I) :
      algebraMap E (𝔸f E) (q : E)⁻¹ *
        (algebraMap E (𝔸f E) (star c : E) * finiteImage γ ()) ∈ Ô E := by
    have h_test : ∀ z ∈ stdLattice E Unit,
        stdLattice.selfDualAddChar E (star z ⬝ᵥ fun _ : Unit ↦
          algebraMap E (𝔸f E) (q : E)⁻¹ *
            (algebraMap E (𝔸f E) (star c : E) * finiteImage γ ())) = 1 := by
      have h_closed : IsClosed {z : Unit → 𝔸f E |
          z ∈ stdLattice E Unit →
            stdLattice.selfDualAddChar E (star z ⬝ᵥ fun _ : Unit ↦
              algebraMap E (𝔸f E) (q : E)⁻¹ *
                (algebraMap E (𝔸f E) (star c : E) * finiteImage γ ())) = 1} :=
        isClosed_imp stdLattice.isOpen_stdLattice (isClosed_eq (by fun_prop) continuous_const)
      refine fun z hz ↦ denseRange_finiteImage.induction_on z h_closed ?_ hz
      intro γ₀ hγ₀_std
      have hγ₀ : γ₀ ∈ idealLattice E Unit := mem_idealLattice.2 hγ₀_std
      have hcγ₀ : (c : E) • γ₀ ∈ idealMulLattice E Unit I :=
        smul_mem_idealMulLattice_of_mem hc hγ₀
      obtain ⟨n, hn⟩ := hx (realImage ((c : E) • γ₀)) ⟨_, hcγ₀, rfl⟩
      have h_rf : (q : ℝ)⁻¹ * ratRiemannForm γ ((c : E) • γ₀) = n := by
        simpa [riemannForm_cmScaledFockForm, ratRiemannForm] using hn
      have h_ph : ratPhase ((q : E)⁻¹ • γ) ((c : E) • γ₀) = 1 := by
        rw [ratPhase]
        have h_smul : realImage ((q : E)⁻¹ • γ) = ((q : ℝ)⁻¹ : ℝ) • realImage γ := by
          ext ⟨τ, _⟩
          simp only [realImage_apply, Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀, map_natCast,
            Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]
          ring
        have h1 : ratRiemannForm ((q : E)⁻¹ • γ) ((c : E) • γ₀) = n := by
          rw [ratRiemannForm, h_smul, map_smul, LinearMap.smul_apply, smul_eq_mul]
          exact h_rf
        rw [h1]
        simp [mul_comm _ (n : ℂ)]
      rw [ratPhase_eq] at h_ph
      convert h_ph using 2
      have h_st_c : star (algebraMap E (𝔸f E) (c : E)) = algebraMap E (𝔸f E) (star c : E) := by
        simp
      simp only [dotProduct, Fintype.sum_unique, Pi.star_apply, finiteImage_smul_apply,
        star_mul', h_st_c]
      ring
    exact (stdLattice.mem_stdLattice_iff_selfDualAddChar.2 h_test) ()
  have h_one_mem : (q : 𝓞 E) ∈ I * starIdeal I := by rw [hIq]; exact Ideal.subset_span rfl
  let xO : Ô E := ⟨finiteImage γ (), mem_idealLattice.1 hγ_lat ()⟩
  refine ⟨xO, ?_, rfl⟩
  have h_gen : ∀ y ∈ I * starIdeal I,
      algebraMap (𝓞 E) (Ô E) y * xO ∈
        (Ideal.span {(q : 𝓞 E)}).map (algebraMap (𝓞 E) (Ô E)) *
          I.map (algebraMap (𝓞 E) (Ô E)) := by
    intro y hy
    refine Submodule.mul_induction_on hy ?_ ?_
    · intro a ha b hb
      have hb' : star b ∈ I := mem_starIdeal_iff.1 hb
      let t : Ô E := ⟨algebraMap E (𝔸f E) (q : E)⁻¹ *
          (algebraMap E (𝔸f E) ((star (star b) : 𝓞 E) : E) * finiteImage γ ()),
        h_mem_qO (star b) hb'⟩
      have h_eq : algebraMap (𝓞 E) (Ô E) (a * b) * xO =
          algebraMap (𝓞 E) (Ô E) (q : 𝓞 E) * (algebraMap (𝓞 E) (Ô E) a * t) := by
        apply Subtype.ext
        have h_coe (r : 𝓞 E) : ((algebraMap (𝓞 E) (Ô E) r : Ô E) : 𝔸f E) =
            algebraMap E (𝔸f E) (r : E) := rfl
        simp only [Subring.coe_mul, h_coe, xO, t, star_star]
        have hq_mul : algebraMap E (𝔸f E) (q : E) * algebraMap E (𝔸f E) (q : E)⁻¹ = 1 := by
          rw [← map_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hq_pos.ne'), map_one]
        have h_ab : ((a * b : 𝓞 E) : E) = (a : E) * (b : E) := rfl
        have h_qc : ((q : 𝓞 E) : E) = (q : E) := by simp
        rw [h_ab, map_mul, h_qc]
        calc algebraMap E (𝔸f E) (a : E) * algebraMap E (𝔸f E) (b : E) * finiteImage γ ()
            = 1 * (algebraMap E (𝔸f E) (a : E) *
                (algebraMap E (𝔸f E) (b : E) * finiteImage γ ())) := by ring
          _ = _ := by rw [← hq_mul]; ring
      rw [h_eq]
      exact Ideal.mul_mem_mul (Ideal.mem_map_of_mem _ (Ideal.subset_span rfl))
        (Ideal.mul_mem_right t _ (Ideal.mem_map_of_mem _ ha))
    · intro a b ha hb
      rw [map_add, add_mul]
      exact add_mem ha hb
  have hq_prod := h_gen (q : 𝓞 E) h_one_mem
  rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton_mul] at hq_prod
  obtain ⟨w, hw_mem, hw_eq⟩ := hq_prod
  have hw_eq_x : w = xO := by
    apply Subtype.ext
    have hval := congrArg Subtype.val hw_eq
    change algebraMap E (𝔸f E) (q : E) * (w : 𝔸f E) =
      algebraMap E (𝔸f E) (q : E) * finiteImage γ () at hval
    have h_mul := congrArg (algebraMap E (𝔸f E) (q : E)⁻¹ * ·) hval
    have hq_inv : algebraMap E (𝔸f E) (q : E)⁻¹ * algebraMap E (𝔸f E) (q : E) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hq_pos.ne'), map_one]
    simpa only [← mul_assoc, hq_inv, one_mul] using h_mul
  rwa [← hw_eq_x]

open Classical in
omit [WeilData E] in
/-- For ANY CM field `E` and ANY prime `p` splitting completely in `E`, the `p`-adic places
`S_p = {placeOfEmb (ιₚ ∘ Φ τ) | τ : InfinitePlace E}` form a conjugate-disjoint CM-half of
`finPlacesAbove E p`, whose ideal product `𝔓 = ∏ w ∈ S_p, w.asIdeal` satisfies
`𝔓 * starIdeal 𝔓 = (p)` and `𝔓 ⊔ starIdeal 𝔓 = ⊤`. -/
lemma splitsCompletely_cmHalfPlaces_spec {p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    (hsplit : SplitsCompletely E p) :
    let S_p : Finset (FinPlace E) :=
      Finset.univ.image fun τ : InfinitePlace E ↦ placeOfEmb (p := p) (ιₚ.comp (Φ τ))
    let 𝔓 : Ideal (𝓞 E) := ∏ w ∈ S_p, w.asIdeal
    (∀ w ∈ S_p, w ∈ finPlacesAbove E p) ∧
    (∀ w ∈ S_p, star w ∉ S_p) ∧
    (∀ w ∈ finPlacesAbove E p, w ∈ S_p ∨ star w ∈ S_p) ∧
    𝔓 * starIdeal 𝔓 = Ideal.span {(p : 𝓞 E)} ∧
    𝔓 ⊔ starIdeal 𝔓 = ⊤ := by
  intro S_p 𝔓
  have hS_sub : ∀ w ∈ S_p, w ∈ finPlacesAbove E p := by
    intro w hw
    obtain ⟨τ, -, rfl⟩ := Finset.mem_image.1 hw
    exact (mem_finPlacesAbove_iff hp.out).2 (natCast_mem_placeOfEmb _)
  have h_emb_inj : Function.Injective (fun σ : E →+* ℂ ↦ placeOfEmb (p := p) (ιₚ.comp σ)) := by
    intro σ₁ σ₂ heq
    let φ_alg : PadicAlgCl p →+* ℂ_[p] := algebraMap (PadicAlgCl p) ℂ_[p]
    have hφ_inj : Function.Injective φ_alg := φ_alg.injective
    have h_img (σ : E →+* ℂ) : ∃ ψ : E →ₐ[ℚ] PadicAlgCl p,
        ∀ x : E, φ_alg (ψ x) = ιₚ (σ x) := by
      have h_alg (x : E) : ∃ y : PadicAlgCl p, φ_alg y = ιₚ (σ x) := by
        let P : Polynomial ℚ := minpoly ℚ x
        have hP_mon : P.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral x)
        let P_cp : Polynomial (PadicAlgCl p) := P.map (algebraMap ℚ (PadicAlgCl p))
        have hP_cp_mon : P_cp.Monic := hP_mon.map _
        have h_eval : Polynomial.eval (ιₚ (σ x)) (P_cp.map φ_alg) = 0 := by
          have h_map : P_cp.map φ_alg = P.map (algebraMap ℚ ℂ_[p]) := by
            rw [Polynomial.map_map]; congr 1; exact Subsingleton.elim _ _
          have h_rat : (ιₚ.comp σ).comp (algebraMap ℚ E) = algebraMap ℚ ℂ_[p] :=
            Subsingleton.elim _ _
          rw [h_map, Polynomial.eval_map, ← h_rat]
          have h0 := congrArg (ιₚ.comp σ) (minpoly.aeval ℚ x)
          simpa [P, Polynomial.aeval_def, Polynomial.hom_eval₂] using h0
        have h_fac := (IsAlgClosed.splits P_cp).eq_prod_roots
        rw [hP_cp_mon.leadingCoeff, map_one, one_mul] at h_fac
        have h_fac_cp := congrArg (Polynomial.map φ_alg) h_fac
        rw [Polynomial.map_multiset_prod] at h_fac_cp
        have h_ev := (congrArg (Polynomial.eval (ιₚ (σ x))) h_fac_cp).symm
        rw [h_eval, Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.mem_map] at h_ev
        obtain ⟨q, hq_mem, hq_ev⟩ := h_ev
        rw [Multiset.mem_map] at hq_mem
        obtain ⟨r, hr_mem, rfl⟩ := hq_mem
        rw [Multiset.mem_map] at hr_mem
        obtain ⟨y, -, rfl⟩ := hr_mem
        refine ⟨y, ?_⟩
        simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_C] at hq_ev
        exact (sub_eq_zero.1 hq_ev).symm
      choose f hf using h_alg
      refine ⟨{ toFun := f
                map_one' := hφ_inj (by rw [hf, map_one, map_one, map_one])
                map_mul' := fun a b ↦ hφ_inj (by rw [hf, map_mul, map_mul, map_mul, hf, hf])
                map_zero' := hφ_inj (by rw [hf, map_zero, map_zero, map_zero])
                map_add' := fun a b ↦ hφ_inj (by rw [hf, map_add, map_add, map_add, hf, hf])
                commutes' := fun q ↦ hφ_inj (by
                  rw [hf]
                  have h1 : (ιₚ.comp σ).comp (algebraMap ℚ E) =
                      φ_alg.comp (algebraMap ℚ (PadicAlgCl p)) := Subsingleton.elim _ _
                  exact congrFun (congrArg DFunLike.coe h1) q) }, hf⟩
    obtain ⟨ψ₁, hψ₁⟩ := h_img σ₁
    obtain ⟨ψ₂, hψ₂⟩ := h_img σ₂
    have h_pl_eq (σ : E →+* ℂ) (ψ : E →ₐ[ℚ] PadicAlgCl p) (hψ : ∀ x, φ_alg (ψ x) = ιₚ (σ x)) :
        placeOfEmb (p := p) ψ.toRingHom = placeOfEmb (p := p) (ιₚ.comp σ) := by
      apply IsDedekindDomain.HeightOneSpectrum.ext
      ext x
      rw [mem_placeOfEmb, mem_placeOfEmb]
      change ‖ψ (x : E)‖ < 1 ↔ ‖ιₚ (σ (x : E))‖ < 1
      rw [← hψ (x : E)]
      have h_iso : ‖φ_alg (ψ (x : E))‖ = ‖ψ (x : E)‖ := by
        change ‖algebraMap (PadicAlgCl p) ℂ_[p] (ψ (x : E))‖ = ‖ψ (x : E)‖
        exact UniformSpace.Completion.norm_coe _
      rw [h_iso]
    have h_same_pl : placeOfEmb (p := p) ψ₁.toRingHom = placeOfEmb (p := p) ψ₂.toRingHom := by
      rw [h_pl_eq σ₁ ψ₁ hψ₁, h_pl_eq σ₂ ψ₂ hψ₂]
      exact heq
    let w : FinPlace E := placeOfEmb (p := p) ψ₁.toRingHom
    have hw_above : w ∈ finPlacesAbove E p :=
      (mem_finPlacesAbove_iff hp.out).2 (natCast_mem_placeOfEmb _)
    have h_card1 : #(Finset.univ.filter fun τ : E →ₐ[ℚ] PadicAlgCl p ↦
        placeOfEmb (p := p) τ.toRingHom = w) = 1 := by
      rw [card_filter_placeOfEmb_eq_localDeg E hw_above]
      exact hsplit.localDeg_eq_one ((mem_finPlacesAbove_iff hp.out).1 hw_above)
    have hψ₁_mem : ψ₁ ∈ Finset.univ.filter fun τ : E →ₐ[ℚ] PadicAlgCl p ↦
        placeOfEmb (p := p) τ.toRingHom = w :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩
    have hψ₂_mem : ψ₂ ∈ Finset.univ.filter fun τ : E →ₐ[ℚ] PadicAlgCl p ↦
        placeOfEmb (p := p) τ.toRingHom = w :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, h_same_pl.symm⟩
    have hψ_eq : ψ₁ = ψ₂ := Finset.card_le_one.1 h_card1.le _ hψ₁_mem _ hψ₂_mem
    ext x
    exact ιₚ.injective (by rw [← hψ₁ x, ← hψ₂ x, hψ_eq])
  have hS_disj : ∀ w ∈ S_p, star w ∉ S_p := by
    intro w hw hstar_w
    obtain ⟨τ₁, -, rfl⟩ := Finset.mem_image.1 hw
    obtain ⟨τ₂, -, h_eq⟩ := Finset.mem_image.1 hstar_w
    rw [← ERH.VacuumDescent.placeOfEmb_comp_conj τ₁] at h_eq
    have h_ring_eq : Φ τ₂ = (starRingEnd ℂ).comp (Φ τ₁) := h_emb_inj h_eq
    have h_same_inf : τ₂ = τ₁ := by
      rw [← mk_Φ τ₂, ← mk_Φ τ₁, h_ring_eq, InfinitePlace.mk_eq_iff]
      exact Or.inr (RingHom.ext fun x ↦ by simp [ComplexEmbedding.conjugate])
    subst h_same_inf
    exact IsTotallyComplex.complexEmbedding_not_isReal (Φ τ₂)
      (ComplexEmbedding.isReal_iff.2 h_ring_eq.symm)
  have hS_card : #S_p = Fintype.card (InfinitePlace E) := by
    dsimp only [S_p]
    rw [Finset.card_image_of_injective _ (fun τ₁ τ₂ h ↦ by
      have h1 : Φ τ₁ = Φ τ₂ := h_emb_inj h
      rw [← mk_Φ τ₁, ← mk_Φ τ₂, h1]), Finset.card_univ]
  have h_star_inj : Function.Injective (star : FinPlace E → FinPlace E) := star_injective
  have hS_star_sub : S_p.image star ⊆ finPlacesAbove E p := by
    intro w hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hw
    have hv' := (mem_finPlacesAbove_iff hp.out).1 (hS_sub v hv)
    exact (mem_finPlacesAbove_iff hp.out).2 (by rwa [mem_star_place, star_natCast])
  have h_disj_sets : Disjoint S_p (S_p.image star) := by
    rw [Finset.disjoint_left]
    intro w hw hsw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hsw
    exact hS_disj v hv hw
  have h_union : S_p ∪ S_p.image star = finPlacesAbove E p := by
    refine Finset.eq_of_subset_of_card_le (Finset.union_subset (fun w hw ↦ hS_sub w hw) hS_star_sub) ?_
    rw [Finset.card_union_of_disjoint h_disj_sets, Finset.card_image_of_injective _ h_star_inj,
      hS_card, hsplit.card_finPlacesAbove hp.out, ← two_mul,
      show Module.finrank ℚ E = 2 * Fintype.card (InfinitePlace E) by
        simp [finrank_eq_two_mul_card_infinitePlace, Core.numInfPlaces]]
  have hS_cov : ∀ w ∈ finPlacesAbove E p, w ∈ S_p ∨ star w ∈ S_p := by
    intro w hw
    rw [← h_union, Finset.mem_union] at hw
    rcases hw with h1 | h2
    · exact Or.inl h1
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 h2
      exact Or.inr (by simpa using hv)
  have h_starP : starIdeal 𝔓 = ∏ w ∈ S_p.image star, w.asIdeal := by
    have h_map_prod : ∀ T : Finset (FinPlace E),
        starIdeal (∏ w ∈ T, w.asIdeal) = ∏ w ∈ T, starIdeal w.asIdeal := by
      intro T
      induction T using Finset.induction_on with
      | empty =>
        rw [Finset.prod_empty, Finset.prod_empty, Ideal.one_eq_top, starIdeal, Ideal.map_top]
      | insert a T ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha, starIdeal, Ideal.map_mul, ← starIdeal,
          ← starIdeal, ih]
    dsimp only [𝔓]
    rw [h_map_prod S_p, Finset.prod_image (fun _ _ _ _ h ↦ h_star_inj h)]
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    ext x
    rw [mem_starIdeal_iff, mem_star_place]
  have h_prod_all : ∏ w ∈ finPlacesAbove E p, w.asIdeal = Ideal.span {(p : 𝓞 E)} := by
    have hp_ne : (Ideal.span {(p : 𝓞 E)} : Ideal (𝓞 E)) ≠ ⊥ := by
      simp [hp.out.ne_zero]
    have h_fac := UniqueFactorizationMonoid.prod_normalizedFactors hp_ne
    have h_count (q : Ideal (𝓞 E))
        (hq : q ∈ UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(p : 𝓞 E)})) :
        Multiset.count q (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(p : 𝓞 E)})) = 1 := by
      have h_pos : 0 < Multiset.count q
          (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(p : 𝓞 E)})) :=
        Multiset.count_pos.2 hq
      have h_le1 : Multiset.count q
          (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(p : 𝓞 E)})) ≤ 1 := by
        by_contra h_gt
        have h_two : 2 ≤ Multiset.count q
            (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(p : 𝓞 E)})) := by omega
        have hq_prime : q.IsPrime :=
          Ideal.isPrime_of_prime (UniqueFactorizationMonoid.prime_of_normalized_factor q hq)
        have hq_ne : q ≠ ⊥ :=
          (UniqueFactorizationMonoid.prime_of_normalized_factor q hq).ne_zero
        let w : FinPlace E := ⟨q, hq_prime, hq_ne⟩
        have h_le_pow : Multiset.replicate 2 q ≤
            UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(p : 𝓞 E)}) :=
          Multiset.le_iff_count.2 fun r ↦ by
            by_cases hr : r = q
            · subst hr; simpa using h_two
            · simp [hr]
        have h_dvd_sq : q ^ 2 ∣ Ideal.span {(p : 𝓞 E)} := by
          have h_p := Multiset.prod_dvd_prod_of_le h_le_pow
          rw [Multiset.prod_replicate] at h_p
          exact h_p.trans h_fac.dvd
        have hp_w : (p : 𝓞 E) ∈ w.asIdeal := by
          have h1 : q ∣ Ideal.span {(p : 𝓞 E)} := (dvd_pow_self q two_ne_zero).trans h_dvd_sq
          exact Ideal.le_of_dvd h1 (Ideal.subset_span rfl)
        exact hsplit.notMem_sq hp_w (Ideal.le_of_dvd h_dvd_sq (Ideal.subset_span rfl))
      omega
    have h_map : (finPlacesAbove E p).val.map IsDedekindDomain.HeightOneSpectrum.asIdeal =
        UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(p : 𝓞 E)}) := by
      refine Multiset.ext.2 fun q ↦ ?_
      have h_lhs_nodup : ((finPlacesAbove E p).val.map
          IsDedekindDomain.HeightOneSpectrum.asIdeal).Nodup :=
        (finPlacesAbove E p).nodup.map (fun _ _ h ↦ IsDedekindDomain.HeightOneSpectrum.ext h)
      by_cases hq : q ∈ UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(p : 𝓞 E)})
      · have hq_prime : q.IsPrime :=
          Ideal.isPrime_of_prime (UniqueFactorizationMonoid.prime_of_normalized_factor q hq)
        have hq_ne : q ≠ ⊥ :=
          (UniqueFactorizationMonoid.prime_of_normalized_factor q hq).ne_zero
        let w : FinPlace E := ⟨q, hq_prime, hq_ne⟩
        have hw_mem : w ∈ finPlacesAbove E p := (mem_finPlacesAbove_iff hp.out).2 <|
          Ideal.le_of_dvd (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hq)
            (Ideal.subset_span rfl)
        have hq_in : q ∈ (finPlacesAbove E p).val.map IsDedekindDomain.HeightOneSpectrum.asIdeal :=
          Multiset.mem_map.2 ⟨w, hw_mem, rfl⟩
        rw [h_count q hq, Multiset.count_eq_one_of_mem h_lhs_nodup hq_in]
      · have hq_not_in : q ∉ (finPlacesAbove E p).val.map IsDedekindDomain.HeightOneSpectrum.asIdeal := by
          intro hq_in
          obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 hq_in
          have hp_w : (p : 𝓞 E) ∈ w.asIdeal := (mem_finPlacesAbove_iff hp.out).1 hw
          have hdvd : w.asIdeal ∣ Ideal.span {(p : 𝓞 E)} :=
            Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hp_w)
          obtain ⟨q', hq'_mem, hq'_ass⟩ :=
            UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hp_ne w.irreducible hdvd
          exact hq ((associated_iff_eq.1 hq'_ass) ▸ hq'_mem)
        rw [Multiset.count_eq_zero.2 hq_not_in, Multiset.count_eq_zero.2 hq]
    have h_ass : Associated (∏ w ∈ finPlacesAbove E p, w.asIdeal) (Ideal.span {(p : 𝓞 E)}) := by
      rw [Finset.prod_eq_multiset_prod, h_map]
      exact h_fac
    exact associated_iff_eq.1 h_ass
  have h_mul : 𝔓 * starIdeal 𝔓 = Ideal.span {(p : 𝓞 E)} := by
    rw [h_starP, ← Finset.prod_union h_disj_sets, h_union, h_prod_all]
  have h_cop : 𝔓 ⊔ starIdeal 𝔓 = ⊤ := by
    rw [← Ideal.isCoprime_iff_sup_eq]
    dsimp only [𝔓]
    rw [h_starP]
    refine IsCoprime.prod_left fun w hw ↦ IsCoprime.prod_right fun v hv ↦ ?_
    have hne : w ≠ v := fun heq ↦ by
      subst heq
      exact Finset.disjoint_left.1 h_disj_sets hw hv
    have hne_id : w.asIdeal ≠ v.asIdeal := fun h ↦ hne (IsDedekindDomain.HeightOneSpectrum.ext h)
    exact Ideal.isCoprime_iff_sup_eq.2 (w.isMaximal.coprime_of_ne v.isMaximal hne_id)
  exact ⟨hS_sub, hS_disj, hS_cov, h_mul, h_cop⟩

omit [WeilData E] in
/-- **Uniformly expanding CM integer `π' ∈ 𝓞 E` at a split prime `p` (`SplitsCompletely E p`)
for EVERY CM field `E`:**
Using `π' := ε⁻¹ * π²` (where `𝔓^h = (π)` and `π * star π = ε * p^h` with `star ε = ε`), we get
`π' * star π' = p^{2h}`, so `‖Φ τ (π' : E)‖ = p^h > 1` UNIFORMLY at EVERY infinite place `τ`
while `‖ιₚ (Φ τ (star π' : E))‖ = 1` at EVERY `τ`! -/
theorem exists_expanding_cmInt_of_splitsCompletely {p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    (hsplit : SplitsCompletely E p) :
    ∃ (π : 𝓞 E) (m : ℕ), 0 < m ∧ ¬ IsUnit π ∧ IsCoprime π (star π) ∧
      π * star π = (p : 𝓞 E) ^ m ∧
      (∀ τ : InfinitePlace E, ‖ιₚ (Φ τ (star π : E))‖ = 1) ∧
      (∀ τ : InfinitePlace E, 1 < ‖Φ τ (π : E)‖) := by
  classical
  let S_p : Finset (FinPlace E) :=
    Finset.univ.image fun τ : InfinitePlace E ↦ placeOfEmb (p := p) (ιₚ.comp (Φ τ))
  let 𝔓 : Ideal (𝓞 E) := ∏ w ∈ S_p, w.asIdeal
  obtain ⟨hS_sub, hS_disj, _, hP_mul, hP_cop⟩ := splitsCompletely_cmHalfPlaces_spec (E := E) hsplit
  have hP_ne_bot : 𝔓 ≠ ⊥ := by
    intro hbot
    have hmul : 𝔓 * starIdeal 𝔓 = Ideal.span {(p : 𝓞 E)} := hP_mul
    rw [hbot, Ideal.bot_mul] at hmul
    have hp_mem : (p : 𝓞 E) ∈ (⊥ : Ideal (𝓞 E)) := hmul ▸ Ideal.subset_span rfl
    exact hp.out.ne_zero (Nat.cast_eq_zero.1 (Ideal.mem_bot.1 hp_mem))
  have hP_ne_top : 𝔓 ≠ ⊤ := by
    intro htop
    have hmul : 𝔓 * starIdeal 𝔓 = Ideal.span {(p : 𝓞 E)} := hP_mul
    have h_st_top : starIdeal 𝔓 = ⊤ := by rw [htop, starIdeal, Ideal.map_top]
    rw [h_st_top, htop, Ideal.top_mul] at hmul
    have hunit : IsUnit (p : 𝓞 E) := Ideal.span_singleton_eq_top.1 hmul.symm
    obtain ⟨τ₀⟩ := (inferInstance : Nonempty (InfinitePlace E))
    let w₀ : FinPlace E := placeOfEmb (p := p) (ιₚ.comp (Φ τ₀))
    have hp_w₀ : (p : 𝓞 E) ∈ w₀.asIdeal := natCast_mem_placeOfEmb _
    exact w₀.isMaximal.ne_top (Ideal.eq_top_of_isUnit_mem _ hp_w₀ hunit)
  let cl : ClassGroup (𝓞 E) := ClassGroup.mk0 ⟨𝔓, mem_nonZeroDivisors_of_ne_zero hP_ne_bot⟩
  let h : ℕ := orderOf cl
  have hh_pos : 0 < h := orderOf_pos cl
  have h_princ : Submodule.IsPrincipal (𝔓 ^ h) := by
    have h1 : ClassGroup.mk0 ⟨𝔓 ^ h, mem_nonZeroDivisors_of_ne_zero (pow_ne_zero h hP_ne_bot)⟩ = 1 := by
      have h_pow : ClassGroup.mk0 ⟨𝔓 ^ h, mem_nonZeroDivisors_of_ne_zero (pow_ne_zero h hP_ne_bot)⟩ =
          cl ^ h := by
        rw [← map_pow]
        congr 1
      rw [h_pow]
      exact pow_orderOf_eq_one cl
    exact (ClassGroup.mk0_eq_one_iff (mem_nonZeroDivisors_of_ne_zero (pow_ne_zero h hP_ne_bot))).1 h1
  obtain ⟨π₀, hπ₀_span⟩ := h_princ
  have hπ₀_eq : Ideal.span {π₀} = 𝔓 ^ h := hπ₀_span.symm
  have h_star_π₀ : Ideal.span {star π₀} = starIdeal 𝔓 ^ h := by
    have h1 := congrArg starIdeal hπ₀_eq
    change Ideal.map (starRingAut (R := 𝓞 E)).toRingHom (Ideal.span {π₀}) =
      Ideal.map (starRingAut (R := 𝓞 E)).toRingHom (𝔓 ^ h) at h1
    rw [Ideal.map_span, Set.image_singleton, Ideal.map_pow] at h1
    exact h1
  have h_prod_span : Ideal.span {π₀ * star π₀} = Ideal.span {(p : 𝓞 E) ^ h} := by
    rw [← Ideal.span_singleton_mul_span_singleton, hπ₀_eq, h_star_π₀, ← mul_pow, hP_mul,
      Ideal.span_singleton_pow]
  obtain ⟨ε, hε_eq⟩ := Ideal.span_singleton_eq_span_singleton.1 h_prod_span.symm
  -- `hε_eq : (p : 𝓞 E) ^ h * (ε : 𝓞 E) = π₀ * star π₀`, and `star ε = ε`!
  have hp_pow_ne : ((p : 𝓞 E) ^ h) ≠ 0 := pow_ne_zero h (Nat.cast_ne_zero.2 hp.out.ne_zero)
  have hstar_ε : star (ε : 𝓞 E) = (ε : 𝓞 E) := by
    have h1 : (p : 𝓞 E) ^ h * star (ε : 𝓞 E) = (p : 𝓞 E) ^ h * (ε : 𝓞 E) := by
      have h_st := congrArg star hε_eq
      simp only [star_mul, star_pow, star_natCast, star_star] at h_st
      rw [mul_comm (star (ε : 𝓞 E))] at h_st
      exact h_st.trans hε_eq.symm
    exact mul_left_cancel₀ hp_pow_ne h1
  let π : 𝓞 E := (ε⁻¹ : (𝓞 E)ˣ) * π₀ ^ 2
  have hπ_span : Ideal.span {π} = 𝔓 ^ (2 * h) := by
    have h_eq : Ideal.span {π} = Ideal.span {π₀ ^ 2} := by
      rw [Ideal.span_singleton_eq_span_singleton]
      exact ⟨ε, by dsimp only [π]; rw [mul_comm _ (ε : 𝓞 E), ← mul_assoc, Units.mul_inv, one_mul]⟩
    rw [h_eq, ← Ideal.span_singleton_pow, hπ₀_eq, ← pow_mul, mul_comm]
  have hstar_π_span : Ideal.span {star π} = starIdeal 𝔓 ^ (2 * h) := by
    have h1 := congrArg starIdeal hπ_span
    change Ideal.map (starRingAut (R := 𝓞 E)).toRingHom (Ideal.span {π}) =
      Ideal.map (starRingAut (R := 𝓞 E)).toRingHom (𝔓 ^ (2 * h)) at h1
    rw [Ideal.map_span, Set.image_singleton, Ideal.map_pow] at h1
    exact h1
  have hπ_not_unit : ¬ IsUnit π := by
    intro hu
    have htop : 𝔓 ^ (2 * h) = ⊤ := hπ_span.symm.trans (Ideal.span_singleton_eq_top.2 hu)
    have hle : 𝔓 ^ (2 * h) ≤ 𝔓 := Ideal.pow_le_self (by omega)
    exact hP_ne_top (top_le_iff.1 (htop ▸ hle))
  have hπ_cop : IsCoprime π (star π) := by
    rw [← Ideal.isCoprime_span_singleton_iff, hπ_span, hstar_π_span]
    exact ((Ideal.isCoprime_iff_sup_eq.2 hP_cop).pow_left (m := 2 * h)).pow_right (n := 2 * h)
  have hπ_mul_star : π * star π = (p : 𝓞 E) ^ (2 * h) := by
    have h_st_inv : star ((ε⁻¹ : (𝓞 E)ˣ) : 𝓞 E) = ((ε⁻¹ : (𝓞 E)ˣ) : 𝓞 E) := by
      have h1 : (ε : 𝓞 E) * star ((ε⁻¹ : (𝓞 E)ˣ) : 𝓞 E) = 1 := by
        rw [← hstar_ε, ← star_mul, Units.inv_mul, star_one]
      have h2 := congrArg (((ε⁻¹ : (𝓞 E)ˣ) : 𝓞 E) * ·) h1
      simpa [← mul_assoc] using h2
    have h_mul : π * star π = ((ε⁻¹ : (𝓞 E)ˣ) : 𝓞 E) ^ 2 * (π₀ * star π₀) ^ 2 := by
      dsimp only [π]
      rw [star_mul, star_pow, h_st_inv]
      ring
    rw [h_mul, ← hε_eq, mul_pow, ← mul_assoc, mul_comm (((ε⁻¹ : (𝓞 E)ˣ) : 𝓞 E) ^ 2), mul_assoc,
      ← mul_pow, Units.inv_mul, one_pow, mul_one, ← pow_mul, mul_comm]
  have h_star_norm (τ : InfinitePlace E) : ‖ιₚ (Φ τ (star π : E))‖ = 1 := by
    have hle : ‖ιₚ (Φ τ (star π : E))‖ ≤ 1 :=
      norm_le_one_of_isIntegral ιₚ ((star π).2.map (Φ τ).toIntAlgHom)
    refine le_antisymm hle (le_of_not_gt fun hlt ↦ ?_)
    let w : FinPlace E := placeOfEmb (p := p) (ιₚ.comp (Φ τ))
    have hw_mem : w ∈ S_p := Finset.mem_image.2 ⟨τ, Finset.mem_univ τ, rfl⟩
    have h_st_in : star π ∈ w.asIdeal := (mem_placeOfEmb _ _).2 hlt
    have hP_le_w : 𝔓 ≤ w.asIdeal := by
      dsimp only [𝔓]
      exact Ideal.le_of_dvd (Finset.dvd_prod_of_mem _ hw_mem)
    have h_pi_in : π ∈ w.asIdeal :=
      hP_le_w ((Ideal.pow_le_self (by omega)) (hπ_span ▸ Ideal.subset_span rfl))
    obtain ⟨u, v, huv⟩ := hπ_cop
    have h1_mem : (1 : 𝓞 E) ∈ w.asIdeal :=
      huv ▸ add_mem (Ideal.mul_mem_left _ _ h_pi_in) (Ideal.mul_mem_left _ _ h_st_in)
    exact w.isMaximal.ne_top (Ideal.eq_top_of_isUnit_mem _ h1_mem isUnit_one)
  have h_norm_gt (τ : InfinitePlace E) : 1 < ‖Φ τ (π : E)‖ := by
    have hsq : ‖Φ τ (π : E)‖ ^ 2 = (p : ℝ) ^ (2 * h) := by
      have h1 : ((‖Φ τ (π : E)‖ ^ 2 : ℝ) : ℂ) = ((p : ℂ) ^ (2 * h)) := by
        rw [Complex.ofReal_pow, ← Complex.mul_conj']
        change Φ τ (π : E) * star (Φ τ (π : E)) = _
        rw [← map_star_complex (Φ τ), ← map_mul]
        have h2 := congrArg (fun a : 𝓞 E ↦ Φ τ (a : E)) hπ_mul_star
        simpa [map_pow, map_natCast] using h2
      exact_mod_cast h1
    have hgt1 : (1 : ℝ) < (p : ℝ) ^ (2 * h) :=
      one_lt_pow₀ (by exact_mod_cast hp.out.one_lt) (by omega)
    nlinarith [norm_nonneg (Φ τ (π : E))]
  exact ⟨π, 2 * h, by omega, hπ_not_unit, hπ_cop, hπ_mul_star, h_star_norm, h_norm_gt⟩

/-- **UNCONDITIONAL Analytic Good Reduction (`HasMultiplicativeNorm`) for EVERY CM field `E`**
on `m • cmRealIdealLattice E I` at every prime `p` splitting completely in `E` with `p ∤ m`
and `I * starIdeal I = (q)`. -/
theorem hasMultiplicativeNorm_nsmul_cmRealIdealLattice
    {p q m : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    (hsplit_p : SplitsCompletely E p)
    (hq_pos : 0 < q) (hm_ne : m ≠ 0) (hp_m : ¬ p ∣ m)
    {I : Ideal (𝓞 E)} (hIq : I * starIdeal I = Ideal.span {(q : 𝓞 E)}) :
    let L : Submodule ℤ (InfinitePlace E × Unit → ℂ) := (m : ℤ) • cmRealIdealLattice E I
    ThetaTori.HasMultiplicativeNorm (padicPlaceValuation p) L := by
  intro L
  have hq_mem : (q : 𝓞 E) ∈ I :=
    (Ideal.mul_le_left (I := I) (J := starIdeal I)) (hIq ▸ Ideal.subset_span rfl)
  have : IsFullRankLattice (cmRealIdealLattice E I) :=
    isFullRankLattice_cmRealIdealLattice hq_pos.ne' hq_mem
  have : IsFullRankLattice L := isFullRankLattice_nsmul_cm (cmRealIdealLattice E I) hm_ne
  let B_L : ThetaTori.LatticeForm L := cmScaledFockForm E q L
  have h_herm0 := isHermitianAction_cmScaledFockForm hq_pos hIq
  have h_herm : ThetaTori.IsHermitianAction L B_L (cmActionFock E Unit) (traceOneStarInt E) :=
    { map_mem := fun a ↦ by
        rintro _ ⟨x, hx, rfl⟩
        change cmActionFock E Unit a ((m : ℤ) • x) ∈ L
        rw [map_zsmul]
        exact Submodule.smul_mem_pointwise_smul _ (m : ℤ) _ (h_herm0.map_mem a x hx)
      conj_symm := h_herm0.conj_symm
      pos := h_herm0.pos
      adjoint := h_herm0.adjoint
      riemannForm_integral := by
        rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
        obtain ⟨n, hn⟩ := h_herm0.riemannForm_integral x hx y hy
        refine ⟨(m : ℤ) * (m : ℤ) * n, ?_⟩
        change B_L.riemannForm ((m : ℤ) • x) ((m : ℤ) • y) = _
        have h1 : B_L.riemannForm ((m : ℤ) • x) ((m : ℤ) • y) =
            (m : ℝ) * ((m : ℝ) * B_L.riemannForm x y) := by
          rw [map_zsmul, map_zsmul, LinearMap.smul_apply, zsmul_eq_mul, zsmul_eq_mul]
          push_cast; ring
        have h_eq : B_L.riemannForm x y = (n : ℝ) := hn
        rw [h1, h_eq]; push_cast; ring
      star_eq_one_sub := h_herm0.star_eq_one_sub }
  have h_dual : ∀ a ∈ B_L.dualLattice, (m * m) • a ∈ L := by
    intro a ha
    have hma_dual : (m : ℤ) • a ∈ (cmScaledFockForm E q (cmRealIdealLattice E I)).dualLattice := by
      intro l hl
      obtain ⟨n, hn⟩ := ha ((m : ℤ) • l) (Submodule.smul_mem_pointwise_smul l (m : ℤ) _ hl)
      refine ⟨n, ?_⟩
      have h1 : (cmScaledFockForm E q (cmRealIdealLattice E I)).riemannForm ((m : ℤ) • a) l =
          (m : ℝ) * (cmScaledFockForm E q (cmRealIdealLattice E I)).riemannForm a l := by
        rw [map_zsmul, LinearMap.smul_apply, zsmul_eq_mul]; push_cast; rfl
      have h2 : B_L.riemannForm a ((m : ℤ) • l) =
          (m : ℝ) * (cmScaledFockForm E q (cmRealIdealLattice E I)).riemannForm a l := by
        rw [map_zsmul, zsmul_eq_mul]; push_cast; rfl
      rw [h1, ← h2, hn]
    rw [dualLattice_cmScaledFockForm_eq_self hq_pos hIq] at hma_dual
    have h_eq : (m * m) • a = (m : ℤ) • ((m : ℤ) • a) := by rw [smul_smul]; norm_cast
    rw [h_eq]
    exact Submodule.smul_mem_pointwise_smul _ (m : ℤ) _ hma_dual
  have hp_m2 : ¬ p ∣ m * m := hp.out.not_dvd_mul hp_m hp_m
  have hvp_lt : padicPlaceValuation p (p : ℂ) < 1 := by
    change (‖ιₚ (p : ℂ)‖₊ : ℝ) < 1
    rw [coe_nnNorm, map_natCast, New.norm_p_eq_inv]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
  obtain ⟨π, k₀, hk₀_pos, hπ_not_unit, hπ_cop, hπ_mul_star, hπ_star_norm, hπ_gt⟩ :=
    exists_expanding_cmInt_of_splitsCompletely (E := E) hsplit_p
  refine ThetaTori.hasMultiplicativeNorm_of_expanding h_herm hp_m2 h_dual hp.out hvp_lt ?_
  rw [Filter.frequently_iff]
  intro U hU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
  -- Since `π * star π = p ^ k₀`, `‖Φ τ π‖ = √(p ^ k₀) > 1` is constant across all `τ`!
  let r_inv : ℝ := ((p : ℝ) ^ k₀)⁻¹
  have hr_lt : r_inv < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by exact_mod_cast hp.out.one_lt) hk₀_pos.ne')
  have hr_nn : 0 ≤ r_inv := inv_nonneg.2 (by positivity)
  obtain ⟨n₀, hn₀⟩ := exists_pow_lt_of_lt_one hε hr_lt
  let n_exp : ℕ := 2 * (n₀ + 1)
  have hn_pos : 0 < n_exp := by omega
  let c : 𝓞 E := π ^ n_exp
  have hc_norm_eq (τ : InfinitePlace E) : ‖(Φ τ (c : E))⁻¹‖ = r_inv ^ (n₀ + 1) := by
    have h_norm_π : ‖Φ τ (π : E)‖ ^ 2 = (p : ℝ) ^ k₀ := by
      have h1 : ((‖Φ τ (π : E)‖ ^ 2 : ℝ) : ℂ) = ((p : ℂ) ^ k₀) := by
        rw [Complex.ofReal_pow, ← Complex.mul_conj']
        change Φ τ (π : E) * star (Φ τ (π : E)) = _
        rw [← map_star_complex (Φ τ), ← map_mul]
        have h2 := congrArg (fun a : 𝓞 E ↦ Φ τ (a : E)) hπ_mul_star
        simpa [map_pow, map_natCast] using h2
      exact_mod_cast h1
    have h_norm_c : ‖Φ τ (c : E)‖ = ((p : ℝ) ^ k₀) ^ (n₀ + 1) := by
      change ‖Φ τ ((π : E) ^ (2 * (n₀ + 1)))‖ = _
      rw [map_pow, norm_pow, pow_mul, h_norm_π]
    rw [norm_inv, h_norm_c, ← inv_pow]
  have hr_pow_lt : r_inv ^ (n₀ + 1) < ε :=
    (pow_le_pow_of_le_one hr_nn hr_lt.le (Nat.le_succ n₀)).trans_lt hn₀
  have hc_ne (τ : InfinitePlace E) : Φ τ (c : E) ≠ 0 := by
    change Φ τ ((π : E) ^ n_exp) ≠ 0
    rw [map_pow]
    exact pow_ne_zero _ (norm_pos_iff.1 (by linarith [hπ_gt τ]))
  let e : (InfinitePlace E × Unit → ℂ) →L[ℂ] (InfinitePlace E × Unit → ℂ) :=
    ContinuousLinearMap.pi fun x ↦ (Φ x.1 (c : E))⁻¹ • ContinuousLinearMap.proj x
  refine ⟨e, hball ?_, c, k₀ * n_exp, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Metric.mem_ball, dist_zero_right]
    have h_op : ‖e‖ ≤ r_inv ^ (n₀ + 1) := by
      rw [ContinuousLinearMap.opNorm_le_iff (pow_nonneg hr_nn _)]
      intro v
      rw [pi_norm_le_iff_of_nonneg (mul_nonneg (pow_nonneg hr_nn _) (norm_nonneg v))]
      intro x
      change ‖(Φ x.1 (c : E))⁻¹ * v x‖ ≤ _
      rw [norm_mul, hc_norm_eq x.1]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v x) (pow_nonneg hr_nn _)
    exact h_op.trans_lt hr_pow_lt
  · intro x
    ext i
    change Φ i.1 (c : E) * ((Φ i.1 (c : E))⁻¹ * x i) = x i
    exact mul_inv_cancel_left₀ (hc_ne i.1) (x i)
  · intro hu
    exact hπ_not_unit ((isUnit_pow_iff hn_pos.ne').1 hu)
  · simpa [c] using hπ_cop.pow
  · rw [pow_mul]
    exact pow_dvd_pow_of_dvd ⟨star π, hπ_mul_star.symm⟩ n_exp
  · rw [padicPlaceValuation_eq_one_iff]
    change ‖ιₚ (cmActionFock E Unit (star c)).det‖ = 1
    rw [det_cmActionFock, map_prod, norm_prod]
    refine Finset.prod_eq_one fun x _ ↦ ?_
    have h_eq : Φ x.1 ((star c : 𝓞 E) : E) = Φ x.1 (star π : E) ^ n_exp := by
      change Φ x.1 (star ((π : E) ^ n_exp)) = _
      rw [star_pow, map_pow]
    rw [h_eq, map_pow, norm_pow, hπ_star_norm x.1, one_pow]

/-- **UNCONDITIONAL `HasGoodReduction` for EVERY CM field `E`**
on `(k • cmScaledFockForm E q (m • L_I), cmScaledFockMultiplier E q ^ k)` at `padicPlaceValuation p`
with any level `r > 1` prime to `p` whenever `SplitsCompletely E p`, `p ∤ m`, and `p ∤ k`. -/
theorem hasGoodReduction_nsmul_cmRealIdealLattice
    {p q m k r : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    (hsplit_p : SplitsCompletely E p)
    (hq_pos : 0 < q) (hm_ne : m ≠ 0) (hp_m : ¬ p ∣ m)
    (hk_ne : k ≠ 0) (hp_k : ¬ p ∣ k) (hr_gt : 1 < r) (hp_r : ¬ p ∣ r)
    {I : Ideal (𝓞 E)} (hIq : I * starIdeal I = Ideal.span {(q : 𝓞 E)}) :
    let L : Submodule ℤ (InfinitePlace E × Unit → ℂ) := (m : ℤ) • cmRealIdealLattice E I
    ThetaTori.HasGoodReduction (k • cmScaledFockForm E q L)
      (cmScaledFockMultiplier E q ^ k) (padicPlaceValuation p) r := by
  intro L
  have hq_mem : (q : 𝓞 E) ∈ I :=
    (Ideal.mul_le_left (I := I) (J := starIdeal I)) (hIq ▸ Ideal.subset_span rfl)
  have : IsFullRankLattice (cmRealIdealLattice E I) :=
    isFullRankLattice_cmRealIdealLattice hq_pos.ne' hq_mem
  have : IsFullRankLattice L := isFullRankLattice_nsmul_cm (cmRealIdealLattice E I) hm_ne
  have h_herm0 := isHermitianAction_cmScaledFockForm hq_pos hIq
  have h_herm : ThetaTori.IsHermitianAction L (cmScaledFockForm E q L)
      (cmActionFock E Unit) (traceOneStarInt E) :=
    { map_mem := fun a ↦ by
        rintro _ ⟨x, hx, rfl⟩
        change cmActionFock E Unit a ((m : ℤ) • x) ∈ L
        rw [map_zsmul]
        exact Submodule.smul_mem_pointwise_smul _ (m : ℤ) _ (h_herm0.map_mem a x hx)
      conj_symm := h_herm0.conj_symm
      pos := h_herm0.pos
      adjoint := h_herm0.adjoint
      riemannForm_integral := by
        rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
        obtain ⟨n, hn⟩ := h_herm0.riemannForm_integral x hx y hy
        refine ⟨(m : ℤ) * (m : ℤ) * n, ?_⟩
        change (cmScaledFockForm E q L).riemannForm ((m : ℤ) • x) ((m : ℤ) • y) = _
        have h1 : (cmScaledFockForm E q L).riemannForm ((m : ℤ) • x) ((m : ℤ) • y) =
            (m : ℝ) * ((m : ℝ) * (cmScaledFockForm E q L).riemannForm x y) := by
          rw [map_zsmul, map_zsmul, LinearMap.smul_apply, zsmul_eq_mul, zsmul_eq_mul]
          push_cast; ring
        have h_eq : (cmScaledFockForm E q L).riemannForm x y = (n : ℝ) := hn
        rw [h1, h_eq]; push_cast; ring
      star_eq_one_sub := h_herm0.star_eq_one_sub }
  have h_amp : ThetaTori.IsAmpleType (k • cmScaledFockForm E q L) (cmScaledFockMultiplier E q ^ k) :=
    h_herm.isAmpleType.nsmul hk_ne
  have h_dual1 : ∀ a ∈ (cmScaledFockForm E q L).dualLattice, (m * m) • a ∈ L := by
    intro a ha
    have hma_dual : (m : ℤ) • a ∈ (cmScaledFockForm E q (cmRealIdealLattice E I)).dualLattice := by
      intro l hl
      obtain ⟨n, hn⟩ := ha ((m : ℤ) • l) (Submodule.smul_mem_pointwise_smul l (m : ℤ) _ hl)
      refine ⟨n, ?_⟩
      have h1 : (cmScaledFockForm E q (cmRealIdealLattice E I)).riemannForm ((m : ℤ) • a) l =
          (m : ℝ) * (cmScaledFockForm E q (cmRealIdealLattice E I)).riemannForm a l := by
        rw [map_zsmul, LinearMap.smul_apply, zsmul_eq_mul]; push_cast; rfl
      have h2 : (cmScaledFockForm E q L).riemannForm a ((m : ℤ) • l) =
          (m : ℝ) * (cmScaledFockForm E q (cmRealIdealLattice E I)).riemannForm a l := by
        rw [map_zsmul, zsmul_eq_mul]; push_cast; rfl
      rw [h1, ← h2, hn]
    rw [dualLattice_cmScaledFockForm_eq_self hq_pos hIq] at hma_dual
    have h_eq : (m * m) • a = (m : ℤ) • ((m : ℤ) • a) := by rw [smul_smul]; norm_cast
    rw [h_eq]
    exact Submodule.smul_mem_pointwise_smul _ (m : ℤ) _ hma_dual
  have h_dual : ∃ N : ℕ, padicPlaceValuation p (N : ℂ) = 1 ∧
      ∀ a ∈ (k • cmScaledFockForm E q L).dualLattice, N • a ∈ L := by
    refine ⟨m * m * k, ?_, fun a ha ↦ ?_⟩
    · exact padicPlaceValuation_natCast_eq_one
        (hp.out.coprime_iff_not_dvd.2 (hp.out.not_dvd_mul (hp.out.not_dvd_mul hp_m hp_m) hp_k))
    · rw [mul_smul]
      refine h_dual1 (k • a) fun l hl ↦ ?_
      obtain ⟨n, hn⟩ := ha l hl
      refine ⟨n, ?_⟩
      change (cmScaledFockForm E q L).riemannForm (k • a) l = n
      have h_eq : (cmScaledFockForm E q L).riemannForm (k • a) l =
          (k • cmScaledFockForm E q L).riemannForm a l := by
        change ((cmScaledFockForm E q L (k • a) l - cmScaledFockForm E q L l (k • a)).im) / (2 * Real.pi) =
          (((k • cmScaledFockForm E q L) a l - (k • cmScaledFockForm E q L) l a).im) / (2 * Real.pi)
        simp only [map_nsmul, _root_.smul_apply]
      rw [h_eq, hn]
  exact ⟨h_amp, h_dual, padicPlaceValuation_natCast_eq_one (hp.out.coprime_iff_not_dvd.2 hp_r),
    hr_gt, hasMultiplicativeNorm_nsmul_cmRealIdealLattice hsplit_p hq_pos hm_ne hp_m hIq⟩

end GeneralCMGoodReduction

/-! ## Section 2: General-`k` Mixed-Row Factorization `(βE) = I_A * I_B * I_q`, CRT Decomposition, and Unconditional Weil-Schrödinger Package -/

section MixedRowFactorization

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

open Classical in
/-- For any CM field `E` and any prime `p` splitting completely in `E`, the map
`τ ↦ placeOfEmb (ιₚ ∘ Φ τ)` is injective, its image `S_p` is disjoint from `star '' S_p`,
`∏ w ∈ finPlacesAbove E p, w.asIdeal = (p)`, and every `w ∈ finPlacesAbove E p` has
`Ideal.absNorm w.asIdeal = p`. -/
lemma splitsCompletely_finPlacesAbove_props {E : Type} [Field E] [CMType E]
    {p : ℕ} [hp : Fact p.Prime] [PadicPlace p] (hsplit : SplitsCompletely E p) :
    Function.Injective (fun τ : InfinitePlace E ↦ placeOfEmb (p := p) (ιₚ.comp (Φ τ))) ∧
    (∏ w ∈ finPlacesAbove E p, w.asIdeal = Ideal.span {(p : 𝓞 E)}) ∧
    (∀ w ∈ finPlacesAbove E p, Ideal.absNorm w.asIdeal = p) := by
  let S_p : Finset (FinPlace E) :=
    Finset.univ.image fun τ : InfinitePlace E ↦ placeOfEmb (p := p) (ιₚ.comp (Φ τ))
  obtain ⟨hS_sub, hS_disj, hS_cov, hP_mul, -⟩ := splitsCompletely_cmHalfPlaces_spec (E := E) hsplit
  have h_star_inj : Function.Injective (star : FinPlace E → FinPlace E) := star_injective
  have h_disj : Disjoint S_p (S_p.image star) := by
    rw [Finset.disjoint_left]
    intro w hw hsw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hsw
    exact hS_disj v hv hw
  have h_union : S_p ∪ S_p.image star = finPlacesAbove E p := by
    ext w
    rw [Finset.mem_union]
    constructor
    · rintro (hw | hsw)
      · exact hS_sub w hw
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hsw
        exact (mem_finPlacesAbove_iff hp.out).2 (by
          rw [mem_star_place, star_natCast]; exact (mem_finPlacesAbove_iff hp.out).1 (hS_sub v hv))
    · intro hw
      rcases hS_cov w hw with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (Finset.mem_image.2 ⟨star w, h2, star_star w⟩)
  have hS_card : #S_p = Fintype.card (InfinitePlace E) := by
    have h1 := congrArg Finset.card h_union
    rw [Finset.card_union_of_disjoint h_disj, Finset.card_image_of_injective _ h_star_inj,
      hsplit.card_finPlacesAbove hp.out, ← two_mul,
      show Module.finrank ℚ E = 2 * Fintype.card (InfinitePlace E) by
        simp [finrank_eq_two_mul_card_infinitePlace, Core.numInfPlaces]] at h1
    omega
  have h_inj : Function.Injective (fun τ : InfinitePlace E ↦ placeOfEmb (p := p) (ιₚ.comp (Φ τ))) := by
    have h_card_eq : (Finset.univ.image fun τ : InfinitePlace E ↦
        placeOfEmb (p := p) (ιₚ.comp (Φ τ))).card = (Finset.univ : Finset (InfinitePlace E)).card := by
      simpa [S_p] using hS_card
    have h_injOn := Finset.injOn_of_card_image_eq h_card_eq
    intro τ₁ τ₂ h
    exact h_injOn (Finset.mem_univ τ₁) (Finset.mem_univ τ₂) h
  have h_starP : starIdeal (∏ w ∈ S_p, w.asIdeal) = ∏ w ∈ S_p.image star, w.asIdeal := by
    have h_map_prod : ∀ T : Finset (FinPlace E),
        starIdeal (∏ w ∈ T, w.asIdeal) = ∏ w ∈ T, starIdeal w.asIdeal := by
      intro T
      induction T using Finset.induction_on with
      | empty => rw [Finset.prod_empty, Finset.prod_empty, Ideal.one_eq_top, starIdeal, Ideal.map_top]
      | insert a T ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha, starIdeal, Ideal.map_mul, ← starIdeal,
          ← starIdeal, ih]
    rw [h_map_prod S_p, Finset.prod_image (fun _ _ _ _ h ↦ h_star_inj h)]
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    ext x; rw [mem_starIdeal_iff, mem_star_place]
  have h_prod_p : ∏ w ∈ finPlacesAbove E p, w.asIdeal = Ideal.span {(p : 𝓞 E)} := by
    rw [← h_union, Finset.prod_union h_disj, ← h_starP, hP_mul]
  have h_abs : ∀ w ∈ finPlacesAbove E p, Ideal.absNorm w.asIdeal = p := by
    have h_prod_abs : ∏ w ∈ finPlacesAbove E p, Ideal.absNorm w.asIdeal = p ^ Module.finrank ℚ E := by
      have h1 := congrArg Ideal.absNorm h_prod_p
      rw [map_prod, Ideal.absNorm_span_singleton, Algebra.norm_natCast, RingOfIntegers.rank] at h1
      simpa [Int.natAbs_pow, Int.natAbs_natCast] using h1
    have h_ge (w : FinPlace E) (hw : w ∈ finPlacesAbove E p) : p ≤ Ideal.absNorm w.asIdeal := by
      have hp_mem : (p : 𝓞 E) ∈ w.asIdeal := (mem_finPlacesAbove_iff hp.out).1 hw
      have hdvd : w.asIdeal ∣ Ideal.span {(p : 𝓞 E)} :=
        Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hp_mem)
      have h_abs_dvd : Ideal.absNorm w.asIdeal ∣ p ^ Module.finrank ℚ E := by
        have h1 := map_dvd Ideal.absNorm hdvd
        rw [Ideal.absNorm_span_singleton, Algebra.norm_natCast, RingOfIntegers.rank] at h1
        simpa [Int.natAbs_pow, Int.natAbs_natCast] using h1
      have hne1 : Ideal.absNorm w.asIdeal ≠ 1 := by
        intro h1
        exact w.isMaximal.ne_top (Ideal.absNorm_eq_one_iff.1 h1)
      have hpos : 0 < Ideal.absNorm w.asIdeal := Nat.pos_of_ne_zero fun h0 ↦ by
        rw [h0, zero_dvd_iff] at h_abs_dvd
        exact pow_ne_zero _ hp.out.ne_zero h_abs_dvd
      obtain ⟨r, hr_pr, hr_dvd⟩ := Nat.exists_prime_and_dvd hne1
      have hr_eq : r = p := (Nat.prime_dvd_prime_iff_eq hr_pr hp.out).1
        (hr_pr.dvd_of_dvd_pow (hr_dvd.trans h_abs_dvd))
      exact Nat.le_of_dvd hpos (hr_eq ▸ hr_dvd)
    intro w hw
    by_contra hne
    have hgt : p < Ideal.absNorm w.asIdeal := lt_of_le_of_ne (h_ge w hw) (Ne.symm hne)
    have h_er := Finset.mul_prod_erase (finPlacesAbove E p) (fun _ ↦ p) hw
    have h_er2 := Finset.mul_prod_erase (finPlacesAbove E p) (fun v ↦ Ideal.absNorm v.asIdeal) hw
    have h_prod_le : ∏ v ∈ (finPlacesAbove E p).erase w, p ≤
        ∏ v ∈ (finPlacesAbove E p).erase w, Ideal.absNorm v.asIdeal :=
      Finset.prod_le_prod fun v hv ↦ h_ge v (Finset.mem_of_mem_erase hv)
    have h_prod_pos : 0 < ∏ v ∈ (finPlacesAbove E p).erase w, p :=
      Finset.prod_pos fun _ _ ↦ hp.out.pos
    have h_strict : p ^ #(finPlacesAbove E p) < ∏ v ∈ finPlacesAbove E p, Ideal.absNorm v.asIdeal := by
      rw [← Finset.prod_const, ← h_er, ← h_er2]
      exact Nat.mul_lt_mul_of_lt_of_le' hgt h_prod_le h_prod_pos
    rw [hsplit.card_finPlacesAbove hp.out, h_prod_abs] at h_strict
    exact lt_irrefl _ h_strict
  exact ⟨h_inj, h_prod_p, h_abs⟩

open Classical in
/-- The wild (`S_p`) part `I_A` of the level ideal `(βE)` above a split level prime `p`. -/
def levelWildIdeal (P : Parameters k) (s : ℕ) {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (β : 𝓞 P.F) : Ideal (𝓞 (P.E s)) :=
  ∏ τ ∈ ERH.levelDefect P s (p := p) β, (placeOfEmb (p := p) (ιₚ.comp (Φ τ))).asIdeal

open Classical in
/-- The dual wild (`star S_p`) part `I_B` of the level ideal `(βE)` above a split level prime `p`. -/
def levelDualWildIdeal (P : Parameters k) (s : ℕ) {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (β : 𝓞 P.F) : Ideal (𝓞 (P.E s)) :=
  ∏ τ ∈ (ERH.levelDefect P s (p := p) β)ᶜ, (star (placeOfEmb (p := p) (ιₚ.comp (Φ τ)))).asIdeal

/-- The tame (prime-to-`p`) part `I_q = (βE, q)` of the level ideal `(βE)`. -/
def levelTameIdeal (P : Parameters k) (s : ℕ) (β : 𝓞 P.F) (q : ℕ) : Ideal (𝓞 (P.E s)) :=
  Ideal.span ({algebraMap (𝓞 P.F) (𝓞 (P.E s)) β, (q : 𝓞 (P.E s))} : Set (𝓞 (P.E s)))

lemma algebraMap_star_F_E (P : Parameters k) (s : ℕ) (x : 𝓞 P.F) :
    star (algebraMap (𝓞 P.F) (𝓞 (P.E s)) x) = algebraMap (𝓞 P.F) (𝓞 (P.E s)) (star x) := by
  apply RingOfIntegers.coe_injective
  change ((star (algebraMap (𝓞 P.F) (𝓞 (P.E s)) x) : 𝓞 (P.E s)) : P.E s) =
    algebraMap P.F (P.E s) ((star x : 𝓞 P.F) : P.F)
  rw [New.coe_star_ringOfIntegers, New.coe_star_ringOfIntegers]
  exact (New.map_star_CM (algebraMap P.F (P.E s)) (x : P.F)).symm

open Classical in
/-- **General-`k` Mixed-Row Ideal Factorization Theorem:**
For EVERY totally real number field `k`, EVERY stage `s`, EVERY distinct completely split primes
`p₀ ≠ p₁`, `p ∈ {p₀, p₁}` (with `q` the other prime), and EVERY `β : 𝓞 P.F` with
`β * star β = p₀ * p₁` and `(β) ⊔ (star β) = ⊤`:
1. `I_A * I_B * I_q = Ideal.span {βE}` (exact factorization of `𝔪.ideal`),
2. `I_A`, `I_B`, `I_q` are pairwise coprime (`I_A ⊔ I_B = ⊤`, `I_A ⊔ I_q = ⊤`, `I_B ⊔ I_q = ⊤`),
3. `I_q * starIdeal I_q = Ideal.span {q}`, `I_q.absNorm = q ^ |P.Φ s|`, `¬ p ∣ I_q.absNorm`,
4. `I_A.absNorm = p ^ #(levelDefect β)`, `(p : 𝓞 (P.E s)) ∈ I_A`,
5. `I_B.absNorm = p ^ #(levelDefect (star β))`, `(p : 𝓞 (P.E s)) ∈ I_B`. -/
theorem mixedRow_level_factorization (P : Parameters k) (s : ℕ)
    {p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    {β : 𝓞 P.F} {p₀ p₁ : ℕ} (hp₀ : p₀.Prime) (hp₁ : p₁.Prime) (hne : p₀ ≠ p₁)
    (hp_lvl : p = p₀ ∨ p = p₁)
    (hspl₀ : SplitsCompletely (P.E s) p₀) (hspl₁ : SplitsCompletely (P.E s) p₁)
    (hβ_norm : β * star β = ((p₀ * p₁ : ℕ) : 𝓞 P.F))
    (hβ_cop : Ideal.span ({β} : Set (𝓞 P.F)) ⊔ Ideal.span ({star β} : Set (𝓞 P.F)) = ⊤) :
    let q : ℕ := if p = p₀ then p₁ else p₀
    let βE : 𝓞 (P.E s) := algebraMap (𝓞 P.F) (𝓞 (P.E s)) β
    let I_A := levelWildIdeal P s (p := p) β
    let I_B := levelDualWildIdeal P s (p := p) β
    let I_q := levelTameIdeal P s β q
    I_A * I_B * I_q = Ideal.span ({βE} : Set (𝓞 (P.E s))) ∧
    I_A ⊔ I_B = ⊤ ∧ I_A ⊔ I_q = ⊤ ∧ I_B ⊔ I_q = ⊤ ∧
    I_q * starIdeal I_q = Ideal.span ({(q : 𝓞 (P.E s))} : Set (𝓞 (P.E s))) ∧
    Ideal.absNorm I_q = q ^ Fintype.card (P.Φ s) ∧
    ¬ p ∣ Ideal.absNorm I_q ∧
    Ideal.absNorm I_A = p ^ (ERH.levelDefect P s (p := p) β).card ∧
    (p : 𝓞 (P.E s)) ∈ I_A ∧
    Ideal.absNorm I_B = p ^ (ERH.levelDefect P s (p := p) (star β)).card ∧
    (p : 𝓞 (P.E s)) ∈ I_B := by
  intro q βE I_A I_B I_q
  have hq_facts : q.Prime ∧ p ≠ q ∧ SplitsCompletely (P.E s) p ∧ p₀ * p₁ = p * q := by
    rcases hp_lvl with rfl | rfl
    · have hq_eq : q = p₁ := ite_eq_left rfl
      rw [hq_eq]
      exact ⟨hp₁, hne, hspl₀, rfl⟩
    · have hq_eq : q = p₀ := ite_eq_right hne.symm
      rw [hq_eq]
      exact ⟨hp₀, hne.symm, hspl₁, mul_comm p₀ p⟩
  obtain ⟨hq, hpq, hsplit_p, hpq_mul⟩ := hq_facts
  obtain ⟨hS_sub, hS_disj, hS_cov, -, -⟩ := splitsCompletely_cmHalfPlaces_spec (E := P.E s) hsplit_p
  obtain ⟨h_inj, h_prod_p, h_abs_p⟩ := splitsCompletely_finPlacesAbove_props (E := P.E s) hsplit_p
  let wEmb : P.Φ s → FinPlace (P.E s) := fun τ ↦ placeOfEmb (p := p) (ιₚ.comp (Φ τ))
  have hwEmb_above (τ : P.Φ s) : wEmb τ ∈ finPlacesAbove (P.E s) p :=
    (mem_finPlacesAbove_iff hp.out).2 (natCast_mem_placeOfEmb _)
  have hwEmb_star_above (τ : P.Φ s) : star (wEmb τ) ∈ finPlacesAbove (P.E s) p :=
    (mem_finPlacesAbove_iff hp.out).2 (by
      rw [mem_star_place, star_natCast]; exact (mem_finPlacesAbove_iff hp.out).1 (hwEmb_above τ))
  have hstar_βE : star βE = algebraMap (𝓞 P.F) (𝓞 (P.E s)) (star β) :=
    algebraMap_star_F_E P s β
  have hβE_pq : βE * star βE = (p : 𝓞 (P.E s)) * (q : 𝓞 (P.E s)) := by
    have h1 := congrArg (algebraMap (𝓞 P.F) (𝓞 (P.E s))) hβ_norm
    rw [map_mul, ← hstar_βE, hpq_mul, map_natCast, Nat.cast_mul] at h1
    exact h1
  have hβE_cop : IsCoprime βE (star βE) := by
    have h1 : IsCoprime β (star β) := by
      rw [← Ideal.isCoprime_span_singleton_iff, Ideal.isCoprime_iff_sup_eq]; exact hβ_cop
    rw [hstar_βE]; exact h1.map (algebraMap (𝓞 P.F) (𝓞 (P.E s)))
  -- Step 1: `I_A` and `I_B` are products of distinct primes above `p`, disjoint from each other.
  let T_A : Finset (FinPlace (P.E s)) := (ERH.levelDefect P s (p := p) β).image wEmb
  let T_B : Finset (FinPlace (P.E s)) := (ERH.levelDefect P s (p := p) β)ᶜ.image (star ∘ wEmb)
  have hIA_eq : I_A = ∏ w ∈ T_A, w.asIdeal := by
    dsimp only [I_A, levelWildIdeal, T_A]
    rw [Finset.prod_image (fun _ _ _ _ h ↦ h_inj h)]
  have hIB_eq : I_B = ∏ w ∈ T_B, w.asIdeal := by
    dsimp only [I_B, levelDualWildIdeal, T_B]
    exact (Finset.prod_image (f := fun w : FinPlace (P.E s) ↦ w.asIdeal) (g := star ∘ wEmb)
      fun _ _ _ _ h ↦ h_inj (star_injective h)).symm
  have hT_A_sub : T_A ⊆ finPlacesAbove (P.E s) p := by
    intro w hw; obtain ⟨τ, -, rfl⟩ := Finset.mem_image.1 hw; exact hwEmb_above τ
  have hT_B_sub : T_B ⊆ finPlacesAbove (P.E s) p := by
    intro w hw; obtain ⟨τ, -, rfl⟩ := Finset.mem_image.1 hw; exact hwEmb_star_above τ
  have h_disj_AB : Disjoint T_A T_B := by
    rw [Finset.disjoint_left]
    intro w hwA hwB
    obtain ⟨τ₁, -, rfl⟩ := Finset.mem_image.1 hwA
    obtain ⟨τ₂, -, h_eq⟩ := Finset.mem_image.1 hwB
    have h1 : wEmb τ₂ ∈ Finset.univ.image wEmb := Finset.mem_image.2 ⟨τ₂, Finset.mem_univ _, rfl⟩
    have h2 : wEmb τ₁ ∈ Finset.univ.image wEmb := Finset.mem_image.2 ⟨τ₁, Finset.mem_univ _, rfl⟩
    have h_eq' : star (wEmb τ₂) = wEmb τ₁ := h_eq
    exact hS_disj (wEmb τ₂) h1 (h_eq'.symm ▸ h2)
  have h_cop_AB : I_A ⊔ I_B = ⊤ := by
    rw [← Ideal.isCoprime_iff_sup_eq, hIA_eq, hIB_eq]
    refine IsCoprime.prod_left fun w hwA ↦ IsCoprime.prod_right fun v hwB ↦ ?_
    have hne_wv : w ≠ v := fun h ↦ Finset.disjoint_left.1 h_disj_AB hwA (h ▸ hwB)
    exact Ideal.isCoprime_iff_sup_eq.2
      (w.isMaximal.coprime_of_ne v.isMaximal fun h ↦ hne_wv (IsDedekindDomain.HeightOneSpectrum.ext h))
  have hp_mem_A : (p : 𝓞 (P.E s)) ∈ I_A := by
    rw [hIA_eq]
    have hdvd : (∏ w ∈ T_A, w.asIdeal) ∣ Ideal.span {(p : 𝓞 (P.E s))} := by
      rw [← h_prod_p]
      exact Finset.prod_dvd_prod_of_subset _ _ (fun w ↦ w.asIdeal) hT_A_sub
    exact Ideal.le_of_dvd hdvd (Ideal.subset_span rfl)
  have hp_mem_B : (p : 𝓞 (P.E s)) ∈ I_B := by
    rw [hIB_eq]
    have hdvd : (∏ w ∈ T_B, w.asIdeal) ∣ Ideal.span {(p : 𝓞 (P.E s))} := by
      rw [← h_prod_p]
      exact Finset.prod_dvd_prod_of_subset _ _ (fun w ↦ w.asIdeal) hT_B_sub
    exact Ideal.le_of_dvd hdvd (Ideal.subset_span rfl)
  -- Step 2: `I_A * I_B = Ideal.span {βE, p}`.
  have hAB_eq_span : I_A * I_B = Ideal.span ({βE, (p : 𝓞 (P.E s))} : Set (𝓞 (P.E s))) := by
    let J_p : Ideal (𝓞 (P.E s)) := Ideal.span ({βE, (p : 𝓞 (P.E s))} : Set (𝓞 (P.E s)))
    have hp_in_Jp : (p : 𝓞 (P.E s)) ∈ J_p := Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
    have hJp_ne : J_p ≠ ⊥ := fun hbot ↦
      hp.out.ne_zero (Nat.cast_eq_zero.1 (Ideal.mem_bot.1 (hbot ▸ hp_in_Jp)))
    have hAB_eq_prod : I_A * I_B = ∏ w ∈ T_A ∪ T_B, w.asIdeal := by
      rw [hIA_eq, hIB_eq, ← Finset.prod_union h_disj_AB]
    have hβ_in_w (w : FinPlace (P.E s)) (hw : w ∈ T_A ∪ T_B) : βE ∈ w.asIdeal := by
      rcases Finset.mem_union.1 hw with hwA | hwB
      · obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 hwA
        rw [mem_placeOfEmb]
        exact (ERH.mem_levelDefect P s (p := p) β τ).1 hτ
      · obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 hwB
        change βE ∈ (star (wEmb τ)).asIdeal
        rw [mem_star_place, hstar_βE, mem_placeOfEmb]
        have h_not : ¬ ‖ιₚ (Φ τ (algebraMap P.F (P.E s) (β : P.F)))‖ < 1 :=
          (ERH.mem_levelDefect P s (p := p) β τ).not.1 (Finset.mem_compl.1 hτ)
        rcases ERH.norm_iota_phi_levelElement P s hp₀ hp₁ hne hp_lvl hβ_norm hβ_cop τ with
            ⟨_, hst⟩ | ⟨hb, _⟩
        · change ‖ιₚ (Φ τ (algebraMap P.F (P.E s) ((star β : 𝓞 P.F) : P.F)))‖ < 1
          rw [hst]
          exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
        · exfalso
          exact h_not (hb.symm ▸ inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt))
    have hJp_dvd_p : J_p ∣ Ideal.span {(p : 𝓞 (P.E s))} :=
      Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hp_in_Jp)
    have h_fac_Jp := UniqueFactorizationMonoid.prod_normalizedFactors hJp_ne
    have h_map_sub : UniqueFactorizationMonoid.normalizedFactors J_p ≤
        (T_A ∪ T_B).val.map IsDedekindDomain.HeightOneSpectrum.asIdeal := by
      rw [Multiset.le_iff_count]
      intro r
      by_cases hr : r ∈ UniqueFactorizationMonoid.normalizedFactors J_p
      · have hr_pr : r.IsPrime :=
          Ideal.isPrime_of_prime (UniqueFactorizationMonoid.prime_of_normalized_factor r hr)
        have hr_ne : r ≠ ⊥ := (UniqueFactorizationMonoid.prime_of_normalized_factor r hr).ne_zero
        let w : FinPlace (P.E s) := ⟨r, hr_pr, hr_ne⟩
        have hr_dvd_Jp : r ∣ J_p := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hr
        have hp_w : (p : 𝓞 (P.E s)) ∈ w.asIdeal :=
          Ideal.le_of_dvd (hr_dvd_Jp.trans hJp_dvd_p) (Ideal.subset_span rfl)
        have hβ_w : βE ∈ w.asIdeal :=
          Ideal.le_of_dvd hr_dvd_Jp (Ideal.subset_span (Set.mem_insert _ _))
        have hw_above : w ∈ finPlacesAbove (P.E s) p := (mem_finPlacesAbove_iff hp.out).2 hp_w
        have hw_in : w ∈ T_A ∪ T_B := by
          rcases hS_cov w hw_above with hwS | hswS
          · obtain ⟨τ, -, hτ_eq⟩ := Finset.mem_image.1 hwS
            have hτ_eq' : wEmb τ = w := hτ_eq
            refine Finset.mem_union_left _ (Finset.mem_image.2 ⟨τ, ?_, hτ_eq'⟩)
            rw [ERH.mem_levelDefect]
            have h1 : βE ∈ (wEmb τ).asIdeal := hτ_eq'.symm ▸ hβ_w
            exact (mem_placeOfEmb _ _).1 h1
          · obtain ⟨τ, -, hτ_eq⟩ := Finset.mem_image.1 hswS
            have hw_eq : star (wEmb τ) = w := by change star (placeOfEmb (ιₚ.comp (Φ τ))) = w; rw [hτ_eq, star_star]
            refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨τ, Finset.mem_compl.2 ?_, hw_eq⟩)
            rw [ERH.mem_levelDefect]
            have h1 : star βE ∈ (wEmb τ).asIdeal := by
              rw [← mem_star_place, hw_eq]; exact hβ_w
            have hst_lt : ‖ιₚ (Φ τ (algebraMap P.F (P.E s) ((star β : 𝓞 P.F) : P.F)))‖ < 1 := by
              have h2 := (mem_placeOfEmb _ _).1 h1
              change ‖ιₚ (Φ τ ((star βE : 𝓞 (P.E s)) : P.E s))‖ < 1 at h2
              rwa [hstar_βE] at h2
            rcases ERH.norm_iota_phi_levelElement P s hp₀ hp₁ hne hp_lvl hβ_norm hβ_cop τ with
                ⟨hb, _⟩ | ⟨_, hst⟩
            · rw [hb]; exact lt_irrefl _
            · exfalso; rw [hst] at hst_lt; exact lt_irrefl _ hst_lt
        have hr_in_rhs : r ∈ (T_A ∪ T_B).val.map IsDedekindDomain.HeightOneSpectrum.asIdeal :=
          Multiset.mem_map.2 ⟨w, hw_in, rfl⟩
        have h_nodup : ((T_A ∪ T_B).val.map IsDedekindDomain.HeightOneSpectrum.asIdeal).Nodup :=
          (T_A ∪ T_B).nodup.map fun _ _ h ↦ IsDedekindDomain.HeightOneSpectrum.ext h
        rw [Multiset.count_eq_one_of_mem h_nodup hr_in_rhs]
        by_contra h_gt
        have h_two : 2 ≤ Multiset.count r (UniqueFactorizationMonoid.normalizedFactors J_p) := by omega
        have h_rep : Multiset.replicate 2 r ≤ UniqueFactorizationMonoid.normalizedFactors J_p :=
          Multiset.le_iff_count.2 fun s' ↦ by
            by_cases hs' : s' = r
            · subst hs'; simpa using h_two
            · simp [hs']
        have h_sq_dvd : r ^ 2 ∣ Ideal.span {(p : 𝓞 (P.E s))} := by
          have h1 := Multiset.prod_dvd_prod_of_le h_rep
          rw [Multiset.prod_replicate] at h1
          exact (h1.trans h_fac_Jp.dvd).trans hJp_dvd_p
        exact hsplit_p.notMem_sq hp_w (Ideal.le_of_dvd h_sq_dvd (Ideal.subset_span rfl))
      · rw [Multiset.count_eq_zero.2 hr]; exact Nat.zero_le _
    have hJp_le_AB : J_p ≤ I_A * I_B := by
      rw [hAB_eq_prod]
      have h_pw : ((T_A ∪ T_B : Finset (FinPlace (P.E s))) : Set (FinPlace (P.E s))).Pairwise
          (Function.onFun IsCoprime IsDedekindDomain.HeightOneSpectrum.asIdeal) := by
        intro w _ v _ hne_wv
        exact Ideal.isCoprime_iff_sup_eq.2
          (w.isMaximal.coprime_of_ne v.isMaximal fun h ↦ hne_wv (IsDedekindDomain.HeightOneSpectrum.ext h))
      rw [Ideal.prod_eq_iInf_of_pairwise_isCoprime h_pw]
      refine le_iInf₂ fun w hw ↦ Ideal.span_le.2 ?_
      rintro x (rfl | rfl)
      · exact hβ_in_w w hw
      · exact (mem_finPlacesAbove_iff hp.out).1 (Finset.union_subset hT_A_sub hT_B_sub hw)
    have hAB_le_Jp : I_A * I_B ≤ J_p := by
      rw [← Ideal.dvd_iff_le, hAB_eq_prod, Finset.prod_eq_multiset_prod]
      exact h_fac_Jp.symm.dvd.trans (Multiset.prod_dvd_prod_of_le h_map_sub)
    exact le_antisymm hAB_le_Jp hJp_le_AB
  -- Step 3: `I_A * I_B * I_q = (βE)` and coprimality with `I_q`.
  have hβ_mem_Iq : βE ∈ I_q := Ideal.subset_span (Set.mem_insert _ _)
  have hq_mem_Iq : (q : 𝓞 (P.E s)) ∈ I_q := Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  have hpq_cop_O : IsCoprime (p : 𝓞 (P.E s)) (q : 𝓞 (P.E s)) := by
    have h1 : IsCoprime (p : ℤ) (q : ℤ) :=
      Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes hp.out hq).2 hpq)
    simpa using h1.map (Int.castRingHom (𝓞 (P.E s)))
  obtain ⟨c₁, c₂, hc_eq⟩ := hpq_cop_O
  have h_prod_βE : I_A * I_B * I_q = Ideal.span ({βE} : Set (𝓞 (P.E s))) := by
    rw [hAB_eq_span]
    apply le_antisymm
    · rw [Ideal.mul_le]
      intro x hx y hy
      rw [Ideal.mem_span_pair] at hx
      change y ∈ Ideal.span ({βE, (q : 𝓞 (P.E s))} : Set (𝓞 (P.E s))) at hy
      rw [Ideal.mem_span_pair] at hy
      obtain ⟨a₁, a₂, rfl⟩ := hx
      obtain ⟨b₁, b₂, rfl⟩ := hy
      rw [Ideal.mem_span_singleton]
      refine ⟨a₁ * b₁ * βE + a₁ * b₂ * (q : 𝓞 (P.E s)) + a₂ * b₁ * (p : 𝓞 (P.E s)) +
          a₂ * b₂ * star βE, ?_⟩
      linear_combination -(a₂ * b₂) * hβE_pq
    · rw [Ideal.span_singleton_le_iff_mem]
      have h_id : βE = (c₁ * (p : 𝓞 (P.E s))) * βE + (c₂ * βE) * (q : 𝓞 (P.E s)) := by
        linear_combination βE * hc_eq.symm
      have hβ_Jp : βE ∈ Ideal.span ({βE, (p : 𝓞 (P.E s))} : Set (𝓞 (P.E s))) :=
        Ideal.subset_span (Set.mem_insert _ _)
      have hp_Jp : (p : 𝓞 (P.E s)) ∈ Ideal.span ({βE, (p : 𝓞 (P.E s))} : Set (𝓞 (P.E s))) :=
        Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
      have h_in : (c₁ * (p : 𝓞 (P.E s))) * βE + (c₂ * βE) * (q : 𝓞 (P.E s)) ∈
          Ideal.span ({βE, (p : 𝓞 (P.E s))} : Set (𝓞 (P.E s))) * I_q :=
        add_mem
          (Ideal.mul_mem_mul (Ideal.mul_mem_left _ c₁ hp_Jp) hβ_mem_Iq)
          (Ideal.mul_mem_mul (Ideal.mul_mem_left _ c₂ hβ_Jp) hq_mem_Iq)
      rwa [← h_id] at h_in
  have h_cop_Aq : I_A ⊔ I_q = ⊤ := by
    rw [Ideal.eq_top_iff_one, ← hc_eq]
    exact Submodule.add_mem_sup (Ideal.mul_mem_left _ c₁ hp_mem_A) (Ideal.mul_mem_left _ c₂ hq_mem_Iq)
  have h_cop_Bq : I_B ⊔ I_q = ⊤ := by
    rw [Ideal.eq_top_iff_one, ← hc_eq]
    exact Submodule.add_mem_sup (Ideal.mul_mem_left _ c₁ hp_mem_B) (Ideal.mul_mem_left _ c₂ hq_mem_Iq)
  -- Step 4: `I_q * starIdeal I_q = (q)` and `absNorm` formulas.
  have hIq_star : I_q * starIdeal I_q = Ideal.span ({(q : 𝓞 (P.E s))} : Set (𝓞 (P.E s))) := by
    obtain ⟨u₁, u₂, hu_eq⟩ := hβE_cop
    apply le_antisymm
    · rw [Ideal.mul_le]
      intro x hx y hy
      have hy' : star y ∈ I_q := mem_starIdeal_iff.1 hy
      change x ∈ Ideal.span ({βE, (q : 𝓞 (P.E s))} : Set (𝓞 (P.E s))) at hx
      change star y ∈ Ideal.span ({βE, (q : 𝓞 (P.E s))} : Set (𝓞 (P.E s))) at hy'
      rw [Ideal.mem_span_pair] at hx hy'
      obtain ⟨a₁, a₂, rfl⟩ := hx
      obtain ⟨b₁, b₂, hb_eq⟩ := hy'
      have hy_eq : y = star b₁ * star βE + star b₂ * (q : 𝓞 (P.E s)) := by
        have h1 := congrArg star hb_eq
        simpa [star_add, star_mul, mul_comm] using h1.symm
      rw [hy_eq, Ideal.mem_span_singleton]
      refine ⟨a₁ * star b₁ * (p : 𝓞 (P.E s)) + a₁ * star b₂ * βE + a₂ * star b₁ * star βE +
          a₂ * star b₂ * (q : 𝓞 (P.E s)), ?_⟩
      linear_combination a₁ * star b₁ * hβE_pq
    · rw [Ideal.span_singleton_le_iff_mem]
      have h_id : (q : 𝓞 (P.E s)) = (u₁ * βE) * (q : 𝓞 (P.E s)) + (u₂ * (q : 𝓞 (P.E s))) * star βE := by
        linear_combination (q : 𝓞 (P.E s)) * hu_eq.symm
      rw [h_id]
      exact add_mem
        (Ideal.mul_mem_mul (Ideal.mul_mem_left _ u₁ hβ_mem_Iq)
          (mem_starIdeal_iff.2 (by simpa using hq_mem_Iq)))
        (Ideal.mul_mem_mul (Ideal.mul_mem_left _ u₂ hq_mem_Iq)
          (mem_starIdeal_iff.2 (by simpa [star_star] using hβ_mem_Iq)))
  have hIq_abs : Ideal.absNorm I_q = q ^ Fintype.card (P.Φ s) := by
    have h_sq : Ideal.absNorm I_q ^ 2 = (q ^ Fintype.card (P.Φ s)) ^ 2 := by
      have h1 := congrArg Ideal.absNorm hIq_star
      rw [map_mul, absNorm_starIdeal, Ideal.absNorm_span_singleton, Algebra.norm_natCast,
        RingOfIntegers.rank,
        show Module.finrank ℚ (P.E s) = 2 * Fintype.card (P.Φ s) by
          simp [finrank_eq_two_mul_card_infinitePlace, Core.numInfPlaces]] at h1
      have h2 : (((q : ℤ) ^ (2 * Fintype.card (P.Φ s))).natAbs) =
          (q ^ Fintype.card (P.Φ s)) ^ 2 := by
        rw [Int.natAbs_pow, Int.natAbs_natCast, mul_comm 2, pow_mul]
      rw [sq]
      exact h1.trans h2
    exact (Nat.pow_left_injective two_ne_zero) h_sq
  have hp_not_dvd_Iq : ¬ p ∣ Ideal.absNorm I_q := by
    rw [hIq_abs]
    intro hdvd
    exact hpq ((Nat.prime_dvd_prime_iff_eq hp.out hq).1 (hp.out.dvd_of_dvd_pow hdvd))
  have hIA_abs : Ideal.absNorm I_A = p ^ (ERH.levelDefect P s (p := p) β).card := by
    rw [hIA_eq, map_prod, Finset.prod_congr rfl (fun w hw ↦ h_abs_p w (hT_A_sub hw)),
      Finset.prod_const, Finset.card_image_of_injective _ h_inj]
  have hIB_abs : Ideal.absNorm I_B = p ^ (ERH.levelDefect P s (p := p) (star β)).card := by
    rw [hIB_eq, map_prod, Finset.prod_congr rfl (fun w hw ↦ h_abs_p w (hT_B_sub hw)),
      Finset.prod_const, Finset.card_image_of_injective _ (star_injective.comp h_inj)]
    congr 1
    have hsum1 := Finset.card_add_card_compl (ERH.levelDefect P s (p := p) β)
    have hsum2 := ERH.card_levelDefect_add_card_levelDefect_star P s hp₀ hp₁ hne hp_lvl hβ_norm hβ_cop
    omega
  exact ⟨h_prod_βE, h_cop_AB, h_cop_Aq, h_cop_Bq, hIq_star, hIq_abs, hp_not_dvd_Iq,
    hIA_abs, hp_mem_A, hIB_abs, hp_mem_B⟩

open Classical in
/-- **CRT ring equivalence for `𝔪.ResidueRing`** at a split level prime `p ∈ {p₀, p₁}`:
`𝔪.ResidueRing ≃+* ((𝓞 (P.E s) ⧸ I_A) × (𝓞 (P.E s) ⧸ I_q)) × (𝓞 (P.E s) ⧸ I_B)`. -/
def levelResidueCRT (P : Parameters k) (s : ℕ)
    {p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    {β : 𝓞 P.F} {p₀ p₁ : ℕ} (hp₀ : p₀.Prime) (hp₁ : p₁.Prime) (hne : p₀ ≠ p₁)
    (hp_lvl : p = p₀ ∨ p = p₁)
    (hspl₀ : SplitsCompletely (P.E s) p₀) (hspl₁ : SplitsCompletely (P.E s) p₁)
    (hβ_norm : β * star β = ((p₀ * p₁ : ℕ) : 𝓞 P.F))
    (hβ_cop : Ideal.span ({β} : Set (𝓞 P.F)) ⊔ Ideal.span ({star β} : Set (𝓞 P.F)) = ⊤)
    (𝔪 : Modulus (P.E s))
    (h𝔪 : 𝔪.ideal = Ideal.span ({algebraMap (𝓞 P.F) (𝓞 (P.E s)) β} : Set (𝓞 (P.E s)))) :
    let q : ℕ := if p = p₀ then p₁ else p₀
    𝔪.ResidueRing ≃+*
      ((𝓞 (P.E s) ⧸ levelWildIdeal P s (p := p) β) ×
        (𝓞 (P.E s) ⧸ levelTameIdeal P s β q)) ×
      (𝓞 (P.E s) ⧸ levelDualWildIdeal P s (p := p) β) := by
  intro q
  obtain ⟨h_prod, hAB, hAq, hBq, -⟩ :=
    mixedRow_level_factorization P s hp₀ hp₁ hne hp_lvl hspl₀ hspl₁ hβ_norm hβ_cop
  have h_eq : 𝔪.ideal = (levelWildIdeal P s (p := p) β * levelTameIdeal P s β q) *
      levelDualWildIdeal P s (p := p) β := by
    rw [h𝔪, ← h_prod, mul_right_comm]
  have h_cop_qB : levelTameIdeal P s β q ⊔ levelDualWildIdeal P s (p := p) β = ⊤ := by
    rw [sup_comm]; exact hBq
  have h_cop_Aq_B : IsCoprime (levelWildIdeal P s (p := p) β * levelTameIdeal P s β q)
      (levelDualWildIdeal P s (p := p) β) :=
    (Ideal.isCoprime_iff_sup_eq.2 hAB).mul_left (Ideal.isCoprime_iff_sup_eq.2 h_cop_qB)
  have h_cop_Aq : IsCoprime (levelWildIdeal P s (p := p) β) (levelTameIdeal P s β q) :=
    Ideal.isCoprime_iff_sup_eq.2 hAq
  exact (Ideal.quotEquivOfEq h_eq).trans <|
    (Ideal.quotientMulEquivQuotientProd _ _ h_cop_Aq_B).trans <|
      RingEquiv.prodCongr (Ideal.quotientMulEquivQuotientProd _ _ h_cop_Aq) (RingEquiv.refl _)

open Classical in
/-- **Exact determinant clearing unit `u_level : (embValRing (p := p))ˣ` for general totally real `k`:**
`D_β = (u_level : ℂ) * Fintype.card (Multiplicative (𝓞 E ⧸ I_A) × Multiplicative (𝓞 E ⧸ I_q))`
for EVERY totally real `k`, EVERY mixed/pure level element `β`, and EVERY `p ∈ {p₀, p₁}`! -/
theorem exists_embValRing_unit_levelDet (P : Parameters k) (s : ℕ)
    {p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    {β : 𝓞 P.F} {p₀ p₁ : ℕ} (hp₀ : p₀.Prime) (hp₁ : p₁.Prime) (hne : p₀ ≠ p₁)
    (hp_lvl : p = p₀ ∨ p = p₁)
    (hspl₀ : SplitsCompletely (P.E s) p₀) (hspl₁ : SplitsCompletely (P.E s) p₁)
    (hβ_norm : β * star β = ((p₀ * p₁ : ℕ) : 𝓞 P.F))
    (hβ_cop : Ideal.span ({β} : Set (𝓞 P.F)) ⊔ Ideal.span ({star β} : Set (𝓞 P.F)) = ⊤)
    [Fintype (𝓞 (P.E s) ⧸ levelWildIdeal P s (p := p) β)]
    [Fintype (𝓞 (P.E s) ⧸ levelTameIdeal P s β (if p = p₀ then p₁ else p₀))] :
    let q : ℕ := if p = p₀ then p₁ else p₀
    let I_A := levelWildIdeal P s (p := p) β
    let I_q := levelTameIdeal P s β q
    let D_β : ℂ := ∏ τ : P.Φ s, Φ τ (algebraMap P.F (P.E s) (β : P.F))
    ∃ u : (embValRing (p := p))ˣ,
      D_β = algebraMap (embValRing (p := p)) ℂ (u : embValRing (p := p)) *
        (Fintype.card (Multiplicative (𝓞 (P.E s) ⧸ I_A) × Multiplicative (𝓞 (P.E s) ⧸ I_q)) : ℂ) := by
  intro q I_A I_q D_β
  obtain ⟨-, -, -, -, -, hIq_abs, hp_Iq, hIA_abs, -, -, -⟩ :=
    mixedRow_level_factorization P s hp₀ hp₁ hne hp_lvl hspl₀ hspl₁ hβ_norm hβ_cop
  have hcard_A : Fintype.card (Multiplicative (𝓞 (P.E s) ⧸ I_A)) = Ideal.absNorm I_A := by
    rw [Fintype.card_congr Multiplicative.toAdd, ← Nat.card_eq_fintype_card, Ideal.absNorm_apply,
      Submodule.cardQuot_apply]
  have hcard_q : Fintype.card (Multiplicative (𝓞 (P.E s) ⧸ I_q)) = Ideal.absNorm I_q := by
    rw [Fintype.card_congr Multiplicative.toAdd, ← Nat.card_eq_fintype_card, Ideal.absNorm_apply,
      Submodule.cardQuot_apply]
  have hcard_PC :
      Fintype.card (Multiplicative (𝓞 (P.E s) ⧸ I_A) × Multiplicative (𝓞 (P.E s) ⧸ I_q)) =
        p ^ (ERH.levelDefect P s (p := p) β).card * Ideal.absNorm I_q := by
    rw [Fintype.card_prod, hcard_A, hcard_q, hIA_abs]
  have hn_cop : p.Coprime (Ideal.absNorm I_q) := hp.out.coprime_iff_not_dvd.2 hp_Iq
  have hnorm_div : ‖ιₚ (D_β / (Fintype.card (Multiplicative (𝓞 (P.E s) ⧸ I_A) ×
      Multiplicative (𝓞 (P.E s) ⧸ I_q)) : ℂ))‖ = 1 := by
    rw [map_div₀, map_natCast, hcard_PC]
    exact ERH.norm_iota_prod_phi_levelElement_div P s hp₀ hp₁ hne hp_lvl hβ_norm hβ_cop hn_cop
  set N_PC : ℕ := Fintype.card (Multiplicative (𝓞 (P.E s) ⧸ I_A) × Multiplicative (𝓞 (P.E s) ⧸ I_q))
  have hN_ne : (N_PC : ℂ) ≠ 0 := by
    refine Nat.cast_ne_zero.2 ?_
    rw [hcard_PC]
    refine mul_ne_zero (pow_ne_zero _ hp.out.ne_zero) fun h0 ↦ hp_Iq (h0 ▸ dvd_zero p)
  set w : ℂ := D_β / (N_PC : ℂ)
  have hw_ne : w ≠ 0 := fun h0 ↦ by simp [h0] at hnorm_div
  have hw_mem : w ∈ embValRing (p := p) := hnorm_div.le
  have hwinv_mem : w⁻¹ ∈ embValRing (p := p) := by
    change ‖ιₚ w⁻¹‖ ≤ 1
    rw [map_inv₀, norm_inv, hnorm_div, inv_one]
  refine ⟨⟨⟨w, hw_mem⟩, ⟨w⁻¹, hwinv_mem⟩, Subtype.ext (mul_inv_cancel₀ hw_ne),
    Subtype.ext (inv_mul_cancel₀ hw_ne)⟩, ?_⟩
  change D_β = w * (N_PC : ℂ)
  exact (div_mul_cancel₀ D_β hN_ne).symm

end MixedRowFactorization

/-! ### Section 2B: Unconditional Weil-Schrödinger Basis, CRT Characters, and Heisenberg Action -/

section UnconditionalWeilLevelBasis

open LevelPrimeJetImage Module

private lemma linearIndependent_of_eigenvectors {κ W A B : Type*} [Field κ]
    [AddCommGroup W] [Module κ W]
    (T : A → Module.End κ W) (v : B → W) (χ : B → A → κ)
    (hne : ∀ b, v b ≠ 0) (heig : ∀ b a, T a (v b) = χ b a • v b)
    (hinj : Function.Injective χ) :
    LinearIndependent κ v := by
  classical
  rw [_root_.linearIndependent_iff']
  have hstrong : ∀ n : ℕ, ∀ (s : Finset B), s.card = n →
      ∀ (g : B → κ), (∑ b ∈ s, g b • v b = 0) → ∀ b ∈ s, g b = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro s hs g hsum b hb
      by_contra hgb
      by_cases hex : ∃ b' ∈ s, b' ≠ b ∧ g b' ≠ 0
      · obtain ⟨b', hb', hne_b, hgb'⟩ := hex
        have hχ_ne : χ b' ≠ χ b := fun h ↦ hne_b (hinj h)
        obtain ⟨a, ha⟩ : ∃ a, χ b' a ≠ χ b a := by
          by_contra hall; push Not at hall; exact hχ_ne (funext hall)
        have hsum' : ∑ x ∈ s.erase b, (g x * (χ x a - χ b a)) • v x = 0 := by
          have h1 : T a (∑ x ∈ s, g x • v x) - χ b a • (∑ x ∈ s, g x • v x) = 0 := by
            rw [hsum, map_zero, smul_zero, sub_self]
          rw [map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib] at h1
          have h2 : ∑ x ∈ s, (T a (g x • v x) - χ b a • (g x • v x)) =
              ∑ x ∈ s, (g x * (χ x a - χ b a)) • v x := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [map_smul, heig x a, smul_smul, smul_smul, ← sub_smul]; congr 1; ring
          rw [h2] at h1
          have h3 := Finset.add_sum_erase s (fun x ↦ (g x * (χ x a - χ b a)) • v x) hb
          rw [sub_self, mul_zero, zero_smul, zero_add] at h3
          exact h3.trans h1
        have hcard : (s.erase b).card < n := by rw [← hs]; exact Finset.card_erase_lt_of_mem hb
        have hzero := ih (s.erase b).card hcard (s.erase b) rfl
          (fun x ↦ g x * (χ x a - χ b a)) hsum' b' (Finset.mem_erase.2 ⟨hne_b, hb'⟩)
        exact mul_ne_zero hgb' (sub_ne_zero.2 ha) hzero
      · push Not at hex
        have hsingle : ∑ x ∈ s, g x • v x = g b • v b :=
          Finset.sum_eq_single b (fun x hx hxb ↦ by rw [hex x hx hxb, zero_smul])
            (fun h ↦ absurd hb h)
        rw [hsingle] at hsum
        exact hgb ((smul_eq_zero.1 hsum).resolve_right (hne b))
  intro s g hsum b hb
  exact hstrong s.card s rfl g hsum b hb

variable {E : Type} [Field E] [CMType E] [WeilData E]

private lemma ratPhase_tameRepresentative_injective (𝔪 : Modulus E) :
    Function.Injective fun (b : Unit × Unit → 𝔪.ResidueRing) (r : idealLattice E (Unit × Unit)) ↦
      (stdLattice.semichar (finiteImage r.1))⁻¹ *
        ratPhase r.1 (-(tameRepresentative (stdSpace E Unit) (stdSpace E Unit) 𝔪 b)) := by
  intro b₁ b₂ h_eq
  apply tameRepresentative_eq_of_sub_mem (stdSpace E Unit) (stdSpace E Unit) 𝔪
  rw [mem_idealLattice_iff_ratPhase]
  intro r hr
  have h1 := congrFun h_eq ⟨-r, neg_mem hr⟩
  dsimp only at h1
  have hsemi_ne : (stdLattice.semichar (finiteImage (-r)))⁻¹ ≠ 0 :=
    inv_ne_zero (by rw [semichar_finiteImage_eq_exp]; exact Complex.exp_ne_zero _)
  have h2 := mul_left_cancel₀ hsemi_ne h1
  let γ₁ := tameRepresentative (stdSpace E Unit) (stdSpace E Unit) 𝔪 b₁
  let γ₂ := tameRepresentative (stdSpace E Unit) (stdSpace E Unit) 𝔪 b₂
  have h_mul : ratPhase (γ₁ - γ₂) r * ratPhase (-r) (-γ₁) = ratPhase (-r) (-γ₂) := by
    rw [ratPhase_swap r, ← ratPhase_add_right]
    have h_add : (γ₁ - γ₂) + (-γ₁) = -γ₂ := by
      ext i
      change γ₁ i - γ₂ i + -γ₁ i = -γ₂ i
      ring
    rw [h_add]
  have hne₁ : ratPhase (-r) (-γ₁) ≠ 0 := by rw [ratPhase]; exact Complex.exp_ne_zero _
  exact mul_right_cancel₀ hne₁ (h_mul.trans (h2.symm.trans (one_mul _).symm))

private lemma linearIndependent_tameVacuumTranslate (𝔪 : Modulus E) :
    LinearIndependent ℂ (fun b : Unit × Unit → 𝔪.ResidueRing ↦
      (rankOneModel (E := E)).finHeisenbergOp (tameVacuumShift 𝔪 b) (rankOneModel (E := E)).vacElem) := by
  let W₁ := rankOneModel (E := E)
  let tr : (Unit × Unit → 𝔪.ResidueRing) → 𝒮 W₁ :=
    fun b ↦ W₁.finHeisenbergOp (tameVacuumShift 𝔪 b) W₁.vacElem
  let F : (Unit × Unit → 𝔪.ResidueRing) → ((InfinitePlace E × (Unit × Unit) → ℂ) → ℂ) :=
    fun b ↦ entireTheta (tr b)
  let T_op : idealLattice E (Unit × Unit) → Module.End ℂ ((InfinitePlace E × (Unit × Unit) → ℂ) → ℂ) :=
    fun r ↦
      { toFun := fun f ↦ ratShift r.1 f
        map_add' := fun f g ↦ by
          ext z
          simp only [ratShift, RealComplexForm.thetaShift_apply, Pi.add_apply, mul_add]
        map_smul' := fun c f ↦ by
          ext z
          simp only [ratShift, RealComplexForm.thetaShift_apply, RingHom.id_apply, Pi.smul_apply,
            smul_eq_mul]
          exact (mul_left_comm _ _ _).symm }
  let χ_tr : (Unit × Unit → 𝔪.ResidueRing) → idealLattice E (Unit × Unit) → ℂ :=
    fun b r ↦ (stdLattice.semichar (finiteImage r.1))⁻¹ *
      ratPhase r.1 (-(tameRepresentative (stdSpace E Unit) (stdSpace E Unit) 𝔪 b))
  have h_vac_ne : entireTheta W₁.vacElem ≠ 0 := W₁.entireTheta_vacElem_ne_zero
  have hF_eq (b : Unit × Unit → 𝔪.ResidueRing) :
      F b = ratShift (-(tameRepresentative (stdSpace E Unit) (stdSpace E Unit) 𝔪 b))
        (entireTheta W₁.vacElem) := by
    dsimp only [F, tr]
    rw [tameVacuumTranslate_eq_rho, W₁.entireTheta_rho]
  have hF_ne (b : Unit × Unit → 𝔪.ResidueRing) : F b ≠ 0 := by
    intro h0
    apply h_vac_ne
    ext z
    have h1 := congrFun h0 (z - realImage (-(tameRepresentative (stdSpace E Unit) (stdSpace E Unit) 𝔪 b)))
    rw [hF_eq] at h1
    simp only [Pi.zero_apply, ratShift, RealComplexForm.thetaShift_apply, sub_add_cancel] at h1
    exact (mul_eq_zero.1 h1).resolve_left (Complex.exp_ne_zero _)
  have hF_eig (b : Unit × Unit → 𝔪.ResidueRing) (r : idealLattice E (Unit × Unit)) :
      T_op r (F b) = χ_tr b r • F b := by
    change ratShift r.1 (F b) = χ_tr b r • F b
    simp_rw [hF_eq]
    rw [ratShift_comm]
    have h_fix := W₁.isThetaFunction_vacElem.signedShift_eq r.1 r.2
    rw [signedShift_apply] at h_fix
    have hsemi_ne : stdLattice.semichar (finiteImage r.1) ≠ 0 := by
      rw [semichar_finiteImage_eq_exp]; exact Complex.exp_ne_zero _
    have h_r : ratShift r.1 (entireTheta W₁.vacElem) =
        (stdLattice.semichar (finiteImage r.1))⁻¹ • entireTheta W₁.vacElem := by
      conv_rhs => rw [← h_fix]
      rw [smul_smul, inv_mul_cancel₀ hsemi_ne, one_smul]
    rw [h_r]
    ext z
    simp only [Pi.smul_apply, smul_eq_mul, ratShift, RealComplexForm.thetaShift_apply, χ_tr]
    ring
  have hF_li : LinearIndependent ℂ F :=
    linearIndependent_of_eigenvectors T_op F χ_tr hF_ne hF_eig (ratPhase_tameRepresentative_injective 𝔪)
  exact hF_li.of_comp W₁.entireThetaHom

/-- The original one-copy residue indicators `levelIndicator 𝔪` are linearly independent over `ℂ`
for EVERY CM field `E` and EVERY modulus `𝔪`. -/
theorem linearIndependent_levelIndicator (𝔪 : Modulus E) :
    LinearIndependent ℂ (levelIndicator 𝔪) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hsum t₀
  let W₁ := rankOneModel (E := E)
  let tr : (Unit × Unit → 𝔪.ResidueRing) → 𝒮 W₁ :=
    fun b ↦ W₁.finHeisenbergOp (tameVacuumShift 𝔪 b) W₁.vacElem
  have h_tr_eq (b : Unit × Unit → 𝔪.ResidueRing) :
      tr b = ∑ t : Matrix Unit Unit 𝔪.ResidueRing,
        𝔪.primAddChar (matrixToVec t ⬝ᵥ b) • levelIndicator 𝔪 t := by
    dsimp only [tr]
    rw [tameVacuumTranslate_eq_modDatum, modDatum_eq_sum]
    rfl
  have h_inv_ind (t : Matrix Unit Unit 𝔪.ResidueRing) :
      ∑ b : Unit × Unit → 𝔪.ResidueRing, 𝔪.primAddChar (-(matrixToVec t ⬝ᵥ b)) • tr b =
        (Fintype.card (Unit × Unit → 𝔪.ResidueRing) : ℂ) • levelIndicator 𝔪 t := by
    simp_rw [h_tr_eq, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    have h_inner (t' : Matrix Unit Unit 𝔪.ResidueRing) :
        ∑ b : Unit × Unit → 𝔪.ResidueRing,
            (𝔪.primAddChar (-(matrixToVec t ⬝ᵥ b)) * 𝔪.primAddChar (matrixToVec t' ⬝ᵥ b)) •
              levelIndicator 𝔪 t' =
          (if t' = t then (Fintype.card (Unit × Unit → 𝔪.ResidueRing) : ℂ) else 0) •
            levelIndicator 𝔪 t' := by
      rw [← Finset.sum_smul]
      congr 1
      have h_eq (b : Unit × Unit → 𝔪.ResidueRing) :
          𝔪.primAddChar (-(matrixToVec t ⬝ᵥ b)) * 𝔪.primAddChar (matrixToVec t' ⬝ᵥ b) =
            𝔪.primAddChar ((matrixToVec t' - matrixToVec t) ⬝ᵥ b) := by
        rw [← AddChar.map_add_eq_mul, sub_dotProduct, sub_eq_add_neg, add_comm]
      simp_rw [h_eq]
      rw [sum_addChar_dotProduct 𝔪.isPrimitive_primAddChar]
      have hiff : matrixToVec t' - matrixToVec t = 0 ↔ t' = t := by
        rw [sub_eq_zero]
        exact ⟨fun h ↦ by ext i j; exact congrFun h (i, j), fun h ↦ by rw [h]⟩
      simp only [hiff, apply_ite Nat.cast, Nat.cast_zero]
    simp_rw [h_inner]
    rw [Finset.sum_eq_single t]
    · simp
    · intro t' _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ t) h
  have h_card_ne : (Fintype.card (Unit × Unit → 𝔪.ResidueRing) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have h_tr_zero :
      ∑ b : Unit × Unit → 𝔪.ResidueRing,
        (∑ t : Matrix Unit Unit 𝔪.ResidueRing, c t * 𝔪.primAddChar (-(matrixToVec t ⬝ᵥ b))) • tr b = 0 := by
    have h1 : (Fintype.card (Unit × Unit → 𝔪.ResidueRing) : ℂ) •
        ∑ t : Matrix Unit Unit 𝔪.ResidueRing, c t • levelIndicator 𝔪 t = 0 := by
      rw [hsum, smul_zero]
    rw [Finset.smul_sum] at h1
    have h2 : ∑ t : Matrix Unit Unit 𝔪.ResidueRing,
        (Fintype.card (Unit × Unit → 𝔪.ResidueRing) : ℂ) • (c t • levelIndicator 𝔪 t) =
        ∑ t : Matrix Unit Unit 𝔪.ResidueRing,
          c t • ∑ b : Unit × Unit → 𝔪.ResidueRing, 𝔪.primAddChar (-(matrixToVec t ⬝ᵥ b)) • tr b := by
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [h_inv_ind t, smul_comm]
    rw [h2] at h1
    simp_rw [Finset.smul_sum, smul_smul] at h1
    rw [Finset.sum_comm] at h1
    simpa only [← Finset.sum_smul] using h1
  have h_coeff_zero : ∀ b : Unit × Unit → 𝔪.ResidueRing,
      ∑ t : Matrix Unit Unit 𝔪.ResidueRing, c t * 𝔪.primAddChar (-(matrixToVec t ⬝ᵥ b)) = 0 :=
    (Fintype.linearIndependent_iff.1 (linearIndependent_tameVacuumTranslate 𝔪)) _ h_tr_zero
  have h_final :
      ∑ b : Unit × Unit → 𝔪.ResidueRing,
        𝔪.primAddChar (matrixToVec t₀ ⬝ᵥ b) *
          ∑ t : Matrix Unit Unit 𝔪.ResidueRing, c t * 𝔪.primAddChar (-(matrixToVec t ⬝ᵥ b)) = 0 :=
    Finset.sum_eq_zero fun b _ ↦ by rw [h_coeff_zero b, mul_zero]
  simp_rw [Finset.mul_sum] at h_final
  rw [Finset.sum_comm] at h_final
  have h_inner2 (t : Matrix Unit Unit 𝔪.ResidueRing) :
      ∑ b : Unit × Unit → 𝔪.ResidueRing,
          𝔪.primAddChar (matrixToVec t₀ ⬝ᵥ b) * (c t * 𝔪.primAddChar (-(matrixToVec t ⬝ᵥ b))) =
        c t * if t₀ = t then (Fintype.card (Unit × Unit → 𝔪.ResidueRing) : ℂ) else 0 := by
    have h_eq (b : Unit × Unit → 𝔪.ResidueRing) :
        𝔪.primAddChar (matrixToVec t₀ ⬝ᵥ b) * (c t * 𝔪.primAddChar (-(matrixToVec t ⬝ᵥ b))) =
          c t * 𝔪.primAddChar ((matrixToVec t₀ - matrixToVec t) ⬝ᵥ b) := by
      rw [mul_left_comm, ← AddChar.map_add_eq_mul, sub_dotProduct, sub_eq_add_neg]
    simp_rw [h_eq, ← Finset.mul_sum, sum_addChar_dotProduct 𝔪.isPrimitive_primAddChar]
    have hiff : matrixToVec t₀ - matrixToVec t = 0 ↔ t₀ = t := by
      rw [sub_eq_zero]
      exact ⟨fun h ↦ by ext i j; exact congrFun h (i, j), fun h ↦ by rw [h]⟩
    simp only [hiff, apply_ite Nat.cast, Nat.cast_zero]
  simp_rw [h_inner2] at h_final
  rw [Finset.sum_eq_single t₀] at h_final
  · rw [ite_eq_left rfl] at h_final
    exact (mul_eq_zero.1 h_final).resolve_right h_card_ne
  · intro t _ hne; rw [ite_eq_right hne.symm, mul_zero]
  · intro h; exact absurd (Finset.mem_univ t₀) h

/-- The canonical `ℂ`-basis of `levelIndicatorSpan 𝔪` given by the original residue indicators. -/
def levelIndicatorBasis (𝔪 : Modulus E) :
    Basis (Matrix Unit Unit 𝔪.ResidueRing) ℂ (levelIndicatorSpan 𝔪) := by
  classical
  let indSub : Matrix Unit Unit 𝔪.ResidueRing → levelIndicatorSpan 𝔪 :=
    fun t ↦ ⟨levelIndicator 𝔪 t, Submodule.subset_span ⟨t, rfl⟩⟩
  have hli : LinearIndependent ℂ indSub :=
    (linearIndependent_levelIndicator 𝔪).of_comp (levelIndicatorSpan 𝔪).subtype
  have hsp : ⊤ ≤ Submodule.span ℂ (Set.range indSub) := by
    rintro ⟨x, hx⟩ _
    have h_map : Submodule.map (levelIndicatorSpan 𝔪).subtype (Submodule.span ℂ (Set.range indSub)) =
        levelIndicatorSpan 𝔪 := by
      rw [Submodule.map_span, ← Set.range_comp]
      rfl
    obtain ⟨y, hy, hyx⟩ := h_map.symm ▸ hx
    have hy_eq : y = ⟨x, hx⟩ := Subtype.ext hyx
    rwa [← hy_eq]
  exact Basis.mk hli hsp

lemma levelIndicatorBasis_apply (𝔪 : Modulus E) (t : Matrix Unit Unit 𝔪.ResidueRing) :
    ((levelIndicatorBasis 𝔪 t : levelIndicatorSpan 𝔪) : 𝒮 (rankOneModel (E := E))) =
      levelIndicator 𝔪 t := by
  dsimp only [levelIndicatorBasis]
  rw [Basis.mk_apply]

lemma levelIndicatorBasis_eq_levelProjection (𝔪 : Modulus E) (t : Matrix Unit Unit 𝔪.ResidueRing) :
    levelIndicatorBasis 𝔪 t = levelProjection 𝔪 (levelIndicator 𝔪 t) := by
  apply Subtype.ext
  rw [levelIndicatorBasis_apply, levelProjection_indicator]

/-- `W₁.vacElem` lies in `levelIndicatorSpan 𝔪` and equals `∑ t, levelIndicator 𝔪 t`. -/
lemma vacElem_eq_sum_levelIndicator (𝔪 : Modulus E) :
    (rankOneModel (E := E)).vacElem = ∑ t : Matrix Unit Unit 𝔪.ResidueRing, levelIndicator 𝔪 t := by
  have h0 : tameVacuumShift (N := Unit × Unit) 𝔪 0 ∈ stdLattice E (Unit × Unit) := by
    intro i
    have h_red0 : 𝔪.reduction (𝔪.reduction_surjective (0 : 𝔪.ResidueRing)).choose = 0 :=
      (𝔪.reduction_surjective (0 : 𝔪.ResidueRing)).choose_spec
    have h_quot := (𝔪.reduction_eq_zero_iff_generator_inv_mul_mem _).1 h_red0
    exact star_mem_Ô (mul_mem (idem_mem_Ô 𝔪.places) h_quot)
  have h1 := tameVacuumTranslate_eq_modDatum (stdSpace E Unit) (stdSpace E Unit) 𝔪 0
  rw [finHeisenbergOp_vacElem h0, modDatum_eq_sum] at h1
  simpa [levelIndicator] using h1

/-- Lift `𝔪.primAddChar r` to a unit of `embValRing (p := p)`. -/
def primAddCharUnit {p : ℕ} [Fact p.Prime] [PadicPlace p] (𝔪 : Modulus E) (r : 𝔪.ResidueRing) :
    (embValRing (p := p))ˣ :=
  have hfin : IsOfFinOrder (𝔪.primAddChar r) := by
    obtain ⟨u, rfl⟩ := 𝔪.reduction_surjective r
    rw [𝔪.primAddChar_reduction, stdLattice.selfDualAddChar_apply]
    exact isOfFinOrder_ψf _
  have hnorm : ‖ιₚ (𝔪.primAddChar r)‖ = 1 := ((ιₚ : ℂ →* ℂ_[p]).isOfFinOrder hfin).norm_eq_one
  have hne : 𝔪.primAddChar r ≠ 0 := fun h0 ↦ by simp [h0] at hnorm
  have hinv_norm : ‖ιₚ (𝔪.primAddChar r)⁻¹‖ = 1 := by rw [map_inv₀, norm_inv, hnorm, inv_one]
  ⟨⟨𝔪.primAddChar r, hnorm.le⟩, ⟨(𝔪.primAddChar r)⁻¹, hinv_norm.le⟩,
    Subtype.ext (mul_inv_cancel₀ hne), Subtype.ext (inv_mul_cancel₀ hne)⟩

@[simp] lemma coe_primAddCharUnit {p : ℕ} [Fact p.Prime] [PadicPlace p] (𝔪 : Modulus E)
    (r : 𝔪.ResidueRing) :
    ((primAddCharUnit (p := p) 𝔪 r : embValRing (p := p)) : ℂ) = 𝔪.primAddChar r := rfl

@[simp] lemma coe_inv_primAddCharUnit {p : ℕ} [Fact p.Prime] [PadicPlace p] (𝔪 : Modulus E)
    (r : 𝔪.ResidueRing) :
    (((primAddCharUnit (p := p) 𝔪 r)⁻¹ : (embValRing (p := p))ˣ) : embValRing (p := p)).val =
      (𝔪.primAddChar r)⁻¹ := rfl

/-- Helper: orthogonality of `𝔪.primAddChar` along a ring-factor embedding `inj : R →+ 𝔪.ResidueRing`
coming from a direct factor of a ring equivalence `e : 𝔪.ResidueRing ≃+* R × S`. -/
private lemma sum_primAddChar_factor_eq_ite {R : Type} [CommRing R] [Fintype R] [DecidableEq R]
    (𝔪 : Modulus E) (inj : R →+ 𝔪.ResidueRing) (proj : 𝔪.ResidueRing → R)
    (h_inj : Function.Injective inj)
    (h_mul : ∀ (r : 𝔪.ResidueRing) (x : R), r * inj x = inj (proj r * x))
    (a b : Multiplicative R) :
    ∑ ξ : Multiplicative R,
        𝔪.primAddChar (inj (Multiplicative.toAdd ξ * Multiplicative.toAdd a)) *
          (𝔪.primAddChar (inj (Multiplicative.toAdd ξ * Multiplicative.toAdd b)))⁻¹ =
      if a = b then (Fintype.card (Multiplicative R) : ℂ) else 0 := by
  have h_eq (ξ : Multiplicative R) :
      𝔪.primAddChar (inj (Multiplicative.toAdd ξ * Multiplicative.toAdd a)) *
        (𝔪.primAddChar (inj (Multiplicative.toAdd ξ * Multiplicative.toAdd b)))⁻¹ =
      𝔪.primAddChar (inj (Multiplicative.toAdd ξ * (Multiplicative.toAdd a - Multiplicative.toAdd b))) := by
    rw [mul_sub, sub_eq_add_neg, map_add, map_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv]
  simp_rw [h_eq]
  split_ifs with hab
  · subst hab
    simp
  · set d : R := Multiplicative.toAdd a - Multiplicative.toAdd b
    have hd_ne : d ≠ 0 := sub_ne_zero.2 fun h ↦ hab (Multiplicative.toAdd.injective h)
    have hinj_ne : inj d ≠ 0 := fun h0 ↦ hd_ne (h_inj (h0.trans (map_zero inj).symm))
    have h_prim := 𝔪.isPrimitive_primAddChar hinj_ne
    obtain ⟨r, hr⟩ : ∃ r : 𝔪.ResidueRing, 𝔪.primAddChar (r * inj d) ≠ 1 := by
      by_contra hall
      push Not at hall
      apply h_prim
      ext x
      rw [AddChar.mulShift_apply, one_apply, mul_comm]
      exact hall x
    rw [h_mul r d] at hr
    set S : ℂ := ∑ ξ : Multiplicative R, 𝔪.primAddChar (inj (Multiplicative.toAdd ξ * d))
    set c_sh : ℂ := 𝔪.primAddChar (inj (proj r * d))
    have h_shift : c_sh * S = S := by
      dsimp only [S]
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.mulLeft (Multiplicative.ofAdd (proj r))) _ _ fun ξ ↦ ?_
      dsimp only [c_sh]
      rw [← AddChar.map_add_eq_mul, ← map_add, ← add_mul]
      rfl
    have h_sub0 : (c_sh - 1) * S = 0 := by
      rw [sub_mul, one_mul, h_shift, sub_self]
    exact (mul_eq_zero.1 h_sub0).resolve_left (sub_ne_zero.2 hr)

/-- Named CRT Weil-Schrödinger data bundle for `MarkedLevelSections`, exposing the canonical
characters, label equiv, weight basis, Heisenberg action, and exact identification of the action
on the vacuum with `finHeisenbergOp (tameVacuumShift 𝔪 _)` as direct projections. -/
structure CRTWeilLevelBundle {p : ℕ} [Fact p.Prime] [PadicPlace p] (𝔪 : Modulus E)
    {R_P R_C R_B : Type} [CommRing R_P] [CommRing R_C] [CommRing R_B]
    [Fintype R_P] [Fintype R_C] [Fintype R_B]
    [DecidableEq R_P] [DecidableEq R_C] [DecidableEq R_B]
    (e : 𝔪.ResidueRing ≃+* (R_P × R_C) × R_B) where
  χₚ : Multiplicative R_P → Multiplicative R_P →* (embValRing (p := p))ˣ
  χ : Multiplicative R_C → Multiplicative R_C →* (embValRing (p := p))ˣ
  η : Multiplicative R_B → Multiplicative R_B →* ℂˣ
  label : ((Multiplicative R_P × Multiplicative R_C) × Multiplicative R_B) ≃
    Matrix Unit Unit 𝔪.ResidueRing
  basis : Basis ((Multiplicative R_P × Multiplicative R_C) × Multiplicative R_B) ℂ
    (levelIndicatorSpan 𝔪)
  action : (Multiplicative R_P × Multiplicative R_C) × Multiplicative R_B →*
    Module.End ℂ (levelIndicatorSpan 𝔪)
  character : Matrix Unit Unit 𝔪.ResidueRing →
    ((Multiplicative R_P × Multiplicative R_C) × Multiplicative R_B →* ℂˣ)
  orth : ∀ x y : Multiplicative R_C,
    ∑ ξ : Multiplicative R_C,
      ((χ ξ x : embValRing (p := p)) *
        (((χ ξ y)⁻¹ : (embValRing (p := p))ˣ) : embValRing (p := p))) =
      if x = y then (Fintype.card (Multiplicative R_C) : embValRing (p := p)) else 0
  orthH : ∀ i j : Multiplicative R_B,
    ∑ h : Multiplicative R_B, (((η i h)⁻¹ : ℂˣ) : ℂ) * (η j h : ℂ) =
      if i = j then (Fintype.card (Multiplicative R_B) : ℂ) else 0
  vacuum : ∀ x h, action (x, h) (levelProjection 𝔪 (rankOneModel (E := E)).vacElem) =
    (1 : ℂ) • ∑ z : Multiplicative R_B, (η z h : ℂ) • basis (x, z)
  eigen : ∀ t y, action y (levelProjection 𝔪 (levelIndicator 𝔪 t)) =
    (character t y : ℂ) • levelProjection 𝔪 (levelIndicator 𝔪 t)
  distinct : Function.Injective character
  phase : ∀ t (y : (Multiplicative R_P × Multiplicative R_C) × Multiplicative R_B),
    character (label t) y = splitWeightCharacter χₚ χ t.1 y.1 * η t.2 y.2
  perm : ∀ (g a : Multiplicative R_P) (x : Multiplicative R_C) (z : Multiplicative R_B),
    action ((g, 1), 1) (basis ((a, x), z)) = basis ((g * a, x), z)
  action_vac : ∀ y : (Multiplicative R_P × Multiplicative R_C) × Multiplicative R_B,
    ((action y (levelProjection 𝔪 (rankOneModel (E := E)).vacElem) : levelIndicatorSpan 𝔪) :
      𝒮 (rankOneModel (E := E))) =
      (rankOneModel (E := E)).finHeisenbergOp
        (tameVacuumShift 𝔪 (fun _ : Unit × Unit ↦
          e.symm ((Multiplicative.toAdd y.1.1, Multiplicative.toAdd y.1.2), Multiplicative.toAdd y.2)))
        (rankOneModel (E := E)).vacElem

/-- **Explicit Fourier formula for `CRTWeilLevelBundle.basis` in terms of `CRTWeilLevelBundle.action`:**
for every `x : P × C` and every `z : B`, `basis (x, z)` is the exact `z`-th `B`-eigenspace
average of `action (x, h) (levelProjection 𝔪 vacElem)`. -/
theorem CRTWeilLevelBundle.basis_eq_mean_action {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {𝔪 : Modulus E} {R_P R_C R_B : Type} [CommRing R_P] [CommRing R_C] [CommRing R_B]
    [Fintype R_P] [Fintype R_C] [Fintype R_B]
    [DecidableEq R_P] [DecidableEq R_C] [DecidableEq R_B]
    {e : 𝔪.ResidueRing ≃+* (R_P × R_C) × R_B}
    (B_crt : CRTWeilLevelBundle (p := p) 𝔪 e)
    (x : Multiplicative R_P × Multiplicative R_C) (z : Multiplicative R_B) :
    B_crt.basis (x, z) =
      (Fintype.card (Multiplicative R_B) : ℂ)⁻¹ •
        ∑ h : Multiplicative R_B, (((B_crt.η z h)⁻¹ : ℂˣ) : ℂ) •
          B_crt.action (x, h) (levelProjection 𝔪 (rankOneModel (E := E)).vacElem) := by
  have hcard_ne : (Fintype.card (Multiplicative R_B) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 Fintype.card_ne_zero
  symm
  rw [inv_smul_eq_iff₀ hcard_ne]
  simp_rw [B_crt.vacuum, one_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  have h_inner (z' : Multiplicative R_B) :
      ∑ h : Multiplicative R_B,
          ((((B_crt.η z h)⁻¹ : ℂˣ) : ℂ) * (B_crt.η z' h : ℂ)) • B_crt.basis (x, z') =
        (if z = z' then (Fintype.card (Multiplicative R_B) : ℂ) else 0) • B_crt.basis (x, z') := by
    rw [← Finset.sum_smul, B_crt.orthH z z']
  simp_rw [h_inner]
  rw [Finset.sum_eq_single z]
  · rw [ite_eq_left rfl]
  · intro z' _ hne; rw [ite_eq_right hne.symm, zero_smul]
  · intro h; exact absurd (Finset.mem_univ z) h

/-- **Explicit Heisenberg-translate formula for `CRTWeilLevelBundle.basis` in `𝒮 (rankOneModel E)`:**
every canonical CRT weight basis element `B_crt.basis (x, z)` is the exact `z`-th `B`-eigenspace
average of the finite Heisenberg translates `W₁.finHeisenbergOp (tameVacuumShift 𝔪 _) W₁.vacElem`. -/
theorem CRTWeilLevelBundle.coe_basis_eq_mean_finHeisenbergOp {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {𝔪 : Modulus E} {R_P R_C R_B : Type} [CommRing R_P] [CommRing R_C] [CommRing R_B]
    [Fintype R_P] [Fintype R_C] [Fintype R_B]
    [DecidableEq R_P] [DecidableEq R_C] [DecidableEq R_B]
    {e : 𝔪.ResidueRing ≃+* (R_P × R_C) × R_B}
    (B_crt : CRTWeilLevelBundle (p := p) 𝔪 e)
    (x : Multiplicative R_P × Multiplicative R_C) (z : Multiplicative R_B) :
    ((B_crt.basis (x, z) : levelIndicatorSpan 𝔪) : 𝒮 (rankOneModel (E := E))) =
      (Fintype.card (Multiplicative R_B) : ℂ)⁻¹ •
        ∑ h : Multiplicative R_B, (((B_crt.η z h)⁻¹ : ℂˣ) : ℂ) •
          (rankOneModel (E := E)).finHeisenbergOp
            (tameVacuumShift 𝔪 (fun _ : Unit × Unit ↦
              e.symm ((Multiplicative.toAdd x.1, Multiplicative.toAdd x.2), Multiplicative.toAdd h)))
            (rankOneModel (E := E)).vacElem := by
  rw [B_crt.basis_eq_mean_action x z, Submodule.coe_smul_of_tower, Submodule.coe_sum]
  congr 1
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [Submodule.coe_smul_of_tower, B_crt.action_vac]

/-- **Full `(P × C)`-equivariance of `CRTWeilLevelBundle.basis`:**
for every `g, x : P × C` and every `z : B`, `action (g, 1)` translates `basis (x, z)` to
`basis (g * x, z)`. -/
theorem CRTWeilLevelBundle.action_basis {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {𝔪 : Modulus E} {R_P R_C R_B : Type} [CommRing R_P] [CommRing R_C] [CommRing R_B]
    [Fintype R_P] [Fintype R_C] [Fintype R_B]
    [DecidableEq R_P] [DecidableEq R_C] [DecidableEq R_B]
    {e : 𝔪.ResidueRing ≃+* (R_P × R_C) × R_B}
    (B_crt : CRTWeilLevelBundle (p := p) 𝔪 e)
    (g x : Multiplicative R_P × Multiplicative R_C) (z : Multiplicative R_B) :
    B_crt.action (g, 1) (B_crt.basis (x, z)) = B_crt.basis (g * x, z) := by
  rw [B_crt.basis_eq_mean_action x z, B_crt.basis_eq_mean_action (g * x) z, map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [map_smul]
  congr 1
  change (B_crt.action (g, 1) * B_crt.action (x, h))
      (levelProjection 𝔪 (rankOneModel (E := E)).vacElem) = _
  rw [← map_mul, Prod.mk_mul_mk, one_mul]

omit [WeilData E] in
private lemma star_tameVacuumShift_dotProduct_eq_zero {N : Type} [Fintype N] (𝔪 : Modulus E)
    (b₁ b₂ : N → 𝔪.ResidueRing) :
    star (tameVacuumShift 𝔪 b₁) ⬝ᵥ tameVacuumShift 𝔪 b₂ = 0 := by
  simp only [dotProduct, Pi.star_apply, tameVacuumShift, Pi.smul_apply, smul_eq_mul, star_star]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have h0 : idem 𝔪.places * star (idem 𝔪.places) = 0 := idem_mul_star 𝔪.isConjDisjoint_places
  have h_rearr :
      idem 𝔪.places * (𝔪.generator⁻¹.val * ((𝔪.reduction_surjective (b₁ i)).choose : 𝔸f E)) *
        star (idem 𝔪.places * (𝔪.generator⁻¹.val * ((𝔪.reduction_surjective (b₂ i)).choose : 𝔸f E))) =
      (idem 𝔪.places * star (idem 𝔪.places)) *
        ((𝔪.generator⁻¹.val * ((𝔪.reduction_surjective (b₁ i)).choose : 𝔸f E)) *
          star (𝔪.generator⁻¹.val * ((𝔪.reduction_surjective (b₂ i)).choose : 𝔸f E))) := by
    rw [star_mul']; ring
  rw [h_rearr, h0, zero_mul]

private lemma finHeisenbergOp_tameVacuumShift_add (𝔪 : Modulus E)
    (b₁ b₂ : Unit × Unit → 𝔪.ResidueRing) :
    let W₁ := rankOneModel (E := E)
    W₁.finHeisenbergOp (tameVacuumShift 𝔪 b₁)
        (W₁.finHeisenbergOp (tameVacuumShift 𝔪 b₂) W₁.vacElem) =
      W₁.finHeisenbergOp (tameVacuumShift 𝔪 (b₁ + b₂)) W₁.vacElem := by
  intro W₁
  rw [W₁.finHeisenbergOp_finHeisenbergOp, star_tameVacuumShift_dotProduct_eq_zero, mul_zero,
    AddChar.map_zero_eq_one, one_smul]
  let d : Unit × Unit → 𝔸f E :=
    (tameVacuumShift 𝔪 b₁ + tameVacuumShift 𝔪 b₂) - tameVacuumShift 𝔪 (b₁ + b₂)
  have hd_std : d ∈ stdLattice E (Unit × Unit) := by
    intro i
    let u₁ := (𝔪.reduction_surjective (b₁ i)).choose
    let u₂ := (𝔪.reduction_surjective (b₂ i)).choose
    let u₁₂ := (𝔪.reduction_surjective ((b₁ + b₂) i)).choose
    have hred : 𝔪.reduction (u₁ + u₂ - u₁₂) = 0 := by
      rw [map_sub, map_add, (𝔪.reduction_surjective (b₁ i)).choose_spec,
        (𝔪.reduction_surjective (b₂ i)).choose_spec,
        (𝔪.reduction_surjective ((b₁ + b₂) i)).choose_spec, Pi.add_apply, sub_self]
    have hquot := (𝔪.reduction_eq_zero_iff_generator_inv_mul_mem _).1 hred
    have hmem := star_mem_Ô (mul_mem (idem_mem_Ô 𝔪.places) hquot)
    have h_eq : d i = star (idem 𝔪.places * (𝔪.generator⁻¹.val * ((u₁ + u₂ - u₁₂ : Ô E) : 𝔸f E))) := by
      have hcoe : ((u₁ + u₂ - u₁₂ : Ô E) : 𝔸f E) = (u₁ : 𝔸f E) + (u₂ : 𝔸f E) - (u₁₂ : 𝔸f E) := rfl
      rw [hcoe]
      simp only [d, Pi.sub_apply, Pi.add_apply, tameVacuumShift, Pi.star_apply, Pi.smul_apply,
        smul_eq_mul, u₁, u₂, u₁₂]
      rw [← star_add, ← star_sub]
      congr 1
      ring
    rw [h_eq]
    exact hmem
  have hd_dot : star d ⬝ᵥ tameVacuumShift 𝔪 (b₁ + b₂) = 0 := by
    simp only [d, star_sub, star_add, sub_dotProduct, add_dotProduct,
      star_tameVacuumShift_dotProduct_eq_zero, add_zero, sub_self]
  have hsum : tameVacuumShift 𝔪 b₁ + tameVacuumShift 𝔪 b₂ = tameVacuumShift 𝔪 (b₁ + b₂) + d := by
    simp [d]
  rw [hsum]
  have h_comp := W₁.finHeisenbergOp_finHeisenbergOp (tameVacuumShift 𝔪 (b₁ + b₂)) d W₁.vacElem
  rw [finHeisenbergOp_vacElem hd_std, hd_dot, mul_zero, AddChar.map_zero_eq_one, one_smul] at h_comp
  exact h_comp.symm

/-- **Exact identification of `CRTWeilLevelBundle.action` with `W₁.finHeisenbergOp (tameVacuumShift 𝔪 _)`
on ALL of `levelIndicatorSpan 𝔪`:**
for every `y : (P × C) × B` and every `v : levelIndicatorSpan 𝔪`, `B_crt.action y v` IS the
actual finite Heisenberg translate `W₁.finHeisenbergOp (tameVacuumShift 𝔪 _) v`! -/
theorem CRTWeilLevelBundle.coe_action_eq_finHeisenbergOp {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {𝔪 : Modulus E} {R_P R_C R_B : Type} [CommRing R_P] [CommRing R_C] [CommRing R_B]
    [Fintype R_P] [Fintype R_C] [Fintype R_B]
    [DecidableEq R_P] [DecidableEq R_C] [DecidableEq R_B]
    {e : 𝔪.ResidueRing ≃+* (R_P × R_C) × R_B}
    (B_crt : CRTWeilLevelBundle (p := p) 𝔪 e)
    (y : (Multiplicative R_P × Multiplicative R_C) × Multiplicative R_B)
    (v : levelIndicatorSpan 𝔪) :
    ((B_crt.action y v : levelIndicatorSpan 𝔪) : 𝒮 (rankOneModel (E := E))) =
      (rankOneModel (E := E)).finHeisenbergOp
        (tameVacuumShift 𝔪 (fun _ : Unit × Unit ↦
          e.symm ((Multiplicative.toAdd y.1.1, Multiplicative.toAdd y.1.2), Multiplicative.toAdd y.2)))
        (v : 𝒮 (rankOneModel (E := E))) := by
  let W₁ := rankOneModel (E := E)
  let b_of (u : (Multiplicative R_P × Multiplicative R_C) × Multiplicative R_B) :
      Unit × Unit → 𝔪.ResidueRing :=
    fun _ ↦ e.symm ((Multiplicative.toAdd u.1.1, Multiplicative.toAdd u.1.2), Multiplicative.toAdd u.2)
  have h_on_vac_act (w : (Multiplicative R_P × Multiplicative R_C) × Multiplicative R_B) :
      ((B_crt.action y (B_crt.action w (levelProjection 𝔪 W₁.vacElem)) : levelIndicatorSpan 𝔪) : 𝒮 W₁) =
        W₁.finHeisenbergOp (tameVacuumShift 𝔪 (b_of y))
          ((B_crt.action w (levelProjection 𝔪 W₁.vacElem) : levelIndicatorSpan 𝔪) : 𝒮 W₁) := by
    have h_lhs : B_crt.action y (B_crt.action w (levelProjection 𝔪 W₁.vacElem)) =
        B_crt.action (y * w) (levelProjection 𝔪 W₁.vacElem) := by
      change (B_crt.action y * B_crt.action w) _ = _
      rw [← map_mul]
    rw [h_lhs, B_crt.action_vac (y * w), B_crt.action_vac w, finHeisenbergOp_tameVacuumShift_add]
    have hb_add : b_of y + b_of w = b_of (y * w) := by
      ext i
      change e.symm ((Multiplicative.toAdd y.1.1, Multiplicative.toAdd y.1.2), Multiplicative.toAdd y.2) +
          e.symm ((Multiplicative.toAdd w.1.1, Multiplicative.toAdd w.1.2), Multiplicative.toAdd w.2) =
        e.symm ((Multiplicative.toAdd y.1.1 + Multiplicative.toAdd w.1.1,
          Multiplicative.toAdd y.1.2 + Multiplicative.toAdd w.1.2),
          Multiplicative.toAdd y.2 + Multiplicative.toAdd w.2)
      exact (map_add e.symm _ _).symm
    rw [hb_add]
  have h_on_basis (idx : (Multiplicative R_P × Multiplicative R_C) × Multiplicative R_B) :
      ((B_crt.action y (B_crt.basis idx) : levelIndicatorSpan 𝔪) : 𝒮 W₁) =
        W₁.finHeisenbergOp (tameVacuumShift 𝔪 (b_of y)) ((B_crt.basis idx : levelIndicatorSpan 𝔪) : 𝒮 W₁) := by
    rcases idx with ⟨x, z⟩
    rw [B_crt.basis_eq_mean_action x z, map_smul, map_sum, Submodule.coe_smul_of_tower,
      Submodule.coe_sum, Submodule.coe_smul_of_tower, Submodule.coe_sum, map_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [map_smul, Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower, map_smul,
      h_on_vac_act (x, h)]
  let L₁ : levelIndicatorSpan 𝔪 →ₗ[ℂ] 𝒮 W₁ := (levelIndicatorSpan 𝔪).subtype.comp (B_crt.action y)
  let L₂ : levelIndicatorSpan 𝔪 →ₗ[ℂ] 𝒮 W₁ :=
    (W₁.finHeisenbergOp (tameVacuumShift 𝔪 (b_of y))).toLinearMap.comp (levelIndicatorSpan 𝔪).subtype
  have h_eq : L₁ = L₂ := B_crt.basis.ext h_on_basis
  exact congrArg (fun f : levelIndicatorSpan 𝔪 →ₗ[ℂ] 𝒮 W₁ ↦ f v) h_eq

/-- **Unconditional CRT Weil-Schrödinger package for `MarkedLevelSections`:**
Given ANY ring equivalence `e : 𝔪.ResidueRing ≃+* (R_P × R_C) × R_B`, constructs ALL
representation-theoretic and character fields of `MarkedLevelSections` directly (with `c = 1 : ℂ`,
all `Prop` proofs isolated in a theorem). -/
theorem nonempty_crtWeilLevelBundle {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (𝔪 : Modulus E) {R_P R_C R_B : Type}
    [CommRing R_P] [CommRing R_C] [CommRing R_B]
    [Fintype R_P] [Fintype R_C] [Fintype R_B]
    [DecidableEq R_P] [DecidableEq R_C] [DecidableEq R_B]
    (e : 𝔪.ResidueRing ≃+* (R_P × R_C) × R_B) :
    Nonempty (CRTWeilLevelBundle (p := p) 𝔪 e) := by
  classical
  let P := Multiplicative R_P
  let C := Multiplicative R_C
  let B := Multiplicative R_B
  let injP : R_P →+ 𝔪.ResidueRing :=
    { toFun := fun x ↦ e.symm ((x, 0), 0)
      map_zero' := by simp
      map_add' := fun a b ↦ by rw [← map_add]; congr 1; ext <;> simp }
  let injC : R_C →+ 𝔪.ResidueRing :=
    { toFun := fun x ↦ e.symm ((0, x), 0)
      map_zero' := by simp
      map_add' := fun a b ↦ by rw [← map_add]; congr 1; ext <;> simp }
  let injB : R_B →+ 𝔪.ResidueRing :=
    { toFun := fun x ↦ e.symm ((0, 0), x)
      map_zero' := by simp
      map_add' := fun a b ↦ by rw [← map_add]; congr 1; ext <;> simp }
  have he_mul (t u : (R_P × R_C) × R_B) :
      e.symm t * e.symm u = injP (t.1.1 * u.1.1) + injC (t.1.2 * u.1.2) + injB (t.2 * u.2) := by
    change e.symm t * e.symm u = e.symm ((t.1.1 * u.1.1, 0), 0) + e.symm ((0, t.1.2 * u.1.2), 0) +
      e.symm ((0, 0), t.2 * u.2)
    rw [← map_mul, ← map_add, ← map_add]
    congr 1; ext <;> simp
  have h_orth_P : ∀ a b : P,
      ∑ ξ : P, 𝔪.primAddChar (injP (Multiplicative.toAdd ξ * Multiplicative.toAdd a)) *
          (𝔪.primAddChar (injP (Multiplicative.toAdd ξ * Multiplicative.toAdd b)))⁻¹ =
        if a = b then (Fintype.card P : ℂ) else 0 :=
    sum_primAddChar_factor_eq_ite 𝔪 injP (fun r ↦ (e r).1.1)
      (fun a b h ↦ by
        have h1 := congrArg e h
        simp only [injP, AddMonoidHom.coe_mk, ZeroHom.coe_mk, RingEquiv.apply_symm_apply] at h1
        exact congrArg (fun z : (R_P × R_C) × R_B ↦ z.1.1) h1)
      (fun r x ↦ by
        have h1 := he_mul (e r) ((x, 0), 0)
        change r * e.symm ((x, 0), 0) = injP ((e r).1.1 * x)
        simpa only [RingEquiv.symm_apply_apply, mul_zero, map_zero, add_zero] using h1)
  have h_orth_C : ∀ a b : C,
      ∑ ξ : C, 𝔪.primAddChar (injC (Multiplicative.toAdd ξ * Multiplicative.toAdd a)) *
          (𝔪.primAddChar (injC (Multiplicative.toAdd ξ * Multiplicative.toAdd b)))⁻¹ =
        if a = b then (Fintype.card C : ℂ) else 0 :=
    sum_primAddChar_factor_eq_ite 𝔪 injC (fun r ↦ (e r).1.2)
      (fun a b h ↦ by
        have h1 := congrArg e h
        simp only [injC, AddMonoidHom.coe_mk, ZeroHom.coe_mk, RingEquiv.apply_symm_apply] at h1
        exact congrArg (fun z : (R_P × R_C) × R_B ↦ z.1.2) h1)
      (fun r x ↦ by
        have h1 := he_mul (e r) ((0, x), 0)
        change r * e.symm ((0, x), 0) = injC ((e r).1.2 * x)
        simpa only [RingEquiv.symm_apply_apply, mul_zero, map_zero, zero_add, add_zero] using h1)
  have h_orth_B_raw : ∀ a b : B,
      ∑ ξ : B, 𝔪.primAddChar (injB (Multiplicative.toAdd ξ * Multiplicative.toAdd a)) *
          (𝔪.primAddChar (injB (Multiplicative.toAdd ξ * Multiplicative.toAdd b)))⁻¹ =
        if a = b then (Fintype.card B : ℂ) else 0 :=
    sum_primAddChar_factor_eq_ite 𝔪 injB (fun r ↦ (e r).2)
      (fun a b h ↦ by
        have h1 := congrArg e h
        simp only [injB, AddMonoidHom.coe_mk, ZeroHom.coe_mk, RingEquiv.apply_symm_apply] at h1
        exact congrArg (fun z : (R_P × R_C) × R_B ↦ z.2) h1)
      (fun r x ↦ by
        have h1 := he_mul (e r) ((0, 0), x)
        change r * e.symm ((0, 0), x) = injB ((e r).2 * x)
        simpa only [RingEquiv.symm_apply_apply, mul_zero, map_zero, zero_add] using h1)
  let χₚ : P → P →* (embValRing (p := p))ˣ := fun ξ ↦
    { toFun := fun a ↦ primAddCharUnit (p := p) 𝔪 (injP (Multiplicative.toAdd ξ * Multiplicative.toAdd a))
      map_one' := by
        apply Units.ext; apply Subtype.ext
        change 𝔪.primAddChar (injP (Multiplicative.toAdd ξ * 0)) = 1
        simp
      map_mul' := fun a b ↦ by
        apply Units.ext; apply Subtype.ext
        change 𝔪.primAddChar (injP (Multiplicative.toAdd ξ * (Multiplicative.toAdd a + Multiplicative.toAdd b))) =
          𝔪.primAddChar (injP (Multiplicative.toAdd ξ * Multiplicative.toAdd a)) *
            𝔪.primAddChar (injP (Multiplicative.toAdd ξ * Multiplicative.toAdd b))
        rw [mul_add, map_add, AddChar.map_add_eq_mul] }
  let χ : C → C →* (embValRing (p := p))ˣ := fun ξ ↦
    { toFun := fun a ↦ primAddCharUnit (p := p) 𝔪 (injC (Multiplicative.toAdd ξ * Multiplicative.toAdd a))
      map_one' := by
        apply Units.ext; apply Subtype.ext
        change 𝔪.primAddChar (injC (Multiplicative.toAdd ξ * 0)) = 1
        simp
      map_mul' := fun a b ↦ by
        apply Units.ext; apply Subtype.ext
        change 𝔪.primAddChar (injC (Multiplicative.toAdd ξ * (Multiplicative.toAdd a + Multiplicative.toAdd b))) =
          𝔪.primAddChar (injC (Multiplicative.toAdd ξ * Multiplicative.toAdd a)) *
            𝔪.primAddChar (injC (Multiplicative.toAdd ξ * Multiplicative.toAdd b))
        rw [mul_add, map_add, AddChar.map_add_eq_mul] }
  let η : B → B →* ℂˣ := fun z ↦
    { toFun := fun h ↦
        Units.map (algebraMap (embValRing (p := p)) ℂ).toMonoidHom
          (primAddCharUnit (p := p) 𝔪 (injB (Multiplicative.toAdd z * Multiplicative.toAdd h)))
      map_one' := by
        apply Units.ext
        change 𝔪.primAddChar (injB (Multiplicative.toAdd z * 0)) = 1
        simp
      map_mul' := fun a b ↦ by
        apply Units.ext
        change 𝔪.primAddChar (injB (Multiplicative.toAdd z * (Multiplicative.toAdd a + Multiplicative.toAdd b))) =
          𝔪.primAddChar (injB (Multiplicative.toAdd z * Multiplicative.toAdd a)) *
            𝔪.primAddChar (injB (Multiplicative.toAdd z * Multiplicative.toAdd b))
        rw [mul_add, map_add, AddChar.map_add_eq_mul] }
  let label : ((P × C) × B) ≃ Matrix Unit Unit 𝔪.ResidueRing :=
    { toFun := fun t _ _ ↦ e.symm ((Multiplicative.toAdd t.1.1, Multiplicative.toAdd t.1.2), Multiplicative.toAdd t.2)
      invFun := fun M ↦
        let r := e (M () ())
        ((Multiplicative.ofAdd r.1.1, Multiplicative.ofAdd r.1.2), Multiplicative.ofAdd r.2)
      left_inv := fun ⟨⟨a, b⟩, c⟩ ↦ by simp
      right_inv := fun M ↦ by ext i j; simp [Subsingleton.elim i (), Subsingleton.elim j ()] }
  let character : Matrix Unit Unit 𝔪.ResidueRing → ((P × C) × B →* ℂˣ) := fun t ↦
    { toFun := fun y ↦
        Units.map (algebraMap (embValRing (p := p)) ℂ).toMonoidHom
          (primAddCharUnit (p := p) 𝔪
            (t () () * e.symm ((Multiplicative.toAdd y.1.1, Multiplicative.toAdd y.1.2), Multiplicative.toAdd y.2)))
      map_one' := by
        apply Units.ext
        change 𝔪.primAddChar (t () () * e.symm 0) = 1
        simp
      map_mul' := fun y₁ y₂ ↦ by
        apply Units.ext
        change 𝔪.primAddChar (t () () *
            e.symm ((Multiplicative.toAdd y₁.1.1 + Multiplicative.toAdd y₂.1.1,
              Multiplicative.toAdd y₁.1.2 + Multiplicative.toAdd y₂.1.2),
              Multiplicative.toAdd y₁.2 + Multiplicative.toAdd y₂.2)) =
          𝔪.primAddChar (t () () * e.symm ((Multiplicative.toAdd y₁.1.1, Multiplicative.toAdd y₁.1.2),
              Multiplicative.toAdd y₁.2)) *
          𝔪.primAddChar (t () () * e.symm ((Multiplicative.toAdd y₂.1.1, Multiplicative.toAdd y₂.1.2),
              Multiplicative.toAdd y₂.2))
        have hadd : e.symm ((Multiplicative.toAdd y₁.1.1 + Multiplicative.toAdd y₂.1.1,
              Multiplicative.toAdd y₁.1.2 + Multiplicative.toAdd y₂.1.2),
              Multiplicative.toAdd y₁.2 + Multiplicative.toAdd y₂.2) =
            e.symm ((Multiplicative.toAdd y₁.1.1, Multiplicative.toAdd y₁.1.2), Multiplicative.toAdd y₁.2) +
            e.symm ((Multiplicative.toAdd y₂.1.1, Multiplicative.toAdd y₂.1.2), Multiplicative.toAdd y₂.2) :=
          map_add e.symm ((Multiplicative.toAdd y₁.1.1, Multiplicative.toAdd y₁.1.2), Multiplicative.toAdd y₁.2)
            ((Multiplicative.toAdd y₂.1.1, Multiplicative.toAdd y₂.1.2), Multiplicative.toAdd y₂.2)
        rw [hadd, mul_add, AddChar.map_add_eq_mul] }
  have hη_val (z h : B) :
      (η z h : ℂ) = 𝔪.primAddChar (injB (Multiplicative.toAdd z * Multiplicative.toAdd h)) := by
    simp only [η, MonoidHom.coe_mk, OneHom.coe_mk, Units.coe_map]
    exact coe_primAddCharUnit 𝔪 _
  have h_orth_B (i j : B) :
      ∑ h : B, (((η i h)⁻¹ : ℂˣ) : ℂ) * (η j h : ℂ) = if i = j then (Fintype.card B : ℂ) else 0 := by
    have h1 := h_orth_B_raw j i
    rw [show (if i = j then (Fintype.card B : ℂ) else 0) = if j = i then (Fintype.card B : ℂ) else 0 by
      by_cases hij : i = j
      · subst hij; rfl
      · rw [ite_eq_right hij, ite_eq_right (Ne.symm hij)]]
    rw [← h1]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [Units.val_inv_eq_inv_val, hη_val, hη_val, mul_comm,
      mul_comm (Multiplicative.toAdd i), mul_comm (Multiplicative.toAdd j)]
  have h_orth_C_O (x y : C) :
      ∑ ξ : C, ((χ ξ x : embValRing (p := p)) * (((χ ξ y)⁻¹ : (embValRing (p := p))ˣ) : embValRing (p := p))) =
        if x = y then (Fintype.card C : embValRing (p := p)) else 0 := by
    apply Subtype.ext
    change (embValRing (p := p)).subtype (∑ ξ : C, ((χ ξ x : embValRing (p := p)) *
        (((χ ξ y)⁻¹ : (embValRing (p := p))ˣ) : embValRing (p := p)))) = _
    rw [map_sum]
    have h_rhs : (((if x = y then (Fintype.card C : embValRing (p := p)) else 0 : embValRing (p := p)) : ℂ)) =
        if x = y then (Fintype.card C : ℂ) else 0 := by
      split_ifs <;> simp
    rw [h_rhs, ← h_orth_C x y]
    refine Finset.sum_congr rfl fun ξ _ ↦ ?_
    simp only [map_mul, χ, MonoidHom.coe_mk, OneHom.coe_mk]
    exact congrArg₂ (· * ·) (coe_primAddCharUnit 𝔪 _) (coe_inv_primAddCharUnit 𝔪 _)
  have h_split_val (s x : P × C) :
      (splitWeightCharacter χₚ χ s x : ℂ) =
        𝔪.primAddChar (injP (Multiplicative.toAdd s.1 * Multiplicative.toAdd x.1)) *
          𝔪.primAddChar (injC (Multiplicative.toAdd s.2 * Multiplicative.toAdd x.2)) := by
    simp only [splitWeightCharacter, MonoidHom.comp_apply, MonoidHom.mul_apply, MonoidHom.coe_fst,
      MonoidHom.coe_snd, Units.coe_map, Units.val_mul, χₚ, χ, MonoidHom.coe_mk, OneHom.coe_mk]
    exact congrArg₂ (· * ·) (coe_primAddCharUnit 𝔪 _) (coe_primAddCharUnit 𝔪 _)
  -- `phase` and `distinct`.
  have h_phase (t : (P × C) × B) (y : (P × C) × B) :
      character (label t) y = splitWeightCharacter χₚ χ t.1 y.1 * η t.2 y.2 := by
    apply Units.ext
    rw [Units.val_mul, h_split_val, hη_val]
    have h_lhs : (character (label t) y : ℂ) =
        𝔪.primAddChar (e.symm ((Multiplicative.toAdd t.1.1, Multiplicative.toAdd t.1.2), Multiplicative.toAdd t.2) *
          e.symm ((Multiplicative.toAdd y.1.1, Multiplicative.toAdd y.1.2), Multiplicative.toAdd y.2)) := by
      simp only [character, label, MonoidHom.coe_mk, OneHom.coe_mk, Units.coe_map]
      exact coe_primAddCharUnit 𝔪 _
    rw [h_lhs, he_mul, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
  have h_distinct : Function.Injective character := by
    intro t₁ t₂ h_eq
    have h_diff : t₁ () () - t₂ () () = 0 := by
      by_contra hne
      apply 𝔪.isPrimitive_primAddChar hne
      ext r
      let y : (P × C) × B :=
        ((Multiplicative.ofAdd (e r).1.1, Multiplicative.ofAdd (e r).1.2), Multiplicative.ofAdd (e r).2)
      have hy : e.symm ((Multiplicative.toAdd y.1.1, Multiplicative.toAdd y.1.2), Multiplicative.toAdd y.2) = r := by
        simp [y]
      have h1 := congrArg (fun f : (P × C) × B →* ℂˣ ↦ (f y : ℂ)) h_eq
      have h_ch (t : Matrix Unit Unit 𝔪.ResidueRing) :
          (character t y : ℂ) = 𝔪.primAddChar (t () () * r) := by
        simp only [character, MonoidHom.coe_mk, OneHom.coe_mk, Units.coe_map]
        rw [hy]
        exact coe_primAddCharUnit 𝔪 _
      rw [h_ch t₁, h_ch t₂] at h1
      rw [AddChar.mulShift_apply, one_apply, sub_mul, sub_eq_add_neg, AddChar.map_add_eq_mul,
        AddChar.map_neg_eq_inv, h1,
        mul_inv_cancel₀ (by
          have hfin : IsOfFinOrder (𝔪.primAddChar (t₂ () () * r)) := by
            obtain ⟨u, hu⟩ := 𝔪.reduction_surjective (t₂ () () * r)
            rw [← hu, 𝔪.primAddChar_reduction, stdLattice.selfDualAddChar_apply]
            exact isOfFinOrder_ψf _
          exact hfin.isUnit.ne_zero)]
    ext i j
    rw [Subsingleton.elim i (), Subsingleton.elim j ()]
    exact sub_eq_zero.1 h_diff
  -- `action` diagonal on `levelIndicatorBasis 𝔪`.
  let bInd := levelIndicatorBasis 𝔪
  let action : (P × C) × B →* Module.End ℂ (levelIndicatorSpan 𝔪) :=
    { toFun := fun y ↦ bInd.constr ℂ fun t ↦ (character t y : ℂ) • bInd t
      map_one' := by
        refine bInd.ext fun t ↦ ?_
        change (bInd.constr ℂ fun t' ↦ (character t' 1 : ℂ) • bInd t') (bInd t) = bInd t
        rw [Basis.constr_basis, map_one, Units.val_one, one_smul]
      map_mul' := fun y₁ y₂ ↦ by
        refine bInd.ext fun t ↦ ?_
        change (bInd.constr ℂ fun t' ↦ (character t' (y₁ * y₂) : ℂ) • bInd t') (bInd t) =
          (bInd.constr ℂ fun t' ↦ (character t' y₁ : ℂ) • bInd t')
            ((bInd.constr ℂ fun t' ↦ (character t' y₂ : ℂ) • bInd t') (bInd t))
        rw [Basis.constr_basis, Basis.constr_basis, map_smul, Basis.constr_basis, smul_smul,
          map_mul, Units.val_mul, mul_comm] }
  have h_eigen (t : Matrix Unit Unit 𝔪.ResidueRing) (y : (P × C) × B) :
      action y (levelProjection 𝔪 (levelIndicator 𝔪 t)) =
        (character t y : ℂ) • levelProjection 𝔪 (levelIndicator 𝔪 t) := by
    rw [← levelIndicatorBasis_eq_levelProjection]
    exact bInd.constr_basis ℂ _ t
  -- `basis`: the canonical CRT weight basis on `levelIndicatorSpan 𝔪`.
  let wVec : (P × C) × B → levelIndicatorSpan 𝔪 := fun ⟨x, z⟩ ↦
    ∑ t_P : P, ∑ t_C : C,
      (splitWeightCharacter χₚ χ (t_P, t_C) x : ℂ) • bInd (label ((t_P, t_C), z))
  have h_inv_wVec (t_P : P) (t_C : C) (z : B) :
      ∑ x_P : P, ∑ x_C : C,
        (((splitWeightCharacter χₚ χ (t_P, t_C) (x_P, x_C))⁻¹ : ℂˣ) : ℂ) • wVec ((x_P, x_C), z) =
        (Fintype.card P * Fintype.card C : ℂ) • bInd (label ((t_P, t_C), z)) := by
    have h_expand :
        ∑ x_P : P, ∑ x_C : C,
          (((splitWeightCharacter χₚ χ (t_P, t_C) (x_P, x_C))⁻¹ : ℂˣ) : ℂ) • wVec ((x_P, x_C), z) =
        ∑ s_P : P, ∑ s_C : C,
          ((∑ x_P : P, (𝔪.primAddChar (injP (Multiplicative.toAdd s_P * Multiplicative.toAdd x_P))) *
              (𝔪.primAddChar (injP (Multiplicative.toAdd t_P * Multiplicative.toAdd x_P)))⁻¹) *
            (∑ x_C : C, (𝔪.primAddChar (injC (Multiplicative.toAdd s_C * Multiplicative.toAdd x_C))) *
              (𝔪.primAddChar (injC (Multiplicative.toAdd t_C * Multiplicative.toAdd x_C)))⁻¹)) •
            bInd (label ((s_P, s_C), z)) := by
      have h_lhs :
          ∑ x_P : P, ∑ x_C : C,
            (((splitWeightCharacter χₚ χ (t_P, t_C) (x_P, x_C))⁻¹ : ℂˣ) : ℂ) • wVec ((x_P, x_C), z) =
          ∑ x : P × C, ∑ s : P × C,
            ((((splitWeightCharacter χₚ χ (t_P, t_C) x)⁻¹ : ℂˣ) : ℂ) *
              (splitWeightCharacter χₚ χ s x : ℂ)) • bInd (label (s, z)) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x_P _ ↦ Finset.sum_congr rfl fun x_C _ ↦ ?_
        rw [Fintype.sum_prod_type]
        simp only [wVec, Finset.smul_sum, smul_smul]
      rw [h_lhs, Finset.sum_comm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun s_P _ ↦ Finset.sum_congr rfl fun s_C _ ↦ ?_
      rw [Fintype.sum_prod_type, Finset.sum_mul, Finset.sum_smul]
      refine Finset.sum_congr rfl fun x_P _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun x_C _ ↦ ?_
      congr 1
      rw [Units.val_inv_eq_inv_val, h_split_val, h_split_val, mul_inv]
      ring
    rw [h_expand]
    have h_orth_P' (s_P : P) :
        ∑ x_P : P, (𝔪.primAddChar (injP (Multiplicative.toAdd s_P * Multiplicative.toAdd x_P))) *
            (𝔪.primAddChar (injP (Multiplicative.toAdd t_P * Multiplicative.toAdd x_P)))⁻¹ =
          if s_P = t_P then (Fintype.card P : ℂ) else 0 := by
      have h1 := h_orth_P s_P t_P
      convert h1 using 2 with x_P
      simp only [mul_comm (Multiplicative.toAdd x_P)]
    have h_orth_C' (s_C : C) :
        ∑ x_C : C, (𝔪.primAddChar (injC (Multiplicative.toAdd s_C * Multiplicative.toAdd x_C))) *
            (𝔪.primAddChar (injC (Multiplicative.toAdd t_C * Multiplicative.toAdd x_C)))⁻¹ =
          if s_C = t_C then (Fintype.card C : ℂ) else 0 := by
      have h1 := h_orth_C s_C t_C
      convert h1 using 2 with x_C
      simp only [mul_comm (Multiplicative.toAdd x_C)]
    rw [Finset.sum_eq_single t_P]
    · rw [Finset.sum_eq_single t_C]
      · rw [h_orth_P' t_P, h_orth_C' t_C, ite_eq_left rfl, ite_eq_left rfl]
      · intro s_C _ hs; rw [h_orth_C' s_C, ite_eq_right hs, mul_zero, zero_smul]
      · intro h; exact absurd (Finset.mem_univ t_C) h
    · intro s_P _ hs
      refine Finset.sum_eq_zero fun s_C _ ↦ ?_
      rw [h_orth_P' s_P, ite_eq_right hs, zero_mul, zero_smul]
    · intro h; exact absurd (Finset.mem_univ t_P) h
  have hw_span : ⊤ ≤ Submodule.span ℂ (Set.range wVec) := by
    rw [← bInd.span_eq, Submodule.span_le]
    rintro _ ⟨t, rfl⟩
    obtain ⟨⟨⟨t_P, t_C⟩, z⟩, rfl⟩ := label.surjective t
    have hne_card : (Fintype.card P * Fintype.card C : ℂ) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
    have h_eq : bInd (label ((t_P, t_C), z)) =
        (Fintype.card P * Fintype.card C : ℂ)⁻¹ •
          ∑ x_P : P, ∑ x_C : C,
            (((splitWeightCharacter χₚ χ (t_P, t_C) (x_P, x_C))⁻¹ : ℂˣ) : ℂ) • wVec ((x_P, x_C), z) := by
      rw [h_inv_wVec, inv_smul_smul₀ hne_card]
    rw [h_eq]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun x_P _ ↦ Submodule.sum_mem _ fun x_C _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨((x_P, x_C), z), rfl⟩))
  have hw_li : LinearIndependent ℂ wVec := by
    have : FiniteDimensional ℂ (levelIndicatorSpan 𝔪) := Module.Finite.of_basis bInd
    have hcard : Fintype.card ((P × C) × B) = Module.finrank ℂ (levelIndicatorSpan 𝔪) := by
      rw [Module.finrank_eq_card_basis bInd, Fintype.card_congr label]
    exact linearIndependent_of_top_le_span_of_card_eq_finrank hw_span hcard
  let basis : Basis ((P × C) × B) ℂ (levelIndicatorSpan 𝔪) := Basis.mk hw_li hw_span
  have hbasis_apply (w : (P × C) × B) : basis w = wVec w := by
    dsimp only [basis]
    rw [Basis.mk_apply]
  -- `vacuum` (with `c = 1 : ℂ`!): first show `levelProjection 𝔪 vacElem = ∑ t, bInd t`.
  have h_vac_sum : levelProjection 𝔪 (rankOneModel (E := E)).vacElem =
      ∑ t : Matrix Unit Unit 𝔪.ResidueRing, bInd t := by
    have h_vac_mem : (rankOneModel (E := E)).vacElem =
        ∑ t : Matrix Unit Unit 𝔪.ResidueRing, levelIndicator 𝔪 t := by
      have h0 : tameVacuumShift (N := Unit × Unit) 𝔪 0 ∈ stdLattice E (Unit × Unit) := by
        intro i
        have h_red0 : 𝔪.reduction (𝔪.reduction_surjective (0 : 𝔪.ResidueRing)).choose = 0 :=
          (𝔪.reduction_surjective (0 : 𝔪.ResidueRing)).choose_spec
        have h_quot := (𝔪.reduction_eq_zero_iff_generator_inv_mul_mem _).1 h_red0
        have h_mem := star_mem_Ô (mul_mem (idem_mem_Ô 𝔪.places) h_quot)
        change star (idem 𝔪.places * (𝔪.generator⁻¹.val *
          ((𝔪.reduction_surjective (0 : 𝔪.ResidueRing)).choose : 𝔸f E))) ∈ Ô E
        exact h_mem
      have h1 := tameVacuumTranslate_eq_modDatum (stdSpace E Unit) (stdSpace E Unit) 𝔪 0
      rw [finHeisenbergOp_vacElem h0, modDatum_eq_sum] at h1
      simpa [levelIndicator] using h1
    apply Subtype.ext
    have h_proj_sum : ((∑ t : Matrix Unit Unit 𝔪.ResidueRing, bInd t : levelIndicatorSpan 𝔪) :
        𝒮 (rankOneModel (E := E))) = ∑ t, levelIndicator 𝔪 t := by
      rw [Submodule.coe_sum]
      exact Finset.sum_congr rfl fun t _ ↦ levelIndicatorBasis_apply 𝔪 t
    rw [h_proj_sum, h_vac_mem, map_sum, Submodule.coe_sum]
    exact Finset.sum_congr rfl fun t _ ↦ levelProjection_indicator 𝔪 t
  have h_vacuum (x : P × C) (h : B) :
      action (x, h) (levelProjection 𝔪 (rankOneModel (E := E)).vacElem) =
        (1 : ℂ) • ∑ z : B, (η z h : ℂ) • basis (x, z) := by
    rw [one_smul, h_vac_sum, map_sum]
    have h_reidx :
        ∑ t : Matrix Unit Unit 𝔪.ResidueRing, action (x, h) (bInd t) =
          ∑ w : (P × C) × B, (character (label w) (x, h) : ℂ) • bInd (label w) := by
      refine Fintype.sum_equiv label.symm _ _ fun t ↦ ?_
      rw [Equiv.apply_symm_apply, levelIndicatorBasis_eq_levelProjection, h_eigen,
        ← levelIndicatorBasis_eq_levelProjection]
    rw [h_reidx, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [hbasis_apply, Fintype.sum_prod_type]
    simp only [wVec, Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun t_P _ ↦ Finset.sum_congr rfl fun t_C _ ↦ ?_
    rw [h_phase ((t_P, t_C), z) (x, h), Units.val_mul, mul_comm]
  -- `perm`: `action ((g, 1), 1) (basis ((a, x), z)) = basis ((g * a, x), z)`.
  have h_perm (g a : P) (x : C) (z : B) :
      action ((g, 1), 1) (basis ((a, x), z)) = basis ((g * a, x), z) := by
    rw [hbasis_apply, hbasis_apply]
    simp only [wVec, map_sum, map_smul]
    refine Finset.sum_congr rfl fun t_P _ ↦ Finset.sum_congr rfl fun t_C _ ↦ ?_
    rw [levelIndicatorBasis_eq_levelProjection, h_eigen, ← levelIndicatorBasis_eq_levelProjection,
      smul_smul, h_phase ((t_P, t_C), z) ((g, 1), 1), map_one, mul_one]
    congr 1
    dsimp only
    rw [← Units.val_mul, ← map_mul, Prod.mk_mul_mk, mul_one, mul_comm a g]
  have h_action_vac (y : (P × C) × B) :
      ((action y (levelProjection 𝔪 (rankOneModel (E := E)).vacElem) : levelIndicatorSpan 𝔪) :
        𝒮 (rankOneModel (E := E))) =
        (rankOneModel (E := E)).finHeisenbergOp
          (tameVacuumShift 𝔪 (fun _ : Unit × Unit ↦
            e.symm ((Multiplicative.toAdd y.1.1, Multiplicative.toAdd y.1.2), Multiplicative.toAdd y.2)))
          (rankOneModel (E := E)).vacElem := by
    rw [h_vac_sum, map_sum, Submodule.coe_sum,
      tameVacuumTranslate_eq_modDatum (stdSpace E Unit) (stdSpace E Unit) 𝔪, modDatum_eq_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [levelIndicatorBasis_eq_levelProjection, h_eigen, ← levelIndicatorBasis_eq_levelProjection,
      Submodule.coe_smul_of_tower, levelIndicatorBasis_apply]
    congr 1
    simp only [character, MonoidHom.coe_mk, OneHom.coe_mk, Units.coe_map, dotProduct]
    rw [Fintype.sum_prod_type, Fintype.sum_unique, Fintype.sum_unique]
    exact coe_primAddCharUnit 𝔪 _
  exact
    ⟨{ χₚ := χₚ
       χ := χ
       η := η
       label := label
       basis := basis
       action := action
       character := character
       orth := h_orth_C_O
       orthH := h_orth_B
       vacuum := h_vacuum
       eigen := h_eigen
       distinct := h_distinct
       phase := h_phase
       perm := h_perm
       action_vac := h_action_vac }⟩

/-- Canonical CRT Weil-Schrödinger bundle selected from `nonempty_crtWeilLevelBundle`
(single `Classical.choice`, zero nested `.choose_spec` and zero proof terms in Phase 1). -/
def crtWeilLevelBundle {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (𝔪 : Modulus E) {R_P R_C R_B : Type}
    [CommRing R_P] [CommRing R_C] [CommRing R_B]
    [Fintype R_P] [Fintype R_C] [Fintype R_B]
    [DecidableEq R_P] [DecidableEq R_C] [DecidableEq R_B]
    (e : 𝔪.ResidueRing ≃+* (R_P × R_C) × R_B) :
    CRTWeilLevelBundle (p := p) 𝔪 e :=
  (nonempty_crtWeilLevelBundle (p := p) 𝔪 e).some

end UnconditionalWeilLevelBasis

/-! ## Section 3: General-`k` `MarkedLevelSections` on `CubicalFibreModel` & Delivery to `GeneralThetaModel` -/

section GeneralMarkedLevelSections

open CategoryTheory CategoryTheory.Limits CartesianMonoidalCategory AlgebraicGeometry
  LevelPrimeJetImage JetModuleCriterion IntegralSectionJets
  ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel Variety Module
open IsLocalRing (ResidueField residue)
open scoped MonoidalCategory

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

local instance embValRingCoeffAlgebra {p : ℕ} [Fact p.Prime] [PadicPlace p] :
    Algebra (embValRing (p := p)) ℂ_[p] :=
  (ιₚ.comp (embValRing (p := p)).subtype).toAlgebra

/-- **1-copy exact level (BOTH upper integrality AND lower monomial surjectivity) from
`MarkedLevelSections`:**
connects any `G : MarkedLevelSections 𝔪 p d a D_β marks` with `‖ιₚ G.c‖ = 1` directly into
`ERH.ThetaModel.exists_ofHostThetaAndSection`'s `h_oneCopy_level` contract (`GeneralThetaModel.lean:1617`). -/
theorem oneCopy_level_of_markedLevelSections {E : Type} [Field E] [CMType E] [WeilData E]
    (𝔪 : Modulus E) {p : ℕ} [Fact p.Prime] [PadicPlace p] {d : ℕ} {a D_β : ℂ}
    {marks : InfinitePlace E → ℂ}
    (G : MarkedLevelSections 𝔪 p d a D_β marks) (hGc : ‖(ιₚ G.c : ℂ_[p])‖ = 1)
    {c_v : ℂ_[p]} (hc_v : ‖c_v‖ = 1) :
    let W₁ := (stdSpace E Unit).hom (stdSpace E Unit)
    (∀ (y₁ : Matrix Unit Unit 𝔪.ResidueRing) (α : InfinitePlace E →₀ ℕ), α.degree ≤ d →
      ∃ r : valRingCp p,
        MvPowerSeries.coeff α (MvPowerSeries.rename (fun x : InfinitePlace E × Unit × Unit ↦ x.1)
          ((a • W₁.jetSeriesPi marks
              (modDatum (stdSpace E Unit) (stdSpace E Unit) 𝔪
                (Pi.single y₁ 1) Fock.vacVector)).map ιₚ)) = (c_v / ιₚ D_β) * (r : ℂ_[p])) ∧
    (∀ α : JetIdx (InfinitePlace E) d,
      (c_v / ιₚ D_β) • jetTrunc d (MvPowerSeries.monomial α.1 (1 : ℂ_[p])) ∈
        Submodule.span (valRingCp p) (Set.range fun y₁ : Matrix Unit Unit 𝔪.ResidueRing ↦
          jetTrunc d (MvPowerSeries.rename (fun x : InfinitePlace E × Unit × Unit ↦ x.1)
            ((a • W₁.jetSeriesPi marks
                (modDatum (stdSpace E Unit) (stdSpace E Unit) 𝔪
                  (Pi.single y₁ 1) Fock.vacVector)).map ιₚ)))) := by
  intro W₁
  constructor
  · intro y₁ α hα
    have hspan := G.exactSpan
    have hmem_span : markedOneJet (p := p) d a marks (levelIndicator 𝔪 y₁) ∈
        Submodule.map ((LinearMap.lsmul ℂ_[p] _ (ιₚ (G.c / D_β))).restrictScalars (valRingCp p))
          (jetFrameLattice (R := valRingCp p) d (G.frame.map (valRingCp p).subtype)
            (T := fun z ↦ (G.coord z).map (valRingCp p).subtype) (fun z ↦ by simp [G.coordZero])) :=
      hspan.le (Submodule.subset_span ⟨y₁, rfl⟩)
    rw [jetFrameLattice_eq_integralJetSpace_of_truncUnit (K := ℂ_[p])
      (f := G.frame.map (valRingCp p).subtype)
      (T := fun z ↦ (G.coord z).map (valRingCp p).subtype) d _ G.frameUnit
      (fun _ _ ↦ MvPowerSeries.coeff_map ..) G.coordZero
      (fun _ _ _ ↦ MvPowerSeries.coeff_map ..) G.jacobian] at hmem_span
    obtain ⟨w, hw_int, hw_eq⟩ := hmem_span
    obtain ⟨r₀, hr₀⟩ := hw_int ⟨α, hα⟩ (Set.mem_univ _)
    have hcv_ne : c_v ≠ 0 := norm_pos_iff.1 (by rw [hc_v]; exact zero_lt_one)
    let u_val : ℂ_[p] := ιₚ G.c / c_v
    have hu_le : ‖u_val‖ ≤ 1 := by
      rw [norm_div, hGc, hc_v, div_one]
    let r : valRingCp p := ⟨u_val, hu_le⟩ * r₀
    refine ⟨r, ?_⟩
    have h_coord := (congrFun hw_eq ⟨α, hα⟩).symm
    change MvPowerSeries.coeff α (MvPowerSeries.rename (fun x : InfinitePlace E × Unit × Unit ↦ x.1)
        ((a • W₁.jetSeriesPi marks
            (modDatum (stdSpace E Unit) (stdSpace E Unit) 𝔪
              (Pi.single y₁ 1) Fock.vacVector)).map ιₚ)) =
      ιₚ (G.c / D_β) * w ⟨α, hα⟩ at h_coord
    rw [h_coord, ← hr₀]
    change ιₚ (G.c / D_β) * (r₀ : ℂ_[p]) = (c_v / ιₚ D_β) * (u_val * (r₀ : ℂ_[p]))
    rw [map_div₀]
    dsimp only [u_val]
    field_simp [hcv_ne]
  · intro α
    exact G.monomial_mem c_v (hc_v.trans hGc.symm).le α

open Classical in
/-- **General-`k` `MarkedLevelSections` assembly from a `LevelSectionChart` on the CRT groups
`(P_wild, C_tame, B_dual)`:**
discharges ALL 25+ arithmetic, CRT, determinant-unit, character, orthogonality, Weil-action,
vacuum, eigen, distinct, and phase fields of `MarkedLevelSections` unconditionally for EVERY
totally real field `k` and EVERY mixed/pure level element `β`, leaving ONLY the geometric
`LevelSectionChart` matching `crtWeilLevelBundle.basis` and the marked Taylor comparison
`(frame, coord, compare)`. Outputs `G` with `G.c = 1` (hence `‖(ιₚ G.c : ℂ_[p])‖ = 1`). -/
theorem exists_markedLevelSections_of_levelSectionChart (P : Parameters k) (s : ℕ)
    {p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    {β : 𝓞 P.F} {p₀ p₁ : ℕ} (hp₀ : p₀.Prime) (hp₁ : p₁.Prime) (hne : p₀ ≠ p₁)
    (hp_lvl : p = p₀ ∨ p = p₁)
    (hspl₀ : SplitsCompletely (P.E s) p₀) (hspl₁ : SplitsCompletely (P.E s) p₁)
    (hβ_norm : β * star β = ((p₀ * p₁ : ℕ) : 𝓞 P.F))
    (hβ_cop : Ideal.span ({β} : Set (𝓞 P.F)) ⊔ Ideal.span ({star β} : Set (𝓞 P.F)) = ⊤)
    (𝔪 : Modulus (P.E s))
    (h𝔪 : 𝔪.ideal = Ideal.span ({algebraMap (𝓞 P.F) (𝓞 (P.E s)) β} : Set (𝓞 (P.E s))))
    (d : ℕ) (hd : 3 * d + 2 ≤ min p₀ p₁) (a : ℂ) (marks : P.Φ s → ℂ)
    [Fintype (𝓞 (P.E s) ⧸ levelWildIdeal P s (p := p) β)]
    [Fintype (𝓞 (P.E s) ⧸ levelTameIdeal P s β (if p = p₀ then p₁ else p₀))]
    [Fintype (𝓞 (P.E s) ⧸ levelDualWildIdeal P s (p := p) β)]
    (chart :
      let q : ℕ := if p = p₀ then p₁ else p₀
      LevelSectionChart (embValRing (p := p)) (P.Φ s)
        (Multiplicative (𝓞 (P.E s) ⧸ levelWildIdeal P s (p := p) β))
        (Multiplicative (𝓞 (P.E s) ⧸ levelTameIdeal P s β q))
        (Multiplicative (𝓞 (P.E s) ⧸ levelDualWildIdeal P s (p := p) β)) q d)
    (generic : chart.L.H0 (embValRing (p := p)) →ₛₗ[algebraMap (embValRing (p := p)) ℂ]
      levelIndicatorSpan 𝔪)
    (hweight : ∀ w, generic (chart.weight w) =
      (crtWeilLevelBundle (p := p) 𝔪
        (levelResidueCRT P s hp₀ hp₁ hne hp_lvl hspl₀ hspl₁ hβ_norm hβ_cop 𝔪 h𝔪)).basis w)
    (frame : MvPowerSeries (P.Φ s) (valRingCp p))
    (coord : P.Φ s → MvPowerSeries (P.Φ s) (valRingCp p))
    (frameUnit : IsUnit (MvPowerSeries.constantCoeff frame))
    (coordZero : ∀ z, MvPowerSeries.constantCoeff (coord z) = 0)
    (jacobian : IsUnit (Matrix.of fun i j ↦ MvPowerSeries.coeff (Finsupp.single j 1) (coord i)).det)
    (compare : ∀ v : chart.L.H0 (embValRing (p := p)),
      markedOneJet (p := p) d a marks (generic v).val =
        jetFrameMap (R := embValRing (p := p)) d (frame.map (valRingCp p).subtype)
          (T := fun z ↦ (coord z).map (valRingCp p).subtype)
          (fun z ↦ by simp [coordZero]) (sectionExpansion chart.L chart.i chart.tower v)) :
    ∃ G : MarkedLevelSections 𝔪 p d a
        (∏ τ : P.Φ s, Φ τ (algebraMap P.F (P.E s) (β : P.F))) marks,
      ‖(ιₚ G.c : ℂ_[p])‖ = 1 := by
  let q : ℕ := if p = p₀ then p₁ else p₀
  let I_A := levelWildIdeal P s (p := p) β
  let I_q := levelTameIdeal P s β q
  let I_B := levelDualWildIdeal P s (p := p) β
  let e := levelResidueCRT P s hp₀ hp₁ hne hp_lvl hspl₀ hspl₁ hβ_norm hβ_cop 𝔪 h𝔪
  let B_crt := crtWeilLevelBundle (p := p) 𝔪 e
  have hfac := mixedRow_level_factorization P s hp₀ hp₁ hne hp_lvl hspl₀ hspl₁ hβ_norm hβ_cop
  have hdet := exists_embValRing_unit_levelDet P s hp₀ hp₁ hne hp_lvl hspl₀ hspl₁ hβ_norm hβ_cop
  have : CharP (ResidueField (embValRing (p := p))) p := charP_placeResidue p
  have hdeg : 3 * d ≤ q := by
    have hmin := le_min_iff.1 hd
    rcases hp_lvl with rfl | rfl
    · have hq_eq : q = p₁ := ite_eq_left rfl; omega
    · have hq_eq : q = p₀ := ite_eq_right hne.symm; omega
  have hwild : ∀ x : Multiplicative (𝓞 (P.E s) ⧸ I_A), ∃ m : ℕ, x ^ (p ^ m) = 1 := by
    intro x
    refine ⟨1, ?_⟩
    rw [pow_one]
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow, toAdd_one]
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (Multiplicative.toAdd x)
    rw [← hr, ← map_nsmul, Ideal.Quotient.eq_zero_iff_mem, nsmul_eq_mul]
    exact Ideal.mul_mem_right r _ hfac.2.2.2.2.2.2.2.2.1
  have htame : ¬ p ∣ Fintype.card (Multiplicative (𝓞 (P.E s) ⧸ I_q)) := by
    have hcard : Fintype.card (Multiplicative (𝓞 (P.E s) ⧸ I_q)) = Ideal.absNorm I_q := by
      rw [Fintype.card_congr Multiplicative.toAdd, ← Nat.card_eq_fintype_card, Ideal.absNorm_apply,
        Submodule.cardQuot_apply]
    rw [hcard]
    exact hfac.2.2.2.2.2.2.1
  refine ⟨
    { O := (embValRing (p := p)).toSubring
      localRing := (inferInstance : IsLocalRing (embValRing (p := p)))
      resChar := (inferInstance : CharP (ResidueField (embValRing (p := p))) p)
      integral := fun r ↦ r.2
      P := Multiplicative (𝓞 (P.E s) ⧸ I_A)
      C := Multiplicative (𝓞 (P.E s) ⧸ I_q)
      B := Multiplicative (𝓞 (P.E s) ⧸ I_B)
      Ξₚ := Multiplicative (𝓞 (P.E s) ⧸ I_A)
      Ξ := Multiplicative (𝓞 (P.E s) ⧸ I_q)
      H := Multiplicative (𝓞 (P.E s) ⧸ I_B)
      n := q
      degree := hdeg
      chart := chart
      wild := hwild
      tame := htame
      u := hdet.choose
      χₚ := B_crt.χₚ
      χ := B_crt.χ
      orth := B_crt.orth
      label := B_crt.label
      c := 1
      nonzero := one_ne_zero
      determinant := hdet.choose_spec
      generic := generic
      basis := B_crt.basis
      weight := hweight
      action := B_crt.action
      η := B_crt.η
      orthH := B_crt.orthH
      vacuum := B_crt.vacuum
      character := B_crt.character
      eigen := B_crt.eigen
      distinct := B_crt.distinct
      phase := B_crt.phase
      frame := frame
      coord := coord
      frameUnit := frameUnit
      coordZero := coordZero
      jacobian := jacobian
      compare := compare }, by simp⟩

open Classical in
/-- Construct the level line of the split étale quotient from the asymptotic
projective powers of its signed special-fibre class. -/
def descendedLevelLineOfEtaleQuotientPowers (P : Parameters k) (s : ℕ)
    {L_K : Type} [Field L_K] (σ : L_K →+* ℂ)
    (host : CubicalFibreModel (Spec (CommRingCat.of (𝓞 L_K))))
    (par : host.line.picClass.ParallelogramLaw)
    {p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    {β : 𝓞 P.F} {p₀ p₁ : ℕ} (hp₀ : p₀.Prime) (hp₁ : p₁.Prime) (hne : p₀ ≠ p₁)
    (hp_lvl : p = p₀ ∨ p = p₁)
    (hspl₀ : SplitsCompletely (P.E s) p₀) (hspl₁ : SplitsCompletely (P.E s) p₁)
    (hβ_norm : β * star β = ((p₀ * p₁ : ℕ) : 𝓞 P.F))
    (hβ_cop : Ideal.span ({β} : Set (𝓞 P.F)) ⊔ Ideal.span ({star β} : Set (𝓞 P.F)) = ⊤)
    [Fintype (𝓞 (P.E s) ⧸ levelWildIdeal P s (p := p) β)]
    (Q : Over (Spec (CommRingCat.of (ResidueField (embValRing (p := p))))))
    [AddObj Q]
    (q_iso : specialFibre σ host p ⟶ Q)
    [IsAdditive q_iso] [Etale q_iso.left] [Surjective q_iso.left] [QuasiCompact q_iso.left]
    (project : ∃ b : ℕ, ∀ d ≥ b, ∃ (I : Type) (_ : Finite I) (V : LineBundle (specialFibre σ host p).left I),
      V.IsProjEmbedding (specialFibre σ host p).hom ∧
        V.picClass = d • ((host.line.pull (fibreMap σ host p)).pow p).picClass)
    (hL_nontriv : Nontrivial (((placeLine σ host p (p * (if p = p₀ then p₁ else p₀))).pull
      (fibreToPlace σ host p)).H0 (ResidueField (embValRing (p := p)))))
    (z_ker : Additive (Multiplicative (𝓞 (P.E s) ⧸ levelWildIdeal P s (p := p) β)) →+
      (𝟙_ (Over (Spec (CommRingCat.of (ResidueField (embValRing (p := p)))))) ⟶ specialFibre σ host p))
    (hz_inj : Function.Injective z_ker)
    (hz_killed : ∀ x, z_ker x ≫ q_iso = 0)
    (hz_kerPoints : ∀ (κ' : Type) [Field κ'] [IsAlgClosed κ']
      (b : Spec (CommRingCat.of κ') ⟶ Spec (CommRingCat.of (ResidueField (embValRing (p := p)))))
      (x : Over.mk b ⟶ specialFibre σ host p),
      x ≫ q_iso = 0 → ∃ y, x = toUnit _ ≫ z_ker y) :
    DescendedLevelLine (embValRing (p := p))
      (Multiplicative (𝓞 (P.E s) ⧸ levelWildIdeal P s (p := p) β))
      (if p = p₀ then p₁ else p₀) := by
  letI : CharP (ResidueField (embValRing (p := p))) p := charP_placeResidue p
  letI : IsAlgClosed (ResidueField (embValRing (p := p))) :=
    ((IsAbsIntegrallyClosed.of_isIntegrallyClosedIn ℂ).of_surjective
      (IsLocalRing.residue_surjective (R := embValRing (p := p)))).isAlgClosed
  letI : ExpChar (ResidueField (embValRing (p := p))) p := ExpChar.prime hp.out
  let : PerfectRing (ResidueField (embValRing (p := p))) p :=
    ⟨⟨fun _ _ h ↦ (frobenius _ p).injective h, fun x ↦ IsAlgClosed.exists_pow_nat_eq x hp.out.pos⟩⟩
  haveI := hL_nontriv
  have hfac := mixedRow_level_factorization P s hp₀ hp₁ hne hp_lvl hspl₀ hspl₁ hβ_norm hβ_cop
  have hpar_fib : (host.line.pull (fibreMap σ host p)).picClass.ParallelogramLaw (A := specialFibre σ host p) := by
    have h := Variety.isGroupBaseChange_counit (O := ℤ) (A := host.group) (residueBase σ p)
    change Pic.ParallelogramLaw (A := specialFibre σ host p)
      (host.line.pull ((Over.mapPullbackAdj (residueBase σ p)).counit.app host.group).left).picClass
    simp [Pic.ParallelogramLaw, ↓h.atPoint_picClass_pull, par _]
  exact DescendedLevelLine.ofEtaleKernelPowers (fibreToPlace σ host p)
    (fibreToPlace_isPullback σ host p) q_iso
    (placeLine σ host p (p * (if p = p₀ then p₁ else p₀)))
    (host.line.pull (fibreMap σ host p)) z_ker p 1 (if p = p₀ then p₁ else p₀)
    (hasConstFunctions_of_isPullback (A := specialFibre σ host p) (IsPullback.id_horiz _))
    hpar_fib (by simpa [pow_one] using project)
    (by rw [placeLine_specialFibre, fibrePower, pow_one])
    (fun x ↦ by
      rw [pow_one]
      apply Multiplicative.toAdd.injective
      rw [toAdd_pow, toAdd_one]
      obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (Multiplicative.toAdd x)
      rw [← hr, ← map_nsmul, Ideal.Quotient.eq_zero_iff_mem, nsmul_eq_mul]
      exact Ideal.mul_mem_right r _ hfac.2.2.2.2.2.2.2.2.1)
    hz_inj hz_killed hz_kerPoints

open Classical in
/-- Helper: construct `DescendedLevelLine` on `placeModel σ host p` from a special-fibre étale
quotient isogeny `q_iso : specialFibre σ host p ⟶ Q` with kernel `z_ker : Additive P_wild →+ A₀`. -/
def descendedLevelLineOfEtaleQuotient (P : Parameters k) (s : ℕ)
    {L_K : Type} [Field L_K] (σ : L_K →+* ℂ)
    (host : CubicalFibreModel (Spec (CommRingCat.of (𝓞 L_K))))
    (par : host.line.picClass.ParallelogramLaw)
    {p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    {β : 𝓞 P.F} {p₀ p₁ : ℕ} (hp₀ : p₀.Prime) (hp₁ : p₁.Prime) (hne : p₀ ≠ p₁)
    (hp_lvl : p = p₀ ∨ p = p₁)
    (hspl₀ : SplitsCompletely (P.E s) p₀) (hspl₁ : SplitsCompletely (P.E s) p₁)
    (hβ_norm : β * star β = ((p₀ * p₁ : ℕ) : 𝓞 P.F))
    (hβ_cop : Ideal.span ({β} : Set (𝓞 P.F)) ⊔ Ideal.span ({star β} : Set (𝓞 P.F)) = ⊤)
    [Fintype (𝓞 (P.E s) ⧸ levelWildIdeal P s (p := p) β)]
    (Q : Over (Spec (CommRingCat.of (ResidueField (embValRing (p := p))))))
    [AddObj Q]
    (q_iso : specialFibre σ host p ⟶ Q)
    [IsAdditive q_iso] [Etale q_iso.left] [Surjective q_iso.left] [QuasiCompact q_iso.left]
    {J_emb : Type} [Finite J_emb]
    (V_emb : LineBundle (specialFibre σ host p).left J_emb)
    (hV_emb : V_emb.IsProjEmbedding (specialFibre σ host p).hom)
    (hV_wild : V_emb.picClass = ((host.line.pull (fibreMap σ host p)).pow p).picClass)
    (hL_nontriv : Nontrivial (((placeLine σ host p (p * (if p = p₀ then p₁ else p₀))).pull
      (fibreToPlace σ host p)).H0 (ResidueField (embValRing (p := p)))))
    (z_ker : Additive (Multiplicative (𝓞 (P.E s) ⧸ levelWildIdeal P s (p := p) β)) →+
      (𝟙_ (Over (Spec (CommRingCat.of (ResidueField (embValRing (p := p)))))) ⟶ specialFibre σ host p))
    (hz_inj : Function.Injective z_ker)
    (hz_killed : ∀ x, z_ker x ≫ q_iso = 0)
    (hz_kerPoints : ∀ (κ' : Type) [Field κ'] [IsAlgClosed κ']
      (b : Spec (CommRingCat.of κ') ⟶ Spec (CommRingCat.of (ResidueField (embValRing (p := p)))))
      (x : Over.mk b ⟶ specialFibre σ host p),
      x ≫ q_iso = 0 → ∃ y, x = toUnit _ ≫ z_ker y) :
    DescendedLevelLine (embValRing (p := p))
      (Multiplicative (𝓞 (P.E s) ⧸ levelWildIdeal P s (p := p) β))
      (if p = p₀ then p₁ else p₀) := by
  refine descendedLevelLineOfEtaleQuotientPowers P s σ host par hp₀ hp₁ hne hp_lvl hspl₀ hspl₁
    hβ_norm hβ_cop Q q_iso ?_ hL_nontriv z_ker hz_inj hz_killed hz_kerPoints
  refine ⟨1, fun d hd ↦ ⟨_, inferInstance, V_emb.pow d, hV_emb.pow (by omega), ?_⟩⟩
  rw [LineBundle.picClass_pow, hV_wild]

open Classical in
/-- **General-`k` `MarkedLevelSections` from any `DescendedLevelLine` + étale coordinates
`(V_et, z_et)` on `G_line.A` (the exact shared-model contract between `erh-5` and `carbon-24`!):**
combines `LevelSectionChart.ofEtaleParameters` + `markedLevelSections_of_levelSectionChart`,
discharging ALL CRT, determinant, character, orthogonality, Weil-action, vacuum, eigen, distinct,
phase, jet-tower, cube-coordinate, and residual-section obligations automatically! -/
theorem exists_markedLevelSections_of_descendedLevelLine (P : Parameters k) (s : ℕ)
    {p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    {β : 𝓞 P.F} {p₀ p₁ : ℕ} (hp₀ : p₀.Prime) (hp₁ : p₁.Prime) (hne : p₀ ≠ p₁)
    (hp_lvl : p = p₀ ∨ p = p₁)
    (hspl₀ : SplitsCompletely (P.E s) p₀) (hspl₁ : SplitsCompletely (P.E s) p₁)
    (hβ_norm : β * star β = ((p₀ * p₁ : ℕ) : 𝓞 P.F))
    (hβ_cop : Ideal.span ({β} : Set (𝓞 P.F)) ⊔ Ideal.span ({star β} : Set (𝓞 P.F)) = ⊤)
    (𝔪 : Modulus (P.E s))
    (h𝔪 : 𝔪.ideal = Ideal.span ({algebraMap (𝓞 P.F) (𝓞 (P.E s)) β} : Set (𝓞 (P.E s))))
    (d : ℕ) (hd : 3 * d + 2 ≤ min p₀ p₁) (a : ℂ) (marks : P.Φ s → ℂ)
    [Fintype (𝓞 (P.E s) ⧸ levelWildIdeal P s (p := p) β)]
    [Fintype (𝓞 (P.E s) ⧸ levelTameIdeal P s β (if p = p₀ then p₁ else p₀))]
    [Fintype (𝓞 (P.E s) ⧸ levelDualWildIdeal P s (p := p) β)]
    (G_line : DescendedLevelLine (embValRing (p := p))
      (Multiplicative (𝓞 (P.E s) ⧸ levelWildIdeal P s (p := p) β))
      (if p = p₀ then p₁ else p₀))
    [Etale G_line.q.left]
    (i_lvl : G_line.I)
    (V_et : G_line.A.left.Opens)
    (z_et : P.Φ s → Γ(G_line.A.left, V_et))
    (o : Over.mk (𝟙 (Spec (CommRingCat.of (embValRing (p := p))))) ⟶ G_line.A)
    (h_et : IsEtaleChart G_line.A.hom V_et z_et)
    (hatV : LandsIn o.left V_et)
    (hatL : LandsIn o.left (G_line.L.opens i_lvl))
    (w : ((Multiplicative (𝓞 (P.E s) ⧸ levelWildIdeal P s (p := p) β) ×
        Multiplicative (𝓞 (P.E s) ⧸ levelTameIdeal P s β (if p = p₀ then p₁ else p₀))) ×
        Multiplicative (𝓞 (P.E s) ⧸ levelDualWildIdeal P s (p := p) β)) →
      G_line.L.H0 (embValRing (p := p)))
    (b : Basis ((Multiplicative (𝓞 (P.E s) ⧸ levelWildIdeal P s (p := p) β) ×
        Multiplicative (𝓞 (P.E s) ⧸ levelTameIdeal P s β (if p = p₀ then p₁ else p₀))) ×
        Multiplicative (𝓞 (P.E s) ⧸ levelDualWildIdeal P s (p := p) β))
      (ResidueField (embValRing (p := p)))
      ((G_line.L.pull G_line.inclusion).H0 (ResidueField (embValRing (p := p)))))
    (hred : ∀ t, b t = pullSections (residue (embValRing (p := p))) G_line.cart.w rfl (w t))
    (hperm : ∀ h x y v, G_line.action h (b ((x, y), v)) = b ((h * x, y), v))
    {I₃ Iᵣ : Type} (V₃ : LineBundle G_line.Q.left I₃) (Vᵣ : LineBundle G_line.Q.left Iᵣ)
    (h₃ : (G_line.M.pow 3).picClass = V₃.picClass) (e₃ : V₃.IsProjEmbedding G_line.Q.hom)
    (hᵣ : (G_line.M.pow ((if p = p₀ then p₁ else p₀) - 3 * d)).picClass = Vᵣ.picClass)
    (eᵣ : Vᵣ.IsLinearSystem)
    (generic : G_line.L.H0 (embValRing (p := p)) →ₛₗ[algebraMap (embValRing (p := p)) ℂ]
      levelIndicatorSpan 𝔪)
    (hweight : ∀ t, generic (w t) =
      (crtWeilLevelBundle (p := p) 𝔪
        (levelResidueCRT P s hp₀ hp₁ hne hp_lvl hspl₀ hspl₁ hβ_norm hβ_cop 𝔪 h𝔪)).basis t)
    (frame : MvPowerSeries (P.Φ s) (valRingCp p))
    (coord : P.Φ s → MvPowerSeries (P.Φ s) (valRingCp p))
    (frameUnit : IsUnit (MvPowerSeries.constantCoeff frame))
    (coordZero : ∀ z, MvPowerSeries.constantCoeff (coord z) = 0)
    (jacobian : IsUnit (Matrix.of fun i j ↦ MvPowerSeries.coeff (Finsupp.single j 1) (coord i)).det)
    (compare : ∀ v : G_line.L.H0 (embValRing (p := p)),
      markedOneJet (p := p) d a marks (generic v).val =
        jetFrameMap (R := embValRing (p := p)) d (frame.map (valRingCp p).subtype)
          (T := fun z ↦ (coord z).map (valRingCp p).subtype)
          (fun z ↦ by simp [coordZero])
          (sectionExpansion G_line.L i_lvl
            (IntegralSectionJets.exists_jetTower V_et (G_line.L.opens i_lvl)
              z_et o h_et hatV hatL).choose v)) :
    ∃ G : MarkedLevelSections 𝔪 p d a
        (∏ τ : P.Φ s, Φ τ (algebraMap P.F (P.E s) (β : P.F))) marks,
      ‖(ιₚ G.c : ℂ_[p])‖ = 1 := by
  let chart := LevelSectionChart.ofEtaleParameters (D := d) G_line i_lvl V_et z_et o h_et hatV hatL
    w b hred hperm V₃ Vᵣ h₃ e₃ hᵣ eᵣ
  let chart := LevelSectionChart.ofEtaleParameters (D := d) G_line i_lvl V_et z_et o h_et hatV hatL
    w b hred hperm V₃ Vᵣ h₃ e₃ hᵣ eᵣ
  exact exists_markedLevelSections_of_levelSectionChart P s hp₀ hp₁ hne hp_lvl hspl₀ hspl₁
    hβ_norm hβ_cop 𝔪 h𝔪 d hd a marks chart generic hweight frame coord frameUnit coordZero
    jacobian compare

open Classical in
/-- **Direct delivery to `carbon-24`'s `ERH.ThetaModel.exists_ofHostThetaAndSection`:**
constructs the complete general-`k` `ERH.ThetaModel P s` (ALL 5 fields: `frame`, `upper`, `level`,
`split_unit`, `torsion_readings`) directly from the host frame `T : ERH.HostTheta P`, the stage
cubical section package on `M`, rank-1 `frame_one`, and `LevelSectionChart` on the canonical CRT
groups `(P_wild, C_tame, B_dual)` — discharging EVERY CRT, determinant, character, orthogonality,
Weil-action, vacuum, eigen, distinct, phase, 1-copy upper, 1-copy lower, and 12-copy transfer
obligation unconditionally for EVERY totally real number field `k`! -/
theorem exists_thetaModel_of_hostTheta_and_levelSectionChart {P : Parameters k} {s : ℕ}
    (T : ERH.HostTheta P) (t : P.Φ s → ℂ)
    (ht_ne : ∀ τ : P.Φ s, t τ ≠ 0) (ht_alg : ∀ τ : P.Φ s, IsAlgebraic ℚ (t τ))
    (K₀ : IntermediateField ℚ ℂ) [NumberField K₀]
    (U₀ : MvPowerSeries (InfinitePlace k) K₀) (hU₀ : U₀.map K₀.val.toRingHom = T.U)
    (Y₀ : InfinitePlace k → MvPowerSeries (InfinitePlace k) K₀)
    (hY₀ : ∀ ρ : InfinitePlace k, (Y₀ ρ).map K₀.val.toRingHom = T.Y ρ)
    (ht_unit : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      SplitsCompletely (P.E s) p → ∀ τ : P.Φ s, ‖ιₚ (t τ)‖ = 1)
    (hT_int : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      ¬ p ∣ P.q₁ s → p ≠ P.d → ¬ (p : ℤ) ∣ NumberField.discr k → T.IsIntegralAt p)
    (hT_split : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      SplitsCompletely (P.E s) p → T.HasSplitUnitAt p)
    {L : Type} [Field L] {σ_L : L →+* ℂ}
    {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 L)))}
    {S : M.chart → PointFn M.X} (hS : M.line.IsSection S)
    (chart : SignedCharts σ_L M (P.E s))
    (theta : ∀ (q : ℕ) [Fact q.Prime] [PadicPlace q],
      Nonempty ((chart.torsionCharts hS).ReducedThetaStructure q (if q = 2 then 3 else 2)))
    (par : M.line.picClass.ParallelogramLaw)
    (prim : ∀ (q : ℕ) [Fact q.Prime] [PadicPlace q],
      reducedPowerSection (σ := σ_L) (M := M) (p := q) (N := 1) hS ≠ 0)
    (frame_one :
      ∃ F₁ : MvPowerSeries (P.Φ s × Unit) K₀, F₁.map K₀.val.toRingHom =
        sectionScalar (P := P) hS chart theta par prim •
          (stdSpace (P.E s) Unit).jetSeriesPi (fun τ ↦ t τ * T.σ (P.placeRow s τ))
            (stdSpace (P.E s) Unit).vacElem)
    (h_level_charts :
      ∀ {p : ℕ} [Fact p.Prime] [PadicPlace p]
        {β : 𝓞 P.F} {p₀ p₁ : ℕ} (hp₀ : p₀.Prime) (hp₁ : p₁.Prime) (hne : p₀ ≠ p₁)
        (hp_lvl : p = p₀ ∨ p = p₁)
        (hspl₀ : SplitsCompletely (P.E s) p₀) (hspl₁ : SplitsCompletely (P.E s) p₁)
        (hβ_norm : β * star β = ((p₀ * p₁ : ℕ) : 𝓞 P.F))
        (hβ_cop : Ideal.span ({β} : Set (𝓞 P.F)) ⊔ Ideal.span ({star β} : Set (𝓞 P.F)) = ⊤)
        (𝔪 : Modulus (P.E s))
        (h𝔪 : 𝔪.ideal = Ideal.span ({algebraMap (𝓞 P.F) (𝓞 (P.E s)) β} : Set (𝓞 (P.E s))))
        (d : ℕ), 3 * d + 2 ≤ min p₀ p₁ →
        let q : ℕ := if p = p₀ then p₁ else p₀
        let a : ℂ := sectionScalar (P := P) hS chart theta par prim
        let marks : P.Φ s → ℂ :=
          fun τ ↦ Φ τ (algebraMap P.F (P.E s) (β : P.F)) * (t τ * T.σ (P.placeRow s τ))
        ∀ [Fintype (𝓞 (P.E s) ⧸ levelWildIdeal P s (p := p) β)]
          [Fintype (𝓞 (P.E s) ⧸ levelTameIdeal P s β q)]
          [Fintype (𝓞 (P.E s) ⧸ levelDualWildIdeal P s (p := p) β)],
        ∃ (lvlChart : LevelSectionChart (embValRing (p := p)) (P.Φ s)
              (Multiplicative (𝓞 (P.E s) ⧸ levelWildIdeal P s (p := p) β))
              (Multiplicative (𝓞 (P.E s) ⧸ levelTameIdeal P s β q))
              (Multiplicative (𝓞 (P.E s) ⧸ levelDualWildIdeal P s (p := p) β)) q d)
          (generic : lvlChart.L.H0 (embValRing (p := p)) →ₛₗ[algebraMap (embValRing (p := p)) ℂ]
              levelIndicatorSpan 𝔪)
          (frame : MvPowerSeries (P.Φ s) (valRingCp p))
          (coord : P.Φ s → MvPowerSeries (P.Φ s) (valRingCp p)),
          (∀ w, generic (lvlChart.weight w) =
            (crtWeilLevelBundle (p := p) 𝔪
              (levelResidueCRT P s hp₀ hp₁ hne hp_lvl hspl₀ hspl₁ hβ_norm hβ_cop 𝔪 h𝔪)).basis w) ∧
          IsUnit (MvPowerSeries.constantCoeff frame) ∧
          ∃ (hcz : ∀ z, MvPowerSeries.constantCoeff (coord z) = 0),
          IsUnit (Matrix.of fun i j ↦ MvPowerSeries.coeff (Finsupp.single j 1) (coord i)).det ∧
          (∀ v : lvlChart.L.H0 (embValRing (p := p)),
            markedOneJet (p := p) d a marks (generic v).val =
              jetFrameMap (R := embValRing (p := p)) d (frame.map (valRingCp p).subtype)
                (T := fun z ↦ (coord z).map (valRingCp p).subtype)
                (fun z ↦ by simp [hcz])
                (sectionExpansion lvlChart.L lvlChart.i lvlChart.tower v))) :
    ∃ TM : ERH.ThetaModel P s,
      TM.a = sectionScalar (P := P) hS chart theta par prim ∧
      TM.s_upper = (fun τ ↦ t τ * T.σ (P.placeRow s τ)) ∧
      TM.v = 1 ∧
      K₀ ≤ TM.K ∧
      TM.U.map TM.K.val.toRingHom = T.towerUnit s t ∧
      (∀ τ : P.Φ s, (TM.X τ).map TM.K.val.toRingHom = T.towerCoord s t τ) := by
  refine ERH.ThetaModel.exists_ofHostThetaAndSection T t ht_ne ht_alg K₀ U₀ hU₀ Y₀ hY₀ ht_unit
    hT_int hT_split hS chart theta par prim frame_one ?_
  intro p hp_inst _ β p₀ p₁ hp₀ hp₁ hne hp_lvl hspl₀ hspl₁ hβ_norm hβ_cop 𝔪 h𝔪 d hd c_v hc_v
  let q : ℕ := if p = p₀ then p₁ else p₀
  have hfac := mixedRow_level_factorization P s hp₀ hp₁ hne hp_lvl hspl₀ hspl₁ hβ_norm hβ_cop
  have hIA_ne : levelWildIdeal P s (p := p) β ≠ ⊥ := fun h0 ↦
    hp_inst.out.ne_zero (Nat.cast_eq_zero.1 (Ideal.mem_bot.1 (h0 ▸ hfac.2.2.2.2.2.2.2.2.1)))
  have hIB_ne : levelDualWildIdeal P s (p := p) β ≠ ⊥ := fun h0 ↦
    hp_inst.out.ne_zero (Nat.cast_eq_zero.1 (Ideal.mem_bot.1 (h0 ▸ hfac.2.2.2.2.2.2.2.2.2.2)))
  have hq_pr : q.Prime := by
    rcases hp_lvl with rfl | rfl
    · simpa [q] using hp₁
    · simpa [q, hne.symm] using hp₀
  have hq_mem_Iq : (q : 𝓞 (P.E s)) ∈ levelTameIdeal P s β q :=
    Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  have hIq_ne : levelTameIdeal P s β q ≠ ⊥ := fun h0 ↦
    hq_pr.ne_zero (Nat.cast_eq_zero.1 (Ideal.mem_bot.1 (h0 ▸ hq_mem_Iq)))
  have : Finite (𝓞 (P.E s) ⧸ levelWildIdeal P s (p := p) β) :=
    Ideal.finiteQuotientOfFreeOfNeBot _ hIA_ne
  have : Finite (𝓞 (P.E s) ⧸ levelTameIdeal P s β q) :=
    Ideal.finiteQuotientOfFreeOfNeBot _ hIq_ne
  have : Finite (𝓞 (P.E s) ⧸ levelDualWildIdeal P s (p := p) β) :=
    Ideal.finiteQuotientOfFreeOfNeBot _ hIB_ne
  let : Fintype (𝓞 (P.E s) ⧸ levelWildIdeal P s (p := p) β) := Fintype.ofFinite _
  let : Fintype (𝓞 (P.E s) ⧸ levelTameIdeal P s β q) := Fintype.ofFinite _
  let : Fintype (𝓞 (P.E s) ⧸ levelDualWildIdeal P s (p := p) β) := Fintype.ofFinite _
  obtain ⟨lvlChart, generic, frame, coord, hweight, hfu, hcz, hjac, hcomp⟩ :=
    h_level_charts hp₀ hp₁ hne hp_lvl hspl₀ hspl₁ hβ_norm hβ_cop 𝔪 h𝔪 d hd
  obtain ⟨G, hGc⟩ := exists_markedLevelSections_of_levelSectionChart P s hp₀ hp₁ hne hp_lvl
    hspl₀ hspl₁ hβ_norm hβ_cop 𝔪 h𝔪 d hd (sectionScalar (P := P) hS chart theta par prim)
    (fun τ ↦ Φ τ (algebraMap P.F (P.E s) (β : P.F)) * (t τ * T.σ (P.placeRow s τ)))
    lvlChart generic hweight frame coord hfu hcz hjac hcomp
  exact oneCopy_level_of_markedLevelSections 𝔪 G hGc hc_v

end GeneralMarkedLevelSections

/-! ## Section 4: General-`k` Per-Place Unit Rescaling, Pure-Row Analytic Reduction & General-CM Degree-`< p` Taylor Integrality -/

section AnalyticGeneralLevelSurj

open NumberField RingOfIntegers Ideal Space Complex ComplexConjugate

private noncomputable def renameUnitJetMapCM {E : Type} [Field E] [CMType E] {p : ℕ} [Fact p.Prime]
    (D : ℕ) :
    JetModuleCriterion.JetSpace (InfinitePlace E × Unit × Unit) D ℂ_[p] →ₗ[ℂ_[p]]
      JetModuleCriterion.JetSpace (InfinitePlace E) D ℂ_[p] where
  toFun v α := v ⟨α.1.mapDomain (fun τ ↦ (τ, (), ())), by
    let emb : InfinitePlace E ↪ InfinitePlace E × Unit × Unit :=
      ⟨fun τ ↦ (τ, (), ()), fun _ _ h ↦ (Prod.mk.inj h).1⟩
    have hdeg : (α.1.mapDomain emb).degree = α.1.degree := by
      rw [← Finsupp.embDomain_eq_mapDomain emb]
      change (Finsupp.embDomain emb α.1).sum (fun _ k ↦ k) = α.1.sum (fun _ k ↦ k)
      exact Finsupp.sum_embDomain
    exact hdeg ▸ α.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma renameUnitJetMapCM_jetTrunc {E : Type} [Field E] [CMType E] {p : ℕ} [Fact p.Prime]
    (D : ℕ) (F : MvPowerSeries (InfinitePlace E × Unit × Unit) ℂ_[p]) :
    renameUnitJetMapCM (E := E) (p := p) D (JetModuleCriterion.jetTrunc D F) =
      JetModuleCriterion.jetTrunc D
        (MvPowerSeries.rename (fun x : InfinitePlace E × Unit × Unit ↦ x.1) F) := by
  let e : InfinitePlace E ≃ InfinitePlace E × Unit × Unit :=
    { toFun := fun τ ↦ (τ, (), ())
      invFun := fun x ↦ x.1
      left_inv := fun _ ↦ rfl
      right_inv := fun x ↦ Prod.ext rfl (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)) }
  ext α
  change MvPowerSeries.coeff (α.1.mapDomain e) F =
    MvPowerSeries.coeff α.1 (MvPowerSeries.rename e.symm.toEmbedding F)
  have h_eq : α.1 = Finsupp.embDomain e.symm.toEmbedding (α.1.mapDomain e) := by
    rw [Finsupp.embDomain_eq_mapDomain, ← Finsupp.mapDomain_comp,
      show (⇑e.symm.toEmbedding ∘ ⇑e) = id from funext fun _ ↦ e.symm_apply_apply _,
      Finsupp.mapDomain_id]
  conv_rhs => rw [h_eq, MvPowerSeries.coeff_embDomain_rename]

/-- **Per-place unit-variable rescaling invariance for 1-copy monomial jet surjectivity:**
for EVERY CM field `E`, EVERY per-place scale `s₀ : InfinitePlace E → ℂ`, and EVERY per-place
`p`-adic unit vector `u : InfinitePlace E → ℂ` (`∀ τ, ‖ιₚ (u τ)‖ = 1`), if
`jetTrunc D (monomial α.1 1)` lies in the `valRingCp p`-span of the renamed `jetSeriesPi s₀` jets
of a family `S`, then it also lies in the `valRingCp p`-span of the renamed
`jetSeriesPi (fun τ ↦ u τ * s₀ τ)` jets of `S`. -/
theorem jetTrunc_monomial_mem_span_unit_rescale_pi {E : Type} [Field E] [CMType E] [WeilData E]
    {p : ℕ} [Fact p.Prime] [PadicPlace p] (D : ℕ)
    (s₀ u : InfinitePlace E → ℂ) (hu : ∀ τ : InfinitePlace E, ‖ιₚ (u τ)‖ = 1)
    (S : Set (𝒮 ((stdSpace E Unit).hom (stdSpace E Unit))))
    (α : JetModuleCriterion.JetIdx (InfinitePlace E) D)
    (hmem :
      let W₁ := (stdSpace E Unit).hom (stdSpace E Unit)
      JetModuleCriterion.jetTrunc D (MvPowerSeries.monomial α.1 (1 : ℂ_[p])) ∈
        Submodule.span (valRingCp p)
          {w : JetModuleCriterion.JetSpace (InfinitePlace E) D ℂ_[p] |
            ∃ F ∈ S, w = JetModuleCriterion.jetTrunc D
              (MvPowerSeries.rename (fun x : InfinitePlace E × Unit × Unit ↦ x.1)
                ((W₁.jetSeriesPi s₀ F).map ιₚ))}) :
    let W₁ := (stdSpace E Unit).hom (stdSpace E Unit)
    JetModuleCriterion.jetTrunc D (MvPowerSeries.monomial α.1 (1 : ℂ_[p])) ∈
      Submodule.span (valRingCp p)
        {w : JetModuleCriterion.JetSpace (InfinitePlace E) D ℂ_[p] |
          ∃ F ∈ S, w = JetModuleCriterion.jetTrunc D
            (MvPowerSeries.rename (fun x : InfinitePlace E × Unit × Unit ↦ x.1)
              ((W₁.jetSeriesPi (fun τ ↦ u τ * s₀ τ) F).map ιₚ))} := by
  intro W₁
  let R_u : JetModuleCriterion.JetSpace (InfinitePlace E) D ℂ_[p] →ₗ[valRingCp p]
      JetModuleCriterion.JetSpace (InfinitePlace E) D ℂ_[p] :=
    (LevelPrimeJetImage.jetRescaleMap D (fun τ : InfinitePlace E ↦ ιₚ (u τ))).restrictScalars
      (valRingCp p)
  have h_mapped := Submodule.apply_mem_span_image_of_mem_span R_u hmem
  have h_img_sub :
      R_u '' {w : JetModuleCriterion.JetSpace (InfinitePlace E) D ℂ_[p] |
        ∃ F ∈ S, w = JetModuleCriterion.jetTrunc D
          (MvPowerSeries.rename (fun x : InfinitePlace E × Unit × Unit ↦ x.1)
            ((W₁.jetSeriesPi s₀ F).map ιₚ))} ⊆
      {w : JetModuleCriterion.JetSpace (InfinitePlace E) D ℂ_[p] |
        ∃ F ∈ S, w = JetModuleCriterion.jetTrunc D
          (MvPowerSeries.rename (fun x : InfinitePlace E × Unit × Unit ↦ x.1)
            ((W₁.jetSeriesPi (fun τ ↦ u τ * s₀ τ) F).map ιₚ))} := by
    rintro _ ⟨_, ⟨F, hF, rfl⟩, rfl⟩
    refine ⟨F, hF, ?_⟩
    change LevelPrimeJetImage.jetRescaleMap D (fun τ ↦ ιₚ (u τ)) (JetModuleCriterion.jetTrunc D _) = _
    rw [LevelPrimeJetImage.jetRescaleMap_jetTrunc]
    congr 1
    have h_res : W₁.jetSeriesPi (fun τ ↦ u τ * s₀ τ) F =
        MvPowerSeries.rescale (fun x : InfinitePlace E × Unit × Unit ↦ u x.1)
          (W₁.jetSeriesPi s₀ F) :=
      W₁.jetSeriesPi_mul_eq_rescale u s₀ F
    rw [h_res]
    ext β
    let e : InfinitePlace E ≃ InfinitePlace E × Unit × Unit :=
      { toFun := fun τ ↦ (τ, (), ())
        invFun := fun x ↦ x.1
        left_inv := fun _ ↦ rfl
        right_inv := fun x ↦ Prod.ext rfl (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)) }
    have h_eq : β = Finsupp.embDomain e.symm.toEmbedding (β.mapDomain e) := by
      rw [Finsupp.embDomain_eq_mapDomain, ← Finsupp.mapDomain_comp,
        show (⇑e.symm.toEmbedding ∘ ⇑e) = id from funext fun _ ↦ e.symm_apply_apply _,
        Finsupp.mapDomain_id]
    rw [MvPowerSeries.coeff_rescale]
    change (β.prod fun τ k ↦ ιₚ (u τ) ^ k) *
        MvPowerSeries.coeff β (MvPowerSeries.rename e.symm.toEmbedding ((W₁.jetSeriesPi s₀ F).map ιₚ)) =
      MvPowerSeries.coeff β (MvPowerSeries.rename e.symm.toEmbedding
        ((MvPowerSeries.rescale (fun x ↦ u x.1) (W₁.jetSeriesPi s₀ F)).map ιₚ))
    conv_lhs => rw [h_eq, MvPowerSeries.coeff_embDomain_rename]
    conv_rhs => rw [h_eq, MvPowerSeries.coeff_embDomain_rename]
    rw [MvPowerSeries.coeff_map, MvPowerSeries.coeff_map, MvPowerSeries.coeff_rescale, map_mul,
      map_finsuppProd]
    have h_prod : (β.prod fun τ k ↦ ιₚ (u τ) ^ k) =
        ((β.mapDomain e).prod fun x k ↦ ιₚ (u x.1 ^ k)) := by
      rw [Finsupp.prod_mapDomain_index (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [pow_add])]
      exact Finsupp.prod_congr fun τ _ ↦ (map_pow ιₚ (u τ) _).symm
    rw [← h_eq, h_prod]
  have h_in : R_u (JetModuleCriterion.jetTrunc D (MvPowerSeries.monomial α.1 (1 : ℂ_[p]))) ∈
      Submodule.span (valRingCp p)
        {w : JetModuleCriterion.JetSpace (InfinitePlace E) D ℂ_[p] |
          ∃ F ∈ S, w = JetModuleCriterion.jetTrunc D
            (MvPowerSeries.rename (fun x : InfinitePlace E × Unit × Unit ↦ x.1)
              ((W₁.jetSeriesPi (fun τ ↦ u τ * s₀ τ) F).map ιₚ))} :=
    Submodule.span_mono h_img_sub h_mapped
  let c_α : ℂ_[p] := α.1.prod fun τ k ↦ ιₚ (u τ) ^ k
  have hc_norm : ‖c_α‖ = 1 := by
    dsimp only [c_α, Finsupp.prod]
    rw [norm_prod]
    exact Finset.prod_eq_one fun τ _ ↦ by rw [norm_pow, hu τ, one_pow]
  have hc_ne : c_α ≠ 0 := norm_pos_iff.1 (hc_norm.symm ▸ zero_lt_one)
  let inv_u : valRingCp p :=
    ⟨c_α⁻¹, by change ‖c_α⁻¹‖ ≤ 1; rw [norm_inv, hc_norm, inv_one]⟩
  have h_cancel : inv_u •
      R_u (JetModuleCriterion.jetTrunc D (MvPowerSeries.monomial α.1 (1 : ℂ_[p]))) =
      JetModuleCriterion.jetTrunc D (MvPowerSeries.monomial α.1 (1 : ℂ_[p])) := by
    ext γ
    change c_α⁻¹ * ((γ.1.prod fun τ k ↦ ιₚ (u τ) ^ k) *
        MvPowerSeries.coeff γ.1 (MvPowerSeries.monomial α.1 (1 : ℂ_[p]))) =
      MvPowerSeries.coeff γ.1 (MvPowerSeries.monomial α.1 (1 : ℂ_[p]))
    rw [MvPowerSeries.coeff_monomial]
    split_ifs with hγα
    · rw [hγα, mul_one]
      exact inv_mul_cancel₀ hc_ne
    · simp
  rw [← h_cancel]
  exact Submodule.smul_mem _ inv_u h_in

/-- **General-`k` Pure-Row (Case A / Case B) 1-copy Field 3 reduction to prime-to-`p` surjectivity:**
for EVERY totally real number field `k`, EVERY stage `s`, EVERY primitive scalar `a`, EVERY
per-place scale `s_upper : P.Φ s → ℂ`, EVERY `p ∈ {p₀, p₁}`, and EVERY pure-row `β : 𝓞 P.F`
(either `∀ τ, ‖ιₚ (Φ τ β)‖ = 1` [Case B] or `∀ τ, ‖ιₚ (Φ τ (star β))‖ = 1` [Case A]), reduces
1-copy Field 3 monomial surjectivity at scale `Φ(β) * s_upper` directly to prime-to-`p` 1-copy
surjectivity on `I_q` (resp. `starIdeal I_q`) at scale `s_upper`. -/
theorem oneCopy_level_surj_of_primeToP_pureRow {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] (P : Parameters k) (s : ℕ)
    {p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    {a : ℂ} (s_upper : P.Φ s → ℂ)
    (ha_prim : ∃ z₀ : Unit × Unit → 𝔸f (P.E s),
      ‖ιₚ (a * ((stdSpace (P.E s) Unit).hom (stdSpace (P.E s) Unit)).vacElem (finVec z₀))‖ = 1)
    {β : 𝓞 P.F} {p₀ p₁ : ℕ} (hp₀ : p₀.Prime) (hp₁ : p₁.Prime) (hne : p₀ ≠ p₁)
    (hp_lvl : p = p₀ ∨ p = p₁)
    (hspl₀ : SplitsCompletely (P.E s) p₀) (hspl₁ : SplitsCompletely (P.E s) p₁)
    (hβ_norm : β * star β = ((p₀ * p₁ : ℕ) : 𝓞 P.F))
    (hβ_cop : Ideal.span ({β} : Set (𝓞 P.F)) ⊔ Ideal.span ({star β} : Set (𝓞 P.F)) = ⊤)
    (hpure : (∀ τ : P.Φ s, ‖ιₚ (Φ τ (algebraMap P.F (P.E s) (β : P.F)))‖ = 1) ∨
      (∀ τ : P.Φ s, ‖ιₚ (Φ τ (algebraMap P.F (P.E s) ((star β : 𝓞 P.F) : P.F)))‖ = 1))
    (𝔪 : Modulus (P.E s))
    (h𝔪 : 𝔪.ideal = Ideal.span ({algebraMap (𝓞 P.F) (𝓞 (P.E s)) β} : Set (𝓞 (P.E s))))
    (D : ℕ) (c_v : ℂ_[p]) (hc_v : ‖c_v‖ = 1)
    (h_primeToP_surj :
      let q : ℕ := if p = p₀ then p₁ else p₀
      let W₁ := (stdSpace (P.E s) Unit).hom (stdSpace (P.E s) Unit)
      ∀ (I : Ideal (𝓞 (P.E s))),
        I * starIdeal I = Ideal.span ({(q : 𝓞 (P.E s))} : Set (𝓞 (P.E s))) →
        ∀ α : JetModuleCriterion.JetIdx (P.Φ s) D,
          JetModuleCriterion.jetTrunc D (MvPowerSeries.monomial α.1 (1 : ℂ_[p])) ∈
            Submodule.span (valRingCp p)
              {w : JetModuleCriterion.JetSpace (P.Φ s) D ℂ_[p] |
                ∃ F : 𝒮 W₁,
                  (∀ z : Unit × Unit → 𝔸f (P.E s), ‖ιₚ (F (finVec z))‖ ≤ 1) ∧
                  IsThetaFunction (idealMulLattice (P.E s) (Unit × Unit) I) (entireTheta F) ∧
                  w = JetModuleCriterion.jetTrunc D
                    (MvPowerSeries.rename (fun x : P.Φ s × Unit × Unit ↦ x.1)
                      ((W₁.jetSeriesPi s_upper F).map ιₚ))})
    (α : JetModuleCriterion.JetIdx (P.Φ s) D) :
    let D_β : ℂ := ∏ τ : P.Φ s, Φ τ (algebraMap P.F (P.E s) (β : P.F))
    let W₁ := (stdSpace (P.E s) Unit).hom (stdSpace (P.E s) Unit)
    (c_v / ιₚ D_β) • JetModuleCriterion.jetTrunc D (MvPowerSeries.monomial α.1 (1 : ℂ_[p])) ∈
      Submodule.span (valRingCp p) (Set.range fun y₁ : Matrix Unit Unit 𝔪.ResidueRing ↦
        JetModuleCriterion.jetTrunc D
          (MvPowerSeries.rename (fun x : P.Φ s × Unit × Unit ↦ x.1)
            ((a • W₁.jetSeriesPi
                (fun τ ↦ Φ τ (algebraMap P.F (P.E s) (β : P.F)) * s_upper τ)
                (modDatum (stdSpace (P.E s) Unit) (stdSpace (P.E s) Unit) 𝔪
                  (Pi.single y₁ 1) Fock.vacVector)).map ιₚ))) := by
  classical
  intro D_β W₁
  let q : ℕ := if p = p₀ then p₁ else p₀
  let βE : 𝓞 (P.E s) := algebraMap (𝓞 P.F) (𝓞 (P.E s)) β
  let I_q : Ideal (𝓞 (P.E s)) := levelTameIdeal P s β q
  have hfac := mixedRow_level_factorization P s hp₀ hp₁ hne hp_lvl hspl₀ hspl₁ hβ_norm hβ_cop
  have hM_ne : p₀ * p₁ ≠ 0 := mul_ne_zero hp₀.ne_zero hp₁.ne_zero
  have hstar_βE : star βE = algebraMap (𝓞 P.F) (𝓞 (P.E s)) (star β) := algebraMap_star_F_E P s β
  have hβE_M : βE * star βE = ((p₀ * p₁ : ℕ) : 𝓞 (P.E s)) := by
    rw [hstar_βE, ← map_mul, hβ_norm, map_natCast]
  have hβE_ne0 : βE ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at hβE_M
    exact hM_ne (Nat.cast_eq_zero.1 hβE_M.symm)
  have : NeZero βE := ⟨hβE_ne0⟩
  have hβE_cop : IsCoprime βE (star βE) := by
    have h1 : IsCoprime β (star β) := by
      rw [← Ideal.isCoprime_span_singleton_iff, Ideal.isCoprime_iff_sup_eq]; exact hβ_cop
    rw [hstar_βE]; exact h1.map (algebraMap (𝓞 P.F) (𝓞 (P.E s)))
  have hβE_ne_star : βE ≠ star βE := by
    intro heq
    have htop : Ideal.span ({βE} : Set (𝓞 (P.E s))) = ⊤ := by
      have h1 : Ideal.span ({βE} : Set (𝓞 (P.E s))) ⊔ Ideal.span ({star βE} : Set (𝓞 (P.E s))) = ⊤ :=
        Ideal.isCoprime_iff_sup_eq.1 ((Ideal.isCoprime_span_singleton_iff βE (star βE)).2 hβE_cop)
      rwa [← heq, sup_idem] at h1
    have hunit : IsUnit βE := Ideal.span_singleton_eq_top.1 htop
    have hunit_M : IsUnit ((p₀ * p₁ : ℕ) : 𝓞 (P.E s)) := by
      rw [← hβE_M]; exact hunit.mul (heq ▸ hunit)
    have h_abs := Ideal.absNorm_span_singleton ((p₀ * p₁ : ℕ) : 𝓞 (P.E s))
    have h_topM : Ideal.span ({((p₀ * p₁ : ℕ) : 𝓞 (P.E s))} : Set (𝓞 (P.E s))) = ⊤ :=
      Ideal.span_singleton_eq_top.2 hunit_M
    rw [h_topM, Ideal.absNorm_top, Algebra.norm_natCast, RingOfIntegers.rank] at h_abs
    have hgt : 1 < (p₀ * p₁) ^ Module.finrank ℚ (P.E s) :=
      one_lt_pow₀ (by nlinarith [hp₀.two_le, hp₁.two_le]) Module.finrank_pos.ne'
    have h_nat : (p₀ * p₁) ^ Module.finrank ℚ (P.E s) = 1 := by
      have h1 : (((p₀ * p₁ : ℕ) : ℤ) ^ Module.finrank ℚ (P.E s)).natAbs = 1 := by
        simpa [Nat.cast_mul] using h_abs.symm
      rw [Int.natAbs_pow, Int.natAbs_natCast] at h1
      exact h1
    omega
  have hβE_mem_Iq : βE ∈ I_q := Ideal.subset_span (Set.mem_insert _ _)
  have hIq_ne : I_q ≠ ⊥ := fun hbot ↦ hβE_ne0 (Ideal.mem_bot.1 (hbot ▸ hβE_mem_Iq))
  have hIq_star : I_q * starIdeal I_q = Ideal.span ({(q : 𝓞 (P.E s))} : Set (𝓞 (P.E s))) :=
    hfac.2.2.2.2.1
  have hp_not_dvd_Iq : ¬ p ∣ Ideal.absNorm I_q := hfac.2.2.2.2.2.2.1
  let T_ren : JetModuleCriterion.JetSpace (P.Φ s × Unit × Unit) D ℂ_[p] →ₗ[valRingCp p]
      JetModuleCriterion.JetSpace (P.Φ s) D ℂ_[p] :=
    (renameUnitJetMapCM (E := P.E s) (p := p) D).restrictScalars (valRingCp p)
  rcases hpure with hβ_unit | hstar_unit
  · -- **Pure Case B (`∀ τ, ‖ιₚ (Φ τ β)‖ = 1`):**
    have hDβ_unit : ‖ιₚ D_β‖ = 1 := by
      simp only [D_β, map_prod, norm_prod]
      exact Finset.prod_eq_one fun τ _ ↦ hβ_unit τ
    have hc_ratio_le : ‖c_v / ιₚ D_β‖ ≤ 1 := by rw [norm_div, hc_v, hDβ_unit, div_one]
    have h_m_le_Iq : 𝔪.ideal ≤ I_q := by rw [h𝔪, Ideal.span_singleton_le_iff_mem]; exact hβE_mem_Iq
    obtain ⟨𝔪', h𝔪'_eq⟩ : ∃ 𝔪' : Modulus (P.E s), 𝔪'.ideal = I_q :=
      ⟨{ ideal := I_q
         ne_bot := hIq_ne
         not_le_star := fun w hw hw_st ↦
           𝔪.not_le_star w (h_m_le_Iq.trans hw) (h_m_le_Iq.trans hw_st) }, rfl⟩
    have h_le : 𝔪.ideal ≤ 𝔪'.ideal := h𝔪'_eq.symm ▸ h_m_le_Iq
    have hp_m' : ¬ p ∣ Fintype.card 𝔪'.ResidueRing := by
      have hcard : Fintype.card 𝔪'.ResidueRing = Ideal.absNorm I_q := by
        rw [← Nat.card_eq_fintype_card, ← h𝔪'_eq, Ideal.absNorm_apply, Submodule.cardQuot_apply]
      rwa [hcard]
    have h_base := h_primeToP_surj I_q hIq_star α
    have h_base' : JetModuleCriterion.jetTrunc D (MvPowerSeries.monomial α.1 (1 : ℂ_[p])) ∈
        Submodule.span (valRingCp p)
          {w : JetModuleCriterion.JetSpace (InfinitePlace (P.E s)) D ℂ_[p] |
            ∃ F ∈ {F : 𝒮 W₁ | (∀ z : Unit × Unit → 𝔸f (P.E s), ‖ιₚ (F (finVec z))‖ ≤ 1) ∧
                IsThetaFunction (idealMulLattice (P.E s) (Unit × Unit) 𝔪'.ideal) (entireTheta F)},
              w = JetModuleCriterion.jetTrunc D
                (MvPowerSeries.rename (fun x : InfinitePlace (P.E s) × Unit × Unit ↦ x.1)
                  ((W₁.jetSeriesPi s_upper F).map ιₚ))} := by
      refine Submodule.span_mono ?_ h_base
      rintro _ ⟨F, hF_int, hF_per, rfl⟩
      exact ⟨F, ⟨hF_int, h𝔪'_eq.symm ▸ hF_per⟩, rfl⟩
    have h_rescaled := jetTrunc_monomial_mem_span_unit_rescale_pi D s_upper
      (fun τ ↦ Φ τ (algebraMap P.F (P.E s) (β : P.F))) hβ_unit
      {F : 𝒮 W₁ | (∀ z : Unit × Unit → 𝔸f (P.E s), ‖ιₚ (F (finVec z))‖ ≤ 1) ∧
        IsThetaFunction (idealMulLattice (P.E s) (Unit × Unit) 𝔪'.ideal) (entireTheta F)}
      α h_base'
    have h_in_Lspan : JetModuleCriterion.jetTrunc D (MvPowerSeries.monomial α.1 (1 : ℂ_[p])) ∈
        Submodule.span (valRingCp p) (Set.range fun y₁ : Matrix Unit Unit 𝔪.ResidueRing ↦
          JetModuleCriterion.jetTrunc D
            (MvPowerSeries.rename (fun x : P.Φ s × Unit × Unit ↦ x.1)
              ((a • W₁.jetSeriesPi
                  (fun τ ↦ Φ τ (algebraMap P.F (P.E s) (β : P.F)) * s_upper τ)
                  (modDatum (stdSpace (P.E s) Unit) (stdSpace (P.E s) Unit) 𝔪
                    (Pi.single y₁ 1) Fock.vacVector)).map ιₚ))) := by
      refine Submodule.span_le.2 ?_ h_rescaled
      rintro _ ⟨F, ⟨hF_int, hF_per⟩, rfl⟩
      have h_mem_m' := Space.jetTrunc_mem_span_modDatum_of_isThetaFunction_ideal (n := Unit)
        (n' := Unit) 𝔪' hp_m' ha_prim hF_int hF_per D
        (fun τ ↦ Φ τ (algebraMap P.F (P.E s) (β : P.F)) * s_upper τ)
      have h_mem_m := span_jetTrunc_modDatum_le_of_ideal_le (stdSpace (P.E s) Unit)
        (stdSpace (P.E s) Unit) h_le D a
        (fun τ ↦ Φ τ (algebraMap P.F (P.E s) (β : P.F)) * s_upper τ) h_mem_m'
      have h_ren := Submodule.apply_mem_span_image_of_mem_span T_ren h_mem_m
      rw [show T_ren (JetModuleCriterion.jetTrunc D _) = _ from renameUnitJetMapCM_jetTrunc D _] at h_ren
      refine Submodule.span_mono ?_ h_ren
      rintro _ ⟨_, ⟨y₁, rfl⟩, rfl⟩
      exact ⟨y₁, (renameUnitJetMapCM_jetTrunc D _).symm⟩
    exact Submodule.smul_mem _ (⟨c_v / ιₚ D_β, hc_ratio_le⟩ : valRingCp p) h_in_Lspan
  · -- **Pure Case A (`∀ τ, ‖ιₚ (Φ τ (star β))‖ = 1`):**
    have h_star_Iq : starIdeal I_q * starIdeal (starIdeal I_q) =
        Ideal.span ({(q : 𝓞 (P.E s))} : Set (𝓞 (P.E s))) := by
      rw [starIdeal_starIdeal, mul_comm, hIq_star]
    have h_base := h_primeToP_surj (starIdeal I_q) h_star_Iq α
    have h_base' : JetModuleCriterion.jetTrunc D (MvPowerSeries.monomial α.1 (1 : ℂ_[p])) ∈
        Submodule.span (valRingCp p)
          {w : JetModuleCriterion.JetSpace (InfinitePlace (P.E s)) D ℂ_[p] |
            ∃ F ∈ {F : 𝒮 W₁ | (∀ z : Unit × Unit → 𝔸f (P.E s), ‖ιₚ (F (finVec z))‖ ≤ 1) ∧
                IsThetaFunction (idealMulLattice (P.E s) (Unit × Unit) (starIdeal I_q)) (entireTheta F)},
              w = JetModuleCriterion.jetTrunc D
                (MvPowerSeries.rename (fun x : InfinitePlace (P.E s) × Unit × Unit ↦ x.1)
                  ((W₁.jetSeriesPi s_upper F).map ιₚ))} := by
      refine Submodule.span_mono ?_ h_base
      rintro _ ⟨F, hF_int, hF_per, rfl⟩
      exact ⟨F, ⟨hF_int, hF_per⟩, rfl⟩
    have h_rescaled := jetTrunc_monomial_mem_span_unit_rescale_pi D s_upper
      (fun τ ↦ Φ τ (algebraMap P.F (P.E s) ((star β : 𝓞 P.F) : P.F))) hstar_unit
      {F : 𝒮 W₁ | (∀ z : Unit × Unit → 𝔸f (P.E s), ‖ιₚ (F (finVec z))‖ ≤ 1) ∧
        IsThetaFunction (idealMulLattice (P.E s) (Unit × Unit) (starIdeal I_q)) (entireTheta F)}
      α h_base'
    refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy ↦ by
      rw [smul_add]; exact add_mem hx hy) (fun r x _ hx ↦ by
      rw [smul_comm]; exact Submodule.smul_mem _ r hx) h_rescaled
    rintro _ ⟨F, ⟨hF_int, hF_per⟩, rfl⟩
    have h_scale_star :
        (fun τ : P.Φ s ↦ Φ τ (algebraMap P.F (P.E s) ((star β : 𝓞 P.F) : P.F)) * s_upper τ) =
        fun τ : P.Φ s ↦ Φ τ (star (βE : P.E s)) * s_upper τ := by
      funext τ
      have h1 : (star (βE : P.E s) : P.E s) = algebraMap P.F (P.E s) ((star β : 𝓞 P.F) : P.F) := by
        rw [← New.coe_star_ringOfIntegers, hstar_βE]; rfl
      rw [h1]
    rw [h_scale_star]
    have h_bridge := Space.smul_jetTrunc_mem_span_modDatum_of_isThetaFunction_starIdeal
      (n := Unit) (n' := Unit) hβE_ne_star hβE_cop hM_ne hβE_M h𝔪 hIq_ne hβE_mem_Iq hp_not_dvd_Iq
      D a s_upper hc_v.le
      (by simpa only [Fintype.card_unique, mul_one, pow_one] using ha_prim)
      hF_int hF_per
    have h_ren := Submodule.apply_mem_span_image_of_mem_span T_ren h_bridge
    have h_lhs_ren :
        T_ren ((c_v / ιₚ (∏ τ : P.Φ s, Φ τ (βE : P.E s))) ^ (Fintype.card Unit * Fintype.card Unit) •
            JetModuleCriterion.jetTrunc D
              ((W₁.jetSeriesPi (fun τ ↦ Φ τ (star (βE : P.E s)) * s_upper τ) F).map ιₚ)) =
          (c_v / ιₚ D_β) • JetModuleCriterion.jetTrunc D
            (MvPowerSeries.rename (fun x : P.Φ s × Unit × Unit ↦ x.1)
              ((W₁.jetSeriesPi (fun τ ↦ Φ τ (star (βE : P.E s)) * s_upper τ) F).map ιₚ)) := by
      have h_pow : (Fintype.card Unit * Fintype.card Unit) = 1 := by simp
      rw [h_pow, pow_one]
      change renameUnitJetMapCM D ((c_v / ιₚ D_β) • _) = _
      rw [map_smul, renameUnitJetMapCM_jetTrunc]
    rw [h_lhs_ren] at h_ren
    refine Submodule.span_mono ?_ h_ren
    rintro _ ⟨_, ⟨y₁, rfl⟩, rfl⟩
    refine ⟨y₁, ?_⟩
    have h_pow : (Fintype.card Unit * Fintype.card Unit) = 1 := by simp
    have h_coe : (βE : P.E s) = algebraMap P.F (P.E s) (β : P.F) := rfl
    change JetModuleCriterion.jetTrunc D _ = renameUnitJetMapCM D (JetModuleCriterion.jetTrunc D _)
    rw [h_pow, pow_one, h_coe]
    exact (renameUnitJetMapCM_jetTrunc D _).symm

private lemma thetaShift_pow_eq_cm {V : Type} [FinComplexSpace V] {L : Submodule ℤ V}
    (B : ThetaTori.LatticeForm L) (a : V) (f : V → ℂ) (m : ℕ) :
    (m • B).thetaShift a (f ^ m) = (B.thetaShift a f) ^ m := by
  ext z
  simp only [RealComplexForm.thetaShift_apply, Pi.pow_apply, mul_pow, ← Complex.exp_nat_mul]
  congr 2
  have h1 : (m • B) a z = (m : ℂ) * B a z := by
    change ((m : ℕ) • B a) z = _; rw [_root_.smul_apply, nsmul_eq_mul]
  have h2 : (m • B) a a = (m : ℂ) * B a a := by
    change ((m : ℕ) • B a) a = _; rw [_root_.smul_apply, nsmul_eq_mul]
  rw [h1, h2]
  ring

private lemma isLineTaylor_zero {σ : Type*} [Fintype σ] :
    New.IsLineTaylor (0 : (σ → ℂ) → ℂ) (0 : MvPowerSeries σ ℂ) := fun _ ↦ by
  change taylorAtZero (fun _ : ℂ ↦ (0 : ℂ)) = (0 : MvPowerSeries σ ℂ).subst _
  rw [← map_zero MvPowerSeries.C, MvPowerSeries.subst_C, taylorAtZero_const]
  rfl

private lemma isLineTaylor_add {σ : Type*} [Fintype σ] {f g : (σ → ℂ) → ℂ}
    {F G : MvPowerSeries σ ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hF : New.IsLineTaylor f F) (hG : New.IsLineTaylor g G) :
    New.IsLineTaylor (f + g) (F + G) := fun v ↦ by
  have h1 : Differentiable ℂ (fun t : ℂ ↦ f (t • v)) := hf.comp (by fun_prop)
  have h2 : Differentiable ℂ (fun t : ℂ ↦ g (t • v)) := hg.comp (by fun_prop)
  change taylorAtZero (fun t : ℂ ↦ f (t • v) + g (t • v)) = _
  rw [taylorAtZero_add (h1.analyticAt 0) (h2.analyticAt 0), hF v, hG v,
    MvPowerSeries.subst_add (MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ ↦ by simp [PowerSeries.X])]

private lemma isLineTaylor_smul {σ : Type*} [Fintype σ] (c : ℂ) {f : (σ → ℂ) → ℂ}
    {F : MvPowerSeries σ ℂ} (hf : Differentiable ℂ f) (hF : New.IsLineTaylor f F) :
    New.IsLineTaylor (c • f) (c • F) := fun v ↦ by
  have h1 : Differentiable ℂ (fun t : ℂ ↦ f (t • v)) := hf.comp (by fun_prop)
  change taylorAtZero (fun t : ℂ ↦ c * f (t • v)) = _
  rw [taylorAtZero_mul ((differentiable_const c).analyticAt 0) (h1.analyticAt 0),
    taylorAtZero_const, hF v, MvPowerSeries.smul_eq_C_mul,
    MvPowerSeries.subst_mul (MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ ↦ by simp [PowerSeries.X]),
    MvPowerSeries.subst_C]
  rfl

private lemma isLineTaylor_pow {σ : Type*} [Fintype σ] {f : (σ → ℂ) → ℂ}
    {F : MvPowerSeries σ ℂ} (hf : Differentiable ℂ f) (hF : New.IsLineTaylor f F) (m : ℕ) :
    New.IsLineTaylor (f ^ m) (F ^ m) := fun v ↦ by
  have h1 : Differentiable ℂ (fun t : ℂ ↦ f (t • v)) := hf.comp (by fun_prop)
  have h_eq : (fun t : ℂ ↦ (f ^ m) (t • v)) = fun t : ℂ ↦ ∏ _ : Fin m, f (t • v) := by
    ext t; simp
  rw [h_eq, New.taylorAtZero_finsetProd Finset.univ _ (fun _ _ ↦ h1),
    MvPowerSeries.subst_pow (MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ ↦ by simp [PowerSeries.X])]
  simp [hF v]

/-- **Automatic degree-`< p` multivariate Taylor integrality in EVERY prime-to-`p` degree `d_deg`
for EVERY CM field `E` and EVERY per-place scale `s_τ : InfinitePlace E → ℂ`:**
combines Section 1's unconditional `hasGoodReduction_nsmul_cmRealIdealLattice` with
`HasGoodReduction.mem_of_mem_normBall` on `Θ_q ^ d_deg`. -/
theorem exists_taylor_int_of_thetaNorm_le_one_cm {E : Type} [Field E] [CMType E] [WeilData E]
    {p q d_deg : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    (hsplit_p : SplitsCompletely E p) (hp2 : p ≠ 2)
    (hq_pos : 0 < q) (hd_pos : 0 < d_deg) (hp_d : ¬ p ∣ d_deg)
    {I : Ideal (𝓞 E)} (hIq_mul : I * starIdeal I = Ideal.span {(q : 𝓞 E)})
    (s_τ : InfinitePlace E → ℂ)
    {Θ_q : (InfinitePlace E × Unit → ℂ) → ℂ}
    (hΘ_q_mem : Θ_q ∈ (cmScaledFockForm E q (cmRealIdealLattice E I)).thetaSpace
      (cmScaledFockMultiplier E q))
    (hΘ_q_norm : (cmScaledFockForm E q (cmRealIdealLattice E I)).thetaNorm
      (padicPlaceValuation p) Θ_q = 1)
    (hΘ_q_taylor : ∀ (m : ℕ), 0 < m → ¬ p ∣ m → ∀ t : InfinitePlace E × Unit → ℂ,
      (m : ℤ) • t ∈ cmRealIdealLattice E I →
      ∃ T : MvPowerSeries (InfinitePlace E) ℂ,
        New.IsLineTaylor (fun z : InfinitePlace E → ℂ ↦
          (cmScaledFockForm E q (cmRealIdealLattice E I)).thetaShift t Θ_q
            (fun x ↦ s_τ x.1 * z x.1)) T ∧
        ∀ α : InfinitePlace E →₀ ℕ, α.degree < p → ‖ιₚ (MvPowerSeries.coeff α T)‖ ≤ 1)
    {g : (InfinitePlace E × Unit → ℂ) → ℂ}
    (hg_mem : g ∈ (d_deg • cmScaledFockForm E q (cmRealIdealLattice E I)).thetaSpace
      (cmScaledFockMultiplier E q ^ d_deg))
    (hg_norm : (d_deg • cmScaledFockForm E q (cmRealIdealLattice E I)).thetaNorm
      (padicPlaceValuation p) g ≤ 1) :
    ∃ T : MvPowerSeries (InfinitePlace E) ℂ,
      New.IsLineTaylor (fun z : InfinitePlace E → ℂ ↦ g (fun x ↦ s_τ x.1 * z x.1)) T ∧
      ∀ α : InfinitePlace E →₀ ℕ, α.degree < p → ‖ιₚ (MvPowerSeries.coeff α T)‖ ≤ 1 := by
  let L_q : Submodule ℤ (InfinitePlace E × Unit → ℂ) := cmRealIdealLattice E I
  let B_q : ThetaTori.LatticeForm L_q := cmScaledFockForm E q L_q
  let χ_q : (InfinitePlace E × Unit → ℂ) → ℂ := cmScaledFockMultiplier E q
  have hq_mem_Iq : (q : 𝓞 E) ∈ I :=
    (Ideal.mul_le_left (I := I) (J := starIdeal I)) (hIq_mul ▸ Ideal.subset_span rfl)
  have : IsFullRankLattice L_q := isFullRankLattice_cmRealIdealLattice hq_pos.ne' hq_mem_Iq
  have h_one_L : ((1 : ℕ) : ℤ) • cmRealIdealLattice E I = cmRealIdealLattice E I := by
    ext x; simp
  have h_Gd : ThetaTori.HasGoodReduction (d_deg • B_q) (χ_q ^ d_deg) (padicPlaceValuation p) 2 := by
    have h := hasGoodReduction_nsmul_cmRealIdealLattice (E := E) hsplit_p hq_pos one_ne_zero
      (by simp [hp.out.ne_one]) hd_pos.ne' hp_d one_lt_two
      (fun h2 ↦ hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 h2)) hIq_mul
    rw [h_one_L] at h
    exact h
  have hΘd_mem : Θ_q ^ d_deg ∈ (d_deg • B_q).thetaSpace (χ_q ^ d_deg) :=
    New.thetaSpace.pow hΘ_q_mem d_deg
  have hΘd_norm : (d_deg • B_q).thetaNorm (padicPlaceValuation p) (Θ_q ^ d_deg) = 1 := by
    rw [ThetaTori.thetaNorm_pow, hΘ_q_norm, one_pow]
  let M_gen : Submodule (padicPlaceValuation p).valuationSubring ((InfinitePlace E × Unit → ℂ) → ℂ) :=
    Submodule.span (padicPlaceValuation p).valuationSubring
      (Set.range fun a : (d_deg • B_q).dualLattice ↦ (d_deg • B_q).thetaShift a.1 (Θ_q ^ d_deg))
  have hg_in : g ∈ M_gen := by
    refine h_Gd.mem_of_mem_normBall hΘd_mem le_rfl h_Gd.isAppellHumbert hΘd_mem hg_mem
      (fun a ha ↦ Submodule.subset_span ⟨⟨a, ha⟩, rfl⟩) ?_
    rw [h_Gd.mem_normBall, hΘd_norm]
    exact ⟨hg_mem, hg_norm⟩
  have h_herm_q := isHermitianAction_cmScaledFockForm hq_pos hIq_mul
  have h_lin_diff : Differentiable ℂ (fun z : InfinitePlace E → ℂ ↦
      fun x : InfinitePlace E × Unit ↦ s_τ x.1 * z x.1) :=
    differentiable_pi.2 fun x ↦ (differentiable_apply x.1).const_mul _
  have h_span_taylor : ∀ y ∈ M_gen,
      Differentiable ℂ y ∧
      ∃ T : MvPowerSeries (InfinitePlace E) ℂ,
        New.IsLineTaylor (fun z : InfinitePlace E → ℂ ↦ y (fun x ↦ s_τ x.1 * z x.1)) T ∧
        ∀ α : InfinitePlace E →₀ ℕ, α.degree < p → ‖ιₚ (MvPowerSeries.coeff α T)‖ ≤ 1 := by
    intro y hy
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨a, rfl⟩
      have ha_mem : (d_deg : ℤ) • a.1 ∈ L_q := by
        have h1 : d_deg • a.1 ∈ B_q.dualLattice := ThetaTori.mem_dualLattice_nsmul.mp a.2
        rw [dualLattice_cmScaledFockForm_eq_self hq_pos hIq_mul] at h1
        simpa using h1
      obtain ⟨Ta, hTa, hTa_int⟩ := hΘ_q_taylor d_deg hd_pos hp_d a.1 ha_mem
      have h_sh_diff : Differentiable ℂ ((d_deg • B_q).thetaShift a.1 (Θ_q ^ d_deg)) :=
        (h_Gd.isAppellHumbert.thetaShift_mem_of_mem_dualLattice a.2 hΘd_mem).1
      have h_sh1_diff : Differentiable ℂ (fun z : InfinitePlace E → ℂ ↦
          B_q.thetaShift a.1 Θ_q (fun x ↦ s_τ x.1 * z x.1)) :=
        (h_herm_q.isAppellHumbert.thetaShift_mem hΘ_q_mem a.1).1.comp h_lin_diff
      refine ⟨h_sh_diff, Ta ^ d_deg, ?_, ?_⟩
      · have h_fun : (fun z : InfinitePlace E → ℂ ↦
            (d_deg • B_q).thetaShift a.1 (Θ_q ^ d_deg) (fun x ↦ s_τ x.1 * z x.1)) =
            (fun z : InfinitePlace E → ℂ ↦ B_q.thetaShift a.1 Θ_q (fun x ↦ s_τ x.1 * z x.1)) ^ d_deg := by
          ext z; rw [thetaShift_pow_eq_cm]; rfl
        rw [h_fun]
        exact isLineTaylor_pow h_sh1_diff hTa d_deg
      · intro α hα
        rw [← MvPowerSeries.coeff_map, map_pow]
        exact New.Parameters.norm_coeff_pow_le_one_of_lt
          (fun β hβ ↦ by rw [MvPowerSeries.coeff_map]; exact hTa_int β hβ) d_deg α hα
    · refine ⟨differentiable_const 0, 0, isLineTaylor_zero, fun _ _ ↦ by simp⟩
    · intro x₁ x₂ _ _ ⟨hx₁_d, T₁, hT₁, hT₁_int⟩ ⟨hx₂_d, T₂, hT₂, hT₂_int⟩
      refine ⟨hx₁_d.add hx₂_d, T₁ + T₂,
        isLineTaylor_add (hx₁_d.comp h_lin_diff) (hx₂_d.comp h_lin_diff) hT₁ hT₂, fun α hα ↦ ?_⟩
      rw [map_add, map_add]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hT₁_int α hα) (hT₂_int α hα))
    · intro r x _ ⟨hx_d, Tx, hTx, hTx_int⟩
      refine ⟨hx_d.const_mul (r : ℂ), (r : ℂ) • Tx,
        isLineTaylor_smul (r : ℂ) (hx_d.comp h_lin_diff) hTx, fun α hα ↦ ?_⟩
      rw [map_smul, smul_eq_mul, map_mul, norm_mul]
      have hr_le : ‖ιₚ (r : ℂ)‖ ≤ 1 := (padicPlaceValuation_valRing_mem (p := p) r.1).1 r.2
      exact (mul_le_mul_of_nonneg_left (hTx_int α hα) (norm_nonneg _)).trans (by simpa using hr_le)
  exact (h_span_taylor g hg_in).2

end AnalyticGeneralLevelSurj

/-! ## Section 5: Shared-Model Reductions for General-`k` Field 3 (Vacuum-Component Weight Basis, Zero-Isogeny Pure Case B, `MarkedSectionPoints` Comparison, & `GlobalCMModelToTheta` Wiring) -/

section SharedModelFieldThreeReductions

open CategoryTheory CategoryTheory.Limits CartesianMonoidalCategory AlgebraicGeometry
  NumberField RingOfIntegers Ideal Space Complex ComplexConjugate Module
  LevelPrimeJetImage JetModuleCriterion IntegralSectionJets MarkedFrame
  ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel Variety
open IsLocalRing (ResidueField residue)
open scoped MonoidalCategory

local instance embValRingCoeffAlgebra' {p : ℕ} [Fact p.Prime] [PadicPlace p] :
    Algebra (embValRing (p := p)) ℂ_[p] :=
  (ιₚ.comp (embValRing (p := p)).subtype).toAlgebra

/-- **Uniform rational approximation of `tameVacuumShift 𝔪 b` across the ENTIRE `levelIndicatorSpan 𝔪`:**
for EVERY CM field `E`, EVERY principal modulus `𝔪.ideal = Ideal.span {βE}`, and EVERY
`b : Unit × Unit → 𝔪.ResidueRing`, there exists a rational vector `γ : Unit × Unit → E` such that:
1. `(star βE : E) • γ ∈ idealLattice E (Unit × Unit)` (so `TameCubicalPullback.exists_pullback_shift`
   applies directly to `-γ`), and
2. for EVERY `φ ∈ levelIndicatorSpan 𝔪` and EVERY scalar `a : ℂ`,
   `ratShift (-γ) (entireTheta (a • φ)) = entireTheta (a • W₁.finHeisenbergOp (tameVacuumShift 𝔪 b) φ)`. -/
theorem exists_levelSpan_approx_tameVacuumShift {E : Type} [Field E] [CMType E] [WeilData E]
    (𝔪 : Modulus E) (βE : 𝓞 E) (h𝔪 : 𝔪.ideal = Ideal.span ({βE} : Set (𝓞 E)))
    (b : Unit × Unit → 𝔪.ResidueRing) :
    let W₁ := rankOneModel (E := E)
    ∃ γ : Unit × Unit → E,
      ((star βE : 𝓞 E) : E) • γ ∈ idealLattice E (Unit × Unit) ∧
      ∀ (a : ℂ) (φ : levelIndicatorSpan 𝔪),
        ratShift (-γ) (entireTheta (a • (φ : 𝒮 W₁))) =
          entireTheta (a • W₁.finHeisenbergOp (tameVacuumShift 𝔪 b) (φ : 𝒮 W₁)) := by
  classical
  intro W₁
  have h_ind_fin (t : Matrix Unit Unit 𝔪.ResidueRing) : levelIndicator 𝔪 t ∈ W₁.finitePart := by
    dsimp only [levelIndicator]
    rw [modDatum_vacVector]
    exact schrodingerOp_mem_finitePart 𝔪.places _ vacElem_mem_finitePart
  have h_open : IsOpen {y : Unit × Unit → 𝔸f E |
      y - tameVacuumShift 𝔪 b ∈ stdLattice E (Unit × Unit) ∧
      ∀ t : Matrix Unit Unit 𝔪.ResidueRing,
        W₁.ϱ (finVec y) (levelIndicator 𝔪 t) =
          W₁.ϱ (finVec (tameVacuumShift 𝔪 b)) (levelIndicator 𝔪 t)} := by
    have h1 : IsOpen {y : Unit × Unit → 𝔸f E |
        y - tameVacuumShift 𝔪 b ∈ stdLattice E (Unit × Unit)} :=
      stdLattice.isOpen_stdLattice.preimage (continuous_sub_right (tameVacuumShift 𝔪 b))
    have h2 : IsOpen (⋂ t : Matrix Unit Unit 𝔪.ResidueRing,
        {y : Unit × Unit → 𝔸f E |
          W₁.ϱ (finVec y) (levelIndicator 𝔪 t) =
            W₁.ϱ (finVec (tameVacuumShift 𝔪 b)) (levelIndicator 𝔪 t)}) :=
      isOpen_iInter_of_finite fun t ↦ (isLocallyConstant_rho_finVec (h_ind_fin t)).isOpen_fiber _
    convert h1.inter h2 using 1
    ext y
    simp
  obtain ⟨γ, hγ_diff, hγ_ind⟩ :=
    denseRange_finiteImage.exists_mem_open h_open ⟨tameVacuumShift 𝔪 b, by simp⟩
  have hγ_cleared : ((star βE : 𝓞 E) : E) • γ ∈ idealLattice E (Unit × Unit) := by
    let aE := algebraMap E (𝔸f E) (βE : E)
    have hβ : (⟨aE, coe_mem_Ô βE⟩ : Ô E) ∈
        Ideal.map (algebraMap (𝓞 E) (Ô E)) 𝔪.ideal := by
      rw [h𝔪, Ideal.map_span, Set.image_singleton]
      exact Ideal.subset_span (Set.mem_singleton _)
    have hquot := (𝔪.reduction_eq_zero_iff_generator_inv_mul_mem _).mp (𝔪.reduction_eq_zero_iff.mpr hβ)
    have hw : star aE • tameVacuumShift 𝔪 b ∈ stdLattice E (Unit × Unit) := by
      intro i
      let u := (𝔪.reduction_surjective (b i)).choose
      have hi := star_mem_Ô (mul_mem (mul_mem (idem_mem_Ô 𝔪.places) hquot) u.2)
      change star aE * star (idem 𝔪.places * (𝔪.generator⁻¹.val * u.val)) ∈ Ô E
      convert hi using 1
      simp only [star_mul']
      ring
    have hsum := add_mem (stdLattice.smul_mem_stdLattice (star_mem_Ô (coe_mem_Ô βE)) hγ_diff) hw
    rw [mem_idealLattice, map_smul, ← algebraMap_smul (𝔸f E)]
    have hst : algebraMap E (𝔸f E) ((star βE : 𝓞 E) : E) = star aE := by
      rw [New.coe_star_ringOfIntegers]
      exact (star_algebraMap_finAdele (βE : E)).symm
    rw [hst]
    simpa only [aE, smul_sub, sub_add_cancel] using hsum
  have h_rho_eq (φ : levelIndicatorSpan 𝔪) :
      W₁.ϱ (finVec (finiteImage γ)) (φ : 𝒮 W₁) =
        W₁.finHeisenbergOp (tameVacuumShift 𝔪 b) (φ : 𝒮 W₁) := by
    have h_iso : star (tameVacuumShift 𝔪 b) ⬝ᵥ tameVacuumShift 𝔪 b = 0 :=
      star_tameVacuumShift_dotProduct_eq_zero 𝔪 b b
    rw [W₁.finHeisenbergOp_eq_rho_of_dotProduct_self_eq_zero h_iso]
    let L₁ : levelIndicatorSpan 𝔪 →ₗ[ℂ] 𝒮 W₁ :=
      (W₁.ϱ (finVec (finiteImage γ))).toLinearMap.comp (levelIndicatorSpan 𝔪).subtype
    let L₂ : levelIndicatorSpan 𝔪 →ₗ[ℂ] 𝒮 W₁ :=
      (W₁.ϱ (finVec (tameVacuumShift 𝔪 b))).toLinearMap.comp (levelIndicatorSpan 𝔪).subtype
    have hL : L₁ = L₂ := (levelIndicatorBasis 𝔪).ext fun t ↦ by
      change W₁.ϱ (finVec (finiteImage γ)) ((levelIndicatorBasis 𝔪 t : levelIndicatorSpan 𝔪) : 𝒮 W₁) =
        W₁.ϱ (finVec (tameVacuumShift 𝔪 b)) ((levelIndicatorBasis 𝔪 t : levelIndicatorSpan 𝔪) : 𝒮 W₁)
      rw [levelIndicatorBasis_apply]
      exact hγ_ind t
    exact congrArg (fun f : levelIndicatorSpan 𝔪 →ₗ[ℂ] 𝒮 W₁ ↦ f φ) hL
  refine ⟨γ, hγ_cleared, fun a φ ↦ ?_⟩
  rw [← h_rho_eq φ]
  have hsmul : a • W₁.ϱ (finVec (finiteImage γ)) (φ : 𝒮 W₁) =
      W₁.ϱ (finVec (finiteImage γ)) (a • (φ : 𝒮 W₁)) := (map_smul _ _ _).symm
  rw [hsmul, W₁.entireTheta_rho]

/-- **Construct ALL `|P_wild × C_tame × B_dual|` integral weight sections from ONLY the `|B_dual|`
dual-wild components of the single vacuum section (`TameCubicalPullback.exists_pullback_shift`):**
eliminates `w` and `hweight` for EVERY `(x_P, x_C) ∈ P_wild × C_tame` (reducing the entire weight
basis in Pure Case A to ONE single integral vacuum section!), and simultaneously constructs the
semilinear generic realization `generic : K_line.H0 O →ₛₗ levelIndicatorSpan 𝔪` whenever
`thetaEval C_tc` lands in `entireTheta (a • levelIndicatorSpan 𝔪) ∘ cmActionFock βE`. -/
theorem exists_integral_weightSections_of_dualWildComponents {E : Type} [Field E] [CMType E]
    [WeilData E] {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (𝔪 : Modulus E) (βE : 𝓞 E) (hne : βE ≠ 0) (h𝔪 : 𝔪.ideal = Ideal.span ({βE} : Set (𝓞 E)))
    {R_P R_C R_B : Type} [CommRing R_P] [CommRing R_C] [CommRing R_B]
    [Fintype R_P] [Fintype R_C] [Fintype R_B]
    [DecidableEq R_P] [DecidableEq R_C] [DecidableEq R_B]
    (e : 𝔪.ResidueRing ≃+* (R_P × R_C) × R_B)
    {I_K J_L : Type} {A : Over (Spec (CommRingCat.of (embValRing (p := p))))}
    [IsAbelianScheme A] [ModuleObj (𝓞 E) A]
    (U : Uniformisation A (InfinitePlace E × (Unit × Unit) → ℂ))
    (L : LineBundle A.left J_L) (K_line : LineBundle A.left I_K)
    (hΛ : U.lattice = realLattice E (Unit × Unit))
    (hpull : K_line.picClass = (L.pull (βE • 𝟙 A).left).picClass)
    (equivariant : ∀ (c : 𝓞 E) z, U.expMap (cmActionFock E (Unit × Unit) c z) = c • U.expMap z)
    (adjoint : ∀ x y : A ⟶ A, L.picClass.pairing x (βE • y) = L.picClass.pairing (star βE • x) y)
    {χ : (InfinitePlace E × (Unit × Unit) → ℂ) → ℂ}
    {θ : (InfinitePlace E × (Unit × Unit) → ℂ) → I_K → ℂ}
    (C_tc : HasThetaCoords U.lattice (atGeneric U.expMap) K_line
      (pullForm (cmActionFock E (Unit × Unit) βE) (fockForm _)) χ θ)
    (hχ : ∀ z ∈ U.lattice, IsOfFinOrder (χ z))
    {a : ℂ} (ha : a ≠ 0)
    (vac_z : Multiplicative R_B → K_line.H0 (embValRing (p := p)))
    (hvac_z : ∀ z : Multiplicative R_B,
      thetaEval C_tc (vac_z z) =
        entireTheta (a • ((crtWeilLevelBundle (p := p) 𝔪 e).basis ((1, 1), z) :
          𝒮 (rankOneModel (E := E)))) ∘ cmActionFock E (Unit × Unit) βE)
    (h_lands : ∀ v : K_line.H0 (embValRing (p := p)),
      ∃ φ : levelIndicatorSpan 𝔪,
        thetaEval C_tc v = entireTheta (a • (φ : 𝒮 (rankOneModel (E := E)))) ∘
          cmActionFock E (Unit × Unit) βE) :
    ∃ (w : ((Multiplicative R_P × Multiplicative R_C) × Multiplicative R_B) →
        K_line.H0 (embValRing (p := p)))
      (generic : K_line.H0 (embValRing (p := p)) →ₛₗ[algebraMap (embValRing (p := p)) ℂ]
        levelIndicatorSpan 𝔪),
      (∀ v, thetaEval C_tc v =
        entireTheta (a • ((generic v : levelIndicatorSpan 𝔪) : 𝒮 (rankOneModel (E := E)))) ∘
          cmActionFock E (Unit × Unit) βE) ∧
      (∀ idx, generic (w idx) = (crtWeilLevelBundle (p := p) 𝔪 e).basis idx) := by
  classical
  let W₁ := rankOneModel (E := E)
  let B_crt := crtWeilLevelBundle (p := p) 𝔪 e
  have hβE_ne : (βE : E) ≠ 0 := fun h0 ↦ hne (RingOfIntegers.coe_injective (by simpa using h0))
  have hcm_surj : Function.Surjective (cmActionFock E (Unit × Unit) βE) := by
    intro y
    refine ⟨fun x ↦ (Φ x.1 (βE : E))⁻¹ * y x, ?_⟩
    ext x
    change Φ x.1 (βE : E) * ((Φ x.1 (βE : E))⁻¹ * y x) = y x
    exact mul_inv_cancel_left₀ ((map_ne_zero (Φ x.1)).2 hβE_ne) (y x)
  have h_unique : ∀ {φ₁ φ₂ : levelIndicatorSpan 𝔪},
      entireTheta (a • (φ₁ : 𝒮 W₁)) ∘ cmActionFock E (Unit × Unit) βE =
        entireTheta (a • (φ₂ : 𝒮 W₁)) ∘ cmActionFock E (Unit × Unit) βE → φ₁ = φ₂ := by
    intro φ₁ φ₂ heq
    have h1 : entireTheta (a • (φ₁ : 𝒮 W₁)) = entireTheta (a • (φ₂ : 𝒮 W₁)) :=
      funext fun y ↦ by
        obtain ⟨z, rfl⟩ := hcm_surj y
        exact congrFun heq z
    have h2 : a • (φ₁ : 𝒮 W₁) = a • (φ₂ : 𝒮 W₁) := W₁.injective_entireThetaHom h1
    exact Subtype.ext (smul_right_injective (𝒮 W₁) ha h2)
  -- Construct the unique `embValRing p`-semilinear `generic` map from `h_lands` + `h_unique`.
  choose genFun hgenFun using h_lands
  let generic : K_line.H0 (embValRing (p := p)) →ₛₗ[algebraMap (embValRing (p := p)) ℂ]
      levelIndicatorSpan 𝔪 :=
    { toFun := genFun
      map_add' := fun v₁ v₂ ↦ h_unique (by
        rw [← hgenFun (v₁ + v₂), map_add, hgenFun v₁, hgenFun v₂]
        ext z
        simp only [Pi.add_apply, Function.comp_apply, Submodule.coe_add, smul_add]
        conv_rhs => rw [← W₁.entireThetaHom_apply, map_add]
        rfl)
      map_smul' := fun r v ↦ h_unique (by
        rw [← hgenFun (r • v), map_smul, hgenFun v]
        ext z
        simp only [Pi.smul_apply, Function.comp_apply, Algebra.smul_def,
          Submodule.coe_smul_of_tower, smul_comm a (algebraMap (embValRing (p := p)) ℂ r)]
        conv_rhs => rw [← W₁.entireThetaHom_apply, map_smul]
        rfl) }
  -- For each `x : P × C`, lift the shift `tameVacuumShift 𝔪 (x, 0)` to an integral operator on `K_line`.
  let b_of (x : Multiplicative R_P × Multiplicative R_C) : Unit × Unit → 𝔪.ResidueRing :=
    fun _ ↦ e.symm ((Multiplicative.toAdd x.1, Multiplicative.toAdd x.2), 0)
  have h_shift_all (x : Multiplicative R_P × Multiplicative R_C) :
      ∃ (Ψ : Module.End (embValRing (p := p)) (K_line.H0 (embValRing (p := p))))
        (u : (embValRing (p := p))ˣ),
        ∀ z : Multiplicative R_B,
          thetaEval C_tc ((u⁻¹ : (embValRing (p := p))ˣ) • Ψ (vac_z z)) =
            entireTheta (a • (B_crt.basis (x, z) : 𝒮 W₁)) ∘ cmActionFock E (Unit × Unit) βE := by
    obtain ⟨γ, hγ_cl, hγ_act⟩ := exists_levelSpan_approx_tameVacuumShift 𝔪 βE h𝔪 (b_of x)
    obtain ⟨Ψ, u, -, hΨ⟩ := exists_pullback_shift U L K_line βE hne hΛ hpull equivariant adjoint
      C_tc hχ (-γ) (by simpa only [smul_neg, neg_mem_iff] using hγ_cl)
    refine ⟨Ψ, u, fun z ↦ ?_⟩
    have h1 := hΨ (vac_z z) (entireTheta (a • (B_crt.basis ((1, 1), z) : 𝒮 W₁))) (hvac_z z)
    have h2 : thetaEval C_tc ((u⁻¹ : (embValRing (p := p))ˣ) • Ψ (vac_z z)) =
        ratShift (-γ) (entireTheta (a • (B_crt.basis ((1, 1), z) : 𝒮 W₁))) ∘
          cmActionFock E (Unit × Unit) βE := by
      have h_smul : (u⁻¹ : (embValRing (p := p))ˣ) • Ψ (vac_z z) =
          ((u⁻¹ : (embValRing (p := p))ˣ) : embValRing (p := p)) • Ψ (vac_z z) := rfl
      rw [h_smul, map_smul, h1]
      ext w
      change algebraMap (embValRing (p := p)) ℂ ((u⁻¹ : (embValRing (p := p))ˣ) : embValRing (p := p)) *
          (algebraMap (embValRing (p := p)) ℂ (u : embValRing (p := p)) *
            ratShift (-γ) (entireTheta (a • (B_crt.basis ((1, 1), z) : 𝒮 W₁)))
              (cmActionFock E (Unit × Unit) βE w)) = _
      rw [← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
      rfl
    rw [h2, hγ_act a (B_crt.basis ((1, 1), z))]
    have h_act_eq : W₁.finHeisenbergOp (tameVacuumShift 𝔪 (b_of x)) (B_crt.basis ((1, 1), z) : 𝒮 W₁) =
        (B_crt.basis (x, z) : 𝒮 W₁) := by
      have h_coe := B_crt.coe_action_eq_finHeisenbergOp (x, 1) (B_crt.basis ((1, 1), z))
      have h_ab := B_crt.action_basis x (1, 1) z
      have hx1 : x * (1, 1) = x := mul_one x
      rw [hx1] at h_ab
      rw [h_ab] at h_coe
      exact h_coe.symm
    rw [h_act_eq]
  choose Ψ_x u_x hΨ_x using h_shift_all
  let w : ((Multiplicative R_P × Multiplicative R_C) × Multiplicative R_B) →
      K_line.H0 (embValRing (p := p)) :=
    fun ⟨x, z⟩ ↦ (u_x x)⁻¹ • Ψ_x x (vac_z z)
  refine ⟨w, generic, hgenFun, fun ⟨x, z⟩ ↦ h_unique ?_⟩
  change entireTheta (a • (genFun (w (x, z)) : 𝒮 W₁)) ∘ cmActionFock E (Unit × Unit) βE = _
  rw [← hgenFun (w (x, z))]
  exact hΨ_x x z

open Classical in
/-- **Zero-isogeny Pure Case B `MarkedLevelSections` constructor:**
when `ERH.levelDefect P s (p := p) β = ∅` (Pure Case B: `∀ τ, ‖ιₚ (Φ τ (algebraMap β))‖ = 1`),
`levelWildIdeal P s (p := p) β = ⊤`, so `P_wild` is trivial (`Subsingleton`), `q_iso = 𝟙`, and
`hperm` is discharged automatically — **ZERO quotient isogeny needed from `erh-5`!** -/
theorem exists_markedLevelSections_of_pureCaseB {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] (P : Parameters k) (s : ℕ)
    {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {β : 𝓞 P.F} {p₀ p₁ : ℕ} (hp₀ : p₀.Prime) (hp₁ : p₁.Prime) (hne : p₀ ≠ p₁)
    (hp_lvl : p = p₀ ∨ p = p₁)
    (hspl₀ : SplitsCompletely (P.E s) p₀) (hspl₁ : SplitsCompletely (P.E s) p₁)
    (hβ_norm : β * star β = ((p₀ * p₁ : ℕ) : 𝓞 P.F))
    (hβ_cop : Ideal.span ({β} : Set (𝓞 P.F)) ⊔ Ideal.span ({star β} : Set (𝓞 P.F)) = ⊤)
    (hp_pureB : ERH.levelDefect P s (p := p) β = ∅)
    (𝔪 : Modulus (P.E s))
    (h𝔪 : 𝔪.ideal = Ideal.span ({algebraMap (𝓞 P.F) (𝓞 (P.E s)) β} : Set (𝓞 (P.E s))))
    (d : ℕ) (hd : 3 * d + 2 ≤ min p₀ p₁) (a : ℂ) (marks : P.Φ s → ℂ)
    [Fintype (𝓞 (P.E s) ⧸ levelWildIdeal P s (p := p) β)]
    [Fintype (𝓞 (P.E s) ⧸ levelTameIdeal P s β (if p = p₀ then p₁ else p₀))]
    [Fintype (𝓞 (P.E s) ⧸ levelDualWildIdeal P s (p := p) β)]
    {A : Over (Spec (CommRingCat.of (embValRing (p := p))))}
    {F : Over (Spec (CommRingCat.of (ResidueField (embValRing (p := p)))))} [AddObj F]
    (ι : F.left ⟶ A.left)
    (cart : IsPullback ι F.hom A.hom (specMap (residue (embValRing (p := p)))))
    {I J : Type} (L : LineBundle A.left I) (M : LineBundle F.left J)
    (hF : HasConstFunctions F.hom)
    (pow : (L.pull ι).picClass = (M.pow (if p = p₀ then p₁ else p₀)).picClass)
    (i_lvl : I) (V_et : A.left.Opens) (z_et : P.Φ s → Γ(A.left, V_et))
    (o : Over.mk (𝟙 (Spec (CommRingCat.of (embValRing (p := p))))) ⟶ A)
    (h_et : IsEtaleChart A.hom V_et z_et)
    (hatV : LandsIn o.left V_et) (hatL : LandsIn o.left (L.opens i_lvl))
    (w : ((Multiplicative (𝓞 (P.E s) ⧸ levelWildIdeal P s (p := p) β) ×
        Multiplicative (𝓞 (P.E s) ⧸ levelTameIdeal P s β (if p = p₀ then p₁ else p₀))) ×
        Multiplicative (𝓞 (P.E s) ⧸ levelDualWildIdeal P s (p := p) β)) →
      L.H0 (embValRing (p := p)))
    (b : Basis ((Multiplicative (𝓞 (P.E s) ⧸ levelWildIdeal P s (p := p) β) ×
        Multiplicative (𝓞 (P.E s) ⧸ levelTameIdeal P s β (if p = p₀ then p₁ else p₀))) ×
        Multiplicative (𝓞 (P.E s) ⧸ levelDualWildIdeal P s (p := p) β))
      (ResidueField (embValRing (p := p)))
      ((L.pull ι).H0 (ResidueField (embValRing (p := p)))))
    (hred : ∀ t, b t = pullSections (residue (embValRing (p := p))) cart.w rfl (w t))
    {I₃ Iᵣ : Type} (V₃ : LineBundle F.left I₃) (Vᵣ : LineBundle F.left Iᵣ)
    (h₃ : (M.pow 3).picClass = V₃.picClass) (e₃ : V₃.IsProjEmbedding F.hom)
    (hᵣ : (M.pow ((if p = p₀ then p₁ else p₀) - 3 * d)).picClass = Vᵣ.picClass)
    (eᵣ : Vᵣ.IsLinearSystem)
    (generic : L.H0 (embValRing (p := p)) →ₛₗ[algebraMap (embValRing (p := p)) ℂ]
      levelIndicatorSpan 𝔪)
    (hweight : ∀ t, generic (w t) =
      (crtWeilLevelBundle (p := p) 𝔪
        (levelResidueCRT P s hp₀ hp₁ hne hp_lvl hspl₀ hspl₁ hβ_norm hβ_cop 𝔪 h𝔪)).basis t)
    (frame : MvPowerSeries (P.Φ s) (valRingCp p))
    (coord : P.Φ s → MvPowerSeries (P.Φ s) (valRingCp p))
    (frameUnit : IsUnit (MvPowerSeries.constantCoeff frame))
    (coordZero : ∀ z, MvPowerSeries.constantCoeff (coord z) = 0)
    (jacobian : IsUnit (Matrix.of fun i j ↦ MvPowerSeries.coeff (Finsupp.single j 1) (coord i)).det)
    (compare : ∀ v : L.H0 (embValRing (p := p)),
      markedOneJet (p := p) d a marks (generic v).val =
        jetFrameMap (R := embValRing (p := p)) d (frame.map (valRingCp p).subtype)
          (T := fun z ↦ (coord z).map (valRingCp p).subtype)
          (fun z ↦ by simp [coordZero])
          (sectionExpansion L i_lvl
            (IntegralSectionJets.exists_jetTower V_et (L.opens i_lvl)
              z_et o h_et hatV hatL).choose v)) :
    ∃ G : MarkedLevelSections 𝔪 p d a
        (∏ τ : P.Φ s, Φ τ (algebraMap P.F (P.E s) (β : P.F))) marks,
      ‖(ιₚ G.c : ℂ_[p])‖ = 1 := by
  let q : ℕ := if p = p₀ then p₁ else p₀
  let G0 := DescendedLevelLine.ofTrivialKernel ι cart L M q hF pow
  have h_sub : Subsingleton (Multiplicative (𝓞 (P.E s) ⧸ levelWildIdeal P s (p := p) β)) := by
    have htop : levelWildIdeal P s (p := p) β = ⊤ := by
      simp [levelWildIdeal, hp_pureB]
    refine ⟨fun a b ↦ Multiplicative.toAdd.injective ?_⟩
    obtain ⟨ra, hra⟩ := Ideal.Quotient.mk_surjective (Multiplicative.toAdd a)
    obtain ⟨rb, hrb⟩ := Ideal.Quotient.mk_surjective (Multiplicative.toAdd b)
    rw [← hra, ← hrb, Ideal.Quotient.eq, htop]
    trivial
  let G_line : DescendedLevelLine (embValRing (p := p))
      (Multiplicative (𝓞 (P.E s) ⧸ levelWildIdeal P s (p := p) β)) q :=
    { A := A
      fiber := F
      Q := F
      inclusion := ι
      cart := cart
      q := 𝟙 F
      I := I
      J := J
      L := L
      M := M
      descent := G0.descent
      fiberAdd := inferInstance
      constants := hF
      deck := fun _ ↦ 𝟙 F
      deck_one := rfl
      deck_mul := fun _ _ ↦ (Category.id_comp _).symm
      overQuotient := fun _ ↦ Category.id_comp _
      action := 1
      lift := fun _ ↦ G0.lift () }
  have : Etale G_line.q.left := inferInstanceAs (Etale (𝟙 F.left))
  have hperm : ∀ h x y v, G_line.action h (b ((x, y), v)) = b ((h * x, y), v) := by
    intro h x y v
    have hhx : h * x = x := h_sub.elim (h * x) x
    rw [hhx]
    rfl
  exact exists_markedLevelSections_of_descendedLevelLine P s hp₀ hp₁ hne hp_lvl hspl₀ hspl₁
    hβ_norm hβ_cop 𝔪 h𝔪 d hd a marks G_line i_lvl V_et z_et o h_et hatV hatL w b hred hperm
    V₃ Vᵣ h₃ e₃ hᵣ eᵣ generic hweight frame coord frameUnit coordZero jacobian compare

/-- **Automatic `MarkedLevelSections.compare` from `HasThetaCoords` + `MarkedSectionPoints`:**
transports `IndicatorSectionTaylor.markedJet_eq_sectionMatrix` along `InfinitePlace E ≃ InfinitePlace E × Unit × Unit`
to discharge the `compare` field of `exists_markedLevelSections_of_levelSectionChart` and
`exists_markedLevelSections_of_descendedLevelLine` from a `MarkedSectionPoints` comparison! -/
theorem markedOneJet_eq_jetFrameMap_of_markedSectionPoints {E : Type} [Field E] [CMType E]
    [WeilData E] {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {I_K : Type} {A : Over (Spec (CommRingCat.of (embValRing (p := p))))} [IsAbelianScheme A]
    (U : Uniformisation A (InfinitePlace E × (Unit × Unit) → ℂ))
    {L : LineBundle A.left I_K} {χ : (InfinitePlace E × (Unit × Unit) → ℂ) → ℂ}
    {θ : (InfinitePlace E × (Unit × Unit) → ℂ) → I_K → ℂ} {B : ThetaTori.LatticeForm U.lattice}
    (H : HasThetaCoords U.lattice (atGeneric U.expMap) L B χ θ)
    (b_sc t_sc : InfinitePlace E → ℂ) (i : I_K) (hi : θ 0 i ≠ 0)
    (frame : MvPowerSeries (InfinitePlace E) (valRingCp p))
    (coord : InfinitePlace E → MvPowerSeries (InfinitePlace E) (valRingCp p))
    (coordZero : ∀ τ, MvPowerSeries.constantCoeff (coord τ) = 0)
    (M_pt :
      let eU : InfinitePlace E ≃ InfinitePlace E × Unit × Unit :=
        ⟨fun τ ↦ (τ, (), ()), fun x ↦ x.1, fun _ ↦ rfl,
          fun x ↦ Prod.ext rfl (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))⟩
      let T_u : InfinitePlace E × (Unit × Unit) → MvPowerSeries (InfinitePlace E × (Unit × Unit)) ℂ_[p] :=
        fun x ↦ MvPowerSeries.rename eU.toEmbedding ((coord x.1).map (valRingCp p).subtype)
      MarkedSectionPoints (atGeneric U.expMap) (fun z ↦ t_sc z.1)
        (T := T_u) (fun x ↦ by
          change MvPowerSeries.constantCoeff (MvPowerSeries.rename eU.toEmbedding
            ((coord x.1).map (valRingCp p).subtype)) = 0
          rw [MvPowerSeries.constantCoeff_rename, MvPowerSeries.constantCoeff_map, coordZero, map_zero]))
    (hc : LandsIn M_pt.complexPoint (L.opens i))
    (hr : LandsIn M_pt.integralPoint (L.opens i))
    (tower : (n : ℕ) → Over.mk (specMap (algebraMap (embValRing (p := p))
      (JetRing (InfinitePlace E) (embValRing (p := p)) n))) ⟶ A)
    (tower_u : (n : ℕ) → Over.mk (specMap (algebraMap (embValRing (p := p))
      (JetRing (InfinitePlace E × (Unit × Unit)) (embValRing (p := p)) n))) ⟶ A)
    (ht_u : ∀ n, LandsIn (tower_u n).left (L.opens i))
    (h_exp_eq : ∀ s : L.H0 (embValRing (p := p)),
      MvPowerSeries.rename (fun x : InfinitePlace E × Unit × Unit ↦ x.1)
        (sectionExpansion L i tower_u s) = sectionExpansion L i tower s)
    (specialize : ∀ n, specMap (seriesOnJet n) ≫ M_pt.integralPoint =
      specMap (changeBase (RingHom.codRestrict (ιₚ.comp (embValRing (p := p)).subtype)
        (valRingCp p) (fun r ↦ r.2)) n) ≫ (tower_u n).left)
    (F_ser : MvPowerSeries (InfinitePlace E × (Unit × Unit)) ℂ)
    (hF_reads : ∀ w, alongLine w F_ser =
      taylorAtZero (fun c : ℂ ↦ θ (c • ((fun z ↦ t_sc z.1) * w)) i))
    (hF_eq : MvPowerSeries.rename (fun x : InfinitePlace E × Unit × Unit ↦ x.1) (F_ser.map ιₚ) =
      frame.map (valRingCp p).subtype)
    (a : ℂ) (d : ℕ) (v : 𝒮 (rankOneModel (E := E))) (hv : v ∈ (rankOneModel (E := E)).finitePart)
    (s : L.H0 (embValRing (p := p)))
    (hsec : thetaEval H s = fun z ↦ entireTheta (a • v) (fun y ↦ b_sc y.1 * z y)) :
    markedOneJet (p := p) d a (fun τ ↦ b_sc τ * t_sc τ) v =
      jetFrameMap (R := embValRing (p := p)) d (frame.map (valRingCp p).subtype)
        (T := fun τ ↦ (coord τ).map (valRingCp p).subtype)
        (fun τ ↦ by simp [coordZero]) (sectionExpansion L i tower s) := by
  let eU : InfinitePlace E ≃ InfinitePlace E × Unit × Unit :=
    ⟨fun τ ↦ (τ, (), ()), fun x ↦ x.1, fun _ ↦ rfl,
      fun x ↦ Prod.ext rfl (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))⟩
  let φ : embValRing (p := p) →+* valRingCp p :=
    RingHom.codRestrict (ιₚ.comp (embValRing (p := p)).subtype) (valRingCp p) (fun r ↦ r.2)
  have hjet := markedJet_eq_sectionMatrix U (rankOneModel (E := E))
    ((rankOneModel (E := E)).finitePart.smul_mem a hv) b_sc t_sc H s i hi M_pt hc hr tower_u ht_u
    φ (fun _ ↦ rfl) specialize F_ser hF_reads hsec 1 d
  rw [one_smul, map_one, one_smul] at hjet
  have hren := congrArg (renameUnitJetMapCM (E := E) (p := p) d) hjet
  rw [renameUnitJetMapCM_jetTrunc] at hren
  change markedOneJet (p := p) d a (fun τ ↦ b_sc τ * t_sc τ) v = _
  unfold markedOneJet
  have hsmul_v : a • (rankOneModel (E := E)).jetSeriesPi (fun τ ↦ b_sc τ * t_sc τ) v =
      (rankOneModel (E := E)).jetSeriesPi (fun τ ↦ b_sc τ * t_sc τ) (a • v) :=
    (map_smul _ _ _).symm
  rw [hsmul_v]
  refine hren.trans ?_
  simp only [jetFrameMap, LinearMap.coe_mk, AddHom.coe_mk]
  rw [renameUnitJetMapCM_jetTrunc]
  congr 1
  rw [map_mul, hF_eq]
  congr 1
  let S_u := sectionExpansion L i tower_u s
  have h_subst_ren :
      MvPowerSeries.rename (fun x : InfinitePlace E × (Unit × Unit) ↦ x.1)
        ((S_u.map (algebraMap (embValRing (p := p)) ℂ_[p])).subst
          (fun x : InfinitePlace E × (Unit × Unit) ↦
            MvPowerSeries.rename eU.toEmbedding ((coord x.1).map (valRingCp p).subtype))) =
      ((MvPowerSeries.rename (fun x : InfinitePlace E × (Unit × Unit) ↦ x.1) S_u).map
        (algebraMap (embValRing (p := p)) ℂ_[p])).subst
          (fun τ : InfinitePlace E ↦ (coord τ).map (valRingCp p).subtype) := by
    have hsub1 : MvPowerSeries.HasSubst (fun x : InfinitePlace E × (Unit × Unit) ↦
        MvPowerSeries.rename eU.toEmbedding ((coord x.1).map (valRingCp p).subtype)) :=
      MvPowerSeries.hasSubst_of_constantCoeff_zero fun x ↦ by
        rw [MvPowerSeries.constantCoeff_rename, MvPowerSeries.constantCoeff_map, coordZero, map_zero]
    have hsub2 : MvPowerSeries.HasSubst
        ((MvPowerSeries.X : InfinitePlace E → MvPowerSeries (InfinitePlace E) ℂ_[p]) ∘
          (fun x : InfinitePlace E × (Unit × Unit) ↦ x.1)) :=
      MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ ↦ by simp
    have hsub3 : MvPowerSeries.HasSubst (fun τ : InfinitePlace E ↦
        (coord τ).map (valRingCp p).subtype) :=
      MvPowerSeries.hasSubst_of_constantCoeff_zero fun τ ↦ by
        rw [MvPowerSeries.constantCoeff_map, coordZero, map_zero]
    rw [MvPowerSeries.rename_eq_subst, MvPowerSeries.subst_comp_subst_apply hsub1 hsub2,
      ← MvPowerSeries.rename_map, MvPowerSeries.rename_eq_subst,
      MvPowerSeries.subst_comp_subst_apply hsub2 hsub3]
    congr 1
    funext x
    change MvPowerSeries.subst (MvPowerSeries.X ∘ fun y : InfinitePlace E × Unit × Unit ↦ y.1)
        (MvPowerSeries.rename eU.toEmbedding ((coord x.1).map (valRingCp p).subtype)) =
      MvPowerSeries.subst (fun τ ↦ (coord τ).map (valRingCp p).subtype) (MvPowerSeries.X x.1)
    rw [MvPowerSeries.subst_X hsub3, ← MvPowerSeries.rename_eq_subst, ← AlgHom.comp_apply,
      MvPowerSeries.rename_comp_rename]
    exact AlgHom.congr_fun MvPowerSeries.rename_id _
  rw [h_subst_ren]
  congr 2
  exact h_exp_eq s

open Classical in
/-- **Direct end-to-end integration with `carbon-27`'s `GlobalCMModelToTheta.exists_thetaModel_of_completed_models`
and `carbon-24`'s `GeneralThetaModel.exists_ofHostThetaAndSection`:**
given a `HostTheta P`, a number-field fibre `X / K` of `P.cmVariety s` with completed good models
at all finite places, a generic-fibre translated reference line `N_K`, and on the glued
`MarkedPrincipalCMStage P s F` the `(ReducedThetaStructure, frame_one)` inputs plus
`LevelSectionChart` on the canonical CRT groups `(P_wild, C_tame, B_dual)`, produces a complete
general-`k` `ERH.ThetaModel P s` with `TM.v = 1` — discharging ALL 25+ CRT/Weil-Schrödinger,
determinant, 1-copy upper, 1-copy lower, and 12-copy transfer obligations automatically! -/
theorem exists_thetaModel_of_completed_models_and_levelSectionCharts
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k] {s : ℕ}
    (P : Parameters k)
    (T : ERH.HostTheta P) (t : P.Φ s → ℂ)
    (ht_ne : ∀ τ : P.Φ s, t τ ≠ 0) (ht_alg : ∀ τ : P.Φ s, IsAlgebraic ℚ (t τ))
    (K₀ : IntermediateField ℚ ℂ) [NumberField K₀]
    (U₀ : MvPowerSeries (InfinitePlace k) K₀) (hU₀ : U₀.map K₀.val.toRingHom = T.U)
    (Y₀ : InfinitePlace k → MvPowerSeries (InfinitePlace k) K₀)
    (hY₀ : ∀ ρ : InfinitePlace k, (Y₀ ρ).map K₀.val.toRingHom = T.Y ρ)
    (ht_unit : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      SplitsCompletely (P.E s) p → ∀ τ : P.Φ s, ‖ιₚ (t τ)‖ = 1)
    (hT_int : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      ¬ p ∣ P.q₁ s → p ≠ P.d → ¬ (p : ℤ) ∣ NumberField.discr k → T.IsIntegralAt p)
    (hT_split : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      SplitsCompletely (P.E s) p → T.HasSplitUnitAt p)
    {K : IntermediateField ℚ ℂ} [NumberField K]
    (X : Over (Spec (CommRingCat.of K))) [IsAbelianScheme X] [ModuleObj (𝓞 (P.E s)) X]
    {p_bc : (Over.map (specMap K.val.toRingHom)).obj (P.cmVariety s) ⟶ X}
    (hp_bc : IsGroupBaseChange (R := 𝓞 (P.E s)) _ p_bc)
    (good : ∀ v, ModelDescent.HasCompleteGoodModelAt X v)
    (h_on_stage : ∀ (F : IntermediateField ℚ ℂ) [NumberField F] (_ : K₀ ≤ F)
      (G : MarkedPrincipalCMStage P s F),
      let D := G.principal
      let par := G.parallelogram
      let chart := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := F.val.toRingHom)
        (M := D.model par) G.uniformisation G.lattice D.isSection G.divisor
      (∀ (q : ℕ) [Fact q.Prime] [PadicPlace q],
        Nonempty ((chart.torsionCharts D.isSection).ReducedThetaStructure q (if q = 2 then 3 else 2))) ∧
      (∀ (theta : ∀ (q : ℕ) [Fact q.Prime] [PadicPlace q],
          Nonempty ((chart.torsionCharts D.isSection).ReducedThetaStructure q (if q = 2 then 3 else 2))),
        let a := sectionScalar (P := P) D.isSection chart theta par
          (fun q _ _ ↦ D.reduced_ne_zero F.val.toRingHom par q)
        (∃ F₁ : MvPowerSeries (P.Φ s × Unit) F, F₁.map F.val.toRingHom =
          a • (stdSpace (P.E s) Unit).jetSeriesPi (fun τ ↦ t τ * T.σ (P.placeRow s τ))
            (stdSpace (P.E s) Unit).vacElem) ∧
        (∀ {p : ℕ} [Fact p.Prime] [PadicPlace p]
          {β : 𝓞 P.F} {p₀ p₁ : ℕ} (hp₀ : p₀.Prime) (hp₁ : p₁.Prime) (hne : p₀ ≠ p₁)
          (hp_lvl : p = p₀ ∨ p = p₁)
          (hspl₀ : SplitsCompletely (P.E s) p₀) (hspl₁ : SplitsCompletely (P.E s) p₁)
          (hβ_norm : β * star β = ((p₀ * p₁ : ℕ) : 𝓞 P.F))
          (hβ_cop : Ideal.span ({β} : Set (𝓞 P.F)) ⊔ Ideal.span ({star β} : Set (𝓞 P.F)) = ⊤)
          (𝔪 : Modulus (P.E s))
          (h𝔪 : 𝔪.ideal = Ideal.span ({algebraMap (𝓞 P.F) (𝓞 (P.E s)) β} : Set (𝓞 (P.E s))))
          (d : ℕ), 3 * d + 2 ≤ min p₀ p₁ →
          let q : ℕ := if p = p₀ then p₁ else p₀
          let marks : P.Φ s → ℂ :=
            fun τ ↦ Φ τ (algebraMap P.F (P.E s) (β : P.F)) * (t τ * T.σ (P.placeRow s τ))
          ∀ [Fintype (𝓞 (P.E s) ⧸ levelWildIdeal P s (p := p) β)]
            [Fintype (𝓞 (P.E s) ⧸ levelTameIdeal P s β q)]
            [Fintype (𝓞 (P.E s) ⧸ levelDualWildIdeal P s (p := p) β)],
          ∃ (lvlChart : LevelSectionChart (embValRing (p := p)) (P.Φ s)
                (Multiplicative (𝓞 (P.E s) ⧸ levelWildIdeal P s (p := p) β))
                (Multiplicative (𝓞 (P.E s) ⧸ levelTameIdeal P s β q))
                (Multiplicative (𝓞 (P.E s) ⧸ levelDualWildIdeal P s (p := p) β)) q d)
            (generic : lvlChart.L.H0 (embValRing (p := p)) →ₛₗ[algebraMap (embValRing (p := p)) ℂ]
                levelIndicatorSpan 𝔪)
            (frame : MvPowerSeries (P.Φ s) (valRingCp p))
            (coord : P.Φ s → MvPowerSeries (P.Φ s) (valRingCp p)),
            (∀ w, generic (lvlChart.weight w) =
              (crtWeilLevelBundle (p := p) 𝔪
                (levelResidueCRT P s hp₀ hp₁ hne hp_lvl hspl₀ hspl₁ hβ_norm hβ_cop 𝔪 h𝔪)).basis w) ∧
            IsUnit (MvPowerSeries.constantCoeff frame) ∧
            ∃ (hcz : ∀ z, MvPowerSeries.constantCoeff (coord z) = 0),
            IsUnit (Matrix.of fun i j ↦ MvPowerSeries.coeff (Finsupp.single j 1) (coord i)).det ∧
            (∀ v : lvlChart.L.H0 (embValRing (p := p)),
              markedOneJet (p := p) d a marks (generic v).val =
                jetFrameMap (R := embValRing (p := p)) d (frame.map (valRingCp p).subtype)
                  (T := fun z ↦ (coord z).map (valRingCp p).subtype)
                  (fun z ↦ by simp [hcz])
                  (sectionExpansion lvlChart.L lvlChart.i lvlChart.tower v))))) :
    ∃ TM : ERH.ThetaModel P s,
      TM.s_upper = (fun τ ↦ t τ * T.σ (P.placeRow s τ)) ∧
      TM.v = 1 ∧
      K₀ ≤ TM.K ∧
      TM.U.map TM.K.val.toRingHom = T.towerUnit s t ∧
      (∀ τ : P.Φ s, (TM.X τ).map TM.K.val.toRingHom = T.towerCoord s t τ) := by
  refine exists_thetaModel_of_completed_models P T t ht_ne ht_alg K₀ U₀ hU₀ Y₀ hY₀ ht_unit hT_int
    hT_split X hp_bc good fun F _ hK₀F G ↦ ?_
  obtain ⟨htheta, hfl⟩ := h_on_stage F hK₀F G
  refine ⟨htheta, fun theta ↦ ?_⟩
  obtain ⟨hframe₁, h_charts⟩ := hfl theta
  refine ⟨hframe₁, fun {p} hp_inst _ {β p₀ p₁} hp₀ hp₁ hne hp_lvl hspl₀ hspl₁ hβ_norm hβ_cop 𝔪 h𝔪
      d hd c_v hc_v ↦ ?_⟩
  let q : ℕ := if p = p₀ then p₁ else p₀
  have hfac := mixedRow_level_factorization P s hp₀ hp₁ hne hp_lvl hspl₀ hspl₁ hβ_norm hβ_cop
  have hIA_ne : levelWildIdeal P s (p := p) β ≠ ⊥ := fun h0 ↦
    hp_inst.out.ne_zero (Nat.cast_eq_zero.1 (Ideal.mem_bot.1 (h0 ▸ hfac.2.2.2.2.2.2.2.2.1)))
  have hIB_ne : levelDualWildIdeal P s (p := p) β ≠ ⊥ := fun h0 ↦
    hp_inst.out.ne_zero (Nat.cast_eq_zero.1 (Ideal.mem_bot.1 (h0 ▸ hfac.2.2.2.2.2.2.2.2.2.2)))
  have hq_pr : q.Prime := by
    rcases hp_lvl with rfl | rfl
    · simpa [q] using hp₁
    · simpa [q, hne.symm] using hp₀
  have hq_mem_Iq : (q : 𝓞 (P.E s)) ∈ levelTameIdeal P s β q :=
    Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  have hIq_ne : levelTameIdeal P s β q ≠ ⊥ := fun h0 ↦
    hq_pr.ne_zero (Nat.cast_eq_zero.1 (Ideal.mem_bot.1 (h0 ▸ hq_mem_Iq)))
  have : Finite (𝓞 (P.E s) ⧸ levelWildIdeal P s (p := p) β) :=
    Ideal.finiteQuotientOfFreeOfNeBot _ hIA_ne
  have : Finite (𝓞 (P.E s) ⧸ levelTameIdeal P s β q) :=
    Ideal.finiteQuotientOfFreeOfNeBot _ hIq_ne
  have : Finite (𝓞 (P.E s) ⧸ levelDualWildIdeal P s (p := p) β) :=
    Ideal.finiteQuotientOfFreeOfNeBot _ hIB_ne
  let : Fintype (𝓞 (P.E s) ⧸ levelWildIdeal P s (p := p) β) := Fintype.ofFinite _
  let : Fintype (𝓞 (P.E s) ⧸ levelTameIdeal P s β q) := Fintype.ofFinite _
  let : Fintype (𝓞 (P.E s) ⧸ levelDualWildIdeal P s (p := p) β) := Fintype.ofFinite _
  obtain ⟨lvlChart, generic, frame, coord, hweight, hfu, hcz, hjac, hcomp⟩ :=
    h_charts hp₀ hp₁ hne hp_lvl hspl₀ hspl₁ hβ_norm hβ_cop 𝔪 h𝔪 d hd
  obtain ⟨G_lvl, hGc⟩ := exists_markedLevelSections_of_levelSectionChart P s hp₀ hp₁ hne hp_lvl
    hspl₀ hspl₁ hβ_norm hβ_cop 𝔪 h𝔪 d hd
    (sectionScalar (P := P) G.principal.isSection
      (signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := F.val.toRingHom)
        (M := G.principal.model G.parallelogram) G.uniformisation G.lattice
        G.principal.isSection G.divisor)
      theta G.parallelogram (fun q' _ _ ↦ G.principal.reduced_ne_zero F.val.toRingHom G.parallelogram q'))
    (fun τ ↦ Φ τ (algebraMap P.F (P.E s) (β : P.F)) * (t τ * T.σ (P.placeRow s τ)))
    lvlChart generic hweight frame coord hfu hcz hjac hcomp
  exact oneCopy_level_of_markedLevelSections 𝔪 G_lvl hGc hc_v

end SharedModelFieldThreeReductions

/-! ## Section 6: Canonical `P_wild` Kernel & Deck Action, Automatic `C_tame`-Eigenspace Basis Reduction, and Wild-Fiber / Pure-Case-B `MarkedLevelSections` -/

section CanonicalWildKernelAndTameEigenspaces

open CategoryTheory CategoryTheory.Limits CartesianMonoidalCategory AlgebraicGeometry
  NumberField RingOfIntegers Ideal Space Complex ComplexConjugate Module
  LevelPrimeJetImage JetModuleCriterion IntegralSectionJets MarkedFrame
  ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel Variety
open IsLocalRing (ResidueField residue)
open scoped MonoidalCategory

local instance embValRingCoeffAlgebra'' {p : ℕ} [Fact p.Prime] [PadicPlace p] :
    Algebra (embValRing (p := p)) ℂ_[p] :=
  (ιₚ.comp (embValRing (p := p)).subtype).toAlgebra

/-- **Block Simultaneous-Eigenspace Linear Independence:**
if a family `v : Y × Z → W` over a field `κ` consists of simultaneous eigenvectors of a family of
linear operators `T : A → Module.End κ W` whose eigencharacters `χ : Y → A → κ` depend only on the
block index `y : Y` and are pairwise distinct (`Function.Injective χ`), and each individual block
`fun z : Z ↦ v (y, z)` is linearly independent, then the ENTIRE family `v` is linearly independent. -/
theorem linearIndependent_of_block_eigenspaces {κ W A Y Z : Type*} [Field κ]
    [AddCommGroup W] [Module κ W]
    (T : A → Module.End κ W) (v : Y × Z → W) (χ : Y → A → κ)
    (heig : ∀ y z a, T a (v (y, z)) = χ y a • v (y, z))
    (hinj : Function.Injective χ)
    (hblock : ∀ y : Y, LinearIndependent κ (fun z : Z ↦ v (y, z))) :
    LinearIndependent κ v := by
  classical
  rw [_root_.linearIndependent_iff']
  intro s g hsum p hp
  let sy (y : Y) : Finset Z := (s.filter fun q ↦ q.1 = y).image Prod.snd
  let w (y : Y) : W := ∑ z ∈ sy y, g (y, z) • v (y, z)
  have hsum_y : ∑ y ∈ s.image Prod.fst, w y = 0 := by
    have hpart : ∑ y ∈ s.image Prod.fst, w y = ∑ q ∈ s, g q • v q := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (t := s.image Prod.fst)
        (fun q hq ↦ Finset.mem_image_of_mem Prod.fst hq)]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      dsimp only [w, sy]
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun q hq ↦ ?_
        have hq1 : q.1 = y := (Finset.mem_filter.1 hq).2
        cases q with
        | mk q1 q2 => subst hq1; rfl
      · intro q₁ hq₁ q₂ hq₂ h2
        exact Prod.ext ((Finset.mem_filter.1 hq₁).2.trans (Finset.mem_filter.1 hq₂).2.symm) h2
    exact hpart.trans hsum
  have hw_eig (y : Y) (a : A) : T a (w y) = χ y a • w y := by
    dsimp only [w]
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [map_smul, heig y z a, smul_comm]
  let S_nz : Finset Y := (s.image Prod.fst).filter fun y ↦ w y ≠ 0
  have hS_sum : ∑ y ∈ S_nz, (1 : κ) • w y = 0 := by
    have h_eq : ∑ y ∈ S_nz, w y = ∑ y ∈ s.image Prod.fst, w y :=
      Finset.sum_subset (Finset.filter_subset _ _) fun y hy hnot ↦ by
        by_contra hne
        exact hnot (Finset.mem_filter.2 ⟨hy, hne⟩)
    simpa only [one_smul] using h_eq.trans hsum_y
  have h_li_nz : LinearIndependent κ (fun y : {y // w y ≠ 0} ↦ w y.1) :=
    linearIndependent_of_eigenvectors T (fun y : {y // w y ≠ 0} ↦ w y.1)
      (fun y ↦ χ y.1) (fun y ↦ y.2) (fun y a ↦ hw_eig y.1 a)
      (fun y₁ y₂ h ↦ Subtype.ext (hinj h))
  have hw_zero : ∀ y ∈ s.image Prod.fst, w y = 0 := by
    intro y hy
    by_contra hne
    have hmem : y ∈ S_nz := Finset.mem_filter.2 ⟨hy, hne⟩
    let S_sub : Finset {y // w y ≠ 0} := S_nz.attach.map
      ⟨fun x : {y // y ∈ S_nz} ↦ ⟨x.1, (Finset.mem_filter.1 x.2).2⟩,
        fun a b h ↦ Subtype.ext (congrArg (fun z : {y // w y ≠ 0} ↦ z.1) h)⟩
    have hS_sub_sum : ∑ x ∈ S_sub, (1 : κ) • w x.1 = 0 := by
      rw [Finset.sum_map]
      exact (Finset.sum_attach S_nz (fun y ↦ (1 : κ) • w y)).trans hS_sum
    have h10 := (_root_.linearIndependent_iff'.1 h_li_nz) S_sub (fun _ ↦ 1) hS_sub_sum
      ⟨y, hne⟩ (Finset.mem_map.2 ⟨⟨y, hmem⟩, Finset.mem_attach _ _, rfl⟩)
    exact one_ne_zero h10
  have hp_y : p.1 ∈ s.image Prod.fst := Finset.mem_image_of_mem Prod.fst hp
  have hp_z : p.2 ∈ sy p.1 :=
    Finset.mem_image.2 ⟨p, Finset.mem_filter.2 ⟨hp, rfl⟩, rfl⟩
  have hzero_p : g (p.1, p.2) = 0 :=
    (_root_.linearIndependent_iff'.1 (hblock p.1)) (sy p.1) (fun z ↦ g (p.1, z))
      (hw_zero p.1 hp_y) p.2 hp_z
  simpa only [Prod.mk.eta] using hzero_p

/-- **Upgrade of `TameOrbitReduction.exists_reduced_operator` exposing `IsSectionLift`:**
if an integral automorphism `f : A ≅ A` specializes on the special fibre `F` to an automorphism
`f_fib : F ≅ F` (`f_fib.hom.left ≫ ι = ι ≫ f.hom.left`), then any integral section lift `Ψ` along
`f.hom.left` reduces to an injective `κ`-endomorphism `T` on `(L.pull ι).H0 κ` which is an
`IsSectionLift` along `f_fib.hom.left` AND commutes on the nose with `pullSections`. -/
theorem exists_reduced_sectionLift {O κ I : Type} [CommRing O] [Field κ]
    {A : Over (Spec (CommRingCat.of O))} {F : Over (Spec (CommRingCat.of κ))} [AddObj F]
    (ι : F.left ⟶ A.left) (ρ : O →+* κ) (cart : IsPullback ι F.hom A.hom (specMap ρ))
    (L : LineBundle A.left I) (f : A ≅ A) (f_fib : F ≅ F)
    (hsq : f_fib.hom.left ≫ ι = ι ≫ f.hom.left)
    {Ψ : Module.End O (L.H0 O)} (hΨ : IsSectionLift L L f.hom.left Ψ)
    (constF : HasConstFunctions F.hom) {v : L.H0 O}
    (hv : pullSections ρ cart.w rfl v ≠ 0) :
    ∃ T : Module.End κ ((L.pull ι).H0 κ),
      IsSectionLift (L.pull ι) (L.pull ι) f_fib.hom.left T ∧
      Function.Injective T ∧
      ∀ w : L.H0 O, T (pullSections ρ cart.w rfl w) = pullSections ρ cart.w rfl (Ψ w) := by
  have cls : (L.pull ι).picClass = (L.pull ι).picClass.pull f_fib.hom.left := by
    change L.picClass.pull ι = (L.picClass.pull ι).pull f_fib.hom.left
    rw [← Pic.pull_comp, hsq, Pic.pull_comp, ← hΨ.picClass_eq]
  obtain ⟨T₀, hT₀⟩ := exists_isSectionLift f_fib.hom cls
  let red := pullSections (L := L) ρ cart.w rfl
  have hr : IsSectionLift (L.pull ι) L ι red := isSectionLift_pullSections ..
  have hcomp := hT₀.comp hr
  rw [hsq] at hcomp
  obtain ⟨c, hc⟩ := hcomp.exists_eq_smul constF (hr.comp hΨ)
  have hn : c ≠ 0 := by
    rintro rfl
    exact hv (hT₀.injective ((hc v).trans (by simp)))
  have hT_lift : IsSectionLift (L.pull ι) (L.pull ι) f_fib.hom.left (c⁻¹ • T₀) := by
    obtain ⟨φ, ⟨⟨reg, trans⟩, unit⟩, read⟩ := hT₀
    let u : κˣ := Units.mk0 c⁻¹ (inv_ne_zero hn)
    refine ⟨fun p ↦ (u : κ) • φ p, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · intro p B C g t ht
      simp [HSMul.hSMul, SMul.smul, reg p g t ht]
    · intro p q B t ht ht'
      simp [HSMul.hSMul, SMul.smul, trans p q B t ht ht', mul_left_comm]
    · intro p B t ht
      exact (u.isUnit.map (Spec.preimage (t ≫ F.hom)).hom).mul (unit p B t ht)
    · intro s i j B t ht htj
      change (Spec.preimage (t ≫ F.hom)).hom (u : κ) * (T₀ s).val i B t =
        ((Spec.preimage (t ≫ F.hom)).hom (u : κ) * φ (i, j) B t) * _
      rw [read s i j B t ht htj, mul_assoc]
  refine ⟨c⁻¹ • T₀, hT_lift, hT_lift.injective, fun w ↦ ?_⟩
  change c⁻¹ • T₀ (red w) = red (Ψ w)
  have hcw : T₀ (red w) = c • red (Ψ w) := hc w
  rw [hcw, smul_smul, inv_mul_cancel₀ hn, one_smul]

open Classical in
/-- **Unconditional Coprimality of `starIdeal I_A` and `Ideal.span {βE}`:**
for EVERY totally real `k`, EVERY stage `s`, EVERY split level prime `p ∈ {p₀, p₁}`, and EVERY
mixed or pure level element `β : 𝓞 P.F` with `β * star β = p₀ * p₁` and `(β) ⊔ (star β) = ⊤`,
the conjugate wild ideal `starIdeal (levelWildIdeal P s β)` is coprime to `Ideal.span {βE}`. -/
theorem isCoprime_starIdeal_levelWildIdeal_span_beta {k : Type} [Field k] [NumberField k]
    [IsTotallyReal k] (P : Parameters k) (s : ℕ)
    {p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    {β : 𝓞 P.F} {p₀ p₁ : ℕ} (hp₀ : p₀.Prime) (hp₁ : p₁.Prime) (hne : p₀ ≠ p₁)
    (hp_lvl : p = p₀ ∨ p = p₁)
    (hspl₀ : SplitsCompletely (P.E s) p₀) (hspl₁ : SplitsCompletely (P.E s) p₁)
    (hβ_norm : β * star β = ((p₀ * p₁ : ℕ) : 𝓞 P.F))
    (hβ_cop : Ideal.span ({β} : Set (𝓞 P.F)) ⊔ Ideal.span ({star β} : Set (𝓞 P.F)) = ⊤) :
    let βE : 𝓞 (P.E s) := algebraMap (𝓞 P.F) (𝓞 (P.E s)) β
    starIdeal (levelWildIdeal P s (p := p) β) ⊔ Ideal.span ({βE} : Set (𝓞 (P.E s))) = ⊤ := by
  intro βE
  set q : ℕ := if p = p₀ then p₁ else p₀
  set I_A := levelWildIdeal P s (p := p) β
  set I_B := levelDualWildIdeal P s (p := p) β
  set I_q := levelTameIdeal P s β q
  have hfact := mixedRow_level_factorization P s (p := p) hp₀ hp₁ hne hp_lvl hspl₀ hspl₁
    hβ_norm hβ_cop
  obtain ⟨hprod, _, _, _, _, _, hp_Iq, _, hp_IA, _, _⟩ := hfact
  have hsplit_p : SplitsCompletely (P.E s) p := by
    rcases hp_lvl with rfl | rfl <;> assumption
  have hq_pr : q.Prime := by
    rcases hp_lvl with rfl | rfl
    · simpa [q] using hp₁
    · simpa [q, hne.symm] using hp₀
  have hp_ne_q : p ≠ q := by
    rcases hp_lvl with rfl | rfl
    · simpa [q] using hne
    · simp [q, hne.symm]
  obtain ⟨h_inj_emb, _, _⟩ := splitsCompletely_finPlacesAbove_props (E := P.E s) (p := p) hsplit_p
  obtain ⟨_, h_disj_Sp, _, _, _⟩ := splitsCompletely_cmHalfPlaces_spec (E := P.E s) (p := p) hsplit_p
  have hstar_prod : ∀ T : Finset (P.Φ s),
      starIdeal (∏ τ ∈ T, (placeOfEmb (p := p) (ιₚ.comp (Φ τ))).asIdeal) =
        ∏ τ ∈ T, (star (placeOfEmb (p := p) (ιₚ.comp (Φ τ)))).asIdeal := by
    intro T
    induction T using Finset.induction_on with
    | empty => rw [Finset.prod_empty, Finset.prod_empty, Ideal.one_eq_top, starIdeal, Ideal.map_top]
    | insert τ T hτ ih =>
      rw [Finset.prod_insert hτ, Finset.prod_insert hτ, starIdeal, Ideal.map_mul, ← starIdeal,
        ← starIdeal, ih]
      congr 1
      ext x
      rw [mem_starIdeal_iff, mem_star_place]
  have hstar_IA : starIdeal I_A =
      ∏ τ ∈ ERH.levelDefect P s (p := p) β, (star (placeOfEmb (p := p) (ιₚ.comp (Φ τ)))).asIdeal :=
    hstar_prod _
  have hcop_A : starIdeal I_A ⊔ I_A = ⊤ := by
    rw [hstar_IA, ← Ideal.isCoprime_iff_sup_eq]
    refine IsCoprime.prod_left fun τ₁ _ ↦ IsCoprime.prod_right fun τ₂ _ ↦ ?_
    have hne_pl : star (placeOfEmb (p := p) (ιₚ.comp (Φ τ₁))) ≠
        placeOfEmb (p := p) (ιₚ.comp (Φ τ₂)) := by
      intro heq
      exact h_disj_Sp (placeOfEmb (p := p) (ιₚ.comp (Φ τ₁)))
        (Finset.mem_image_of_mem _ (Finset.mem_univ τ₁))
        (heq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ τ₂))
    exact Ideal.isCoprime_iff_sup_eq.2 ((star (placeOfEmb (p := p) (ιₚ.comp (Φ τ₁)))).isMaximal.coprime_of_ne
      (placeOfEmb (p := p) (ιₚ.comp (Φ τ₂))).isMaximal
      (fun h ↦ hne_pl (IsDedekindDomain.HeightOneSpectrum.ext h)))
  have hcop_B : starIdeal I_A ⊔ I_B = ⊤ := by
    rw [hstar_IA, ← Ideal.isCoprime_iff_sup_eq]
    refine IsCoprime.prod_left fun τ₁ hτ₁ ↦ IsCoprime.prod_right fun τ₂ hτ₂ ↦ ?_
    have hτ_ne : τ₁ ≠ τ₂ := fun h ↦ (Finset.mem_compl.1 hτ₂) (h ▸ hτ₁)
    have hne_pl : star (placeOfEmb (p := p) (ιₚ.comp (Φ τ₁))) ≠
        star (placeOfEmb (p := p) (ιₚ.comp (Φ τ₂))) := fun h ↦
      hτ_ne (h_inj_emb (star_injective h))
    exact Ideal.isCoprime_iff_sup_eq.2 ((star (placeOfEmb (p := p) (ιₚ.comp (Φ τ₁)))).isMaximal.coprime_of_ne
      (star (placeOfEmb (p := p) (ιₚ.comp (Φ τ₂)))).isMaximal
      (fun h ↦ hne_pl (IsDedekindDomain.HeightOneSpectrum.ext h)))
  have hcop_q : starIdeal I_A ⊔ I_q = ⊤ := by
    have hp_star : (p : 𝓞 (P.E s)) ∈ starIdeal I_A := by
      rw [mem_starIdeal_iff]
      have hst : star (p : 𝓞 (P.E s)) = (p : 𝓞 (P.E s)) := by simp
      rw [hst]
      exact hp_IA
    have hq_mem : (q : 𝓞 (P.E s)) ∈ I_q := Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
    have hcop_nat : IsCoprime (p : ℤ) (q : ℤ) :=
      (Nat.coprime_primes hp.out hq_pr).2 hp_ne_q |>.isCoprime
    obtain ⟨a, b, hab⟩ := hcop_nat
    rw [eq_top_iff_one]
    have h1 : ((a : 𝓞 (P.E s)) * (p : 𝓞 (P.E s))) + ((b : 𝓞 (P.E s)) * (q : 𝓞 (P.E s))) = 1 := by
      exact_mod_cast hab
    rw [← h1]
    exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mul_mem_left _ _ hp_star))
      (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ hq_mem))
  rw [← hprod, ← Ideal.isCoprime_iff_sup_eq]
  exact (IsCoprime.mul_right (Ideal.isCoprime_iff_sup_eq.2 hcop_A)
    (Ideal.isCoprime_iff_sup_eq.2 hcop_B)).mul_right (Ideal.isCoprime_iff_sup_eq.2 hcop_q)

/-- **Refined uniform rational approximation modulo `βE • stdLattice`:**
strengthens `exists_levelSpan_approx_tameVacuumShift` so that `finiteImage γ - tameVacuumShift 𝔪 b`
lies in `(algebraMap E (𝔸f E) (βE : E)) • stdLattice E (Unit × Unit)`. -/
theorem exists_levelSpan_approx_tameVacuumShift_modBeta {E : Type} [Field E] [CMType E]
    [WeilData E] (𝔪 : Modulus E) (βE : 𝓞 E) (hne : βE ≠ 0)
    (h𝔪 : 𝔪.ideal = Ideal.span ({βE} : Set (𝓞 E)))
    (b : Unit × Unit → 𝔪.ResidueRing) :
    let W₁ := rankOneModel (E := E)
    ∃ γ : Unit × Unit → E,
      (∀ i, finiteImage γ i - tameVacuumShift 𝔪 b i ∈
        algebraMap E (𝔸f E) (βE : E) • (Ô E : Set (𝔸f E))) ∧
      finiteImage γ - tameVacuumShift 𝔪 b ∈ stdLattice E (Unit × Unit) ∧
      ((star βE : 𝓞 E) : E) • γ ∈ idealLattice E (Unit × Unit) ∧
      ∀ (a : ℂ) (φ : levelIndicatorSpan 𝔪),
        ratShift (-γ) (entireTheta (a • (φ : 𝒮 W₁))) =
          entireTheta (a • W₁.finHeisenbergOp (tameVacuumShift 𝔪 b) (φ : 𝒮 W₁)) := by
  classical
  intro W₁
  have hβ_ne : (βE : E) ≠ 0 := by exact_mod_cast hne
  let aE : 𝔸f E := algebraMap E (𝔸f E) (βE : E)
  let aE_inv : 𝔸f E := algebraMap E (𝔸f E) (βE : E)⁻¹
  have haE_mul : aE * aE_inv = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hβ_ne, map_one]
  have haE_inv_mul : aE_inv * aE = 1 := by
    rw [← map_mul, inv_mul_cancel₀ hβ_ne, map_one]
  have h_ind_fin (t : Matrix Unit Unit 𝔪.ResidueRing) : levelIndicator 𝔪 t ∈ W₁.finitePart := by
    dsimp only [levelIndicator]
    rw [modDatum_vacVector]
    exact schrodingerOp_mem_finitePart 𝔪.places _ vacElem_mem_finitePart
  have h_open : IsOpen {y : Unit × Unit → 𝔸f E |
      aE_inv • (y - tameVacuumShift 𝔪 b) ∈ stdLattice E (Unit × Unit) ∧
      ∀ t : Matrix Unit Unit 𝔪.ResidueRing,
        W₁.ϱ (finVec y) (levelIndicator 𝔪 t) =
          W₁.ϱ (finVec (tameVacuumShift 𝔪 b)) (levelIndicator 𝔪 t)} := by
    have h1 : IsOpen {y : Unit × Unit → 𝔸f E |
        aE_inv • (y - tameVacuumShift 𝔪 b) ∈ stdLattice E (Unit × Unit)} :=
      stdLattice.isOpen_stdLattice.preimage
        ((continuous_sub_right (tameVacuumShift 𝔪 b)).const_smul aE_inv)
    have h2 : IsOpen (⋂ t : Matrix Unit Unit 𝔪.ResidueRing,
        {y : Unit × Unit → 𝔸f E |
          W₁.ϱ (finVec y) (levelIndicator 𝔪 t) =
            W₁.ϱ (finVec (tameVacuumShift 𝔪 b)) (levelIndicator 𝔪 t)}) :=
      isOpen_iInter_of_finite fun t ↦ (isLocallyConstant_rho_finVec (h_ind_fin t)).isOpen_fiber _
    convert h1.inter h2 using 1
    ext y
    simp
  obtain ⟨γ, hγ_scaled, hγ_ind⟩ :=
    denseRange_finiteImage.exists_mem_open h_open ⟨tameVacuumShift 𝔪 b, by simp⟩
  have hγ_modBeta : ∀ i, finiteImage γ i - tameVacuumShift 𝔪 b i ∈ aE • (Ô E : Set (𝔸f E)) := by
    intro i
    refine ⟨aE_inv * (finiteImage γ i - tameVacuumShift 𝔪 b i), hγ_scaled i, ?_⟩
    change aE * (aE_inv * (finiteImage γ i - tameVacuumShift 𝔪 b i)) = _
    rw [← mul_assoc, haE_mul, one_mul]
  have hγ_diff : finiteImage γ - tameVacuumShift 𝔪 b ∈ stdLattice E (Unit × Unit) := by
    intro i
    obtain ⟨z, hz, hzeq⟩ := hγ_modBeta i
    change finiteImage γ i - tameVacuumShift 𝔪 b i ∈ Ô E
    rw [← hzeq]
    exact mul_mem (coe_mem_Ô βE) hz
  have hγ_cleared : ((star βE : 𝓞 E) : E) • γ ∈ idealLattice E (Unit × Unit) := by
    have hβ : (⟨aE, coe_mem_Ô βE⟩ : Ô E) ∈
        Ideal.map (algebraMap (𝓞 E) (Ô E)) 𝔪.ideal := by
      rw [h𝔪, Ideal.map_span, Set.image_singleton]
      exact Ideal.subset_span (Set.mem_singleton _)
    have hquot := (𝔪.reduction_eq_zero_iff_generator_inv_mul_mem _).mp (𝔪.reduction_eq_zero_iff.mpr hβ)
    have hw : star aE • tameVacuumShift 𝔪 b ∈ stdLattice E (Unit × Unit) := by
      intro i
      let u := (𝔪.reduction_surjective (b i)).choose
      have hi := star_mem_Ô (mul_mem (mul_mem (idem_mem_Ô 𝔪.places) hquot) u.2)
      change star aE * star (idem 𝔪.places * (𝔪.generator⁻¹.val * u.val)) ∈ Ô E
      convert hi using 1
      simp only [star_mul']
      ring
    have hsum := add_mem (stdLattice.smul_mem_stdLattice (star_mem_Ô (coe_mem_Ô βE)) hγ_diff) hw
    rw [mem_idealLattice, map_smul, ← algebraMap_smul (𝔸f E)]
    have hst : algebraMap E (𝔸f E) ((star βE : 𝓞 E) : E) = star aE := by
      rw [New.coe_star_ringOfIntegers]
      exact (star_algebraMap_finAdele (βE : E)).symm
    rw [hst]
    simpa only [aE, smul_sub, sub_add_cancel] using hsum
  have h_rho_eq (φ : levelIndicatorSpan 𝔪) :
      W₁.ϱ (finVec (finiteImage γ)) (φ : 𝒮 W₁) =
        W₁.finHeisenbergOp (tameVacuumShift 𝔪 b) (φ : 𝒮 W₁) := by
    have h_iso : star (tameVacuumShift 𝔪 b) ⬝ᵥ tameVacuumShift 𝔪 b = 0 :=
      star_tameVacuumShift_dotProduct_eq_zero 𝔪 b b
    rw [W₁.finHeisenbergOp_eq_rho_of_dotProduct_self_eq_zero h_iso]
    let L₁ : levelIndicatorSpan 𝔪 →ₗ[ℂ] 𝒮 W₁ :=
      (W₁.ϱ (finVec (finiteImage γ))).toLinearMap.comp (levelIndicatorSpan 𝔪).subtype
    let L₂ : levelIndicatorSpan 𝔪 →ₗ[ℂ] 𝒮 W₁ :=
      (W₁.ϱ (finVec (tameVacuumShift 𝔪 b))).toLinearMap.comp (levelIndicatorSpan 𝔪).subtype
    have hL : L₁ = L₂ := (levelIndicatorBasis 𝔪).ext fun t ↦ by
      change W₁.ϱ (finVec (finiteImage γ)) ((levelIndicatorBasis 𝔪 t : levelIndicatorSpan 𝔪) : 𝒮 W₁) =
        W₁.ϱ (finVec (tameVacuumShift 𝔪 b)) ((levelIndicatorBasis 𝔪 t : levelIndicatorSpan 𝔪) : 𝒮 W₁)
      rw [levelIndicatorBasis_apply]
      exact hγ_ind t
    exact congrArg (fun f : levelIndicatorSpan 𝔪 →ₗ[ℂ] 𝒮 W₁ ↦ f φ) hL
  refine ⟨γ, hγ_modBeta, hγ_diff, hγ_cleared, fun a φ ↦ ?_⟩
  rw [← h_rho_eq φ]
  have hsmul : a • W₁.ϱ (finVec (finiteImage γ)) (φ : 𝒮 W₁) =
      W₁.ϱ (finVec (finiteImage γ)) (a • (φ : 𝒮 W₁)) := (map_smul _ _ _).symm
  rw [hsmul, W₁.entireTheta_rho]

/-- Helper: if `c : 𝓞 E` has `algebraMap (𝓞 E) 𝔪.ResidueRing (star c) * b i = 0` for all `i`,
then `(c : E) • γ ∈ idealLattice` for every rational vector `γ` with
`finiteImage γ - tameVacuumShift 𝔪 b ∈ stdLattice`. -/
lemma smul_mem_idealLattice_of_star_kills_residue {E : Type} [Field E] [CMType E] [WeilData E]
    (𝔪 : Modulus E) (b : Unit × Unit → 𝔪.ResidueRing) (c : 𝓞 E)
    (hkill : ∀ i, 𝔪.reduction ⟨algebraMap E (𝔸f E) ((star c : 𝓞 E) : E), coe_mem_Ô (star c)⟩ * b i = 0)
    {γ : Unit × Unit → E} (hdiff : finiteImage γ - tameVacuumShift 𝔪 b ∈ stdLattice E (Unit × Unit)) :
    ((c : 𝓞 E) : E) • γ ∈ idealLattice E (Unit × Unit) := by
  let cA : 𝔸f E := algebraMap E (𝔸f E) (c : E)
  have hst : star cA = algebraMap E (𝔸f E) ((star c : 𝓞 E) : E) := by
    rw [New.coe_star_ringOfIntegers]
    exact star_algebraMap_finAdele (c : E)
  have hw : cA • tameVacuumShift 𝔪 b ∈ stdLattice E (Unit × Unit) := by
    intro i
    let u : Ô E := (𝔪.reduction_surjective (b i)).choose
    have hu : 𝔪.reduction u = b i := (𝔪.reduction_surjective (b i)).choose_spec
    have h0 : 𝔪.reduction (⟨star cA, star_mem_Ô (coe_mem_Ô c)⟩ * u) = 0 := by
      rw [map_mul, hu]
      simpa only [hst] using hkill i
    have hquot : 𝔪.generator⁻¹.val * ((⟨star cA, star_mem_Ô (coe_mem_Ô c)⟩ * u : Ô E) : 𝔸f E) ∈ Ô E :=
      (𝔪.reduction_eq_zero_iff_generator_inv_mul_mem _).mp h0
    have hi := star_mem_Ô (mul_mem (idem_mem_Ô 𝔪.places) hquot)
    change cA * star (idem 𝔪.places * (𝔪.generator⁻¹.val * u.val)) ∈ Ô E
    convert hi using 1
    simp only [Subring.coe_mul, star_mul', star_star]
    ring
  have hsum := add_mem (stdLattice.smul_mem_stdLattice (coe_mem_Ô c) hdiff) hw
  rw [mem_idealLattice, map_smul, ← algebraMap_smul (𝔸f E)]
  simpa only [cA, smul_sub, sub_add_cancel] using hsum

/-- Helper: if `r ∈ idealLattice` satisfies `idem 𝔪.places * (𝔪.generator⁻¹.val * finiteImage r i) ∈ Ô E`
for all `i`, then `ratPhase r (-γ_s) = 1` for EVERY `γ_s` approximating `tameVacuumShift 𝔪 s`
modulo `stdLattice`, and hence `ratShift r` acts as a SINGLE unit scalar `(a_r : Oˣ)` on the ENTIRE
`levelIndicatorSpan 𝔪`! -/
lemma exists_unit_ratShift_eq_smul_on_levelSpan {E : Type} [Field E] [CMType E] [WeilData E]
    {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (𝔪 : Modulus E) (r : idealLattice E (Unit × Unit))
    (hr_beta : ∀ i, idem 𝔪.places * (𝔪.generator⁻¹.val * finiteImage r.1 i) ∈ Ô E) :
    let W₁ := rankOneModel (E := E)
    ∃ u_r : (embValRing (p := p))ˣ, ∀ (a : ℂ) (φ : levelIndicatorSpan 𝔪),
      ratShift r.1 (entireTheta (a • (φ : 𝒮 W₁))) =
        algebraMap (embValRing (p := p)) ℂ u_r • entireTheta (a • (φ : 𝒮 W₁)) := by
  classical
  intro W₁
  let sc : ℂ := (stdLattice.semichar (finiteImage r.1))⁻¹
  obtain ⟨m_s, hm_s, hm_pow₀⟩ := (stdLattice.isOfFinOrder_semichar (finiteImage r.1)).exists_pow_eq_one
  have hm_pow : sc ^ m_s = 1 := by
    dsimp only [sc]
    rw [inv_pow, hm_pow₀, inv_one]
  have hsc_norm : ‖ιₚ sc‖ = 1 := by
    have hpow1 : ‖ιₚ sc‖ ^ m_s = (1 : ℝ) ^ m_s := by
      rw [one_pow, ← norm_pow, ← map_pow, hm_pow, map_one, norm_one]
    exact (pow_left_strictMonoOn₀ hm_s.ne').injOn (Set.mem_Ici.2 (norm_nonneg _))
      (Set.mem_Ici.2 zero_le_one) hpow1
  have hsc_ne : sc ≠ 0 := by
    intro h0
    rw [h0, map_zero, norm_zero] at hsc_norm
    exact zero_ne_one hsc_norm
  let u_r : (embValRing (p := p))ˣ :=
    ⟨⟨sc, hsc_norm.le⟩, ⟨sc⁻¹, by change ‖ιₚ sc⁻¹‖ ≤ 1; rw [map_inv₀, norm_inv, hsc_norm, inv_one]⟩,
      Subtype.ext (mul_inv_cancel₀ hsc_ne), Subtype.ext (inv_mul_cancel₀ hsc_ne)⟩
  have hu_r : ∀ t : Unit × Unit → E,
      ratShift r.1 (ratShift t (entireTheta W₁.vacElem)) =
        (algebraMap (embValRing (p := p)) ℂ u_r * ratPhase r.1 t) •
          ratShift t (entireTheta W₁.vacElem) := by
    have h := W₁.isThetaFunction_vacElem.signedShift_eq r.1 r.2
    rw [signedShift_apply] at h
    have hx : sc • entireTheta W₁.vacElem = ratShift r.1 (entireTheta W₁.vacElem) := by
      conv_lhs => rw [← h, smul_smul, inv_mul_cancel₀ (by
        intro h0; exact hsc_ne (by simp [sc, h0])), one_smul]
    intro t
    rw [ratShift_comm, ← hx, map_smul, smul_smul]
    congr 1
    change ratPhase r.1 t * sc = sc * ratPhase r.1 t
    ring
  refine ⟨u_r, fun a φ ↦ ?_⟩
  have h_on_tr (b : Unit × Unit → 𝔪.ResidueRing) :
      ratShift r.1 (entireTheta (W₁.finHeisenbergOp (tameVacuumShift 𝔪 b) W₁.vacElem)) =
        algebraMap (embValRing (p := p)) ℂ u_r •
          entireTheta (W₁.finHeisenbergOp (tameVacuumShift 𝔪 b) W₁.vacElem) := by
    let γ_b := tameRepresentative (stdSpace E Unit) (stdSpace E Unit) 𝔪 b
    have hdiff_b : finiteImage γ_b - tameVacuumShift 𝔪 b ∈ stdLattice E (Unit × Unit) :=
      (exists_finiteImage_approx ((stdSpace E Unit).hom (stdSpace E Unit)).vacElem_mem_finitePart
        (tameVacuumShift 𝔪 b)).choose_spec.1
    have htr_eq : entireTheta (W₁.finHeisenbergOp (tameVacuumShift 𝔪 b) W₁.vacElem) =
        ratShift (-γ_b) (entireTheta W₁.vacElem) := by
      have h_iso : star (tameVacuumShift 𝔪 b) ⬝ᵥ tameVacuumShift 𝔪 b = 0 :=
        star_tameVacuumShift_dotProduct_eq_zero 𝔪 b b
      rw [W₁.finHeisenbergOp_eq_rho_of_dotProduct_self_eq_zero h_iso]
      have h2 : W₁.ϱ (finVec (tameVacuumShift 𝔪 b)) W₁.vacElem =
          W₁.ϱ (finVec (finiteImage γ_b)) W₁.vacElem :=
        ((exists_finiteImage_approx ((stdSpace E Unit).hom (stdSpace E Unit)).vacElem_mem_finitePart
          (tameVacuumShift 𝔪 b)).choose_spec.2).symm
      rw [h2, W₁.entireTheta_rho]
    rw [htr_eq, hu_r (-γ_b)]
    have hphase_one : ratPhase r.1 (-γ_b) = 1 := by
      rw [ratPhase_eq, map_neg, star_neg, neg_dotProduct]
      have hmem : -(star (finiteImage γ_b) ⬝ᵥ finiteImage r.1) ∈ Ô E := by
        refine neg_mem ?_
        have hsplit : star (finiteImage γ_b) ⬝ᵥ finiteImage r.1 =
            star (finiteImage γ_b - tameVacuumShift 𝔪 b) ⬝ᵥ finiteImage r.1 +
              star (tameVacuumShift 𝔪 b) ⬝ᵥ finiteImage r.1 := by
          rw [star_sub, sub_dotProduct, sub_add_cancel]
        rw [hsplit]
        refine add_mem ?_ ?_
        · exact sum_mem fun i _ ↦
            mul_mem (star_mem_Ô (hdiff_b i)) (mem_idealLattice.1 r.2 i)
        · refine sum_mem fun i _ ↦ ?_
          change star (star (idem 𝔪.places * (𝔪.generator⁻¹.val *
            ((𝔪.reduction_surjective (b i)).choose : 𝔸f E)))) * finiteImage r.1 i ∈ Ô E
          rw [star_star]
          have hrearr : idem 𝔪.places * (𝔪.generator⁻¹.val *
              ((𝔪.reduction_surjective (b i)).choose : 𝔸f E)) * finiteImage r.1 i =
              (idem 𝔪.places * (𝔪.generator⁻¹.val * finiteImage r.1 i)) *
                ((𝔪.reduction_surjective (b i)).choose : 𝔸f E) := by
            calc idem 𝔪.places * (𝔪.generator⁻¹.val *
                  ((𝔪.reduction_surjective (b i)).choose : 𝔸f E)) * finiteImage r.1 i
                = idem 𝔪.places * (𝔪.generator⁻¹.val *
                    (((𝔪.reduction_surjective (b i)).choose : 𝔸f E) * finiteImage r.1 i)) := by
                  simp only [mul_assoc]
              _ = idem 𝔪.places * (𝔪.generator⁻¹.val *
                    (finiteImage r.1 i * ((𝔪.reduction_surjective (b i)).choose : 𝔸f E))) := by
                  rw [mul_comm ((𝔪.reduction_surjective (b i)).choose : 𝔸f E)]
              _ = _ := by simp only [mul_assoc]
          rw [hrearr]
          exact mul_mem (hr_beta i) (𝔪.reduction_surjective (b i)).choose.2
      exact stdLattice.selfDualAddChar_eq_one_of_mem hmem
    rw [hphase_one, mul_one]
  have h_on_ind (t : Matrix Unit Unit 𝔪.ResidueRing) :
      ratShift r.1 (entireTheta (levelIndicator 𝔪 t)) =
        algebraMap (embValRing (p := p)) ℂ u_r • entireTheta (levelIndicator 𝔪 t) := by
    have h_card_ne : (Fintype.card (Unit × Unit → 𝔪.ResidueRing) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.2 Fintype.card_ne_zero
    have h_inv_ind :
        ∑ b : Unit × Unit → 𝔪.ResidueRing,
            𝔪.primAddChar (-(matrixToVec t ⬝ᵥ b)) • W₁.finHeisenbergOp (tameVacuumShift 𝔪 b) W₁.vacElem =
          (Fintype.card (Unit × Unit → 𝔪.ResidueRing) : ℂ) • levelIndicator 𝔪 t := by
      have h_tr_eq (b : Unit × Unit → 𝔪.ResidueRing) :
          W₁.finHeisenbergOp (tameVacuumShift 𝔪 b) W₁.vacElem =
            ∑ t' : Matrix Unit Unit 𝔪.ResidueRing,
              𝔪.primAddChar (matrixToVec t' ⬝ᵥ b) • levelIndicator 𝔪 t' := by
        rw [tameVacuumTranslate_eq_modDatum, modDatum_eq_sum]; rfl
      simp_rw [h_tr_eq, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      have h_inner (t' : Matrix Unit Unit 𝔪.ResidueRing) :
          ∑ b : Unit × Unit → 𝔪.ResidueRing,
              (𝔪.primAddChar (-(matrixToVec t ⬝ᵥ b)) * 𝔪.primAddChar (matrixToVec t' ⬝ᵥ b)) •
                levelIndicator 𝔪 t' =
            (if t' = t then (Fintype.card (Unit × Unit → 𝔪.ResidueRing) : ℂ) else 0) •
              levelIndicator 𝔪 t' := by
        rw [← Finset.sum_smul]
        congr 1
        have h_eq (b : Unit × Unit → 𝔪.ResidueRing) :
            𝔪.primAddChar (-(matrixToVec t ⬝ᵥ b)) * 𝔪.primAddChar (matrixToVec t' ⬝ᵥ b) =
              𝔪.primAddChar ((matrixToVec t' - matrixToVec t) ⬝ᵥ b) := by
          rw [← AddChar.map_add_eq_mul, sub_dotProduct, sub_eq_add_neg, add_comm]
        simp_rw [h_eq]
        rw [sum_addChar_dotProduct 𝔪.isPrimitive_primAddChar]
        have hiff : matrixToVec t' - matrixToVec t = 0 ↔ t' = t := by
          rw [sub_eq_zero]
          exact ⟨fun h ↦ by ext i j; exact congrFun h (i, j), fun h ↦ by rw [h]⟩
        simp only [hiff, apply_ite Nat.cast, Nat.cast_zero]
      simp_rw [h_inner]
      rw [Finset.sum_eq_single t]
      · simp
      · intro t' _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ t) h
    have h_ind_eq : levelIndicator 𝔪 t =
        (Fintype.card (Unit × Unit → 𝔪.ResidueRing) : ℂ)⁻¹ •
          ∑ b : Unit × Unit → 𝔪.ResidueRing,
            𝔪.primAddChar (-(matrixToVec t ⬝ᵥ b)) •
              W₁.finHeisenbergOp (tameVacuumShift 𝔪 b) W₁.vacElem := by
      rw [h_inv_ind, inv_smul_smul₀ h_card_ne]
    rw [h_ind_eq, ← W₁.entireThetaHom_apply, map_smul, map_sum]
    simp_rw [map_smul, W₁.entireThetaHom_apply]
    rw [map_sum, smul_comm]
    congr 1
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [map_smul, h_on_tr b, smul_comm]
  -- Extend by ℂ-linearity from `levelIndicatorBasis 𝔪` to arbitrary `a • φ`.
  let T₁ : levelIndicatorSpan 𝔪 →ₗ[ℂ] ((InfinitePlace E × (Unit × Unit) → ℂ) → ℂ) :=
    (ratShift r.1).comp (W₁.entireThetaHom.comp (levelIndicatorSpan 𝔪).subtype)
  let T₂ : levelIndicatorSpan 𝔪 →ₗ[ℂ] ((InfinitePlace E × (Unit × Unit) → ℂ) → ℂ) :=
    (algebraMap (embValRing (p := p)) ℂ u_r) • (W₁.entireThetaHom.comp (levelIndicatorSpan 𝔪).subtype)
  have hT : T₁ = T₂ := (levelIndicatorBasis 𝔪).ext fun s ↦ by
    change ratShift r.1 (entireTheta ((levelIndicatorBasis 𝔪 s : levelIndicatorSpan 𝔪) : 𝒮 W₁)) =
      algebraMap (embValRing (p := p)) ℂ u_r •
        entireTheta ((levelIndicatorBasis 𝔪 s : levelIndicatorSpan 𝔪) : 𝒮 W₁)
    rw [levelIndicatorBasis_apply]
    exact h_on_ind s
  have hφ := congrArg (fun f : levelIndicatorSpan 𝔪 →ₗ[ℂ] _ ↦ f (a • φ)) hT
  simpa only [T₁, T₂, LinearMap.comp_apply, LinearMap.smul_apply, Submodule.subtype_apply,
    Submodule.coe_smul_of_tower, W₁.entireThetaHom_apply] using hφ

private lemma exists_unit_ratShift_wildShift_eq {E : Type} [Field E] [CMType E] [WeilData E]
    {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (𝔪 : Modulus E) (βE u_c : 𝓞 E) (h𝔪 : 𝔪.ideal = Ideal.span ({βE} : Set (𝓞 E)))
    (b : Unit × Unit → 𝔪.ResidueRing) (γ : Unit × Unit → E)
    (hγ_modBeta : ∀ i, finiteImage γ i - tameVacuumShift 𝔪 b i ∈
      algebraMap E (𝔸f E) (βE : E) • (Ô E : Set (𝔸f E)))
    (hγ_u : ((u_c : 𝓞 E) : E) • γ ∈ idealLattice E (Unit × Unit))
    (hγ_act : ∀ (a_sc : ℂ) (φ : levelIndicatorSpan 𝔪),
      ratShift (-γ) (entireTheta (a_sc • (φ : 𝒮 (rankOneModel (E := E))))) =
        entireTheta (a_sc • (rankOneModel (E := E)).finHeisenbergOp (tameVacuumShift 𝔪 b)
          (φ : 𝒮 (rankOneModel (E := E))))) :
    ∃ u : (embValRing (p := p))ˣ, ∀ (a_sc : ℂ) (φ φ' : levelIndicatorSpan 𝔪),
      (rankOneModel (E := E)).finHeisenbergOp (tameVacuumShift 𝔪 b)
          (φ : 𝒮 (rankOneModel (E := E))) = (φ' : 𝒮 (rankOneModel (E := E))) →
      ratShift (-γ + ((u_c : 𝓞 E) : E) • γ) (entireTheta (a_sc • (φ : 𝒮 (rankOneModel (E := E))))) =
        algebraMap (embValRing (p := p)) ℂ u •
          entireTheta (a_sc • (φ' : 𝒮 (rankOneModel (E := E)))) := by
  let O := embValRing (p := p)
  let r_h : idealLattice E (Unit × Unit) := ⟨((u_c : 𝓞 E) : E) • γ, hγ_u⟩
  have hr_beta (i : Unit × Unit) :
      idem 𝔪.places * (𝔪.generator⁻¹.val * finiteImage r_h.1 i) ∈ Ô E := by
    obtain ⟨z_i, hz_i, hzeq⟩ := hγ_modBeta i
    have hidem_tame : idem 𝔪.places * tameVacuumShift 𝔪 b i = 0 := by
      have h0 : idem 𝔪.places * star (idem 𝔪.places) = 0 :=
        idem_mul_star 𝔪.isConjDisjoint_places
      have h_tame : tameVacuumShift 𝔪 b i =
          star (idem 𝔪.places) * star (𝔪.generator⁻¹.val * ((𝔪.reduction_surjective (b i)).choose : 𝔸f E)) := by
        change star (idem 𝔪.places * (𝔪.generator⁻¹.val * ((𝔪.reduction_surjective (b i)).choose : 𝔸f E))) = _
        exact star_mul' _ _
      rw [h_tame, ← mul_assoc, h0, zero_mul]
    have hzeq' : algebraMap E (𝔸f E) (βE : E) * z_i = finiteImage γ i - tameVacuumShift 𝔪 b i := hzeq
    have h_id_γ : idem 𝔪.places * finiteImage γ i =
        algebraMap E (𝔸f E) (βE : E) * (idem 𝔪.places * z_i) := by
      have h1 : idem 𝔪.places * finiteImage γ i = idem 𝔪.places * (algebraMap E (𝔸f E) (βE : E) * z_i) := by
        rw [hzeq', mul_sub, hidem_tame, sub_zero]
      rw [h1, mul_left_comm]
    have hβ_mem : (⟨algebraMap E (𝔸f E) (βE : E), coe_mem_Ô βE⟩ : Ô E) ∈
        Ideal.map (algebraMap (𝓞 E) (Ô E)) 𝔪.ideal := by
      rw [h𝔪, Ideal.map_span, Set.image_singleton]
      exact Ideal.subset_span (Set.mem_singleton _)
    have hquot :=
      (𝔪.reduction_eq_zero_iff_generator_inv_mul_mem _).mp (𝔪.reduction_eq_zero_iff.mpr hβ_mem)
    have hfr : finiteImage r_h.1 i = algebraMap E (𝔸f E) ((u_c : 𝓞 E) : E) * finiteImage γ i :=
      finiteImage_smul_apply γ ((u_c : 𝓞 E) : E) i
    have h_comm4 : ∀ x y z w : 𝔸f E, x * (y * (z * w)) = z * (y * (x * w)) := fun x y z w ↦ by
      rw [mul_left_comm x y, mul_left_comm x z, mul_left_comm y z]
    have h_eq_r : idem 𝔪.places * (𝔪.generator⁻¹.val * finiteImage r_h.1 i) =
        algebraMap E (𝔸f E) ((u_c : 𝓞 E) : E) *
          ((𝔪.generator⁻¹.val * algebraMap E (𝔸f E) (βE : E)) * (idem 𝔪.places * z_i)) := by
      rw [hfr, h_comm4, h_id_γ, ← mul_assoc (𝔪.generator⁻¹.val)]
    rw [h_eq_r]
    exact mul_mem (coe_mem_Ô u_c) (mul_mem hquot (mul_mem (idem_mem_Ô 𝔪.places) hz_i))
  obtain ⟨u_r, hu_r⟩ := exists_unit_ratShift_eq_smul_on_levelSpan (p := p) 𝔪 r_h hr_beta
  let coc : ℂ := exp (Real.pi * I * ratRiemannForm (-γ) r_h.1)
  have hcoc_fin : IsOfFinOrder coc := by
    have hce : coc = stdLattice.selfDualAddChar E
        (stdLattice.half * star (finiteImage r_h.1) ⬝ᵥ finiteImage (-γ)) :=
      exp_ratRiemannForm (-γ) r_h.1
    rw [hce, stdLattice.selfDualAddChar_apply]
    exact isOfFinOrder_ψf _
  obtain ⟨m_c, hm_c, hm_pow⟩ := hcoc_fin.exists_pow_eq_one
  have hcoc_norm : ‖ιₚ coc‖ = 1 := by
    have hpow1 : ‖ιₚ coc‖ ^ m_c = (1 : ℝ) ^ m_c := by
      rw [one_pow, ← norm_pow, ← map_pow, hm_pow, map_one, norm_one]
    exact (pow_left_strictMonoOn₀ hm_c.ne').injOn (Set.mem_Ici.2 (norm_nonneg _))
      (Set.mem_Ici.2 zero_le_one) hpow1
  have hcoc_ne : coc ≠ 0 := Complex.exp_ne_zero _
  let u_coc : Oˣ :=
    ⟨⟨coc, hcoc_norm.le⟩, ⟨coc⁻¹, by change ‖ιₚ coc⁻¹‖ ≤ 1; rw [map_inv₀, norm_inv, hcoc_norm, inv_one]⟩,
      Subtype.ext (mul_inv_cancel₀ hcoc_ne), Subtype.ext (inv_mul_cancel₀ hcoc_ne)⟩
  refine ⟨u_coc * u_r, fun a_sc φ φ' hφ' ↦ ?_⟩
  have h_rr := ratShift_ratShift (F := entireTheta (a_sc • (φ : 𝒮 (rankOneModel (E := E)))))
    r_h.1 (-γ)
  have h_mul_inv : coc * exp (Real.pi * I * ratRiemannForm r_h.1 (-γ)) = 1 := by
    dsimp only [coc]
    rw [← exp_add, ratRiemannForm_swap (-γ) r_h.1, Complex.ofReal_neg]
    have : Real.pi * I * ratRiemannForm (-γ) r_h.1 +
        Real.pi * I * -ratRiemannForm (-γ) r_h.1 = 0 := by ring
    rw [this, exp_zero]
  have h_inv_rr : ratShift (-γ + r_h.1) (entireTheta (a_sc • (φ : 𝒮 (rankOneModel (E := E))))) =
      coc • ratShift r_h.1 (ratShift (-γ) (entireTheta (a_sc • (φ : 𝒮 (rankOneModel (E := E)))))) := by
    rw [add_comm (-γ) r_h.1, h_rr, smul_smul, h_mul_inv, one_smul]
  change ratShift (-γ + r_h.1) _ = _
  rw [h_inv_rr, hγ_act a_sc φ, hφ', hu_r a_sc φ', smul_smul]
  have hu_coc : algebraMap O ℂ (u_coc : O) = coc := rfl
  rw [Units.val_mul, map_mul, hu_coc]

/-- **Canonical `P_wild` Integral & Special-Fibre Kernel Homomorphism + Exact `P_wild`-Shift Lift:**
given a principal modulus `𝔪.ideal = Ideal.span {βE}`, CRT equivalence
`e : 𝔪.ResidueRing ≃+* (R_P × R_C) × R_B`, an ideal `I_A ⊆ 𝓞 E` with `starIdeal I_A ⊔ (βE) = ⊤`
whose `star` kills `e.symm ((a, 0), 0)` in `𝔪.ResidueRing` (satisfied unconditionally for every
mixed/pure row by `mixedRow_level_factorization` + `isCoprime_starIdeal_levelWildIdeal_span_beta`!),
constructs:
1. the canonical `O`-integral additive group hom `z_int : Additive (Multiplicative R_P) →+ (𝟙_ _ ⟶ A)`
   (independent of rational approximations, injective on `A`, killed by every `c ∈ starIdeal I_A`),
2. its special-fibre reduction `z_fib : Additive (Multiplicative R_P) →+ (𝟙_ _ ⟶ F)` via
   `h_gb.pullSection` (with `(translation (z_fib a)).left ≫ p_fib.left = p_fib.left ≫ (translation (z_int a)).left`),
3. for EVERY `h : Multiplicative R_P`, an integral translation lift `Ψ_h : End O (K_line.H0 O)` AT
   `z_int (Additive.ofMul h)` acting on ALL of `levelIndicatorSpan 𝔪` as
   `(unit) • B_crt.action ((h, 1), 1)`. -/
theorem exists_wildKernel_hom_and_pullback_shift {E : Type} [Field E] [CMType E] [WeilData E]
    {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (𝔪 : Modulus E) (βE : 𝓞 E) (hne : βE ≠ 0) (h𝔪 : 𝔪.ideal = Ideal.span ({βE} : Set (𝓞 E)))
    {R_P R_C R_B : Type} [CommRing R_P] [CommRing R_C] [CommRing R_B]
    [Fintype R_P] [Fintype R_C] [Fintype R_B]
    [DecidableEq R_P] [DecidableEq R_C] [DecidableEq R_B]
    (e : 𝔪.ResidueRing ≃+* (R_P × R_C) × R_B)
    (I_A : Ideal (𝓞 E))
    (hcop : starIdeal I_A ⊔ Ideal.span ({βE} : Set (𝓞 E)) = ⊤)
    (hkill_IA : ∀ (c : 𝓞 E), c ∈ starIdeal I_A → ∀ a : R_P,
      𝔪.reduction ⟨algebraMap E (𝔸f E) ((star c : 𝓞 E) : E), coe_mem_Ô (star c)⟩ *
        e.symm ((a, 0), 0) = 0)
    {I_K J_L : Type}
    {A : Over (Spec (CommRingCat.of (embValRing (p := p))))} [IsAbelianScheme A] [ModuleObj (𝓞 E) A]
    {F : Over (Spec (CommRingCat.of (ResidueField (embValRing (p := p)))))} [AddObj F] [ModuleObj (𝓞 E) F]
    {p_fib : (Over.map (specMap (residue (embValRing (p := p))))).obj F ⟶ A}
    (h_gb : IsGroupBaseChange (R := 𝓞 E) (specMap (residue (embValRing (p := p)))) p_fib)
    (U : Uniformisation A (InfinitePlace E × (Unit × Unit) → ℂ))
    (L : LineBundle A.left J_L) (K_line : LineBundle A.left I_K)
    (hΛ : U.lattice = realLattice E (Unit × Unit))
    (hpull : K_line.picClass = (L.pull (βE • 𝟙 A).left).picClass)
    (equivariant : ∀ (c : 𝓞 E) z, U.expMap (cmActionFock E (Unit × Unit) c z) = c • U.expMap z)
    (adjoint : ∀ x y : A ⟶ A, L.picClass.pairing x (βE • y) = L.picClass.pairing (star βE • x) y)
    {χ : (InfinitePlace E × (Unit × Unit) → ℂ) → ℂ}
    {θ : (InfinitePlace E × (Unit × Unit) → ℂ) → I_K → ℂ}
    (C_tc : HasThetaCoords U.lattice (atGeneric U.expMap) K_line
      (pullForm (cmActionFock E (Unit × Unit) βE) (fockForm _)) χ θ)
    (hχ : ∀ z ∈ U.lattice, IsOfFinOrder (χ z)) :
    let B_crt := crtWeilLevelBundle (p := p) 𝔪 e
    ∃ (z_int : Additive (Multiplicative R_P) →+ (𝟙_ (Over (Spec (CommRingCat.of (embValRing (p := p))))) ⟶ A))
      (z_fib : Additive (Multiplicative R_P) →+ (𝟙_ (Over (Spec (CommRingCat.of (ResidueField (embValRing (p := p)))))) ⟶ F)),
      (∀ a, z_fib a = h_gb.pullSection (z_int a)) ∧
      (∀ a, (translation (z_fib a)).left ≫ p_fib.left = p_fib.left ≫ (translation (z_int a)).left) ∧
      (∀ (m : ℕ), (m : 𝓞 E) ∈ starIdeal I_A → ∀ a, m • z_int a = 0 ∧ m • z_fib a = 0) ∧
      (∀ (h : Multiplicative R_P),
        ∃ (Ψ : Module.End (embValRing (p := p)) (K_line.H0 (embValRing (p := p))))
          (u : (embValRing (p := p))ˣ),
          IsTranslationLift K_line (z_int (Additive.ofMul h)) Ψ ∧
          ∀ (w : K_line.H0 (embValRing (p := p))) (a_sc : ℂ) (φ : levelIndicatorSpan 𝔪),
            thetaEval C_tc w = entireTheta (a_sc • (φ : 𝒮 (rankOneModel (E := E)))) ∘
              cmActionFock E (Unit × Unit) βE →
            thetaEval C_tc (Ψ w) =
              (algebraMap (embValRing (p := p)) ℂ u •
                entireTheta (a_sc • ((B_crt.action ((h, 1), 1) φ : levelIndicatorSpan 𝔪) :
                  𝒮 (rankOneModel (E := E))))) ∘
                cmActionFock E (Unit × Unit) βE) := by
  classical
  intro B_crt
  let O := embValRing (p := p)
  have h1_mem : (1 : 𝓞 E) ∈ starIdeal I_A ⊔ Ideal.span ({βE} : Set (𝓞 E)) := by rw [hcop]; trivial
  obtain ⟨u_c, hu_c, v_part, hv_part, huv_eq⟩ := Submodule.mem_sup.1 h1_mem
  obtain ⟨v_c, hv_eq⟩ := Ideal.mem_span_singleton.1 hv_part
  have huv : u_c + βE * v_c = 1 := by simpa only [hv_eq] using huv_eq
  let b_P (a : R_P) : Unit × Unit → 𝔪.ResidueRing := fun _ ↦ e.symm ((a, 0), 0)
  choose γ hγ_modBeta hγ_diff hγ_cleared hγ_act using
    fun a : R_P ↦ exists_levelSpan_approx_tameVacuumShift_modBeta 𝔪 βE hne h𝔪 (b_P a)
  have hγ_starIA (a : R_P) (c : 𝓞 E) (hc : c ∈ starIdeal I_A) :
      ((c : 𝓞 E) : E) • γ a ∈ idealLattice E (Unit × Unit) :=
    smul_mem_idealLattice_of_star_kills_residue 𝔪 (b_P a) c (fun _ ↦ hkill_IA c hc a) (hγ_diff a)
  let x_P (a : R_P) : Unit × Unit → E := ((v_c : 𝓞 E) : E) • (-γ a)
  have hx_starIA (a : R_P) (c : 𝓞 E) (hc : c ∈ starIdeal I_A) :
      ((c : 𝓞 E) : E) • x_P a ∈ idealLattice E (Unit × Unit) := by
    have hrearr : ((c : 𝓞 E) : E) • x_P a = -(((v_c : 𝓞 E) : E) • (((c : 𝓞 E) : E) • γ a)) := by
      ext i
      simp only [x_P, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
      ring
    rw [hrearr]
    exact neg_mem (smul_mem_idealLattice (coe_mem_Ô v_c) (hγ_starIA a c hc))
  have hβ_x_eq (a : R_P) : ((βE : 𝓞 E) : E) • x_P a = -γ a + ((u_c : 𝓞 E) : E) • γ a := by
    ext i
    simp only [x_P, Pi.smul_apply, Pi.neg_apply, Pi.add_apply, smul_eq_mul]
    have huvE : ((u_c : 𝓞 E) : E) + ((βE : 𝓞 E) : E) * ((v_c : 𝓞 E) : E) = 1 := by
      exact_mod_cast huv
    linear_combination -((γ a i) * huvE)
  have h_add_diff (a₁ a₂ : R_P) : x_P (a₁ + a₂) - (x_P a₁ + x_P a₂) ∈ idealLattice E (Unit × Unit) := by
    let d := x_P (a₁ + a₂) - (x_P a₁ + x_P a₂)
    have hd_u : ((u_c : 𝓞 E) : E) • d ∈ idealLattice E (Unit × Unit) := by
      dsimp only [d]
      rw [smul_sub, smul_add]
      exact sub_mem (hx_starIA (a₁ + a₂) u_c hu_c)
        (add_mem (hx_starIA a₁ u_c hu_c) (hx_starIA a₂ u_c hu_c))
    have hd_β : ((βE : 𝓞 E) : E) • d ∈ idealLattice E (Unit × Unit) := by
      have h_tame_add : tameVacuumShift 𝔪 (b_P (a₁ + a₂)) -
          (tameVacuumShift 𝔪 (b_P a₁) + tameVacuumShift 𝔪 (b_P a₂)) ∈
            stdLattice E (Unit × Unit) := by
        intro i
        let u12 : Ô E := (𝔪.reduction_surjective (b_P (a₁ + a₂) i)).choose
        let u1 : Ô E := (𝔪.reduction_surjective (b_P a₁ i)).choose
        let u2 : Ô E := (𝔪.reduction_surjective (b_P a₂ i)).choose
        have h0 : 𝔪.reduction (u12 - (u1 + u2)) = 0 := by
          rw [map_sub, map_add, (𝔪.reduction_surjective _).choose_spec,
            (𝔪.reduction_surjective _).choose_spec, (𝔪.reduction_surjective _).choose_spec]
          change e.symm ((a₁ + a₂, 0), 0) - (e.symm ((a₁, 0), 0) + e.symm ((a₂, 0), 0)) = 0
          rw [← map_add]
          simp [sub_self]
        have hq := (𝔪.reduction_eq_zero_iff_generator_inv_mul_mem _).mp h0
        have hi := star_mem_Ô (mul_mem (idem_mem_Ô 𝔪.places) hq)
        change star (idem 𝔪.places * (𝔪.generator⁻¹.val * u12.val)) -
          (star (idem 𝔪.places * (𝔪.generator⁻¹.val * u1.val)) +
            star (idem 𝔪.places * (𝔪.generator⁻¹.val * u2.val))) ∈ Ô E
        convert hi using 1
        change star (idem 𝔪.places * (𝔪.generator⁻¹.val * u12.val)) -
          (star (idem 𝔪.places * (𝔪.generator⁻¹.val * u1.val)) +
            star (idem 𝔪.places * (𝔪.generator⁻¹.val * u2.val))) =
          star (idem 𝔪.places * (𝔪.generator⁻¹.val * (u12.val - (u1.val + u2.val))))
        simp only [star_mul', star_sub, star_add, mul_sub, mul_add]
      have hγ_add : γ (a₁ + a₂) - (γ a₁ + γ a₂) ∈ idealLattice E (Unit × Unit) := by
        rw [mem_idealLattice, map_sub, map_add]
        have hre : finiteImage (γ (a₁ + a₂)) - (finiteImage (γ a₁) + finiteImage (γ a₂)) =
            (finiteImage (γ (a₁ + a₂)) - tameVacuumShift 𝔪 (b_P (a₁ + a₂))) -
              ((finiteImage (γ a₁) - tameVacuumShift 𝔪 (b_P a₁)) +
                (finiteImage (γ a₂) - tameVacuumShift 𝔪 (b_P a₂))) +
              (tameVacuumShift 𝔪 (b_P (a₁ + a₂)) -
                (tameVacuumShift 𝔪 (b_P a₁) + tameVacuumShift 𝔪 (b_P a₂))) := by abel
        rw [hre]
        exact add_mem (sub_mem (hγ_diff (a₁ + a₂)) (add_mem (hγ_diff a₁) (hγ_diff a₂))) h_tame_add
      have h_eq_d : ((βE : 𝓞 E) : E) • d =
          -(γ (a₁ + a₂) - (γ a₁ + γ a₂)) +
            ((u_c : 𝓞 E) : E) • (γ (a₁ + a₂) - (γ a₁ + γ a₂)) := by
        dsimp only [d]
        rw [smul_sub, smul_add, hβ_x_eq, hβ_x_eq, hβ_x_eq, smul_sub, smul_add]
        abel
      rw [h_eq_d]
      exact add_mem (neg_mem hγ_add) (smul_mem_idealLattice (coe_mem_Ô u_c) hγ_add)
    have hd_split : d = ((u_c : 𝓞 E) : E) • d + ((v_c : 𝓞 E) : E) • (((βE : 𝓞 E) : E) • d) := by
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have huvE : ((u_c : 𝓞 E) : E) + ((βE : 𝓞 E) : E) * ((v_c : 𝓞 E) : E) = 1 := by
        exact_mod_cast huv
      linear_combination -(d i * huvE)
    change d ∈ idealLattice E (Unit × Unit)
    rw [hd_split]
    exact add_mem hd_u (smul_mem_idealLattice (coe_mem_Ô v_c) hd_β)
  have h_zero_mem : x_P 0 ∈ idealLattice E (Unit × Unit) := by
    have h00 := h_add_diff 0 0
    have hsimp : x_P (0 + 0) - (x_P 0 + x_P 0) = -x_P 0 := by
      rw [add_zero, sub_eq_add_neg, neg_add, ← add_assoc, add_neg_cancel, zero_add]
    rw [hsimp, neg_mem_iff] at h00
    exact h00
  let z_int : Additive (Multiplicative R_P) →+ (𝟙_ (Over (Spec (CommRingCat.of O))) ⟶ A) :=
    { toFun := fun a ↦ U.expMap (realImage (x_P (Multiplicative.toAdd (Additive.toMul a))))
      map_zero' := by
        change U.expMap (realImage (x_P 0)) = 0
        exact (U.eq_zero_iff _).1 (hΛ ▸ mem_realLattice.2 ⟨x_P 0, h_zero_mem, rfl⟩)
      map_add' := fun a₁ a₂ ↦ by
        change U.expMap (realImage (x_P (Multiplicative.toAdd (Additive.toMul a₁) +
          Multiplicative.toAdd (Additive.toMul a₂)))) =
          U.expMap (realImage (x_P (Multiplicative.toAdd (Additive.toMul a₁)))) +
          U.expMap (realImage (x_P (Multiplicative.toAdd (Additive.toMul a₂))))
        rw [← map_add U.expMap, ← realImage_add, ← sub_eq_zero, ← map_sub]
        have hsub : realImage (x_P (Multiplicative.toAdd (Additive.toMul a₁) +
              Multiplicative.toAdd (Additive.toMul a₂))) -
            realImage (x_P (Multiplicative.toAdd (Additive.toMul a₁)) +
              x_P (Multiplicative.toAdd (Additive.toMul a₂))) =
            realImage (x_P (Multiplicative.toAdd (Additive.toMul a₁) +
              Multiplicative.toAdd (Additive.toMul a₂)) -
              (x_P (Multiplicative.toAdd (Additive.toMul a₁)) +
              x_P (Multiplicative.toAdd (Additive.toMul a₂)))) :=
          (map_sub (realImageHom (E := E) (n := Unit × Unit)) _ _).symm
        rw [hsub]
        exact (U.eq_zero_iff _).1 (hΛ ▸ mem_realLattice.2 ⟨_, h_add_diff _ _, rfl⟩) }
  let z_fib : Additive (Multiplicative R_P) →+
      (𝟙_ (Over (Spec (CommRingCat.of (ResidueField O)))) ⟶ F) :=
    h_gb.pullSection.toAddMonoidHom.comp z_int
  refine ⟨z_int, z_fib, fun _ ↦ rfl, fun a ↦ h_gb.translation_comp (z_int a), ?_, ?_⟩
  · intro m hm a
    have hm_int : m • z_int a = 0 := by
      change m • U.expMap (realImage (x_P (Multiplicative.toAdd (Additive.toMul a)))) = 0
      rw [← map_nsmul]
      have hns : m • realImage (x_P (Multiplicative.toAdd (Additive.toMul a))) =
          realImage (m • x_P (Multiplicative.toAdd (Additive.toMul a))) :=
        (map_nsmul (realImageHom (E := E) (n := Unit × Unit)) m _).symm
      rw [hns]
      refine (U.eq_zero_iff _).1 (hΛ ▸ mem_realLattice.2 ⟨m • x_P _, ?_, rfl⟩)
      have hcast : ((m : 𝓞 E) : E) = (m : E) := by simp
      simpa only [← Nat.cast_smul_eq_nsmul E, ← hcast] using hx_starIA _ (m : 𝓞 E) hm
    refine ⟨hm_int, ?_⟩
    change m • h_gb.pullSection.toAddMonoidHom (z_int a) = 0
    rw [← map_nsmul h_gb.pullSection.toAddMonoidHom, hm_int, map_zero]
  · intro h
    let a : R_P := Multiplicative.toAdd h
    let t_h : Unit × Unit → E := ((βE : 𝓞 E) : E) • x_P a
    have ht_cleared : ((star βE : 𝓞 E) : E) • t_h ∈ idealLattice E (Unit × Unit) := by
      dsimp only [t_h]
      rw [hβ_x_eq a, smul_add, smul_neg]
      exact add_mem (neg_mem (hγ_cleared a))
        (smul_mem_idealLattice (coe_mem_Ô (star βE)) (hγ_starIA a u_c hu_c))
    obtain ⟨Ψ, u_shift, hΨ_lift, hΨ_eval⟩ :=
      exists_pullback_shift U L K_line βE hne hΛ hpull equivariant adjoint C_tc hχ t_h ht_cleared
    have hβ_ne : ((βE : 𝓞 E) : E) ≠ 0 := by exact_mod_cast hne
    have hpt_eq : U.expMap (realImage (((βE : 𝓞 E) : E)⁻¹ • t_h)) = z_int (Additive.ofMul h) := by
      change U.expMap (realImage (((βE : 𝓞 E) : E)⁻¹ • (((βE : 𝓞 E) : E) • x_P a))) =
        U.expMap (realImage (x_P a))
      rw [inv_smul_smul₀ hβ_ne]
    rw [hpt_eq] at hΨ_lift
    obtain ⟨u_wild, hu_wild⟩ := exists_unit_ratShift_wildShift_eq (p := p) 𝔪 βE u_c h𝔪 (b_P a) (γ a)
      (hγ_modBeta a) (hγ_starIA a u_c hu_c) (hγ_act a)
    refine ⟨Ψ, u_shift * u_wild, hΨ_lift, fun w a_sc φ hw ↦ ?_⟩
    rw [hΨ_eval w _ hw]
    have ht_eq : t_h = -γ a + ((u_c : 𝓞 E) : E) • γ a := hβ_x_eq a
    rw [ht_eq, hu_wild a_sc φ (B_crt.action ((h, 1), 1) φ)
      (B_crt.coe_action_eq_finHeisenbergOp ((h, 1), 1) φ).symm]
    funext z
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, Units.val_mul, map_mul]
    ring

/-- **Automatic `G_line.action`-Permutation Theorem (ZERO phase/permutation hypotheses!):**
for ANY `p`-torsion group `P` (`∀ h : P, h ^ p = 1`), any integral-to-special-fibre translation
correspondence `hsq : (translation (z_fib (Additive.ofMul h))).left ≫ ι = ι ≫ (translation (z_int (Additive.ofMul h))).left`,
any family of integral weight sections `w : ((P × C) × B) → L.H0 O` shifted by integral translation
lifts `Ψ_h` up to units `u_h : Oˣ` (as produced unconditionally by
`exists_wildKernel_hom_and_pullback_shift`!), and ANY descended deck action
`action : P →* Module.End κ ((L.pull ι).H0 κ)` lifting `translation (z_fib (Additive.ofMul h))`,
if at least one section `w ((1, 1), z₀)` reduces nonzero on `F`, then `action h` **automatically**
permutes the reduced weight sections on the nose:
`action h (red (w ((a, y), z))) = red (w ((h * a, y), z))`! -/
theorem deckAction_perm_of_wildKernel {O κ I_K P C B : Type} [CommRing O] [IsLocalRing O]
    [Field κ] [CommGroup P] [CommGroup C]
    {p : ℕ} [hp : Fact p.Prime] [CharP κ p]
    {A : Over (Spec (CommRingCat.of O))} [AddObj A]
    {F : Over (Spec (CommRingCat.of κ))} [AddObj F]
    (ι : F.left ⟶ A.left) (ρ : O →+* κ) (cart : IsPullback ι F.hom A.hom (specMap ρ))
    (hF_const : HasConstFunctions F.hom)
    (L : LineBundle A.left I_K)
    (hp_P : ∀ h : P, h ^ p = 1)
    (z_int : Additive P →+ (𝟙_ (Over (Spec (CommRingCat.of O))) ⟶ A))
    (z_fib : Additive P →+ (𝟙_ (Over (Spec (CommRingCat.of κ))) ⟶ F))
    (hsq : ∀ a, (translation (z_fib a)).left ≫ ι = ι ≫ (translation (z_int a)).left)
    (w : ((P × C) × B) → L.H0 O)
    (hΨ : ∀ h : P, ∃ (Ψ : Module.End O (L.H0 O)) (u : Oˣ),
      IsTranslationLift L (z_int (Additive.ofMul h)) Ψ ∧
      ∀ (a : P) (y : C) (z : B), Ψ (w ((a, y), z)) = (u : O) • w ((h * a, y), z))
    (z₀ : B) (hz₀_red : pullSections ρ cart.w rfl (w ((1, 1), z₀)) ≠ 0)
    (action : P →* Module.End κ ((L.pull ι).H0 κ))
    (hlift : ∀ h, IsSectionLift (L.pull ι) (L.pull ι)
      (translation (z_fib (Additive.ofMul h))).left (action h)) :
    ∀ (h a : P) (y : C) (z : B),
      action h (pullSections ρ cart.w rfl (w ((a, y), z))) =
        pullSections ρ cart.w rfl (w ((h * a, y), z)) := by
  let red : L.H0 O →ₛₗ[ρ] (L.pull ι).H0 κ := pullSections ρ cart.w rfl
  have : ExpChar κ p := ExpChar.prime hp.out
  intro h
  obtain ⟨Ψ, u_h, hΨ_lift, hΨ_act⟩ := hΨ h
  let Ψ' : Module.End O (L.H0 O) := ((u_h⁻¹ : Oˣ) : O) • Ψ
  have hΨ'_act : ∀ (a : P) (y : C) (z : B), Ψ' (w ((a, y), z)) = w ((h * a, y), z) := by
    intro a y z
    change ((u_h⁻¹ : Oˣ) : O) • Ψ (w ((a, y), z)) = w ((h * a, y), z)
    rw [hΨ_act a y z, smul_smul, Units.inv_mul, one_smul]
  have hΨ'_lift : IsSectionLift L L (translation (z_int (Additive.ofMul h))).left Ψ' := by
    obtain ⟨φ, ⟨⟨reg, trans⟩, unit⟩, read⟩ := hΨ_lift
    refine ⟨fun i ↦ ((u_h⁻¹ : Oˣ) : O) • φ i, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · intro i B₁ B₂ g t ht
      simp [HSMul.hSMul, SMul.smul, reg i g t ht]
    · intro i j B₁ t ht ht'
      simp [HSMul.hSMul, SMul.smul, trans i j B₁ t ht ht', mul_left_comm]
    · intro i B₁ t ht
      exact (u_h⁻¹.isUnit.map (Spec.preimage (t ≫ A.hom)).hom).mul (unit i B₁ t ht)
    · intro s i j B₁ t ht htj
      change (Spec.preimage (t ≫ A.hom)).hom ((u_h⁻¹ : Oˣ) : O) * (Ψ s).val i B₁ t =
        ((Spec.preimage (t ≫ A.hom)).hom ((u_h⁻¹ : Oˣ) : O) * φ (i, j) B₁ t) * _
      rw [read s i j B₁ t ht htj, mul_assoc]
  obtain ⟨T_h, hT_lift, _, hT_comm⟩ := exists_reduced_sectionLift ι ρ cart L
    (asIso (translation (z_int (Additive.ofMul h))))
    (asIso (translation (z_fib (Additive.ofMul h)))) (hsq (Additive.ofMul h))
    hΨ'_lift hF_const hz₀_red
  obtain ⟨c, hc⟩ := (hlift h).exists_eq_smul hF_const hT_lift
  have hpow (n : ℕ) (v : (L.pull ι).H0 κ) :
      ((action h) ^ n) v = c ^ n • ((T_h ^ n) v) := by
    induction n generalizing v with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', pow_succ' c, pow_succ' T_h, mul_apply_eq_comp, mul_apply_eq_comp,
        ih, map_smul, hc ((T_h ^ n) v), smul_smul, mul_comm]
  have hT_pow (n : ℕ) (a : P) (y : C) (z : B) :
      (T_h ^ n) (red (w ((a, y), z))) = red (w ((h ^ n * a, y), z)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, hT_comm, hΨ'_act, pow_succ', mul_assoc]
  have h_fix : red (w ((1, 1), z₀)) = c ^ p • red (w ((1, 1), z₀)) := by
    have h1 := hpow p (red (w ((1, 1), z₀)))
    rw [← map_pow, hp_P h, map_one, hT_pow p 1 1 z₀, hp_P h] at h1
    simpa only [one_apply_eq_self, one_mul] using h1
  have hc_pow : c ^ p = 1 :=
    smul_left_injective κ hz₀_red (by simpa only [one_smul] using h_fix.symm)
  have hc_one : c = 1 := by
    simpa only [pow_one, mul_one] using
      (ExpChar.pow_prime_pow_mul_eq_one_iff p 1 1 c).1 (by simpa only [pow_one, mul_one] using hc_pow)
  intro a y z
  rw [hc, hc_one, one_smul, hT_comm, hΨ'_act]

/-- Pure-analytic helper: when `p` kills both `R_P` and `R_B`, `ratShift (p • r)` acts diagonally
on EVERY canonical CRT weight basis element `B_crt.basis ((x_P, x_C), z)` with eigenvalue
`a_pr * integralPhase r (-γ_{0, p • x_C, 0})`, depending ONLY on the tame coordinate `x_C`! -/
private lemma exists_unit_ratShift_p_mul_crtBasis_eigen {E : Type} [Field E] [CMType E] [WeilData E]
    {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (𝔪 : Modulus E)
    {R_P R_C R_B : Type} [CommRing R_P] [CommRing R_C] [CommRing R_B]
    [Fintype R_P] [Fintype R_C] [Fintype R_B]
    [DecidableEq R_P] [DecidableEq R_C] [DecidableEq R_B]
    (e : 𝔪.ResidueRing ≃+* (R_P × R_C) × R_B)
    (hp_P : ∀ a : R_P, (p : ℕ) • a = 0)
    (hp_B : ∀ z : R_B, (p : ℕ) • z = 0)
    (r : idealLattice E (Unit × Unit)) :
    let W₁ := rankOneModel (E := E)
    let B_crt := crtWeilLevelBundle (p := p) 𝔪 e
    let γ_C (y : Multiplicative R_C) : Unit × Unit → E :=
      tameRepresentative (stdSpace E Unit) (stdSpace E Unit) 𝔪
        (fun _ ↦ e.symm ((0, p • Multiplicative.toAdd y), 0))
    ∃ a_pr : (embValRing (p := p))ˣ,
      ∀ (a : ℂ) (x_P : Multiplicative R_P) (x_C : Multiplicative R_C) (z : Multiplicative R_B),
        ratShift (p • r.1) (entireTheta (a • ((B_crt.basis ((x_P, x_C), z) : levelIndicatorSpan 𝔪) :
          𝒮 W₁))) =
          algebraMap (embValRing (p := p)) ℂ
            ((a_pr * integralPhase (O := embValRing (p := p)) r.1 (-γ_C x_C) :
              (embValRing (p := p))ˣ) : embValRing (p := p)) •
            entireTheta (a • ((B_crt.basis ((x_P, x_C), z) : levelIndicatorSpan 𝔪) : 𝒮 W₁)) := by
  classical
  intro W₁ B_crt γ_C
  let O := embValRing (p := p)
  let pr : idealLattice E (Unit × Unit) := ⟨p • r.1, nsmul_mem r.2 p⟩
  let sc : ℂ := (stdLattice.semichar (finiteImage pr.1))⁻¹
  obtain ⟨m_s, hm_s, hm_pow₀⟩ := (stdLattice.isOfFinOrder_semichar (finiteImage pr.1)).exists_pow_eq_one
  have hm_pow : sc ^ m_s = 1 := by
    dsimp only [sc]
    rw [inv_pow, hm_pow₀, inv_one]
  have hsc_norm : ‖ιₚ sc‖ = 1 := by
    have hpow1 : ‖ιₚ sc‖ ^ m_s = (1 : ℝ) ^ m_s := by
      rw [one_pow, ← norm_pow, ← map_pow, hm_pow, map_one, norm_one]
    exact (pow_left_strictMonoOn₀ hm_s.ne').injOn (Set.mem_Ici.2 (norm_nonneg _))
      (Set.mem_Ici.2 zero_le_one) hpow1
  have hsc_ne : sc ≠ 0 := by
    intro h0
    rw [h0, map_zero, norm_zero] at hsc_norm
    exact zero_ne_one hsc_norm
  let a_pr : Oˣ :=
    ⟨⟨sc, hsc_norm.le⟩, ⟨sc⁻¹, by change ‖ιₚ sc⁻¹‖ ≤ 1; rw [map_inv₀, norm_inv, hsc_norm, inv_one]⟩,
      Subtype.ext (mul_inv_cancel₀ hsc_ne), Subtype.ext (inv_mul_cancel₀ hsc_ne)⟩
  have h_vac_eig (t : Unit × Unit → E) :
      ratShift pr.1 (ratShift t (entireTheta W₁.vacElem)) =
        (algebraMap O ℂ a_pr * ratPhase pr.1 t) • ratShift t (entireTheta W₁.vacElem) := by
    have h := W₁.isThetaFunction_vacElem.signedShift_eq pr.1 pr.2
    rw [signedShift_apply] at h
    have hx : sc • entireTheta W₁.vacElem = ratShift pr.1 (entireTheta W₁.vacElem) := by
      conv_lhs => rw [← h, smul_smul, inv_mul_cancel₀ (by
        intro h0; exact hsc_ne (by simp [sc, h0])), one_smul]
    rw [ratShift_comm, ← hx, map_smul, smul_smul]
    congr 1
    change ratPhase pr.1 t * sc = sc * ratPhase pr.1 t
    ring
  refine ⟨a_pr, fun a x_P x_C z ↦ ?_⟩
  have h_phase_indep (h : Multiplicative R_B) :
      let b_h : Unit × Unit → 𝔪.ResidueRing :=
        fun _ ↦ e.symm ((Multiplicative.toAdd x_P, Multiplicative.toAdd x_C), Multiplicative.toAdd h)
      let γ_h := tameRepresentative (stdSpace E Unit) (stdSpace E Unit) 𝔪 b_h
      ratPhase pr.1 (-γ_h) = ratPhase r.1 (-γ_C x_C) := by
    intro b_h γ_h
    have h_diff_lat : p • γ_h - γ_C x_C ∈ idealLattice E (Unit × Unit) := by
      let b_C : Unit × Unit → 𝔪.ResidueRing :=
        fun _ ↦ e.symm ((0, p • Multiplicative.toAdd x_C), 0)
      have h_pb : p • b_h = b_C := by
        ext i
        change p • e.symm ((Multiplicative.toAdd x_P, Multiplicative.toAdd x_C),
          Multiplicative.toAdd h) = e.symm ((0, p • Multiplicative.toAdd x_C), 0)
        rw [← map_nsmul]
        congr 1
        refine Prod.ext (Prod.ext ?_ rfl) ?_
        · exact hp_P (Multiplicative.toAdd x_P)
        · exact hp_B (Multiplicative.toAdd h)
      have hdiff_h : finiteImage γ_h - tameVacuumShift 𝔪 b_h ∈ stdLattice E (Unit × Unit) :=
        (exists_finiteImage_approx ((stdSpace E Unit).hom (stdSpace E Unit)).vacElem_mem_finitePart
          (tameVacuumShift 𝔪 b_h)).choose_spec.1
      have hdiff_C : finiteImage (γ_C x_C) - tameVacuumShift 𝔪 b_C ∈ stdLattice E (Unit × Unit) :=
        (exists_finiteImage_approx ((stdSpace E Unit).hom (stdSpace E Unit)).vacElem_mem_finitePart
          (tameVacuumShift 𝔪 b_C)).choose_spec.1
      have h_tame_nsmul : p • tameVacuumShift 𝔪 b_h - tameVacuumShift 𝔪 b_C ∈
          stdLattice E (Unit × Unit) := by
        intro i
        let u_h : Ô E := (𝔪.reduction_surjective (b_h i)).choose
        let u_C : Ô E := (𝔪.reduction_surjective (b_C i)).choose
        have h0 : 𝔪.reduction (p • u_h - u_C) = 0 := by
          rw [map_sub, map_nsmul, (𝔪.reduction_surjective _).choose_spec,
            (𝔪.reduction_surjective _).choose_spec, ← h_pb]
          simp [sub_self]
        have hq := (𝔪.reduction_eq_zero_iff_generator_inv_mul_mem _).mp h0
        have hi := star_mem_Ô (mul_mem (idem_mem_Ô 𝔪.places) hq)
        change p • star (idem 𝔪.places * (𝔪.generator⁻¹.val * u_h.val)) -
          star (idem 𝔪.places * (𝔪.generator⁻¹.val * u_C.val)) ∈ Ô E
        convert hi using 1
        change p • star (idem 𝔪.places * (𝔪.generator⁻¹.val * u_h.val)) -
          star (idem 𝔪.places * (𝔪.generator⁻¹.val * u_C.val)) =
          star (idem 𝔪.places * (𝔪.generator⁻¹.val * (p • u_h.val - u_C.val)))
        rw [nsmul_eq_mul, nsmul_eq_mul, mul_sub, mul_sub, star_sub]
        have hp_mul : ∀ a b : 𝔸f E, (p : 𝔸f E) * star (a * b) = star (a * ((p : 𝔸f E) * b)) := by
          intro a b
          rw [mul_left_comm a (p : 𝔸f E) b, star_mul' (p : 𝔸f E), star_natCast]
        rw [hp_mul (idem 𝔪.places) (𝔪.generator⁻¹.val * u_h.val), mul_left_comm (𝔪.generator⁻¹.val) (p : 𝔸f E)]
      rw [mem_idealLattice, map_sub, map_nsmul]
      have hre : p • finiteImage γ_h - finiteImage (γ_C x_C) =
          p • (finiteImage γ_h - tameVacuumShift 𝔪 b_h) -
            (finiteImage (γ_C x_C) - tameVacuumShift 𝔪 b_C) +
            (p • tameVacuumShift 𝔪 b_h - tameVacuumShift 𝔪 b_C) := by
        rw [smul_sub]; abel
      rw [hre]
      exact add_mem (sub_mem (nsmul_mem hdiff_h p) hdiff_C) h_tame_nsmul
    have h_smul_left : ratPhase pr.1 (-γ_h) = ratPhase r.1 (-(p • γ_h)) := by
      have hpr_eq : pr.1 = (star ((p : ℕ) : E)) • r.1 := by
        have hst : star ((p : ℕ) : E) = ((p : ℕ) : E) := by simp
        rw [hst, Nat.cast_smul_eq_nsmul]
      rw [hpr_eq, ratPhase_smul_left, smul_neg, Nat.cast_smul_eq_nsmul]
    rw [h_smul_left]
    have h_split : -(p • γ_h) = -γ_C x_C + (-(p • γ_h - γ_C x_C)) := by abel
    rw [h_split, ratPhase_add_right]
    have h_lat_one : ratPhase r.1 (-(p • γ_h - γ_C x_C)) = 1 :=
      (mem_idealLattice_iff_ratPhase.1 r.2) _ (neg_mem h_diff_lat)
    rw [h_lat_one, mul_one]
  -- Now apply `h_vac_eig` + `h_phase_indep` to every summand of `B_crt.coe_basis_eq_mean_finHeisenbergOp`!
  let lam : ℂ := algebraMap O ℂ ((a_pr * integralPhase (O := O) r.1 (-γ_C x_C) : Oˣ) : O)
  change ratShift pr.1 (entireTheta (a • ((B_crt.basis ((x_P, x_C), z) : levelIndicatorSpan 𝔪) : 𝒮 W₁))) =
    lam • entireTheta (a • ((B_crt.basis ((x_P, x_C), z) : levelIndicatorSpan 𝔪) : 𝒮 W₁))
  rw [B_crt.coe_basis_eq_mean_finHeisenbergOp (x_P, x_C) z, ← W₁.entireThetaHom_apply,
    map_smul, map_smul, map_smul, map_smul, map_sum, map_sum]
  simp_rw [map_smul, W₁.entireThetaHom_apply]
  rw [smul_comm lam a, smul_comm lam (Fintype.card (Multiplicative R_B) : ℂ)⁻¹]
  refine congrArg (a • ·) (congrArg ((Fintype.card (Multiplicative R_B) : ℂ)⁻¹ • ·) ?_)
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [smul_comm lam]
  refine congrArg ((((B_crt.η z h)⁻¹ : ℂˣ) : ℂ) • ·) ?_
  let b_h : Unit × Unit → 𝔪.ResidueRing :=
    fun _ ↦ e.symm ((Multiplicative.toAdd x_P, Multiplicative.toAdd x_C), Multiplicative.toAdd h)
  let γ_h := tameRepresentative (stdSpace E Unit) (stdSpace E Unit) 𝔪 b_h
  have htr_eq : entireTheta (W₁.finHeisenbergOp (tameVacuumShift 𝔪 b_h) W₁.vacElem) =
      ratShift (-γ_h) (entireTheta W₁.vacElem) := by
    have h_iso : star (tameVacuumShift 𝔪 b_h) ⬝ᵥ tameVacuumShift 𝔪 b_h = 0 :=
      star_tameVacuumShift_dotProduct_eq_zero 𝔪 b_h b_h
    rw [W₁.finHeisenbergOp_eq_rho_of_dotProduct_self_eq_zero h_iso]
    have h2 : W₁.ϱ (finVec (tameVacuumShift 𝔪 b_h)) W₁.vacElem =
        W₁.ϱ (finVec (finiteImage γ_h)) W₁.vacElem :=
      ((exists_finiteImage_approx ((stdSpace E Unit).hom (stdSpace E Unit)).vacElem_mem_finitePart
        (tameVacuumShift 𝔪 b_h)).choose_spec.2).symm
    rw [h2, W₁.entireTheta_rho]
  change ratShift pr.1 (entireTheta (W₁.finHeisenbergOp (tameVacuumShift 𝔪 b_h) W₁.vacElem)) =
    lam • entireTheta (W₁.finHeisenbergOp (tameVacuumShift 𝔪 b_h) W₁.vacElem)
  rw [htr_eq, h_vac_eig (-γ_h), h_phase_indep h]
  have hlam : algebraMap O ℂ a_pr * ratPhase r.1 (-γ_C x_C) = lam := by
    dsimp only [lam]
    rw [Units.val_mul, map_mul, integralPhase_spec (O := O)]
  rw [hlam]

/-- Pure-arithmetic helper: when `¬ p ∣ Fintype.card R_C`, the reduced `p`-scaled tame eigencharacters
`y ↦ (r ↦ residue (integralPhase r (-γ_{0, p • y, 0})))` are pairwise distinct on `Multiplicative R_C`. -/
private lemma tameBlock_residuePhase_injective {E : Type} [Field E] [CMType E] [WeilData E]
    {p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    (𝔪 : Modulus E)
    {R_P R_C R_B : Type} [CommRing R_P] [CommRing R_C] [CommRing R_B]
    [Fintype R_P] [Fintype R_C] [Fintype R_B]
    [DecidableEq R_P] [DecidableEq R_C] [DecidableEq R_B]
    (e : 𝔪.ResidueRing ≃+* (R_P × R_C) × R_B)
    (hp_C : ¬ p ∣ Fintype.card R_C) :
    let O := embValRing (p := p)
    let γ_C (y : Multiplicative R_C) : Unit × Unit → E :=
      tameRepresentative (stdSpace E Unit) (stdSpace E Unit) 𝔪
        (fun _ ↦ e.symm ((0, p • Multiplicative.toAdd y), 0))
    Function.Injective fun (y : Multiplicative R_C) (r : idealLattice E (Unit × Unit)) ↦
      residue O (integralPhase (O := O) r.1 (-γ_C y) : O) := by
  classical
  intro O γ_C y₁ y₂ h_eq
  have : CharP (ResidueField O) p := charP_placeResidue (p := p)
  set M_C : ℕ := Fintype.card R_C
  have hcard_mul (x : R_C) : M_C • x = 0 := by
    have h1 := pow_card_eq_one (x := Multiplicative.ofAdd x)
    have hcard_eq : Fintype.card (Multiplicative R_C) = M_C := Fintype.card_congr Multiplicative.toAdd
    rw [hcard_eq] at h1
    exact Multiplicative.ofAdd.injective (by simpa only [ofAdd_nsmul, ofAdd_zero] using h1)
  have hM_mul (y : Multiplicative R_C) : M_C • γ_C y ∈ idealLattice E (Unit × Unit) := by
    let b_C : Unit × Unit → 𝔪.ResidueRing := fun _ ↦ e.symm ((0, p • Multiplicative.toAdd y), 0)
    have hdiff : finiteImage (γ_C y) - tameVacuumShift 𝔪 b_C ∈ stdLattice E (Unit × Unit) :=
      (exists_finiteImage_approx ((stdSpace E Unit).hom (stdSpace E Unit)).vacElem_mem_finitePart
        (tameVacuumShift 𝔪 b_C)).choose_spec.1
    have hw : M_C • tameVacuumShift 𝔪 b_C ∈ stdLattice E (Unit × Unit) := by
      intro i
      let u : Ô E := (𝔪.reduction_surjective (b_C i)).choose
      have hM_zero : M_C • (p • Multiplicative.toAdd y) = (0 : R_C) :=
        hcard_mul (p • Multiplicative.toAdd y)
      have h0 : 𝔪.reduction (M_C • u) = 0 := by
        rw [map_nsmul, (𝔪.reduction_surjective _).choose_spec]
        change M_C • e.symm ((0, p • Multiplicative.toAdd y), 0) = 0
        rw [← map_nsmul]
        have hz : M_C • (((0 : R_P), p • Multiplicative.toAdd y), (0 : R_B)) = 0 := by
          change ((M_C • (0 : R_P), M_C • (p • Multiplicative.toAdd y)), M_C • (0 : R_B)) = ((0, 0), 0)
          rw [smul_zero, smul_zero, hM_zero]
        rw [hz, map_zero]
      have hq := (𝔪.reduction_eq_zero_iff_generator_inv_mul_mem _).mp h0
      have hi := star_mem_Ô (mul_mem (idem_mem_Ô 𝔪.places) hq)
      change M_C • star (idem 𝔪.places * (𝔪.generator⁻¹.val * u.val)) ∈ Ô E
      convert hi using 1
      change M_C • star (idem 𝔪.places * (𝔪.generator⁻¹.val * u.val)) =
        star (idem 𝔪.places * (𝔪.generator⁻¹.val * (M_C • u.val)))
      rw [nsmul_eq_mul, nsmul_eq_mul]
      have hM_mul' : ∀ a b : 𝔸f E, (M_C : 𝔸f E) * star (a * b) = star (a * ((M_C : 𝔸f E) * b)) := by
        intro a b
        rw [mul_left_comm a (M_C : 𝔸f E) b, star_mul' (M_C : 𝔸f E), star_natCast]
      rw [hM_mul' (idem 𝔪.places) (𝔪.generator⁻¹.val * u.val), mul_left_comm (𝔪.generator⁻¹.val) (M_C : 𝔸f E)]
    rw [mem_idealLattice, map_nsmul]
    have hre : M_C • finiteImage (γ_C y) =
        M_C • (finiteImage (γ_C y) - tameVacuumShift 𝔪 b_C) + M_C • tameVacuumShift 𝔪 b_C := by
      rw [smul_sub, sub_add_cancel]
    rw [hre]
    exact add_mem (nsmul_mem hdiff M_C) hw
  have hsub_mem : γ_C y₁ - γ_C y₂ ∈ idealLattice E (Unit × Unit) := by
    let v := γ_C y₁ - γ_C y₂
    have hv : M_C • v ∈ idealLattice E (Unit × Unit) := by
      simpa only [v, smul_sub] using sub_mem (hM_mul y₁) (hM_mul y₂)
    rw [mem_idealLattice_iff_ratPhase]
    intro r hr
    let u (y : Multiplicative R_C) := integralPhase (O := O) (-r) (-(γ_C y))
    let a := u y₂ / u y₁
    have hab : (a : O) * (u y₁ : O) = (u y₂ : O) := congrArg Units.val (div_mul_cancel (u y₂) (u y₁))
    have phase : algebraMap O ℂ (a : O) = ratPhase v r := by
      apply mul_right_cancel₀ (show algebraMap O ℂ (u y₁ : O) ≠ 0 from ((u y₁).isUnit.map _).ne_zero)
      rw [← map_mul, hab, ratPhase_swap r]
      simp only [u, integralPhase_spec, ← ratPhase_add_right]
      congr 1
      dsimp [v]
      abel
    have hr1 : residue O (a : O) = 1 := by
      have h := congrFun h_eq ⟨-r, neg_mem hr⟩
      change residue O (u y₁ : O) = residue O (u y₂ : O) at h
      apply mul_right_cancel₀ ((u y₁).isUnit.map (residue O)).ne_zero
      rw [← map_mul, hab, one_mul, h]
    have hpow_rat (w : Unit × Unit → E) (m : ℕ) : ratPhase (-r) (m • w) = ratPhase (-r) w ^ m := by
      induction m with
      | zero => simp [ratPhase_eq]
      | succ m ih => rw [succ_nsmul, ratPhase_add_right, ih, pow_succ]
    have hz : ratPhase v r ^ M_C = 1 := by
      rw [ratPhase_swap r, ← hpow_rat]
      exact (mem_idealLattice_iff_ratPhase.1 (neg_mem hr)) _ hv
    have hpow : (a : O) ^ M_C = 1 := IsFractionRing.injective O ℂ (by rw [map_pow, phase, hz, map_one])
    have hunit : IsUnit (M_C : O) := (IsLocalRing.residue_ne_zero_iff_isUnit _).1 (by
      rw [map_natCast]; exact fun h ↦ hp_C ((CharP.cast_eq_zero_iff _ p _).1 h))
    by_contra hc
    have ha : (a : O) ≠ 1 := fun h ↦ hc (by rw [← phase, h, map_one])
    exact (IsLocalRing.residue_ne_zero_iff_isUnit _ |>.2
      (isUnit_of_dvd_unit (sub_one_dvd_natCast_of_pow_eq_one hpow ha) hunit))
      (by rw [map_sub, hr1, map_one, sub_self])
  have hb_eq := tameRepresentative_eq_of_sub_mem (stdSpace E Unit) (stdSpace E Unit) 𝔪 hsub_mem
  have hp_eq : p • Multiplicative.toAdd y₁ = p • Multiplicative.toAdd y₂ := by
    have h1 := congrArg e (congrFun hb_eq ((), ()))
    simp only [RingEquiv.apply_symm_apply] at h1
    exact congrArg (fun t : (R_P × R_C) × R_B ↦ t.1.2) h1
  -- Since `¬ p ∣ Fintype.card R_C`, `p` is coprime to `M_C` so `p • ·` is injective on `R_C`.
  have hcop : Nat.Coprime p M_C := hp.out.coprime_iff_not_dvd.2 hp_C
  obtain ⟨u_z, v_z, huv⟩ := hcop.isCoprime
  have hsub_zero : Multiplicative.toAdd y₁ - Multiplicative.toAdd y₂ = 0 := by
    let δ : R_C := Multiplicative.toAdd y₁ - Multiplicative.toAdd y₂
    have hpδ : p • δ = 0 := by
      dsimp only [δ]
      rw [smul_sub, hp_eq, sub_self]
    have hMδ : M_C • δ = 0 := hcard_mul δ
    have h1 : (1 : ℤ) • δ = 0 := by
      have huv' : (u_z * (p : ℤ) + v_z * (M_C : ℤ)) = 1 := huv
      rw [← huv', add_smul, mul_smul, mul_smul, natCast_zsmul, natCast_zsmul, hpδ, hMδ,
        smul_zero, smul_zero, add_zero]
    simpa only [one_zsmul] using h1
  exact Multiplicative.toAdd.injective (sub_eq_zero.1 hsub_zero)

/-- **Automatic `C_tame`-Eigenspace Splitting & Full Special-Fibre Basis from ONLY the Wild Fiber:**
at ANY split level prime `p` and ANY mixed or pure row `(βE) = I_A * I_B * I_q` (`p` kills `R_P`
and `R_B`, `¬ p ∣ |R_C|`), given our integral weight sections `w ((x_P, x_C), z)` matching
`crtWeilLevelBundle.basis`:
1. Tame translations `T_{(1, y)}` transfer wild-fiber linear independence from `y = 1` to EVERY `y ∈ C_tame`,
2. `p • r` Heisenberg shifts (`r ∈ idealLattice`) split `(K_line.pull ι).H0 κ` into `|C_tame|`
   distinct simultaneous eigenspaces indexed by `y ∈ C_tame`,
3. Combined with `Module.finrank κ ((K_line.pull ι).H0 κ) ≤ Fintype.card 𝔪.ResidueRing`, this
   **AUTOMATICALLY** upgrades linear independence of ONLY the SINGLE `y = 1` wild fiber
   `P_wild × B_dual` to a FULL `κ`-basis `b : Basis ((P_wild × C_tame) × B_dual) κ ((K_line.pull ι).H0 κ)`
   with `∀ x, b x = pullSections (residue O) cart.w rfl (w x)`! -/
theorem exists_tameEigenspace_basis_of_wildFiber_li {E : Type} [Field E] [CMType E] [WeilData E]
    {p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    (𝔪 : Modulus E) (βE : 𝓞 E) (hne : βE ≠ 0) (h𝔪 : 𝔪.ideal = Ideal.span ({βE} : Set (𝓞 E)))
    {R_P R_C R_B : Type} [CommRing R_P] [CommRing R_C] [CommRing R_B]
    [Fintype R_P] [Fintype R_C] [Fintype R_B]
    [DecidableEq R_P] [DecidableEq R_C] [DecidableEq R_B]
    (e : 𝔪.ResidueRing ≃+* (R_P × R_C) × R_B)
    (hp_P : ∀ a : R_P, (p : ℕ) • a = 0)
    (hp_B : ∀ z : R_B, (p : ℕ) • z = 0)
    (hp_C : ¬ p ∣ Fintype.card R_C)
    {I_K J_L : Type}
    {A : Over (Spec (CommRingCat.of (embValRing (p := p))))} [IsAbelianScheme A] [ModuleObj (𝓞 E) A]
    {F : Over (Spec (CommRingCat.of (ResidueField (embValRing (p := p)))))} [AddObj F]
    (ι : F.left ⟶ A.left)
    (cart : IsPullback ι F.hom A.hom (specMap (residue (embValRing (p := p)))))
    (hF_const : HasConstFunctions F.hom)
    (U : Uniformisation A (InfinitePlace E × (Unit × Unit) → ℂ))
    (L : LineBundle A.left J_L) (K_line : LineBundle A.left I_K)
    (hΛ : U.lattice = realLattice E (Unit × Unit))
    (hpull : K_line.picClass = (L.pull (βE • 𝟙 A).left).picClass)
    (equivariant : ∀ (c : 𝓞 E) z, U.expMap (cmActionFock E (Unit × Unit) c z) = c • U.expMap z)
    (adjoint : ∀ x y : A ⟶ A, L.picClass.pairing x (βE • y) = L.picClass.pairing (star βE • x) y)
    {χ : (InfinitePlace E × (Unit × Unit) → ℂ) → ℂ}
    {θ : (InfinitePlace E × (Unit × Unit) → ℂ) → I_K → ℂ}
    (C_tc : HasThetaCoords U.lattice (atGeneric U.expMap) K_line
      (pullForm (cmActionFock E (Unit × Unit) βE) (fockForm _)) χ θ)
    (hχ : ∀ z ∈ U.lattice, IsOfFinOrder (χ z))
    (a : ℂ)
    (w : ((Multiplicative R_P × Multiplicative R_C) × Multiplicative R_B) →
      K_line.H0 (embValRing (p := p)))
    (hw_eval : ∀ x, thetaEval C_tc (w x) =
      entireTheta (a • (((crtWeilLevelBundle (p := p) 𝔪 e).basis x : levelIndicatorSpan 𝔪) :
        𝒮 (rankOneModel (E := E)))) ∘ cmActionFock E (Unit × Unit) βE)
    (h_wild_li : LinearIndependent (ResidueField (embValRing (p := p)))
      (fun az : Multiplicative R_P × Multiplicative R_B ↦
        pullSections (residue (embValRing (p := p))) cart.w rfl (w ((az.1, 1), az.2))))
    [FiniteDimensional (ResidueField (embValRing (p := p)))
      ((K_line.pull ι).H0 (ResidueField (embValRing (p := p))))]
    (h_dim : Module.finrank (ResidueField (embValRing (p := p)))
      ((K_line.pull ι).H0 (ResidueField (embValRing (p := p)))) ≤ Fintype.card 𝔪.ResidueRing) :
    ∃ b : Basis ((Multiplicative R_P × Multiplicative R_C) × Multiplicative R_B)
      (ResidueField (embValRing (p := p)))
      ((K_line.pull ι).H0 (ResidueField (embValRing (p := p)))),
      ∀ x, b x = pullSections (residue (embValRing (p := p))) cart.w rfl (w x) := by
  classical
  let O := embValRing (p := p)
  let κ := ResidueField O
  let B_crt := crtWeilLevelBundle (p := p) 𝔪 e
  let red : K_line.H0 O →ₛₗ[residue O] (K_line.pull ι).H0 κ := pullSections (residue O) cart.w rfl
  have h11_ne : red (w ((1, 1), 1)) ≠ 0 := h_wild_li.ne_zero (1, 1)
  -- Step 1: For every `y : Multiplicative R_C`, transfer wild-fiber linear independence from `1` to `y`.
  have h_block_li (y : Multiplicative R_C) :
      LinearIndependent κ (fun az : Multiplicative R_P × Multiplicative R_B ↦ red (w ((az.1, y), az.2))) := by
    let b_y : Unit × Unit → 𝔪.ResidueRing := fun _ ↦ e.symm ((0, Multiplicative.toAdd y), 0)
    obtain ⟨γ_y, hγ_cl, hγ_act⟩ := exists_levelSpan_approx_tameVacuumShift 𝔪 βE h𝔪 b_y
    obtain ⟨Ψ_y, u_y, hΨ_lift, hΨ_eval⟩ :=
      exists_pullback_shift U L K_line βE hne hΛ hpull equivariant adjoint C_tc hχ (-γ_y)
        (by simpa only [smul_neg, neg_mem_iff] using hγ_cl)
    have hΨ_shift (az : Multiplicative R_P × Multiplicative R_B) :
        Ψ_y (w ((az.1, 1), az.2)) = (u_y : O) • w ((az.1, y), az.2) := by
      apply thetaEval_injective U C_tc
      rw [hΨ_eval (w ((az.1, 1), az.2)) _ (hw_eval ((az.1, 1), az.2)),
        (thetaEval C_tc).map_smul, hw_eval ((az.1, y), az.2),
        hγ_act a (B_crt.basis ((az.1, 1), az.2))]
      have hact : (rankOneModel (E := E)).finHeisenbergOp (tameVacuumShift 𝔪 b_y)
          ((B_crt.basis ((az.1, 1), az.2) : levelIndicatorSpan 𝔪) : 𝒮 (rankOneModel (E := E))) =
          ((B_crt.basis ((az.1, y), az.2) : levelIndicatorSpan 𝔪) : 𝒮 (rankOneModel (E := E))) := by
        have hby : b_y = fun _ : Unit × Unit ↦
            e.symm ((Multiplicative.toAdd ((1, y), (1 : Multiplicative R_B)).1.1,
              Multiplicative.toAdd ((1, y), (1 : Multiplicative R_B)).1.2),
              Multiplicative.toAdd ((1, y), (1 : Multiplicative R_B)).2) := rfl
        rw [hby, ← B_crt.coe_action_eq_finHeisenbergOp ((1, y), 1) (B_crt.basis ((az.1, 1), az.2)),
          B_crt.action_basis (1, y) (az.1, 1) az.2, Prod.mk_mul_mk, one_mul, mul_one]
      rw [hact]
      funext t
      change (algebraMap O ℂ (u_y : O)) * _ = (algebraMap O ℂ (u_y : O)) * _
      rfl
    obtain ⟨T_y, hT_inj, hT_comm⟩ := exists_reduced_operator ι (residue O) cart K_line
      (asIso (translation (U.expMap (realImage (((βE : 𝓞 E) : E)⁻¹ • (-γ_y))))))
      hΨ_lift hF_const h11_ne
    have h_scaled : (fun az : Multiplicative R_P × Multiplicative R_B ↦
        T_y (red (w ((az.1, 1), az.2)))) =
        fun az ↦ residue O (u_y : O) • red (w ((az.1, y), az.2)) := by
      funext az
      rw [hT_comm (w ((az.1, 1), az.2)), hΨ_shift az, map_smulₛₗ]
    have hli_img : LinearIndependent κ
        (fun az : Multiplicative R_P × Multiplicative R_B ↦
          residue O (u_y : O) • red (w ((az.1, y), az.2))) := by
      rw [← h_scaled]
      exact h_wild_li.map' T_y (LinearMap.ker_eq_bot.2 hT_inj)
    have hu_ne : residue O (u_y : O) ≠ 0 := (u_y.isUnit.map (residue O)).ne_zero
    have h_inv_eq : (fun az : Multiplicative R_P × Multiplicative R_B ↦ red (w ((az.1, y), az.2))) =
        fun az ↦ (residue O (u_y : O))⁻¹ • (residue O (u_y : O) • red (w ((az.1, y), az.2))) := by
      funext az
      rw [inv_smul_smul₀ hu_ne]
    rw [h_inv_eq]
    exact hli_img.units_smul (fun _ ↦ Units.mk0 (residue O (u_y : O))⁻¹ (inv_ne_zero hu_ne))
  -- Step 2: For every `r : idealLattice`, build reduced diagonal operator `S_r` separating `C_tame`.
  let γ_C (y : Multiplicative R_C) : Unit × Unit → E :=
    tameRepresentative (stdSpace E Unit) (stdSpace E Unit) 𝔪
      (fun _ ↦ e.symm ((0, p • Multiplicative.toAdd y), 0))
  have h_diag_r (r : idealLattice E (Unit × Unit)) :
      ∃ (S_r : Module.End κ ((K_line.pull ι).H0 κ)) (u_r a_pr : Oˣ),
        ∀ (x_P : Multiplicative R_P) (x_C : Multiplicative R_C) (z : Multiplicative R_B),
          S_r (red (w ((x_P, x_C), z))) =
            residue O ((u_r * a_pr * integralPhase (O := O) r.1 (-γ_C x_C) : Oˣ) : O) •
              red (w ((x_P, x_C), z)) := by
    have hpr_mem : p • r.1 ∈ idealLattice E (Unit × Unit) := nsmul_mem r.2 p
    have hpr_cl : ((star βE : 𝓞 E) : E) • (p • r.1) ∈ idealLattice E (Unit × Unit) :=
      smul_mem_idealLattice (coe_mem_Ô (star βE)) hpr_mem
    obtain ⟨Ψ_r, u_r, hΨ_lift, hΨ_eval⟩ :=
      exists_pullback_shift U L K_line βE hne hΛ hpull equivariant adjoint C_tc hχ (p • r.1) hpr_cl
    obtain ⟨a_pr, ha_pr⟩ := exists_unit_ratShift_p_mul_crtBasis_eigen (p := p) 𝔪 e hp_P hp_B r
    obtain ⟨S_r, _, hS_comm⟩ := exists_reduced_operator ι (residue O) cart K_line
      (asIso (translation (U.expMap (realImage (((βE : 𝓞 E) : E)⁻¹ • (p • r.1))))))
      hΨ_lift hF_const h11_ne
    refine ⟨S_r, u_r, a_pr, fun x_P x_C z ↦ ?_⟩
    have hΨ_eig : Ψ_r (w ((x_P, x_C), z)) =
        ((u_r * a_pr * integralPhase (O := O) r.1 (-γ_C x_C) : Oˣ) : O) • w ((x_P, x_C), z) := by
      apply thetaEval_injective U C_tc
      rw [hΨ_eval (w ((x_P, x_C), z)) _ (hw_eval ((x_P, x_C), z)),
        (thetaEval C_tc).map_smul, hw_eval ((x_P, x_C), z), ha_pr a x_P x_C z]
      funext t
      change (algebraMap O ℂ (u_r : O)) *
          ((algebraMap O ℂ ((a_pr * integralPhase (O := O) r.1 (-γ_C x_C) : Oˣ) : O)) * _) =
        (algebraMap O ℂ ((u_r * a_pr * integralPhase (O := O) r.1 (-γ_C x_C) : Oˣ) : O)) * _
      simp only [Units.val_mul, map_mul, mul_assoc]
      rfl
    rw [hS_comm (w ((x_P, x_C), z)), hΨ_eig, map_smulₛₗ]
  choose S_r u_r a_pr hS_eig using h_diag_r
  -- Step 3: Apply block simultaneous-eigenspace linear independence on `C_tame × (P_wild × B_dual)`.
  let χ_C (y : Multiplicative R_C) (r : idealLattice E (Unit × Unit)) : κ :=
    residue O ((u_r r * a_pr r * integralPhase (O := O) r.1 (-γ_C y) : Oˣ) : O)
  have hχ_inj : Function.Injective χ_C := by
    intro y₁ y₂ h_eq
    apply tameBlock_residuePhase_injective (p := p) 𝔪 e hp_C
    funext r
    have h1 := congrFun h_eq r
    simp only [χ_C, Units.val_mul, map_mul] at h1
    have hua_ne : residue O (u_r r : O) * residue O (a_pr r : O) ≠ 0 :=
      mul_ne_zero ((u_r r).isUnit.map (residue O)).ne_zero ((a_pr r).isUnit.map (residue O)).ne_zero
    exact mul_left_cancel₀ hua_ne h1
  let eIdx : Multiplicative R_C × (Multiplicative R_P × Multiplicative R_B) ≃
      (Multiplicative R_P × Multiplicative R_C) × Multiplicative R_B :=
    { toFun := fun t ↦ ((t.2.1, t.1), t.2.2)
      invFun := fun t ↦ (t.1.2, (t.1.1, t.2))
      left_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  have hli_re : LinearIndependent κ (fun t : Multiplicative R_C × (Multiplicative R_P × Multiplicative R_B) ↦
      red (w (eIdx t))) :=
    linearIndependent_of_block_eigenspaces S_r (fun t ↦ red (w (eIdx t))) χ_C
      (fun y az r ↦ hS_eig r az.1 y az.2) hχ_inj h_block_li
  have hli : LinearIndependent κ (fun x ↦ red (w x)) := by
    have heq : (fun x ↦ red (w x)) = (fun t ↦ red (w (eIdx t))) ∘ eIdx.symm := by
      funext x; simp [eIdx]
    rw [heq]
    exact hli_re.comp eIdx.symm eIdx.symm.injective
  -- Step 4: Combine linear independence with `h_dim` to produce the full `κ`-basis `b`.
  have hcard : Fintype.card ((Multiplicative R_P × Multiplicative R_C) × Multiplicative R_B) =
      Fintype.card 𝔪.ResidueRing :=
    Fintype.card_congr
      ((Equiv.prodCongr (Equiv.prodCongr Multiplicative.toAdd Multiplicative.toAdd)
        Multiplicative.toAdd).trans e.symm.toEquiv)
  have hspan : Submodule.span κ (Set.range fun x ↦ red (w x)) = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) ?_)
    rw [finrank_span_eq_card hli, hcard]
    exact h_dim
  refine ⟨Basis.mk hli (le_of_eq hspan.symm), fun x ↦ ?_⟩
  exact Basis.mk_apply hli (le_of_eq hspan.symm) x

open Classical in
/-- **End-to-End Pure Case B `MarkedLevelSections` from ONLY `|B_dual|` Vacuum Components:**
when `ERH.levelDefect P s (p := p) β = ∅` (`I_A = ⊤`, `(βE) = I_B * I_q`, zero étale isogeny!),
composes `exists_integral_weightSections_of_dualWildComponents` +
`exists_tameEigenspace_basis_of_wildFiber_li` + `exists_markedLevelSections_of_pureCaseB` to
discharge `∃ G : MarkedLevelSections 𝔪 p d a D_β marks, ‖ιₚ G.c‖ = 1` with:
- ZERO `w` on `P_wild × C_tame`,
- ZERO `b` / `hred` / `hperm`,
- ZERO `generic`,
- ZERO `DescendedLevelLine` / `LevelSectionChart` / étale quotient `Q`,
needing ONLY the `|B_dual|` integral vacuum components `vac_z` with linearly independent
special-fibre reductions, `finrank ≤ |𝔪.ResidueRing|`, and the étale chart + jet comparison! -/
theorem exists_markedLevelSections_of_pureCaseB_vacComponents {k : Type} [Field k] [NumberField k]
    [IsTotallyReal k] (P : Parameters k) (s : ℕ)
    {p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    {β : 𝓞 P.F} {p₀ p₁ : ℕ} (hp₀ : p₀.Prime) (hp₁ : p₁.Prime) (hne : p₀ ≠ p₁)
    (hp_lvl : p = p₀ ∨ p = p₁)
    (hspl₀ : SplitsCompletely (P.E s) p₀) (hspl₁ : SplitsCompletely (P.E s) p₁)
    (hβ_norm : β * star β = ((p₀ * p₁ : ℕ) : 𝓞 P.F))
    (hβ_cop : Ideal.span ({β} : Set (𝓞 P.F)) ⊔ Ideal.span ({star β} : Set (𝓞 P.F)) = ⊤)
    (hdef_empty : ERH.levelDefect P s (p := p) β = ∅)
    (𝔪 : Modulus (P.E s))
    (h𝔪 : 𝔪.ideal = Ideal.span ({algebraMap (𝓞 P.F) (𝓞 (P.E s)) β} : Set (𝓞 (P.E s))))
    (d : ℕ) (hd : 3 * d + 2 ≤ min p₀ p₁)
    (a : ℂ) (ha : a ≠ 0) (marks : P.Φ s → ℂ)
    {I_K J_L J_M I₃ Iᵣ : Type}
    {A : Over (Spec (CommRingCat.of (embValRing (p := p))))} [IsAbelianScheme A]
    [ModuleObj (𝓞 (P.E s)) A]
    {F : Over (Spec (CommRingCat.of (IsLocalRing.ResidueField (embValRing (p := p)))))} [AddObj F]
    (ι : F.left ⟶ A.left)
    (cart : IsPullback ι F.hom A.hom (specMap (residue (embValRing (p := p)))))
    (hF_const : HasConstFunctions F.hom)
    (L : LineBundle A.left J_L) (K_line : LineBundle A.left I_K) (M : LineBundle F.left J_M)
    (pow : (K_line.pull ι).picClass = (M.pow (if p = p₀ then p₁ else p₀)).picClass)
    (U : Uniformisation A (InfinitePlace (P.E s) × (Unit × Unit) → ℂ))
    (hΛ : U.lattice = realLattice (P.E s) (Unit × Unit))
    (hpull : K_line.picClass = (L.pull ((algebraMap (𝓞 P.F) (𝓞 (P.E s)) β) • 𝟙 A).left).picClass)
    (equivariant : ∀ (c : 𝓞 (P.E s)) z,
      U.expMap (cmActionFock (P.E s) (Unit × Unit) c z) = c • U.expMap z)
    (adjoint : ∀ x y : A ⟶ A,
      L.picClass.pairing x ((algebraMap (𝓞 P.F) (𝓞 (P.E s)) β) • y) =
        L.picClass.pairing (star (algebraMap (𝓞 P.F) (𝓞 (P.E s)) β) • x) y)
    {χ : (InfinitePlace (P.E s) × (Unit × Unit) → ℂ) → ℂ}
    {θ : (InfinitePlace (P.E s) × (Unit × Unit) → ℂ) → I_K → ℂ}
    (C_tc : HasThetaCoords U.lattice (atGeneric U.expMap) K_line
      (pullForm (cmActionFock (P.E s) (Unit × Unit) (algebraMap (𝓞 P.F) (𝓞 (P.E s)) β))
        (fockForm _)) χ θ)
    (hχ : ∀ z ∈ U.lattice, IsOfFinOrder (χ z))
    (i_lvl : I_K) (V_et : A.left.Opens)
    (z_et : P.Φ s → Γ(A.left, V_et))
    (o : Over.mk (𝟙 (Spec (CommRingCat.of (embValRing (p := p))))) ⟶ A)
    (h_et : IsEtaleChart A.hom V_et z_et)
    (hatV : LandsIn o.left V_et) (hatL : LandsIn o.left (K_line.opens i_lvl))
    (V₃ : LineBundle F.left I₃) (Vᵣ : LineBundle F.left Iᵣ)
    (h₃ : (M.pow 3).picClass = V₃.picClass) (e₃ : V₃.IsProjEmbedding F.hom)
    (hᵣ : (M.pow ((if p = p₀ then p₁ else p₀) - 3 * d)).picClass = Vᵣ.picClass)
    (eᵣ : Vᵣ.IsLinearSystem)
    (h_eval_range : ∀ v : K_line.H0 (embValRing (p := p)),
      ∃ φ : levelIndicatorSpan 𝔪,
        thetaEval C_tc v = entireTheta (a • (φ : 𝒮 (rankOneModel (E := P.E s)))) ∘
          cmActionFock (P.E s) (Unit × Unit) (algebraMap (𝓞 P.F) (𝓞 (P.E s)) β))
    (vac_z : Multiplicative (𝓞 (P.E s) ⧸ levelDualWildIdeal P s (p := p) β) →
      K_line.H0 (embValRing (p := p)))
    (hvac_z :
      let q : ℕ := if p = p₀ then p₁ else p₀
      have hfact := mixedRow_level_factorization P s (p := p) hp₀ hp₁ hne hp_lvl hspl₀ hspl₁
        hβ_norm hβ_cop
      have hq_pr : q.Prime := by
        rcases hp_lvl with rfl | rfl
        · simpa [q] using hp₁
        · simpa [q, hne.symm] using hp₀
      have hIA_ne : levelWildIdeal P s (p := p) β ≠ ⊥ := fun h0 ↦
        hp.out.ne_zero ((Nat.cast_eq_zero (R := 𝓞 (P.E s))).1
          (Ideal.mem_bot.1 (by rw [← h0]; exact hfact.2.2.2.2.2.2.2.2.1)))
      have hIB_ne : levelDualWildIdeal P s (p := p) β ≠ ⊥ := fun h0 ↦
        hp.out.ne_zero ((Nat.cast_eq_zero (R := 𝓞 (P.E s))).1
          (Ideal.mem_bot.1 (by rw [← h0]; exact hfact.2.2.2.2.2.2.2.2.2.2)))
      have hIq_ne : levelTameIdeal P s β q ≠ ⊥ := fun h0 ↦
        hq_pr.ne_zero ((Nat.cast_eq_zero (R := 𝓞 (P.E s))).1
          (Ideal.mem_bot.1 (by rw [← h0]; exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl))))
      have : Finite (𝓞 (P.E s) ⧸ levelWildIdeal P s (p := p) β) := Ideal.finiteQuotientOfFreeOfNeBot _ hIA_ne
      have : Finite (𝓞 (P.E s) ⧸ levelTameIdeal P s β q) := Ideal.finiteQuotientOfFreeOfNeBot _ hIq_ne
      have : Finite (𝓞 (P.E s) ⧸ levelDualWildIdeal P s (p := p) β) := Ideal.finiteQuotientOfFreeOfNeBot _ hIB_ne
      let : Fintype (𝓞 (P.E s) ⧸ levelWildIdeal P s (p := p) β) := Fintype.ofFinite _
      let : Fintype (𝓞 (P.E s) ⧸ levelTameIdeal P s β q) := Fintype.ofFinite _
      let : Fintype (𝓞 (P.E s) ⧸ levelDualWildIdeal P s (p := p) β) := Fintype.ofFinite _
      let e_crt := levelResidueCRT P s hp₀ hp₁ hne hp_lvl hspl₀ hspl₁ hβ_norm hβ_cop 𝔪 h𝔪
      ∀ z : Multiplicative (𝓞 (P.E s) ⧸ levelDualWildIdeal P s (p := p) β),
        thetaEval C_tc (vac_z z) =
          entireTheta (a • (((crtWeilLevelBundle (p := p) 𝔪 e_crt).basis ((1, 1), z) :
            levelIndicatorSpan 𝔪) : 𝒮 (rankOneModel (E := P.E s)))) ∘
            cmActionFock (P.E s) (Unit × Unit) (algebraMap (𝓞 P.F) (𝓞 (P.E s)) β))
    (h_vac_li : LinearIndependent (IsLocalRing.ResidueField (embValRing (p := p)))
      (fun z ↦ pullSections (residue (embValRing (p := p))) cart.w rfl (vac_z z)))
    [FiniteDimensional (IsLocalRing.ResidueField (embValRing (p := p)))
      ((K_line.pull ι).H0 (IsLocalRing.ResidueField (embValRing (p := p))))]
    (h_dim : Module.finrank (IsLocalRing.ResidueField (embValRing (p := p)))
      ((K_line.pull ι).H0 (IsLocalRing.ResidueField (embValRing (p := p)))) ≤ Fintype.card 𝔪.ResidueRing)
    (frame : MvPowerSeries (P.Φ s) (valRingCp p))
    (coord : P.Φ s → MvPowerSeries (P.Φ s) (valRingCp p))
    (hfu : IsUnit (MvPowerSeries.constantCoeff frame))
    (hcz : ∀ τ, MvPowerSeries.constantCoeff (coord τ) = 0)
    (hjac : IsUnit (Matrix.of fun τ₁ τ₂ : P.Φ s ↦
      MvPowerSeries.coeff (Finsupp.single τ₂ 1) (coord τ₁)).det)
    (hcomp : ∀ (v : K_line.H0 (embValRing (p := p))) (φ : levelIndicatorSpan 𝔪),
      thetaEval C_tc v = entireTheta (a • (φ : 𝒮 (rankOneModel (E := P.E s)))) ∘
        cmActionFock (P.E s) (Unit × Unit) (algebraMap (𝓞 P.F) (𝓞 (P.E s)) β) →
      markedOneJet (p := p) d a marks (φ : 𝒮 (rankOneModel (E := P.E s))) =
        jetFrameMap (R := embValRing (p := p)) d
          (frame.map (valRingCp p).subtype)
          (T := fun τ ↦ (coord τ).map (valRingCp p).subtype)
          (fun τ ↦ by rw [MvPowerSeries.constantCoeff_map, hcz τ, map_zero])
          (sectionExpansion K_line i_lvl
            (exists_jetTower V_et (K_line.opens i_lvl) z_et o h_et hatV hatL).choose v)) :
    ∃ G : MarkedLevelSections 𝔪 p d a
        (∏ τ : P.Φ s, Φ τ (algebraMap P.F (P.E s) (β : P.F))) marks,
      ‖(ιₚ G.c : ℂ_[p])‖ = 1 := by
  let q : ℕ := if p = p₀ then p₁ else p₀
  let βE : 𝓞 (P.E s) := algebraMap (𝓞 P.F) (𝓞 (P.E s)) β
  let I_A := levelWildIdeal P s (p := p) β
  let I_q := levelTameIdeal P s β q
  let I_B := levelDualWildIdeal P s (p := p) β
  have hfact := mixedRow_level_factorization P s (p := p) hp₀ hp₁ hne hp_lvl hspl₀ hspl₁
    hβ_norm hβ_cop
  have hq_pr : q.Prime := by
    rcases hp_lvl with rfl | rfl
    · simpa [q] using hp₁
    · simpa [q, hne.symm] using hp₀
  have hβE_ne : βE ≠ 0 := by
    intro h0
    have hmul := congrArg (algebraMap (𝓞 P.F) (𝓞 (P.E s))) hβ_norm
    rw [map_mul, show algebraMap (𝓞 P.F) (𝓞 (P.E s)) β = 0 from h0, zero_mul, map_natCast] at hmul
    exact mul_ne_zero hp₀.ne_zero hp₁.ne_zero (Nat.cast_eq_zero.1 hmul.symm)
  have hIA_ne : I_A ≠ ⊥ := fun h0 ↦
    hp.out.ne_zero (Nat.cast_eq_zero.1 (Ideal.mem_bot.1 (by rw [← h0]; exact hfact.2.2.2.2.2.2.2.2.1)))
  have hIB_ne : I_B ≠ ⊥ := fun h0 ↦
    hp.out.ne_zero (Nat.cast_eq_zero.1 (Ideal.mem_bot.1 (by rw [← h0]; exact hfact.2.2.2.2.2.2.2.2.2.2)))
  have hIq_ne : I_q ≠ ⊥ := fun h0 ↦
    hq_pr.ne_zero (Nat.cast_eq_zero.1 (Ideal.mem_bot.1
      (by rw [← h0]; exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl))))
  have : Finite (𝓞 (P.E s) ⧸ I_A) := Ideal.finiteQuotientOfFreeOfNeBot _ hIA_ne
  have : Finite (𝓞 (P.E s) ⧸ I_q) := Ideal.finiteQuotientOfFreeOfNeBot _ hIq_ne
  have : Finite (𝓞 (P.E s) ⧸ I_B) := Ideal.finiteQuotientOfFreeOfNeBot _ hIB_ne
  let : Fintype (𝓞 (P.E s) ⧸ I_A) := Fintype.ofFinite _
  let : Fintype (𝓞 (P.E s) ⧸ I_q) := Fintype.ofFinite _
  let : Fintype (𝓞 (P.E s) ⧸ I_B) := Fintype.ofFinite _
  let e_crt := levelResidueCRT P s hp₀ hp₁ hne hp_lvl hspl₀ hspl₁ hβ_norm hβ_cop 𝔪 h𝔪
  -- Step 1: Build ALL integral weight sections `w` and `generic` from `vac_z`.
  obtain ⟨w, generic, hgen_eval, hw_gen⟩ :=
    exists_integral_weightSections_of_dualWildComponents (p := p) 𝔪 βE hβE_ne h𝔪 e_crt
      U L K_line hΛ hpull equivariant adjoint C_tc hχ (a := a) ha vac_z hvac_z h_eval_range
  have hw_eval (x : (Multiplicative (𝓞 (P.E s) ⧸ I_A) × Multiplicative (𝓞 (P.E s) ⧸ I_q)) ×
      Multiplicative (𝓞 (P.E s) ⧸ I_B)) :
      thetaEval C_tc (w x) =
        entireTheta (a • (((crtWeilLevelBundle (p := p) 𝔪 e_crt).basis x :
          levelIndicatorSpan 𝔪) : 𝒮 (rankOneModel (E := P.E s)))) ∘
          cmActionFock (P.E s) (Unit × Unit) βE := by
    rw [hgen_eval (w x), hw_gen x]
  -- Step 2: Check `p` kills `R_P`, `R_B`, and `¬ p ∣ |R_C|`, plus `Subsingleton (𝓞 (P.E s) ⧸ I_A)`.
  have hp_P : ∀ x : 𝓞 (P.E s) ⧸ I_A, (p : ℕ) • x = 0 := fun x ↦
    Quotient.inductionOn' x fun r ↦ by
      change Ideal.Quotient.mk I_A (p • r) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, nsmul_eq_mul]
      exact Ideal.mul_mem_right r I_A hfact.2.2.2.2.2.2.2.2.1
  have hp_B : ∀ x : 𝓞 (P.E s) ⧸ I_B, (p : ℕ) • x = 0 := fun x ↦
    Quotient.inductionOn' x fun r ↦ by
      change Ideal.Quotient.mk I_B (p • r) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, nsmul_eq_mul]
      exact Ideal.mul_mem_right r I_B hfact.2.2.2.2.2.2.2.2.2.2
  have hp_C : ¬ p ∣ Fintype.card (𝓞 (P.E s) ⧸ I_q) := by
    have hcard_Iq : Fintype.card (𝓞 (P.E s) ⧸ I_q) = Ideal.absNorm I_q := by
      rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
    rw [hcard_Iq]
    exact hfact.2.2.2.2.2.2.1
  have hIA_top : I_A = ⊤ := by
    dsimp only [I_A, levelWildIdeal]
    rw [hdef_empty, Finset.prod_empty, Ideal.one_eq_top]
  have hsub_P : Subsingleton (Multiplicative (𝓞 (P.E s) ⧸ I_A)) := by
    have hsub_R : Subsingleton (𝓞 (P.E s) ⧸ I_A) := by
      refine ⟨fun x y ↦ Quotient.inductionOn₂' x y fun r₁ r₂ ↦ ?_⟩
      change Ideal.Quotient.mk I_A r₁ = Ideal.Quotient.mk I_A r₂
      rw [Ideal.Quotient.eq, hIA_top]
      trivial
    exact ⟨fun a₁ a₂ ↦ Multiplicative.toAdd.injective (Subsingleton.elim _ _)⟩
  -- Step 3: Wild-fiber linear independence on `P_wild × B_dual` reduces directly to `h_vac_li`!
  have h_wild_li : LinearIndependent (IsLocalRing.ResidueField (embValRing (p := p)))
      (fun az : Multiplicative (𝓞 (P.E s) ⧸ I_A) × Multiplicative (𝓞 (P.E s) ⧸ I_B) ↦
        pullSections (residue (embValRing (p := p))) cart.w rfl (w ((az.1, 1), az.2))) := by
    have hw_eq_vac (az : Multiplicative (𝓞 (P.E s) ⧸ I_A) × Multiplicative (𝓞 (P.E s) ⧸ I_B)) :
        w ((az.1, 1), az.2) = vac_z az.2 := by
      apply thetaEval_injective U C_tc
      rw [Subsingleton.elim az.1 (1 : Multiplicative (𝓞 (P.E s) ⧸ I_A)), hw_eval ((1, 1), az.2),
        hvac_z az.2]
    have hfun : (fun az : Multiplicative (𝓞 (P.E s) ⧸ I_A) × Multiplicative (𝓞 (P.E s) ⧸ I_B) ↦
        pullSections (residue (embValRing (p := p))) cart.w rfl (w ((az.1, 1), az.2))) =
        (fun z ↦ pullSections (residue (embValRing (p := p))) cart.w rfl (vac_z z)) ∘ Prod.snd := by
      funext az
      exact congrArg _ (hw_eq_vac az)
    rw [hfun]
    have hsnd_inj : Function.Injective (Prod.snd :
        Multiplicative (𝓞 (P.E s) ⧸ I_A) × Multiplicative (𝓞 (P.E s) ⧸ I_B) →
          Multiplicative (𝓞 (P.E s) ⧸ I_B)) := fun p₁ p₂ h ↦
      Prod.ext (Subsingleton.elim _ _) h
    exact h_vac_li.comp Prod.snd hsnd_inj
  -- Step 4: Upgrade `h_wild_li` to the FULL special-fibre basis `(b, hred)` via `C_tame`-eigenspaces!
  obtain ⟨b, hred⟩ := exists_tameEigenspace_basis_of_wildFiber_li (p := p) 𝔪 βE hβE_ne h𝔪 e_crt
    hp_P hp_B hp_C ι cart hF_const U L K_line hΛ hpull equivariant adjoint C_tc hχ a w hw_eval
    h_wild_li h_dim
  -- Step 5: Assemble `MarkedLevelSections` via `exists_markedLevelSections_of_pureCaseB`!
  exact exists_markedLevelSections_of_pureCaseB P s hp₀ hp₁ hne hp_lvl hspl₀ hspl₁ hβ_norm hβ_cop
    hdef_empty 𝔪 h𝔪 d hd a marks ι cart K_line M hF_const pow i_lvl V_et z_et o h_et hatV hatL
    w b hred V₃ Vᵣ h₃ e₃ hᵣ eᵣ generic hw_gen frame coord hfu hcz hjac
    (fun v ↦ hcomp v (generic v) (hgen_eval v))

open Classical in
/-- **End-to-End General Mixed-Row & Pure Case A `MarkedLevelSections` from Canonical `P_wild`
Kernel Quotient + Wild-Fiber Linear Independence:**
for EVERY totally real `k`, EVERY split level prime `p ∈ {p₀, p₁}`, and EVERY mixed or pure row
`(βE) = I_A * I_B * I_q`, composes:
- `isCoprime_starIdeal_levelWildIdeal_span_beta` + `exists_wildKernel_hom_and_pullback_shift`
  (canonical `p`-torsion kernel `z_int`, `z_fib` and exact `P_wild`-shift lifts),
- `DescendedLevelLine.ofEtaleKernel` (at `z_fib`, with `ExpChar`/`PerfectRing`/`a ^ p = 1` automatic),
- `exists_integral_weightSections_of_dualWildComponents` (ALL `w` and `generic` from `vac_z`),
- `exists_tameEigenspace_basis_of_wildFiber_li` (full special-fibre basis `(b, hred)` from ONLY
  the single `y = 1` wild fiber `P_wild × B_dual`),
- `deckAction_perm_of_wildKernel` (`hperm` AUTOMATICALLY with zero phase assumption!), and
- `exists_markedLevelSections_of_descendedLevelLine`,
to discharge `∃ G : MarkedLevelSections 𝔪 p d a D_β marks, ‖ιₚ G.c‖ = 1`! -/
theorem exists_markedLevelSections_of_wildKernelQuotient_and_wildFiber {k : Type} [Field k]
    [NumberField k] [IsTotallyReal k] (P : Parameters k) (s : ℕ)
    {p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    {β : 𝓞 P.F} {p₀ p₁ : ℕ} (hp₀ : p₀.Prime) (hp₁ : p₁.Prime) (hne : p₀ ≠ p₁)
    (hp_lvl : p = p₀ ∨ p = p₁)
    (hspl₀ : SplitsCompletely (P.E s) p₀) (hspl₁ : SplitsCompletely (P.E s) p₁)
    (hβ_norm : β * star β = ((p₀ * p₁ : ℕ) : 𝓞 P.F))
    (hβ_cop : Ideal.span ({β} : Set (𝓞 P.F)) ⊔ Ideal.span ({star β} : Set (𝓞 P.F)) = ⊤)
    (𝔪 : Modulus (P.E s))
    (h𝔪 : 𝔪.ideal = Ideal.span ({algebraMap (𝓞 P.F) (𝓞 (P.E s)) β} : Set (𝓞 (P.E s))))
    (d : ℕ) (hd : 3 * d + 2 ≤ min p₀ p₁)
    (a : ℂ) (ha : a ≠ 0) (marks : P.Φ s → ℂ)
    {I_K J_L J₀ J_V : Type} [Finite J_V]
    {A : Over (Spec (CommRingCat.of (embValRing (p := p))))} [IsAbelianScheme A]
    [ModuleObj (𝓞 (P.E s)) A]
    {F : Over (Spec (CommRingCat.of (IsLocalRing.ResidueField (embValRing (p := p)))))} [AddObj F]
    (ι : F.left ⟶ A.left)
    (cart : IsPullback ι F.hom A.hom (specMap (residue (embValRing (p := p)))))
    (hF_const : HasConstFunctions F.hom)
    (L : LineBundle A.left J_L) (K_line : LineBundle A.left I_K)
    (L₀_fib : LineBundle F.left J₀) (V_wild : LineBundle F.left J_V)
    (hsym : L₀_fib.picClass.ParallelogramLaw (A := F))
    (emb_wild : V_wild.IsProjEmbedding F.hom)
    (hwild : V_wild.picClass = (L₀_fib.pow p).picClass)
    (hlevel_fib : (K_line.pull ι).picClass =
      (L₀_fib.pow (p * (if p = p₀ then p₁ else p₀))).picClass)
    (U : Uniformisation A (InfinitePlace (P.E s) × (Unit × Unit) → ℂ))
    (hΛ : U.lattice = realLattice (P.E s) (Unit × Unit))
    (hpull : K_line.picClass = (L.pull ((algebraMap (𝓞 P.F) (𝓞 (P.E s)) β) • 𝟙 A).left).picClass)
    (equivariant : ∀ (c : 𝓞 (P.E s)) z,
      U.expMap (cmActionFock (P.E s) (Unit × Unit) c z) = c • U.expMap z)
    (adjoint : ∀ x y : A ⟶ A,
      L.picClass.pairing x ((algebraMap (𝓞 P.F) (𝓞 (P.E s)) β) • y) =
        L.picClass.pairing (star (algebraMap (𝓞 P.F) (𝓞 (P.E s)) β) • x) y)
    {χ : (InfinitePlace (P.E s) × (Unit × Unit) → ℂ) → ℂ}
    {θ : (InfinitePlace (P.E s) × (Unit × Unit) → ℂ) → I_K → ℂ}
    (C_tc : HasThetaCoords U.lattice (atGeneric U.expMap) K_line
      (pullForm (cmActionFock (P.E s) (Unit × Unit) (algebraMap (𝓞 P.F) (𝓞 (P.E s)) β))
        (fockForm _)) χ θ)
    (hχ : ∀ z ∈ U.lattice, IsOfFinOrder (χ z))
    (z_int : Additive (Multiplicative (𝓞 (P.E s) ⧸ levelWildIdeal P s (p := p) β)) →+
      (𝟙_ (Over (Spec (CommRingCat.of (embValRing (p := p))))) ⟶ A))
    (z_fib : Additive (Multiplicative (𝓞 (P.E s) ⧸ levelWildIdeal P s (p := p) β)) →+
      (𝟙_ (Over (Spec (CommRingCat.of (IsLocalRing.ResidueField (embValRing (p := p)))))) ⟶ F))
    (hz_sq : ∀ x, (translation (z_fib x)).left ≫ ι = ι ≫ (translation (z_int x)).left)
    (hz_lift :
      let q : ℕ := if p = p₀ then p₁ else p₀
      have hfact := mixedRow_level_factorization P s (p := p) hp₀ hp₁ hne hp_lvl hspl₀ hspl₁
        hβ_norm hβ_cop
      have hq_pr : q.Prime := by
        rcases hp_lvl with rfl | rfl
        · simpa [q] using hp₁
        · simpa [q, hne.symm] using hp₀
      have hIA_ne : levelWildIdeal P s (p := p) β ≠ ⊥ := fun h0 ↦
        hp.out.ne_zero ((Nat.cast_eq_zero (R := 𝓞 (P.E s))).1
          (Ideal.mem_bot.1 (by rw [← h0]; exact hfact.2.2.2.2.2.2.2.2.1)))
      have hIB_ne : levelDualWildIdeal P s (p := p) β ≠ ⊥ := fun h0 ↦
        hp.out.ne_zero ((Nat.cast_eq_zero (R := 𝓞 (P.E s))).1
          (Ideal.mem_bot.1 (by rw [← h0]; exact hfact.2.2.2.2.2.2.2.2.2.2)))
      have hIq_ne : levelTameIdeal P s β q ≠ ⊥ := fun h0 ↦
        hq_pr.ne_zero ((Nat.cast_eq_zero (R := 𝓞 (P.E s))).1
          (Ideal.mem_bot.1 (by rw [← h0]; exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl))))
      have : Finite (𝓞 (P.E s) ⧸ levelWildIdeal P s (p := p) β) := Ideal.finiteQuotientOfFreeOfNeBot _ hIA_ne
      have : Finite (𝓞 (P.E s) ⧸ levelTameIdeal P s β q) := Ideal.finiteQuotientOfFreeOfNeBot _ hIq_ne
      have : Finite (𝓞 (P.E s) ⧸ levelDualWildIdeal P s (p := p) β) := Ideal.finiteQuotientOfFreeOfNeBot _ hIB_ne
      let : Fintype (𝓞 (P.E s) ⧸ levelWildIdeal P s (p := p) β) := Fintype.ofFinite _
      let : Fintype (𝓞 (P.E s) ⧸ levelTameIdeal P s β q) := Fintype.ofFinite _
      let : Fintype (𝓞 (P.E s) ⧸ levelDualWildIdeal P s (p := p) β) := Fintype.ofFinite _
      let e_crt := levelResidueCRT P s hp₀ hp₁ hne hp_lvl hspl₀ hspl₁ hβ_norm hβ_cop 𝔪 h𝔪
      let B_crt := crtWeilLevelBundle (p := p) 𝔪 e_crt
      ∀ (h : Multiplicative (𝓞 (P.E s) ⧸ levelWildIdeal P s (p := p) β)),
        ∃ (Ψ : Module.End (embValRing (p := p)) (K_line.H0 (embValRing (p := p))))
          (u : (embValRing (p := p))ˣ),
          IsTranslationLift K_line (z_int (Additive.ofMul h)) Ψ ∧
          ∀ (w : K_line.H0 (embValRing (p := p))) (φ : levelIndicatorSpan 𝔪),
            thetaEval C_tc w = entireTheta (a • (φ : 𝒮 (rankOneModel (E := P.E s)))) ∘
              cmActionFock (P.E s) (Unit × Unit) (algebraMap (𝓞 P.F) (𝓞 (P.E s)) β) →
            thetaEval C_tc (Ψ w) =
              (algebraMap (embValRing (p := p)) ℂ u •
                entireTheta (a • ((B_crt.action ((h, 1), 1) φ : levelIndicatorSpan 𝔪) :
                  𝒮 (rankOneModel (E := P.E s))))) ∘
                cmActionFock (P.E s) (Unit × Unit) (algebraMap (𝓞 P.F) (𝓞 (P.E s)) β))
    {Q : Over (Spec (CommRingCat.of (IsLocalRing.ResidueField (embValRing (p := p)))))} [AddObj Q]
    (q_et : F ⟶ Q) [IsAdditive q_et] [Etale q_et.left] [Surjective q_et.left] [QuasiCompact q_et.left]
    (hz_inj : Function.Injective z_fib)
    (hkilled : ∀ x, z_fib x ≫ q_et = 0)
    (hkerPoints : ∀ (K : Type) [Field K] [IsAlgClosed K]
      (b : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of (IsLocalRing.ResidueField (embValRing (p := p)))))
      (x : Over.mk b ⟶ F), x ≫ q_et = 0 → ∃ y, x = toUnit _ ≫ z_fib y)
    (i_lvl : I_K) (V_et : A.left.Opens)
    (z_et : P.Φ s → Γ(A.left, V_et))
    (o : Over.mk (𝟙 (Spec (CommRingCat.of (embValRing (p := p))))) ⟶ A)
    (h_et : IsEtaleChart A.hom V_et z_et)
    (hatV : LandsIn o.left V_et) (hatL : LandsIn o.left (K_line.opens i_lvl))
    (h_eval_range : ∀ v : K_line.H0 (embValRing (p := p)),
      ∃ φ : levelIndicatorSpan 𝔪,
        thetaEval C_tc v = entireTheta (a • (φ : 𝒮 (rankOneModel (E := P.E s)))) ∘
          cmActionFock (P.E s) (Unit × Unit) (algebraMap (𝓞 P.F) (𝓞 (P.E s)) β))
    (vac_z : Multiplicative (𝓞 (P.E s) ⧸ levelDualWildIdeal P s (p := p) β) →
      K_line.H0 (embValRing (p := p)))
    (hvac_z :
      let q : ℕ := if p = p₀ then p₁ else p₀
      have hfact := mixedRow_level_factorization P s (p := p) hp₀ hp₁ hne hp_lvl hspl₀ hspl₁
        hβ_norm hβ_cop
      have hq_pr : q.Prime := by
        rcases hp_lvl with rfl | rfl
        · simpa [q] using hp₁
        · simpa [q, hne.symm] using hp₀
      have hIA_ne : levelWildIdeal P s (p := p) β ≠ ⊥ := fun h0 ↦
        hp.out.ne_zero ((Nat.cast_eq_zero (R := 𝓞 (P.E s))).1
          (Ideal.mem_bot.1 (by rw [← h0]; exact hfact.2.2.2.2.2.2.2.2.1)))
      have hIB_ne : levelDualWildIdeal P s (p := p) β ≠ ⊥ := fun h0 ↦
        hp.out.ne_zero ((Nat.cast_eq_zero (R := 𝓞 (P.E s))).1
          (Ideal.mem_bot.1 (by rw [← h0]; exact hfact.2.2.2.2.2.2.2.2.2.2)))
      have hIq_ne : levelTameIdeal P s β q ≠ ⊥ := fun h0 ↦
        hq_pr.ne_zero ((Nat.cast_eq_zero (R := 𝓞 (P.E s))).1
          (Ideal.mem_bot.1 (by rw [← h0]; exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl))))
      have : Finite (𝓞 (P.E s) ⧸ levelWildIdeal P s (p := p) β) := Ideal.finiteQuotientOfFreeOfNeBot _ hIA_ne
      have : Finite (𝓞 (P.E s) ⧸ levelTameIdeal P s β q) := Ideal.finiteQuotientOfFreeOfNeBot _ hIq_ne
      have : Finite (𝓞 (P.E s) ⧸ levelDualWildIdeal P s (p := p) β) := Ideal.finiteQuotientOfFreeOfNeBot _ hIB_ne
      let : Fintype (𝓞 (P.E s) ⧸ levelWildIdeal P s (p := p) β) := Fintype.ofFinite _
      let : Fintype (𝓞 (P.E s) ⧸ levelTameIdeal P s β q) := Fintype.ofFinite _
      let : Fintype (𝓞 (P.E s) ⧸ levelDualWildIdeal P s (p := p) β) := Fintype.ofFinite _
      let e_crt := levelResidueCRT P s hp₀ hp₁ hne hp_lvl hspl₀ hspl₁ hβ_norm hβ_cop 𝔪 h𝔪
      ∀ z : Multiplicative (𝓞 (P.E s) ⧸ levelDualWildIdeal P s (p := p) β),
        thetaEval C_tc (vac_z z) =
          entireTheta (a • (((crtWeilLevelBundle (p := p) 𝔪 e_crt).basis ((1, 1), z) :
            levelIndicatorSpan 𝔪) : 𝒮 (rankOneModel (E := P.E s)))) ∘
            cmActionFock (P.E s) (Unit × Unit) (algebraMap (𝓞 P.F) (𝓞 (P.E s)) β))
    (h_wild_li :
      let q : ℕ := if p = p₀ then p₁ else p₀
      have hfact := mixedRow_level_factorization P s (p := p) hp₀ hp₁ hne hp_lvl hspl₀ hspl₁
        hβ_norm hβ_cop
      have hq_pr : q.Prime := by
        rcases hp_lvl with rfl | rfl
        · simpa [q] using hp₁
        · simpa [q, hne.symm] using hp₀
      have hIA_ne : levelWildIdeal P s (p := p) β ≠ ⊥ := fun h0 ↦
        hp.out.ne_zero ((Nat.cast_eq_zero (R := 𝓞 (P.E s))).1
          (Ideal.mem_bot.1 (by rw [← h0]; exact hfact.2.2.2.2.2.2.2.2.1)))
      have hIB_ne : levelDualWildIdeal P s (p := p) β ≠ ⊥ := fun h0 ↦
        hp.out.ne_zero ((Nat.cast_eq_zero (R := 𝓞 (P.E s))).1
          (Ideal.mem_bot.1 (by rw [← h0]; exact hfact.2.2.2.2.2.2.2.2.2.2)))
      have hIq_ne : levelTameIdeal P s β q ≠ ⊥ := fun h0 ↦
        hq_pr.ne_zero ((Nat.cast_eq_zero (R := 𝓞 (P.E s))).1
          (Ideal.mem_bot.1 (by rw [← h0]; exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl))))
      have : Finite (𝓞 (P.E s) ⧸ levelWildIdeal P s (p := p) β) := Ideal.finiteQuotientOfFreeOfNeBot _ hIA_ne
      have : Finite (𝓞 (P.E s) ⧸ levelTameIdeal P s β q) := Ideal.finiteQuotientOfFreeOfNeBot _ hIq_ne
      have : Finite (𝓞 (P.E s) ⧸ levelDualWildIdeal P s (p := p) β) := Ideal.finiteQuotientOfFreeOfNeBot _ hIB_ne
      let : Fintype (𝓞 (P.E s) ⧸ levelWildIdeal P s (p := p) β) := Fintype.ofFinite _
      let : Fintype (𝓞 (P.E s) ⧸ levelTameIdeal P s β q) := Fintype.ofFinite _
      let : Fintype (𝓞 (P.E s) ⧸ levelDualWildIdeal P s (p := p) β) := Fintype.ofFinite _
      let e_crt := levelResidueCRT P s hp₀ hp₁ hne hp_lvl hspl₀ hspl₁ hβ_norm hβ_cop 𝔪 h𝔪
      ∀ (w : ((Multiplicative (𝓞 (P.E s) ⧸ levelWildIdeal P s (p := p) β) ×
          Multiplicative (𝓞 (P.E s) ⧸ levelTameIdeal P s β q)) ×
          Multiplicative (𝓞 (P.E s) ⧸ levelDualWildIdeal P s (p := p) β)) →
          K_line.H0 (embValRing (p := p))),
        (∀ x, thetaEval C_tc (w x) =
          entireTheta (a • (((crtWeilLevelBundle (p := p) 𝔪 e_crt).basis x :
            levelIndicatorSpan 𝔪) : 𝒮 (rankOneModel (E := P.E s)))) ∘
            cmActionFock (P.E s) (Unit × Unit) (algebraMap (𝓞 P.F) (𝓞 (P.E s)) β)) →
        LinearIndependent (IsLocalRing.ResidueField (embValRing (p := p)))
          (fun az : Multiplicative (𝓞 (P.E s) ⧸ levelWildIdeal P s (p := p) β) ×
              Multiplicative (𝓞 (P.E s) ⧸ levelDualWildIdeal P s (p := p) β) ↦
            pullSections (residue (embValRing (p := p))) cart.w rfl (w ((az.1, 1), az.2))))
    [FiniteDimensional (IsLocalRing.ResidueField (embValRing (p := p)))
      ((K_line.pull ι).H0 (IsLocalRing.ResidueField (embValRing (p := p))))]
    (h_dim : Module.finrank (IsLocalRing.ResidueField (embValRing (p := p)))
      ((K_line.pull ι).H0 (IsLocalRing.ResidueField (embValRing (p := p)))) ≤ Fintype.card 𝔪.ResidueRing)
    (h_quot_amp : ∀ (J_M : Type) (M_Q : LineBundle Q.left J_M),
      (K_line.pull ι).picClass = ((M_Q.pow (if p = p₀ then p₁ else p₀)).pull q_et.left).picClass →
      ∃ (I₃ Iᵣ : Type) (V₃ : LineBundle Q.left I₃) (Vᵣ : LineBundle Q.left Iᵣ),
        (M_Q.pow 3).picClass = V₃.picClass ∧ V₃.IsProjEmbedding Q.hom ∧
        (M_Q.pow ((if p = p₀ then p₁ else p₀) - 3 * d)).picClass = Vᵣ.picClass ∧
        Vᵣ.IsLinearSystem)
    (frame : MvPowerSeries (P.Φ s) (valRingCp p))
    (coord : P.Φ s → MvPowerSeries (P.Φ s) (valRingCp p))
    (hfu : IsUnit (MvPowerSeries.constantCoeff frame))
    (hcz : ∀ τ, MvPowerSeries.constantCoeff (coord τ) = 0)
    (hjac : IsUnit (Matrix.of fun τ₁ τ₂ : P.Φ s ↦
      MvPowerSeries.coeff (Finsupp.single τ₂ 1) (coord τ₁)).det)
    (hcomp : ∀ (v : K_line.H0 (embValRing (p := p))) (φ : levelIndicatorSpan 𝔪),
      thetaEval C_tc v = entireTheta (a • (φ : 𝒮 (rankOneModel (E := P.E s)))) ∘
        cmActionFock (P.E s) (Unit × Unit) (algebraMap (𝓞 P.F) (𝓞 (P.E s)) β) →
      markedOneJet (p := p) d a marks (φ : 𝒮 (rankOneModel (E := P.E s))) =
        jetFrameMap (R := embValRing (p := p)) d
          (frame.map (valRingCp p).subtype)
          (T := fun τ ↦ (coord τ).map (valRingCp p).subtype)
          (fun τ ↦ by rw [MvPowerSeries.constantCoeff_map, hcz τ, map_zero])
          (sectionExpansion K_line i_lvl
            (exists_jetTower V_et (K_line.opens i_lvl) z_et o h_et hatV hatL).choose v)) :
    ∃ G : MarkedLevelSections 𝔪 p d a
        (∏ τ : P.Φ s, Φ τ (algebraMap P.F (P.E s) (β : P.F))) marks,
      ‖(ιₚ G.c : ℂ_[p])‖ = 1 := by
  let O := embValRing (p := p)
  let κ := IsLocalRing.ResidueField O
  let q : ℕ := if p = p₀ then p₁ else p₀
  let βE : 𝓞 (P.E s) := algebraMap (𝓞 P.F) (𝓞 (P.E s)) β
  let I_A := levelWildIdeal P s (p := p) β
  let I_q := levelTameIdeal P s β q
  let I_B := levelDualWildIdeal P s (p := p) β
  have hfact := mixedRow_level_factorization P s (p := p) hp₀ hp₁ hne hp_lvl hspl₀ hspl₁
    hβ_norm hβ_cop
  have hq_pr : q.Prime := by
    rcases hp_lvl with rfl | rfl
    · simpa [q] using hp₁
    · simpa [q, hne.symm] using hp₀
  have hβE_ne : βE ≠ 0 := by
    intro h0
    have hmul := congrArg (algebraMap (𝓞 P.F) (𝓞 (P.E s))) hβ_norm
    rw [map_mul, show algebraMap (𝓞 P.F) (𝓞 (P.E s)) β = 0 from h0, zero_mul, map_natCast] at hmul
    exact mul_ne_zero hp₀.ne_zero hp₁.ne_zero (Nat.cast_eq_zero.1 hmul.symm)
  have hIA_ne : I_A ≠ ⊥ := fun h0 ↦
    hp.out.ne_zero (Nat.cast_eq_zero.1 (Ideal.mem_bot.1 (by rw [← h0]; exact hfact.2.2.2.2.2.2.2.2.1)))
  have hIB_ne : I_B ≠ ⊥ := fun h0 ↦
    hp.out.ne_zero (Nat.cast_eq_zero.1 (Ideal.mem_bot.1 (by rw [← h0]; exact hfact.2.2.2.2.2.2.2.2.2.2)))
  have hIq_ne : I_q ≠ ⊥ := fun h0 ↦
    hq_pr.ne_zero (Nat.cast_eq_zero.1 (Ideal.mem_bot.1
      (by rw [← h0]; exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl))))
  have : Finite (𝓞 (P.E s) ⧸ I_A) := Ideal.finiteQuotientOfFreeOfNeBot _ hIA_ne
  have : Finite (𝓞 (P.E s) ⧸ I_q) := Ideal.finiteQuotientOfFreeOfNeBot _ hIq_ne
  have : Finite (𝓞 (P.E s) ⧸ I_B) := Ideal.finiteQuotientOfFreeOfNeBot _ hIB_ne
  let : Fintype (𝓞 (P.E s) ⧸ I_A) := Fintype.ofFinite _
  let : Fintype (𝓞 (P.E s) ⧸ I_q) := Fintype.ofFinite _
  let : Fintype (𝓞 (P.E s) ⧸ I_B) := Fintype.ofFinite _
  let e_crt := levelResidueCRT P s hp₀ hp₁ hne hp_lvl hspl₀ hspl₁ hβ_norm hβ_cop 𝔪 h𝔪
  -- Step 1: Build ALL integral weight sections `w` and `generic` from `vac_z`.
  obtain ⟨w, generic, hgen_eval, hw_gen⟩ :=
    exists_integral_weightSections_of_dualWildComponents (p := p) 𝔪 βE hβE_ne h𝔪 e_crt
      U L K_line hΛ hpull equivariant adjoint C_tc hχ (a := a) ha vac_z hvac_z h_eval_range
  have hw_eval (x : (Multiplicative (𝓞 (P.E s) ⧸ I_A) × Multiplicative (𝓞 (P.E s) ⧸ I_q)) ×
      Multiplicative (𝓞 (P.E s) ⧸ I_B)) :
      thetaEval C_tc (w x) =
        entireTheta (a • (((crtWeilLevelBundle (p := p) 𝔪 e_crt).basis x :
          levelIndicatorSpan 𝔪) : 𝒮 (rankOneModel (E := P.E s)))) ∘
          cmActionFock (P.E s) (Unit × Unit) βE := by
    rw [hgen_eval (w x), hw_gen x]
  -- Step 2: Check `p` kills `R_P`, `R_B`, and `¬ p ∣ |R_C|`.
  have hp_P : ∀ x : 𝓞 (P.E s) ⧸ I_A, (p : ℕ) • x = 0 := fun x ↦
    Quotient.inductionOn' x fun r ↦ by
      change Ideal.Quotient.mk I_A (p • r) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, nsmul_eq_mul]
      exact Ideal.mul_mem_right r I_A hfact.2.2.2.2.2.2.2.2.1
  have hp_B : ∀ x : 𝓞 (P.E s) ⧸ I_B, (p : ℕ) • x = 0 := fun x ↦
    Quotient.inductionOn' x fun r ↦ by
      change Ideal.Quotient.mk I_B (p • r) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, nsmul_eq_mul]
      exact Ideal.mul_mem_right r I_B hfact.2.2.2.2.2.2.2.2.2.2
  have hp_C : ¬ p ∣ Fintype.card (𝓞 (P.E s) ⧸ I_q) := by
    have hcard_Iq : Fintype.card (𝓞 (P.E s) ⧸ I_q) = Ideal.absNorm I_q := by
      rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
    rw [hcard_Iq]
    exact hfact.2.2.2.2.2.2.1
  have hw_li := h_wild_li w hw_eval
  -- Step 3: Upgrade wild-fiber linear independence to full special-fibre basis `(b, hred)`.
  obtain ⟨b, hred⟩ := exists_tameEigenspace_basis_of_wildFiber_li (p := p) 𝔪 βE hβE_ne h𝔪 e_crt
    hp_P hp_B hp_C ι cart hF_const U L K_line hΛ hpull equivariant adjoint
    C_tc hχ a w hw_eval hw_li h_dim
  -- Step 4: Build `DescendedLevelLine` via `DescendedLevelLine.ofEtaleKernel` (ExpChar/PerfectRing auto!).
  have : CharP κ p := charP_placeResidue (p := p)
  have : ExpChar κ p := ExpChar.prime hp.out
  have : PerfectRing κ p := by
    have : IsAlgClosed κ := inferInstance
    infer_instance
  have h11_ne : pullSections (residue O) cart.w rfl (w ((1, 1), 1)) ≠ 0 :=
    hw_li.ne_zero (1, 1)
  have : Nontrivial ((K_line.pull ι).H0 κ) := ⟨⟨_, 0, h11_ne⟩⟩
  have expP : ∀ x : Multiplicative (𝓞 (P.E s) ⧸ I_A), x ^ (p ^ 1) = 1 := fun x ↦ by
    rw [pow_one]
    change Multiplicative.ofAdd (p • Multiplicative.toAdd x) = 1
    rw [hp_P, ofAdd_zero]
  let G_line : DescendedLevelLine O (Multiplicative (𝓞 (P.E s) ⧸ I_A)) q :=
    DescendedLevelLine.ofEtaleKernel ι cart q_et K_line L₀_fib V_wild z_fib p 1 q
      hF_const hsym emb_wild (by rw [pow_one]; exact hwild)
      (by rw [pow_one]; exact hlevel_fib) expP hz_inj hkilled hkerPoints
  have : Etale G_line.q.left := ‹Etale q_et.left›
  -- Step 5: Automatically prove `hperm` via `deckAction_perm_of_wildKernel`!
  have hΨ_on_w (h : Multiplicative (𝓞 (P.E s) ⧸ I_A)) :
      ∃ (Ψ : Module.End O (K_line.H0 O)) (u : Oˣ),
        IsTranslationLift K_line (z_int (Additive.ofMul h)) Ψ ∧
        ∀ (a_P : Multiplicative (𝓞 (P.E s) ⧸ I_A))
          (y : Multiplicative (𝓞 (P.E s) ⧸ I_q))
          (z : Multiplicative (𝓞 (P.E s) ⧸ I_B)),
          Ψ (w ((a_P, y), z)) = (u : O) • w ((h * a_P, y), z) := by
    obtain ⟨Ψ, u, hΨ_lift, hΨ_eval⟩ := hz_lift h
    refine ⟨Ψ, u, hΨ_lift, fun a_P y z ↦ ?_⟩
    apply thetaEval_injective U C_tc
    rw [hΨ_eval (w ((a_P, y), z)) ((crtWeilLevelBundle (p := p) 𝔪 e_crt).basis ((a_P, y), z))
      (hw_eval ((a_P, y), z)), (thetaEval C_tc).map_smul, hw_eval ((h * a_P, y), z),
      (crtWeilLevelBundle (p := p) 𝔪 e_crt).perm h a_P y z]
    funext t
    change (algebraMap O ℂ (u : O)) * _ = (algebraMap O ℂ (u : O)) * _
    rfl
  have hperm : ∀ (h a_P : Multiplicative (𝓞 (P.E s) ⧸ I_A))
      (y : Multiplicative (𝓞 (P.E s) ⧸ I_q))
      (z : Multiplicative (𝓞 (P.E s) ⧸ I_B)),
      G_line.action h (b ((a_P, y), z)) = b ((h * a_P, y), z) := by
    have hperm_red := deckAction_perm_of_wildKernel (p := p) ι (residue O) cart
      hF_const K_line (fun x ↦ by simpa only [pow_one] using expP x) z_int z_fib hz_sq w hΨ_on_w
      (1 : Multiplicative (𝓞 (P.E s) ⧸ I_B)) h11_ne G_line.action G_line.lift
    intro h a_P y z
    rw [hred ((a_P, y), z), hred ((h * a_P, y), z)]
    exact hperm_red h a_P y z
  -- Step 6: Obtain quotient ampleness `(V₃, Vᵣ)` for `G_line.M` and assemble `MarkedLevelSections`!
  obtain ⟨I₃, Iᵣ, V₃, Vᵣ, h₃, e₃, hᵣ, eᵣ⟩ := h_quot_amp G_line.J G_line.M G_line.descent
  exact exists_markedLevelSections_of_descendedLevelLine P s hp₀ hp₁ hne hp_lvl hspl₀ hspl₁
    hβ_norm hβ_cop 𝔪 h𝔪 d hd a marks G_line i_lvl V_et z_et o h_et hatV hatL w b hred hperm
    V₃ Vᵣ h₃ e₃ hᵣ eᵣ generic hw_gen frame coord hfu hcz hjac
    (fun v ↦ hcomp v (generic v) (hgen_eval v))

end CanonicalWildKernelAndTameEigenspaces

end New.GeneralLevelSurj

end
