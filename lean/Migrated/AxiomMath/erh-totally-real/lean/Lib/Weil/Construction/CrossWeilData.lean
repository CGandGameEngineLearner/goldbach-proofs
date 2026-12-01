import Lib.Weil.Construction.ThetaJets
import Lib.Weil.DualPair.FiniteAction
import Lib.Weil.DualPair.TwoTargetsCharacters

/-!
# Cross-`WeilData` intertwiner, theta functional comparison, and per-place jet transport

Given a CM field `E` with fixed `[CMType E]` and TWO independent Weil data `W₁, W₂ : WeilData E`
related by a global element `r : Eˣ` (`W₁.j * r * star r = W₂.j`) and a unitary finite idele
`u : unitary (𝔸f E)` (`W₁.α * u = r * W₂.α`) with matching self-dual additive characters and
compact-lattice semicharacters, this file constructs the explicit unitary intertwiner
`New.WeilDataChange.modelMap : 𝒮[W₂] V₂ →L[ℂ] 𝒮[W₁] V₁` between the two Heisenberg models and
proves its theta-functional and per-place jet-series laws (`two-target-lower-witness.md` §§3–5;
`two-target-check.md` items 6–10).

## Main definitions and results

* `New.WeilDataChange`: data relating two `WeilData E` instances `W₁, W₂` on the same CM type via
  `r : Eˣ` and `u : unitary (𝔸f E)` (`W₁.j * r * star r = W₂.j`, `W₁.α * u = r * W₂.α`, equal
  `selfDualAddChar` and equal `semichar` on `Ô E`), constructed directly from equal characters via
  `New.WeilDataChange.exists_of_selfDualAddChar_eq` and from two `b_σ = 1` actual-class
  presentations via `New.WeilDataChange.exists_of_actualClass` /
  `New.WeilDataChange.exists_of_actualClass_subfield` (calling the field lemmas in
  `Lib.Weil.DualPair.TwoTargetsCharacters`).
* `New.WeilDataChange.modelMap`: the bounded `ℂ`-linear unitary intertwiner
  `𝒮[W₂] V₂ →L[ℂ] 𝒮[W₁] V₁`, built as `ω₁ (1, scalarFin n u) ∘ transport(φ₀)` where
  `φ₀(x_∞, x_f) = (r⁻¹ x_∞, r⁻¹ u x_f)` preserves the bicharacter and vacuum function exactly.
  It intertwines `ϱ₂ x` with `ϱ₁ (toAdele r • x)`, sends `V₂.vacElem` to
  `V₁.ω (1, scalarFin n u) V₁.vacElem`, preserves `dataInner`, maps `V₂.finitePart` into
  `V₁.finitePart`, and intertwines `finVec₂ y` with `finVec₁ (u • y)`.
* `New.WeilDataChange.exists_theta_eq`: for standard spaces `V₁, V₂` (`V₁.x = 1`, `V₂.x = 1`),
  there exists `c : ℂ` with `‖c‖ = 1` such that `V₂.θ f = c * V₁.θ (D.modelMap V₁ V₂ f)` for all
  `f : 𝒮[W₂] V₂`, via a cross-`WeilData` rational-diagonal `IsThetaFunctional` comparison and
  `Space.IsThetaFunctional.eq_smul`.
* `New.WeilDataChange.jetSeriesPi_eq` & `New.WeilDataChange.exists_jetSeriesPi_eq`: for standard
  spaces `V₁, V₂` (`[V₁.IsStd] [V₂.IsStd]`),
  `V₂.jetSeriesPi t f = c • V₁.jetSeriesPi (fun τ ↦ D.phase τ * t τ) (D.modelMap V₁ V₂ f)`
  with `D.phase τ = Φ τ r / ‖Φ τ r‖` (`‖D.phase τ‖ = 1`).
-/

noncomputable section

namespace New

open NumberField Matrix Complex Real MeasureTheory Measure Heisenberg IsVacuum Fock Space
  stdLattice MvPolynomial

/-- Data relating two independent `WeilData` instances `W₁, W₂` on the SAME CM field `(E, CMType E)`
via a global element `r : Eˣ` (`W₁.j * r * star r = W₂.j`) and a unitary finite idele
`u : unitary (𝔸f E)` (`W₁.α * u = r * W₂.α`) with equal self-dual additive characters and equal
vacuum semicharacters on `Ô E` (`two-target-lower-witness.md` §§2–3, `two-target-check.md` §B.6). -/
structure WeilDataChange {E : Type*} [Field E] [CMType E] (W₁ W₂ : WeilData E) (r : Eˣ) where
  /-- Skew rescaling: `W₁.j * r * star r = W₂.j`. -/
  j_eq : W₁.j * (r : E) * star (r : E) = W₂.j
  /-- Finite unitary correction `u ∈ U(1)(𝔸_f(E))`. -/
  u : unitary (𝔸f E)
  /-- Idele generator transport: `W₁.α * u = r * W₂.α`. -/
  alpha_eq : W₁.α.val * u.val = algebraMap E (𝔸f E) (r : E) * W₂.α.val
  /-- Normalized finite self-dual additive characters agree. -/
  selfDualAddChar_eq : ∀ z : 𝔸f E,
    @stdLattice.selfDualAddChar E _ _ W₁ z = @stdLattice.selfDualAddChar E _ _ W₂ z
  /-- Compact-lattice vacuum semicharacters agree on `Ô E`. -/
  semichar_eq : ∀ z : 𝔸f E, z ∈ Ô E →
    @stdLattice.semichar E Unit _ _ W₁ _ (fun _ ↦ z) =
      @stdLattice.semichar E Unit _ _ W₂ _ (fun _ ↦ z)

namespace WeilDataChange

section Basic

variable {E : Type*} [Field E] [CMType E] {W₁ W₂ : WeilData E} {r : Eˣ}

/-- Unit-modulus archimedean phase `ζ τ = Φ τ r / ‖Φ τ r‖` induced by `r : Eˣ`. -/
def phase (_D : WeilDataChange W₁ W₂ r) (τ : InfinitePlace E) : ℂ :=
  Φ τ (r : E) / (‖Φ τ (r : E)‖ : ℂ)

private lemma Φ_r_ne_zero (_D : WeilDataChange W₁ W₂ r) (τ : InfinitePlace E) : Φ τ (r : E) ≠ 0 :=
  map_ne_zero_of_mem_nonZeroDivisors _ (Φ τ).injective (mem_nonZeroDivisors_of_ne_zero r.ne_zero)

private lemma norm_Φ_r_pos (D : WeilDataChange W₁ W₂ r) (τ : InfinitePlace E) :
    0 < ‖Φ τ (r : E)‖ :=
  norm_pos_iff.2 (D.Φ_r_ne_zero τ)

@[simp]
lemma norm_phase (D : WeilDataChange W₁ W₂ r) (τ : InfinitePlace E) : ‖D.phase τ‖ = 1 := by
  rw [phase, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
    div_self (D.norm_Φ_r_pos τ).ne']

lemma phase_ne_zero (D : WeilDataChange W₁ W₂ r) (τ : InfinitePlace E) : D.phase τ ≠ 0 :=
  norm_pos_iff.1 (by rw [D.norm_phase]; exact one_pos)

private lemma star_phase_mul_phase (D : WeilDataChange W₁ W₂ r) (τ : InfinitePlace E) :
    star (D.phase τ) * D.phase τ = 1 := by
  rw [RCLike.star_def, Complex.conj_mul', D.norm_phase]
  norm_num

private lemma phase_mul_star_phase (D : WeilDataChange W₁ W₂ r) (τ : InfinitePlace E) :
    D.phase τ * star (D.phase τ) = 1 := by
  rw [mul_comm, D.star_phase_mul_phase]

/-- Imaginary-part scaling: `Im(Φ τ W₂.j) = ‖Φ τ r‖² * Im(Φ τ W₁.j)`. -/
private lemma im_j_eq (D : WeilDataChange W₁ W₂ r) (τ : InfinitePlace E) :
    (Φ τ W₂.j).im = ‖Φ τ (r : E)‖ ^ 2 * (Φ τ W₁.j).im := by
  have h1 : Φ τ W₂.j = Φ τ W₁.j * (Φ τ (r : E) * starRingEnd ℂ (Φ τ (r : E))) := by
    rw [← D.j_eq, map_mul, map_mul, mul_assoc]
    congr 2
    rw [← RCLike.star_def, ← map_star_complex]
  rw [h1, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, zero_add, mul_comm]

/-- `semichar` agrees on the full standard lattice `stdLattice E n` in arbitrary rank `n`. -/
lemma semichar_eq_of_mem_stdLattice (D : WeilDataChange W₁ W₂ r) {n : Type*} [Fintype n]
    {x : n → 𝔸f E} (hx : x ∈ stdLattice E n) :
    @stdLattice.semichar E n _ _ W₁ _ x = @stdLattice.semichar E n _ _ W₂ _ x := by
  have h_prod (W : WeilData E) :
      @stdLattice.semichar E n _ _ W _ x =
        ∏ i : n, @stdLattice.semichar E Unit _ _ W _ (fun _ ↦ x i) := by
    let : WeilData E := W
    simp only [stdLattice.semichar, dotProduct, Fintype.sum_unique, Pi.star_apply,
      Finset.mul_sum, AddChar.map_sum_eq_prod]
  rw [h_prod W₁, h_prod W₂]
  exact Finset.prod_congr rfl fun i _ ↦ D.semichar_eq (x i) (hx i)

/-- Transport of `selfDualAddChar` under `b ↦ D.u * b` across `W₁, W₂`. -/
lemma selfDualAddChar_mul_unitary (D : WeilDataChange W₁ W₂ r) (b z : 𝔸f E) :
    @stdLattice.selfDualAddChar E _ _ W₁ ((D.u.val * b) * star (D.u.val * b) * z) =
      @stdLattice.selfDualAddChar E _ _ W₂ (b * star b * z) :=
  selfDualAddChar_mul_unitary_of_eq W₁ W₂ (DFunLike.ext _ _ D.selfDualAddChar_eq) D.u b z

/-- Composition of two cross-`WeilData` changes `W₁ → W₂ → W₃`. -/
def trans {W₃ : WeilData E} {r₁ r₂ : Eˣ}
    (D₁ : WeilDataChange W₁ W₂ r₁) (D₂ : WeilDataChange W₂ W₃ r₂) :
    WeilDataChange W₁ W₃ (r₁ * r₂) where
  j_eq := by
    rw [Units.val_mul, star_mul', ← D₂.j_eq, ← D₁.j_eq]
    ring
  u := D₁.u * D₂.u
  alpha_eq := by
    change W₁.α.val * (D₁.u.val * D₂.u.val) = algebraMap E (𝔸f E) (r₁.val * r₂.val) * W₃.α.val
    rw [← mul_assoc, D₁.alpha_eq, mul_assoc, D₂.alpha_eq, map_mul, mul_assoc]
  selfDualAddChar_eq z := (D₁.selfDualAddChar_eq z).trans (D₂.selfDualAddChar_eq z)
  semichar_eq z hz := (D₁.semichar_eq z hz).trans (D₂.semichar_eq z hz)

@[simp]
lemma trans_u {W₃ : WeilData E} {r₁ r₂ : Eˣ}
    (D₁ : WeilDataChange W₁ W₂ r₁) (D₂ : WeilDataChange W₂ W₃ r₂) :
    (D₁.trans D₂).u = D₁.u * D₂.u := rfl

@[simp]
lemma trans_phase {W₃ : WeilData E} {r₁ r₂ : Eˣ}
    (D₁ : WeilDataChange W₁ W₂ r₁) (D₂ : WeilDataChange W₂ W₃ r₂) (τ : InfinitePlace E) :
    (D₁.trans D₂).phase τ = D₁.phase τ * D₂.phase τ := by
  simp only [phase, Units.val_mul, map_mul, norm_mul, Complex.ofReal_mul]
  ring

/-- Inverse of a cross-`WeilData` change `W₁ → W₂`. -/
def symm (D : WeilDataChange W₁ W₂ r) : WeilDataChange W₂ W₁ r⁻¹ where
  j_eq := by
    rw [← D.j_eq]
    calc W₁.j * (r : E) * star (r : E) * (r⁻¹ : Eˣ).val * star (r⁻¹ : Eˣ).val
        = W₁.j * ((r : E) * (r⁻¹ : Eˣ).val) * star ((r⁻¹ : Eˣ).val * (r : E)) := by
            rw [star_mul']; ring
      _ = W₁.j := by rw [Units.mul_inv, Units.inv_mul, star_one, mul_one, mul_one]
  u := D.u⁻¹
  alpha_eq := by
    have hu : D.u.val * (D.u⁻¹ : unitary (𝔸f E)).val = 1 :=
      congrArg Subtype.val (mul_inv_cancel D.u)
    have hr : algebraMap E (𝔸f E) (r⁻¹ : Eˣ).val * algebraMap E (𝔸f E) (r : E) = 1 := by
      rw [← map_mul, Units.inv_mul, map_one]
    have hmul := congrArg (fun x ↦ algebraMap E (𝔸f E) (r⁻¹ : Eˣ).val * x *
      (D.u⁻¹ : unitary (𝔸f E)).val) D.alpha_eq
    have hL : algebraMap E (𝔸f E) (r⁻¹ : Eˣ).val * (W₁.α.val * D.u.val) *
        (D.u⁻¹ : unitary (𝔸f E)).val = algebraMap E (𝔸f E) (r⁻¹ : Eˣ).val * W₁.α.val := by
      calc algebraMap E (𝔸f E) (r⁻¹ : Eˣ).val * (W₁.α.val * D.u.val) *
              (D.u⁻¹ : unitary (𝔸f E)).val
          = algebraMap E (𝔸f E) (r⁻¹ : Eˣ).val * W₁.α.val *
              (D.u.val * (D.u⁻¹ : unitary (𝔸f E)).val) := by ring
        _ = algebraMap E (𝔸f E) (r⁻¹ : Eˣ).val * W₁.α.val := by rw [hu, mul_one]
    have hR : algebraMap E (𝔸f E) (r⁻¹ : Eˣ).val * (algebraMap E (𝔸f E) (r : E) * W₂.α.val) *
        (D.u⁻¹ : unitary (𝔸f E)).val = W₂.α.val * (D.u⁻¹ : unitary (𝔸f E)).val := by
      calc algebraMap E (𝔸f E) (r⁻¹ : Eˣ).val * (algebraMap E (𝔸f E) (r : E) * W₂.α.val) *
              (D.u⁻¹ : unitary (𝔸f E)).val
          = (algebraMap E (𝔸f E) (r⁻¹ : Eˣ).val * algebraMap E (𝔸f E) (r : E)) *
              (W₂.α.val * (D.u⁻¹ : unitary (𝔸f E)).val) := by ring
        _ = W₂.α.val * (D.u⁻¹ : unitary (𝔸f E)).val := by rw [hr, one_mul]
    rw [hL, hR] at hmul
    exact hmul.symm
  selfDualAddChar_eq z := (D.selfDualAddChar_eq z).symm
  semichar_eq z hz := (D.semichar_eq z hz).symm

@[simp]
lemma symm_u (D : WeilDataChange W₁ W₂ r) : D.symm.u = D.u⁻¹ := rfl

@[simp]
lemma symm_phase (D : WeilDataChange W₁ W₂ r) (τ : InfinitePlace E) :
    D.symm.phase τ = (D.phase τ)⁻¹ := by
  have h1 : (D.trans D.symm).phase τ = 1 := by
    simp [phase]
  rw [D.trans_phase D.symm τ] at h1
  exact eq_inv_of_mul_eq_one_right h1

/-- **Arbitrary-rank finite-image coordinate transport across `WeilDataChange`:**
`finiteImage[W₂] (r⁻¹ • δ) = D.u⁻¹ • finiteImage[W₁] δ` (generalizing principal coordinate transfer
to arbitrary rank `n` and arbitrary unitary `D.u`). -/
lemma finiteImage_inv_smul {E n : Type} [Field E] [CMType E]
    {W₁ W₂ : WeilData E} {r : Eˣ} (D : WeilDataChange W₁ W₂ r) (δ : n → E) :
    @finiteImage E n _ _ W₂ ((r⁻¹ : Eˣ).val • δ) =
      (D.u⁻¹ : unitary (𝔸f E)).val • @finiteImage E n _ _ W₁ δ := by
  funext i
  change W₂.α⁻¹.val * algebraMap E (𝔸f E) ((r⁻¹ : Eˣ).val * δ i) =
    (D.u⁻¹ : unitary (𝔸f E)).val * (W₁.α⁻¹.val * algebraMap E (𝔸f E) (δ i))
  have h_coeff : W₂.α⁻¹.val * algebraMap E (𝔸f E) (r⁻¹ : Eˣ).val =
      (D.u⁻¹ : unitary (𝔸f E)).val * W₁.α⁻¹.val := by
    have hmul := congrArg (fun x ↦ W₂.α⁻¹.val * algebraMap E (𝔸f E) (r⁻¹ : Eˣ).val * x *
      (D.u⁻¹ : unitary (𝔸f E)).val * W₁.α⁻¹.val) D.alpha_eq
    have hu : D.u.val * (D.u⁻¹ : unitary (𝔸f E)).val = 1 :=
      congrArg Subtype.val (mul_inv_cancel D.u)
    have hr : algebraMap E (𝔸f E) (r⁻¹ : Eˣ).val * algebraMap E (𝔸f E) (r : E) = 1 := by
      rw [← map_mul, Units.inv_mul, map_one]
    have hα₁ : W₁.α.val * W₁.α⁻¹.val = 1 := W₁.α.val_inv
    have hα₂ : W₂.α⁻¹.val * W₂.α.val = 1 := W₂.α.inv_val
    have hL : W₂.α⁻¹.val * algebraMap E (𝔸f E) (r⁻¹ : Eˣ).val * (W₁.α.val * D.u.val) *
        (D.u⁻¹ : unitary (𝔸f E)).val * W₁.α⁻¹.val =
        W₂.α⁻¹.val * algebraMap E (𝔸f E) (r⁻¹ : Eˣ).val := by
      calc W₂.α⁻¹.val * algebraMap E (𝔸f E) (r⁻¹ : Eˣ).val * (W₁.α.val * D.u.val) *
              (D.u⁻¹ : unitary (𝔸f E)).val * W₁.α⁻¹.val
          = (W₂.α⁻¹.val * algebraMap E (𝔸f E) (r⁻¹ : Eˣ).val) * (W₁.α.val * W₁.α⁻¹.val) *
              (D.u.val * (D.u⁻¹ : unitary (𝔸f E)).val) := by ring
        _ = W₂.α⁻¹.val * algebraMap E (𝔸f E) (r⁻¹ : Eˣ).val := by rw [hα₁, hu, mul_one, mul_one]
    have hR : W₂.α⁻¹.val * algebraMap E (𝔸f E) (r⁻¹ : Eˣ).val *
        (algebraMap E (𝔸f E) (r : E) * W₂.α.val) * (D.u⁻¹ : unitary (𝔸f E)).val * W₁.α⁻¹.val =
        (D.u⁻¹ : unitary (𝔸f E)).val * W₁.α⁻¹.val := by
      calc W₂.α⁻¹.val * algebraMap E (𝔸f E) (r⁻¹ : Eˣ).val *
              (algebraMap E (𝔸f E) (r : E) * W₂.α.val) * (D.u⁻¹ : unitary (𝔸f E)).val * W₁.α⁻¹.val
          = (W₂.α⁻¹.val * W₂.α.val) *
              (algebraMap E (𝔸f E) (r⁻¹ : Eˣ).val * algebraMap E (𝔸f E) (r : E)) *
              ((D.u⁻¹ : unitary (𝔸f E)).val * W₁.α⁻¹.val) := by ring
        _ = (D.u⁻¹ : unitary (𝔸f E)).val * W₁.α⁻¹.val := by rw [hα₂, hr, mul_one, one_mul]
    rw [hL, hR] at hmul
    exact hmul
  rw [map_mul, ← mul_assoc, h_coeff, mul_assoc]

/-- Principal (`D.u = 1`) specialization of `finiteImage_inv_smul`:
`finiteImage[W₂] (r⁻¹ • δ) = finiteImage[W₁] δ`. -/
lemma finiteImage_inv_smul_of_u_eq_one {E n : Type} [Field E] [CMType E]
    {W₁ W₂ : WeilData E} {r : Eˣ} (D : WeilDataChange W₁ W₂ r) (hu : D.u = 1) (δ : n → E) :
    @finiteImage E n _ _ W₂ ((r⁻¹ : Eˣ).val • δ) = @finiteImage E n _ _ W₁ δ := by
  rw [D.finiteImage_inv_smul δ, hu]
  simp

/-- **Arbitrary-rank archimedean real-image phase transport across `WeilDataChange`:**
`realImage[W₂] (r⁻¹ • δ) p = (D.phase p.1)⁻¹ * realImage[W₁] δ p`. -/
lemma realImage_inv_smul {E n : Type} [Field E] [CMType E]
    {W₁ W₂ : WeilData E} {r : Eˣ} (D : WeilDataChange W₁ W₂ r) (δ : n → E) :
    @realImage E n _ _ W₂ ((r⁻¹ : Eˣ).val • δ) =
      fun p ↦ (D.phase p.1)⁻¹ * @realImage E n _ _ W₁ δ p := by
  funext ⟨τ, i⟩
  change Φ τ ((r⁻¹ : Eˣ).val * δ i) / (@WeilData.scaleIdele E _ _ W₂).val.1 τ =
    (D.phase τ)⁻¹ * (Φ τ (δ i) / (@WeilData.scaleIdele E _ _ W₁).val.1 τ)
  simp only [WeilData.val_scaleIdele_fst, div_inv_eq_mul, map_mul, D.im_j_eq, phase]
  have hsqrt : √(2 * π * (‖Φ τ (r : E)‖ ^ 2 * (Φ τ W₁.j).im)) =
      ‖Φ τ (r : E)‖ * √(2 * π * (Φ τ W₁.j).im) := by
    rw [show 2 * π * (‖Φ τ (r : E)‖ ^ 2 * (Φ τ W₁.j).im) =
          ‖Φ τ (r : E)‖ ^ 2 * (2 * π * (Φ τ W₁.j).im) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  have hr_ne : Φ τ (r : E) ≠ 0 := D.Φ_r_ne_zero τ
  have hnorm_ne : (‖Φ τ (r : E)‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (D.norm_Φ_r_pos τ).ne'
  have hrinv : Φ τ (r⁻¹ : Eˣ).val = (Φ τ (r : E))⁻¹ := by
    apply mul_left_cancel₀ hr_ne
    rw [← map_mul, Units.mul_inv, map_one, mul_inv_cancel₀ hr_ne]
  rw [hsqrt, Complex.ofReal_mul, hrinv]
  field_simp [hr_ne, hnorm_ne]

/-- **Arbitrary-rank forward finite-image coordinate transport across `WeilDataChange`:**
`finiteImage[W₁] (r • δ) = D.u • finiteImage[W₂] δ`. -/
lemma finiteImage_smul {E n : Type} [Field E] [CMType E]
    {W₁ W₂ : WeilData E} {r : Eˣ} (D : WeilDataChange W₁ W₂ r) (δ : n → E) :
    @finiteImage E n _ _ W₁ ((r : E) • δ) = D.u.val • @finiteImage E n _ _ W₂ δ := by
  simpa using D.symm.finiteImage_inv_smul δ

/-- Principal (`D.u = 1`) forward finite-image coordinate transport:
`finiteImage[W₁] (r • δ) = finiteImage[W₂] δ`. -/
lemma finiteImage_smul_of_u_eq_one {E n : Type} [Field E] [CMType E]
    {W₁ W₂ : WeilData E} {r : Eˣ} (D : WeilDataChange W₁ W₂ r) (hu : D.u = 1) (δ : n → E) :
    @finiteImage E n _ _ W₁ ((r : E) • δ) = @finiteImage E n _ _ W₂ δ := by
  rw [D.finiteImage_smul δ, hu]
  simp

/-- **Arbitrary-rank forward archimedean real-image phase transport across `WeilDataChange`:**
`realImage[W₁] (r • δ) p = D.phase p.1 * realImage[W₂] δ p`. -/
lemma realImage_smul {E n : Type} [Field E] [CMType E]
    {W₁ W₂ : WeilData E} {r : Eˣ} (D : WeilDataChange W₁ W₂ r) (δ : n → E) :
    @realImage E n _ _ W₁ ((r : E) • δ) =
      fun p ↦ D.phase p.1 * @realImage E n _ _ W₂ δ p := by
  simpa [D.symm_phase] using D.symm.realImage_inv_smul δ

/-- Construct a `WeilDataChange W₁ W₂ r` directly from equal `selfDualAddChar` and equal `semichar`
on `Ô E`, via `New.exists_mul_star_eq_j_div_of_selfDualAddChar_eq`,
`New.unitary_of_selfDualAddChar_eq`, and `New.alpha_mul_unitary_eq` in
`Lib.Weil.DualPair.TwoTargetsCharacters`. -/
theorem exists_of_selfDualAddChar_eq {E : Type} [Field E] [CMType E]
    (W₁ W₂ : WeilData E)
    (hψ : @stdLattice.selfDualAddChar E _ _ W₁ = @stdLattice.selfDualAddChar E _ _ W₂)
    (hsemi : ∀ z : 𝔸f E, z ∈ Ô E →
      @stdLattice.semichar E Unit _ _ W₁ _ (fun _ ↦ z) =
        @stdLattice.semichar E Unit _ _ W₂ _ (fun _ ↦ z)) :
    ∃ r : Eˣ, Nonempty (WeilDataChange W₁ W₂ r) := by
  obtain ⟨r, hr⟩ := exists_mul_star_eq_j_div_of_selfDualAddChar_eq W₁ W₂ hψ
  let u : unitary (𝔸f E) :=
    ⟨(@WeilData.α E _ _ W₁)⁻¹.val * algebraMap E (𝔸f E) r.val * (@WeilData.α E _ _ W₂).val,
      unitary_of_selfDualAddChar_eq W₁ W₂ ((mul_assoc _ _ _).symm.trans hr) hψ⟩
  exact ⟨r, ⟨{
    j_eq := hr
    u := u
    alpha_eq := alpha_mul_unitary_eq W₁ W₂ r
    selfDualAddChar_eq := fun z ↦ congrArg (fun χ ↦ χ z) hψ
    semichar_eq := hsemi
  }⟩⟩

/-- Construct a `WeilDataChange W₁ W₂ r` from two `b_σ = 1` actual-class presentations for
`σ` and `σ' = star ∘ σ ∘ star` directly via `New.kappa_eq_of_star_conj`,
`New.selfDualAddChar_eq_of_actualClass`, `New.stdLattice.semichar_eq_of_actualClass_modFour`, and
`New.WeilDataChange.exists_of_selfDualAddChar_eq`
(`two-target-lower-witness.md` §§2–3, `two-target-check.md` Items A1–A5). -/
theorem exists_of_actualClass {E : Type} [Field E] [CMType E]
    (W₁ W₂ : WeilData E) {j₀ : E} {π₁ π₂ : 𝓞 E} {α₀ f₁ f₂ : (𝔸f E)ˣ} {κ₁ κ₂ : 𝔸f E}
    {σ σ' : ℂ → ℂ}
    (hσ' : ∀ x : ℂ, σ' x = star (σ (star x)))
    (hψ₁ : ∀ z : 𝔸f E, σ (ψf E z) = ψf E (κ₁ * z))
    (hψ₂ : ∀ z : 𝔸f E, σ' (ψf E z) = ψf E (κ₂ * z))
    (hj₀ : IsIntegral ℤ j₀⁻¹)
    (hj₁ : @WeilData.j E _ _ W₁ = (π₁ : E)⁻¹ * j₀)
    (hj₂ : @WeilData.j E _ _ W₂ = (π₂ : E)⁻¹ * j₀)
    (hα₁ : @WeilData.α E _ _ W₁ = f₁ * α₀)
    (hα₂ : @WeilData.α E _ _ W₂ = f₂ * α₀)
    (hf₁ : f₁.val * star f₁.val = κ₁ * algebraMap E (𝔸f E) (π₁ : E))
    (hf₂ : f₂.val * star f₂.val = κ₂ * algebraMap E (𝔸f E) (π₂ : E))
    (hπ_four : (4 : 𝓞 E) ∣ π₂ - π₁) :
    ∃ r : Eˣ, Nonempty (WeilDataChange W₁ W₂ r) := by
  have hκ : κ₁ = κ₂ := kappa_eq_of_star_conj hψ₁ hψ₂ hσ'
  have hsd : @stdLattice.selfDualAddChar E _ _ W₁ = @stdLattice.selfDualAddChar E _ _ W₂ :=
    selfDualAddChar_eq_of_actualClass W₁ W₂ hj₁ hj₂ hα₁ hα₂ hf₁ (hκ ▸ hf₂)
  exact exists_of_selfDualAddChar_eq W₁ W₂ hsd fun z hz ↦
    stdLattice.semichar_eq_of_actualClass_modFour W₁ W₂ hj₀ hj₁ hj₂ hπ_four hsd
      (x := fun _ : Unit ↦ z) (fun _ ↦ hz)

/-- Construct a `WeilDataChange W₁ W₂ r` directly from a base-field `b_σ = 1` actual-class
certificate (`ιF : F →+* E`, `π₁, π₂ : 𝓞 F` with `(4 : 𝓞 F) ∣ π₁ - 1` and `(4 : 𝓞 F) ∣ π₂ - 1`,
and a single cyclotomic multiplier `κ` for `σ`), routing directly through
`New.WeilDataChange.exists_of_actualClass` and matching
`ERH.IntrinsicWeil.exists_explicit_stageUniform_actualClass_weilData_conjBy` with zero extra
hypotheses. -/
theorem exists_of_actualClass_subfield {F E : Type} [Field F] [NumberField F] [Field E] [CMType E]
    (ιF : F →+* E) (W₁ W₂ : WeilData E) {j₀ : E} {π₁ π₂ : 𝓞 F} {α₀ f₁ f₂ : (𝔸f E)ˣ} {κ : 𝔸f E}
    {σ σ' : ℂ → ℂ}
    (hσ' : ∀ x : ℂ, σ' x = star (σ (star x)))
    (hψ : ∀ z : 𝔸f E, σ (ψf E z) = ψf E (κ * z))
    (hj₀ : IsIntegral ℤ j₀⁻¹)
    (hj₁ : @WeilData.j E _ _ W₁ = (ιF (π₁ : F))⁻¹ * j₀)
    (hj₂ : @WeilData.j E _ _ W₂ = (ιF (π₂ : F))⁻¹ * j₀)
    (hα₁ : @WeilData.α E _ _ W₁ = f₁ * α₀)
    (hα₂ : @WeilData.α E _ _ W₂ = f₂ * α₀)
    (hf₁ : f₁.val * star f₁.val = κ * algebraMap E (𝔸f E) (ιF (π₁ : F)))
    (hf₂ : f₂.val * star f₂.val = κ * algebraMap E (𝔸f E) (ιF (π₂ : F)))
    (hπ₁_four : (4 : 𝓞 F) ∣ π₁ - 1) (hπ₂_four : (4 : 𝓞 F) ∣ π₂ - 1) :
    ∃ r : Eˣ, Nonempty (WeilDataChange W₁ W₂ r) := by
  exact exists_of_actualClass W₁ W₂
    (π₁ := NumberField.RingOfIntegers.mapRingHom ιF π₁)
    (π₂ := NumberField.RingOfIntegers.mapRingHom ιF π₂)
    hσ' hψ (kappa_star_conj hψ hσ') hj₀ hj₁ hj₂ hα₁ hα₂ hf₁ hf₂
    (four_dvd_map_sub_of_dvd_sub_one ιF hπ₁_four hπ₂_four)

/-- The vacuum-preserving adelic coordinate equivalence
`φ₀(x_∞, x_f) = (r⁻¹ • x_∞, (r⁻¹ * u) • x_f)` from `W₁`-coordinates to `W₂`-coordinates. -/
private def coordEquiv (D : WeilDataChange W₁ W₂ r) (n : Type*) : (n → 𝔸 E) ≃ₜ+ (n → 𝔸 E) :=
  let aInf : InfinitePlace E → ℂ := fun w ↦ Φ w (r⁻¹ : Eˣ).val
  let aInfInv : InfinitePlace E → ℂ := fun w ↦ Φ w (r : Eˣ).val
  let aFin : 𝔸f E := algebraMap E (𝔸f E) (r⁻¹ : Eˣ).val * D.u.val
  let aFinInv : 𝔸f E := algebraMap E (𝔸f E) (r : Eˣ).val * (D.u⁻¹ : unitary (𝔸f E)).val
  have hInf_lr (w : InfinitePlace E) : aInf w * aInfInv w = 1 := by
    simp [aInf, aInfInv]
  have hInf_rl (w : InfinitePlace E) : aInfInv w * aInf w = 1 := by
    simp [aInf, aInfInv]
  have hFin_lr : aFin * aFinInv = 1 := by
    have hu : D.u.val * (D.u⁻¹ : unitary (𝔸f E)).val = 1 :=
      congrArg Subtype.val (mul_inv_cancel D.u)
    calc aFin * aFinInv
        = (algebraMap E (𝔸f E) (r⁻¹ : Eˣ).val * algebraMap E (𝔸f E) (r : Eˣ).val) *
            (D.u.val * (D.u⁻¹ : unitary (𝔸f E)).val) := by
          dsimp [aFin, aFinInv]; ring
      _ = 1 := by rw [← map_mul, Units.inv_mul, map_one, hu, mul_one]
  have hFin_rl : aFinInv * aFin = 1 := by
    have hu : (D.u⁻¹ : unitary (𝔸f E)).val * D.u.val = 1 :=
      congrArg Subtype.val (inv_mul_cancel D.u)
    calc aFinInv * aFin
        = (algebraMap E (𝔸f E) (r : Eˣ).val * algebraMap E (𝔸f E) (r⁻¹ : Eˣ).val) *
            ((D.u⁻¹ : unitary (𝔸f E)).val * D.u.val) := by
          dsimp [aFin, aFinInv]; ring
      _ = 1 := by rw [← map_mul, Units.mul_inv, map_one, hu, mul_one]
  { toFun x i := (fun w ↦ aInf w * (x i).1 w, aFin * (x i).2)
    invFun x i := (fun w ↦ aInfInv w * (x i).1 w, aFinInv * (x i).2)
    left_inv x := funext fun i ↦ Prod.ext
      (funext fun w ↦ by simp [← mul_assoc, hInf_rl]) (by simp [← mul_assoc, hFin_rl])
    right_inv x := funext fun i ↦ Prod.ext
      (funext fun w ↦ by simp [← mul_assoc, hInf_lr]) (by simp [← mul_assoc, hFin_lr])
    map_add' x y := funext fun i ↦ Prod.ext
      (funext fun w ↦ by simp [mul_add]) (by simp [mul_add])
    continuous_toFun := continuous_pi fun i ↦ Continuous.prodMk
      (continuous_pi fun w ↦ continuous_const.mul
        ((continuous_apply w).comp (continuous_fst.comp (continuous_apply i))))
      (continuous_const.mul (continuous_snd.comp (continuous_apply i)))
    continuous_invFun := continuous_pi fun i ↦ Continuous.prodMk
      (continuous_pi fun w ↦ continuous_const.mul
        ((continuous_apply w).comp (continuous_fst.comp (continuous_apply i))))
      (continuous_const.mul (continuous_snd.comp (continuous_apply i))) }

private lemma coordEquiv_apply_fst (D : WeilDataChange W₁ W₂ r) (n : Type*) (x : n → 𝔸 E) (i : n)
    (w : InfinitePlace E) :
    (D.coordEquiv n x i).1 w = Φ w (r⁻¹ : Eˣ).val * (x i).1 w := rfl

private lemma coordEquiv_apply_snd (D : WeilDataChange W₁ W₂ r) (n : Type*) (x : n → 𝔸 E) (i : n) :
    (D.coordEquiv n x i).2 = algebraMap E (𝔸f E) (r⁻¹ : Eˣ).val * D.u.val * (x i).2 := rfl

private lemma coordEquiv_symm_apply_fst (D : WeilDataChange W₁ W₂ r) (n : Type*) (x : n → 𝔸 E) (i : n)
    (w : InfinitePlace E) :
    ((D.coordEquiv n).symm x i).1 w = Φ w (r : Eˣ).val * (x i).1 w := rfl

private lemma coordEquiv_symm_apply_snd (D : WeilDataChange W₁ W₂ r) (n : Type*) (x : n → 𝔸 E) (i : n) :
    ((D.coordEquiv n).symm x i).2 =
      algebraMap E (𝔸f E) (r : Eˣ).val * (D.u⁻¹ : unitary (𝔸f E)).val * (x i).2 := rfl

/-- Unitary diagonal phase rotation `y (w, i) ↦ star (D.phase w) * y (w, i)` on real Fock
coordinates. -/
private def phaseCoordEquiv (D : WeilDataChange W₁ W₂ r) (n : Type*) :
    (InfinitePlace E × n → ℂ) ≃ₜ+ (InfinitePlace E × n → ℂ) where
  toFun y p := star (D.phase p.1) * y p
  invFun y p := D.phase p.1 * y p
  left_inv y := funext fun p ↦ by
    dsimp
    rw [← mul_assoc, ← RCLike.star_def, D.phase_mul_star_phase, one_mul]
  right_inv y := funext fun p ↦ by
    dsimp
    rw [← mul_assoc, ← RCLike.star_def, D.star_phase_mul_phase, one_mul]
  map_add' x y := funext fun p ↦ mul_add _ _ _
  continuous_toFun := continuous_pi fun p ↦ continuous_const.mul (continuous_apply p)
  continuous_invFun := continuous_pi fun p ↦ continuous_const.mul (continuous_apply p)

/-- View a cross-`WeilData` change `D : WeilDataChange W₁ W₂ r` as a `New.CoordChangeTo` across
`(W₂, W₁)` with `σ = id`, `realEquiv = y ↦ star (D.phase ·) * y`, and `finEquiv = id`. -/
def toCoordChange (D : WeilDataChange W₁ W₂ r) {n : Type*} [Fintype n] [DecidableEq n]
    (s : n → ℤˣ) : CoordChangeTo E W₂ W₁ (.id ℂ) s s where
  φ := D.coordEquiv n
  realEquiv := D.phaseCoordEquiv n
  finEquiv := ContinuousAddEquiv.refl (n → 𝔸f E)
  apply_adelicSum y := by
    funext i
    refine Prod.ext (funext fun w ↦ ?_) ?_
    · change Φ w (r⁻¹ : Eˣ).val * ((@WeilData.scaleIdele E _ _ W₁).val.1 w * y.1 (w, i)) =
        (@WeilData.scaleIdele E _ _ W₂).val.1 w * (star (D.phase w) * y.1 (w, i))
      simp only [WeilData.val_scaleIdele_fst, D.im_j_eq, phase, RCLike.star_def, map_div₀,
        Complex.conj_ofReal]
      have hsqrt : √(2 * π * (‖Φ w (r : E)‖ ^ 2 * (Φ w W₁.j).im)) =
          ‖Φ w (r : E)‖ * √(2 * π * (Φ w W₁.j).im) := by
        rw [show 2 * π * (‖Φ w (r : E)‖ ^ 2 * (Φ w W₁.j).im) =
              ‖Φ w (r : E)‖ ^ 2 * (2 * π * (Φ w W₁.j).im) by ring,
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
      have h_inv_r : Φ w (r⁻¹ : Eˣ).val * Φ w (r : E) = 1 := by
        rw [← map_mul, Units.inv_mul, map_one]
      have h_mul_conj : Φ w (r : E) * starRingEnd ℂ (Φ w (r : E)) = (‖Φ w (r : E)‖ : ℂ) ^ 2 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      have h_r_inv : Φ w (r⁻¹ : Eˣ).val =
          starRingEnd ℂ (Φ w (r : E)) / (‖Φ w (r : E)‖ : ℂ) ^ 2 := by
        have hne : Φ w (r : E) ≠ 0 := D.Φ_r_ne_zero w
        have hnorm_ne : (‖Φ w (r : E)‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (D.norm_Φ_r_pos w).ne'
        apply mul_left_cancel₀ hne
        rw [mul_comm, h_inv_r, mul_div_assoc', h_mul_conj, div_self (pow_ne_zero 2 hnorm_ne)]
      have hnorm_ne : (‖Φ w (r : E)‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (D.norm_Φ_r_pos w).ne'
      rw [hsqrt, Complex.ofReal_mul, h_r_inv]
      field_simp [hnorm_ne]
    · change algebraMap E (𝔸f E) (r⁻¹ : Eˣ).val * D.u.val * (W₁.α.val * y.2 i) = W₂.α.val * y.2 i
      calc algebraMap E (𝔸f E) (r⁻¹ : Eˣ).val * D.u.val * (W₁.α.val * y.2 i)
          = algebraMap E (𝔸f E) (r⁻¹ : Eˣ).val * (W₁.α.val * D.u.val) * y.2 i := by ring
        _ = algebraMap E (𝔸f E) (r⁻¹ : Eˣ).val * (algebraMap E (𝔸f E) (r : E) * W₂.α.val) * y.2 i := by
            rw [D.alpha_eq]
        _ = (algebraMap E (𝔸f E) (r⁻¹ : Eˣ).val * algebraMap E (𝔸f E) (r : E)) * (W₂.α.val * y.2 i) := by
            ring
        _ = W₂.α.val * y.2 i := by rw [← map_mul, Units.inv_mul, map_one, one_mul]
  beta_realEquiv x y := by
    have h_dot (u v : InfinitePlace E × n → ℂ) :
        star (D.phaseCoordEquiv n v) ⬝ᵥ signMatrix (realSigns E s) *ᵥ D.phaseCoordEquiv n u =
          star v ⬝ᵥ signMatrix (realSigns E s) *ᵥ u := by
      simp only [dotProduct, signMatrix, mulVec_diagonal, Pi.star_apply, phaseCoordEquiv,
        ContinuousAddEquiv.coe_mk, AddEquiv.coe_mk, Equiv.coe_fn_mk, star_mul', star_star]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      calc D.phase p.1 * star (v p) * (((realSigns E s p : ℤ) : ℂ) * (star (D.phase p.1) * u p))
          = (D.phase p.1 * star (D.phase p.1)) *
              (star (v p) * (((realSigns E s p : ℤ) : ℂ) * u p)) := by ring
        _ = star (v p) * (((realSigns E s p : ℤ) : ℂ) * u p) := by
            rw [D.phase_mul_star_phase, one_mul]
    simp only [RingHom.id_apply, realHeisenberg, h_dot]
  vac_realEquiv x := by
    refine congrArg (fun z : ℂ ↦ Complex.exp (-z / 2)) (Finset.sum_congr rfl fun p _ ↦ ?_)
    simp only [Pi.star_apply, phaseCoordEquiv, ContinuousAddEquiv.coe_mk, AddEquiv.coe_mk,
      Equiv.coe_fn_mk, star_mul', star_star]
    calc D.phase p.1 * star (x p) * (star (D.phase p.1) * x p)
        = (D.phase p.1 * star (D.phase p.1)) * (star (x p) * x p) := by ring
      _ = star (x p) * x p := by rw [D.phase_mul_star_phase, one_mul]
  selfDualAddChar_finEquiv x y := (D.selfDualAddChar_eq _).symm
  finVac_finEquiv x := by
    change @stdLattice.finVac E n _ _ W₂ _ x = @stdLattice.finVac E n _ _ W₁ _ x
    simp only [stdLattice.finVac]
    split_ifs with hx
    · exact (D.semichar_eq_of_mem_stdLattice hx).symm
    · rfl
  finEquiv_mem _ := Iff.rfl

/-- Multiplication by `toAdele r` sends `finVec[W₂] x` to `finVec[W₁] (D.u • x)`. -/
private lemma toAdele_smul_finVec (D : WeilDataChange W₁ W₂ r) {n : Type*} (x : n → 𝔸f E) :
    toAdele (r : E) • @finVec E _ _ W₂ n x = @finVec E _ _ W₁ n (D.u.val • x) := by
  funext i
  refine Prod.ext (funext fun w ↦ by simp [finVec]) ?_
  change algebraMap E (𝔸f E) (r : E) * (W₂.α.val * x i) = W₁.α.val * (D.u.val * x i)
  rw [← mul_assoc, ← mul_assoc, D.alpha_eq]

end Basic

/-! ## The cross-`WeilData` unitary model intertwiner `modelMap` -/

section ModelMap

variable {E : Type} [Field E] [CMType E] {W₁ W₂ : WeilData E} {r : Eˣ}
  (D : WeilDataChange W₁ W₂ r)
  {n : Type} [Fintype n] [DecidableEq n] {s : n → ℤˣ}
  (V₁ : Space E n s) (V₂ : Space E n s)

/-- **The cross-`WeilData` unitary intertwiner** (`two-target-lower-witness.md` §§4–5,
`two-target-check.md` item 7):
`modelMap = V₁.ω (1, scalarFin n D.u) ∘ (D.toCoordChange s).transportMap V₂ V₁`.
It is a bounded `ℂ`-linear isometry for `dataInner` sending `V₂.ϱ x f` to
`V₁.ϱ (toAdele r • x) (modelMap f)` and `V₂.vacElem` to `V₁.ω (1, scalarFin n D.u) V₁.vacElem`. -/
def modelMap : @𝒮 E _ _ W₂ n _ _ s V₂ →L[ℂ] @𝒮 E _ _ W₁ n _ _ s V₁ :=
  (@Space.ω E _ _ W₁ n _ _ s V₁ (1, scalarFin n D.u)).comp
    ((D.toCoordChange s).transportMap V₂ V₁)

private lemma modelMap_vacElem :
    D.modelMap V₁ V₂ (@Space.vacElem E _ _ W₂ n _ _ s V₂) =
      @Space.ω E _ _ W₁ n _ _ s V₁ (1, scalarFin n D.u) (@Space.vacElem E _ _ W₁ n _ _ s V₁) := by
  simp only [modelMap, ContinuousLinearMap.comp_apply, (D.toCoordChange s).transportMap_vacElem]

/-- `modelMap` preserves `dataInner` identically (hence is injective). -/
private lemma dataInner_modelMap (f f' : @𝒮 E _ _ W₂ n _ _ s V₂) :
    @Space.dataInner E _ _ W₁ n _ _ s V₁ (D.modelMap V₁ V₂ f) (D.modelMap V₁ V₂ f') =
      @Space.dataInner E _ _ W₂ n _ _ s V₂ f f' := by
  let : WeilData E := W₁
  rw [modelMap, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    Space.dataInner_omega, (D.toCoordChange s).dataInner_transportMap V₂ V₁]
  rfl

lemma modelMap_injective : Function.Injective (D.modelMap V₁ V₂) := by
  intro f₁ f₂ h_eq
  let : WeilData E := W₂
  apply sub_eq_zero.1
  apply Space.eq_zero_of_dataInner_self V₂
  rw [← D.dataInner_modelMap V₁ V₂, map_sub, h_eq, sub_self, map_zero]

private lemma scalarFin_smul_symm (x : n → 𝔸 E) :
    (G.adeleMatrix (s := s) (1, scalarFin n D.u)) *ᵥ ((D.coordEquiv n).symm x) =
      toAdele (r : E) • x := by
  have hu_cancel : D.u.val * (D.u⁻¹ : unitary (𝔸f E)).val = 1 :=
    congrArg Subtype.val (mul_inv_cancel D.u)
  have h_entry_fst (i j : n) (w : InfinitePlace E) :
      ((G.adeleMatrix (s := s) (1, scalarFin n D.u)) i j).1 w = if i = j then 1 else 0 := by
    change (1 : Matrix n n ℂ) i j = if i = j then 1 else 0
    exact Matrix.one_apply
  have h_entry_snd (i j : n) :
      ((G.adeleMatrix (s := s) (1, scalarFin n D.u)) i j).2 = if i = j then D.u.val else 0 := by
    change (Matrix.scalar n D.u.val) i j = if i = j then D.u.val else 0
    simp [Matrix.scalar_apply, Matrix.diagonal_apply]
  funext i
  refine Prod.ext (funext fun w ↦ ?_) ?_
  · simp only [mulVec, dotProduct, Prod.fst_sum, Prod.fst_mul, Finset.sum_apply,
      Pi.mul_apply, h_entry_fst, D.coordEquiv_symm_apply_fst, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rfl
  · simp only [mulVec, dotProduct, Prod.snd_sum, Prod.snd_mul, h_entry_snd,
      D.coordEquiv_symm_apply_snd, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]
    change D.u.val * (algebraMap E (𝔸f E) (r : E) * (D.u⁻¹ : unitary (𝔸f E)).val * (x i).2) =
      algebraMap E (𝔸f E) (r : E) * (x i).2
    calc D.u.val * (algebraMap E (𝔸f E) (r : E) * (D.u⁻¹ : unitary (𝔸f E)).val * (x i).2)
        = (D.u.val * (D.u⁻¹ : unitary (𝔸f E)).val) * (algebraMap E (𝔸f E) (r : E) * (x i).2) := by
          ring
      _ = algebraMap E (𝔸f E) (r : E) * (x i).2 := by rw [hu_cancel, one_mul]

/-- `modelMap` intertwines `V₂.ϱ x` with `V₁.ϱ (toAdele r • x)` for every adelic vector `x`. -/
private lemma modelMap_rho (x : n → 𝔸 E) (f : @𝒮 E _ _ W₂ n _ _ s V₂) :
    D.modelMap V₁ V₂ (@Space.ϱ E _ _ W₂ n _ _ s V₂ x f) =
      @Space.ϱ E _ _ W₁ n _ _ s V₁ (toAdele (r : E) • x) (D.modelMap V₁ V₂ f) := by
  have h_base :
      (D.toCoordChange s).transportMap V₂ V₁ (@Space.ϱ E _ _ W₂ n _ _ s V₂ x f) =
        @Space.ϱ E _ _ W₁ n _ _ s V₁ ((D.coordEquiv n).symm x)
          ((D.toCoordChange s).transportMap V₂ V₁ f) := by
    simpa only [toCoordChange, (D.coordEquiv n).apply_symm_apply] using
      (D.toCoordChange s).transportMap_rho V₂ V₁ ((D.coordEquiv n).symm x) f
  let : WeilData E := W₁
  rw [modelMap, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h_base,
    Space.omega_rho, D.scalarFin_smul_symm]

/-- `modelMap` intertwines `V₂.ϱ (finVec₂ x)` with `V₁.ϱ (finVec₁ (D.u • x))`. -/
lemma map_finVec (x : n → 𝔸f E) (f : @𝒮 E _ _ W₂ n _ _ s V₂) :
    D.modelMap V₁ V₂ (@Space.ϱ E _ _ W₂ n _ _ s V₂ (@finVec E _ _ W₂ n x) f) =
      @Space.ϱ E _ _ W₁ n _ _ s V₁ (@finVec E _ _ W₁ n (D.u.val • x)) (D.modelMap V₁ V₂ f) := by
  rw [D.modelMap_rho, D.toAdele_smul_finVec]

/-- `modelMap` maps `V₂.finitePart` into `V₁.finitePart`. -/
lemma map_mem_finitePart {f : @𝒮 E _ _ W₂ n _ _ s V₂}
    (hf : f ∈ @Space.finitePart E _ _ W₂ n _ _ s V₂) :
    D.modelMap V₁ V₂ f ∈ @Space.finitePart E _ _ W₁ n _ _ s V₁ := by
  let : WeilData E := W₁
  have hvac : D.modelMap V₁ V₂ (@Space.vacElem E _ _ W₂ n _ _ s V₂) ∈ V₁.finitePart := by
    rw [D.modelMap_vacElem]
    exact Space.omega_mem_finitePart (scalarFin n D.u) V₁.vacElem_mem_finitePart
  unfold Space.finitePart at hf
  refine Submodule.span_induction (p := fun g _ ↦ D.modelMap V₁ V₂ g ∈ V₁.finitePart)
    ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨z, rfl⟩
    change D.modelMap V₁ V₂
        (@stdLattice.semichar E n _ _ W₂ _ z •
          @Space.ϱ E _ _ W₂ n _ _ s V₂ (@finVec E _ _ W₂ n z) (@Space.vacElem E _ _ W₂ n _ _ s V₂))
        ∈ V₁.finitePart
    rw [map_smul, D.map_finVec]
    exact Submodule.smul_mem _ _ (Space.rho_finVec_mem_finitePart (D.u.val • z) hvac)
  · simp
  · intro x y _ _ hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  · intro c x _ hx
    rw [map_smul]
    exact Submodule.smul_mem _ c hx

/-! ## Reflexive (`W₁ = W₂`) case & theta functional comparison across two `WeilData` instances -/

/-- The reflexive `W₁ = W₂` instance of `WeilDataChange` (`r = 1`, `u = 1`). -/
def refl {E : Type*} [Field E] [CMType E] (W : WeilData E) : WeilDataChange W W 1 where
  j_eq := by simp
  u := 1
  alpha_eq := by simp
  selfDualAddChar_eq _ := rfl
  semichar_eq _ _ := rfl

@[simp]
lemma refl_u {E : Type*} [Field E] [CMType E] (W : WeilData E) :
    (refl W).u = 1 := rfl

@[simp]
lemma refl_phase {E : Type*} [Field E] [CMType E] (W : WeilData E) (τ : InfinitePlace E) :
    (refl W).phase τ = 1 := by
  simp [phase]

lemma refl_modelMap {W : WeilData E} (V₁ V₂ : Space E n s) :
    (refl W).modelMap V₁ V₂ = ContinuousLinearMap.id ℂ _ := by
  let : WeilData E := W
  refine ContinuousLinearMap.ext fun f ↦ ?_
  have h_id : ((refl W).toCoordChange s).transportMap V₂ V₁ f = f := by
    refine Heisenberg.IsVacuum.ext fun y ↦ ?_
    change f.1 ((refl W).coordEquiv n y) = f.1 y
    exact congrArg f.1 (funext fun i ↦
      Prod.ext (funext fun w ↦ by simp [coordEquiv, refl]) (by simp [coordEquiv, refl]))
  have hs1 : (1, scalarFin n (1 : unitary (𝔸f E))) = (1 : G E s) := by
    refine Prod.ext rfl ?_
    apply Gf.val_ext; apply Units.ext
    simp [scalarFin]
  change V₁.ω (1, scalarFin n 1) (((refl W).toCoordChange s).transportMap V₂ V₁ f) = f
  rw [h_id, hs1, map_one]
  rfl

/-- **General cross-`WeilData` theta-functional comparison with a unitary twist `g : G E s`**
(derived directly from the two-`WeilData` `CoordChangeTo.exists_theta_omega_transportMap`, unifying
`WeilDataChange.exists_theta_eq` at `g = 1` and the `W₁ = W₂` case `Space.theta_eq_theta_omega` at
`D = refl W`): given `V₁, V₂ : Space E n s` and `g : G E s` sending `toAdele r • V₂.ratVectors`
into `V₁.ratVectors`, there exists `c : ℂ` with `‖c‖ = 1` such that
`V₂.θ f = c * V₁.θ (V₁.ω g (D.modelMap V₁ V₂ f))` for all `f : 𝒮[W₂] V₂`. -/
theorem exists_theta_omega_modelMap (g : G E s)
    (hΓ : ∀ x ∈ V₂.ratVectors, g • (toAdele (r : E) • x) ∈ V₁.ratVectors) :
    ∃ c : ℂ, ‖c‖ = 1 ∧
      ∀ f : @𝒮 E _ _ W₂ n _ _ s V₂,
        @Space.θ E _ _ W₂ n _ _ s V₂ f =
          c * @Space.θ E _ _ W₁ n _ _ s V₁ (@Space.ω E _ _ W₁ n _ _ s V₁ g (D.modelMap V₁ V₂ f)) := by
  have hΓ' : ∀ x : n → 𝔸 E, (D.toCoordChange s).φ x ∈ V₂.ratVectors →
      (g * (1, scalarFin n D.u)) • x ∈ V₁.ratVectors := by
    intro x hx
    have h_step : ((1, scalarFin n D.u) : G E s) • x = toAdele (r : E) • D.coordEquiv n x := by
      simpa using D.scalarFin_smul_symm (s := s) (D.coordEquiv n x)
    rw [mul_smul, h_step]
    exact hΓ _ hx
  let : WeilData E := W₁
  simpa [modelMap, map_mul] using
    (D.toCoordChange s).exists_theta_omega_transportMap V₂ V₁ (g * (1, scalarFin n D.u)) hΓ'

/-- The `W₁ = W₂` reflexive specialization (`D = refl W`) of `exists_theta_omega_modelMap` recovers
`Space.theta_eq_theta_omega` with exact phase `c = 1`. -/
lemma refl_theta_eq_theta_omega {W : WeilData E} (V₁ V₂ : Space E n s) (g : G E s)
    (hΓ : ∀ x ∈ V₂.ratVectors, g • (toAdele (1 : E) • x) ∈ V₁.ratVectors)
    (f : @𝒮 E _ _ W n _ _ s V₂) :
    @Space.θ E _ _ W n _ _ s V₂ f =
      @Space.θ E _ _ W n _ _ s V₁ (@Space.ω E _ _ W n _ _ s V₁ g ((refl W).modelMap V₁ V₂ f)) := by
  let : WeilData E := W
  rw [refl_modelMap]
  have hΓ' : ∀ y ∈ V₂.ratVectors, g • y ∈ V₁.ratVectors := fun y hy ↦ by
    have h := hΓ y hy
    rwa [map_one, one_smul] at h
  exact Space.theta_eq_theta_omega hΓ' f

/-- **Cross-`WeilData` theta-functional comparison** (`two-target-lower-witness.md` §4 eq. (6),
`two-target-check.md` item 8): for any two standard-point spaces `V₁, V₂` (`V₁.x = 1`, `V₂.x = 1`),
there exists `c : ℂ` with `‖c‖ = 1` such that `V₂.θ f = c * V₁.θ (D.modelMap V₁ V₂ f)` for all
`f : 𝒮[W₂] V₂`. -/
theorem exists_theta_eq (hV₁ : V₁.x = 1) (hV₂ : V₂.x = 1) :
    ∃ c : ℂ, ‖c‖ = 1 ∧
      ∀ f : @𝒮 E _ _ W₂ n _ _ s V₂,
        @Space.θ E _ _ W₂ n _ _ s V₂ f = c * @Space.θ E _ _ W₁ n _ _ s V₁ (D.modelMap V₁ V₂ f) := by
  have hΓ : ∀ x ∈ V₂.ratVectors, (1 : G E s) • (toAdele (r : E) • x) ∈ V₁.ratVectors := by
    rintro x ⟨γ, rfl⟩
    refine ⟨(r : E) • γ, ?_⟩
    funext i
    simp [Space.vecAtPoint, hV₁, hV₂]
  simpa [map_one] using D.exists_theta_omega_modelMap V₁ V₂ 1 hΓ

/-! ## Per-place jet-series transport across two `WeilData` instances -/

/-- `modelMap` transforms monomial Fock integrations on positive-sign spaces by multiplying each
variable `(τ, i)` by `D.phase τ`, obtained directly from `CoordChangeTo.transportMap_integrated`
and `Space.omega_integrated`. -/
private lemma modelMap_integrated_monomial [hV₁ : V₁.IsStd] [V₂.IsStd]
    (α : InfinitePlace E × n →₀ ℕ) (f : @𝒮 E _ _ W₂ n _ _ s V₂) :
    D.modelMap V₁ V₂
        (@Space.integrated E _ _ W₂ n _ _ s V₂
          (polyVector (realSigns E s) (monomial α 1)) f) =
      (α.prod fun p k ↦ D.phase p.1 ^ k) •
        @Space.integrated E _ _ W₁ n _ _ s V₁
          (polyVector (realSigns E s) (monomial α 1)) (D.modelMap V₁ V₂ f) := by
  have hs : s = 1 := hV₁.signs_eq_one
  have h_realMap :
      (D.toCoordChange s).realMap (polyVector (realSigns E s) (monomial α 1)) =
        (α.prod fun p k ↦ D.phase p.1 ^ k) • polyVector (realSigns E s) (monomial α 1) := by
    refine Heisenberg.IsVacuum.ext fun y ↦ ?_
    have h_hol (p : InfinitePlace E × n) :
        holomorphicCoord (realSigns E s) ((D.toCoordChange s).realEquiv y) p =
          D.phase p.1 * holomorphicCoord (realSigns E s) y p := by
      simp [holomorphicCoord_eq, realSigns, hs, toCoordChange, phaseCoordEquiv, star_mul']
    change polyVector (realSigns E s) (monomial α 1) ((D.toCoordChange s).realEquiv y) =
      (α.prod fun p k ↦ D.phase p.1 ^ k) * polyVector (realSigns E s) (monomial α 1) y
    simp only [polyVector_apply, eval_monomial, one_mul, (D.toCoordChange s).vac_realEquiv, h_hol,
      Finsupp.prod, mul_pow, Finset.prod_mul_distrib]
    ring
  let : WeilData E := W₁
  rw [modelMap, ContinuousLinearMap.comp_apply,
    (D.toCoordChange s).transportMap_integrated V₂ V₁, h_realMap,
    Space.omega_integrated (g := (1, scalarFin n D.u))]
  have h_block : blockU (1 : GInf E s) = 1 := map_one _
  rw [h_block, map_one, one_apply_eq_self, map_smul, _root_.smul_apply]
  rfl

/-- **Cross-`WeilData` per-place jet-series identity** (`two-target-lower-witness.md` §5 eqs. (7)–(8),
`two-target-check.md` item 10): given `c : ℂ` with `∀ f, V₂.θ f = c * V₁.θ (D.modelMap V₁ V₂ f)`,
we have `V₂.jetSeriesPi t f = c • V₁.jetSeriesPi (fun τ ↦ D.phase τ * t τ) (D.modelMap V₁ V₂ f)`
for EVERY per-place scale `t : InfinitePlace E → ℂ` and EVERY `f : 𝒮[W₂] V₂`. -/
theorem jetSeriesPi_eq [V₁.IsStd] [V₂.IsStd] {c : ℂ}
    (hc : ∀ f : @𝒮 E _ _ W₂ n _ _ s V₂,
      @Space.θ E _ _ W₂ n _ _ s V₂ f = c * @Space.θ E _ _ W₁ n _ _ s V₁ (D.modelMap V₁ V₂ f))
    (t : InfinitePlace E → ℂ) (f : @𝒮 E _ _ W₂ n _ _ s V₂) :
    @Space.jetSeriesPi E _ _ W₂ n _ _ s V₂ t f =
      c • @Space.jetSeriesPi E _ _ W₁ n _ _ s V₁ (fun τ ↦ D.phase τ * t τ)
        (D.modelMap V₁ V₂ f) := by
  ext α
  rw [MvPowerSeries.coeff_smul, MvPowerSeries.coeff_apply, MvPowerSeries.coeff_apply]
  change ((α.prod fun x k ↦ t x.1 ^ k) / α.prod fun _ k ↦ (Nat.factorial k : ℂ)) *
      @Space.θ E _ _ W₂ n _ _ s V₂
        (@Space.integrated E _ _ W₂ n _ _ s V₂ (polyVector (realSigns E s) (monomial α 1)) f) =
    c * (((α.prod fun x k ↦ (D.phase x.1 * t x.1) ^ k) / α.prod fun _ k ↦ (Nat.factorial k : ℂ)) *
      @Space.θ E _ _ W₁ n _ _ s V₁
        (@Space.integrated E _ _ W₁ n _ _ s V₁
          (polyVector (realSigns E s) (monomial α 1)) (D.modelMap V₁ V₂ f)))
  rw [hc, D.modelMap_integrated_monomial V₁ V₂ α f, map_smul, smul_eq_mul]
  have hprod : (α.prod fun x k ↦ (D.phase x.1 * t x.1) ^ k) =
      (α.prod fun x k ↦ D.phase x.1 ^ k) * (α.prod fun x k ↦ t x.1 ^ k) := by
    simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib]
  rw [hprod]
  ring

/-- Combined existence of `c : ℂ` (`‖c‖ = 1`) giving both `V₂.θ f = c * V₁.θ (D.modelMap V₁ V₂ f)`
and `V₂.jetSeriesPi t f = c • V₁.jetSeriesPi (fun τ ↦ D.phase τ * t τ) (D.modelMap V₁ V₂ f)` for
standard spaces `V₁, V₂`. -/
theorem exists_jetSeriesPi_eq [hV₁ : V₁.IsStd] [hV₂ : V₂.IsStd] :
    ∃ c : ℂ, ‖c‖ = 1 ∧
      ∀ (t : InfinitePlace E → ℂ) (f : @𝒮 E _ _ W₂ n _ _ s V₂),
        @Space.jetSeriesPi E _ _ W₂ n _ _ s V₂ t f =
          c • @Space.jetSeriesPi E _ _ W₁ n _ _ s V₁ (fun τ ↦ D.phase τ * t τ)
            (D.modelMap V₁ V₂ f) := by
  obtain ⟨c, hc_norm, hc⟩ := D.exists_theta_eq V₁ V₂ hV₁.point_eq_one hV₂.point_eq_one
  exact ⟨c, hc_norm, fun t f ↦ D.jetSeriesPi_eq V₁ V₂ hc t f⟩

/-- A principal rescaling `W₁.j * r * star r = W₂.j`, `W₁.α = r * W₂.α` preserves
`stdLattice.selfDualAddChar` identically (without any semicharacter hypothesis). -/
lemma selfDualAddChar_eq_of_principal {E : Type*} [Field E] [CMType E]
    (W₁ W₂ : WeilData E) (r : Eˣ)
    (hj : W₁.j * (r : E) * star (r : E) = W₂.j)
    (hα : W₁.α.val = algebraMap E (𝔸f E) (r : E) * W₂.α.val) (z : 𝔸f E) :
    @stdLattice.selfDualAddChar E _ _ W₁ z = @stdLattice.selfDualAddChar E _ _ W₂ z := by
  have h_eq :
      algebraMap E (𝔸f E) W₁.j * W₁.α.val * star W₁.α.val =
        algebraMap E (𝔸f E) W₂.j * W₂.α.val * star W₂.α.val := by
    rw [← hj, map_mul, map_mul, hα, star_mul', star_algebraMap_finAdele]
    ring
  simp only [stdLattice.selfDualAddChar_apply, h_eq]

/-- Construct a `u = 1` `WeilDataChange W₁ W₂ r` directly from a principal rescaling
`W₁.j * r * star r = W₂.j`, `W₁.α = r * W₂.α`, and matching `semichar` on `Ô E` (deducing
`selfDualAddChar_eq` automatically). -/
def ofPrincipalRescaling {E : Type*} [Field E] [CMType E] (W₁ W₂ : WeilData E) (r : Eˣ)
    (hj : W₁.j * (r : E) * star (r : E) = W₂.j)
    (hα : W₁.α.val = algebraMap E (𝔸f E) (r : E) * W₂.α.val)
    (hsemi : ∀ z : 𝔸f E, z ∈ Ô E →
      @stdLattice.semichar E Unit _ _ W₁ _ (fun _ ↦ z) =
        @stdLattice.semichar E Unit _ _ W₂ _ (fun _ ↦ z)) :
    WeilDataChange W₁ W₂ r where
  j_eq := hj
  u := 1
  alpha_eq := by simpa using hα
  selfDualAddChar_eq := selfDualAddChar_eq_of_principal W₁ W₂ r hj hα
  semichar_eq := hsemi

@[simp]
lemma ofPrincipalRescaling_u {E : Type*} [Field E] [CMType E] (W₁ W₂ : WeilData E) (r : Eˣ)
    (hj : W₁.j * (r : E) * star (r : E) = W₂.j)
    (hα : W₁.α.val = algebraMap E (𝔸f E) (r : E) * W₂.α.val)
    (hsemi : ∀ z : 𝔸f E, z ∈ Ô E →
      @stdLattice.semichar E Unit _ _ W₁ _ (fun _ ↦ z) =
        @stdLattice.semichar E Unit _ _ W₂ _ (fun _ ↦ z)) :
    (ofPrincipalRescaling W₁ W₂ r hj hα hsemi).u = 1 := rfl

/-- When `D.u = 1` (e.g., for `ofPrincipalRescaling`), `D.modelMap` intertwines `finVec₂ x` with
`finVec₁ x` directly with `b₁ = 1`. -/
lemma map_finVec_of_u_eq_one (hu : D.u = 1) (x : n → 𝔸f E) (f : @𝒮 E _ _ W₂ n _ _ s V₂) :
    D.modelMap V₁ V₂ (@Space.ϱ E _ _ W₂ n _ _ s V₂ (@finVec E _ _ W₂ n x) f) =
      @Space.ϱ E _ _ W₁ n _ _ s V₁ (@finVec E _ _ W₁ n x) (D.modelMap V₁ V₂ f) := by
  simpa [hu] using D.map_finVec V₁ V₂ x f

/-- **Exact cross-`WeilData` labelled-jet transport (`WeilDataChange`):**
Given `D : WeilDataChange W₁ W₂ r` and `c : ℂ` satisfying the jet-series intertwiner
`V₂.jetSeriesPi t f = c • V₁.jetSeriesPi (D.phase * t) (D.modelMap V₁ V₂ f)`, `IsJetConjugateToPi`
for a finite-adelic translate `β ∘ x` on `W₂` at scale `t` is equivalent to `IsJetConjugateToPi`
for `D.u • (β ∘ x)` on `W₁` at the norm-preserving phased scale `τ ↦ D.phase τ * t τ`. -/
theorem isJetConjugateToPi_finVec_iff
    {E₀ : Type} [Field E₀] [CMType E₀] [WeilData E₀]
    {E : Type} [Field E] [CMType E] {W₁ W₂ : WeilData E} {r : Eˣ}
    (D : WeilDataChange W₁ W₂ r)
    {n : Type} [Fintype n] [DecidableEq n] {s : n → ℤˣ}
    {V₀ : Space E₀ n s} (V₁ V₂ : Space E n s)
    {c : ℂ}
    (hc : ∀ (t : InfinitePlace E → ℂ) (f : @𝒮 E _ _ W₂ n _ _ s V₂),
      @Space.jetSeriesPi E _ _ W₂ n _ _ s V₂ t f =
        c • @Space.jetSeriesPi E _ _ W₁ n _ _ s V₁ (fun τ ↦ D.phase τ * t τ)
          (D.modelMap V₁ V₂ f))
    (σ : ℂ →+* ℂ) (e : InfinitePlace E₀ ≃ InfinitePlace E)
    (a₀ : InfinitePlace E₀ → ℂ) (t : InfinitePlace E → ℂ)
    (f₀ : 𝒮 V₀) (F₂ : @𝒮 E _ _ W₂ n _ _ s V₂) (y : n → 𝔸f E) :
    @Space.IsJetConjugateToPi E₀ _ _ _ n _ _ s V₀ E _ _ W₂ V₂ σ e a₀ t f₀
        (@Space.ϱ E _ _ W₂ n _ _ s V₂ (@finVec E _ _ W₂ n y) F₂) ↔
      @Space.IsJetConjugateToPi E₀ _ _ _ n _ _ s V₀ E _ _ W₁ V₁ σ e a₀
        (fun τ ↦ D.phase τ * t τ) f₀
        (@Space.ϱ E _ _ W₁ n _ _ s V₁ (@finVec E _ _ W₁ n (D.u.val • y))
          (c • D.modelMap V₁ V₂ F₂)) := by
  let : WeilData E := W₁
  have h_eq :
      @Space.jetSeriesPi E _ _ W₂ n _ _ s V₂ t
          (@Space.ϱ E _ _ W₂ n _ _ s V₂ (@finVec E _ _ W₂ n y) F₂) =
        @Space.jetSeriesPi E _ _ W₁ n _ _ s V₁ (fun τ ↦ D.phase τ * t τ)
          (@Space.ϱ E _ _ W₁ n _ _ s V₁ (@finVec E _ _ W₁ n (D.u.val • y))
            (c • D.modelMap V₁ V₂ F₂)) := by
    rw [hc t, D.map_finVec V₁ V₂ y F₂, map_smul (V₁.ϱ _),
      LinearMap.map_smul (V₁.jetSeriesPi (fun τ ↦ D.phase τ * t τ))]
  simp only [Space.IsJetConjugateToPi, h_eq]

/-- Existential finite-part transport of all-`x` labelled vacuum jets across `WeilDataChange`:
preserves per-place scale norms (`‖t' τ‖ = ‖t τ‖`), keeps `F₁ ∈ V₁.finitePart`, and shifts
`finVec (β ∘ x)` to `finVec (D.u • (β ∘ x))`. -/
theorem exists_finitePart_isJetConjugateToPi_finVec
    {E₀ : Type} [Field E₀] [CMType E₀] [WeilData E₀]
    {E : Type} [Field E] [CMType E] {W₁ W₂ : WeilData E} {r : Eˣ}
    (D : WeilDataChange W₁ W₂ r)
    {n : Type} [Fintype n] [DecidableEq n] {s : n → ℤˣ}
    {V₀ : Space E₀ n s} (V₁ V₂ : Space E n s)
    [V₁.IsStd] [V₂.IsStd]
    (σ : ℂ →+* ℂ) (e : InfinitePlace E₀ ≃ InfinitePlace E)
    (a₀ : InfinitePlace E₀ → ℂ) (t : InfinitePlace E → ℂ)
    (β : 𝔸f E₀ →+ 𝔸f E) (f₀ : 𝒮 V₀)
    {F₂ : @𝒮 E _ _ W₂ n _ _ s V₂} (hF₂ : F₂ ∈ @Space.finitePart E _ _ W₂ n _ _ s V₂)
    (hJ : ∀ x : n → 𝔸f E₀,
      @Space.IsJetConjugateToPi E₀ _ _ _ n _ _ s V₀ E _ _ W₂ V₂ σ e a₀ t
        (V₀.ϱ (finVec x) f₀)
        (@Space.ϱ E _ _ W₂ n _ _ s V₂ (@finVec E _ _ W₂ n (β ∘ x)) F₂)) :
    ∃ F₁ : @𝒮 E _ _ W₁ n _ _ s V₁,
      F₁ ∈ @Space.finitePart E _ _ W₁ n _ _ s V₁ ∧
      ∀ x : n → 𝔸f E₀,
        @Space.IsJetConjugateToPi E₀ _ _ _ n _ _ s V₀ E _ _ W₁ V₁ σ e a₀
          (fun τ ↦ D.phase τ * t τ)
          (V₀.ϱ (finVec x) f₀)
          (@Space.ϱ E _ _ W₁ n _ _ s V₁ (@finVec E _ _ W₁ n (D.u.val • (β ∘ x))) F₁) := by
  obtain ⟨c, -, hc⟩ := D.exists_jetSeriesPi_eq V₁ V₂
  refine ⟨c • D.modelMap V₁ V₂ F₂,
    (@Space.finitePart E _ _ W₁ n _ _ s V₁).smul_mem c (D.map_mem_finitePart V₁ V₂ hF₂),
    fun x ↦ (D.isJetConjugateToPi_finVec_iff V₁ V₂ hc σ e a₀ t (V₀.ϱ (finVec x) f₀) F₂ (β ∘ x)).1
      (hJ x)⟩

/-- Principal (`D.u = 1`) specialization of `isJetConjugateToPi_finVec_iff`:
preserves `finVec y` identically (no unitary twist) while multiplying the per-place scale by
`D.phase τ` (`‖D.phase τ‖ = 1`). -/
theorem isJetConjugateToPi_of_u_eq_one_iff
    {E₀ : Type} [Field E₀] [CMType E₀] [WeilData E₀]
    {E : Type} [Field E] [CMType E] {W₁ W₂ : WeilData E} {r : Eˣ}
    (D : WeilDataChange W₁ W₂ r) (hu : D.u = 1)
    {n : Type} [Fintype n] [DecidableEq n] {s : n → ℤˣ}
    {V₀ : Space E₀ n s} (V₁ V₂ : Space E n s)
    {c : ℂ}
    (hc : ∀ (t : InfinitePlace E → ℂ) (f : @𝒮 E _ _ W₂ n _ _ s V₂),
      @Space.jetSeriesPi E _ _ W₂ n _ _ s V₂ t f =
        c • @Space.jetSeriesPi E _ _ W₁ n _ _ s V₁ (fun τ ↦ D.phase τ * t τ)
          (D.modelMap V₁ V₂ f))
    (σ : ℂ →+* ℂ) (e : InfinitePlace E₀ ≃ InfinitePlace E)
    (a₀ : InfinitePlace E₀ → ℂ) (t : InfinitePlace E → ℂ)
    (f₀ : 𝒮 V₀) (F₂ : @𝒮 E _ _ W₂ n _ _ s V₂) (y : n → 𝔸f E) :
    @Space.IsJetConjugateToPi E₀ _ _ _ n _ _ s V₀ E _ _ W₂ V₂ σ e a₀ t f₀
        (@Space.ϱ E _ _ W₂ n _ _ s V₂ (@finVec E _ _ W₂ n y) F₂) ↔
      @Space.IsJetConjugateToPi E₀ _ _ _ n _ _ s V₀ E _ _ W₁ V₁ σ e a₀
        (fun τ ↦ D.phase τ * t τ) f₀
        (@Space.ϱ E _ _ W₁ n _ _ s V₁ (@finVec E _ _ W₁ n y)
          (c • D.modelMap V₁ V₂ F₂)) := by
  simpa only [hu, OneMemClass.coe_one, one_smul] using
    D.isJetConjugateToPi_finVec_iff V₁ V₂ hc σ e a₀ t f₀ F₂ y

/-- Principal (`D.u = 1`) existential finite-part transport of arbitrary-rank `IsJetConjugateToPi`
across `D : WeilDataChange W₁ W₂ r` with `β` unchanged and exact phased scale
`τ ↦ D.phase τ * t τ`. -/
theorem exists_finitePart_isJetConjugateToPi_of_u_eq_one
    {E₀ : Type} [Field E₀] [CMType E₀] [WeilData E₀]
    {E : Type} [Field E] [CMType E] {W₁ W₂ : WeilData E} {r : Eˣ}
    (D : WeilDataChange W₁ W₂ r) (hu : D.u = 1)
    {n : Type} [Fintype n] [DecidableEq n] {s : n → ℤˣ}
    {V₀ : Space E₀ n s} (V₁ V₂ : Space E n s)
    [V₁.IsStd] [V₂.IsStd]
    (σ : ℂ →+* ℂ) (e : InfinitePlace E₀ ≃ InfinitePlace E)
    (a₀ : InfinitePlace E₀ → ℂ) (t : InfinitePlace E → ℂ)
    (β : 𝔸f E₀ →+ 𝔸f E) (f₀ : 𝒮 V₀)
    {F₂ : @𝒮 E _ _ W₂ n _ _ s V₂} (hF₂ : F₂ ∈ @Space.finitePart E _ _ W₂ n _ _ s V₂)
    (hJ : ∀ x : n → 𝔸f E₀,
      @Space.IsJetConjugateToPi E₀ _ _ _ n _ _ s V₀ E _ _ W₂ V₂ σ e a₀ t
        (V₀.ϱ (finVec x) f₀)
        (@Space.ϱ E _ _ W₂ n _ _ s V₂ (@finVec E _ _ W₂ n (β ∘ x)) F₂)) :
    ∃ F₁ : @𝒮 E _ _ W₁ n _ _ s V₁,
      F₁ ∈ @Space.finitePart E _ _ W₁ n _ _ s V₁ ∧
      ∀ x : n → 𝔸f E₀,
        @Space.IsJetConjugateToPi E₀ _ _ _ n _ _ s V₀ E _ _ W₁ V₁ σ e a₀
          (fun τ ↦ D.phase τ * t τ)
          (V₀.ϱ (finVec x) f₀)
          (@Space.ϱ E _ _ W₁ n _ _ s V₁ (@finVec E _ _ W₁ n (β ∘ x)) F₁) := by
  simpa only [hu, OneMemClass.coe_one, one_smul] using
    D.exists_finitePart_isJetConjugateToPi_finVec V₁ V₂ σ e a₀ t β f₀ hF₂ hJ

end ModelMap

end WeilDataChange

/-! ## Integral-unit absorption `WeilData.mulAlphaUnit` (`α ↦ a * α` for `a : (Ô E)ˣ`) -/

section MulAlphaUnit

variable {E : Type*} [Field E] [CMType E]

/-- Multiplying `W.α` by an integral finite-adele unit `a : (Ô E)ˣ` produces a new `WeilData E`
with the exact same `j` (`(W.mulAlphaUnit a).j = W.j`), identical adelic vacuum function and
Heisenberg bicharacter, and `selfDualAddChar` / `semichar` / `finVec` scaled by `a`. -/
@[instance_reducible]
def WeilData.mulAlphaUnit (W : WeilData E) (a : (Ô E)ˣ) : WeilData E where
  toStablyUnramified := W.toStablyUnramified
  toSplittingChar := W.toSplittingChar
  j := W.j
  star_j := W.star_j
  im_pos := W.im_pos
  α := Units.map (Ô E).subtype.toMonoidHom a * W.α
  self_dual w := by
    have hv_unit (u : (Ô E)ˣ) : Valued.v (u.val.val w) = 1 := by
      have h1 : Valued.v (u.val.val w) ≤ 1 := mem_Ô.1 u.val.2 w
      have h2 : Valued.v (u⁻¹.val.val w) ≤ 1 := mem_Ô.1 u⁻¹.val.2 w
      have hmul : Valued.v (u.val.val w) * Valued.v (u⁻¹.val.val w) = 1 := by
        rw [← map_mul]
        have hu : u.val.val * u⁻¹.val.val = 1 := by
          rw [← Subring.coe_mul, Units.mul_inv, Subring.coe_one]
        change Valued.v ((u.val.val * u⁻¹.val.val) w) = 1
        rw [hu]
        exact map_one _
      exact le_antisymm h1 (by
        by_contra hlt
        push Not at hlt
        have hlt1 : Valued.v (u.val.val w) * Valued.v (u⁻¹.val.val w) < 1 :=
          (mul_le_mul_of_nonneg_left h2 zero_le).trans_lt (by simpa using hlt)
        exact hlt1.ne hmul)
    have hstar_u : IsUnit (⟨star a.val.val, star_mem_Ô a.val.2⟩ : Ô E) :=
      isUnit_iff_exists_inv.2 ⟨⟨star a⁻¹.val.val, star_mem_Ô a⁻¹.val.2⟩, Subtype.ext <| by
        change star a.val.val * star a⁻¹.val.val = 1
        rw [← star_mul, mul_comm, ← Subring.coe_mul, Units.mul_inv, Subring.coe_one, star_one]⟩
    have hv_a : Valued.v (a.val.val w) = 1 := hv_unit a
    have hv_sa : Valued.v ((star a.val.val) w) = 1 := hv_unit hstar_u.unit
    have hmul :
        algebraMap E (𝔸f E) W.j * (a.val.val * W.α.val) * star (a.val.val * W.α.val) =
          a.val.val * star a.val.val * (algebraMap E (𝔸f E) W.j * W.α.val * star W.α.val) := by
      rw [star_mul']; ring
    change Valued.v ((algebraMap E (𝔸f E) W.j * (a.val.val * W.α.val) *
      star (a.val.val * W.α.val)) w) = _
    rw [hmul]
    change Valued.v (a.val.val w * (star a.val.val) w *
      (algebraMap E (𝔸f E) W.j * W.α.val * star W.α.val) w) = _
    rw [map_mul, map_mul, hv_a, hv_sa, one_mul, one_mul]
    exact W.self_dual w
  isIntegral_traceOne := W.isIntegral_traceOne
  υ_inert := W.υ_inert

lemma WeilData.mulAlphaUnit_selfDualAddChar (W : WeilData E) (a : (Ô E)ˣ) (z : 𝔸f E) :
    @stdLattice.selfDualAddChar E _ _ (W.mulAlphaUnit a) z =
      @stdLattice.selfDualAddChar E _ _ W (a.val.val * star a.val.val * z) := by
  change (ψf E (algebraMap E (𝔸f E) W.j * (a.val.val * W.α.val) *
      star (a.val.val * W.α.val) * z) : ℂ) =
    (ψf E (algebraMap E (𝔸f E) W.j * W.α.val * star W.α.val *
      (a.val.val * star a.val.val * z)) : ℂ)
  rw [star_mul']
  congr 2
  ring

lemma WeilData.mulAlphaUnit_semichar {n : Type*} [Fintype n] (W : WeilData E) (a : (Ô E)ˣ)
    (x : n → 𝔸f E) :
    @stdLattice.semichar E n _ _ (W.mulAlphaUnit a) _ x =
      @stdLattice.semichar E n _ _ W _ (a.val.val • x) := by
  change @stdLattice.selfDualAddChar E _ _ (W.mulAlphaUnit a)
      (@stdLattice.traceOneAdele E _ _ W * stdLattice.half * star x ⬝ᵥ x) =
    @stdLattice.selfDualAddChar E _ _ W
      (@stdLattice.traceOneAdele E _ _ W * stdLattice.half * star (a.val.val • x) ⬝ᵥ (a.val.val • x))
  rw [WeilData.mulAlphaUnit_selfDualAddChar]
  congr 1
  simp only [star_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

private lemma WeilData.mulAlphaUnit_finVec {n : Type*} (W : WeilData E) (a : (Ô E)ˣ)
    (x : n → 𝔸f E) :
    @finVec E _ _ (W.mulAlphaUnit a) n x = @finVec E _ _ W n (a.val.val • x) := by
  funext i
  refine Prod.ext rfl ?_
  change (a.val.val * W.α.val) * x i = W.α.val * (a.val.val * x i)
  ring

/-- The identity adelic coordinate change `CoordChangeTo E W (W.mulAlphaUnit a) (.id ℂ) s s`
with `φ = id`, `realEquiv = id`, and `finEquiv x = a • x`. -/
def WeilData.mulAlphaUnitCoordChange (W : WeilData E) (a : (Ô E)ˣ)
    {n : Type*} [Fintype n] [DecidableEq n] (s : n → ℤˣ) :
    CoordChangeTo E W (W.mulAlphaUnit a) (.id ℂ) s s where
  φ := ContinuousAddEquiv.refl (n → 𝔸 E)
  realEquiv := ContinuousAddEquiv.refl (InfinitePlace E × n → ℂ)
  finEquiv :=
    { toFun := fun x ↦ a.val.val • x
      invFun := fun x ↦ a⁻¹.val.val • x
      left_inv := fun x ↦ by
        simp [smul_smul, ← Subring.coe_mul, Units.inv_mul]
      right_inv := fun x ↦ by
        simp [smul_smul, ← Subring.coe_mul, Units.mul_inv]
      map_add' := fun x y ↦ smul_add _ x y }
  apply_adelicSum y := by
    funext i
    refine Prod.ext rfl ?_
    change (a.val.val * W.α.val) * y.2 i = W.α.val * (a.val.val * y.2 i)
    ring
  beta_realEquiv _ _ := rfl
  vac_realEquiv _ := rfl
  selfDualAddChar_finEquiv x y := by
    simp only [RingHom.id_apply, WeilData.mulAlphaUnit_selfDualAddChar]
    congr 1
    change stdLattice.half * star (a.val.val • y) ⬝ᵥ (a.val.val • x) =
      a.val.val * star a.val.val * (stdLattice.half * star y ⬝ᵥ x)
    simp only [star_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    ring
  finVac_finEquiv x := by
    classical
    have hmem : a.val.val • x ∈ stdLattice E n ↔ x ∈ stdLattice E n :=
      ⟨fun hx ↦ by
        simpa [smul_smul, ← Subring.coe_mul, Units.inv_mul] using
          smul_mem_stdLattice a⁻¹.val.2 hx,
       smul_mem_stdLattice a.val.2⟩
    change (if a.val.val • x ∈ stdLattice E n then
        (@stdLattice.semichar E n _ _ W _ (a.val.val • x) : ℂ) else 0) =
      if x ∈ stdLattice E n then
        (@stdLattice.semichar E n _ _ (W.mulAlphaUnit a) _ x : ℂ) else 0
    rw [hmem, WeilData.mulAlphaUnit_semichar]
  finEquiv_mem x :=
    ⟨fun hx ↦ by
      simpa [smul_smul, ← Subring.coe_mul, Units.inv_mul] using
        smul_mem_stdLattice a⁻¹.val.2 hx,
     smul_mem_stdLattice a.val.2⟩

/-- Bounded `ℂ`-linear unitary map `𝒮[W] V₁ →L[ℂ] 𝒮[W.mulAlphaUnit a] V₂` induced by absorbing
an integral unit `a : (Ô E)ˣ` into `W.α`. -/
def WeilData.mulAlphaUnitMap (W : WeilData E) (a : (Ô E)ˣ)
    {n : Type} [Fintype n] [DecidableEq n] {s : n → ℤˣ}
    (V₁ V₂ : Space E n s) :
    @𝒮 E _ _ W n _ _ s V₁ →L[ℂ] @𝒮 E _ _ (W.mulAlphaUnit a) n _ _ s V₂ :=
  (W.mulAlphaUnitCoordChange a s).transportMap V₁ V₂

lemma WeilData.mulAlphaUnitMap_finVec (W : WeilData E) (a : (Ô E)ˣ)
    {n : Type} [Fintype n] [DecidableEq n] {s : n → ℤˣ}
    (V₁ V₂ : Space E n s) (x : n → 𝔸f E) (f : @𝒮 E _ _ W n _ _ s V₁) :
    W.mulAlphaUnitMap a V₁ V₂ (@Space.ϱ E _ _ W n _ _ s V₁ (@finVec E _ _ W n (a.val.val • x)) f) =
      @Space.ϱ E _ _ (W.mulAlphaUnit a) n _ _ s V₂ (@finVec E _ _ (W.mulAlphaUnit a) n x)
        (W.mulAlphaUnitMap a V₁ V₂ f) := by
  rw [← W.mulAlphaUnit_finVec a x]
  exact (W.mulAlphaUnitCoordChange a s).transportMap_rho V₁ V₂
    (@finVec E _ _ (W.mulAlphaUnit a) n x) f

lemma WeilData.mulAlphaUnitMap_mem_finitePart (W : WeilData E) (a : (Ô E)ˣ)
    {n : Type} [Fintype n] [DecidableEq n] {s : n → ℤˣ}
    (V₁ V₂ : Space E n s) {f : @𝒮 E _ _ W n _ _ s V₁}
    (hf : f ∈ @Space.finitePart E _ _ W n _ _ s V₁) :
    W.mulAlphaUnitMap a V₁ V₂ f ∈ @Space.finitePart E _ _ (W.mulAlphaUnit a) n _ _ s V₂ := by
  let : WeilData E := W.mulAlphaUnit a
  have hvac : W.mulAlphaUnitMap a V₁ V₂ (@Space.vacElem E _ _ W n _ _ s V₁) = V₂.vacElem :=
    (W.mulAlphaUnitCoordChange a s).transportMap_vacElem V₁ V₂
  unfold Space.finitePart at hf
  refine Submodule.span_induction
    (p := fun g _ ↦ W.mulAlphaUnitMap a V₁ V₂ g ∈ V₂.finitePart) ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨z, rfl⟩
    change W.mulAlphaUnitMap a V₁ V₂
        (@stdLattice.semichar E n _ _ W _ z •
          @Space.ϱ E _ _ W n _ _ s V₁ (@finVec E _ _ W n z) (@Space.vacElem E _ _ W n _ _ s V₁))
        ∈ V₂.finitePart
    have hz : z = a.val.val • (a⁻¹.val.val • z) := by
      simp [smul_smul, ← Subring.coe_mul, Units.mul_inv]
    rw [map_smul, hz, W.mulAlphaUnitMap_finVec, hvac]
    exact Submodule.smul_mem _ _ (Space.rho_finVec_mem_finitePart _ V₂.vacElem_mem_finitePart)
  · simp
  · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
  · intro c x _ hx; rw [map_smul]; exact Submodule.smul_mem _ c hx

/-- Absorbing `a : (Ô E)ˣ` into `W.α` preserves per-place jet series up to a unit-modulus scalar
with the **exact same** per-place scale `t` (no archimedean phase shift since `(W.mulAlphaUnit a).j = W.j`). -/
theorem WeilData.exists_jetSeriesPi_eq_mulAlphaUnit {E : Type} [Field E] [CMType E]
    (W : WeilData E) (a : (Ô E)ˣ)
    {n : Type} [Fintype n] [DecidableEq n] {s : n → ℤˣ}
    (V₁ V₂ : Space E n s) [hV₁ : V₁.IsStd] [hV₂ : V₂.IsStd] :
    ∃ c : ℂ, ‖c‖ = 1 ∧
      ∀ (t : InfinitePlace E → ℂ) (f : @𝒮 E _ _ W n _ _ s V₁),
        @Space.jetSeriesPi E _ _ W n _ _ s V₁ t f =
          c • @Space.jetSeriesPi E _ _ (W.mulAlphaUnit a) n _ _ s V₂ t
            (W.mulAlphaUnitMap a V₁ V₂ f) := by
  have hΓ : ∀ x ∈ V₁.ratVectors, (1 : G E s) • x ∈ V₂.ratVectors := by
    rintro x ⟨γ, rfl⟩
    exact ⟨γ, funext fun i ↦ by simp [Space.vecAtPoint, hV₁.point_eq_one, hV₂.point_eq_one]⟩
  obtain ⟨c, hc_norm, hc⟩ :=
    (W.mulAlphaUnitCoordChange a s).exists_theta_omega_transportMap V₁ V₂ 1 hΓ
  have hc' (f : @𝒮 E _ _ W n _ _ s V₁) :
      @Space.θ E _ _ W n _ _ s V₁ f =
        c * @Space.θ E _ _ (W.mulAlphaUnit a) n _ _ s V₂ (W.mulAlphaUnitMap a V₁ V₂ f) := by
    simpa [WeilData.mulAlphaUnitMap, map_one] using hc f
  have hreal (v : Model (realHeisenberg (realSigns E s))) :
      (W.mulAlphaUnitCoordChange a s).realMap v = v :=
    Heisenberg.IsVacuum.ext fun _ ↦ rfl
  refine ⟨c, hc_norm, fun t f ↦ ?_⟩
  ext α
  rw [MvPowerSeries.coeff_smul, MvPowerSeries.coeff_apply, MvPowerSeries.coeff_apply]
  change ((α.prod fun x k ↦ t x.1 ^ k) / α.prod fun _ k ↦ (Nat.factorial k : ℂ)) *
      @Space.θ E _ _ W n _ _ s V₁
        (@Space.integrated E _ _ W n _ _ s V₁ (polyVector (realSigns E s) (monomial α 1)) f) =
    c * (((α.prod fun x k ↦ t x.1 ^ k) / α.prod fun _ k ↦ (Nat.factorial k : ℂ)) *
      @Space.θ E _ _ (W.mulAlphaUnit a) n _ _ s V₂
        (@Space.integrated E _ _ (W.mulAlphaUnit a) n _ _ s V₂
          (polyVector (realSigns E s) (monomial α 1)) (W.mulAlphaUnitMap a V₁ V₂ f)))
  rw [hc', WeilData.mulAlphaUnitMap, (W.mulAlphaUnitCoordChange a s).transportMap_integrated, hreal]
  ring

/-- **Exact integral-unit reframing equivalence on `IsJetConjugateToPi` (`W ↦ W.mulAlphaUnit a`):**
absorbing `a : (Ô E)ˣ` into `W.α` cancels the finite-adele shift `a • y` on `finVec` while keeping
the **exact same** per-place scales `t` (zero archimedean phase shift since `(W.mulAlphaUnit a).j = W.j`). -/
theorem WeilData.isJetConjugateToPi_mulAlphaUnit_iff
    {E : Type} [Field E] [CMType E] (W : WeilData E) (a : (Ô E)ˣ)
    {E₀ : Type} [Field E₀] [CMType E₀] [WeilData E₀]
    {n : Type} [Fintype n] [DecidableEq n] {s : n → ℤˣ}
    {V₀ : Space E₀ n s} (V₁ V₂ : Space E n s)
    {c : ℂ}
    (hc : ∀ (t : InfinitePlace E → ℂ) (f : @𝒮 E _ _ W n _ _ s V₁),
      @Space.jetSeriesPi E _ _ W n _ _ s V₁ t f =
        c • @Space.jetSeriesPi E _ _ (W.mulAlphaUnit a) n _ _ s V₂ t
          (W.mulAlphaUnitMap a V₁ V₂ f))
    (σ : ℂ →+* ℂ) (e : InfinitePlace E₀ ≃ InfinitePlace E)
    (a₀ : InfinitePlace E₀ → ℂ) (t : InfinitePlace E → ℂ)
    (f₀ : 𝒮 V₀) (F₁ : @𝒮 E _ _ W n _ _ s V₁) (y : n → 𝔸f E) :
    @Space.IsJetConjugateToPi E₀ _ _ _ n _ _ s V₀ E _ _ W V₁ σ e a₀ t f₀
        (@Space.ϱ E _ _ W n _ _ s V₁ (@finVec E _ _ W n (a.val.val • y)) F₁) ↔
      @Space.IsJetConjugateToPi E₀ _ _ _ n _ _ s V₀ E _ _ (W.mulAlphaUnit a) V₂ σ e a₀ t f₀
        (@Space.ϱ E _ _ (W.mulAlphaUnit a) n _ _ s V₂
          (@finVec E _ _ (W.mulAlphaUnit a) n y)
          (c • W.mulAlphaUnitMap a V₁ V₂ F₁)) := by
  let : WeilData E := W.mulAlphaUnit a
  have h_eq :
      @Space.jetSeriesPi E _ _ W n _ _ s V₁ t
          (@Space.ϱ E _ _ W n _ _ s V₁ (@finVec E _ _ W n (a.val.val • y)) F₁) =
        @Space.jetSeriesPi E _ _ (W.mulAlphaUnit a) n _ _ s V₂ t
          (@Space.ϱ E _ _ (W.mulAlphaUnit a) n _ _ s V₂
            (@finVec E _ _ (W.mulAlphaUnit a) n y)
            (c • W.mulAlphaUnitMap a V₁ V₂ F₁)) := by
    rw [hc t, W.mulAlphaUnitMap_finVec a V₁ V₂ y F₁, map_smul (V₂.ϱ _),
      LinearMap.map_smul (V₂.jetSeriesPi t)]
  simp only [Space.IsJetConjugateToPi, h_eq]

/-- Existential finite-part transport under integral-unit absorption `W ↦ W.mulAlphaUnit a`:
turns all-`x` labelled jet conjugation at `a • (β ∘ x)` on `W` into all-`x` labelled jet conjugation
at `β ∘ x` on `W.mulAlphaUnit a` with the **exact same** per-place scales `t`. -/
theorem WeilData.exists_finitePart_isJetConjugateToPi_mulAlphaUnit
    {E : Type} [Field E] [CMType E] (W : WeilData E) (a : (Ô E)ˣ)
    {E₀ : Type} [Field E₀] [CMType E₀] [WeilData E₀]
    {n : Type} [Fintype n] [DecidableEq n] {s : n → ℤˣ}
    {V₀ : Space E₀ n s} (V₁ V₂ : Space E n s)
    [V₁.IsStd] [V₂.IsStd]
    (σ : ℂ →+* ℂ) (e : InfinitePlace E₀ ≃ InfinitePlace E)
    (a₀ : InfinitePlace E₀ → ℂ) (t : InfinitePlace E → ℂ)
    (β : 𝔸f E₀ →+ 𝔸f E) (f₀ : 𝒮 V₀)
    {F₁ : @𝒮 E _ _ W n _ _ s V₁} (hF₁ : F₁ ∈ @Space.finitePart E _ _ W n _ _ s V₁)
    (hJ : ∀ x : n → 𝔸f E₀,
      @Space.IsJetConjugateToPi E₀ _ _ _ n _ _ s V₀ E _ _ W V₁ σ e a₀ t
        (V₀.ϱ (finVec x) f₀)
        (@Space.ϱ E _ _ W n _ _ s V₁ (@finVec E _ _ W n (a.val.val • (β ∘ x))) F₁)) :
    ∃ F₂ : @𝒮 E _ _ (W.mulAlphaUnit a) n _ _ s V₂,
      F₂ ∈ @Space.finitePart E _ _ (W.mulAlphaUnit a) n _ _ s V₂ ∧
      ∀ x : n → 𝔸f E₀,
        @Space.IsJetConjugateToPi E₀ _ _ _ n _ _ s V₀ E _ _ (W.mulAlphaUnit a) V₂ σ e a₀ t
          (V₀.ϱ (finVec x) f₀)
          (@Space.ϱ E _ _ (W.mulAlphaUnit a) n _ _ s V₂
            (@finVec E _ _ (W.mulAlphaUnit a) n (β ∘ x)) F₂) := by
  obtain ⟨c, -, hc⟩ := W.exists_jetSeriesPi_eq_mulAlphaUnit a V₁ V₂
  refine ⟨c • W.mulAlphaUnitMap a V₁ V₂ F₁,
    (@Space.finitePart E _ _ (W.mulAlphaUnit a) n _ _ s V₂).smul_mem c
      (W.mulAlphaUnitMap_mem_finitePart a V₁ V₂ hF₁),
    fun x ↦ (W.isJetConjugateToPi_mulAlphaUnit_iff a V₁ V₂ hc σ e a₀ t (V₀.ϱ (finVec x) f₀) F₁ (β ∘ x)).1
      (hJ x)⟩

/-- Construct an explicit `r = 1`, `phase = 1` `WeilDataChange W (W.mulAlphaUnit a) 1` directly
from a unitary integral finite-adele unit `a : (Ô E)ˣ` (`a * star a = 1`), with `D.u = a`. -/
def WeilDataChange.ofMulAlphaUnit (W : WeilData E) (a : (Ô E)ˣ)
    (ha : a.val.val * star a.val.val = 1) :
    WeilDataChange W (W.mulAlphaUnit a) 1 where
  j_eq := by simp only [Units.val_one, mul_one, star_one]; rfl
  u := ⟨a.val.val, Unitary.mem_iff.2 ⟨by rw [mul_comm, ha], ha⟩⟩
  alpha_eq := by
    change W.α.val * a.val.val = algebraMap E (𝔸f E) 1 * (a.val.val * W.α.val)
    rw [map_one, one_mul, mul_comm]
  selfDualAddChar_eq z := by
    rw [W.mulAlphaUnit_selfDualAddChar a z, ha, one_mul]
  semichar_eq z _ := by
    change @stdLattice.semichar E Unit _ _ W _ (fun _ ↦ z) =
      @stdLattice.semichar E Unit _ _ (W.mulAlphaUnit a) _ (fun _ ↦ z)
    rw [W.mulAlphaUnit_semichar a]
    change @stdLattice.selfDualAddChar E _ _ W
        (@stdLattice.traceOneAdele E _ _ W * stdLattice.half * star (fun _ : Unit ↦ z) ⬝ᵥ
          (fun _ : Unit ↦ z)) =
      @stdLattice.selfDualAddChar E _ _ W
        (@stdLattice.traceOneAdele E _ _ W * stdLattice.half * star (a.val.val • fun _ : Unit ↦ z) ⬝ᵥ
          (a.val.val • fun _ : Unit ↦ z))
    congr 1
    simp only [star_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    calc @stdLattice.traceOneAdele E _ _ W * stdLattice.half *
          (star (fun _ : Unit ↦ z) ⬝ᵥ fun _ : Unit ↦ z)
        = (a.val.val * star a.val.val) *
            (@stdLattice.traceOneAdele E _ _ W * stdLattice.half *
              (star (fun _ : Unit ↦ z) ⬝ᵥ fun _ : Unit ↦ z)) := by rw [ha, one_mul]
      _ = _ := by ring

@[simp]
lemma WeilDataChange.ofMulAlphaUnit_phase (W : WeilData E) (a : (Ô E)ˣ)
    (ha : a.val.val * star a.val.val = 1) (τ : InfinitePlace E) :
    (WeilDataChange.ofMulAlphaUnit W a ha).phase τ = 1 := by
  simp [WeilDataChange.phase]

@[simp]
lemma WeilDataChange.ofMulAlphaUnit_u (W : WeilData E) (a : (Ô E)ˣ)
    (ha : a.val.val * star a.val.val = 1) :
    (WeilDataChange.ofMulAlphaUnit W a ha).u.val = a.val.val := rfl

end MulAlphaUnit

end New

end
