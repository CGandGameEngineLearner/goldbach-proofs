import New.Derivatives.Vacuum.WeilPeriodLattice
import Lib.General.NumberTheory.LatticeCovolumes
import Lib.ClassField.HeckeCharacter.AlgebraicValues

/-!
# The covolume of the period lattice of the Weil dictionary is `π ^ g`

For a CM field `E` with Weil data, the lattice `realLattice E Unit` of the Weil dictionary — the
image of `𝔞₀ = E ∩ α Ô` under `γ ↦ (Φ_w(γ) √(2π Im Φ_w(ȷ)))_w` in `ℂ^(Φ × Unit)` — has covolume
`π ^ g`, `g` the number of infinite places of `E` (`covolume_realLattice`).

Proof. The lattice is the class lattice of the scalar frame `α`
(`realLattice_eq_classLattice`), whose covolume is
`(∏_w |t_w|²) / genIndex(α⁻¹) / volÔ E` (`exists_fundamental_domain_classLattice`) with
`|t_w|² = 2π Im Φ_w(ȷ)`; the self-duality of the Weil data gives
`|α|_f² = |d_E| ∏_w |Φ_w ȷ|²` (`WeilData.ideleAbs_alpha_sq_eq`), and `volÔ E = 2^g / √|d_E|`.

Consequence for the Faltings height of the stage model: in a period datum whose uniformising
family has period lattice `realLattice`, the scalar `κ` with `κ ^ g = π ^ g / covol` is `1`.
-/

noncomputable section

namespace New

open NumberField MeasureTheory WeilData Variety Complex ComplexConjugate

variable {E : Type} [Field E] [CMType E] [WeilData E]

/-- The reindexing `(Unit → Φ → ℂ) ≃ (Φ × Unit → ℂ)`, as a measurable equivalence. -/
def weilReindex (E : Type) [Field E] [CMType E] :
    RealVectors E Unit ≃ᵐ (InfinitePlace E × Unit → ℂ) :=
  (MeasurableEquiv.funUnique Unit (InfinitePlace E → ℂ)).trans
    (MeasurableEquiv.piCongrLeft (fun _ : InfinitePlace E × Unit ↦ ℂ)
      (Equiv.prodUnique (InfinitePlace E) Unit).symm)

omit [WeilData E] in
lemma weilReindex_apply (x : RealVectors E Unit) (p : InfinitePlace E × Unit) :
    weilReindex E x p = x () p.1 := by
  obtain ⟨w, u⟩ := p
  exact MeasurableEquiv.piCongrLeft_apply_apply (Equiv.prodUnique (InfinitePlace E) Unit).symm
    (β := fun _ : InfinitePlace E × Unit ↦ ℂ) (x ()) w

omit [WeilData E] in
lemma measurePreserving_weilReindex :
    MeasurePreserving (weilReindex E) (volume : Measure (RealVectors E Unit)) volume :=
  (volume_measurePreserving_piCongrLeft (fun _ : InfinitePlace E × Unit ↦ ℂ)
    (Equiv.prodUnique (InfinitePlace E) Unit).symm).comp
      (volume_preserving_funUnique Unit (InfinitePlace E → ℂ))

omit [WeilData E] in
lemma weilReindex_add (x y : RealVectors E Unit) :
    weilReindex E (x + y) = weilReindex E x + weilReindex E y := by
  funext p
  simp [weilReindex_apply]

/-- The scaling vector of the Weil dictionary, `t_w = √(2π Im Φ_w(ȷ))`. -/
def weilScale (E : Type) [Field E] [CMType E] [WeilData E] : RealVectors E Unit :=
  fun _ w ↦ realImage (fun _ : Unit ↦ (1 : E)) (w, ())

lemma isUnit_weilScale : IsUnit (weilScale E) := by
  simp [Pi.isUnit_iff, weilScale, realImage_apply, scaleIdele_fst_ne_zero]

/-- `|t_w|² = 2π Im Φ_w(ȷ)`. -/
lemma norm_weilScale_sq (w : InfinitePlace E) :
    ‖weilScale E () w‖ ^ 2 = 2 * Real.pi * (Φ w (j : E)).im := by
  have h := WeilData.conj_scaleIdele_mul E w
  have h_ne := scaleIdele_fst_ne_zero (E := E) w
  have h_norm : ‖(scaleIdele E : 𝔸 E).1 w‖ ^ 2 * (2 * Real.pi * (Φ w (j : E)).im) = 1 := by
    have h1 : (starRingEnd ℂ ((scaleIdele E).val.1 w) * (scaleIdele E).val.1 w : ℂ) =
        ((‖(scaleIdele E : 𝔸 E).1 w‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.conj_mul']
      push_cast
      rfl
    rw [h1] at h
    exact_mod_cast h
  have h_pos : 0 < ‖(scaleIdele E : 𝔸 E).1 w‖ ^ 2 := by positivity
  simp only [weilScale, realImage_apply, map_one, norm_div, norm_one, div_pow, one_pow]
  field_simp
  linarith

/-- The norm of `Φ_w(ȷ)` is its imaginary part. -/
lemma norm_Φ_j (w : InfinitePlace E) : ‖Φ w (j : E)‖ = (Φ w (j : E)).im := by
  have h_pos : 0 < (Φ w (j : E)).im := im_pos w
  have h_conj : conj (Φ w (j : E)) = -Φ w (j : E) := by
    rw [← map_neg, ← star_j, map_star_complex, starRingEnd_apply]
  have h_re : (Φ w (j : E)).re = 0 := by simpa [self_eq_neg] using congrArg re h_conj
  rw [Complex.norm_def, Complex.normSq_apply, h_re]
  simp [Real.sqrt_mul_self h_pos.le]

/-- The module of the finite idele `α` of the Weil data:
`|α|_f = √|d_E| ∏_w Im Φ_w(ȷ)`. -/
lemma finIdeleAbs_α :
    finIdeleAbs (α : (𝔸f E)ˣ) =
      rootDiscr E ^ Core.numInfPlaces E * ∏ w : InfinitePlace E, (Φ w (j : E)).im := by
  have h_sq := WeilData.ideleAbs_alpha_sq_eq (E := E)
  have h_pos : 0 < finIdeleAbs (α : (𝔸f E)ˣ) := ideleAbs_pos
  have h_rhs : 0 ≤ rootDiscr E ^ Core.numInfPlaces E *
      ∏ w : InfinitePlace E, (Φ w (j : E)).im :=
    mul_nonneg (pow_nonneg (rootDiscr_pos E).le _)
      (Finset.prod_nonneg fun w _ ↦ (im_pos w).le)
  refine (sq_eq_sq₀ h_pos.le h_rhs).1 ?_
  rw [mul_pow, ← Finset.prod_pow]
  simp only [← norm_Φ_j]
  exact h_sq

/-- **The covolume of the period lattice of the Weil dictionary is `π ^ g`.** -/
theorem covolume_realLattice {D : Set (InfinitePlace E × Unit → ℂ)}
    (hD : IsAddFundamentalDomain (realLattice E Unit).toAddSubgroup D volume) :
    volume D = ENNReal.ofReal (Real.pi ^ Fintype.card (InfinitePlace E)) := by
  -- Team C's fundamental domain of the class lattice, in `(E ⊗ ℝ)^Unit`
  let m : GL Unit (𝔸f E) := (Matrix.GeneralLinearGroup.scalar Unit (α : (𝔸f E)ˣ))⁻¹
  obtain ⟨F, hF_meas, hF_vol, hF_fund⟩ :=
    exists_fundamental_domain_classLattice (weilScale E) isUnit_weilScale m
  -- the lattice of the Weil dictionary is the image of that class lattice
  have h_lat (x : InfinitePlace E × Unit → ℂ) : x ∈ realLattice E Unit ↔
      ∃ l ∈ classLattice m⁻¹ ⊥ (ContinuousLinearEquiv.smulLeft (isUnit_weilScale (E := E)).unit),
        weilReindex E l = x := by
    rw [realLattice_eq_classLattice, mem_classLattice]
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨_, mem_classLattice.2 ⟨y, by simpa [m] using hy, rfl⟩, ?_⟩
      funext p
      rw [weilReindex_apply, weilPeriodEquiv_apply]
      rfl
    · rintro ⟨l, hl, rfl⟩
      obtain ⟨y, hy, rfl⟩ := mem_classLattice.1 hl
      refine ⟨y, by simpa [m] using hy, ?_⟩
      funext p
      rw [weilReindex_apply, weilPeriodEquiv_apply]
      rfl
  -- the image of `F` is a fundamental domain of the lattice of the Weil dictionary
  have h_fund : IsAddFundamentalDomain (realLattice E Unit).toAddSubgroup
      (weilReindex E '' F) volume := by
    refine IsAddFundamentalDomain.mk'
      ((weilReindex E).measurableSet_image.2 hF_meas).nullMeasurableSet fun y ↦ ?_
    obtain ⟨⟨l, hl⟩, hlF, hl_uniq⟩ := hF_fund ((weilReindex E).symm y)
    have h_img : weilReindex E l + y ∈ weilReindex E '' F :=
      ⟨l + (weilReindex E).symm y, hlF, by rw [weilReindex_add, MeasurableEquiv.apply_symm_apply]⟩
    refine ⟨⟨weilReindex E l, (h_lat _).2 ⟨l, hl, rfl⟩⟩, h_img, ?_⟩
    rintro ⟨g, hg⟩ ⟨z, hzF, hz⟩
    obtain ⟨l', hl', rfl⟩ := (h_lat g).1 hg
    have h_eq : z = l' + (weilReindex E).symm y := by
      apply (weilReindex E).injective
      rw [weilReindex_add, MeasurableEquiv.apply_symm_apply]
      exact hz
    have h_l : (⟨l', hl'⟩ : classLattice m⁻¹ ⊥
        (ContinuousLinearEquiv.smulLeft (isUnit_weilScale (E := E)).unit)) = ⟨l, hl⟩ :=
      hl_uniq ⟨l', hl'⟩ (by
        change l' + (weilReindex E).symm y ∈ F
        rw [← h_eq]
        exact hzF)
    exact Subtype.ext (congrArg (fun q ↦ weilReindex E q.1) h_l)
  -- the volume of `F`
  have h_real : volume.real F = Real.pi ^ Fintype.card (InfinitePlace E) := by
    rw [hF_vol]
    have h_prod : ∏ w : InfinitePlace E, ‖∏ j : Unit, weilScale E j w‖ ^ 2 =
        (2 * Real.pi) ^ Fintype.card (InfinitePlace E) *
          ∏ w : InfinitePlace E, (Φ w (j : E)).im := by
      simp only [Finset.univ_unique, Finset.prod_singleton, PUnit.default_eq_unit,
        norm_weilScale_sq]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
    have h_gen : genIndex m.val.det =
        rootDiscr E ^ Core.numInfPlaces E * ∏ w : InfinitePlace E, (Φ w (j : E)).im := by
      have h_det : m.val.det = ((α⁻¹ : (𝔸f E)ˣ) : 𝔸f E) := by
        simp [m, Matrix.GeneralLinearGroup.scalar]
      rw [h_det, genIndex_eq_inv_finIdeleAbs, map_inv, inv_inv, finIdeleAbs_α]
    have h_im_pos : 0 < ∏ w : InfinitePlace E, (Φ w (j : E)).im :=
      Finset.prod_pos fun w _ ↦ im_pos w
    have h_rd := rootDiscr_pos E
    rw [h_prod, h_gen, volÔ_eq, Fintype.card_unit, pow_one, Core.numInfPlaces, div_pow]
    field_simp
    rw [mul_pow]
  have h_ne_top : volume F ≠ ⊤ := fun h_top ↦ by
    have h0 : volume.real F = 0 := by simp [Measure.real, h_top]
    rw [h_real] at h0
    exact (pow_pos Real.pi_pos _).ne' h0
  have h_count : Countable (realLattice E Unit).toAddSubgroup := by
    have h_sub : ((realLattice E Unit : Submodule ℤ (InfinitePlace E × Unit → ℂ)) :
        Set (InfinitePlace E × Unit → ℂ)) ⊆ Set.range (realImage (E := E) (n := Unit)) := by
      intro x hx
      obtain ⟨γ, -, rfl⟩ := mem_realLattice.1 hx
      exact ⟨γ, rfl⟩
    exact ((Set.countable_range _).mono h_sub).to_subtype
  rw [hD.measure_eq h_fund, (weilReindex E).image_eq_preimage_symm,
    (measurePreserving_weilReindex.symm (weilReindex E)).measure_preimage_equiv,
    ← h_real, Measure.real, ENNReal.ofReal_toReal h_ne_top]

end New
