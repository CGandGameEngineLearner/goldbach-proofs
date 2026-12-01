import Lib.CM.Colmez.FaltingsHeight
import Lib.CM.Colmez.DegreeTransport

/-!
# The Faltings height computed in a chart is unique

Let `A` be a commutative group scheme over `Spec 𝓞 K` and `z` a chart at the origin of its
generic fibre. Two systems of period data for `(A, z)` (`IsPeriodDatum`) come from uniformising
families `e`, `e'` of each complex fibre, which differ by a `ℂ`-linear automorphism `F` of the
uniformising space (`exists_equiv_of_isUniformising`): `e' = e ∘ F`. Then

* the period lattices correspond, `Λ' = F⁻¹ Λ`, so the covolumes satisfy
  `covol Λ' = covol Λ / |det F|²` (`volume_eq_of_comap_lattice`: two fundamental domains of one
  countable group have the same volume, and a `ℂ`-linear map multiplies the Lebesgue measure
  by the square of the absolute value of its determinant);
* the period matrices satisfy `P = F P'` by the chain rule, so `|det P|² = |det F|² |det P'|²`
  (`mulVec_eq_of_isPeriodDatum`).

Hence `κ ^ g * |det P|²` is the same for the two data (`isPeriodDatum_det_eq`), and, the degree
of a lattice of full rank depending on the period data only through these numbers
(`deg_ofPeriods_eq_of_det`), **two Faltings heights of `A` computed in the chart `z` are equal**
(`IsFaltingsHeight.unique`), when the Lie lattice has full rank.
-/

noncomputable section

namespace New.Arakelov

open CategoryTheory AlgebraicGeometry CommRingCat NumberField MeasureTheory

section Covolume

variable {ι : Type} [Fintype ι]

/-- A `ℂ`-linear automorphism of `ℂ^ι` is quasi measure preserving for the Lebesgue measure. -/
lemma quasiMeasurePreserving_complexEquiv (F : (ι → ℂ) ≃L[ℂ] (ι → ℂ)) :
    QuasiMeasurePreserving F (volume : Measure (ι → ℂ)) volume := by
  refine ⟨F.continuous.measurable.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_⟩
  rw [Measure.map_apply F.continuous.measurable hs]
  have h := Measure.addHaar_preimage_continuousLinearEquiv (volume : Measure (ι → ℂ))
    (F.restrictScalars ℝ) s
  rw [h0, mul_zero] at h
  exact h

/-- **The covolume of the preimage of a lattice under a `ℂ`-linear automorphism.** If
`Λ' = F⁻¹ Λ` for a `ℂ`-linear automorphism `F` of `ℂ^ι` and `Λ'` is countable, fundamental
domains `D` of `Λ` and `D'` of `Λ'` satisfy `vol D' = vol D / |det F|²`. -/
theorem volume_eq_of_comap_lattice (F : (ι → ℂ) ≃L[ℂ] (ι → ℂ)) {Λ Λ' : Submodule ℤ (ι → ℂ)}
    (hΛ : ∀ w, w ∈ Λ' ↔ F w ∈ Λ) [Countable Λ'] {D D' : Set (ι → ℂ)}
    (hD : IsAddFundamentalDomain Λ.toAddSubgroup D volume)
    (hD' : IsAddFundamentalDomain Λ'.toAddSubgroup D' volume) :
    (volume D').toReal =
      (Complex.normSq (LinearMap.det (F : (ι → ℂ) →ₗ[ℂ] (ι → ℂ))))⁻¹ * (volume D).toReal := by
  -- the bijection of the two groups
  let e : Λ.toAddSubgroup → Λ'.toAddSubgroup := fun g ↦
    ⟨F.symm g, (hΛ _).2 (by simp)⟩
  have he : Function.Bijective e := by
    refine ⟨fun a b hab ↦ ?_, fun b ↦ ⟨⟨F b, (hΛ _).1 b.2⟩, ?_⟩⟩
    · have := congrArg Subtype.val hab
      exact Subtype.ext (F.symm.injective this)
    · exact Subtype.ext (F.symm_apply_apply _)
  have h_pre : IsAddFundamentalDomain Λ'.toAddSubgroup (F ⁻¹' D) volume :=
    hD.preimage_of_equiv (quasiMeasurePreserving_complexEquiv F) he fun g x ↦ by
      change F ((F.symm (g : ι → ℂ)) + x) = (g : ι → ℂ) + F x
      rw [map_add, F.apply_symm_apply]
  have h_eq : volume D' = volume (F ⁻¹' D) := hD'.measure_eq h_pre
  have h_vol := Measure.addHaar_preimage_continuousLinearEquiv (volume : Measure (ι → ℂ))
    (F.restrictScalars ℝ) D
  have h_det : LinearMap.det (((F.restrictScalars ℝ).symm : (ι → ℂ) ≃L[ℝ] (ι → ℂ)) :
      (ι → ℂ) →ₗ[ℝ] (ι → ℂ)) =
      (Complex.normSq (LinearMap.det (F : (ι → ℂ) →ₗ[ℂ] (ι → ℂ))))⁻¹ := by
    have h1 : (((F.restrictScalars ℝ).symm : (ι → ℂ) ≃L[ℝ] (ι → ℂ)) : (ι → ℂ) →ₗ[ℝ] (ι → ℂ)) =
        ((F.symm : (ι → ℂ) →ₗ[ℂ] (ι → ℂ))).restrictScalars ℝ := rfl
    rw [h1, LinearMap.det_restrictScalars, Algebra.norm_complex_apply]
    have h2 : LinearMap.det (F.symm : (ι → ℂ) →ₗ[ℂ] (ι → ℂ)) *
        LinearMap.det (F : (ι → ℂ) →ₗ[ℂ] (ι → ℂ)) = 1 := by
      rw [← LinearMap.det_comp]
      have : (F.symm : (ι → ℂ) →ₗ[ℂ] (ι → ℂ)) ∘ₗ (F : (ι → ℂ) →ₗ[ℂ] (ι → ℂ)) = LinearMap.id :=
        LinearMap.ext fun x ↦ by simp
      rw [this, LinearMap.det_id]
    have h3 := congrArg Complex.normSq h2
    rw [map_mul, map_one] at h3
    exact eq_inv_of_mul_eq_one_left h3
  have h_pre_eq : (F.restrictScalars ℝ : (ι → ℂ) → (ι → ℂ)) ⁻¹' D = F ⁻¹' D := rfl
  rw [h_pre_eq, h_det] at h_vol
  rw [h_eq, h_vol, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _),
    abs_of_nonneg (inv_nonneg.2 (Complex.normSq_nonneg _))]

end Covolume

variable {K : Type} [Field K] [NumberField K] (A : Over (Spec (of (𝓞 K)))) [AddObj A]
  {ι : Type} [Fintype ι] [DecidableEq ι] {V : A.left.Opens} (z : ι → Γ(A.left, V))

omit [NumberField K] in
/-- **The period matrices of two uniformising families.** If `e' = e ∘ F` for a `ℂ`-linear
automorphism `F`, and `P`, `P'` are inverse to the derivatives at `0` of the chart coordinates
along `e`, `e'`, then `P = F P'`. -/
lemma mulVec_eq_of_isPeriodDatum {σ : K →+* ℂ} {e e' : (ι → ℂ) →+ (Over.mk (complexBase σ) ⟶ A)}
    (F : (ι → ℂ) ≃L[ℂ] (ι → ℂ)) (hF : ∀ v, e (F v) = e' v) {P P' : Matrix ι ι ℂ}
    (hP : P.det ≠ 0)
    (h_der : ∀ (w : ι → ℂ) (i : ι),
      fderiv ℂ (fun v ↦ PointFn.ofSection (z i) (of ℂ) (e v).left) 0 (P.mulVec w) = w i)
    (h_der' : ∀ (w : ι → ℂ) (i : ι),
      fderiv ℂ (fun v ↦ PointFn.ofSection (z i) (of ℂ) (e' v).left) 0 (P'.mulVec w) = w i)
    (w : ι → ℂ) : P.mulVec w = F (P'.mulVec w) := by
  -- the chain rule: `d(z_i ∘ e')_0 = d(z_i ∘ e)_0 ∘ F`
  have h_chain (i : ι) (v : ι → ℂ) :
      fderiv ℂ (fun v ↦ PointFn.ofSection (z i) (of ℂ) (e' v).left) 0 v =
        fderiv ℂ (fun v ↦ PointFn.ofSection (z i) (of ℂ) (e v).left) 0 (F v) := by
    have h_fun : (fun v ↦ PointFn.ofSection (z i) (of ℂ) (e' v).left) =
        (fun v ↦ PointFn.ofSection (z i) (of ℂ) (e v).left) ∘ F := by
      funext v
      simp [hF]
    rw [h_fun, ContinuousLinearEquiv.comp_right_fderiv, map_zero]
    rfl
  -- `F (P' w) = P w₂` for some `w₂`, and `w₂ = w` on applying the derivative
  obtain ⟨w₂, hw₂⟩ : ∃ w₂, P.mulVec w₂ = F (P'.mulVec w) :=
    ⟨P⁻¹.mulVec (F (P'.mulVec w)), by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (Ne.isUnit hP), Matrix.one_mulVec]⟩
  have h_w : w₂ = w := funext fun i ↦ by
    rw [← h_der w₂ i, hw₂, ← h_chain, h_der']
  rw [← hw₂, h_w]

omit [NumberField K] in
/-- **Two period data at one embedding have the same `κ ^ g * |det P|²`.** -/
theorem isPeriodDatum_det_eq {σ : K →+* ℂ} {P P' : Matrix ι ι ℂ} {κ κ' : ℝ} (hP : P.det ≠ 0)
    (h : IsPeriodDatum A z σ P κ) (h' : IsPeriodDatum A z σ P' κ') :
    (κ : ℂ) ^ Fintype.card ι * (star P.det * P.det) =
      (κ' : ℂ) ^ Fintype.card ι * (star P'.det * P'.det) := by
  obtain ⟨e, Λ, D, h_ker, -, h_hol, h_fund, h_κ, h_der, h_disc, h_univ⟩ := h
  obtain ⟨e', Λ', D', h_ker', -, h_hol', h_fund', h_κ', h_der', h_disc', h_univ'⟩ := h'
  obtain ⟨F₀, G₀, hF₀, hG₀, hFG⟩ := exists_equiv_of_isUniformising A h_ker h_disc (h_hol 0)
    (h_hol' 0) (fun γ hγ ↦ h_univ γ hγ) (fun γ hγ ↦ h_univ' γ hγ)
  -- `F₀` is an automorphism
  have hFG' : (F₀ : (ι → ℂ) →ₗ[ℂ] (ι → ℂ)) ∘ₗ (G₀ : (ι → ℂ) →ₗ[ℂ] (ι → ℂ)) = LinearMap.id :=
    LinearMap.ext fun x ↦ congrArg (fun T : (ι → ℂ) →L[ℂ] (ι → ℂ) ↦ T x) hFG
  have hGF' : (G₀ : (ι → ℂ) →ₗ[ℂ] (ι → ℂ)) ∘ₗ (F₀ : (ι → ℂ) →ₗ[ℂ] (ι → ℂ)) = LinearMap.id :=
    (LinearMap.comp_eq_id_comm ℂ (ι → ℂ)).1 hFG'
  let F : (ι → ℂ) ≃L[ℂ] (ι → ℂ) := ContinuousLinearEquiv.equivOfInverse F₀ G₀
    (fun x ↦ congrArg (fun T : (ι → ℂ) →ₗ[ℂ] (ι → ℂ) ↦ T x) hGF')
    (fun x ↦ congrArg (fun T : (ι → ℂ) →ₗ[ℂ] (ι → ℂ) ↦ T x) hFG')
  have hF (v : ι → ℂ) : e (F v) = e' v := hF₀ v
  -- the lattices and the covolumes
  have hΛ (w : ι → ℂ) : w ∈ Λ' ↔ F w ∈ Λ := by
    rw [← h_ker, ← h_ker', hF]
  have : Countable Λ' := TopologicalSpace.separableSpace_iff_countable.1 inferInstance
  have h_vol := volume_eq_of_comap_lattice F hΛ h_fund h_fund'
  -- the determinants
  have h_det : P.det = LinearMap.det (F : (ι → ℂ) →ₗ[ℂ] (ι → ℂ)) * P'.det := by
    have h_lin : Matrix.toLin' P = (F : (ι → ℂ) →ₗ[ℂ] (ι → ℂ)) ∘ₗ Matrix.toLin' P' := by
      refine LinearMap.ext fun w ↦ ?_
      simpa using mulVec_eq_of_isPeriodDatum A z F hF hP h_der h_der' w
    rw [← LinearMap.det_toLin' P, h_lin, LinearMap.det_comp, LinearMap.det_toLin']
  -- conclusion
  have h_sq (x : ℂ) : star x * x = ((Complex.normSq x : ℝ) : ℂ) := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj]
  rw [h_sq, h_sq, ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    ← Complex.ofReal_mul, h_κ, h_κ', h_vol, h_det, map_mul]
  congr 1
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, inv_inv]
  ring

/-- **The Faltings height computed in a chart is unique**: if the Lie lattice of `A` in the
chart `z` has full rank (every frame of it has `#ι` vectors), two Faltings heights of `A`
computed in the chart `z` are equal. -/
theorem IsFaltingsHeight.unique
    (hfull : ∀ {r : ℕ} (v : Fin r → ι → K), IsFrame K (lieLattice A z) v → r = Fintype.card ι)
    {x x' : ℝ} (h : IsFaltingsHeight A z x) (h' : IsFaltingsHeight A z x') : x = x' := by
  obtain ⟨P, hP, κ, hκ, h_per, rfl⟩ := h
  obtain ⟨P', hP', κ', hκ', h_per', rfl⟩ := h'
  simp only [faltingsHeightInChart]
  rw [deg_ofPeriods_eq_of_det hP hP' hκ hκ'
    (fun σ ↦ isPeriodDatum_det_eq A z (hP σ) (h_per σ) (h_per' σ)) (lieLattice A z) hfull]

end New.Arakelov
