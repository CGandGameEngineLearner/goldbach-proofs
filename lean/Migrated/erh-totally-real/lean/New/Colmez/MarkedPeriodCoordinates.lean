import Lib.CM.Colmez.FaltingsHeightUnique

/-! # Changes of uniformising coordinates on one marked integral chart -/

noncomputable section
open CategoryTheory AlgebraicGeometry CommRingCat NumberField MeasureTheory New New.Arakelov
open scoped Classical
namespace ERH.Colmez

variable {K : Type} [Field K] {A : Over (Spec (of (𝓞 K)))} [AddObj A]
  {ι : Type} [Fintype ι] {V : A.left.Opens} {z : ι → Γ(A.left, V)}
  {σ : K →+* ℂ} {P Q : Matrix ι ι ℂ} {κ η : ℝ}

/-- Change uniformising coordinates while keeping the scheme, the integral
chart and the embedding fixed. The real Jacobian changes the period covolume. -/
theorem periodDatum_of_coordinate_change (h : IsPeriodDatum A z σ P κ)
    (F : (ι → ℂ) ≃L[ℂ] (ι → ℂ))
    (hQ : ∀ w, F (Q.mulVec w) = P.mulVec w)
    (hη : η ^ Fintype.card ι =
      Complex.normSq (LinearMap.det (F : (ι → ℂ) →ₗ[ℂ] (ι → ℂ))) * κ ^ Fintype.card ι) :
    IsPeriodDatum A z σ Q η := by
  obtain ⟨e, Λ, D, ker, onto, hol, fund, vol, der, disc, univ⟩ := h
  let Λ' := Λ.comap ((F : (ι → ℂ) →ₗ[ℂ] (ι → ℂ)).restrictScalars ℤ)
  let j (x : Λ.toAddSubgroup) : Λ'.toAddSubgroup := ⟨F.symm x, by simp [Λ']⟩
  have hj : Function.Bijective j := by
    refine ⟨fun a b hab ↦ Subtype.ext (F.symm.injective (congrArg Subtype.val hab)), fun b ↦ ?_⟩
    exact ⟨⟨F b, b.2⟩, Subtype.ext (F.symm_apply_apply _)⟩
  have fund' : IsAddFundamentalDomain Λ'.toAddSubgroup (F ⁻¹' D) volume :=
    fund.preimage_of_equiv (quasiMeasurePreserving_complexEquiv F) hj fun x v ↦ by
      change F (F.symm (x : ι → ℂ) + v) = (x : ι → ℂ) + F v
      rw [map_add, F.apply_symm_apply]
  have inj : Function.Injective (fun x : Λ' ↦ (⟨F x, x.2⟩ : Λ)) :=
    fun _ _ eq ↦ Subtype.ext (F.injective (congrArg Subtype.val eq))
  let : DiscreteTopology Λ' := DiscreteTopology.of_continuous_injective
    ((F.continuous.comp continuous_subtype_val).subtype_mk (fun x : Λ' ↦ x.2)) inj
  have : Countable Λ' := TopologicalSpace.separableSpace_iff_countable.1 inferInstance
  refine ⟨e.comp (F : (ι → ℂ) →+ (ι → ℂ)), Λ', F ⁻¹' D,
    fun w ↦ ker (F w), onto.comp F.surjective,
    fun w ↦ HolomorphicAt.comp (g := F) (hol (F w)) (F.analyticAt w), fund', ?_, ?_,
    inferInstance, fun γ hγ ↦ ?_⟩
  · rw [hη, vol, volume_eq_of_comap_lattice F (Λ' := Λ') (fun _ ↦ Iff.rfl) fund fund']
    simp only [div_mul_eq_div_div, div_inv_eq_mul]
    ring
  · intro w i
    change fderiv ℂ ((fun v ↦ PointFn.ofSection (z i) (of ℂ) (e v).left) ∘ F) 0 (Q.mulVec w) = w i
    rw [ContinuousLinearEquiv.comp_right_fderiv, map_zero, ContinuousLinearMap.comp_apply]
    exact (congrArg _ (hQ w)).trans (der w i)
  · obtain ⟨G,hG⟩ := univ γ hγ
    exact ⟨F.symm.toContinuousLinearMap.comp G, fun v ↦ by simpa using hG v⟩

/-- Positive or complex rescalings with product one preserve diagonal period
data, including their scalar. The entries change separately at each mark. -/
theorem diagonal_periodDatum_mul [DecidableEq ι] (t b : ι → ℂ) (hb : ∏ i, b i = 1)
    (h : IsPeriodDatum A z σ (Matrix.diagonal t) κ) :
    IsPeriodDatum A z σ (Matrix.diagonal (fun i ↦ b i * t i)) κ := by
  have hn : ∀ i, b i ≠ 0 := fun i ↦ Finset.prod_ne_zero_iff.1 (hb ▸ one_ne_zero) i (Finset.mem_univ i)
  let D := Matrix.diagonal (fun i ↦ (b i)⁻¹)
  have hD : D.det = 1 := by simp [D, Matrix.det_diagonal, Finset.prod_inv_distrib, hb]
  have unit : IsUnit D := (Matrix.isUnit_iff_isUnit_det _).2 (hD ▸ isUnit_one)
  let F := (LinearEquiv.ofBijective (Matrix.toLin' D)
    ⟨Matrix.mulVec_injective_iff_isUnit.2 unit, Matrix.mulVec_surjective_iff_isUnit.2 unit⟩).toContinuousLinearEquiv
  apply periodDatum_of_coordinate_change h F
  · intro w
    change D.mulVec _ = _
    ext i
    simp [D, Matrix.mulVec_diagonal, hn i, ← mul_assoc]
  · change κ ^ _ = Complex.normSq (LinearMap.det (Matrix.toLin' D)) * κ ^ _
    simp [LinearMap.det_toLin', hD]

end ERH.Colmez
