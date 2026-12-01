import New.Spanning.Unfolding.SeriesPeriod

/-! # The selected Poincaré map after a finite change of frame -/

noncomputable section

open MeasureTheory MeasureTheory.Measure Matrix
open ERH.MovedPeriod

namespace New.Grading

/-- Transport of a Bessel integral between finite-volume rational quotients. Testing the
quotient-measure comparison on the constant function determines its scalar. -/
theorem integral_comp_eq_covolume_ratio_smul
    {E ι X : Type} [Field E] [CMType E] [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X]
    {ε : ι → ℤˣ} {N : E} {s : ℕ} {V V' : Space E ι ε}
    (Y : Grading V N X s) (Y' : Grading V' N X s)
    (π : Y.besselGroup →* Y'.besselGroup) (hπ : Continuous π) (hs : Function.Surjective π)
    (hr : Y.ratBessel.subgroupOf Y.besselGroup ≤ (Y'.ratBessel.subgroupOf Y'.besselGroup).comap π)
    (F : Y'.besselGroup → ℂ) (hF : Measurable F) (hinv : (Y'.ratBessel.subgroupOf Y'.besselGroup).FixesLeft F) :
    ∫ r, F (π r) ∂Y.besselMeasure =
      (Y.besselMeasure.real Set.univ / Y'.besselMeasure.real Set.univ) • ∫ r, F r ∂Y'.besselMeasure := by
  obtain ⟨c, hq⟩ := exists_integral_comp_quotMeasure_eq_smul (V := ℂ)
    (Γ := Y'.ratBessel.subgroupOf Y'.besselGroup)
    (Y.ratBessel.subgroupOf Y.besselGroup) haar haar hπ hs hr
  have hvol := hq (fun _ ↦ (1 : ℂ)) measurable_const (fun _ _ _ ↦ rfl)
  have hv : Y.besselMeasure.real Set.univ = c * Y'.besselMeasure.real Set.univ := by
    simpa [besselMeasure, integral_const, Complex.real_smul, ← Complex.ofReal_mul] using congrArg Complex.re hvol
  rw [(div_eq_iff measureReal_univ_ne_zero).mpr hv]
  exact hq F hF hinv

/-- Transport the grading to a space with the same Gram matrix, dividing the generic
constant by the real string parameter. -/
def rescaleTo {E ι X : Type} [Field E] [CMType E] [Fintype ι] [DecidableEq ι]
    [Fintype X] [DecidableEq X] {ε : ι → ℤˣ} {N : E} {s : ℕ}
    {V : Space E ι ε} (Y : Grading V N X s) (V' : Space E ι ε) (hJ : V'.J = V.J)
    (lam : Eˣ) (hstar : star lam.val = lam.val) : Grading V' N X s where
  indexEquiv := Y.indexEquiv
  gram_eq := hJ.trans Y.gram_eq
  N_ne_zero_and_star_eq := Y.N_ne_zero_and_star_eq
  genericConst := ⟨(Y.genericConst : E) / lam.val, div_ne_zero Y.genericConst.2.1 lam.ne_zero,
    by rw [star_div₀, Y.genericConst.2.2, hstar]⟩

end New.Grading

namespace New.Filling.Fits

variable {E : Type} [Field E] [CMType E] [LocallyUnramifiedCM E]
  {𝔰 : Shape} {ε : 𝔰.BesselIndex → ℤˣ} [DiscreteSeries.UnitarySignFrame 𝔰 ε]
  {S : Filling E 𝔰} {V V' : Space E 𝔰.BesselIndex ε}
  {l : NumberField.InfinitePlace E → HCParam ε}
  {kw : NumberField.InfinitePlace E → ℕ → ℕ}
  {Y : Grading V S.N 𝔰.κ (2 * 𝔰.ϱ + 1)} {Y' : Grading V' S.N 𝔰.κ (2 * 𝔰.ϱ + 1)}
  {η : Gf E 𝔰.κ}

omit [LocallyUnramifiedCM E] in
/-- Every integral change of frame normalizes the principal congruence subgroup
at the chosen places. Its reduction is allowed to be noncentral. -/
theorem stdLevel_mem_principalNormalizer (k : stdLevel E 𝔰.BesselIndex) :
    k.val ∈ Subgroup.normalizer (S.stdPrincipalLevel : Set _) := by
  exact Subgroup.mem_normalizer_iff.mpr fun u ↦
    (mem_levelOf_bot_conj_iff (fun w : Σ i : Fin 2, S.chosenPlaces i ↦ (w.2 : FinPlace E)) k u).symm

omit [LocallyUnramifiedCM E] in
private theorem realHomeomorph_eq_of_frame (h : S.Fits V l kw Y η) (h' : S.Fits V' l kw Y' η)
    (hx : ∀ v, GeneralLinearGroup.map (evalInf v) V'.x = GeneralLinearGroup.map (evalInf v) V.x)
    (u : GInf E ε) : h'.realHomeomorph u = h.realHomeomorph u := by
  ext v : 2
  simp [realHomeomorph, hx]

omit [LocallyUnramifiedCM E] in
private theorem finiteEquiv_eq_of_frame (h : S.Fits V l kw Y η) (h' : S.Fits V' l kw Y' η)
    (k : Gf E 𝔰.BesselIndex) (hx : V'.xFin = V.xFin * k.val) (u : Gf E 𝔰.BesselIndex) :
    h'.finiteEquiv u = h.finiteEquiv (k * u * k⁻¹) := by
  simp only [finiteEquiv, MulEquiv.trans_apply]
  apply congrArg (MulAut.conj (S.inclHFin η)⁻¹)
  apply congrArg S.toLatticeBasis
  apply Subtype.ext
  simp [U.conj, hx, mul_assoc]

omit [LocallyUnramifiedCM E] in
/-- Two fits for a fixed finite basis and the same central element can differ on the
right only by a residue commuting with every integral reduction. -/
theorem commute_reduceFamily_of_two_fits (h : S.Fits V l kw Y η) (h' : S.Fits V' l kw Y' η)
    (k : stdLevel E 𝔰.BesselIndex) (hx : V'.xFin = V.xFin * k.val.val)
    (a : stdLevel E 𝔰.BesselIndex) :
    let red := stdLevel.reduceFamily (fun w : Σ i : Fin 2, S.chosenPlaces i ↦ (w.2 : FinPlace E))
    Commute (red k) (red a) := by
  intro red
  let s : S.ResidueGL := fun i w ↦ red a ⟨i, w⟩
  have ha := (h'.reduction_finiteEquiv_iff a.val s).2 ⟨a.property, rfl⟩
  rw [finiteEquiv_eq_of_frame h h' k.val hx] at ha
  obtain ⟨_, he⟩ := (h.reduction_finiteEquiv_iff _ s).1 ha
  have he' : red (k * a * k⁻¹) = red a := he
  rw [map_mul, map_mul, map_inv] at he'
  change red k * red a = red a * red k
  exact (by simpa [mul_assoc] using congrArg (· * red k) he')

omit [LocallyUnramifiedCM E] in
/-- For two fits of the same filling, real frame agreement and finite frame multiplication
identify the two series term by term in rational coordinates. -/
theorem poincareSeries_conj (h : S.Fits V l kw Y η) (h' : S.Fits V' l kw Y' η)
    (k : Gf E 𝔰.BesselIndex)
    (hreal : ∀ v, GeneralLinearGroup.map (evalInf v) V'.x =
      GeneralLinearGroup.map (evalInf v) V.x)
    (hfin : V'.xFin = V.xFin * k.val)
    (z : EuclideanSpace ℂ (S.Classes × S.BesselCoord)) (g : New.G E ε) :
    h.poincareSeries z ((1, k) * g * (1, k)⁻¹) = h'.poincareSeries z g := by
  unfold poincareSeries
  refine Finset.sum_congr rfl fun a _ ↦ congrArg (z a * ·) ?_
  rw [← h.ratEquiv.tsum_eq, ← h'.ratEquiv.tsum_eq]
  refine tsum_congr fun γ ↦ ?_
  change h.cutBessel a ((h.ratEquiv γ).val * ((1, k) * g * (1, k)⁻¹)) =
    h'.cutBessel a ((h'.ratEquiv γ).val * g)
  rw [h.cutBessel_ratEquiv_mul a _ γ, h'.cutBessel_ratEquiv_mul a _ γ]
  simp only [Prod.fst_mul, Prod.snd_mul, Prod.fst_inv,
    Prod.snd_inv, inv_one, one_mul, mul_one]
  rw [realHomeomorph_eq_of_frame h h' hreal, finiteEquiv_eq_of_frame h h' k hfin]

/-- On a generic admissible filling, conjugation pullback carries the normalized physical
series to the normalized fitted series on the same source chart, with scalar one. -/
theorem normalizedPoincareMap_conj_pullback [S.IsAdmissible]
    (h : S.Fits V l kw Y η) (h' : S.Fits V' l kw Y' η)
    (k : stdLevel E 𝔰.BesselIndex) (hΓ : V'.Γ = (V.move (1, k.val)).Γ)
    (hreal : ∀ v, GeneralLinearGroup.map (evalInf v) V'.x =
      GeneralLinearGroup.map (evalInf v) V.x)
    (hfin : V'.xFin = V.xFin * k.val.val)
    {U : Type*} [AddCommGroup U] [Module ℂ U]
    (C : U →ₗ[ℂ] EuclideanSpace ℂ (S.Classes × S.BesselCoord)) :
    let J : levelSpace (V.formRep (typeKernel l ε)) S.stdPrincipalLevel ≃ₗᵢ[ℂ]
        levelSpace (V'.formRep (typeKernel l ε)) S.stdPrincipalLevel :=
      conjPullbackPrincipalEquiv V V' (typeKernel l ε)
      (fun w : Σ i : Fin 2, S.chosenPlaces i ↦ (w.2 : FinPlace E)) k hΓ
    let scale : ℂ := ((Real.sqrt (volume.real S.stdPrincipalLevel.carrier *
      S.unipotentCovolume))⁻¹ : ℝ)
    J.toLinearEquiv.toLinearMap ∘ₗ (scale • (h.poincareMap ∘ₗ C)) =
      (scale • h'.poincareMap) ∘ₗ C := by
  intro J scale
  apply LinearMap.ext
  intro φ
  change J (scale • h.poincareMap (C φ)) = scale • h'.poincareMap (C φ)
  rw [map_smul]
  refine congrArg (fun z : levelSpace (V'.formRep (typeKernel l ε)) S.stdPrincipalLevel ↦ scale • z) ?_
  apply Subtype.ext
  apply Subtype.ext
  funext g
  change (conjPullbackFormEquiv V V' (typeKernel l ε) k.val hΓ
    (h.poincareMap (C φ)).val) g = (h'.poincareMap (C φ)).val g
  rw [conjPullbackFormEquiv_apply, coe_poincareMap, coe_poincareMap]
  exact h.poincareSeries_conj h' k.val hreal hfin (C φ) g

open scoped Classical in
/-- The class indicator in physical coordinates. Its centre is conjugated into the
physical frame, while the real cutoff and the chosen full Bessel vector keep their chart. -/
def markedCutBessel (h : S.Fits V' l kw Y' η) (k : stdLevel E 𝔰.BesselIndex)
    (a : S.Classes × S.BesselCoord) (g : New.G E ε) : ℂ :=
  if k.val * h.finiteEquiv.symm ((S.classRep a.1)⁻¹ * S.inclHFin η) * k.val⁻¹ * g.2 ∈
      S.stdPrincipalLevel then
    (S.classCutoff a.1 (h.realHomeomorph g.1)).toReal • S.besselFn .full (h.realHomeomorph g.1) a.2
  else 0

/-- The series takes its rational indices from the physical space. -/
def markedPoincareSeries (V : Space E 𝔰.BesselIndex ε) (h : S.Fits V' l kw Y' η)
    (k : stdLevel E 𝔰.BesselIndex) (z : EuclideanSpace ℂ (S.Classes × S.BesselCoord))
    (g : New.G E ε) : ℂ :=
  ∑ a : S.Classes × S.BesselCoord, z a * ∑' γ : V.Γ, h.markedCutBessel k a (γ.val * g)

omit [LocallyUnramifiedCM E] in
/-- Conjugation identifies the marked coset sum with the fitted sum even when only the
generic frame fits. Normalization of the principal level is used on every class indicator. -/
theorem markedPoincareSeries_eq (h : S.Fits V' l kw Y' η) (k : stdLevel E 𝔰.BesselIndex)
    (hΓ : V'.Γ = (V.move (1, k.val)).Γ)
    (z : EuclideanSpace ℂ (S.Classes × S.BesselCoord)) (g : New.G E ε) :
    markedPoincareSeries V h k z g = h.poincareSeries z (((1, k.val) : New.G E ε)⁻¹ * g * (1, k.val)) := by
  let K : New.G E ε := (1, k.val)
  have hmem (u : New.G E ε) : u ∈ V'.Γ ↔ K * u * K⁻¹ ∈ V.Γ := by
    rw [hΓ]
    exact V.mem_move_Gamma K
  let e : V'.Γ ≃ V.Γ :=
    { toFun := fun u ↦ ⟨K * u.val * K⁻¹, (hmem u.val).mp u.property⟩
      invFun := fun u ↦ ⟨K⁻¹ * u.val * K, (hmem _).mpr (by simp [mul_assoc, u.property])⟩
      left_inv := fun u ↦ Subtype.ext (by dsimp; group)
      right_inv := fun u ↦ Subtype.ext (by dsimp; group) }
  have hn := Subgroup.mem_normalizer_iff.mp (stdLevel_mem_principalNormalizer (S := S) k)
  have hseed (a : S.Classes × S.BesselCoord) (u : New.G E ε) :
      h.markedCutBessel k a u = h.cutBessel a (K⁻¹ * u * K) := by
    have hi (c : Gf E 𝔰.BesselIndex) :
        (k.val * c * k.val⁻¹ * u.2 ∈ S.stdPrincipalLevel) ↔
          c * (k.val⁻¹ * u.2 * k.val) ∈ S.stdPrincipalLevel := by
      simpa [mul_assoc] using (hn (c * (k.val⁻¹ * u.2 * k.val))).symm
    simp only [markedCutBessel, cutBessel, K, Prod.fst_mul, Prod.snd_mul, Prod.fst_inv,
      Prod.snd_inv, inv_one, one_mul, mul_one]
    rw [propext (hi _)]
  unfold markedPoincareSeries poincareSeries
  refine Finset.sum_congr rfl fun a _ ↦ congrArg (z a * ·) ?_
  rw [← e.tsum_eq]
  refine tsum_congr fun γ ↦ ?_
  rw [hseed]
  change h.cutBessel a (K⁻¹ * (K * γ.val * K⁻¹ * g) * K) =
    h.cutBessel a (γ.val * (K⁻¹ * g * K))
  rw [show K⁻¹ * (K * γ.val * K⁻¹ * g) * K = γ.val * (K⁻¹ * g * K) by group]

/-- The principal form whose values are the marked series on the physical rational quotient. -/
def markedPoincareMap [S.IsAdmissible] (h : S.Fits V' l kw Y' η)
    (k : stdLevel E 𝔰.BesselIndex) (hΓ : V'.Γ = (V.move (1, k.val)).Γ) :
    EuclideanSpace ℂ (S.Classes × S.BesselCoord) →ₗ[ℂ]
      levelSpace (V.formRep (typeKernel l ε)) S.stdPrincipalLevel :=
  (conjPullbackPrincipalEquiv V V' (typeKernel l ε)
    (fun w : Σ i : Fin 2, S.chosenPlaces i ↦ (w.2 : FinPlace E)) k hΓ).symm.toLinearEquiv.toLinearMap ∘ₗ
    h.poincareMap

theorem coe_markedPoincareMap [S.IsAdmissible] (h : S.Fits V' l kw Y' η)
    (k : stdLevel E 𝔰.BesselIndex) (hΓ : V'.Γ = (V.move (1, k.val)).Γ)
    (z : EuclideanSpace ℂ (S.Classes × S.BesselCoord)) (g : New.G E ε) :
    (h.markedPoincareMap k hΓ z).val g = markedPoincareSeries V h k z g := by
  change ((conjPullbackFormEquiv V V' (typeKernel l ε) k.val hΓ).symm (h.poincareMap z).val) g = _
  rw [conjPullbackFormEquiv_symm_apply, coe_poincareMap, markedPoincareSeries_eq h k hΓ]

/-- On the marked class series, the normalized operators agree with scalar one on any source chart. -/
theorem normalizedMarkedPoincareMap_conj [S.IsAdmissible] (h : S.Fits V' l kw Y' η)
    (k : stdLevel E 𝔰.BesselIndex) (hΓ : V'.Γ = (V.move (1, k.val)).Γ)
    {U : Type*} [AddCommGroup U] [Module ℂ U]
    (C : U →ₗ[ℂ] EuclideanSpace ℂ (S.Classes × S.BesselCoord)) :
    let J : levelSpace (V.formRep (typeKernel l ε)) S.stdPrincipalLevel ≃ₗᵢ[ℂ]
        levelSpace (V'.formRep (typeKernel l ε)) S.stdPrincipalLevel :=
      conjPullbackPrincipalEquiv V V' (typeKernel l ε)
        (fun w : Σ i : Fin 2, S.chosenPlaces i ↦ (w.2 : FinPlace E)) k hΓ
    let scale : ℂ := ((Real.sqrt (volume.real S.stdPrincipalLevel.carrier * S.unipotentCovolume))⁻¹ : ℝ)
    J.toLinearEquiv.toLinearMap ∘ₗ ((scale • h.markedPoincareMap k hΓ) ∘ₗ C) =
      (scale • h.poincareMap) ∘ₗ C := by
  intro J scale
  refine LinearMap.ext fun φ ↦ ?_
  change J (scale • J.symm (h.poincareMap (C φ))) = scale • h.poincareMap (C φ)
  rw [map_smul, J.apply_symm_apply]

omit [LocallyUnramifiedCM E] [DiscreteSeries.UnitarySignFrame 𝔰 ε] in
/-- Reversing an integral frame change reverses its conjugation of the rational groups. -/
theorem reverse_frame_Gamma (k : stdLevel E 𝔰.BesselIndex)
    (hΓ : V'.Γ = (V.move (1, k.val)).Γ) :
    V.Γ = (V'.move (1, (k⁻¹).val)).Γ := by
  apply SetLike.ext
  intro g
  rw [Space.mem_move_Gamma, hΓ, Space.mem_move_Gamma]
  let K : New.G E ε := (1, k.val)
  change g ∈ V.Γ ↔ K * (K⁻¹ * g * (K⁻¹)⁻¹) * K⁻¹ ∈ V.Γ
  simp [mul_assoc]

/-- The sum over the primed rational group with the inverse-conjugated class centres
evaluates the forward pullback of the fitted map, at every point of the primed group. -/
theorem poincareMap_conj_eq_marked [S.IsAdmissible] (h : S.Fits V l kw Y η)
    (k : stdLevel E 𝔰.BesselIndex) (hΓ : V'.Γ = (V.move (1, k.val)).Γ) :
    let J := conjPullbackPrincipalEquiv V V' (typeKernel l ε)
      (fun w : Σ i : Fin 2, S.chosenPlaces i ↦ (w.2 : FinPlace E)) k hΓ
    J.toLinearEquiv.toLinearMap ∘ₗ h.poincareMap =
      h.markedPoincareMap k⁻¹ (reverse_frame_Gamma k hΓ) := by
  intro J
  refine LinearMap.ext fun z ↦ Subtype.ext (Subtype.ext (funext fun g ↦ ?_))
  change (conjPullbackFormEquiv V V' (typeKernel l ε) k.val hΓ (h.poincareMap z).val) g =
    (h.markedPoincareMap k⁻¹ (reverse_frame_Gamma k hΓ) z).val g
  rw [conjPullbackFormEquiv_apply, coe_poincareMap, coe_markedPoincareMap,
    markedPoincareSeries_eq h k⁻¹ (reverse_frame_Gamma k hΓ)]

/-- The common class chart evaluates the inverse central translate of the original source. -/
def inverseCentralTranslate (h : S.Fits V l kw Y η) :
    Module.End ℂ (levelSpace (algFormRep kw 0) S.sourceLevel) :=
  (algFormRep kw 0 η⁻¹).restrict fun _ hφ ↦
    map_mem_levelSpace_of_commute hφ fun a ↦ ((h.central a.val).symm.inv_right).map (algFormRep kw 0)

/-- On any admissible fitted row, construct the weak representative in the original finite
coordinates. Integration uses the fitted rational Bessel quotient; conjugation gives the
original embedded argument in the test. Only the generic frame needs a fit. -/
theorem exists_markedWeakPeriod_conj_pullback [S.IsAdmissible] [WeilData E]
    (h : S.Fits V' l kw Y' η)
    [FiniteDimensional ℂ (levelSpace (V'.formRep (typeKernel l ε)) S.stdPrincipalLevel.toSubgroup)]
    (hc : WeilData.j * Y'.genericConst = -(S.M * S.deltaE : E)⁻¹)
    (k : stdLevel E 𝔰.BesselIndex) (hΓ : V'.Γ = (V.move (1, k.val)).Γ) :
    let X := levelSpace (V.formRep (typeKernel l ε)) S.stdPrincipalLevel.toSubgroup
    let X' := levelSpace (V'.formRep (typeKernel l ε)) S.stdPrincipalLevel.toSubgroup
    let J : X ≃ₗᵢ[ℂ] X' := conjPullbackPrincipalEquiv V V' (typeKernel l ε)
      (fun w : Σ i : Fin 2, S.chosenPlaces i ↦ (w.2 : FinPlace E)) k hΓ
    let C := h.sourceFormCoords.toLinearMap ∘ₗ h.inverseCentralTranslate
    let scale : ℂ := ((Real.sqrt (volume.real S.stdPrincipalLevel.carrier *
      S.unipotentCovolume))⁻¹ : ℝ)
    let P := (scale • h.markedPoincareMap k hΓ) ∘ₗ C
    ∃ (g₀ : GInf E ε) (t : (WeylIndex 𝔰.κ kw → ℂ) →ₗ[ℂ] ℂ),
      (∀ φ (y : X), inner ℂ y (P φ) =
        ∫ r : Y'.besselGroup, Y'.sourceFn t φ.val r *
          star (y.val ((((1, k.val) : New.G E ε) * r.val * (1, k.val)⁻¹) * (g₀, 1)))
          ∂Y'.besselMeasure) ∧
      J.toLinearEquiv.toLinearMap ∘ₗ P = (scale • h.poincareMap) ∘ₗ C := by
  intro X X' J C scale P
  obtain ⟨g₀, t₀, w₀, _, hperiod⟩ := h.exists_normalized_poincareMap_eq_rieszMap hc
  let v := volume.real S.stdPrincipalLevel.carrier
  let d := S.defectNorm ^ (-(S.frameScaleDefectExp : ℝ))
  let coeff : ℝ := d ^ (-(1 / 2 : ℝ)) * (v / (w₀ * Real.sqrt (v * (S.unipotentCovolume * d))))
  let t := (coeff : ℂ) • t₀
  have hid := h.normalizedMarkedPoincareMap_conj k hΓ C
  refine ⟨g₀, t, ?_, hid⟩
  intro φ y
  have back : algFormRep kw 0 η (h.inverseCentralTranslate φ).val = φ.val :=
    (algFormRep kw 0).self_inv_apply _ _
  have hv := hperiod (h.inverseCentralTranslate φ) (J y)
  rw [back, ← Complex.coe_smul] at hv
  rw [← J.inner_map_map y (P φ)]
  have hP : J (P φ) = scale • h.poincareMap (C φ) := LinearMap.congr_fun hid φ
  rw [hP]
  refine hv.trans (integral_congr_ae (Filter.Eventually.of_forall fun r ↦ ?_))
  refine congrArg (fun a : ℂ ↦ Y'.sourceFn t φ.val r * star a) ?_
  change (conjPullbackFormEquiv V V' (typeKernel l ε) k.val hΓ y.val)
    (r.val * (g₀, 1)) = _
  rw [conjPullbackFormEquiv_apply]
  apply congrArg (y.val : New.G E ε → ℂ)
  apply Prod.ext <;> simp [Prod.mk_mul_mk, Prod.inv_mk, mul_assoc]

/-- Compare the marked series with the weak period of an independently given physical
grading. A surjection of embedded Bessel groups that respects the Levi and character
suffices. Each quotient uses its own Haar and its own cutoff. -/
theorem exists_physicalPeriod_of_besselComparison [S.IsAdmissible] [WeilData E]
    (h : S.Fits V' l kw Y' η)
    [FiniteDimensional ℂ (levelSpace (V'.formRep (typeKernel l ε)) S.stdPrincipalLevel)]
    (hc : WeilData.j * Y'.genericConst = -(S.M * S.deltaE : E)⁻¹)
    (k : stdLevel E 𝔰.BesselIndex) (hΓ : V'.Γ = (V.move (1, k.val)).Γ)
    (π : Y'.besselGroup →* Y.besselGroup) (hπ : Continuous π) (hsurj : Function.Surjective π)
    (hemb : ∀ r, (π r).val = ((1, k.val) : New.G E ε) * r.val * (1, k.val)⁻¹)
    (hLevi : ∀ r, Y.leviPart (π r) = Y'.leviPart r)
    (hχ : ∀ r, Y.unipotentChar ((π r).val * (Y.inclX (Y.leviPart (π r)))⁻¹) =
      Y'.unipotentChar (r.val * (Y'.inclX (Y'.leviPart r))⁻¹)) :
    let X := levelSpace (V.formRep (typeKernel l ε)) S.stdPrincipalLevel
    let C := h.sourceFormCoords.toLinearMap ∘ₗ h.inverseCentralTranslate
    let scale : ℂ := ((Real.sqrt (volume.real S.stdPrincipalLevel.carrier * S.unipotentCovolume))⁻¹ : ℝ)
    let PB := (scale • h.markedPoincareMap k hΓ) ∘ₗ C
    ∃ (g : GInf E ε) (t : (WeylIndex 𝔰.κ kw → ℂ) →ₗ[ℂ] ℂ),
      ∀ φ (y : X), inner ℂ y (PB φ) = ∫ r : Y.besselGroup, Y.sourceFn t φ.val r *
        star (y.val (r.val * (g, 1))) ∂Y.besselMeasure := by
  intro X C scale PB
  obtain ⟨g, t, hperiod, _⟩ := h.exists_markedWeakPeriod_conj_pullback hc k hΓ
  have hrat : Y'.ratBessel.subgroupOf Y'.besselGroup ≤ (Y.ratBessel.subgroupOf Y.besselGroup).comap π := by
    intro r hr
    refine ⟨?_, (π r).property⟩
    change (π r).val ∈ V.Γ
    rw [hemb]
    apply (V.mem_move_Gamma (1, k.val)).mp
    rw [← hΓ]
    exact hr.1
  let c := Y'.besselMeasure.real Set.univ / Y.besselMeasure.real Set.univ
  refine ⟨g, (c : ℂ) • t, fun φ y ↦ ?_⟩
  let F (r : Y.besselGroup) := Y.sourceFn t φ.val r * star (y.val (r.val * (g, 1)))
  have hw := Y.isEquivariant_sourceFn (odd_two_mul_add_one 𝔰.ϱ) t φ.val
  have hy := y.val.property.toIsAutomorphic.conj
  have hcont : Continuous F := hw.continuous.mul (hy.continuous.comp (by fun_prop))
  have hinv : (Y.ratBessel.subgroupOf Y.besselGroup).FixesLeft F := by
    intro γ hγ r
    have hr : γ.val ∈ V.Γ := hγ.1
    unfold F
    rw [hw.rat_mul γ hr, Subgroup.coe_mul, mul_assoc]
    exact congrArg (Y.sourceFn t φ.val r * ·) (hy.rat_mul γ.val hr _)
  calc inner ℂ y (PB φ)
      = ∫ r : Y'.besselGroup, F (π r) ∂Y'.besselMeasure := by
        refine (hperiod φ y).trans (integral_congr_ae (Filter.Eventually.of_forall fun r ↦ ?_))
        have hW : Y.sourceFn t φ.val (π r) = Y'.sourceFn t φ.val r :=
          congrArg₂ (· * ·) (hχ r) (congrArg (algFormCoeff 1 t φ.val) (hLevi r))
        exact (congrArg₂ (· * ·) hW
          (congrArg (fun u : New.G E ε ↦ star (y.val (u * (g, 1)))) (hemb r))).symm
    _ = c • ∫ r : Y.besselGroup, F r ∂Y.besselMeasure :=
      Y'.integral_comp_eq_covolume_ratio_smul Y π hπ hsurj hrat F hcont.measurable hinv
    _ = _ := by
        simp only [F, Grading.sourceFn_smul_left, mul_assoc, integral_const_mul]
        rfl

omit [LocallyUnramifiedCM E] in
private theorem stringDiag_eq_grade_diagonal (h : S.Fits V' l kw Y' η) (lam : Eˣ) :
    Filling.stringDiag 𝔰 lam = diagGL (fun i ↦ lam ^ (Y'.gradeOf i / 2)) := by
  apply congrArg diagGL
  funext i
  rw [h.gradeOf_eq_two_mul_sub_level]
  simp only [Int.mul_ediv_cancel_left _ (by decide : (2 : ℤ) ≠ 0)]
  rcases i with a | a | a
  · have ha : a.val ≤ 𝔰.ϱ := a.isLt.le
    simp only [BesselIndex.level, Sum.elim_inl]
    rw [← Int.ofNat_sub ha, zpow_natCast]
  · simp [BesselIndex.level]
  · have ha : a.val ≤ 𝔰.ϱ := a.isLt.le
    have hd : (𝔰.ϱ : ℤ) - ((2 * 𝔰.ϱ - a.val : ℕ) : ℤ) = -((𝔰.ϱ - a.val : ℕ) : ℤ) := by omega
    simp only [BesselIndex.level, Sum.elim_inr, hd, _root_.zpow_neg, zpow_natCast]

omit [LocallyUnramifiedCM E] [DiscreteSeries.UnitarySignFrame 𝔰 ε] in
/-- In the odd string the shift is linear in the generic character constant, including
the entry meeting the middle vector. -/
private theorem shift_eq_smul_of_index {Y : Grading V S.N 𝔰.κ (2 * 𝔰.ϱ + 1)}
    {Z : Grading V' S.N 𝔰.κ (2 * 𝔰.ϱ + 1)} (hi : Y.indexEquiv = Z.indexEquiv)
    (lam : Eˣ) (hc : (Y.genericConst : E) = lam.val * (Z.genericConst : E)) :
    Y.shift = toAdele lam.val • Z.shift := by
  apply Matrix.ext
  intro i j
  simp only [Grading.shift, hi, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, gradedBlocks,
    Matrix.submatrix_apply]
  generalize Z.indexEquiv.symm i = a
  generalize Z.indexEquiv.symm j = b
  rcases a with a | a <;> rcases b with b | b <;> simp [hc, mul_assoc,
    show ∀ z : ℕ, 2 * z ≠ 2 * 𝔰.ϱ + 1 by omega]
  split_ifs <;> simp

omit [LocallyUnramifiedCM E] in
/-- The rational string isometry fixes the definite block and intertwines the complete
Bessel groups and their characters, including after the independent finite correction. -/
theorem exists_besselComparison_of_stringFrame [WeilData E]
    (h : S.Fits V' l kw Y' η) (hi : Y.indexEquiv = Y'.indexEquiv)
    (lam : Eˣ) (hc : (Y.genericConst : E) = lam.val * (Y'.genericConst : E))
    (k : stdLevel E 𝔰.BesselIndex)
    (hx : V'.x = (Filling.stringDiag 𝔰 lam).map toAdele * V.x *
      (G.toUnitary ((1, k.val) : New.G E ε)).val) :
    V'.Γ = (V.move (1, k.val)).Γ ∧
    ∃ π : Y'.besselGroup →* Y.besselGroup, Continuous π ∧ Function.Surjective π ∧
      (∀ r, (π r).val = ((1, k.val) : New.G E ε) * r.val * (1, k.val)⁻¹) ∧
      (∀ r, Y.leviPart (π r) = Y'.leviPart r) ∧
      (∀ r, Y.unipotentChar ((π r).val * (Y.inclX (Y.leviPart (π r)))⁻¹) =
        Y'.unipotentChar (r.val * (Y'.inclX (Y'.leviPart r))⁻¹)) := by
  have hJ : V'.J = V.J := by rw [Y'.gram_eq, Y.gram_eq, hi]
  have hstar : star lam.val = lam.val := by
    apply mul_right_cancel₀ Y'.genericConst.2.1
    calc
      _ = (Y.genericConst : E) := by
        simpa only [star_mul, Y.genericConst.2.2, Y'.genericConst.2.2,
          mul_comm (Y'.genericConst : E)] using (congrArg star hc).symm
      _ = _ := hc
  let q : U V.J := ⟨Filling.stringDiag 𝔰 lam, by
    rw [← hJ, h.J_eq_ratGram]
    exact S.stringDiag_mem_G lam hstar⟩
  refine ⟨Γ_eq_Γ_move_of_ratLeft_right V V' q k.val hJ hx, ?_⟩
  let K : New.G E ε := (1, k.val)
  let c := MulAut.conj K
  let L : (𝔸 E)ˣ := Units.map toAdele.toMonoidHom lam
  let w (i : 𝔰.BesselIndex) := L ^ (Y'.gradeOf i / 2)
  have hd : (Filling.stringDiag 𝔰 lam).map toAdele = diagGL w := by
    rw [stringDiag_eq_grade_diagonal h lam]
    have hw (i : 𝔰.BesselIndex) :
        Units.map toAdele.toMonoidHom (lam ^ (Y'.gradeOf i / 2)) = w i :=
      map_zpow _ _ _
    let d (i : 𝔰.BesselIndex) := Units.map toAdele.toMonoidHom (lam ^ (Y'.gradeOf i / 2))
    rw [show w = d by funext i; exact (hw i).symm]
    apply Units.ext
    apply Matrix.ext
    intro i j
    by_cases hij : i = j
    · subst j
      change toAdele ((Matrix.diagonal (fun i ↦ ((lam ^ (Y'.gradeOf i / 2)).val))) i i) =
        (Matrix.diagonal fun j ↦ (d j).val) i i
      rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
      rfl
    · simp [GeneralLinearGroup.map, hij]
  have hm (u : New.G E ε) : V'.ratCoordMatrix u =
      (diagGL w).val * V.ratCoordMatrix (c u) * ((diagGL w)⁻¹).val := by
    change (V'.x * (G.toUnitary u).val * V'.x⁻¹).val =
      (diagGL w * (V.x * (G.toUnitary (K * u * K⁻¹)).val * V.x⁻¹) * (diagGL w)⁻¹).val
    rw [hx, hd]
    apply congrArg Units.val
    change _ = diagGL w * (V.x * (G.toUnitary (K * u * K⁻¹)).val * V.x⁻¹) * (diagGL w)⁻¹
    simp only [map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv, _root_.mul_inv_rev, mul_assoc]
    rfl
  have entry (u : New.G E ε) (i j) : V'.ratCoordMatrix u i j =
      (w i).val * V.ratCoordMatrix (c u) i j * ((w j)⁻¹).val := by
    rw [hm, show (diagGL w)⁻¹ = diagGL w⁻¹ from (map_inv diagGL w).symm,
      coe_diagGL, coe_diagGL, Matrix.mul_diagonal, Matrix.diagonal_mul]
    rfl
  -- Conjugating by rational diagonal units preserves the zero entries defining the parabolic.
  have hzero (u : New.G E ε) (i j) :
      (V'.ratCoordMatrix u - 1) i j = 0 ↔ (V.ratCoordMatrix (c u) - 1) i j = 0 := by
    rw [Matrix.sub_apply, Matrix.sub_apply, sub_eq_zero, sub_eq_zero, entry]
    by_cases hij : i = j
    · subst j
      simp [mul_comm (w i).val, mul_assoc]
    · rw [Matrix.one_apply_ne hij]
      constructor
      · intro he
        simpa [mul_assoc] using congrArg (fun t ↦ ((w i)⁻¹).val * t * (w j).val) he
      · intro he
        simp [he]
  have hg (i : 𝔰.BesselIndex) : Y.gradeOf i = Y'.gradeOf i := by simp only [Grading.gradeOf, hi]
  have hb (u : New.G E ε) : c u ∈ Y.besselGroup ↔ u ∈ Y'.besselGroup := by
    simp only [Grading.mem_besselGroup_iff_sub_one, hi, hg, hzero]
  let π : Y'.besselGroup →* Y.besselGroup :=
    (c.toMonoidHom.comp Y'.besselGroup.subtype).codRestrict _ (fun r ↦ (hb r.val).2 r.property)
  have hX (a : New.G E (1 : 𝔰.κ → ℤˣ)) : c (Y'.inclX a) = Y.inclX a := by
    apply c.symm.injective
    rw [c.symm_apply_apply]
    symm
    apply V'.isEmbedding_ratCoordMatrix.injective
    apply Matrix.ext
    intro i j
    rw [entry, c.apply_symm_apply, Y.ratCoordMatrix_inclX, Y'.ratCoordMatrix_inclX, hi]
    obtain ⟨i, rfl⟩ := Y'.indexEquiv.surjective i
    obtain ⟨j, rfl⟩ := Y'.indexEquiv.surjective j
    rcases i with i | i <;> rcases j with j | j
    · simp [gradedBlocks, w, Grading.gradeOf]
    · simp [gradedBlocks]
    · simp [gradedBlocks]
    · by_cases hij : i = j
      · subst j
        simp [gradedBlocks]
      · simp [gradedBlocks, hij]
  have hlevi (r : Y'.besselGroup) : Y.leviPart (π r) = Y'.leviPart r := by
    let a := Y'.leviPart r
    let u := r.val * (Y'.inclX a)⁻¹
    have hu : c u ∈ Y.unipotent := by
      have hu' := Y'.mem_unipotent.mp (Y'.mul_inv_inclX_leviPart_mem r)
      apply Y.mem_unipotent.mpr
      intro i j hij
      exact (hzero u i j).mp (hu' i j (by simpa only [hg] using hij))
    have hr : π r = ⟨c u * Y.inclX a, mul_mem (Y.unipotent_le_besselGroup hu)
        (Y.inclX_mem_besselGroup a)⟩ := by
      apply Subtype.ext
      change c r.val = c u * Y.inclX a
      rw [← hX]
      simp [u]
    exact (congrArg Y.leviPart hr).trans (Y.leviPart_mul_inclX hu a)
  -- Every nonzero shift entry crosses two grades. Its diagonal ratio is exactly lam.
  have hchar (u : New.G E ε) : Y.unipotentChar (c u) = Y'.unipotentChar u := by
    suffices H : (Y.shift * V.ratCoordMatrix (c u)).trace = (Y'.shift * V'.ratCoordMatrix u).trace by
      simp only [Grading.unipotentChar, H]
    rw [shift_eq_smul_of_index hi lam hc]
    unfold Matrix.trace
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [entry]
    by_cases hij : Y'.gradeOf j = Y'.gradeOf i + 2
    · have hw : w j = L * w i := by
        change L ^ (Y'.gradeOf j / 2) = L * L ^ (Y'.gradeOf i / 2)
        rw [show Y'.gradeOf j / 2 = 1 + Y'.gradeOf i / 2 by omega, _root_.zpow_add, zpow_one]
      rw [hw, Units.val_mul]
      have hL : L.val = toAdele lam.val := rfl
      rw [hL]
      simp [mul_comm, mul_left_comm, mul_assoc]
    · rw [Y'.shift_apply_eq_zero hij]
      simp
  refine ⟨π, ?_, ?_, fun _ ↦ rfl, hlevi, ?_⟩
  · change Continuous (fun r : Y'.besselGroup ↦ (⟨K * r.val * K⁻¹, _⟩ : Y.besselGroup))
    fun_prop
  · intro r
    have hm' := (hb (c.symm r.val)).mp (by simp)
    exact ⟨⟨c.symm r.val, hm'⟩, Subtype.ext (c.apply_symm_apply r.val)⟩
  · intro r
    rw [hlevi, ← hX, ← hchar]
    change Y.unipotentChar (c r.val * (c _)⁻¹) = Y.unipotentChar (c _)
    rw [map_mul, map_inv]

/-- A rational diagonal string change followed by an arbitrary integral frame change carries
the fitted sum to the weak integral on the supplied physical grading. -/
theorem exists_physicalPeriod_of_stringFrame [S.IsAdmissible] [WeilData E]
    (h : S.Fits V' l kw Y' η)
    [FiniteDimensional ℂ (levelSpace (V'.formRep (typeKernel l ε)) S.stdPrincipalLevel)]
    (hc : WeilData.j * Y'.genericConst = -(S.M * S.deltaE : E)⁻¹)
    (hi : Y.indexEquiv = Y'.indexEquiv) (lam : Eˣ)
    (h_const : (Y.genericConst : E) = lam.val * (Y'.genericConst : E))
    (k : stdLevel E 𝔰.BesselIndex)
    (hx : V'.x = (Filling.stringDiag 𝔰 lam).map toAdele * V.x *
      (G.toUnitary ((1, k.val) : New.G E ε)).val) :
    ∃ hΓ : V'.Γ = (V.move (1, k.val)).Γ,
    let X := levelSpace (V.formRep (typeKernel l ε)) S.stdPrincipalLevel
    let C := h.sourceFormCoords.toLinearMap ∘ₗ h.inverseCentralTranslate
    let scale : ℂ := ((Real.sqrt (volume.real S.stdPrincipalLevel.carrier * S.unipotentCovolume))⁻¹ : ℝ)
    let PB := (scale • h.markedPoincareMap k hΓ) ∘ₗ C
    ∃ (g : GInf E ε) (t : (WeylIndex 𝔰.κ kw → ℂ) →ₗ[ℂ] ℂ),
      ∀ φ (y : X), inner ℂ y (PB φ) = ∫ r : Y.besselGroup, Y.sourceFn t φ.val r *
        star (y.val (r.val * (g, 1))) ∂Y.besselMeasure := by
  obtain ⟨hΓ, π, hπ, hs, he, hL, hχ⟩ := h.exists_besselComparison_of_stringFrame hi lam h_const k hx
  exact ⟨hΓ, h.exists_physicalPeriod_of_besselComparison hc k hΓ π hπ hs he hL hχ⟩

end New.Filling.Fits

namespace New.Data

variable {kBase : Type} [Field kBase] [NumberField kBase] [NumberField.IsTotallyReal kBase]
  {P : Parameters kBase} (D : Data P)

/-- A comparison of the two embedded Bessel groups, their Levi projections and their
unipotent characters identifies the independently defined physical period. The quotient
integral theorem absorbs the ratio of the two Haar measures in the physical covector. -/
theorem exists_poincareAt_conj_eq_of_besselComparison
    (V' : Space D.E D.RowIndex (D.signsY 0)) (k : stdLevel D.E D.RowIndex)
    (hΓ : V'.Γ = ((D.spaceY 0).move (1, k.val)).Γ)
    {Y' : Grading V' D.filling.N D.shape.κ (2 * D.shape.ϱ + 1)} {η : Gf D.E D.shape.κ}
    (h : D.filling.Fits V' D.paramW D.columnCount Y' η)
    (hc : WeilData.j * Y'.genericConst = -(D.filling.M * D.filling.deltaE : D.E)⁻¹)
    (π : Y'.besselGroup →* (D.gradingY 0).besselGroup) (hπ : Continuous π)
    (hsurj : Function.Surjective π)
    (hemb : ∀ r, (π r).val = ((1, k.val) : New.G D.E (D.signsY 0)) * r.val * (1, k.val)⁻¹)
    (hLevi : ∀ r, (D.gradingY 0).leviPart (π r) = Y'.leviPart r)
    (hχ : ∀ r, (D.gradingY 0).unipotentChar ((π r).val *
        ((D.gradingY 0).inclX ((D.gradingY 0).leviPart (π r)))⁻¹) =
      Y'.unipotentChar (r.val * (Y'.inclX (Y'.leviPart r))⁻¹)) :
    let C : D.SourceForm →ₗ[ℂ] EuclideanSpace ℂ (D.filling.Classes × D.filling.BesselCoord) :=
      h.sourceFormCoords.toLinearMap ∘ₗ h.inverseCentralTranslate
    let scale : ℂ := ((Real.sqrt (volume.real D.filling.stdPrincipalLevel.carrier *
      D.filling.unipotentCovolume))⁻¹ : ℝ)
    let J : D.principalForms (D.spaceY 0) ≃ₗᵢ[ℂ] D.principalForms V' :=
      conjPullbackPrincipalEquiv (D.spaceY 0) V' (typeKernel D.paramW (D.signsY 0)) D.chosenPlace k hΓ
    ∃ (g : GInf D.E (D.signsY 0)) (t : (WeylIndex (D.X 0) D.columnCount → ℂ) →ₗ[ℂ] ℂ),
      J.toLinearEquiv.toLinearMap ∘ₗ D.poincareAt g t = (scale • h.poincareMap) ∘ₗ C := by
  intro C scale J
  let _ : FiniteDimensional ℂ
      (levelSpace (V'.formRep (typeKernel D.paramW (D.signsY 0))) D.filling.stdPrincipalLevel) :=
    inferInstanceAs (FiniteDimensional ℂ (D.principalForms V'))
  obtain ⟨g, t, hp⟩ := h.exists_physicalPeriod_of_besselComparison hc k hΓ π hπ hsurj hemb hLevi hχ
  let PB : D.SourceForm →ₗ[ℂ] D.principalForms (D.spaceY 0) := (scale • h.markedPoincareMap k hΓ) ∘ₗ C
  have hPB : PB = D.poincareAt g t := by
    refine LinearMap.ext fun φ ↦ ext_inner_left ℂ fun y ↦ ?_
    rw [D.inner_poincareAt]
    exact hp φ (⟨y.val, y.property⟩ : levelSpace
      ((D.spaceY 0).formRep (typeKernel D.paramW (D.signsY 0))) D.filling.stdPrincipalLevel)
  refine ⟨g, t, ?_⟩
  rw [← hPB]
  have hmap := h.normalizedMarkedPoincareMap_conj k hΓ C
  exact LinearMap.ext fun φ ↦ Subtype.ext (congrArg Subtype.val (LinearMap.congr_fun hmap φ))

end New.Data
