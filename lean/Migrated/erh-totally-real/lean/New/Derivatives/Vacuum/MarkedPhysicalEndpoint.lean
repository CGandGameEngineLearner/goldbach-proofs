import New.Derivatives.Vacuum.MarkedPhysicalFrame
import New.Derivatives.Vacuum.MarkedPrimitivePresentation

/-! # The endpoint polynomial from a pointed integral CM model -/

noncomputable section

namespace New.MarkedFrame

open CategoryTheory AlgebraicGeometry
open scoped MonoidalCategory

/-- A chart containing the integral identity contains any local test germ
centered along that identity, after every map preserving the zero section. -/
theorem CenteredAtIdentity.landsIn_of_comp_zero
    {O R : Type} [CommRing O] [CommRing R] [IsLocalRing R]
    {A T : Over (Spec ⟨O⟩)} [IsAbelianScheme A] [IsAbelianScheme T]
    {v : Spec (CommRingCat.of R) ⟶ T.left} (hv : CenteredAtIdentity v)
    (g : T ⟶ A) (hg : (0 : 𝟙_ (Over (Spec ⟨O⟩)) ⟶ T) ≫ g = 0)
    {W : A.left.Opens} (hW : LandsIn (0 : 𝟙_ (Over (Spec ⟨O⟩)) ⟶ A).left W) :
    LandsIn v (g.left ⁻¹ᵁ W) := by
  obtain ⟨a, ha⟩ := hv
  apply ((IsLocalRing.closedPoint_mem_iff (v ⁻¹ᵁ (g.left ⁻¹ᵁ W))).1 ?_).ge
  change g.left (v (IsLocalRing.closedPoint R)) ∈ W
  rw [← ha]
  exact (congrArg (fun f : 𝟙_ (Over (Spec ⟨O⟩)) ⟶ A ↦ f.left a) hg) ▸ hW (show a ∈ ⊤ from trivial)

end New.MarkedFrame

namespace New.Parameters

open CategoryTheory AlgebraicGeometry NumberField MvPowerSeries Space Variety MarkedFrame
open scoped MonoidalCategory

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k] {P : Parameters k}
    {s p : ℕ} [Fact p.Prime] [PadicPlace p]
    {A : Over (Spec (CommRingCat.of (embValRing (p := p))))} [IsAbelianScheme A]
    [ModuleObj (𝓞 (P.E s)) A] {U : Uniformisation A (P.Φ s × Unit → ℂ)}
    {κ ι Y : Type} {L : LineBundle A.left κ} [Finite ι] [Fintype Y] {q : ℕ}

variable (M : ERH.ThetaModel P s)
    (hVac : P.HasIntegralVacuum)
    {N : LineBundle A.left ι} {θ : (P.Φ s × Unit → ℂ) → ι → ℂ} {χ : (P.Φ s × Unit → ℂ) → ℂ}
    (H : HasThetaCoords U.lattice (atGeneric U.expMap) N
      (pullForm (q • ContinuousLinearMap.id ℂ _) (fockForm _)) χ θ)
    (hΛ : U.lattice = realLattice (P.E s) Unit) (hq : p.Coprime q)
    (hemb : N.IsProjEmbedding A.hom)
    (hpull : N.picClass = (L.pull (q • 𝟙 A).left).picClass)
    (hpar : L.picClass.ParallelogramLaw)
    (hχ : ∀ γ ∈ idealLattice (P.E s) Unit,
      χ (realImage γ) = (stdLattice.semichar (finiteImage (q • γ)))⁻¹)
    (he : ∀ (b : 𝓞 (P.E s)) z, U.expMap (cmActionFock (P.E s) Unit b z) = b • U.expMap z)
    (hclass : ∀ {B : Over (Spec (CommRingCat.of (embValRing (p := p))))} (b : 𝓞 (P.E s)) (x y : B ⟶ A),
      L.picClass.pairing (b • x) y = L.picClass.pairing x (star b • y))
    (M₁ : MatchedFormalPoint (atGeneric U.expMap) (fun j ↦ M.s_upper j.1) p Y)
    (hc : CenteredAtIdentity M₁.complexPoint) (hi : CenteredAtIdentity M₁.integralPoint)
    {T : Over (Spec (CommRingCat.of (embValRing (p := p))))} [IsAbelianScheme T]
    {V₂ : Uniformisation T (Fin 2 × (P.Φ s × Unit) → ℂ)} {Y₂ : Type} [Fintype Y₂]
    (M₂ : MatchedFormalPoint (atGeneric V₂.expMap) (fun j ↦ (q : ℂ)⁻¹ * M.s_upper j.2.1) p Y₂)
    (hc₂ : CenteredAtIdentity M₂.complexPoint) (hi₂ : CenteredAtIdentity M₂.integralPoint)
    (x y : T ⟶ A) (hx : ∀ z, V₂.expMap z ≫ x = U.expMap (fun j ↦ z (0,j)))
    (hy : ∀ z, V₂.expMap z ≫ y = U.expMap (fun j ↦ z (1,j)))

include hVac H hΛ hq hemb hpull hpar hχ he hclass hc hi hc₂ hi₂ hx hy

/-- The physical rational frame at every algebraic level uses a single tame
presentation, the primitive vacuum, and the marked formal points on the abelian
scheme and its square. The section, its frame normalization, and the
logarithmic Hessian estimates are constructed on that presentation. -/
theorem rationalMarkedFramesAt_of_primitive_presentation {δ : 𝓞 (P.E s)} (hδ : δ ≠ 0) :
    RationalMarkedFramesAt (p := p) (stdSpace (P.E s) Unit) M.s_upper δ P.markedDiscrClearer := by
  have hq0 : q ≠ 0 := fun h ↦ (Fact.out : p.Prime).ne_one (by simpa [h] using hq)
  have hqO : IsUnit (q : embValRing (p := p)) := by
    refine isUnit_iff_exists_inv.mpr ⟨⟨(q : ℂ)⁻¹, ?_⟩, ?_⟩
    · change ‖ιₚ (q : ℂ)⁻¹‖ ≤ 1
      simp only [map_inv₀, map_natCast, norm_inv, hq.norm_natCast_eq_one ℂ_[p], inv_one, le_refl]
    · apply Subtype.ext
      exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hq0)
  obtain ⟨θ',H',hsec,hbound⟩ := exists_primitive_vacuum_presentation H hΛ hq0 hqO hpull hpar hχ hVac
  obtain ⟨i,hW⟩ := N.exists_landsIn (U.expMap 0).left
  have hW₀ := hW
  rw [map_zero] at hW₀
  have hθ : θ' 0 i ≠ 0 := ((H'.hasFieldCoords 0 i).1.mp (hW.comp _)).ne_zero
  have hx₀ : (0 : 𝟙_ _ ⟶ T) ≫ x = 0 := by exact (congrArg (· ≫ x) V₂.expMap.map_zero).symm.trans ((hx 0).trans U.expMap.map_zero)
  have hy₀ : (0 : 𝟙_ _ ⟶ T) ≫ y = 0 := by exact (congrArg (· ≫ y) V₂.expMap.map_zero).symm.trans ((hy 0).trans U.expMap.map_zero)
  have hz (a b : 𝓞 (P.E s)) : (0 : 𝟙_ _ ⟶ T) ≫ (a • x + b • y) = 0 := by
    simp [comp_add, ModuleObj.comp_smul, hx₀, hy₀]
  exact rationalMarkedFramesAt_of_thetaPresentation M H' hΛ hq hqO hemb hpull hpar hsec he hclass
    M₁ hc hi i hθ (hbound i hW)
    (by simpa using hc.landsIn_of_comp_zero (𝟙 _) (by simp) hW₀)
    (by simpa using hi.landsIn_of_comp_zero (𝟙 _) (by simp) hW₀)
    M₂ x y hx hy (fun a b ↦ hc₂.landsIn_of_comp_zero _ (hz a b) hW₀)
    (fun a b ↦ hi₂.landsIn_of_comp_zero _ (hz a b) hW₀) hδ

/-- The physical marked frame gives the endpoint polynomial on the entire
standard-data lattice, at an arbitrary nonzero base level and in every rank. -/
theorem norm_jet_rescale_of_primitive_presentation
    {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ} {V : Space (P.E s) n ε} [V.IsStd]
    {δ : 𝓞 P.F} (hδ : δ ≠ 0)
    {f : 𝒮 V} (hf : f ∈ standardData (p := p) V (algebraMap (𝓞 P.F) (𝓞 (P.E s)) δ))
    (Q : MvPolynomial (P.Φ s × n) embValRing) :
    ‖jet ℂ_[p] (Q.map (ιₚ.comp embValRing.subtype))
      (rescale (fun _ : P.Φ s × n ↦ (P.markedDiscrClearer : ℂ_[p]))
        ((V.jetSeriesPi (fun τ ↦ Φ τ (star (algebraMap P.F (P.E s) (δ : P.F))) *
          M.s_upper τ) f).map ιₚ))‖ ≤ 1 := by
  let δ' := algebraMap (𝓞 P.F) (𝓞 (P.E s)) δ
  have hne : δ' ≠ 0 := (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 P.F) (𝓞 (P.E s)))).mpr hδ
  have hfr := rationalMarkedFramesAt_of_primitive_presentation M hVac H hΛ hq hemb hpull hpar hχ
    he hclass M₁ hc hi M₂ hc₂ hi₂ x y hx hy hne
  have hcoe : (δ' : P.E s) = algebraMap P.F (P.E s) (δ : P.F) := by
    simp only [δ', RingOfIntegers.coe_eq_algebraMap, ← IsScalarTower.algebraMap_apply]
  have ht : markedDerivativeScale M.s_upper δ' P.markedDiscrClearer =
      fun τ ↦ (P.markedDiscrClearer : ℂ) * (Φ τ (star (algebraMap P.F (P.E s) (δ : P.F))) * M.s_upper τ) := by
    ext τ
    simp only [markedDerivativeScale, hcoe, mul_assoc]
  have h := crudeJetIntegralityAtPlace V (integralMarkedTranslateDerivatives_of_rankOneRationalFrames V hfr)
    hf (u := 1) (by simp) (φ := ιₚ.comp embValRing.subtype) (fun a ↦ a.property) Q
  change ‖jet _ _ (rescale 1 ((V.jetSeriesPi (markedDerivativeScale M.s_upper δ' P.markedDiscrClearer) f).map ιₚ))‖ ≤ 1 at h
  simpa only [rescale_one, RingHom.id_apply, ht, V.jetSeriesPi_mul_eq_rescale, map_rescale,
    Function.comp_def, map_natCast] using h

end New.Parameters
