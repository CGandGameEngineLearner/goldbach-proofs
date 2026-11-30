import Lib.General.Geometry.GeometricPoints
import Lib.Shimura.AbelianScheme.AbelianModelCoefficients
import Lib.Shimura.AbelianScheme.TangentCoordinates

/-! # The relative dimension and Lie chart of a marked complex fibre -/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace New.ModelDescent

/-- The two standard smooth presentations give free differential modules of
the same rank on a nonempty common affine localization.
From the release proof in FirstCohomology/DimSplitPf. -/
private theorem dim_unique {X Y : Scheme.{0}} (f : X ⟶ Y) {n m : ℕ} (hn : SmoothOfRelativeDimension n f)
    (hm : SmoothOfRelativeDimension m f) (x : X) : n = m := by
  obtain ⟨U, hU, V, hV, hx, e, h⟩ := hm.exists_isStandardSmoothOfRelativeDimension x
  obtain ⟨s, hs, h'⟩ := HasRingHomProperty.appLE (@SmoothOfRelativeDimension n) f hn ⟨U, hU⟩ ⟨V, hV⟩ e
  have : Nonempty V := ⟨⟨x, hx⟩⟩
  obtain ⟨p, hp⟩ := Ideal.exists_maximal Γ(X, V)
  obtain ⟨t, ht, htp⟩ : ∃ t ∈ s, t ∉ p := by
    by_contra hc
    exact hp.ne_top (top_le_iff.1 (hs ▸ Ideal.span_le.2 fun t ht => by_contra fun h => hc ⟨t, ht, h⟩))
  have : Nontrivial (Localization.Away t) := by
    by_contra hc
    obtain ⟨k, hk⟩ := (IsLocalization.subsingleton_iff (M := Submonoid.powers t)).1 (not_nontrivial_iff_subsingleton.1 hc)
    exact htp (hp.isPrime.mem_of_pow_mem k (by rw [show t ^ k = 0 from hk]; exact p.zero_mem))
  have h₁ := h' t ht
  have h₂ := (RingHom.isStandardSmoothOfRelativeDimension_stableUnderCompositionWithLocalizationAway m).right
    (Localization.Away t) t _ h
  let _ := ((algebraMap Γ(X, V) (Localization.Away t)).comp (f.appLE U V e).hom).toAlgebra
  have r₁ := @Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential _ _ _ _ _ _ n h₁
  have r₂ := @Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential _ _ _ _ _ _ m h₂
  exact_mod_cast r₁.symm.trans r₂

/-- A schematically dominant complex base point determines the relative
dimension of a smooth proper divisible group on the entire model. -/
theorem relativeDimension_of_complex_fibre {S : Scheme.{0}} (A : Over S) [IsAbelianScheme A]
    {b : Spec (.of ℂ) ⟶ S} [IsDominant b] {X : Over (Spec (.of ℂ))} [IsAbelianScheme X]
    {π : X.left ⟶ A.left} (h : IsPullback π X.hom A.hom b) {g : ℕ}
    (hg : SmoothOfRelativeDimension g X.hom) : SmoothOfRelativeDimension g A.hom := by
  let I := Over.mk b ⟶ A
  have bd : IsDenseFamily (fun _ : Spec (.of ℂ) ↦ b) := by
    convert b.denseRange using 1
    funext t
    exact congrArg (fun x ↦ b x) (Subsingleton.elim _ _)
  have dense : IsDenseFamily (fun i : I ↦ i.left) :=
    bd.of_fibres A.hom (fun _ y hy ↦ ⟨Over.homMk y hy, rfl⟩)
  apply AddObj.smoothOfRelativeDimension_of_fibres (η := fun _ : I ↦ b) (y := fun i : I ↦ i) dense
  intro _ n hn
  have hn' : SmoothOfRelativeDimension n X.hom := by
    rw [← h.isoPullback_hom_snd, ← Nat.zero_add n]
    infer_instance
  exact dim_unique _ hn' hg ((0 : Over.mk (𝟙 (Spec (.of ℂ))) ⟶ X).left (IsLocalRing.closedPoint ℂ))

/-- An arithmetic principal open containing the specified complex point
carries coordinates at zero and matrices for every element of the order.
The same chart computes the tangent action after every specialization. -/
theorem exists_arithmetic_lie_chart {D O : Type} [CommRing D] [Ring O]
    [Algebra.FiniteType ℤ D] (f : D →+* ℂ) (A : Over (Spec (.of D))) [IsAbelianScheme A]
    [ModuleObj O A] {g : ℕ} (dim : SmoothOfRelativeDimension g A.hom) :
    ∃ (r : D) (e : Localization.Away r →+* ℂ) (V : A.left.Opens)
      (z : Fin g → Γ(A.left,V)) (m : O → Matrix (Fin g) (Fin g) (Localization.Away r)),
      e.comp (algebraMap D (Localization.Away r)) = f ∧
      ∀ {B : Type} [CommRing B] (σ : Localization.Away r →+* B),
        IsLieChart A (specMap (σ.comp (algebraMap D (Localization.Away r)))) V z
          (fun a ↦ (m a).map σ) := by
  let b := specMap f
  let ζ := (0 : Over.mk (𝟙 (Spec (.of D))) ⟶ A).left
  let x := b (IsLocalRing.closedPoint ℂ)
  obtain ⟨V,z,hx,hz⟩ := exists_isEtaleChart (ζ x) dim
  obtain ⟨_, ⟨r, rfl⟩, hr, sub⟩ := (PrimeSpectrum.isTopologicalBasis_basic_opens (R := D)).exists_subset_of_mem_open
    (show x ∈ ζ ⁻¹ᵁ V from hx) (ζ ⁻¹ᵁ V).isOpen
  have unit : IsUnit (f r) := isUnit_iff_ne_zero.mpr (by
    intro h
    apply hr
    change f r ∈ (IsLocalRing.closedPoint ℂ).asIdeal
    exact h ▸ Ideal.zero_mem _)
  let R := Localization.Away r
  let δ := specMap (algebraMap D R)
  have lands : LandsIn (0 : Over.mk δ ⟶ A).left V := by
    intro y _
    change ζ (δ y) ∈ V
    apply sub
    exact (PrimeSpectrum.localization_away_comap_range R r).subset ⟨y, rfl⟩
  obtain ⟨m, h⟩ := hz.exists_isLieChart_on_base (O := O) δ lands
  refine ⟨r, IsLocalization.Away.lift r unit, V, z, m, IsLocalization.Away.lift_comp r unit,
    fun σ ↦ ?_⟩
  exact h (φ := CommRingCat.ofHom σ) (spMap_comp_eq rfl)

end New.ModelDescent
