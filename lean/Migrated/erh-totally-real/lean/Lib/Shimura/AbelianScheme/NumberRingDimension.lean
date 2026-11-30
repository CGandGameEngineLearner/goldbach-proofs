import Lib.General.Geometry.GeometricPoints
import Mathlib.RingTheory.Smooth.StandardSmoothOfFree
import Mathlib.NumberTheory.NumberField.Basic

/-! # Constancy of relative dimension over a number ring

A complex point of the generic base is dense. On its fibre the translates of a
single nonempty smooth chart cover the group. Smoothness and density then give
the same relative dimension on the integral model.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField New IsLocalRing

namespace New.IsAbelianScheme

/-- On a nonempty scheme two smooth relative dimensions agree. Compare the
rank of the relative differentials after refining the two affine charts.
This is the dimension argument of the release's `H1.dim_unique`. -/
private theorem dimension_unique {X Y : Scheme.{0}} (f : X ⟶ Y) {n m : ℕ}
    (hn : SmoothOfRelativeDimension n f) (hm : SmoothOfRelativeDimension m f) (x : X) : n = m := by
  obtain ⟨U, hU, V, hV, hx, e, h⟩ := hm.exists_isStandardSmoothOfRelativeDimension x
  obtain ⟨s, hs, h'⟩ := HasRingHomProperty.appLE (@SmoothOfRelativeDimension n) f hn ⟨U, hU⟩ ⟨V, hV⟩ e
  have : Nonempty V := ⟨⟨x, hx⟩⟩
  obtain ⟨p, hp⟩ := Ideal.exists_maximal Γ(X, V)
  obtain ⟨t, ht, htp⟩ : ∃ t ∈ s, t ∉ p := by
    by_contra hc
    exact hp.ne_top (top_le_iff.1 (hs ▸ Ideal.span_le.2 fun t ht => by_contra fun h => hc ⟨t, ht, h⟩))
  have : Nontrivial (Localization.Away t) := by
    by_contra hc
    obtain ⟨k, hk⟩ := (IsLocalization.subsingleton_iff (M := Submonoid.powers t)).1
      (not_nontrivial_iff_subsingleton.1 hc)
    exact htp (hp.isPrime.mem_of_pow_mem k (by rw [show t ^ k = 0 from hk]; exact p.zero_mem))
  have h₁ := h' t ht
  have h₂ := (RingHom.isStandardSmoothOfRelativeDimension_stableUnderCompositionWithLocalizationAway m).right
    (Localization.Away t) t _ h
  let _ := ((algebraMap Γ(X, V) (Localization.Away t)).comp (f.appLE U V e).hom).toAlgebra
  have r₁ := @Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential _ _ _ _ _ _ n h₁
  have r₂ := @Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential _ _ _ _ _ _ m h₂
  exact_mod_cast r₁.symm.trans r₂

/-- Every abelian scheme over a number ring has constant relative dimension. -/
theorem exists_relativeDimension_numberRing {K : Type} [Field K] [NumberField K]
    (G : Over (Spec (CommRingCat.of (𝓞 K)))) [New.IsAbelianScheme G] :
    ∃ g : ℕ, SmoothOfRelativeDimension g G.hom := by
  let σ := (IsAlgClosed.lift : K →ₐ[ℚ] ℂ).toRingHom.comp (algebraMap (𝓞 K) K)
  let η := Spec.map (CommRingCat.ofHom σ)
  let B := (Over.pullback η).obj G
  have : Smooth B.hom := inferInstanceAs (Smooth (Limits.pullback.snd G.hom η))
  let x := (0 : Over.mk (𝟙 _) ⟶ B).left (closedPoint ℂ)
  obtain ⟨U, hU, V, hV, hx, hvu, hsm⟩ := Smooth.exists_isStandardSmooth B.hom x
  obtain ⟨g, hdim⟩ := exists_isStandardSmoothOfRelativeDimension hsm
  have hspec : Nonempty (Spec Γ(B.left, V)) := ⟨hV.isoSpec.hom ⟨x, hx⟩⟩
  have hfibre : SmoothOfRelativeDimension g B.hom :=
    (pullbackAddObj η).property_of_isOpenImmersion B.hom hV.fromSpec hspec
      (smoothOfRelativeDimension_fromSpec_comp hU hV hvu hdim)
  have hη : IsDenseFamily (fun _ : Unit ↦ η) := by
    have hi : Function.Injective σ :=
      (IsAlgClosed.lift : K →ₐ[ℚ] ℂ).injective.comp (FaithfulSMul.algebraMap_injective _ _)
    have dr : DenseRange η := (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).2
      (by change RingHom.ker σ ≤ _; rw [(RingHom.injective_iff_ker_eq_bot σ).1 hi]; exact bot_le)
    apply Dense.mono _ dr
    rintro _ ⟨t, rfl⟩
    exact ⟨(), congrArg η (Subsingleton.elim _ _)⟩
  let I := Over.mk η ⟶ G
  have hdense : IsDenseFamily (fun i : I ↦ i.left) :=
    hη.of_fibres G.hom fun _ z hz ↦ ⟨Over.homMk z hz, rfl⟩
  exact ⟨g, AddObj.smoothOfRelativeDimension_of_fibres hdense fun _ _ h ↦
    dimension_unique B.hom h hfibre x⟩

end New.IsAbelianScheme
