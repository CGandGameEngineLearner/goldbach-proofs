import Lib.ClassField.GaloisCohomology.FiniteCohomology
import Mathlib.NumberTheory.NumberField.AdeleRing

/-!
# Local fundamental class at archimedean places

For a finite Galois extension `L / K` of number fields and an infinite place `w : InfinitePlace L`
lying over `v = w.comap (algebraMap K L)`, this file builds the archimedean local cohomology and
fundamental class directly on Mathlib's genuine completion `w.Completion` (the archimedean factor
of `NumberField.IdeleGroup (𝓞 L) L`):

* `New.infDecompGal K w`: the decomposition subgroup `{σ ∈ Gal(L/K) | w.comap σ = w}` (of order
  `2` if `v` is real and `w` is complex, and `1` otherwise), carrying the discrete subspace
  topology from `Gal(L/K)`.
* `New.infCompletionHom K σ`: the continuous ring automorphism of `w.Completion` induced by
  `σ ∈ infDecompGal K w`, agreeing with `σ` on `L`.
* `New.infCompletionUnitsModule K w`: the discrete `infDecompGal K w`-module
  `DiscreteUnits w.Completion` (`Additive w.Completionˣ`).
* `New.isTrivialH1_infCompletionUnitsModule K w`: archimedean Hilbert 90 (`H¹(G_w, L_wˣ) = 0`).
* `New.localInfInv K w`: the canonical injective invariant homomorphism
  `H²(G_w, L_wˣ) →+ ℚ/ℤ` (`New.localInfInv_injective`), computing cyclic classes
  (`New.localInfInv_cyclicClass`).
* `New.localInfFundamentalClass K w`: the canonical local fundamental class `u_{w/v} ∈ H²(G_w, L_wˣ)`
  of exact invariant `1 / #G_w` (`New.localInfInv_localInfFundamentalClass`).
-/

noncomputable section

namespace New

open NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion
open Complex Function Subgroup

section ArchimedeanLocal

variable (K : Type) {L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsGalois K L]

/-- The decomposition subgroup of an infinite place `w` of `L` in `Gal(L / K)`: the automorphisms
`σ` such that `w.comap σ = w`. -/
def infDecompGal (w : InfinitePlace L) : Subgroup Gal(L/K) where
  carrier := {σ : Gal(L/K) | w.comap σ.toRingHom = w}
  mul_mem' {σ τ} hσ hτ := by
    change w.comap (σ.toRingHom.comp τ.toRingHom) = w
    rw [InfinitePlace.comap_comp, hσ, hτ]
  one_mem' := by
    change w.comap (RingHom.id L) = w
    exact InfinitePlace.comap_id w
  inv_mem' {σ} hσ := by
    have hcomp : σ.toRingHom.comp σ⁻¹.toRingHom = RingHom.id L := by
      ext x; simp
    calc w.comap σ⁻¹.toRingHom
        = (w.comap σ.toRingHom).comap σ⁻¹.toRingHom := by rw [hσ]
      _ = w.comap (σ.toRingHom.comp σ⁻¹.toRingHom) := (InfinitePlace.comap_comp ..).symm
      _ = w := by rw [hcomp, InfinitePlace.comap_id]

omit [NumberField K] [NumberField L] [IsGalois K L] in
/-- An automorphism `σ ∈ Gal(L / K)` lies in `infDecompGal K w` if and only if `w.embedding ∘ σ`
equals either `w.embedding` or `star ∘ w.embedding`. -/
lemma mem_infDecompGal_iff {w : InfinitePlace L} {σ : Gal(L/K)} :
    σ ∈ infDecompGal K w ↔
      w.embedding.comp σ.toRingHom = w.embedding ∨
      w.embedding.comp σ.toRingHom = star w.embedding := by
  change w.comap σ.toRingHom = w ↔ _
  conv_lhs => rw [← InfinitePlace.mk_embedding w]
  rw [InfinitePlace.comap_mk, InfinitePlace.mk_eq_iff]
  refine or_congr Iff.rfl ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · ext x
    have hx := congrArg (starRingEnd ℂ) (RingHom.congr_fun h x)
    simpa [ComplexEmbedding.conjugate_coe_eq] using hx
  · ext x
    have hx := congrArg (starRingEnd ℂ) (RingHom.congr_fun h x)
    simpa [ComplexEmbedding.conjugate_coe_eq] using hx

omit [NumberField K] [NumberField L] [IsGalois K L] in
/-- An automorphism in `Gal(L / K)` is `1` iff it fixes `w.embedding`. -/
lemma eq_one_iff_embedding_comp_eq {w : InfinitePlace L} (σ : Gal(L/K)) :
    σ = 1 ↔ w.embedding.comp σ.toRingHom = w.embedding := by
  constructor
  · rintro rfl; ext x; simp
  · intro h
    ext x
    exact w.embedding.injective (RingHom.congr_fun h x)

omit [NumberField K] [NumberField L] [IsGalois K L] in
/-- Every nontrivial element `σ ∈ infDecompGal K w` conjugates `w.embedding`. -/
lemma embedding_comp_eq_star_of_ne_one {w : InfinitePlace L} {σ : infDecompGal K w}
    (hσ : σ ≠ 1) :
    w.embedding.comp σ.1.toRingHom = star w.embedding := by
  have h1 : σ.1 ≠ 1 := fun h ↦ hσ (Subtype.ext h)
  rcases (mem_infDecompGal_iff K).1 σ.2 with heq | hstar
  · exact absurd ((eq_one_iff_embedding_comp_eq K σ.1).2 heq) h1
  · exact hstar

omit [NumberField K] [NumberField L] [IsGalois K L] in
lemma infDecompGal_mul_self {w : InfinitePlace L} (σ : infDecompGal K w) : σ * σ = 1 := by
  by_cases hσ : σ = 1
  · simp [hσ]
  · apply Subtype.ext
    rw [Subgroup.coe_mul, Subgroup.coe_one, eq_one_iff_embedding_comp_eq K]
    ext x
    have hstar := embedding_comp_eq_star_of_ne_one K hσ
    change w.embedding (σ.1 (σ.1 x)) = w.embedding x
    have h1 : w.embedding (σ.1 (σ.1 x)) = star (w.embedding (σ.1 x)) :=
      RingHom.congr_fun hstar (σ.1 x)
    have h2 : w.embedding (σ.1 x) = star (w.embedding x) :=
      RingHom.congr_fun hstar x
    rw [h1, h2, star_star]

omit [NumberField K] [NumberField L] [IsGalois K L] in
lemma infDecompGal_eq_of_ne_one {w : InfinitePlace L} {σ τ : infDecompGal K w}
    (hσ : σ ≠ 1) (hτ : τ ≠ 1) : σ = τ := by
  apply Subtype.ext
  ext x
  apply w.embedding.injective
  have h1 : w.embedding (σ.1 x) = star (w.embedding x) :=
    RingHom.congr_fun (embedding_comp_eq_star_of_ne_one K hσ) x
  have h2 : w.embedding (τ.1 x) = star (w.embedding x) :=
    RingHom.congr_fun (embedding_comp_eq_star_of_ne_one K hτ) x
  exact h1.trans h2.symm

omit [NumberField K] [NumberField L] [IsGalois K L] in
/-- If `w` is real, then `infDecompGal K w` is trivial (subsingleton). -/
lemma subsingleton_infDecompGal_of_isReal {w : InfinitePlace L} (hw : w.IsReal) :
    Subsingleton (infDecompGal K w) := by
  refine ⟨fun σ τ ↦ ?_⟩
  suffices ∀ g : infDecompGal K w, g = 1 by rw [this σ, this τ]
  intro g
  by_contra hg
  have hstar := embedding_comp_eq_star_of_ne_one K hg
  have hreal : star w.embedding = w.embedding :=
    ComplexEmbedding.isReal_iff.1 (InfinitePlace.isReal_iff.1 hw)
  rw [hreal] at hstar
  exact hg (Subtype.ext ((eq_one_iff_embedding_comp_eq K g.1).2 hstar))

omit [NumberField K] [NumberField L] [IsGalois K L] in
/-- If `w.comap (algebraMap K L)` is complex, then `infDecompGal K w` is trivial (subsingleton). -/
lemma subsingleton_infDecompGal_of_below_isComplex {w : InfinitePlace L}
    (hv : (w.comap (algebraMap K L)).IsComplex) :
    Subsingleton (infDecompGal K w) := by
  refine ⟨fun σ τ ↦ ?_⟩
  suffices ∀ g : infDecompGal K w, g = 1 by rw [this σ, this τ]
  intro g
  by_contra hg
  have hstar := embedding_comp_eq_star_of_ne_one K hg
  have hreal_below : ComplexEmbedding.IsReal (w.embedding.comp (algebraMap K L)) := by
    rw [ComplexEmbedding.isReal_iff]
    ext x
    have h1 : w.embedding (g.1 (algebraMap K L x)) = star (w.embedding (algebraMap K L x)) :=
      RingHom.congr_fun hstar (algebraMap K L x)
    rw [g.1.commutes x] at h1
    exact h1.symm
  have h_isReal : (w.comap (algebraMap K L)).IsReal := by
    have hmk : InfinitePlace.mk (w.embedding.comp (algebraMap K L)) = w.comap (algebraMap K L) := by
      conv_rhs => rw [← InfinitePlace.mk_embedding w]
      exact (InfinitePlace.comap_mk _ _).symm
    rw [← hmk, InfinitePlace.isReal_mk_iff]
    exact hreal_below
  exact InfinitePlace.not_isReal_iff_isComplex.2 hv h_isReal

/-- If `w` is complex and `w.comap (algebraMap K L)` is real, then `infDecompGal K w` has exact
cardinality `2` (generated by the unique complex conjugation `c_w`). -/
lemma exists_ne_one_infDecompGal_of_isComplex_of_below_isReal {w : InfinitePlace L}
    (hw : w.IsComplex) (hv : (w.comap (algebraMap K L)).IsReal) :
    ∃ c : infDecompGal K w, c ≠ 1 ∧ ∀ g : infDecompGal K w, g = 1 ∨ g = c := by
  have hmk : InfinitePlace.mk (w.embedding.comp (algebraMap K L)) = w.comap (algebraMap K L) := by
    conv_rhs => rw [← InfinitePlace.mk_embedding w]
    exact (InfinitePlace.comap_mk _ _).symm
  have hreal_K : ComplexEmbedding.IsReal (w.embedding.comp (algebraMap K L)) := by
    rwa [← hmk, InfinitePlace.isReal_mk_iff] at hv
  have h_agree : (star w.embedding).comp (algebraMap K L) = w.embedding.comp (algebraMap K L) := by
    ext x
    exact RingHom.congr_fun (ComplexEmbedding.isReal_iff.1 hreal_K) x
  let : Algebra K ℂ := (w.embedding.comp (algebraMap K L)).toAlgebra
  let φ₁ : L →ₐ[K] ℂ :=
    { toRingHom := w.embedding
      commutes' := fun _ ↦ rfl }
  let φ₂ : L →ₐ[K] ℂ :=
    { toRingHom := star w.embedding
      commutes' := fun x ↦ RingHom.congr_fun h_agree x }
  have hmem_range (x : L) : φ₂ x ∈ Set.range φ₁ := by
    have hmap_splits : (Polynomial.map (algebraMap K L) (minpoly K x)).Splits :=
      Normal.splits (F := K) (K := L) inferInstance x
    have hroot : Polynomial.aeval (φ₂ x) (minpoly K x) = 0 := by
      rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
    have hroot_map : (Polynomial.map φ₁.toRingHom ((minpoly K x).map (algebraMap K L))).IsRoot
        (φ₂ x) := by
      rw [Polynomial.map_map, show φ₁.toRingHom.comp (algebraMap K L) = algebraMap K ℂ from
        φ₁.comp_algebraMap, Polynomial.IsRoot.def, ← Polynomial.eval₂_eq_eval_map]
      exact hroot
    have hfactors := hmap_splits.eq_prod_roots
    have hC : ((minpoly K x).map (algebraMap K L)).leadingCoeff = 1 := by
      rw [Polynomial.leadingCoeff_map_of_injective (algebraMap K L).injective,
        (minpoly.monic (Algebra.IsIntegral.isIntegral x)).leadingCoeff, map_one]
    rw [hC, map_one, one_mul] at hfactors
    rw [hfactors, Polynomial.map_multiset_prod, Polynomial.IsRoot.def,
      Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.mem_map] at hroot_map
    obtain ⟨p, hp, hpeval⟩ := hroot_map
    rw [Multiset.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    rw [Multiset.mem_map] at hq
    obtain ⟨a, _, rfl⟩ := hq
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hpeval
    exact ⟨a, hpeval.symm⟩
  let σfun : L → L := fun x ↦ Classical.choose (hmem_range x)
  have hσfun (x : L) : φ₁ (σfun x) = φ₂ x := Classical.choose_spec (hmem_range x)
  let σhom : L →ₐ[K] L :=
    { toFun := σfun
      map_one' := φ₁.injective (by change φ₁ (σfun 1) = φ₁ 1; rw [hσfun, map_one, map_one])
      map_mul' := fun x y ↦ φ₁.injective (by
        change φ₁ (σfun (x * y)) = φ₁ (σfun x * σfun y)
        rw [hσfun, map_mul, map_mul, hσfun, hσfun])
      map_zero' := φ₁.injective (by change φ₁ (σfun 0) = φ₁ 0; rw [hσfun, map_zero, map_zero])
      map_add' := fun x y ↦ φ₁.injective (by
        change φ₁ (σfun (x + y)) = φ₁ (σfun x + σfun y)
        rw [hσfun, map_add, map_add, hσfun, hσfun])
      commutes' := fun r ↦ φ₁.injective (by
        change φ₁ (σfun (algebraMap K L r)) = φ₁ (algebraMap K L r)
        rw [hσfun, φ₂.commutes, φ₁.commutes]) }
  let σ : Gal(L/K) := AlgEquiv.ofBijective σhom
    ⟨σhom.injective, LinearMap.surjective_of_injective (f := σhom.toLinearMap) σhom.injective⟩
  have hσ_emb : w.embedding.comp σ.toRingHom = star w.embedding := by
    ext x
    exact hσfun x
  have hσ_mem : σ ∈ infDecompGal K w := (mem_infDecompGal_iff K).2 (Or.inr hσ_emb)
  have hσ_ne : (⟨σ, hσ_mem⟩ : infDecompGal K w) ≠ 1 := by
    intro h1
    have hσ1 : σ = 1 := congrArg Subtype.val h1
    rw [hσ1] at hσ_emb
    have hreal_L : ComplexEmbedding.IsReal w.embedding := by
      rw [ComplexEmbedding.isReal_iff]
      ext x
      exact (RingHom.congr_fun hσ_emb x).symm
    exact InfinitePlace.not_isReal_iff_isComplex.2 hw (InfinitePlace.isReal_iff.2 hreal_L)
  refine ⟨⟨σ, hσ_mem⟩, hσ_ne, fun g ↦ ?_⟩
  by_cases hg : g = 1
  · exact Or.inl hg
  · exact Or.inr (infDecompGal_eq_of_ne_one K hg hσ_ne)

omit [NumberField K] [NumberField L] [IsGalois K L] in
lemma subsingleton_infDecompGal_of_not_ramified {w : InfinitePlace L}
    (h : ¬ (w.IsComplex ∧ (w.comap (algebraMap K L)).IsReal)) :
    Subsingleton (infDecompGal K w) := by
  by_cases hw : w.IsReal
  · exact subsingleton_infDecompGal_of_isReal K hw
  · have hwc : w.IsComplex := InfinitePlace.not_isReal_iff_isComplex.1 hw
    have hvc : (w.comap (algebraMap K L)).IsComplex :=
      InfinitePlace.not_isReal_iff_isComplex.1 fun hvr ↦ h ⟨hwc, hvr⟩
    exact subsingleton_infDecompGal_of_below_isComplex K hvc

/-- The cardinality of `infDecompGal K w` is `2` when `w` is complex above a real place, and `1`
otherwise. -/
lemma card_infDecompGal_eq (w : InfinitePlace L) :
    letI := Classical.dec (w.IsComplex ∧ (w.comap (algebraMap K L)).IsReal)
    Nat.card (infDecompGal K w) =
      if w.IsComplex ∧ (w.comap (algebraMap K L)).IsReal then 2 else 1 := by
  classical
  split_ifs with h
  · obtain ⟨c, hc_ne, hc_all⟩ :=
      exists_ne_one_infDecompGal_of_isComplex_of_below_isReal K h.1 h.2
    let e : Bool ≃ infDecompGal K w :=
      { toFun := fun b ↦ cond b c 1
        invFun := fun g ↦ decide (g = c)
        left_inv := fun b ↦ by cases b <;> simp [hc_ne.symm]
        right_inv := fun g ↦ by
          rcases hc_all g with rfl | rfl <;> simp [hc_ne.symm] }
    rw [← Nat.card_congr e]
    simp
  · have : Subsingleton (infDecompGal K w) := subsingleton_infDecompGal_of_not_ramified K h
    exact Nat.card_unique

/-! ### Action of `infDecompGal K w` on `w.Completion` and `w.Completionˣ` -/

omit [NumberField K] [NumberField L] [IsGalois K L] in
lemma norm_apply_of_mem_infDecompGal {w : InfinitePlace L} (σ : infDecompGal K w) (x : L) :
    w (σ.1 x) = w x :=
  congrArg (fun u : InfinitePlace L ↦ u x) σ.2

/-- Continuous ring endomorphism of `w.Completion` induced by `σ ∈ infDecompGal K w`. -/
def infCompletionHom {w : InfinitePlace L} (σ : infDecompGal K w) :
    w.Completion →+* w.Completion :=
  have hiso : Isometry (WithAbs.map w.1 w.1 σ.1.toRingHom) :=
    AddMonoidHomClass.isometry_of_norm _ fun x ↦ by
      rw [WithAbs.norm_eq_apply_ofAbs, WithAbs.norm_eq_apply_ofAbs]
      exact norm_apply_of_mem_infDecompGal K σ x.ofAbs
  (AbsoluteValue.Completion.ofCompletion.comp <|
    UniformSpace.Completion.mapRingHom (WithAbs.map w.1 w.1 σ.1.toRingHom) hiso.continuous).comp
    AbsoluteValue.Completion.toCompletion

omit [NumberField K] [NumberField L] [IsGalois K L] in
lemma continuous_infCompletionHom {w : InfinitePlace L} (σ : infDecompGal K w) :
    Continuous (infCompletionHom K σ) :=
  (AbsoluteValue.Completion.continuous_ofCompletion w.1).comp <|
    UniformSpace.Completion.continuous_map.comp
      (AbsoluteValue.Completion.continuous_toCompletion w.1)

omit [NumberField K] [NumberField L] [IsGalois K L] in
lemma infCompletionHom_coe {w : InfinitePlace L} (σ : infDecompGal K w) (x : WithAbs w.1) :
    infCompletionHom K σ (x : w.Completion) =
      ((WithAbs.map w.1 w.1 σ.1.toRingHom x : WithAbs w.1) : w.Completion) := by
  apply AbsoluteValue.Completion.toCompletion_injective w.1
  simpa only [infCompletionHom, RingHom.comp_apply,
    AbsoluteValue.Completion.toCompletion_ofCompletion, AbsoluteValue.Completion.toCompletion_coe]
    using UniformSpace.Completion.mapRingHom_coe (f := WithAbs.map w.1 w.1 σ.1.toRingHom)
      (AddMonoidHomClass.isometry_of_norm _ fun y ↦ by
        rw [WithAbs.norm_eq_apply_ofAbs, WithAbs.norm_eq_apply_ofAbs]
        exact norm_apply_of_mem_infDecompGal K σ y.ofAbs).continuous x

omit [NumberField K] [NumberField L] [IsGalois K L] in
lemma infCompletionHom_one {w : InfinitePlace L} :
    infCompletionHom K (w := w) 1 = RingHom.id _ := by
  apply DFunLike.ext'
  exact AbsoluteValue.Completion.ext (continuous_infCompletionHom K 1) continuous_id fun x ↦ by
    rw [infCompletionHom_coe]
    rfl

omit [NumberField K] [NumberField L] [IsGalois K L] in
lemma infCompletionHom_mul {w : InfinitePlace L} (σ τ : infDecompGal K w) :
    infCompletionHom K (σ * τ) = (infCompletionHom K σ).comp (infCompletionHom K τ) := by
  apply DFunLike.ext'
  exact AbsoluteValue.Completion.ext (continuous_infCompletionHom K (σ * τ))
    ((continuous_infCompletionHom K σ).comp (continuous_infCompletionHom K τ)) fun x ↦ by
      rw [RingHom.comp_apply, infCompletionHom_coe, infCompletionHom_coe, infCompletionHom_coe]
      rfl

omit [NumberField K] [NumberField L] [IsGalois K L] in
/-- Under `extensionEmbedding w : w.Completion →+* ℂ`, a nontrivial `σ ∈ infDecompGal K w` acts
as complex conjugation. -/
lemma extensionEmbedding_infCompletionHom_of_ne_one {w : InfinitePlace L}
    {σ : infDecompGal K w} (hσ : σ ≠ 1) (x : w.Completion) :
    extensionEmbedding w (infCompletionHom K σ x) = star (extensionEmbedding w x) := by
  have heq : (extensionEmbedding w).comp (infCompletionHom K σ) =
      (starRingEnd ℂ).comp (extensionEmbedding w) := by
    apply DFunLike.ext'
    exact AbsoluteValue.Completion.ext
      ((isometry_extensionEmbedding w).continuous.comp (continuous_infCompletionHom K σ))
      (continuous_conj.comp (isometry_extensionEmbedding w).continuous) fun y ↦ by
        simp only [RingHom.comp_apply, infCompletionHom_coe, extensionEmbedding_coe]
        exact RingHom.congr_fun (embedding_comp_eq_star_of_ne_one K hσ) y.ofAbs
  exact RingHom.congr_fun heq x

/-- The discrete `infDecompGal K w`-module `DiscreteUnits w.Completion` (`Additive w.Completionˣ`). -/
def infCompletionUnitsModule (w : InfinitePlace L) : DiscreteModule ℤ (infDecompGal K w) :=
  DiscreteModule.of
    { toFun := fun σ ↦ (Units.map (infCompletionHom K σ).toMonoidHom).toAdditive.toIntLinearMap
      map_one' := LinearMap.ext fun x ↦ by
        apply Additive.toMul.injective
        apply Units.ext
        change infCompletionHom K 1 x.toMul.1 = x.toMul.1
        rw [infCompletionHom_one]
        rfl
      map_mul' := fun σ τ ↦ LinearMap.ext fun x ↦ by
        apply Additive.toMul.injective
        apply Units.ext
        change infCompletionHom K (σ * τ) x.toMul.1 =
          infCompletionHom K σ (infCompletionHom K τ x.toMul.1)
        rw [infCompletionHom_mul]
        rfl }
    continuous_of_discreteTopology

/-- Helper extracting the underlying `w.Completionˣ` from an element of
`(infCompletionUnitsModule K w).V`. -/
private abbrev infUnitVal {w : InfinitePlace L} (x : (infCompletionUnitsModule K w).V) :
    w.Completionˣ :=
  Additive.toMul (α := w.Completionˣ) x

/-! ### Archimedean Hilbert 90 (`H¹ = 0`) -/

/-- **Archimedean Hilbert 90:** `H¹(infDecompGal K w, w.Completionˣ) = 0` for every infinite place
`w` of `L`. -/
theorem isTrivialH1_infCompletionUnitsModule (w : InfinitePlace L) :
    IsTrivialH1 (infCompletionUnitsModule K w).ρ := by
  intro f
  by_cases h : w.IsComplex ∧ (w.comap (algebraMap K L)).IsReal
  · obtain ⟨c, hc_ne, hc_all⟩ := exists_ne_one_infDecompGal_of_isComplex_of_below_isReal K h.1 h.2
    let e := extensionEmbedding w
    have hact_c (u : w.Completionˣ) :
        e (infUnitVal K ((infCompletionUnitsModule K w).ρ c (Additive.ofMul u)) : w.Completion) =
          star (e u.val) :=
      extensionEmbedding_infCompletionHom_of_ne_one K hc_ne u.val
    have hf1 : f.1 1 = 0 := by
      have h1 := f.2.2 1 1
      simp at h1
      exact h1
    have hcc : c * c = 1 := infDecompGal_mul_self K c
    set z : ℂ := e (infUnitVal K (f.1 c)).val
    have hz_norm : z * star z = 1 := by
      have h1 := f.2.2 c c
      rw [hcc, hf1] at h1
      have h2 : infUnitVal K (f.1 c) * infUnitVal K ((infCompletionUnitsModule K w).ρ c (f.1 c)) =
          1 := by
        have hadd : infUnitVal K (f.1 c + (infCompletionUnitsModule K w).ρ c (f.1 c)) =
            infUnitVal K (f.1 c) * infUnitVal K ((infCompletionUnitsModule K w).ρ c (f.1 c)) :=
          rfl
        rw [← hadd, ← h1]
        rfl
      have h3 := congrArg (fun x : w.Completionˣ ↦ e x.val) h2
      rw [Units.val_mul, map_mul, Units.val_one, map_one] at h3
      have hc' : e (infUnitVal K ((infCompletionUnitsModule K w).ρ c (f.1 c))).val = star z :=
        hact_c (infUnitVal K (f.1 c))
      rw [hc'] at h3
      exact h3
    have hex_m : ∃ m : ℂ, m ≠ 0 ∧ star m * m⁻¹ = z := by
      by_cases hzm : z = -1
      · refine ⟨Complex.I, Complex.I_ne_zero, ?_⟩
        rw [hzm, Complex.star_def, Complex.conj_I, neg_mul, mul_inv_cancel₀ Complex.I_ne_zero]
      · have hne : (1 : ℂ) + z ≠ 0 := fun h0 ↦ hzm (eq_neg_of_add_eq_zero_right h0)
        refine ⟨(1 + z)⁻¹, inv_ne_zero hne, ?_⟩
        rw [inv_inv, star_inv₀, star_add, star_one]
        have hsz_ne : 1 + star z ≠ 0 := by
          intro h0
          have : z * (1 + star z) = 0 := by rw [h0, mul_zero]
          rw [mul_add, mul_one, hz_norm] at this
          exact hne (by linear_combination this)
        rw [inv_mul_eq_iff_eq_mul₀ hsz_ne]
        linear_combination -hz_norm
    obtain ⟨mC, hmC_ne, hmC⟩ := hex_m
    obtain ⟨mW, hmW⟩ := surjective_extensionEmbedding_of_isComplex h.1 mC
    have hmW_ne : mW ≠ 0 := fun h0 ↦ hmC_ne (hmW.symm.trans (h0 ▸ map_zero e))
    let mU : w.Completionˣ := Units.mk0 mW hmW_ne
    let mV : (infCompletionUnitsModule K w).V := Additive.ofMul mU
    refine ⟨mV, fun g ↦ ?_⟩
    rcases hc_all g with hg | hg
    · rw [hg]; simp [hf1]
    · rw [hg]
      apply (Additive.toMul (α := w.Completionˣ)).injective
      apply Units.ext
      apply e.injective
      change z = e (infUnitVal K ((infCompletionUnitsModule K w).ρ c mV - mV)).val
      have hsub : infUnitVal K ((infCompletionUnitsModule K w).ρ c mV - mV) =
          infUnitVal K ((infCompletionUnitsModule K w).ρ c mV) * mU⁻¹ :=
        rfl
      rw [hsub, Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀,
        hact_c, show (mU : w.Completion) = mW from rfl, hmW]
      exact hmC.symm
  · have : Subsingleton (infDecompGal K w) := subsingleton_infDecompGal_of_not_ramified K h
    refine ⟨0, fun g ↦ ?_⟩
    rw [Subsingleton.elim g 1]
    have h1 := f.2.2 1 1
    simp at h1 ⊢
    exact h1

/-! ### Local archimedean invariant `H²(G_w, w.Completionˣ) ↪ ℚ/ℤ` and fundamental class -/

/-- Sign homomorphism `w.Completionˣ^{G_w} →+ ℚ/ℤ` for a ramified infinite place `w`. -/
private def infSignHom {w : InfinitePlace L}
    (hw : w.IsComplex) (hv : (w.comap (algebraMap K L)).IsReal) :
    (infCompletionUnitsModule K w).H0 →+ QZ where
  toFun u := if 0 < (extensionEmbedding w (infUnitVal K u.1).val).re then 0 else QZ.ofZMod 2 1
  map_zero' := by
    have h1 : (infUnitVal K (0 : (infCompletionUnitsModule K w).V)).val = 1 := rfl
    simp [h1]
  map_add' u₁ u₂ := by
    obtain ⟨c, hc_ne, _⟩ := exists_ne_one_infDecompGal_of_isComplex_of_below_isReal K hw hv
    have hreal (u : (infCompletionUnitsModule K w).H0) :
        (extensionEmbedding w (infUnitVal K u.1).val).im = 0 := by
      have hu_fix := congrArg (fun x : (infCompletionUnitsModule K w).V ↦
        extensionEmbedding w (infUnitVal K x).val) (u.2 c)
      have hact : extensionEmbedding w (infUnitVal K ((infCompletionUnitsModule K w).ρ c u.1)).val =
          star (extensionEmbedding w (infUnitVal K u.1).val) :=
        extensionEmbedding_infCompletionHom_of_ne_one K hc_ne (infUnitVal K u.1).val
      exact Complex.conj_eq_iff_im.1 (hact.symm.trans hu_fix)
    have hne (u : (infCompletionUnitsModule K w).H0) :
        (extensionEmbedding w (infUnitVal K u.1).val).re ≠ 0 := fun h0 ↦
      (map_ne_zero (extensionEmbedding w)).2 (Units.ne_zero _) (Complex.ext h0 (hreal u))
    have hre_mul : (extensionEmbedding w (infUnitVal K (u₁ + u₂).1).val).re =
        (extensionEmbedding w (infUnitVal K u₁.1).val).re *
        (extensionEmbedding w (infUnitVal K u₂.1).val).re := by
      change (extensionEmbedding w ((infUnitVal K u₁.1).val * (infUnitVal K u₂.1).val)).re = _
      rw [map_mul, Complex.mul_re, hreal u₁, hreal u₂, mul_zero, sub_zero]
    rw [hre_mul]
    have h2 : QZ.ofZMod 2 (1 : ZMod 2) + QZ.ofZMod 2 (1 : ZMod 2) = 0 := by
      rw [← map_add]
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rw [h11, map_zero]
    rcases lt_or_gt_of_ne (hne u₁) with h1 | h1 <;>
      rcases lt_or_gt_of_ne (hne u₂) with h2' | h2'
    · have hpos := mul_pos_of_neg_of_neg h1 h2'
      rw [ite_eq_left hpos, ite_eq_right (not_lt_of_gt h1), ite_eq_right (not_lt_of_gt h2'), h2]
    · have hneg := mul_neg_of_neg_of_pos h1 h2'
      rw [ite_eq_right (not_lt_of_gt hneg), ite_eq_right (not_lt_of_gt h1), ite_eq_left h2',
        add_zero]
    · have hneg := mul_neg_of_pos_of_neg h1 h2'
      rw [ite_eq_right (not_lt_of_gt hneg), ite_eq_left h1, ite_eq_right (not_lt_of_gt h2'),
        zero_add]
    · have hpos := mul_pos h1 h2'
      rw [ite_eq_left hpos, ite_eq_left h1, ite_eq_left h2', add_zero]

@[instance_reducible]
private def infDecompFintype (w : InfinitePlace L) : Fintype (infDecompGal K w) :=
  Fintype.ofFinite _

private lemma infSignHom_eq_zero_iff_mem_norm {w : InfinitePlace L}
    (hw : w.IsComplex) (hv : (w.comap (algebraMap K L)).IsReal)
    (u : (infCompletionUnitsModule K w).H0) :
    letI : Fintype (infDecompGal K w) := infDecompFintype K w
    infSignHom K hw hv u = 0 ↔
      u ∈ (DiscreteModule.normHomRep (infCompletionUnitsModule K w).ρ).range := by
  classical
  let : Fintype (infDecompGal K w) := infDecompFintype K w
  obtain ⟨c, hc_ne, hc_all⟩ := exists_ne_one_infDecompGal_of_isComplex_of_below_isReal K hw hv
  let e := extensionEmbedding w
  have hset : (Finset.univ : Finset (infDecompGal K w)) = {1, c} := by
    ext g; simp [hc_all g]
  constructor
  · intro hu
    have hpos : 0 < (e (infUnitVal K u.1).val).re := by
      by_contra hnp
      change (if 0 < (e (infUnitVal K u.1).val).re then (0 : QZ) else QZ.ofZMod 2 1) = 0 at hu
      rw [ite_eq_right hnp] at hu
      have h10 : (1 : ZMod 2) = 0 := QZ.ofZMod_injective (n := 2) (hu.trans (map_zero _).symm)
      exact one_ne_zero h10
    have him : (e (infUnitVal K u.1).val).im = 0 := by
      have hu_fix := congrArg (fun x : (infCompletionUnitsModule K w).V ↦ e (infUnitVal K x).val)
        (u.2 c)
      have hact : e (infUnitVal K ((infCompletionUnitsModule K w).ρ c u.1)).val =
          star (e (infUnitVal K u.1).val) :=
        extensionEmbedding_infCompletionHom_of_ne_one K hc_ne (infUnitVal K u.1).val
      exact Complex.conj_eq_iff_im.1 (hact.symm.trans hu_fix)
    let r : ℝ := Real.sqrt (e (infUnitVal K u.1).val).re
    have hr_pos : 0 < r := Real.sqrt_pos.2 hpos
    obtain ⟨mW, hmW⟩ := surjective_extensionEmbedding_of_isComplex hw (r : ℂ)
    have hmW_ne : mW ≠ 0 := fun h0 ↦
      (Complex.ofReal_ne_zero.2 hr_pos.ne') (hmW.symm.trans (h0 ▸ map_zero e))
    let mU : w.Completionˣ := Units.mk0 mW hmW_ne
    refine ⟨Additive.ofMul mU, Subtype.ext ?_⟩
    change ∑ g : infDecompGal K w, (infCompletionUnitsModule K w).ρ g (Additive.ofMul mU) = u.1
    rw [hset, Finset.sum_pair hc_ne.symm]
    simp only [map_one]
    apply (Additive.toMul (α := w.Completionˣ)).injective
    apply Units.ext
    apply e.injective
    change e (mU.val * infCompletionHom K c mU.val) = e (infUnitVal K u.1).val
    rw [map_mul, show e (infCompletionHom K c mU.val) = star (e mU.val) from
      extensionEmbedding_infCompletionHom_of_ne_one K hc_ne mU.val,
      show e mU.val = (r : ℂ) from hmW, Complex.star_def, Complex.conj_ofReal,
      ← Complex.ofReal_mul, Real.mul_self_sqrt hpos.le]
    exact Complex.ext (by simp) (by simp [him])
  · rintro ⟨m, rfl⟩
    have hpos : 0 < (extensionEmbedding w (infUnitVal K
        (DiscreteModule.normHomRep (infCompletionUnitsModule K w).ρ m).1).val).re := by
      have hsum : (DiscreteModule.normHomRep (infCompletionUnitsModule K w).ρ m).1 =
          m + (infCompletionUnitsModule K w).ρ c m := by
        change ∑ g : infDecompGal K w, (infCompletionUnitsModule K w).ρ g m = _
        rw [hset, Finset.sum_pair hc_ne.symm]
        simp
      have hmul : extensionEmbedding w (infUnitVal K
          (DiscreteModule.normHomRep (infCompletionUnitsModule K w).ρ m).1).val =
          extensionEmbedding w (infUnitVal K m).val *
            star (extensionEmbedding w (infUnitVal K m).val) := by
        rw [hsum]
        change extensionEmbedding w ((infUnitVal K m).val *
          infCompletionHom K c (infUnitVal K m).val) = _
        rw [map_mul, extensionEmbedding_infCompletionHom_of_ne_one K hc_ne (infUnitVal K m).val]
      rw [hmul, Complex.star_def, Complex.mul_conj]
      exact_mod_cast Complex.normSq_pos.2 ((map_ne_zero (extensionEmbedding w)).2 (Units.ne_zero _))
    exact ite_eq_left hpos

private def infRamifiedGen {w : InfinitePlace L}
    (hw : w.IsComplex) (hv : (w.comap (algebraMap K L)).IsReal) : infDecompGal K w :=
  Classical.choose (exists_ne_one_infDecompGal_of_isComplex_of_below_isReal K hw hv)

private lemma infRamifiedGen_spec {w : InfinitePlace L}
    (hw : w.IsComplex) (hv : (w.comap (algebraMap K L)).IsReal) :
    infRamifiedGen K hw hv ≠ 1 ∧ ∀ g : infDecompGal K w, g = 1 ∨ g = infRamifiedGen K hw hv :=
  Classical.choose_spec (exists_ne_one_infDecompGal_of_isComplex_of_below_isReal K hw hv)

private lemma infRamifiedGen_mem_zpowers {w : InfinitePlace L}
    (hw : w.IsComplex) (hv : (w.comap (algebraMap K L)).IsReal) :
    ∀ g : infDecompGal K w, g ∈ Subgroup.zpowers (infRamifiedGen K hw hv) := fun g ↦ by
  rcases (infRamifiedGen_spec K hw hv).2 g with rfl | rfl
  · exact Subgroup.one_mem _
  · exact Subgroup.mem_zpowers _

private def infRamifiedChar {w : InfinitePlace L}
    (hw : w.IsComplex) (hv : (w.comap (algebraMap K L)).IsReal) : QZChar (infDecompGal K w) :=
  letI : Fintype (infDecompGal K w) := infDecompFintype K w
  DiscreteModule.generatorChar (infRamifiedGen_mem_zpowers K hw hv)

private def infRamifiedCyc {w : InfinitePlace L}
    (hw : w.IsComplex) (hv : (w.comap (algebraMap K L)).IsReal) :
    (infCompletionUnitsModule K w).H0 →+ (infCompletionUnitsModule K w).H2 :=
  cyclicClass (infCompletionUnitsModule K w).ρ (infRamifiedChar K hw hv)

private lemma infRamifiedCyc_surjective {w : InfinitePlace L}
    (hw : w.IsComplex) (hv : (w.comap (algebraMap K L)).IsReal) :
    Surjective (infRamifiedCyc K hw hv) := by
  let : Fintype (infDecompGal K w) := infDecompFintype K w
  exact DiscreteModule.cyclicClass_surjective_of_isCyclic (infCompletionUnitsModule K w).ρ
    (infRamifiedGen_mem_zpowers K hw hv)

private lemma infRamifiedCyc_ker_eq {w : InfinitePlace L}
    (hw : w.IsComplex) (hv : (w.comap (algebraMap K L)).IsReal) :
    (infRamifiedCyc K hw hv).ker = (infSignHom K hw hv).ker := by
  let : Fintype (infDecompGal K w) := infDecompFintype K w
  ext u
  rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_ker, infSignHom_eq_zero_iff_mem_norm K hw hv u]
  exact DiscreteModule.cyclicClass_eq_zero_iff_mem_norm_of_isCyclic
    (infCompletionUnitsModule K w).ρ (infRamifiedGen_mem_zpowers K hw hv) u

private def infRamifiedInv {w : InfinitePlace L}
    (hw : w.IsComplex) (hv : (w.comap (algebraMap K L)).IsReal) :
    (infCompletionUnitsModule K w).H2 →+ QZ :=
  (QuotientAddGroup.lift (infRamifiedCyc K hw hv).ker (infSignHom K hw hv)
      (infRamifiedCyc_ker_eq K hw hv).le).comp
    (QuotientAddGroup.quotientKerEquivOfSurjective (infRamifiedCyc K hw hv)
      (infRamifiedCyc_surjective K hw hv)).symm.toAddMonoidHom

private lemma infRamifiedInv_cyclicClass_gen {w : InfinitePlace L}
    (hw : w.IsComplex) (hv : (w.comap (algebraMap K L)).IsReal)
    (u : (infCompletionUnitsModule K w).H0) :
    infRamifiedInv K hw hv (infRamifiedCyc K hw hv u) = infSignHom K hw hv u := by
  dsimp only [infRamifiedInv]
  have hsymm : (QuotientAddGroup.quotientKerEquivOfSurjective (infRamifiedCyc K hw hv)
      (infRamifiedCyc_surjective K hw hv)).symm (infRamifiedCyc K hw hv u) =
      QuotientAddGroup.mk u := by
    apply (QuotientAddGroup.quotientKerEquivOfSurjective (infRamifiedCyc K hw hv)
      (infRamifiedCyc_surjective K hw hv)).injective
    rw [AddEquiv.apply_symm_apply]
    rfl
  rw [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, hsymm, QuotientAddGroup.lift_mk]

private lemma infRamifiedInv_injective {w : InfinitePlace L}
    (hw : w.IsComplex) (hv : (w.comap (algebraMap K L)).IsReal) :
    Injective (infRamifiedInv K hw hv) := by
  dsimp only [infRamifiedInv]
  rw [AddMonoidHom.coe_comp]
  refine Injective.comp ?_
    (QuotientAddGroup.quotientKerEquivOfSurjective (infRamifiedCyc K hw hv)
      (infRamifiedCyc_surjective K hw hv)).symm.injective
  rw [injective_iff_map_eq_zero]
  intro q hq
  induction q using QuotientAddGroup.induction_on with | H u =>
  rw [QuotientAddGroup.eq_zero_iff, infRamifiedCyc_ker_eq K hw hv]
  exact hq

/-- **Local archimedean invariant map** `localInfInv K w : H²(infDecompGal K w, w.Completionˣ) →+ ℚ/ℤ`:
zero when `#G_w = 1`, and the canonical isomorphism `H²(G_w, ℂˣ) ≃ ℝˣ / ℝ_{>0} ≃ (1/2)ℤ/ℤ` when
`w` is complex above a real place. -/
def localInfInv (w : InfinitePlace L) : (infCompletionUnitsModule K w).H2 →+ QZ :=
  open Classical in
  if h : w.IsComplex ∧ (w.comap (algebraMap K L)).IsReal then
    infRamifiedInv K h.1 h.2
  else
    0

/-- `localInfInv K w` is injective for every infinite place `w` of `L`. -/
theorem localInfInv_injective (w : InfinitePlace L) : Injective (localInfInv K w) := by
  classical
  dsimp only [localInfInv]
  split_ifs with h
  · exact infRamifiedInv_injective K h.1 h.2
  · have : Subsingleton (infDecompGal K w) := subsingleton_infDecompGal_of_not_ramified K h
    have : Subsingleton (infCompletionUnitsModule K w).H2 :=
      DiscreteModule.subsingleton_H2_of_subsingleton (infCompletionUnitsModule K w)
    exact fun a b _ ↦ Subsingleton.elim a b

/-- The canonical local fundamental class `u_{w/v} ∈ H²(infDecompGal K w, w.Completionˣ)` at an
infinite place `w` of `L`: `0` when `#G_w = 1`, and the cyclic class `(χ_w, -1)` of invariant
`1/2` when `w` is complex above a real place. -/
def localInfFundamentalClass (w : InfinitePlace L) : (infCompletionUnitsModule K w).H2 :=
  open Classical in
  if h : w.IsComplex ∧ (w.comap (algebraMap K L)).IsReal then
    let negOne : (infCompletionUnitsModule K w).H0 :=
      ⟨Additive.ofMul (-1 : w.Completionˣ), fun g ↦ by
        apply (Additive.toMul (α := w.Completionˣ)).injective
        apply Units.ext
        change infCompletionHom K g (-1 : w.Completion) = -1
        simp⟩
    infRamifiedCyc K h.1 h.2 negOne
  else
    0

/-- The archimedean local fundamental class has exact invariant `1 / #G_w ∈ ℚ/ℤ`. -/
theorem localInfInv_localInfFundamentalClass (w : InfinitePlace L) :
    localInfInv K w (localInfFundamentalClass K w) =
      QZ.ofZMod (Nat.card (infDecompGal K w)) 1 := by
  classical
  by_cases h : w.IsComplex ∧ (w.comap (algebraMap K L)).IsReal
  · have hcard : Nat.card (infDecompGal K w) = 2 := by
      simpa [h] using card_infDecompGal_eq K w
    rw [hcard]
    simp only [localInfInv, localInfFundamentalClass, dite_eq_left h]
    rw [infRamifiedInv_cyclicClass_gen K h.1 h.2]
    change (if 0 < (extensionEmbedding w (-1 : w.Completionˣ).val).re then (0 : QZ)
      else QZ.ofZMod 2 1) = QZ.ofZMod 2 1
    simp only [Units.val_neg, Units.val_one, map_neg, map_one, Complex.neg_re, Complex.one_re]
    norm_num
  · have hcard : Nat.card (infDecompGal K w) = 1 := by
      simpa [h] using card_infDecompGal_eq K w
    rw [hcard]
    simp only [localInfInv, localInfFundamentalClass, dite_eq_right h, AddMonoidHom.zero_apply]
    have h10 : (1 : ZMod 1) = 0 := Subsingleton.elim 1 0
    rw [h10, map_zero]

/-- Formula for `localInfInv K w` on any cyclic class `(χ, u)` with `χ : QZChar (infDecompGal K w)`:
it is `0` unless `w` is complex above a real place, `χ` is nontrivial on complex conjugation, and
`u` is negative under `extensionEmbedding w`, in which case it is `1/2 = QZ.ofZMod 2 1`. -/
theorem localInfInv_cyclicClass (w : InfinitePlace L)
    (χ : QZChar (infDecompGal K w)) (u : (infCompletionUnitsModule K w).H0) :
    open Classical in
    localInfInv K w (cyclicClass (infCompletionUnitsModule K w).ρ χ u) =
      if h : w.IsComplex ∧ (w.comap (algebraMap K L)).IsReal then
        if χ.val (Classical.choose
            (exists_ne_one_infDecompGal_of_isComplex_of_below_isReal K h.1 h.2)) = 0 then 0
        else if 0 < (extensionEmbedding w (infUnitVal K u.1).val).re then 0 else QZ.ofZMod 2 1
      else 0 := by
  classical
  by_cases h : w.IsComplex ∧ (w.comap (algebraMap K L)).IsReal
  · simp only [localInfInv, dite_eq_left h]
    by_cases hχ : χ.val (infRamifiedGen K h.1 h.2) = 0
    · change infRamifiedInv K h.1 h.2 _ = if χ.val (infRamifiedGen K h.1 h.2) = 0 then 0 else _
      rw [ite_eq_left hχ]
      have hc := infRamifiedGen_spec K h.1 h.2
      have hχ0 : χ = 0 := by
        ext g
        rcases hc.2 g with rfl | rfl
        · exact map_one (QZChar.toHom χ)
        · exact hχ
      rw [hχ0]
      have hc0 : cyclicClass (infCompletionUnitsModule K w).ρ 0 u = 0 :=
        (Submodule.Quotient.mk_eq_zero _).2 ⟨fun _ ↦ QZ.carry 0 0 • u.1, continuous_const,
          fun g₁ g₂ ↦ by
            change QZ.carry 0 0 • u.1 =
              (infCompletionUnitsModule K w).ρ g₁ (QZ.carry 0 0 • u.1) -
                QZ.carry 0 0 • u.1 + QZ.carry 0 0 • u.1
            rw [map_zsmul, u.2 g₁, sub_add_cancel]⟩
      rw [hc0, map_zero]
    · change infRamifiedInv K h.1 h.2 _ = if χ.val (infRamifiedGen K h.1 h.2) = 0 then 0 else _
      rw [ite_eq_right hχ]
      let : Fintype (infDecompGal K w) := infDecompFintype K w
      have hc := infRamifiedGen_spec K h.1 h.2
      have hχ_eq : χ = infRamifiedChar K h.1 h.2 := by
        ext g
        rcases hc.2 g with rfl | rfl
        · exact (map_one (QZChar.toHom χ)).trans
            (map_one (QZChar.toHom (infRamifiedChar K h.1 h.2))).symm
        · have h2 : 2 • χ.val (infRamifiedGen K h.1 h.2) = 0 := by
            rw [two_nsmul]
            exact (map_mul (QZChar.toHom χ) _ _).symm.trans
              (by rw [infDecompGal_mul_self K]; exact map_one (QZChar.toHom χ))
          have hχc : χ.val (infRamifiedGen K h.1 h.2) = QZ.ofZMod 2 1 := by
            rcases Fin.exists_fin_two.mp (QZ.exists_ofZMod h2) with h0 | h1
            · exact absurd (h0.symm.trans (map_zero _)) hχ
            · exact h1.symm
          have hgen_c : (infRamifiedChar K h.1 h.2).val (infRamifiedGen K h.1 h.2) =
              QZ.ofZMod 2 1 := by
            have hord : Fintype.card (infDecompGal K w) = 2 := by
              rw [← Nat.card_eq_fintype_card]
              simpa [h] using card_infDecompGal_eq K w
            have hpow := DiscreteModule.generatorChar_pow (infRamifiedGen_mem_zpowers K h.1 h.2) 1
            rw [pow_one, Nat.cast_one, hord] at hpow
            exact hpow
          exact hχc.trans hgen_c.symm
      rw [hχ_eq]
      exact infRamifiedInv_cyclicClass_gen K h.1 h.2 u
  · simp [localInfInv, h]

/-! ### Functoriality: transfer along `Gal(L / K)`, conjugation invariance, and tower restriction -/

omit [NumberField K] [NumberField L] [IsGalois K L] in
/-- For any `σ : Gal(L / K)` and infinite place `w` of `L`, the continuous ring isomorphism
`(w.comap σ.toRingHom).Completion →+* w.Completion` extending `σ` on `L`. -/
def infTransferHom (σ : Gal(L/K)) (w : InfinitePlace L) :
    (w.comap σ.toRingHom).Completion →+* w.Completion :=
  have hiso : Isometry (WithAbs.map (w.comap σ.toRingHom).1 w.1 σ.toRingHom) :=
    AddMonoidHomClass.isometry_of_norm _ fun x ↦ by
      rw [WithAbs.norm_eq_apply_ofAbs, WithAbs.norm_eq_apply_ofAbs]
      rfl
  (AbsoluteValue.Completion.ofCompletion.comp <|
    UniformSpace.Completion.mapRingHom
      (WithAbs.map (w.comap σ.toRingHom).1 w.1 σ.toRingHom) hiso.continuous).comp
    AbsoluteValue.Completion.toCompletion

omit [NumberField K] [NumberField L] [IsGalois K L] in
@[fun_prop]
lemma continuous_infTransferHom (σ : Gal(L/K)) (w : InfinitePlace L) :
    Continuous (infTransferHom K σ w) :=
  (AbsoluteValue.Completion.continuous_ofCompletion w.1).comp <|
    UniformSpace.Completion.continuous_map.comp
      (AbsoluteValue.Completion.continuous_toCompletion (w.comap σ.toRingHom).1)

omit [NumberField K] [NumberField L] [IsGalois K L] in
lemma infTransferHom_coe (σ : Gal(L/K)) (w : InfinitePlace L)
    (x : WithAbs (w.comap σ.toRingHom).1) :
    infTransferHom K σ w (x : (w.comap σ.toRingHom).Completion) =
      ((WithAbs.map (w.comap σ.toRingHom).1 w.1 σ.toRingHom x : WithAbs w.1) : w.Completion) := by
  apply AbsoluteValue.Completion.toCompletion_injective w.1
  simpa only [infTransferHom, RingHom.comp_apply,
    AbsoluteValue.Completion.toCompletion_ofCompletion, AbsoluteValue.Completion.toCompletion_coe]
    using UniformSpace.Completion.mapRingHom_coe
      (f := WithAbs.map (w.comap σ.toRingHom).1 w.1 σ.toRingHom)
      (AddMonoidHomClass.isometry_of_norm _ fun _ ↦ by
        rw [WithAbs.norm_eq_apply_ofAbs, WithAbs.norm_eq_apply_ofAbs]; rfl).continuous x

omit [NumberField K] [NumberField L] [IsGalois K L] in
lemma infTransferHom_eq_infCompletionHom {w : InfinitePlace L} (σ : infDecompGal K w)
    (x : w.Completion) :
    infTransferHom K σ.1 w (σ.2.symm ▸ x) = infCompletionHom K σ x := by
  have haux : ∀ (w' : InfinitePlace L) (h : w' = w)
      (f : w'.Completion →+* w.Completion) (hf : Continuous f)
      (hcoe : ∀ y : WithAbs w'.1, f y = ((WithAbs.map w'.1 w.1 σ.1.toRingHom y : WithAbs w.1) : w.Completion))
      (z : w.Completion), f (h.symm ▸ z) = infCompletionHom K σ z := by
    rintro _ rfl f hf hcoe z
    have heq : f = infCompletionHom K σ :=
      DFunLike.ext' (AbsoluteValue.Completion.ext hf (continuous_infCompletionHom K σ) fun y ↦
        (hcoe y).trans (infCompletionHom_coe K σ y).symm)
    exact RingHom.congr_fun heq z
  exact haux (w.comap σ.1.toRingHom) σ.2 (infTransferHom K σ.1 w)
    (continuous_infTransferHom K σ.1 w) (infTransferHom_coe K σ.1 w) x

/-- Canonical inclusion `infDecompGal M w →ₜ* infDecompGal K w` for a tower `K ⊆ M ⊆ L`. -/
def infDecompGalTowerIncl (K M : Type) {L : Type} [Field K] [NumberField K]
    [Field M] [NumberField M] [Field L] [NumberField L]
    [Algebra K M] [Algebra M L] [Algebra K L] [IsScalarTower K M L]
    [IsGalois K L] [IsGalois M L] (w : InfinitePlace L) :
    infDecompGal M w →ₜ* infDecompGal K w where
  toFun σ := ⟨σ.1.restrictScalars K, σ.2⟩
  map_one' := Subtype.ext (AlgEquiv.ext fun _ ↦ rfl)
  map_mul' _ _ := Subtype.ext (AlgEquiv.ext fun _ ↦ rfl)
  continuous_toFun := continuous_of_discreteTopology

/-- **Tower restriction compatibility for `localInfInv`:** for a tower `K ⊆ M ⊆ L` and an infinite
place `w` of `L` with `u = w.comap (algebraMap M L)` and `v = w.comap (algebraMap K L)`,
restricting a class in `H²(infDecompGal K w, w.Completionˣ)` to `infDecompGal M w` multiplies its
local invariant by the local archimedean degree (`2` if `u` is complex above real `v`, else `1`). -/
theorem localInfInv_res_tower (K M : Type) {L : Type} [Field K] [NumberField K]
    [Field M] [NumberField M] [Field L] [NumberField L]
    [Algebra K M] [Algebra M L] [Algebra K L] [IsScalarTower K M L]
    [IsGalois K L] [IsGalois M L] (w : InfinitePlace L)
    (α : (infCompletionUnitsModule K w).H2) :
    open Classical in
    localInfInv M w
        (pairMapH2 (ρ := (infCompletionUnitsModule K w).ρ)
          (ρ' := (infCompletionUnitsModule M w).ρ)
          (infDecompGalTowerIncl K M w) LinearMap.id
          (fun _ _ ↦ rfl) α) =
      (if (w.comap (algebraMap M L)).IsComplex ∧ (w.comap (algebraMap K L)).IsReal then 2 else 1) •
        localInfInv K w α := by
  classical
  have hcomap : (w.comap (algebraMap M L)).comap (algebraMap K M) = w.comap (algebraMap K L) := by
    rw [← InfinitePlace.comap_comp]
    congr 1
    ext x; exact (IsScalarTower.algebraMap_apply K M L x).symm
  by_cases hK : w.IsComplex ∧ (w.comap (algebraMap K L)).IsReal
  · by_cases hM : w.IsComplex ∧ (w.comap (algebraMap M L)).IsReal
    · have hnot : ¬ ((w.comap (algebraMap M L)).IsComplex ∧ (w.comap (algebraMap K L)).IsReal) :=
        fun h ↦ InfinitePlace.not_isReal_iff_isComplex.2 h.1 hM.2
      rw [ite_eq_right hnot, one_smul]
      -- Both `infDecompGal M w` and `infDecompGal K w` have cardinality 2, so `incl` is bijective
      -- and maps `infRamifiedGen M` to `infRamifiedGen K`.
      have hgen_eq : infDecompGalTowerIncl K M w (infRamifiedGen M hM.1 hM.2) =
          infRamifiedGen K hK.1 hK.2 := by
        apply infDecompGal_eq_of_ne_one K
        · intro h1
          apply (infRamifiedGen_spec M hM.1 hM.2).1
          apply Subtype.ext; apply AlgEquiv.ext; intro x
          exact congrArg (fun g : Gal(L/K) ↦ g x) (congrArg Subtype.val h1)
        · exact (infRamifiedGen_spec K hK.1 hK.2).1
      -- Since `α = infRamifiedCyc K u` for some `u`, both sides evaluate to `infSignHom u`.
      obtain ⟨u, rfl⟩ := infRamifiedCyc_surjective K hK.1 hK.2 α
      let uM : (infCompletionUnitsModule M w).H0 := ⟨u.1, fun σ ↦ u.2 (infDecompGalTowerIncl K M w σ)⟩
      have hmap : pairMapH2 (ρ := (infCompletionUnitsModule K w).ρ)
          (ρ' := (infCompletionUnitsModule M w).ρ)
          (infDecompGalTowerIncl K M w) LinearMap.id (fun _ _ ↦ rfl)
          (infRamifiedCyc K hK.1 hK.2 u) = infRamifiedCyc M hM.1 hM.2 uM := by
        apply congrArg Submodule.Quotient.mk
        apply Subtype.ext
        funext ⟨g₁, g₂⟩
        have hch (g : infDecompGal M w) :
            (infRamifiedChar K hK.1 hK.2).1 (infDecompGalTowerIncl K M w g) =
              (infRamifiedChar M hM.1 hM.2).1 g := by
          rcases (infRamifiedGen_spec M hM.1 hM.2).2 g with rfl | rfl
          · rw [map_one]
            exact (map_one (QZChar.toHom (infRamifiedChar K hK.1 hK.2))).trans
              (map_one (QZChar.toHom (infRamifiedChar M hM.1 hM.2))).symm
          · rw [hgen_eq]
            let : Fintype (infDecompGal K w) := infDecompFintype K w
            let : Fintype (infDecompGal M w) := infDecompFintype M w
            have hcK : Fintype.card (infDecompGal K w) = 2 := by
              rw [← Nat.card_eq_fintype_card]; simpa [hK] using card_infDecompGal_eq K w
            have hcM : Fintype.card (infDecompGal M w) = 2 := by
              rw [← Nat.card_eq_fintype_card]; simpa [hM] using card_infDecompGal_eq M w
            have h1 := DiscreteModule.generatorChar_pow (infRamifiedGen_mem_zpowers K hK.1 hK.2) 1
            have h2 := DiscreteModule.generatorChar_pow (infRamifiedGen_mem_zpowers M hM.1 hM.2) 1
            rw [pow_one, Nat.cast_one, hcK] at h1
            rw [pow_one, Nat.cast_one, hcM] at h2
            exact h1.trans h2.symm
        change QZ.carry ((infRamifiedChar K hK.1 hK.2).1 (infDecompGalTowerIncl K M w g₁))
            ((infRamifiedChar K hK.1 hK.2).1 (infDecompGalTowerIncl K M w g₂)) • u.1 =
          QZ.carry ((infRamifiedChar M hM.1 hM.2).1 g₁) ((infRamifiedChar M hM.1 hM.2).1 g₂) • u.1
        rw [hch, hch]
      rw [hmap]
      simp only [localInfInv, dite_eq_left hM, dite_eq_left hK,
        infRamifiedInv_cyclicClass_gen M hM.1 hM.2 uM,
        infRamifiedInv_cyclicClass_gen K hK.1 hK.2 u]
      rfl
    · have hMc : (w.comap (algebraMap M L)).IsComplex :=
        InfinitePlace.not_isReal_iff_isComplex.1 fun hr ↦ hM ⟨hK.1, hr⟩
      rw [ite_eq_left ⟨hMc, hK.2⟩]
      simp only [localInfInv, dite_eq_right hM, dite_eq_left hK, AddMonoidHom.zero_apply]
      obtain ⟨u, rfl⟩ := infRamifiedCyc_surjective K hK.1 hK.2 α
      rw [infRamifiedInv_cyclicClass_gen K hK.1 hK.2 u]
      change 0 = 2 • (if 0 < _ then (0 : QZ) else QZ.ofZMod 2 1)
      split_ifs
      · simp
      · rw [← map_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_self, map_zero]
  · have hnot : ¬ ((w.comap (algebraMap M L)).IsComplex ∧ (w.comap (algebraMap K L)).IsReal) := by
      rintro ⟨hMc, hKr⟩
      have hwc : w.IsComplex := by
        by_contra hnr
        have hwr : w.IsReal := InfinitePlace.not_isComplex_iff_isReal.1 hnr
        have hMr : (w.comap (algebraMap M L)).IsReal := by
          have h1 : ComplexEmbedding.IsReal w.embedding := InfinitePlace.isReal_iff.1 hwr
          have hmk : InfinitePlace.mk (w.embedding.comp (algebraMap M L)) =
              w.comap (algebraMap M L) := by
            conv_rhs => rw [← InfinitePlace.mk_embedding w]
            exact (InfinitePlace.comap_mk _ _).symm
          rw [← hmk, InfinitePlace.isReal_mk_iff, ComplexEmbedding.isReal_iff]
          ext x
          exact RingHom.congr_fun (ComplexEmbedding.isReal_iff.1 h1) (algebraMap M L x)
        exact InfinitePlace.not_isReal_iff_isComplex.2 hMc hMr
      exact hK ⟨hwc, hKr⟩
    have hMnot : ¬ (w.IsComplex ∧ (w.comap (algebraMap M L)).IsReal) := by
      rintro ⟨hwc, hMr⟩
      have hKr : (w.comap (algebraMap K L)).IsReal := by
        rw [← hcomap]
        have h1 : ComplexEmbedding.IsReal (w.comap (algebraMap M L)).embedding :=
          InfinitePlace.isReal_iff.1 hMr
        have hmk : InfinitePlace.mk ((w.comap (algebraMap M L)).embedding.comp (algebraMap K M)) =
            (w.comap (algebraMap M L)).comap (algebraMap K M) := by
          conv_rhs => rw [← InfinitePlace.mk_embedding (w.comap (algebraMap M L))]
          exact (InfinitePlace.comap_mk _ _).symm
        rw [← hmk, InfinitePlace.isReal_mk_iff, ComplexEmbedding.isReal_iff]
        ext x
        exact RingHom.congr_fun (ComplexEmbedding.isReal_iff.1 h1) (algebraMap K M x)
      exact hK ⟨hwc, hKr⟩
    simp [localInfInv, hK, hMnot, hnot]

/-- Conjugation isomorphism `infDecompGal K w →ₜ* infDecompGal K (w.comap τ.toRingHom)` sending
`σ ↦ τ⁻¹ * σ * τ`. -/
def infDecompGalConj (τ : Gal(L/K)) (w : InfinitePlace L) :
    infDecompGal K w →ₜ* infDecompGal K (w.comap τ.toRingHom) where
  toFun σ := ⟨τ⁻¹ * σ.1 * τ, by
    change (w.comap τ.toRingHom).comap (τ⁻¹.toRingHom.comp (σ.1.toRingHom.comp τ.toRingHom)) =
      w.comap τ.toRingHom
    rw [← InfinitePlace.comap_comp]
    have h1 : τ.toRingHom.comp τ⁻¹.toRingHom = RingHom.id L := by ext x; simp
    rw [← RingHom.comp_assoc, h1, RingHom.id_comp, InfinitePlace.comap_comp, σ.2]⟩
  map_one' := Subtype.ext (by simp)
  map_mul' σ₁ σ₂ := Subtype.ext (by
    change τ⁻¹ * (σ₁.1 * σ₂.1) * τ = (τ⁻¹ * σ₁.1 * τ) * (τ⁻¹ * σ₂.1 * τ)
    group)
  continuous_toFun := continuous_of_discreteTopology

/-- **Conjugation invariance of `localInfInv`:** for any `τ : Gal(L / K)` and infinite place `w`,
transporting along `infTransferHom K τ w` and `infDecompGalConj K τ w` preserves `localInfInv`. -/
theorem localInfInv_conj (τ : Gal(L/K)) (w : InfinitePlace L)
    (α : (infCompletionUnitsModule K (w.comap τ.toRingHom)).H2) :
    localInfInv K w
        (pairMapH2 (ρ := (infCompletionUnitsModule K (w.comap τ.toRingHom)).ρ)
          (ρ' := (infCompletionUnitsModule K w).ρ)
          (infDecompGalConj K τ w)
          (Units.map (infTransferHom K τ w).toMonoidHom).toAdditive.toIntLinearMap
          (fun σ x ↦ by
            apply (Additive.toMul (α := w.Completionˣ)).injective
            apply Units.ext
            change infTransferHom K τ w
                (infCompletionHom K (infDecompGalConj K τ w σ) (Additive.toMul x).val) =
              infCompletionHom K σ (infTransferHom K τ w (Additive.toMul x).val)
            have heq : (infTransferHom K τ w).comp (infCompletionHom K (infDecompGalConj K τ w σ)) =
                (infCompletionHom K σ).comp (infTransferHom K τ w) := by
              apply DFunLike.ext'
              refine AbsoluteValue.Completion.ext
                ((continuous_infTransferHom K τ w).comp (continuous_infCompletionHom K _))
                ((continuous_infCompletionHom K σ).comp (continuous_infTransferHom K τ w)) fun y ↦ ?_
              simp only [RingHom.comp_apply, infCompletionHom_coe, infTransferHom_coe]
              congr 1
              apply (WithAbs.equiv w.1).injective
              change τ ((τ⁻¹ * σ.1 * τ) y.ofAbs) = σ.1 (τ y.ofAbs)
              simp
            exact RingHom.congr_fun heq (Additive.toMul x).val) α) =
      localInfInv K (w.comap τ.toRingHom) α := by
  classical
  let w' : InfinitePlace L := w.comap τ.toRingHom
  have hbelow : w'.comap (algebraMap K L) = w.comap (algebraMap K L) := by
    change (w.comap τ.toRingHom).comap (algebraMap K L) = w.comap (algebraMap K L)
    rw [← InfinitePlace.comap_comp]
    congr 1
    ext x; exact τ.commutes x
  have hreal_iff : w'.IsReal ↔ w.IsReal := by
    have hmk : InfinitePlace.mk (w.embedding.comp τ.toRingHom) = w' := by
      conv_rhs => change w.comap τ.toRingHom; rw [← InfinitePlace.mk_embedding w]
      exact (InfinitePlace.comap_mk _ _).symm
    rw [← hmk, InfinitePlace.isReal_mk_iff, InfinitePlace.isReal_iff,
      ComplexEmbedding.isReal_iff, ComplexEmbedding.isReal_iff]
    constructor
    · intro h
      ext x
      have hx := RingHom.congr_fun h (τ⁻¹ x)
      simpa using hx
    · intro h
      ext x
      exact RingHom.congr_fun h (τ x)
  have hcomplex_iff : w'.IsComplex ↔ w.IsComplex := by
    rw [← InfinitePlace.not_isReal_iff_isComplex, ← InfinitePlace.not_isReal_iff_isComplex, hreal_iff]
  by_cases h : w.IsComplex ∧ (w.comap (algebraMap K L)).IsReal
  · have h' : w'.IsComplex ∧ (w'.comap (algebraMap K L)).IsReal :=
      ⟨hcomplex_iff.2 h.1, hbelow.symm ▸ h.2⟩
    have hemb : (extensionEmbedding w).comp (infTransferHom K τ w) = extensionEmbedding w' ∨
        (extensionEmbedding w).comp (infTransferHom K τ w) =
          (starRingEnd ℂ).comp (extensionEmbedding w') := by
      have hmk : InfinitePlace.mk (w.embedding.comp τ.toRingHom) = InfinitePlace.mk w'.embedding := by
        rw [InfinitePlace.mk_embedding]
        conv_rhs => change w.comap τ.toRingHom; rw [← InfinitePlace.mk_embedding w]
        exact (InfinitePlace.comap_mk _ _).symm
      rcases InfinitePlace.mk_eq_iff.1 hmk with heq | hconj
      · left
        apply DFunLike.ext'
        refine AbsoluteValue.Completion.ext
          ((isometry_extensionEmbedding w).continuous.comp (continuous_infTransferHom K τ w))
          (isometry_extensionEmbedding w').continuous fun y ↦ ?_
        simp only [RingHom.comp_apply, infTransferHom_coe, extensionEmbedding_coe]
        exact RingHom.congr_fun heq y.ofAbs
      · right
        apply DFunLike.ext'
        refine AbsoluteValue.Completion.ext
          ((isometry_extensionEmbedding w).continuous.comp (continuous_infTransferHom K τ w))
          (continuous_conj.comp (isometry_extensionEmbedding w').continuous) fun y ↦ ?_
        simp only [RingHom.comp_apply, infTransferHom_coe, extensionEmbedding_coe]
        have hy := congrArg (starRingEnd ℂ) (RingHom.congr_fun hconj y.ofAbs)
        change w.embedding (τ y.ofAbs) = (starRingEnd ℂ) (w'.embedding y.ofAbs)
        simpa [ComplexEmbedding.conjugate_coe_eq] using hy
    have hre (z : w'.Completion) :
        (extensionEmbedding w (infTransferHom K τ w z)).re = (extensionEmbedding w' z).re := by
      rcases hemb with h1 | h1
      · exact congrArg Complex.re (RingHom.congr_fun h1 z)
      · have h2 := RingHom.congr_fun h1 z
        change extensionEmbedding w (infTransferHom K τ w z) = star (extensionEmbedding w' z) at h2
        rw [h2, Complex.star_def, Complex.conj_re]
    obtain ⟨u, rfl⟩ := infRamifiedCyc_surjective K h'.1 h'.2 α
    have hconj_gen : infDecompGalConj K τ w (infRamifiedGen K h.1 h.2) =
        infRamifiedGen K h'.1 h'.2 := by
      apply infDecompGal_eq_of_ne_one K
      · intro h1
        apply (infRamifiedGen_spec K h.1 h.2).1
        have h2 : τ⁻¹ * (infRamifiedGen K h.1 h.2).1 * τ = 1 := congrArg Subtype.val h1
        have h3 : (infRamifiedGen K h.1 h.2).1 = 1 := by
          have := congrArg (fun g ↦ τ * g * τ⁻¹) h2
          simpa [mul_assoc] using this
        exact Subtype.ext h3
      · exact (infRamifiedGen_spec K h'.1 h'.2).1
    let u' : (infCompletionUnitsModule K w).H0 :=
      ⟨(Units.map (infTransferHom K τ w).toMonoidHom).toAdditive u.1, fun σ ↦ by
        apply (Additive.toMul (α := w.Completionˣ)).injective
        apply Units.ext
        have hinv := congrArg (fun g : (infCompletionUnitsModule K w').V ↦ (Additive.toMul g).val)
          (u.2 (infDecompGalConj K τ w σ))
        have hcomm : infCompletionHom K σ (infTransferHom K τ w (Additive.toMul u.1).val) =
            infTransferHom K τ w (infCompletionHom K (infDecompGalConj K τ w σ) (Additive.toMul u.1).val) := by
          have heq : (infCompletionHom K σ).comp (infTransferHom K τ w) =
              (infTransferHom K τ w).comp (infCompletionHom K (infDecompGalConj K τ w σ)) := by
            apply DFunLike.ext'
            refine AbsoluteValue.Completion.ext
              ((continuous_infCompletionHom K σ).comp (continuous_infTransferHom K τ w))
              ((continuous_infTransferHom K τ w).comp (continuous_infCompletionHom K _)) fun y ↦ ?_
            simp only [RingHom.comp_apply, infTransferHom_coe, infCompletionHom_coe]
            congr 1
            apply (WithAbs.equiv w.1).injective
            change σ.1 (τ y.ofAbs) = τ ((τ⁻¹ * σ.1 * τ) y.ofAbs)
            simp
          exact RingHom.congr_fun heq (Additive.toMul u.1).val
        exact hcomm.trans (congrArg (infTransferHom K τ w) hinv)⟩
    have hmap : pairMapH2 (ρ := (infCompletionUnitsModule K w').ρ)
        (ρ' := (infCompletionUnitsModule K w).ρ)
        (infDecompGalConj K τ w)
        (Units.map (infTransferHom K τ w).toMonoidHom).toAdditive.toIntLinearMap
        (fun σ x ↦ by
          apply (Additive.toMul (α := w.Completionˣ)).injective
          apply Units.ext
          change infTransferHom K τ w
              (infCompletionHom K (infDecompGalConj K τ w σ) (Additive.toMul x).val) =
            infCompletionHom K σ (infTransferHom K τ w (Additive.toMul x).val)
          have heq : (infTransferHom K τ w).comp (infCompletionHom K (infDecompGalConj K τ w σ)) =
              (infCompletionHom K σ).comp (infTransferHom K τ w) := by
            apply DFunLike.ext'
            refine AbsoluteValue.Completion.ext
              ((continuous_infTransferHom K τ w).comp (continuous_infCompletionHom K _))
              ((continuous_infCompletionHom K σ).comp (continuous_infTransferHom K τ w)) fun y ↦ ?_
            simp only [RingHom.comp_apply, infCompletionHom_coe, infTransferHom_coe]
            congr 1
            apply (WithAbs.equiv w.1).injective
            change τ ((τ⁻¹ * σ.1 * τ) y.ofAbs) = σ.1 (τ y.ofAbs)
            simp
          exact RingHom.congr_fun heq (Additive.toMul x).val)
        (infRamifiedCyc K h'.1 h'.2 u) = infRamifiedCyc K h.1 h.2 u' := by
      apply congrArg Submodule.Quotient.mk
      apply Subtype.ext
      funext ⟨g₁, g₂⟩
      have hch (g : infDecompGal K w) :
          (infRamifiedChar K h'.1 h'.2).1 (infDecompGalConj K τ w g) =
            (infRamifiedChar K h.1 h.2).1 g := by
        rcases (infRamifiedGen_spec K h.1 h.2).2 g with rfl | rfl
        · rw [map_one]
          exact (map_one (QZChar.toHom (infRamifiedChar K h'.1 h'.2))).trans
            (map_one (QZChar.toHom (infRamifiedChar K h.1 h.2))).symm
        · rw [hconj_gen]
          let : Fintype (infDecompGal K w) := infDecompFintype K w
          let : Fintype (infDecompGal K w') := infDecompFintype K w'
          have hc1 : Fintype.card (infDecompGal K w) = 2 := by
            rw [← Nat.card_eq_fintype_card]; simpa [h] using card_infDecompGal_eq K w
          have hc2 : Fintype.card (infDecompGal K w') = 2 := by
            rw [← Nat.card_eq_fintype_card]; simpa [h'] using card_infDecompGal_eq K w'
          have h1 := DiscreteModule.generatorChar_pow (infRamifiedGen_mem_zpowers K h'.1 h'.2) 1
          have h2 := DiscreteModule.generatorChar_pow (infRamifiedGen_mem_zpowers K h.1 h.2) 1
          rw [pow_one, Nat.cast_one, hc2] at h1
          rw [pow_one, Nat.cast_one, hc1] at h2
          exact h1.trans h2.symm
      let fAdd : (infCompletionUnitsModule K w').V →ₗ[ℤ] (infCompletionUnitsModule K w).V :=
        (Units.map (infTransferHom K τ w).toMonoidHom).toAdditive.toIntLinearMap
      change fAdd (QZ.carry ((infRamifiedChar K h'.1 h'.2).1 (infDecompGalConj K τ w g₁))
          ((infRamifiedChar K h'.1 h'.2).1 (infDecompGalConj K τ w g₂)) • u.1) = _
      rw [map_zsmul, hch, hch]
      rfl
    rw [hmap]
    change localInfInv K w (infRamifiedCyc K h.1 h.2 u') =
      localInfInv K w' (infRamifiedCyc K h'.1 h'.2 u)
    simp only [localInfInv, dite_eq_left h, dite_eq_left h',
      infRamifiedInv_cyclicClass_gen K h.1 h.2 u',
      infRamifiedInv_cyclicClass_gen K h'.1 h'.2 u]
    change (if 0 < (extensionEmbedding w (infTransferHom K τ w (infUnitVal K u.1).val)).re
      then (0 : QZ) else QZ.ofZMod 2 1) =
      if 0 < (extensionEmbedding w' (infUnitVal K u.1).val).re then 0 else QZ.ofZMod 2 1
    rw [hre]
  · have h' : ¬ (w'.IsComplex ∧ (w'.comap (algebraMap K L)).IsReal) := fun hc ↦
      h ⟨hcomplex_iff.1 hc.1, hbelow ▸ hc.2⟩
    change localInfInv K w _ = localInfInv K w' α
    simp only [localInfInv, dite_eq_right h, dite_eq_right h', AddMonoidHom.zero_apply]

end ArchimedeanLocal

end New
