import Lib.CM.Colmez.GenericFibreTangent
import Lib.CM.Colmez.LocalDenominators
import Lib.CM.Colmez.LieLatticeSmooth
import Mathlib.AlgebraicGeometry.ValuativeCriterion

/-!
# Two integral models with the same generic fibre have the same Lie lattice

Let `A` and `B` be commutative group schemes over `Spec 𝓞 K` with a common generic fibre `X`
(`New.IsGroupBaseChange (genericBase K) p`, `p : X ⟶ A`, and the same for `q : X ⟶ B`), `B`
proper and smooth. In general there is no morphism `A ⟶ B` at hand: that a homomorphism of the
generic fibres of abelian schemes extends is the Néron property (Weil's extension theorem), which
is not used here. What is proved is the consequence needed for the Faltings height:

> an integral tangent vector of `A` corresponds, through `X`, to an integral tangent vector of
> `B` (`exists_isIntegralTangent_genPush`), so the tangent map of the correspondence sends the
> Lie lattice of `A` into the Lie lattice of `B` (`map_genTangentMap_lieLattice_le`), and onto it
> when `A` is proper and smooth as well (`map_genTangentMap_lieLattice`).

**The argument.** Fix a maximal ideal `𝔭` of `𝓞 K` and a *divisorial point* of `A` above it
(`IsDivisorialPoint`): a point `x : Spec R' ⟶ A` with `R'` a valuation ring in which exactly the
elements outside `𝔭` are units, such that a point of `A` with values in `R'[ε]` that reduces to
`x` factors through `x`. (The local ring of `A` at the generic point of the fibre over `𝔭` is
such a point when `A` is smooth: a morphism from a local scheme factors through the local ring
of the image of its closed point.) Let `K'` be the fraction field of `R'`.

1. The `K'`-point of `x` corresponds to a `K'`-point of `B`, which extends to
   `φ : Spec R' ⟶ B` by the valuative criterion.
2. For an integral tangent vector `y` of `A`, the point `x + y` of `A` with values in `R'[ε]`
   reduces to `x`, so `x + y = x ∘ Spec ρ` for a ring homomorphism `ρ : R' → R'[ε]`.
3. `y'' = φ ∘ Spec ρ − φ` is a point of `B` with values in `R'[ε]` that vanishes modulo `ε`;
   over `K'[ε]` it is the tangent vector corresponding to `y`, because the correspondence is
   additive and natural (`exists_infinitesimal_of_isDivisorialPoint`).
4. Hence the coordinates of the tangent vector corresponding to `y`, in a chart of `B` at the
   zero section near `𝔭`, lie in `R' ∩ K`, and so have a denominator outside `𝔭`
   (`New.exists_notMem_mul_eq_of_local`). For all `𝔭` this is membership in the Lie lattice
   (`mem_lieLattice_iff_of_isChartCover`, `New.mem_range_of_forall_isMaximal`).
-/

noncomputable section

namespace New.Arakelov

open CategoryTheory AlgebraicGeometry TrivSqZeroExt CommRingCat NumberField

/-! ### Morphisms of affine schemes and ring homomorphisms -/

@[reassoc]
private lemma sm_comp {R S T : Type} [CommRing R] [CommRing S] [CommRing T] (f : R →+* S)
    (g : S →+* T) : Spec.map (ofHom g) ≫ Spec.map (ofHom f) = Spec.map (ofHom (g.comp f)) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]

private lemma sm_inj {R S : Type} [CommRing R] [CommRing S] {f g : R →+* S}
    (h : Spec.map (ofHom f) = Spec.map (ofHom g)) : f = g :=
  congrArg CommRingCat.Hom.hom (Spec.map_injective h)

private lemma comp_sub' {S : Scheme.{0}} {B : Over S} [AddObj B] {T T' : Over S} (a : T' ⟶ T)
    (u v : T ⟶ B) : a ≫ (u - v) = a ≫ u - a ≫ v := by
  rw [eq_sub_iff_add_eq, ← comp_add, sub_add_cancel]

variable {K : Type} [Field K] [NumberField K] {A B : Over (Spec (of (𝓞 K)))} [AddObj A] [AddObj B]
  {X : Over (Spec (of K))} [AddObj X] {O : Type} [Ring O] [ModuleObj O A] [ModuleObj O B]
  [ModuleObj O X] {p : (Over.map (genericBase K)).obj X ⟶ A}
  {q : (Over.map (genericBase K)).obj X ⟶ B}
  (hp : IsGroupBaseChange (R := O) (genericBase K) p)
  (hq : IsGroupBaseChange (R := O) (genericBase K) q)

/-- **A divisorial point of `A` above the prime `𝔭`**: a point `x` of `A` with values in a ring
`R'` (in the application a valuation ring: the local ring of `A` at the generic point of the
fibre over `𝔭`), over `ρ₀ : 𝓞 K → R'`, such that `ρ₀` is injective, exactly the elements outside
`𝔭` become units of `R'`, and every point of `A` with values in `R'[ε]` that reduces to `x`
modulo `ε` is `x ∘ Spec ρ` for a ring homomorphism `ρ : R' → R'[ε]` that reduces to the
identity. -/
structure IsDivisorialPoint (A : Over (Spec (of (𝓞 K)))) (𝔭 : Ideal (𝓞 K)) {R' : Type}
    [CommRing R'] (x : Spec (of R') ⟶ A.left) (ρ₀ : 𝓞 K →+* R') : Prop where
  /-- `x` lies over `ρ₀`. -/
  w : x ≫ A.hom = Spec.map (ofHom ρ₀)
  /-- `ρ₀` is injective. -/
  injective : Function.Injective ρ₀
  /-- Exactly the elements outside `𝔭` become units. -/
  isUnit_iff : ∀ a : 𝓞 K, IsUnit (ρ₀ a) ↔ a ∉ 𝔭
  /-- A point with values in `R'[ε]` that reduces to `x` factors through `x`. -/
  factor : ∀ s : Spec (of (TrivSqZeroExt R' R')) ⟶ A.left, Spec.map (dualFst R') ≫ s = x →
    ∃ ρ : R' →+* TrivSqZeroExt R' R', Spec.map (ofHom ρ) ≫ x = s ∧
      (fstHom R' R' R').toRingHom.comp ρ = RingHom.id R'

/-- `A` has a divisorial point with values in a valuation ring above every maximal ideal. -/
def HasDivisorialPoints (A : Over (Spec (of (𝓞 K)))) : Prop :=
  ∀ 𝔭 : Ideal (𝓞 K), 𝔭.IsMaximal → ∃ (R' : Type) (_ : CommRing R') (_ : IsDomain R')
    (_ : ValuationRing R') (x : Spec (of R') ⟶ A.left) (ρ₀ : 𝓞 K →+* R'),
    IsDivisorialPoint A 𝔭 x ρ₀

/-- The base of the tangent vectors over a field `K'` with `κ : K → K'`, in the form used by the
charts. -/
abbrev fieldDualBase {K' : Type} [Field K'] (κ : K →+* K') :
    Spec (of (TrivSqZeroExt K' K')) ⟶ Spec (of (𝓞 K)) :=
  Spec.map ((𝟙 (of K) ≫ ofHom κ) ≫ ofHom (inlHom K' K')) ≫ genericBase K

/-- The dual numbers over `K'` lie over the dual numbers over `R'`. -/
lemma dualMap_comp_fieldDualBase {R' K' : Type} [CommRing R'] [Field K'] (ι' : R' →+* K')
    (ρ₀ : 𝓞 K →+* R') (κ : K →+* K') (hκ' : κ.comp (algebraMap (𝓞 K) K) = ι'.comp ρ₀) :
    Spec.map (ofHom (dualMap ι')) ≫ (Spec.map (ofHom (dualMap ρ₀)) ≫ intDualBase K) =
      fieldDualBase κ := by
  simp only [fieldDualBase, genericBase, intDualBase, Category.id_comp,
    ← CommRingCat.ofHom_comp, sm_comp]
  congr 2
  rw [dualMap_comp_inlHom, ← RingHom.comp_assoc, dualMap_comp_inlHom, RingHom.comp_assoc,
    RingHom.comp_assoc, hκ']

/-- The dual numbers over `K'` lie over the dual numbers over `K`. -/
lemma dualMap_comp_genDualBase {K' : Type} [Field K'] (κ : K →+* K') :
    Spec.map (ofHom (dualMap κ)) ≫ genDualBase K = fieldDualBase κ := by
  rw [← genDualBase_eq K]
  simp only [fieldDualBase, Category.id_comp, ← CommRingCat.ofHom_comp, sm_comp_assoc]
  rw [dualMap_comp_inlHom]

/-- **Steps 1–3: the infinitesimal point of `B` at a divisorial point of `A`.** Let `x` be a
divisorial point of `A` with values in a valuation ring `R'`, with fraction field `K'`, and let
`y` be an integral tangent vector of `A`. If `B` is proper, there are an embedding `κ : K → K'`
extending `ρ₀` and a point `y''` of `B` with values in `R'[ε]` that vanishes modulo `ε` and
whose restriction to `K'[ε]` is the restriction of the tangent vector of `B` corresponding to
`y`. -/
theorem exists_infinitesimal_of_isDivisorialPoint [UniversallyClosed B.hom] {𝔭 : Ideal (𝓞 K)}
    {R' : Type} [CommRing R'] [IsDomain R'] [ValuationRing R'] {x : Spec (of R') ⟶ A.left}
    {ρ₀ : 𝓞 K →+* R'} (hx : IsDivisorialPoint A 𝔭 x ρ₀) {y : Over.mk (intDualBase K) ⟶ A}
    (hy : IsIntegralTangent A y) :
    ∃ (κ : K →+* FractionRing R')
      (y'' : Over.mk (Spec.map (ofHom (dualMap ρ₀)) ≫ intDualBase K) ⟶ B),
      (∀ a : 𝓞 K, κ (algebraMap (𝓞 K) K a) = algebraMap R' (FractionRing R') (ρ₀ a)) ∧
      IsInfinitesimal (dualFst R') y'' ∧
      Spec.map (ofHom (dualMap (algebraMap R' (FractionRing R')))) ≫ y''.left =
        Spec.map (ofHom (dualMap κ)) ≫
          (genPush hp hq (genDualBase_eq K) (genericTangent A y)).left := by
  -- the fraction field and the embedding of `K`
  let K' := FractionRing R'
  let ι' : R' →+* K' := algebraMap R' K'
  have hι' : Function.Injective ι' := IsFractionRing.injective R' K'
  let κ : K →+* K' := IsFractionRing.lift (A := 𝓞 K) (K := K) (g := ι'.comp ρ₀)
    (hι'.comp hx.injective)
  have hκ (a : 𝓞 K) : κ (algebraMap (𝓞 K) K a) = ι' (ρ₀ a) :=
    IsFractionRing.lift_algebraMap _ a
  have hκ' : κ.comp (algebraMap (𝓞 K) K) = ι'.comp ρ₀ := RingHom.ext hκ
  -- the bases
  let r : Spec (of R') ⟶ Spec (of (𝓞 K)) := Spec.map (ofHom ρ₀)
  let rε : Spec (of (TrivSqZeroExt R' R')) ⟶ Spec (of (𝓞 K)) :=
    Spec.map (ofHom (dualMap ρ₀)) ≫ intDualBase K
  have hrε : Spec.map (ofHom (inlHom R' R')) ≫ r = rε := by
    simp only [r, rε, sm_comp]
    rw [dualMap_comp_inlHom]
  -- the points `x` and `y` over `R'[ε]` and their sum
  let tε : Over.mk rε ⟶ A := dualRestrict ρ₀ rfl y
  have htε : IsInfinitesimal (dualFst R') tε := isInfinitesimal_dualRestrict ρ₀ rfl hy
  let xε : Over.mk rε ⟶ A := Over.homMk (Spec.map (ofHom (inlHom R' R')) ≫ x) (by
    change (Spec.map (ofHom (inlHom R' R')) ≫ x) ≫ A.hom = rε
    rw [Category.assoc, hx.w]
    exact hrε)
  let s : Over.mk rε ⟶ A := xε + tε
  let a₀ : Over.mk (Spec.map (dualFst R') ≫ rε) ⟶ Over.mk rε := Over.homMk (Spec.map (dualFst R'))
  have h_fst_inl : (fstHom R' R' R').toRingHom.comp (inlHom R' R') = RingHom.id R' :=
    RingHom.ext fun _ ↦ rfl
  have hs0 : Spec.map (dualFst R') ≫ s.left = x := by
    have h1 : a₀ ≫ s = a₀ ≫ xε + a₀ ≫ tε := comp_add _ _ _
    have h2 : a₀ ≫ tε = 0 := htε
    rw [h2, add_zero] at h1
    have h3 : (a₀ ≫ s).left = (a₀ ≫ xε).left := congrArg CommaMorphism.left h1
    have h4 : (a₀ ≫ xε).left = x := by
      change Spec.map (dualFst R') ≫ Spec.map (ofHom (inlHom R' R')) ≫ x = x
      rw [sm_comp_assoc, h_fst_inl]
      change Spec.map (𝟙 (of R')) ≫ x = x
      rw [Spec.map_id, Category.id_comp]
    exact h3.trans h4
  -- the factorisation `x + y = x ∘ Spec ρ`
  obtain ⟨ρ, hρs, hρfst⟩ := hx.factor s.left hs0
  have hρ₀ : ρ.comp ρ₀ = (inlHom R' R').comp ρ₀ := by
    have h1 : s.left ≫ A.hom = rε := Over.w s
    rw [← hρs, Category.assoc, hx.w, ← hrε] at h1
    simp only [r, sm_comp] at h1
    exact sm_inj h1
  -- its extension to the fraction field
  have h_unit (b : nonZeroDivisors R') : IsUnit (((dualMap ι').comp ρ) b) := by
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst]
    have h1 : (((dualMap ι').comp ρ) b).fst = ι' b := by
      have h2 : (ρ b).fst = b := RingHom.congr_fun hρfst b
      have h3 : (dualMap ι' (ρ b)).fst = ι' (ρ b).fst := by simp [dualMap]
      exact h3.trans (congrArg ι' h2)
    rw [h1]
    exact (map_ne_zero_iff ι' hι').2 (nonZeroDivisors.ne_zero b.2) |>.isUnit
  let ρK' : K' →+* TrivSqZeroExt K' K' := IsLocalization.lift h_unit
  have hρK' : ρK'.comp ι' = (dualMap ι').comp ρ := IsLocalization.lift_comp h_unit
  have hρK'κ : ρK'.comp κ = (inlHom K' K').comp κ := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors (𝓞 K))
    rw [RingHom.comp_assoc, RingHom.comp_assoc, hκ', ← RingHom.comp_assoc, hρK',
      RingHom.comp_assoc, hρ₀, ← RingHom.comp_assoc, dualMap_comp_inlHom, RingHom.comp_assoc]
  -- the `K'`-point of `x`, its image in `B`, and the extension over `R'`
  let wK' : Spec (of K') ⟶ Spec (of (𝓞 K)) := Spec.map (ofHom κ) ≫ genericBase K
  have hwK' : Spec.map (ofHom ι') ≫ r = wK' := by
    simp only [r, wK', sm_comp]
    rw [hκ']
  let aK' : Over.mk wK' ⟶ A := Over.homMk (Spec.map (ofHom ι') ≫ x) (by
    change (Spec.map (ofHom ι') ≫ x) ≫ A.hom = wK'
    rw [Category.assoc, hx.w]
    exact hwK')
  let bK' : Over.mk wK' ⟶ B := genPush hp hq (rfl : Spec.map (ofHom κ) ≫ genericBase K = wK') aK'
  have hE : ValuativeCriterion.Existence B.hom := by
    have h : UniversallyClosed B.hom := inferInstance
    rw [UniversallyClosed.eq_valuativeCriterion] at h
    exact h.1
  have sq : CommSq bK'.left (Spec.map (CommRingCat.ofHom (algebraMap R' K'))) B.hom r :=
    ⟨(Over.w bK').trans hwK'.symm⟩
  obtain ⟨⟨φ, hφ1, hφ2⟩⟩ := (hE ⟨R', K', bK'.left, r, sq⟩).exists_lift
  replace hφ1 : Spec.map (ofHom ι') ≫ φ = bK'.left := hφ1
  replace hφ2 : φ ≫ B.hom = r := hφ2
  -- the two points of `B` over `R'[ε]` and their difference
  let sB : Over.mk rε ⟶ B := Over.homMk (Spec.map (ofHom ρ) ≫ φ) (by
    change (Spec.map (ofHom ρ) ≫ φ) ≫ B.hom = rε
    rw [Category.assoc, hφ2, ← hrε]
    simp only [r, sm_comp]
    rw [hρ₀])
  let φε : Over.mk rε ⟶ B := Over.homMk (Spec.map (ofHom (inlHom R' R')) ≫ φ) (by
    change (Spec.map (ofHom (inlHom R' R')) ≫ φ) ≫ B.hom = rε
    rw [Category.assoc, hφ2]
    exact hrε)
  refine ⟨κ, sB - φε, hκ, ?_, ?_⟩
  · -- modulo `ε` both points are `φ`
    unfold IsInfinitesimal
    change a₀ ≫ (sB - φε) = 0
    rw [comp_sub', sub_eq_zero]
    ext
    change Spec.map (dualFst R') ≫ Spec.map (ofHom ρ) ≫ φ =
      Spec.map (dualFst R') ≫ Spec.map (ofHom (inlHom R' R')) ≫ φ
    rw [sm_comp_assoc, sm_comp_assoc, hρfst, h_fst_inl]
  · -- over `K'[ε]`
    let tK' : Spec (of (TrivSqZeroExt K' K')) ⟶ Spec (of (𝓞 K)) := fieldDualBase κ
    have htK' : Spec.map ((𝟙 (of K) ≫ ofHom κ) ≫ ofHom (inlHom K' K')) ≫ genericBase K = tK' := rfl
    have h_tK' : tK' = Spec.map (ofHom (((inlHom K' K').comp κ).comp (algebraMap (𝓞 K) K))) := by
      simp only [tK', fieldDualBase, genericBase, Category.id_comp, ← CommRingCat.ofHom_comp,
        sm_comp]
    let b' : Over.mk tK' ⟶ Over.mk rε := Over.homMk (Spec.map (ofHom (dualMap ι'))) (by
      change Spec.map (ofHom (dualMap ι')) ≫ rε = tK'
      rw [h_tK']
      simp only [rε, sm_comp]
      congr 2
      rw [dualMap_comp_inlHom, ← RingHom.comp_assoc, dualMap_comp_inlHom, RingHom.comp_assoc,
        RingHom.comp_assoc, hκ'])
    let c' : Over.mk tK' ⟶ Over.mk (genDualBase K) := dualBaseChange κ (genDualBase_eq K) htK'
    let e₁ : Over.mk tK' ⟶ Over.mk wK' := Over.homMk (Spec.map (ofHom (inlHom K' K'))) (by
      change Spec.map (ofHom (inlHom K' K')) ≫ wK' = tK'
      rw [h_tK']
      simp only [wK', sm_comp])
    let e₂ : Over.mk tK' ⟶ Over.mk wK' := Over.homMk (Spec.map (ofHom ρK')) (by
      change Spec.map (ofHom ρK') ≫ wK' = tK'
      rw [h_tK']
      simp only [wK', sm_comp]
      rw [← RingHom.comp_assoc, hρK'κ])
    have hu₁ : e₁.left ≫ Spec.map (ofHom κ) =
        Spec.map ((𝟙 (of K) ≫ ofHom κ) ≫ ofHom (inlHom K' K')) := by
      change Spec.map (ofHom (inlHom K' K')) ≫ Spec.map (ofHom κ) = _
      simp only [Category.id_comp, ← CommRingCat.ofHom_comp, sm_comp]
    have hu₂ : e₂.left ≫ Spec.map (ofHom κ) =
        Spec.map ((𝟙 (of K) ≫ ofHom κ) ≫ ofHom (inlHom K' K')) := by
      change Spec.map (ofHom ρK') ≫ Spec.map (ofHom κ) = _
      simp only [Category.id_comp, ← CommRingCat.ofHom_comp, sm_comp]
      rw [hρK'κ]
    have hu₃ : c'.left ≫ Spec.map (𝟙 (of K) ≫ ofHom (inlHom K K)) =
        Spec.map ((𝟙 (of K) ≫ ofHom κ) ≫ ofHom (inlHom K' K')) := by
      change Spec.map (ofHom (dualMap κ)) ≫ Spec.map (𝟙 (of K) ≫ ofHom (inlHom K K)) = _
      simp only [Category.id_comp, ← CommRingCat.ofHom_comp, sm_comp]
      rw [dualMap_comp_inlHom]
    have H1 : b' ≫ φε = e₁ ≫ bK' := by
      ext
      change Spec.map (ofHom (dualMap ι')) ≫ Spec.map (ofHom (inlHom R' R')) ≫ φ =
        Spec.map (ofHom (inlHom K' K')) ≫ bK'.left
      rw [← hφ1, sm_comp_assoc, sm_comp_assoc, dualMap_comp_inlHom]
    have H1' : b' ≫ xε = e₁ ≫ aK' := by
      ext
      change Spec.map (ofHom (dualMap ι')) ≫ Spec.map (ofHom (inlHom R' R')) ≫ x =
        Spec.map (ofHom (inlHom K' K')) ≫ Spec.map (ofHom ι') ≫ x
      rw [sm_comp_assoc, sm_comp_assoc, dualMap_comp_inlHom]
    have H2 : b' ≫ sB = e₂ ≫ bK' := by
      ext
      change Spec.map (ofHom (dualMap ι')) ≫ Spec.map (ofHom ρ) ≫ φ =
        Spec.map (ofHom ρK') ≫ bK'.left
      rw [← hφ1, sm_comp_assoc, sm_comp_assoc, hρK']
    have H2' : b' ≫ s = e₂ ≫ aK' := by
      ext
      change Spec.map (ofHom (dualMap ι')) ≫ s.left =
        Spec.map (ofHom ρK') ≫ Spec.map (ofHom ι') ≫ x
      rw [← hρs, sm_comp_assoc, sm_comp_assoc, hρK']
    have H3 : b' ≫ tε = c' ≫ genericTangent A y := by
      ext
      change Spec.map (ofHom (dualMap ι')) ≫ Spec.map (ofHom (dualMap ρ₀)) ≫ y.left =
        Spec.map (ofHom (dualMap κ)) ≫ Spec.map (ofHom (dualIncl K)) ≫ y.left
      rw [sm_comp_assoc, sm_comp_assoc]
      congr 3
      refine RingHom.ext fun a ↦ ?_
      have h1 (b : 𝓞 K) : ι' (ρ₀ b) = κ (algebraMap (𝓞 K) K b) := (hκ b).symm
      ext
      · simp [dualMap, dualIncl, h1]
      · simp only [RingHom.comp_apply, dualMap, dualIncl, RingHom.coe_mk, MonoidHom.coe_mk,
          OneHom.coe_mk, snd_add, snd_inl, snd_inr, zero_add, h1]
    have G1 : genPush hp hq htK' (e₁ ≫ aK') = e₁ ≫ bK' :=
      genPush_precomp hp hq rfl htK' e₁ hu₁ aK'
    have G2 : genPush hp hq htK' (e₂ ≫ aK') = e₂ ≫ bK' :=
      genPush_precomp hp hq rfl htK' e₂ hu₂ aK'
    have G3 : genPush hp hq htK' (c' ≫ genericTangent A y) =
        c' ≫ genPush hp hq (genDualBase_eq K) (genericTangent A y) :=
      genPush_precomp hp hq (genDualBase_eq K) htK' c' hu₃ _
    have h_main : b' ≫ (sB - φε) =
        c' ≫ genPush hp hq (genDualBase_eq K) (genericTangent A y) := by
      have h_st : b' ≫ s - b' ≫ xε = b' ≫ tε := by
        have h1 : b' ≫ s = b' ≫ xε + b' ≫ tε := comp_add _ _ _
        rw [h1, add_sub_cancel_left]
      rw [comp_sub', H2, H1, ← G2, ← G1, ← map_sub, ← H2', ← H1', h_st, H3, G3]
    exact congrArg CommaMorphism.left h_main

/-- **Step 4: an integral tangent vector of `A` corresponds to an integral tangent vector of
`B`.** Let `A` have divisorial points above every maximal ideal and let `B` be proper and smooth.
For every integral tangent vector `y` of `A` there is an integral tangent vector of `B` whose
restriction to the generic fibre is the tangent vector corresponding to `y`. -/
theorem exists_isIntegralTangent_genPush [UniversallyClosed B.hom] (hdiv : HasDivisorialPoints A)
    {n : ℕ} (hsmB : SmoothOfRelativeDimension n B.hom) {y : Over.mk (intDualBase K) ⟶ A}
    (hy : IsIntegralTangent A y) :
    ∃ y' : Over.mk (intDualBase K) ⟶ B, IsIntegralTangent B y' ∧
      genericTangent B y' = genPush hp hq (genDualBase_eq K) (genericTangent A y) := by
  obtain ⟨J, _, g, ρ, W, w, m', hc⟩ := exists_isChartCover (O := O) hsmB
  obtain ⟨V', z', m₀, hz₀⟩ := exists_isLieChart (O := O) hsmB (genericBase K)
  have hz' : IsLieChart B (genericBase K) V' z' fun a ↦ (m₀ a).map (𝟙 (of K)) :=
    hz₀ (φ := 𝟙 (of K)) (by simp)
  let τ' : Over.mk (genDualBase K) ⟶ B := genPush hp hq (genDualBase_eq K) (genericTangent A y)
  have hτ' : IsInfinitesimal (dualFst K) τ' :=
    isInfinitesimal_genPush hp hq _ (genDualBase_eq K) hy.isInfinitesimal_genericTangent
  let c' : Fin n → K := fun i ↦ (tangentCoords z' τ' i).snd
  have hτ'_eq : τ' = tangentOf hz' (genDualBase_eq K) c' :=
    eq_tangentOf hz' (genDualBase_eq K) hτ'
  have hmem : c' ∈ lieLattice B z' := by
    rw [mem_lieLattice_iff_of_isChartCover hc hz']
    intro j k
    change (tangentCoords (w j) (tangentOf hz' (genDualBase_eq K) c') k).snd ∈ Set.range (ρ j)
    rw [← hτ'_eq]
    refine mem_range_of_forall_isMaximal (g j) (ρ j) (hc.comp_algebraMap j) _ fun 𝔭 h𝔭 hg ↦ ?_
    have := h𝔭.isPrime
    have h𝔭0 : 𝔭 ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField h𝔭 (RingOfIntegers.not_isField K)
    obtain ⟨R', _, _, _, x, ρ₀, hx⟩ := hdiv 𝔭 h𝔭
    obtain ⟨κ, y'', hκ, hy'', h_eq⟩ := exists_infinitesimal_of_isDivisorialPoint hp hq hx hy
    have hκ' : κ.comp (algebraMap (𝓞 K) K) = (algebraMap R' (FractionRing R')).comp ρ₀ :=
      RingHom.ext hκ
    -- the zero section over `R'[ε]` lies in the domain of the chart `w j`
    have hgu : IsUnit (ρ₀ (g j)) := (hx.isUnit_iff _).2 hg
    let lam : Localization.Away (g j) →+* R' := IsLocalization.Away.lift (g j) hgu
    have hlam : lam.comp (algebraMap (𝓞 K) (Localization.Away (g j))) = ρ₀ :=
      IsLocalization.Away.lift_comp (g j) hgu
    have hbase : Spec.map (ofHom (dualMap lam)) ≫ algDualBase K (Localization.Away (g j)) =
        Spec.map (ofHom (dualMap ρ₀)) ≫ intDualBase K := by
      rw [algDualBase, sm_comp_assoc, ← dualMap_comp, hlam]
    have h0 : LandsIn (0 : Over.mk (Spec.map (ofHom (dualMap ρ₀)) ≫ intDualBase K) ⟶ B).left
        (W j) := zero_landsIn_of_dualMap lam hbase (hc.zero_landsIn j)
    -- the coordinates over `K'`
    have hb₁ := dualMap_comp_fieldDualBase (algebraMap R' (FractionRing R')) ρ₀ κ hκ'
    have hb₂ := dualMap_comp_genDualBase (K := K) κ
    have h_r : dualRestrict (algebraMap R' (FractionRing R')) hb₁ y'' = dualRestrict κ hb₂ τ' := by
      ext
      exact h_eq
    have hc1 := congrFun (tangentCoords_dualRestrict (z := w j)
      (algebraMap R' (FractionRing R')) hb₁ h0 hy'') k
    have hc2 := congrFun (tangentCoords_dualRestrict (z := w j) κ hb₂
      ((hc.isLieChart j).zero_landsIn (genDualBase_eq K)) hτ') k
    rw [h_r, hc2] at hc1
    have h_k : κ (tangentCoords (w j) τ' k).snd =
        algebraMap R' (FractionRing R') (tangentCoords (w j) y'' k).snd := by
      have h1 := congrArg TrivSqZeroExt.snd hc1
      simpa only [Function.comp_apply, snd_dualMap] using h1
    exact exists_notMem_mul_eq_of_local 𝔭 h𝔭0 (IsFractionRing.injective R' (FractionRing R')) ρ₀
      hx.injective hx.isUnit_iff κ hκ h_k
  obtain ⟨y', hy', hy'c⟩ := (mem_lieLattice_iff B z' hz').1 hmem
  refine ⟨y', hy', ?_⟩
  exact (eq_tangentOf hz' (genDualBase_eq K) hy'.isInfinitesimal_genericTangent).trans
    ((congrArg (tangentOf hz' (genDualBase_eq K)) hy'c).trans hτ'_eq.symm)

variable {ι ι' : Type} [Fintype ι] [Fintype ι'] {V : A.left.Opens} {z : ι → Γ(A.left, V)}
  {V' : B.left.Opens} {z' : ι' → Γ(B.left, V')}
  {m : O → Matrix ι ι (of K)} {m' : O → Matrix ι' ι' (of K)}

/-- **The tangent map of the correspondence sends the Lie lattice of `A` into the Lie lattice of
`B`**, when `A` has divisorial points above every maximal ideal and `B` is proper and smooth. -/
theorem map_genTangentMap_lieLattice_le [UniversallyClosed B.hom] (hdiv : HasDivisorialPoints A)
    {n : ℕ} (hsmB : SmoothOfRelativeDimension n B.hom)
    (hz : IsLieChart A (genericBase K) V z m) (hz' : IsLieChart B (genericBase K) V' z' m') :
    (lieLattice A z).map
        ((genTangentMapₗ hp hq z' hz hz' (genDualBase_eq K)).restrictScalars (𝓞 K)) ≤
      lieLattice B z' := by
  rintro _ ⟨c, hc, rfl⟩
  obtain ⟨y, hy, rfl⟩ := (mem_lieLattice_iff A z hz).1 hc
  obtain ⟨y', hy', h⟩ := exists_isIntegralTangent_genPush hp hq hdiv hsmB hy
  exact Submodule.subset_span ⟨y', hy', lieCoords_eq_genTangentMap hp hq hz hy h⟩

/-- **Two proper smooth integral models with the same generic fibre have the same Lie
lattice**: the tangent map of the correspondence sends the Lie lattice of `A` onto the Lie
lattice of `B`. -/
theorem map_genTangentEquiv_lieLattice [UniversallyClosed A.hom] [UniversallyClosed B.hom]
    (hdivA : HasDivisorialPoints A) (hdivB : HasDivisorialPoints B) {n n' : ℕ}
    (hsmA : SmoothOfRelativeDimension n A.hom) (hsmB : SmoothOfRelativeDimension n' B.hom)
    (hz : IsLieChart A (genericBase K) V z m) (hz' : IsLieChart B (genericBase K) V' z' m') :
    (lieLattice A z).map
        ((genTangentEquiv hp hq hz hz' (genDualBase_eq K) :
          (ι → K) →ₗ[K] (ι' → K)).restrictScalars (𝓞 K)) = lieLattice B z' := by
  refine le_antisymm (map_genTangentMap_lieLattice_le hp hq hdivA hsmB hz hz') fun c hc ↦ ?_
  have h1 : genTangentMap hq hp z hz' (genDualBase_eq K) c ∈ lieLattice A z :=
    map_genTangentMap_lieLattice_le hq hp hdivB hsmA hz' hz ⟨c, hc, rfl⟩
  exact ⟨_, h1, genTangentMap_genTangentMap hq hp hz' hz (genDualBase_eq K) c⟩

end New.Arakelov
