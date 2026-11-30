import Lib.CM.Colmez.PeriodDatumExists
import Lib.CM.Colmez.HolomorphicFibreLift

/-!
# From a uniformisation of the complex fibre to period data and the Faltings height

Let `A` be a commutative group scheme over `Spec 𝓞 K`, `σ : K →+* ℂ`, and `A'` its fibre over
`ℂ` at `σ` (`New.IsGroupBaseChange (complexBase σ) p`). A uniformisation `u` of `A'` by `ℂ^ι` in
the sense of `New.Uniformisation` (the object the complex uniformisation of CM abelian varieties
supplies) gives a uniformising family of points of `A` over the complex base with all the
properties asked by `New.Arakelov.exists_isPeriodDatum`:

* kernel, surjectivity and holomorphy are transported by the bijection `fibrePointEquiv` between
  complex points of `A'` and points of `A` over the complex base;
* the immersion at `0` is `New.Uniformisation.isHolomorphicImmersionAt_of_isPullback`;
* the universal property needs that a family of points of `A` over the complex base which is
  holomorphic at `0` is holomorphic as a family of points of the fibre `A'`: this is
  `New.HasGermAt.of_complexFibre`.

Hence `exists_isPeriodDatum_of_uniformisation` and, with a uniformisation of the fibre at every
embedding, `exists_isFaltingsHeight_of_uniformisation`: **the Faltings height of `A` in a chart
exists.** A uniformisation by another space `W` is first transported to `ℂ^ι` along a linear
isomorphism (`dim W = #ι`); this file does not do that step.
-/

noncomputable section

namespace New.Arakelov

open CategoryTheory AlgebraicGeometry CommRingCat NumberField MonoidalCategory

variable {K : Type} [Field K] [NumberField K] {A : Over (Spec (of (𝓞 K)))} [AddObj A]
  {O : Type} [Ring O] [ModuleObj O A] {σ : K →+* ℂ}
  {A' : Over (Spec (of ℂ))} [AddObj A'] [ModuleObj O A']
  {p : (Over.map (complexBase σ)).obj A' ⟶ A}

variable (σ) in
/-- The complex base, as an object over the integers, is the image of the unit object over `ℂ`. -/
def complexUnitIso :
    Over.mk (complexBase σ) ≅ (Over.map (complexBase σ)).obj (𝟙_ (Over (Spec (of ℂ)))) :=
  Over.isoMk (Iso.refl _) (by simp)

/-- The complex points of the fibre `A'` are the points of `A` over the complex base, as additive
groups. (The same construction as `complexPointEquiv` for a cubical fibre model, for any `A`.) -/
def fibrePointEquiv (h : IsGroupBaseChange (complexBase σ) p) :
    ComplexPoint A' ≃+ (Over.mk (complexBase σ) ⟶ A) where
  toFun x := (complexUnitIso σ).hom ≫ h.pointEquiv x
  invFun t := h.pointEquiv.symm ((complexUnitIso σ).inv ≫ t)
  left_inv x := by simp
  right_inv t := by simp
  map_add' x y := by simp [comp_add]

omit [NumberField K] in
lemma fibrePointEquiv_left (h : IsGroupBaseChange (complexBase σ) p) (x : ComplexPoint A') :
    (fibrePointEquiv h x).left = x.left ≫ p.left := by
  simp [fibrePointEquiv, complexUnitIso, IsGroupBaseChange.pointEquiv_apply]

variable {ι : Type} [Fintype ι] [DecidableEq ι] {V : A.left.Opens} {z : ι → Γ(A.left, V)}
  {m : O → Matrix ι ι (of K)}

/-- **A uniformisation of the complex fibre gives a period datum.** -/
theorem exists_isPeriodDatum_of_uniformisation (hz : IsLieChart A (genericBase K) V z m)
    (hp : IsGroupBaseChange (complexBase σ) p) (u : Uniformisation A' (ι → ℂ)) :
    ∃ (P : Matrix ι ι ℂ) (κ : ℝ), P.det ≠ 0 ∧ 0 < κ ∧ IsPeriodDatum A z σ P κ := by
  let e : (ι → ℂ) →+ (Over.mk (complexBase σ) ⟶ A) :=
    (fibrePointEquiv hp).toAddMonoidHom.comp u.expMap
  have h_left (v : ι → ℂ) : (e v).left = atGeneric u.expMap v ≫ p.left := by
    change (fibrePointEquiv hp (u.expMap v)).left = _
    rw [fibrePointEquiv_left]
    rfl
  have h_fun : (fun v ↦ (e v).left) = fun v ↦ atGeneric u.expMap v ≫ p.left := funext h_left
  refine exists_isPeriodDatum (O := O) hz σ e u.lattice (fun w ↦ ?_)
    ((fibrePointEquiv hp).surjective.comp u.surjective) (fun w ↦ ?_) ?_ ?_
  · change fibrePointEquiv hp (u.expMap w) = 0 ↔ _
    rw [map_eq_zero_iff _ (fibrePointEquiv hp).injective, u.eq_zero_iff]
  · rw [h_fun]
    exact (u.holomorphicAt w).comp_hom p.left
  · rw [h_fun]
    exact u.isHolomorphicImmersionAt_of_isPullback hp.isPullback 0
  · intro W _ γ hγ
    -- the family of points of the fibre
    let γ' : W →+ ComplexPoint A' := (fibrePointEquiv hp).symm.toAddMonoidHom.comp γ
    have hγ'_left (v : W) : (γ' v).left ≫ p.left = (γ v).left := by
      rw [← fibrePointEquiv_left hp]
      exact congrArg CommaMorphism.left ((fibrePointEquiv hp).apply_symm_apply (γ v))
    have hγ'_hol : HolomorphicAt (atGeneric γ') 0 := by
      refine HasGermAt.of_complexFibre hp.isPullback (φ := fun v ↦ (γ' v).left)
        (fun v ↦ ?_) ?_
      · simp
      · rw [show (fun v ↦ (γ' v).left ≫ p.left) = fun v ↦ (γ v).left from funext hγ'_left]
        exact hγ
    obtain ⟨F, hF⟩ := u.universal γ' hγ'_hol
    refine ⟨F, fun v ↦ ?_⟩
    change fibrePointEquiv hp (u.expMap (F v)) = γ v
    rw [hF v]
    exact (fibrePointEquiv hp).apply_symm_apply (γ v)

/-- **Existence of the Faltings height from uniformisations of the complex fibres.** If, for
every embedding `σ : K →+* ℂ`, the fibre of `A` over `ℂ` at `σ` (some base change `A'` of `A`
along the complex base) has a uniformisation by `ℂ^ι`, then some real number is the Faltings
height of `A` computed in the chart `z`. -/
theorem exists_isFaltingsHeight_of_uniformisation (hz : IsLieChart A (genericBase K) V z m)
    (h : ∀ σ : K →+* ℂ, ∃ (A' : Over (Spec (of ℂ))) (_ : AddObj A') (_ : ModuleObj O A')
      (p : (Over.map (complexBase σ)).obj A' ⟶ A) (_ : IsGroupBaseChange (complexBase σ) p),
      Nonempty (Uniformisation A' (ι → ℂ))) :
    ∃ x : ℝ, IsFaltingsHeight A z x := by
  have h' (σ : K →+* ℂ) : ∃ (P : Matrix ι ι ℂ) (κ : ℝ),
      P.det ≠ 0 ∧ 0 < κ ∧ IsPeriodDatum A z σ P κ := by
    obtain ⟨A', _, _, p, hp, ⟨u⟩⟩ := h σ
    exact exists_isPeriodDatum_of_uniformisation hz hp u
  choose P κ hP hκ hPD using h'
  exact ⟨faltingsHeightInChart A z P hP κ hκ, P, hP, κ, hκ, hPD, rfl⟩

end New.Arakelov
