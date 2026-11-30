import Lib.CM.Colmez.GenericHomLieLattice
import Lib.CM.Colmez.GenericFibreHeight
import Lib.CM.Colmez.TangentTransport

/-!
# A homomorphism from the generic fibre is a transport of points with a tangent map

Let `A`, `B` be commutative group schemes over `Spec 𝓞 K`, `X` the generic fibre of `A` and
`q : X ⟶ B` additive on points (`New.Arakelov.IsAdditivePush`). The induced maps on the points
over the complex embeddings of `K` (`GenHom.complexPush`) send holomorphic families to
holomorphic families (`GenHom.holomorphicAt_genPush`), satisfy the chain rule with the tangent map
of `q` (`GenHom.fderiv_chart_genPush_eq_mulVec`), and — when `A` has divisorial points and `B` is
proper and smooth — the tangent map preserves the Lie lattices. So they form a transport
(`GenHom.isTangentTransport`), and erh-15's isogeny formula holds for `q`
(`IsFaltingsHeight.sub_eq_of_transport`) without `q` being extended to the integral models.

The first two statements repeat, for such a `q`, the proofs of `GenericFibreHeight.lean`.
-/

noncomputable section

namespace New.Arakelov

namespace GenHom

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TrivSqZeroExt CommRingCat NumberField
  MeasureTheory Matrix

variable {K : Type} [Field K] [NumberField K] {A B : Over (Spec (of (𝓞 K)))} [AddObj A] [AddObj B]
  {X : Over (Spec (of K))} [AddObj X] {O : Type} [Ring O] [ModuleObj O A] [ModuleObj O B]
  [ModuleObj O X] {p : (Over.map (genericBase K)).obj X ⟶ A}
  {q : (Over.map (genericBase K)).obj X ⟶ B}
  (hp : IsGroupBaseChange (R := O) (genericBase K) p)
  (hq : IsAdditivePush q)

/-- The map on the points over the complex base of an embedding `σ`. -/
abbrev complexPush (σ : K →+* ℂ) :
    (Over.mk (complexBase σ) ⟶ A) →+ (Over.mk (complexBase σ) ⟶ B) :=
  genPush hp hq (specMap_comp_genericBase σ)

omit [ModuleObj O B] in
lemma complexPush_left (σ : K →+* ℂ) (y : Over.mk (complexBase σ) ⟶ A) :
    (complexPush hp hq σ y).left = (complexLift hp σ y).left ≫ q.left := rfl

omit [ModuleObj O B] in
/-- **Corresponding families are holomorphic together.** If a family of complex points of `A`
is holomorphic at `w₀`, so is the corresponding family of complex points of `B`. -/
lemma holomorphicAt_genPush (σ : K →+* ℂ) {W : Type} [FinComplexSpace W]
    (φ : W → (Over.mk (complexBase σ) ⟶ A)) (w₀ : W)
    (hφ : HolomorphicAt (fun v ↦ (φ v).left) w₀) :
    HolomorphicAt (fun v ↦ (complexPush hp hq σ (φ v)).left) w₀ := by
  have h1 : HolomorphicAt (fun v ↦ (complexLift hp σ (φ v)).left) w₀ := by
    refine holomorphicAt_of_comp_generic hp σ (fun v ↦ complexLift hp σ (φ v)) w₀ ?_
    have h_eq : (fun v ↦ (complexLift hp σ (φ v)).left ≫ p.left) = fun v ↦ (φ v).left :=
      funext fun v ↦ complexLift_left_comp hp σ (φ v)
    rw [h_eq]
    exact hφ
  exact h1.comp_hom q.left

/-! ### The chain rule -/

variable {ι ι' : Type} [Fintype ι] [Fintype ι'] {V : A.left.Opens} {z : ι → Γ(A.left, V)}
  {V' : B.left.Opens} {z' : ι' → Γ(B.left, V')}
  {m : O → Matrix ι ι (of K)} {m' : O → Matrix ι' ι' (of K)}
  {P : Type} [FinComplexSpace P]

/-- **The chain rule through the common generic fibre.** For a family `e` of complex points of
`A`, additive and holomorphic at `0`, the derivatives at `0` of the coordinates `z'` of `B`
along the corresponding family of points of `B` are the image under `σ` of the matrix of the
tangent map of the map, applied to the derivatives of the coordinates `z` of `A`
along `e`. -/
theorem fderiv_chart_genPush_eq_mulVec [DecidableEq ι]
    (hz : IsLieChart A (genericBase K) V z m) (hz' : IsLieChart B (genericBase K) V' z' m')
    (σ : K →+* ℂ) (e : P →+ (Over.mk (complexBase σ) ⟶ A))
    (he : HolomorphicAt (fun v ↦ (e v).left) 0) (w : P) :
    (fun j ↦ fderiv ℂ
        (fun v ↦ PointFn.ofSection (z' j) (of ℂ) (complexPush hp hq σ (e v)).left) 0 w) =
      ((LinearMap.toMatrix' (genTangentMapₗ hp hq z' hz hz' (genDualBase_eq K))).map σ).mulVec
        (fun i ↦ fderiv ℂ (fun v ↦ PointFn.ofSection (z i) (of ℂ) (e v).left) 0 w) := by
  let e' : P →+ (Over.mk (complexBase σ) ⟶ B) := (complexPush hp hq σ).comp e
  have he' : HolomorphicAt (fun v ↦ (e' v).left) 0 := holomorphicAt_genPush hp hq σ (fun v ↦ e v) 0 he
  -- the family of points of `X` and its jet
  have hx : HolomorphicAt (fun v ↦ (complexLift hp σ (e v)).left) 0 := by
    refine holomorphicAt_of_comp_generic hp σ (fun v ↦ complexLift hp σ (e v)) 0 ?_
    have h_eq : (fun v ↦ (complexLift hp σ (e v)).left ≫ p.left) = fun v ↦ (e v).left :=
      funext fun v ↦ complexLift_left_comp hp σ (e v)
    rw [h_eq]
    exact he
  obtain ⟨τ, hτ⟩ := hx.exists_isJet (M := ℂ) (LinearMap.applyₗ w)
  obtain ⟨t, ht, y, h_jet, hy, h_coords⟩ := exists_tangent_of_jet (O := O) σ e he w
  obtain ⟨t', ht', y', h_jet', -, h_coords'⟩ := exists_tangent_of_jet (O := O) σ e' he' w
  obtain rfl : t = t' := ht.symm.trans ht'
  -- the jets of `e` and of `e'` are the images of the jet in `X`
  have hyA : y.left = τ ≫ p.left := by
    refine h_jet.unique ?_
    have h_eq : (fun v ↦ (e v).left) = fun v ↦ (complexLift hp σ (e v)).left ≫ p.left :=
      funext fun v ↦ (complexLift_left_comp hp σ (e v)).symm
    rw [h_eq]
    exact hτ.comp_hom p.left
  have hyB : y'.left = τ ≫ q.left := h_jet'.unique (hτ.comp_hom q.left)
  have hτbase : τ ≫ X.hom = Spec.map (ofHom σ ≫ ofHom (inlHom ℂ ℂ)) := by
    have h1 := hτ.comp_base_eq (s := X.hom) (b := Spec.map (ofHom σ))
      fun v ↦ Over.w (complexLift hp σ (e v))
    rw [h1, Spec.map_comp]
  let yX : Over.mk (Spec.map (ofHom σ ≫ ofHom (inlHom ℂ ℂ))) ⟶ X := Over.homMk τ hτbase
  have h1 : pushPoint p ht yX = y := Over.OverMorphism.ext hyA.symm
  have h2 : pushPoint q ht yX = y' := Over.OverMorphism.ext hyB.symm
  have h_eq : y' = genPush hp hq ht y := by
    rw [← h1, genPush_pushPoint, h2]
  funext j
  have h3 := h_coords' z' hz' j
  rw [h_eq, snd_tangentCoords_genPush hp hq hz ht hy j,
    genTangentMap_eq_mulVec hp hq hz hz' ht] at h3
  rw [show (fun i ↦ fderiv ℂ (fun v ↦ PointFn.ofSection (z i) (of ℂ) (e v).left) 0 w) =
    fun i ↦ (tangentCoords z y i).snd from funext fun i ↦ (h_coords z hz i).symm]
  exact h3.symm

/-- **A homomorphism from the generic fibre is a transport of points with a tangent map.** -/
theorem isTangentTransport [DecidableEq ι] [UniversallyClosed B.hom]
    (hdiv : HasDivisorialPoints A) {n : ℕ} (hsmB : SmoothOfRelativeDimension n B.hom)
    (hz : IsLieChart A (genericBase K) V z m) (hz' : IsLieChart B (genericBase K) V' z' m') :
    IsTangentTransport z z' (fun σ ↦ complexPush hp hq σ)
      (genTangentMapₗ hp hq z' hz hz' (genDualBase_eq K)) where
  holomorphic σ _ _ e he := holomorphicAt_genPush hp hq σ (fun v ↦ e v) 0 he
  chain σ _ _ e he w := fderiv_chart_genPush_eq_mulVec hp hq hz hz' σ e he w
  lie := map_genTangentMap_lieLattice_le hp hq hdiv hsmB hz hz'

omit [ModuleObj O B] in
/-- The map on complex points is `q` on the point of the generic fibre under a complex point of
`A`. -/
lemma complexPush_eq (σ : K →+* ℂ) (y : Over.mk (complexBase σ) ⟶ A) :
    complexPush hp hq σ y = pushPoint q (specMap_comp_genericBase σ) (complexLift hp σ y) := rfl

end GenHom

end New.Arakelov
