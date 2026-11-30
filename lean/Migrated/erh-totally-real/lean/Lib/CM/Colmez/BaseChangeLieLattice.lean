import Lib.CM.Colmez.LieLatticeSmooth
import Lib.CM.Colmez.BaseChangeChart
import Lib.CM.Colmez.LatticeScalarExtension
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.Algebra.Module.FinitePresentation

/-!
# The Lie lattice of the base change of a group scheme to a larger number field

Let `K ⊆ K'` be number fields, `A` a commutative group scheme over `Spec 𝓞 K` and `A'` its base
change to `Spec 𝓞 K'` (`New.IsGroupBaseChange (intBase K K') p`). For a chart `z` at the origin
of the generic fibre of `A`, the pulled-back functions `New.pullChart p z` are a chart at the
origin of the generic fibre of `A'` (`isLieChart_pullChart`), and

* the image in `K'^ι` of the Lie lattice of `A` lies in the Lie lattice of `A'`
  (`comp_mem_lieLattice_baseChange`): an integral tangent vector of `A` restricts to `𝓞 K'[ε]`;
* if `A` has a cover by charts at the zero section (`IsChartCover`), the Lie lattice of `A'` lies
  in the `𝓞 K'`-span of that image (`lieLattice_baseChange_le_span`): an integral tangent vector
  of `A'` is a point of `A` over `𝓞 K'[ε]`; over each `𝓞 K'[1/g j]` its coordinates in the chart
  `w j` are integral, and vectors of `K'^ι` with this property are combinations of vectors of
  `K^ι` with the same property over `𝓞 K[1/g j]` (`New.mem_span_map_of_forall_exists_pow_mul`,
  using that `𝓞 K'` is a finitely generated projective `𝓞 K`-module);
* so for `A` smooth the Lie lattice of `A'` is the `𝓞 K'`-span of the image of the Lie lattice of
  `A` (`lieLattice_baseChange`).
-/

noncomputable section

namespace New.Arakelov

open CategoryTheory AlgebraicGeometry TrivSqZeroExt CommRingCat NumberField

variable (K K' : Type) [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K K']

/-- The morphism `Spec 𝓞 K' ⟶ Spec 𝓞 K` of an extension of number fields. -/
abbrev intBase : Spec (of (𝓞 K')) ⟶ Spec (of (𝓞 K)) :=
  Spec.map (ofHom (algebraMap (𝓞 K) (𝓞 K')))

lemma genericBase_comp_intBase :
    genericBase K' ≫ intBase K K' = Spec.map (ofHom (algebraMap K K')) ≫ genericBase K := by
  rw [genericBase, intBase, genericBase, ← Spec.map_comp, ← Spec.map_comp]
  refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x ↦ ?_))
  change algebraMap (𝓞 K') K' (algebraMap (𝓞 K) (𝓞 K') x) =
    algebraMap K K' (algebraMap (𝓞 K) K x)
  rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]

lemma intDualBase_comp_intBase :
    Spec.map (ofHom (dualMap (algebraMap (𝓞 K) (𝓞 K')))) ≫ intDualBase K =
      intDualBase K' ≫ intBase K K' := by
  rw [intDualBase, intDualBase, intBase, ← Spec.map_comp, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, dualMap_comp_inlHom]

lemma genDualBase_comp_intBase :
    Spec.map (ofHom (dualMap (algebraMap K K'))) ≫ genDualBase K =
      genDualBase K' ≫ intBase K K' := by
  simp only [genDualBase, intDualBase, intBase, ← Spec.map_comp, Category.assoc]
  refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x ↦ ?_))
  change dualMap (algebraMap K K') (dualIncl K (inl x)) =
    dualIncl K' (inl (algebraMap (𝓞 K) (𝓞 K') x))
  ext
  · simp [dualMap, dualIncl, ← IsScalarTower.algebraMap_apply]
  · simp [dualMap, dualIncl]

omit [NumberField K] in
lemma dualMap_comp_intDualBase_comp_intBase :
    Spec.map (ofHom (dualMap (algebraMap (𝓞 K') K'))) ≫ intDualBase K' ≫ intBase K K' =
      genDualBase K' ≫ intBase K K' :=
  (Category.assoc _ _ _).symm

variable {K K'} {A : Over (Spec (of (𝓞 K)))} [AddObj A] {A' : Over (Spec (of (𝓞 K')))}
  [AddObj A'] {O : Type} [Ring O] [ModuleObj O A] [ModuleObj O A']
  {p : (Over.map (intBase K K')).obj A' ⟶ A}
  {ι : Type} [Fintype ι] {V : A.left.Opens} {z : ι → Γ(A.left, V)} {m : O → Matrix ι ι (of K)}

/-- **The pulled-back chart is a chart at the origin of the generic fibre of the base
change.** -/
theorem isLieChart_pullChart [DecidableEq ι] (h : IsGroupBaseChange (intBase K K') p)
    (hz : IsLieChart A (genericBase K) V z m) :
    IsLieChart A' (genericBase K') (p.left ⁻¹ᵁ V) (pullChart p z)
      (fun a ↦ (m a).map (ofHom (algebraMap K K'))) :=
  IsLieChart.baseChange_of_comp h (ofHom (algebraMap K K')) (genericBase_comp_intBase K K') hz

omit [NumberField K] [AddObj A] [AddObj A'] in
/-- The image in `A` of the restriction to `K'[ε]` of a point of `A'` over `𝓞 K'[ε]` is the
restriction of its image. -/
lemma pushPoint_genericTangent (y' : Over.mk (intDualBase K') ⟶ A') :
    pushPoint p (rfl : genDualBase K' ≫ intBase K K' = _) (genericTangent A' y') =
      dualRestrict (algebraMap (𝓞 K') K') (dualMap_comp_intDualBase_comp_intBase K K')
        (pushPoint p (rfl : intDualBase K' ≫ intBase K K' = _) y') := by
  ext
  simp only [pushPoint, genericTangent, dualRestrict, Over.comp_left, Over.homMk_left,
    Category.assoc]
  rfl

omit [AddObj A] in
/-- The restriction to `K'[ε]` of the base change to `𝓞 K'[ε]` of a point of `A` over `𝓞 K[ε]`
is the base change to `K'[ε]` of its restriction to `K[ε]`. -/
lemma dualRestrict_dualRestrict_intBase (y : Over.mk (intDualBase K) ⟶ A) :
    dualRestrict (algebraMap (𝓞 K') K') (dualMap_comp_intDualBase_comp_intBase K K')
        (dualRestrict (algebraMap (𝓞 K) (𝓞 K')) (intDualBase_comp_intBase K K') y) =
      dualRestrict (algebraMap K K') (genDualBase_comp_intBase K K') (genericTangent A y) := by
  have h1 : Spec.map (ofHom (dualMap ((algebraMap (𝓞 K') K').comp
      (algebraMap (𝓞 K) (𝓞 K'))))) ≫ intDualBase K = genDualBase K' ≫ intBase K K' := by
    rw [dualMap_comp, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc,
      intDualBase_comp_intBase]
    rfl
  have h2 : Spec.map (ofHom (dualMap ((algebraMap K K').comp (algebraMap (𝓞 K) K)))) ≫
      intDualBase K = genDualBase K' ≫ intBase K K' := by
    rw [dualMap_comp, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
    exact genDualBase_comp_intBase K K'
  have h3 : (algebraMap (𝓞 K') K').comp (algebraMap (𝓞 K) (𝓞 K')) =
      (algebraMap K K').comp (algebraMap (𝓞 K) K) := by
    rw [← IsScalarTower.algebraMap_eq, ← IsScalarTower.algebraMap_eq]
  refine (dualRestrict_dualRestrict _ _ (intDualBase_comp_intBase K K') _ h1 y).trans ?_
  refine (dualRestrict_eq_of_eq h3 h1 h2 y).trans ?_
  exact (dualRestrict_dualRestrict (algebraMap (𝓞 K) K) (algebraMap K K')
    (rfl : _ = genDualBase K) (genDualBase_comp_intBase K K') h2 y).symm

/-- **The image of the Lie lattice lies in the Lie lattice of the base change.** -/
theorem comp_mem_lieLattice_baseChange (h : IsGroupBaseChange (intBase K K') p)
    (hz : IsLieChart A (genericBase K) V z m) {m₁ : O → Matrix ι ι (of K')}
    (hz' : IsLieChart A' (genericBase K') (p.left ⁻¹ᵁ V) (pullChart p z) m₁) {c : ι → K}
    (hc : c ∈ lieLattice A z) : algebraMap K K' ∘ c ∈ lieLattice A' (pullChart p z) := by
  obtain ⟨y, hy, rfl⟩ := (mem_lieLattice_iff A z hz).1 hc
  have hy₁ : IsInfinitesimal (dualFst (𝓞 K'))
      (dualRestrict (algebraMap (𝓞 K) (𝓞 K')) (intDualBase_comp_intBase K K') y) :=
    isInfinitesimal_dualRestrict _ _ hy
  obtain ⟨y', hy', -⟩ := h.existsUnique_push_eq (u := intDualBase K') rfl
    (dualRestrict (algebraMap (𝓞 K) (𝓞 K')) (intDualBase_comp_intBase K K') y)
  refine (mem_lieLattice_iff A' _ hz').2
    ⟨y', (h.isInfinitesimal_push_iff _ rfl y').1 (hy' ▸ hy₁), funext fun i ↦ ?_⟩
  simp only [lieCoords, Function.comp_apply]
  rw [h.tangentCoords_pull z rfl (genericTangent A' y'), pushPoint_genericTangent, hy',
    dualRestrict_dualRestrict_intBase,
    tangentCoords_dualRestrict (z := z) (algebraMap K K') (genDualBase_comp_intBase K K')
      (hz.zero_landsIn (inlHom_comp_genericBase K)) hy.isInfinitesimal_genericTangent,
    Function.comp_apply, snd_dualMap]

/-- The dual numbers over `K'` lie over the generic point of `Spec 𝓞 K`. -/
lemma genDualBase_eq_of_algebra (K K' : Type) [Field K] [NumberField K] [Field K']
    [NumberField K'] [Algebra K K'] :
    Spec.map (ofHom (algebraMap K K') ≫ ofHom (inlHom K' K')) ≫ genericBase K =
      genDualBase K' ≫ intBase K K' := by
  rw [Spec.map_comp, Category.assoc, ← genericBase_comp_intBase K K', ← Category.assoc,
    inlHom_comp_genericBase K']

section Cover

variable {J : Type} {g : J → 𝓞 K} {S : J → Type} [∀ j, CommRing (S j)]
  [∀ j, Algebra (𝓞 K) (S j)] {ρ : ∀ j, S j →+* K} {κ : J → Type} [∀ j, Fintype (κ j)]
  {W : J → A.left.Opens} {w : ∀ j, κ j → Γ(A.left, W j)}
  {m' : ∀ j, O → Matrix (κ j) (κ j) (of K)} [∀ j, IsLocalization.Away (g j) (S j)]
  [DecidableEq ι]

/-- **The Lie lattice of the base change lies in the span of the image of the Lie lattice**,
for a group scheme with a cover by charts at the zero section. -/
theorem lieLattice_baseChange_le_span (h : IsGroupBaseChange (intBase K K') p)
    (hc : IsChartCover A g S ρ W w m') (hz : IsLieChart A (genericBase K) V z m)
    {m₁ : O → Matrix ι ι (of K')}
    (hz' : IsLieChart A' (genericBase K') (p.left ⁻¹ᵁ V) (pullChart p z) m₁) :
    lieLattice A' (pullChart p z) ≤ Submodule.span (𝓞 K')
      ((fun c : ι → K ↦ algebraMap K K' ∘ c) '' (lieLattice A z : Set (ι → K))) := by
  intro c' hc'
  obtain ⟨y', hy', rfl⟩ := (mem_lieLattice_iff A' _ hz').1 hc'
  -- the image `Y` of `y'` in `A`, and its restriction `τ'` to `K'[ε]`
  have hY : IsInfinitesimal (dualFst (𝓞 K'))
      (pushPoint p (rfl : intDualBase K' ≫ intBase K K' = _) y') :=
    (h.isInfinitesimal_push_iff _ rfl y').2 hy'
  have hτ' : IsInfinitesimal (dualFst K')
      (dualRestrict (algebraMap (𝓞 K') K') (dualMap_comp_intDualBase_comp_intBase K K')
        (pushPoint p (rfl : intDualBase K' ≫ intBase K K' = _) y')) :=
    isInfinitesimal_dualRestrict _ _ hY
  have hcoords : (fun i ↦ (tangentCoords z
      (dualRestrict (algebraMap (𝓞 K') K') (dualMap_comp_intDualBase_comp_intBase K K')
        (pushPoint p (rfl : intDualBase K' ≫ intBase K K' = _) y')) i).snd) =
      lieCoords A' (pullChart p z) y' := by
    funext i
    simp only [lieCoords]
    rw [h.tangentCoords_pull z rfl (genericTangent A' y'), pushPoint_genericTangent]
  have hτ_eq : dualRestrict (algebraMap (𝓞 K') K') (dualMap_comp_intDualBase_comp_intBase K K')
      (pushPoint p (rfl : intDualBase K' ≫ intBase K K' = _) y') =
      tangentOf hz (genDualBase_eq_of_algebra K K') (lieCoords A' (pullChart p z) y') :=
    (eq_tangentOf hz (genDualBase_eq_of_algebra K K') hτ').trans
      (congrArg (tangentOf hz (genDualBase_eq_of_algebra K K')) hcoords)
  have : Module.FinitePresentation (𝓞 K) (𝓞 K') := Module.finitePresentation_of_finite _ _
  have : Module.Projective (𝓞 K) (𝓞 K') := Module.Flat.projective_of_finitePresentation
  have : IsLocalization (Algebra.algebraMapSubmonoid (𝓞 K') (nonZeroDivisors (𝓞 K))) K' :=
    IsIntegralClosure.isLocalization (𝓞 K) K K' (𝓞 K')
  refine mem_span_map_of_forall_exists_pow_mul (R := 𝓞 K) (R' := 𝓞 K') (K := K) (K' := K')
    (FaithfulSMul.algebraMap_injective (𝓞 K') K') g
    (fun j ↦ LinearMap.toMatrix' (chartChangeEquiv (w j) hz (hc.isLieChart j)
      (genDualBase_eq K) : (ι → K) →ₗ[K] (κ j → K)))
    (lieLattice A z : Set (ι → K)) ?_ _ ?_
  · -- vectors of `K^ι` satisfying the local conditions lie in the Lie lattice of `A`
    intro c hcond
    rw [SetLike.mem_coe, mem_lieLattice_iff_of_isChartCover hc hz]
    intro j k
    obtain ⟨n, a, hna⟩ := hcond j k
    rw [LinearMap.toMatrix'_mulVec] at hna
    have h_alg (x : 𝓞 K) : ρ j (algebraMap (𝓞 K) (S j) x) = algebraMap (𝓞 K) K x :=
      congrFun (congrArg DFunLike.coe (hc.comp_algebraMap j)) x
    have h_inv : algebraMap (𝓞 K) K (g j) * ρ j (IsLocalization.Away.invSelf (g j)) = 1 := by
      rw [← h_alg, ← map_mul, IsLocalization.Away.mul_invSelf, map_one]
    refine ⟨algebraMap (𝓞 K) (S j) a * IsLocalization.Away.invSelf (g j) ^ n, ?_⟩
    rw [map_mul, map_pow, h_alg, ← hna, mul_right_comm, ← mul_pow, h_inv, one_pow, one_mul]
    rfl
  · -- the coordinates of `τ'` in the chart `w j` come from `𝓞 K'[1/g j]`
    intro j k
    have h_alg (x : 𝓞 K) : ρ j (algebraMap (𝓞 K) (S j) x) = algebraMap (𝓞 K) K x :=
      congrFun (congrArg DFunLike.coe (hc.comp_algebraMap j)) x
    have hg0 : algebraMap (𝓞 K) K (g j) ≠ 0 := by
      rw [← h_alg]
      exact ((IsLocalization.Away.algebraMap_isUnit (S := S j) (g j)).map (ρ j)).ne_zero
    have hg'0 : algebraMap (𝓞 K') K' (algebraMap (𝓞 K) (𝓞 K') (g j)) ≠ 0 := by
      rw [← IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 K') K',
        IsScalarTower.algebraMap_apply (𝓞 K) K K']
      exact (map_ne_zero _).2 hg0
    -- the localisation `S' = 𝓞 K'[1/g j]`, its map `ρ'` to `K'` and the map `σ : S j → S'`
    let ρ' : Localization.Away (algebraMap (𝓞 K) (𝓞 K') (g j)) →+* K' :=
      IsLocalization.Away.lift (algebraMap (𝓞 K) (𝓞 K') (g j)) (g := algebraMap (𝓞 K') K')
        (isUnit_iff_ne_zero.2 hg'0)
    have hρ' : ρ'.comp (algebraMap (𝓞 K') (Localization.Away (algebraMap (𝓞 K) (𝓞 K') (g j)))) =
        algebraMap (𝓞 K') K' := IsLocalization.Away.lift_comp _ _
    let σ : S j →+* Localization.Away (algebraMap (𝓞 K) (𝓞 K') (g j)) :=
      IsLocalization.Away.lift (g j)
        (g := (algebraMap (𝓞 K') (Localization.Away (algebraMap (𝓞 K) (𝓞 K') (g j)))).comp
          (algebraMap (𝓞 K) (𝓞 K')))
        (IsLocalization.Away.algebraMap_isUnit (algebraMap (𝓞 K) (𝓞 K') (g j)))
    have hσ : σ.comp (algebraMap (𝓞 K) (S j)) =
        (algebraMap (𝓞 K') (Localization.Away (algebraMap (𝓞 K) (𝓞 K') (g j)))).comp
          (algebraMap (𝓞 K) (𝓞 K')) := IsLocalization.Away.lift_comp _ _
    have ht' : Spec.map (ofHom (dualMap σ)) ≫ algDualBase K (S j) =
        Spec.map (ofHom (dualMap (algebraMap (𝓞 K')
          (Localization.Away (algebraMap (𝓞 K) (𝓞 K') (g j)))))) ≫
          intDualBase K' ≫ intBase K K' := by
      rw [← intDualBase_comp_intBase K K', algDualBase, ← Spec.map_comp_assoc,
        ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp,
        ← dualMap_comp, ← dualMap_comp, hσ]
    have h0' := zero_landsIn_of_dualMap (A := A) σ ht' (hc.zero_landsIn j)
    have hYj : IsInfinitesimal
        (dualFst (Localization.Away (algebraMap (𝓞 K) (𝓞 K') (g j))))
        (dualRestrict (algebraMap (𝓞 K') (Localization.Away (algebraMap (𝓞 K) (𝓞 K') (g j))))
          rfl (pushPoint p (rfl : intDualBase K' ≫ intBase K K' = _) y')) :=
      isInfinitesimal_dualRestrict _ _ hY
    have hρ't : Spec.map (ofHom (dualMap ρ')) ≫
        Spec.map (ofHom (dualMap (algebraMap (𝓞 K')
          (Localization.Away (algebraMap (𝓞 K) (𝓞 K') (g j)))))) ≫
          intDualBase K' ≫ intBase K K' = genDualBase K' ≫ intBase K K' := by
      rw [← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, ← dualMap_comp, hρ']
      exact dualMap_comp_intDualBase_comp_intBase K K'
    have h1 : Spec.map (ofHom (dualMap (ρ'.comp (algebraMap (𝓞 K')
        (Localization.Away (algebraMap (𝓞 K) (𝓞 K') (g j))))))) ≫
        intDualBase K' ≫ intBase K K' = genDualBase K' ≫ intBase K K' := by
      rw [hρ']
      exact dualMap_comp_intDualBase_comp_intBase K K'
    have hYjτ := (dualRestrict_dualRestrict _ _ rfl hρ't h1
      (pushPoint p (rfl : intDualBase K' ≫ intBase K K' = _) y')).trans
      (dualRestrict_eq_of_eq hρ' h1 (dualMap_comp_intDualBase_comp_intBase K K') _)
    have hcoordj := congrFun (tangentCoords_dualRestrict (z := w j) ρ' hρ't h0' hYj) k
    obtain ⟨n, a, hna⟩ := IsLocalization.Away.surj (algebraMap (𝓞 K) (𝓞 K') (g j))
      (tangentCoords (w j) (dualRestrict (algebraMap (𝓞 K')
        (Localization.Away (algebraMap (𝓞 K) (𝓞 K') (g j)))) rfl
        (pushPoint p (rfl : intDualBase K' ≫ intBase K K' = _) y')) k).snd
    refine ⟨n, a, ?_⟩
    have hmul : ((LinearMap.toMatrix' (chartChangeEquiv (w j) hz (hc.isLieChart j)
        (genDualBase_eq K) : (ι → K) →ₗ[K] (κ j → K))).map (algebraMap K K')).mulVec
        (lieCoords A' (pullChart p z) y') k =
        (tangentCoords (w j) (tangentOf hz (genDualBase_eq_of_algebra K K')
          (lieCoords A' (pullChart p z) y')) k).snd :=
      (congrFun (chartChange_eq_mulVec (w j) hz (hc.isLieChart j)
        (genDualBase_eq_of_algebra K K') (lieCoords A' (pullChart p z) y')) k).symm
    have h_alg' (x : 𝓞 K') : ρ' (algebraMap (𝓞 K')
        (Localization.Away (algebraMap (𝓞 K) (𝓞 K') (g j))) x) = algebraMap (𝓞 K') K' x :=
      congrFun (congrArg DFunLike.coe hρ') x
    have hna' := congrArg ρ' hna
    rw [map_mul, map_pow, h_alg', h_alg'] at hna'
    rw [hmul, ← hτ_eq, ← hYjτ, hcoordj, Function.comp_apply, snd_dualMap, ← hna',
      IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 K') K', mul_comm]

/-- **The Lie lattice of the base change is the span of the image of the Lie lattice**, for a
group scheme with a cover by charts at the zero section. -/
theorem lieLattice_baseChange_of_isChartCover (h : IsGroupBaseChange (intBase K K') p)
    (hc : IsChartCover A g S ρ W w m') (hz : IsLieChart A (genericBase K) V z m)
    {m₁ : O → Matrix ι ι (of K')}
    (hz' : IsLieChart A' (genericBase K') (p.left ⁻¹ᵁ V) (pullChart p z) m₁) :
    lieLattice A' (pullChart p z) = Submodule.span (𝓞 K')
      ((fun c : ι → K ↦ algebraMap K K' ∘ c) '' (lieLattice A z : Set (ι → K))) :=
  le_antisymm (lieLattice_baseChange_le_span h hc hz hz')
    (Submodule.span_le.2 fun _ ⟨_, hc₀, hc₁⟩ ↦
      hc₁ ▸ comp_mem_lieLattice_baseChange h hz hz' hc₀)

end Cover

/-- **The Lie lattice of the base change of a smooth commutative group scheme** over `Spec 𝓞 K`
to `Spec 𝓞 K'`, in the pulled-back chart, is the `𝓞 K'`-span of the image of the Lie
lattice. -/
theorem lieLattice_baseChange [DecidableEq ι] {n : ℕ}
    (h : IsGroupBaseChange (intBase K K') p) (hsm : SmoothOfRelativeDimension n A.hom)
    (hz : IsLieChart A (genericBase K) V z m) :
    lieLattice A' (pullChart p z) = Submodule.span (𝓞 K')
      ((fun c : ι → K ↦ algebraMap K K' ∘ c) '' (lieLattice A z : Set (ι → K))) := by
  classical
  obtain ⟨J, _, g, ρ, W, w, m', hc⟩ := exists_isChartCover (O := O) hsm
  exact lieLattice_baseChange_of_isChartCover h hc hz (isLieChart_pullChart h hz)

end New.Arakelov
