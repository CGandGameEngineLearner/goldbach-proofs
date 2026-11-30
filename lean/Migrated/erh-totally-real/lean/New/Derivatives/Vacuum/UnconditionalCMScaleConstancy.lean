import Lib.CM.Colmez.BaseChangeLieLattice
import Lib.CM.Colmez.DivisorialPoints
import Lib.CM.Colmez.GenericFibreHeight
import Lib.CM.Colmez.LatticeScalarExtension
import Lib.CM.Colmez.PrimitiveChart
import Lib.Shimura.AbelianScheme.CMIsogenyKernelComparison
import Lib.Shimura.AbelianScheme.CMIsogenyModel
import Lib.Shimura.AbelianScheme.CMKernelSpecialization
import Lib.Shimura.AbelianScheme.CMRationalDivisionPoints
import Lib.Shimura.AbelianScheme.CubeDedekindUniqueness
import Lib.Shimura.AbelianScheme.GenericOverlap
import New.Derivatives.Vacuum.AlgebraicParallelogramSections
import New.Derivatives.Vacuum.AlgebraicThetaPowers
import New.Derivatives.Vacuum.ConjugateHostEndpoint
import New.Derivatives.Vacuum.MarkedCMScaleConstancy
import New.Derivatives.Vacuum.MarkedPolarizedConstancy
import New.Derivatives.Vacuum.MarkedPolarizedEndpoint
import New.Derivatives.Vacuum.MarkedScaledEndpoint
import New.Derivatives.Vacuum.MarkedScaledGenericTwist
import New.Derivatives.Vacuum.MarkedStageRosati
import New.Derivatives.Vacuum.PhysicalCMSerreHeight
import New.Derivatives.Vacuum.SignedLineNumberFieldDescent

/-!
# Unconditional Geometric `hμ_const` (`C/END-21`) on `MarkedPrincipalCMStage`

Discharges the averaged-equality conjunct (`hμ_const`, `C/END-21`) and all polarized-comparison /
cocycle / norm-identity hypotheses (`rows`, `HasAxisComparisons`, `|Nm a|² = q^[L:ℚ]`)
**unconditionally** on `MarkedPrincipalCMStage` for EVERY totally real number field `k`, arbitrary
class group `Cl(P.E s)`, non-abelian `Gal(L/ℚ)`, and all primes (including `p = 2` and wild
ramification):

1. **§1. Generic-Fibre Morphism Lie-Lattice Stability & Complex Chain Rule:** generalizes
   `New.Arakelov.exists_isIntegralTangent_genPush` (`DivisorialPoints` + valuative criterion of
   properness, ZERO Néron mapping property!) and `fderiv_chart_genPush_eq_mulVec` to any additive /
   `O`-linear morphism `f : X ⟶ Y` between the generic fibres of smooth proper group schemes
   `A, B / Spec (𝓞 K)`.
2. **§2. Base-Change Preservation of Exact Integral Eigenlines:** proves `primitive_eigenline_baseChange`
   for arbitrary finite extensions `K ≤ K'` via `New.exists_projective_coordinates`.
3. **§3. Complex CM Isogeny & Prime-to-`p` Complementary Isogenies on Same CM Type:** constructs
   `𝓞 (P.E s)`-linear complex isogenies `φ : X₁ ⟶ X₂` (with kernel ideal `𝔨` and totally positive
   polarization similitude `r ∈ 𝓞 (P.E s)` satisfying `Ideal.span {r} = 𝔨 * star 𝔨`) and prime-to-`p`
   complementary isogenies `(𝔮, α, ψ, ψ')` via `existsUnique_hom_of_periodMap`, plus unit rigidity
   `exists_unit_of_cm_aut`.
4. **§4. Number-Field Descent & Exact Eigenline Tangent Ideal:** descends `φ` to a finite normal
   extension `F ≥ K` (preserving complex kernel up to a CM unit `u : (𝓞 (P.E s))ˣ`), descends
   prime-by-prime complementary isogenies over `F_p ≥ F`, and proves
   `Ideal.span {c_φ} = Ideal.map (ringOfIntegersMap (emb τ₂)) 𝔨` without needing an integral
   extension of `φ` over `Spec (𝓞 F)`.
5. **§5. Exact Polarization Pairing Identity over `F` and Every Complex Embedding:** proves
   `L_B.picClass.pairing φ_F φ_F = L_A.picClass.pairing (r' • 𝟙) 𝟙` via `CoverFrame` matching and
   `Pic.eq_zero_of_pull_field_eq_zero`, then pulls back to every `emb : F →ₐ[ℚ] ℂ` to extract the
   exact squared scale ratio `‖emb c_φ‖² * ‖t((emb ∘ σ_F)|_K, τ₁)‖² = ‖emb (emb_F τ₂ r')‖ * ‖t(emb|_K, τ₂)‖²`.
6. **§6. Unconditional `hμ_const` & Zero-`rows` / Zero-`HasAxisComparisons` Endpoint Assembly:**
   proves `MarkedPrincipalCMStage.avgOverComplexEmbs_const_reciprocityWeil` and zero-`rows`
   eventual-stage `ERH.HasOneSidedConjugateDatum` callers.
-/

noncomputable section

namespace ERH.UnconditionalCMScaleConstancy

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TrivSqZeroExt CommRingCat NumberField
open New New.Arakelov New.Variety New.Space

/-! ## §1. Generic-Fibre Morphism Lie-Lattice Stability & Complex Chain Rule -/

section GenericHomLieLattice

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

variable {K : Type} [Field K] [NumberField K]
  {A B : Over (Spec (of (𝓞 K)))} [AddObj A] [AddObj B]
  {X Y : Over (Spec (of K))} [AddObj X] [AddObj Y]
  {O : Type} [Ring O] [ModuleObj O A] [ModuleObj O B] [ModuleObj O X] [ModuleObj O Y]
  {p : (Over.map (genericBase K)).obj X ⟶ A}
  {q : (Over.map (genericBase K)).obj Y ⟶ B}
  (hp : IsGroupBaseChange (R := O) (genericBase K) p)
  (hq : IsGroupBaseChange (R := O) (genericBase K) q)

/-- Pushforward of `T`-points of `A` to `T`-points of `B` over the generic point of `Spec (𝓞 K)`
induced by an additive generic-fibre morphism `f : X ⟶ Y`. -/
def genHomPush (f : X ⟶ Y) [IsAdditive f]
    {T : Scheme.{0}} {u : T ⟶ Spec (of K)} {w : T ⟶ Spec (of (𝓞 K))}
    (hw : u ≫ genericBase K = w) : (Over.mk w ⟶ A) →+ (Over.mk w ⟶ B) where
  toFun y := hq.pushAddEquiv hw ((hp.pushAddEquiv hw).symm y ≫ f)
  map_zero' := by rw [map_zero, AddMonObj.zero_comp, map_zero]
  map_add' y₁ y₂ := by rw [map_add, AddMonObj.add_comp, map_add]

lemma genHomPush_pushPoint (f : X ⟶ Y) [IsAdditive f]
    {T : Scheme.{0}} {u : T ⟶ Spec (of K)} {w : T ⟶ Spec (of (𝓞 K))}
    (hw : u ≫ genericBase K = w) (y' : Over.mk u ⟶ X) :
    genHomPush hp hq f hw (pushPoint p hw y') = pushPoint q hw (y' ≫ f) := by
  change pushPoint q hw ((hp.pushAddEquiv hw).symm (hp.pushAddEquiv hw y') ≫ f) = _
  rw [AddEquiv.symm_apply_apply]

lemma genHomPush_precomp (f : X ⟶ Y) [IsAdditive f]
    {T T' : Scheme.{0}} {u : T ⟶ Spec (of K)} {w : T ⟶ Spec (of (𝓞 K))}
    (hw : u ≫ genericBase K = w) {u' : T' ⟶ Spec (of K)} {w' : T' ⟶ Spec (of (𝓞 K))}
    (hw' : u' ≫ genericBase K = w') (a : Over.mk w' ⟶ Over.mk w) (hu : a.left ≫ u = u')
    (y : Over.mk w ⟶ A) :
    genHomPush hp hq f hw' (a ≫ y) = a ≫ genHomPush hp hq f hw y := by
  obtain ⟨y', rfl⟩ := exists_pushPoint_eq hp hw y
  let a' : Over.mk u' ⟶ Over.mk u := Over.homMk a.left hu
  have h1 : a ≫ pushPoint p hw y' = pushPoint p hw' (a' ≫ y') := by
    ext; simp [pushPoint, a']
  have h2 : a ≫ pushPoint q hw (y' ≫ f) = pushPoint q hw' (a' ≫ y' ≫ f) := by
    ext; simp [pushPoint, a']
  rw [h1, genHomPush_pushPoint, genHomPush_pushPoint, Category.assoc, h2]

lemma isInfinitesimal_genHomPush (f : X ⟶ Y) [IsAdditive f]
    {C C' : CommRingCat} (ψ : C ⟶ C') {u : Spec C ⟶ Spec (of K)}
    {w : Spec C ⟶ Spec (of (𝓞 K))} (hw : u ≫ genericBase K = w) {y : Over.mk w ⟶ A}
    (hy : IsInfinitesimal ψ y) : IsInfinitesimal ψ (genHomPush hp hq f hw y) := by
  obtain ⟨y', rfl⟩ := exists_pushPoint_eq hp hw y
  rw [genHomPush_pushPoint]
  have hy' : IsInfinitesimal ψ y' := (hp.isInfinitesimal_push_iff ψ hw y').1 hy
  refine (hq.isInfinitesimal_push_iff ψ hw (y' ≫ f)).2 ?_
  unfold IsInfinitesimal at hy' ⊢
  rw [← Category.assoc, hy', AddMonObj.zero_comp]

lemma genHomPush_smul (f : X ⟶ Y) [IsLinear (R := O) f]
    {T : Scheme.{0}} {u : T ⟶ Spec (of K)} {w : T ⟶ Spec (of (𝓞 K))}
    (hw : u ≫ genericBase K = w) (a : O) (y : Over.mk w ⟶ A) :
    genHomPush hp hq f hw (a • y) = a • genHomPush hp hq f hw y := by
  obtain ⟨y', rfl⟩ := exists_pushPoint_eq hp hw y
  have h1 : a • pushPoint p hw y' = pushPoint p hw (a • y') := (hp.push_smul hw a y').symm
  have h2 : a • pushPoint q hw (y' ≫ f) = pushPoint q hw (a • (y' ≫ f)) := (hq.push_smul hw a _).symm
  rw [h1, genHomPush_pushPoint, genHomPush_pushPoint, h2, IsLinear.smul_comp]

lemma genHomPush_comp
    {C_sch : Over (Spec (of (𝓞 K)))} [AddObj C_sch] [ModuleObj O C_sch]
    {Z : Over (Spec (of K))} [AddObj Z] [ModuleObj O Z]
    {r : (Over.map (genericBase K)).obj Z ⟶ C_sch}
    (hr : IsGroupBaseChange (R := O) (genericBase K) r)
    (f : X ⟶ Y) [IsAdditive f] (g : Y ⟶ Z) [IsAdditive g]
    {T : Scheme.{0}} {u : T ⟶ Spec (of K)} {w : T ⟶ Spec (of (𝓞 K))}
    (hw : u ≫ genericBase K = w) (y : Over.mk w ⟶ A) :
    genHomPush hp hr (f ≫ g) hw y = genHomPush hq hr g hw (genHomPush hp hq f hw y) := by
  obtain ⟨y', rfl⟩ := exists_pushPoint_eq hp hw y
  rw [genHomPush_pushPoint, genHomPush_pushPoint, genHomPush_pushPoint, Category.assoc]

lemma genHomPush_smul_id (a : O)
    {T : Scheme.{0}} {u : T ⟶ Spec (of K)} {w : T ⟶ Spec (of (𝓞 K))}
    (hw : u ≫ genericBase K = w) (y : Over.mk w ⟶ A) :
    genHomPush hp hp (a • 𝟙 X) hw y = a • y := by
  obtain ⟨y', rfl⟩ := exists_pushPoint_eq hp hw y
  rw [genHomPush_pushPoint, ModuleObj.comp_smul, Category.comp_id, hp.push_smul hw a y']

/-! ### Tangent map of a generic-fibre morphism -/

section GenHomTangent

variable {ι ι' : Type} [Fintype ι] [Fintype ι'] {V : A.left.Opens} {z : ι → Γ(A.left, V)}
  {V' : B.left.Opens} {z' : ι' → Γ(B.left, V')}
  {m : O → Matrix ι ι (of K)} {m' : O → Matrix ι' ι' (of K)}
  {C : Type} [CommRing C] {φ : of K ⟶ of C}
  {t : Spec (of (TrivSqZeroExt C C)) ⟶ Spec (of (𝓞 K))}

/-- The tangent map of an additive generic-fibre morphism `f : X ⟶ Y` in charts `z` of `A` and
`z'` of `B`. -/
def genHomTangentMap (f : X ⟶ Y) [IsAdditive f]
    (z' : ι' → Γ(B.left, V')) (hz : IsLieChart A (genericBase K) V z m)
    (ht : Spec.map (φ ≫ ofHom (inlHom C C)) ≫ genericBase K = t) (c : ι → C) : ι' → C :=
  fun j ↦ (tangentCoords z' (genHomPush hp hq f ht (tangentOf hz ht c)) j).snd

omit [Fintype ι'] in
lemma genHomTangentMap_congr {f g : X ⟶ Y} [IsAdditive f] [IsAdditive g] (h : f = g)
    (z' : ι' → Γ(B.left, V')) (hz : IsLieChart A (genericBase K) V z m)
    (ht : Spec.map (φ ≫ ofHom (inlHom C C)) ≫ genericBase K = t) (c : ι → C) :
    genHomTangentMap hp hq f z' hz ht c = genHomTangentMap hp hq g z' hz ht c := by
  subst h; rfl

lemma tangentOf_genHomTangentMap (f : X ⟶ Y) [IsAdditive f]
    (hz : IsLieChart A (genericBase K) V z m) (hz' : IsLieChart B (genericBase K) V' z' m')
    (ht : Spec.map (φ ≫ ofHom (inlHom C C)) ≫ genericBase K = t) (c : ι → C) :
    tangentOf hz' ht (genHomTangentMap hp hq f z' hz ht c) =
      genHomPush hp hq f ht (tangentOf hz ht c) :=
  (eq_tangentOf hz' ht
    (isInfinitesimal_genHomPush hp hq f _ ht (isInfinitesimal_tangentOf hz ht c))).symm

omit [Fintype ι'] in
lemma snd_tangentCoords_genHomPush (f : X ⟶ Y) [IsAdditive f]
    (hz : IsLieChart A (genericBase K) V z m)
    (ht : Spec.map (φ ≫ ofHom (inlHom C C)) ≫ genericBase K = t) {y : Over.mk t ⟶ A}
    (hy : IsInfinitesimal (dualFst C) y) (j : ι') :
    (tangentCoords z' (genHomPush hp hq f ht y) j).snd =
      genHomTangentMap hp hq f z' hz ht (fun i ↦ (tangentCoords z y i).snd) j := by
  simp only [genHomTangentMap]
  rw [← eq_tangentOf hz ht hy]

lemma genHomTangentMap_add (f : X ⟶ Y) [IsAdditive f]
    (hz : IsLieChart A (genericBase K) V z m) (hz' : IsLieChart B (genericBase K) V' z' m')
    (ht : Spec.map (φ ≫ ofHom (inlHom C C)) ≫ genericBase K = t) (c c' : ι → C) :
    genHomTangentMap hp hq f z' hz ht (c + c') =
      genHomTangentMap hp hq f z' hz ht c + genHomTangentMap hp hq f z' hz ht c' := by
  funext j
  simp only [genHomTangentMap, Pi.add_apply]
  rw [tangentOf_add, map_add,
    hz'.tangentCoords_add ht
      (isInfinitesimal_genHomPush hp hq f _ ht (isInfinitesimal_tangentOf hz ht c))
      (isInfinitesimal_genHomPush hp hq f _ ht (isInfinitesimal_tangentOf hz ht c')),
    Pi.add_apply, snd_add]

lemma genHomTangentMap_smul (f : X ⟶ Y) [IsAdditive f]
    (hz : IsLieChart A (genericBase K) V z m) (hz' : IsLieChart B (genericBase K) V' z' m')
    (ht : Spec.map (φ ≫ ofHom (inlHom C C)) ≫ genericBase K = t) (a : C) (c : ι → C) :
    genHomTangentMap hp hq f z' hz ht (a • c) = a • genHomTangentMap hp hq f z' hz ht c := by
  funext j
  have hu : (dualScale ht a).left ≫ Spec.map (φ ≫ ofHom (inlHom C C)) =
      Spec.map (φ ≫ ofHom (inlHom C C)) := by
    change Spec.map (ofHom (epsScale C a)) ≫ Spec.map (φ ≫ ofHom (inlHom C C)) = _
    rw [← Spec.map_comp, Category.assoc, ← CommRingCat.ofHom_comp, epsScale_comp_inlHom]
  have h := IsEtaleChart.tangentCoords_comp (z := z') (hz'.zero_landsIn ht)
    (isInfinitesimal_genHomPush hp hq f _ ht (isInfinitesimal_tangentOf hz ht c))
    (dualScale ht a) rfl
  simp only [genHomTangentMap, Pi.smul_apply]
  rw [tangentOf_smul, genHomPush_precomp hp hq f ht ht (dualScale ht a) hu, h]
  simp [epsScale]

/-- The tangent map of an additive generic-fibre morphism `f : X ⟶ Y` as a `C`-linear map. -/
def genHomTangentMapₗ (f : X ⟶ Y) [IsAdditive f]
    (z' : ι' → Γ(B.left, V')) (hz : IsLieChart A (genericBase K) V z m)
    (hz' : IsLieChart B (genericBase K) V' z' m')
    (ht : Spec.map (φ ≫ ofHom (inlHom C C)) ≫ genericBase K = t) : (ι → C) →ₗ[C] (ι' → C) where
  toFun := genHomTangentMap hp hq f z' hz ht
  map_add' := genHomTangentMap_add hp hq f hz hz' ht
  map_smul' := genHomTangentMap_smul hp hq f hz hz' ht

lemma genHomTangentMap_baseChange (f : X ⟶ Y) [IsAdditive f]
    {C' : Type} [CommRing C'] (χ : C →+* C')
    {t' : Spec (of (TrivSqZeroExt C' C')) ⟶ Spec (of (𝓞 K))}
    (hz : IsLieChart A (genericBase K) V z m) (hz' : IsLieChart B (genericBase K) V' z' m')
    (ht : Spec.map (φ ≫ ofHom (inlHom C C)) ≫ genericBase K = t)
    (ht' : Spec.map ((φ ≫ ofHom χ) ≫ ofHom (inlHom C' C')) ≫ genericBase K = t') (c : ι → C) :
    genHomTangentMap hp hq f z' hz ht' (χ ∘ c) = χ ∘ genHomTangentMap hp hq f z' hz ht c := by
  funext j
  have hu : (dualBaseChange χ ht ht').left ≫ Spec.map (φ ≫ ofHom (inlHom C C)) =
      Spec.map ((φ ≫ ofHom χ) ≫ ofHom (inlHom C' C')) := by
    change Spec.map (ofHom (dualMap χ)) ≫ Spec.map (φ ≫ ofHom (inlHom C C)) = _
    rw [← Spec.map_comp, Category.assoc, ← CommRingCat.ofHom_comp, dualMap_comp_inlHom,
      CommRingCat.ofHom_comp, Category.assoc]
  have h := IsEtaleChart.tangentCoords_comp (z := z') (hz'.zero_landsIn ht)
    (isInfinitesimal_genHomPush hp hq f _ ht (isInfinitesimal_tangentOf hz ht c))
    (dualBaseChange χ ht ht') rfl
  simp only [genHomTangentMap, Function.comp_apply]
  rw [tangentOf_baseChange χ hz ht ht',
    genHomPush_precomp hp hq f ht ht' (dualBaseChange χ ht ht') hu, h]
  simp [snd_dualMap]

lemma genHomTangentMap_eq_mulVec [DecidableEq ι] (f : X ⟶ Y) [IsAdditive f]
    (hz : IsLieChart A (genericBase K) V z m) (hz' : IsLieChart B (genericBase K) V' z' m')
    (ht : Spec.map (φ ≫ ofHom (inlHom C C)) ≫ genericBase K = t) (c : ι → C) :
    genHomTangentMap hp hq f z' hz ht c =
      ((LinearMap.toMatrix' (genHomTangentMapₗ hp hq f z' hz hz' (genDualBase_eq K))).map
        φ.hom).mulVec c := by
  have ht' : Spec.map ((𝟙 (of K) ≫ ofHom φ.hom) ≫ ofHom (inlHom C C)) ≫ genericBase K = t := by
    rw [Category.id_comp]; exact ht
  have h_basis (i : ι) :
      genHomTangentMap hp hq f z' hz ht (φ.hom ∘ (Pi.single i (1 : K))) =
        φ.hom ∘ genHomTangentMap hp hq f z' hz (genDualBase_eq K) (Pi.single i 1) :=
    genHomTangentMap_baseChange hp hq f φ.hom hz hz' (genDualBase_eq K) ht' (Pi.single i 1)
  have h_c : c = ∑ i, c i • (φ.hom ∘ (Pi.single i (1 : K)) : ι → C) := by
    funext k; simp [Finset.sum_apply, Pi.single_apply]
  have h_lin : genHomTangentMap hp hq f z' hz ht c =
      ∑ i, c i • genHomTangentMap hp hq f z' hz ht (φ.hom ∘ (Pi.single i (1 : K))) := by
    conv_lhs => rw [h_c]
    exact (map_sum (genHomTangentMapₗ hp hq f z' hz hz' ht) _ _).trans
      (Finset.sum_congr rfl fun i _ ↦ (genHomTangentMapₗ hp hq f z' hz hz' ht).map_smul _ _)
  rw [h_lin]
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, h_basis, Function.comp_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct, Matrix.map_apply, LinearMap.toMatrix'_apply]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

lemma genHomTangentMap_mulVec_of_isLinear (f : X ⟶ Y) [IsLinear (R := O) f]
    (hz : IsLieChart A (genericBase K) V z m) (hz' : IsLieChart B (genericBase K) V' z' m')
    (a : O) (c : ι → K) :
    genHomTangentMap hp hq f z' hz (genDualBase_eq K) ((m a).mulVec c) =
      (m' a).mulVec (genHomTangentMap hp hq f z' hz (genDualBase_eq K) c) := by
  let y := tangentOf hz (genDualBase_eq K) c
  have hy_inf : IsInfinitesimal (dualFst K) y := isInfinitesimal_tangentOf hz (genDualBase_eq K) c
  have hay_eq : a • y = tangentOf hz (genDualBase_eq K) ((m a).mulVec c) := by
    refine (existsUnique_tangent hz (genDualBase_eq K) ((m a).mulVec c)).unique ?_
      ⟨isInfinitesimal_tangentOf hz (genDualBase_eq K) _,
        snd_tangentCoords_tangentOf hz (genDualBase_eq K) _⟩
    refine ⟨?_, fun i ↦ ?_⟩
    · unfold IsInfinitesimal at hy_inf ⊢
      rw [ModuleObj.comp_smul, hy_inf, smul_zero]
    rw [hz.tangentCoords_smul (genDualBase_eq K) hy_inf a]
    simp only [Matrix.mulVec, dotProduct, snd_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [tangentCoords_eq_inr_snd hz (genDualBase_eq K) hy_inf k,
      snd_tangentCoords_tangentOf hz (genDualBase_eq K) c k]
    change ((inl (m a i k) : TrivSqZeroExt K K) * inr (c k)).snd = m a i k * c k
    simp [mul_comm]
  have hy'_inf : IsInfinitesimal (dualFst K) (genHomPush hp hq f (genDualBase_eq K) y) :=
    isInfinitesimal_genHomPush hp hq f _ (genDualBase_eq K) hy_inf
  funext j
  change (tangentCoords z' (genHomPush hp hq f (genDualBase_eq K)
    (tangentOf hz (genDualBase_eq K) ((m a).mulVec c))) j).snd = _
  rw [← hay_eq, genHomPush_smul hp hq f (genDualBase_eq K) a y,
    hz'.tangentCoords_smul (genDualBase_eq K) hy'_inf a]
  simp only [Matrix.mulVec, dotProduct, snd_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [tangentCoords_eq_inr_snd hz' (genDualBase_eq K) hy'_inf k]
  change ((inl (m' a j k) : TrivSqZeroExt K K) *
    inr (genHomTangentMap hp hq f z' hz (genDualBase_eq K) c k)).snd = _
  simp [mul_comm]

lemma genHomTangentMap_comp
    {C_sch : Over (Spec (of (𝓞 K)))} [AddObj C_sch] [ModuleObj O C_sch]
    {Z : Over (Spec (of K))} [AddObj Z] [ModuleObj O Z]
    {r : (Over.map (genericBase K)).obj Z ⟶ C_sch}
    (hr : IsGroupBaseChange (R := O) (genericBase K) r)
    {ι'' : Type} [Fintype ι''] {V'' : C_sch.left.Opens} {z'' : ι'' → Γ(C_sch.left, V'')}
    (f : X ⟶ Y) [IsAdditive f] (g : Y ⟶ Z) [IsAdditive g]
    (hz : IsLieChart A (genericBase K) V z m) (hz' : IsLieChart B (genericBase K) V' z' m')
    (c : ι → K) :
    genHomTangentMap hp hr (f ≫ g) z'' hz (genDualBase_eq K) c =
      genHomTangentMap hq hr g z'' hz' (genDualBase_eq K)
        (genHomTangentMap hp hq f z' hz (genDualBase_eq K) c) := by
  funext k
  change (tangentCoords z'' (genHomPush hp hr (f ≫ g) (genDualBase_eq K)
    (tangentOf hz (genDualBase_eq K) c)) k).snd = _
  rw [genHomPush_comp hp hq hr f g (genDualBase_eq K),
    ← tangentOf_genHomTangentMap hp hq f hz hz' (genDualBase_eq K) c]
  rfl

lemma genHomTangentMap_smul_id (a : O)
    (hz : IsLieChart A (genericBase K) V z m) (c : ι → K) :
    genHomTangentMap hp hp (a • 𝟙 X) z hz (genDualBase_eq K) c = (m a).mulVec c := by
  let y := tangentOf hz (genDualBase_eq K) c
  have hy_inf : IsInfinitesimal (dualFst K) y := isInfinitesimal_tangentOf hz (genDualBase_eq K) c
  funext j
  change (tangentCoords z (genHomPush hp hp (a • 𝟙 X) (genDualBase_eq K) y) j).snd = _
  rw [genHomPush_smul_id hp a (genDualBase_eq K) y,
    hz.tangentCoords_smul (genDualBase_eq K) hy_inf a]
  simp only [Matrix.mulVec, dotProduct, snd_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [tangentCoords_eq_inr_snd hz (genDualBase_eq K) hy_inf k,
    snd_tangentCoords_tangentOf hz (genDualBase_eq K) c k]
  change ((inl (m a j k) : TrivSqZeroExt K K) * inr (c k)).snd = m a j k * c k
  simp [mul_comm]

end GenHomTangent

/-! ### Divisorial-point Lie-lattice stability for arbitrary generic-fibre morphisms -/

/-- **Divisorial-point infinitesimal pushforward for an arbitrary additive generic-fibre morphism
`f : X ⟶ Y` (ZERO Néron mapping property!):** identical argument to
`New.Arakelov.exists_infinitesimal_of_isDivisorialPoint` (`GenericFibreLieLattice.lean`). -/
theorem exists_infinitesimal_of_isDivisorialPoint_hom [UniversallyClosed B.hom]
    (f : X ⟶ Y) [IsAdditive f]
    {𝔭 : Ideal (𝓞 K)} {R' : Type} [CommRing R'] [IsDomain R'] [ValuationRing R']
    {x : Spec (of R') ⟶ A.left} {ρ₀ : 𝓞 K →+* R'} (hx : IsDivisorialPoint A 𝔭 x ρ₀)
    {y : Over.mk (intDualBase K) ⟶ A} (hy : IsIntegralTangent A y) :
    ∃ (κ : K →+* FractionRing R')
      (y'' : Over.mk (Spec.map (ofHom (dualMap ρ₀)) ≫ intDualBase K) ⟶ B),
      (∀ a : 𝓞 K, κ (algebraMap (𝓞 K) K a) = algebraMap R' (FractionRing R') (ρ₀ a)) ∧
      IsInfinitesimal (dualFst R') y'' ∧
      Spec.map (ofHom (dualMap (algebraMap R' (FractionRing R')))) ≫ y''.left =
        Spec.map (ofHom (dualMap κ)) ≫
          (genHomPush hp hq f (genDualBase_eq K) (genericTangent A y)).left := by
  let K' := FractionRing R'
  let ι' : R' →+* K' := algebraMap R' K'
  have hι' : Function.Injective ι' := IsFractionRing.injective R' K'
  let κ : K →+* K' := IsFractionRing.lift (A := 𝓞 K) (K := K) (g := ι'.comp ρ₀)
    (hι'.comp hx.injective)
  have hκ (a : 𝓞 K) : κ (algebraMap (𝓞 K) K a) = ι' (ρ₀ a) :=
    IsFractionRing.lift_algebraMap _ a
  have hκ' : κ.comp (algebraMap (𝓞 K) K) = ι'.comp ρ₀ := RingHom.ext hκ
  let r : Spec (of R') ⟶ Spec (of (𝓞 K)) := Spec.map (ofHom ρ₀)
  let rε : Spec (of (TrivSqZeroExt R' R')) ⟶ Spec (of (𝓞 K)) :=
    Spec.map (ofHom (dualMap ρ₀)) ≫ intDualBase K
  have hrε : Spec.map (ofHom (inlHom R' R')) ≫ r = rε := by
    simp only [r, rε, sm_comp]
    rw [dualMap_comp_inlHom]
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
  obtain ⟨ρ, hρs, hρfst⟩ := hx.factor s.left hs0
  have hρ₀ : ρ.comp ρ₀ = (inlHom R' R').comp ρ₀ := by
    have h1 : s.left ≫ A.hom = rε := Over.w s
    rw [← hρs, Category.assoc, hx.w, ← hrε] at h1
    simp only [r, sm_comp] at h1
    exact sm_inj h1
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
  let wK' : Spec (of K') ⟶ Spec (of (𝓞 K)) := Spec.map (ofHom κ) ≫ genericBase K
  have hwK' : Spec.map (ofHom ι') ≫ r = wK' := by
    simp only [r, wK', sm_comp]; rw [hκ']
  let aK' : Over.mk wK' ⟶ A := Over.homMk (Spec.map (ofHom ι') ≫ x) (by
    change (Spec.map (ofHom ι') ≫ x) ≫ A.hom = wK'
    rw [Category.assoc, hx.w]
    exact hwK')
  let bK' : Over.mk wK' ⟶ B := genHomPush hp hq f (rfl : Spec.map (ofHom κ) ≫ genericBase K = wK') aK'
  have hE : ValuativeCriterion.Existence B.hom := by
    have h : UniversallyClosed B.hom := inferInstance
    rw [UniversallyClosed.eq_valuativeCriterion] at h
    exact h.1
  have sq : CommSq bK'.left (Spec.map (CommRingCat.ofHom (algebraMap R' K'))) B.hom r :=
    ⟨(Over.w bK').trans hwK'.symm⟩
  obtain ⟨⟨φ, hφ1, hφ2⟩⟩ := (hE ⟨R', K', bK'.left, r, sq⟩).exists_lift
  replace hφ1 : Spec.map (ofHom ι') ≫ φ = bK'.left := hφ1
  replace hφ2 : φ ≫ B.hom = r := hφ2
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
  · unfold IsInfinitesimal
    change a₀ ≫ (sB - φε) = 0
    rw [comp_sub', sub_eq_zero]
    ext
    change Spec.map (dualFst R') ≫ Spec.map (ofHom ρ) ≫ φ =
      Spec.map (dualFst R') ≫ Spec.map (ofHom (inlHom R' R')) ≫ φ
    rw [sm_comp_assoc, sm_comp_assoc, hρfst, h_fst_inl]
  · let tK' : Spec (of (TrivSqZeroExt K' K')) ⟶ Spec (of (𝓞 K)) := fieldDualBase κ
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
      rw [h_tK']; simp only [wK', sm_comp])
    let e₂ : Over.mk tK' ⟶ Over.mk wK' := Over.homMk (Spec.map (ofHom ρK')) (by
      change Spec.map (ofHom ρK') ≫ wK' = tK'
      rw [h_tK']; simp only [wK', sm_comp]; rw [← RingHom.comp_assoc, hρK'κ])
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
    have G1 : genHomPush hp hq f htK' (e₁ ≫ aK') = e₁ ≫ bK' :=
      genHomPush_precomp hp hq f rfl htK' e₁ hu₁ aK'
    have G2 : genHomPush hp hq f htK' (e₂ ≫ aK') = e₂ ≫ bK' :=
      genHomPush_precomp hp hq f rfl htK' e₂ hu₂ aK'
    have G3 : genHomPush hp hq f htK' (c' ≫ genericTangent A y) =
        c' ≫ genHomPush hp hq f (genDualBase_eq K) (genericTangent A y) :=
      genHomPush_precomp hp hq f (genDualBase_eq K) htK' c' hu₃ _
    have h_main : b' ≫ (sB - φε) =
        c' ≫ genHomPush hp hq f (genDualBase_eq K) (genericTangent A y) := by
      have h_st : b' ≫ s - b' ≫ xε = b' ≫ tε := by
        have h1 : b' ≫ s = b' ≫ xε + b' ≫ tε := comp_add _ _ _
        rw [h1, add_sub_cancel_left]
      rw [comp_sub', H2, H1, ← G2, ← G1, ← map_sub, ← H2', ← H1', h_st, H3, G3]
    exact congrArg CommaMorphism.left h_main

/-- **Integral tangent preservation for an arbitrary additive generic-fibre morphism `f : X ⟶ Y`
(ZERO Néron mapping property!).** -/
theorem exists_isIntegralTangent_genHomPush [UniversallyClosed B.hom]
    (f : X ⟶ Y) [IsAdditive f] (hdiv : HasDivisorialPoints A)
    {n : ℕ} (hsmB : SmoothOfRelativeDimension n B.hom) {y : Over.mk (intDualBase K) ⟶ A}
    (hy : IsIntegralTangent A y) :
    ∃ y' : Over.mk (intDualBase K) ⟶ B, IsIntegralTangent B y' ∧
      genericTangent B y' = genHomPush hp hq f (genDualBase_eq K) (genericTangent A y) := by
  obtain ⟨J, _, g, ρ, W, w, m', hc⟩ := exists_isChartCover (O := O) hsmB
  obtain ⟨V', z', m₀, hz₀⟩ := exists_isLieChart (O := O) hsmB (genericBase K)
  have hz' : IsLieChart B (genericBase K) V' z' fun a ↦ (m₀ a).map (𝟙 (of K)) :=
    hz₀ (φ := 𝟙 (of K)) (by simp)
  let τ' : Over.mk (genDualBase K) ⟶ B := genHomPush hp hq f (genDualBase_eq K) (genericTangent A y)
  have hτ' : IsInfinitesimal (dualFst K) τ' :=
    isInfinitesimal_genHomPush hp hq f _ (genDualBase_eq K) hy.isInfinitesimal_genericTangent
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
    obtain ⟨κ, y'', hκ, hy'', h_eq⟩ := exists_infinitesimal_of_isDivisorialPoint_hom hp hq f hx hy
    have hκ' : κ.comp (algebraMap (𝓞 K) K) = (algebraMap R' (FractionRing R')).comp ρ₀ :=
      RingHom.ext hκ
    have hgu : IsUnit (ρ₀ (g j)) := (hx.isUnit_iff _).2 hg
    let lam : Localization.Away (g j) →+* R' := IsLocalization.Away.lift (g j) hgu
    have hlam : lam.comp (algebraMap (𝓞 K) (Localization.Away (g j))) = ρ₀ :=
      IsLocalization.Away.lift_comp (g j) hgu
    have hbase : Spec.map (ofHom (dualMap lam)) ≫ algDualBase K (Localization.Away (g j)) =
        Spec.map (ofHom (dualMap ρ₀)) ≫ intDualBase K := by
      rw [algDualBase, sm_comp_assoc, ← dualMap_comp, hlam]
    have h0 : LandsIn (0 : Over.mk (Spec.map (ofHom (dualMap ρ₀)) ≫ intDualBase K) ⟶ B).left
        (W j) := zero_landsIn_of_dualMap lam hbase (hc.zero_landsIn j)
    have hb₁ := dualMap_comp_fieldDualBase (algebraMap R' (FractionRing R')) ρ₀ κ hκ'
    have hb₂ := dualMap_comp_genDualBase (K := K) κ
    have h_r : dualRestrict (algebraMap R' (FractionRing R')) hb₁ y'' = dualRestrict κ hb₂ τ' := by
      ext; exact h_eq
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

/-- **Lie-lattice stability for an arbitrary additive generic-fibre morphism `f : X ⟶ Y`:**
whenever `A` is smooth and `B` is proper and smooth over `Spec (𝓞 K)`, `genHomTangentMap f` maps
`lieLattice A z` into `lieLattice B z'` (ZERO Néron mapping property!). -/
theorem map_genHomTangentMap_lieLattice_le [Smooth A.hom] [UniversallyClosed B.hom]
    (f : X ⟶ Y) [IsAdditive f] {n : ℕ} (hsmB : SmoothOfRelativeDimension n B.hom)
    {ι ι' : Type} [Fintype ι] [Fintype ι'] {V : A.left.Opens} {z : ι → Γ(A.left, V)}
    {V' : B.left.Opens} {z' : ι' → Γ(B.left, V')}
    {m : O → Matrix ι ι (of K)} {m' : O → Matrix ι' ι' (of K)}
    (hz : IsLieChart A (genericBase K) V z m) (hz' : IsLieChart B (genericBase K) V' z' m') :
    (lieLattice A z).map
        ((genHomTangentMapₗ hp hq f z' hz hz' (genDualBase_eq K)).restrictScalars (𝓞 K)) ≤
      lieLattice B z' := by
  rintro _ ⟨c, hc, rfl⟩
  obtain ⟨y, hy, rfl⟩ := (mem_lieLattice_iff A z hz).1 hc
  obtain ⟨y', hy', h⟩ :=
    exists_isIntegralTangent_genHomPush hp hq f (hasDivisorialPoints_of_smooth (A := A)) hsmB hy
  have hcoords : lieCoords B z' y' =
      genHomTangentMap hp hq f z' hz (genDualBase_eq K) (lieCoords A z y) := by
    funext j
    change (tangentCoords z' (genericTangent B y') j).snd = _
    rw [h]
    exact snd_tangentCoords_genHomPush hp hq f hz (genDualBase_eq K)
      hy.isInfinitesimal_genericTangent j
  exact Submodule.subset_span ⟨y', hy', hcoords⟩

/-- **Complex chain rule for an arbitrary additive generic-fibre morphism `f : X ⟶ Y`:**
at every complex embedding `σ : K →+* ℂ`, the derivative of `z' ∘ (genHomPush f) ∘ e` equals
`σ(M_f) · d(z ∘ e)`. -/
theorem fderiv_chart_genHomPush_eq_mulVec
    {ι ι' : Type} [Fintype ι] [Fintype ι'] [DecidableEq ι]
    {V : A.left.Opens} {z : ι → Γ(A.left, V)}
    {V' : B.left.Opens} {z' : ι' → Γ(B.left, V')}
    {m : O → Matrix ι ι (of K)} {m' : O → Matrix ι' ι' (of K)}
    {P : Type} [FinComplexSpace P]
    (f : X ⟶ Y) [IsAdditive f]
    (hz : IsLieChart A (genericBase K) V z m) (hz' : IsLieChart B (genericBase K) V' z' m')
    (σ : K →+* ℂ) (e : P →+ (Over.mk (complexBase σ) ⟶ A))
    (he : HolomorphicAt (fun v ↦ (e v).left) 0) (w : P) :
    (fun j ↦ fderiv ℂ
        (fun v ↦ PointFn.ofSection (z' j) (of ℂ)
          (genHomPush hp hq f (specMap_comp_genericBase σ) (e v)).left) 0 w) =
      ((LinearMap.toMatrix' (genHomTangentMapₗ hp hq f z' hz hz' (genDualBase_eq K))).map σ).mulVec
        (fun i ↦ fderiv ℂ (fun v ↦ PointFn.ofSection (z i) (of ℂ) (e v).left) 0 w) := by
  let e' : P →+ (Over.mk (complexBase σ) ⟶ B) :=
    (genHomPush hp hq f (specMap_comp_genericBase σ)).comp e
  have hx : HolomorphicAt (fun v ↦ (complexLift hp σ (e v)).left) 0 := by
    refine holomorphicAt_of_comp_generic hp σ (fun v ↦ complexLift hp σ (e v)) 0 ?_
    have h_eq : (fun v ↦ (complexLift hp σ (e v)).left ≫ p.left) = fun v ↦ (e v).left :=
      funext fun v ↦ complexLift_left_comp hp σ (e v)
    rw [h_eq]; exact he
  have he' : HolomorphicAt (fun v ↦ (e' v).left) 0 := by
    have h_eq : (fun v ↦ (e' v).left) = fun v ↦ (complexLift hp σ (e v)).left ≫ (f.left ≫ q.left) :=
      funext fun v ↦ by
        change ((complexLift hp σ (e v) ≫ f).left) ≫ q.left = _
        rw [Over.comp_left, Category.assoc]
    rw [h_eq]
    exact hx.comp_hom (f.left ≫ q.left)
  obtain ⟨τ, hτ⟩ := hx.exists_isJet (M := ℂ) (LinearMap.applyₗ w)
  obtain ⟨t, ht, y, h_jet, hy, h_coords⟩ := exists_tangent_of_jet (O := O) σ e he w
  obtain ⟨t', ht', y', h_jet', -, h_coords'⟩ := exists_tangent_of_jet (O := O) σ e' he' w
  obtain rfl : t = t' := ht.symm.trans ht'
  have hyA : y.left = τ ≫ p.left := by
    refine h_jet.unique ?_
    have h_eq : (fun v ↦ (e v).left) = fun v ↦ (complexLift hp σ (e v)).left ≫ p.left :=
      funext fun v ↦ (complexLift_left_comp hp σ (e v)).symm
    rw [h_eq]; exact hτ.comp_hom p.left
  have hyB : y'.left = (τ ≫ f.left) ≫ q.left := by
    refine h_jet'.unique ?_
    have h_eq : (fun v ↦ (e' v).left) = fun v ↦ ((complexLift hp σ (e v)).left ≫ f.left) ≫ q.left :=
      funext fun v ↦ rfl
    rw [h_eq]; exact (hτ.comp_hom f.left).comp_hom q.left
  have hτbase : τ ≫ X.hom = Spec.map (ofHom σ ≫ ofHom (inlHom ℂ ℂ)) := by
    have h1 := hτ.comp_base_eq (s := X.hom) (b := Spec.map (ofHom σ))
      fun v ↦ Over.w (complexLift hp σ (e v))
    rw [h1, Spec.map_comp]
  let yX : Over.mk (Spec.map (ofHom σ ≫ ofHom (inlHom ℂ ℂ))) ⟶ X := Over.homMk τ hτbase
  have h1 : pushPoint p ht yX = y := Over.OverMorphism.ext hyA.symm
  have h2 : pushPoint q ht (yX ≫ f) = y' := Over.OverMorphism.ext hyB.symm
  have h_eq : y' = genHomPush hp hq f ht y := by
    rw [← h1, genHomPush_pushPoint, h2]
  funext j
  have h3 := h_coords' z' hz' j
  rw [h_eq, snd_tangentCoords_genHomPush hp hq f hz ht hy j,
    genHomTangentMap_eq_mulVec hp hq f hz hz' ht] at h3
  rw [show (fun i ↦ fderiv ℂ (fun v ↦ PointFn.ofSection (z i) (of ℂ) (e v).left) 0 w) =
    fun i ↦ (tangentCoords z y i).snd from funext fun i ↦ (h_coords z hz i).symm]
  exact h3.symm

end GenericHomLieLattice

/-! ## §2. Base-Change Preservation of Exact Integral Eigenlines -/

section BaseChangeEigenlines

/-- **Exact integral eigenlines are preserved under any finite extension `K →+* K'` of number fields:**
if a finitely generated `𝓞 K`-lattice `L ⊆ (ι → K)` satisfies
`∀ c : K, Pi.single i c ∈ L ↔ c ∈ Set.range (algebraMap (𝓞 K) K)`, then
`L' = Submodule.span (𝓞 K') ((algebraMap K K' ∘ ·) '' L)` satisfies the exact same characterization
over `K'` (via `New.mem_span_of_single_mem_span` and `projective_ringOfIntegers`). -/
theorem exact_integral_eigenline_span_baseChange
    {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K K']
    {ι : Type} [Fintype ι] [DecidableEq ι] (L : Submodule (𝓞 K) (ι → K)) (hfg : L.FG) (i : ι)
    (h_eig : ∀ c : K, Pi.single i c ∈ L ↔ c ∈ Set.range (algebraMap (𝓞 K) K))
    (c' : K') :
    Pi.single i c' ∈ Submodule.span (𝓞 K') ((fun v : ι → K ↦ algebraMap K K' ∘ v) '' (L : Set (ι → K))) ↔
      c' ∈ Set.range (algebraMap (𝓞 K') K') := by
  let L' := Submodule.span (𝓞 K') ((fun v : ι → K ↦ algebraMap K K' ∘ v) '' (L : Set (ι → K)))
  constructor
  · intro hc'
    have : Module.Projective (𝓞 K) (𝓞 K') := projective_ringOfIntegers K K'
    obtain ⟨d, hd0, hd⟩ := New.exists_denominator_of_fg (R := 𝓞 K) (K := K) L hfg
    have hmem := New.mem_span_of_single_mem_span (R := 𝓞 K) (R' := 𝓞 K') (K := K) (K' := K')
      (IsFractionRing.injective (𝓞 K') K') L hd0 hd hc'
    have hsub : algebraMap K K' '' {c : K | Pi.single i c ∈ L} ⊆ Set.range (algebraMap (𝓞 K') K') := by
      rintro _ ⟨c, hc, rfl⟩
      obtain ⟨r, rfl⟩ := (h_eig c).1 hc
      exact ⟨algebraMap (𝓞 K) (𝓞 K') r,
        (IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 K') K' r).symm.trans
          (IsScalarTower.algebraMap_apply (𝓞 K) K K' r)⟩
    have hle : Submodule.span (𝓞 K') (algebraMap K K' '' {c : K | Pi.single i c ∈ L}) ≤
        LinearMap.range (Algebra.linearMap (𝓞 K') K') := by
      rw [Submodule.span_le]
      exact hsub
    exact hle hmem
  · rintro ⟨r, rfl⟩
    have h1 : Pi.single i (1 : K) ∈ L := (h_eig 1).2 ⟨1, map_one _⟩
    have hmem : (fun j ↦ algebraMap K K' ((Pi.single i (1 : K) : ι → K) j)) ∈ L' :=
      Submodule.subset_span ⟨Pi.single i 1, h1, rfl⟩
    have hsmul : r • (fun j ↦ algebraMap K K' ((Pi.single i (1 : K) : ι → K) j)) =
        Pi.single i (algebraMap (𝓞 K') K' r) := by
      ext j
      by_cases hji : j = i
      · subst hji; simp [Algebra.smul_def]
      · simp [Pi.single_eq_of_ne hji]
    rw [← hsmul]
    exact L'.smul_mem r hmem

/-- **Exact integral eigenlines of `lieLattice` are preserved under any number-field base change
`φ : K →+* K'` (`intBaseOfRingHom φ`).** -/
theorem exact_integral_eigenline_lieLattice_baseChange
    {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] (φ : K →+* K')
    {A : Over (Spec (of (𝓞 K)))} [AddObj A]
    {A' : Over (Spec (of (𝓞 K')))} [AddObj A']
    {O : Type} [Ring O] [ModuleObj O A] [ModuleObj O A']
    {p : (Over.map (intBaseOfRingHom φ)).obj A' ⟶ A}
    (hbc : IsGroupBaseChange (intBaseOfRingHom φ) (R := O) p)
    {d : ℕ} (hsm : SmoothOfRelativeDimension d A.hom)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {V : A.left.Opens} {z : ι → Γ(A.left, V)} {m : O → Matrix ι ι (of K)}
    (hz : IsLieChart A (genericBase K) V z m)
    {i : ι} (h_eig : ∀ c : K, Pi.single i c ∈ lieLattice A z ↔ c ∈ Set.range (algebraMap (𝓞 K) K))
    (c' : K') :
    Pi.single i c' ∈ lieLattice A' (pullChart p z) ↔ c' ∈ Set.range (algebraMap (𝓞 K') K') := by
  let : Algebra K K' := φ.toAlgebra
  have hmap : ringOfIntegersMap φ = algebraMap (𝓞 K) (𝓞 K') := by ext x; rfl
  have hbase : intBaseOfRingHom φ = intBase K K' := by simp only [intBaseOfRingHom, intBase, hmap]
  have hlat : lieLattice A' (pullChart p z) =
      Submodule.span (𝓞 K') ((fun v : ι → K ↦ algebraMap K K' ∘ v) '' (lieLattice A z : Set (ι → K))) := by
    have hbc' : IsGroupBaseChange (intBase K K') (R := O) (hbase ▸ p) := by
      cases hbase; exact hbc
    have h1 := lieLattice_baseChange hbc' hsm hz
    cases hbase; exact h1
  rw [hlat]
  exact exact_integral_eigenline_span_baseChange (lieLattice A z) (lieLattice_fg hsm hz) i h_eig c'

end BaseChangeEigenlines

/-! ## §3. Complex CM Isogeny & Prime-to-`p` Complementary Isogenies on Same CM Type -/

section ComplexCMIsogeny

open IsDedekindDomain Valued
open scoped Classical

/-- **Ideal moving lemma (prime-to-`p` complement):** delegates directly to
`ERH.MarkedPolarizedConstancy.exists_coprime_ideal_mul_eq_span` (`MarkedPolarizedConstancy.lean:52`,
deduplicated per `EF-PLAN-002` `carbon-21` sole constancy authorship). -/
theorem exists_coprime_complement_ideal
    {E : Type} [Field E] [NumberField E] (𝔨 : Ideal (𝓞 E)) (h𝔨 : 𝔨 ≠ ⊥)
    {p : ℕ} (hp : p.Prime) :
    ∃ (𝔮 : Ideal (𝓞 E)) (α : 𝓞 E),
      p.Coprime 𝔮.absNorm ∧ α ≠ 0 ∧ 𝔨 * 𝔮 = Ideal.span {α} := by
  have : Fact p.Prime := ⟨hp⟩
  exact ERH.MarkedPolarizedConstancy.exists_coprime_ideal_mul_eq_span h𝔨 p

/-- **Adelic kernel ideal and totally positive polarization similitude comparing two `WeilData`
instances on the SAME CM type `E`:**
given `W₁, W₂ : WeilData E` (same `[CMType E]`), constructs `N : ℕ` (`0 < N`), a nonzero integral
ideal `𝔨 : Ideal (𝓞 E)`, and `r : 𝓞 E` such that:
1. `star r = r`, `(r : E) = (N : E) ^ 2 * (W₂.j / W₁.j)`,
2. `∀ w : InfinitePlace E, 0 < (Φ w (r : E)).re ∧ (Φ w (r : E)).im = 0`,
3. `Ideal.span {r} = 𝔨 * Ideal.map (ERH.MarkedCMScaleConstancy.starRingEquivO E).toRingHom 𝔨`,
4. `t := (N : 𝔸f E) * W₁.α.val * W₂.α.inv` satisfies `∀ w : FinPlace E, v (t w) = .exp (-multiplicity w.asIdeal 𝔨)` (hence `t ∈ Ô E`). -/
theorem exists_cm_idele_kernel_and_similitude
    {E : Type} [Field E] [CMType E] (W₁ W₂ : WeilData E) :
    ∃ (N : ℕ) (_ : 0 < N) (𝔨 : Ideal (𝓞 E)) (_ : 𝔨 ≠ ⊥) (r : 𝓞 E),
      star r = r ∧
      (r : E) = (N : E) ^ 2 * (W₂.j / W₁.j) ∧
      (∀ w : InfinitePlace E, 0 < (Φ w (r : E)).re ∧ (Φ w (r : E)).im = 0) ∧
      Ideal.span {r} = 𝔨 * Ideal.map (ERH.MarkedCMScaleConstancy.starRingEquivO E).toRingHom 𝔨 ∧
      ∀ w : FinPlace E,
        v (((N : 𝔸f E) * W₁.α.val * W₂.α.inv) w) = .exp (-multiplicity w.asIdeal 𝔨) := by
  obtain ⟨N, hN_ne, hN_mem⟩ := exists_forall_mul_mem_Ô (fun _ : Unit ↦ W₁.α.val * W₂.α.inv)
  have hN_pos : 0 < N := Nat.pos_of_ne_zero hN_ne
  let t : (𝔸f E)ˣ :=
    (Units.mk0 (N : E) (Nat.cast_ne_zero.2 hN_ne)).map (algebraMap E (𝔸f E)).toMonoidHom *
      W₁.α * W₂.α⁻¹
  have ht_val : t.val = (N : 𝔸f E) * W₁.α.val * W₂.α.inv := by
    simp [t, mul_assoc]
  have ht_mem : t.val ∈ Ô E := by
    have h1 := hN_mem ()
    simpa only [ht_val, mul_assoc] using h1
  -- Construct the integral ideal `𝔨` cutting out `t.val * Ô E ∩ 𝓞 E`.
  let 𝔨 : Ideal (𝓞 E) :=
    { carrier := {a : 𝓞 E | ∀ w : FinPlace E, v ((algebraMap E (𝔸f E) (a : E)) w) ≤ v (t.val w)}
      zero_mem' := fun w ↦ by simp
      add_mem' := fun {a b} ha hb w ↦ by
        change v ((algebraMap E (𝔸f E) ((a : E) + (b : E))) w) ≤ v (t.val w)
        rw [map_add]
        exact le_trans (v.map_add _ _) (max_le (ha w) (hb w))
      smul_mem' := fun c {a} ha w ↦ by
        change v ((algebraMap E (𝔸f E) ((c : E) * (a : E))) w) ≤ v (t.val w)
        rw [map_mul]
        change v ((algebraMap E (𝔸f E) (c : E)) w * (algebraMap E (𝔸f E) (a : E)) w) ≤ v (t.val w)
        rw [map_mul]
        have hc : v ((algebraMap E (𝔸f E) (c : E)) w) ≤ 1 := mem_Ô.1 (coe_mem_Ô c) w
        calc v ((algebraMap E (𝔸f E) (c : E)) w) * v ((algebraMap E (𝔸f E) (a : E)) w)
            ≤ 1 * v (t.val w) := mul_le_mul' hc (ha w)
          _ = v (t.val w) := one_mul _ }
  -- `𝔨 ≠ ⊥`: clear denominators of `t.inv`.
  obtain ⟨M, hM_ne, hM_mem⟩ := exists_forall_mul_mem_Ô (fun _ : Unit ↦ t.inv)
  have hM_in : (M : 𝓞 E) ∈ 𝔨 := fun w ↦ by
    have h1 : v (((M : 𝔸f E) * t.inv) w) ≤ 1 := mem_Ô.1 (hM_mem ()) w
    have h2 : (M : 𝔸f E) w = ((M : 𝔸f E) * t.inv) w * t.val w := by
      have hmul : (M : 𝔸f E) * t.inv * t.val = (M : 𝔸f E) := by
        rw [mul_assoc, t.inv_val, mul_one]
      exact (congrFun (congrArg Subtype.val hmul) w).symm
    change v ((algebraMap E (𝔸f E) ((M : 𝓞 E) : E)) w) ≤ v (t.val w)
    rw [show ((M : 𝓞 E) : E) = (M : E) from map_natCast _ M, map_natCast, h2, map_mul]
    calc v (((M : 𝔸f E) * t.inv) w) * v (t.val w) ≤ 1 * v (t.val w) := mul_le_mul_left h1 _
      _ = v (t.val w) := one_mul _
  have h𝔨_ne : 𝔨 ≠ ⊥ := fun hbot ↦ by
    rw [hbot, Ideal.mem_bot] at hM_in
    exact hM_ne (Nat.cast_eq_zero.1 hM_in)
  -- At every `w : FinPlace E`, `v (t.val w) = exp (-multiplicity w.asIdeal 𝔨)`.
  have ht_v (w : FinPlace E) : v (t.val w) = .exp (-multiplicity w.asIdeal 𝔨) := by
    have ht_ne : t.val w ≠ 0 := by
      intro h0
      have h1 : (t.val * t.inv) w = 1 := by rw [t.val_inv]; rfl
      change t.val w * t.inv w = 1 at h1
      rw [h0, zero_mul] at h1
      exact zero_ne_one h1
    have ht_le : v (t.val w) ≤ 1 := mem_Ô.1 ht_mem w
    obtain ⟨m, hm⟩ : ∃ m : ℕ, v (t.val w) = .exp (-(m : ℤ)) := by
      have hpos : 0 < v (t.val w) := zero_lt_iff.2 ((Valuation.zero_iff _).not.2 ht_ne)
      obtain ⟨k, hk⟩ := WithZero.ne_zero_iff_exists.1 hpos.ne'
      have hk_le : k ≤ 1 := by
        have h1 : (k : WithZero (Multiplicative ℤ)) ≤ (1 : WithZero (Multiplicative ℤ)) := hk ▸ ht_le
        exact WithZero.coe_le_coe.1 h1
      have hk_z : Multiplicative.toAdd k ≤ 0 := hk_le
      refine ⟨(-Multiplicative.toAdd k).toNat, ?_⟩
      rw [← hk]
      change (k : WithZero (Multiplicative ℤ)) = WithZero.coe (Multiplicative.ofAdd _)
      congr 1
      have h_eq : -(Int.toNat (-Multiplicative.toAdd k) : ℤ) = Multiplicative.toAdd k := by omega
      rw [h_eq, ofAdd_toAdd]
    -- Show `m = multiplicity w.asIdeal 𝔨` via `𝔨 ≤ w^k ↔ k ≤ m`.
    have hfin := FiniteMultiplicity.of_prime_left w.prime h𝔨_ne
    have h_le_m : multiplicity w.asIdeal 𝔨 ≤ m := by
      by_contra hlt
      push Not at hlt
      -- Pick `x ∈ E` approximating `t.val w` at `w` and integral elsewhere (by `exists_idele_v_eq_exp_neg_multiplicity`? Even simpler: pick `a ∈ w^m \ w^{m+1}` via CRT!).
      -- Since `w^(m+1) ∣ 𝔨`, EVERY `a ∈ 𝔨` has `v_w(a) ≤ exp(-(m+1))`.
      -- Construct `a ∈ 𝔨` with `v_w(a) = exp(-m)` using `exists_coprime_complement_ideal` or CRT on the finitely many places where `v (t.val u) < 1`!
      let S_bad : Finset (FinPlace E) :=
        (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(M : 𝓞 E)})).toFinset.attach.image
          fun ⟨P, hP⟩ ↦
            have hMsp : Ideal.span {(M : 𝓞 E)} ≠ ⊥ :=
              Ideal.span_singleton_eq_bot.not.2 (Nat.cast_ne_zero.2 hM_ne)
            have hmem := Multiset.mem_toFinset.1 hP
            ⟨P, ((Ideal.mem_normalizedFactors_iff hMsp).1 hmem).1,
              fun h0 ↦ hMsp (le_bot_iff.1 (h0 ▸ ((Ideal.mem_normalizedFactors_iff hMsp).1 hmem).2))⟩
      have hbad (u : FinPlace E) (hu : v (t.val u) < 1) : u ∈ S_bad := by
        have hMsp : Ideal.span {(M : 𝓞 E)} ≠ ⊥ :=
          Ideal.span_singleton_eq_bot.not.2 (Nat.cast_ne_zero.2 hM_ne)
        have hMu : v ((algebraMap E (𝔸f E) ((M : 𝓞 E) : E)) u) < 1 := lt_of_le_of_lt (hM_in u) hu
        rw [show ((algebraMap E (𝔸f E) ((M : 𝓞 E) : E)) u) = algebraMap E (LocField u) ((M : 𝓞 E) : E) from rfl,
          v_algebraMap_eq_intValuation] at hMu
        have hM_mem_u : (M : 𝓞 E) ∈ u.asIdeal := by
          by_contra hnot
          rw [u.intValuation_eq_one_iff.2 hnot] at hMu
          exact lt_irrefl _ hMu
        have hle_u : Ideal.span {(M : 𝓞 E)} ≤ u.asIdeal :=
          Ideal.span_singleton_le_iff_mem _ |>.2 hM_mem_u
        have hmem : u.asIdeal ∈ UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(M : 𝓞 E)}) :=
          (Ideal.mem_normalizedFactors_iff hMsp).2 ⟨u.isPrime, hle_u⟩
        exact Finset.mem_image.2 ⟨⟨u.asIdeal, Multiset.mem_toFinset.2 hmem⟩, Finset.mem_attach _ _,
          by ext : 1; rfl⟩
      let S' : Finset (FinPlace E) := insert w S_bad
      -- Pick `a_w ∈ w^m \ w^{m+1}`, and for `u ∈ S' \ {w}` pick `0` (mod `u^{M_u}` where `u^{M_u} ⊆ (M)`).
      have hpick_w : ∃ b : 𝓞 E, b ∈ w.asIdeal ^ m ∧ b ∉ w.asIdeal ^ (m + 1) := by
        have hne : w.asIdeal ^ (m + 1) ≠ w.asIdeal ^ m := fun heq ↦ by
          have h1 := congrArg (multiplicity w.asIdeal) heq
          rw [multiplicity_pow_self_of_prime w.prime, multiplicity_pow_self_of_prime w.prime] at h1
          omega
        exact IsConcreteLE.exists_of_lt (lt_of_le_of_ne (Ideal.pow_le_pow_right (Nat.le_succ _)) hne)
      obtain ⟨bw, hbw_mem, hbw_not⟩ := hpick_w
      let kexp (u : FinPlace E) : ℕ :=
        if u = w then m + 1 else multiplicity u.asIdeal (Ideal.span {(M : 𝓞 E)})
      have hpair' : Pairwise (fun u₁ u₂ : S' ↦ IsCoprime (u₁.1.asIdeal ^ kexp u₁.1) (u₂.1.asIdeal ^ kexp u₂.1)) := by
        intro u₁ u₂ hne
        have hcop : IsCoprime u₁.1.asIdeal u₂.1.asIdeal := by
          rw [Ideal.isCoprime_iff_sup_eq]
          exact u₁.1.isMaximal.coprime_of_ne u₂.1.isMaximal (fun h ↦ hne (Subtype.ext (HeightOneSpectrum.ext h)))
        exact hcop.pow_left.pow_right
      obtain ⟨a₀, ha₀'⟩ := Ideal.exists_forall_sub_mem_ideal (ι := S') hpair'
        (fun u ↦ if u.1 = w then bw else 0)
      have ha₀ (u : FinPlace E) (hu : u ∈ S') :
          a₀ - (if u = w then bw else 0) ∈ u.asIdeal ^ kexp u := ha₀' ⟨u, hu⟩
      have ha₀_in_𝔨 : a₀ ∈ 𝔨 := by
        intro u
        by_cases huw : u = w
        · subst huw
          have hsub := ha₀ u (Finset.mem_insert_self u S_bad)
          simp only [kexp, ↓reduceIte] at hsub
          have ha_mem : a₀ ∈ u.asIdeal ^ m := by
            have h1 : a₀ - bw ∈ u.asIdeal ^ m := Ideal.pow_le_pow_right (Nat.le_succ _) hsub
            simpa using (u.asIdeal ^ m).add_mem h1 hbw_mem
          change v (algebraMap E (LocField u) (a₀ : E)) ≤ v (t.val u)
          rw [v_algebraMap_eq_intValuation, hm]
          exact (u.intValuation_le_pow_iff_mem a₀ m).2 ha_mem
        · by_cases hlt1 : v (t.val u) < 1
          · have huS' : u ∈ S' := Finset.mem_insert_of_mem (hbad u hlt1)
            have hsub := ha₀ u huS'
            simp only [kexp, huw, ↓reduceIte, sub_zero] at hsub
            have hMsp : Ideal.span {(M : 𝓞 E)} ≠ ⊥ :=
              Ideal.span_singleton_eq_bot.not.2 (Nat.cast_ne_zero.2 hM_ne)
            have ha_le : u.intValuation a₀ ≤ u.intValuation (M : 𝓞 E) := by
              rw [u.intValuation_eq_exp_neg_multiplicity (Nat.cast_ne_zero.2 hM_ne)]
              exact (u.intValuation_le_pow_iff_mem a₀ _).2 hsub
            calc v ((algebraMap E (𝔸f E) (a₀ : E)) u)
                = u.intValuation a₀ := v_algebraMap_eq_intValuation a₀
              _ ≤ u.intValuation (M : 𝓞 E) := ha_le
              _ = v ((algebraMap E (𝔸f E) ((M : 𝓞 E) : E)) u) := (v_algebraMap_eq_intValuation _).symm
              _ ≤ v (t.val u) := hM_in u
          · have ht1 : v (t.val u) = 1 := le_antisymm (mem_Ô.1 ht_mem u) (not_lt.1 hlt1)
            rw [ht1]
            exact mem_Ô.1 (coe_mem_Ô a₀) u
      have hdvd_pow : w.asIdeal ^ (m + 1) ∣ 𝔨 :=
        hfin.pow_dvd_iff_le_multiplicity.2 hlt
      have ha₀_succ : a₀ ∈ w.asIdeal ^ (m + 1) := (Ideal.dvd_iff_le.1 hdvd_pow) ha₀_in_𝔨
      have hsub := ha₀ w (Finset.mem_insert_self w S_bad)
      simp only [kexp, ↓reduceIte] at hsub
      exact hbw_not (by simpa using (w.asIdeal ^ (m + 1)).sub_mem ha₀_succ hsub)
    have hm_le : m ≤ multiplicity w.asIdeal 𝔨 := by
      rw [← hfin.pow_dvd_iff_le_multiplicity, Ideal.dvd_iff_le]
      intro a ha
      rw [← w.intValuation_le_pow_iff_mem a m, ← hm, ← v_algebraMap_eq_intValuation a]
      exact ha w
    have hmeq : m = multiplicity w.asIdeal 𝔨 := le_antisymm hm_le h_le_m
    rw [hm, hmeq]
  -- Now construct `r : 𝓞 E` with `(r : E) = (N : E)^2 * (W₂.j / W₁.j)`.
  let r₀ : E := (N : E) ^ 2 * (W₂.j / W₁.j)
  have hW₁_j_ne : W₁.j ≠ 0 := @WeilData.j_ne_zero E _ _ W₁
  have hW₂_j_ne : W₂.j ≠ 0 := @WeilData.j_ne_zero E _ _ W₂
  have hr₀_v (w : FinPlace E) :
      v ((algebraMap E (𝔸f E) r₀) w) =
        .exp (-(multiplicity w.asIdeal 𝔨 + multiplicity (star w).asIdeal 𝔨 : ℕ)) := by
    have h1 := W₁.self_dual w
    have h2 := W₂.self_dual w
    have hsd : v ((algebraMap E (𝔸f E) W₁.j * W₁.α.val * star W₁.α.val) w) =
        v ((algebraMap E (𝔸f E) W₂.j * W₂.α.val * star W₂.α.val) w) := h1.trans h2.symm
    have h_v_mul (x y : 𝔸f E) : v ((x * y) w) = v (x w) * v (y w) := map_mul v (x w) (y w)
    have h_v_eq :
        v ((algebraMap E (𝔸f E) r₀) w) * v ((algebraMap E (𝔸f E) W₁.j) w) *
          v (W₂.α.val w) * v ((star W₂.α.val) w) =
        v (t.val w) * v ((star t.val) w) * v ((algebraMap E (𝔸f E) W₁.j) w) *
          v (W₂.α.val w) * v ((star W₂.α.val) w) := by
      have h_rW1 : algebraMap E (𝔸f E) r₀ * algebraMap E (𝔸f E) W₁.j =
          (N : 𝔸f E) * (N : 𝔸f E) * algebraMap E (𝔸f E) W₂.j := by
        rw [← map_mul]
        have he : r₀ * W₁.j = (N : E) * (N : E) * W₂.j := by
          dsimp only [r₀]; field_simp [hW₁_j_ne]
        rw [he, map_mul, map_mul, map_natCast]
      have h_t_mul : t.val * W₂.α.val = (N : 𝔸f E) * W₁.α.val := by
        rw [ht_val, mul_assoc, W₂.α.inv_val, mul_one]
      have h_st_mul : star t.val * star W₂.α.val = (N : 𝔸f E) * star W₁.α.val := by
        rw [← star_mul, mul_comm W₂.α.val t.val, h_t_mul, star_mul, star_natCast, mul_comm]
      have hv1 : v ((algebraMap E (𝔸f E) W₁.j) w) * v (W₁.α.val w) * v ((star W₁.α.val) w) =
          v ((algebraMap E (𝔸f E) W₂.j) w) * v (W₂.α.val w) * v ((star W₂.α.val) w) := by
        simpa only [h_v_mul] using hsd
      have hv_rW1 : v ((algebraMap E (𝔸f E) r₀) w) * v ((algebraMap E (𝔸f E) W₁.j) w) =
          v ((N : 𝔸f E) w) * v ((N : 𝔸f E) w) * v ((algebraMap E (𝔸f E) W₂.j) w) := by
        have h := congrArg (fun x : 𝔸f E ↦ v (x w)) h_rW1
        simpa only [h_v_mul] using h
      have hv_t : v (t.val w) * v (W₂.α.val w) = v ((N : 𝔸f E) w) * v (W₁.α.val w) := by
        have h := congrArg (fun x : 𝔸f E ↦ v (x w)) h_t_mul
        simpa only [h_v_mul] using h
      have hv_st : v ((star t.val) w) * v ((star W₂.α.val) w) = v ((N : 𝔸f E) w) * v ((star W₁.α.val) w) := by
        have h := congrArg (fun x : 𝔸f E ↦ v (x w)) h_st_mul
        simpa only [h_v_mul] using h
      calc v ((algebraMap E (𝔸f E) r₀) w) * v ((algebraMap E (𝔸f E) W₁.j) w) *
              v (W₂.α.val w) * v ((star W₂.α.val) w)
          = (v ((algebraMap E (𝔸f E) r₀) w) * v ((algebraMap E (𝔸f E) W₁.j) w)) *
              v (W₂.α.val w) * v ((star W₂.α.val) w) := rfl
        _ = v ((N : 𝔸f E) w) * v ((N : 𝔸f E) w) *
              (v ((algebraMap E (𝔸f E) W₂.j) w) * v (W₂.α.val w) * v ((star W₂.α.val) w)) := by
            rw [hv_rW1]; ac_rfl
        _ = v ((N : 𝔸f E) w) * v ((N : 𝔸f E) w) *
              (v ((algebraMap E (𝔸f E) W₁.j) w) * v (W₁.α.val w) * v ((star W₁.α.val) w)) := by
            rw [← hv1]
        _ = (v ((N : 𝔸f E) w) * v (W₁.α.val w)) * (v ((N : 𝔸f E) w) * v ((star W₁.α.val) w)) *
              v ((algebraMap E (𝔸f E) W₁.j) w) := by ac_rfl
        _ = (v (t.val w) * v (W₂.α.val w)) * (v ((star t.val) w) * v ((star W₂.α.val) w)) *
              v ((algebraMap E (𝔸f E) W₁.j) w) := by rw [← hv_t, ← hv_st]
        _ = v (t.val w) * v ((star t.val) w) * v ((algebraMap E (𝔸f E) W₁.j) w) *
              v (W₂.α.val w) * v ((star W₂.α.val) w) := by ac_rfl
    have h_nz1 : v ((algebraMap E (𝔸f E) W₁.j) w) ≠ 0 := by
      rw [Valuation.ne_zero_iff]
      exact (map_ne_zero (algebraMap E (LocField w))).2 hW₁_j_ne
    have h_nz2 : v (W₂.α.val w) ≠ 0 := by
      rw [Valuation.ne_zero_iff]
      intro h0
      have h1 : (W₂.α.val * W₂.α.inv) w = 1 := by rw [W₂.α.val_inv]; rfl
      change W₂.α.val w * W₂.α.inv w = 1 at h1
      rw [h0, zero_mul] at h1; exact zero_ne_one h1
    have h_nz3 : v ((star W₂.α.val) w) ≠ 0 := by
      rw [v_star_apply, Valuation.ne_zero_iff]
      intro h0
      have h1 : (W₂.α.val * W₂.α.inv) (star w) = 1 := by rw [W₂.α.val_inv]; rfl
      change W₂.α.val (star w) * W₂.α.inv (star w) = 1 at h1
      rw [h0, zero_mul] at h1; exact zero_ne_one h1
    have h_v_r₀ : v ((algebraMap E (𝔸f E) r₀) w) = v (t.val w) * v ((star t.val) w) := by
      have h_mul_eq : v ((algebraMap E (𝔸f E) r₀) w) *
          (v ((algebraMap E (𝔸f E) W₁.j) w) * v (W₂.α.val w) * v ((star W₂.α.val) w)) =
          (v (t.val w) * v ((star t.val) w)) *
          (v ((algebraMap E (𝔸f E) W₁.j) w) * v (W₂.α.val w) * v ((star W₂.α.val) w)) := by
        simpa only [mul_assoc] using h_v_eq
      exact mul_right_cancel₀ (mul_ne_zero (mul_ne_zero h_nz1 h_nz2) h_nz3) h_mul_eq
    rw [h_v_r₀, v_star_apply, ht_v w, ht_v (star w), ← WithZero.exp_add]
    congr 1; omega
  have hr₀_int : IsIntegral ℤ r₀ := by
    rw [← algebraMap_mem_Ô, mem_Ô]
    intro w
    rw [hr₀_v w]
    change WithZero.coe (Multiplicative.ofAdd _) ≤ WithZero.coe (Multiplicative.ofAdd (0 : ℤ))
    rw [WithZero.coe_le_coe]
    exact Int.neg_nonpos_of_nonneg (Nat.cast_nonneg _)
  let r : 𝓞 E := ⟨r₀, hr₀_int⟩
  have hr_star : star r = r := by
    apply RingOfIntegers.ext
    change star r₀ = r₀
    simp only [r₀, star_mul, star_pow, star_div₀, W₁.star_j, W₂.star_j, star_natCast, div_neg,
      neg_div, neg_neg, mul_comm]
  have hr_pos (w : InfinitePlace E) : 0 < (Φ w (r : E)).re ∧ (Φ w (r : E)).im = 0 := by
    have hj_re (W : WeilData E) : (Φ w W.j).re = 0 := by
      have hst : star (Φ w W.j) = -(Φ w W.j) := by
        rw [← map_star_complex (Φ w) W.j, W.star_j, map_neg]
      have hre := congrArg Complex.re hst
      simp at hre; linarith
    have hj_eq (W : WeilData E) : Φ w W.j = ((Φ w W.j).im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [hj_re W]
    have hdiv : Φ w (W₂.j / W₁.j) = (((Φ w W₂.j).im / (Φ w W₁.j).im : ℝ) : ℂ) := by
      conv_lhs => rw [map_div₀, hj_eq W₂, hj_eq W₁, mul_div_mul_right _ _ Complex.I_ne_zero]
      push_cast; rfl
    have hval : Φ w (r : E) = (((N : ℝ) ^ 2 * ((Φ w W₂.j).im / (Φ w W₁.j).im) : ℝ) : ℂ) := by
      change Φ w ((N : E) ^ 2 * (W₂.j / W₁.j)) = _
      rw [map_mul, map_pow, map_natCast, hdiv]
      push_cast; rfl
    rw [hval, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨mul_pos (pow_pos (Nat.cast_pos.2 hN_pos) 2) (div_pos (W₂.im_pos w) (W₁.im_pos w)), rfl⟩
  have hr_ne : r ≠ 0 := fun h0 ↦ by
    obtain ⟨w⟩ : Nonempty (InfinitePlace E) := inferInstance
    have h := (hr_pos w).1
    rw [h0] at h
    simp at h
  -- Prove `Ideal.span {r} = 𝔨 * Ideal.map (starRingEquivO E) 𝔨` by prime multiplicities.
  let 𝔨_star : Ideal (𝓞 E) := Ideal.map (ERH.MarkedCMScaleConstancy.starRingEquivO E).toRingHom 𝔨
  have h𝔨_star_ne : 𝔨_star ≠ ⊥ := by
    intro h0
    obtain ⟨a, ha_mem, ha_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h𝔨_ne
    have hmem : (ERH.MarkedCMScaleConstancy.starRingEquivO E) a ∈ (⊥ : Ideal (𝓞 E)) :=
      h0 ▸ Ideal.mem_map_of_mem _ ha_mem
    rw [Ideal.mem_bot] at hmem
    exact ha_ne ((ERH.MarkedCMScaleConstancy.starRingEquivO E).injective (hmem.trans (map_zero _).symm))
  have h_mult_star (w : FinPlace E) :
      multiplicity w.asIdeal 𝔨_star = multiplicity (star w).asIdeal 𝔨 := by
    let e := ERH.MarkedCMScaleConstancy.starRingEquivO E
    have he_symm (a : 𝓞 E) : e (e a) = a := RingOfIntegers.ext (star_star (a : E))
    have he_w : Ideal.map e.toRingHom (star w).asIdeal = w.asIdeal := by
      ext a
      change a ∈ Ideal.map e.toRingHom (Ideal.comap e.toRingHom w.asIdeal) ↔ a ∈ w.asIdeal
      constructor
      · intro h; exact Ideal.map_comap_le h
      · intro h
        have hmem : e a ∈ Ideal.comap e.toRingHom w.asIdeal := by
          change e (e a) ∈ w.asIdeal; rwa [he_symm]
        have h1 := Ideal.mem_map_of_mem e.toRingHom hmem
        change e (e a) ∈ _ at h1
        rwa [he_symm] at h1
    have hfin₁ := FiniteMultiplicity.of_prime_left w.prime h𝔨_star_ne
    have hfin₂ := FiniteMultiplicity.of_prime_left (star w).prime h𝔨_ne
    have hiff (n : ℕ) : w.asIdeal ^ n ∣ 𝔨_star ↔ (star w).asIdeal ^ n ∣ 𝔨 := by
      rw [Ideal.dvd_iff_le, Ideal.dvd_iff_le, ← he_w, ← Ideal.map_pow]
      constructor
      · intro hle x hx
        have hx' : e x ∈ Ideal.map e.toRingHom ((star w).asIdeal ^ n) := hle (Ideal.mem_map_of_mem _ hx)
        rw [Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective] at hx'
        obtain ⟨y, hy, hyx⟩ := hx'
        exact e.injective hyx ▸ hy
      · intro hle
        exact Ideal.map_mono hle
    exact le_antisymm
      (hfin₂.pow_dvd_iff_le_multiplicity.1 ((hiff _).1 (hfin₁.pow_dvd_iff_le_multiplicity.2 le_rfl)))
      (hfin₁.pow_dvd_iff_le_multiplicity.1 ((hiff _).2 (hfin₂.pow_dvd_iff_le_multiplicity.2 le_rfl)))
  have hr_span : Ideal.span {r} = 𝔨 * 𝔨_star := by
    have hsp_ne : Ideal.span {r} ≠ ⊥ := Ideal.span_singleton_eq_bot.not.2 hr_ne
    have hmul_ne : 𝔨 * 𝔨_star ≠ ⊥ := mul_ne_zero h𝔨_ne h𝔨_star_ne
    have hfac : UniqueFactorizationMonoid.normalizedFactors (Ideal.span {r}) =
        UniqueFactorizationMonoid.normalizedFactors (𝔨 * 𝔨_star) := by
      ext P
      by_cases hP : P.IsPrime ∧ P ≠ ⊥
      · let w : FinPlace E := ⟨P, hP.1, hP.2⟩
        have hcnt (J : Ideal (𝓞 E)) (hJ : J ≠ ⊥) :
            Multiset.count P (UniqueFactorizationMonoid.normalizedFactors J) = multiplicity w.asIdeal J := by
          have hfin := FiniteMultiplicity.of_prime_left w.prime hJ
          have hem := UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors w.prime.irreducible hJ
          rw [hfin.emultiplicity_eq_multiplicity, normalize_eq] at hem
          exact (Nat.cast_injective hem).symm
        rw [hcnt _ hsp_ne, hcnt _ hmul_ne,
          multiplicity_mul w.prime (FiniteMultiplicity.of_prime_left w.prime hmul_ne),
          h_mult_star w]
        have hv_r : v ((algebraMap E (𝔸f E) (r : E)) w) =
            .exp (-(multiplicity w.asIdeal 𝔨 + multiplicity (star w).asIdeal 𝔨 : ℕ)) := hr₀_v w
        have hv_r' : v ((algebraMap E (𝔸f E) (r : E)) w) = .exp (-multiplicity w.asIdeal (Ideal.span {r})) := by
          change v (algebraMap E (LocField w) (r : E)) = _
          rw [v_algebraMap_eq_intValuation, w.intValuation_eq_exp_neg_multiplicity hr_ne]
        rw [hv_r'] at hv_r
        have h_inj : Function.Injective (fun z : ℤ ↦ (WithZero.coe (Multiplicative.ofAdd z) : WithZero (Multiplicative ℤ))) :=
          WithZero.coe_injective.comp Multiplicative.ofAdd.injective
        have hz := h_inj hv_r
        omega
      · have hzero (J : Ideal (𝓞 E)) (hJ : J ≠ ⊥) :
            Multiset.count P (UniqueFactorizationMonoid.normalizedFactors J) = 0 :=
          Multiset.count_eq_zero.2 fun hmem ↦ hP
            ⟨((Ideal.mem_normalizedFactors_iff hJ).1 hmem).1,
              fun h0 ↦ hJ (le_bot_iff.1 (h0 ▸ ((Ideal.mem_normalizedFactors_iff hJ).1 hmem).2))⟩
        rw [hzero _ hsp_ne, hzero _ hmul_ne]
    rw [← Ideal.prod_normalizedFactors_eq_self hsp_ne, ← Ideal.prod_normalizedFactors_eq_self hmul_ne, hfac]
  exact ⟨N, hN_pos, 𝔨, h𝔨_ne, r, hr_star, rfl, hr_pos, hr_span, fun w ↦ ht_val ▸ ht_v w⟩

/-- **Unit rigidity for `𝓞 E`-linear complex CM automorphisms:**
every `𝓞 E`-linear automorphism `e : X ≅ X` of a uniformised complex CM abelian variety `(X, u)`
with `u.lattice = realLattice E Unit` and `u.expMap (cmActionFock a z) = a • u.expMap z` is
multiplication by a global unit `u₀ : (𝓞 E)ˣ`! -/
theorem exists_unit_of_cm_aut
    {E : Type} [Field E] [CMType E] [WeilData E]
    {X : Over (Spec (of ℂ))} [IsAbelianScheme X] [ModuleObj (𝓞 E) X]
    (u : Uniformisation X (InfinitePlace E × Unit → ℂ))
    (hlat : u.lattice = realLattice E Unit)
    (hcm : ∀ (a : 𝓞 E) z, u.expMap (cmActionFock E Unit a z) = a • u.expMap z)
    (e : X ≅ X) [IsLinear (R := 𝓞 E) e.hom] :
    ∃ u₀ : (𝓞 E)ˣ, e.hom = (u₀ : 𝓞 E) • 𝟙 X := by
  have hinv_lin : IsLinear (R := 𝓞 E) e.inv := ⟨fun a ↦ by
    apply (cancel_mono e.hom).1
    rw [Category.assoc, e.inv_hom_id, Category.comp_id, IsLinear.smul_comp, e.inv_hom_id]⟩
  obtain ⟨L, hL_raw⟩ := u.universal ((IsAddMonHom.addMonoidHom e.hom _).comp u.expMap)
    ((u.holomorphicAt 0).comp_hom e.hom.left)
  have hL (z : InfinitePlace E × Unit → ℂ) : u.expMap (L z) = u.expMap z ≫ e.hom := hL_raw z
  obtain ⟨L', hL'_raw⟩ := u.universal ((IsAddMonHom.addMonoidHom e.inv _).comp u.expMap)
    ((u.holomorphicAt 0).comp_hom e.inv.left)
  have hL' (z : InfinitePlace E × Unit → ℂ) : u.expMap (L' z) = u.expMap z ≫ e.inv := hL'_raw z
  have eq_zero_of_maps_into_lattice
      (F : (InfinitePlace E × Unit → ℂ) →L[ℂ] (InfinitePlace E × Unit → ℂ))
      (hF : ∀ w, F w ∈ u.lattice) : F = 0 := by
    have hcont : Continuous (fun w ↦ (⟨F w, hF w⟩ : u.lattice)) := F.continuous.subtype_mk hF
    let S₀ : Set (InfinitePlace E × Unit → ℂ) :=
      (fun w ↦ (⟨F w, hF w⟩ : u.lattice)) ⁻¹' {⟨0, u.lattice.zero_mem⟩}
    have hclopen : IsClopen S₀ := (isClopen_discrete _).preimage hcont
    have hne : S₀.Nonempty := ⟨0, by simp [S₀]⟩
    have huniv : S₀ = Set.univ := (isClopen_iff.1 hclopen).resolve_left hne.ne_empty
    ext w i
    have hw : w ∈ S₀ := huniv ▸ Set.mem_univ w
    exact congrFun (congrArg Subtype.val hw) i
  -- `L` commutes with `cmActionFock a`, so `L` is diagonal in the `InfinitePlace E × Unit` basis.
  have hL_comm (a : 𝓞 E) (z : InfinitePlace E × Unit → ℂ) :
      L (cmActionFock E Unit a z) = cmActionFock E Unit a (L z) := by
    let F₁ : (InfinitePlace E × Unit → ℂ) →L[ℂ] (InfinitePlace E × Unit → ℂ) :=
      L.comp (cmActionFock E Unit a)
    let F₂ : (InfinitePlace E × Unit → ℂ) →L[ℂ] (InfinitePlace E × Unit → ℂ) :=
      (cmActionFock E Unit a).comp L
    have hdiff (w : InfinitePlace E × Unit → ℂ) : (F₁ - F₂) w ∈ u.lattice := by
      rw [u.eq_zero_iff, sub_apply, map_sub, sub_eq_zero]
      change u.expMap (L (cmActionFock E Unit a w)) = u.expMap (cmActionFock E Unit a (L w))
      rw [hL, hcm, hcm, hL, IsLinear.smul_comp]
    exact sub_eq_zero.1 (congrFun (congrArg DFunLike.coe (eq_zero_of_maps_into_lattice (F₁ - F₂) hdiff)) z)
  have hL_diag (i j : InfinitePlace E × Unit) (hij : i ≠ j) :
      L (Pi.single i 1) j = 0 := by
    obtain ⟨a, ha⟩ := New.Arakelov.pairwise_distinct_cmEmb_ringOfIntegers (Equiv.refl (InfinitePlace E)) i j hij
    have h1 := congrFun (hL_comm a (Pi.single i 1)) j
    have harg : cmActionFock E Unit a (Pi.single i 1) = Φ i.1 (a : E) • Pi.single i 1 := by
      ext k; by_cases hki : k = i <;> simp [cmActionFock_apply, hki]
    rw [harg, map_smul, Pi.smul_apply, smul_eq_mul, cmActionFock_apply] at h1
    have hsub : (Φ i.1 (a : E) - Φ j.1 (a : E)) * L (Pi.single i 1) j = 0 := by linear_combination h1
    exact (mul_eq_zero.1 hsub).resolve_left (sub_ne_zero.2 ha)
  let c (w : InfinitePlace E) : ℂ := L (Pi.single (w, ()) 1) (w, ())
  have hL_apply (z : InfinitePlace E × Unit → ℂ) (p : InfinitePlace E × Unit) :
      L z p = c p.1 * z p := by
    have hz : z = ∑ i : InfinitePlace E × Unit, z i • Pi.single i (1 : ℂ) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hz]
    rw [map_sum, Finset.sum_apply, Finset.sum_eq_single p]
    · rcases p with ⟨w, ⟨⟩⟩
      simp [c, mul_comm]
    · intro i _ hip
      rw [map_smul, Pi.smul_apply, smul_eq_mul, hL_diag i p hip, mul_zero]
    · intro h; exact absurd (Finset.mem_univ p) h
  -- Evaluate `L` on a nonzero lattice element `realImage x₀` to extract `u₀ ∈ E`!
  obtain ⟨N, hN_ne, hN_mem⟩ := exists_forall_mul_mem_Ô (fun _ : Unit ↦ (WeilData.α (E := E)).inv)
  let x₀ : Unit → E := fun _ ↦ (N : E)
  have hx₀_mem : x₀ ∈ idealLattice E Unit := by
    rw [mem_idealLattice]
    intro _
    change (WeilData.α (E := E)).inv * algebraMap E (𝔸f E) (N : E) ∈ Ô E
    rw [map_natCast, mul_comm]
    exact hN_mem ()
  have hLx₀_mem : L (realImage x₀) ∈ realLattice E Unit := by
    rw [← hlat, u.eq_zero_iff, hL]
    have h0 : u.expMap (realImage x₀) = 0 := (u.eq_zero_iff _).1 (hlat.symm ▸ mem_realLattice.2 ⟨x₀, hx₀_mem, rfl⟩)
    rw [h0, AddMonObj.zero_comp]
  obtain ⟨y₀, hy₀_mem, hy₀_eq⟩ := mem_realLattice.1 hLx₀_mem
  let u₀ : E := y₀ () / (N : E)
  have hc_eq (w : InfinitePlace E) : c w = Φ w u₀ := by
    have h1 := congrFun hy₀_eq (w, ())
    rw [hL_apply, realImage_apply, realImage_apply] at h1
    have hN_c : Φ w (N : E) ≠ 0 := (map_ne_zero (Φ w)).2 (Nat.cast_ne_zero.2 hN_ne)
    have hsc : (WeilData.scaleIdele (E := E) : 𝔸 E).1 w ≠ 0 := scaleIdele_fst_ne_zero w
    have h2 : Φ w (y₀ ()) = c w * Φ w (N : E) := by
      have h3 := congrArg (· * (WeilData.scaleIdele (E := E) : 𝔸 E).1 w) h1
      dsimp only [x₀] at h3
      field_simp [hsc] at h3
      exact h3
    change c w = Φ w (y₀ () / (N : E))
    rw [map_div₀, h2]
    field_simp [hN_c]
  -- Show `u₀` is integral (`u₀ ∈ 𝓞 E`) by verifying `u₀ * x ∈ idealLattice` for all `x ∈ idealLattice`!
  have hu₀_int : IsIntegral ℤ u₀ := by
    rw [← algebraMap_mem_Ô, mem_Ô]
    intro w
    -- Pick `x ∈ idealLattice` with `v_w(α⁻¹ * x) = 1`? Simpler: for ALL `a ∈ idealLattice`, `u₀ * a ∈ idealLattice`!
    -- Since `L` preserves `realLattice`, `∀ γ ∈ idealLattice, u₀ • γ ∈ idealLattice`!
    have h_stab (γ : Unit → E) (hγ : γ ∈ idealLattice E Unit) : u₀ • γ ∈ idealLattice E Unit := by
      have hLγ : L (realImage γ) ∈ realLattice E Unit := by
        rw [← hlat, u.eq_zero_iff, hL, (u.eq_zero_iff _).1 (hlat.symm ▸ mem_realLattice.2 ⟨γ, hγ, rfl⟩),
          AddMonObj.zero_comp]
      obtain ⟨δ, hδ_mem, hδ_eq⟩ := mem_realLattice.1 hLγ
      have hδ_u : δ = u₀ • γ := by
        apply injective_realImageHom
        ext ⟨w', ⟨⟩⟩
        change realImage δ (w', ()) = realImage (u₀ • γ) (w', ())
        rw [hδ_eq, hL_apply, hc_eq, realImage_apply, realImage_apply, Pi.smul_apply, smul_eq_mul,
          map_mul, mul_div_assoc]
      rwa [← hδ_u]
    -- Apply stability to `γ` generated by `WeilData.α` at place `w` via strong approximation, OR simply iterate `u₀^k * x₀ ∈ idealLattice`!
    have h_pow (k : ℕ) : (u₀ ^ k) • x₀ ∈ idealLattice E Unit := by
      induction k with
      | zero => simpa using hx₀_mem
      | succ k ih =>
        have : (u₀ ^ (k + 1)) • x₀ = u₀ • ((u₀ ^ k) • x₀) := by rw [pow_succ', mul_smul]
        rw [this]; exact h_stab _ ih
    by_contra hgt
    push Not at hgt
    -- `1 < v (u₀ w)`, so `v (u₀^k * x₀ w) → ∞`, contradicting `v (α⁻¹ * u₀^k * x₀ w) ≤ 1` for all `k`!
    have h_val_pos : 0 < v ((WeilData.α (E := E)).inv w * algebraMap E (LocField w) (N : E)) := by
      rw [zero_lt_iff, Valuation.ne_zero_iff]
      refine mul_ne_zero ?_ ((map_ne_zero _).2 (Nat.cast_ne_zero.2 hN_ne))
      intro h0
      have h1 : ((WeilData.α (E := E)).val * (WeilData.α (E := E)).inv) w = 1 := by
        rw [(WeilData.α (E := E)).val_inv]; rfl
      change (WeilData.α (E := E)).val w * (WeilData.α (E := E)).inv w = 1 at h1
      rw [h0, mul_zero] at h1; exact zero_ne_one h1
    obtain ⟨m_b, hm_b⟩ := WithZero.ne_zero_iff_exists.1 h_val_pos.ne'
    obtain ⟨m_u, hm_u⟩ := WithZero.ne_zero_iff_exists.1 (lt_trans zero_lt_one hgt).ne'
    have hm_u_pos : 0 < Multiplicative.toAdd m_u := by
      have : (1 : Multiplicative ℤ) < m_u := WithZero.coe_lt_coe.1 (hm_u ▸ hgt)
      exact this
    let k : ℕ := (-Multiplicative.toAdd m_b).toNat + 1
    have hk_v : v (((WeilData.α (E := E)).inv * algebraMap E (𝔸f E) (u₀ ^ k * (N : E))) w) ≤ 1 :=
      mem_Ô.1 ((mem_idealLattice.1 (h_pow k)) ()) w
    have h_v_mul (x y : 𝔸f E) : v ((x * y) w) = v (x w) * v (y w) := map_mul v (x w) (y w)
    have h1 : v ((algebraMap E (𝔸f E) u₀) w) ^ k *
        v ((WeilData.α (E := E)).inv w * algebraMap E (LocField w) (N : E)) ≤ 1 := by
      rw [map_mul, map_pow, h_v_mul, h_v_mul] at hk_v
      have hpow : v (((algebraMap E (𝔸f E) u₀) ^ k) w) = v ((algebraMap E (𝔸f E) u₀) w) ^ k :=
        map_pow v ((algebraMap E (𝔸f E) u₀) w) k
      rw [hpow] at hk_v
      rw [map_mul]
      have hreorder : v ((algebraMap E (𝔸f E) u₀) w) ^ k *
          (v ((WeilData.α (E := E)).inv w) * v (algebraMap E (LocField w) (N : E))) =
          v ((WeilData.α (E := E)).inv w) *
          (v ((algebraMap E (𝔸f E) u₀) w) ^ k * v ((algebraMap E (𝔸f E) (N : E)) w)) := by
        change _ = v ((WeilData.α (E := E)).inv w) *
          (v ((algebraMap E (𝔸f E) u₀) w) ^ k * v (algebraMap E (LocField w) (N : E)))
        ac_rfl
      rw [hreorder]
      exact hk_v
    rw [← hm_u, ← hm_b, ← WithZero.coe_pow, ← WithZero.coe_mul] at h1
    have h2 : (m_u ^ k * m_b : Multiplicative ℤ) ≤ 1 := WithZero.coe_le_coe.1 h1
    have h3 : (k : ℤ) * Multiplicative.toAdd m_u + Multiplicative.toAdd m_b ≤ 0 := by
      have h2' : Multiplicative.toAdd (m_u ^ k * m_b) ≤ Multiplicative.toAdd (1 : Multiplicative ℤ) := h2
      simpa only [toAdd_mul, toAdd_pow, toAdd_one, nsmul_eq_mul] using h2'
    have h4 : (k : ℤ) * 1 ≤ (k : ℤ) * Multiplicative.toAdd m_u :=
      mul_le_mul_of_nonneg_left hm_u_pos (Nat.cast_nonneg k)
    omega
  have hLL' : L'.comp L = ContinuousLinearMap.id ℂ (InfinitePlace E × Unit → ℂ) := by
    have hdiff (w : InfinitePlace E × Unit → ℂ) :
        (L'.comp L - ContinuousLinearMap.id ℂ (InfinitePlace E × Unit → ℂ)) w ∈ u.lattice := by
      rw [u.eq_zero_iff, sub_apply, map_sub, sub_eq_zero]
      change u.expMap (L' (L w)) = u.expMap w
      rw [hL', hL, Category.assoc, e.hom_inv_id, Category.comp_id]
    exact sub_eq_zero.1 (eq_zero_of_maps_into_lattice _ hdiff)
  have hu₀_ne : u₀ ≠ 0 := by
    intro h0
    obtain ⟨w⟩ : Nonempty (InfinitePlace E) := inferInstance
    have h1 := congrFun (congrArg DFunLike.coe hLL') (Pi.single (w, ()) 1)
    have h2 : L (Pi.single (w, ()) 1) = 0 := by
      ext ⟨w', ⟨⟩⟩
      rw [hL_apply, hc_eq, h0, map_zero, zero_mul]; rfl
    rw [ContinuousLinearMap.comp_apply, h2, map_zero] at h1
    have h3 := congrFun h1 (w, ())
    simp at h3
  have hv₀_int : IsIntegral ℤ u₀⁻¹ := by
    have hL'_apply (z : InfinitePlace E × Unit → ℂ) (p : InfinitePlace E × Unit) :
        L' z p = Φ p.1 u₀⁻¹ * z p := by
      have h1 := congrFun (congrFun (congrArg DFunLike.coe hLL') (fun q ↦ Φ q.1 u₀⁻¹ * z q)) p
      have h2 : L (fun q ↦ Φ q.1 u₀⁻¹ * z q) = z := by
        ext q
        rw [hL_apply, hc_eq, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hu₀_ne, map_one, one_mul]
      rw [ContinuousLinearMap.comp_apply, h2] at h1
      exact h1
    rw [← algebraMap_mem_Ô, mem_Ô]
    intro w
    have h_stab (γ : Unit → E) (hγ : γ ∈ idealLattice E Unit) : u₀⁻¹ • γ ∈ idealLattice E Unit := by
      have hLγ : L' (realImage γ) ∈ realLattice E Unit := by
        rw [← hlat, u.eq_zero_iff, hL', (u.eq_zero_iff _).1 (hlat.symm ▸ mem_realLattice.2 ⟨γ, hγ, rfl⟩),
          AddMonObj.zero_comp]
      obtain ⟨δ, hδ_mem, hδ_eq⟩ := mem_realLattice.1 hLγ
      have hδ_u : δ = u₀⁻¹ • γ := by
        apply injective_realImageHom
        ext ⟨w', ⟨⟩⟩
        change realImage δ (w', ()) = realImage (u₀⁻¹ • γ) (w', ())
        rw [hδ_eq, hL'_apply, realImage_apply, realImage_apply, Pi.smul_apply, smul_eq_mul,
          map_mul, mul_div_assoc]
      rwa [← hδ_u]
    have h_pow (k : ℕ) : (u₀⁻¹ ^ k) • x₀ ∈ idealLattice E Unit := by
      induction k with
      | zero => simpa using hx₀_mem
      | succ k ih =>
        have : (u₀⁻¹ ^ (k + 1)) • x₀ = u₀⁻¹ • ((u₀⁻¹ ^ k) • x₀) := by rw [pow_succ', mul_smul]
        rw [this]; exact h_stab _ ih
    by_contra hgt
    push Not at hgt
    have h_val_pos : 0 < v ((WeilData.α (E := E)).inv w * algebraMap E (LocField w) (N : E)) := by
      rw [zero_lt_iff, Valuation.ne_zero_iff]
      refine mul_ne_zero ?_ ((map_ne_zero _).2 (Nat.cast_ne_zero.2 hN_ne))
      intro h0
      have h1 : ((WeilData.α (E := E)).val * (WeilData.α (E := E)).inv) w = 1 := by
        rw [(WeilData.α (E := E)).val_inv]; rfl
      change (WeilData.α (E := E)).val w * (WeilData.α (E := E)).inv w = 1 at h1
      rw [h0, mul_zero] at h1; exact zero_ne_one h1
    obtain ⟨m_b, hm_b⟩ := WithZero.ne_zero_iff_exists.1 h_val_pos.ne'
    obtain ⟨m_u, hm_u⟩ := WithZero.ne_zero_iff_exists.1 (lt_trans zero_lt_one hgt).ne'
    have hm_u_pos : 0 < Multiplicative.toAdd m_u := WithZero.coe_lt_coe.1 (hm_u ▸ hgt)
    let k : ℕ := (-Multiplicative.toAdd m_b).toNat + 1
    have hk_v : v (((WeilData.α (E := E)).inv * algebraMap E (𝔸f E) (u₀⁻¹ ^ k * (N : E))) w) ≤ 1 :=
      mem_Ô.1 ((mem_idealLattice.1 (h_pow k)) ()) w
    have h_v_mul (x y : 𝔸f E) : v ((x * y) w) = v (x w) * v (y w) := map_mul v (x w) (y w)
    have h1 : v ((algebraMap E (𝔸f E) u₀⁻¹) w) ^ k *
        v ((WeilData.α (E := E)).inv w * algebraMap E (LocField w) (N : E)) ≤ 1 := by
      rw [map_mul, map_pow, h_v_mul, h_v_mul] at hk_v
      have hpow : v (((algebraMap E (𝔸f E) u₀⁻¹) ^ k) w) = v ((algebraMap E (𝔸f E) u₀⁻¹) w) ^ k :=
        map_pow v ((algebraMap E (𝔸f E) u₀⁻¹) w) k
      rw [hpow] at hk_v
      rw [map_mul]
      have hreorder : v ((algebraMap E (𝔸f E) u₀⁻¹) w) ^ k *
          (v ((WeilData.α (E := E)).inv w) * v (algebraMap E (LocField w) (N : E))) =
          v ((WeilData.α (E := E)).inv w) *
          (v ((algebraMap E (𝔸f E) u₀⁻¹) w) ^ k * v ((algebraMap E (𝔸f E) (N : E)) w)) := by
        change _ = v ((WeilData.α (E := E)).inv w) *
          (v ((algebraMap E (𝔸f E) u₀⁻¹) w) ^ k * v (algebraMap E (LocField w) (N : E)))
        ac_rfl
      rw [hreorder]
      exact hk_v
    rw [← hm_u, ← hm_b, ← WithZero.coe_pow, ← WithZero.coe_mul] at h1
    have h2 : (m_u ^ k * m_b : Multiplicative ℤ) ≤ 1 := WithZero.coe_le_coe.1 h1
    have h3 : (k : ℤ) * Multiplicative.toAdd m_u + Multiplicative.toAdd m_b ≤ 0 := by
      have h2' : Multiplicative.toAdd (m_u ^ k * m_b) ≤ Multiplicative.toAdd (1 : Multiplicative ℤ) := h2
      simpa only [toAdd_mul, toAdd_pow, toAdd_one, nsmul_eq_mul] using h2'
    have h4 : (k : ℤ) * 1 ≤ (k : ℤ) * Multiplicative.toAdd m_u :=
      mul_le_mul_of_nonneg_left hm_u_pos (Nat.cast_nonneg k)
    omega
  let u_unit : (𝓞 E)ˣ :=
    ⟨⟨u₀, hu₀_int⟩, ⟨u₀⁻¹, hv₀_int⟩,
      RingOfIntegers.ext (mul_inv_cancel₀ hu₀_ne),
      RingOfIntegers.ext (inv_mul_cancel₀ hu₀_ne)⟩
  refine ⟨u_unit, ?_⟩
  have sep := isSeparatingFamily_atGeneric_of_surjective u.surjective
  rw [atGeneric_eq] at sep
  refine sep.hom_ext fun z ↦ ?_
  rw [ModuleObj.comp_smul, Category.comp_id, ← hcm ⟨u₀, hu₀_int⟩ z, ← hL z]
  congr 1
  ext p
  rw [hL_apply, hc_eq]
  rfl

private lemma le_one_of_mul_exp_le {x : WithZero (Multiplicative ℤ)} {m : ℤ}
    (h : x * WithZero.exp m ≤ WithZero.exp m) : x ≤ 1 := by
  have h1 := mul_le_mul_left h (WithZero.exp (-m))
  rw [mul_assoc, ← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero, mul_one] at h1
  exact h1

private def diagCMMap {E : Type} [Field E] [CMType E] (c : InfinitePlace E → ℂ) :
    (InfinitePlace E × Unit → ℂ) →L[ℂ] (InfinitePlace E × Unit → ℂ) :=
  (LinearMap.pi fun p : InfinitePlace E × Unit ↦ c p.1 • LinearMap.proj p).toContinuousLinearMap

private lemma diagCMMap_apply {E : Type} [Field E] [CMType E] (c : InfinitePlace E → ℂ)
    (z : InfinitePlace E × Unit → ℂ) (p : InfinitePlace E × Unit) :
    diagCMMap c z p = c p.1 * z p := rfl

/-- **Complex CM isogeny + prime-to-`p` complementary isogenies on the SAME CM type `E`:**
given two projective abelian varieties `X₁, X₂ / Spec ℂ` with `ModuleObj (𝓞 E)` and uniformisations
`u₁, u₂` for `W₁, W₂ : WeilData E` (same `[CMType E]`), constructs `𝔨, r, φ, g` and prime-to-`p`
complementary isogenies `(𝔮, α, ψ, ψ')` via `existsUnique_hom_of_periodMap`. -/
theorem exists_cm_complex_isogeny_of_same_cmType
    {E : Type} [Field E] [CMType E] (W₁ W₂ : WeilData E)
    {X₁ X₂ : Over (Spec (of ℂ))} [IsAbelianScheme X₁] [IsAbelianScheme X₂]
    [ModuleObj (𝓞 E) X₁] [ModuleObj (𝓞 E) X₂]
    (u₁ : Uniformisation X₁ (InfinitePlace E × Unit → ℂ))
    (u₂ : Uniformisation X₂ (InfinitePlace E × Unit → ℂ))
    (hlat₁ : u₁.lattice = (letI := W₁; realLattice E Unit))
    (hlat₂ : u₂.lattice = (letI := W₂; realLattice E Unit))
    (hcm₁ : ∀ (a : 𝓞 E) z, u₁.expMap (cmActionFock E Unit a z) = a • u₁.expMap z)
    (hcm₂ : ∀ (a : 𝓞 E) z, u₂.expMap (cmActionFock E Unit a z) = a • u₂.expMap z)
    {I₁ I₂ : Type} [Finite I₁] [Finite I₂]
    {N₁ : LineBundle X₁.left I₁} {N₂ : LineBundle X₂.left I₂}
    (emb₁ : N₁.IsProjEmbedding X₁.hom) (par₁ : N₁.picClass.ParallelogramLaw)
    (emb₂ : N₂.IsProjEmbedding X₂.hom) (par₂ : N₂.picClass.ParallelogramLaw) :
    ∃ (𝔨 : Ideal (𝓞 E)) (_ : 𝔨 ≠ ⊥) (r : 𝓞 E)
      (φ : X₁ ⟶ X₂) (_ : IsLinear (R := 𝓞 E) φ)
      (g : X₂ ⟶ X₁) (_ : IsLinear (R := 𝓞 E) g)
      (L_φ : (InfinitePlace E × Unit → ℂ) →L[ℂ] (InfinitePlace E × Unit → ℂ)),
      star r = r ∧
      (∀ w : InfinitePlace E, 0 < (Φ w (r : E)).re ∧ (Φ w (r : E)).im = 0) ∧
      Ideal.span {r} = 𝔨 * Ideal.map (ERH.MarkedCMScaleConstancy.starRingEquivO E).toRingHom 𝔨 ∧
      (∀ z, u₁.expMap z ≫ φ = u₂.expMap (L_φ z)) ∧
      (∀ x y : InfinitePlace E × Unit → ℂ,
        (New.fockForm (InfinitePlace E × Unit)) (L_φ x) (L_φ y) =
          (New.fockForm (InfinitePlace E × Unit)) (cmActionFock E Unit r x) y) ∧
      φ ≫ g = 𝔨.absNorm • 𝟙 X₁ ∧
      g ≫ φ = 𝔨.absNorm • 𝟙 X₂ ∧
      (∀ p : ℕ, p.Prime →
        ∃ (𝔮 : Ideal (𝓞 E)) (α : 𝓞 E)
          (ψ : X₂ ⟶ X₁) (_ : IsLinear (R := 𝓞 E) ψ)
          (ψ' : X₁ ⟶ X₂) (_ : IsLinear (R := 𝓞 E) ψ'),
          p.Coprime 𝔮.absNorm ∧ α ≠ 0 ∧ 𝔨 * 𝔮 = Ideal.span {α} ∧
          φ ≫ ψ = α • 𝟙 X₁ ∧ ψ ≫ ψ' = (𝔮.absNorm : 𝓞 E) • 𝟙 X₂) := by
  obtain ⟨N, hN_pos, 𝔨, h𝔨_ne, r, hr_star, hr_eq, hr_pos, hr_span, ht_v⟩ :=
    exists_cm_idele_kernel_and_similitude W₁ W₂
  have hN_ne : (N : E) ≠ 0 := Nat.cast_ne_zero.2 hN_pos.ne'
  let s₁ (w : InfinitePlace E) : ℂ := letI := W₁; (WeilData.scaleIdele (E := E) : 𝔸 E).1 w
  let s₂ (w : InfinitePlace E) : ℂ := letI := W₂; (WeilData.scaleIdele (E := E) : 𝔸 E).1 w
  have hs₁_ne (w : InfinitePlace E) : s₁ w ≠ 0 := by let := W₁; exact scaleIdele_fst_ne_zero w
  have hs₂_ne (w : InfinitePlace E) : s₂ w ≠ 0 := by let := W₂; exact scaleIdele_fst_ne_zero w
  let mkHom₁₂ (γ : E)
      (hγ : algebraMap E (𝔸f E) γ * W₁.α.val * W₂.α.inv ∈ Ô E) :
      ∃ f : X₁ ⟶ X₂, IsLinear (R := 𝓞 E) f ∧
        ∀ z, u₁.expMap z ≫ f = u₂.expMap (diagCMMap (fun w ↦ Φ w γ * (s₁ w / s₂ w)) z) := by
    let F := diagCMMap (fun w ↦ Φ w γ * (s₁ w / s₂ w))
    have hper : ∀ l ∈ u₁.lattice, F l ∈ u₂.lattice := by
      intro l hl
      rw [hlat₁] at hl
      rw [hlat₂]
      obtain ⟨x, hx, rfl⟩ := (letI := W₁; mem_realLattice.1 hl)
      refine (letI := W₂; mem_realLattice.2 ⟨γ • x, ?_, ?_⟩)
      · change ∀ i : Unit, W₂.α.inv * algebraMap E (𝔸f E) (γ * x i) ∈ Ô E
        intro i
        have hxi : W₁.α.inv * algebraMap E (𝔸f E) (x i) ∈ Ô E := hx i
        have hmul : W₂.α.inv * algebraMap E (𝔸f E) (γ * x i) =
            (algebraMap E (𝔸f E) γ * W₁.α.val * W₂.α.inv) * (W₁.α.inv * algebraMap E (𝔸f E) (x i)) := by
          rw [map_mul]
          have hcancel : W₁.α.val * W₁.α.inv = 1 := W₁.α.val_inv
          calc W₂.α.inv * (algebraMap E (𝔸f E) γ * algebraMap E (𝔸f E) (x i))
              = (algebraMap E (𝔸f E) γ * 1 * W₂.α.inv) * algebraMap E (𝔸f E) (x i) := by ring
            _ = (algebraMap E (𝔸f E) γ * (W₁.α.val * W₁.α.inv) * W₂.α.inv) * algebraMap E (𝔸f E) (x i) := by
                rw [hcancel]
            _ = _ := by ring
        rw [hmul]
        exact (Ô E).mul_mem hγ hxi
      · ext ⟨w, i⟩
        have h1 : (letI := W₁; realImage x (w, i)) = Φ w (x i) / s₁ w := by
          let := W₁; exact realImage_apply x (w, i)
        have h2 : (letI := W₂; realImage (γ • x) (w, i)) = Φ w (γ * x i) / s₂ w := by
          let := W₂; exact realImage_apply (γ • x) (w, i)
        rw [diagCMMap_apply, h1, h2, map_mul]
        field_simp [hs₁_ne w, hs₂_ne w]
    obtain ⟨f, ⟨_, hmark⟩, -⟩ :=
      ERH.VacuumDescent.CubicalFibreModel.existsUnique_hom_of_periodMap u₁ u₂ F hper emb₁ par₁ emb₂ par₂
    have hsep := isSeparatingFamily_atGeneric_of_surjective u₁.surjective
    rw [atGeneric_eq] at hsep
    have hlin : IsLinear (R := 𝓞 E) f := ⟨fun a ↦ hsep.hom_ext fun z ↦ by
      rw [← Category.assoc, ModuleObj.comp_smul, Category.comp_id, ModuleObj.comp_smul,
        ← hcm₁ a z, hmark, hmark, ← hcm₂ a]
      congr 1
      ext ⟨w, i⟩
      change Φ w γ * (s₁ w / s₂ w) * (Φ w (a : E) * z (w, i)) =
        Φ w (a : E) * (Φ w γ * (s₁ w / s₂ w) * z (w, i))
      ring⟩
    exact ⟨f, hlin, hmark⟩
  let mkHom₂₁ (δ : E)
      (hδ : algebraMap E (𝔸f E) δ * W₂.α.val * W₁.α.inv ∈ Ô E) :
      ∃ f : X₂ ⟶ X₁, IsLinear (R := 𝓞 E) f ∧
        ∀ z, u₂.expMap z ≫ f = u₁.expMap (diagCMMap (fun w ↦ Φ w δ * (s₂ w / s₁ w)) z) := by
    let F := diagCMMap (fun w ↦ Φ w δ * (s₂ w / s₁ w))
    have hper : ∀ l ∈ u₂.lattice, F l ∈ u₁.lattice := by
      intro l hl
      rw [hlat₂] at hl
      rw [hlat₁]
      obtain ⟨x, hx, rfl⟩ := (letI := W₂; mem_realLattice.1 hl)
      refine (letI := W₁; mem_realLattice.2 ⟨δ • x, ?_, ?_⟩)
      · change ∀ i : Unit, W₁.α.inv * algebraMap E (𝔸f E) (δ * x i) ∈ Ô E
        intro i
        have hxi : W₂.α.inv * algebraMap E (𝔸f E) (x i) ∈ Ô E := hx i
        have hmul : W₁.α.inv * algebraMap E (𝔸f E) (δ * x i) =
            (algebraMap E (𝔸f E) δ * W₂.α.val * W₁.α.inv) * (W₂.α.inv * algebraMap E (𝔸f E) (x i)) := by
          rw [map_mul]
          have hcancel : W₂.α.val * W₂.α.inv = 1 := W₂.α.val_inv
          calc W₁.α.inv * (algebraMap E (𝔸f E) δ * algebraMap E (𝔸f E) (x i))
              = (algebraMap E (𝔸f E) δ * 1 * W₁.α.inv) * algebraMap E (𝔸f E) (x i) := by ring
            _ = (algebraMap E (𝔸f E) δ * (W₂.α.val * W₂.α.inv) * W₁.α.inv) * algebraMap E (𝔸f E) (x i) := by
                rw [hcancel]
            _ = _ := by ring
        rw [hmul]
        exact (Ô E).mul_mem hδ hxi
      · ext ⟨w, i⟩
        have h1 : (letI := W₂; realImage x (w, i)) = Φ w (x i) / s₂ w := by
          let := W₂; exact realImage_apply x (w, i)
        have h2 : (letI := W₁; realImage (δ • x) (w, i)) = Φ w (δ * x i) / s₁ w := by
          let := W₁; exact realImage_apply (δ • x) (w, i)
        rw [diagCMMap_apply, h1, h2, map_mul]
        field_simp [hs₁_ne w, hs₂_ne w]
    obtain ⟨f, ⟨_, hmark⟩, -⟩ :=
      ERH.VacuumDescent.CubicalFibreModel.existsUnique_hom_of_periodMap u₂ u₁ F hper emb₂ par₂ emb₁ par₁
    have hsep := isSeparatingFamily_atGeneric_of_surjective u₂.surjective
    rw [atGeneric_eq] at hsep
    have hlin : IsLinear (R := 𝓞 E) f := ⟨fun a ↦ hsep.hom_ext fun z ↦ by
      rw [← Category.assoc, ModuleObj.comp_smul, Category.comp_id, ModuleObj.comp_smul,
        ← hcm₂ a z, hmark, hmark, ← hcm₁ a]
      congr 1
      ext ⟨w, i⟩
      change Φ w δ * (s₂ w / s₁ w) * (Φ w (a : E) * z (w, i)) =
        Φ w (a : E) * (Φ w δ * (s₂ w / s₁ w) * z (w, i))
      ring⟩
    exact ⟨f, hlin, hmark⟩
  have hφ_mem : algebraMap E (𝔸f E) (N : E) * W₁.α.val * W₂.α.inv ∈ Ô E := by
    rw [mem_Ô]
    intro w
    rw [map_natCast, ht_v w]
    change WithZero.coe (Multiplicative.ofAdd _) ≤ WithZero.coe (Multiplicative.ofAdd (0 : ℤ))
    rw [WithZero.coe_le_coe]
    exact Int.neg_nonpos_of_nonneg (Nat.cast_nonneg _)
  obtain ⟨φ, hφ_lin, hφ_exp⟩ := mkHom₁₂ (N : E) hφ_mem
  have h_div_mem (α : 𝓞 E) (hα_in : α ∈ 𝔨) :
      algebraMap E (𝔸f E) ((α : E) / (N : E)) * W₂.α.val * W₁.α.inv ∈ Ô E := by
    rw [mem_Ô]
    intro w
    by_cases hα0 : α = 0
    · simp [hα0]
    · have hprod : (algebraMap E (𝔸f E) ((α : E) / (N : E)) * W₂.α.val * W₁.α.inv) *
          ((N : 𝔸f E) * W₁.α.val * W₂.α.inv) = algebraMap E (𝔸f E) (α : E) := by
        have h1 : algebraMap E (𝔸f E) ((α : E) / (N : E)) * (N : 𝔸f E) = algebraMap E (𝔸f E) (α : E) := by
          rw [← map_natCast (algebraMap E (𝔸f E)) N, ← map_mul, div_mul_cancel₀ _ hN_ne]
        calc (algebraMap E (𝔸f E) ((α : E) / (N : E)) * W₂.α.val * W₁.α.inv) *
                ((N : 𝔸f E) * W₁.α.val * W₂.α.inv)
            = (algebraMap E (𝔸f E) ((α : E) / (N : E)) * (N : 𝔸f E)) *
                (W₁.α.inv * W₁.α.val) * (W₂.α.val * W₂.α.inv) := by ring
          _ = algebraMap E (𝔸f E) (α : E) * 1 * 1 := by rw [h1, W₁.α.inv_val, W₂.α.val_inv]
          _ = algebraMap E (𝔸f E) (α : E) := by ring
      have hv_prod : v ((algebraMap E (𝔸f E) ((α : E) / (N : E)) * W₂.α.val * W₁.α.inv) w) *
          v (((N : 𝔸f E) * W₁.α.val * W₂.α.inv) w) = v ((algebraMap E (𝔸f E) (α : E)) w) := by
        have h := congrArg (fun x : 𝔸f E ↦ v (x w)) hprod
        have hmul : (((algebraMap E (𝔸f E) ((α : E) / (N : E)) * W₂.α.val * W₁.α.inv) *
            ((N : 𝔸f E) * W₁.α.val * W₂.α.inv)) w) =
            (algebraMap E (𝔸f E) ((α : E) / (N : E)) * W₂.α.val * W₁.α.inv) w *
            ((N : 𝔸f E) * W₁.α.val * W₂.α.inv) w := rfl
        rw [hmul, map_mul] at h
        exact h
      rw [ht_v w] at hv_prod
      have hv_α : v ((algebraMap E (𝔸f E) (α : E)) w) = .exp (-multiplicity w.asIdeal (Ideal.span {α})) := by
        change v (algebraMap E (LocField w) (α : E)) = _
        rw [v_algebraMap_eq_intValuation, w.intValuation_eq_exp_neg_multiplicity hα0]
      have hmult_le : multiplicity w.asIdeal 𝔨 ≤ multiplicity w.asIdeal (Ideal.span {α}) := by
        have hfin₁ := FiniteMultiplicity.of_prime_left w.prime h𝔨_ne
        have hfin₂ := FiniteMultiplicity.of_prime_left w.prime (Ideal.span_singleton_eq_bot.not.2 hα0)
        exact hfin₂.pow_dvd_iff_le_multiplicity.1
          ((hfin₁.pow_dvd_iff_le_multiplicity.2 le_rfl).trans
            (Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hα_in)))
      rw [hv_α] at hv_prod
      refine le_one_of_mul_exp_le (m := -(multiplicity w.asIdeal 𝔨 : ℤ)) ?_
      rw [hv_prod]
      change WithZero.coe (Multiplicative.ofAdd _) ≤ WithZero.coe (Multiplicative.ofAdd _)
      rw [WithZero.coe_le_coe]
      exact Int.neg_le_neg (Nat.cast_le.2 hmult_le)
  obtain ⟨g, hg_lin, hg_exp⟩ := mkHom₂₁ ((𝔨.absNorm : E) / (N : E))
    (by simpa using h_div_mem (𝔨.absNorm : 𝓞 E) (Ideal.absNorm_mem 𝔨))
  have hsep₁ := isSeparatingFamily_atGeneric_of_surjective u₁.surjective
  rw [atGeneric_eq] at hsep₁
  have hsep₂ := isSeparatingFamily_atGeneric_of_surjective u₂.surjective
  rw [atGeneric_eq] at hsep₂
  have hφg : φ ≫ g = 𝔨.absNorm • 𝟙 X₁ := hsep₁.hom_ext fun z ↦ by
    rw [← Category.assoc, hφ_exp, hg_exp, comp_nsmul, Category.comp_id,
      ← Nat.cast_smul_eq_nsmul (𝓞 E), ← hcm₁]
    congr 1
    ext ⟨w, i⟩
    change (Φ w ((𝔨.absNorm : E) / (N : E)) * (s₂ w / s₁ w)) *
        ((Φ w (N : E) * (s₁ w / s₂ w)) * z (w, i)) =
      Φ w ((𝔨.absNorm : 𝓞 E) : E) * z (w, i)
    rw [map_div₀, map_natCast, map_natCast, show ((𝔨.absNorm : 𝓞 E) : E) = (𝔨.absNorm : E) from map_natCast _ _,
      map_natCast]
    have hN_c : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN_pos.ne'
    field_simp [hs₁_ne w, hs₂_ne w, hN_c]
  have hgφ : g ≫ φ = 𝔨.absNorm • 𝟙 X₂ := hsep₂.hom_ext fun z ↦ by
    rw [← Category.assoc, hg_exp, hφ_exp, comp_nsmul, Category.comp_id,
      ← Nat.cast_smul_eq_nsmul (𝓞 E), ← hcm₂]
    congr 1
    ext ⟨w, i⟩
    change (Φ w (N : E) * (s₁ w / s₂ w)) *
        ((Φ w ((𝔨.absNorm : E) / (N : E)) * (s₂ w / s₁ w)) * z (w, i)) =
      Φ w ((𝔨.absNorm : 𝓞 E) : E) * z (w, i)
    rw [map_div₀, map_natCast, map_natCast, show ((𝔨.absNorm : 𝓞 E) : E) = (𝔨.absNorm : E) from map_natCast _ _,
      map_natCast]
    have hN_c : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN_pos.ne'
    field_simp [hs₁_ne w, hs₂_ne w, hN_c]
  let L_φ := diagCMMap (fun w ↦ Φ w (N : E) * (s₁ w / s₂ w))
  have hfock : ∀ x y : InfinitePlace E × Unit → ℂ,
      (New.fockForm (InfinitePlace E × Unit)) (L_φ x) (L_φ y) =
        (New.fockForm (InfinitePlace E × Unit)) (cmActionFock E Unit r x) y := by
    intro x y
    simp only [New.fockForm_apply, dotProduct, Pi.star_apply]
    refine Finset.sum_congr rfl fun ⟨w, i⟩ _ ↦ ?_
    rw [diagCMMap_apply, diagCMMap_apply, cmActionFock_apply]
    have hs_ratio : (s₁ w / s₂ w) * star (s₁ w / s₂ w) = ((Φ w W₂.j).im / (Φ w W₁.j).im : ℝ) := by
      have hs1 : s₁ w = (((Real.sqrt (2 * Real.pi * (Φ w W₁.j).im))⁻¹ : ℝ) : ℂ) := rfl
      have hs2 : s₂ w = (((Real.sqrt (2 * Real.pi * (Φ w W₂.j).im))⁻¹ : ℝ) : ℂ) := rfl
      rw [hs1, hs2, ← Complex.ofReal_div, Complex.star_def, Complex.conj_ofReal,
        ← Complex.ofReal_mul]
      congr 1
      have h1 : 0 < 2 * Real.pi * (Φ w W₁.j).im := by positivity [Real.pi_pos, W₁.im_pos w]
      have h2 : 0 < 2 * Real.pi * (Φ w W₂.j).im := by positivity [Real.pi_pos, W₂.im_pos w]
      rw [inv_div_inv, ← mul_div_mul_comm, Real.mul_self_sqrt h2.le, Real.mul_self_sqrt h1.le]
      field_simp [Real.pi_ne_zero]
    have hr_val : Φ w (r : E) = ((N : ℝ) ^ 2 * ((Φ w W₂.j).im / (Φ w W₁.j).im) : ℝ) := by
      have hj_re (W : WeilData E) : (Φ w W.j).re = 0 := by
        have hst : star (Φ w W.j) = -(Φ w W.j) := by
          rw [← map_star_complex (Φ w) W.j, W.star_j, map_neg]
        have hre := congrArg Complex.re hst; simp at hre; linarith
      have hj_eq (W : WeilData E) : Φ w W.j = ((Φ w W.j).im : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [hj_re W]
      have hdiv : Φ w (W₂.j / W₁.j) = (((Φ w W₂.j).im / (Φ w W₁.j).im : ℝ) : ℂ) := by
        conv_lhs => rw [map_div₀, hj_eq W₂, hj_eq W₁, mul_div_mul_right _ _ Complex.I_ne_zero]
        push_cast; rfl
      rw [hr_eq, map_mul, map_pow, map_natCast, hdiv]
      push_cast; rfl
    have hlam : (Φ w (N : E) * (s₁ w / s₂ w)) * star (Φ w (N : E) * (s₁ w / s₂ w)) = Φ w (r : E) := by
      rw [star_mul, map_natCast, star_natCast, hr_val]
      calc (N : ℂ) * (s₁ w / s₂ w) * (star (s₁ w / s₂ w) * (N : ℂ))
          = (N : ℂ) ^ 2 * ((s₁ w / s₂ w) * star (s₁ w / s₂ w)) := by ring
        _ = (N : ℂ) ^ 2 * (((Φ w W₂.j).im / (Φ w W₁.j).im : ℝ) : ℂ) := by rw [hs_ratio]
        _ = _ := by push_cast; ring
    have hr_star_c : star (Φ w (r : E)) = Φ w (r : E) := by
      rw [← map_star_complex (Φ w) (r : E), show star (r : E) = ((star r : 𝓞 E) : E) from rfl, hr_star]
    change star ((Φ w (N : E) * (s₁ w / s₂ w)) * x (w, i)) * ((Φ w (N : E) * (s₁ w / s₂ w)) * y (w, i)) =
      star (Φ w (r : E) * x (w, i)) * y (w, i)
    rw [star_mul (Φ w (N : E) * (s₁ w / s₂ w)) (x (w, i)), star_mul (Φ w (r : E)) (x (w, i)), hr_star_c]
    calc star (x (w, i)) * star (Φ w (N : E) * (s₁ w / s₂ w)) * (Φ w (N : E) * (s₁ w / s₂ w) * y (w, i))
        = star (x (w, i)) * ((Φ w (N : E) * (s₁ w / s₂ w)) * star (Φ w (N : E) * (s₁ w / s₂ w))) * y (w, i) := by ring
      _ = star (x (w, i)) * Φ w (r : E) * y (w, i) := by rw [hlam]
  refine ⟨𝔨, h𝔨_ne, r, φ, hφ_lin, g, hg_lin, L_φ, hr_star, hr_pos, hr_span, hφ_exp, hfock,
    hφg, hgφ, fun p hp ↦ ?_⟩
  obtain ⟨𝔮, α, hcop, hα_ne, h𝔨𝔮⟩ := exists_coprime_complement_ideal 𝔨 h𝔨_ne hp
  have hα_in_𝔨 : α ∈ 𝔨 := by
    have hdvd : 𝔨 ∣ Ideal.span {α} := ⟨𝔮, h𝔨𝔮.symm⟩
    exact (Ideal.dvd_iff_le.1 hdvd) (Ideal.subset_span rfl)
  obtain ⟨ψ, hψ_lin, hψ_exp⟩ := mkHom₂₁ ((α : E) / (N : E)) (h_div_mem α hα_in_𝔨)
  have h𝔮_ne : 𝔮 ≠ ⊥ := fun h0 ↦
    (Ideal.span_singleton_eq_bot.not.2 hα_ne) (by rw [← h𝔨𝔮, h0, Ideal.mul_bot])
  have hαE_ne : (α : E) ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 E) E)).2 hα_ne
  have hδ'_mem : algebraMap E (𝔸f E) ((𝔮.absNorm : E) * (N : E) / (α : E)) * W₁.α.val * W₂.α.inv ∈ Ô E := by
    rw [mem_Ô]
    intro w
    have hprod : (algebraMap E (𝔸f E) ((𝔮.absNorm : E) * (N : E) / (α : E)) * W₁.α.val * W₂.α.inv) *
        algebraMap E (𝔸f E) (α : E) =
        algebraMap E (𝔸f E) (𝔮.absNorm : E) * ((N : 𝔸f E) * W₁.α.val * W₂.α.inv) := by
      have h1 : algebraMap E (𝔸f E) ((𝔮.absNorm : E) * (N : E) / (α : E)) * algebraMap E (𝔸f E) (α : E) =
          algebraMap E (𝔸f E) (𝔮.absNorm : E) * (N : 𝔸f E) := by
        rw [← map_mul, div_mul_cancel₀ _ hαE_ne, map_mul, map_natCast (algebraMap E (𝔸f E)) N]
      calc (algebraMap E (𝔸f E) ((𝔮.absNorm : E) * (N : E) / (α : E)) * W₁.α.val * W₂.α.inv) *
              algebraMap E (𝔸f E) (α : E)
          = (algebraMap E (𝔸f E) ((𝔮.absNorm : E) * (N : E) / (α : E)) * algebraMap E (𝔸f E) (α : E)) *
              W₁.α.val * W₂.α.inv := by ring
        _ = (algebraMap E (𝔸f E) (𝔮.absNorm : E) * (N : 𝔸f E)) * W₁.α.val * W₂.α.inv := by rw [h1]
        _ = _ := by ring
    have hv_prod : v ((algebraMap E (𝔸f E) ((𝔮.absNorm : E) * (N : E) / (α : E)) * W₁.α.val * W₂.α.inv) w) *
        v ((algebraMap E (𝔸f E) (α : E)) w) =
        v ((algebraMap E (𝔸f E) (𝔮.absNorm : E)) w) * v (((N : 𝔸f E) * W₁.α.val * W₂.α.inv) w) := by
      have h := congrArg (fun x : 𝔸f E ↦ v (x w)) hprod
      have hmul₁ : (((algebraMap E (𝔸f E) ((𝔮.absNorm : E) * (N : E) / (α : E)) * W₁.α.val * W₂.α.inv) *
          algebraMap E (𝔸f E) (α : E)) w) =
          (algebraMap E (𝔸f E) ((𝔮.absNorm : E) * (N : E) / (α : E)) * W₁.α.val * W₂.α.inv) w *
          (algebraMap E (𝔸f E) (α : E)) w := rfl
      have hmul₂ : ((algebraMap E (𝔸f E) (𝔮.absNorm : E) * ((N : 𝔸f E) * W₁.α.val * W₂.α.inv)) w) =
          (algebraMap E (𝔸f E) (𝔮.absNorm : E)) w * ((N : 𝔸f E) * W₁.α.val * W₂.α.inv) w := rfl
      rw [hmul₁, hmul₂, map_mul, map_mul] at h
      exact h
    rw [ht_v w] at hv_prod
    have hv_α : v ((algebraMap E (𝔸f E) (α : E)) w) = .exp (-multiplicity w.asIdeal (Ideal.span {α})) := by
      change v (algebraMap E (LocField w) (α : E)) = _
      rw [v_algebraMap_eq_intValuation, w.intValuation_eq_exp_neg_multiplicity hα_ne]
    have hN𝔮_ne : (𝔮.absNorm : 𝓞 E) ≠ 0 :=
      Nat.cast_ne_zero.2 (mt Ideal.absNorm_eq_zero_iff.1 h𝔮_ne)
    have hv_N𝔮 : v ((algebraMap E (𝔸f E) (𝔮.absNorm : E)) w) =
        .exp (-multiplicity w.asIdeal (Ideal.span {(𝔮.absNorm : 𝓞 E)})) := by
      change v (algebraMap E (LocField w) ((𝔮.absNorm : 𝓞 E) : E)) = _
      rw [v_algebraMap_eq_intValuation, w.intValuation_eq_exp_neg_multiplicity hN𝔮_ne]
    have hmult_α : multiplicity w.asIdeal (Ideal.span {α}) =
        multiplicity w.asIdeal 𝔨 + multiplicity w.asIdeal 𝔮 := by
      rw [← h𝔨𝔮, multiplicity_mul w.prime (FiniteMultiplicity.of_prime_left w.prime (mul_ne_zero h𝔨_ne h𝔮_ne))]
    have hmult_le : multiplicity w.asIdeal 𝔮 ≤ multiplicity w.asIdeal (Ideal.span {(𝔮.absNorm : 𝓞 E)}) := by
      have hfin₁ := FiniteMultiplicity.of_prime_left w.prime h𝔮_ne
      have hfin₂ := FiniteMultiplicity.of_prime_left w.prime (Ideal.span_singleton_eq_bot.not.2 hN𝔮_ne)
      exact hfin₂.pow_dvd_iff_le_multiplicity.1
        ((hfin₁.pow_dvd_iff_le_multiplicity.2 le_rfl).trans
          (Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 (Ideal.absNorm_mem 𝔮))))
    rw [hv_α, hv_N𝔮, ← WithZero.exp_add] at hv_prod
    refine le_one_of_mul_exp_le (m := -(multiplicity w.asIdeal (Ideal.span {α}) : ℤ)) ?_
    rw [hv_prod]
    change WithZero.coe (Multiplicative.ofAdd _) ≤ WithZero.coe (Multiplicative.ofAdd _)
    rw [WithZero.coe_le_coe]
    change -(multiplicity w.asIdeal (Ideal.span {(𝔮.absNorm : 𝓞 E)}) : ℤ) + -(multiplicity w.asIdeal 𝔨 : ℤ) ≤
      -(multiplicity w.asIdeal (Ideal.span {α}) : ℤ)
    rw [hmult_α]
    omega
  obtain ⟨ψ', hψ'_lin, hψ'_exp⟩ := mkHom₁₂ ((𝔮.absNorm : E) * (N : E) / (α : E)) hδ'_mem
  have hφψ : φ ≫ ψ = α • 𝟙 X₁ := hsep₁.hom_ext fun z ↦ by
    rw [← Category.assoc, hφ_exp, hψ_exp, ModuleObj.comp_smul, Category.comp_id, ← hcm₁ α z]
    congr 1
    ext ⟨w, i⟩
    change (Φ w ((α : E) / (N : E)) * (s₂ w / s₁ w)) * ((Φ w (N : E) * (s₁ w / s₂ w)) * z (w, i)) =
      Φ w (α : E) * z (w, i)
    rw [map_div₀, map_natCast]
    have hN_c : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN_pos.ne'
    field_simp [hs₁_ne w, hs₂_ne w, hN_c]
  have hψψ' : ψ ≫ ψ' = (𝔮.absNorm : 𝓞 E) • 𝟙 X₂ := hsep₂.hom_ext fun z ↦ by
    rw [← Category.assoc, hψ_exp, hψ'_exp, ModuleObj.comp_smul, Category.comp_id, ← hcm₂]
    congr 1
    ext ⟨w, i⟩
    change (Φ w ((𝔮.absNorm : E) * (N : E) / (α : E)) * (s₁ w / s₂ w)) *
        ((Φ w ((α : E) / (N : E)) * (s₂ w / s₁ w)) * z (w, i)) =
      Φ w ((𝔮.absNorm : 𝓞 E) : E) * z (w, i)
    rw [map_div₀, map_div₀, map_mul, map_natCast, map_natCast,
      show ((𝔮.absNorm : 𝓞 E) : E) = (𝔮.absNorm : E) from map_natCast _ _, map_natCast]
    have hN_c : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN_pos.ne'
    have hα_c : Φ w (α : E) ≠ 0 := (map_ne_zero (Φ w)).2 hαE_ne
    field_simp [hs₁_ne w, hs₂_ne w, hN_c, hα_c]
  exact ⟨𝔮, α, ψ, hψ_lin, ψ', hψ'_lin, hcop, hα_ne, h𝔨𝔮, hφψ, hψψ'⟩

end ComplexCMIsogeny

/-! ## §4. Number-Field Descent & Exact Eigenline Tangent Ideal (ZERO Néron Mapping Property) -/

section NumberFieldDescent

open scoped Classical MonoidalCategory
open IsDedekindDomain

lemma spMap_comp_eq' {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    {f : A →+* B} {g : B →+* C} {h : A →+* C} (eq : g.comp f = h) :
    New.specMap g ≫ New.specMap f = New.specMap h := by
  rw [← eq, ← Spec.map_comp, ← CommRingCat.ofHom_comp]

private theorem map_coefficients_hom {D T C O : Type} [CommRing D] [CommRing T] [CommRing C] [Ring O]
    {a : D →+* C} {b : T →+* C}
    {A : Over (Spec (.of D))} [IsAbelianScheme A] [ModuleObj O A]
    {B : Over (Spec (.of T))} [IsAbelianScheme B] [ModuleObj O B]
    {X Y : Over (Spec (.of C))} [AddObj X] [ModuleObj O X] [AddObj Y] [ModuleObj O Y]
    {p : (Over.map (New.specMap a)).obj X ⟶ A} {q : (Over.map (New.specMap b)).obj Y ⟶ B}
    (hp : IsGroupBaseChange (R := O) _ p) (f : X ⟶ Y) [IsLinear (R := O) f] :
    ∃ s : Finset C, ∀ (R : Type) [CommRing R] (i : R →+* C) (α : D →+* R) (β : T →+* R),
      Function.Injective i → i.comp α = a → i.comp β = b → (∀ x ∈ s, x ∈ i.range) →
      let H := (Over.pullback (New.specMap α)).obj A
      let J := (Over.pullback (New.specMap β)).obj B
      ∀ (u : (Over.map (New.specMap i)).obj X ⟶ H) (v : (Over.map (New.specMap i)).obj Y ⟶ J),
        IsGroupBaseChange (R := O) _ u → IsGroupBaseChange (R := O) _ v →
        u.left ≫ pullback.fst A.hom (New.specMap α) = p.left →
        v.left ≫ pullback.fst B.hom (New.specMap β) = q.left →
        ∃ g : H ⟶ J, IsLinear (R := O) g ∧ u ≫ g = (Over.map (New.specMap i)).map f ≫ v := by
  obtain ⟨s, hs⟩ := New.ModelDescent.comparison_map A B X p.left (f.left ≫ q.left) hp.isPullback
    (by rw [Category.assoc, q.w]; exact Over.w_assoc f _)
  refine ⟨s, fun R _ i α β inj ha hb hmem u v hu hv up vp ↦ ?_⟩
  obtain ⟨g, eqn⟩ := hs R i α β inj ha hb hmem _ _ _ _ u.left (f.left ≫ v.left)
    (.of_hasPullback _ _) (.of_hasPullback _ _) up (by rw [Category.assoc, vp]) u.w
    (by rw [Category.assoc, v.w]; exact Over.w_assoc f _)
  have : IsSchemeTheoreticallyDominant (New.specMap i) :=
    New.ModelDescent.isSchemeTheoreticallyDominant_specMap _ inj
  have eqw : u ≫ g = (Over.map (New.specMap i)).map f ≫ v := Over.OverMorphism.ext eqn
  exact ⟨g, New.ModelDescent.isLinear_of_fibre_map hu hv f g eqw, eqw⟩

private theorem composite_smul_of_dominant {S T : Scheme.{0}} {b : T ⟶ S}
    [IsSchemeTheoreticallyDominant b] [QuasiCompact b]
    {O : Type} [Ring O] {A B : Over S} [IsAbelianScheme A] [ModuleObj O A] [IsAbelianScheme B] [ModuleObj O B]
    {X Y : Over T} [AddObj X] [ModuleObj O X] [AddObj Y] [ModuleObj O Y]
    {u : (Over.map b).obj X ⟶ A} {v : (Over.map b).obj Y ⟶ B}
    (hu : IsGroupBaseChange (R := O) b u) {f : X ⟶ Y} {g : Y ⟶ X} {a : A ⟶ B} {d : B ⟶ A}
    (ef : u ≫ a = (Over.map b).map f ≫ v) (eg : v ≫ d = (Over.map b).map g ≫ u)
    {c : O} (eqn : f ≫ g = c • 𝟙 X) : a ≫ d = c • 𝟙 A := by
  have : IsSchemeTheoreticallyDominant u.left := .of_isPullback hu.isPullback.flip
  have eq : u ≫ a ≫ d = u ≫ (c • 𝟙 A) := by
    rw [← Category.assoc, ef, Category.assoc, eg, ← Category.assoc, ← Functor.map_comp, eqn]
    have hsm : (Over.map b).map (c • 𝟙 X) ≫ u = c • u := by
      have h1 := map_smul hu.pointEquiv c (𝟙 X)
      change (Over.map b).map (c • 𝟙 X) ≫ u = c • ((Over.map b).map (𝟙 X) ≫ u) at h1
      rw [CategoryTheory.Functor.map_id, Category.id_comp] at h1
      exact h1
    rw [hsm, ModuleObj.comp_smul, Category.comp_id]
  exact Over.OverMorphism.ext (New.ModelDescent.hom_ext_of_dominant A.hom
    ((a ≫ d).w.trans (c • 𝟙 A).w.symm) u.left (congrArg CommaMorphism.left eq))

private theorem pullback_hom_pair {S T : Scheme.{0}} {b : S ⟶ T} {O : Type} [Ring O]
    {H A : Over T} [AddObj H] [ModuleObj O H] [AddObj A] [ModuleObj O A]
    {G Y : Over S} [AddObj G] [ModuleObj O G] [AddObj Y] [ModuleObj O Y]
    {u : (Over.map b).obj G ⟶ H} {v : (Over.map b).obj Y ⟶ A}
    (hu : IsGroupBaseChange (R := O) b u) (hv : IsGroupBaseChange (R := O) b v)
    (a : H ⟶ A) (d : A ⟶ H) [IsLinear (R := O) a] [IsLinear (R := O) d]
    {c₁ c₂ : O} (ad : a ≫ d = c₁ • 𝟙 H) (da : d ≫ a = c₂ • 𝟙 A) :
    ∃ (q : G ⟶ Y) (r : Y ⟶ G), IsLinear (R := O) q ∧ IsLinear (R := O) r ∧
      q ≫ r = c₁ • 𝟙 G ∧ r ≫ q = c₂ • 𝟙 Y ∧ u ≫ a = (Over.map b).map q ≫ v ∧
      v ≫ d = (Over.map b).map r ≫ u := by
  obtain ⟨q, hq, lq, _⟩ := hu.exists_hom_baseChange hv (𝟙 _) a
  obtain ⟨r, hr, lr, _⟩ := hv.exists_hom_baseChange hu (𝟙 _) d
  have idH : hu.pointEquiv (𝟙 G) = u := by change (Over.map b).map (𝟙 G) ≫ u = u; simp
  have idA : hv.pointEquiv (𝟙 Y) = v := by change (Over.map b).map (𝟙 Y) ≫ v = v; simp
  have eqQ : hv.pointEquiv q = u ≫ a := by simpa only [Category.id_comp, NatTrans.id_app, idH] using hq (𝟙 G)
  have eqR : hu.pointEquiv r = v ≫ d := by simpa only [Category.id_comp, NatTrans.id_app, idA] using hr (𝟙 Y)
  have qr : q ≫ r = c₁ • 𝟙 G := by
    apply hu.pointEquiv.injective
    rw [hr, NatTrans.id_app, Category.id_comp, eqQ, Category.assoc, ad, map_smul, idH,
      ModuleObj.comp_smul, Category.comp_id]
  have rq : r ≫ q = c₂ • 𝟙 Y := by
    apply hv.pointEquiv.injective
    rw [hq, NatTrans.id_app, Category.id_comp, eqR, Category.assoc, da, map_smul, idA,
      ModuleObj.comp_smul, Category.comp_id]
  exact ⟨q, r, lq, lr, qr, rq, eqQ.symm, eqR.symm⟩

theorem pullback_single_hom {S T : Scheme.{0}} {b : S ⟶ T} {O : Type} [Ring O]
    {H A : Over T} [AddObj H] [ModuleObj O H] [AddObj A] [ModuleObj O A]
    {G Y : Over S} [AddObj G] [ModuleObj O G] [AddObj Y] [ModuleObj O Y]
    {u : (Over.map b).obj G ⟶ H} {v : (Over.map b).obj Y ⟶ A}
    (hu : IsGroupBaseChange (R := O) b u) (hv : IsGroupBaseChange (R := O) b v)
    (a : H ⟶ A) [IsLinear (R := O) a] :
    ∃ q : G ⟶ Y, IsLinear (R := O) q ∧ u ≫ a = (Over.map b).map q ≫ v := by
  obtain ⟨q, hq, lq, _⟩ := hu.exists_hom_baseChange hv (𝟙 _) a
  have idH : hu.pointEquiv (𝟙 G) = u := by change (Over.map b).map (𝟙 G) ≫ u = u; simp
  have eqQ : hv.pointEquiv q = u ≫ a := by simpa only [Category.id_comp, NatTrans.id_app, idH] using hq (𝟙 G)
  exact ⟨q, lq, eqQ.symm⟩

/-- Embed any finite `F₀ : IntermediateField ℚ ℂ` into a finite **normal** `F : IntermediateField ℚ ℂ`. -/
theorem exists_normal_sup (F₀ : IntermediateField ℚ ℂ) [NumberField F₀] :
    ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F) (_ : Normal ℚ F), F₀ ≤ F := by
  let j : F₀ →ₐ[ℚ] New.Ω := IsAlgClosed.lift
  let : Algebra F₀ New.Ω := j.toAlgebra
  have : IsScalarTower ℚ F₀ New.Ω := IsScalarTower.of_algebraMap_eq fun r ↦ (j.commutes r).symm
  let ι : New.Ω →ₐ[F₀] ℂ := IsAlgClosed.lift
  let T₀ : IntermediateField ℚ New.Ω := IntermediateField.normalClosure ℚ j.fieldRange New.Ω
  have : FiniteDimensional ℚ j.fieldRange :=
    (AlgEquiv.ofInjectiveField j).toLinearEquiv.finiteDimensional
  have : FiniteDimensional ℚ T₀ := normalClosure.is_finiteDimensional ℚ j.fieldRange New.Ω
  have : Normal ℚ T₀ := normalClosure.normal ℚ j.fieldRange New.Ω
  let f : T₀ →ₐ[ℚ] ℂ := (ι.restrictScalars ℚ).comp T₀.val
  let F : IntermediateField ℚ ℂ := f.fieldRange
  have : FiniteDimensional ℚ F := (AlgEquiv.ofInjectiveField f).toLinearEquiv.finiteDimensional
  have : NumberField F := ⟨⟩
  have hnorm : Normal ℚ F := Normal.of_algEquiv (AlgEquiv.ofInjectiveField f)
  have hle : F₀ ≤ F := fun x hx ↦
    ⟨⟨j ⟨x, hx⟩, IntermediateField.le_normalClosure j.fieldRange ⟨⟨x, hx⟩, rfl⟩⟩,
      by change ι (j ⟨x, hx⟩) = x; exact ι.commutes ⟨x, hx⟩⟩
  exact ⟨F, inferInstance, hnorm, hle⟩

private theorem section_on_fixed_source' {T F K : Scheme.{0}}
    (t : T ⟶ F) (k : F ⟶ K) (α : T ⟶ K) (tk : t ≫ k = α)
    (B : Over K) (y : Over.mk k ⟶ B) :
    ∃ z : 𝟙_ (Over T) ⟶ (Over.pullback α).obj B, z.left ≫ pullback.fst B.hom α = t ≫ y.left := by
  let f : T ⟶ pullback B.hom α :=
    pullback.lift (t ≫ y.left) (𝟙 T) (by rw [Category.assoc, y.w, Category.id_comp]; exact tk)
  exact ⟨Over.homMk f (pullback.lift_snd ..), pullback.lift_fst ..⟩

private theorem section_kernel_test' {S T : Scheme.{0}} {b : S ⟶ T} {O : Type} [Ring O]
    {H A : Over T} [AddObj H] [ModuleObj O H] [AddObj A] [ModuleObj O A]
    {G Y : Over S} [AddObj G] [ModuleObj O G] [AddObj Y] [ModuleObj O Y]
    {u : (Over.map b).obj G ⟶ H} {v : (Over.map b).obj Y ⟶ A}
    (hv : IsGroupBaseChange (R := O) b v)
    {a : H ⟶ A} {q : G ⟶ Y} (comm : u ≫ a = (Over.map b).map q ≫ v)
    (x : 𝟙_ (Over S) ⟶ G) (z : 𝟙_ (Over T) ⟶ H) (xz : x.left ≫ u.left = b ≫ z.left) :
    x ≫ q = 0 ↔ b ≫ (z ≫ a).left = b ≫ (0 : 𝟙_ (Over T) ⟶ A).left := by
  have eqn : (x ≫ q).left ≫ v.left = b ≫ (z ≫ a).left := by
    change (x.left ≫ q.left) ≫ v.left = b ≫ z.left ≫ a.left
    have e : u.left ≫ a.left = q.left ≫ v.left := congrArg CommaMorphism.left comm
    rw [Category.assoc, ← e, ← Category.assoc, xz, Category.assoc]
  have zero : (0 : 𝟙_ (Over S) ⟶ Y).left ≫ v.left = b ≫ (0 : 𝟙_ (Over T) ⟶ A).left := by
    simpa only [map_zero] using hv.pullSection_comp (0 : 𝟙_ (Over T) ⟶ A)
  rw [← eqn, ← zero]
  exact ⟨fun h ↦ h ▸ rfl, fun h ↦ hv.pointEquiv.injective (Over.OverMorphism.ext h)⟩

/-- **Number-field descent of a complex `O`-linear isogeny between two number-field abelian varieties
preserving the complex kernel (up to a complex `O`-linear automorphism of the target):**
given `A₀, B₀ / Spec K₀` and complex `O`-linear isogenies `φ_ℂ : (A₀)_ℂ ⟶ (B₀)_ℂ`, `g_ℂ : (B₀)_ℂ ⟶ (A₀)_ℂ`
with `φ_ℂ ≫ g_ℂ = m • 𝟙` and `g_ℂ ≫ φ_ℂ = m • 𝟙` (`0 < m`), constructs a finite **normal** extension
`F ≥ K₀`, `O`-linear `φ_F : (A₀)_F ⟶ (B₀)_F` and `g_F : (B₀)_F ⟶ (A₀)_F`, and an `O`-linear
automorphism `e : (B₀)_ℂ ≅ (B₀)_ℂ` such that the complex pullback `φ_F_ℂ` equals `φ_ℂ ≫ e.hom`! -/
theorem exists_normal_field_isogeny_same_kernel
    {K₀ : IntermediateField ℚ ℂ} [NumberField K₀]
    {O : Type} [CommRing O]
    (A₀ B₀ : Over (Spec (.of K₀))) [IsAbelianScheme A₀] [IsAbelianScheme B₀]
    [ModuleObj O A₀] [ModuleObj O B₀]
    {n : ℕ} (hsmA : SmoothOfRelativeDimension n A₀.hom)
    (φ_ℂ : (Over.pullback (New.specMap K₀.val.toRingHom)).obj A₀ ⟶
      (Over.pullback (New.specMap K₀.val.toRingHom)).obj B₀) [IsLinear (R := O) φ_ℂ]
    (g_ℂ : (Over.pullback (New.specMap K₀.val.toRingHom)).obj B₀ ⟶
      (Over.pullback (New.specMap K₀.val.toRingHom)).obj A₀) [IsLinear (R := O) g_ℂ]
    {m : ℕ} (hm : 0 < m)
    (hfg : φ_ℂ ≫ g_ℂ = m • 𝟙 _) (hgf : g_ℂ ≫ φ_ℂ = m • 𝟙 _) :
    ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F) (_ : Normal ℚ F) (hKF : K₀ ≤ F),
      let inc := (IntermediateField.inclusion hKF).toRingHom
      let A_F := (Over.pullback (New.specMap inc)).obj A₀
      let B_F := (Over.pullback (New.specMap inc)).obj B₀
      ∃ (φ_F : A_F ⟶ B_F) (_ : IsLinear (R := O) φ_F)
        (g_F : B_F ⟶ A_F) (_ : IsLinear (R := O) g_F)
        (e : (Over.pullback (New.specMap K₀.val.toRingHom)).obj B₀ ≅
          (Over.pullback (New.specMap K₀.val.toRingHom)).obj B₀)
        (_ : IsLinear (R := O) e.hom)
        (u_A : (Over.map (New.specMap F.val.toRingHom)).obj
          ((Over.pullback (New.specMap K₀.val.toRingHom)).obj A₀) ⟶ A_F)
        (u_B : (Over.map (New.specMap F.val.toRingHom)).obj
          ((Over.pullback (New.specMap K₀.val.toRingHom)).obj B₀) ⟶ B_F),
        IsGroupBaseChange (R := O) (New.specMap F.val.toRingHom) u_A ∧
        IsGroupBaseChange (R := O) (New.specMap F.val.toRingHom) u_B ∧
        u_A.left ≫ pullback.fst A₀.hom (New.specMap inc) = pullback.fst A₀.hom (New.specMap K₀.val.toRingHom) ∧
        u_B.left ≫ pullback.fst B₀.hom (New.specMap inc) = pullback.fst B₀.hom (New.specMap K₀.val.toRingHom) ∧
        φ_F ≫ g_F = m • 𝟙 A_F ∧
        g_F ≫ φ_F = m • 𝟙 B_F ∧
        u_A ≫ φ_F = (Over.map (New.specMap F.val.toRingHom)).map (φ_ℂ ≫ e.hom) ≫ u_B := by
  -- Step 1: Adjoin all `m`-division points of `A₀` into a number field `T ≥ K₀`.
  obtain ⟨T, hKT, _, finite, pts⟩ := Variety.exists_field_for_division_points A₀ hsmA m hm
  let _ : NumberField T := ⟨⟩
  let k_inc := (IntermediateField.inclusion hKT).toRingHom
  let ι := New.specMap K₀.val.toRingHom
  let G_A := (Over.pullback ι).obj A₀
  let G_B := (Over.pullback ι).obj B₀
  let hA := isGroupBaseChange_counit (O := O) (A := A₀) ι
  let hB := isGroupBaseChange_counit (O := O) (A := B₀) ι
  let J := {x : Over.mk ι ⟶ A₀ // m • x = 0}
  let _ : Fintype J := @Fintype.ofFinite J finite
  choose rep _ hrep using fun x : J ↦ pts x.1 x.2
  -- Step 2: Spread `(φ_ℂ, g_ℂ)` over a finitely generated `T`-subalgebra `R ⊆ ℂ`!
  obtain ⟨s₁, hs₁⟩ := map_coefficients_hom (A := A₀) (B := B₀)
    (q := (Over.mapPullbackAdj ι).counit.app B₀) hA φ_ℂ
  obtain ⟨s₂, hs₂⟩ := map_coefficients_hom (A := B₀) (B := A₀)
    (q := (Over.mapPullbackAdj ι).counit.app A₀) hB g_ℂ
  let R := Algebra.adjoin T ((s₁ ∪ s₂ : Finset ℂ) : Set ℂ)
  have hR_fg : R.FG := Subalgebra.fg_adjoin_finset _
  let i : R →+* ℂ := R.val.toRingHom
  let t : T →+* R := algebraMap T R
  let α : K₀ →+* R := t.comp k_inc
  have hiα : i.comp α = K₀.val.toRingHom := rfl
  let H_A := (Over.pullback (New.specMap α)).obj A₀
  let H_B := (Over.pullback (New.specMap α)).obj B₀
  obtain ⟨u, hu, ut⟩ := New.ModelDescent.factor_linear_base_change (New.specMap i) (New.specMap α)
    (spMap_comp_eq' hiα) hA
  obtain ⟨v, hv, vt⟩ := New.ModelDescent.factor_linear_base_change (New.specMap i) (New.specMap α)
    (spMap_comp_eq' hiα) hB
  have hmem {z : ℂ} (hz : z ∈ s₁ ∪ s₂) : z ∈ i.range :=
    ⟨⟨z, Algebra.subset_adjoin hz⟩, rfl⟩
  obtain ⟨a_R, ha_lin, ha_eq⟩ := hs₁ R i α α Subtype.val_injective hiα hiα
    (fun z hz ↦ hmem (Finset.mem_union_left _ hz)) u v hu hv ut vt
  obtain ⟨d_R, hd_lin, hd_eq⟩ := hs₂ R i α α Subtype.val_injective hiα hiα
    (fun z hz ↦ hmem (Finset.mem_union_right _ hz)) v u hv hu vt ut
  have : IsSchemeTheoreticallyDominant (New.specMap i) :=
    New.ModelDescent.isSchemeTheoreticallyDominant_specMap _ Subtype.val_injective
  have had : a_R ≫ d_R = (m : O) • 𝟙 H_A := composite_smul_of_dominant hu ha_eq hd_eq
    (by rw [Nat.cast_smul_eq_nsmul]; exact hfg)
  have hda : d_R ≫ a_R = (m : O) • 𝟙 H_B := composite_smul_of_dominant hv hd_eq ha_eq
    (by rw [Nat.cast_smul_eq_nsmul]; exact hgf)
  -- Step 3: Specialize `R → F₀ ⊆ ℂ` preserving vanishing of `a_R` on all `m`-torsion points `J`!
  choose z hz using fun l : J ↦ section_on_fixed_source' (New.specMap t) (New.specMap k_inc)
    (New.specMap α) (spMap_comp_eq' rfl) A₀ (rep l)
  have : Algebra.FiniteType T R := (Subalgebra.fg_iff_finiteType _).mp hR_fg
  have : Algebra.FiniteType ℚ R := (inferInstance : Algebra.FiniteType ℚ T).trans this
  have : H_B.left.IsSeparated := by
    rw [H_B.left.isSeparated_iff, ← terminal.comp_from H_B.hom]; infer_instance
  obtain ⟨F₀, _, σ, fixed, checks⟩ := ERH.CMReduction.exists_specialization_preserving_point_equations
    i.toRatAlgHom Subtype.val_injective (fun l ↦ (z l ≫ a_R).left) (fun _ ↦ (0 : 𝟙_ _ ⟶ H_B).left)
  let β := F₀.val.toRingHom.comp σ
  have base : β.comp t = T.val.toRingHom := RingHom.ext fun b ↦ fixed (t b)
    ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) b).algHom T.val)
  have kb : β.comp α = K₀.val.toRingHom := congrArg (fun r : T →+* ℂ ↦ r.comp k_inc) base
  have inclT : T ≤ F₀ := fun x hx ↦ by
    have h : β (t ⟨x, hx⟩) = x := RingHom.congr_fun base ⟨x, hx⟩
    exact h ▸ (σ (t ⟨x, hx⟩)).property
  have hKF₀ : K₀ ≤ F₀ := hKT.trans inclT
  -- Step 4: Pass to a finite normal extension `F ≥ F₀`, pull `(a_R, d_R)` to `(φ_F, g_F)` over `F`!
  obtain ⟨F, _, hNormF, hF₀F⟩ := exists_normal_sup F₀
  have hKF : K₀ ≤ F := hKF₀.trans hF₀F
  let incF : K₀ →+* F := (IntermediateField.inclusion hKF).toRingHom
  let σF : R →+* F := (IntermediateField.inclusion hF₀F).toRingHom.comp σ
  have hσF_α : σF.comp α = incF := RingHom.ext fun x ↦ by
    apply F.val.injective
    exact RingHom.congr_fun kb x
  have hF_σF : F.val.toRingHom.comp σF = β := rfl
  let A_F := (Over.pullback (New.specMap incF)).obj A₀
  let B_F := (Over.pullback (New.specMap incF)).obj B₀
  obtain ⟨p_FA, hp_FA, hp_FA_fst⟩ := New.ModelDescent.factor_linear_base_change (New.specMap σF) (New.specMap α)
    (spMap_comp_eq' hσF_α) (isGroupBaseChange_counit (O := O) (A := A₀) (New.specMap incF))
  obtain ⟨p_FB, hp_FB, hp_FB_fst⟩ := New.ModelDescent.factor_linear_base_change (New.specMap σF) (New.specMap α)
    (spMap_comp_eq' hσF_α) (isGroupBaseChange_counit (O := O) (A := B₀) (New.specMap incF))
  obtain ⟨φ_F, g_F, hφ_F_lin, hg_F_lin, hφg_F, hgφ_F, hφ_F_eq, hg_F_eq⟩ :=
    pullback_hom_pair hp_FA hp_FB a_R d_R had hda
  -- Step 5: Pull `(φ_F, g_F)` to `ℂ` along `F.val` and match its complex kernel with `φ_ℂ`!
  obtain ⟨u_A, hu_A, hu_A_fst⟩ := New.ModelDescent.factor_linear_base_change (New.specMap F.val.toRingHom)
    (New.specMap incF) (spMap_comp_eq' rfl) hA
  obtain ⟨u_B, hu_B, hu_B_fst⟩ := New.ModelDescent.factor_linear_base_change (New.specMap F.val.toRingHom)
    (New.specMap incF) (spMap_comp_eq' rfl) hB
  obtain ⟨q_ℂ, r_ℂ, hq_lin, hr_lin, hqr_ℂ, hrq_ℂ, hq_eq, _⟩ :=
    pullback_hom_pair hu_A hu_B φ_F g_F hφg_F hgφ_F
  obtain ⟨w_A, hw_A, hw_A_fst⟩ := New.ModelDescent.compose_linear_base_changes
    (spMap_comp_eq' (f := σF) (g := F.val.toRingHom) hF_σF) hu_A hp_FA
  obtain ⟨w_B, hw_B, hw_B_fst⟩ := New.ModelDescent.compose_linear_base_changes
    (spMap_comp_eq' (f := σF) (g := F.val.toRingHom) hF_σF) hu_B hp_FB
  have hw_A_eq : w_A.left ≫ pullback.fst A₀.hom (New.specMap α) = pullback.fst A₀.hom ι := by
    rw [hw_A_fst, Category.assoc, hp_FA_fst]
    exact hu_A_fst
  have hcomm_β : w_A ≫ a_R = (Over.map (New.specMap β)).map q_ℂ ≫ w_B := by
    ext1
    change w_A.left ≫ a_R.left = q_ℂ.left ≫ w_B.left
    rw [hw_A_fst, hw_B_fst]
    have h1 : p_FA.left ≫ a_R.left = φ_F.left ≫ p_FB.left := congrArg CommaMorphism.left hφ_F_eq
    have h2 : u_A.left ≫ φ_F.left = q_ℂ.left ≫ u_B.left := congrArg CommaMorphism.left hq_eq
    rw [Category.assoc, h1, ← Category.assoc, h2, Category.assoc]
  obtain ⟨_, _⟩ := Variety.finiteEtale_of_isogeny_pair φ_ℂ g_ℂ hm hfg hgf
  obtain ⟨_, _⟩ := Variety.finiteEtale_of_isogeny_pair q_ℂ r_ℂ hm
    (by rw [← Nat.cast_smul_eq_nsmul O]; exact hqr_ℂ)
    (by rw [← Nat.cast_smul_eq_nsmul O]; exact hrq_ℂ)
  have same (x : ComplexPoint G_A) : x ≫ φ_ℂ = 0 ↔ x ≫ q_ℂ = 0 := by
    by_cases kill : m • x = 0
    · let geo : Over.mk ι ⟶ A₀ := Over.homMk (x.left ≫ pullback.fst A₀.hom ι) (by
        rw [Category.assoc, pullback.condition, ← Category.assoc]
        change (x.left ≫ G_A.hom) ≫ ι = ι
        rw [x.w]; exact Category.id_comp _)
      have hgeo : m • geo = 0 := by
        let j : Over.mk ι ⟶ (Over.map ι).obj (𝟙_ (Over (Spec (.of ℂ)))) := Over.homMk (𝟙 _) (by simp)
        have val : geo = j ≫ hA.pointEquiv x := by ext1; exact (Category.id_comp _).symm
        rw [val, ← comp_nsmul, ← map_nsmul, kill, map_zero, AddMonObj.comp_zero]
      let l : J := ⟨geo, hgeo⟩
      have point {b : R →+* ℂ} (bt : b.comp t = T.val.toRingHom)
          {π : (Over.map (New.specMap b)).obj G_A ⟶ H_A}
          (hπ : π.left ≫ pullback.fst A₀.hom (New.specMap α) = pullback.fst A₀.hom ι) :
          x.left ≫ π.left = New.specMap b ≫ (z l).left := by
        apply pullback.hom_ext
        · rw [Category.assoc, hπ, Category.assoc, hz, ← Category.assoc, spMap_comp_eq' bt]
          exact (hrep l).symm
        · change (x.left ≫ π.left) ≫ H_A.hom = (New.specMap b ≫ (z l).left) ≫ H_A.hom
          rw [Category.assoc, π.w, Category.assoc, (z l).w]
          change x.left ≫ G_A.hom ≫ New.specMap b = New.specMap b ≫ 𝟙 _
          rw [← Category.assoc, x.w, Category.comp_id]; exact Category.id_comp _
      exact (section_kernel_test' hv ha_eq x (z l) (point (b := i) rfl ut)).trans
        ((checks l).symm.trans (section_kernel_test' hw_B hcomm_β x (z l) (point base hw_A_eq)).symm)
    · have ne {Z : Over (Spec (.of ℂ))} [AddObj Z] (j : G_A ⟶ Z) (k : Z ⟶ G_A)
          [IsAdditive k] (jk : j ≫ k = m • 𝟙 G_A) : x ≫ j ≠ 0 := fun h ↦ kill <| by
        rw [← Category.comp_id x, ← comp_nsmul, ← jk, ← Category.assoc, h, AddMonObj.zero_comp]
      exact iff_of_false (ne φ_ℂ g_ℂ hfg) (ne q_ℂ r_ℂ (by rw [← Nat.cast_smul_eq_nsmul O]; exact hqr_ℂ))
  obtain ⟨e, he_lin, hq_comp⟩ := Variety.iso_of_same_complex_kernel (O := O) φ_ℂ q_ℂ same
  refine ⟨F, inferInstance, hNormF, hKF, φ_F, hφ_F_lin, g_F, hg_F_lin, e, he_lin, u_A, u_B,
    hu_A, hu_B, hu_A_fst, hu_B_fst,
    by rw [← Nat.cast_smul_eq_nsmul O]; exact hφg_F,
    by rw [← Nat.cast_smul_eq_nsmul O]; exact hgφ_F, ?_⟩
  rw [hq_comp]
  exact hq_eq

/-- **Number-field descent of complementary `O`-linear isogenies `(ψ_ℂ, ψ'_ℂ)` over `F' ≥ F`:**
given `φ_F : A_F ⟶ B_F` over `F` and complex `O`-linear `ψ_ℂ : (B_F)_ℂ ⟶ (A_F)_ℂ`,
`ψ'_ℂ : (A_F)_ℂ ⟶ (B_F)_ℂ` satisfying `φ_ℂ ≫ ψ_ℂ = c₁ • 𝟙` and `ψ_ℂ ≫ ψ'_ℂ = c₂ • 𝟙`, descends
`(ψ_ℂ, ψ'_ℂ)` to a finite extension `F' ≥ F` preserving BOTH composition identities! -/
theorem exists_field_complementary_isogenies
    {F : IntermediateField ℚ ℂ} [NumberField F]
    {O : Type} [CommRing O]
    (A_F B_F : Over (Spec (.of F))) [IsAbelianScheme A_F] [IsAbelianScheme B_F]
    [ModuleObj O A_F] [ModuleObj O B_F]
    (φ_F : A_F ⟶ B_F) [IsLinear (R := O) φ_F]
    {X_A X_B : Over (Spec (.of ℂ))} [IsAbelianScheme X_A] [IsAbelianScheme X_B]
    [ModuleObj O X_A] [ModuleObj O X_B]
    {u_A : (Over.map (New.specMap F.val.toRingHom)).obj X_A ⟶ A_F}
    {u_B : (Over.map (New.specMap F.val.toRingHom)).obj X_B ⟶ B_F}
    (hu_A : IsGroupBaseChange (R := O) (New.specMap F.val.toRingHom) u_A)
    (hu_B : IsGroupBaseChange (R := O) (New.specMap F.val.toRingHom) u_B)
    (φ_ℂ : X_A ⟶ X_B) [IsLinear (R := O) φ_ℂ]
    (hφ_bc : u_A ≫ φ_F = (Over.map (New.specMap F.val.toRingHom)).map φ_ℂ ≫ u_B)
    (ψ_ℂ : X_B ⟶ X_A) [IsLinear (R := O) ψ_ℂ]
    (ψ'_ℂ : X_A ⟶ X_B) [IsLinear (R := O) ψ'_ℂ]
    {c₁ c₂ : O} (hφψ : φ_ℂ ≫ ψ_ℂ = c₁ • 𝟙 X_A) (hψψ' : ψ_ℂ ≫ ψ'_ℂ = c₂ • 𝟙 X_B) :
    ∃ (F' : IntermediateField ℚ ℂ) (_ : NumberField F') (hFF' : F ≤ F'),
      let inc := (IntermediateField.inclusion hFF').toRingHom
      let A' := (Over.pullback (New.specMap inc)).obj A_F
      let B' := (Over.pullback (New.specMap inc)).obj B_F
      ∃ (φ' : A' ⟶ B') (_ : IsLinear (R := O) φ')
        (ψ' : B' ⟶ A') (_ : IsLinear (R := O) ψ')
        (ψ'' : A' ⟶ B') (_ : IsLinear (R := O) ψ''),
        (isGroupBaseChange_counit (O := O) (A := A_F) (New.specMap inc)).pointEquiv.toFun (𝟙 A') ≫ φ_F =
          (Over.map (New.specMap inc)).map φ' ≫
            (isGroupBaseChange_counit (O := O) (A := B_F) (New.specMap inc)).pointEquiv.toFun (𝟙 B') ∧
        φ' ≫ ψ' = c₁ • 𝟙 A' ∧ ψ' ≫ ψ'' = c₂ • 𝟙 B' := by
  obtain ⟨s₁, hs₁⟩ := map_coefficients_hom (A := B_F) (B := A_F) (q := u_A) hu_B ψ_ℂ
  obtain ⟨s₂, hs₂⟩ := map_coefficients_hom (A := A_F) (B := B_F) (q := u_B) hu_A ψ'_ℂ
  let R := Algebra.adjoin F ((s₁ ∪ s₂ : Finset ℂ) : Set ℂ)
  have hR_fg : R.FG := Subalgebra.fg_adjoin_finset _
  let i : R →+* ℂ := R.val.toRingHom
  let α : F →+* R := algebraMap F R
  have hiα : i.comp α = F.val.toRingHom := rfl
  let H_A := (Over.pullback (New.specMap α)).obj A_F
  let H_B := (Over.pullback (New.specMap α)).obj B_F
  obtain ⟨p_A, hp_A, hp_A_fst⟩ := New.ModelDescent.factor_linear_base_change (New.specMap i) (New.specMap α)
    (spMap_comp_eq' hiα) hu_A
  obtain ⟨p_B, hp_B, hp_B_fst⟩ := New.ModelDescent.factor_linear_base_change (New.specMap i) (New.specMap α)
    (spMap_comp_eq' hiα) hu_B
  have hmem {z : ℂ} (hz : z ∈ s₁ ∪ s₂) : z ∈ i.range := ⟨⟨z, Algebra.subset_adjoin hz⟩, rfl⟩
  obtain ⟨ψ_R, hψ_R_lin, hψ_R_eq⟩ := hs₁ R i α α Subtype.val_injective hiα hiα
    (fun z hz ↦ hmem (Finset.mem_union_left _ hz)) p_B p_A hp_B hp_A hp_B_fst hp_A_fst
  obtain ⟨ψ'_R, hψ'_R_lin, hψ'_R_eq⟩ := hs₂ R i α α Subtype.val_injective hiα hiα
    (fun z hz ↦ hmem (Finset.mem_union_right _ hz)) p_A p_B hp_A hp_B hp_A_fst hp_B_fst
  -- Pull `φ_F` up to `φ_R : H_A ⟶ H_B`!
  let c_A := isGroupBaseChange_counit (O := O) (A := A_F) (New.specMap α)
  let c_B := isGroupBaseChange_counit (O := O) (A := B_F) (New.specMap α)
  obtain ⟨φ_R, hφ_R_lin, hφ_R_eq⟩ := pullback_single_hom c_A c_B φ_F
  have hφ_R_ℂ : p_A ≫ φ_R = (Over.map (New.specMap i)).map φ_ℂ ≫ p_B := by
    apply c_B.pointEquiv.injective
    ext1
    change (p_A.left ≫ φ_R.left) ≫ pullback.fst B_F.hom (New.specMap α) =
      (φ_ℂ.left ≫ p_B.left) ≫ pullback.fst B_F.hom (New.specMap α)
    have h1 : φ_R.left ≫ pullback.fst B_F.hom (New.specMap α) =
        pullback.fst A_F.hom (New.specMap α) ≫ φ_F.left :=
      (congrArg CommaMorphism.left hφ_R_eq).symm
    have h2 : u_A.left ≫ φ_F.left = φ_ℂ.left ≫ u_B.left := congrArg CommaMorphism.left hφ_bc
    rw [Category.assoc, h1, ← Category.assoc, hp_A_fst, h2, Category.assoc, hp_B_fst]
  have : IsSchemeTheoreticallyDominant (New.specMap i) :=
    New.ModelDescent.isSchemeTheoreticallyDominant_specMap _ Subtype.val_injective
  have hφψ_R : φ_R ≫ ψ_R = c₁ • 𝟙 H_A := composite_smul_of_dominant hp_A hφ_R_ℂ hψ_R_eq hφψ
  have hψψ'_R : ψ_R ≫ ψ'_R = c₂ • 𝟙 H_B := composite_smul_of_dominant hp_B hψ_R_eq hψ'_R_eq hψψ'
  -- Specialize `R → F'` fixing `F`!
  have : Algebra.FiniteType F R := (Subalgebra.fg_iff_finiteType _).mp hR_fg
  have : Algebra.FiniteType ℚ R := (inferInstance : Algebra.FiniteType ℚ F).trans this
  obtain ⟨F', _, σ, fixed⟩ := ERH.CMReduction.exists_specialization_fixing_algebraic_values i.toRatAlgHom
  let _ : NumberField F' := ⟨⟩
  have hFF' : F ≤ F' := fun x hx ↦ by
    have h1 : (σ (α ⟨x, hx⟩) : ℂ) = x :=
      fixed (α ⟨x, hx⟩) ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (⟨x, hx⟩ : F)).algHom F.val)
    exact h1 ▸ (σ (α ⟨x, hx⟩)).property
  let inc : F →+* F' := (IntermediateField.inclusion hFF').toRingHom
  have hσα : σ.comp α = inc := RingHom.ext fun x ↦ F'.val.injective
    (fixed (α x) ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).algHom F.val))
  let A' := (Over.pullback (New.specMap inc)).obj A_F
  let B' := (Over.pullback (New.specMap inc)).obj B_F
  obtain ⟨q_A, hq_A, hq_A_fst⟩ := New.ModelDescent.factor_linear_base_change (New.specMap σ) (New.specMap α)
    (spMap_comp_eq' hσα) (isGroupBaseChange_counit (O := O) (A := A_F) (New.specMap inc))
  obtain ⟨q_B, hq_B, hq_B_fst⟩ := New.ModelDescent.factor_linear_base_change (New.specMap σ) (New.specMap α)
    (spMap_comp_eq' hσα) (isGroupBaseChange_counit (O := O) (A := B_F) (New.specMap inc))
  obtain ⟨φ', hφ'_lin, hφ'_eq⟩ := pullback_single_hom hq_A hq_B φ_R
  obtain ⟨ψ', hψ'_lin, hψ'_eq⟩ := pullback_single_hom hq_B hq_A ψ_R
  obtain ⟨ψ'', hψ''_lin, hψ''_eq⟩ := pullback_single_hom hq_A hq_B ψ'_R
  have hφ'_base :
      (isGroupBaseChange_counit (O := O) (A := A_F) (New.specMap inc)).pointEquiv.toFun (𝟙 A') ≫ φ_F =
      (Over.map (New.specMap inc)).map φ' ≫
        (isGroupBaseChange_counit (O := O) (A := B_F) (New.specMap inc)).pointEquiv.toFun (𝟙 B') := by
    ext1
    change (𝟙 _ ≫ pullback.fst A_F.hom (New.specMap inc)) ≫ φ_F.left =
      φ'.left ≫ (𝟙 _ ≫ pullback.fst B_F.hom (New.specMap inc))
    have hA_fst : q_A.left ≫ pullback.fst A_F.hom (New.specMap α) = pullback.fst A_F.hom (New.specMap inc) := hq_A_fst
    have hB_fst : q_B.left ≫ pullback.fst B_F.hom (New.specMap α) = pullback.fst B_F.hom (New.specMap inc) := hq_B_fst
    rw [Category.id_comp, Category.id_comp, ← hA_fst, ← hB_fst]
    have h1 : pullback.fst A_F.hom (New.specMap α) ≫ φ_F.left =
        φ_R.left ≫ pullback.fst B_F.hom (New.specMap α) := congrArg CommaMorphism.left hφ_R_eq
    have h2 : q_A.left ≫ φ_R.left = φ'.left ≫ q_B.left := congrArg CommaMorphism.left hφ'_eq
    rw [Category.assoc, h1, ← Category.assoc, h2, Category.assoc]
  have hφψ' : φ' ≫ ψ' = c₁ • 𝟙 A' := by
    apply hq_A.pointEquiv.injective
    have h1 : hq_A.pointEquiv (φ' ≫ ψ') = q_A ≫ (φ_R ≫ ψ_R) := by
      ext1
      change (φ'.left ≫ ψ'.left) ≫ q_A.left = q_A.left ≫ (φ_R.left ≫ ψ_R.left)
      have e1 : q_A.left ≫ φ_R.left = φ'.left ≫ q_B.left := congrArg CommaMorphism.left hφ'_eq
      have e2 : q_B.left ≫ ψ_R.left = ψ'.left ≫ q_A.left := congrArg CommaMorphism.left hψ'_eq
      rw [Category.assoc, ← e2, ← Category.assoc, ← e1, Category.assoc]
    rw [h1, hφψ_R, map_smul, ModuleObj.comp_smul, Category.comp_id]
    change c₁ • q_A = c₁ • ((Over.map (New.specMap σ)).map (𝟙 A') ≫ q_A)
    simp
  have hψψ'' : ψ' ≫ ψ'' = c₂ • 𝟙 B' := by
    apply hq_B.pointEquiv.injective
    have h1 : hq_B.pointEquiv (ψ' ≫ ψ'') = q_B ≫ (ψ_R ≫ ψ'_R) := by
      ext1
      change (ψ'.left ≫ ψ''.left) ≫ q_B.left = q_B.left ≫ (ψ_R.left ≫ ψ'_R.left)
      have e1 : q_B.left ≫ ψ_R.left = ψ'.left ≫ q_A.left := congrArg CommaMorphism.left hψ'_eq
      have e2 : q_A.left ≫ ψ'_R.left = ψ''.left ≫ q_B.left := congrArg CommaMorphism.left hψ''_eq
      rw [Category.assoc, ← e2, ← Category.assoc, ← e1, Category.assoc]
    rw [h1, hψψ'_R, map_smul, ModuleObj.comp_smul, Category.comp_id]
    change c₂ • q_B = c₂ • ((Over.map (New.specMap σ)).map (𝟙 B') ≫ q_B)
    simp
  exact ⟨F', inferInstance, hFF', φ', hφ'_lin, ψ', hψ'_lin, ψ'', hψ''_lin, hφ'_base, hφψ', hψψ''⟩

/-- **Exact eigenline tangent ideal for a generic-fibre `𝓞 E`-linear isogeny `φ_F : A_F ⟶ B_F`
(ZERO Néron mapping property!):**
combines §1 `map_genHomTangentMap_lieLattice_le`, §2 `exact_integral_eigenline_lieLattice_baseChange`,
and prime-by-prime complementary generic-fibre isogenies over finite extensions `F' ≥ F` to prove
`c_φ ∈ 𝓞 F` and `Ideal.span {cO} = Ideal.map (ringOfIntegersMap emb_i) 𝔨`! -/
theorem span_genHomTangent_eq_map_kernelIdeal
    {E : Type} [Field E] [NumberField E]
    {F : IntermediateField ℚ ℂ} [NumberField F]
    {A B : Over (Spec (of (𝓞 F)))} [IsAbelianScheme A] [IsAbelianScheme B]
    [ModuleObj (𝓞 E) A] [ModuleObj (𝓞 E) B]
    {d : ℕ} (hsmA : SmoothOfRelativeDimension d A.hom) (hsmB : SmoothOfRelativeDimension d B.hom)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {VA : A.left.Opens} {zA : ι → Γ(A.left, VA)} {mA : 𝓞 E → Matrix ι ι (of F)}
    {VB : B.left.Opens} {zB : ι → Γ(B.left, VB)} {mB : 𝓞 E → Matrix ι ι (of F)}
    (hzA : IsLieChart A (genericBase F) VA zA mA)
    (hzB : IsLieChart B (genericBase F) VB zB mB)
    (i₂ i₁ : ι) (emb_i : E →+* F)
    (hmA_diag : ∀ a : 𝓞 E, ∃ χA : ι → F, mA a = Matrix.diagonal χA ∧ χA i₂ = emb_i (a : E))
    (hmB_diag : ∀ a : 𝓞 E, ∃ χB : ι → F, mB a = Matrix.diagonal χB ∧ χB i₁ = emb_i (a : E))
    (hsepA : ∀ j : ι, j ≠ i₂ → ∃ a : 𝓞 E, mA a j j ≠ emb_i (a : E))
    (hsepB : ∀ j : ι, j ≠ i₁ → ∃ a : 𝓞 E, mB a j j ≠ emb_i (a : E))
    (heigA : ∀ c : F, Pi.single i₂ c ∈ lieLattice A zA ↔ c ∈ Set.range (algebraMap (𝓞 F) F))
    (heigB : ∀ c : F, Pi.single i₁ c ∈ lieLattice B zB ↔ c ∈ Set.range (algebraMap (𝓞 F) F))
    (φ_F : (Over.pullback (genericBase F)).obj A ⟶ (Over.pullback (genericBase F)).obj B)
    [IsLinear (R := 𝓞 E) φ_F]
    (c_φ : F) (hc_φ_ne : c_φ ≠ 0)
    (hφ_tan : genHomTangentMap (isGroupBaseChange_counit (O := 𝓞 E) (A := A) (genericBase F))
      (isGroupBaseChange_counit (O := 𝓞 E) (A := B) (genericBase F)) φ_F zB hzA (genDualBase_eq F)
      (Pi.single i₂ 1) = Pi.single i₁ c_φ)
    {𝔨 : Ideal (𝓞 E)} (h𝔨 : 𝔨 ≠ ⊥)
    (h_comp : ∀ p : ℕ, p.Prime →
      ∃ (𝔮 : Ideal (𝓞 E)) (α : 𝓞 E) (F' : IntermediateField ℚ ℂ) (_ : NumberField F') (hFF' : F ≤ F'),
        let inc := (IntermediateField.inclusion hFF').toRingHom
        let A_F' := (Over.pullback (New.specMap inc)).obj ((Over.pullback (genericBase F)).obj A)
        let B_F' := (Over.pullback (New.specMap inc)).obj ((Over.pullback (genericBase F)).obj B)
        ∃ (φ' : A_F' ⟶ B_F') (_ : IsLinear (R := 𝓞 E) φ')
          (ψ' : B_F' ⟶ A_F') (_ : IsLinear (R := 𝓞 E) ψ')
          (ψ'' : A_F' ⟶ B_F') (_ : IsLinear (R := 𝓞 E) ψ''),
          p.Coprime 𝔮.absNorm ∧ α ≠ 0 ∧ 𝔨 * 𝔮 = Ideal.span {α} ∧
          (isGroupBaseChange_counit (O := 𝓞 E) (A := (Over.pullback (genericBase F)).obj A)
            (New.specMap inc)).pointEquiv.toFun (𝟙 A_F') ≫ φ_F =
            (Over.map (New.specMap inc)).map φ' ≫
              (isGroupBaseChange_counit (O := 𝓞 E) (A := (Over.pullback (genericBase F)).obj B)
                (New.specMap inc)).pointEquiv.toFun (𝟙 B_F') ∧
          φ' ≫ ψ' = α • 𝟙 A_F' ∧ ψ' ≫ ψ'' = (𝔮.absNorm : 𝓞 E) • 𝟙 B_F') :
    ∃ cO : 𝓞 F, (cO : F) = c_φ ∧ Ideal.span {cO} = Ideal.map (ringOfIntegersMap emb_i) 𝔨 := by
  -- Step 1: `c_φ ∈ 𝓞 F` by §1 `map_genHomTangentMap_lieLattice_le` on `φ_F`!
  let hpA := isGroupBaseChange_counit (O := 𝓞 E) (A := A) (genericBase F)
  let hpB := isGroupBaseChange_counit (O := 𝓞 E) (A := B) (genericBase F)
  have h1_mem : Pi.single i₂ (1 : F) ∈ lieLattice A zA := (heigA 1).2 ⟨1, map_one _⟩
  have hc_mem : Pi.single i₁ c_φ ∈ lieLattice B zB := by
    rw [← hφ_tan]
    exact map_genHomTangentMap_lieLattice_le hpA hpB φ_F hsmB hzA hzB ⟨Pi.single i₂ 1, h1_mem, rfl⟩
  obtain ⟨cO, hcO⟩ := (heigB c_φ).1 hc_mem
  have hcO_ne : cO ≠ 0 := fun h0 ↦ hc_φ_ne (by rw [← hcO, h0, map_zero])
  let I_map : Ideal (𝓞 F) := Ideal.map (ringOfIntegersMap emb_i) 𝔨
  have hImap_ne : I_map ≠ ⊥ := by
    obtain ⟨a, ha_mem, ha_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h𝔨
    intro hbot
    have hmem : ringOfIntegersMap emb_i a ∈ (⊥ : Ideal (𝓞 F)) :=
      hbot ▸ Ideal.mem_map_of_mem _ ha_mem
    rw [Ideal.mem_bot] at hmem
    exact ha_ne (RingOfIntegers.ext ((map_eq_zero_iff emb_i emb_i.injective).1
      (congrArg ((↑) : 𝓞 F → F) hmem)))
  -- Step 2: Compare prime multiplicities at every `q : FinPlace F` via `F' ≥ F`!
  have hmult_eq (q : FinPlace F) :
      multiplicity q.asIdeal (Ideal.span {cO}) = multiplicity q.asIdeal I_map := by
    let p : ℕ := ringChar (𝓞 F ⧸ q.asIdeal)
    have hp_prime : p.Prime := by
      let _ : q.asIdeal.IsMaximal := q.isMaximal
      let _ : Field (𝓞 F ⧸ q.asIdeal) := Ideal.Quotient.field q.asIdeal
      have hfin_q : Finite (𝓞 F ⧸ q.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot q.asIdeal q.ne_bot
      have hchar : CharP (𝓞 F ⧸ q.asIdeal) p := ringChar.charP (𝓞 F ⧸ q.asIdeal)
      rcases CharP.char_is_prime_or_zero (𝓞 F ⧸ q.asIdeal) p with h | h
      · exact h
      · exfalso
        have h0 : CharP (𝓞 F ⧸ q.asIdeal) 0 := h ▸ hchar
        let _ : CharZero (𝓞 F ⧸ q.asIdeal) := CharP.charP_to_charZero (𝓞 F ⧸ q.asIdeal)
        exact not_finite (𝓞 F ⧸ q.asIdeal)
    have hp_in_q : (p : 𝓞 F) ∈ q.asIdeal := by
      have h0 : (p : 𝓞 F ⧸ q.asIdeal) = 0 := CharP.cast_eq_zero (𝓞 F ⧸ q.asIdeal) p
      exact Ideal.Quotient.eq_zero_iff_mem.1 (by simpa using h0)
    obtain ⟨𝔮, α, F', _, hFF', φ', hφ'_lin, ψ', hψ'_lin, ψ'', hψ''_lin,
      hcop_p, hα_ne, h𝔨𝔮, hφ'_bc, hφψ', hψψ''⟩ := h_comp p hp_prime
    let inc : F →+* F' := (IntermediateField.inclusion hFF').toRingHom
    let : Algebra F F' := inc.toAlgebra
    let A' := (Over.pullback (intBaseOfRingHom inc)).obj A
    let B' := (Over.pullback (intBaseOfRingHom inc)).obj B
    let pA_int : (Over.map (intBaseOfRingHom inc)).obj A' ⟶ A :=
      (Over.mapPullbackAdj (intBaseOfRingHom inc)).counit.app A
    let pB_int : (Over.map (intBaseOfRingHom inc)).obj B' ⟶ B :=
      (Over.mapPullbackAdj (intBaseOfRingHom inc)).counit.app B
    have hbcA_int : IsGroupBaseChange (intBaseOfRingHom inc) (R := 𝓞 E) pA_int :=
      isGroupBaseChange_counit (O := 𝓞 E) (A := A) (intBaseOfRingHom inc)
    have hbcB_int : IsGroupBaseChange (intBaseOfRingHom inc) (R := 𝓞 E) pB_int :=
      isGroupBaseChange_counit (O := 𝓞 E) (A := B) (intBaseOfRingHom inc)
    have hsmA' : SmoothOfRelativeDimension d A'.hom :=
      MorphismProperty.of_isPullback hbcA_int.isPullback hsmA
    have hsmB' : SmoothOfRelativeDimension d B'.hom :=
      MorphismProperty.of_isPullback hbcB_int.isPullback hsmB
    let zA' := pullChart pA_int zA
    let zB' := pullChart pB_int zB
    have hzA' : IsLieChart A' (genericBase F') (pA_int.left ⁻¹ᵁ VA) zA'
        (fun a ↦ (mA a).map (ofHom inc)) :=
      ERH.MarkedScaleEquivariance.isLieChart_pullChart_ringHom inc hbcA_int hzA
    have hzB' : IsLieChart B' (genericBase F') (pB_int.left ⁻¹ᵁ VB) zB'
        (fun a ↦ (mB a).map (ofHom inc)) :=
      ERH.MarkedScaleEquivariance.isLieChart_pullChart_ringHom inc hbcB_int hzB
    have heigA' : ∀ c : F', Pi.single i₂ c ∈ lieLattice A' zA' ↔ c ∈ Set.range (algebraMap (𝓞 F') F') :=
      exact_integral_eigenline_lieLattice_baseChange inc hbcA_int hsmA hzA heigA
    have heigB' : ∀ c : F', Pi.single i₁ c ∈ lieLattice B' zB' ↔ c ∈ Set.range (algebraMap (𝓞 F') F') :=
      exact_integral_eigenline_lieLattice_baseChange inc hbcB_int hsmB hzB heigB
    -- Identify `A_F'` and `B_F'` as generic fibres of `A'` and `B'` over `Spec (of (𝓞 F'))`!
    have hgen_comp : genericBase F' ≫ intBaseOfRingHom inc = New.specMap inc ≫ genericBase F := by
      have h1 := genericBase_comp_intBase F F'
      have hmap : ringOfIntegersMap inc = algebraMap (𝓞 F) (𝓞 F') := by ext x; rfl
      simpa only [intBaseOfRingHom, intBase, hmap] using h1
    let A_F' := (Over.pullback (New.specMap inc)).obj ((Over.pullback (genericBase F)).obj A)
    let B_F' := (Over.pullback (New.specMap inc)).obj ((Over.pullback (genericBase F)).obj B)
    obtain ⟨gA_comp, hgA_comp, hgA_fst⟩ := New.ModelDescent.compose_linear_base_changes rfl
      (isGroupBaseChange_counit (O := 𝓞 E) (A := (Over.pullback (genericBase F)).obj A) (New.specMap inc)) hpA
    obtain ⟨gB_comp, hgB_comp, hgB_fst⟩ := New.ModelDescent.compose_linear_base_changes rfl
      (isGroupBaseChange_counit (O := 𝓞 E) (A := (Over.pullback (genericBase F)).obj B) (New.specMap inc)) hpB
    obtain ⟨pA_gen, hpA_gen, hpA_gen_fst⟩ := New.ModelDescent.factor_linear_base_change
      (genericBase F') (intBaseOfRingHom inc) hgen_comp hgA_comp
    obtain ⟨pB_gen, hpB_gen, hpB_gen_fst⟩ := New.ModelDescent.factor_linear_base_change
      (genericBase F') (intBaseOfRingHom inc) hgen_comp hgB_comp
    -- Check `genHomTangentMap` of `φ'` on `Pi.single i₂ 1` equals `Pi.single i₁ (inc c_φ)`!
    have hφ'_tan : genHomTangentMap hpA_gen hpB_gen φ' zB' hzA' (genDualBase_eq F') (Pi.single i₂ 1) =
        Pi.single i₁ (inc c_φ) := by
      have h_base : Spec.map ((𝟙 (of F) ≫ ofHom inc) ≫ ofHom (inlHom F' F')) ≫ genericBase F =
          genDualBase F' ≫ intBaseOfRingHom inc := by
        rw [Category.id_comp, ← genDualBase_eq F', Category.assoc, hgen_comp, ← Category.assoc]
        congr 1
        simp only [New.specMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, Category.id_comp]
      have h_u_eq : Spec.map (𝟙 (of F') ≫ ofHom (inlHom F' F')) ≫ New.specMap inc =
          Spec.map ((𝟙 (of F) ≫ ofHom inc) ≫ ofHom (inlHom F' F')) := by
        simp only [New.specMap, Category.id_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      have hcomp_push (y : Over.mk (genDualBase F') ⟶ A') :
          pushPoint pB_int (rfl : genDualBase F' ≫ intBaseOfRingHom inc = _)
            (genHomPush hpA_gen hpB_gen φ' (genDualBase_eq F') y) =
          genHomPush hpA hpB φ_F h_base
            (pushPoint pA_int (rfl : genDualBase F' ≫ intBaseOfRingHom inc = _) y) := by
        obtain ⟨y', rfl⟩ := exists_pushPoint_eq hpA_gen (genDualBase_eq F') y
        rw [genHomPush_pushPoint]
        have hL : pushPoint pA_int rfl (pushPoint pA_gen (genDualBase_eq F') y') =
            pushPoint gA_comp (by rw [← h_u_eq] at h_base; exact h_base) y' := by
          ext1; change (y'.left ≫ pA_gen.left) ≫ pA_int.left = y'.left ≫ gA_comp.left
          rw [Category.assoc]; exact congrArg (y'.left ≫ ·) hpA_gen_fst
        have hR : pushPoint pB_int rfl (pushPoint pB_gen (genDualBase_eq F') (y' ≫ φ')) =
            pushPoint gB_comp (by rw [← h_u_eq] at h_base; exact h_base) (y' ≫ φ') := by
          ext1; change ((y' ≫ φ').left ≫ pB_gen.left) ≫ pB_int.left = (y' ≫ φ').left ≫ gB_comp.left
          rw [Category.assoc]; exact congrArg ((y' ≫ φ').left ≫ ·) hpB_gen_fst
        rw [hL, hR]
        let u' : Spec (of (TrivSqZeroExt F' F')) ⟶ Spec (of F) :=
          Spec.map ((𝟙 (of F) ≫ ofHom inc) ≫ ofHom (inlHom F' F'))
        let y_F : Over.mk u' ⟶ (Over.pullback (genericBase F)).obj A :=
          Over.homMk (y'.left ≫ pullback.fst ((Over.pullback (genericBase F)).obj A).hom (New.specMap inc))
            (by
              rw [Category.assoc, pullback.condition, ← Category.assoc]
              have hyw : y'.left ≫ pullback.snd ((Over.pullback (genericBase F)).obj A).hom (New.specMap inc) =
                  Spec.map (𝟙 (of F') ≫ ofHom (inlHom F' F')) := Over.w y'
              rw [hyw]; exact h_u_eq)
        have hy_F_push : pushPoint gA_comp (by rw [← h_u_eq] at h_base; exact h_base) y' =
            pushPoint ((Over.mapPullbackAdj (genericBase F)).counit.app A) h_base y_F := by
          ext1; change y'.left ≫ gA_comp.left = _
          rw [hgA_fst]; exact (Category.assoc _ _ _).symm
        rw [hy_F_push, genHomPush_pushPoint]
        ext1
        change (y'.left ≫ φ'.left) ≫ gB_comp.left = (y_F.left ≫ φ_F.left) ≫ pullback.fst B.hom (genericBase F)
        rw [hgB_fst]
        have hbc_l :
            ((Over.mapPullbackAdj (New.specMap inc)).counit.app ((Over.pullback (genericBase F)).obj A)).left ≫ φ_F.left =
            φ'.left ≫ ((Over.mapPullbackAdj (New.specMap inc)).counit.app ((Over.pullback (genericBase F)).obj B)).left := by
          have h := congrArg CommaMorphism.left hφ'_bc
          change (𝟙 _ ≫ ((Over.mapPullbackAdj (New.specMap inc)).counit.app ((Over.pullback (genericBase F)).obj A)).left) ≫ φ_F.left =
            φ'.left ≫ (𝟙 _ ≫ ((Over.mapPullbackAdj (New.specMap inc)).counit.app ((Over.pullback (genericBase F)).obj B)).left) at h
          rw [Category.id_comp, Category.id_comp] at h
          exact h
        dsimp only [y_F]
        change (y'.left ≫ φ'.left) ≫
            (((Over.mapPullbackAdj (New.specMap inc)).counit.app ((Over.pullback (genericBase F)).obj B)).left ≫
              ((Over.mapPullbackAdj (genericBase F)).counit.app B).left) =
          ((y'.left ≫ ((Over.mapPullbackAdj (New.specMap inc)).counit.app ((Over.pullback (genericBase F)).obj A)).left) ≫ φ_F.left) ≫
            ((Over.mapPullbackAdj (genericBase F)).counit.app B).left
        rw [Category.assoc, ← Category.assoc φ'.left, ← hbc_l, Category.assoc, Category.assoc, Category.assoc]
      have h_tan_pull (y : Over.mk (genDualBase F') ⟶ A') :
          tangentCoords zB' (genHomPush hpA_gen hpB_gen φ' (genDualBase_eq F') y) =
            tangentCoords zB (genHomPush hpA hpB φ_F h_base (pushPoint pA_int rfl y)) := by
        rw [← hcomp_push y]
        exact hbcB_int.tangentCoords_pull zB rfl _
      have h_t_eq : pushPoint pA_int rfl (tangentOf hzA' (genDualBase_eq F') (Pi.single i₂ 1)) =
          tangentOf hzA h_base (inc ∘ Pi.single i₂ 1) := by
        refine (existsUnique_tangent hzA h_base (inc ∘ Pi.single i₂ 1)).unique ?_
          ⟨isInfinitesimal_tangentOf hzA h_base _, snd_tangentCoords_tangentOf hzA h_base _⟩
        refine ⟨(hbcA_int.isInfinitesimal_push_iff (dualFst F') rfl _).2
            (isInfinitesimal_tangentOf hzA' (genDualBase_eq F') _), fun j ↦ ?_⟩
        rw [← hbcA_int.tangentCoords_pull zA rfl _, snd_tangentCoords_tangentOf hzA' (genDualBase_eq F') _ j]
        by_cases hj : j = i₂ <;> simp [hj]
      funext j
      change (tangentCoords zB' (genHomPush hpA_gen hpB_gen φ' (genDualBase_eq F')
        (tangentOf hzA' (genDualBase_eq F') (Pi.single i₂ 1))) j).snd = _
      rw [h_tan_pull, h_t_eq]
      have h2 := snd_tangentCoords_genHomPush hpA hpB φ_F (z' := zB) hzA h_base
        (isInfinitesimal_tangentOf hzA h_base (inc ∘ Pi.single i₂ 1)) j
      have h3 : (fun k ↦ (tangentCoords zA (tangentOf hzA h_base (inc ∘ Pi.single i₂ 1)) k).snd) =
          inc ∘ Pi.single i₂ 1 := funext fun k ↦ snd_tangentCoords_tangentOf hzA h_base _ k
      rw [h3] at h2
      have hbc := genHomTangentMap_baseChange hpA hpB φ_F inc hzA hzB (genDualBase_eq F) h_base (Pi.single i₂ 1)
      have h4 := congrFun hbc j
      rw [h2, h4, Function.comp_apply, hφ_tan]
      by_cases hj : j = i₁ <;> simp [hj]
    -- Compute the diagonal entries `c_ψ, c_ψ' ∈ F'` of `ψ'` and `ψ''` using `O`-equivariance!
    have hψ'_diag : ∃ c_ψ : F', genHomTangentMap hpB_gen hpA_gen ψ' zA' hzB' (genDualBase_eq F')
        (Pi.single i₁ 1) = Pi.single i₂ c_ψ := by
      let v := genHomTangentMap hpB_gen hpA_gen ψ' zA' hzB' (genDualBase_eq F') (Pi.single i₁ 1)
      refine ⟨v i₂, funext fun j ↦ ?_⟩
      by_cases hj : j = i₂
      · subst hj; simp [v]
      · simp only [Pi.single_eq_of_ne hj]
        obtain ⟨a, ha⟩ := hsepA j hj
        obtain ⟨χA, hχA_eq, hχA_i₂⟩ := hmA_diag a
        obtain ⟨χB, hχB_eq, hχB_i₁⟩ := hmB_diag a
        have hmul := genHomTangentMap_mulVec_of_isLinear hpB_gen hpA_gen ψ' hzB' hzA' a (Pi.single i₁ 1)
        have hL : ((mB a).map (ofHom inc)).mulVec (Pi.single i₁ (1 : F')) =
            inc (emb_i (a : E)) • Pi.single i₁ 1 := by
          ext k
          rw [hχB_eq, Matrix.diagonal_map (map_zero _), Matrix.mulVec_diagonal]
          by_cases hki : k = i₁
          · subst hki; simp [hχB_i₁]
          · simp [Pi.single_eq_of_ne hki]
        have h_eq := congrFun hmul j
        rw [hL, show genHomTangentMap hpB_gen hpA_gen ψ' zA' hzB' (genDualBase_eq F')
            (inc (emb_i (a : E)) • Pi.single i₁ 1) =
            inc (emb_i (a : E)) • v from genHomTangentMap_smul hpB_gen hpA_gen ψ' hzB' hzA'
            (genDualBase_eq F') _ _,
          hχA_eq, Matrix.diagonal_map (map_zero _), Matrix.mulVec_diagonal] at h_eq
        have hne : inc (χA j) ≠ inc (emb_i (a : E)) := fun heq ↦ ha (by
          rw [hχA_eq, Matrix.diagonal_apply_eq]; exact inc.injective heq)
        have h_eq' : inc (emb_i (a : E)) * v j = inc (χA j) * v j := h_eq
        have hsub : (inc (χA j) - inc (emb_i (a : E))) * v j = 0 := by linear_combination -h_eq'
        exact (mul_eq_zero.1 hsub).resolve_left (sub_ne_zero.2 hne)
    have hψ''_diag : ∃ c_ψ' : F', genHomTangentMap hpA_gen hpB_gen ψ'' zB' hzA' (genDualBase_eq F')
        (Pi.single i₂ 1) = Pi.single i₁ c_ψ' := by
      let v := genHomTangentMap hpA_gen hpB_gen ψ'' zB' hzA' (genDualBase_eq F') (Pi.single i₂ 1)
      refine ⟨v i₁, funext fun j ↦ ?_⟩
      by_cases hj : j = i₁
      · subst hj; simp [v]
      · simp only [Pi.single_eq_of_ne hj]
        obtain ⟨a, ha⟩ := hsepB j hj
        obtain ⟨χA, hχA_eq, hχA_i₂⟩ := hmA_diag a
        obtain ⟨χB, hχB_eq, hχB_i₁⟩ := hmB_diag a
        have hmul := genHomTangentMap_mulVec_of_isLinear hpA_gen hpB_gen ψ'' hzA' hzB' a (Pi.single i₂ 1)
        have hL : ((mA a).map (ofHom inc)).mulVec (Pi.single i₂ (1 : F')) =
            inc (emb_i (a : E)) • Pi.single i₂ 1 := by
          ext k
          rw [hχA_eq, Matrix.diagonal_map (map_zero _), Matrix.mulVec_diagonal]
          by_cases hki : k = i₂
          · subst hki; simp [hχA_i₂]
          · simp [Pi.single_eq_of_ne hki]
        have h_eq := congrFun hmul j
        rw [hL, show genHomTangentMap hpA_gen hpB_gen ψ'' zB' hzA' (genDualBase_eq F')
            (inc (emb_i (a : E)) • Pi.single i₂ 1) =
            inc (emb_i (a : E)) • v from genHomTangentMap_smul hpA_gen hpB_gen ψ'' hzA' hzB'
            (genDualBase_eq F') _ _,
          hχB_eq, Matrix.diagonal_map (map_zero _), Matrix.mulVec_diagonal] at h_eq
        have hne : inc (χB j) ≠ inc (emb_i (a : E)) := fun heq ↦ ha (by
          rw [hχB_eq, Matrix.diagonal_apply_eq]; exact inc.injective heq)
        have h_eq' : inc (emb_i (a : E)) * v j = inc (χB j) * v j := h_eq
        have hsub : (inc (χB j) - inc (emb_i (a : E))) * v j = 0 := by linear_combination -h_eq'
        exact (mul_eq_zero.1 hsub).resolve_left (sub_ne_zero.2 hne)
    obtain ⟨c_ψ, hc_ψ_tan⟩ := hψ'_diag
    obtain ⟨c_ψ', hc_ψ'_tan⟩ := hψ''_diag
    -- By §1 `map_genHomTangentMap_lieLattice_le`, `c_ψ, c_ψ' ∈ 𝓞 F'`!
    have hcψ_mem : Pi.single i₂ c_ψ ∈ lieLattice A' zA' := by
      rw [← hc_ψ_tan]
      exact map_genHomTangentMap_lieLattice_le hpB_gen hpA_gen ψ' hsmA' hzB' hzA'
        ⟨Pi.single i₁ 1, (heigB' 1).2 ⟨1, map_one _⟩, rfl⟩
    have hcψ'_mem : Pi.single i₁ c_ψ' ∈ lieLattice B' zB' := by
      rw [← hc_ψ'_tan]
      exact map_genHomTangentMap_lieLattice_le hpA_gen hpB_gen ψ'' hsmB' hzA' hzB'
        ⟨Pi.single i₂ 1, (heigA' 1).2 ⟨1, map_one _⟩, rfl⟩
    obtain ⟨cψO, hcψO⟩ := (heigA' c_ψ).1 hcψ_mem
    obtain ⟨cψ'O, hcψ'O⟩ := (heigB' c_ψ').1 hcψ'_mem
    -- Composition identities in `𝓞 F'`: `cψO * algebraMap cO = emb_F' α` and `cψ'O * cψO = 𝔮.absNorm`!
    let cO' : 𝓞 F' := ringOfIntegersMap inc cO
    have hmul_α : cψO * cO' = ringOfIntegersMap (inc.comp emb_i) α := by
      apply RingOfIntegers.ext
      change algebraMap (𝓞 F') F' cψO * inc (algebraMap (𝓞 F) F cO) = inc (emb_i (α : E))
      rw [hcψO, hcO]
      have h1 := genHomTangentMap_comp hpA_gen hpB_gen hpA_gen (z'' := zA') φ' ψ' hzA' hzB' (Pi.single i₂ 1)
      rw [genHomTangentMap_congr hpA_gen hpA_gen hφψ' zA' hzA' (genDualBase_eq F') (Pi.single i₂ 1),
        genHomTangentMap_smul_id hpA_gen α hzA', hφ'_tan] at h1
      have hsm : genHomTangentMap hpB_gen hpA_gen ψ' zA' hzB' (genDualBase_eq F')
          (Pi.single i₁ (inc c_φ)) = inc c_φ • Pi.single i₂ c_ψ := by
        have hv : (Pi.single i₁ (inc c_φ) : ι → F') = inc c_φ • Pi.single i₁ 1 := by
          ext k; by_cases h : k = i₁ <;> simp [h]
        rw [hv, genHomTangentMap_smul hpB_gen hpA_gen ψ' hzB' hzA' (genDualBase_eq F'), hc_ψ_tan]
      rw [hsm] at h1
      obtain ⟨χA, hχA_eq, hχA_i₂⟩ := hmA_diag α
      have hi₂ := congrFun h1 i₂
      rw [hχA_eq] at hi₂
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul,
        Pi.single_eq_same] at hi₂
      rw [Finset.sum_eq_single i₂] at hi₂
      · simp only [Matrix.diagonal_apply_eq, Pi.single_eq_same, mul_one, hχA_i₂] at hi₂
        change (ofHom inc).hom (emb_i (α : E)) = inc c_φ * c_ψ at hi₂
        exact (mul_comm _ _).trans hi₂.symm
      · intro k _ hki; simp [Pi.single_eq_of_ne hki]
      · intro h; exact absurd (Finset.mem_univ i₂) h
    have hmul_N : cψ'O * cψO = (𝔮.absNorm : 𝓞 F') := by
      apply RingOfIntegers.ext
      change algebraMap (𝓞 F') F' cψ'O * algebraMap (𝓞 F') F' cψO = (𝔮.absNorm : F')
      rw [hcψ'O, hcψO]
      have h1 := genHomTangentMap_comp hpB_gen hpA_gen hpB_gen (z'' := zB') ψ' ψ'' hzB' hzA' (Pi.single i₁ 1)
      rw [genHomTangentMap_congr hpB_gen hpB_gen hψψ'' zB' hzB' (genDualBase_eq F') (Pi.single i₁ 1),
        genHomTangentMap_smul_id hpB_gen (𝔮.absNorm : 𝓞 E) hzB', hc_ψ_tan] at h1
      have hsm : genHomTangentMap hpA_gen hpB_gen ψ'' zB' hzA' (genDualBase_eq F')
          (Pi.single i₂ c_ψ) = c_ψ • Pi.single i₁ c_ψ' := by
        have hv : (Pi.single i₂ c_ψ : ι → F') = c_ψ • Pi.single i₂ 1 := by
          ext k; by_cases h : k = i₂ <;> simp [h]
        rw [hv, genHomTangentMap_smul hpA_gen hpB_gen ψ'' hzA' hzB' (genDualBase_eq F'), hc_ψ'_tan]
      rw [hsm] at h1
      obtain ⟨χB, hχB_eq, hχB_i₁⟩ := hmB_diag (𝔮.absNorm : 𝓞 E)
      have hi₁ := congrFun h1 i₁
      rw [hχB_eq] at hi₁
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul,
        Pi.single_eq_same] at hi₁
      rw [Finset.sum_eq_single i₁] at hi₁
      · simp only [Matrix.diagonal_apply_eq, Pi.single_eq_same, mul_one, hχB_i₁] at hi₁
        change (ofHom inc).hom (emb_i ((𝔮.absNorm : 𝓞 E) : E)) = c_ψ * c_ψ' at hi₁
        rw [show ((𝔮.absNorm : 𝓞 E) : E) = (𝔮.absNorm : E) from map_natCast _ _,
          map_natCast, map_natCast] at hi₁
        exact (mul_comm _ _).trans hi₁.symm
      · intro k _ hki; simp [Pi.single_eq_of_ne hki]
      · intro h; exact absurd (Finset.mem_univ i₁) h
    -- Pick a prime `Q : FinPlace F'` above `q : FinPlace F`!
    obtain ⟨Q_id, -, hQ_prime, hQ_over⟩ :=
      Ideal.exists_ideal_over_prime_of_isIntegral (R := 𝓞 F) (S := 𝓞 F') q.asIdeal ⊥ (by simp)
    have hQ_comap : Ideal.comap (algebraMap (𝓞 F) (𝓞 F')) Q_id = q.asIdeal := hQ_over
    have hQ_le : Ideal.map (algebraMap (𝓞 F) (𝓞 F')) q.asIdeal ≤ Q_id :=
      Ideal.map_le_iff_le_comap.2 hQ_comap.ge
    have hQ_ne_bot : Q_id ≠ ⊥ := fun h0 ↦ q.ne_bot
      (by rw [← hQ_comap, h0, Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective _ _)])
    let Q : FinPlace F' := ⟨Q_id, hQ_prime, hQ_ne_bot⟩
    have hN_not_Q : (𝔮.absNorm : 𝓞 F') ∉ Q.asIdeal := by
      intro hmem
      have hp_in_Q : (p : 𝓞 F') ∈ Q.asIdeal := by
        have h1 := hQ_le (Ideal.mem_map_of_mem (algebraMap (𝓞 F) (𝓞 F')) hp_in_q)
        simpa [map_natCast] using h1
      have hab := Nat.gcd_eq_gcd_ab p 𝔮.absNorm
      rw [hcop_p.gcd_eq_one] at hab
      have h1 : (1 : 𝓞 F') ∈ Q.asIdeal := by
        have hcast : (1 : 𝓞 F') = (p : 𝓞 F') * (p.gcdA 𝔮.absNorm : 𝓞 F') +
            (𝔮.absNorm : 𝓞 F') * (p.gcdB 𝔮.absNorm : 𝓞 F') := by exact_mod_cast hab
        rw [hcast]
        exact Q.asIdeal.add_mem (Q.asIdeal.mul_mem_right _ hp_in_Q) (Q.asIdeal.mul_mem_right _ hmem)
      exact Q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
    have hcψ_not_Q : cψO ∉ Q.asIdeal := fun hmem ↦
      hN_not_Q (hmul_N ▸ Q.asIdeal.mul_mem_left cψ'O hmem)
    have hQ_not_dvd_cψ : ¬Q.asIdeal ∣ Ideal.span {cψO} := by
      rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]; exact hcψ_not_Q
    let emb' : E →+* F' := inc.comp emb_i
    let I_map' : Ideal (𝓞 F') := Ideal.map (ringOfIntegersMap emb') 𝔨
    let J_map' : Ideal (𝓞 F') := Ideal.map (ringOfIntegersMap emb') 𝔮
    have hQ_not_dvd_J : ¬Q.asIdeal ∣ J_map' := by
      rw [Ideal.dvd_iff_le]; intro hle
      have hN_in_J : (𝔮.absNorm : 𝓞 F') ∈ J_map' := by
        have h1 := Ideal.mem_map_of_mem (ringOfIntegersMap emb') (Ideal.absNorm_mem 𝔮)
        simpa [map_natCast] using h1
      exact hN_not_Q (hle hN_in_J)
    have hcψ_ne : cψO ≠ 0 := fun h0 ↦ hcψ_not_Q (h0 ▸ zero_mem _)
    have hcO'_ne : cO' ≠ 0 := fun h0 ↦ hcO_ne (RingOfIntegers.ext (inc.injective
      ((congrArg ((↑) : 𝓞 F' → F') h0).trans (map_zero inc).symm)))
    have hImap'_ne : I_map' ≠ ⊥ := by
      obtain ⟨a, ha_mem, ha_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h𝔨
      intro hbot
      have hmem : ringOfIntegersMap emb' a ∈ (⊥ : Ideal (𝓞 F')) := hbot ▸ Ideal.mem_map_of_mem _ ha_mem
      rw [Ideal.mem_bot] at hmem
      exact ha_ne (RingOfIntegers.ext ((map_eq_zero_iff emb' emb'.injective).1
        (congrArg ((↑) : 𝓞 F' → F') hmem)))
    have hJ_ne : J_map' ≠ ⊥ := fun h0 ↦ hQ_not_dvd_J (h0 ▸ dvd_zero _)
    have h_ideal_eq : Ideal.span {cψO} * Ideal.span {cO'} = I_map' * J_map' := by
      rw [Ideal.span_singleton_mul_span_singleton, hmul_α,
        ← Ideal.map_mul, h𝔨𝔮, Ideal.map_span, Set.image_singleton]
    have hmult_Q_eq : multiplicity Q.asIdeal (Ideal.span {cO'}) = multiplicity Q.asIdeal I_map' := by
      have hfin1 := FiniteMultiplicity.of_prime_left Q.prime
        (mul_ne_zero (Ideal.span_singleton_eq_bot.not.2 hcψ_ne) (Ideal.span_singleton_eq_bot.not.2 hcO'_ne))
      have hfin2 := FiniteMultiplicity.of_prime_left Q.prime (mul_ne_zero hImap'_ne hJ_ne)
      have h1 := congrArg (multiplicity Q.asIdeal) h_ideal_eq
      rw [multiplicity_mul Q.prime hfin1, multiplicity_mul Q.prime hfin2,
        multiplicity_eq_zero_of_not_dvd hQ_not_dvd_cψ,
        multiplicity_eq_zero_of_not_dvd hQ_not_dvd_J, zero_add, add_zero] at h1
      exact h1
    -- Relate `multiplicity Q (I.map)` to `ramificationIdx * multiplicity q I`!
    have hmult_map (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) :
        multiplicity Q.asIdeal (Ideal.map (algebraMap (𝓞 F) (𝓞 F')) I) =
          multiplicity q.asIdeal I * multiplicity Q.asIdeal (Ideal.map (algebraMap (𝓞 F) (𝓞 F')) q.asIdeal) := by
      have hfin := FiniteMultiplicity.of_prime_left q.prime hI
      obtain ⟨J, hJ⟩ := hfin.pow_dvd_iff_le_multiplicity.2 le_rfl
      have hJ_ne : J ≠ ⊥ := fun h0 ↦ hI (by rw [hJ, h0, Ideal.mul_bot])
      have hq_not_J : ¬q.asIdeal ∣ J := by
        intro hdvd
        obtain ⟨J', hJ'⟩ := hdvd
        have hdvd_succ : q.asIdeal ^ (multiplicity q.asIdeal I + 1) ∣ I := by
          refine ⟨J', ?_⟩
          conv_lhs => rw [hJ, hJ']
          rw [pow_succ, mul_assoc]
        have hle := hfin.pow_dvd_iff_le_multiplicity.1 hdvd_succ
        omega
      have hcop_qJ : q.asIdeal ⊔ J = ⊤ := by
        by_contra hne
        have heq := q.isMaximal.eq_of_le hne le_sup_left
        exact hq_not_J (Ideal.dvd_iff_le.2 (le_sup_right.trans heq.symm.le))
      have hQ_not_J : ¬Q.asIdeal ∣ Ideal.map (algebraMap (𝓞 F) (𝓞 F')) J := by
        rw [Ideal.dvd_iff_le]; intro hle
        have htop : Ideal.map (algebraMap (𝓞 F) (𝓞 F')) q.asIdeal ⊔
            Ideal.map (algebraMap (𝓞 F) (𝓞 F')) J = ⊤ := by
          rw [← Ideal.map_sup, hcop_qJ, Ideal.map_top]
        exact Q.isPrime.ne_top (top_le_iff.1 (htop ▸ sup_le hQ_le hle))
      have hmap_ne (K : Ideal (𝓞 F)) (hK : K ≠ ⊥) : Ideal.map (algebraMap (𝓞 F) (𝓞 F')) K ≠ ⊥ := by
        obtain ⟨a, ha_mem, ha_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
        intro hbot
        have hmem : algebraMap (𝓞 F) (𝓞 F') a ∈ (⊥ : Ideal (𝓞 F')) := hbot ▸ Ideal.mem_map_of_mem _ ha_mem
        rw [Ideal.mem_bot] at hmem
        exact ha_ne (FaithfulSMul.algebraMap_injective _ _ (hmem.trans (map_zero _).symm))
      have hmult_pow : ∀ n : ℕ,
          multiplicity Q.asIdeal ((Ideal.map (algebraMap (𝓞 F) (𝓞 F')) q.asIdeal) ^ n) =
            n * multiplicity Q.asIdeal (Ideal.map (algebraMap (𝓞 F) (𝓞 F')) q.asIdeal) := fun n ↦ by
        induction n with
        | zero =>
          rw [pow_zero, zero_mul]
          exact multiplicity_eq_zero_of_not_dvd fun h ↦
            Q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ (Ideal.dvd_iff_le.1 h (by simp)) isUnit_one)
        | succ n ih =>
          rw [pow_succ, multiplicity_mul Q.prime (FiniteMultiplicity.of_prime_left Q.prime
            (mul_ne_zero (pow_ne_zero _ (hmap_ne q.asIdeal q.ne_bot)) (hmap_ne q.asIdeal q.ne_bot))),
            ih, Nat.succ_mul]
      conv_lhs => rw [hJ]
      rw [Ideal.map_mul, Ideal.map_pow,
        multiplicity_mul Q.prime (FiniteMultiplicity.of_prime_left Q.prime
          (mul_ne_zero (pow_ne_zero _ (hmap_ne q.asIdeal q.ne_bot)) (hmap_ne J hJ_ne))),
        hmult_pow, multiplicity_eq_zero_of_not_dvd hQ_not_J, add_zero]
    have hram_pos : 0 < multiplicity Q.asIdeal (Ideal.map (algebraMap (𝓞 F) (𝓞 F')) q.asIdeal) := by
      have hmap_ne : Ideal.map (algebraMap (𝓞 F) (𝓞 F')) q.asIdeal ≠ ⊥ := by
        obtain ⟨a, ha_mem, ha_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot q.ne_bot
        intro hbot
        have hmem : algebraMap (𝓞 F) (𝓞 F') a ∈ (⊥ : Ideal (𝓞 F')) := hbot ▸ Ideal.mem_map_of_mem _ ha_mem
        rw [Ideal.mem_bot] at hmem
        exact ha_ne (FaithfulSMul.algebraMap_injective _ _ (hmem.trans (map_zero _).symm))
      have hfin := FiniteMultiplicity.of_prime_left Q.prime hmap_ne
      exact Nat.pos_of_ne_zero fun h0 ↦ by
        have h1 : 1 ≤ multiplicity Q.asIdeal (Ideal.map (algebraMap (𝓞 F) (𝓞 F')) q.asIdeal) :=
          hfin.pow_dvd_iff_le_multiplicity.1 (by simpa [Ideal.dvd_iff_le] using hQ_le)
        omega
    have hmap_cO : Ideal.map (algebraMap (𝓞 F) (𝓞 F')) (Ideal.span {cO}) = Ideal.span {cO'} := by
      rw [Ideal.map_span, Set.image_singleton]; rfl
    have hmap_Imap : Ideal.map (algebraMap (𝓞 F) (𝓞 F')) I_map = I_map' := by
      dsimp only [I_map, I_map']
      rw [Ideal.map_map]
      congr 1
    have heq_mul : multiplicity q.asIdeal (Ideal.span {cO}) *
        multiplicity Q.asIdeal (Ideal.map (algebraMap (𝓞 F) (𝓞 F')) q.asIdeal) =
        multiplicity q.asIdeal I_map *
        multiplicity Q.asIdeal (Ideal.map (algebraMap (𝓞 F) (𝓞 F')) q.asIdeal) := by
      rw [← hmult_map (Ideal.span {cO}) (Ideal.span_singleton_eq_bot.not.2 hcO_ne),
        ← hmult_map I_map hImap_ne, hmap_cO, hmap_Imap, hmult_Q_eq]
    exact Nat.eq_of_mul_eq_mul_right hram_pos heq_mul
  -- Step 3: Conclude `Ideal.span {cO} = I_map` from equality of prime multiplicities!
  have hc_sp_ne : Ideal.span {cO} ≠ ⊥ := Ideal.span_singleton_eq_bot.not.2 hcO_ne
  have hfac_eq : UniqueFactorizationMonoid.normalizedFactors (Ideal.span {cO}) =
      UniqueFactorizationMonoid.normalizedFactors I_map := by
    ext P
    by_cases hP : P.IsPrime ∧ P ≠ ⊥
    · let q : FinPlace F := ⟨P, hP.1, hP.2⟩
      have hcnt (J : Ideal (𝓞 F)) (hJ : J ≠ ⊥) :
          Multiset.count P (UniqueFactorizationMonoid.normalizedFactors J) = multiplicity q.asIdeal J := by
        have hfin := FiniteMultiplicity.of_prime_left q.prime hJ
        have hem := UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors q.prime.irreducible hJ
        rw [hfin.emultiplicity_eq_multiplicity, normalize_eq] at hem
        exact (Nat.cast_injective hem).symm
      rw [hcnt _ hc_sp_ne, hcnt _ hImap_ne, hmult_eq q]
    · have hzero (J : Ideal (𝓞 F)) (hJ : J ≠ ⊥) :
          Multiset.count P (UniqueFactorizationMonoid.normalizedFactors J) = 0 :=
        Multiset.count_eq_zero.2 fun hmem ↦ hP
          ⟨((Ideal.mem_normalizedFactors_iff hJ).1 hmem).1,
            fun h0 ↦ hJ (le_bot_iff.1 (h0 ▸ ((Ideal.mem_normalizedFactors_iff hJ).1 hmem).2))⟩
      rw [hzero _ hc_sp_ne, hzero _ hImap_ne]
  refine ⟨cO, hcO, ?_⟩
  change Ideal.span {cO} = I_map
  rw [← Ideal.prod_normalizedFactors_eq_self hc_sp_ne, ← Ideal.prod_normalizedFactors_eq_self hImap_ne,
    hfac_eq]

end NumberFieldDescent

/-! ## §5. Exact Polarization Pairing Identity over `F` and Every Complex Embedding -/

section PolarizationPairing

open scoped Classical MonoidalCategory
open ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel

private def coverFrameMul {V : Type} [FinComplexSpace V] {X : Scheme.{0}}
    {p : V → (Spec (of ℂ) ⟶ X)} {ι₁ ι₂ : Type}
    {N₁ : LineBundle X ι₁} {N₂ : LineBundle X ι₂}
    (a : AppellHumbertLine.CoverFrame p N₁) (b : AppellHumbertLine.CoverFrame p N₂) :
    AppellHumbertLine.CoverFrame p (N₁.mul N₂) where
  value z i := a.value z i.1 * b.value z i.2
  nonzero z i hi := mul_ne_zero (a.nonzero z i.1 (landsIn_inf.mp hi).1)
    (b.nonzero z i.2 (landsIn_inf.mp hi).2)
  analytic z i hi := (a.analytic z i.1 (landsIn_inf.mp hi).1).mul
    (b.analytic z i.2 (landsIn_inf.mp hi).2)
  transition z i j hi hj := by
    obtain ⟨hi₁, hi₂⟩ := landsIn_inf.mp hi
    obtain ⟨hj₁, hj₂⟩ := landsIn_inf.mp hj
    have ha := a.transition z i.1 j.1 hi₁ hj₁
    have hb := b.transition z i.2 j.2 hi₂ hj₂
    change (a.value z i.1 * b.value z i.2) *
      (N₁.transition i.1 j.1 _ (p z) * N₂.transition i.2 j.2 _ (p z)) =
      a.value z j.1 * b.value z j.2
    rw [← ha, ← hb]; ring

private def coverFramePullHom {V W : Type} [FinComplexSpace V] [FinComplexSpace W]
    {X Y : Scheme.{0}} {p : V → (Spec (of ℂ) ⟶ X)} {q : W → (Spec (of ℂ) ⟶ Y)} {ι : Type}
    {N : LineBundle Y ι} (a : AppellHumbertLine.CoverFrame q N)
    (f : X ⟶ Y) (F : V →L[ℂ] W) (hf : ∀ z, p z ≫ f = q (F z)) :
    AppellHumbertLine.CoverFrame p (N.pull f) where
  value z i := a.value (F z) i
  nonzero z i hi := a.nonzero _ i (hf z ▸ landsIn_preimage.mp hi)
  analytic z i hi := (a.analytic _ i (hf z ▸ landsIn_preimage.mp hi)).comp (F.analyticAt z)
  transition z i j hi hj := by
    have ht := a.transition (F z) i j (hf z ▸ landsIn_preimage.mp hi) (hf z ▸ landsIn_preimage.mp hj)
    simpa only [LineBundle.pull_transition, PointFn.pull, hf] using ht

private lemma parallelogramLaw_pull_hom {S : Scheme.{0}} {A B : Over S} [AddObj A] [AddObj B]
    {c : Pic B.left} (hc : c.ParallelogramLaw (A := B)) (f : A ⟶ B)
    (hf : ∀ {T : Over S} (x y : T ⟶ A), (x + y) ≫ f = x ≫ f + y ≫ f) :
    (c.pull f.left).ParallelogramLaw (A := A) := by
  have hf0 {T : Over S} : (0 : T ⟶ A) ≫ f = 0 := by
    have h := hf (0 : T ⟶ A) 0
    rw [add_zero] at h
    exact (add_eq_left.1 h.symm)
  intro T x y
  have h := hc (x ≫ f) (y ≫ f)
  have hpt (z : T ⟶ A) : (c.pull f.left).atPoint z = c.atPoint (z ≫ f) := by
    simp only [Pic.atPoint, ← Pic.pull_comp, Over.comp_left]
  rw [hpt (x + y), hpt (x - y), hpt 0, hpt x, hpt y, hf x y, hf0]
  have hsub : (x - y) ≫ f = x ≫ f - y ≫ f := by
    rw [eq_sub_iff_add_eq, ← hf, sub_add_cancel]
  rw [hsub]
  exact h

private lemma parallelogramLaw_mul {S : Scheme.{0}} {A : Over S} [AddObj A]
    {c₁ c₂ : Pic A.left} (h₁ : c₁.ParallelogramLaw (A := A)) (h₂ : c₂.ParallelogramLaw (A := A)) :
    (c₁ + c₂).ParallelogramLaw (A := A) := by
  intro T x y
  have e1 := h₁ x y
  have e2 := h₂ x y
  simp only [Pic.atPoint, map_add] at e1 e2 ⊢
  linear_combination (norm := module) e1 + e2

/-- **Exact complex Picard pairing identity `L₂.picClass.pairing φ φ = L₁.picClass.pairing (r • 𝟙) 𝟙`:**
given `CoverFrame`s of `L₁, L₂` with Appell–Humbert automorphy for `fockForm` and an additive
morphism `φ : X₁ ⟶ X₂` lifting to `L_φ` with `fockForm (L_φ x) (L_φ y) = fockForm (r • x) y`
(`star r = r`), both sides have **identical** automorphy factors (the semicharacters cancel!) and
satisfy `ParallelogramLaw`, so `exists_isomorphism_of_matching_coverFrames` gives exact equality
in `Pic X₁.left`! -/
theorem picClass_pairing_eq_of_fockForm_pull
    {E : Type} [Field E] [CMType E]
    {X₁ X₂ : Over (Spec (of ℂ))} [IsAbelianScheme X₁] [IsAbelianScheme X₂]
    [ModuleObj (𝓞 E) X₁] [ModuleObj (𝓞 E) X₂]
    (u₁ : Uniformisation X₁ (InfinitePlace E × Unit → ℂ))
    (u₂ : Uniformisation X₂ (InfinitePlace E × Unit → ℂ))
    (hcm₁ : ∀ (a : 𝓞 E) z, u₁.expMap (cmActionFock E Unit a z) = a • u₁.expMap z)
    {I₁ I₂ J₁ : Type} [Finite J₁]
    {L₁ : LineBundle X₁.left I₁} {L₂ : LineBundle X₂.left I₂}
    {N₁ : LineBundle X₁.left J₁}
    (emb₁ : N₁.IsProjEmbedding X₁.hom) (parN₁ : N₁.picClass.ParallelogramLaw)
    (parL₁ : L₁.picClass.ParallelogramLaw) (parL₂ : L₂.picClass.ParallelogramLaw)
    {χ₁ χ₂ : (InfinitePlace E × Unit → ℂ) → ℂ}
    (hχ₁ : IsAppellHumbert (L := u₁.lattice) (New.fockForm (InfinitePlace E × Unit)) χ₁)
    (hχ₂ : IsAppellHumbert (L := u₂.lattice) (New.fockForm (InfinitePlace E × Unit)) χ₂)
    (F₁ : AppellHumbertLine.CoverFrame (atGeneric (O := ℂ) u₁.expMap) L₁)
    (F₂ : AppellHumbertLine.CoverFrame (atGeneric (O := ℂ) u₂.expMap) L₂)
    (hF₁ : ∀ l ∈ u₁.lattice, ∀ z i, LandsIn (atGeneric (O := ℂ) u₁.expMap z) (L₁.opens i) →
      F₁.value (z + l) i = χ₁ l * Complex.exp ((New.fockForm _) l z + (New.fockForm _) l l / 2) * F₁.value z i)
    (hF₂ : ∀ l ∈ u₂.lattice, ∀ z i, LandsIn (atGeneric (O := ℂ) u₂.expMap z) (L₂.opens i) →
      F₂.value (z + l) i = χ₂ l * Complex.exp ((New.fockForm _) l z + (New.fockForm _) l l / 2) * F₂.value z i)
    (r : 𝓞 E) (hr_star : star r = r)
    (φ : X₁ ⟶ X₂) [IsAdditive φ]
    (L_φ : (InfinitePlace E × Unit → ℂ) →L[ℂ] (InfinitePlace E × Unit → ℂ))
    (hL_φ : ∀ z, u₁.expMap z ≫ φ = u₂.expMap (L_φ z))
    (hfock : ∀ x y : InfinitePlace E × Unit → ℂ,
      (New.fockForm (InfinitePlace E × Unit)) (L_φ x) (L_φ y) =
        (New.fockForm (InfinitePlace E × Unit)) (cmActionFock E Unit r x) y) :
    L₂.picClass.pairing (A := X₂) (T := X₁) φ φ =
      L₁.picClass.pairing (A := X₁) (T := X₁) (r • 𝟙 X₁) (𝟙 X₁) := by
  let H := New.fockForm (InfinitePlace E × Unit)
  let R := cmActionFock E Unit r
  have hlat_φ (l : InfinitePlace E × Unit → ℂ) (hl : l ∈ u₁.lattice) : L_φ l ∈ u₂.lattice := by
    rw [u₂.eq_zero_iff, ← hL_φ, (u₁.eq_zero_iff _).1 hl, AddMonObj.zero_comp]
  have hlat_R (l : InfinitePlace E × Unit → ℂ) (hl : l ∈ u₁.lattice) : R l ∈ u₁.lattice := by
    rw [u₁.eq_zero_iff, hcm₁, (u₁.eq_zero_iff _).1 hl, smul_zero]
  have hH_symm (x y : InfinitePlace E × Unit → ℂ) : H (R x) y = H x (R y) := by
    simp only [H, R, New.fockForm_apply, dotProduct, Pi.star_apply, cmActionFock_apply]
    refine Finset.sum_congr rfl fun ⟨w, i⟩ _ ↦ ?_
    have hr_c : star (Φ w (r : E)) = Φ w (r : E) := by
      rw [← map_star_complex (Φ w) (r : E), show star (r : E) = ((star r : 𝓞 E) : E) from rfl, hr_star]
    rw [star_mul, hr_c]; ring
  have hR_riem_zero (l : InfinitePlace E × Unit → ℂ) : H.riemannForm (R l) l = 0 := by
    have him : (H (R l) l).im = 0 := by
      have hreal : star (H (R l) l) = H (R l) l := by
        simp only [H, R, New.fockForm_apply, dotProduct, Pi.star_apply, cmActionFock_apply,
          star_sum]
        refine Finset.sum_congr rfl fun ⟨w, i⟩ _ ↦ ?_
        have hr_c : star (Φ w (r : E)) = Φ w (r : E) := by
          rw [← map_star_complex (Φ w) (r : E), show star (r : E) = ((star r : 𝓞 E) : E) from rfl, hr_star]
        rw [star_mul, star_mul, star_mul, star_star, star_star, hr_c]; ring
      have h1 := congrArg Complex.im hreal
      simp only [Complex.star_def, Complex.conj_im] at h1
      linarith
    have hsub := hχ₁.sub_eq_riemannForm (u := R l) (v := l)
    rw [hH_symm l l] at hsub
    have h0 : (2 * (Real.pi : ℂ) * Complex.I) * (H.riemannForm (R l) l : ℂ) = 0 := by
      rw [← hsub, sub_self]
    have hcoeff : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)) Complex.I_ne_zero
    exact Complex.ofReal_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left hcoeff)
  -- Define the two positive tensor-product bundles `M₁` and `M₂` on `X₁`!
  let M₁ := (L₂.pull (φ + φ).left).mul ((L₂.pull (0 : X₁ ⟶ X₂).left).mul ((L₁.pull (r • 𝟙 X₁).left).mul L₁))
  let M₂ := (L₁.pull ((r + 1) • 𝟙 X₁).left).mul ((L₁.pull (0 : X₁ ⟶ X₁).left).mul ((L₂.pull φ.left).mul (L₂.pull φ.left)))
  have hpar₁ : M₁.picClass.ParallelogramLaw (A := X₁) := by
    simp only [M₁, LineBundle.picClass_mul, ← Pic.pull_picClass]
    exact parallelogramLaw_mul
      (parallelogramLaw_pull_hom parL₂ (φ + φ) fun x y ↦ by rw [comp_add, comp_add, comp_add, add_comp]; abel)
      (parallelogramLaw_mul
        (parallelogramLaw_pull_hom parL₂ (0 : X₁ ⟶ X₂) fun _ _ ↦ by simp [AddMonObj.comp_zero])
        (parallelogramLaw_mul
          (parallelogramLaw_pull_hom parL₁ (r • 𝟙 X₁) fun x y ↦ by simp [ModuleObj.comp_smul, smul_add])
          parL₁))
  have hpar₂ : M₂.picClass.ParallelogramLaw (A := X₁) := by
    simp only [M₂, LineBundle.picClass_mul, ← Pic.pull_picClass]
    exact parallelogramLaw_mul
      (parallelogramLaw_pull_hom parL₁ ((r + 1) • 𝟙 X₁) fun x y ↦ by simp [ModuleObj.comp_smul, smul_add])
      (parallelogramLaw_mul
        (parallelogramLaw_pull_hom parL₁ (0 : X₁ ⟶ X₁) fun _ _ ↦ by simp [AddMonObj.comp_zero])
        (parallelogramLaw_mul
          (parallelogramLaw_pull_hom parL₂ φ fun x y ↦ add_comp x y φ)
          (parallelogramLaw_pull_hom parL₂ φ fun x y ↦ add_comp x y φ)))
  -- Build the matching `CoverFrame`s `G₁` for `M₁` and `G₂` for `M₂`!
  let idV : (InfinitePlace E × Unit → ℂ) →L[ℂ] (InfinitePlace E × Unit → ℂ) :=
    ContinuousLinearMap.id ℂ (InfinitePlace E × Unit → ℂ)
  have h_lift_2φ (z : InfinitePlace E × Unit → ℂ) :
      atGeneric (O := ℂ) u₁.expMap z ≫ (φ + φ).left = atGeneric (O := ℂ) u₂.expMap ((L_φ + L_φ) z) := by
    have h1 : u₁.expMap z ≫ (φ + φ) = u₂.expMap ((L_φ + L_φ) z) := by
      rw [comp_add, hL_φ, _root_.add_apply, map_add]
    exact congrArg CommaMorphism.left h1
  have h_lift_0₂ (z : InfinitePlace E × Unit → ℂ) :
      atGeneric (O := ℂ) u₁.expMap z ≫ (0 : X₁ ⟶ X₂).left = atGeneric (O := ℂ) u₂.expMap ((0 : _ →L[ℂ] _) z) := by
    have h1 : u₁.expMap z ≫ (0 : X₁ ⟶ X₂) = u₂.expMap 0 := by rw [AddMonObj.comp_zero, map_zero]
    exact congrArg CommaMorphism.left h1
  have h_lift_r (z : InfinitePlace E × Unit → ℂ) :
      atGeneric (O := ℂ) u₁.expMap z ≫ (r • 𝟙 X₁).left = atGeneric (O := ℂ) u₁.expMap (R z) := by
    have h1 : u₁.expMap z ≫ (r • 𝟙 X₁) = u₁.expMap (R z) := by
      rw [ModuleObj.comp_smul, Category.comp_id, hcm₁]
    exact congrArg CommaMorphism.left h1
  have h_lift_r1 (z : InfinitePlace E × Unit → ℂ) :
      atGeneric (O := ℂ) u₁.expMap z ≫ ((r + 1) • 𝟙 X₁).left =
        atGeneric (O := ℂ) u₁.expMap ((R + idV) z) := by
    have h1 : u₁.expMap z ≫ ((r + 1) • 𝟙 X₁) = u₁.expMap ((R + idV) z) := by
      rw [ModuleObj.comp_smul, Category.comp_id, add_smul, one_smul, ← hcm₁,
        _root_.add_apply, ContinuousLinearMap.id_apply, map_add]
    exact congrArg CommaMorphism.left h1
  have h_lift_0₁ (z : InfinitePlace E × Unit → ℂ) :
      atGeneric (O := ℂ) u₁.expMap z ≫ (0 : X₁ ⟶ X₁).left = atGeneric (O := ℂ) u₁.expMap ((0 : _ →L[ℂ] _) z) := by
    have h1 : u₁.expMap z ≫ (0 : X₁ ⟶ X₁) = u₁.expMap 0 := by rw [AddMonObj.comp_zero, map_zero]
    exact congrArg CommaMorphism.left h1
  have h_lift_φ (z : InfinitePlace E × Unit → ℂ) :
      atGeneric (O := ℂ) u₁.expMap z ≫ φ.left = atGeneric (O := ℂ) u₂.expMap (L_φ z) :=
    congrArg CommaMorphism.left (hL_φ z)
  let G₁ : AppellHumbertLine.CoverFrame (atGeneric (O := ℂ) u₁.expMap) M₁ :=
    coverFrameMul (coverFramePullHom F₂ (φ + φ).left (L_φ + L_φ) h_lift_2φ)
      (coverFrameMul (coverFramePullHom F₂ (0 : X₁ ⟶ X₂).left 0 h_lift_0₂)
        (coverFrameMul (coverFramePullHom F₁ (r • 𝟙 X₁).left R h_lift_r) F₁))
  let G₂ : AppellHumbertLine.CoverFrame (atGeneric (O := ℂ) u₁.expMap) M₂ :=
    coverFrameMul (coverFramePullHom F₁ ((r + 1) • 𝟙 X₁).left (R + idV) h_lift_r1)
      (coverFrameMul (coverFramePullHom F₁ (0 : X₁ ⟶ X₁).left 0 h_lift_0₁)
        (coverFrameMul (coverFramePullHom F₂ φ.left L_φ h_lift_φ)
          (coverFramePullHom F₂ φ.left L_φ h_lift_φ)))
  -- Match the automorphy factors of `G₁` and `G₂` on the nose!
  have hmatch : ∀ l ∈ u₁.lattice, ∀ z i j,
      LandsIn (atGeneric (O := ℂ) u₁.expMap z) (M₁.opens i) →
      LandsIn (atGeneric (O := ℂ) u₁.expMap z) (M₂.opens j) →
      G₁.value (z + l) i * G₂.value z j = G₁.value z i * G₂.value (z + l) j := by
    intro l hl z i j hi hj
    obtain ⟨hi1, hi234⟩ := landsIn_inf.mp hi
    obtain ⟨hi2, hi34⟩ := landsIn_inf.mp hi234
    obtain ⟨hi3, hi4⟩ := landsIn_inf.mp hi34
    obtain ⟨hj1, hj234⟩ := landsIn_inf.mp hj
    obtain ⟨hj2, hj34⟩ := landsIn_inf.mp hj234
    obtain ⟨hj3, hj4⟩ := landsIn_inf.mp hj34
    have h2φ_val : F₂.value ((L_φ + L_φ) (z + l)) i.1 =
        χ₂ (L_φ l + L_φ l) * Complex.exp (H (L_φ l + L_φ l) (L_φ z + L_φ z) +
          H (L_φ l + L_φ l) (L_φ l + L_φ l) / 2) * F₂.value ((L_φ + L_φ) z) i.1 := by
      have harg : (L_φ + L_φ) (z + l) = (L_φ + L_φ) z + (L_φ l + L_φ l) := by
        simp [map_add]
      rw [harg]
      exact hF₂ (L_φ l + L_φ l) (u₂.lattice.add_mem (hlat_φ l hl) (hlat_φ l hl)) ((L_φ + L_φ) z) i.1
        (h_lift_2φ z ▸ landsIn_preimage.mp hi1)
    have hR_val : F₁.value (R (z + l)) i.2.2.1 =
        χ₁ (R l) * Complex.exp (H (R l) (R z) + H (R l) (R l) / 2) * F₁.value (R z) i.2.2.1 := by
      rw [map_add]
      exact hF₁ (R l) (hlat_R l hl) (R z) i.2.2.1 (h_lift_r z ▸ landsIn_preimage.mp hi3)
    have h1_val : F₁.value (z + l) i.2.2.2 =
        χ₁ l * Complex.exp (H l z + H l l / 2) * F₁.value z i.2.2.2 :=
      hF₁ l hl z i.2.2.2 hi4
    have hR1_val : F₁.value ((R + idV) (z + l)) j.1 =
        χ₁ (R l + l) * Complex.exp (H (R l + l) (R z + z) + H (R l + l) (R l + l) / 2) *
          F₁.value ((R + idV) z) j.1 := by
      have harg : (R + idV) (z + l) = (R + idV) z + (R l + l) := by
        simp [idV, map_add]
      rw [harg]
      exact hF₁ (R l + l) (u₁.lattice.add_mem (hlat_R l hl) hl) _ j.1
        (h_lift_r1 z ▸ landsIn_preimage.mp hj1)
    have hφ3_val : F₂.value (L_φ (z + l)) j.2.2.1 =
        χ₂ (L_φ l) * Complex.exp (H (L_φ l) (L_φ z) + H (L_φ l) (L_φ l) / 2) * F₂.value (L_φ z) j.2.2.1 := by
      rw [map_add]
      exact hF₂ (L_φ l) (hlat_φ l hl) (L_φ z) j.2.2.1 (h_lift_φ z ▸ landsIn_preimage.mp hj3)
    have hφ4_val : F₂.value (L_φ (z + l)) j.2.2.2 =
        χ₂ (L_φ l) * Complex.exp (H (L_φ l) (L_φ z) + H (L_φ l) (L_φ l) / 2) * F₂.value (L_φ z) j.2.2.2 := by
      rw [map_add]
      exact hF₂ (L_φ l) (hlat_φ l hl) (L_φ z) j.2.2.2 (h_lift_φ z ▸ landsIn_preimage.mp hj4)
    have hχ2_double : χ₂ (L_φ l + L_φ l) = χ₂ (L_φ l) * χ₂ (L_φ l) := by
      have h := hχ₂.semicharacter (L_φ l) (hlat_φ l hl) (L_φ l) (hlat_φ l hl)
      have h0 : H.riemannForm (L_φ l) (L_φ l) = 0 := by
        have hs := hχ₂.sub_eq_riemannForm (u := L_φ l) (v := L_φ l)
        rw [sub_self] at hs
        have hcoeff : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
          mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)) Complex.I_ne_zero
        exact Complex.ofReal_eq_zero.1 ((mul_eq_zero.1 hs.symm).resolve_left hcoeff)
      rw [h0] at h
      simpa using h
    have hχ1_add : χ₁ (R l + l) = χ₁ (R l) * χ₁ l := by
      have h := hχ₁.semicharacter (R l) (hlat_R l hl) l hl
      have h0 : (New.fockForm (InfinitePlace E × Unit)).riemannForm (R l) l = 0 := hR_riem_zero l
      rw [New.riemannForm_swap, h0] at h
      simpa using h
    have hexp_eq :
        (H (L_φ l + L_φ l) (L_φ z + L_φ z) + H (L_φ l + L_φ l) (L_φ l + L_φ l) / 2) +
          (H (R l) (R z) + H (R l) (R l) / 2) + (H l z + H l l / 2) =
        (H (R l + l) (R z + z) + H (R l + l) (R l + l) / 2) +
          (H (L_φ l) (L_φ z) + H (L_φ l) (L_φ l) / 2) + (H (L_φ l) (L_φ z) + H (L_φ l) (L_φ l) / 2) := by
      simp only [map_add, _root_.add_apply]
      rw [hfock l z, hfock l l, ← hH_symm l z, ← hH_symm l l]
      ring
    change (F₂.value ((L_φ + L_φ) (z + l)) i.1 *
        (F₂.value 0 i.2.1 * (F₁.value (R (z + l)) i.2.2.1 * F₁.value (z + l) i.2.2.2))) *
      (F₁.value ((R + idV) z) j.1 *
        (F₁.value 0 j.2.1 * (F₂.value (L_φ z) j.2.2.1 * F₂.value (L_φ z) j.2.2.2))) =
      (F₂.value ((L_φ + L_φ) z) i.1 *
        (F₂.value 0 i.2.1 * (F₁.value (R z) i.2.2.1 * F₁.value z i.2.2.2))) *
      (F₁.value ((R + idV) (z + l)) j.1 *
        (F₁.value 0 j.2.1 * (F₂.value (L_φ (z + l)) j.2.2.1 * F₂.value (L_φ (z + l)) j.2.2.2)))
    rw [h2φ_val, hR_val, h1_val, hR1_val, hφ3_val, hφ4_val, hχ2_double, hχ1_add]
    have hexp_mul :
        Complex.exp (H (L_φ l + L_φ l) (L_φ z + L_φ z) + H (L_φ l + L_φ l) (L_φ l + L_φ l) / 2) *
          Complex.exp (H (R l) (R z) + H (R l) (R l) / 2) * Complex.exp (H l z + H l l / 2) =
        Complex.exp (H (R l + l) (R z + z) + H (R l + l) (R l + l) / 2) *
          Complex.exp (H (L_φ l) (L_φ z) + H (L_φ l) (L_φ l) / 2) *
          Complex.exp (H (L_φ l) (L_φ z) + H (L_φ l) (L_φ l) / 2) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, hexp_eq]
    linear_combination
      (χ₂ (L_φ l) * χ₂ (L_φ l) * χ₁ (R l) * χ₁ l *
        F₂.value ((L_φ + L_φ) z) i.1 * F₂.value 0 i.2.1 * F₁.value (R z) i.2.2.1 * F₁.value z i.2.2.2 *
        F₁.value ((R + idV) z) j.1 * F₁.value 0 j.2.1 *
        F₂.value (L_φ z) j.2.2.1 * F₂.value (L_φ z) j.2.2.2) * hexp_mul
  obtain ⟨w_iso, hw_iso, -⟩ :=
    exists_isomorphism_of_matching_coverFrames u₁ emb₁ parN₁ hpar₁ hpar₂ G₁ G₂ hmatch
  have hM_eq : M₁.picClass = M₂.picClass := LineBundle.picClass_eq_iff.2 ⟨w_iso, hw_iso⟩
  simp only [M₁, M₂, LineBundle.picClass_mul, ← Pic.pull_picClass] at hM_eq
  change L₂.picClass.atPoint (φ + φ) - L₂.picClass.atPoint φ - L₂.picClass.atPoint φ +
      L₂.picClass.atPoint (0 : X₁ ⟶ X₂) =
    L₁.picClass.atPoint (r • 𝟙 X₁ + 𝟙 X₁) - L₁.picClass.atPoint (r • 𝟙 X₁) -
      L₁.picClass.atPoint (𝟙 X₁) + L₁.picClass.atPoint (0 : X₁ ⟶ X₁)
  have hr1_eq : r • 𝟙 X₁ + 𝟙 X₁ = (r + 1) • 𝟙 X₁ := by rw [add_smul, one_smul]
  rw [hr1_eq]
  change L₂.picClass.pull (φ + φ).left - L₂.picClass.pull φ.left - L₂.picClass.pull φ.left +
      L₂.picClass.pull (0 : X₁ ⟶ X₂).left =
    L₁.picClass.pull ((r + 1) • 𝟙 X₁).left - L₁.picClass.pull (r • 𝟙 X₁).left -
      L₁.picClass.pull (𝟙 X₁ : X₁ ⟶ X₁).left + L₁.picClass.pull (0 : X₁ ⟶ X₁).left
  rw [Over.id_left, Pic.pull_id]
  linear_combination (norm := module) hM_eq

/-- **Field-extension descent of the Picard pairing identity from `ℂ` to `F`:**
direct application of `New.Pic.eq_zero_of_pull_field_eq_zero` (`CubeDedekindUniqueness.lean:1031`). -/
theorem picClass_pairing_descend_field
    {F : IntermediateField ℚ ℂ} {O : Type} [Ring O]
    {A_F B_F : Over (Spec (of F))} [IsAbelianScheme A_F] [IsAbelianScheme B_F]
    [ModuleObj O A_F] [ModuleObj O B_F]
    {I_A I_B : Type} {L_A : LineBundle A_F.left I_A} {L_B : LineBundle B_F.left I_B}
    (φ_F : A_F ⟶ B_F) [IsLinear (R := O) φ_F] (r : O)
    {X_A X_B : Over (Spec (of ℂ))} [IsAbelianScheme X_A] [IsAbelianScheme X_B]
    [ModuleObj O X_A] [ModuleObj O X_B]
    {u_A : (Over.map (New.specMap F.val.toRingHom)).obj X_A ⟶ A_F}
    {u_B : (Over.map (New.specMap F.val.toRingHom)).obj X_B ⟶ B_F}
    (hu_A : IsGroupBaseChange (R := O) (New.specMap F.val.toRingHom) u_A)
    (hu_B : IsGroupBaseChange (R := O) (New.specMap F.val.toRingHom) u_B)
    (φ_ℂ : X_A ⟶ X_B) [IsLinear (R := O) φ_ℂ]
    (hφ_bc : u_A ≫ φ_F = (Over.map (New.specMap F.val.toRingHom)).map φ_ℂ ≫ u_B)
    (hℂ : (L_B.pull u_B.left).picClass.pairing (A := X_B) (T := X_A) φ_ℂ φ_ℂ =
      (L_A.pull u_A.left).picClass.pairing (A := X_A) (T := X_A) (r • 𝟙 X_A) (𝟙 X_A)) :
    L_B.picClass.pairing (A := B_F) (T := A_F) φ_F φ_F =
      L_A.picClass.pairing (A := A_F) (T := A_F) (r • 𝟙 A_F) (𝟙 A_F) := by
  have : GeometricallyIntegral A_F.hom := IsAbelianScheme.geometricallyIntegral A_F
  apply sub_eq_zero.1
  refine New.Pic.eq_zero_of_pull_field_eq_zero F.val.toRingHom A_F.hom hu_A.isPullback ?_
  rw [map_sub, sub_eq_zero]
  have h1 : (L_B.picClass.pairing (A := B_F) (T := A_F) φ_F φ_F).pull u_A.left =
      (L_B.pull u_B.left).picClass.pairing (A := X_B) (T := X_A) φ_ℂ φ_ℂ := by
    have h2φ : u_A.left ≫ (φ_F + φ_F).left = (φ_ℂ + φ_ℂ).left ≫ u_B.left := by
      have ha : (Over.map (New.specMap F.val.toRingHom)).map (φ_ℂ + φ_ℂ) ≫ u_B =
          (Over.map (New.specMap F.val.toRingHom)).map φ_ℂ ≫ u_B +
            (Over.map (New.specMap F.val.toRingHom)).map φ_ℂ ≫ u_B :=
        map_add hu_B.pointEquiv φ_ℂ φ_ℂ
      have h : u_A ≫ (φ_F + φ_F) = (Over.map (New.specMap F.val.toRingHom)).map (φ_ℂ + φ_ℂ) ≫ u_B := by
        rw [comp_add, hφ_bc, ← ha]
      exact congrArg CommaMorphism.left h
    have h0 : u_A.left ≫ (0 : A_F ⟶ B_F).left = (0 : X_A ⟶ X_B).left ≫ u_B.left := by
      have h := congrArg CommaMorphism.left
        (show u_A ≫ (0 : A_F ⟶ B_F) = (Over.map (New.specMap F.val.toRingHom)).map (0 : X_A ⟶ X_B) ≫ u_B by
          rw [AddMonObj.comp_zero]
          exact (map_zero hu_B.pointEquiv).symm)
      exact h
    have hφl : u_A.left ≫ φ_F.left = φ_ℂ.left ≫ u_B.left := congrArg CommaMorphism.left hφ_bc
    simp only [Pic.pairing, Pic.atPoint, map_add, map_sub, ← Pic.pull_comp, ← Pic.pull_picClass,
      h2φ, h0, hφl]
  have h2 : (L_A.picClass.pairing (A := A_F) (T := A_F) (r • 𝟙 A_F) (𝟙 A_F)).pull u_A.left =
      (L_A.pull u_A.left).picClass.pairing (A := X_A) (T := X_A) (r • 𝟙 X_A) (𝟙 X_A) := by
    have hsm (c : O) : u_A.left ≫ (c • 𝟙 A_F).left = (c • 𝟙 X_A).left ≫ u_A.left := by
      have h := congrArg CommaMorphism.left
        (show u_A ≫ (c • 𝟙 A_F) = (Over.map (New.specMap F.val.toRingHom)).map (c • 𝟙 X_A) ≫ u_A by
          have hs := map_smul hu_A.pointEquiv c (𝟙 X_A)
          change (Over.map (New.specMap F.val.toRingHom)).map (c • 𝟙 X_A) ≫ u_A =
            c • ((Over.map (New.specMap F.val.toRingHom)).map (𝟙 X_A) ≫ u_A) at hs
          rw [CategoryTheory.Functor.map_id, Category.id_comp] at hs
          rw [hs, ModuleObj.comp_smul, Category.comp_id])
      exact h
    have h0 : u_A.left ≫ (0 : A_F ⟶ A_F).left = (0 : X_A ⟶ X_A).left ≫ u_A.left := by
      have h := congrArg CommaMorphism.left
        (show u_A ≫ (0 : A_F ⟶ A_F) = (Over.map (New.specMap F.val.toRingHom)).map (0 : X_A ⟶ X_A) ≫ u_A by
          rw [AddMonObj.comp_zero]; exact (map_zero hu_A.pointEquiv).symm)
      exact h
    have hr1 : r • 𝟙 A_F + 𝟙 A_F = (r + 1) • 𝟙 A_F := by rw [add_smul, one_smul]
    have hr1' : r • 𝟙 X_A + 𝟙 X_A = (r + 1) • 𝟙 X_A := by rw [add_smul, one_smul]
    simp only [Pic.pairing, Pic.atPoint, hr1, hr1', map_add, map_sub, ← Pic.pull_comp,
      ← Pic.pull_picClass, hsm (r + 1), hsm r, h0, Over.id_left, Category.comp_id, Category.id_comp]
  rw [h1, h2, hℂ]

/-- **Exact squared scale ratio from a CM-similitude Picard pairing identity at ANY embedding
`(η, η')` (generalizing `MarkedPolarizedAverage.scaleRatio_of_polarizedHom` from `q : ℕ` to an
arbitrary totally positive `r : 𝓞 (P.E s)`!):** -/
theorem scaleRatio_of_pairing_cmSimilitude
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ} {TM : ERH.ThetaModel P s}
    (S : MarkedPrincipalCMStage P s TM.K)
    (powers : HasMarkedThetaPowers (E := P.E s) S.principal S.uniformisation)
    {U : S.principal.group.left.Opens} {w : P.Φ s → Γ(S.principal.group.left, U)}
    {m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of TM.K)}
    (hw : letI := S.action; IsLieChart S.principal.group (genericBase TM.K) U w m)
    (dual : ∀ x : P.Φ s → ℂ,
      S.geometricChart.chart.coordinateDeriv w (fun p ↦ TM.s_upper p.1 * x p.1) = x)
    (η η' : TM.K →+* ℂ)
    (f : (Over.pullback (CubicalFibreModel.complexBase η)).obj S.principal.group ⟶
      (Over.pullback (CubicalFibreModel.complexBase η')).obj S.principal.group) [IsAdditive f]
    (r : 𝓞 (P.E s)) (hr_pos : ∀ w_p : P.Φ s, 0 < (Φ w_p (r : P.E s)).re ∧ (Φ w_p (r : P.E s)).im = 0)
    (hpair :
      letI : ModuleObj (𝓞 (P.E s)) S.principal.group := S.action
      (S.principal.line.pull ((Over.mapPullbackAdj (CubicalFibreModel.complexBase η')).counit.app S.principal.group).left).picClass.pairing
        (A := (Over.pullback (CubicalFibreModel.complexBase η')).obj S.principal.group) f f =
      (S.principal.line.pull ((Over.mapPullbackAdj (CubicalFibreModel.complexBase η)).counit.app S.principal.group).left).picClass.pairing
        (A := (Over.pullback (CubicalFibreModel.complexBase η)).obj S.principal.group) (r • 𝟙 _) (𝟙 _))
    (i j : P.Φ s) (a : ℂ)
    (axis : (S.reciprocityPeriods powers hw dual η).val.homTangent η' f (Pi.single i 1) = Pi.single j a) :
    ‖a‖ ^ 2 * ‖(S.reciprocityWeil powers hw dual η').scale j‖ ^ 2 =
      ‖η (ERH.IntrinsicWeil.MarkedPrincipalCMStage.cmEmbedding S hw dual i (r : P.E s))‖ *
        ‖(S.reciprocityWeil powers hw dual η).scale i‖ ^ 2 := by
  let : ModuleObj (𝓞 (P.E s)) S.principal.group := S.action
  let : ModuleObj (𝓞 (P.E s)) (S.principal.model S.parallelogram).group := S.action
  let T := (S.reciprocityPeriods powers hw dual η).val
  let T' := (S.reciprocityPeriods powers hw dual η').val
  let W := S.reciprocityWeil powers hw dual η
  let W' := S.reciprocityWeil powers hw dual η'
  let u := T.uniformisation
  let v := T'.uniformisation
  obtain ⟨Q, expQ : ∀ z, v.expMap (Q z) = u.expMap z ≫ f⟩ :=
    v.universal ((IsAddMonHom.addMonoidHom f _).comp u.expMap) ((u.holomorphicAt 0).comp_hom f.left)
  have hlatQ (l : P.Φ s → ℂ) (hl : l ∈ u.lattice) : Q l ∈ v.lattice := by
    apply (v.eq_zero_iff _).mpr
    rw [expQ, (u.eq_zero_iff _).mp hl, AddMonObj.zero_comp]
  let σ_η := liftToEmbedding TM.K.val.toRingHom η
  let M_r : (P.Φ s → ℂ) →L[ℂ] (P.Φ s → ℂ) :=
    (LinearMap.pi fun p : P.Φ s ↦ (σ_η (Φ p (r : P.E s))) • LinearMap.proj p).toContinuousLinearMap
  have hM_r_exp (z : P.Φ s → ℂ) : u.expMap (M_r z) = r • u.expMap z := by
    let h := isGroupBaseChange_counit (O := 𝓞 (P.E s)) (CubicalFibreModel.complexBase η) (A := S.principal.group)
    apply h.pointEquiv.injective
    apply (cancel_epi (complexBaseIso η).hom).mp
    rw [map_smul, ModuleObj.comp_smul]
    have hMr : M_r z = fun p ↦ σ_η (Φ p (r : P.E s)) * z p := funext fun _ ↦ rfl
    rw [hMr]
    exact T.cm r z
  have hlat_Mr (l : P.Φ s → ℂ) (hl : l ∈ u.lattice) : M_r l ∈ u.lattice := by
    rw [u.eq_zero_iff, hM_r_exp, (u.eq_zero_iff _).1 hl, smul_zero]
  let Y_η := (Over.pullback (CubicalFibreModel.complexBase η)).obj S.principal.group
  let Y_η' := (Over.pullback (CubicalFibreModel.complexBase η')).obj S.principal.group
  obtain ⟨d₁, J₁, N₁, cls₁, gen₁⟩ := powers.conjugateGeneratedPower S.parallelogram η
  obtain ⟨d₂, J₂, N₂, cls₂, gen₂⟩ := powers.conjugateGeneratedPower S.parallelogram η'
  obtain ⟨χ₁, θ₁, ⟨C₁⟩⟩ := W.thetaCoords_lieForm (S.reciprocityPeriods powers hw dual η).property gen₁ cls₁
  obtain ⟨χ₂, θ₂, ⟨C₂⟩⟩ := W'.thetaCoords_lieForm (S.reciprocityPeriods powers hw dual η').property gen₂ cls₂
  let D : ℕ := (d₁ + 1) * (d₂ + 1)
  have hD_pos : 0 < D := Nat.mul_pos (Nat.succ_pos d₁) (Nat.succ_pos d₂)
  let N := N₁.pow (d₂ + 1)
  let N' := N₂.pow (d₁ + 1)
  have hsm₁ : (d₂ + 1) • ((d₁ + 1) • W.lieForm) = D • W.lieForm := by rw [smul_smul, mul_comm]
  have hsm₂ : (d₁ + 1) • ((d₂ + 1) • W'.lieForm) = D • W'.lieForm := by rw [smul_smul]
  let C := C₁.pow (d₂ + 1)
  let C' := C₂.pow (d₁ + 1)
  have hcls : N.picClass = D • (S.principal.line.pull ((Over.mapPullbackAdj (CubicalFibreModel.complexBase η)).counit.app S.principal.group).left).picClass := by
    rw [LineBundle.picClass_pow, cls₁, smul_smul, mul_comm]
  have hcls' : N'.picClass = D • (S.principal.line.pull ((Over.mapPullbackAdj (CubicalFibreModel.complexBase η')).counit.app S.principal.group).left).picClass := by
    rw [LineBundle.picClass_pow, cls₂, smul_smul]
  let f2 : Y_η ⟶ Y_η' := f + f
  let z0₂ : Y_η ⟶ Y_η' := 0
  let z0₁ : Y_η ⟶ Y_η := 0
  let fr : Y_η ⟶ Y_η := r • 𝟙 Y_η
  let fr1 : Y_η ⟶ Y_η := (r + 1) • 𝟙 Y_η
  let M_L := (N'.pull f2.left).mul ((N'.pull z0₂.left).mul ((N.pull fr.left).mul N))
  let M_R := (N.pull fr1.left).mul ((N.pull z0₁.left).mul ((N'.pull f.left).mul (N'.pull f.left)))
  have hM_pic : M_L.picClass = M_R.picClass := by
    simp only [M_L, M_R, LineBundle.picClass_mul, ← Pic.pull_picClass]
    rw [hcls, hcls']
    simp only [map_nsmul]
    have hD_eq := congrArg (D • ·) hpair
    have hr1 : r • 𝟙 Y_η + 𝟙 Y_η = fr1 := by dsimp only [fr1]; rw [add_smul, one_smul]
    simp only [Pic.pairing, Pic.atPoint] at hD_eq
    change D • ((S.principal.line.pull _).picClass.pull f2.left - (S.principal.line.pull _).picClass.pull f.left -
      (S.principal.line.pull _).picClass.pull f.left + (S.principal.line.pull _).picClass.pull z0₂.left) =
      D • ((S.principal.line.pull _).picClass.pull (r • 𝟙 Y_η + 𝟙 Y_η).left -
        (S.principal.line.pull _).picClass.pull fr.left - (S.principal.line.pull _).picClass.pull (𝟙 Y_η : Y_η ⟶ Y_η).left +
        (S.principal.line.pull _).picClass.pull z0₁.left) at hD_eq
    rw [hr1, Over.id_left, Pic.pull_id] at hD_eq
    simp only [smul_add, smul_sub] at hD_eq
    linear_combination (norm := module) hD_eq
  have hC_2f := C'.pull (Q + Q) (f := f2.left)
    (fun z ↦ congrArg Over.Hom.left
      (show v.expMap ((Q + Q) z) = u.expMap z ≫ f2 by
        dsimp only [f2]; rw [comp_add, _root_.add_apply, map_add, expQ]))
    (fun l hl ↦ v.lattice.add_mem (hlatQ l hl) (hlatQ l hl))
  have hC_0₂ := C'.pull (L' := u.lattice) (0 : (P.Φ s → ℂ) →L[ℂ] (P.Φ s → ℂ)) (f := z0₂.left)
    (fun z ↦ congrArg Over.Hom.left
      (show v.expMap ((0 : (P.Φ s → ℂ) →L[ℂ] (P.Φ s → ℂ)) z) = u.expMap z ≫ z0₂ by
        dsimp only [z0₂]; rw [AddMonObj.comp_zero, _root_.zero_apply, map_zero]))
    (fun _ _ ↦ v.lattice.zero_mem)
  have hC_r := C.pull (L' := u.lattice) M_r (f := fr.left)
    (fun z ↦ congrArg Over.Hom.left
      (show u.expMap (M_r z) = u.expMap z ≫ fr by
        dsimp only [fr]; rw [ModuleObj.comp_smul, Category.comp_id, hM_r_exp])) hlat_Mr
  let idP : (P.Φ s → ℂ) →L[ℂ] (P.Φ s → ℂ) := ContinuousLinearMap.id ℂ (P.Φ s → ℂ)
  have hC_r1 := C.pull (L' := u.lattice) (M_r + idP) (f := fr1.left)
    (fun z ↦ congrArg Over.Hom.left
      (show u.expMap ((M_r + idP) z) = u.expMap z ≫ fr1 by
        dsimp only [fr1, idP]
        rw [ModuleObj.comp_smul, Category.comp_id, add_smul, one_smul, ← hM_r_exp,
          _root_.add_apply, ContinuousLinearMap.id_apply, map_add]))
    (fun l hl ↦ u.lattice.add_mem (hlat_Mr l hl) hl)
  have hC_0₁ := C.pull (L' := u.lattice) (0 : (P.Φ s → ℂ) →L[ℂ] (P.Φ s → ℂ)) (f := z0₁.left)
    (fun z ↦ congrArg Over.Hom.left
      (show u.expMap ((0 : (P.Φ s → ℂ) →L[ℂ] (P.Φ s → ℂ)) z) = u.expMap z ≫ z0₁ by
        dsimp only [z0₁]; rw [AddMonObj.comp_zero, _root_.zero_apply, map_zero]))
    (fun _ _ ↦ u.lattice.zero_mem)
  have hC_f := C'.pull Q (f := f.left) (fun z ↦ congrArg Over.Hom.left (expQ z)) hlatQ
  have hCL := hC_2f.mul (hC_0₂.mul (hC_r.mul C))
  have hCR := hC_r1.mul (hC_0₁.mul (hC_f.mul hC_f))
  have hforms := (hCL.riemannForm_eq_of_isFrame hCR (LineBundle.picClass_eq_iff.1 hM_pic).choose_spec
    u.holomorphicAt u.atGeneric_add_of_mem).1
  -- Evaluate at `x = Pi.single i 1` and `y = Complex.I • Pi.single i 1`!
  have hU : LandsIn (markedExpMap (M := S.principal.model S.parallelogram) v 0).left U := by
    rw [map_zero]; exact hw.zero_landsIn (specMap_comp_genericBase η')
  have hjac (z : P.Φ s → ℂ) : T.homTangent η' f z = Q z := funext (T'.coordinateDeriv_lift Q expQ hU z)
  have hQ_i : Q (Pi.single i 1) = Pi.single j a := (hjac (Pi.single i 1)).symm.trans axis
  -- Show `σ_η (Φ i r) = η (cmEmbedding i r)` is a POSITIVE REAL number `lam > 0`!
  have hσ_eq : σ_η (Φ i (r : P.E s)) =
      η (ERH.IntrinsicWeil.MarkedPrincipalCMStage.cmEmbedding S hw dual i (r : P.E s)) :=
    RingHom.congr_fun (liftToEmbedding_comp TM.K.val.toRingHom η)
      (ERH.IntrinsicWeil.MarkedPrincipalCMStage.cmEmbedding S hw dual i (r : P.E s))
  -- Any complex embedding `ψ : P.E s →+* ℂ` sends `r` to a positive real number!
  have hlam_pos : 0 < (σ_η (Φ i (r : P.E s))).re ∧ (σ_η (Φ i (r : P.E s))).im = 0 := by
    let ψ : P.E s →+* ℂ := σ_η.toRingHom.comp (Φ i)
    let w_p : InfinitePlace (P.E s) := InfinitePlace.mk ψ
    rcases (show ψ = Φ w_p ∨ ψ = (starRingEnd ℂ).comp (Φ w_p) from by
      have hmk : InfinitePlace.mk (Φ w_p) = InfinitePlace.mk ψ := mk_Φ w_p
      rcases InfinitePlace.mk_eq_iff.1 hmk with h | h
      · exact Or.inl h.symm
      · exact Or.inr (by
          ext x
          have hx := RingHom.congr_fun h x
          simpa [ComplexEmbedding.conjugate] using hx.symm)) with h | h
    · rw [show σ_η (Φ i (r : P.E s)) = ψ (r : P.E s) from rfl, h]
      exact hr_pos w_p
    · rw [show σ_η (Φ i (r : P.E s)) = ψ (r : P.E s) from rfl, h]
      simp [hr_pos w_p]
  let lam : ℝ := (σ_η (Φ i (r : P.E s))).re
  have hlam_eq : σ_η (Φ i (r : P.E s)) = (lam : ℂ) := Complex.ext rfl (by simp [hlam_pos.2])
  have hlam_norm : ‖η (ERH.IntrinsicWeil.MarkedPrincipalCMStage.cmEmbedding S hw dual i (r : P.E s))‖ = lam := by
    rw [← hσ_eq, hlam_eq, Complex.norm_real, Real.norm_of_nonneg hlam_pos.1.le]
  let x : P.Φ s → ℂ := Pi.single i 1
  have hMr_x : M_r x = lam • x := by
    ext k
    change σ_η (Φ k (r : P.E s)) * x k = (lam : ℂ) * x k
    by_cases hki : k = i
    · subst hki; rw [hlam_eq]
    · simp [x, Pi.single_eq_of_ne hki]
  have hMr_Ix : M_r (Complex.I • x) = lam • (Complex.I • x) := by
    rw [map_smul, hMr_x, smul_comm]
  have hriem_pull (B : RealComplexForm (P.Φ s → ℂ)) (L : (P.Φ s → ℂ) →L[ℂ] (P.Φ s → ℂ))
      (u₁ v₁ : P.Φ s → ℂ) :
      RealComplexForm.riemannForm (B.pullForm L) u₁ v₁ = B.riemannForm (L u₁) (L v₁) := rfl
  have heqn := congrArg (fun B : LinearMap.BilinForm ℝ (P.Φ s → ℂ) ↦ B x (Complex.I • x)) hforms
  rw [hsm₁, hsm₂] at heqn
  dsimp only [idP] at heqn
  simp only [map_add, LinearMap.add_apply, hriem_pull, _root_.add_apply, _root_.zero_apply,
    ContinuousLinearMap.id_apply, map_zero, LinearMap.zero_apply, map_nsmul, LinearMap.smul_apply,
    nsmul_eq_mul, hMr_x, hMr_Ix, smul_add, smul_comm Complex.I lam x, map_smul, smul_eq_mul] at heqn
  have h2D : (2 * (D : ℝ)) ≠ 0 := mul_ne_zero two_ne_zero (Nat.cast_ne_zero.2 hD_pos.ne')
  have hriem : W'.lieForm.riemannForm (Q x) (Complex.I • Q x) =
      lam * W.lieForm.riemannForm x (Complex.I • x) := by
    have hmul : (2 * (D : ℝ)) * W'.lieForm.riemannForm (Q x) (Complex.I • Q x) =
        (2 * (D : ℝ)) * (lam * W.lieForm.riemannForm x (Complex.I • x)) := by
      linear_combination heqn
    exact mul_left_cancel₀ h2D hmul
  rw [hQ_i] at hriem
  have hpi := congrArg (Real.pi * ·) hriem
  rw [W'.lieForm_axis, mul_left_comm Real.pi lam, W.lieForm_axis, ← hlam_norm] at hpi
  simpa using hpi

end PolarizationPairing

/-! ## §6. Unconditional `hμ_const` (`C/END-21`) & Zero-`rows` Endpoint Assembly -/

section UnconditionalConstancy

open scoped Classical MonoidalCategory
open ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel

private lemma withEmbedding_eq_self {E : Type} [Field E] (c : CMType E) :
    c.withEmbedding c.toPlaceEmbedding = c := by
  cases c; rfl

/-- Transport a `WeilData` instance from `WithPlaceEmbedding E pe` to `E` when `pe = c.toPlaceEmbedding`. -/
@[instance_reducible]
def transportWeilData {E : Type} [Field E] [c : CMType E] {pe : PlaceEmbedding E}
    (hpe : pe = c.toPlaceEmbedding) (W : WeilData (WithPlaceEmbedding E pe)) : WeilData E :=
  ((congrArg c.withEmbedding hpe).trans (withEmbedding_eq_self c)) ▸
    (show @WeilData E _ (c.withEmbedding pe) from W)

lemma transportWeilData_realLattice {E : Type} [Field E] [c : CMType E]
    {pe : PlaceEmbedding E} (hpe : pe = c.toPlaceEmbedding)
    (W : WeilData (WithPlaceEmbedding E pe)) :
    (letI := transportWeilData hpe W; realLattice E Unit) =
      (letI := W; realLattice (WithPlaceEmbedding E pe) Unit) := by
  subst hpe
  rcases c with ⟨_, _, _⟩
  rfl

/-- **UNCONDITIONAL GEOMETRIC `hμ_const` (`C/END-21`) ON `MarkedPrincipalCMStage`:**
for EVERY totally real number field `k`, EVERY `P : Parameters k`, EVERY stage `s : ℕ`, EVERY
`S : MarkedPrincipalCMStage P s TM.K` with `powers : HasMarkedThetaPowers`, and EVERY dual
`𝓞 (P.E s)`-Lie-chart `(U, w, m, hw, dual)` with exact integral eigenlines (`h_eig`), the
reciprocity scale table `μ η τ = log ‖(S.reciprocityWeil powers hw dual η).scale τ‖²` satisfies
`avgOverComplexEmbs TM.K (μ · τ₁) = avgOverComplexEmbs TM.K (μ · τ₂)` for ALL `τ₁, τ₂ : P.Φ s` —
with **ZERO `rows`, ZERO `h_cocycle`, ZERO `|Nm(a)|² = q^[L:ℚ]` ASSUMED!!** -/
theorem avgOverComplexEmbs_const_reciprocityWeil
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ} {TM : ERH.ThetaModel P s}
    (S : MarkedPrincipalCMStage P s TM.K)
    (powers : HasMarkedThetaPowers (E := P.E s) S.principal S.uniformisation)
    {U : S.principal.group.left.Opens} {w : P.Φ s → Γ(S.principal.group.left, U)}
    {m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of TM.K)}
    (hw : letI := S.action; IsLieChart S.principal.group (genericBase TM.K) U w m)
    (dual : ∀ x : P.Φ s → ℂ,
      S.geometricChart.chart.coordinateDeriv w (fun p ↦ TM.s_upper p.1 * x p.1) = x)
    (h_eig : ∀ (τ : P.Φ s) (y : TM.K),
      Pi.single τ y ∈ lieLattice S.principal.group w ↔
        y ∈ (algebraMap (𝓞 TM.K) TM.K).range)
    (τ₁ τ₂ : P.Φ s) :
    avgOverComplexEmbs TM.K
        (fun η ↦ Real.log (‖(S.reciprocityWeil powers hw dual η.toRingHom).scale τ₁‖ ^ 2)) =
      avgOverComplexEmbs TM.K
        (fun η ↦ Real.log (‖(S.reciprocityWeil powers hw dual η.toRingHom).scale τ₂‖ ^ 2)) := by
  let : ModuleObj (𝓞 (P.E s)) S.principal.group := S.action
  let : ModuleObj (𝓞 (P.E s)) (S.principal.model S.parallelogram).group := S.action
  let K := TM.K
  let η₀ : K →+* ℂ := K.val.toRingHom
  -- Step 1: Reflex-fixing `σ : ℂ ≃+* ℂ` mapping `Φ τ₁ ↦ Φ τ₂` and fixing the CM type `Φ`!
  obtain ⟨σ, hpe_σ, hperm_σ, hσΦ⟩ := ERH.MarkedCotangent.exists_reflexFixing_placeEquiv_eq P s τ₁ τ₂
  let η₁ : K →+* ℂ := σ.toRingHom.comp η₀
  -- Step 2: Normal closure `K₀ ≥ K`, base varieties `A₀, B₀ / Spec K₀`, and complex fibres `X₁, X₂`!
  obtain ⟨K₀, _, hNormK₀, hKK₀⟩ := exists_normal_sup K
  let σ₀ : K₀ ≃ₐ[ℚ] K₀ := ERH.MarkedCMScaleConstancy.restrictRingEquivToNormal K₀ σ
  let inc₀ : K →+* K₀ := (IntermediateField.inclusion hKK₀).toRingHom
  let inc₁ : K →+* K₀ := σ₀.toRingHom.comp inc₀
  have hK₀_inc₀ : K₀.val.toRingHom.comp inc₀ = η₀ := rfl
  have hK₀_inc₁ : K₀.val.toRingHom.comp inc₁ = η₁ := RingHom.ext fun x ↦ rfl
  let A_gen := (Over.pullback (genericBase K)).obj S.principal.group
  let A₀ := (Over.pullback (New.specMap inc₀)).obj A_gen
  let B₀ := (Over.pullback (New.specMap inc₁)).obj A_gen
  let X₁ := (Over.pullback (CubicalFibreModel.complexBase η₀)).obj S.principal.group
  let X₂ := (Over.pullback (CubicalFibreModel.complexBase η₁)).obj S.principal.group
  let A₀_ℂ := (Over.pullback (New.specMap K₀.val.toRingHom)).obj A₀
  let B₀_ℂ := (Over.pullback (New.specMap K₀.val.toRingHom)).obj B₀
  -- Canonical `𝓞 (P.E s)`-linear isomorphisms `eX₁ : X₁ ≅ A₀_ℂ` and `eX₂ : X₂ ≅ B₀_ℂ`!
  have hbase_A₀ : New.specMap K₀.val.toRingHom ≫ New.specMap inc₀ ≫ genericBase K =
      CubicalFibreModel.complexBase η₀ := by
    rw [← Category.assoc, spMap_comp_eq' hK₀_inc₀]; exact specMap_comp_genericBase η₀
  have hbase_B₀ : New.specMap K₀.val.toRingHom ≫ New.specMap inc₁ ≫ genericBase K =
      CubicalFibreModel.complexBase η₁ := by
    rw [← Category.assoc, spMap_comp_eq' hK₀_inc₁]; exact specMap_comp_genericBase η₁
  obtain ⟨pA₀_comp, hpA₀_comp, hpA₀_fst⟩ := New.ModelDescent.compose_linear_base_changes rfl
    (isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := A_gen) (New.specMap inc₀))
    (isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := S.principal.group) (genericBase K))
  obtain ⟨pB₀_comp, hpB₀_comp, hpB₀_fst⟩ := New.ModelDescent.compose_linear_base_changes rfl
    (isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := A_gen) (New.specMap inc₁))
    (isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := S.principal.group) (genericBase K))
  obtain ⟨pA₀ℂ, hpA₀ℂ, hpA₀ℂ_fst⟩ := New.ModelDescent.compose_linear_base_changes hbase_A₀
    (isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := A₀) (New.specMap K₀.val.toRingHom)) hpA₀_comp
  obtain ⟨pB₀ℂ, hpB₀ℂ, hpB₀ℂ_fst⟩ := New.ModelDescent.compose_linear_base_changes hbase_B₀
    (isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := B₀) (New.specMap K₀.val.toRingHom)) hpB₀_comp
  obtain ⟨eX₁, heX₁_lin, heX₁_eq⟩ := New.ModelDescent.exists_linearIso_over_model
    (isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := S.principal.group) (CubicalFibreModel.complexBase η₀))
    hpA₀ℂ
  obtain ⟨eX₂, heX₂_lin, heX₂_eq⟩ := New.ModelDescent.exists_linearIso_over_model
    (isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := S.principal.group) (CubicalFibreModel.complexBase η₁))
    hpB₀ℂ
  have : IsLinear (R := 𝓞 (P.E s)) eX₁.hom := heX₁_lin
  have : IsLinear (R := 𝓞 (P.E s)) eX₂.hom := heX₂_lin
  -- Step 3: Set up `W₂ : WeilData (P.E s)`, `u₂`, projective embeddings, and `CoverFrame`s on `X₁, X₂`!
  let T₁ := (S.reciprocityPeriods powers hw dual η₁).val
  let W₁_rec := S.reciprocityWeil powers hw dual η₁
  let σ₁ := liftToEmbedding η₀ η₁
  have hσ₁_coeff : σ₁.toRingHom.comp η₀ = σ.toRingHom.comp η₀ := liftToEmbedding_comp η₀ η₁
  have hpe₁ : (CMType.conjBy (E := P.E s) σ₁).toPlaceEmbedding =
      (inferInstance : CMType (P.E s)).toPlaceEmbedding :=
    (conjBy_eq_of_markedCMValues (S.geometricChart.markedCMValues_mem S.cm_marked TM.s_upper hw dual)
      hσ₁_coeff).2.trans hpe_σ
  let W₂_box : PLift (WeilData (P.E s)) := ⟨transportWeilData hpe₁ W₁_rec.weil⟩
  let u₁ : Uniformisation X₁ (InfinitePlace (P.E s) × Unit → ℂ) := S.uniformisation
  let u₂ : Uniformisation X₂ (InfinitePlace (P.E s) × Unit → ℂ) :=
    letI := W₁_rec.weil
    T₁.uniformisation.ofLinearEquiv (T₁.fockCoordinates W₁_rec.correction)
  have hlat₁ : u₁.lattice = (letI := (inferInstance : WeilData (P.E s)); realLattice (P.E s) Unit) := S.lattice
  have hlat₂ : u₂.lattice = (letI := W₂_box.down; realLattice (P.E s) Unit) := by
    rw [transportWeilData_realLattice hpe₁ W₁_rec.weil]
    let := W₁_rec.weil
    exact T₁.fockLattice W₁_rec.correction W₁_rec.ideal
  have hcm₁ : ∀ (a : 𝓞 (P.E s)) z, u₁.expMap (cmActionFock (P.E s) Unit a z) = a • u₁.expMap z :=
    S.uniformisation_cm
  have hcm₂ : ∀ (a : 𝓞 (P.E s)) z, u₂.expMap (cmActionFock (P.E s) Unit a z) = a • u₂.expMap z := by
    intro a z
    let := W₁_rec.weil
    have hΦ : (CMType.conjBy (E := P.E s) σ₁).toPlaceEmbedding.Φ = Φ :=
      congrArg (fun p : PlaceEmbedding (P.E s) ↦ p.Φ) hpe₁
    have hact_eq : cmActionFock (P.E s) Unit a z =
        cmActionFock (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₁).toPlaceEmbedding) Unit a z := by
      ext ⟨w_p, u_p⟩
      change Φ w_p (a : P.E s) * z (w_p, u_p) =
        (CMType.conjBy (E := P.E s) σ₁).toPlaceEmbedding.Φ w_p (a : P.E s) * z (w_p, u_p)
      rw [hΦ]
    rw [hact_eq]
    let h := isGroupBaseChange_counit (O := 𝓞 (P.E s)) (CubicalFibreModel.complexBase η₁) (A := S.principal.group)
    apply h.pointEquiv.injective
    apply (cancel_epi (complexBaseIso η₁).hom).mp
    rw [map_smul, ModuleObj.comp_smul]
    exact T₁.fockCM W₁_rec.correction a z
  -- Projective embeddings `(N₁, emb₁, parN₁)` on `X₁` and `(N₂, emb₂, parN₂)` on `X₂`!
  let π₁ : X₁.left ⟶ S.principal.group.left :=
    ((Over.mapPullbackAdj (CubicalFibreModel.complexBase η₀)).counit.app S.principal.group).left
  let π₂ : X₂.left ⟶ S.principal.group.left :=
    ((Over.mapPullbackAdj (CubicalFibreModel.complexBase η₁)).counit.app S.principal.group).left
  let L₁ := S.principal.line.pull π₁
  let L₂ := S.principal.line.pull π₂
  have hparL₁ : L₁.picClass.ParallelogramLaw (A := X₁) := by
    rw [← Pic.pull_picClass]
    exact (isGroupBaseChange_counit (O := 𝓞 (P.E s)) (CubicalFibreModel.complexBase η₀)
      (A := S.principal.group)).parallelogram_pull _ S.parallelogram
  have hparL₂ : L₂.picClass.ParallelogramLaw (A := X₂) := by
    rw [← Pic.pull_picClass]
    exact (isGroupBaseChange_counit (O := 𝓞 (P.E s)) (CubicalFibreModel.complexBase η₁)
      (A := S.principal.group)).parallelogram_pull _ S.parallelogram
  obtain ⟨_, d_pow, J_pow, _, N₁, hN₁_cls, emb₁, _⟩ := id powers
  have hparN₁ : N₁.picClass.ParallelogramLaw (A := X₁) := by
    intro T x y
    rw [hN₁_cls]
    simpa only [Pic.atPoint, map_nsmul, nsmul_add, smul_comm (2 : ℕ) d_pow] using
      congrArg (d_pow • ·) (hparL₁ x y)
  obtain ⟨f_conj, hH_conj, hfac_conj⟩ :=
    (isGroupBaseChange_counit (O := 𝓞 (P.E s)) (CubicalFibreModel.complexBase η₀)
      (A := S.principal.group)).exists_comparison
      (isGroupBaseChange_counit (O := 𝓞 (P.E s)) (CubicalFibreModel.complexBase η₁)
        (A := S.principal.group))
      (New.specMap σ.toRingHom) (Spec.map_comp _ _).symm
  let N₂ := N₁.pull f_conj.left
  have emb₂ : N₂.IsProjEmbedding X₂.hom :=
    isProjEmbedding_pull_of_isPullback hH_conj.isPullback emb₁
  have hparN₂ : N₂.picClass.ParallelogramLaw (A := X₂) := by
    dsimp only [N₂]
    rw [← Pic.pull_picClass]
    exact hH_conj.parallelogram_pull _ hparN₁
  -- Build `CoverFrame`s `F₁` for `L₁` and `F₂` for `L₂`!
  let C₁ := S.geometricChart.chart
  have hpt₁ (z : InfinitePlace (P.E s) × Unit → ℂ) : atGeneric (O := ℂ) u₁.expMap z ≫ π₁ = C₁.point z := by
    let : ModuleObj ℤ (S.principal.model S.parallelogram).group := New.instModuleObjInt
    exact (complexPointEquiv_left (M := S.principal.model S.parallelogram)
      (isGroupBaseChange_counit (O := ℤ) (CubicalFibreModel.complexBase η₀)) (u₁.expMap z)).symm
  have hlands₁ (z) (i : S.principal.chart) :
      LandsIn (atGeneric (O := ℂ) u₁.expMap z) (L₁.opens i) ↔ LandsIn (C₁.point z) (S.principal.line.opens i) :=
    landsIn_preimage.trans (hpt₁ z ▸ Iff.rfl)
  let F₁ : AppellHumbertLine.CoverFrame (atGeneric (O := ℂ) u₁.expMap) L₁ :=
    { value := C₁.basis
      nonzero := fun z i hi ↦ C₁.nonzero z i ((hlands₁ z i).1 hi)
      analytic := fun z i hi ↦ C₁.analytic z i ((hlands₁ z i).1 hi)
      transition := fun z i j hi hj ↦ by
        change C₁.basis z i * S.principal.line.transition i j _ (atGeneric (O := ℂ) u₁.expMap z ≫ π₁) = _
        rw [hpt₁]; exact C₁.transition z i j ((hlands₁ z i).1 hi) ((hlands₁ z j).1 hj) }
  have hχ₁_ah : IsAppellHumbert (L := u₁.lattice) (New.fockForm (InfinitePlace (P.E s) × Unit))
      (fun l ↦ if hl : l ∈ realLattice (P.E s) Unit then
        ((stdLattice.semichar (finiteImage (mem_realLattice.1 hl).choose) : ℂ)⁻¹) else 1) := by
    have hstd := isAppellHumbert_realLattice (cmActionFock_traceOneStarInt (P.E s) Unit)
    have hlat_rw : u₁.lattice = realLattice (P.E s) Unit := hlat₁
    rw [hlat_rw]
    refine ⟨hstd.re_symm, fun l hl ↦ ?_, fun l hl m hm ↦ ?_⟩
    · obtain ⟨γ, hγ, rfl⟩ := mem_realLattice.1 hl
      have hch : (mem_realLattice.1 hl).choose = γ := injective_realImageHom (mem_realLattice.1 hl).choose_spec.2
      simp only [hl, ↓reduceDIte, hch]
      simpa [canonicalMultiplier_realImage (cmActionFock_traceOneStarInt (P.E s) Unit)] using
        hstd.norm_eq_one (realImage γ) hl
    · obtain ⟨γ₁, hγ₁, rfl⟩ := mem_realLattice.1 hl
      obtain ⟨γ₂, hγ₂, rfl⟩ := mem_realLattice.1 hm
      have hsum_mem : realImage γ₁ + realImage γ₂ ∈ realLattice (P.E s) Unit :=
        (realLattice (P.E s) Unit).add_mem hl hm
      have hch1 : (mem_realLattice.1 hl).choose = γ₁ := injective_realImageHom (mem_realLattice.1 hl).choose_spec.2
      have hch2 : (mem_realLattice.1 hm).choose = γ₂ := injective_realImageHom (mem_realLattice.1 hm).choose_spec.2
      have hch3 : (mem_realLattice.1 hsum_mem).choose = γ₁ + γ₂ :=
        injective_realImageHom ((mem_realLattice.1 hsum_mem).choose_spec.2.trans (map_add realImageHom γ₁ γ₂).symm)
      simp only [hl, hm, hsum_mem, ↓reduceDIte, hch1, hch2, hch3]
      have hsc := hstd.semicharacter (realImage γ₁) hl (realImage γ₂) hm
      have hsum_eq : realImage γ₁ + realImage γ₂ = realImage (γ₁ + γ₂) := (map_add realImageHom γ₁ γ₂).symm
      rw [hsum_eq, canonicalMultiplier_realImage (cmActionFock_traceOneStarInt (P.E s) Unit)] at hsc
      simpa [canonicalMultiplier_realImage (cmActionFock_traceOneStarInt (P.E s) Unit)] using hsc
  have hF₁ : ∀ l ∈ u₁.lattice, ∀ z i, LandsIn (atGeneric (O := ℂ) u₁.expMap z) (L₁.opens i) →
      F₁.value (z + l) i =
        (if hl : l ∈ realLattice (P.E s) Unit then
          ((stdLattice.semichar (finiteImage (mem_realLattice.1 hl).choose) : ℂ)⁻¹) else 1) *
        Complex.exp ((New.fockForm _) l z + (New.fockForm _) l l / 2) * F₁.value z i := by
    intro l hl z i hi
    have hl' : l ∈ realLattice (P.E s) Unit := hlat₁ ▸ hl
    obtain ⟨γ, hγ, rfl⟩ := mem_realLattice.1 hl'
    have hch : (mem_realLattice.1 hl').choose = γ := injective_realImageHom (mem_realLattice.1 hl').choose_spec.2
    simp only [hl', ↓reduceDIte, hch]
    exact C₁.automorphy γ hγ z i ((hlands₁ z i).1 hi)
  obtain ⟨χ₂, F₂_pow, hχ₂_raw, hF₂_raw⟩ := by
    letI := W₁_rec.weil
    exact exists_referenceFrame_of_fibrePairing
      (E := WithPlaceEmbedding (P.E s) (CMType.conjBy σ₁).toPlaceEmbedding)
      u₂ (T₁.fockLattice W₁_rec.correction W₁_rec.ideal)
      hparL₂ (W₁_rec.fibrePairing (S.reciprocityPeriods powers hw dual η₁).property)
  let F₂ : AppellHumbertLine.CoverFrame (atGeneric (O := ℂ) u₂.expMap) L₂ :=
    { value := F₂_pow.value
      nonzero := F₂_pow.unit
      analytic := F₂_pow.analytic
      transition := fun z i j hi hj ↦ by
        have h := F₂_pow.changeChart z i j hi hj
        rwa [pow_one] at h }
  have hχ₂_ah : IsAppellHumbert (L := u₂.lattice) (New.fockForm (InfinitePlace (P.E s) × Unit)) χ₂ := by
    let := W₁_rec.weil
    have hlat_eq : u₂.lattice = realLattice (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₁).toPlaceEmbedding) Unit :=
      T₁.fockLattice W₁_rec.correction W₁_rec.ideal
    rw [hlat_eq]
    exact hχ₂_raw
  have hF₂ : ∀ l ∈ u₂.lattice, ∀ z i, LandsIn (atGeneric (O := ℂ) u₂.expMap z) (L₂.opens i) →
      F₂.value (z + l) i = χ₂ l * Complex.exp ((New.fockForm _) l z + (New.fockForm _) l l / 2) * F₂.value z i := by
    intro l hl z i hi
    let := W₁_rec.weil
    have hl' : l ∈ realLattice (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₁).toPlaceEmbedding) Unit := by
      rwa [← T₁.fockLattice W₁_rec.correction W₁_rec.ideal]
    exact hF₂_raw l hl' z i hi
  -- Step 4: Construct complex `𝓞 (P.E s)`-linear isogeny `φ_X : X₁ ⟶ X₂` and complements!
  obtain ⟨𝔨, h𝔨_ne, r, φ_X, hφ_X_lin, g_X, hg_X_lin, L_φ, hr_star, hr_pos, hr_span,
    hφ_exp, hfock, hφg_X, hgφ_X, hcomp_X⟩ :=
    exists_cm_complex_isogeny_of_same_cmType (inferInstance : WeilData (P.E s)) W₂_box.down
      u₁ u₂ hlat₁ hlat₂ hcm₁ hcm₂ emb₁ hparN₁ emb₂ hparN₂
  have : IsLinear (R := 𝓞 (P.E s)) φ_X := hφ_X_lin
  have : IsLinear (R := 𝓞 (P.E s)) g_X := hg_X_lin
  have h𝔨_pos : 0 < 𝔨.absNorm := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 h𝔨_ne)
  -- Transport `(φ_X, g_X)` to `(A₀)_ℂ ⟶ (B₀)_ℂ`!
  let φ_ℂ : A₀_ℂ ⟶ B₀_ℂ := eX₁.inv ≫ φ_X ≫ eX₂.hom
  let g_ℂ : B₀_ℂ ⟶ A₀_ℂ := eX₂.inv ≫ g_X ≫ eX₁.hom
  have heX₁_inv_lin : IsLinear (R := 𝓞 (P.E s)) eX₁.inv := ⟨fun a ↦ by
    apply (cancel_mono eX₁.hom).1
    rw [Category.assoc, eX₁.inv_hom_id, Category.comp_id, IsLinear.smul_comp, eX₁.inv_hom_id]⟩
  have heX₂_inv_lin : IsLinear (R := 𝓞 (P.E s)) eX₂.inv := ⟨fun a ↦ by
    apply (cancel_mono eX₂.hom).1
    rw [Category.assoc, eX₂.inv_hom_id, Category.comp_id, IsLinear.smul_comp, eX₂.inv_hom_id]⟩
  have hφ_ℂ_lin : IsLinear (R := 𝓞 (P.E s)) φ_ℂ := ⟨fun a ↦ by
    dsimp only [φ_ℂ]
    rw [← Category.assoc, ← Category.assoc, IsLinear.smul_comp, Category.id_comp,
      IsLinear.smul_comp, IsLinear.smul_comp, Category.assoc]⟩
  have hg_ℂ_lin : IsLinear (R := 𝓞 (P.E s)) g_ℂ := ⟨fun a ↦ by
    dsimp only [g_ℂ]
    rw [← Category.assoc, ← Category.assoc, IsLinear.smul_comp, Category.id_comp,
      IsLinear.smul_comp, IsLinear.smul_comp, Category.assoc]⟩
  have hfg_ℂ : φ_ℂ ≫ g_ℂ = 𝔨.absNorm • 𝟙 A₀_ℂ := by
    simp only [φ_ℂ, g_ℂ, Category.assoc, eX₂.hom_inv_id_assoc]
    rw [← Category.assoc φ_X g_X, hφg_X, nsmul_comp, Category.id_comp, comp_nsmul, eX₁.inv_hom_id]
  have hgf_ℂ : g_ℂ ≫ φ_ℂ = 𝔨.absNorm • 𝟙 B₀_ℂ := by
    simp only [φ_ℂ, g_ℂ, Category.assoc, eX₁.hom_inv_id_assoc]
    rw [← Category.assoc g_X φ_X, hgφ_X, nsmul_comp, Category.id_comp, comp_nsmul, eX₂.inv_hom_id]
  -- Step 5: Descend `φ_ℂ` to a finite **NORMAL** extension `F ≥ K₀` with same complex kernel!
  have hsmA₀ : SmoothOfRelativeDimension (Fintype.card (P.Φ s)) A₀.hom := by
    have h1 : SmoothOfRelativeDimension (Fintype.card (P.Φ s)) A_gen.hom :=
      MorphismProperty.of_isPullback
        (isGroupBaseChange_counit (O := 𝓞 (P.E s)) (genericBase K) (A := S.principal.group)).isPullback
        powers.relativeDimension
    exact MorphismProperty.of_isPullback
      (isGroupBaseChange_counit (O := 𝓞 (P.E s)) (New.specMap inc₀) (A := A_gen)).isPullback h1
  obtain ⟨F, _, hNormF, hK₀F, φ_F, hφ_F_lin, g_F, hg_F_lin, e_aut, he_aut_lin,
    u_A, u_B, hu_A, hu_B, hu_A_fst, hu_B_fst, hφg_F, hgφ_F, hφ_F_ℂ⟩ :=
    exists_normal_field_isogeny_same_kernel A₀ B₀ hsmA₀ φ_ℂ g_ℂ h𝔨_pos hfg_ℂ hgf_ℂ
  have : IsLinear (R := 𝓞 (P.E s)) φ_F := hφ_F_lin
  have : IsLinear (R := 𝓞 (P.E s)) g_F := hg_F_lin
  have : IsLinear (R := 𝓞 (P.E s)) e_aut.hom := he_aut_lin
  -- Identify `e_aut` with a CM unit `u_unit : (𝓞 (P.E s))ˣ` on `X₂`!
  let e_X₂ : X₂ ≅ X₂ := eX₂ ≪≫ e_aut ≪≫ eX₂.symm
  have he_X₂_add : IsAddMonHom e_X₂.hom :=
    show IsAddMonHom (eX₂.hom ≫ e_aut.hom ≫ eX₂.inv) from inferInstance
  have he_X₂_lin : IsLinear (R := 𝓞 (P.E s)) e_X₂.hom := ⟨fun a ↦ by
    change (a • 𝟙 X₂) ≫ (eX₂.hom ≫ e_aut.hom ≫ eX₂.inv) = a • (eX₂.hom ≫ e_aut.hom ≫ eX₂.inv)
    rw [← Category.assoc, ← Category.assoc, IsLinear.smul_comp, Category.id_comp,
      IsLinear.smul_comp, IsLinear.smul_comp, Category.assoc]⟩
  obtain ⟨u_unit, hu_unit_eq⟩ := by
    let := W₂_box.down
    exact exists_unit_of_cm_aut u₂ hlat₂ hcm₂ e_X₂
  have he_aut_eq : e_aut.hom = (u_unit : 𝓞 (P.E s)) • 𝟙 B₀_ℂ := by
    have h1 : eX₂.hom ≫ e_aut.hom ≫ eX₂.inv = (u_unit : 𝓞 (P.E s)) • 𝟙 X₂ := hu_unit_eq
    calc e_aut.hom = eX₂.inv ≫ (eX₂.hom ≫ e_aut.hom ≫ eX₂.inv) ≫ eX₂.hom := by
          simp only [Category.assoc, eX₂.inv_hom_id_assoc, eX₂.inv_hom_id, Category.comp_id]
      _ = eX₂.inv ≫ ((u_unit : 𝓞 (P.E s)) • 𝟙 X₂) ≫ eX₂.hom := by rw [h1]
      _ = (u_unit : 𝓞 (P.E s)) • 𝟙 B₀_ℂ := by
          rw [IsLinear.smul_comp, Category.id_comp, ModuleObj.comp_smul, eX₂.inv_hom_id]
  -- Define `r' = u_unit * star u_unit * r`!
  let r' : 𝓞 (P.E s) := (u_unit : 𝓞 (P.E s)) * star (u_unit : 𝓞 (P.E s)) * r
  have hr'_star : star r' = r' := by
    simp only [r', star_mul, star_star, hr_star]; ring
  have hr'_pos (w_p : P.Φ s) : 0 < (Φ w_p (r' : P.E s)).re ∧ (Φ w_p (r' : P.E s)).im = 0 := by
    have hu_ne : Φ w_p ((u_unit : 𝓞 (P.E s)) : P.E s) ≠ 0 :=
      (map_ne_zero (Φ w_p)).2 ((map_ne_zero_iff _ (IsFractionRing.injective (𝓞 (P.E s)) (P.E s))).2 u_unit.ne_zero)
    have hr_re : Φ w_p (r : P.E s) = ((Φ w_p (r : P.E s)).re : ℂ) :=
      Complex.ext rfl (by simp [(hr_pos w_p).2])
    have hprod : Φ w_p (r' : P.E s) =
        (((‖Φ w_p ((u_unit : 𝓞 (P.E s)) : P.E s)‖ ^ 2 * (Φ w_p (r : P.E s)).re) : ℝ) : ℂ) := by
      change Φ w_p (((u_unit : 𝓞 (P.E s)) : P.E s) * star ((u_unit : 𝓞 (P.E s)) : P.E s) * (r : P.E s)) = _
      rw [map_mul, map_mul, map_star_complex (Φ w_p), Complex.star_def,
        Complex.mul_conj', ← Complex.ofReal_pow, hr_re]
      push_cast; rfl
    rw [hprod, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨mul_pos (pow_pos (norm_pos_iff.2 hu_ne) 2) (hr_pos w_p).1, rfl⟩
  have hr'_span : Ideal.span {r'} =
      𝔨 * Ideal.map (ERH.MarkedCMScaleConstancy.starRingEquivO (P.E s)).toRingHom 𝔨 := by
    rw [← hr_span]
    have hu_isUnit : IsUnit ((u_unit : 𝓞 (P.E s)) * star (u_unit : 𝓞 (P.E s))) := by
      refine u_unit.isUnit.mul ?_
      have hst : star (u_unit : 𝓞 (P.E s)) * star ((u_unit⁻¹ : (𝓞 (P.E s))ˣ) : 𝓞 (P.E s)) = 1 := by
        rw [← star_mul, mul_comm, Units.mul_inv, star_one]
      exact isUnit_iff_exists_inv.2 ⟨star ((u_unit⁻¹ : (𝓞 (P.E s))ˣ) : 𝓞 (P.E s)), hst⟩
    exact Ideal.span_singleton_eq_span_singleton.2
      (Associated.symm ⟨hu_isUnit.unit, by change r * ((u_unit : 𝓞 (P.E s)) * star (u_unit : 𝓞 (P.E s))) = r'; dsimp only [r']; ring⟩)
  -- Step 6: Prove the exact polarization pairing identity over `F`!
  let inc_K₀F : K₀ →+* F := (IntermediateField.inclusion hK₀F).toRingHom
  have hKF : K ≤ F := hKK₀.trans hK₀F
  let σ_F : F ≃ₐ[ℚ] F := ERH.MarkedCMScaleConstancy.restrictRingEquivToNormal F σ
  let inc_A : K →+* F := (IntermediateField.inclusion hKF).toRingHom
  let inc_B : K →+* F := σ_F.toRingHom.comp inc_A
  have hinc_A_eq : inc_K₀F.comp inc₀ = inc_A := rfl
  have hinc_B_eq : inc_K₀F.comp inc₁ = inc_B := RingHom.ext fun x ↦ F.val.injective rfl
  let A_F := (Over.pullback (New.specMap inc_K₀F)).obj A₀
  let B_F := (Over.pullback (New.specMap inc_K₀F)).obj B₀
  let π_AF : A_F.left ⟶ S.principal.group.left :=
    pullback.fst A₀.hom (New.specMap inc_K₀F) ≫ pA₀_comp.left
  let π_BF : B_F.left ⟶ S.principal.group.left :=
    pullback.fst B₀.hom (New.specMap inc_K₀F) ≫ pB₀_comp.left
  let L_AF := S.principal.line.pull π_AF
  let L_BF := S.principal.line.pull π_BF
  -- Check `u_A.left ≫ π_AF = pA₀ℂ.left` and `eX₁.hom.left ≫ pA₀ℂ.left = π₁`!
  have hπ_AF_ℂ : eX₁.hom.left ≫ u_A.left ≫ π_AF = π₁ := by
    dsimp only [π_AF]
    rw [← Category.assoc u_A.left, hu_A_fst]
    have h1 : pullback.fst A₀.hom (New.specMap K₀.val.toRingHom) ≫ pA₀_comp.left = pA₀ℂ.left := hpA₀ℂ_fst.symm
    rw [h1]
    exact congrArg CommaMorphism.left heX₁_eq
  have hπ_BF_ℂ : eX₂.hom.left ≫ u_B.left ≫ π_BF = π₂ := by
    dsimp only [π_BF]
    rw [← Category.assoc u_B.left, hu_B_fst]
    have h1 : pullback.fst B₀.hom (New.specMap K₀.val.toRingHom) ≫ pB₀_comp.left = pB₀ℂ.left := hpB₀ℂ_fst.symm
    rw [h1]
    exact congrArg CommaMorphism.left heX₂_eq
  -- Transport `(u_A, u_B)` to `X₁, X₂` and descend `L_BF.picClass.pairing φ_F φ_F = L_AF.picClass.pairing (r' • 𝟙) 𝟙`!
  let u_X₁ : (Over.map (New.specMap F.val.toRingHom)).obj X₁ ⟶ A_F :=
    (Over.map (New.specMap F.val.toRingHom)).map eX₁.hom ≫ u_A
  let u_X₂ : (Over.map (New.specMap F.val.toRingHom)).obj X₂ ⟶ B_F :=
    (Over.map (New.specMap F.val.toRingHom)).map eX₂.hom ≫ u_B
  have hu_X₁ : IsGroupBaseChange (R := 𝓞 (P.E s)) (New.specMap F.val.toRingHom) u_X₁ := by
    refine ⟨?_, fun {Z} ↦ ?_⟩
    · have hsq : IsPullback eX₁.hom.left X₁.hom A₀_ℂ.hom (𝟙 _) :=
        .of_horiz_isIso ⟨by rw [Over.w, Category.comp_id]⟩
      simpa only [u_X₁, Over.comp_left, Over.map_map_left, Category.id_comp] using hsq.paste_horiz hu_A.isPullback
    · have hpe (x : Z ⟶ X₁) : (Over.map (New.specMap F.val.toRingHom)).map x ≫ u_X₁ =
          hu_A.pointEquiv (x ≫ eX₁.hom) := by
        change (Over.map (New.specMap F.val.toRingHom)).map x ≫
            (Over.map (New.specMap F.val.toRingHom)).map eX₁.hom ≫ u_A =
          (Over.map (New.specMap F.val.toRingHom)).map (x ≫ eX₁.hom) ≫ u_A
        rw [CategoryTheory.Functor.map_comp, Category.assoc]
      exact ⟨fun x y ↦ by simp only [hpe, add_comp, map_add],
        fun c x ↦ by simp only [hpe, IsLinear.smul_comp, map_smul]⟩
  have hu_X₂ : IsGroupBaseChange (R := 𝓞 (P.E s)) (New.specMap F.val.toRingHom) u_X₂ := by
    refine ⟨?_, fun {Z} ↦ ?_⟩
    · have hsq : IsPullback eX₂.hom.left X₂.hom B₀_ℂ.hom (𝟙 _) :=
        .of_horiz_isIso ⟨by rw [Over.w, Category.comp_id]⟩
      simpa only [u_X₂, Over.comp_left, Over.map_map_left, Category.id_comp] using hsq.paste_horiz hu_B.isPullback
    · have hpe (x : Z ⟶ X₂) : (Over.map (New.specMap F.val.toRingHom)).map x ≫ u_X₂ =
          hu_B.pointEquiv (x ≫ eX₂.hom) := by
        change (Over.map (New.specMap F.val.toRingHom)).map x ≫
            (Over.map (New.specMap F.val.toRingHom)).map eX₂.hom ≫ u_B =
          (Over.map (New.specMap F.val.toRingHom)).map (x ≫ eX₂.hom) ≫ u_B
        rw [CategoryTheory.Functor.map_comp, Category.assoc]
      exact ⟨fun x y ↦ by simp only [hpe, add_comp, map_add],
        fun c x ↦ by simp only [hpe, IsLinear.smul_comp, map_smul]⟩
  let φ_X' : X₁ ⟶ X₂ := (u_unit : 𝓞 (P.E s)) • φ_X
  have hφ_X'_lin : IsLinear (R := 𝓞 (P.E s)) φ_X' := ⟨fun a ↦ by
    dsimp only [φ_X']
    rw [ModuleObj.comp_smul, IsLinear.smul_comp, Category.id_comp, smul_comm]⟩
  have hφ_X'_bc : u_X₁ ≫ φ_F = (Over.map (New.specMap F.val.toRingHom)).map φ_X' ≫ u_X₂ := by
    dsimp only [u_X₁, u_X₂, φ_X']
    rw [Category.assoc, hφ_F_ℂ, ← Category.assoc, ← CategoryTheory.Functor.map_comp,
      ← Category.assoc ((Over.map (New.specMap F.val.toRingHom)).map _),
      ← CategoryTheory.Functor.map_comp]
    congr 2
    dsimp only [φ_ℂ]
    rw [he_aut_eq, Category.assoc, Category.assoc, eX₁.hom_inv_id_assoc,
      ModuleObj.comp_smul, Category.comp_id, IsLinear.smul_comp, ModuleObj.comp_smul]
  have hpair_F :
      L_BF.picClass.pairing (A := B_F) (T := A_F) φ_F φ_F =
      L_AF.picClass.pairing (A := A_F) (T := A_F) (r' • 𝟙 A_F) (𝟙 A_F) := by
    refine picClass_pairing_descend_field φ_F r' hu_X₁ hu_X₂ φ_X' hφ_X'_bc ?_
    have hL₁_eq : L_AF.pull u_X₁.left = L₁ := by
      dsimp only [L_AF, u_X₁, L₁]
      rw [← LineBundle.pull_comp, ← hπ_AF_ℂ]; rfl
    have hL₂_eq : L_BF.pull u_X₂.left = L₂ := by
      dsimp only [L_BF, u_X₂, L₂]
      rw [← LineBundle.pull_comp, ← hπ_BF_ℂ]; rfl
    rw [hL₁_eq, hL₂_eq]
    let L' : (InfinitePlace (P.E s) × Unit → ℂ) →L[ℂ] (InfinitePlace (P.E s) × Unit → ℂ) :=
      (cmActionFock (P.E s) Unit u_unit).comp L_φ
    refine picClass_pairing_eq_of_fockForm_pull u₁ u₂ hcm₁ emb₁ hparN₁ hparL₁ hparL₂
      hχ₁_ah hχ₂_ah F₁ F₂ hF₁ hF₂ r' hr'_star φ_X' L' ?_ ?_
    · intro z
      change u₁.expMap z ≫ ((u_unit : 𝓞 (P.E s)) • φ_X) = u₂.expMap (cmActionFock (P.E s) Unit u_unit (L_φ z))
      rw [ModuleObj.comp_smul, hφ_exp, hcm₂]
    · intro x y
      have h1 : (New.fockForm (InfinitePlace (P.E s) × Unit))
          (cmActionFock (P.E s) Unit u_unit (L_φ x)) (cmActionFock (P.E s) Unit u_unit (L_φ y)) =
          (New.fockForm (InfinitePlace (P.E s) × Unit))
          (cmActionFock (P.E s) Unit ((u_unit : 𝓞 (P.E s)) * star (u_unit : 𝓞 (P.E s))) (L_φ x)) (L_φ y) := by
        simp only [New.fockForm_apply, dotProduct, Pi.star_apply, cmActionFock_apply]
        refine Finset.sum_congr rfl fun ⟨w_p, i_p⟩ _ ↦ ?_
        rw [show (((u_unit : 𝓞 (P.E s)) * star (u_unit : 𝓞 (P.E s)) : 𝓞 (P.E s)) : P.E s) =
          ((u_unit : 𝓞 (P.E s)) : P.E s) * star ((u_unit : 𝓞 (P.E s)) : P.E s) from rfl,
          map_mul, map_star_complex (Φ w_p), star_mul, star_mul, star_mul, star_star]
        ring
      change (New.fockForm _) (cmActionFock (P.E s) Unit u_unit (L_φ x))
          (cmActionFock (P.E s) Unit u_unit (L_φ y)) = _
      rw [h1]
      have hcomm : cmActionFock (P.E s) Unit ((u_unit : 𝓞 (P.E s)) * star (u_unit : 𝓞 (P.E s))) (L_φ x) =
          L_φ (cmActionFock (P.E s) Unit ((u_unit : 𝓞 (P.E s)) * star (u_unit : 𝓞 (P.E s))) x) := by
        have hdiff (z : InfinitePlace (P.E s) × Unit → ℂ) :
            (cmActionFock (P.E s) Unit ((u_unit : 𝓞 (P.E s)) * star (u_unit : 𝓞 (P.E s))) (L_φ z) -
              L_φ (cmActionFock (P.E s) Unit ((u_unit : 𝓞 (P.E s)) * star (u_unit : 𝓞 (P.E s))) z)) ∈ u₂.lattice := by
          rw [u₂.eq_zero_iff, map_sub, sub_eq_zero, hcm₂, ← hφ_exp, ← hφ_exp, hcm₁, IsLinear.smul_comp]
        -- Direct pointwise equality on `L_φ` (since `L_φ` commutes with `cmActionFock`)!
        have hcont : Continuous (fun z ↦ (⟨cmActionFock (P.E s) Unit ((u_unit : 𝓞 (P.E s)) * star (u_unit : 𝓞 (P.E s))) (L_φ z) -
            L_φ (cmActionFock (P.E s) Unit ((u_unit : 𝓞 (P.E s)) * star (u_unit : 𝓞 (P.E s))) z), hdiff z⟩ : u₂.lattice)) :=
          (((cmActionFock (P.E s) Unit _).comp L_φ) - (L_φ.comp (cmActionFock (P.E s) Unit _))).continuous.subtype_mk hdiff
        let S₀ : Set (InfinitePlace (P.E s) × Unit → ℂ) :=
          (fun z ↦ (⟨_, hdiff z⟩ : u₂.lattice)) ⁻¹' {⟨0, u₂.lattice.zero_mem⟩}
        have huniv : S₀ = Set.univ := (isClopen_iff.1 ((isClopen_discrete _).preimage hcont)).resolve_left
          (Set.Nonempty.ne_empty ⟨0, by simp⟩)
        exact sub_eq_zero.1 (congrArg Subtype.val (huniv ▸ Set.mem_univ x))
      rw [hcomm, hfock]
      congr 2
      ext ⟨w_p, i_p⟩
      simp only [r', cmActionFock_apply]
      change Φ w_p (r : P.E s) * (Φ w_p (((u_unit : 𝓞 (P.E s)) : P.E s) * star ((u_unit : 𝓞 (P.E s)) : P.E s)) *
          x (w_p, i_p)) =
        Φ w_p (((u_unit : 𝓞 (P.E s)) : P.E s) * star ((u_unit : 𝓞 (P.E s)) : P.E s) * (r : P.E s)) * x (w_p, i_p)
      simp only [map_mul]; ring
  -- Step 7: Integral models `A_int, B_int / Spec (𝓞 F)` + exact eigenline tangent ideal `Ideal.span {cO} = Ideal.map (emb_F τ₂) 𝔨`!
  let A_int := (Over.pullback (intBaseOfRingHom inc_A)).obj S.principal.group
  let B_int := (Over.pullback (intBaseOfRingHom inc_B)).obj S.principal.group
  let pA_int : (Over.map (intBaseOfRingHom inc_A)).obj A_int ⟶ S.principal.group :=
    (Over.mapPullbackAdj (intBaseOfRingHom inc_A)).counit.app S.principal.group
  let pB_int : (Over.map (intBaseOfRingHom inc_B)).obj B_int ⟶ S.principal.group :=
    (Over.mapPullbackAdj (intBaseOfRingHom inc_B)).counit.app S.principal.group
  have hbcA_int : IsGroupBaseChange (intBaseOfRingHom inc_A) (R := 𝓞 (P.E s)) pA_int :=
    isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := S.principal.group) (intBaseOfRingHom inc_A)
  have hbcB_int : IsGroupBaseChange (intBaseOfRingHom inc_B) (R := 𝓞 (P.E s)) pB_int :=
    isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := S.principal.group) (intBaseOfRingHom inc_B)
  have hsmA_int : SmoothOfRelativeDimension (Fintype.card (P.Φ s)) A_int.hom :=
    MorphismProperty.of_isPullback hbcA_int.isPullback powers.relativeDimension
  have hsmB_int : SmoothOfRelativeDimension (Fintype.card (P.Φ s)) B_int.hom :=
    MorphismProperty.of_isPullback hbcB_int.isPullback powers.relativeDimension
  let zA := pullChart pA_int w
  let zB := pullChart pB_int w
  have hzA : IsLieChart A_int (genericBase F) (pA_int.left ⁻¹ᵁ U) zA (fun a ↦ (m a).map (ofHom inc_A)) :=
    ERH.MarkedScaleEquivariance.isLieChart_pullChart_ringHom inc_A hbcA_int hw
  have hzB : IsLieChart B_int (genericBase F) (pB_int.left ⁻¹ᵁ U) zB (fun a ↦ (m a).map (ofHom inc_B)) :=
    ERH.MarkedScaleEquivariance.isLieChart_pullChart_ringHom inc_B hbcB_int hw
  have heigA : ∀ c : F, Pi.single τ₂ c ∈ lieLattice A_int zA ↔ c ∈ Set.range (algebraMap (𝓞 F) F) :=
    exact_integral_eigenline_lieLattice_baseChange inc_A hbcA_int powers.relativeDimension hw (h_eig τ₂)
  have heigB : ∀ c : F, Pi.single τ₁ c ∈ lieLattice B_int zB ↔ c ∈ Set.range (algebraMap (𝓞 F) F) :=
    exact_integral_eigenline_lieLattice_baseChange inc_B hbcB_int powers.relativeDimension hw (h_eig τ₁)
  -- Identify `(Over.pullback (genericBase F)).obj A_int ≅ A_F` and `(Over.pullback (genericBase F)).obj B_int ≅ B_F`!
  have hgenA : genericBase F ≫ intBaseOfRingHom inc_A = New.specMap inc_K₀F ≫ New.specMap inc₀ ≫ genericBase K := by
    let : Algebra K F := inc_A.toAlgebra
    have hmap : ringOfIntegersMap inc_A = algebraMap (𝓞 K) (𝓞 F) := by ext x; rfl
    have h1 : genericBase F ≫ intBaseOfRingHom inc_A = New.specMap inc_A ≫ genericBase K := by
      simpa only [intBaseOfRingHom, intBase, hmap] using genericBase_comp_intBase K F
    rw [h1, ← Category.assoc, spMap_comp_eq' hinc_A_eq]
  have hgenB : genericBase F ≫ intBaseOfRingHom inc_B = New.specMap inc_K₀F ≫ New.specMap inc₁ ≫ genericBase K := by
    let : Algebra K F := inc_B.toAlgebra
    have hmap : ringOfIntegersMap inc_B = algebraMap (𝓞 K) (𝓞 F) := by ext x; rfl
    have h1 : genericBase F ≫ intBaseOfRingHom inc_B = New.specMap inc_B ≫ genericBase K := by
      simpa only [intBaseOfRingHom, intBase, hmap] using genericBase_comp_intBase K F
    rw [h1, ← Category.assoc, spMap_comp_eq' hinc_B_eq]
  obtain ⟨qAF, hqAF, hqAF_fst⟩ := New.ModelDescent.compose_linear_base_changes rfl
    (isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := A₀) (New.specMap inc_K₀F)) hpA₀_comp
  obtain ⟨qBF, hqBF, hqBF_fst⟩ := New.ModelDescent.compose_linear_base_changes rfl
    (isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := B₀) (New.specMap inc_K₀F)) hpB₀_comp
  obtain ⟨qAi, hqAi, hqAi_fst⟩ := New.ModelDescent.compose_linear_base_changes hgenA
    (isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := A_int) (genericBase F)) hbcA_int
  obtain ⟨qBi, hqBi, hqBi_fst⟩ := New.ModelDescent.compose_linear_base_changes hgenB
    (isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := B_int) (genericBase F)) hbcB_int
  obtain ⟨eA_int, heA_int_lin, heA_int_eq⟩ := New.ModelDescent.exists_linearIso_over_model hqAi hqAF
  obtain ⟨eB_int, heB_int_lin, heB_int_eq⟩ := New.ModelDescent.exists_linearIso_over_model hqBi hqBF
  have : IsLinear (R := 𝓞 (P.E s)) eA_int.hom := heA_int_lin
  have : IsLinear (R := 𝓞 (P.E s)) eB_int.hom := heB_int_lin
  have heA_int_inv_lin : IsLinear (R := 𝓞 (P.E s)) eA_int.inv := ⟨fun a ↦ by
    apply (cancel_mono eA_int.hom).1
    rw [Category.assoc, eA_int.inv_hom_id, Category.comp_id, IsLinear.smul_comp, eA_int.inv_hom_id]⟩
  have heB_int_inv_lin : IsLinear (R := 𝓞 (P.E s)) eB_int.inv := ⟨fun a ↦ by
    apply (cancel_mono eB_int.hom).1
    rw [Category.assoc, eB_int.inv_hom_id, Category.comp_id, IsLinear.smul_comp, eB_int.inv_hom_id]⟩
  let φ_int : (Over.pullback (genericBase F)).obj A_int ⟶ (Over.pullback (genericBase F)).obj B_int :=
    eA_int.hom ≫ φ_F ≫ eB_int.inv
  let g_int : (Over.pullback (genericBase F)).obj B_int ⟶ (Over.pullback (genericBase F)).obj A_int :=
    eB_int.hom ≫ g_F ≫ eA_int.inv
  have hφ_int_lin : IsLinear (R := 𝓞 (P.E s)) φ_int := ⟨fun a ↦ by
    dsimp only [φ_int]
    rw [← Category.assoc, ← Category.assoc, IsLinear.smul_comp, Category.id_comp,
      IsLinear.smul_comp, IsLinear.smul_comp, Category.assoc]⟩
  have hg_int_lin : IsLinear (R := 𝓞 (P.E s)) g_int := ⟨fun a ↦ by
    dsimp only [g_int]
    rw [← Category.assoc, ← Category.assoc, IsLinear.smul_comp, Category.id_comp,
      IsLinear.smul_comp, IsLinear.smul_comp, Category.assoc]⟩
  have hφg_int : φ_int ≫ g_int = 𝔨.absNorm • 𝟙 _ := by
    simp only [φ_int, g_int, Category.assoc, eB_int.inv_hom_id_assoc]
    rw [← Category.assoc φ_F g_F, hφg_F, nsmul_comp, Category.id_comp, comp_nsmul, eA_int.hom_inv_id]
  -- Diagonal CM matrices on `A_int` and `B_int` match `emb_F τ₂` at `τ₂` (on `A_int`) and `τ₁` (on `B_int`)!
  let emb_K (i : P.Φ s) : P.E s →+* K := ERH.IntrinsicWeil.MarkedPrincipalCMStage.cmEmbedding S hw dual i
  let emb_F (i : P.Φ s) : P.E s →+* F := inc_A.comp (emb_K i)
  have hm_diag (a : 𝓞 (P.E s)) : m a = Matrix.diagonal (fun i ↦ emb_K i (a : P.E s)) :=
    MarkedPrincipalCMStage.cmEmbedding_matrix_eq S hw dual a
  have hinc_B_τ₁ (a : P.E s) : inc_B (emb_K τ₁ a) = emb_F τ₂ a := by
    apply F.val.injective
    change σ (Φ τ₁ a) = Φ τ₂ a
    exact hσΦ a
  have hmA_diag (a : 𝓞 (P.E s)) : ∃ χA : P.Φ s → F,
      (m a).map (ofHom inc_A) = Matrix.diagonal χA ∧ χA τ₂ = emb_F τ₂ (a : P.E s) :=
    ⟨fun i ↦ inc_A (emb_K i (a : P.E s)), by rw [hm_diag a]; ext i j; by_cases h : i = j <;> simp [h], rfl⟩
  have hmB_diag (a : 𝓞 (P.E s)) : ∃ χB : P.Φ s → F,
      (m a).map (ofHom inc_B) = Matrix.diagonal χB ∧ χB τ₁ = emb_F τ₂ (a : P.E s) :=
    ⟨fun i ↦ inc_B (emb_K i (a : P.E s)), by rw [hm_diag a]; ext i j; by_cases h : i = j <;> simp [h],
      hinc_B_τ₁ (a : P.E s)⟩
  have hsepA (j : P.Φ s) (hj : j ≠ τ₂) : ∃ a : 𝓞 (P.E s), ((m a).map (ofHom inc_A)) j j ≠ emb_F τ₂ (a : P.E s) := by
    obtain ⟨a, ha⟩ := New.Arakelov.pairwise_distinct_cmEmb_ringOfIntegers (Equiv.refl (P.Φ s)) (j, ()) (τ₂, ())
      (fun h ↦ hj (congrArg Prod.fst h))
    refine ⟨a, fun heq ↦ ha ?_⟩
    rw [hm_diag a, Matrix.map_apply, Matrix.diagonal_apply_eq] at heq
    have hval := congrArg F.val heq
    exact hval
  have hsepB (j : P.Φ s) (hj : j ≠ τ₁) : ∃ a : 𝓞 (P.E s), ((m a).map (ofHom inc_B)) j j ≠ emb_F τ₂ (a : P.E s) := by
    obtain ⟨a, ha⟩ := New.Arakelov.pairwise_distinct_cmEmb_ringOfIntegers (Equiv.refl (P.Φ s)) (j, ()) (τ₁, ())
      (fun h ↦ hj (congrArg Prod.fst h))
    refine ⟨a, fun heq ↦ ha ?_⟩
    rw [hm_diag a, Matrix.map_apply, Matrix.diagonal_apply_eq] at heq
    have hval := congrArg F.val heq
    have hval' : σ (Φ j (a : P.E s)) = σ (Φ τ₁ (a : P.E s)) := by
      rw [hσΦ]
      exact hval
    exact σ.injective hval'
  -- Extract diagonal eigenline multiplier `c_φ : F` (`c_φ ≠ 0`) of `φ_int`!
  let hpAi := isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := A_int) (genericBase F)
  let hpBi := isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := B_int) (genericBase F)
  let v_φ := genHomTangentMap hpAi hpBi φ_int zB hzA (genDualBase_eq F) (Pi.single τ₂ 1)
  let c_φ : F := v_φ τ₁
  have hφ_tan : genHomTangentMap hpAi hpBi φ_int zB hzA (genDualBase_eq F) (Pi.single τ₂ 1) =
      Pi.single τ₁ c_φ := by
    funext j
    by_cases hj : j = τ₁
    · subst hj; simp [c_φ, v_φ]
    · simp only [Pi.single_eq_of_ne hj]
      obtain ⟨a, ha⟩ := hsepB j hj
      obtain ⟨χA, hχA_eq, hχA_τ₂⟩ := hmA_diag a
      obtain ⟨χB, hχB_eq, _⟩ := hmB_diag a
      have hmul := genHomTangentMap_mulVec_of_isLinear hpAi hpBi φ_int hzA hzB a (Pi.single τ₂ 1)
      have hL : ((m a).map (ofHom inc_A)).mulVec (Pi.single τ₂ (1 : F)) =
          emb_F τ₂ (a : P.E s) • Pi.single τ₂ 1 := by
        ext k; rw [hχA_eq, Matrix.mulVec_diagonal]
        by_cases hkt : k = τ₂
        · subst hkt; simp [hχA_τ₂]
        · simp [Pi.single_eq_of_ne hkt]
      have h_eq := congrFun hmul j
      rw [hL, show genHomTangentMap hpAi hpBi φ_int zB hzA (genDualBase_eq F)
          (emb_F τ₂ (a : P.E s) • Pi.single τ₂ 1) = emb_F τ₂ (a : P.E s) • v_φ from
          genHomTangentMap_smul hpAi hpBi φ_int hzA hzB (genDualBase_eq F) _ _,
        hχB_eq, Matrix.mulVec_diagonal] at h_eq
      have hne : χB j ≠ emb_F τ₂ (a : P.E s) := fun heq ↦ ha (by rw [hχB_eq, Matrix.diagonal_apply_eq]; exact heq)
      have h_eq' : emb_F τ₂ (a : P.E s) * v_φ j = χB j * v_φ j := h_eq
      have hsub : (χB j - emb_F τ₂ (a : P.E s)) * v_φ j = 0 := by linear_combination -h_eq'
      exact (mul_eq_zero.1 hsub).resolve_left (sub_ne_zero.2 hne)
  have hc_φ_ne : c_φ ≠ 0 := by
    intro h0
    have hcomp := genHomTangentMap_comp hpAi hpBi hpAi (z'' := zA) φ_int g_int hzA hzB (Pi.single τ₂ 1)
    have hsm_eq : φ_int ≫ g_int = (𝔨.absNorm : 𝓞 (P.E s)) • 𝟙 _ := by
      rw [Nat.cast_smul_eq_nsmul]; exact hφg_int
    rw [genHomTangentMap_congr hpAi hpAi hsm_eq zA hzA (genDualBase_eq F) (Pi.single τ₂ 1),
      genHomTangentMap_smul_id hpAi (𝔨.absNorm : 𝓞 (P.E s)) hzA, hφ_tan, h0, Pi.single_zero] at hcomp
    have h0' : genHomTangentMap hpBi hpAi g_int zA hzB (genDualBase_eq F) 0 = 0 :=
      (genHomTangentMapₗ hpBi hpAi g_int zA hzB hzA (genDualBase_eq F)).map_zero
    rw [h0'] at hcomp
    obtain ⟨χA, hχA_eq, hχA_τ₂⟩ := hmA_diag (𝔨.absNorm : 𝓞 (P.E s))
    have hi₂ := congrFun hcomp τ₂
    rw [hχA_eq, Matrix.mulVec_diagonal, Pi.single_eq_same, mul_one, hχA_τ₂,
      show ((𝔨.absNorm : 𝓞 (P.E s)) : P.E s) = (𝔨.absNorm : P.E s) from map_natCast _ _,
      map_natCast] at hi₂
    exact (Nat.cast_ne_zero.2 h𝔨_pos.ne') hi₂
  -- Apply `span_genHomTangent_eq_map_kernelIdeal` to get `cO : 𝓞 F` with `Ideal.span {cO} = Ideal.map (emb_F τ₂) 𝔨`!
  have h_comp_int : ∀ p : ℕ, p.Prime →
      ∃ (𝔮 : Ideal (𝓞 (P.E s))) (α : 𝓞 (P.E s)) (F' : IntermediateField ℚ ℂ) (_ : NumberField F') (hFF' : F ≤ F'),
        let inc := (IntermediateField.inclusion hFF').toRingHom
        let A_F' := (Over.pullback (New.specMap inc)).obj ((Over.pullback (genericBase F)).obj A_int)
        let B_F' := (Over.pullback (New.specMap inc)).obj ((Over.pullback (genericBase F)).obj B_int)
        ∃ (φ' : A_F' ⟶ B_F') (_ : IsLinear (R := 𝓞 (P.E s)) φ')
          (ψ' : B_F' ⟶ A_F') (_ : IsLinear (R := 𝓞 (P.E s)) ψ')
          (ψ'' : A_F' ⟶ B_F') (_ : IsLinear (R := 𝓞 (P.E s)) ψ''),
          p.Coprime 𝔮.absNorm ∧ α ≠ 0 ∧ 𝔨 * 𝔮 = Ideal.span {α} ∧
          (isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := (Over.pullback (genericBase F)).obj A_int)
            (New.specMap inc)).pointEquiv.toFun (𝟙 A_F') ≫ φ_int =
            (Over.map (New.specMap inc)).map φ' ≫
              (isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := (Over.pullback (genericBase F)).obj B_int)
                (New.specMap inc)).pointEquiv.toFun (𝟙 B_F') ∧
          φ' ≫ ψ' = α • 𝟙 A_F' ∧ ψ' ≫ ψ'' = (𝔮.absNorm : 𝓞 (P.E s)) • 𝟙 B_F' := by
    intro p hp
    obtain ⟨𝔮, α, ψ_X, hψ_X_lin, ψ'_X, hψ'_X_lin, hcop, hα_ne, h𝔨𝔮, hφψ_X, hψψ'_X⟩ := hcomp_X p hp
    have : IsLinear (R := 𝓞 (P.E s)) ψ_X := hψ_X_lin
    have : IsLinear (R := 𝓞 (P.E s)) ψ'_X := hψ'_X_lin
    let ψ_X' : X₂ ⟶ X₁ := ((u_unit⁻¹ : (𝓞 (P.E s))ˣ) : 𝓞 (P.E s)) • ψ_X
    let ψ'_X' : X₁ ⟶ X₂ := (u_unit : 𝓞 (P.E s)) • ψ'_X
    have hψ_X'_lin : IsLinear (R := 𝓞 (P.E s)) ψ_X' := ⟨fun a ↦ by
      dsimp only [ψ_X']
      rw [ModuleObj.comp_smul, IsLinear.smul_comp, Category.id_comp, smul_comm]⟩
    have hψ'_X'_lin : IsLinear (R := 𝓞 (P.E s)) ψ'_X' := ⟨fun a ↦ by
      dsimp only [ψ'_X']
      rw [ModuleObj.comp_smul, IsLinear.smul_comp, Category.id_comp, smul_comm]⟩
    have hφψ_X' : φ_X' ≫ ψ_X' = α • 𝟙 X₁ := by
      dsimp only [φ_X', ψ_X']
      rw [ModuleObj.comp_smul, IsLinear.smul_comp, smul_smul, Units.inv_mul, one_smul, hφψ_X]
    have hψψ'_X' : ψ_X' ≫ ψ'_X' = (𝔮.absNorm : 𝓞 (P.E s)) • 𝟙 X₂ := by
      dsimp only [ψ_X', ψ'_X']
      rw [ModuleObj.comp_smul, IsLinear.smul_comp, smul_smul, Units.mul_inv, one_smul, hψψ'_X]
    -- Transport `(u_X₁, u_X₂)` to `(Over.pullback (genericBase F)).obj A_int` and `B_int` via `eA_int, eB_int`!
    let u_Ai : (Over.map (New.specMap F.val.toRingHom)).obj X₁ ⟶ (Over.pullback (genericBase F)).obj A_int :=
      u_X₁ ≫ eA_int.inv
    let u_Bi : (Over.map (New.specMap F.val.toRingHom)).obj X₂ ⟶ (Over.pullback (genericBase F)).obj B_int :=
      u_X₂ ≫ eB_int.inv
    have : IsLinear (R := 𝓞 (P.E s)) eA_int.symm.hom := heA_int_inv_lin
    have : IsLinear (R := 𝓞 (P.E s)) eB_int.symm.hom := heB_int_inv_lin
    have hu_Ai : IsGroupBaseChange (R := 𝓞 (P.E s)) (New.specMap F.val.toRingHom) u_Ai :=
      New.ModelDescent.transport_linear_base_change hu_X₁ eA_int.symm
    have hu_Bi : IsGroupBaseChange (R := 𝓞 (P.E s)) (New.specMap F.val.toRingHom) u_Bi :=
      New.ModelDescent.transport_linear_base_change hu_X₂ eB_int.symm
    have hφ_int_bc : u_Ai ≫ φ_int = (Over.map (New.specMap F.val.toRingHom)).map φ_X' ≫ u_Bi := by
      dsimp only [u_Ai, u_Bi, φ_int]
      rw [Category.assoc, eA_int.inv_hom_id_assoc, ← Category.assoc, hφ_X'_bc, Category.assoc]
    obtain ⟨F', _, hFF', φ', hφ'_lin, ψ', hψ'_lin, ψ'', hψ''_lin, hφ'_base, hφψ', hψψ''⟩ :=
      exists_field_complementary_isogenies _ _ φ_int hu_Ai hu_Bi φ_X' hφ_int_bc ψ_X' ψ'_X' hφψ_X' hψψ'_X'
    exact ⟨𝔮, α, F', inferInstance, hFF', φ', hφ'_lin, ψ', hψ'_lin, ψ'', hψ''_lin,
      hcop, hα_ne, h𝔨𝔮, hφ'_base, hφψ', hψψ''⟩
  obtain ⟨cO, hcO, hcO_span⟩ := span_genHomTangent_eq_map_kernelIdeal hsmA_int hsmB_int hzA hzB
    τ₂ τ₁ (emb_F τ₂) hmA_diag hmB_diag hsepA hsepB heigA heigB φ_int c_φ hc_φ_ne hφ_tan h𝔨_ne h_comp_int
  -- Step 8: Pull back `φ_F` and `hpair_F` to EVERY `emb : F →ₐ[ℚ] ℂ`, extract scale ratio, and average!
  let t₀ (η : K →ₐ[ℚ] ℂ) (τ : P.Φ s) : ℂ := (S.reciprocityWeil powers hw dual η.toRingHom).scale τ
  have ht₀_ne (η : K →ₐ[ℚ] ℂ) (τ : P.Φ s) : t₀ η τ ≠ 0 := by
    let W_η := S.reciprocityWeil powers hw dual η.toRingHom
    let := W_η.weil
    exact inv_ne_zero (mul_ne_zero (mul_ne_zero ((S.reciprocityPeriods powers hw dual η.toRingHom).val.vector_ne τ)
      ((map_ne_zero _).mpr ((map_ne_zero _).mpr W_η.correction.ne_zero))) (scaleIdele_fst_ne_zero _))
  have hscale_emb (emb : F →ₐ[ℚ] ℂ) :
      ‖emb (cO : F)‖ ^ 2 * ‖t₀ ((emb.comp σ_F.toAlgHom).comp (IntermediateField.inclusion hKF)) τ₁‖ ^ 2 =
        ‖emb (emb_F τ₂ (r' : P.E s))‖ * ‖t₀ (emb.comp (IntermediateField.inclusion hKF)) τ₂‖ ^ 2 := by
    let η : K →+* ℂ := (emb.comp (IntermediateField.inclusion hKF)).toRingHom
    let η' : K →+* ℂ := ((emb.comp σ_F.toAlgHom).comp (IntermediateField.inclusion hKF)).toRingHom
    have hη_eq : emb.toRingHom.comp inc_A = η := rfl
    have hη'_eq : emb.toRingHom.comp inc_B = η' := rfl
    let Y_η := (Over.pullback (CubicalFibreModel.complexBase η)).obj S.principal.group
    let Y_η' := (Over.pullback (CubicalFibreModel.complexBase η')).obj S.principal.group
    -- Base-change `A_int ⟶ S.principal.group` and `B_int ⟶ S.principal.group` along `emb`!
    have hbc_η : CubicalFibreModel.complexBase emb.toRingHom ≫ intBaseOfRingHom inc_A =
        CubicalFibreModel.complexBase η := by
      simp only [CubicalFibreModel.complexBase, intBaseOfRingHom, New.specMap, ← Spec.map_comp,
        ← CommRingCat.ofHom_comp]
      exact congrArg (fun f ↦ Spec.map (CommRingCat.ofHom f)) (RingHom.ext fun _ ↦ rfl)
    have hbc_η' : CubicalFibreModel.complexBase emb.toRingHom ≫ intBaseOfRingHom inc_B =
        CubicalFibreModel.complexBase η' := by
      simp only [CubicalFibreModel.complexBase, intBaseOfRingHom, New.specMap, ← Spec.map_comp,
        ← CommRingCat.ofHom_comp]
      exact congrArg (fun f ↦ Spec.map (CommRingCat.ofHom f)) (RingHom.ext fun _ ↦ rfl)
    obtain ⟨p_η, hp_η, hp_η_fst⟩ := New.ModelDescent.factor_linear_base_change
      (CubicalFibreModel.complexBase emb.toRingHom) (intBaseOfRingHom inc_A) hbc_η
      (isGroupBaseChange_counit (O := 𝓞 (P.E s)) (CubicalFibreModel.complexBase η) (A := S.principal.group))
    obtain ⟨p_η', hp_η', hp_η'_fst⟩ := New.ModelDescent.factor_linear_base_change
      (CubicalFibreModel.complexBase emb.toRingHom) (intBaseOfRingHom inc_B) hbc_η'
      (isGroupBaseChange_counit (O := 𝓞 (P.E s)) (CubicalFibreModel.complexBase η') (A := S.principal.group))
    -- Factor `p_η` and `p_η'` through the generic fibres `(Over.pullback (genericBase F)).obj A_int/B_int`!
    obtain ⟨p_η_gen, hp_η_gen, hp_η_gen_fst⟩ := New.ModelDescent.factor_linear_base_change
      (New.specMap emb.toRingHom) (genericBase F) (specMap_comp_genericBase emb.toRingHom) hp_η
    obtain ⟨p_η'_gen, hp_η'_gen, hp_η'_gen_fst⟩ := New.ModelDescent.factor_linear_base_change
      (New.specMap emb.toRingHom) (genericBase F) (specMap_comp_genericBase emb.toRingHom) hp_η'
    obtain ⟨f_emb, hf_emb_lin, hf_emb_eq⟩ := pullback_single_hom hp_η_gen hp_η'_gen φ_int
    have : IsLinear (R := 𝓞 (P.E s)) f_emb := hf_emb_lin
    -- Compute `homTangent η' f_emb (Pi.single τ₂ 1) = Pi.single τ₁ (emb c_φ)` via §1 `fderiv_chart_genHomPush_eq_mulVec`!
    have haxis : (S.reciprocityPeriods powers hw dual η).val.homTangent η' f_emb (Pi.single τ₂ 1) =
        Pi.single τ₁ (emb (cO : F)) := by
      let T_η := (S.reciprocityPeriods powers hw dual η).val
      let T_η' := (S.reciprocityPeriods powers hw dual η').val
      let e_A : (P.Φ s → ℂ) →+ (Over.mk (New.Arakelov.complexBase emb.toRingHom) ⟶ A_int) :=
        (hp_η.pushAddEquiv rfl).toAddMonoidHom.comp T_η.uniformisation.expMap
      have he_A_hol : HolomorphicAt (fun v ↦ (e_A v).left) 0 := by
        have hcomp : (fun v ↦ (e_A v).left) = fun v ↦ atGeneric T_η.uniformisation.expMap v ≫ p_η.left :=
          funext fun _ ↦ rfl
        rw [hcomp]
        exact (T_η.uniformisation.holomorphicAt 0).comp_hom p_η.left
      have hchain := fderiv_chart_genHomPush_eq_mulVec hpAi hpBi φ_int hzA hzB emb.toRingHom e_A he_A_hol
        (Pi.single τ₂ 1)
      have hgen_push_eq (v : P.Φ s → ℂ) :
          (genHomPush hpAi hpBi φ_int (specMap_comp_genericBase emb.toRingHom) (e_A v)).left ≫ pB_int.left =
            (T_η.uniformisation.expMap v ≫ f_emb).left ≫
              ((Over.mapPullbackAdj (CubicalFibreModel.complexBase η')).counit.app S.principal.group).left := by
        have hl : (hpAi.pushAddEquiv (specMap_comp_genericBase emb.toRingHom)).symm (e_A v) =
            pushPoint p_η_gen rfl (T_η.uniformisation.expMap v) := by
          apply (hpAi.pushAddEquiv (specMap_comp_genericBase emb.toRingHom)).injective
          rw [AddEquiv.apply_symm_apply]
          ext1
          change (T_η.uniformisation.expMap v).left ≫ p_η.left =
            ((T_η.uniformisation.expMap v).left ≫ p_η_gen.left) ≫
              ((Over.mapPullbackAdj (genericBase F)).counit.app A_int).left
          rw [Category.assoc]; exact (congrArg ((T_η.uniformisation.expMap v).left ≫ ·) hp_η_gen_fst).symm
        change (((hpAi.pushAddEquiv _).symm (e_A v) ≫ φ_int).left ≫
            ((Over.mapPullbackAdj (genericBase F)).counit.app B_int).left) ≫ pB_int.left = _
        rw [hl]
        change ((((T_η.uniformisation.expMap v).left ≫ p_η_gen.left) ≫ φ_int.left) ≫
            ((Over.mapPullbackAdj (genericBase F)).counit.app B_int).left) ≫ pB_int.left =
          ((T_η.uniformisation.expMap v).left ≫ f_emb.left) ≫
            ((Over.mapPullbackAdj (CubicalFibreModel.complexBase η')).counit.app S.principal.group).left
        have heq : p_η_gen.left ≫ φ_int.left = f_emb.left ≫ p_η'_gen.left :=
          congrArg CommaMorphism.left hf_emb_eq
        have h2 : p_η'_gen.left ≫ ((Over.mapPullbackAdj (genericBase F)).counit.app B_int).left = p_η'.left :=
          hp_η'_gen_fst
        have h3 : p_η'.left ≫ pB_int.left =
            ((Over.mapPullbackAdj (CubicalFibreModel.complexBase η')).counit.app S.principal.group).left :=
          hp_η'_fst
        rw [Category.assoc (T_η.uniformisation.expMap v).left, heq, ← Category.assoc (T_η.uniformisation.expMap v).left,
          Category.assoc, Category.assoc, ← Category.assoc p_η'_gen.left, h2, h3]
      have hLHS (j : P.Φ s) :
          fderiv ℂ (fun v ↦ PointFn.ofSection (zB j) (of ℂ)
            (genHomPush hpAi hpBi φ_int (specMap_comp_genericBase emb.toRingHom) (e_A v)).left) 0 (Pi.single τ₂ 1) =
          T_η.homTangent η' f_emb (Pi.single τ₂ 1) j := by
        have hfun : (fun v ↦ PointFn.ofSection (zB j) (of ℂ)
              (genHomPush hpAi hpBi φ_int (specMap_comp_genericBase emb.toRingHom) (e_A v)).left) =
            fun v ↦ PointFn.ofSection (w j) (of ℂ)
              ((T_η.uniformisation.expMap v ≫ f_emb).left ≫
                ((Over.mapPullbackAdj (CubicalFibreModel.complexBase η')).counit.app S.principal.group).left) := by
          funext v
          rw [ofSection_pull (p := pB_int) (w j), hgen_push_eq v]
        rw [hfun]; rfl
      have hsrc (k : P.Φ s) :
          fderiv ℂ (fun v ↦ PointFn.ofSection (zA k) (of ℂ) (e_A v).left) 0 (Pi.single τ₂ 1) =
            (Pi.single τ₂ (1 : ℂ) : P.Φ s → ℂ) k := by
        have hfun : (fun v ↦ PointFn.ofSection (zA k) (of ℂ) (e_A v).left) =
            fun v ↦ PointFn.ofSection (w k) (of ℂ)
              ((markedExpMap (M := S.principal.model S.parallelogram) T_η.uniformisation v).left) := by
          funext v
          rw [ofSection_pull (p := pA_int) (w k)]
          have hl : (e_A v).left ≫ pA_int.left =
              (markedExpMap (M := S.principal.model S.parallelogram) T_η.uniformisation v).left := by
            let : ModuleObj ℤ (S.principal.model S.parallelogram).group := New.instModuleObjInt
            change ((T_η.uniformisation.expMap v).left ≫ p_η.left) ≫ pA_int.left = _
            have hp_η_fst' : p_η.left ≫ pA_int.left =
                ((Over.mapPullbackAdj (CubicalFibreModel.complexBase η)).counit.app S.principal.group).left :=
              hp_η_fst
            rw [Category.assoc, hp_η_fst']
            exact (complexPointEquiv_left (M := S.principal.model S.parallelogram)
              (isGroupBaseChange_counit (O := ℤ) (CubicalFibreModel.complexBase η)) _).symm
          rw [hl]
        rw [hfun]
        have hd := congrFun (T_η.deriv (Pi.single τ₂ 1)) k
        rw [Matrix.one_mulVec] at hd
        exact hd
      funext j
      rw [← hLHS j, congrFun hchain j]
      simp only [hsrc, Matrix.mulVec, dotProduct, Matrix.map_apply, LinearMap.toMatrix'_apply]
      rw [Finset.sum_eq_single τ₂]
      · simp only [Pi.single_eq_same, mul_one]
        change emb (genHomTangentMap hpAi hpBi φ_int zB hzA (genDualBase_eq F) (Pi.single τ₂ 1) j) = _
        rw [hφ_tan, ← hcO]
        by_cases hj : j = τ₁ <;> simp [hj]
      · intro k _ hkt; simp [Pi.single_eq_of_ne hkt]
      · intro h; exact absurd (Finset.mem_univ τ₂) h
    -- Pull `hpair_F` along `emb` to `Y_η`!
    have hpair_emb :
        (S.principal.line.pull ((Over.mapPullbackAdj (CubicalFibreModel.complexBase η')).counit.app S.principal.group).left).picClass.pairing
          (A := Y_η') f_emb f_emb =
        (S.principal.line.pull ((Over.mapPullbackAdj (CubicalFibreModel.complexBase η)).counit.app S.principal.group).left).picClass.pairing
          (A := Y_η) (r' • 𝟙 Y_η) (𝟙 Y_η) := by
      -- Map `p_η_gen ≫ eA_int.hom : (Over.map (specMap emb)).obj Y_η ⟶ A_F` and `p_η'_gen ≫ eB_int.hom : ... ⟶ B_F`!
      let v_A : (Over.map (New.specMap emb.toRingHom)).obj Y_η ⟶ A_F := p_η_gen ≫ eA_int.hom
      let v_B : (Over.map (New.specMap emb.toRingHom)).obj Y_η' ⟶ B_F := p_η'_gen ≫ eB_int.hom
      have hv_A_bc : IsGroupBaseChange (R := 𝓞 (P.E s)) (New.specMap emb.toRingHom) v_A :=
        New.ModelDescent.transport_linear_base_change hp_η_gen eA_int
      have hv_B_bc : IsGroupBaseChange (R := 𝓞 (P.E s)) (New.specMap emb.toRingHom) v_B :=
        New.ModelDescent.transport_linear_base_change hp_η'_gen eB_int
      have hf_v_eq : v_A ≫ φ_F = (Over.map (New.specMap emb.toRingHom)).map f_emb ≫ v_B := by
        dsimp only [v_A, v_B]
        have h1 : p_η_gen ≫ φ_int = (Over.map (New.specMap emb.toRingHom)).map f_emb ≫ p_η'_gen := hf_emb_eq
        calc (p_η_gen ≫ eA_int.hom) ≫ φ_F
            = (p_η_gen ≫ φ_int) ≫ eB_int.hom := by
              simp only [φ_int, Category.assoc, eB_int.inv_hom_id, Category.comp_id]
          _ = ((Over.map (New.specMap emb.toRingHom)).map f_emb ≫ p_η'_gen) ≫ eB_int.hom := by rw [h1]
          _ = _ := by rw [Category.assoc]
      have hπA_eq : v_A.left ≫ π_AF =
          ((Over.mapPullbackAdj (CubicalFibreModel.complexBase η)).counit.app S.principal.group).left := by
        dsimp only [v_A, π_AF]
        have h1 : eA_int.hom.left ≫ (pullback.fst A₀.hom (New.specMap inc_K₀F) ≫ pA₀_comp.left) =
            ((Over.mapPullbackAdj (genericBase F)).counit.app A_int).left ≫ pA_int.left := by
          have h2 : eA_int.hom.left ≫ qAF.left = qAi.left := congrArg CommaMorphism.left heA_int_eq
          rw [hqAF_fst, hqAi_fst] at h2; exact h2
        have h2 : p_η_gen.left ≫ ((Over.mapPullbackAdj (genericBase F)).counit.app A_int).left = p_η.left :=
          hp_η_gen_fst
        have h3 : p_η.left ≫ pA_int.left =
            ((Over.mapPullbackAdj (CubicalFibreModel.complexBase η)).counit.app S.principal.group).left :=
          hp_η_fst
        rw [Over.comp_left, Category.assoc, h1, ← Category.assoc, h2, h3]
      have hπB_eq : v_B.left ≫ π_BF =
          ((Over.mapPullbackAdj (CubicalFibreModel.complexBase η')).counit.app S.principal.group).left := by
        dsimp only [v_B, π_BF]
        have h1 : eB_int.hom.left ≫ (pullback.fst B₀.hom (New.specMap inc_K₀F) ≫ pB₀_comp.left) =
            ((Over.mapPullbackAdj (genericBase F)).counit.app B_int).left ≫ pB_int.left := by
          have h2 : eB_int.hom.left ≫ qBF.left = qBi.left := congrArg CommaMorphism.left heB_int_eq
          rw [hqBF_fst, hqBi_fst] at h2; exact h2
        have h2 : p_η'_gen.left ≫ ((Over.mapPullbackAdj (genericBase F)).counit.app B_int).left = p_η'.left :=
          hp_η'_gen_fst
        have h3 : p_η'.left ≫ pB_int.left =
            ((Over.mapPullbackAdj (CubicalFibreModel.complexBase η')).counit.app S.principal.group).left :=
          hp_η'_fst
        rw [Over.comp_left, Category.assoc, h1, ← Category.assoc, h2, h3]
      have hpull := congrArg (Pic.pull v_A.left) hpair_F
      have hLHS_p : (L_BF.picClass.pairing (A := B_F) (T := A_F) φ_F φ_F).pull v_A.left =
          (S.principal.line.pull ((Over.mapPullbackAdj (CubicalFibreModel.complexBase η')).counit.app S.principal.group).left).picClass.pairing
            (A := Y_η') f_emb f_emb := by
        have h2φ : v_A.left ≫ (φ_F + φ_F).left = (f_emb + f_emb).left ≫ v_B.left := by
          have ha := map_add hv_B_bc.pointEquiv f_emb f_emb
          have h : v_A ≫ (φ_F + φ_F) = (Over.map (New.specMap emb.toRingHom)).map (f_emb + f_emb) ≫ v_B := by
            rw [comp_add, hf_v_eq]
            exact ha.symm
          exact congrArg CommaMorphism.left h
        have h0 : v_A.left ≫ (0 : A_F ⟶ B_F).left = (0 : Y_η ⟶ Y_η').left ≫ v_B.left := by
          have h : v_A ≫ (0 : A_F ⟶ B_F) = (Over.map (New.specMap emb.toRingHom)).map (0 : Y_η ⟶ Y_η') ≫ v_B := by
            rw [AddMonObj.comp_zero]; exact (map_zero hv_B_bc.pointEquiv).symm
          exact congrArg CommaMorphism.left h
        have hfl : v_A.left ≫ φ_F.left = f_emb.left ≫ v_B.left := congrArg CommaMorphism.left hf_v_eq
        simp only [L_BF, Pic.pairing, Pic.atPoint, map_add, map_sub, ← Pic.pull_picClass, ← Pic.pull_comp]
        rw [← Category.assoc v_A.left (φ_F + φ_F).left, h2φ,
          ← Category.assoc v_A.left φ_F.left, hfl,
          ← Category.assoc v_A.left (0 : A_F ⟶ B_F).left, h0]
        simp only [Category.assoc, hπB_eq]
      have hRHS_p : (L_AF.picClass.pairing (A := A_F) (T := A_F) (r' • 𝟙 A_F) (𝟙 A_F)).pull v_A.left =
          (S.principal.line.pull ((Over.mapPullbackAdj (CubicalFibreModel.complexBase η)).counit.app S.principal.group).left).picClass.pairing
            (A := Y_η) (r' • 𝟙 Y_η) (𝟙 Y_η) := by
        have hsm (c : 𝓞 (P.E s)) : v_A.left ≫ (c • 𝟙 A_F).left = (c • 𝟙 Y_η).left ≫ v_A.left := by
          have hs := map_smul hv_A_bc.pointEquiv c (𝟙 Y_η)
          change (Over.map (New.specMap emb.toRingHom)).map (c • 𝟙 Y_η) ≫ v_A =
            c • ((Over.map (New.specMap emb.toRingHom)).map (𝟙 Y_η) ≫ v_A) at hs
          rw [CategoryTheory.Functor.map_id, Category.id_comp] at hs
          have h : v_A ≫ (c • 𝟙 A_F) = (Over.map (New.specMap emb.toRingHom)).map (c • 𝟙 Y_η) ≫ v_A := by
            rw [hs, ModuleObj.comp_smul, Category.comp_id]
          exact congrArg CommaMorphism.left h
        have h0 : v_A.left ≫ (0 : A_F ⟶ A_F).left = (0 : Y_η ⟶ Y_η).left ≫ v_A.left := by
          have h : v_A ≫ (0 : A_F ⟶ A_F) = (Over.map (New.specMap emb.toRingHom)).map (0 : Y_η ⟶ Y_η) ≫ v_A := by
            rw [AddMonObj.comp_zero]; exact (map_zero hv_A_bc.pointEquiv).symm
          exact congrArg CommaMorphism.left h
        have hr1 : r' • 𝟙 A_F + 𝟙 A_F = (r' + 1) • 𝟙 A_F := by rw [add_smul, one_smul]
        have hr1' : r' • 𝟙 Y_η + 𝟙 Y_η = (r' + 1) • 𝟙 Y_η := by rw [add_smul, one_smul]
        simp only [L_AF, Pic.pairing, Pic.atPoint, hr1, hr1', map_add, map_sub, ← Pic.pull_picClass,
          ← Pic.pull_comp]
        rw [← Category.assoc v_A.left ((r' + 1) • 𝟙 A_F).left, hsm (r' + 1),
          ← Category.assoc v_A.left (r' • 𝟙 A_F).left, hsm r',
          ← Category.assoc v_A.left (0 : A_F ⟶ A_F).left, h0]
        simp only [Over.id_left, Category.id_comp, Category.assoc, hπA_eq]
      rw [← hLHS_p, ← hRHS_p, hpull]
    exact scaleRatio_of_pairing_cmSimilitude S powers hw dual η η' f_emb r' hr'_pos hpair_emb τ₂ τ₁
      (emb (cO : F)) haxis
  -- Final step: take `Real.log` and average over `emb : F →ₐ[ℚ] ℂ`!
  obtain ⟨hr'_ne, hr'_norm⟩ :=
    ERH.MarkedCMScaleConstancy.abs_norm_eq_absNorm_sq_of_span_eq_mul_star h𝔨_ne hr'_span
  have hcO_ne : (cO : F) ≠ 0 := by rwa [hcO]
  have hstep (emb : F →ₐ[ℚ] ℂ) :
      Real.log (‖t₀ ((emb.comp σ_F.toAlgHom).comp (IntermediateField.inclusion hKF)) τ₁‖ ^ 2) =
        Real.log ‖emb (emb_F τ₂ (r' : P.E s))‖ - Real.log (‖emb (cO : F)‖ ^ 2) +
          Real.log (‖t₀ (emb.comp (IntermediateField.inclusion hKF)) τ₂‖ ^ 2) := by
    have hr_pos_n : 0 < ‖emb (emb_F τ₂ (r' : P.E s))‖ :=
      norm_pos_iff.2 ((map_ne_zero emb).2 ((map_ne_zero (emb_F τ₂)).2 hr'_ne))
    have hc_pos : 0 < ‖emb (cO : F)‖ ^ 2 := pow_pos (norm_pos_iff.2 ((map_ne_zero emb).2 hcO_ne)) 2
    have ht1_pos : 0 < ‖t₀ ((emb.comp σ_F.toAlgHom).comp (IntermediateField.inclusion hKF)) τ₁‖ ^ 2 :=
      pow_pos (norm_pos_iff.2 (ht₀_ne _ τ₁)) 2
    have ht2_pos : 0 < ‖t₀ (emb.comp (IntermediateField.inclusion hKF)) τ₂‖ ^ 2 :=
      pow_pos (norm_pos_iff.2 (ht₀_ne _ τ₂)) 2
    have hlog := congrArg Real.log (hscale_emb emb)
    rw [Real.log_mul hc_pos.ne' ht1_pos.ne', Real.log_mul hr_pos_n.ne' ht2_pos.ne'] at hlog
    linarith
  have hcancel := ERH.MarkedCMScaleConstancy.avgOverComplexEmbs_log_norm_emb_eq_log_sq_norm_of_polarized_kernel
    (emb_F τ₂) h𝔨_ne hr'_ne hr'_norm hcO_span
  have havg_eq :
      avgOverComplexEmbs F (fun emb ↦ Real.log (‖t₀ ((emb.comp σ_F.toAlgHom).comp
        (IntermediateField.inclusion hKF)) τ₁‖ ^ 2)) =
      avgOverComplexEmbs F (fun emb ↦ Real.log (‖t₀ (emb.comp (IntermediateField.inclusion hKF)) τ₂‖ ^ 2)) := by
    have hfun : (fun emb : F →ₐ[ℚ] ℂ ↦ Real.log (‖t₀ ((emb.comp σ_F.toAlgHom).comp
          (IntermediateField.inclusion hKF)) τ₁‖ ^ 2)) =
        ((fun emb ↦ Real.log ‖emb (emb_F τ₂ (r' : P.E s))‖) +
          (fun emb ↦ -Real.log (‖emb (cO : F)‖ ^ 2))) +
          (fun emb ↦ Real.log (‖t₀ (emb.comp (IntermediateField.inclusion hKF)) τ₂‖ ^ 2)) := by
      ext emb; simp only [Pi.add_apply, ← sub_eq_add_neg]; exact hstep emb
    rw [hfun, avgOverComplexEmbs_add, avgOverComplexEmbs_add,
      show avgOverComplexEmbs F (fun emb ↦ -Real.log (‖emb (cO : F)‖ ^ 2)) =
        -avgOverComplexEmbs F (fun emb ↦ Real.log (‖emb (cO : F)‖ ^ 2)) by
        simp [avgOverComplexEmbs, Finset.sum_neg_distrib, neg_div],
      hcancel, add_neg_cancel, zero_add]
  have hright := ERH.ConjugateDatum.avgOverComplexEmbs_comp_algEquiv_eq σ_F
    (fun emb : F →ₐ[ℚ] ℂ ↦ Real.log (‖t₀ (emb.comp (IntermediateField.inclusion hKF)) τ₁‖ ^ 2))
  rw [← avgOverComplexEmbs_comap hKF (fun η ↦ Real.log (‖t₀ η τ₁‖ ^ 2)),
    ← avgOverComplexEmbs_comap hKF (fun η ↦ Real.log (‖t₀ η τ₂‖ ^ 2)), ← hright]
  exact havg_eq

/-- **ZERO-`rows`, ZERO-`h_cocycle`, ZERO-`stage`, ZERO-`cube_fib`, ZERO-`F/μ_emb/hμ_const/hμ_det/RawOneSided`
eventual-stage `ERH.HasOneSidedConjugateDatum` caller:**
combines our unconditional `avgOverComplexEmbs_const_reciprocityWeil` (`C/END-21` discharged!) with
`MarkedPolarizedEndpoint`, `PhysicalCMSerreHeight.faltingsHeight_stage_eq_finrank_mul_of_hostVariety`,
and `YuanZhangStageCyclicIndex.h_idx_of_separatingRows` — eliminating EVERY polarized-comparison,
cocycle, and norm-identity hypothesis! -/
theorem eventually_hasOneSidedConjugateDatum_of_hostVariety_and_separatingRows
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k)
    (TM : ∀ s : ℕ, ERH.ThetaModel P s)
    (D₀ : ∀ s : ℕ, PrincipalThetaModel (TM s).K)
    (u : ∀ s : ℕ, Uniformisation
      ((Over.pullback (CubicalFibreModel.complexBase (TM s).K.val.toRingHom)).obj (D₀ s).group)
      (P.Φ s × Unit → ℂ))
    (lat : ∀ s : ℕ, (u s).lattice = realLattice (P.E s) Unit)
    (powers : ∀ s : ℕ, HasMarkedThetaPowers (E := P.E s) (D₀ s) (u s))
    (hvac : ∀ s : ℕ,
      let law := (D₀ s).parallelogramLaw_of_markedThetaPowers P s (u s) (lat s) (powers s)
      (signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := (TM s).K.val.toRingHom)
        (M := (D₀ s).model law) (u s) (lat s) (D₀ s).isSection
        ((powers s).signedDivisor (lat s) law)).sectionFunction (D₀ s).section =
      (TM s).F_vac)
    (M_bot : ERH.BottomCMModelFamily P)
    (hAvg : ERH.YuanZhangAveraged P M_bot.height)
    {A_F : Over (Spec (of ℂ))} [IsAbelianScheme A_F] [ModuleObj (𝓞 P.F) A_F]
    {κ : Type} [Finite κ] {N_F : LineBundle A_F.left κ}
    (hN_F : N_F.IsProjEmbedding A_F.hom) (hN_par : N_F.picClass.ParallelogramLaw)
    (u₀ : Uniformisation A_F (P.vacuumBottomCMType.1 → ℂ))
    (hu₀_smul : ∀ (d : 𝓞 P.F) (z : P.vacuumBottomCMType.1 → ℂ),
      u₀.expMap (fun σ ↦ σ.val (d : P.F) * z σ) = d • u₀.expMap z)
    (hu₀_L : ∀ z, z ∈ u₀.lattice ↔
      ∃ γ : 𝓞 P.F, (fun σ : P.vacuumBottomCMType.1 ↦ σ.val (γ : P.F)) = z)
    (σ_bot : M_bot.K P.vacuumBottomCMType →+* ℂ)
    {p_0 : (Over.map (New.Arakelov.complexBase σ_bot)).obj A_F ⟶ M_bot.A P.vacuumBottomCMType}
    (hp_0 : @IsGroupBaseChange _ _ (New.Arakelov.complexBase σ_bot)
      (M_bot.A P.vacuumBottomCMType) _ ℤ _ New.instModuleObjInt A_F _ New.instModuleObjInt p_0)
    {s₁ : ℕ}
    (h_geom : ∀ s : ℕ, s₁ ≤ s →
      let T := TM s
      let law := (D₀ s).parallelogramLaw_of_markedThetaPowers P s (u s) (lat s) (powers s)
      let M := (D₀ s).model law
      let div := (powers s).signedDivisor (lat s) law
      ∃ (action : ModuleObj (𝓞 (P.E s)) (D₀ s).group)
        (cm : letI : ModuleObj (𝓞 (P.E s)) M.group := action
          ∀ (a : 𝓞 (P.E s)) z, markedExpMap (M := M) (u s) (cmActionFock (P.E s) Unit a z) =
            a • markedExpMap (M := M) (u s) z),
        let S : MarkedPrincipalCMStage P s T.K := ⟨D₀ s, action, law, u s, lat s, cm, div⟩
        ∃ (U : M.X.Opens) (w : P.Φ s → Γ(M.X, U))
          (m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of T.K))
          (hw : letI := action; IsLieChart (D₀ s).group (genericBase T.K) U w m)
          (dual : ∀ x : P.Φ s → ℂ, S.geometricChart.chart.coordinateDeriv w
            (fun p ↦ T.s_upper p.1 * x p.1) = x),
          (∀ (τ : P.Φ s) (y : T.K),
            Pi.single τ y ∈ lieLattice M.group w ↔
              y ∈ (algebraMap (𝓞 T.K) T.K).range) ∧
          (∀ Q : Ideal (𝓞 T.K), Q.IsMaximal →
            ERH.MarkedCotangent.HasSeparatingRowsAt
              (MarkedPrincipalCMStage.cmEmbedding S hw dual)
              (lieLattice M.group w)
              (MarkedPrincipalCMStage.lieLattice_stable S hw dual) Q)) :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ERH.HasOneSidedConjugateDatum P s (TM s).s_upper := by
  let law : ∀ s : ℕ, (D₀ s).line.picClass.ParallelogramLaw := fun s ↦
    (D₀ s).parallelogramLaw_of_markedThetaPowers P s (u s) (lat s) (powers s)
  have atStage (s : ℕ) : ∃ μ : ((TM s).K →ₐ[ℚ] ℂ) → P.Φ s → ℝ, s₁ ≤ s →
      (∀ i, avgOverComplexEmbs (TM s).K (fun η ↦ μ η i) = -Real.log (P.bigOmega s)) ∧
      ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation P s (TM s).s_upper (TM s).K μ := by
    by_cases hs : s₁ ≤ s
    · obtain ⟨action, cm, U, w, m, hw, dual, h_eig, h_rows⟩ := h_geom s hs
      let S : MarkedPrincipalCMStage P s (TM s).K :=
        ⟨D₀ s, action, law s, u s, lat s, cm, (powers s).signedDivisor (lat s) (law s)⟩
      let t (η : (TM s).K →ₐ[ℚ] ℂ) := (S.reciprocityWeil (powers s) hw dual η.toRingHom).scale
      let μ η i := Real.log (‖t η i‖ ^ 2)
      have h_fg : (lieLattice (D₀ s).group w).FG := by
        let : ModuleObj (𝓞 (P.E s)) (D₀ s).group := action
        exact lieLattice_fg (powers s).relativeDimension hw
      have h_integ : ∀ i : P.Φ s, (Pi.single i 1 : P.Φ s → (TM s).K) ∈ lieLattice (D₀ s).group w :=
        fun i ↦ (h_eig i 1).2 ⟨1, map_one _⟩
      have h_idx : 2 * Real.log ((Submodule.span (𝓞 (TM s).K) (Set.range fun i : P.Φ s ↦
          (Pi.single i 1 : P.Φ s → (TM s).K))).toAddSubgroup.relIndex
            (lieLattice (D₀ s).group w).toAddSubgroup : ℝ) /
          Module.finrank ℚ (TM s).K = ERH.MarkedCotangent.stageDiscrCorrection P s :=
        ERH.MarkedCotangent.h_idx_of_separatingRows P s
          (MarkedPrincipalCMStage.cmEmbedding S hw dual) (fun _ _ ↦ rfl)
          (lieLattice (D₀ s).group w) h_fg
          (MarkedPrincipalCMStage.lieLattice_stable S hw dual) h_rows h_eig
      have h_stage : faltingsHeight (D₀ s).group =
          (Module.finrank P.F (P.E s) : ℝ) * M_bot.height P.vacuumBottomCMType := by
        let : ModuleObj (𝓞 (P.E s)) (D₀ s).group := action
        obtain ⟨_, d_p, J_p, _, N_p, hN_p_cls, emb_p, _⟩ := id (powers s)
        let Y_s := (Over.pullback (CubicalFibreModel.complexBase (TM s).K.val.toRingHom)).obj (D₀ s).group
        let π_s := ((Over.mapPullbackAdj (CubicalFibreModel.complexBase (TM s).K.val.toRingHom)).counit.app (D₀ s).group).left
        have hpar_L : ((D₀ s).line.pull π_s).picClass.ParallelogramLaw (A := Y_s) := by
          rw [← Pic.pull_picClass]
          exact (isGroupBaseChange_counit (O := 𝓞 (P.E s)) (CubicalFibreModel.complexBase (TM s).K.val.toRingHom)
            (A := (D₀ s).group)).parallelogram_pull _ (law s)
        have hpar_N : N_p.picClass.ParallelogramLaw (A := Y_s) := by
          intro T x y; rw [hN_p_cls]
          simpa only [Pic.atPoint, map_nsmul, nsmul_add, smul_comm (2 : ℕ) d_p] using
            congrArg (d_p • ·) (hpar_L x y)
        obtain ⟨e_cm, ⟨hlin_cm, _⟩, _⟩ := P.existsUnique_cmVarietyIso_of_periods s (u s)
          (ContinuousLinearEquiv.refl ℂ _) (fun z ↦ by simp [lat s]) S.uniformisation_cm emb_p hpar_N
        have : IsAdditive e_cm.hom := hlin_cm.toIsAddMonHom
        have hAs : HasHeight (D₀ s).group :=
          ERH.hasHeight_of_iso_cmVariety P s (TM s).K.val.toRingHom e_cm (powers s).relativeDimension
        let : ModuleObj ℤ (D₀ s).group := New.instModuleObjInt
        let hp_s := (IsGroupBaseChange.toInt
          (isGroupBaseChange_counit (O := ℤ) (A := (D₀ s).group)
            (New.Arakelov.complexBase (TM s).K.val.toRingHom))).precomp_iso e_cm
        exact M_bot.faltingsHeight_stage_eq_finrank_mul_of_hostVariety s hN_F hN_par u₀ hu₀_smul
          hu₀_L (TM s).K.val.toRingHom σ_bot hAs hp_s hp_0
      obtain ⟨_, raw, det⟩ := S.raw_and_detHeight (powers s) (hvac s) M_bot
        hw dual h_integ h_idx h_stage
      have hconst : ∀ τ₁ τ₂ : P.Φ s,
          avgOverComplexEmbs (TM s).K (fun η ↦ μ η τ₁) =
            avgOverComplexEmbs (TM s).K (fun η ↦ μ η τ₂) :=
        avgOverComplexEmbs_const_reciprocityWeil S (powers s) hw dual h_eig
      exact ⟨μ, fun _ ↦ ⟨fun i ↦
        ERH.MarkedCotangent.avgOverComplexEmbs_eq_neg_log_bigOmega_of_faltingsHeight_detHeight
          P s M_bot hAvg μ hconst det i, raw⟩⟩
    · exact ⟨0, fun h ↦ (hs h).elim⟩
  choose μ hμ using atStage
  exact ERH.FirstMapVacuumBound.eventually_hasOneSidedConjugateDatum_of_rawShimura
    (ERH.ThetaModel.sourceProfile TM)
    (fun s ↦ (TM s).K) μ (fun s hs ↦ (hμ s hs).1) (fun s hs ↦ (hμ s hs).2)

end UnconditionalConstancy

/-! ## §7. General-`k` Wave-30 Flagship `h_conj_yz` Discharge on `MarkedPrincipalCMStage` (ZERO Isogenies, ZERO `rowReps`, ZERO `dual`, ZERO `M_bot`, ZERO `h_cyc`, ZERO `powers`) -/

section FlagshipCanonicalDischarge

open Matrix ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel
open ERH.ConjugateHostEndpoint ERH.MarkedScaledGenericTwist ERH.TateReciprocity

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-- **GENERAL-`k` ZERO-ISOGENY, ZERO-`rowReps`, ZERO-`M_bot`, ZERO-`h_cyc`, ZERO-`powers`
Wave-30 flagship `h_conj_yz` discharge from a dual primitive Lie chart `(U, w, m, hw, dual, h_eig)`:**
upgrades `ConjugateHostEndpoint.conj_yz_rat_of_markedPrincipalCMStage_dualChart` from `k = ℚ` to
**EVERY totally real number field `k`**, eliminating ALL `[k : ℚ]` cross-row comparisons from
`ConjugateHostEndpoint.conj_yz_of_markedPrincipalCMStage_dualChart_and_rowReps_perm` via
`avgOverComplexEmbs_const_reciprocityWeil`! -/
theorem conj_yz_of_markedPrincipalCMStage_dualChart
    (P : Parameters k)
    (TM : ∀ s : ℕ, ERH.ThetaModel P s)
    (G : ∀ s : ℕ, MarkedPrincipalCMStage P s (TM s).K)
    (hvac : ∀ s : ℕ,
      (G s).geometricChart.chart.sectionFunction (G s).principal.section = (TM s).F_vac)
    {s₁ : ℕ}
    (h_chart : ∀ s : ℕ, s₁ ≤ s →
      ∃ (U : (G s).principal.group.left.Opens) (w : P.Φ s → Γ((G s).principal.group.left, U))
        (m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of (TM s).K))
        (_ : letI := (G s).action
          IsLieChart (G s).principal.group (genericBase (TM s).K) U w m),
        (∀ x : P.Φ s → ℂ, (G s).geometricChart.chart.coordinateDeriv w
          (fun p ↦ (TM s).s_upper p.1 * x p.1) = x) ∧
        (∀ (τ : P.Φ s) (y : (TM s).K),
          Pi.single τ y ∈ lieLattice (G s).principal.group w ↔
            y ∈ (algebraMap (𝓞 (TM s).K) (TM s).K).range)) :
    ∃ (F : ℕ → IntermediateField ℚ ℂ) (_ : ∀ s, NumberField (F s))
      (μ_emb : ∀ s : ℕ, (F s →ₐ[ℚ] ℂ) → P.Φ s → ℝ),
      (∀ s : ℕ, s₁ ≤ s → ∀ (τ₁ τ₂ : P.Φ s),
        avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₁) =
          avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₂)) ∧
      (∀ s : ℕ, s₁ ≤ s →
        ∑ τ : P.Φ s, avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ) =
          2 * (Module.finrank P.F (P.E s) : ℝ) *
              (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
            ERH.MarkedCotangent.stageDiscrCorrection P s) ∧
      (∀ s : ℕ, s₁ ≤ s →
        ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation P s (TM s).s_upper (F s) (μ_emb s)) := by
  have atStage (s : ℕ) : ∃ μ : ((TM s).K →ₐ[ℚ] ℂ) → P.Φ s → ℝ, s₁ ≤ s →
      (∀ τ₁ τ₂ : P.Φ s,
        avgOverComplexEmbs (TM s).K (fun emb ↦ μ emb τ₁) =
          avgOverComplexEmbs (TM s).K (fun emb ↦ μ emb τ₂)) ∧
      (∑ τ : P.Φ s, avgOverComplexEmbs (TM s).K (fun emb ↦ μ emb τ) =
        2 * (Module.finrank P.F (P.E s) : ℝ) *
            (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
          ERH.MarkedCotangent.stageDiscrCorrection P s) ∧
      ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation P s (TM s).s_upper (TM s).K μ := by
    by_cases hs : s₁ ≤ s
    · obtain ⟨U, w, m, hw, dual, h_eig⟩ := h_chart s hs
      have powers_s : HasMarkedThetaPowers (E := P.E s) (G s).principal (G s).uniformisation :=
        (G s).hasMarkedThetaPowers P s
      let μ (η : (TM s).K →ₐ[ℚ] ℂ) (τ : P.Φ s) : ℝ :=
        Real.log (‖((G s).reciprocityWeil powers_s hw dual η.toRingHom).scale τ‖ ^ 2)
      have h_integ : ∀ τ : P.Φ s, (Pi.single τ 1 : P.Φ s → (TM s).K) ∈
          lieLattice (G s).principal.group w :=
        fun τ ↦ (h_eig τ 1).2 ⟨1, map_one _⟩
      have h_idx := markedPrincipalCMStage_h_idx_of_markedThetaPowers (G s) powers_s hw dual h_eig
      have h_stage := faltingsHeight_eq_finrank_mul_bottomCMModelFamily_of_markedPrincipalCMStage
        (G s) powers_s
      obtain ⟨_, raw, det⟩ := (G s).raw_and_detHeight powers_s (hvac s) (ERH.bottomCMModelFamily P)
        hw dual h_integ h_idx h_stage
      exact ⟨μ, fun _ ↦
        ⟨avgOverComplexEmbs_const_reciprocityWeil (G s) powers_s hw dual h_eig, det, raw⟩⟩
    · exact ⟨0, fun h ↦ (hs h).elim⟩
  choose μ hμ using atStage
  exact ⟨fun s ↦ (TM s).K, fun _ ↦ inferInstance, μ,
    fun s hs ↦ (hμ s hs).1, fun s hs ↦ (hμ s hs).2.1, fun s hs ↦ (hμ s hs).2.2⟩

/-- General-`k` eventual-stage `ERH.HasOneSidedConjugateDatum` corollary of
`conj_yz_of_markedPrincipalCMStage_dualChart`. -/
theorem eventually_hasOneSidedConjugateDatum_of_markedPrincipalCMStage_dualChart
    (P : Parameters k)
    (TM : ∀ s : ℕ, ERH.ThetaModel P s)
    (G : ∀ s : ℕ, MarkedPrincipalCMStage P s (TM s).K)
    (hvac : ∀ s : ℕ,
      (G s).geometricChart.chart.sectionFunction (G s).principal.section = (TM s).F_vac)
    (hAvg : ERH.YuanZhangAveraged P (ERH.bottomCMModelFamily P).height)
    {s₁ : ℕ}
    (h_chart : ∀ s : ℕ, s₁ ≤ s →
      ∃ (U : (G s).principal.group.left.Opens) (w : P.Φ s → Γ((G s).principal.group.left, U))
        (m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of (TM s).K))
        (_ : letI := (G s).action
          IsLieChart (G s).principal.group (genericBase (TM s).K) U w m),
        (∀ x : P.Φ s → ℂ, (G s).geometricChart.chart.coordinateDeriv w
          (fun p ↦ (TM s).s_upper p.1 * x p.1) = x) ∧
        (∀ (τ : P.Φ s) (y : (TM s).K),
          Pi.single τ y ∈ lieLattice (G s).principal.group w ↔
            y ∈ (algebraMap (𝓞 (TM s).K) (TM s).K).range)) :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ERH.HasOneSidedConjugateDatum P s (TM s).s_upper := by
  obtain ⟨F, hNF, μ_emb, hμ_const, hμ_det, h_raw⟩ :=
    conj_yz_of_markedPrincipalCMStage_dualChart P TM G hvac h_chart
  exact ERH.FirstMapVacuumBound.eventually_hasOneSidedConjugateDatum_of_rawShimura
    (ERH.ThetaModel.sourceProfile TM) F μ_emb
    (fun s hs τ ↦ ERH.MarkedCotangent.avgOverComplexEmbs_eq_neg_log_bigOmega_of_faltingsHeight_detHeight
      P s (ERH.bottomCMModelFamily P) hAvg (μ_emb s) (hμ_const s hs) (hμ_det s hs) τ)
    h_raw

/-- **Exact pullback base change of a `MarkedPrincipalCMStage P s K` to any overfield `T ≥ K`
preserving the `expMap` projection, the `sectionFunction`, and `HasMarkedThetaPowers`:**
exposes `proj : ∀ z, (W.chart.expMap z).left ≫ p_F.left = (G.chart.expMap z).left`
explicitly alongside `IsGroupBaseChange` and `sectionFunction` equality. -/
theorem exists_overfield_stage_with_exp_projection
    {P : Parameters k} {s : ℕ} {K T : IntermediateField ℚ ℂ} [NumberField K] [NumberField T]
    (G : MarkedPrincipalCMStage P s K) (hKT : K ≤ T) :
    letI := G.action
    letI : Algebra K T := (IntermediateField.inclusion hKT).toAlgebra
    ∃ (W : MarkedPrincipalCMStage P s T)
      (p_F : (Over.map (intBase K T)).obj W.principal.group ⟶ G.principal.group),
      (letI := W.action; IsGroupBaseChange (R := 𝓞 (P.E s)) (intBase K T) p_F) ∧
      (∀ z, (W.chart.expMap z).left ≫ p_F.left = (G.chart.expMap z).left) ∧
      W.chart.sectionFunction W.principal.section = G.chart.sectionFunction G.principal.section ∧
      HasMarkedThetaPowers (E := P.E s) W.principal W.uniformisation := by
  let B := G.principal.model G.parallelogram
  let : ModuleObj (𝓞 (P.E s)) B.group := G.action
  obtain ⟨b, values⟩ := PrincipalThetaModel.exists_pulled_basis B.group B.line G.principal.basis hKT
  obtain ⟨law, u, lat, proj, div, -⟩ := exists_marking_of_basisOver (M := B) G.uniformisation G.lattice
    G.principal.isSection G.divisor G.parallelogram G.principal.symmetric hKT b
  let D := PrincipalThetaModel.ofBaseChange B.group B.line hKT B.rigidification B.rigidified
    G.principal.symmetric b
  have cm := cm_marked_of_projection (M := B) hKT (markedExpMap (M := B) G.uniformisation)
    (markedExpMap (M := D.model law) u) proj G.cm_marked
  let f : Spec (of (𝓞 T)) ⟶ Spec (of (𝓞 K)) := New.specMap (ringOfIntegersIncl hKT)
  let W : MarkedPrincipalCMStage P s T :=
    ⟨D, instModuleObjObjOverSchemePullback f, law, u, lat, cm, div⟩
  let : Algebra K T := (IntermediateField.inclusion hKT).toAlgebra
  have hbase : f = intBase K T := rfl
  let π_raw : (Over.map f).obj W.principal.group ⟶ G.principal.group :=
    (Over.mapPullbackAdj f).counit.app B.group
  have hπ_raw : letI := W.action; letI := G.action
      IsGroupBaseChange (R := 𝓞 (P.E s)) f π_raw :=
    isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := B.group) f
  let p_F : (Over.map (intBase K T)).obj W.principal.group ⟶ G.principal.group :=
    Over.homMk π_raw.left (hbase ▸ Over.w π_raw)
  have hp_F : letI := W.action; letI := G.action
      IsGroupBaseChange (R := 𝓞 (P.E s)) (intBase K T) p_F := by
    let : ModuleObj (𝓞 (P.E s)) W.principal.group := W.action
    let : ModuleObj (𝓞 (P.E s)) G.principal.group := G.action
    cases hbase
    have : p_F = π_raw := Over.OverMorphism.ext rfl
    rwa [this]
  have hproj (z : P.Φ s × Unit → ℂ) :
      (W.chart.expMap z).left ≫ p_F.left = (G.chart.expMap z).left := proj z
  have hsec : W.chart.sectionFunction W.principal.section =
      G.chart.sectionFunction G.principal.section := by
    let C := W.chart
    let π : W.principal.group.left ⟶ G.principal.group.left := p_F.left
    have comp : CubicalFibreModel.complexBase T.val.toRingHom ≫ intBase K T =
        CubicalFibreModel.complexBase K.val.toRingHom := by
      simp only [CubicalFibreModel.complexBase, intBase, New.specMap, ← Spec.map_comp,
        ← CommRingCat.ofHom_comp]
      exact congrArg (fun g ↦ Spec.map (CommRingCat.ofHom g)) (RingHom.ext fun _ ↦ rfl)
    have hit {z l} : LandsIn (C.point z) (D.line.opens l) ↔
        LandsIn (G.chart.point z) (G.principal.line.opens l) := by
      change LandsIn (C.point z) (π ⁻¹ᵁ _) ↔ _
      exact landsIn_preimage.trans
        (congrArg (fun x ↦ LandsIn x (G.principal.line.opens l)) (hproj z)).to_iff
    let chart : SignedCharts T.val.toRingHom (D.model law) (P.E s) :=
      { C with
        basis := G.chart.basis
        nonzero := fun z l hl ↦ G.chart.nonzero z l (hit.mp hl)
        analytic := fun z l hl ↦ G.chart.analytic z l (hit.mp hl)
        automorphy := fun l hl z a ha ↦ G.chart.automorphy l hl z a (hit.mp ha)
        transition := fun z i l hi hl ↦ by
          change _ * G.principal.line.transition i l _ ((C.expMap z).left ≫ π) = _
          rw [hproj z]
          exact G.chart.transition z i l (hit.mp hi) (hit.mp hl)
        rigidified := fun l hl ↦ by
          change _ * G.principal.rigidification l _ (CubicalFibreModel.complexBase T.val.toRingHom ≫ intBase K T) = 1
          rw [comp]
          apply G.chart.rigidified
          have zero_point {F : Type} [Field F] {σ : F →+* ℂ}
              {M₀ : CubicalFibreModel (Spec (of (𝓞 F)))} (V : SignedCharts σ M₀ (P.E s)) :
              V.point 0 = CubicalFibreModel.complexBase σ ≫ M₀.origin := by
            let q : Over.mk (CubicalFibreModel.complexBase σ) ⟶ Over.mk (𝟙 _) :=
              Over.homMk (CubicalFibreModel.complexBase σ)
            change (V.expMap 0).left = (q ≫ (0 : Over.mk (𝟙 _) ⟶ M₀.group)).left
            rw [map_zero, AddMonObj.comp_zero]
          apply landsIn_preimage.mpr
          rw [← zero_point G.chart]
          apply hit.mp
          rw [zero_point C]
          exact landsIn_preimage.mp hl }
    symm
    rw [← chart.sectionFunction_eq_of_expMap_eq C rfl D.isSection]
    funext z
    obtain ⟨l, hl⟩ := D.line.exists_landsIn (C.point z)
    rw [G.chart.sectionFunction_eq G.principal.isSection (hit.mp hl),
      chart.sectionFunction_eq D.isSection hl]
    change _ = G.chart.basis z l * D.section l _ (C.expMap z).left
    apply congrArg (G.chart.basis z l * ·)
    have hz := values l (of ℂ) (C.expMap z).left
    exact (hz.trans (congrArg (G.principal.section l (of ℂ)) (hproj z))).symm
  exact ⟨W, p_F, hp_F, hproj, hsec, W.hasMarkedThetaPowers P s⟩

/-- Single-stage general-`k` unconditional `(hμ_const, hμ_det, h_raw)` discharge on
`canonicalScaledReciprocity` from marked-axis primitivity `h_eig` alone! -/
theorem exists_conj_yz_stage_of_canonicalScaledReciprocity
    {P : Parameters k} {s : ℕ}
    (TM : ERH.ThetaModel P s)
    (hv : TM.v = 1)
    (S : MarkedPrincipalCMStage P s TM.K)
    (powers : HasMarkedThetaPowers (E := P.E s) S.principal S.uniformisation)
    (hvac : S.geometricChart.chart.sectionFunction S.principal.section = TM.F_vac)
    (h_eig :
      let R := canonicalScaledReciprocity (TM := TM) S powers hvac
      letI : NumberField R.field := R.numberField
      ∀ (τ : P.Φ s) (y : R.field),
        Pi.single τ y ∈ canonicalMarkedAxisLattice (TM := TM) S powers hvac ↔
          y ∈ (algebraMap (𝓞 R.field) R.field).range) :
    ∃ (F_s : IntermediateField ℚ ℂ) (_ : NumberField F_s)
      (μ : (F_s →ₐ[ℚ] ℂ) → P.Φ s → ℝ),
      (∀ τ₁ τ₂ : P.Φ s,
        avgOverComplexEmbs F_s (fun emb ↦ μ emb τ₁) =
          avgOverComplexEmbs F_s (fun emb ↦ μ emb τ₂)) ∧
      (∑ τ : P.Φ s, avgOverComplexEmbs F_s (fun emb ↦ μ emb τ) =
        2 * (Module.finrank P.F (P.E s) : ℝ) *
            (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
          ERH.MarkedCotangent.stageDiscrCorrection P s) ∧
      ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation P s TM.s_upper F_s μ := by
  let R := canonicalScaledReciprocity (TM := TM) S powers hvac
  let : NumberField R.field := R.numberField
  let : Algebra TM.K R.field := (IntermediateField.inclusion R.extendsModel).toAlgebra
  let TM_R : ERH.ThetaModel P s := TM.extendField_of_v_eq_one hv R.field R.extendsModel
  obtain ⟨W, p_F, hp_F, hproj, hsec, powers_W⟩ :=
    exists_overfield_stage_with_exp_projection S R.extendsModel
  let : ModuleObj (𝓞 (P.E s)) S.principal.group := S.action
  let : ModuleObj (𝓞 (P.E s)) W.principal.group := W.action
  have hvac_W : W.geometricChart (TM := TM_R).chart.sectionFunction W.principal.section = TM_R.F_vac :=
    hsec.trans hvac
  let w := canonicalChartCoords S powers
  have hw : IsLieChart S.principal.group (genericBase TM.K)
      (canonicalChartOpen S powers) w (canonicalChartMatrices S powers) :=
    canonicalChart_isLieChart S powers
  have hw_F := isLieChart_pullChart hp_F hw
  obtain ⟨V', hV', w_sec, hz', -, hlat_z', hderiv_z', -⟩ := exists_linearChart_of_gl hw_F R.matrix
  let z' := linearChart hV' w_sec (pullChart p_F w)
  have hlat_eq : lieLattice W.principal.group z' =
      canonicalMarkedAxisLattice (TM := TM) S powers hvac := by
    rw [hlat_z', lieLattice_baseChange hp_F powers.relativeDimension hw]
    rfl
  have h_eig' : ∀ (τ : P.Φ s) (y : R.field),
      Pi.single τ y ∈ lieLattice W.principal.group z' ↔
        y ∈ (algebraMap (𝓞 R.field) R.field).range := by
    rw [hlat_eq]
    exact h_eig
  have hdual' : ∀ x : P.Φ s → ℂ,
      W.geometricChart (TM := TM_R).chart.coordinateDeriv z' (fun p ↦ TM_R.s_upper p.1 * x p.1) = x := by
    intro x
    let φ_emb : (P.Φ s → ℂ) →ₗ[ℂ] (P.Φ s × Unit → ℂ) :=
      { toFun := fun v p ↦ v p.1
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let φ_c : (P.Φ s → ℂ) →L[ℂ] (P.Φ s × Unit → ℂ) := LinearMap.toContinuousLinearMap φ_emb
    let eW : (P.Φ s → ℂ) →+ (Over.mk (New.Arakelov.complexBase R.field.val.toRingHom) ⟶ W.principal.group) :=
      W.chart.expMap.comp φ_emb.toAddMonoidHom
    have hφ0 : φ_c 0 = 0 := map_zero φ_c
    have heW_hol : HolomorphicAt (fun v ↦ (eW v).left) 0 := by
      intro U₀ f hf h0
      have h0' : LandsIn (W.chart.expMap 0).left U₀ := h0
      obtain ⟨hU_mem, hana⟩ := W.chart.holomorphic 0 hf h0'
      refine ⟨φ_c.continuous.continuousAt.eventually (hφ0.symm ▸ hU_mem), ?_⟩
      exact (hφ0.symm ▸ hana).comp (φ_c.analyticAt 0)
    have hderiv_pull (i : P.Φ s) (v : P.Φ s → ℂ) :
        chartDeriv (pullChart p_F w) R.field.val.toRingHom eW v i =
          S.chart.coordinateDeriv w (fun p ↦ v p.1) i := by
      have hfn : (fun u : P.Φ s → ℂ ↦ PointFn.ofSection (pullChart p_F w i) (of ℂ) (eW u).left) =
          ((fun y ↦ PointFn.ofSection (w i) (of ℂ) (S.chart.expMap y).left) ∘ φ_c) := by
        funext u
        rw [ofSection_pull (p := p_F) (w i)]
        change PointFn.ofSection (w i) (of ℂ) ((W.chart.expMap (fun p ↦ u p.1)).left ≫ p_F.left) = _
        rw [hproj (fun p ↦ u p.1)]
        rfl
      change fderiv ℂ (fun u ↦ PointFn.ofSection (pullChart p_F w i) (of ℂ) (eW u).left) 0 v = _
      rw [hfn]
      have h0S : LandsIn (S.chart.expMap 0).left (canonicalChartOpen S powers) := by
        rw [map_zero]
        exact hw.zero_landsIn (specMap_comp_genericBase TM.K.val.toRingHom)
      have hanaS : AnalyticAt ℂ (fun y ↦ PointFn.ofSection (w i) (of ℂ) (S.chart.expMap y).left) 0 :=
        (S.chart.holomorphic 0 (PointFn.isRegularOn_ofSection (w i)) h0S).2
      have hchain := HasFDerivAt.comp (x := (0 : P.Φ s → ℂ))
        (hφ0.symm ▸ hanaS.differentiableAt.hasFDerivAt) φ_c.hasFDerivAt
      rw [hchain.fderiv]
      rfl
    have hderiv_z'_eq (i : P.Φ s) (v : P.Φ s → ℂ) :
        W.chart.coordinateDeriv z' (fun p ↦ v p.1) i =
          fderiv ℂ (fun u ↦ PointFn.ofSection (z' i) (of ℂ) (eW u).left) 0 v := by
      have h0W : LandsIn (W.chart.expMap 0).left V' := by
        rw [map_zero]
        exact hz'.zero_landsIn (specMap_comp_genericBase R.field.val.toRingHom)
      have hanaW : AnalyticAt ℂ (fun y ↦ PointFn.ofSection (z' i) (of ℂ) (W.chart.expMap y).left) 0 :=
        (W.chart.holomorphic 0 (PointFn.isRegularOn_ofSection (z' i)) h0W).2
      have hchain := HasFDerivAt.comp (x := (0 : P.Φ s → ℂ))
        (hφ0.symm ▸ hanaW.differentiableAt.hasFDerivAt) φ_c.hasFDerivAt
      change fderiv ℂ (fun y ↦ PointFn.ofSection (z' i) (of ℂ) (W.chart.expMap y).left) 0 (φ_c v) =
        fderiv ℂ ((fun y ↦ PointFn.ofSection (z' i) (of ℂ) (W.chart.expMap y).left) ∘ φ_c) 0 v
      rw [hchain.fderiv]
      rfl
    funext i
    have hv_eq : (fun p : P.Φ s × Unit ↦ TM_R.s_upper p.1 * x p.1) =
        (fun p : P.Φ s × Unit ↦ (fun j ↦ TM.s_upper j * x j) p.1) := rfl
    change W.chart.coordinateDeriv z' (fun p ↦ TM_R.s_upper p.1 * x p.1) i = x i
    rw [hv_eq, hderiv_z'_eq i (fun j ↦ TM.s_upper j * x j),
      hderiv_z' R.field.val.toRingHom eW heW_hol i (fun j ↦ TM.s_upper j * x j)]
    have hcd_eq : chartDeriv (pullChart p_F w) R.field.val.toRingHom eW
        (fun j ↦ TM.s_upper j * x j) =
        R.matrix.val.map R.field.val *ᵥ x := by
      funext j
      rw [hderiv_pull j (fun l ↦ TM.s_upper l * x l)]
      exact (congrFun (R.native x) j).symm
    rw [hcd_eq, Matrix.mulVec_mulVec]
    change ((R.matrix⁻¹.val.map R.field.val * R.matrix.val.map R.field.val) *ᵥ x) i = x i
    rw [← Matrix.map_mul, show R.matrix⁻¹.val * R.matrix.val = 1 by simp,
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]
  let μ (η : R.field →ₐ[ℚ] ℂ) (τ : P.Φ s) : ℝ :=
    Real.log (‖(W.reciprocityWeil (TM := TM_R) powers_W hz' hdual' η.toRingHom).scale τ‖ ^ 2)
  have h_integ : ∀ τ : P.Φ s, (Pi.single τ 1 : P.Φ s → R.field) ∈
      lieLattice W.principal.group z' :=
    fun τ ↦ (h_eig' τ 1).2 ⟨1, map_one _⟩
  have h_idx := markedPrincipalCMStage_h_idx_of_markedThetaPowers (TM := TM_R) W powers_W hz' hdual' h_eig'
  have h_stage := faltingsHeight_eq_finrank_mul_bottomCMModelFamily_of_markedPrincipalCMStage
    W powers_W
  obtain ⟨_, raw, det⟩ := W.raw_and_detHeight (TM := TM_R) powers_W hvac_W (ERH.bottomCMModelFamily P)
    hz' hdual' h_integ h_idx h_stage
  exact ⟨R.field, R.numberField, μ,
    avgOverComplexEmbs_const_reciprocityWeil (TM := TM_R) W powers_W hz' hdual' h_eig', det, raw⟩

/-- **ULTIMATE GENERAL-`k` ZERO-ISOGENY, ZERO-`rowReps`, ZERO-`dual`, ZERO-`(U,w,m,hw)`,
ZERO-`M_bot`, ZERO-`e_F`, ZERO-`h_cyc`, ZERO-`powers`, ZERO-`law` Wave-30 `h_conj_yz` DISCHARGE:**
for **EVERY totally real number field `k`**, upgrades
`MarkedScaledRowConstancy.conj_yz_of_canonicalScaledReciprocity_rat` from `k = ℚ` to arbitrary `k`!
Outputs the **EXACT** 3-part `h_conj_yz P` payload of `ERH.main_of_thetaModel_cubicalSections`
(`EndpointInputs.lean:354–367`) from **ONLY** marked-axis primitivity `h_eig` on
`canonicalMarkedAxisLattice`! -/
theorem conj_yz_of_markedPrincipalCMStage_canonicalScaledReciprocity
    (P : Parameters k)
    (TM : ∀ s : ℕ, ERH.ThetaModel P s)
    (hv : ∀ s : ℕ, (TM s).v = 1)
    (G : ∀ s : ℕ, MarkedPrincipalCMStage P s (TM s).K)
    (powers : ∀ s : ℕ, HasMarkedThetaPowers (E := P.E s) (G s).principal (G s).uniformisation)
    (hvac : ∀ s : ℕ,
      (G s).geometricChart.chart.sectionFunction (G s).principal.section = (TM s).F_vac)
    {s₁ : ℕ}
    (h_eig : ∀ s : ℕ, s₁ ≤ s →
      let R := canonicalScaledReciprocity (TM := TM s) (G s) (powers s) (hvac s)
      letI : NumberField R.field := R.numberField
      ∀ (τ : P.Φ s) (y : R.field),
        Pi.single τ y ∈ canonicalMarkedAxisLattice (TM := TM s) (G s) (powers s) (hvac s) ↔
          y ∈ (algebraMap (𝓞 R.field) R.field).range) :
    ∃ (F : ℕ → IntermediateField ℚ ℂ) (_ : ∀ s, NumberField (F s))
      (μ_emb : ∀ s : ℕ, (F s →ₐ[ℚ] ℂ) → P.Φ s → ℝ),
      (∀ s : ℕ, s₁ ≤ s → ∀ (τ₁ τ₂ : P.Φ s),
        avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₁) =
          avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₂)) ∧
      (∀ s : ℕ, s₁ ≤ s →
        ∑ τ : P.Φ s, avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ) =
          2 * (Module.finrank P.F (P.E s) : ℝ) *
              (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
            ERH.MarkedCotangent.stageDiscrCorrection P s) ∧
      (∀ s : ℕ, s₁ ≤ s →
        ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation P s (TM s).s_upper (F s) (μ_emb s)) := by
  have atStage (s : ℕ) : ∃ (F_s : IntermediateField ℚ ℂ) (_ : NumberField F_s)
      (μ : (F_s →ₐ[ℚ] ℂ) → P.Φ s → ℝ), s₁ ≤ s →
      (∀ τ₁ τ₂ : P.Φ s,
        avgOverComplexEmbs F_s (fun emb ↦ μ emb τ₁) =
          avgOverComplexEmbs F_s (fun emb ↦ μ emb τ₂)) ∧
      (∑ τ : P.Φ s, avgOverComplexEmbs F_s (fun emb ↦ μ emb τ) =
        2 * (Module.finrank P.F (P.E s) : ℝ) *
            (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
          ERH.MarkedCotangent.stageDiscrCorrection P s) ∧
      ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation P s (TM s).s_upper F_s μ := by
    by_cases hs : s₁ ≤ s
    · obtain ⟨F_s, hNF_s, μ, hconst, hdet, hraw⟩ :=
        exists_conj_yz_stage_of_canonicalScaledReciprocity (TM s) (hv s) (G s) (powers s) (hvac s)
          (h_eig s hs)
      exact ⟨F_s, hNF_s, μ, fun _ ↦ ⟨hconst, hdet, hraw⟩⟩
    · exact ⟨(TM s).K, inferInstance, 0, fun h ↦ (hs h).elim⟩
  choose F hNF μ hμ using atStage
  exact ⟨F, hNF, μ,
    fun s hs ↦ (hμ s hs).1, fun s hs ↦ (hμ s hs).2.1, fun s hs ↦ (hμ s hs).2.2⟩

/-- **ULTIMATE GENERAL-`k` ZERO-ISOGENY, ZERO-`rowReps`, ZERO-`dual`, ZERO-`(U,w,m,hw)`,
ZERO-`M_bot`, ZERO-`h_cyc` eventual-stage `ERH.HasOneSidedConjugateDatum` caller:**
for EVERY totally real number field `k`, derives `∃ s₀, ∀ s ≥ s₀, ERH.HasOneSidedConjugateDatum P s (TM s).s_upper`
from ONLY `hAvg` + marked-axis primitivity `h_eig` on `canonicalMarkedAxisLattice`! -/
theorem eventually_hasOneSidedConjugateDatum_of_markedPrincipalCMStage_canonicalScaledReciprocity
    (P : Parameters k)
    (TM : ∀ s : ℕ, ERH.ThetaModel P s)
    (hv : ∀ s : ℕ, (TM s).v = 1)
    (G : ∀ s : ℕ, MarkedPrincipalCMStage P s (TM s).K)
    (powers : ∀ s : ℕ, HasMarkedThetaPowers (E := P.E s) (G s).principal (G s).uniformisation)
    (hvac : ∀ s : ℕ,
      (G s).geometricChart.chart.sectionFunction (G s).principal.section = (TM s).F_vac)
    (hAvg : ERH.YuanZhangAveraged P (ERH.bottomCMModelFamily P).height)
    {s₁ : ℕ}
    (h_eig : ∀ s : ℕ, s₁ ≤ s →
      let R := canonicalScaledReciprocity (TM := TM s) (G s) (powers s) (hvac s)
      letI : NumberField R.field := R.numberField
      ∀ (τ : P.Φ s) (y : R.field),
        Pi.single τ y ∈ canonicalMarkedAxisLattice (TM := TM s) (G s) (powers s) (hvac s) ↔
          y ∈ (algebraMap (𝓞 R.field) R.field).range) :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ERH.HasOneSidedConjugateDatum P s (TM s).s_upper := by
  obtain ⟨F, hNF, μ_emb, hμ_const, hμ_det, h_raw⟩ :=
    conj_yz_of_markedPrincipalCMStage_canonicalScaledReciprocity P TM hv G powers hvac h_eig
  exact ERH.FirstMapVacuumBound.eventually_hasOneSidedConjugateDatum_of_rawShimura
    (ERH.ThetaModel.sourceProfile TM) F μ_emb
    (fun s hs τ ↦ ERH.MarkedCotangent.avgOverComplexEmbs_eq_neg_log_bigOmega_of_faltingsHeight_detHeight
      P s (ERH.bottomCMModelFamily P) hAvg (μ_emb s) (hμ_const s hs) (hμ_det s hs) τ)
    h_raw

end FlagshipCanonicalDischarge

end ERH.UnconditionalCMScaleConstancy

end
