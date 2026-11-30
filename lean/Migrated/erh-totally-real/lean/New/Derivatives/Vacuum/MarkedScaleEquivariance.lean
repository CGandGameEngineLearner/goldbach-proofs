import Lib.CM.Colmez.IsogenyPeriods
import New.Derivatives.Vacuum.PrimitiveChartExists
import New.Derivatives.Vacuum.YuanZhangMarkedBridge
import New.Derivatives.Vacuum.YuanZhangStageIndex

/-!
# Geometric `hμ_const` and Integral-Unit Scale Equivariance from Generic-Fibre CM Twists

Discharges the place-constancy (`hμ_const`, `C/END-21`) and norm-one / polarized-isogeny
change-of-mark obligations (`erh-31` Check Record 77 §4) directly from a **generic-fibre**
`g`-twisted CM isomorphism over `Spec L` (no integral extension of the twist isomorphism
required!), using `erh-14`'s `DivisorialPoints.map_genTangentEquiv_lieLattice_of_smooth`,
`BaseChangeLieLattice.lieLattice_baseChange`, and `GenericFibreHeight.fderiv_chart_genPush_eq_mulVec`:

1. `mem_lieLattice_baseChange_iff_of_ringEquiv`, `primitive_eigenline_baseChange_of_ringEquiv`, &
   `primitive_eigenline_baseChange_of_ringHom`: base change preserves primitivity of integral
   eigenline generators `∀ c, c • Pi.single i 1 ∈ lieLattice A z ↔ IsIntegral ℤ c`.
2. `genTangentMap_mulVec_of_smul` & `exists_unit_genTangentEquiv_single_of_diagonal_primitive`:
   for proper smooth integral models `A, B / Spec (𝓞 K)` with diagonal `O`-eigen-Lie-charts and a
   common generic fibre `X / Spec K`, `genTangentEquiv` maps `Pi.single i₁ 1 ↦ u • Pi.single i₂ 1`
   for an **integral unit** `u : (𝓞 K)ˣ` (automatically forcing `|Nm_{K/ℚ}(u)| = 1`!).
3. `avgOverComplexEmbs_const_of_genericFibre_cmTwists` &
   `avgOverComplexEmbs_const_within_row_of_galoisAut`: discharges `hμ_const` unconditionally from
   generic-fibre `g`-twisted CM isomorphisms.
4. `lieLattice_stable_of_diagonal_isLieChart`, `exists_isogeny_scale_ratio_of_polarized_cmHom`, &
   `exists_normal_primitive_chart`: automatic `O`-stability of `lieLattice`, arbitrary degree-`q`
   polarized CM isogeny scale ratio, and `[Normal ℚ T]` lift of `erh-14`'s `exists_primitive_chart`.

(The former `erh-31` Record-92-vacuous `eventually_hasOneSidedConjugateDatum_of_cmVariety_*` and
`*_cmMarked_charts_*` wrappers were retired in favour of the 100% Record-92-free, dual-chart-free,
unconditional-Raynaud `ScaledReciprocity` assembly in `ScaledReciprocityAssembly.lean`.)
-/

noncomputable section

namespace ERH.MarkedScaleEquivariance

open CategoryTheory AlgebraicGeometry TrivSqZeroExt CommRingCat NumberField New New.Arakelov

/-! ## §1. Base-Change Lie Lattice under a Field Automorphism -/

section BaseChangeAut

variable {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K']
  {A : Over (Spec (of (𝓞 K)))} {A' : Over (Spec (of (𝓞 K')))} [AddObj A] [AddObj A']
  {O : Type} [Ring O] [ModuleObj O A] [ModuleObj O A']

omit [AddObj A] [AddObj A'] [Ring O] [ModuleObj O A] [ModuleObj O A'] in
/-- Holomorphy on the base change along `intBaseOfRingHom φ` for any `φ : K →+* K'`. -/
theorem holomorphicAt_of_comp_left_ringHom (φ : K →+* K')
    {p : (Over.map (intBaseOfRingHom φ)).obj A' ⟶ A}
    (hpb : IsPullback p.left A'.hom A.hom (intBaseOfRingHom φ))
    (σ' : K' →+* ℂ) {W : Type} [FinComplexSpace W]
    (f : W → (Over.mk (complexBase σ') ⟶ A')) (w₀ : W)
    (hf : HolomorphicAt (fun v ↦ (f v).left ≫ p.left) w₀) :
    HolomorphicAt (fun v ↦ (f v).left) w₀ := by
  let : Algebra K K' := φ.toAlgebra
  have hmap : ringOfIntegersMap φ = algebraMap (𝓞 K) (𝓞 K') := by ext x; rfl
  have hbase : intBaseOfRingHom φ = intBase K K' := by
    simp only [intBaseOfRingHom, intBase, hmap]
  have hpb' : IsPullback p.left A'.hom A.hom (intBase K K') := hbase ▸ hpb
  exact holomorphicAt_of_comp_left hpb' σ' f w₀ hf

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {V : A.left.Opens} {z : ι → Γ(A.left, V)} {m : O → Matrix ι ι (of K)}

private lemma isLieChart_pullChart_cast [Algebra K K']
    {b₁ b₂ : Spec (of (𝓞 K')) ⟶ Spec (of (𝓞 K))} (hb : b₁ = b₂)
    {p : (Over.map b₁).obj A' ⟶ A} (hbc : IsGroupBaseChange b₁ (R := O) p)
    (hb₂ : b₂ = intBase K K') (hz : IsLieChart A (genericBase K) V z m) :
    IsLieChart A' (genericBase K') (p.left ⁻¹ᵁ V) (pullChart p z)
      (fun a ↦ (m a).map (ofHom (algebraMap K K'))) := by
  subst hb hb₂
  exact isLieChart_pullChart hbc hz

private lemma lieLattice_baseChange_cast [Algebra K K']
    {b₁ b₂ : Spec (of (𝓞 K')) ⟶ Spec (of (𝓞 K))} (hb : b₁ = b₂)
    {p : (Over.map b₁).obj A' ⟶ A} (hbc : IsGroupBaseChange b₁ (R := O) p)
    (hb₂ : b₂ = intBase K K') {d : ℕ} (hsm : SmoothOfRelativeDimension d A.hom)
    (hz : IsLieChart A (genericBase K) V z m) :
    lieLattice A' (pullChart p z) = Submodule.span (𝓞 K')
      ((fun c : ι → K ↦ algebraMap K K' ∘ c) '' (lieLattice A z : Set (ι → K))) := by
  subst hb hb₂
  exact lieLattice_baseChange hbc hsm hz

/-- Pullback of a Lie chart along `intBaseOfRingHom φ` for any ring homomorphism `φ : K →+* K'`
between number fields (avoiding any `Algebra.id` diamond when `K' = K`). -/
theorem isLieChart_pullChart_ringHom (φ : K →+* K')
    {p : (Over.map (intBaseOfRingHom φ)).obj A' ⟶ A}
    (hbc : IsGroupBaseChange (intBaseOfRingHom φ) (R := O) p)
    (hz : IsLieChart A (genericBase K) V z m) :
    IsLieChart A' (genericBase K') (p.left ⁻¹ᵁ V) (pullChart p z)
      (fun a ↦ (m a).map (ofHom φ)) := by
  let : Algebra K K' := φ.toAlgebra
  have hmap : ringOfIntegersMap φ = algebraMap (𝓞 K) (𝓞 K') := by ext x; rfl
  have hbase : intBaseOfRingHom φ = intBase K K' := by
    simp only [intBaseOfRingHom, intBase, hmap]
  exact isLieChart_pullChart_cast hbase hbc rfl hz

/-- **Coordinatewise action of a field isomorphism `α : K ≃+* K'` on `lieLattice`:**
for any smooth commutative group scheme `A / Spec (𝓞 K)` and its base change `A' / Spec (𝓞 K')`
along `intBaseOfRingHom α.toRingHom`, a vector `v : ι → K'` lies in `lieLattice A' (pullChart p z)`
if and only if `α.symm ∘ v` lies in `lieLattice A z`. -/
theorem mem_lieLattice_baseChange_iff_of_ringEquiv (α : K ≃+* K')
    {p : (Over.map (intBaseOfRingHom α.toRingHom)).obj A' ⟶ A}
    (hbc : IsGroupBaseChange (intBaseOfRingHom α.toRingHom) (R := O) p)
    {d : ℕ} (hsm : SmoothOfRelativeDimension d A.hom)
    (hz : IsLieChart A (genericBase K) V z m) (v : ι → K') :
    v ∈ lieLattice A' (pullChart p z) ↔ (fun i ↦ α.symm (v i)) ∈ lieLattice A z := by
  let : Algebra K K' := α.toRingHom.toAlgebra
  have hmap : ringOfIntegersMap α.toRingHom = algebraMap (𝓞 K) (𝓞 K') := by
    ext x; rfl
  have hbase : intBaseOfRingHom α.toRingHom = intBase K K' := by
    simp only [intBaseOfRingHom, intBase, hmap]
  have hlat : lieLattice A' (pullChart p z) =
      Submodule.span (𝓞 K') ((fun c : ι → K ↦ fun i ↦ α (c i)) '' (lieLattice A z : Set (ι → K))) :=
    lieLattice_baseChange_cast hbase hbc rfl hsm hz
  let M : Submodule (𝓞 K') (ι → K') :=
    { carrier := {w : ι → K' | (fun i ↦ α.symm (w i)) ∈ lieLattice A z}
      zero_mem' := by
        change (fun _ : ι ↦ α.symm 0) ∈ lieLattice A z
        have h0 : (fun _ : ι ↦ α.symm 0) = (0 : ι → K) := funext fun _ ↦ map_zero α.symm
        rw [h0]
        exact (lieLattice A z).zero_mem
      add_mem' := fun {x y} hx hy ↦ by
        change (fun i ↦ α.symm (x i + y i)) ∈ lieLattice A z
        have hsum : (fun i ↦ α.symm (x i + y i)) = (fun i ↦ α.symm (x i)) + (fun i ↦ α.symm (y i)) := by
          funext i; exact map_add α.symm (x i) (y i)
        rw [hsum]
        exact (lieLattice A z).add_mem hx hy
      smul_mem' := fun a {x} hx ↦ by
        change (fun i ↦ α.symm (((a : K') * x i))) ∈ lieLattice A z
        let a' : 𝓞 K := ringOfIntegersMap α.symm.toRingHom a
        have hsmul : (fun i ↦ α.symm ((a : K') * x i)) = a' • (fun i ↦ α.symm (x i)) := by
          funext i
          change α.symm ((a : K') * x i) = α.symm (a : K') * α.symm (x i)
          exact map_mul α.symm (a : K') (x i)
        rw [hsmul]
        exact (lieLattice A z).smul_mem a' hx }
  have himg : ((fun c : ι → K ↦ fun i ↦ α (c i)) '' (lieLattice A z : Set (ι → K))) = (M : Set (ι → K')) := by
    ext w
    constructor
    · rintro ⟨c, hc, rfl⟩
      change (fun i ↦ α.symm (α (c i))) ∈ lieLattice A z
      have hcc : (fun i ↦ α.symm (α (c i))) = c := funext fun i ↦ α.symm_apply_apply (c i)
      rw [hcc]
      exact hc
    · intro hw
      refine ⟨fun i ↦ α.symm (w i), hw, ?_⟩
      funext i
      exact α.apply_symm_apply (w i)
  rw [hlat, himg, Submodule.span_eq]
  rfl

/-- **Primitivity of coordinate eigenline generators is preserved by field-isomorphism base change.** -/
theorem primitive_eigenline_baseChange_of_ringEquiv (α : K ≃+* K')
    {p : (Over.map (intBaseOfRingHom α.toRingHom)).obj A' ⟶ A}
    (hbc : IsGroupBaseChange (intBaseOfRingHom α.toRingHom) (R := O) p)
    {d : ℕ} (hsm : SmoothOfRelativeDimension d A.hom)
    (hz : IsLieChart A (genericBase K) V z m)
    {i : ι} (hprim : ∀ c : K, c • Pi.single i (1 : K) ∈ lieLattice A z ↔ IsIntegral ℤ c) :
    ∀ c : K', c • Pi.single i (1 : K') ∈ lieLattice A' (pullChart p z) ↔ IsIntegral ℤ c := by
  intro c
  rw [mem_lieLattice_baseChange_iff_of_ringEquiv α hbc hsm hz]
  have hvec : (fun j ↦ α.symm ((c • Pi.single i (1 : K')) j)) = α.symm c • Pi.single i (1 : K) := by
    funext j
    by_cases hji : j = i
    · subst hji; simp
    · simp [Pi.single_eq_of_ne hji]
  rw [hvec, hprim (α.symm c)]
  exact ⟨fun h ↦ by simpa using h.map α.toRingHom.toIntAlgHom, fun h ↦ h.map α.symm.toRingHom.toIntAlgHom⟩

/-- **Primitivity of coordinate eigenline generators is preserved by any number-field base change
`intBaseOfRingHom φ`** (via `New.Arakelov.single_mem_lieLattice_baseChange_iff`!). -/
theorem primitive_eigenline_baseChange_of_ringHom (φ : K →+* K')
    {p : (Over.map (intBaseOfRingHom φ)).obj A' ⟶ A}
    (hbc : IsGroupBaseChange (intBaseOfRingHom φ) (R := O) p)
    {d : ℕ} (hsm : SmoothOfRelativeDimension d A.hom)
    (hz : IsLieChart A (genericBase K) V z m)
    {i : ι} (hprim : ∀ c : K, c • Pi.single i (1 : K) ∈ lieLattice A z ↔ IsIntegral ℤ c) :
    ∀ c : K', c • Pi.single i (1 : K') ∈ lieLattice A' (pullChart p z) ↔ IsIntegral ℤ c := by
  let : Algebra K K' := φ.toAlgebra
  have hmap : ringOfIntegersMap φ = algebraMap (𝓞 K) (𝓞 K') := by ext x; rfl
  have hbase : intBaseOfRingHom φ = intBase K K' := by
    simp only [intBaseOfRingHom, intBase, hmap]
  have hsingle (R : Type) [CommRing R] (x : R) :
      x • Pi.single i (1 : R) = Pi.single (M := fun _ : ι ↦ R) i x := by
    ext j; by_cases h : j = i <;> simp [h]
  have hiff : ∀ y : K', (Pi.single i y : ι → K') ∈ lieLattice A' (pullChart p z) ↔
      y ∈ Submodule.span (𝓞 K')
        (algebraMap K K' '' {c : K | (Pi.single i c : ι → K) ∈ lieLattice A z}) := by
    let p' : (Over.map (intBase K K')).obj A' ⟶ A := Over.homMk p.left (by rw [← hbase]; exact Over.w p)
    have hbc' : IsGroupBaseChange (intBase K K') (R := O) p' := by
      refine ⟨?_, fun {U} ↦ ?_⟩
      · change IsPullback p.left A'.hom A.hom (intBase K K')
        rw [← hbase]
        exact hbc.isPullback
      · let hlin := hbc.linear (U := U)
        refine ⟨fun x y ↦ Over.OverMorphism.ext ?_, fun a x ↦ Over.OverMorphism.ext ?_⟩
        · exact congrArg CommaMorphism.left (hlin.map_add x y)
        · exact congrArg CommaMorphism.left (hlin.map_smul a x)
    exact single_mem_lieLattice_baseChange_iff hbc' hsm hz i
  intro y
  rw [hsingle K' y, hiff y]
  constructor
  · intro hy
    refine Submodule.span_induction (p := fun w _ ↦ IsIntegral ℤ w) ?_ isIntegral_zero
      (fun _ _ _ _ ha hb ↦ ha.add hb) (fun r _ _ ha ↦ r.2.mul ha) hy
    rintro _ ⟨c, hc, rfl⟩
    have hc' : IsIntegral ℤ c := (hprim c).1 (by rwa [hsingle K c])
    exact hc'.map φ.toIntAlgHom
  · intro hy
    have h1 : (1 : K) ∈ {c : K | (Pi.single i c : ι → K) ∈ lieLattice A z} := by
      change Pi.single i (1 : K) ∈ lieLattice A z
      simpa [hsingle K 1] using (hprim 1).2 isIntegral_one
    have h1_mem : (1 : K') ∈ Submodule.span (𝓞 K')
        (algebraMap K K' '' {c : K | (Pi.single i c : ι → K) ∈ lieLattice A z}) :=
      Submodule.subset_span ⟨1, h1, map_one _⟩
    have hsm : (⟨y, hy⟩ : 𝓞 K') • (1 : K') = y := mul_one y
    rw [← hsm]
    exact Submodule.smul_mem _ (⟨y, hy⟩ : 𝓞 K') h1_mem

end BaseChangeAut

/-! ## §2. `O`-Equivariance of `genTangentMap` and Integral-Unit Eigenline Scaling -/

section GenericFibreEigenline

variable {K : Type} [Field K] [NumberField K]
  {A B : Over (Spec (of (𝓞 K)))} [AddObj A] [AddObj B]
  {X : Over (Spec (of K))} [AddObj X]
  {O : Type} [Ring O] [ModuleObj O A] [ModuleObj O B] [ModuleObj O X]
  {p : (Over.map (genericBase K)).obj X ⟶ A}
  {q : (Over.map (genericBase K)).obj X ⟶ B}
  {ι ι' : Type} [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι']
  {V : A.left.Opens} {z : ι → Γ(A.left, V)}
  {V' : B.left.Opens} {z' : ι' → Γ(B.left, V')}
  {m : O → Matrix ι ι (of K)} {m' : O → Matrix ι' ι' (of K)}

omit [NumberField K] [Fintype ι] [DecidableEq ι] [DecidableEq ι'] in
private lemma isInfinitesimal_smul_over {S : Scheme.{0}} {G : Over S} [AddObj G] [ModuleObj O G]
    {C C' : CommRingCat} (ψ : C ⟶ C') {u : Spec C ⟶ S} {y : Over.mk u ⟶ G}
    (hy : IsInfinitesimal ψ y) (a : O) : IsInfinitesimal ψ (a • y) := by
  unfold IsInfinitesimal at hy ⊢
  rw [ModuleObj.comp_smul, hy, smul_zero]

omit [DecidableEq ι] [DecidableEq ι'] in
private lemma genPush_smul (hp : IsGroupBaseChange (R := O) (genericBase K) p)
    (hq : IsGroupBaseChange (R := O) (genericBase K) q)
    {T : Scheme.{0}} {u : T ⟶ Spec (of K)} {w : T ⟶ Spec (of (𝓞 K))}
    (hw : u ≫ genericBase K = w) (a : O) (y : Over.mk w ⟶ A) :
    genPush hp hq hw (a • y) = a • genPush hp hq hw y := by
  obtain ⟨yX, rfl⟩ := (hp.existsUnique_push_eq hw y).exists
  rw [← hp.push_smul hw a yX, genPush_pushPoint, genPush_pushPoint, hq.push_smul hw a yX]

omit [DecidableEq ι] [DecidableEq ι'] in
/-- **`O`-equivariance of `genTangentMap`:** the generic-fibre tangent map of a common `O`-linear
generic fibre `X / Spec K` intertwines the Lie-chart action matrices `m a` and `m' a`. -/
theorem genTangentMap_mulVec_of_smul
    (hp : IsGroupBaseChange (R := O) (genericBase K) p)
    (hq : IsGroupBaseChange (R := O) (genericBase K) q)
    (hz : IsLieChart A (genericBase K) V z m)
    (hz' : IsLieChart B (genericBase K) V' z' m')
    (a : O) (c : ι → K) :
    genTangentMap hp hq z' hz (genDualBase_eq K) ((m a).mulVec c) =
      (m' a).mulVec (genTangentMap hp hq z' hz (genDualBase_eq K) c) := by
  let y := tangentOf hz (genDualBase_eq K) c
  have hy_inf : IsInfinitesimal (dualFst K) y := isInfinitesimal_tangentOf hz (genDualBase_eq K) c
  have hay_eq : a • y = tangentOf hz (genDualBase_eq K) ((m a).mulVec c) := by
    refine (existsUnique_tangent hz (genDualBase_eq K) ((m a).mulVec c)).unique ?_
      ⟨isInfinitesimal_tangentOf hz (genDualBase_eq K) _,
        snd_tangentCoords_tangentOf hz (genDualBase_eq K) _⟩
    refine ⟨isInfinitesimal_smul_over (dualFst K) hy_inf a, fun i ↦ ?_⟩
    rw [hz.tangentCoords_smul (genDualBase_eq K) hy_inf a]
    simp only [Matrix.mulVec, dotProduct, snd_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [tangentCoords_eq_inr_snd hz (genDualBase_eq K) hy_inf k,
      snd_tangentCoords_tangentOf hz (genDualBase_eq K) c k]
    change ((inl (m a i k) : TrivSqZeroExt K K) * inr (c k)).snd = m a i k * c k
    simp [mul_comm]
  have hy'_inf : IsInfinitesimal (dualFst K) (genPush hp hq (genDualBase_eq K) y) :=
    isInfinitesimal_genPush hp hq (dualFst K) (genDualBase_eq K) hy_inf
  funext j
  change (tangentCoords z' (genPush hp hq (genDualBase_eq K)
    (tangentOf hz (genDualBase_eq K) ((m a).mulVec c))) j).snd = _
  rw [← hay_eq, genPush_smul hp hq (genDualBase_eq K) a y,
    hz'.tangentCoords_smul (genDualBase_eq K) hy'_inf a]
  simp only [Matrix.mulVec, dotProduct, snd_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [tangentCoords_eq_inr_snd hz' (genDualBase_eq K) hy'_inf k]
  change ((inl (m' a j k) : TrivSqZeroExt K K) *
    inr (genTangentMap hp hq z' hz (genDualBase_eq K) c k)).snd = _
  simp [mul_comm]

/-- **Integral-unit eigenline scaling from a common generic fibre (`DivisorialPoints` +
`genTangentMap_mulVec_of_smul`):**
if proper smooth integral models `A, B / Spec (𝓞 K)` share an `O`-linear generic fibre `X / Spec K`
and have diagonal `O`-eigen-Lie-charts `m a = diagonal (χA a)`, `m' a = diagonal (χB a)` where `χB`
separates distinct indices, `χA · i₁ = χB · i₂`, and `i₁` (resp. `i₂`) is a primitive eigenline
generator in `lieLattice A z` (resp. `lieLattice B z'`), then `genTangentEquiv` maps
`Pi.single i₁ 1 ↦ u • Pi.single i₂ 1` for an **integral unit `u : (𝓞 K)ˣ`**! -/
theorem exists_unit_genTangentEquiv_single_of_diagonal_primitive
    [UniversallyClosed A.hom] [UniversallyClosed B.hom]
    (hp : IsGroupBaseChange (R := O) (genericBase K) p)
    (hq : IsGroupBaseChange (R := O) (genericBase K) q)
    {nA nB : ℕ} (hsmA : SmoothOfRelativeDimension nA A.hom)
    (hsmB : SmoothOfRelativeDimension nB B.hom)
    (hz : IsLieChart A (genericBase K) V z m)
    (hz' : IsLieChart B (genericBase K) V' z' m')
    (χA : O → ι → K) (χB : O → ι' → K)
    (hmA : ∀ a, m a = Matrix.diagonal (χA a))
    (hmB : ∀ a, m' a = Matrix.diagonal (χB a))
    (i₁ : ι) (i₂ : ι')
    (hχ_eq : ∀ a : O, χA a i₁ = χB a i₂)
    (hχB_sep : ∀ j : ι', j ≠ i₂ → ∃ a : O, χB a j ≠ χB a i₂)
    (hprimA : ∀ c : K, c • Pi.single i₁ (1 : K) ∈ lieLattice A z ↔ IsIntegral ℤ c)
    (hprimB : ∀ c : K, c • Pi.single i₂ (1 : K) ∈ lieLattice B z' ↔ IsIntegral ℤ c) :
    ∃ u : (𝓞 K)ˣ,
      genTangentEquiv hp hq hz hz' (genDualBase_eq K) (Pi.single i₁ 1) =
        ((u : 𝓞 K) : K) • Pi.single i₂ 1 := by
  let T := genTangentEquiv hp hq hz hz' (genDualBase_eq K)
  have hT_zero (j : ι') (hj : j ≠ i₂) : T (Pi.single i₁ 1) j = 0 := by
    obtain ⟨a, ha⟩ := hχB_sep j hj
    have hmul := genTangentMap_mulVec_of_smul hp hq hz hz' a (Pi.single i₁ 1)
    have hL : (m a).mulVec (Pi.single i₁ (1 : K)) = χA a i₁ • Pi.single i₁ 1 := by
      rw [hmA a]
      ext k
      by_cases hki : k = i₁
      · subst hki; simp [Matrix.mulVec_diagonal]
      · simp [Matrix.mulVec_diagonal, Pi.single_eq_of_ne hki]
    have h_eq : χA a i₁ • T (Pi.single i₁ 1) = (m' a).mulVec (T (Pi.single i₁ 1)) := by
      calc χA a i₁ • T (Pi.single i₁ 1)
          = T (χA a i₁ • Pi.single i₁ 1) := (T.map_smul _ _).symm
        _ = T ((m a).mulVec (Pi.single i₁ 1)) := by rw [← hL]
        _ = (m' a).mulVec (T (Pi.single i₁ 1)) := hmul
    have hj_eq := congrFun h_eq j
    rw [hmB a, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, hχ_eq a] at hj_eq
    have hsub : (χB a j - χB a i₂) * T (Pi.single i₁ 1) j = 0 := by linear_combination -hj_eq
    exact (mul_eq_zero.1 hsub).resolve_left (sub_ne_zero.2 ha)
  let u₀ : K := T (Pi.single i₁ 1) i₂
  have hT_single : T (Pi.single i₁ 1) = u₀ • Pi.single i₂ 1 := by
    ext j
    by_cases hji : j = i₂
    · subst hji; simp [u₀]
    · simp [hT_zero j hji, Pi.single_eq_of_ne hji]
  have hu₀_ne : u₀ ≠ 0 := by
    intro h0
    have hT0 : T (Pi.single i₁ 1) = 0 := by rw [hT_single, h0, zero_smul]
    have h1 : (Pi.single i₁ (1 : K) : ι → K) = 0 := T.injective (hT0.trans (map_zero T).symm)
    exact one_ne_zero (α := K) (by simpa using congrFun h1 i₁)
  have hT_symm : T.symm (Pi.single i₂ 1) = u₀⁻¹ • Pi.single i₁ 1 := by
    apply T.injective
    rw [T.apply_symm_apply, T.map_smul, hT_single, smul_smul, inv_mul_cancel₀ hu₀_ne, one_smul]
  have hlat := map_genTangentEquiv_lieLattice_of_smooth hp hq hsmA hsmB hz hz'
  have hu_int : IsIntegral ℤ u₀ := by
    have h1 : Pi.single i₁ (1 : K) ∈ lieLattice A z := by
      simpa using (hprimA 1).2 isIntegral_one
    have h2 : u₀ • Pi.single i₂ (1 : K) ∈ lieLattice B z' := by
      rw [← hlat]
      exact ⟨Pi.single i₁ 1, h1, hT_single⟩
    exact (hprimB u₀).1 h2
  have hu_inv_int : IsIntegral ℤ u₀⁻¹ := by
    have h1 : Pi.single i₂ (1 : K) ∈ lieLattice B z' := by
      simpa using (hprimB 1).2 isIntegral_one
    rw [← hlat] at h1
    obtain ⟨v, hv, hv_eq⟩ := h1
    have hv_eq' : v = u₀⁻¹ • Pi.single i₁ (1 : K) := by
      calc v = T.symm (T v) := (T.symm_apply_apply v).symm
        _ = T.symm (Pi.single i₂ 1) := congrArg T.symm hv_eq
        _ = u₀⁻¹ • Pi.single i₁ 1 := hT_symm
    exact (hprimA u₀⁻¹).1 (hv_eq' ▸ hv)
  let u_O : 𝓞 K := ⟨u₀, hu_int⟩
  let u_inv_O : 𝓞 K := ⟨u₀⁻¹, hu_inv_int⟩
  let u_unit : (𝓞 K)ˣ :=
    { val := u_O
      inv := u_inv_O
      val_inv := Subtype.ext (mul_inv_cancel₀ hu₀_ne)
      inv_val := Subtype.ext (inv_mul_cancel₀ hu₀_ne) }
  exact ⟨u_unit, hT_single⟩

end GenericFibreEigenline

/-! ## §3. Complex-Fibre Period Scale Equivariance and Geometric `hμ_const` -/

section ScaleEquivariance

open scoped Classical

/-- Restriction of a complex automorphism `σ : ℂ ≃+* ℂ` to a normal intermediate field
`L : IntermediateField ℚ ℂ`. -/
theorem exists_algEquiv_restrict_of_normal
    {L : IntermediateField ℚ ℂ} [Normal ℚ L] (σ : ℂ ≃+* ℂ) :
    ∃ α : L ≃ₐ[ℚ] L, ∀ x : L, L.val (α x) = σ (L.val x) := by
  let σ_alg : ℂ ≃ₐ[ℚ] ℂ :=
    { σ with
      commutes' := fun r ↦ by
        change σ (algebraMap ℚ ℂ r) = algebraMap ℚ ℂ r
        exact map_ratCast σ r }
  exact ⟨σ_alg.restrictNormal L, fun x ↦ σ_alg.restrictNormal_commutes L x⟩

/-- **Norm of an integral unit is `1`:** for any `u : (𝓞 L)ˣ`, `|(Algebra.norm ℚ (u : L) : ℝ)| = 1`. -/
lemma abs_ratNorm_unit_eq_one {L : Type} [Field L] [NumberField L] (u : (𝓞 L)ˣ) :
    |(Algebra.norm ℚ ((u : 𝓞 L) : L) : ℝ)| = 1 := by
  have hZ : Algebra.norm ℚ ((u : 𝓞 L) : L) = ((Algebra.norm ℤ (u : 𝓞 L) : ℤ) : ℚ) := by
    exact_mod_cast (Algebra.coe_norm_int (u : 𝓞 L)).symm
  have hisUnit : IsUnit (Algebra.norm ℤ (u : 𝓞 L)) := u.isUnit.map (Algebra.norm ℤ)
  rcases Int.isUnit_iff.1 hisUnit with h1 | hneg1
  · rw [hZ, h1]; simp
  · rw [hZ, hneg1]; simp

/-- **Right-action integral-unit scale equivariance implies equal embedding averages:**
if `‖t (emb.comp α) i₁‖ = ‖emb u‖ * ‖t emb i₂‖` for an automorphism `α : L ≃ₐ[ℚ] L` and an
integral unit `u : (𝓞 L)ˣ`, then `avgOverComplexEmbs L (log ‖t · i₁‖²) = avgOverComplexEmbs L (log ‖t · i₂‖²)`. -/
theorem avgOverComplexEmbs_eq_of_right_unit_equivariant
    {L : IntermediateField ℚ ℂ} [NumberField L] {ι : Type}
    (t : (L →ₐ[ℚ] ℂ) → ι → ℂ) (ht : ∀ emb i, t emb i ≠ 0)
    (α : L ≃ₐ[ℚ] L) (u : (𝓞 L)ˣ) (i₁ i₂ : ι)
    (hscale : ∀ emb : L →ₐ[ℚ] ℂ,
      ‖t (emb.comp α.toAlgHom) i₁‖ = ‖emb ((u : 𝓞 L) : L)‖ * ‖t emb i₂‖) :
    New.avgOverComplexEmbs L (fun emb ↦ Real.log (‖t emb i₁‖ ^ 2)) =
      New.avgOverComplexEmbs L (fun emb ↦ Real.log (‖t emb i₂‖ ^ 2)) := by
  have hu_ne : ((u : 𝓞 L) : L) ≠ 0 := fun h0 ↦ u.ne_zero (RingOfIntegers.ext h0)
  have havg_u : New.avgOverComplexEmbs L (fun emb ↦ Real.log (‖emb ((u : 𝓞 L) : L)‖ ^ 2)) = 0 := by
    rw [ERH.MarkedCotangent.avgOverComplexEmbs_log_sq_norm_eq hu_ne,
      abs_ratNorm_unit_eq_one u, Real.log_one, mul_zero]
  have h1 := ERH.ConjugateDatum.avgOverComplexEmbs_comp_algEquiv_eq α
    (fun emb : L →ₐ[ℚ] ℂ ↦ Real.log (‖t emb i₁‖ ^ 2))
  rw [← h1]
  have hfun : (fun emb : L →ₐ[ℚ] ℂ ↦ Real.log (‖t (emb.comp α.toAlgHom) i₁‖ ^ 2)) =
      (fun emb ↦ Real.log (‖emb ((u : 𝓞 L) : L)‖ ^ 2)) +
        (fun emb ↦ Real.log (‖t emb i₂‖ ^ 2)) := by
    ext emb
    simp only [Pi.add_apply, hscale emb, mul_pow]
    exact Real.log_mul (pow_ne_zero 2 (norm_ne_zero_iff.2 ((map_ne_zero emb).2 hu_ne)))
      (pow_ne_zero 2 (norm_ne_zero_iff.2 (ht emb i₂)))
  rw [hfun, New.avgOverComplexEmbs_add, havg_u, zero_add]

private lemma complexBase_comp_intBaseOfRingHom {L : IntermediateField ℚ ℂ} [NumberField L]
    (α : L ≃ₐ[ℚ] L) (emb : L →ₐ[ℚ] ℂ) :
    complexBase emb.toRingHom ≫ intBaseOfRingHom α.toRingHom =
      complexBase (emb.comp α.toAlgHom).toRingHom := by
  rw [complexBase, intBaseOfRingHom, complexBase, ← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun _ ↦ rfl))

/-- Lift of a complex uniformising family on `A_s` along a base change `B_s ⟶ A_s` over
`intBaseOfRingHom α`. -/
def liftBaseChangeFamily {L : IntermediateField ℚ ℂ} [NumberField L] (α : L ≃ₐ[ℚ] L)
    {A_s B_s : Over (Spec (of (𝓞 L)))} [AddObj A_s] [AddObj B_s]
    {O : Type} [Ring O] [ModuleObj O A_s] [ModuleObj O B_s]
    {p_bc : (Over.map (intBaseOfRingHom α.toRingHom)).obj B_s ⟶ A_s}
    (hbc : IsGroupBaseChange (intBaseOfRingHom α.toRingHom) (R := O) p_bc)
    {ι : Type} (emb : L →ₐ[ℚ] ℂ)
    (e_A : (ι → ℂ) →+ (Over.mk (complexBase (emb.comp α.toAlgHom).toRingHom) ⟶ A_s)) :
    (ι → ℂ) →+ (Over.mk (complexBase emb.toRingHom) ⟶ B_s) :=
  (hbc.pushAddEquiv (complexBase_comp_intBaseOfRingHom α emb)).symm.toAddMonoidHom.comp e_A

/-- **Polarization preservation + diagonal `O`-equivariance forces `‖R (Pi.single i₁ 1) i₂‖ = 1`:**
if a `ℂ`-linear map `R : (ι → ℂ) →ₗ[ℂ] (ι → ℂ)` intertwines diagonal `O`-actions with
`χ₁ · i₁ = χ₂ · i₂` (`χ₂` separating distinct indices) and preserves the standard Hermitian
norm-squared `∑ j, ‖R v j‖ ^ 2 = ∑ j, ‖v j‖ ^ 2` (the principal polarization `fockForm`), then
`R (Pi.single i₁ 1)` is supported at `i₂` with `‖R (Pi.single i₁ 1) i₂‖ = 1`! -/
theorem norm_entry_eq_one_of_equivariant_and_preserves_hermNormSq
    {O ι : Type} [Fintype ι] [DecidableEq ι]
    (R : (ι → ℂ) →ₗ[ℂ] (ι → ℂ))
    (χ₁ χ₂ : O → ι → ℂ) (i₁ i₂ : ι)
    (hχ_eq : ∀ a : O, χ₁ a i₁ = χ₂ a i₂)
    (hχ_sep : ∀ j : ι, j ≠ i₂ → ∃ a : O, χ₂ a j ≠ χ₂ a i₂)
    (h_eqv : ∀ (a : O) (v : ι → ℂ),
      R ((Matrix.diagonal (χ₁ a)).mulVec v) = (Matrix.diagonal (χ₂ a)).mulVec (R v))
    (h_pol : ∀ v : ι → ℂ, ∑ j : ι, ‖R v j‖ ^ 2 = ∑ j : ι, ‖v j‖ ^ 2) :
    ‖R (Pi.single i₁ 1) i₂‖ = 1 := by
  have hzero (j : ι) (hj : j ≠ i₂) : R (Pi.single i₁ 1) j = 0 := by
    obtain ⟨a, ha⟩ := hχ_sep j hj
    have hL : (Matrix.diagonal (χ₁ a)).mulVec (Pi.single i₁ (1 : ℂ)) = χ₁ a i₁ • Pi.single i₁ 1 := by
      ext k
      by_cases hki : k = i₁
      · subst hki; simp [Matrix.mulVec_diagonal]
      · simp [Matrix.mulVec_diagonal, Pi.single_eq_of_ne hki]
    have h1 := congrFun (h_eqv a (Pi.single i₁ 1)) j
    rw [hL, map_smul, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_diagonal, hχ_eq a] at h1
    have hsub : (χ₂ a j - χ₂ a i₂) * R (Pi.single i₁ 1) j = 0 := by linear_combination -h1
    exact (mul_eq_zero.1 hsub).resolve_left (sub_ne_zero.2 ha)
  have hnorm_sq := h_pol (Pi.single i₁ 1)
  have hLHS : ∑ j : ι, ‖R (Pi.single i₁ 1) j‖ ^ 2 = ‖R (Pi.single i₁ 1) i₂‖ ^ 2 := by
    rw [Finset.sum_eq_single i₂]
    · intro j _ hji; simp [hzero j hji]
    · intro h; exact absurd (Finset.mem_univ i₂) h
  have hRHS : ∑ j : ι, ‖(Pi.single i₁ (1 : ℂ) : ι → ℂ) j‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single i₁]
    · simp
    · intro j _ hji; simp [Pi.single_eq_of_ne hji]
    · intro h; exact absurd (Finset.mem_univ i₁) h
  rw [hLHS, hRHS] at hnorm_sq
  have hsq : ‖R (Pi.single i₁ 1) i₂‖ ^ 2 = 1 ^ 2 := by simpa using hnorm_sq
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 hsq

/-- **Diagonal derivative extraction from `IsPeriodDatum`:**
if `(e, ...)` witnesses `IsPeriodDatum A z σ (Matrix.diagonal t) κ` with `∀ i, t i ≠ 0`, then
`fderiv (z_j ∘ e) 0 (Pi.single i 1) = if j = i then (t i)⁻¹ else 0` automatically! -/
theorem fderiv_single_of_isPeriodDatum_diagonal
    {K : Type} [Field K] [NumberField K]
    {A : Over (Spec (of (𝓞 K)))} [AddObj A]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {V : A.left.Opens} {z : ι → Γ(A.left, V)}
    {σ : K →+* ℂ} {t : ι → ℂ} (ht : ∀ i, t i ≠ 0)
    {e : (ι → ℂ) →+ (Over.mk (complexBase σ) ⟶ A)}
    (h_der : ∀ (w : ι → ℂ) (j : ι),
      fderiv ℂ (fun v ↦ PointFn.ofSection (z j) (of ℂ) (e v).left) 0
        ((Matrix.diagonal t).mulVec w) = w j)
    (i j : ι) :
    fderiv ℂ (fun v ↦ PointFn.ofSection (z j) (of ℂ) (e v).left) 0 (Pi.single i 1) =
      if j = i then (t i)⁻¹ else 0 := by
  have hmul : (Matrix.diagonal t).mulVec ((t i)⁻¹ • Pi.single i (1 : ℂ)) = Pi.single i 1 := by
    ext k
    by_cases hki : k = i
    · subst hki; simp [Matrix.mulVec_diagonal, mul_inv_cancel₀ (ht k)]
    · simp [Matrix.mulVec_diagonal, Pi.single_eq_of_ne hki]
  have h1 := h_der ((t i)⁻¹ • Pi.single i 1) j
  rw [hmul] at h1
  rw [h1]
  by_cases hji : j = i
  · subst hji; simp
  · simp [hji]

/-- **Complex-fibre integral-unit scale equivariance from a generic-fibre twisted CM isomorphism:**
combines `mem_lieLattice_baseChange_iff_of_ringEquiv`,
`exists_unit_genTangentEquiv_single_of_diagonal_primitive`, and
`GenericFibreHeight.fderiv_chart_genPush_eq_mulVec` to prove that for an `α`-base-change `B_s` of a
proper smooth CM abelian scheme `A_s / Spec (𝓞 L)` admitting a common generic fibre `X / Spec L`
with `A_s` under a twisted `O`-action (`α (χ a i₁) = χ_tw a i₂`), and primitive eigenline
generators `{Pi.single i 1}` in `lieLattice A_s z`, there exists an **`emb`-independent integral
unit `u : (𝓞 L)ˣ`** such that
`‖t (emb.comp α.toAlgHom) i₁‖ = ‖emb ((u : 𝓞 L) : L)‖ * ‖t emb i₂‖` for every `emb : L →ₐ[ℚ] ℂ`. -/
theorem exists_unit_norm_scale_eq_of_genericFibre_cmTwist
    {L : IntermediateField ℚ ℂ} [NumberField L]
    (α : L ≃ₐ[ℚ] L)
    {A_s B_s : Over (Spec (of (𝓞 L)))} [AddObj A_s] [AddObj B_s]
    [UniversallyClosed A_s.hom] [UniversallyClosed B_s.hom]
    {d : ℕ} (hsmA : SmoothOfRelativeDimension d A_s.hom)
    (hsmB : SmoothOfRelativeDimension d B_s.hom)
    {O : Type} [Ring O]
    (hModA : ModuleObj O A_s) (hModB : ModuleObj O B_s) (hModA_tw : ModuleObj O A_s)
    {p_bc : (Over.map (intBaseOfRingHom α.toRingHom)).obj B_s ⟶ A_s}
    (hbc : letI := hModA; letI := hModB
      IsGroupBaseChange (intBaseOfRingHom α.toRingHom) (R := O) p_bc)
    {X : Over (Spec (of L))} [AddObj X] [ModuleObj O X]
    {p : (Over.map (genericBase L)).obj X ⟶ B_s}
    {q : (Over.map (genericBase L)).obj X ⟶ A_s}
    (hp : letI := hModB; IsGroupBaseChange (R := O) (genericBase L) p)
    (hq : letI := hModA_tw; IsGroupBaseChange (R := O) (genericBase L) q)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {V : A_s.left.Opens} {z : ι → Γ(A_s.left, V)}
    {m m_tw : O → Matrix ι ι (of L)}
    (hz : letI := hModA; IsLieChart A_s (genericBase L) V z m)
    (hz_tw : letI := hModA_tw; IsLieChart A_s (genericBase L) V z m_tw)
    (χ χ_tw : O → ι → L)
    (hm : ∀ a, m a = Matrix.diagonal (χ a))
    (hm_tw : ∀ a, m_tw a = Matrix.diagonal (χ_tw a))
    (i₁ i₂ : ι)
    (hχ_eq : ∀ a : O, α (χ a i₁) = χ_tw a i₂)
    (hχ_sep : ∀ j : ι, j ≠ i₂ → ∃ a : O, χ_tw a j ≠ χ_tw a i₂)
    (hprim₁ : ∀ c : L, c • Pi.single i₁ (1 : L) ∈ lieLattice A_s z ↔ IsIntegral ℤ c)
    (hprim₂ : ∀ c : L, c • Pi.single i₂ (1 : L) ∈ lieLattice A_s z ↔ IsIntegral ℤ c)
    (e_A : ∀ emb : L →ₐ[ℚ] ℂ, (ι → ℂ) →+ (Over.mk (complexBase emb.toRingHom) ⟶ A_s))
    (he_A : ∀ emb : L →ₐ[ℚ] ℂ, HolomorphicAt (fun v ↦ (e_A emb v).left) 0)
    (t : (L →ₐ[ℚ] ℂ) → ι → ℂ) (ht : ∀ emb i, t emb i ≠ 0)
    (hder : ∀ (emb : L →ₐ[ℚ] ℂ) (i j : ι),
      fderiv ℂ (fun v ↦ PointFn.ofSection (z j) (of ℂ) (e_A emb v).left) 0 (Pi.single i 1) =
        if j = i then (t emb i)⁻¹ else 0)
    (h_inter : ∀ emb : L →ₐ[ℚ] ℂ,
      let e_B := @liftBaseChangeFamily L _ α A_s B_s _ _ O _ hModA hModB p_bc hbc ι emb
        (e_A (emb.comp α.toAlgHom))
      letI := hModB; letI := hModA_tw
      ∃ R_emb : (ι → ℂ) →L[ℂ] (ι → ℂ),
        (∀ v : ι → ℂ, complexPush hp hq emb.toRingHom (e_B v) = e_A emb (R_emb v)) ∧
        ‖R_emb (Pi.single i₁ 1) i₂‖ = 1) :
    ∃ u : (𝓞 L)ˣ, ∀ emb : L →ₐ[ℚ] ℂ,
      ‖t (emb.comp α.toAlgHom) i₁‖ = ‖emb ((u : 𝓞 L) : L)‖ * ‖t emb i₂‖ := by
  let := hModA
  have hz_B : letI := hModB; IsLieChart B_s (genericBase L)
      (p_bc.left ⁻¹ᵁ V) (pullChart p_bc z) (fun a ↦ (m a).map (ofHom α.toRingHom)) :=
    @isLieChart_pullChart_ringHom L L _ _ _ _ A_s B_s _ _ O _ hModA hModB ι _ _ V z m
      α.toRingHom p_bc hbc hz
  have hm_B (a : O) : (m a).map (ofHom α.toRingHom) = Matrix.diagonal (fun i ↦ α (χ a i)) := by
    rw [hm a]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [Matrix.diagonal]
    · simp [Matrix.diagonal, hij]
  have hprim_B : ∀ c : L, c • Pi.single i₁ (1 : L) ∈ lieLattice B_s (pullChart p_bc z) ↔ IsIntegral ℤ c :=
    @primitive_eigenline_baseChange_of_ringEquiv L L _ _ _ _ A_s B_s _ _ O _ hModA hModB ι _ _ V z m
      α.toRingEquiv p_bc hbc d hsmA hz i₁ hprim₁
  obtain ⟨u, hu_eq⟩ :=
    @exists_unit_genTangentEquiv_single_of_diagonal_primitive L _ _ B_s A_s _ _ X _ O _
      hModB hModA_tw _ p q ι ι _ _ _ _ (p_bc.left ⁻¹ᵁ V) (pullChart p_bc z) V z
      (fun a ↦ (m a).map (ofHom α.toRingHom)) m_tw _ _ hp hq d d hsmB hsmA
      hz_B hz_tw (fun a i ↦ α (χ a i)) χ_tw hm_B hm_tw i₁ i₂ hχ_eq hχ_sep hprim_B hprim₂
  refine ⟨u, fun emb ↦ ?_⟩
  let e_B := @liftBaseChangeFamily L _ α A_s B_s _ _ O _ hModA hModB p_bc hbc ι emb
    (e_A (emb.comp α.toAlgHom))
  have he_B_push (v : ι → ℂ) :
      pushPoint p_bc (complexBase_comp_intBaseOfRingHom α emb) (e_B v) = e_A (emb.comp α.toAlgHom) v :=
    hbc.pushPoint_pushAddEquiv_symm (complexBase_comp_intBaseOfRingHom α emb) (e_A (emb.comp α.toAlgHom) v)
  have he_B_hol : HolomorphicAt (fun v ↦ (e_B v).left) 0 := by
    refine holomorphicAt_of_comp_left_ringHom α.toRingHom hbc.isPullback emb.toRingHom (fun v ↦ e_B v) 0 ?_
    have hfun : (fun v ↦ (e_B v).left ≫ p_bc.left) = fun v ↦ (e_A (emb.comp α.toAlgHom) v).left :=
      funext fun v ↦ congrArg CommaMorphism.left (he_B_push v)
    rw [hfun]
    exact he_A (emb.comp α.toAlgHom)
  obtain ⟨R_emb, hR_eq, hR_norm⟩ := h_inter emb
  have hzero_A : LandsIn (e_A emb 0).left V := by
    rw [map_zero]
    exact hz.zero_landsIn (specMap_comp_genericBase emb.toRingHom)
  have hdiff_A : DifferentiableAt ℂ
      (fun v ↦ PointFn.ofSection (z i₂) (of ℂ) (e_A emb v).left) 0 :=
    (he_A emb (PointFn.isRegularOn_ofSection (z i₂)) hzero_A).2.differentiableAt
  let := hModB
  let := hModA_tw
  have hchain := fderiv_chart_genPush_eq_mulVec hp hq hz_B hz_tw emb.toRingHom e_B he_B_hol
    (Pi.single i₁ 1)
  have hchain_i₂ := congrFun hchain i₂
  -- Evaluate LHS via `hR_eq` and `hder emb`
  have hLHS : fderiv ℂ (fun v ↦ PointFn.ofSection (z i₂) (of ℂ)
        (complexPush hp hq emb.toRingHom (e_B v)).left)
        0 (Pi.single i₁ 1) =
      R_emb (Pi.single i₁ 1) i₂ * (t emb i₂)⁻¹ := by
    have hfun : (fun v ↦ PointFn.ofSection (z i₂) (of ℂ)
        (complexPush hp hq emb.toRingHom (e_B v)).left) =
        (fun v ↦ PointFn.ofSection (z i₂) (of ℂ) (e_A emb v).left) ∘ R_emb :=
      funext fun v ↦ by
        rw [hR_eq v]
        rfl
    rw [hfun, fderiv_comp 0 (by simpa only [map_zero] using hdiff_A) R_emb.differentiableAt,
      R_emb.fderiv, ContinuousLinearMap.comp_apply, map_zero]
    have hvec : R_emb (Pi.single i₁ 1) =
        ∑ k : ι, R_emb (Pi.single i₁ 1) k • (Pi.single k (1 : ℂ) : ι → ℂ) := by
      ext j
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [Pi.single_eq_of_ne (Ne.symm hkj)]
      · intro h; exact absurd (Finset.mem_univ j) h
    conv_lhs => rw [hvec]
    rw [map_sum, Finset.sum_eq_single i₂]
    · rw [map_smul, smul_eq_mul, hder emb i₂ i₂]; simp
    · intro k _ hki
      rw [map_smul, smul_eq_mul, hder emb k i₂]; simp [Ne.symm hki]
    · intro h; exact absurd (Finset.mem_univ i₂) h
  -- Evaluate RHS via `ofSection_pull`, `hder (emb.comp α)`, and `hu_eq`
  have hder_B (k : ι) :
      fderiv ℂ (fun v ↦ PointFn.ofSection (pullChart p_bc z k) (of ℂ) (e_B v).left) 0 (Pi.single i₁ 1) =
        if k = i₁ then (t (emb.comp α.toAlgHom) i₁)⁻¹ else 0 := by
    have hfun : (fun v ↦ PointFn.ofSection (pullChart p_bc z k) (of ℂ) (e_B v).left) =
        fun v ↦ PointFn.ofSection (z k) (of ℂ) (e_A (emb.comp α.toAlgHom) v).left := by
      funext v
      rw [ofSection_pull (p := p_bc) (z k)]
      exact congrArg (PointFn.ofSection (z k) (of ℂ)) (congrArg CommaMorphism.left (he_B_push v))
    rw [hfun]
    exact hder (emb.comp α.toAlgHom) i₁ k
  have hRHS :
      ((LinearMap.toMatrix' (genTangentMapₗ hp hq z hz_B hz_tw (genDualBase_eq L))).map
        emb.toRingHom).mulVec
        (fun k ↦ fderiv ℂ (fun v ↦ PointFn.ofSection (pullChart p_bc z k) (of ℂ) (e_B v).left) 0
          (Pi.single i₁ 1)) i₂ =
      emb ((u : 𝓞 L) : L) * (t (emb.comp α.toAlgHom) i₁)⁻¹ := by
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, hder_B]
    rw [Finset.sum_eq_single i₁]
    · simp only [↓reduceIte, LinearMap.toMatrix'_apply]
      change emb ((genTangentEquiv hp hq hz_B hz_tw (genDualBase_eq L) (Pi.single i₁ 1)) i₂) *
        (t (emb.comp α.toAlgHom) i₁)⁻¹ = _
      rw [hu_eq, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    · intro k _ hki; simp [hki]
    · intro h; exact absurd (Finset.mem_univ i₁) h
  rw [hLHS, hRHS] at hchain_i₂
  have hnorm_eq := congrArg norm hchain_i₂
  simp only [norm_mul, norm_inv, hR_norm, one_mul] at hnorm_eq
  have ht1 : ‖t (emb.comp α.toAlgHom) i₁‖ ≠ 0 := norm_ne_zero_iff.2 (ht _ i₁)
  have ht2 : ‖t emb i₂‖ ≠ 0 := norm_ne_zero_iff.2 (ht emb i₂)
  field_simp [ht1, ht2] at hnorm_eq
  linarith

/-- **Geometric `hμ_const` (`C/END-21`) from generic-fibre twisted CM isomorphisms:**
for any stage `s` and normal number field `L : IntermediateField ℚ ℂ`, if a proper smooth integral
CM abelian scheme `A_s / Spec (𝓞 L)` has a diagonal `𝓞 (P.E s)`-eigen-Lie-chart `z` whose
coordinate basis `{Pi.single τ 1}` consists of primitive integral eigenline generators in
`lieLattice A_s z` (`∀ τ c, c • Pi.single τ 1 ∈ lieLattice A_s z ↔ IsIntegral ℤ c`), and for every
CM-type-preserving `σ : ℂ ≃+* ℂ` & `g : P.E s ≃ₐ[P.F] P.E s` mapping `τ₁ ↦ τ₂`
(`exists_aut_and_gal_map_stagePlace`), the `σ|_L`-base change of `A_s` shares a `g`-twisted
`𝓞 (P.E s)`-linear generic fibre with `A_s` over `Spec L` intertwining the complex uniformisations
with norm-1 `(τ₂, τ₁)` period factor, then `hμ_const` holds unconditionally:
`∀ τ₁ τ₂ : P.Φ s, avgOverComplexEmbs L (log ‖t · τ₁‖²) = avgOverComplexEmbs L (log ‖t · τ₂‖²)`! -/
theorem avgOverComplexEmbs_const_of_genericFibre_cmTwists
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : New.Parameters k) (s : ℕ)
    {L : IntermediateField ℚ ℂ} [NumberField L] [Normal ℚ L]
    {A_s : Over (Spec (of (𝓞 L)))} [AddObj A_s] [UniversallyClosed A_s.hom]
    {d : ℕ} (hsmA : SmoothOfRelativeDimension d A_s.hom)
    (hModA : ModuleObj (𝓞 (P.E s)) A_s)
    {V : A_s.left.Opens} {z : P.Φ s → Γ(A_s.left, V)}
    {m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of L)}
    (hz : letI := hModA; IsLieChart A_s (genericBase L) V z m)
    (μ_L : 𝓞 (P.E s) → P.Φ s → L)
    (hm : ∀ a, m a = Matrix.diagonal (μ_L a))
    (hμ_val : ∀ (a : 𝓞 (P.E s)) (τ : P.Φ s), L.val (μ_L a τ) = Φ τ (a : P.E s))
    (hprim : ∀ (τ : P.Φ s) (c : L), c • Pi.single τ (1 : L) ∈ lieLattice A_s z ↔ IsIntegral ℤ c)
    (e_A : ∀ emb : L →ₐ[ℚ] ℂ, (P.Φ s → ℂ) →+ (Over.mk (complexBase emb.toRingHom) ⟶ A_s))
    (he_A : ∀ emb : L →ₐ[ℚ] ℂ, HolomorphicAt (fun v ↦ (e_A emb v).left) 0)
    (t : (L →ₐ[ℚ] ℂ) → P.Φ s → ℂ) (ht : ∀ emb τ, t emb τ ≠ 0)
    (hder : ∀ (emb : L →ₐ[ℚ] ℂ) (τ₁ τ₂ : P.Φ s),
      fderiv ℂ (fun v ↦ PointFn.ofSection (z τ₂) (of ℂ) (e_A emb v).left) 0 (Pi.single τ₁ 1) =
        if τ₂ = τ₁ then (t emb τ₁)⁻¹ else 0)
    (h_twists : ∀ (τ₁ τ₂ : P.Φ s) (σ : ℂ ≃+* ℂ) (_ : P.PreservesCMType s σ)
      (g : P.E s ≃ₐ[P.F] P.E s) (_ : ∀ x : P.E s, σ (Φ τ₁ x) = Φ τ₂ (g x))
      (α : L ≃ₐ[ℚ] L) (_ : ∀ x : L, L.val (α x) = σ (L.val x)),
      let gO : 𝓞 (P.E s) →+* 𝓞 (P.E s) := ringOfIntegersMap g.toRingHom
      ∃ (B_s : Over (Spec (of (𝓞 L)))) (_ : AddObj B_s) (_ : UniversallyClosed B_s.hom)
        (_ : SmoothOfRelativeDimension d B_s.hom)
        (hModB : ModuleObj (𝓞 (P.E s)) B_s) (hModA_tw : ModuleObj (𝓞 (P.E s)) A_s)
        (p_bc : (Over.map (intBaseOfRingHom α.toRingHom)).obj B_s ⟶ A_s)
        (hbc : letI := hModA; letI := hModB
          IsGroupBaseChange (intBaseOfRingHom α.toRingHom) (R := 𝓞 (P.E s)) p_bc)
        (X : Over (Spec (of L))) (_ : AddObj X) (_ : ModuleObj (𝓞 (P.E s)) X)
        (p : (Over.map (genericBase L)).obj X ⟶ B_s)
        (q : (Over.map (genericBase L)).obj X ⟶ A_s)
        (hp : letI := hModB; IsGroupBaseChange (R := 𝓞 (P.E s)) (genericBase L) p)
        (hq : letI := hModA_tw; IsGroupBaseChange (R := 𝓞 (P.E s)) (genericBase L) q),
        (letI := hModA_tw; IsLieChart A_s (genericBase L) V z (fun a ↦ m (gO a))) ∧
        ∀ emb : L →ₐ[ℚ] ℂ,
          let e_B := @liftBaseChangeFamily L _ α A_s B_s _ _ (𝓞 (P.E s)) _ hModA hModB p_bc hbc
            (P.Φ s) emb (e_A (emb.comp α.toAlgHom))
          letI := hModB; letI := hModA_tw
          ∃ R_emb : (P.Φ s → ℂ) →L[ℂ] (P.Φ s → ℂ),
            (∀ v : P.Φ s → ℂ, complexPush hp hq emb.toRingHom (e_B v) = e_A emb (R_emb v)) ∧
            ‖R_emb (Pi.single τ₁ 1) τ₂‖ = 1)
    (τ₁ τ₂ : P.Φ s) :
    New.avgOverComplexEmbs L (fun emb ↦ Real.log (‖t emb τ₁‖ ^ 2)) =
      New.avgOverComplexEmbs L (fun emb ↦ Real.log (‖t emb τ₂‖ ^ 2)) := by
  obtain ⟨σ, hσ, g, hmap⟩ := ERH.ConjugateDatum.exists_aut_and_gal_map_stagePlace P s τ₁ τ₂
  obtain ⟨α, hα⟩ := exists_algEquiv_restrict_of_normal (L := L) σ
  let gO : 𝓞 (P.E s) →+* 𝓞 (P.E s) := ringOfIntegersMap g.toRingHom
  obtain ⟨B_s, _, _, hsmB, hModB, hModA_tw, p_bc, hbc, X, _, _, p, q, hp, hq, hz_tw, h_inter⟩ :=
    h_twists τ₁ τ₂ σ hσ g hmap α hα
  have hχ_eq (a : 𝓞 (P.E s)) : α (μ_L a τ₁) = μ_L (gO a) τ₂ := by
    apply Subtype.ext
    change L.val (α (μ_L a τ₁)) = L.val (μ_L (gO a) τ₂)
    rw [hα, hμ_val a τ₁, hmap (a : P.E s), hμ_val (gO a) τ₂]
    rfl
  have hχ_sep (τ : P.Φ s) (hτ : τ ≠ τ₂) : ∃ a : 𝓞 (P.E s), μ_L (gO a) τ ≠ μ_L (gO a) τ₂ := by
    obtain ⟨b, hb⟩ := New.Arakelov.pairwise_distinct_cmEmb_ringOfIntegers (Equiv.refl (P.Φ s))
      (τ, ()) (τ₂, ()) (fun h ↦ hτ (congrArg Prod.fst h))
    let a : 𝓞 (P.E s) := ringOfIntegersMap g.symm.toRingHom b
    have hga : gO a = b := Subtype.ext (g.apply_symm_apply (b : P.E s))
    refine ⟨a, fun h_eq ↦ hb ?_⟩
    have h_val := congrArg L.val h_eq
    rw [hga, hμ_val b τ, hμ_val b τ₂] at h_val
    exact h_val
  obtain ⟨u, hu⟩ :=
    exists_unit_norm_scale_eq_of_genericFibre_cmTwist α hsmA hsmB hModA hModB hModA_tw hbc hp hq
      hz hz_tw μ_L (fun a τ ↦ μ_L (gO a) τ) hm (fun a ↦ hm (gO a)) τ₁ τ₂ hχ_eq hχ_sep
      (hprim τ₁) (hprim τ₂) e_A he_A t ht hder h_inter
  exact avgOverComplexEmbs_eq_of_right_unit_equivariant t ht α u τ₁ τ₂ hu

private lemma isGroupBaseChange_of_eq_id {S : Scheme.{0}} {b : S ⟶ S} (hb : b = 𝟙 S)
    {A : Over S} [AddObj A] {O : Type} [Ring O] [ModuleObj O A] :
    IsGroupBaseChange b (R := O)
      (Over.homMk (𝟙 A.left) (by rw [hb]; simp) : (Over.map b).obj A ⟶ A) := by
  subst hb
  let p_id : (Over.map (𝟙 S)).obj A ⟶ A := Over.homMk (𝟙 A.left) (by simp)
  have hcomp (T : Over S) (x : T ⟶ A) :
      (Over.map (𝟙 S)).map x ≫ p_id = (Over.homMk (𝟙 T.left) (by simp) : (Over.map (𝟙 S)).obj T ⟶ T) ≫ x := by
    ext; simp [p_id]
  exact
    { isPullback := IsPullback.of_id_fst
      linear := fun {T} ↦
        { map_add := fun x y ↦ by rw [hcomp, hcomp, hcomp, comp_add]
          map_smul := fun r x ↦ by rw [hcomp, hcomp, ModuleObj.comp_smul] } }

/-- **Intra-row `hμ_const` (`α = 1`, NO `[Normal ℚ L]` required!):**
for ANY two stage places `τ₁, τ₂ : P.Φ s` lying over the SAME bottom embedding of `P.F` (so there
exists `g : P.E s ≃ₐ[P.F] P.E s` with `Φ τ₁ x = Φ τ₂ (g x)`), a `g`-twisted generic-fibre
automorphism of `A_s / Spec L` alone forces
`avgOverComplexEmbs L (log ‖t · τ₁‖²) = avgOverComplexEmbs L (log ‖t · τ₂‖²)`! -/
theorem avgOverComplexEmbs_const_within_row_of_galoisAut
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : New.Parameters k) (s : ℕ)
    {L : IntermediateField ℚ ℂ} [NumberField L]
    {A_s : Over (Spec (of (𝓞 L)))} [AddObj A_s] [UniversallyClosed A_s.hom]
    {d : ℕ} (hsmA : SmoothOfRelativeDimension d A_s.hom)
    (hModA : ModuleObj (𝓞 (P.E s)) A_s)
    {V : A_s.left.Opens} {z : P.Φ s → Γ(A_s.left, V)}
    {m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of L)}
    (hz : letI := hModA; IsLieChart A_s (genericBase L) V z m)
    (μ_L : 𝓞 (P.E s) → P.Φ s → L)
    (hm : ∀ a, m a = Matrix.diagonal (μ_L a))
    (hμ_val : ∀ (a : 𝓞 (P.E s)) (τ : P.Φ s), L.val (μ_L a τ) = Φ τ (a : P.E s))
    (hprim : ∀ (τ : P.Φ s) (c : L), c • Pi.single τ (1 : L) ∈ lieLattice A_s z ↔ IsIntegral ℤ c)
    (e_A : ∀ emb : L →ₐ[ℚ] ℂ, (P.Φ s → ℂ) →+ (Over.mk (complexBase emb.toRingHom) ⟶ A_s))
    (he_A : ∀ emb : L →ₐ[ℚ] ℂ, HolomorphicAt (fun v ↦ (e_A emb v).left) 0)
    (t : (L →ₐ[ℚ] ℂ) → P.Φ s → ℂ) (ht : ∀ emb τ, t emb τ ≠ 0)
    (hder : ∀ (emb : L →ₐ[ℚ] ℂ) (τ₁ τ₂ : P.Φ s),
      fderiv ℂ (fun v ↦ PointFn.ofSection (z τ₂) (of ℂ) (e_A emb v).left) 0 (Pi.single τ₁ 1) =
        if τ₂ = τ₁ then (t emb τ₁)⁻¹ else 0)
    (τ₁ τ₂ : P.Φ s) (g : P.E s ≃ₐ[P.F] P.E s) (hmap : ∀ x : P.E s, Φ τ₁ x = Φ τ₂ (g x))
    (hModA_tw : ModuleObj (𝓞 (P.E s)) A_s)
    {X : Over (Spec (of L))} [AddObj X] [ModuleObj (𝓞 (P.E s)) X]
    {p q : (Over.map (genericBase L)).obj X ⟶ A_s}
    (hp : letI := hModA; IsGroupBaseChange (R := 𝓞 (P.E s)) (genericBase L) p)
    (hq : letI := hModA_tw; IsGroupBaseChange (R := 𝓞 (P.E s)) (genericBase L) q)
    (hz_tw : letI := hModA_tw; IsLieChart A_s (genericBase L) V z
      (fun a ↦ m (ringOfIntegersMap g.toRingHom a)))
    (h_inter : ∀ emb : L →ₐ[ℚ] ℂ,
      ∃ R_emb : (P.Φ s → ℂ) →L[ℂ] (P.Φ s → ℂ),
        (∀ v : P.Φ s → ℂ,
          (@complexPush L _ _ A_s A_s _ _ X _ (𝓞 (P.E s)) _ hModA hModA_tw _ p q hp hq emb.toRingHom)
            (e_A emb v) = e_A emb (R_emb v)) ∧
        ‖R_emb (Pi.single τ₁ 1) τ₂‖ = 1) :
    New.avgOverComplexEmbs L (fun emb ↦ Real.log (‖t emb τ₁‖ ^ 2)) =
      New.avgOverComplexEmbs L (fun emb ↦ Real.log (‖t emb τ₂‖ ^ 2)) := by
  let gO : 𝓞 (P.E s) →+* 𝓞 (P.E s) := ringOfIntegersMap g.toRingHom
  have hχ_eq (a : 𝓞 (P.E s)) : μ_L a τ₁ = μ_L (gO a) τ₂ := by
    apply Subtype.ext
    change L.val (μ_L a τ₁) = L.val (μ_L (gO a) τ₂)
    rw [hμ_val a τ₁, hmap (a : P.E s), hμ_val (gO a) τ₂]
    rfl
  have hχ_sep (τ : P.Φ s) (hτ : τ ≠ τ₂) : ∃ a : 𝓞 (P.E s), μ_L (gO a) τ ≠ μ_L (gO a) τ₂ := by
    obtain ⟨b, hb⟩ := New.Arakelov.pairwise_distinct_cmEmb_ringOfIntegers (Equiv.refl (P.Φ s))
      (τ, ()) (τ₂, ()) (fun h ↦ hτ (congrArg Prod.fst h))
    let a : 𝓞 (P.E s) := ringOfIntegersMap g.symm.toRingHom b
    have hga : gO a = b := Subtype.ext (g.apply_symm_apply (b : P.E s))
    refine ⟨a, fun h_eq ↦ hb ?_⟩
    have h_val := congrArg L.val h_eq
    rw [hga, hμ_val b τ, hμ_val b τ₂] at h_val
    exact h_val
  have hid : intBaseOfRingHom (AlgEquiv.refl : L ≃ₐ[ℚ] L).toRingHom = 𝟙 (Spec (of (𝓞 L))) := by
    rw [intBaseOfRingHom]
    have h1 : ringOfIntegersMap (AlgEquiv.refl : L ≃ₐ[ℚ] L).toRingHom = RingHom.id (𝓞 L) := by
      ext x; rfl
    rw [h1, CommRingCat.ofHom_id, Spec.map_id]
  let p_id : (Over.map (intBaseOfRingHom (AlgEquiv.refl : L ≃ₐ[ℚ] L).toRingHom)).obj A_s ⟶ A_s :=
    Over.homMk (𝟙 A_s.left) (by rw [hid]; simp)
  have hbc_id : letI := hModA
      IsGroupBaseChange (intBaseOfRingHom (AlgEquiv.refl : L ≃ₐ[ℚ] L).toRingHom)
        (R := 𝓞 (P.E s)) p_id := by
    let := hModA
    exact isGroupBaseChange_of_eq_id hid
  obtain ⟨u, hu⟩ :=
    exists_unit_norm_scale_eq_of_genericFibre_cmTwist (AlgEquiv.refl : L ≃ₐ[ℚ] L) hsmA hsmA
      hModA hModA hModA_tw hbc_id hp hq hz hz_tw μ_L (fun a τ ↦ μ_L (gO a) τ)
      hm (fun a ↦ hm (gO a)) τ₁ τ₂ hχ_eq hχ_sep (hprim τ₁) (hprim τ₂) e_A he_A t ht hder
      (fun emb ↦ by
        obtain ⟨R_emb, hR_eq, hR_norm⟩ := h_inter emb
        refine ⟨R_emb, fun v ↦ ?_, hR_norm⟩
        have heB :
            @liftBaseChangeFamily L _ (AlgEquiv.refl : L ≃ₐ[ℚ] L) A_s A_s _ _ (𝓞 (P.E s)) _
              hModA hModA p_id hbc_id (P.Φ s) emb
              (e_A (emb.comp (AlgEquiv.refl : L ≃ₐ[ℚ] L).toAlgHom)) v = e_A emb v := by
          let := hModA
          have hb := complexBase_comp_intBaseOfRingHom (AlgEquiv.refl : L ≃ₐ[ℚ] L) emb
          apply (hbc_id.pushAddEquiv hb).injective
          change pushPoint p_id hb _ = pushPoint p_id hb _
          simp only [liftBaseChangeFamily, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
          rw [hbc_id.pushPoint_pushAddEquiv_symm hb]
          ext
          change (e_A emb v).left = (e_A emb v).left ≫ 𝟙 A_s.left
          simp
        change (@complexPush L _ _ A_s A_s _ _ X _ (𝓞 (P.E s)) _ hModA hModA_tw _ p q hp hq emb.toRingHom)
          (@liftBaseChangeFamily L _ (AlgEquiv.refl : L ≃ₐ[ℚ] L) A_s A_s _ _ (𝓞 (P.E s)) _
            hModA hModA p_id hbc_id (P.Φ s) emb
            (e_A (emb.comp (AlgEquiv.refl : L ≃ₐ[ℚ] L).toAlgHom)) v) = e_A emb (R_emb v)
        rw [heB]
        exact hR_eq v)
  exact avgOverComplexEmbs_eq_of_right_unit_equivariant t ht AlgEquiv.refl u τ₁ τ₂ hu

/-! ## §4. End-to-End Assembly: Generic-Fibre CM Model + `RawOneSidedCMThetaConjugation` → `ERH.HasOneSidedConjugateDatum` -/

/-- **Complete T4 + T10 → `ERH.HasOneSidedConjugateDatum` assembly (ZERO free `μ_emb`, ZERO
`hμ_const` assumption, ZERO `hμ_det` assumption, ZERO `SerreTensorHeight`, ZERO integral product
or twist isomorphism):**
combines `avgOverComplexEmbs_const_of_genericFibre_cmTwists` (discharging `hμ_const` from
generic-fibre `g`-twisted CM isomorphisms + primitive integral eigenlines),
`YuanZhangMarkedBridge.detHeight_of_faltingsHeight_marked_of_genericFibre_stableProductIso` +
`avgOverComplexEmbs_eq_neg_log_bigOmega_of_faltingsHeight_detHeight` (discharging `hμ_det` and
`hμ_avg` on `erh-14`'s ONE geometric Faltings height `M_bot : ERH.BottomCMModelFamily P` from a
generic-fibre Node (S) stable-product isomorphism), and
`ConjugateDatum.eventually_hasOneSidedConjugateDatum_of_rawShimura` (`carbon-29`
`FirstMapVacuumBound` + `carbon-15` `exists_isJetConjugationToPi_of_existential_rankOne`)! -/
theorem eventually_hasOneSidedConjugateDatum_of_genericFibre_cmModel_and_rawShimura
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : New.Parameters k} (S : P.SourceProfile)
    (M_bot : ERH.BottomCMModelFamily P)
    (hAvg : ERH.YuanZhangAveraged P M_bot.height)
    (F : ℕ → IntermediateField ℚ ℂ) [∀ s, NumberField (F s)] [∀ s, Normal ℚ (F s)]
    (t : ∀ s : ℕ, (F s →ₐ[ℚ] ℂ) → P.Φ s → ℂ)
    {s₁ : ℕ}
    (h_geom : ∀ s : ℕ, s₁ ≤ s →
      ∃ (A_s : Over (Spec (of (𝓞 (F s))))) (_ : AddObj A_s) (_ : UniversallyClosed A_s.hom)
        (d : ℕ) (_ : SmoothOfRelativeDimension d A_s.hom) (_ : Variety.HasProjEmbedding A_s.hom)
        (hModA : ModuleObj (𝓞 (P.E s)) A_s)
        (V : A_s.left.Opens) (z : P.Φ s → Γ(A_s.left, V))
        (m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of (F s)))
        (_ : letI := hModA; IsLieChart A_s (genericBase (F s)) V z m)
        (μ_L : 𝓞 (P.E s) → P.Φ s → F s),
        (∀ a, m a = Matrix.diagonal (μ_L a)) ∧
        (∀ (a : 𝓞 (P.E s)) (τ : P.Φ s), (F s).val (μ_L a τ) = Φ τ (a : P.E s)) ∧
        (∀ (τ : P.Φ s) (c : F s), c • Pi.single τ (1 : F s) ∈ lieLattice A_s z ↔ IsIntegral ℤ c) ∧
        (2 * Real.log ((Submodule.span (𝓞 (F s)) (Set.range fun τ : P.Φ s ↦
          (Pi.single τ 1 : P.Φ s → F s))).toAddSubgroup.relIndex
            (lieLattice A_s z).toAddSubgroup : ℝ) / Module.finrank ℚ (F s) =
          ERH.MarkedCotangent.stageDiscrCorrection P s) ∧
        (∀ emb τ, t s emb τ ≠ 0) ∧
        (∀ σ : F s →+* ℂ,
          IsPeriodDatum A_s z σ (Matrix.diagonal (t s (RingHom.equivRatAlgHom (F s) ℂ σ))) 1) ∧
        (∃ (L' : Type) (_ : Field L') (_ : NumberField L')
          (φ_s : F s →+* L') (φ_bot : M_bot.K P.vacuumBottomCMType →+* L')
          (A_s' A_bot' : Over (Spec (of (𝓞 L'))))
          (_ : AddObj A_s') (_ : AddObj A_bot')
          (_ : UniversallyClosed A_s'.hom) (_ : UniversallyClosed A_bot'.hom)
          (p_s : (Over.map (intBaseOfRingHom φ_s)).obj A_s' ⟶ A_s)
          (_ : letI := New.instModuleObjInt (S := Spec (of (𝓞 (F s)))) (A := A_s)
               letI := New.instModuleObjInt (S := Spec (of (𝓞 L'))) (A := A_s')
               IsGroupBaseChange (intBaseOfRingHom φ_s) (R := ℤ) p_s)
          (p_bot : (Over.map (intBaseOfRingHom φ_bot)).obj A_bot' ⟶ M_bot.A P.vacuumBottomCMType)
          (_ : letI := New.instModuleObjInt (S := Spec (of (𝓞 (M_bot.K P.vacuumBottomCMType))))
                 (A := M_bot.A P.vacuumBottomCMType)
               letI := New.instModuleObjInt (S := Spec (of (𝓞 L'))) (A := A_bot')
               IsGroupBaseChange (intBaseOfRingHom φ_bot) (R := ℤ) p_bot)
          (m_pow : ℕ) (_ : 0 < m_pow)
          (X_prod : Over (Spec (of L'))) (_ : AddObj X_prod)
          (p_prod : (Over.map (genericBase L')).obj X_prod ⟶ New.Arakelov.iterProd A_s' (m_pow - 1))
          (q_prod : (Over.map (genericBase L')).obj X_prod ⟶
            New.Arakelov.iterProd A_bot' (Module.finrank P.F (P.E s) * m_pow - 1)),
          letI := New.instModuleObjInt (S := Spec (of L')) (A := X_prod)
          letI := New.instModuleObjInt (S := Spec (of (𝓞 L'))) (A := New.Arakelov.iterProd A_s' (m_pow - 1))
          letI := New.instModuleObjInt (S := Spec (of (𝓞 L')))
            (A := New.Arakelov.iterProd A_bot' (Module.finrank P.F (P.E s) * m_pow - 1))
          IsGroupBaseChange (genericBase L') (R := ℤ) p_prod ∧
          IsGroupBaseChange (genericBase L') (R := ℤ) q_prod) ∧
        (∃ (e_A : ∀ emb : F s →ₐ[ℚ] ℂ, (P.Φ s → ℂ) →+ (Over.mk (complexBase emb.toRingHom) ⟶ A_s)),
          (∀ emb : F s →ₐ[ℚ] ℂ, HolomorphicAt (fun v ↦ (e_A emb v).left) 0) ∧
          (∀ (emb : F s →ₐ[ℚ] ℂ) (τ₁ τ₂ : P.Φ s),
            fderiv ℂ (fun v ↦ PointFn.ofSection (z τ₂) (of ℂ) (e_A emb v).left) 0 (Pi.single τ₁ 1) =
              if τ₂ = τ₁ then (t s emb τ₁)⁻¹ else 0) ∧
          ∀ (τ₁ τ₂ : P.Φ s) (σ : ℂ ≃+* ℂ) (_ : P.PreservesCMType s σ)
            (g : P.E s ≃ₐ[P.F] P.E s) (_ : ∀ x : P.E s, σ (Φ τ₁ x) = Φ τ₂ (g x))
            (α : F s ≃ₐ[ℚ] F s) (_ : ∀ x : F s, (F s).val (α x) = σ ((F s).val x)),
            let gO : 𝓞 (P.E s) →+* 𝓞 (P.E s) := ringOfIntegersMap g.toRingHom
            ∃ (B_s : Over (Spec (of (𝓞 (F s))))) (_ : AddObj B_s) (_ : UniversallyClosed B_s.hom)
              (_ : SmoothOfRelativeDimension d B_s.hom)
              (hModB : ModuleObj (𝓞 (P.E s)) B_s) (hModA_tw : ModuleObj (𝓞 (P.E s)) A_s)
              (p_bc : (Over.map (intBaseOfRingHom α.toRingHom)).obj B_s ⟶ A_s)
              (hbc : letI := hModA; letI := hModB
                IsGroupBaseChange (intBaseOfRingHom α.toRingHom) (R := 𝓞 (P.E s)) p_bc)
              (X : Over (Spec (of (F s)))) (_ : AddObj X) (_ : ModuleObj (𝓞 (P.E s)) X)
              (p : (Over.map (genericBase (F s))).obj X ⟶ B_s)
              (q : (Over.map (genericBase (F s))).obj X ⟶ A_s)
              (hp : letI := hModB; IsGroupBaseChange (R := 𝓞 (P.E s)) (genericBase (F s)) p)
              (hq : letI := hModA_tw; IsGroupBaseChange (R := 𝓞 (P.E s)) (genericBase (F s)) q),
              (letI := hModA_tw; IsLieChart A_s (genericBase (F s)) V z (fun a ↦ m (gO a))) ∧
              ∀ emb : F s →ₐ[ℚ] ℂ,
                let e_B := @liftBaseChangeFamily (F s) _ α A_s B_s _ _ (𝓞 (P.E s)) _ hModA hModB
                  p_bc hbc (P.Φ s) emb (e_A (emb.comp α.toAlgHom))
                letI := hModB; letI := hModA_tw
                ∃ R_emb : (P.Φ s → ℂ) →L[ℂ] (P.Φ s → ℂ),
                  (∀ v : P.Φ s → ℂ, complexPush hp hq emb.toRingHom (e_B v) = e_A emb (R_emb v)) ∧
                  ‖R_emb (Pi.single τ₁ 1) τ₂‖ = 1))
    (h_raw : ∀ s : ℕ, s₁ ≤ s →
      ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation P s (S.val s) (F s)
        (fun emb τ ↦ Real.log (‖t s emb τ‖ ^ 2))) :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ERH.HasOneSidedConjugateDatum P s (S.val s) := by
  refine ERH.ConjugateDatum.eventually_hasOneSidedConjugateDatum_of_rawShimura S F
    (fun s emb τ ↦ Real.log (‖t s emb τ‖ ^ 2)) (fun s hs τ ↦ ?_) h_raw
  obtain ⟨A_s, _, _, d, hsmA, hembA, hModA, V, z, m, hz, μ_L, hm, hμ_val, hprim, h_idx, ht,
    h_per, ⟨L', _, _, φ_s, φ_bot, A_s', A_bot', _, _, _, _, p_s, h_bc_s, p_bot, h_bc_bot,
      m_pow, hm_pow, X_prod, _, p_prod, q_prod, hp_prod, hq_prod⟩,
    ⟨e_A, he_A, hder, h_twists⟩⟩ := h_geom s hs
  have hμ_const : ∀ τ₁ τ₂ : P.Φ s,
      New.avgOverComplexEmbs (F s) (fun emb ↦ Real.log (‖t s emb τ₁‖ ^ 2)) =
        New.avgOverComplexEmbs (F s) (fun emb ↦ Real.log (‖t s emb τ₂‖ ^ 2)) :=
    avgOverComplexEmbs_const_of_genericFibre_cmTwists P s hsmA hModA hz μ_L hm hμ_val hprim
      e_A he_A (t s) ht hder h_twists
  have h_int : ∀ τ' : P.Φ s, (Pi.single τ' 1 : P.Φ s → F s) ∈ lieLattice A_s z := fun τ' ↦ by
    have h1 := (hprim τ' 1).2 isIntegral_one
    rwa [one_smul] at h1
  let : ModuleObj ℤ A_s := New.instModuleObjInt
  have hz_int : IsLieChart A_s (genericBase (F s)) V z (fun n : ℤ ↦ m (n : 𝓞 (P.E s))) :=
    hz.restrictInt hModA
  have hμ_det := ERH.MarkedCotangent.detHeight_of_faltingsHeight_marked_of_genericFibre_stableProductIso
    P s M_bot (fun emb τ' ↦ Real.log (‖t s emb τ'‖ ^ 2)) hsmA hembA hz_int ht (fun _ _ ↦ rfl)
    h_per h_int h_idx φ_s φ_bot h_bc_s h_bc_bot hm_pow hp_prod hq_prod
  exact ERH.MarkedCotangent.avgOverComplexEmbs_eq_neg_log_bigOmega_of_faltingsHeight_detHeight
    P s M_bot hAvg (fun emb τ' ↦ Real.log (‖t s emb τ'‖ ^ 2)) hμ_const hμ_det τ

/-- **Minimal-hypothesis T4 + T10 → `ERH.HasOneSidedConjugateDatum` assembly (`carbon-4` Wave 4
`(L2)` + `carbon-15` `c02629ec4a5` + `carbon-5`):**
simultaneously eliminates:
1. free `μ_emb` & `SerreTensorHeight` (using `M_bot : BottomCMModelFamily` + `t`),
2. `hμ_const` (discharged via `avgOverComplexEmbs_const_of_genericFibre_cmTwists`),
3. manual `stageDiscrCorrection` computation in `h_idx` (discharged via `carbon-4`'s unconditional
   Record 74 `(L2)` `h_idx_of_relIndex_sq_eq_absNorm_prod_diffIdeal` from `(L1)`
   `relIndex ^ 2 = Ideal.absNorm ∏_{τ₁ ≠ τ₂} diffIdeal (emb τ₁) (emb τ₂)`!),
4. integral product & twist isomorphisms (generic-fibre only!), AND
5. bottom-descent `(π₀, b₀, hnorm₀, him₀, hW_j, hW_α, hrate)` (consuming minimal
   `ERH.ConjugateDatum.ExistentialCMThetaConjugation` directly via
   `eventually_hasOneSidedConjugateDatum_of_existential`)! -/
theorem eventually_hasOneSidedConjugateDatum_of_genericFibre_cmModel_and_existential
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : New.Parameters k} (S : P.SourceProfile)
    (M_bot : ERH.BottomCMModelFamily P)
    (hAvg : ERH.YuanZhangAveraged P M_bot.height)
    (F : ℕ → IntermediateField ℚ ℂ) [∀ s, NumberField (F s)] [∀ s, Normal ℚ (F s)]
    (t : ∀ s : ℕ, (F s →ₐ[ℚ] ℂ) → P.Φ s → ℂ)
    {s₁ : ℕ}
    (h_geom : ∀ s : ℕ, s₁ ≤ s →
      ∃ (embE : P.Φ s → (P.E s →+* F s))
        (_ : ∀ (τ : P.Φ s) (x : P.E s), (embE τ x : ℂ) = Φ τ x)
        (A_s : Over (Spec (of (𝓞 (F s))))) (_ : AddObj A_s) (_ : UniversallyClosed A_s.hom)
        (d : ℕ) (_ : SmoothOfRelativeDimension d A_s.hom) (_ : Variety.HasProjEmbedding A_s.hom)
        (hModA : ModuleObj (𝓞 (P.E s)) A_s)
        (V : A_s.left.Opens) (z : P.Φ s → Γ(A_s.left, V))
        (m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of (F s)))
        (_ : letI := hModA; IsLieChart A_s (genericBase (F s)) V z m),
        (∀ a : 𝓞 (P.E s), m a = Matrix.diagonal (fun τ ↦ embE τ (a : P.E s))) ∧
        (∀ (τ : P.Φ s) (c : F s), c • Pi.single τ (1 : F s) ∈ lieLattice A_s z ↔ IsIntegral ℤ c) ∧
        (((Submodule.span (𝓞 (F s)) (Set.range fun τ : P.Φ s ↦
          (Pi.single τ 1 : P.Φ s → F s))).toAddSubgroup.relIndex
            (lieLattice A_s z).toAddSubgroup) ^ 2 =
          Ideal.absNorm (∏ τ₁ : P.Φ s, ∏ τ₂ ∈ Finset.univ.erase τ₁,
            ERH.MarkedCotangent.diffIdeal (embE τ₁) (embE τ₂))) ∧
        (∀ emb τ, t s emb τ ≠ 0) ∧
        (∀ σ : F s →+* ℂ,
          IsPeriodDatum A_s z σ (Matrix.diagonal (t s (RingHom.equivRatAlgHom (F s) ℂ σ))) 1) ∧
        (∃ (L' : Type) (_ : Field L') (_ : NumberField L')
          (φ_s : F s →+* L') (φ_bot : M_bot.K P.vacuumBottomCMType →+* L')
          (A_s' A_bot' : Over (Spec (of (𝓞 L'))))
          (_ : AddObj A_s') (_ : AddObj A_bot')
          (_ : UniversallyClosed A_s'.hom) (_ : UniversallyClosed A_bot'.hom)
          (p_s : (Over.map (intBaseOfRingHom φ_s)).obj A_s' ⟶ A_s)
          (_ : letI := New.instModuleObjInt (S := Spec (of (𝓞 (F s)))) (A := A_s)
               letI := New.instModuleObjInt (S := Spec (of (𝓞 L'))) (A := A_s')
               IsGroupBaseChange (intBaseOfRingHom φ_s) (R := ℤ) p_s)
          (p_bot : (Over.map (intBaseOfRingHom φ_bot)).obj A_bot' ⟶ M_bot.A P.vacuumBottomCMType)
          (_ : letI := New.instModuleObjInt (S := Spec (of (𝓞 (M_bot.K P.vacuumBottomCMType))))
                 (A := M_bot.A P.vacuumBottomCMType)
               letI := New.instModuleObjInt (S := Spec (of (𝓞 L'))) (A := A_bot')
               IsGroupBaseChange (intBaseOfRingHom φ_bot) (R := ℤ) p_bot)
          (m_pow : ℕ) (_ : 0 < m_pow)
          (X_prod : Over (Spec (of L'))) (_ : AddObj X_prod)
          (p_prod : (Over.map (genericBase L')).obj X_prod ⟶ New.Arakelov.iterProd A_s' (m_pow - 1))
          (q_prod : (Over.map (genericBase L')).obj X_prod ⟶
            New.Arakelov.iterProd A_bot' (Module.finrank P.F (P.E s) * m_pow - 1)),
          letI := New.instModuleObjInt (S := Spec (of L')) (A := X_prod)
          letI := New.instModuleObjInt (S := Spec (of (𝓞 L'))) (A := New.Arakelov.iterProd A_s' (m_pow - 1))
          letI := New.instModuleObjInt (S := Spec (of (𝓞 L')))
            (A := New.Arakelov.iterProd A_bot' (Module.finrank P.F (P.E s) * m_pow - 1))
          IsGroupBaseChange (genericBase L') (R := ℤ) p_prod ∧
          IsGroupBaseChange (genericBase L') (R := ℤ) q_prod) ∧
        (∃ (e_A : ∀ emb : F s →ₐ[ℚ] ℂ, (P.Φ s → ℂ) →+ (Over.mk (complexBase emb.toRingHom) ⟶ A_s)),
          (∀ emb : F s →ₐ[ℚ] ℂ, HolomorphicAt (fun v ↦ (e_A emb v).left) 0) ∧
          (∀ (emb : F s →ₐ[ℚ] ℂ) (τ₁ τ₂ : P.Φ s),
            fderiv ℂ (fun v ↦ PointFn.ofSection (z τ₂) (of ℂ) (e_A emb v).left) 0 (Pi.single τ₁ 1) =
              if τ₂ = τ₁ then (t s emb τ₁)⁻¹ else 0) ∧
          ∀ (τ₁ τ₂ : P.Φ s) (σ : ℂ ≃+* ℂ) (_ : P.PreservesCMType s σ)
            (g : P.E s ≃ₐ[P.F] P.E s) (_ : ∀ x : P.E s, σ (Φ τ₁ x) = Φ τ₂ (g x))
            (α : F s ≃ₐ[ℚ] F s) (_ : ∀ x : F s, (F s).val (α x) = σ ((F s).val x)),
            let gO : 𝓞 (P.E s) →+* 𝓞 (P.E s) := ringOfIntegersMap g.toRingHom
            ∃ (B_s : Over (Spec (of (𝓞 (F s))))) (_ : AddObj B_s) (_ : UniversallyClosed B_s.hom)
              (_ : SmoothOfRelativeDimension d B_s.hom)
              (hModB : ModuleObj (𝓞 (P.E s)) B_s) (hModA_tw : ModuleObj (𝓞 (P.E s)) A_s)
              (p_bc : (Over.map (intBaseOfRingHom α.toRingHom)).obj B_s ⟶ A_s)
              (hbc : letI := hModA; letI := hModB
                IsGroupBaseChange (intBaseOfRingHom α.toRingHom) (R := 𝓞 (P.E s)) p_bc)
              (X : Over (Spec (of (F s)))) (_ : AddObj X) (_ : ModuleObj (𝓞 (P.E s)) X)
              (p : (Over.map (genericBase (F s))).obj X ⟶ B_s)
              (q : (Over.map (genericBase (F s))).obj X ⟶ A_s)
              (hp : letI := hModB; IsGroupBaseChange (R := 𝓞 (P.E s)) (genericBase (F s)) p)
              (hq : letI := hModA_tw; IsGroupBaseChange (R := 𝓞 (P.E s)) (genericBase (F s)) q),
              (letI := hModA_tw; IsLieChart A_s (genericBase (F s)) V z (fun a ↦ m (gO a))) ∧
              ∀ emb : F s →ₐ[ℚ] ℂ,
                let e_B := @liftBaseChangeFamily (F s) _ α A_s B_s _ _ (𝓞 (P.E s)) _ hModA hModB
                  p_bc hbc (P.Φ s) emb (e_A (emb.comp α.toAlgHom))
                letI := hModB; letI := hModA_tw
                ∃ R_emb : (P.Φ s → ℂ) →L[ℂ] (P.Φ s → ℂ),
                  (∀ v : P.Φ s → ℂ, complexPush hp hq emb.toRingHom (e_B v) = e_A emb (R_emb v)) ∧
                  ‖R_emb (Pi.single τ₁ 1) τ₂‖ = 1))
    (h_ex : ∀ s : ℕ, s₁ ≤ s →
      ERH.ConjugateDatum.ExistentialCMThetaConjugation P s (S.val s) (F s)
        (fun emb τ ↦ Real.log (‖t s emb τ‖ ^ 2))) :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ERH.HasOneSidedConjugateDatum P s (S.val s) := by
  refine ERH.ConjugateDatum.eventually_hasOneSidedConjugateDatum_of_existential S F
    (fun s emb τ ↦ Real.log (‖t s emb τ‖ ^ 2)) (fun s hs τ ↦ ?_) h_ex
  obtain ⟨embE, hembE, A_s, _, _, d, hsmA, hembA, hModA, V, z, m, hz, hm, hprim, hL1, ht,
    h_per, ⟨L', _, _, φ_s, φ_bot, A_s', A_bot', _, _, _, _, p_s, h_bc_s, p_bot, h_bc_bot,
      m_pow, hm_pow, X_prod, _, p_prod, q_prod, hp_prod, hq_prod⟩,
    ⟨e_A, he_A, hder, h_twists⟩⟩ := h_geom s hs
  have hμ_const : ∀ τ₁ τ₂ : P.Φ s,
      New.avgOverComplexEmbs (F s) (fun emb ↦ Real.log (‖t s emb τ₁‖ ^ 2)) =
        New.avgOverComplexEmbs (F s) (fun emb ↦ Real.log (‖t s emb τ₂‖ ^ 2)) :=
    avgOverComplexEmbs_const_of_genericFibre_cmTwists P s hsmA hModA hz
      (fun a τ' ↦ embE τ' (a : P.E s)) hm (fun a τ' ↦ hembE τ' (a : P.E s)) hprim
      e_A he_A (t s) ht hder h_twists
  have h_int : ∀ τ' : P.Φ s, (Pi.single τ' 1 : P.Φ s → F s) ∈ lieLattice A_s z := fun τ' ↦ by
    have h1 := (hprim τ' 1).2 isIntegral_one
    rwa [one_smul] at h1
  have h_idx := ERH.MarkedCotangent.h_idx_of_relIndex_sq_eq_absNorm_prod_diffIdeal P s
    embE hembE _ hL1
  let : ModuleObj ℤ A_s := New.instModuleObjInt
  have hz_int : IsLieChart A_s (genericBase (F s)) V z (fun n : ℤ ↦ m (n : 𝓞 (P.E s))) :=
    hz.restrictInt hModA
  have hμ_det := ERH.MarkedCotangent.detHeight_of_faltingsHeight_marked_of_genericFibre_stableProductIso
    P s M_bot (fun emb τ' ↦ Real.log (‖t s emb τ'‖ ^ 2)) hsmA hembA hz_int ht (fun _ _ ↦ rfl)
    h_per h_int h_idx φ_s φ_bot h_bc_s h_bc_bot hm_pow hp_prod hq_prod
  exact ERH.MarkedCotangent.avgOverComplexEmbs_eq_neg_log_bigOmega_of_faltingsHeight_detHeight
    P s M_bot hAvg (fun emb τ' ↦ Real.log (‖t s emb τ'‖ ^ 2)) hμ_const hμ_det τ

/-! ## §5. Automatic `O`-Stability of `lieLattice` & Polarized CM Isogeny (`q > 0`) Scale Ratio -/

/-- **Unconditional `O`-stability of `lieLattice A z` in any diagonal `O`-Lie-chart:**
discharges `h_stable` in `YuanZhangStageIndex.h_idx_of_cyclic_lieLattice` automatically from
`hz : IsLieChart A (genericBase K) V z m` and `m a = Matrix.diagonal (χ a)`! -/
theorem lieLattice_stable_of_diagonal_isLieChart
    {K : Type} [Field K] [NumberField K]
    {A : Over (Spec (of (𝓞 K)))} [AddObj A]
    {O : Type} [Ring O] [ModuleObj O A]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {V : A.left.Opens} {z : ι → Γ(A.left, V)} {m : O → Matrix ι ι (of K)}
    (hz : IsLieChart A (genericBase K) V z m)
    (χ : O → ι → K) (hm : ∀ a, m a = Matrix.diagonal (χ a))
    (a : O) (x : ι → K) (hx : x ∈ lieLattice A z) :
    (fun i ↦ χ a i * x i) ∈ lieLattice A z := by
  obtain ⟨y, hy, rfl⟩ := (mem_lieLattice_iff A z hz).1 hx
  refine Submodule.subset_span ⟨a • y, isInfinitesimal_smul_over _ hy a, ?_⟩
  funext i
  have hgen : genericTangent A (a • y) = a • genericTangent A y := by
    simp only [genericTangent, ModuleObj.comp_smul]
  have hsm := hz.tangentCoords_smul (genDualBase_eq K) hy.isInfinitesimal_genericTangent a
  change (tangentCoords z (genericTangent A (a • y)) i).snd = χ a i * (tangentCoords z (genericTangent A y) i).snd
  have hdiag_i : m a i i = χ a i := by rw [hm a]; exact Matrix.diagonal_apply_eq (χ a) i
  have hdiag_ne (k : ι) (hki : k ≠ i) : m a i k = 0 := by
    rw [hm a]; exact Matrix.diagonal_apply_ne (χ a) (Ne.symm hki)
  rw [hgen, hsm]
  simp only [Matrix.mulVec, dotProduct, snd_sum]
  rw [Finset.sum_eq_single i]
  · rw [Matrix.map_apply, hdiag_i,
      tangentCoords_eq_inr_snd hz (genDualBase_eq K) hy.isInfinitesimal_genericTangent i]
    change ((inl (χ a i) : TrivSqZeroExt K K) * inr _).snd = _
    simp [mul_comm]
  · intro k _ hki
    rw [Matrix.map_apply, hdiag_ne k hki, map_zero, zero_mul, snd_zero]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- **General `q`-scaled polarization preservation + diagonal `O`-equivariance forces
`‖R (Pi.single i₁ 1) i₂‖ ^ 2 = q`:**
extends `norm_entry_eq_one_of_equivariant_and_preserves_hermNormSq` to an arbitrary degree-`q`
polarized CM isogeny (`∑ j, ‖R v j‖ ^ 2 = q * ∑ j, ‖v j‖ ^ 2`). -/
theorem norm_sq_entry_eq_of_equivariant_and_scales_hermNormSq
    {O ι : Type} [Fintype ι] [DecidableEq ι]
    (R : (ι → ℂ) →ₗ[ℂ] (ι → ℂ))
    (χ₁ χ₂ : O → ι → ℂ) (i₁ i₂ : ι) (q : ℝ)
    (hχ_eq : ∀ a : O, χ₁ a i₁ = χ₂ a i₂)
    (hχ_sep : ∀ j : ι, j ≠ i₂ → ∃ a : O, χ₂ a j ≠ χ₂ a i₂)
    (h_eqv : ∀ (a : O) (v : ι → ℂ),
      R ((Matrix.diagonal (χ₁ a)).mulVec v) = (Matrix.diagonal (χ₂ a)).mulVec (R v))
    (h_pol : ∀ v : ι → ℂ, ∑ j : ι, ‖R v j‖ ^ 2 = q * ∑ j : ι, ‖v j‖ ^ 2) :
    ‖R (Pi.single i₁ 1) i₂‖ ^ 2 = q := by
  have hzero (j : ι) (hj : j ≠ i₂) : R (Pi.single i₁ 1) j = 0 := by
    obtain ⟨a, ha⟩ := hχ_sep j hj
    have hL : (Matrix.diagonal (χ₁ a)).mulVec (Pi.single i₁ (1 : ℂ)) = χ₁ a i₁ • Pi.single i₁ 1 := by
      ext k
      by_cases hki : k = i₁
      · subst hki; simp [Matrix.mulVec_diagonal]
      · simp [Matrix.mulVec_diagonal, Pi.single_eq_of_ne hki]
    have h1 := congrFun (h_eqv a (Pi.single i₁ 1)) j
    rw [hL, map_smul, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_diagonal, hχ_eq a] at h1
    have hsub : (χ₂ a j - χ₂ a i₂) * R (Pi.single i₁ 1) j = 0 := by linear_combination -h1
    exact (mul_eq_zero.1 hsub).resolve_left (sub_ne_zero.2 ha)
  have hnorm_sq := h_pol (Pi.single i₁ 1)
  have hLHS : ∑ j : ι, ‖R (Pi.single i₁ 1) j‖ ^ 2 = ‖R (Pi.single i₁ 1) i₂‖ ^ 2 := by
    rw [Finset.sum_eq_single i₂]
    · intro j _ hji; simp [hzero j hji]
    · intro h; exact absurd (Finset.mem_univ i₂) h
  have hRHS : ∑ j : ι, ‖(Pi.single i₁ (1 : ℂ) : ι → ℂ) j‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single i₁]
    · simp
    · intro j _ hji; simp [Pi.single_eq_of_ne hji]
    · intro h; exact absurd (Finset.mem_univ i₁) h
  rw [hLHS, hRHS, mul_one] at hnorm_sq
  exact hnorm_sq

/-- **Exact average-log-scale difference under a polarized CM isogeny (`q * ‖t (emb ∘ α) i₁‖² =
‖emb a‖² * ‖t emb i₂‖²`, matching `erh-23`'s `scaleRatio_of_polarizedHom`):** -/
theorem avgOverComplexEmbs_sub_eq_of_right_isogeny_scale
    {L : IntermediateField ℚ ℂ} [NumberField L] {ι : Type}
    (t : (L →ₐ[ℚ] ℂ) → ι → ℂ) (ht : ∀ emb i, t emb i ≠ 0)
    (α : L ≃ₐ[ℚ] L) (a : L) (ha : a ≠ 0) (q : ℝ) (hq : 0 < q) (i₁ i₂ : ι)
    (hscale : ∀ emb : L →ₐ[ℚ] ℂ,
      q * ‖t (emb.comp α.toAlgHom) i₁‖ ^ 2 = ‖emb a‖ ^ 2 * ‖t emb i₂‖ ^ 2) :
    New.avgOverComplexEmbs L (fun emb ↦ Real.log (‖t emb i₁‖ ^ 2)) -
        New.avgOverComplexEmbs L (fun emb ↦ Real.log (‖t emb i₂‖ ^ 2)) =
      2 * Real.log |(Algebra.norm ℚ a : ℝ)| / (Module.finrank ℚ L : ℝ) - Real.log q := by
  have h1 := ERH.ConjugateDatum.avgOverComplexEmbs_comp_algEquiv_eq α
    (fun emb : L →ₐ[ℚ] ℂ ↦ Real.log (‖t emb i₁‖ ^ 2))
  have hstep (emb : L →ₐ[ℚ] ℂ) :
      Real.log q + Real.log (‖t (emb.comp α.toAlgHom) i₁‖ ^ 2) =
        Real.log (‖emb a‖ ^ 2) + Real.log (‖t emb i₂‖ ^ 2) := by
    rw [← Real.log_mul hq.ne' (pow_ne_zero 2 (norm_ne_zero_iff.2 (ht _ i₁))),
      ← Real.log_mul (pow_ne_zero 2 (norm_ne_zero_iff.2 ((map_ne_zero emb).2 ha)))
        (pow_ne_zero 2 (norm_ne_zero_iff.2 (ht emb i₂))),
      hscale emb]
  have hfun : (fun emb : L →ₐ[ℚ] ℂ ↦ Real.log q) +
      (fun emb : L →ₐ[ℚ] ℂ ↦ Real.log (‖t (emb.comp α.toAlgHom) i₁‖ ^ 2)) =
      (fun emb : L →ₐ[ℚ] ℂ ↦ Real.log (‖emb a‖ ^ 2)) +
      (fun emb : L →ₐ[ℚ] ℂ ↦ Real.log (‖t emb i₂‖ ^ 2)) := by
    ext emb; exact hstep emb
  have havg := congrArg (New.avgOverComplexEmbs L) hfun
  rw [New.avgOverComplexEmbs_add, New.avgOverComplexEmbs_add, New.avgOverComplexEmbs_const,
    h1, ERH.MarkedCotangent.avgOverComplexEmbs_log_sq_norm_eq ha, div_mul_eq_mul_div] at havg
  linarith

/-- **`O`-equivariance of `TangentMap.tangentMap` along an `O`-linear integral homomorphism:** -/
theorem tangentMap_mulVec_of_smul
    {K : Type} [Field K] [NumberField K]
    {A B : Over (Spec (of (𝓞 K)))} [AddObj A] [AddObj B]
    {O : Type} [Ring O] [ModuleObj O A] [ModuleObj O B]
    (f : A ⟶ B) [IsAdditive f]
    (hf_smul : ∀ {T : Over (Spec (of (𝓞 K)))} (a : O) (y : T ⟶ A), (a • y) ≫ f = a • (y ≫ f))
    {ι ι' : Type} [Fintype ι] [Fintype ι']
    {V : A.left.Opens} {z : ι → Γ(A.left, V)}
    {V' : B.left.Opens} {z' : ι' → Γ(B.left, V')}
    {m : O → Matrix ι ι (of K)} {m' : O → Matrix ι' ι' (of K)}
    (hz : IsLieChart A (genericBase K) V z m)
    (hz' : IsLieChart B (genericBase K) V' z' m')
    (a : O) (c : ι → K) :
    tangentMap f z' hz (genDualBase_eq K) ((m a).mulVec c) =
      (m' a).mulVec (tangentMap f z' hz (genDualBase_eq K) c) := by
  let y := tangentOf hz (genDualBase_eq K) c
  have hy_inf : IsInfinitesimal (dualFst K) y := isInfinitesimal_tangentOf hz (genDualBase_eq K) c
  have hay_eq : a • y = tangentOf hz (genDualBase_eq K) ((m a).mulVec c) := by
    refine (existsUnique_tangent hz (genDualBase_eq K) ((m a).mulVec c)).unique ?_
      ⟨isInfinitesimal_tangentOf hz (genDualBase_eq K) _,
        snd_tangentCoords_tangentOf hz (genDualBase_eq K) _⟩
    refine ⟨isInfinitesimal_smul_over (dualFst K) hy_inf a, fun i ↦ ?_⟩
    rw [hz.tangentCoords_smul (genDualBase_eq K) hy_inf a]
    simp only [Matrix.mulVec, dotProduct, snd_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [tangentCoords_eq_inr_snd hz (genDualBase_eq K) hy_inf k,
      snd_tangentCoords_tangentOf hz (genDualBase_eq K) c k]
    change ((inl (m a i k) : TrivSqZeroExt K K) * inr (c k)).snd = m a i k * c k
    simp [mul_comm]
  have hy'_inf : IsInfinitesimal (dualFst K) (y ≫ f) := isInfinitesimal_comp_hom f hy_inf
  funext j
  change (tangentCoords z' (tangentOf hz (genDualBase_eq K) ((m a).mulVec c) ≫ f) j).snd = _
  rw [← hay_eq, hf_smul a y, hz'.tangentCoords_smul (genDualBase_eq K) hy'_inf a]
  simp only [Matrix.mulVec, dotProduct, snd_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [tangentCoords_eq_inr_snd hz' (genDualBase_eq K) hy'_inf k]
  change ((inl (m' a j k) : TrivSqZeroExt K K) * inr (tangentMap f z' hz (genDualBase_eq K) c k)).snd = _
  simp [mul_comm]

/-- **Polarized CM isogeny scale-ratio theorem (arbitrary degree `q > 0`, NO isomorphism assumed!):**
for any integral `O`-linear morphism `f : B_s ⟶ A_s` from the `α`-base change `B_s` of `A_s`
(intertwining the `O`-action with `α (χ a i₁) = χ_tw a i₂`), if on every complex fibre
`f ∘ e_B emb = e_A emb ∘ R_emb` with `‖R_emb (Pi.single i₁ 1) i₂‖ ^ 2 = q` (`0 < q`), then
`a := tangentMap f z hz_B (genDualBase_eq L) (Pi.single i₁ 1) i₂` satisfies:
1. `IsIntegral ℤ a` (automatic from `TangentMap.map_tangentMap_lieLattice_le` + primitivity!),
2. `a ≠ 0`,
3. `∀ emb, q * ‖t (emb.comp α) i₁‖ ^ 2 = ‖emb a‖ ^ 2 * ‖t emb i₂‖ ^ 2`, and
4. `avgOverComplexEmbs L (log ‖t · i₁‖²) - avgOverComplexEmbs L (log ‖t · i₂‖²) =
    2 * Real.log |(Algebra.norm ℚ a : ℝ)| / [L : ℚ] - Real.log q`! -/
theorem exists_isogeny_scale_ratio_of_polarized_cmHom
    {L : IntermediateField ℚ ℂ} [NumberField L]
    (α : L ≃ₐ[ℚ] L)
    {A_s B_s : Over (Spec (of (𝓞 L)))} [AddObj A_s] [AddObj B_s]
    {d : ℕ} (hsmA : SmoothOfRelativeDimension d A_s.hom)
    {O : Type} [Ring O]
    (hModA : ModuleObj O A_s) (hModB : ModuleObj O B_s) (hModA_tw : ModuleObj O A_s)
    {p_bc : (Over.map (intBaseOfRingHom α.toRingHom)).obj B_s ⟶ A_s}
    (hbc : letI := hModA; letI := hModB
      IsGroupBaseChange (intBaseOfRingHom α.toRingHom) (R := O) p_bc)
    (f : B_s ⟶ A_s) [IsAdditive f]
    (hf_smul : letI := hModB; letI := hModA_tw
      ∀ {T : Over (Spec (of (𝓞 L)))} (a : O) (y : T ⟶ B_s), (a • y) ≫ f = a • (y ≫ f))
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {V : A_s.left.Opens} {z : ι → Γ(A_s.left, V)}
    {m m_tw : O → Matrix ι ι (of L)}
    (hz : letI := hModA; IsLieChart A_s (genericBase L) V z m)
    (hz_tw : letI := hModA_tw; IsLieChart A_s (genericBase L) V z m_tw)
    (χ χ_tw : O → ι → L)
    (hm : ∀ a, m a = Matrix.diagonal (χ a))
    (hm_tw : ∀ a, m_tw a = Matrix.diagonal (χ_tw a))
    (i₁ i₂ : ι)
    (hχ_eq : ∀ a : O, α (χ a i₁) = χ_tw a i₂)
    (hχ_sep : ∀ j : ι, j ≠ i₂ → ∃ a : O, χ_tw a j ≠ χ_tw a i₂)
    (hprim₁ : ∀ c : L, c • Pi.single i₁ (1 : L) ∈ lieLattice A_s z ↔ IsIntegral ℤ c)
    (hprim₂ : ∀ c : L, c • Pi.single i₂ (1 : L) ∈ lieLattice A_s z ↔ IsIntegral ℤ c)
    (e_A : ∀ emb : L →ₐ[ℚ] ℂ, (ι → ℂ) →+ (Over.mk (complexBase emb.toRingHom) ⟶ A_s))
    (he_A : ∀ emb : L →ₐ[ℚ] ℂ, HolomorphicAt (fun v ↦ (e_A emb v).left) 0)
    (t : (L →ₐ[ℚ] ℂ) → ι → ℂ) (ht : ∀ emb i, t emb i ≠ 0)
    (hder : ∀ (emb : L →ₐ[ℚ] ℂ) (i j : ι),
      fderiv ℂ (fun v ↦ PointFn.ofSection (z j) (of ℂ) (e_A emb v).left) 0 (Pi.single i 1) =
        if j = i then (t emb i)⁻¹ else 0)
    (q : ℝ) (hq : 0 < q)
    (h_inter : ∀ emb : L →ₐ[ℚ] ℂ,
      let e_B := @liftBaseChangeFamily L _ α A_s B_s _ _ O _ hModA hModB p_bc hbc ι emb
        (e_A (emb.comp α.toAlgHom))
      ∃ R_emb : (ι → ℂ) →L[ℂ] (ι → ℂ),
        (∀ v : ι → ℂ, compHom f (e_B v) = e_A emb (R_emb v)) ∧
        ‖R_emb (Pi.single i₁ 1) i₂‖ ^ 2 = q) :
    ∃ a : 𝓞 L, (a : L) ≠ 0 ∧
      (∀ emb : L →ₐ[ℚ] ℂ,
        q * ‖t (emb.comp α.toAlgHom) i₁‖ ^ 2 = ‖emb (a : L)‖ ^ 2 * ‖t emb i₂‖ ^ 2) ∧
      New.avgOverComplexEmbs L (fun emb ↦ Real.log (‖t emb i₁‖ ^ 2)) -
          New.avgOverComplexEmbs L (fun emb ↦ Real.log (‖t emb i₂‖ ^ 2)) =
        2 * Real.log |(Algebra.norm ℚ (a : L) : ℝ)| / (Module.finrank ℚ L : ℝ) - Real.log q := by
  let := hModA
  have hz_B : letI := hModB; IsLieChart B_s (genericBase L)
      (p_bc.left ⁻¹ᵁ V) (pullChart p_bc z) (fun a ↦ (m a).map (ofHom α.toRingHom)) :=
    @isLieChart_pullChart_ringHom L L _ _ _ _ A_s B_s _ _ O _ hModA hModB ι _ _ V z m
      α.toRingHom p_bc hbc hz
  have hm_B (a : O) : (m a).map (ofHom α.toRingHom) = Matrix.diagonal (fun i ↦ α (χ a i)) := by
    rw [hm a]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [Matrix.diagonal]
    · simp [Matrix.diagonal, hij]
  have hprim_B : ∀ c : L, c • Pi.single i₁ (1 : L) ∈ lieLattice B_s (pullChart p_bc z) ↔ IsIntegral ℤ c :=
    @primitive_eigenline_baseChange_of_ringEquiv L L _ _ _ _ A_s B_s _ _ O _ hModA hModB ι _ _ V z m
      α.toRingEquiv p_bc hbc d hsmA hz i₁ hprim₁
  let := hModB
  let := hModA_tw
  let T := tangentMapₗ f z hz_B hz_tw (genDualBase_eq L)
  have hT_zero (j : ι) (hj : j ≠ i₂) : T (Pi.single i₁ 1) j = 0 := by
    obtain ⟨b, hb⟩ := hχ_sep j hj
    have hmul := tangentMap_mulVec_of_smul f hf_smul hz_B hz_tw b (Pi.single i₁ 1)
    have hL : ((m b).map (ofHom α.toRingHom)).mulVec (Pi.single i₁ (1 : L)) =
        α (χ b i₁) • Pi.single i₁ 1 := by
      rw [hm_B b]
      ext k
      by_cases hki : k = i₁
      · subst hki; simp [Matrix.mulVec_diagonal]
      · simp [Matrix.mulVec_diagonal, Pi.single_eq_of_ne hki]
    have h_eq : α (χ b i₁) • T (Pi.single i₁ 1) = (m_tw b).mulVec (T (Pi.single i₁ 1)) := by
      calc α (χ b i₁) • T (Pi.single i₁ 1)
          = T (α (χ b i₁) • Pi.single i₁ 1) := (T.map_smul _ _).symm
        _ = T (((m b).map (ofHom α.toRingHom)).mulVec (Pi.single i₁ 1)) := by rw [← hL]
        _ = (m_tw b).mulVec (T (Pi.single i₁ 1)) := hmul
    have hj_eq := congrFun h_eq j
    rw [hm_tw b, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, hχ_eq b] at hj_eq
    have hsub : (χ_tw b j - χ_tw b i₂) * T (Pi.single i₁ 1) j = 0 := by linear_combination -hj_eq
    exact (mul_eq_zero.1 hsub).resolve_left (sub_ne_zero.2 hb)
  let a₀ : L := T (Pi.single i₁ 1) i₂
  have hT_single : T (Pi.single i₁ 1) = a₀ • Pi.single i₂ 1 := by
    ext j
    by_cases hji : j = i₂
    · subst hji; simp [a₀]
    · simp [hT_zero j hji, Pi.single_eq_of_ne hji]
  have ha_int : IsIntegral ℤ a₀ := by
    have h1 : Pi.single i₁ (1 : L) ∈ lieLattice B_s (pullChart p_bc z) := by
      simpa using (hprim_B 1).2 isIntegral_one
    have h2 : a₀ • Pi.single i₂ (1 : L) ∈ lieLattice A_s z := by
      rw [← hT_single]
      exact map_tangentMap_lieLattice_le f hz_B hz_tw ⟨Pi.single i₁ 1, h1, rfl⟩
    exact (hprim₂ a₀).1 h2
  have hscale (emb : L →ₐ[ℚ] ℂ) :
      q * ‖t (emb.comp α.toAlgHom) i₁‖ ^ 2 = ‖emb a₀‖ ^ 2 * ‖t emb i₂‖ ^ 2 := by
    let e_B := @liftBaseChangeFamily L _ α A_s B_s _ _ O _ hModA hModB p_bc hbc ι emb
      (e_A (emb.comp α.toAlgHom))
    have he_B_push (v : ι → ℂ) :
        pushPoint p_bc (complexBase_comp_intBaseOfRingHom α emb) (e_B v) = e_A (emb.comp α.toAlgHom) v := by
      let := hModA; let := hModB
      exact hbc.pushPoint_pushAddEquiv_symm (complexBase_comp_intBaseOfRingHom α emb)
        (e_A (emb.comp α.toAlgHom) v)
    have he_B_hol : HolomorphicAt (fun v ↦ (e_B v).left) 0 := by
      have hpb : IsPullback p_bc.left B_s.hom A_s.hom (intBaseOfRingHom α.toRingHom) := by
        let := hModA; let := hModB; exact hbc.isPullback
      refine holomorphicAt_of_comp_left_ringHom α.toRingHom hpb emb.toRingHom (fun v ↦ e_B v) 0 ?_
      have hfun : (fun v ↦ (e_B v).left ≫ p_bc.left) = fun v ↦ (e_A (emb.comp α.toAlgHom) v).left :=
        funext fun v ↦ congrArg CommaMorphism.left (he_B_push v)
      rw [hfun]
      exact he_A (emb.comp α.toAlgHom)
    obtain ⟨R_emb, hR_eq, hR_norm_sq⟩ := h_inter emb
    have hzero_A : LandsIn (e_A emb 0).left V := by
      let := hModA
      rw [map_zero]
      exact hz.zero_landsIn (specMap_comp_genericBase emb.toRingHom)
    have hdiff_A : DifferentiableAt ℂ
        (fun v ↦ PointFn.ofSection (z i₂) (of ℂ) (e_A emb v).left) 0 :=
      (he_A emb (PointFn.isRegularOn_ofSection (z i₂)) hzero_A).2.differentiableAt
    have hchain := fderiv_chart_comp_hom_eq_mulVec f hz_B hz_tw emb.toRingHom e_B he_B_hol
      (Pi.single i₁ 1)
    have hchain_i₂ := congrFun hchain i₂
    have hLHS : fderiv ℂ (fun v ↦ PointFn.ofSection (z i₂) (of ℂ) (e_B v ≫ f).left)
          0 (Pi.single i₁ 1) =
        R_emb (Pi.single i₁ 1) i₂ * (t emb i₂)⁻¹ := by
      have hfun : (fun v ↦ PointFn.ofSection (z i₂) (of ℂ) (e_B v ≫ f).left) =
          (fun v ↦ PointFn.ofSection (z i₂) (of ℂ) (e_A emb v).left) ∘ R_emb :=
        funext fun v ↦ by
          change PointFn.ofSection (z i₂) (of ℂ) (compHom f (e_B v)).left = _
          rw [hR_eq v]; rfl
      rw [hfun, fderiv_comp 0 (by simpa only [map_zero] using hdiff_A) R_emb.differentiableAt,
        R_emb.fderiv, ContinuousLinearMap.comp_apply, map_zero]
      have hvec : R_emb (Pi.single i₁ 1) =
          ∑ k : ι, R_emb (Pi.single i₁ 1) k • (Pi.single k (1 : ℂ) : ι → ℂ) := by
        ext j
        rw [Finset.sum_apply, Finset.sum_eq_single j]
        · simp
        · intro k _ hkj; simp [Pi.single_eq_of_ne (Ne.symm hkj)]
        · intro h; exact absurd (Finset.mem_univ j) h
      conv_lhs => rw [hvec]
      rw [map_sum, Finset.sum_eq_single i₂]
      · rw [map_smul, smul_eq_mul, hder emb i₂ i₂]; simp
      · intro k _ hki
        rw [map_smul, smul_eq_mul, hder emb k i₂]; simp [Ne.symm hki]
      · intro h; exact absurd (Finset.mem_univ i₂) h
    have hder_B (k : ι) :
        fderiv ℂ (fun v ↦ PointFn.ofSection (pullChart p_bc z k) (of ℂ) (e_B v).left) 0 (Pi.single i₁ 1) =
          if k = i₁ then (t (emb.comp α.toAlgHom) i₁)⁻¹ else 0 := by
      have hfun : (fun v ↦ PointFn.ofSection (pullChart p_bc z k) (of ℂ) (e_B v).left) =
          fun v ↦ PointFn.ofSection (z k) (of ℂ) (e_A (emb.comp α.toAlgHom) v).left := by
        funext v
        rw [ofSection_pull (p := p_bc) (z k)]
        exact congrArg (PointFn.ofSection (z k) (of ℂ)) (congrArg CommaMorphism.left (he_B_push v))
      rw [hfun]
      exact hder (emb.comp α.toAlgHom) i₁ k
    have hRHS :
        ((LinearMap.toMatrix' T).map emb.toRingHom).mulVec
          (fun k ↦ fderiv ℂ (fun v ↦ PointFn.ofSection (pullChart p_bc z k) (of ℂ) (e_B v).left) 0
            (Pi.single i₁ 1)) i₂ =
        emb a₀ * (t (emb.comp α.toAlgHom) i₁)⁻¹ := by
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, hder_B]
      rw [Finset.sum_eq_single i₁]
      · simp only [↓reduceIte, LinearMap.toMatrix'_apply]
        change emb ((T (Pi.single i₁ 1)) i₂) * (t (emb.comp α.toAlgHom) i₁)⁻¹ = _
        rw [hT_single, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
      · intro k _ hki; simp [hki]
      · intro h; exact absurd (Finset.mem_univ i₁) h
    rw [hLHS, hRHS] at hchain_i₂
    have hsq := congrArg (fun c : ℂ ↦ ‖c‖ ^ 2) hchain_i₂
    simp only [norm_mul, norm_inv, mul_pow, inv_pow, hR_norm_sq] at hsq
    rw [← div_eq_mul_inv, ← div_eq_mul_inv] at hsq
    have ht1 : ‖t (emb.comp α.toAlgHom) i₁‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 (ht _ i₁))
    have ht2 : ‖t emb i₂‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 (ht emb i₂))
    exact (div_eq_div_iff ht2 ht1).1 hsq
  have ha_ne : a₀ ≠ 0 := by
    intro h0
    have h_emb := hscale L.val
    rw [h0, map_zero, norm_zero, zero_pow two_ne_zero, zero_mul] at h_emb
    exact (mul_pos hq (pow_pos (norm_pos_iff.2 (ht _ i₁)) 2)).ne' h_emb
  refine ⟨⟨a₀, ha_int⟩, ha_ne, hscale,
    avgOverComplexEmbs_sub_eq_of_right_isogeny_scale t ht α a₀ ha_ne q hq i₁ i₂ hscale⟩

/-! ## §6. Normal Primitive-Chart Lift -/

/-- **Normal-field lift of `ERH.exists_primitive_chart` (`erh-14` / `carbon-4` Wave 7):**
for any smooth commutative group scheme `A / Spec (𝓞 K)` with an `O`-Lie-chart `z`, passes to
`T := New.galoisClosureC L` so `[Normal ℚ T]` holds automatically alongside the primitive
eigenline chart `∀ i c, c • Pi.single i 1 ∈ lieLattice A' z_prim ↔ IsIntegral ℤ c`! -/
theorem exists_normal_primitive_chart
    {K : IntermediateField ℚ ℂ} [NumberField K]
    {A : Over (Spec (of (𝓞 K)))} [AddObj A]
    {O : Type} [Ring O] [ModuleObj O A]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {V : A.left.Opens} {z : ι → Γ(A.left, V)} {m : O → Matrix ι ι (of K)}
    {n : ℕ} (hsm : SmoothOfRelativeDimension n A.hom)
    (hz : IsLieChart A (genericBase K) V z m) :
    ∃ (T : IntermediateField ℚ ℂ) (_ : NumberField T) (_ : Normal ℚ T) (hKT : K ≤ T),
      letI := (IntermediateField.inclusion hKT).toAlgebra
      ∀ (A' : Over (Spec (of (𝓞 T)))) [AddObj A'] [ModuleObj O A']
        (p : (Over.map (intBase K T)).obj A' ⟶ A), IsGroupBaseChange (intBase K T) p →
      ∃ (β : ι → T) (V' : A'.left.Opens) (hV : V' ≤ p.left ⁻¹ᵁ V) (u : ι → Γ(A'.left, V')),
        (∀ i, β i ≠ 0) ∧ (∀ i, IsUnit (u i)) ∧ (∀ i, IsBaseConstant (u i)) ∧
        (∀ ⦃C : CommRingCat⦄ ⦃φ : of T ⟶ C⦄ ⦃t : Spec C ⟶ Spec (of (𝓞 T))⦄,
          Spec.map φ ≫ genericBase T = t → LandsIn (0 : Over.mk t ⟶ A').left V') ∧
        (∀ (i : ι) ⦃C : CommRingCat⦄ (φ : of T ⟶ C) (x : Spec C ⟶ A'.left),
          x ≫ A'.hom = Spec.map φ ≫ genericBase T → LandsIn x V' →
          PointFn.ofSection (u i) C x * φ (β i) = 1) ∧
        (∀ m' : O → Matrix ι ι (of T),
          (∀ a, m' a * Matrix.diagonal (fun i ↦ (β i)⁻¹) =
            Matrix.diagonal (fun i ↦ (β i)⁻¹) * (m a).map (ofHom (algebraMap K T))) →
          IsLieChart A' (genericBase T) V' (scaleChart hV u (pullChart p z)) m') ∧
        (∀ c : ι → T, c ∈ lieLattice A' (scaleChart hV u (pullChart p z)) ↔
          (fun i ↦ β i * c i) ∈ lieLattice A' (pullChart p z)) ∧
        ∀ (i : ι) (c : T), c • (Pi.single i 1 : ι → T) ∈
          lieLattice A' (scaleChart hV u (pullChart p z)) ↔ IsIntegral ℤ c := by
  obtain ⟨L, _, hKL, hL⟩ := ERH.exists_primitive_chart hsm hz
  let j : L →ₐ[ℚ] New.Ω := IsAlgClosed.lift
  let : Algebra L New.Ω := j.toAlgebra
  have : IsScalarTower ℚ L New.Ω := IsScalarTower.of_algebraMap_eq fun r ↦ (j.commutes r).symm
  let ι : New.Ω →ₐ[L] ℂ := IsAlgClosed.lift
  let T₀ : IntermediateField ℚ New.Ω := IntermediateField.normalClosure ℚ j.fieldRange New.Ω
  have : FiniteDimensional ℚ j.fieldRange :=
    (AlgEquiv.ofInjectiveField j).toLinearEquiv.finiteDimensional
  have : FiniteDimensional ℚ T₀ := normalClosure.is_finiteDimensional ℚ j.fieldRange New.Ω
  have : Normal ℚ T₀ := normalClosure.normal ℚ j.fieldRange New.Ω
  let f : T₀ →ₐ[ℚ] ℂ := (ι.restrictScalars ℚ).comp T₀.val
  let T : IntermediateField ℚ ℂ := f.fieldRange
  have : FiniteDimensional ℚ T := (AlgEquiv.ofInjectiveField f).toLinearEquiv.finiteDimensional
  have : NumberField T := ⟨⟩
  have hnorm : Normal ℚ T := Normal.of_algEquiv (AlgEquiv.ofInjectiveField f)
  have hLT : L ≤ T := fun x hx ↦
    ⟨⟨j ⟨x, hx⟩, IntermediateField.le_normalClosure j.fieldRange ⟨⟨x, hx⟩, rfl⟩⟩,
      by change ι (j ⟨x, hx⟩) = x; exact ι.commutes ⟨x, hx⟩⟩
  exact ⟨T, inferInstance, hnorm, hKL.trans hLT, hL T hLT⟩

end ScaleEquivariance

end ERH.MarkedScaleEquivariance
