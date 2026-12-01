import Lib.CM.Colmez.PeriodMetric
import Lib.Shimura.AbelianScheme.TangentCoordinates

/-!
# The Lie lattice of a group scheme over the integers of a number field, in a chart

Let `A` be a commutative group scheme over `Spec 𝓞 K` (`New.AddObj`), `K` a number field, and `z`
functions on an open `V` of `A` (in the application: étale coordinates at the origin of the
generic fibre, `New.IsEtaleChart`). An **integral tangent vector** is a point of `A` with values
in the dual numbers `𝓞 K[ε]` that vanishes modulo `ε` (`IsIntegralTangent`); restricted to
`K[ε]` it has coordinates `z_i(y) - z_i(0) = c_i ε` with `c ∈ ι → K` (`lieCoords`). The
`𝓞 K`-span of these coordinate vectors is the **Lie lattice of `A` in the chart `z`**
(`lieLattice`), a submodule of `ι → K`.

With the hermitian family of a system of period matrices (`New.Arakelov.HermFam.ofPeriods`),
minus the normalised Arakelov degree of this lattice is the Faltings height of `A` in the
normalisation of Yuan–Zhang, *On the averaged Colmez conjecture*, §1.1
(`faltingsHeightInChart`); the period matrices are the inverses of the derivatives at `0` of
`z ∘ exp_σ` for the complex uniformisations `exp_σ` of the fibres of `A`, and the scalars are
`κ σ ^ g = π ^ g / covol Λ_σ`.

Proved here: on a chart at the origin of the generic fibre the coordinates are additive
(`lieCoords_add`) and `𝓞 K`-linear for the rescaling of `ε` (`lieCoords_scaleTangent`), so the
Lie lattice is exactly the set of coordinate vectors of the integral tangent vectors
(`mem_lieLattice_iff`). That the lattice is finitely generated of full rank for an abelian scheme,
and that the height does not depend on the chart or on the uniformisations, are not proved
here.
-/

noncomputable section

namespace New.Arakelov

open CategoryTheory AlgebraicGeometry TrivSqZeroExt CommRingCat NumberField

/-- The ring homomorphism `𝓞 K[ε] → K[ε]` of dual numbers. -/
def dualIncl (K : Type) [Field K] [NumberField K] :
    TrivSqZeroExt (𝓞 K) (𝓞 K) →+* TrivSqZeroExt K K where
  toFun x := inl (algebraMap (𝓞 K) K x.fst) + inr (algebraMap (𝓞 K) K x.snd)
  map_one' := by ext <;> simp
  map_mul' x y := by
    ext
    · simp
    · simp only [snd_add, snd_inl, snd_inr, zero_add, snd_mul, fst_add, fst_inl, fst_inr, add_zero,
        map_add, map_mul, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
  map_zero' := by ext <;> simp
  map_add' x y := by
    ext
    · simp
    · simp only [snd_add, snd_inl, snd_inr, zero_add, map_add]

variable {K : Type} [Field K] [NumberField K] (A : Over (Spec (of (𝓞 K)))) [AddObj A]

/-- The dual numbers over `𝓞 K`, as a scheme over `Spec 𝓞 K`. -/
abbrev intDualBase (K : Type) [Field K] [NumberField K] :
    Spec (of (TrivSqZeroExt (𝓞 K) (𝓞 K))) ⟶ Spec (of (𝓞 K)) :=
  Spec.map (ofHom (inlHom (𝓞 K) (𝓞 K)))

/-- The dual numbers over `K`, as a scheme over `Spec 𝓞 K`. -/
abbrev genDualBase (K : Type) [Field K] [NumberField K] :
    Spec (of (TrivSqZeroExt K K)) ⟶ Spec (of (𝓞 K)) :=
  Spec.map (ofHom (dualIncl K)) ≫ intDualBase K

/-- An integral tangent vector of `A`: a point with values in `𝓞 K[ε]` that vanishes modulo
`ε`. -/
def IsIntegralTangent (y : Over.mk (intDualBase K) ⟶ A) : Prop :=
  IsInfinitesimal (ofHom (fstHom (𝓞 K) (𝓞 K) (𝓞 K)).toRingHom) y

/-- The restriction of a point with values in `𝓞 K[ε]` to `K[ε]`. -/
def genericTangent (y : Over.mk (intDualBase K) ⟶ A) : Over.mk (genDualBase K) ⟶ A :=
  (Over.homMk (Spec.map (ofHom (dualIncl K))) : Over.mk (genDualBase K) ⟶ Over.mk (intDualBase K)) ≫ y

variable {ι : Type} {V : A.left.Opens} (z : ι → Γ(A.left, V))

/-- The coordinates in `K` of an integral tangent vector `y` in the chart `z`:
`z_i(y) - z_i(0) = c_i ε` on the generic fibre. -/
def lieCoords (y : Over.mk (intDualBase K) ⟶ A) : ι → K :=
  fun i ↦ (tangentCoords z (genericTangent A y) i).snd

/-- The Lie lattice of `A` in the chart `z`: the `𝓞 K`-span of the coordinate vectors of the
integral tangent vectors. -/
def lieLattice : Submodule (𝓞 K) (ι → K) :=
  Submodule.span (𝓞 K) {c | ∃ y : Over.mk (intDualBase K) ⟶ A, IsIntegralTangent A y ∧
    lieCoords A z y = c}

/-- The generic point of `Spec 𝓞 K`. -/
abbrev genericBase (K : Type) [Field K] [NumberField K] : Spec (of K) ⟶ Spec (of (𝓞 K)) :=
  Spec.map (ofHom (algebraMap (𝓞 K) K))

/-- The dual numbers over `K` lie over the generic point of `Spec 𝓞 K`. -/
lemma inlHom_comp_genericBase (K : Type) [Field K] [NumberField K] :
    Spec.map (ofHom (inlHom K K)) ≫ genericBase K = genDualBase K := by
  rw [genDualBase, intDualBase, genericBase, ← Spec.map_comp, ← Spec.map_comp]
  refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x ↦ ?_))
  change inl (algebraMap (𝓞 K) K x) = dualIncl K (inl x)
  simp [dualIncl]

/-- The restriction to `K[ε]` of an integral tangent vector vanishes modulo `ε`. -/
lemma IsIntegralTangent.isInfinitesimal_genericTangent {y : Over.mk (intDualBase K) ⟶ A}
    (hy : IsIntegralTangent A y) :
    IsInfinitesimal (ofHom (fstHom K K K).toRingHom) (genericTangent A y) :=
  IsInfinitesimal.precomp hy _ rfl (ofHom (algebraMap (𝓞 K) K))
    (CommRingCat.hom_ext (RingHom.ext fun x ↦ by
      change (dualIncl K x).fst = algebraMap (𝓞 K) K x.fst
      simp [dualIncl]))

variable [Fintype ι]

/-- **Additivity of the coordinates.** If `z` is a chart at the origin of the generic fibre
(`New.IsLieChart` over the generic point), the coordinates of a sum of integral tangent vectors
are the sum of their coordinates. -/
lemma lieCoords_add {O : Type} [Ring O] [ModuleObj O A] {m : O → Matrix ι ι (of K)}
    (hz : IsLieChart A (genericBase K) V z m) {y y' : Over.mk (intDualBase K) ⟶ A}
    (hy : IsIntegralTangent A y) (hy' : IsIntegralTangent A y') :
    lieCoords A z (y + y') = lieCoords A z y + lieCoords A z y' := by
  have h := hz.tangentCoords_add (inlHom_comp_genericBase K)
    hy.isInfinitesimal_genericTangent hy'.isInfinitesimal_genericTangent
  ext i
  simp only [lieCoords, genericTangent, comp_add, Pi.add_apply] at h ⊢
  rw [h]
  simp

/-- The ring endomorphism `r + m ε ↦ r + a m ε` of the dual numbers. -/
abbrev epsScale (R : Type) [CommRing R] (a : R) : TrivSqZeroExt R R →+* TrivSqZeroExt R R :=
  (TrivSqZeroExt.map (a • (LinearMap.id : R →ₗ[R] R))).toRingHom

lemma epsScale_comp_inlHom (R : Type) [CommRing R] (a : R) :
    (epsScale R a).comp (inlHom R R) = inlHom R R :=
  RingHom.ext fun x ↦ TrivSqZeroExt.map_inl _ x

lemma fstHom_comp_epsScale (R : Type) [CommRing R] (a : R) :
    (fstHom R R R).toRingHom.comp (epsScale R a) = (fstHom R R R).toRingHom :=
  RingHom.ext fun x ↦ by simp [epsScale]

/-- The rescalings of `ε` over `𝓞 K` and over `K` are compatible. -/
lemma dualIncl_comp_epsScale (a : 𝓞 K) :
    (dualIncl K).comp (epsScale (𝓞 K) a) =
      (epsScale K (algebraMap (𝓞 K) K a)).comp (dualIncl K) :=
  RingHom.ext fun x ↦ by
    have h1 (r : 𝓞 K) : dualIncl K (inl r) = inl (algebraMap (𝓞 K) K r) := by simp [dualIncl]
    have h2 (m : 𝓞 K) : dualIncl K (inr m) = inr (algebraMap (𝓞 K) K m) := by simp [dualIncl]
    induction x using TrivSqZeroExt.ind with
    | inl_add_inr r m =>
      simp only [RingHom.comp_apply, epsScale, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_add,
        TrivSqZeroExt.map_inl, TrivSqZeroExt.map_inr, LinearMap.smul_apply, LinearMap.id_apply,
        smul_eq_mul, h1, h2, map_mul]

lemma epsScale_comp_dualIncl_comp_inlHom (a : 𝓞 K) :
    (epsScale K (algebraMap (𝓞 K) K a)).comp ((dualIncl K).comp (inlHom (𝓞 K) (𝓞 K))) =
      (dualIncl K).comp (inlHom (𝓞 K) (𝓞 K)) := by
  rw [← RingHom.comp_assoc, ← dualIncl_comp_epsScale, RingHom.comp_assoc, epsScale_comp_inlHom]

/-- The rescaling `ε ↦ a ε`, as an endomorphism of the dual numbers over `𝓞 K`. -/
def intScale (a : 𝓞 K) : Over.mk (intDualBase K) ⟶ Over.mk (intDualBase K) :=
  Over.homMk (Spec.map (ofHom (epsScale (𝓞 K) a))) (by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, epsScale_comp_inlHom])

/-- The rescaling `ε ↦ a ε`, as an endomorphism of the dual numbers over `K`. -/
def genScale (a : 𝓞 K) : Over.mk (genDualBase K) ⟶ Over.mk (genDualBase K) :=
  Over.homMk (Spec.map (ofHom (epsScale K (algebraMap (𝓞 K) K a)))) (by
    change Spec.map _ ≫ Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
    simp only [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rw [epsScale_comp_dualIncl_comp_inlHom])

/-- The rescaling `ε ↦ a ε` of a point with values in `𝓞 K[ε]`, for `a` in `𝓞 K`. -/
def scaleTangent (a : 𝓞 K) (y : Over.mk (intDualBase K) ⟶ A) : Over.mk (intDualBase K) ⟶ A :=
  intScale a ≫ y

/-- A rescaled integral tangent vector is an integral tangent vector. -/
lemma IsIntegralTangent.scaleTangent {y : Over.mk (intDualBase K) ⟶ A}
    (hy : IsIntegralTangent A y) (a : 𝓞 K) : IsIntegralTangent A (scaleTangent A a y) :=
  IsInfinitesimal.precomp hy (intScale a) rfl (𝟙 _) (by
    rw [Category.comp_id, ← CommRingCat.ofHom_comp, fstHom_comp_epsScale])

omit [AddObj A] in
/-- Restriction to `K[ε]` commutes with the rescaling of `ε`. -/
lemma genericTangent_scaleTangent (a : 𝓞 K) (y : Over.mk (intDualBase K) ⟶ A) :
    genericTangent A (scaleTangent A a y) = genScale a ≫ genericTangent A y := by
  apply Over.OverMorphism.ext
  simp only [genericTangent, scaleTangent, intScale, genScale, Over.comp_left, Over.homMk_left,
    ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, dualIncl_comp_epsScale]

/-- **Linearity of the coordinates.** On a chart at the origin of the generic fibre, the
coordinates of the rescaling `ε ↦ a ε` of an integral tangent vector are `a` times its
coordinates. -/
lemma lieCoords_scaleTangent {O : Type} [Ring O] [ModuleObj O A] {m : O → Matrix ι ι (of K)}
    (hz : IsLieChart A (genericBase K) V z m) {y : Over.mk (intDualBase K) ⟶ A}
    (hy : IsIntegralTangent A y) (a : 𝓞 K) :
    lieCoords A z (scaleTangent A a y) = a • lieCoords A z y := by
  have h := IsEtaleChart.tangentCoords_comp (z := z)
    (hz.zero_landsIn (inlHom_comp_genericBase K)) hy.isInfinitesimal_genericTangent
    (genScale a) rfl
  ext i
  rw [lieCoords, genericTangent_scaleTangent, h]
  simp [lieCoords, epsScale, Algebra.smul_def]

/-- The zero point is an integral tangent vector. -/
lemma isIntegralTangent_zero : IsIntegralTangent A (0 : Over.mk (intDualBase K) ⟶ A) := by
  unfold IsIntegralTangent IsInfinitesimal
  exact comp_zero _

/-- A sum of integral tangent vectors is an integral tangent vector. -/
lemma IsIntegralTangent.add {y y' : Over.mk (intDualBase K) ⟶ A} (hy : IsIntegralTangent A y)
    (hy' : IsIntegralTangent A y') : IsIntegralTangent A (y + y') := by
  simp only [IsIntegralTangent, IsInfinitesimal, comp_add] at hy hy' ⊢
  rw [hy, hy', add_zero]

omit [Fintype ι] in
/-- The zero tangent vector has coordinates `0`. -/
lemma lieCoords_zero : lieCoords A z (0 : Over.mk (intDualBase K) ⟶ A) = 0 := by
  ext i
  simp [lieCoords, genericTangent, tangentCoords_zero]

/-- **The Lie lattice is the set of coordinate vectors.** On a chart at the origin of the
generic fibre, a vector of `ι → K` lies in the Lie lattice if and only if it is the coordinate
vector of an integral tangent vector: these vectors are closed under addition
(`lieCoords_add`) and under multiplication by `𝓞 K` (`lieCoords_scaleTangent`). -/
theorem mem_lieLattice_iff {O : Type} [Ring O] [ModuleObj O A] {m : O → Matrix ι ι (of K)}
    (hz : IsLieChart A (genericBase K) V z m) {c : ι → K} :
    c ∈ lieLattice A z ↔
      ∃ y : Over.mk (intDualBase K) ⟶ A, IsIntegralTangent A y ∧ lieCoords A z y = c := by
  refine ⟨fun hc ↦ ?_, fun h ↦ Submodule.subset_span h⟩
  refine Submodule.span_induction
    (p := fun c _ ↦ ∃ y : Over.mk (intDualBase K) ⟶ A, IsIntegralTangent A y ∧
      lieCoords A z y = c) (fun c hc ↦ hc) ⟨0, isIntegralTangent_zero A, lieCoords_zero A z⟩
    ?_ ?_ hc
  · rintro _ _ _ _ ⟨y, hy, rfl⟩ ⟨y', hy', rfl⟩
    exact ⟨y + y', IsIntegralTangent.add (A := A) hy hy', lieCoords_add (A := A) (z := z) hz hy hy'⟩
  · rintro a _ _ ⟨y, hy, rfl⟩
    exact ⟨scaleTangent A a y, IsIntegralTangent.scaleTangent (A := A) hy a,
      lieCoords_scaleTangent (A := A) (z := z) hz hy a⟩

variable [DecidableEq ι]

/-- **The Faltings height of `A` in a chart**, for period matrices `P σ` (the inverses of the
derivatives at `0` of `z ∘ exp_σ`) and scalars `κ σ` (`κ σ ^ g = π ^ g / covol Λ_σ`): minus the
normalised Arakelov degree of the Lie lattice for the hermitian family of the periods. -/
def faltingsHeightInChart (P : (K →+* ℂ) → Matrix ι ι ℂ) (hP : ∀ σ, (P σ).det ≠ 0)
    (κ : (K →+* ℂ) → ℝ) (hκ : ∀ σ, 0 < κ σ) : ℝ :=
  -deg (HermFam.ofPeriods P hP κ hκ) (lieLattice A z)

end New.Arakelov
