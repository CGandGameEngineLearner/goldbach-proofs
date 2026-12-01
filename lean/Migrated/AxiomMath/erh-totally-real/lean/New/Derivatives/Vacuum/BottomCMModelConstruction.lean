import Lib.ClassField.Local.ArtinMap
import Lib.ClassField.Places.InertiaFieldIntegral
import Lib.ClassField.Places.InertiaFieldResidue
import Lib.Shimura.AbelianScheme.AlgebraicValuationGoodModel
import Lib.Shimura.AbelianScheme.ArithmeticIsogenyQuotient
import Lib.Shimura.AbelianScheme.CMCompletedGoodOpen
import Lib.Shimura.AbelianScheme.CMGeometricDivision
import Lib.Shimura.AbelianScheme.CMGoodArithmeticNeighbourhood
import Lib.Shimura.AbelianScheme.CMPeriodIsogeny
import Lib.Shimura.AbelianScheme.DivisionCongruence
import Lib.Shimura.AbelianScheme.DivisionFixedField
import Lib.Shimura.AbelianScheme.GlobalGoodModel
import Lib.Shimura.WeakNeron.Birational.ModelMaps
import Lib.Shimura.WeakNeron.HomExtension.OrderAction
import Lib.Shimura.WeakNeron.NeutralGroup
import Lib.Shimura.WeakNeron.ProjectiveCharts.WeakModel
import Lib.Shimura.WeakNeron.ProperModel
import Lib.Shimura.WeakNeron.ProperTorsion.AdditiveCriterion
import Lib.Shimura.WeakNeron.ProperTorsion.CocharacterQuotient
import Lib.Shimura.WeakNeron.Specialization.Torsion
import Lib.Shimura.WeakNeron.TorsionPolarization.ConstantProjectiveMatrices
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.TorsionFree
import New.Derivatives.Vacuum.AlgebraicCMPeriodMap
import New.Derivatives.Vacuum.AlgebraicThetaPowers
import New.Derivatives.Vacuum.BottomCMHeightFibre
import New.Derivatives.Vacuum.CMVarietyHeight
import New.Derivatives.Vacuum.NumberFieldCMPeriods
import New.Derivatives.Vacuum.PhysicalCMHostTensor
import New.Derivatives.Vacuum.PhysicalCMProjectiveDescent
import New.Derivatives.Vacuum.PhysicalCMSerreHeight
import New.Derivatives.Vacuum.PhysicalCMSerreTensor

/-!
# Construction of the Bottom CM Abelian Variety, Number-Field Model, and `ERH.BottomCMModelFamily`

Constructs the intrinsic bottom CM abelian variety `P.bottomCMVariety` (complex torus
`ℂ^{Φ_F} / Φ_F(𝓞 P.F)` for `P.F = k(√−δ)` and `Φ_F = P.vacuumBottomCMType`) and the geometric
bottom model family `ERH.BottomCMModelFamily P` for **every** totally real number field `k`
(`[k : ℚ] ≥ 1`, with zero `1 < [k : ℚ]` split and zero integral projective embedding assumption):

1. **§1 — Complex Bottom CM Variety (`New.Parameters.bottomCMVariety`):**
   Splits `P.bottomCMVariety` directly off `P.cmBase` via a saturated `𝓞 P.F`-linear retraction
   `𝓞 (P.E 0) →ₗ[𝓞 P.F] 𝓞 P.F`, algebraizing the period idempotent via
   `existsUnique_hom_of_periodMap` and taking `exists_idempotentKernel_linear`. Supplies its
   projective embedding `P.bottomCMBundle`, `ParallelogramLaw`, relative dimension `[k : ℚ]`, and
   `𝓞 P.F`-equivariant uniformisation `P.bottomCMUniformisation` with lattice `Φ_F(𝓞 P.F)`.
2. **§2 — Unconditional Number-Field Descent, Cofinite Good Open & Weak Néron Models:**
   * `ERH.BottomCMModel.exists_bottomCM_numberField_fibre`: descends `P.bottomCMVariety` to an
     abelian scheme `X / Spec K` over a number field `K ⊆ ℂ` with full `𝓞 P.F`-action.
   * `ERH.BottomCMModel.exists_bottomCM_integral_good_open`: produces a cofinite good open
     `W ⊆ Spec (𝓞 K)` with finite complement `S` and `∀ v ∉ S, HasCompleteGoodModelAt X v`.
   * `ERH.BottomCMModel.bottomDivision_potentially_unramified` & `exists_bottomCM_weakNeron`:
     proves potentially unramified prime-power torsion and Weak Néron models at EVERY finite place
     of `K`.
3. **§3 — Embedding-Free `ERH.BottomCMModelFamily P` Assembly:**
   * `ERH.BottomCMModelFamily.ofIntegralBottomModel`: constructs `ERH.BottomCMModelFamily P` from
     ANY integral abelian-scheme model `A / Spec (𝓞 L)` of `P.bottomCMVariety` (ZERO integral
     projective embedding assumed — height via `hasHeight_of_complexFibre_isProjEmbedding`,
     smoothness via `ModelDescent.relativeDimension_of_complex_fibre`, `cmLieType` via
     `exists_isLieChart` + `exists_lieChartDerivative`), automatically satisfying the exact Serre
     tensor height identity `faltingsHeight A_s = [P.E s : P.F] * M.height P.vacuumBottomCMType`
     and supplying integral models of EVERY stage `P.cmVariety s` over `Spec (𝓞 L)` via
     `P.exists_stageModel_of_hostModel`.
4. **§4 — Global `ERH.BottomCMModelFamily P` from Completed Good Models at the Finite Set `S`:**
   * `ERH.BottomCMModel.exists_bottomCMModelFamily_of_completed_models` &
     `ERH.BottomCMModel.exists_bottomCMModelFamily_of_exceptional_places`: glues completed local
     good models via `ModelDescent.exists_global_model_of_completed_models` directly into
     `ERH.BottomCMModelFamily P` together with integral models of every stage `P.cmVariety s` over
     ONE ring of integers `Spec (𝓞 L)`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
  AlgebraicGeometry CommRingCat NumberField New New.Arakelov New.Space New.Variety Filter
open scoped Classical Topology nonZeroDivisors

namespace ERH.BottomCMModel

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-! ## §1. Complex Bottom CM Variety (All Degrees `[k : ℚ] ≥ 1`) -/

/-- If a nonzero bottom integer takes an algebraic integer of `E` into `F`, it is already an
algebraic integer of `F`. -/
private theorem baseIntegers_saturated {F E : Type} [Field F] [Field E] [Algebra F E]
    {a : 𝓞 F} (ha : a ≠ 0) {x : 𝓞 E}
    (hx : a • x ∈ LinearMap.range (Algebra.linearMap (𝓞 F) (𝓞 E))) :
    x ∈ LinearMap.range (Algebra.linearMap (𝓞 F) (𝓞 E)) := by
  obtain ⟨y, hy⟩ := hx
  have haF : (a : F) ≠ 0 := by exact_mod_cast ha
  have eq : algebraMap F E ((y : F) / a) = (x : E) := by
    rw [map_div₀, div_eq_iff ((map_ne_zero (algebraMap F E)).mpr haF)]
    exact (congrArg (fun t : 𝓞 E ↦ (t : E)) hy).trans (mul_comm _ _)
  have hi : IsIntegral ℤ ((y : F) / a) :=
    isIntegral_algebraMap_iff.mp (by rw [eq]; exact x.isIntegral_coe)
  exact ⟨⟨_, hi⟩, Subtype.ext eq⟩

/-- The integers of `F` form an `𝓞 F`-linear direct summand of the integers of any number-field
extension `E / F`. -/
private theorem exists_baseIntegers_retraction (F E : Type) [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] :
    ∃ f : 𝓞 E →ₗ[𝓞 F] 𝓞 F, ∀ a : 𝓞 F, f (algebraMap (𝓞 F) (𝓞 E) a) = a := by
  let i := Algebra.linearMap (𝓞 F) (𝓞 E)
  let L := LinearMap.range i
  have : Module.IsTorsionFree (𝓞 F) ((𝓞 E) ⧸ L) := by
    apply Module.IsTorsionFree.of_smul_eq_zero
    intro a q h
    by_cases ha : a = 0
    · exact Or.inl ha
    obtain ⟨x, rfl⟩ := L.mkQ_surjective q
    exact Or.inr ((Submodule.Quotient.mk_eq_zero L).mpr
      (baseIntegers_saturated ha ((Submodule.Quotient.mk_eq_zero L).mp h)))
  have : Module.FinitePresentation (𝓞 F) ((𝓞 E) ⧸ L) := Module.finitePresentation_of_finite _ _
  have : Module.Projective (𝓞 F) ((𝓞 E) ⧸ L) := Module.Flat.projective_of_finitePresentation
  obtain ⟨s, hs⟩ := L.mkQ.exists_rightInverse_of_surjective L.range_mkQ
  let e := LinearMap.id - s.comp L.mkQ
  have he (x : 𝓞 E) : e x ∈ L := by
    apply (Submodule.Quotient.mk_eq_zero L).mp
    change L.mkQ (x - s (L.mkQ x)) = 0
    rw [map_sub, ← LinearMap.comp_apply, hs, LinearMap.id_apply, sub_self]
  let j := LinearEquiv.ofInjective i (RingOfIntegers.algebraMap.injective F E)
  refine ⟨j.symm.toLinearMap.comp (e.codRestrict L he), fun a ↦ j.injective ?_⟩
  change j (j.symm ⟨e (i a), he _⟩) = j a
  rw [j.apply_symm_apply]
  apply Subtype.ext
  change i a - s (L.mkQ (i a)) = i a
  rw [show L.mkQ (i a) = 0 from (Submodule.Quotient.mk_eq_zero L).mpr ⟨a, rfl⟩, map_zero, sub_zero]

/-- Bijection between a bottom CM type `S : P.BottomCMType` and the infinite places of `P.F`. -/
def bottomTypePlaces (P : Parameters k) (S : P.BottomCMType) : ↥S.1 ≃ InfinitePlace P.F :=
  Equiv.ofBijective (fun i ↦ InfinitePlace.mk i.1.toRingHom) ⟨by
    intro i j h
    rw [InfinitePlace.mk_eq_iff] at h
    rcases h with h | h
    · exact Subtype.ext (AlgHom.ext fun x ↦ RingHom.congr_fun h x)
    · exfalso
      have hconj : P.conjEmb i.1 = j.1 := AlgHom.ext fun x ↦ RingHom.congr_fun h x
      exact (S.2 i.1).1 i.2 (hconj ▸ j.2), by
    intro w
    let σ : P.F →ₐ[ℚ] ℂ := w.embedding.toRatAlgHom
    by_cases hσ : σ ∈ S.1
    · exact ⟨⟨σ, hσ⟩, InfinitePlace.mk_embedding w⟩
    · refine ⟨⟨P.conjEmb σ, (S.2 (P.conjEmb σ)).2 (by rwa [P.conjEmb_conjEmb])⟩, ?_⟩
      have hcc : ComplexEmbedding.conjugate (P.conjEmb σ).toRingHom = w.embedding :=
        RingHom.ext fun x ↦ by
          change star (star (w.embedding x)) = w.embedding x
          exact star_star _
      exact (InfinitePlace.mk_eq_iff.2 (Or.inr hcc)).trans (InfinitePlace.mk_embedding w)⟩

/-- Local `CMType P.F` instance associated to any bottom CM type `S : P.BottomCMType`. -/
@[instance_reducible]
def bottomCMTypeInstance (P : Parameters k) (S : P.BottomCMType) : CMType P.F where
  Φ w := ((bottomTypePlaces P S).symm w).1.toRingHom
  mk_Φ w := by
    have h := (bottomTypePlaces P S).apply_symm_apply w
    exact h

/-- The integer period lattice of `𝓞 P.F` inside `↥P.vacuumBottomCMType.1 → ℂ`. -/
def bottomIntegerLattice (P : Parameters k) : Submodule ℤ (↥P.vacuumBottomCMType.1 → ℂ) where
  carrier := { z | ∃ a : 𝓞 P.F, (fun i : ↥P.vacuumBottomCMType.1 ↦ i.1 (a : P.F)) = z }
  zero_mem' := ⟨0, by ext i; simp⟩
  add_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, by ext i; simp⟩
  smul_mem' := by
    rintro n _ ⟨a, rfl⟩
    exact ⟨n • a, by ext i; simp⟩

private lemma isFullRankLattice_bottomIntegerLattice (P : Parameters k) :
    IsFullRankLattice (bottomIntegerLattice P) := by
  let _ : CMType P.F := bottomCMTypeInstance P P.vacuumBottomCMType
  let e : ↥P.vacuumBottomCMType.1 ≃ InfinitePlace P.F := bottomTypePlaces P P.vacuumBottomCMType
  let Q : Variety.RealVectors P.F Unit ≃L[ℝ] (↥P.vacuumBottomCMType.1 → ℂ) :=
    ((LinearEquiv.funUnique Unit ℝ (InfinitePlace P.F → ℂ)) ≪≫ₗ
      LinearEquiv.funCongrLeft ℝ ℂ e).toContinuousLinearEquiv
  have hftc (y : Unit → P.F) :
      Variety.frameTorsionClass (1 : GL Unit (𝔸f P.F)) y = 0 ↔ ∀ i : Unit, IsIntegral ℤ (y i) := by
    rw [Variety.frameTorsionClass_apply, torsionClass_eq_zero]
    simp [Variety.frameCoords]
  have h_eq : bottomIntegerLattice P = Variety.classLattice (1 : GL Unit (𝔸f P.F)) ⊥ Q := by
    ext v
    change (∃ a : 𝓞 P.F, (fun i : ↥P.vacuumBottomCMType.1 ↦ i.1 (a : P.F)) = v) ↔ _
    rw [Variety.mem_classLattice]
    constructor
    · rintro ⟨a, rfl⟩
      refine ⟨fun _ ↦ (a : P.F), AddSubgroup.mem_bot.2 ((hftc _).2 fun _ ↦ a.isIntegral_coe), ?_⟩
      ext i
      change ((bottomTypePlaces P P.vacuumBottomCMType).symm (e i)).1 (a : P.F) = i.1 (a : P.F)
      rw [Equiv.symm_apply_apply]
    · rintro ⟨y, hy, rfl⟩
      have hint := (hftc y).1 (AddSubgroup.mem_bot.1 hy) ()
      refine ⟨⟨y (), hint⟩, ?_⟩
      ext i
      change i.1 (y ()) = ((bottomTypePlaces P P.vacuumBottomCMType).symm (e i)).1 (y ())
      rw [Equiv.symm_apply_apply]
  rw [h_eq]
  infer_instance

private theorem extend_period_map {G V W : Type} [AddCommGroup G]
    [FinComplexSpace V] [FinComplexSpace W] (L : Submodule ℤ V) [IsFullRankLattice L]
    (i : G →+ V) (hi : Function.Injective i)
    (hL : ∀ v, v ∈ L ↔ ∃ a, i a = v) (g : G →+ W) :
    ∃ T : V →ₗ[ℝ] W, ∀ a, T (i a) = g a := by
  let j : G →+ L := i.codRestrict L.toAddSubgroup fun x ↦ (hL _).2 ⟨x, rfl⟩
  let e := AddEquiv.ofBijective j ⟨fun _ _ h ↦ hi (congrArg Subtype.val h), fun v ↦ by
    obtain ⟨x, hx⟩ := (hL _).1 v.2
    exact ⟨x, Subtype.ext hx⟩⟩
  let b := Module.finBasis ℤ L
  let f := (g.comp e.symm.toAddMonoidHom).toIntLinearMap
  let T := (b.ofZLatticeBasis ℝ L).constr ℝ fun n ↦ f (b n)
  have ht : (T.restrictScalars ℤ).comp L.subtype = f := by
    apply b.ext
    intro n
    change T (b n : V) = f (b n)
    rw [← b.ofZLatticeBasis_apply ℝ L]
    exact Module.Basis.constr_basis _ _ _ _
  exact ⟨T, fun a ↦ (LinearMap.congr_fun ht (j a)).trans (congrArg g (e.symm_apply_apply a))⟩

private abbrev stagePeriod (P : Parameters k) : 𝓞 (P.E 0) →+ (InfinitePlace (P.E 0) × Unit → ℂ) :=
  realImageHom.comp
    (AddMonoidHom.pi fun _ : Unit ↦ (algebraMap (𝓞 (P.E 0)) (P.E 0)).toAddMonoidHom)

private abbrev bottomPeriod (P : Parameters k) : 𝓞 P.F →+ (↥P.vacuumBottomCMType.1 → ℂ) :=
  { toFun := fun a i ↦ i.1 (a : P.F)
    map_zero' := by ext i; simp
    map_add' := fun a b ↦ by ext i; simp }

private def vacuumPeriodInclusion (P : Parameters k) :
    (↥P.vacuumBottomCMType.1 → ℂ) →L[ℂ] (InfinitePlace (P.E 0) × Unit → ℂ) :=
  ContinuousLinearMap.pi fun q ↦ ((WeilData.scaleIdele (P.E 0) : 𝔸 (P.E 0)).1 q.1)⁻¹ •
    ContinuousLinearMap.proj (P.hostRes 0 q.1)

private lemma inclusion_bottomPeriod (P : Parameters k) (a : 𝓞 P.F) :
    vacuumPeriodInclusion P (bottomPeriod P a) =
      stagePeriod P (algebraMap (𝓞 P.F) (𝓞 (P.E 0)) a) := by
  funext q
  change ((WeilData.scaleIdele (P.E 0) : 𝔸 (P.E 0)).1 q.1)⁻¹ *
      (P.hostRes 0 q.1).1 (a : P.F) =
    realImage (fun _ : Unit ↦ (algebraMap (𝓞 P.F) (𝓞 (P.E 0)) a : P.E 0)) q
  rw [realImage_apply, div_eq_inv_mul]
  rfl

private lemma inclusion_bottom_smul (P : Parameters k) (a : 𝓞 P.F)
    (z : ↥P.vacuumBottomCMType.1 → ℂ) :
    vacuumPeriodInclusion P (fun i ↦ i.1 (a : P.F) * z i) =
      cmActionFock (P.E 0) Unit (algebraMap (𝓞 P.F) (𝓞 (P.E 0)) a)
        (vacuumPeriodInclusion P z) := by
  funext q
  exact mul_left_comm (((WeilData.scaleIdele (P.E 0) : 𝔸 (P.E 0)).1 q.1)⁻¹)
    ((P.hostRes 0 q.1).1 (a : P.F)) (z (P.hostRes 0 q.1))

private lemma period_mul (P : Parameters k) (a : 𝓞 P.F) (x : 𝓞 (P.E 0)) :
    (bottomPeriod P a ∘ fun q : InfinitePlace (P.E 0) × Unit ↦ P.hostRes 0 q.1) *
        stagePeriod P x =
      stagePeriod P (a • x) := by
  funext q
  change (Φ q.1 (algebraMap P.F (P.E 0) (a : P.F))) *
      realImage (fun _ : Unit ↦ (x : P.E 0)) q =
    realImage (fun _ : Unit ↦ ((a • x : 𝓞 (P.E 0)) : P.E 0)) q
  rw [realImage_apply, realImage_apply]
  change _ = Φ q.1 ((algebraMap P.F (P.E 0) (a : P.F)) * (x : P.E 0)) / _
  rw [map_mul]
  exact (mul_div_assoc _ _ _).symm

private theorem exists_vacuumPeriodRetraction (P : Parameters k) :
    ∃ T : (InfinitePlace (P.E 0) × Unit → ℂ) →L[ℂ] (↥P.vacuumBottomCMType.1 → ℂ),
      (∀ z, T (vacuumPeriodInclusion P z) = z) ∧
      (∀ (d : ↥P.vacuumBottomCMType.1 → ℂ) z,
        T ((d ∘ fun q : InfinitePlace (P.E 0) × Unit ↦ P.hostRes 0 q.1) * z) = d * T z) ∧
      ∀ z ∈ P.cmBaseUniformisation.lattice, T z ∈ bottomIntegerLattice P := by
  let L := P.cmBaseUniformisation.lattice
  let B := bottomIntegerLattice P
  have : IsFullRankLattice B := isFullRankLattice_bottomIntegerLattice P
  have hl : ∀ z, z ∈ L ↔ ∃ a, stagePeriod P a = z := P.cmBase_spec.2.2.2.2.1
  have hi : Function.Injective (stagePeriod P) := fun a b h ↦
    Subtype.ext (congrFun (injective_realImageHom h) ())
  obtain ⟨r, hr⟩ := exists_baseIntegers_retraction P.F (P.E 0)
  obtain ⟨T, ht⟩ := extend_period_map L (stagePeriod P) hi hl ((bottomPeriod P).comp r.toAddMonoidHom)
  change ∀ x, T (stagePeriod P x) = bottomPeriod P (r x) at ht
  have comm_int (a : 𝓞 P.F) (z : InfinitePlace (P.E 0) × Unit → ℂ) :
      T ((bottomPeriod P a ∘ fun q ↦ P.hostRes 0 q.1) * z) = bottomPeriod P a * T z := by
    have hz : z ∈ Submodule.span ℝ (L : Set (InfinitePlace (P.E 0) × Unit → ℂ)) := by
      rw [IsZLattice.span_top]; trivial
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨x, rfl⟩ := (hl z).1 hz
      rw [period_mul, ht, ht, map_smul]
      ext i
      change i.1 ((a : P.F) * (r x : P.F)) = _
      exact map_mul _ _ _
    | zero => simp
    | add x y _ _ hx hy => simp only [mul_add, map_add, hx, hy]
    | smul c x _ hx => simp only [mul_smul_comm, map_smul, hx]
  have comm (d : ↥P.vacuumBottomCMType.1 → ℂ) (z : InfinitePlace (P.E 0) × Unit → ℂ) :
      T ((d ∘ fun q ↦ P.hostRes 0 q.1) * z) = d * T z := by
    have hd : d ∈ Submodule.span ℝ (B : Set (↥P.vacuumBottomCMType.1 → ℂ)) := by
      rw [IsZLattice.span_top]; trivial
    induction hd using Submodule.span_induction with
    | mem d hd =>
      obtain ⟨a, rfl⟩ := hd
      exact comm_int a z
    | zero => change T (0 * z) = 0 * T z; simp
    | add x y _ _ hx hy =>
      change T (((x ∘ fun q ↦ P.hostRes 0 q.1) + (y ∘ fun q ↦ P.hostRes 0 q.1)) * z) = _
      rw [add_mul, map_add, hx, hy, add_mul]
    | smul c x _ hx =>
      change T ((c • (x ∘ fun q ↦ P.hostRes 0 q.1)) * z) = _
      rw [smul_mul_assoc, map_smul, hx, smul_mul_assoc]
  have hc (c : ℂ) (z : InfinitePlace (P.E 0) × Unit → ℂ) : T (c • z) = c • T z :=
    comm (fun _ ↦ c) z
  let S : (InfinitePlace (P.E 0) × Unit → ℂ) →ₗ[ℂ] (↥P.vacuumBottomCMType.1 → ℂ) :=
    { toFun := T, map_add' := T.map_add, map_smul' := hc }
  refine ⟨S.toContinuousLinearMap, ?_, comm, ?_⟩
  · intro z
    have eq : T.comp ((vacuumPeriodInclusion P).toLinearMap.restrictScalars ℝ) = LinearMap.id := by
      apply LinearMap.ext_on (IsZLattice.span_top (K := ℝ) (L := B))
      rintro _ ⟨a, rfl⟩
      change T (vacuumPeriodInclusion P (bottomPeriod P a)) = bottomPeriod P a
      rw [inclusion_bottomPeriod, ht, hr]
    exact LinearMap.congr_fun eq z
  · rintro z hz
    obtain ⟨a, rfl⟩ := (hl z).1 hz
    exact ⟨r a, (ht a).symm⟩

private theorem algebraize_period_idempotent {V I : Type} [FinComplexSpace V] [Finite I]
    {A : Over (Spec (of ℂ))} [IsAbelianScheme A] (u : Uniformisation A V)
    {N : LineBundle A.left I} (hN : N.IsProjEmbedding A.hom) (hpar : N.picClass.ParallelogramLaw)
    (p : V →L[ℂ] V) (hp : ∀ x, p (p x) = p x) (hL : ∀ x ∈ u.lattice, p x ∈ u.lattice) :
    ∃ ε : A ⟶ A, IsAdditive ε ∧ ε ≫ ε = ε ∧ ∀ z, u.expMap z ≫ ε = u.expMap (p z) := by
  obtain ⟨ε, ⟨add, he⟩, unique⟩ :=
    ERH.VacuumDescent.CubicalFibreModel.existsUnique_hom_of_periodMap u u p hL hN hpar hN hpar
  exact ⟨ε, add, unique (ε ≫ ε) ⟨inferInstance, fun z ↦ by rw [← Category.assoc, he, he, hp]⟩, he⟩

/-- **Unconditional existence of the complex bottom CM abelian variety `A_F`** (complex torus
`ℂ^{Φ_F} / Φ_F(𝓞 P.F)`) for EVERY totally real number field `k` (`[k : ℚ] ≥ 1`). -/
theorem exists_bottomCMVariety (P : Parameters k) :
    ∃ (A_F : Over (Spec (of ℂ))) (_ : IsAbelianScheme A_F) (_ : ModuleObj (𝓞 P.F) A_F)
      (κ : Type) (_ : Finite κ) (N : LineBundle A_F.left κ)
      (u : Uniformisation A_F (↥P.vacuumBottomCMType.1 → ℂ)),
      N.IsProjEmbedding A_F.hom ∧ N.picClass.ParallelogramLaw ∧
      SmoothOfRelativeDimension (Module.finrank ℚ k) A_F.hom ∧
      (∀ (d : 𝓞 P.F) (z : ↥P.vacuumBottomCMType.1 → ℂ),
        u.expMap (fun σ ↦ σ.1 (d : P.F) * z σ) = d • u.expMap z) ∧
      ∀ z, z ∈ u.lattice ↔ ∃ γ : 𝓞 P.F, (fun σ : ↥P.vacuumBottomCMType.1 ↦ σ.1 (γ : P.F)) = z := by
  let V := ↥P.vacuumBottomCMType.1 → ℂ
  let W := InfinitePlace (P.E 0) × Unit → ℂ
  let j := vacuumPeriodInclusion P
  let u := P.cmBaseUniformisation
  let L := bottomIntegerLattice P
  have : IsFullRankLattice L := isFullRankLattice_bottomIntegerLattice P
  obtain ⟨hN, hpar, -, hact, -⟩ := P.cmBase_spec
  obtain ⟨T, hTj, hTcomm, hTL⟩ := exists_vacuumPeriodRetraction P
  have hincl_mem {z : V} (hz : z ∈ L) : j z ∈ u.lattice := by
    obtain ⟨a, rfl⟩ := hz
    exact (P.cmBase_spec.2.2.2.2.1 _).2 ⟨_, (inclusion_bottomPeriod P a).symm⟩
  let p := j.comp T
  have hpp (w : W) : p (p w) = p w := congrArg j (hTj (T w))
  obtain ⟨ε, hεadd, hεε, hε⟩ := algebraize_period_idempotent u hN hpar p hpp
    (fun w hw ↦ hincl_mem (hTL w hw))
  let modF : ModuleObj (𝓞 P.F) P.cmBase :=
    { homModule := fun S' ↦ Module.compHom (S' ⟶ P.cmBase) (algebraMap (𝓞 P.F) (𝓞 (P.E 0)))
      comp_smul := fun a c x ↦ ModuleObj.comp_smul a (algebraMap (𝓞 P.F) (𝓞 (P.E 0)) c) x }
  let _ : ModuleObj (𝓞 P.F) P.cmBase := modF
  let action (a : 𝓞 P.F) := cmActionFock (P.E 0) Unit (algebraMap (𝓞 P.F) (𝓞 (P.E 0)) a)
  have act (a : 𝓞 P.F) (w : W) : u.expMap (action a w) = a • u.expMap w := hact _ _
  have pcomm (a : 𝓞 P.F) (w : W) : p (action a w) = action a (p w) := by
    let d : ↥P.vacuumBottomCMType.1 → ℂ := fun i ↦ i.1 (a : P.F)
    change j (T ((d ∘ fun q ↦ P.hostRes 0 q.1) * w)) = _
    rw [hTcomm]
    exact inclusion_bottom_smul P a (T w)
  have sep := isSeparatingFamily_atGeneric_of_surjective u.surjective
  rw [atGeneric_eq] at sep
  have : IsLinear (R := 𝓞 P.F) ε := by
    refine ⟨fun a ↦ sep.hom_ext fun w ↦ ?_⟩
    rw [← Category.assoc, ModuleObj.comp_smul, Category.comp_id, ← act, hε,
      pcomm, act, ModuleObj.comp_smul, hε]
  obtain ⟨B, hB, hO, i, ρ, hi, hlin, hρlin, hρi, hiρ⟩ :=
    exists_idempotentKernel_linear (R := 𝓞 P.F) ε hεε
  let e : V →+ ComplexPoint B := AddMonoidHom.mk' (fun z ↦ u.expMap (j z) ≫ ρ) fun x y ↦ by
    rw [map_add, map_add, add_comp]
  have he (z : V) : e z ≫ i = u.expMap (j z) := by
    change (u.expMap (j z) ≫ ρ) ≫ i = _
    rw [Category.assoc, hρi, hε]
    exact congrArg (fun v ↦ u.expMap (j v)) (hTj z)
  have hs : Function.Surjective e := by
    intro b
    obtain ⟨w, hw⟩ := u.surjective (b ≫ i)
    refine ⟨T w, ?_⟩
    change u.expMap (p w) ≫ ρ = b
    rw [← hε, hw, ← hρi]
    simp [hiρ]
  have hak (z : V) : e z = 0 ↔ z ∈ L := by
    constructor
    · intro hz
      have h := he z
      rw [hz, AddMonObj.zero_comp] at h
      exact hTj z ▸ hTL _ ((u.eq_zero_iff _).2 h.symm)
    · intro hz
      change u.expMap (j z) ≫ ρ = 0
      rw [(u.eq_zero_iff _).1 (hincl_mem hz), AddMonObj.zero_comp]
  have hol : HolomorphicAt (atGeneric e) 0 :=
    HasGermAt.comp_hom ((u.holomorphicAt (j 0)).comp (j.analyticAt 0)) ρ.left
  let M := P.cmBaseBundle.pull i.left
  have hM : M.IsProjEmbedding B.hom := by simpa using hN.comp i.left
  have hMpar : M.picClass.ParallelogramLaw := hpar.pull i
  have h_dense : IsDenseFamily fun z : V ↦ (e z).left :=
    (isSeparatingFamily_atGeneric_of_surjective (O := ℂ) hs).2
  have dim : SmoothOfRelativeDimension (Module.finrank ℂ V) B.hom := by
    refine AddObj.smoothOfRelativeDimension_of_fibres (η := fun _ : V ↦ 𝟙 (Spec (of ℂ)))
      (y := fun z ↦ e z) h_dense fun _ n hn ↦ ?_
    have h_eq : B.hom = inv (pullback.fst B.hom (𝟙 _)) ≫ pullback.snd B.hom (𝟙 _) := by
      rw [IsIso.eq_inv_comp, pullback.condition, Category.comp_id]
    have hn' : SmoothOfRelativeDimension n B.hom :=
      (smoothOfRelativeDimension_isStableUnderBaseChange n).1
        (IsPullback.of_horiz_isIso (fst := inv (pullback.fst B.hom (𝟙 _))) (g := 𝟙 _)
          ⟨(Category.comp_id B.hom).symm ▸ h_eq.symm⟩) hn
    obtain ⟨v⟩ := hM.nonempty_uniformisation hn'
    obtain ⟨S, -⟩ := v.exists_linearEquiv_of_exponential e hol hs L hak
    simpa using S.toLinearEquiv.finrank_eq.symm
  obtain ⟨v⟩ := hM.nonempty_uniformisation dim
  obtain ⟨v', hv', hlat⟩ := v.exists_with_exponential e hol hs L hak
  refine ⟨B, hB, hO, _, inferInstance, M, v', hM, hMpar, ?_, ?_, ?_⟩
  · simpa [V, P.card_bottomCMType_val] using dim
  · intro a z
    rw [hv']
    change u.expMap (j (fun σ ↦ σ.1 (a : P.F) * z σ)) ≫ ρ = a • u.expMap (j z) ≫ ρ
    rw [inclusion_bottom_smul, hact]
    exact IsLinear.smul_comp a _
  · intro z
    rw [hlat]
    rfl

/-- The canonical complex bottom CM abelian variety `ℂ^{Φ_F} / Φ_F(𝓞 P.F)` for `P : Parameters k`. -/
def bottomCMVariety (P : Parameters k) : Over (Spec (of ℂ)) :=
  (exists_bottomCMVariety P).choose

instance (P : Parameters k) : IsAbelianScheme (bottomCMVariety P) :=
  (exists_bottomCMVariety P).choose_spec.choose

instance (P : Parameters k) : ModuleObj (𝓞 P.F) (bottomCMVariety P) :=
  (exists_bottomCMVariety P).choose_spec.choose_spec.choose

/-- Index set of the projective embedding of `bottomCMVariety P`. -/
def bottomCMIndex (P : Parameters k) : Type :=
  (exists_bottomCMVariety P).choose_spec.choose_spec.choose_spec.choose

instance (P : Parameters k) : Finite (bottomCMIndex P) :=
  (exists_bottomCMVariety P).choose_spec.choose_spec.choose_spec.choose_spec.choose

/-- Projective linear system on `bottomCMVariety P`. -/
def bottomCMBundle (P : Parameters k) :
    LineBundle (bottomCMVariety P).left (bottomCMIndex P) :=
  (exists_bottomCMVariety P).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose

/-- Complex uniformisation of `bottomCMVariety P` by `↥P.vacuumBottomCMType.1 → ℂ`. -/
def bottomCMUniformisation (P : Parameters k) :
    Uniformisation (bottomCMVariety P) (↥P.vacuumBottomCMType.1 → ℂ) :=
  (exists_bottomCMVariety P).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose

/-- Complete complex specification of `bottomCMVariety P`. -/
theorem bottomCMVariety_spec (P : Parameters k) :
    (bottomCMBundle P).IsProjEmbedding (bottomCMVariety P).hom ∧
    (bottomCMBundle P).picClass.ParallelogramLaw ∧
    SmoothOfRelativeDimension (Module.finrank ℚ k) (bottomCMVariety P).hom ∧
    (∀ (d : 𝓞 P.F) (z : ↥P.vacuumBottomCMType.1 → ℂ),
      (bottomCMUniformisation P).expMap (fun σ ↦ σ.1 (d : P.F) * z σ) =
        d • (bottomCMUniformisation P).expMap z) ∧
    ∀ z, z ∈ (bottomCMUniformisation P).lattice ↔
      ∃ γ : 𝓞 P.F, (fun σ : ↥P.vacuumBottomCMType.1 ↦ σ.1 (γ : P.F)) = z :=
  (exists_bottomCMVariety P).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec

/-! ## §2. Unconditional Number-Field Descent, Cofinite Good Open & Weak Néron Models -/

/-- **Unconditional number-field descent of `bottomCMVariety P`:** produces an abelian scheme
`X / Spec K` over a number field `K ⊆ ℂ` with full `𝓞 P.F`-action, relative dimension `[k : ℚ]`,
and an `𝓞 P.F`-linear Cartesian comparison `p : bottomCMVariety P ⟶ X`. -/
theorem exists_bottomCM_numberField_fibre (P : Parameters k) :
    ∃ (K : IntermediateField ℚ ℂ) (_ : NumberField K) (X : Over (Spec (of K)))
      (_ : IsAbelianScheme X) (_ : ModuleObj (𝓞 P.F) X)
      (p : (Over.map (specMap K.val.toRingHom)).obj (bottomCMVariety P) ⟶ X),
      IsGroupBaseChange (R := 𝓞 P.F) _ p ∧
      SmoothOfRelativeDimension (Module.finrank ℚ k) X.hom := by
  let _ : CMType P.F := bottomCMTypeInstance P P.vacuumBottomCMType
  let idx : ↥P.vacuumBottomCMType.1 ≃ InfinitePlace P.F × Unit :=
    (bottomTypePlaces P P.vacuumBottomCMType).trans (Equiv.prodPUnit _).symm
  let T : (InfinitePlace P.F × Unit → ℂ) ≃L[ℂ] (↥P.vacuumBottomCMType.1 → ℂ) :=
    (LinearEquiv.funCongrLeft ℂ ℂ idx).toContinuousLinearEquiv
  have hc : Fintype.card (InfinitePlace P.F) = Module.finrank ℚ k := by
    rw [← Fintype.card_congr (bottomTypePlaces P P.vacuumBottomCMType), Fintype.card_coe,
      P.card_bottomCMType_val]
  obtain ⟨emb, par, hd, hsmul, -⟩ := bottomCMVariety_spec P
  let u : Uniformisation (bottomCMVariety P) (InfinitePlace P.F × Unit → ℂ) :=
    (bottomCMUniformisation P).ofLinearEquiv T
  have hu (a : 𝓞 P.F) (z : InfinitePlace P.F × Unit → ℂ) :
      u.expMap (fun j ↦ Φ j.1 (a : P.F) * z j) = a • u.expMap z := by
    change (bottomCMUniformisation P).expMap (T _) = a • (bottomCMUniformisation P).expMap (T z)
    rw [← hsmul]
    apply congrArg (bottomCMUniformisation P).expMap
    funext i
    change ((bottomTypePlaces P P.vacuumBottomCMType).symm
      (bottomTypePlaces P P.vacuumBottomCMType i)).1 (a : P.F) * z (idx i) =
      i.1 (a : P.F) * z (idx i)
    rw [Equiv.symm_apply_apply]
  obtain ⟨K, _, B, _, _, N, hN, hpar, dim, _, v, hv, _⟩ :=
    ERH.CMReduction.exists_numberField_ideal_uniformisation (bottomCMVariety P) (bottomCMBundle P)
      emb par (hc.symm ▸ hd) u hu
  have degree : Module.finrank ℚ P.F = 2 * Fintype.card (InfinitePlace P.F × Unit) := by
    rw [← InfinitePlace.card_add_two_mul_card_eq_rank, IsTotallyComplex.nrRealPlaces_eq_zero, zero_add]
    simp [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces]
  obtain ⟨f, g, c, d, m, hm, prod, forward, backward, gf, fg, _, _⟩ :=
    ERH.CMReduction.exists_complexPoint_isogenies (fun j : InfinitePlace P.F × Unit ↦ Φ j.1)
      degree v u hv hu
  have hB := Variety.isGroupBaseChange_counit (O := 𝓞 P.F) (A := B) (specMap K.val.toRingHom)
  obtain ⟨q, r, _, _, _, _, _, _, qr, rq, _, _⟩ :=
    ERH.VacuumDescent.CubicalFibreModel.algebraic_isogenies_of_diagonal_lifts v u
      (hN.of_isPullback hB.isPullback) (ModelDescent.parallelogram_base_change hB hpar)
      emb par f g c d m hm prod forward backward gf fg
  obtain ⟨F, _, _, A, _, _, e, _⟩ := ModelDescent.exists_numberField_of_isogeny
    (RingOfIntegers.basis P.F) B dim (bottomCMVariety P) q r hm qr rq
  have h := ModelDescent.change_source_by_iso
    (Variety.isGroupBaseChange_counit (O := 𝓞 P.F) (A := A) (specMap F.val.toRingHom)) e
  have : IsSchemeTheoreticallyDominant (specMap F.val.toRingHom) :=
    ModelDescent.isSchemeTheoreticallyDominant_specMap _ F.val.injective
  exact ⟨F, inferInstance, A, inferInstance, inferInstance, _, h,
    ModelDescent.relativeDimension_of_complex_fibre A h.isPullback hd⟩

/-- **Unconditional cofinite good integral open of `bottomCMVariety P`:** produces `X / Spec K`
together with a finite exceptional set `S : Finset (FinPlace K)` outside which every finite place
admits a completed good model `ModelDescent.HasCompleteGoodModelAt X v`. -/
theorem exists_bottomCM_integral_good_open (P : Parameters k) :
    ∃ (K : IntermediateField ℚ ℂ) (_ : NumberField K) (X : Over (Spec (of K)))
      (_ : IsAbelianScheme X) (_ : ModuleObj (𝓞 P.F) X)
      (p : (Over.map (specMap K.val.toRingHom)).obj (bottomCMVariety P) ⟶ X)
      (S : Finset (FinPlace K)),
      IsGroupBaseChange (R := 𝓞 P.F) _ p ∧
      SmoothOfRelativeDimension (Module.finrank ℚ k) X.hom ∧
      ∀ v ∉ S, ModelDescent.HasCompleteGoodModelAt X v := by
  obtain ⟨K, _, X, _, _, p, hp, dim⟩ := exists_bottomCM_numberField_fibre P
  obtain ⟨_, W, _, ne, A, _, _, u, hu⟩ := ModelDescent.exists_good_principal_open X
  have hfin := (DedekindSpec.finite_compl_and_closed_of_isOpen_nonempty W ne).1
  let ι (v : FinPlace K) : PrimeSpectrum (𝓞 K) := ⟨v.asIdeal, v.isPrime⟩
  have hinj : Function.Injective ι := fun _ _ e ↦
    IsDedekindDomain.HeightOneSpectrum.ext (congrArg PrimeSpectrum.asIdeal e)
  let S := (hfin.preimage (f := ι) hinj.injOn).toFinset
  refine ⟨K, inferInstance, X, inferInstance, inferInstance, p, S, hp, dim, fun v hv ↦ ?_⟩
  apply ModelDescent.hasCompleteGoodModelAt_of_mem_open X A hu
  by_contra hnot
  exact hv ((hfin.preimage (f := ι) hinj.injOn).mem_toFinset.mpr hnot)

/-- Every `𝓞 P.F`-linear endomorphism of the `m`-division points of `bottomCMVariety P` is
multiplication by a scalar in `𝓞 P.F`. -/
private theorem bottomDivision_scalar (P : Parameters k) (m : ℕ) (hm : 0 < m)
    (f : Module.End (𝓞 P.F)
      (Submodule.torsionBy (𝓞 P.F) (ComplexPoint (bottomCMVariety P)) (m : 𝓞 P.F))) :
    ∃ c : 𝓞 P.F, ∀ x, f x = c • x := by
  let u := bottomCMUniformisation P
  obtain ⟨-, -, -, hsmul, hlat⟩ := bottomCMVariety_spec P
  have hnz : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  let x₀ : Submodule.torsionBy (𝓞 P.F) (ComplexPoint (bottomCMVariety P)) (m : 𝓞 P.F) :=
    ⟨u.expMap (fun _ ↦ (m : ℂ)⁻¹), by
      change (m : 𝓞 P.F) • u.expMap (fun _ ↦ (m : ℂ)⁻¹) = 0
      rw [Nat.cast_smul_eq_nsmul, ← map_nsmul, ← u.eq_zero_iff, hlat]
      refine ⟨1, ?_⟩
      ext σ
      simp only [map_one, Pi.smul_apply, ← Nat.cast_smul_eq_nsmul ℂ,
        smul_eq_mul, mul_inv_cancel₀ hnz]⟩
  have hgen (x : Submodule.torsionBy (𝓞 P.F) (ComplexPoint (bottomCMVariety P)) (m : 𝓞 P.F)) :
      ∃ a : 𝓞 P.F, x = a • x₀ := by
    obtain ⟨z, hz⟩ := u.surjective x.1
    have h0 : u.expMap (m • z) = 0 := by
      rw [map_nsmul, hz, ← Nat.cast_smul_eq_nsmul (𝓞 P.F)]
      exact x.2
    obtain ⟨a, ha⟩ := (hlat _).1 ((u.eq_zero_iff _).2 h0)
    refine ⟨a, Subtype.ext ?_⟩
    change x.1 = a • u.expMap (fun _ ↦ (m : ℂ)⁻¹)
    rw [← hsmul, ← hz]
    congr 1
    ext σ
    have hσ := congrFun ha σ
    change σ.1 (a : P.F) = m • z σ at hσ
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_eq_mul] at hσ
    change z σ = σ.1 (a : P.F) * (m : ℂ)⁻¹
    rw [hσ, mul_comm (m : ℂ), mul_assoc, mul_inv_cancel₀ hnz, mul_one]
  obtain ⟨c, hc⟩ := hgen (f x₀)
  refine ⟨c, fun x ↦ ?_⟩
  obtain ⟨a, rfl⟩ := hgen x
  rw [map_smul, hc, smul_comm]

/-- For any number-field model `X / K` of `bottomCMVariety P`, the Galois action on geometric
`m`-division points is scalar in `𝓞 P.F` with open kernel. -/
theorem bottomDivision_galois (P : Parameters k) {K : IntermediateField ℚ ℂ} [NumberField K]
    {X : Over (Spec (of K))} [IsAbelianScheme X] [ModuleObj (𝓞 P.F) X]
    {p : (Over.map (specMap K.val.toRingHom)).obj (bottomCMVariety P) ⟶ X}
    (hp : IsGroupBaseChange (R := 𝓞 P.F) _ p)
    (dim : SmoothOfRelativeDimension (Module.finrank ℚ k) X.hom)
    (L : Type) [Field L] [Algebra K L] [IsAlgClosure K L] (m : ℕ) (hm : 0 < m) :
    (∀ σ : Gal(L/K), ∃ c : 𝓞 P.F, ∀ x, divisionGalois X m σ x = c • x) ∧
    (∀ᶠ σ : Gal(L/K) in 𝓝 1, divisionGalois (O := 𝓞 P.F) X m σ = 1) := by
  let O := 𝓞 P.F
  let σK := K.val.toRingHom
  let i : Over.mk (specMap σK) ≅ (Over.map (specMap σK)).obj (𝟙_ (Over (Spec (of ℂ)))) :=
    Over.isoMk (Iso.refl _) (by simp)
  let b : ((Over.map (specMap σK)).obj (𝟙_ (Over (Spec (of ℂ)))) ⟶ X) ≃ₗ[O]
      (Over.mk (specMap σK) ⟶ X) :=
    { toFun := fun t ↦ i.hom ≫ t, invFun := fun t ↦ i.inv ≫ t,
      left_inv := fun _ ↦ by simp, right_inv := fun _ ↦ by simp,
      map_add' := fun _ _ ↦ comp_add .., map_smul' := fun _ _ ↦ ModuleObj.comp_smul .. }
  let ptEquiv : ComplexPoint (bottomCMVariety P) ≃ₗ[O] (Over.mk (specMap (algebraMap K ℂ)) ⟶ X) :=
    hp.pointEquiv.trans b
  let E : Submodule.torsionBy O (ComplexPoint (bottomCMVariety P)) (m : O) ≃ₗ[O]
      divisionPoints X ℂ m :=
    { toFun := fun x ↦ ⟨ptEquiv x.1, by
        change (m : O) • ptEquiv x.1 = 0
        rw [← map_smul, show (m : O) • x.1 = 0 from x.2, map_zero]⟩
      invFun := fun x ↦ ⟨ptEquiv.symm x.1, by
        change (m : O) • ptEquiv.symm x.1 = 0
        rw [← map_smul, show (m : O) • x.1 = 0 from x.2, map_zero]⟩
      left_inv := fun _ ↦ Subtype.ext (ptEquiv.symm_apply_apply _)
      right_inv := fun _ ↦ Subtype.ext (ptEquiv.apply_symm_apply _)
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
  obtain ⟨j, bij, cont⟩ := division_embedding_and_open_kernel (L := L) (O := O) X dim m hm
  let e := (LinearEquiv.ofBijective _ bij).trans E.symm
  refine ⟨fun g ↦ ?_, cont⟩
  obtain ⟨c, hc⟩ := bottomDivision_scalar P m hm (e.conj (divisionGalois X m g))
  exact ⟨c, fun x ↦ e.injective (by
    have eqn : e ((divisionGalois X m g) (e.symm (e x))) = c • e x := hc (e x)
    rwa [e.symm_apply_apply, ← map_smul] at eqn)⟩

private theorem bounded_cyclic_tower {Γ : Type} [Group Γ] {M : ℕ → Type} [∀ n, Monoid (M n)]
    (ρ : ∀ n, Γ →* M n) (res : ∀ n b, n ≤ b → ∀ g h, ρ b g = ρ b h → ρ n g = ρ n h)
    (H : Subgroup Γ) (γ : Γ) {d : ℕ}
    (cyclic : ∀ n g, g ∈ H → ∃ i < d, ρ n g = ρ n (γ ^ i)) :
    ∃ N, ∀ g ∈ H, ρ N g = 1 → ∀ n, ρ n g = 1 := by
  have test (r : Fin d) : ∃ N, ρ N (γ ^ r.val) = 1 → ∀ n, ρ n (γ ^ r.val) = 1 := by
    by_cases h : ∀ n, ρ n (γ ^ r.val) = 1
    · exact ⟨0, fun _ ↦ h⟩
    · obtain ⟨n, hn⟩ := not_forall.mp h
      exact ⟨n, fun h ↦ (hn h).elim⟩
  choose b control using test
  let N := ∑ r, b r
  refine ⟨N, fun g hg hN n ↦ ?_⟩
  obtain ⟨i, hi, eqn⟩ := cyclic (max N n) g hg
  let r : Fin d := ⟨i, hi⟩
  have low := res N _ (le_max_left N n) _ _ eqn
  have eb : ρ (b r) (γ ^ r.val) = ρ (b r) 1 := by
    apply res _ N (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r))
    exact low.symm.trans (hN.trans (map_one _).symm)
  exact (res n _ (le_max_right N n) _ _ eqn).trans (control r (eb.trans (map_one _)) n)

private theorem eventually_restrictScalars {K L : Type} [Field K] [Field L] [Algebra K L]
    (T : IntermediateField K L) [FiniteDimensional K T] {p : Gal(L/K) → Prop}
    (hp : ∀ᶠ g in 𝓝 1, p g) : ∀ᶠ h : Gal(L/T) in 𝓝 1, p (h.restrictScalars K) := by
  obtain ⟨D, fin, fixed⟩ := (krullTopology_mem_nhds_one_iff K L _).mp hp
  let U := T ⊔ D
  let V := IntermediateField.extendScalars (show T ≤ U from le_sup_left)
  have : FiniteDimensional K U := IntermediateField.finiteDimensional_sup _ _
  have : FiniteDimensional K V := inferInstanceAs (FiniteDimensional K U)
  have : FiniteDimensional T V := Module.Finite.right K T V
  filter_upwards [V.fixingSubgroup_isOpen.mem_nhds V.fixingSubgroup.one_mem] with g hg
  apply fixed
  exact (D.mem_fixingSubgroup_iff _).mpr fun x hx ↦ (V.mem_fixingSubgroup_iff g).mp hg x
    (show x ∈ U from (show D ≤ U from le_sup_right) hx)

/-- **Unconditional potential unramifiedness of prime-power division points on the bottom CM
number-field model `X / K`:** at every finite place `v` of `K` and every auxiliary `ℓ > 0`
invertible at `v`, a single finite extension kills inertia on all `ℓ^(n+1)`-torsion at once. -/
theorem bottomDivision_potentially_unramified (P : Parameters k)
    {K : IntermediateField ℚ ℂ} [NumberField K]
    {X : Over (Spec (of K))} [IsAbelianScheme X] [ModuleObj (𝓞 P.F) X]
    {p : (Over.map (specMap K.val.toRingHom)).obj (bottomCMVariety P) ⟶ X}
    (hp : IsGroupBaseChange (R := 𝓞 P.F) _ p)
    (dim : SmoothOfRelativeDimension (Module.finrank ℚ k) X.hom)
    [Algebra K New.Ω] [IsAlgClosure K New.Ω] {v : FinPlace K} {A : ClosurePlace}
    (hA : IsPlaceOver A v) (ℓ : ℕ) (hℓ : 0 < ℓ) (unit : A.valuation (ℓ : New.Ω) = 1) :
    ∃ T : IntermediateField K New.Ω, FiniteDimensional K T ∧
      ∀ g : Gal(New.Ω/T), g ∈ inertiaGroup Gal(New.Ω/T) A →
        ∀ n, divisionGalois (O := 𝓞 P.F) X (ℓ ^ (n + 1)) (g.restrictScalars K) = 1 := by
  let O := 𝓞 P.F
  let f (m : ℕ) := divisionGalois (O := O) X m (L := New.Ω)
  have cont (m : ℕ) (hm : 0 < m) : ∀ᶠ g in 𝓝 1, f m g = 1 :=
    (bottomDivision_galois P hp dim New.Ω m hm).2
  obtain ⟨T, fin, first⟩ := (krullTopology_mem_nhds_one_iff K New.Ω _).mp (cont ℓ hℓ)
  have : NumberField T := NumberField.of_module_finite K T
  have : IsGalois K New.Ω := {}
  obtain ⟨w, hw⟩ := exists_isPlaceOver_of_val_ne_one T (x := (v.q : New.Ω))
    (Nat.cast_ne_zero.mpr v.one_lt_q.ne_zero) hA.valuation_q_lt_one.ne
  let inc : Gal(New.Ω/T) →* Gal(New.Ω/K) := AlgEquiv.restrictScalarsHom K
  let ρ (n : ℕ) := (f (ℓ ^ (n + 1))).comp inc
  have cyclic (n : ℕ) (g : Gal(New.Ω/T)) (hg : g ∈ inertiaGroup Gal(New.Ω/T) A) :
      ∃ i < w.q - 1, ρ n g = ρ n (hw.tameGenerator.val ^ i) := by
    have comm (g h : Gal(New.Ω/T)) : Commute (ρ n g) (ρ n h) := by
      have scalar := (bottomDivision_galois P hp dim New.Ω _ (pow_pos hℓ (n + 1))).1
      obtain ⟨a, ha⟩ := scalar (inc g)
      obtain ⟨b, hb⟩ := scalar (inc h)
      apply LinearMap.ext
      intro x
      change f _ (inc g) (f _ (inc h) x) = f _ (inc h) (f _ (inc g) x)
      change ∀ x, f _ (inc g) x = a • x at ha
      change ∀ x, f _ (inc h) x = b • x at hb
      simp only [ha, hb, smul_comm a b]
    have near : ∀ᶠ g : Gal(New.Ω/T) in 𝓝 1, g ∈ inertiaGroup Gal(New.Ω/T) A → ρ n g = 1 :=
      (eventually_restrictScalars T (cont _ (pow_pos hℓ _))).mono fun _ h _ ↦ h
    have expn (g : Gal(New.Ω/T)) : ρ n g ^ (ℓ ^ n) = 1 :=
      divisionGalois_pow_eq_one X (first (T.fixingSubgroupEquiv.symm g).2) n
    have tame := hw.tame_inertia (ρ n) near
      (show A.valuation ((ℓ ^ n : ℕ) : New.Ω) = 1 by rw [Nat.cast_pow, map_pow, unit, one_pow])
      (fun g _ ↦ expn g)
    obtain ⟨i, hi⟩ := (tame ⟨g, hg⟩).1
    let γ := hw.tameGenerator.val
    obtain ⟨φ, hφ⟩ := hw.exists_isFrob Gal(New.Ω/T)
    have frob := (tame hw.tameGenerator).2 w.q φ hφ
    have eqp : ρ n γ = ρ n γ ^ w.q := by
      calc
        ρ n γ = ρ n γ * (ρ n φ * ρ n φ⁻¹) := by rw [← map_mul, mul_inv_cancel, map_one, mul_one]
        _ = ρ n (φ * γ * φ⁻¹) := by rw [map_mul, map_mul, (comm φ γ).eq, mul_assoc]
        _ = _ := frob
    have prev : ρ n γ ^ (w.q - 1) = 1 := by
      have hq : w.q - 1 + 1 = w.q := Nat.sub_add_cancel w.one_lt_q.le
      have E := congrArg (fun x ↦ x * ρ n γ⁻¹) eqp.symm
      have step : ρ n γ ^ w.q = ρ n γ ^ (w.q - 1) * ρ n γ :=
        (congrArg (fun b : ℕ ↦ ρ n γ ^ b) hq.symm).trans (pow_succ _ _)
      simpa only [step, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one] using E
    exact ⟨i % (w.q - 1), Nat.mod_lt _ (by have := w.one_lt_q; omega),
      hi.trans ((pow_eq_pow_mod i prev).trans (map_pow _ _ _).symm)⟩
  obtain ⟨N, all⟩ := bounded_cyclic_tower ρ (fun n b nb g h eqn ↦
    divisionGalois_eq_of_dvd X (pow_dvd_pow ℓ (Nat.succ_le_succ nb)) eqn)
    _ _ cyclic
  obtain ⟨D, fdD, fixed⟩ := (krullTopology_mem_nhds_one_iff K New.Ω _).mp
    (cont (ℓ ^ (N + 1)) (pow_pos hℓ _))
  let U := T ⊔ D
  refine ⟨U, IntermediateField.finiteDimensional_sup _ _, fun g hg ↦ ?_⟩
  let j := (IntermediateField.inclusion (show T ≤ U from le_sup_left)).toRingHom
  let h : Gal(New.Ω/T) := { g.toRingEquiv with commutes' := fun x ↦ g.commutes (j x) }
  apply all h hg
  exact fixed ((D.mem_fixingSubgroup_iff _).mpr fun x hx ↦
    g.commutes ⟨x, (show D ≤ U from le_sup_right) hx⟩)

/-! ## §3. Embedding-Free `ERH.BottomCMModelFamily P` Assembly -/

/-- **Embedding-free Lie-type certificate:** differentiates the vacuum uniformisation `u` of any
integral abelian scheme `A / Spec (𝓞 K)` of relative dimension `[k : ℚ]` (ZERO integral projective
embedding required!). -/
theorem vacuumLieType_of_dimension (P : Parameters k)
    {K : Type} [Field K] [NumberField K] (η : K →+* ℂ)
    {A : Over (Spec (of (𝓞 K)))} [IsAbelianScheme A] [ModuleObj (𝓞 P.F) A]
    {X : Over (Spec (of ℂ))} [AddObj X] [ModuleObj (𝓞 P.F) X]
    {p : (Over.map (complexBase η)).obj X ⟶ A}
    (hp : IsGroupBaseChange (R := 𝓞 P.F) (complexBase η) p)
    (u : Uniformisation X (↥P.vacuumBottomCMType.1 → ℂ))
    (hu : ∀ (a : 𝓞 P.F) w, u.expMap (fun i ↦ i.1 (a : P.F) * w i) = a • u.expMap w)
    (hd : SmoothOfRelativeDimension (Module.finrank ℚ k) A.hom) :
    ∃ (V : A.left.Opens) (z : Fin (Module.finrank ℚ k) → Γ(A.left, V))
      (m : 𝓞 P.F → Matrix (Fin (Module.finrank ℚ k)) (Fin (Module.finrank ℚ k)) (of K)),
      IsLieChart A (genericBase K) V z m ∧ ∀ a : 𝓞 P.F, ((m a).map η).charpoly =
        ∏ i : ↥P.vacuumBottomCMType.1, (Polynomial.X - Polynomial.C (i.1 (a : P.F))) := by
  obtain ⟨V, z, m, hm⟩ := exists_isLieChart (O := 𝓞 P.F) hd (genericBase K)
  refine ⟨V, z, m, hm (φ := 𝟙 (of K)) (by simp), ?_⟩
  let T (a : 𝓞 P.F) := Matrix.diagonal fun i : ↥P.vacuumBottomCMType.1 ↦ i.1 (a : P.F)
  let F (a : 𝓞 P.F) := (T a).toLin'.toContinuousLinearMap
  have he (a : 𝓞 P.F) (w) : u.expMap (F a w) = a • u.expMap w := by
    refine Eq.trans (congrArg u.expMap (funext fun i ↦ ?_)) (hu a w)
    exact Matrix.mulVec_diagonal _ _ i
  obtain ⟨D, _, hD⟩ := u.exists_lieChartDerivative he (hm (specMap_comp_genericBase η)) hp
    (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, P.card_bottomCMType_val])
  intro a
  have hconj : D.conj (T a).toLin' = ((m a).map η).toLin' := by
    apply LinearMap.ext
    intro v
    obtain ⟨w, rfl⟩ := D.surjective v
    simpa [LinearEquiv.conj_apply, F, Matrix.toLin'_apply] using hD a w
  rw [← Matrix.charpoly_toLin', ← hconj, D.charpoly_conj, Matrix.charpoly_toLin',
    Matrix.charpoly_diagonal]

/-- **Embedding-free constructor of `ERH.BottomCMModelFamily P` from ONE integral model of
`bottomCMVariety P`:** requires ZERO projective embedding of the integral model `A / Spec (𝓞 K)`.
Its height equals `faltingsHeight A = complexFaltingsHeight (bottomCMVariety P)` at every bottom
CM type, and automatically satisfies the exact Serre tensor height identity on every stage
`P.cmVariety s`. -/
def ofIntegralBottomModel (P : Parameters k) {K : Type} [Field K] [NumberField K] (η : K →+* ℂ)
    (A : Over (Spec (of (𝓞 K)))) [IsAbelianScheme A] [ModuleObj (𝓞 P.F) A]
    {p : (Over.map (complexBase η)).obj (bottomCMVariety P) ⟶ A}
    (hp : IsGroupBaseChange (R := 𝓞 P.F) (complexBase η) p) :
    ERH.BottomCMModelFamily P := by
  have hi : Function.Injective (η.comp (algebraMap (𝓞 K) K)) := fun _ _ h ↦
    Subtype.ext (η.injective h)
  have : IsSchemeTheoreticallyDominant (complexBase η) :=
    ModelDescent.isSchemeTheoreticallyDominant_specMap _ hi
  obtain ⟨emb, -, hdℂ, hsmul, -⟩ := bottomCMVariety_spec P
  have hd : SmoothOfRelativeDimension (Module.finrank ℚ k) A.hom :=
    ModelDescent.relativeDimension_of_complex_fibre A hp.isPullback hdℂ
  have hh : HasHeight A :=
    hasHeight_of_complexFibre_isProjEmbedding η hp.toInt emb hd
  exact ERH.BottomCMModelFamily.ofVacuumModel_of_hasHeight P η hd hh.height
    (vacuumLieType_of_dimension P η hp (bottomCMUniformisation P) hsmul hd)

@[simp]
theorem ofIntegralBottomModel_height (P : Parameters k) {K : Type} [Field K] [NumberField K]
    (η : K →+* ℂ) (A : Over (Spec (of (𝓞 K)))) [IsAbelianScheme A] [ModuleObj (𝓞 P.F) A]
    {p : (Over.map (complexBase η)).obj (bottomCMVariety P) ⟶ A}
    (hp : IsGroupBaseChange (R := 𝓞 P.F) (complexBase η) p) (Φ : P.BottomCMType) :
    (ofIntegralBottomModel P η A hp).height Φ = faltingsHeight A :=
  rfl

@[simp]
theorem ofIntegralBottomModel_embK_vacuum (P : Parameters k) {K : Type} [Field K] [NumberField K]
    (η : K →+* ℂ) (A : Over (Spec (of (𝓞 K)))) [IsAbelianScheme A] [ModuleObj (𝓞 P.F) A]
    {p : (Over.map (complexBase η)).obj (bottomCMVariety P) ⟶ A}
    (hp : IsGroupBaseChange (R := 𝓞 P.F) (complexBase η) p) :
    (ofIntegralBottomModel P η A hp).embK P.vacuumBottomCMType = η := by
  change (ERH.BottomCMModelFamily.orbitRepresentative P P.vacuumBottomCMType).toRingHom.comp η = η
  rw [ERH.BottomCMModelFamily.orbitRepresentative_vacuum]
  rfl

/-- **Automatic Serre-tensor height identity for `ofIntegralBottomModel`:** for EVERY stage `s`
and EVERY integral abelian-scheme model `A_s / Spec (𝓞 L_s)` of `P.cmVariety s` with a height,
`faltingsHeight A_s = [P.E s : P.F] * (ofIntegralBottomModel P η A hp).height P.vacuumBottomCMType`. -/
theorem faltingsHeight_stage_eq_finrank_mul_ofIntegralBottomModel (P : Parameters k) (s : ℕ)
    {K : Type} [Field K] [NumberField K] (η : K →+* ℂ)
    (A : Over (Spec (of (𝓞 K)))) [IsAbelianScheme A] [ModuleObj (𝓞 P.F) A]
    {p : (Over.map (complexBase η)).obj (bottomCMVariety P) ⟶ A}
    (hp : IsGroupBaseChange (R := 𝓞 P.F) (complexBase η) p)
    {L_s : Type} [Field L_s] [NumberField L_s] (σ_s : L_s →+* ℂ)
    {A_s : Over (Spec (of (𝓞 L_s)))} [IsAbelianScheme A_s] (hAs : HasHeight A_s)
    {p_s : (Over.map (complexBase σ_s)).obj (P.cmVariety s) ⟶ A_s}
    (hp_s : @IsGroupBaseChange _ _ (complexBase σ_s) A_s _ ℤ _ instModuleObjInt (P.cmVariety s) _
      instModuleObjInt p_s) :
    faltingsHeight A_s =
      (Module.finrank P.F (P.E s) : ℝ) *
        (ofIntegralBottomModel P η A hp).height P.vacuumBottomCMType := by
  obtain ⟨emb, par, -, hsmul, hlat⟩ := bottomCMVariety_spec P
  exact (ofIntegralBottomModel P η A hp).faltingsHeight_stage_eq_finrank_mul_of_hostVariety s
    emb par (bottomCMUniformisation P) hsmul hlat σ_s η hAs hp_s hp.toInt

/-! ## §4. Global `ERH.BottomCMModelFamily P` and All-Stage Integral Models from Local Good Models -/

/-- **Global `ERH.BottomCMModelFamily P` + compatible integral models of EVERY stage `P.cmVariety s`
over ONE ring of integers `Spec (𝓞 L)`** from completed local good models of a number-field fibre
`X / K` of `bottomCMVariety P`. -/
theorem exists_bottomCMModelFamily_of_completed_models (P : Parameters k)
    {K : IntermediateField ℚ ℂ} [NumberField K]
    (X : Over (Spec (of K))) [IsAbelianScheme X] [ModuleObj (𝓞 P.F) X]
    {p : (Over.map (specMap K.val.toRingHom)).obj (bottomCMVariety P) ⟶ X}
    (hp : IsGroupBaseChange (R := 𝓞 P.F) _ p)
    (good : ∀ v, ModelDescent.HasCompleteGoodModelAt X v) :
    ∃ (M : ERH.BottomCMModelFamily P)
      (q : (Over.map (complexBase (M.embK P.vacuumBottomCMType))).obj (bottomCMVariety P) ⟶
        M.A P.vacuumBottomCMType),
      (letI := M.moduleF P.vacuumBottomCMType
       IsGroupBaseChange (R := 𝓞 P.F) (complexBase (M.embK P.vacuumBottomCMType)) q) ∧
      (∀ Φ : P.BottomCMType, M.height Φ = complexFaltingsHeight (bottomCMVariety P)) ∧
      (∀ s : ℕ, ∃ (B : Over (Spec (of (𝓞 (M.K P.vacuumBottomCMType))))) (_ : IsAbelianScheme B)
        (_ : ModuleObj (𝓞 (P.E s)) B)
        (e : P.cmVariety s ≅ (Over.pullback (complexBase (M.embK P.vacuumBottomCMType))).obj B),
        IsLinear (R := 𝓞 (P.E s)) e.hom ∧
        faltingsHeight B = (Module.finrank P.F (P.E s) : ℝ) * M.height P.vacuumBottomCMType) := by
  obtain ⟨L, _, _, _, _, A, _, _, eG, hlin⟩ :=
    ModelDescent.exists_global_model_of_completed_models X good
  let η : L →ₐ[K] ℂ := IsAlgClosed.lift
  obtain ⟨q₀, hq₀, -⟩ := ModelDescent.factor_linear_base_change (specMap η.toRingHom)
    (specMap (algebraMap K L)) (ModelDescent.spMap_comp_eq η.comp_algebraMap) hp
  have hi : IsLinear (R := 𝓞 P.F) eG.symm.hom :=
    { toIsAddMonHom := inferInstanceAs (IsAdditive eG.inv)
      smul_id_comp := fun a ↦ by
        change (a • 𝟙 _) ≫ eG.inv = a • eG.inv
        rw [← cancel_mono eG.hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
          IsLinear.smul_comp, Iso.inv_hom_id] }
  let cG := Variety.isGroupBaseChange_counit (O := 𝓞 P.F) (A := A) (specMap (algebraMap (𝓞 L) L))
  obtain ⟨q, hq, -⟩ := ModelDescent.compose_linear_base_changes (d := complexBase η.toRingHom)
    (ModelDescent.spMap_comp_eq rfl) (ModelDescent.transport_linear_base_change hq₀ eG.symm) cG
  let M := ofIntegralBottomModel P η.toRingHom A hq
  have hemb : M.embK P.vacuumBottomCMType = η.toRingHom :=
    ofIntegralBottomModel_embK_vacuum P η.toRingHom A hq
  obtain ⟨emb, par, hdℂ, hsmul, hlat⟩ := bottomCMVariety_spec P
  have hi_inj : Function.Injective (η.toRingHom.comp (algebraMap (𝓞 L) L)) := fun _ _ h ↦
    Subtype.ext (η.injective h)
  have : IsSchemeTheoreticallyDominant (complexBase η.toRingHom) :=
    ModelDescent.isSchemeTheoreticallyDominant_specMap _ hi_inj
  have hd : SmoothOfRelativeDimension (Module.finrank ℚ k) A.hom :=
    ModelDescent.relativeDimension_of_complex_fibre A hq.isPullback hdℂ
  have hhA : HasHeight A := hasHeight_of_complexFibre_isProjEmbedding η.toRingHom hq.toInt emb hd
  have hcfh : complexFaltingsHeight (bottomCMVariety P) = faltingsHeight A :=
    complexFaltingsHeight_eq η.toRingHom hhA hq.toInt
  -- Identify `bottomCMVariety P ≅ A_ℂ` for `exists_stageModel_of_hostModel`
  let cA := Variety.isGroupBaseChange_counit (O := 𝓞 P.F) (A := A) (complexBase η.toRingHom)
  obtain ⟨e_F, he_F_lin, -⟩ := ModelDescent.exists_linearIso_over_model hq cA
  have : IsLinear (R := 𝓞 P.F) e_F.hom := he_F_lin
  have hq' : ∃ q' : (Over.map (complexBase (M.embK P.vacuumBottomCMType))).obj (bottomCMVariety P) ⟶
      M.A P.vacuumBottomCMType,
      (letI := M.moduleF P.vacuumBottomCMType
       IsGroupBaseChange (R := 𝓞 P.F) (complexBase (M.embK P.vacuumBottomCMType)) q') := by
    rw [hemb]
    exact ⟨q, hq⟩
  obtain ⟨q', hq'⟩ := hq'
  refine ⟨M, q', hq', fun Φ ↦ hcfh.symm, fun s ↦ ?_⟩
  rw [hemb]
  obtain ⟨m, r, B, hB, hRB, ι, π, e, -, -, -, -, -, -, -, -, he_lin, -⟩ :=
    P.exists_stageModel_of_hostModel s emb par (bottomCMUniformisation P) hsmul hlat
      (complexBase η.toRingHom) A e_F
  have : IsAdditive e.hom := he_lin.toIsAddMonHom
  let _ : ModuleObj ℤ B := instModuleObjInt
  let _ : ModuleObj ℤ (P.cmVariety s) := instModuleObjInt
  have hB_dom : IsSchemeTheoreticallyDominant (complexBase η.toRingHom) := inferInstance
  let pB := (IsGroupBaseChange.toInt
    (Variety.isGroupBaseChange_counit (O := ℤ) (A := B) (complexBase η.toRingHom))).precomp_iso e
  have hB_dim : SmoothOfRelativeDimension (Fintype.card (InfinitePlace (P.E s))) B.hom :=
    ModelDescent.relativeDimension_of_complex_fibre B pB.isPullback
      (P.smoothOfRelativeDimension_cmVariety s)
  have hB_hh : HasHeight B :=
    ERH.hasHeight_of_iso_cmVariety P s η.toRingHom e hB_dim
  refine ⟨B, hB, hRB, e, he_lin, ?_⟩
  exact faltingsHeight_stage_eq_finrank_mul_ofIntegralBottomModel P s η.toRingHom A hq
    η.toRingHom hB_hh pB

/-- **Exact finite exceptional-place reduction for `ERH.BottomCMModelFamily P` (`C/END-18`):**
constructs an explicit number-field model `X / K` of `bottomCMVariety P`, a finite exceptional set
`S : Finset (FinPlace K)` outside which `ModelDescent.HasCompleteGoodModelAt X v` already holds,
and reduces the unconditional construction of `ERH.BottomCMModelFamily P` (together with compatible
integral models of EVERY stage `P.cmVariety s` over ONE ring of integers) to the single local
statement `∀ v ∈ S, ModelDescent.HasCompleteGoodModelAt X v`. -/
theorem exists_bottomCMModelFamily_of_exceptional_places (P : Parameters k) :
    ∃ (K : IntermediateField ℚ ℂ) (_ : NumberField K) (X : Over (Spec (of K)))
      (_ : IsAbelianScheme X) (_ : ModuleObj (𝓞 P.F) X)
      (p : (Over.map (specMap K.val.toRingHom)).obj (bottomCMVariety P) ⟶ X)
      (S : Finset (FinPlace K)),
      IsGroupBaseChange (R := 𝓞 P.F) _ p ∧
      (∀ v ∉ S, ModelDescent.HasCompleteGoodModelAt X v) ∧
      ((∀ v ∈ S, ModelDescent.HasCompleteGoodModelAt X v) →
        ∃ (M : ERH.BottomCMModelFamily P)
          (q : (Over.map (complexBase (M.embK P.vacuumBottomCMType))).obj (bottomCMVariety P) ⟶
            M.A P.vacuumBottomCMType),
          (letI := M.moduleF P.vacuumBottomCMType
           IsGroupBaseChange (R := 𝓞 P.F) (complexBase (M.embK P.vacuumBottomCMType)) q) ∧
          (∀ Φ : P.BottomCMType, M.height Φ = complexFaltingsHeight (bottomCMVariety P)) ∧
          (∀ s : ℕ, ∃ (B : Over (Spec (of (𝓞 (M.K P.vacuumBottomCMType))))) (_ : IsAbelianScheme B)
            (_ : ModuleObj (𝓞 (P.E s)) B)
            (e : P.cmVariety s ≅ (Over.pullback (complexBase (M.embK P.vacuumBottomCMType))).obj B),
            IsLinear (R := 𝓞 (P.E s)) e.hom ∧
            faltingsHeight B = (Module.finrank P.F (P.E s) : ℝ) * M.height P.vacuumBottomCMType)) := by
  obtain ⟨K, _, X, _, _, p, S, hp, -, hgood⟩ := exists_bottomCM_integral_good_open P
  exact ⟨K, inferInstance, X, inferInstance, inferInstance, p, S, hp, hgood, fun hexc ↦
    exists_bottomCMModelFamily_of_completed_models P X hp
      (fun v ↦ if hv : v ∈ S then hexc v hv else hgood v hv)⟩

/-! ## §5. Unconditional Potential Good Reduction & Unconditional `ERH.bottomCMModelFamily` (`C/END-18` CLOSED!) -/

private theorem card_baseChange_torsion_eq {K L O : Type} [Field K] [Field L] [Algebra K L]
    [CommRing O] (X : Over (Spec (of K))) [IsAbelianScheme X] [ModuleObj O X] (m : ℕ) :
    Nat.card {x : 𝟙_ _ ⟶ (Over.pullback (specMap (algebraMap K L))).obj X // m • x = 0} =
      Nat.card (divisionPoints (O := O) X L m) := by
  let f := specMap (algebraMap K L)
  let Y := (Over.pullback f).obj X
  let e := (Variety.isGroupBaseChange_counit (O := O) (A := X) f).pointEquiv (T := 𝟙_ _)
  let i : Over.mk f ≅ (Over.map f).obj (𝟙_ (Over (Spec (of L)))) :=
    Over.isoMk (Iso.refl _) (by simp)
  let a : (𝟙_ _ ⟶ Y) ≃+ (Over.mk f ⟶ X) := e.toAddEquiv.trans {
    toFun := fun t ↦ i.hom ≫ t, invFun := fun t ↦ i.inv ≫ t,
    left_inv := fun _ ↦ by simp, right_inv := fun _ ↦ by simp, map_add' := fun _ _ ↦ comp_add .. }
  exact Nat.card_congr (a.toEquiv.subtypeEquiv fun x ↦ by
    change m • x = 0 ↔ (m : O) • a x = 0
    rw [Nat.cast_smul_eq_nsmul, ← map_nsmul, map_eq_zero_iff _ a.injective])

private theorem projective_of_inclusion {K Ω O ι : Type} [Field K] [Field Ω] [Algebra K Ω]
    [CommRing O] {D F : IntermediateField K Ω} (le : D ≤ F) (X : Over (Spec (of K)))
    [IsAbelianScheme X] [ModuleObj O X]
    (L : LineBundle ((Over.pullback (specMap (algebraMap K D))).obj X).left ι)
    (emb : L.IsProjEmbedding ((Over.pullback (specMap (algebraMap K D))).obj X).hom) :
    let Y := (Over.pullback (specMap (algebraMap K F))).obj X
    ∃ N : LineBundle Y.left ι, N.IsProjEmbedding Y.hom := by
  let j := IntermediateField.inclusion le
  obtain ⟨u, hu, _⟩ := ModelDescent.factor_linear_base_change (specMap j.toRingHom)
    (specMap (algebraMap K D)) (ModelDescent.spMap_comp_eq j.comp_algebraMap)
    (Variety.isGroupBaseChange_counit (O := O) (A := X) (specMap (algebraMap K F)))
  exact ⟨L.pull u.left, emb.of_isPullback hu.isPullback⟩

/-- **General Serre–Tate potential good reduction for CM abelian varieties over number fields:**
for ANY CM abelian variety `X / K` (`K ⊆ ℂ`) with full `𝓞 E`-action, projective complex fibre
`X_ℂ`, relative dimension `g`, full geometric `m`-torsion cardinality `m^(2g)`, and potentially
unramified prime-power torsion at a finite place `v`, constructs a complete good `𝓞 E`-linear
model `ModelDescent.HasCompleteGoodModelAt X v` at `v`. -/
theorem completedModel_of_potentiallyUnramified_torsion {E : Type} [Field E] [NumberField E]
    {K : IntermediateField ℚ ℂ} [NumberField K]
    {X : Over (Spec (of K))} [IsAbelianScheme X] [ModuleObj (𝓞 E) X]
    {X_ℂ : Over (Spec (of ℂ))} [IsAbelianScheme X_ℂ] [ModuleObj (𝓞 E) X_ℂ]
    {p : (Over.map (specMap K.val.toRingHom)).obj X_ℂ ⟶ X}
    (hp : IsGroupBaseChange (R := 𝓞 E) _ p)
    {ι : Type} [Finite ι] (L_ℂ : LineBundle X_ℂ.left ι) (emb_ℂ : L_ℂ.IsProjEmbedding X_ℂ.hom)
    {g : ℕ} (dim : SmoothOfRelativeDimension g X.hom)
    (hcard : ∀ [Algebra K New.Ω] [IsAlgClosure K New.Ω] (m : ℕ), 0 < m →
      Nat.card (divisionPoints (O := 𝓞 E) X New.Ω m) = m ^ (2 * g))
    (hunram : ∀ [Algebra K New.Ω] [IsAlgClosure K New.Ω] {v : FinPlace K} {A : ClosurePlace},
      IsPlaceOver A v → ∀ ℓ : ℕ, 0 < ℓ → A.valuation (ℓ : New.Ω) = 1 →
      ∃ T : IntermediateField K New.Ω, FiniteDimensional K T ∧
        ∀ g : Gal(New.Ω/T), g ∈ inertiaGroup Gal(New.Ω/T) A →
          ∀ n, divisionGalois (O := 𝓞 E) X (ℓ ^ (n + 1)) (g.restrictScalars K) = 1)
    (v : FinPlace K) :
    ModelDescent.HasCompleteGoodModelAt X v := by
  let _ := (IsAlgClosed.lift : K →ₐ[ℚ] New.Ω).toRingHom.toAlgebra
  have : IsAlgClosure K New.Ω := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) K⟩
  let A := placeOver v
  have hv : IsPlaceOver A v := FinPlace.isPlaceOver_placeOver v
  obtain ⟨D, finD, L, emb⟩ := ERH.CMReduction.exists_projective_finite_baseChange X X_ℂ hp
    L_ℂ emb_ℂ New.Ω
  let ℓ := v.q + 1
  have hℓ : 1 < ℓ := by have := v.one_lt_q; dsimp [ℓ]; omega
  have unit : A.valuation (ℓ : New.Ω) = 1 := by
    rw [show (ℓ : New.Ω) = v.q + 1 by simp [ℓ],
      A.valuation.map_add_eq_of_lt_right (by simpa using hv.valuation_q_lt_one), map_one]
  obtain ⟨T, finT, fixed⟩ := hunram hv ℓ (by omega) unit
  let U := T ⊔ D
  have fin : FiniteDimensional K U := IntermediateField.finiteDimensional_sup _ _
  let H_in := inertiaGroup Gal(New.Ω/U) A
  let F := (IntermediateField.fixedField H_in).restrictScalars K
  let V := A.comap F.val.toRingHom
  let f := specMap (algebraMap K F)
  let Y := (Over.pullback f).obj X
  have : NumberField U := NumberField.of_module_finite K U
  have : IsGalois K New.Ω := {}
  obtain ⟨w, hw⟩ := exists_isPlaceOver_of_val_ne_one U (x := (v.q : New.Ω))
    (Nat.cast_ne_zero.mpr v.one_lt_q.ne_zero) hv.valuation_q_lt_one.ne
  have hs : WeakNeron.SH V F := ⟨hw.isDiscreteValuationRing_inertiaField,
    henselianLocalRing_inertiaField (K := U) A, hw.isAlgClosed_residue_inertiaField, inferInstance⟩
  have hUF : U ≤ F := fun x hx ↦
    (IntermediateField.mem_fixedField_iff _ _).mpr fun σ _ ↦ σ.commutes (⟨x, hx⟩ : U)
  obtain ⟨N, hN⟩ := projective_of_inclusion (O := 𝓞 E) ((show D ≤ U from le_sup_right).trans hUF)
    X L emb
  have := hs.1
  have := hs.2.1
  have := hs.2.2.1
  have := hs.2.2.2
  have counts : {m : ℕ | (m : IsLocalRing.ResidueField V) ≠ 0 ∧
      Nat.card {x : 𝟙_ _ ⟶ Y // m • x = 0} = m ^ (2 * g)}.Infinite := by
    have inj : Function.Injective (fun n : ℕ ↦ ℓ ^ (n + 1)) := fun _ _ e ↦ by
      have := pow_right_injective₀ (by omega : 0 < ℓ) hℓ.ne' e
      omega
    apply (Set.infinite_range_of_injective inj).mono
    rintro _ ⟨n, rfl⟩
    let m := ℓ ^ (n + 1)
    have hm : 0 < m := pow_pos (by omega : 0 < ℓ) _
    have bij : Function.Bijective (divisionMap (O := 𝓞 E) X F.val m) := by
      refine ⟨divisionMap_injective X F.val m,
        fun x ↦ (division_fixedField X dim U H_in m hm x).mp ?_⟩
      intro σ hσ
      let j := IntermediateField.inclusion (show T ≤ U from le_sup_left)
      let τ : Gal(New.Ω/T) := { σ.toRingEquiv with commutes' := fun t ↦ σ.commutes (j t) }
      exact LinearMap.congr_fun (fixed τ hσ n) x
    refine ⟨?_, (card_baseChange_torsion_eq (O := 𝓞 E) (L := F) X m).trans
      ((Nat.card_congr (Equiv.ofBijective _ bij)).trans (hcard m hm))⟩
    change ((ℓ ^ (n + 1) : ℕ) : IsLocalRing.ResidueField V) ≠ 0
    rw [Nat.cast_pow]
    apply pow_ne_zero
    intro hz
    rw [← map_natCast (IsLocalRing.residue V), IsLocalRing.residue_eq_zero_iff,
      V.valuation_lt_one_iff] at hz
    have small := comap_apply_lt_one_iff.mp hz
    change A.valuation (F.val ((ℓ : V) : F)) < 1 at small
    simp [unit] at small
  obtain ⟨n_wn, M_wn, irr, lifts⟩ := WeakNeron.exists_weakNeron V F inferInstance Y
    (inferInstanceAs (Smooth (pullback.snd X.hom f))) hN
  have dimY : SmoothOfRelativeDimension g Y.hom :=
    (smoothOfRelativeDimension_isStableUnderBaseChange _).of_isPullback
      (IsPullback.of_hasPullback X.hom f) dim
  obtain ⟨G, _, π, eπ, hπ, conn, c, hc, hl⟩ :=
    WeakNeron.exists_neutral_group_model V F hs Y n_wn M_wn irr lifts
  have dimG := WeakNeron.Ord.model_smoothOfRelativeDimension dimY G
  have := G.sep
  have := G.qc
  have := G.smooth
  have hsp_counts := WeakNeron.special_torsion_of_lifting_multiples dimY dimG hπ c (by omega) hl
    counts
  let κ := IsLocalRing.ResidueField V
  let f_res := specMap (IsLocalRing.residue V)
  let H_sp := (Over.pullback f_res).obj G.Y
  have : IsSeparated H_sp.hom :=
    inferInstanceAs (IsSeparated (CategoryTheory.Limits.pullback.snd G.Y.hom f_res))
  have : QuasiCompact H_sp.hom :=
    inferInstanceAs (QuasiCompact (CategoryTheory.Limits.pullback.snd G.Y.hom f_res))
  have : GeometricallyConnected H_sp.hom :=
    inferInstanceAs (GeometricallyConnected (CategoryTheory.Limits.pullback.snd G.Y.hom f_res))
  have char : (v.q : κ) = 0 := by
    rw [← map_natCast (IsLocalRing.residue V), IsLocalRing.residue_eq_zero_iff,
      V.valuation_lt_one_iff]
    apply comap_apply_lt_one_iff.mpr
    simpa using hv.valuation_q_lt_one
  have hpos : ringChar κ ≠ 0 := fun he ↦ v.one_lt_q.ne_zero
    (zero_dvd_iff.mp (he ▸ (CharP.cast_eq_zero_iff κ (ringChar κ) v.q).mp char))
  have : Fact (ringChar κ).Prime := ⟨(CharP.char_is_prime_or_zero κ _).resolve_right hpos⟩
  have d_sp := (smoothOfRelativeDimension_isStableUnderBaseChange _).of_isPullback
    (IsPullback.of_hasPullback G.Y.hom f_res) dimG
  obtain ⟨B_cnt, hB_counts⟩ := hsp_counts
  obtain ⟨m, ⟨hm, S_sp, ht, hc_sp⟩, hBm⟩ := hB_counts.exists_gt B_cnt
  have pos : 0 < S_sp.card := by
    by_contra! zero
    have : m ≠ 0 := fun e ↦ hm (e ▸ Nat.cast_zero)
    rw [Nat.eq_zero_of_le_zero zero, Nat.mul_zero] at hc_sp
    exact (pow_ne_zero _ this) (Nat.eq_zero_of_le_zero hc_sp)
  have sp : IsProper H_sp.hom :=
    WeakNeron.ProperTorsion.isProper_of_many_add_torsion
      WeakNeron.ProperTorsion.cocharacterQuotient
      WeakNeron.TorsionPolarization.abelianTorsionDegree κ (ringChar κ) H_sp _ d_sp m hm S_sp ht
      (hc_sp.trans_lt (Nat.mul_lt_mul_of_pos_right hBm pos))
  let a := valuationRingInclusion A (IntermediateField.fixedField H_in)
  have localMap : IsLocalHom a := inferInstanceAs (IsLocalHom
    (valuationRingInclusion A (IntermediateField.fixedField H_in)))
  have ha : Function.Injective a := fun x y e ↦
    Subtype.ext (Subtype.ext (congrArg (fun t : A ↦ (t : New.Ω)) e))
  have : IsIntegral Y.left := IsAbelianScheme.isIntegral_over_field Y
  have : IsIntegral G.Y.left :=
    CubePerf.DvrExt.isIntegral_of_generic_fibre (HK := Y.left) (V := V) (K := F)
      (WeakNeron.GI.isPullback_j G)
  let z := (0 : 𝟙_ _ ⟶ G.Y)
  have nz : G.Y.hom (z.left (IsLocalRing.closedPoint V)) = IsLocalRing.closedPoint V :=
    congrArg (fun u : Spec (of V) ⟶ Spec (of V) ↦ u (IsLocalRing.closedPoint V))
      (show z.left ≫ G.Y.hom = 𝟙 _ from Over.w z)
  have proper : IsProper G.Y.hom :=
    @WeakNeron.isProper_of_specialFibre V A _ _ _ _ _ _ a localMap ha
      hw.isIntegral_valuationRingInclusion _ _ G.Y.hom _ _ _ ⟨_, nz⟩ sp
  have : IsSchemeTheoreticallyDominant (specMap (algebraMap V F)) :=
    ModelDescent.isSchemeTheoreticallyDominant_specMap _ (IsFractionRing.injective V F)
  let _ : IsAbelianScheme G.Y := ModelDescent.abelian_of_proper_additive_model (G := Y) hπ
  obtain ⟨_, lin⟩ := WeakNeron.exists_order_action_of_proper (O := 𝓞 E) hs hπ
  exact ModelDescent.hasCompleteGoodModelAt_of_intermediate_valuation X hv F G.Y lin

/-- **Unconditional completed good model at EVERY finite place `v` of ANY number-field model
`X / K` of `bottomCMVariety P`!** -/
theorem bottomCM_completedModel (P : Parameters k) {K : IntermediateField ℚ ℂ} [NumberField K]
    {X : Over (Spec (of K))} [IsAbelianScheme X] [ModuleObj (𝓞 P.F) X]
    {p : (Over.map (specMap K.val.toRingHom)).obj (bottomCMVariety P) ⟶ X}
    (hp : IsGroupBaseChange (R := 𝓞 P.F) _ p) (v : FinPlace K) :
    ModelDescent.HasCompleteGoodModelAt X v := by
  have : IsSchemeTheoreticallyDominant (specMap K.val.toRingHom) :=
    ModelDescent.isSchemeTheoreticallyDominant_specMap _ K.val.injective
  obtain ⟨emb, -, hdℂ, -, -⟩ := bottomCMVariety_spec P
  have dim : SmoothOfRelativeDimension (Module.finrank ℚ k) X.hom :=
    ModelDescent.relativeDimension_of_complex_fibre X hp.isPullback hdℂ
  refine completedModel_of_potentiallyUnramified_torsion hp (bottomCMBundle P) emb dim ?_
    (fun hv ℓ hℓ unit ↦ bottomDivision_potentially_unramified P hp dim hv ℓ hℓ unit) v
  intro _ _ m hm
  let O := 𝓞 P.F
  let σK := K.val.toRingHom
  let i : Over.mk (specMap σK) ≅ (Over.map (specMap σK)).obj (𝟙_ (Over (Spec (of ℂ)))) :=
    Over.isoMk (Iso.refl _) (by simp)
  let b : ((Over.map (specMap σK)).obj (𝟙_ (Over (Spec (of ℂ)))) ⟶ X) ≃ₗ[O]
      (Over.mk (specMap σK) ⟶ X) :=
    { toFun := fun t ↦ i.hom ≫ t, invFun := fun t ↦ i.inv ≫ t,
      left_inv := fun _ ↦ by simp, right_inv := fun _ ↦ by simp,
      map_add' := fun _ _ ↦ comp_add .., map_smul' := fun _ _ ↦ ModuleObj.comp_smul .. }
  let ptEquiv : ComplexPoint (bottomCMVariety P) ≃ₗ[O] (Over.mk (specMap (algebraMap K ℂ)) ⟶ X) :=
    hp.pointEquiv.trans b
  let E_div : Submodule.torsionBy O (ComplexPoint (bottomCMVariety P)) (m : O) ≃ₗ[O]
      divisionPoints X ℂ m :=
    { toFun := fun x ↦ ⟨ptEquiv x.1, by
        change (m : O) • ptEquiv x.1 = 0
        rw [← map_smul, show (m : O) • x.1 = 0 from x.2, map_zero]⟩
      invFun := fun x ↦ ⟨ptEquiv.symm x.1, by
        change (m : O) • ptEquiv.symm x.1 = 0
        rw [← map_smul, show (m : O) • x.1 = 0 from x.2, map_zero]⟩
      left_inv := fun _ ↦ Subtype.ext (ptEquiv.symm_apply_apply _)
      right_inv := fun _ ↦ Subtype.ext (ptEquiv.apply_symm_apply _)
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
  obtain ⟨j, bij, _⟩ := division_embedding_and_open_kernel (L := New.Ω) (O := O) X dim m hm
  let e := (LinearEquiv.ofBijective _ bij).trans E_div.symm
  let d : Submodule.torsionBy O (ComplexPoint (bottomCMVariety P)) (m : O) ≃
      {x : ComplexPoint (bottomCMVariety P) // m • x = 0} :=
    Equiv.subtypeEquivRight fun x ↦ by
      change (m : O) • x = 0 ↔ m • x = 0
      rw [Nat.cast_smul_eq_nsmul]
  rw [Nat.card_congr (e.toEquiv.trans d), (bottomCMUniformisation P).card_torsion hm.ne']
  simp [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, P.card_bottomCMType_val, mul_comm]

/-- **100% UNCONDITIONAL existence of `ERH.BottomCMModelFamily P` + compatible integral models of
EVERY stage `P.cmVariety s` over ONE ring of integers `Spec (𝓞 L)` for EVERY totally real number
field `k` (ZERO HYPOTHESES — CLOSES `C/END-18` `M_bot` COMPLETELY!)** -/
theorem exists_bottomCMModelFamily (P : Parameters k) :
    ∃ (M : ERH.BottomCMModelFamily P)
      (q : (Over.map (complexBase (M.embK P.vacuumBottomCMType))).obj (bottomCMVariety P) ⟶
        M.A P.vacuumBottomCMType),
      (letI := M.moduleF P.vacuumBottomCMType
       IsGroupBaseChange (R := 𝓞 P.F) (complexBase (M.embK P.vacuumBottomCMType)) q) ∧
      (∀ Φ : P.BottomCMType, M.height Φ = complexFaltingsHeight (bottomCMVariety P)) ∧
      (∀ s : ℕ, ∃ (B : Over (Spec (of (𝓞 (M.K P.vacuumBottomCMType))))) (_ : IsAbelianScheme B)
        (_ : ModuleObj (𝓞 (P.E s)) B)
        (e : P.cmVariety s ≅ (Over.pullback (complexBase (M.embK P.vacuumBottomCMType))).obj B),
        IsLinear (R := 𝓞 (P.E s)) e.hom ∧
        faltingsHeight B = (Module.finrank P.F (P.E s) : ℝ) * M.height P.vacuumBottomCMType) := by
  obtain ⟨K, _, X, _, _, p, hp, -⟩ := exists_bottomCM_numberField_fibre P
  exact exists_bottomCMModelFamily_of_completed_models P X hp (bottomCM_completedModel P hp)

end ERH.BottomCMModel

namespace ERH

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-- **100% UNCONDITIONAL `ERH.BottomCMModelFamily P` for EVERY totally real number field `k`
(ZERO HYPOTHESES — CLOSES `C/END-18` `M_bot` ON THE FLAGSHIP ENDPOINT!)** -/
def bottomCMModelFamily (P : New.Parameters k) : ERH.BottomCMModelFamily P :=
  (ERH.BottomCMModel.exists_bottomCMModelFamily P).choose

/-- Complex-fibre identification of `(ERH.bottomCMModelFamily P).A P.vacuumBottomCMType` with
`ERH.BottomCMModel.bottomCMVariety P`. -/
theorem bottomCMModelFamily_complexFibre (P : New.Parameters k) :
    let M := bottomCMModelFamily P
    ∃ q : (Over.map (New.Arakelov.complexBase (M.embK P.vacuumBottomCMType))).obj
        (ERH.BottomCMModel.bottomCMVariety P) ⟶ M.A P.vacuumBottomCMType,
      letI := M.moduleF P.vacuumBottomCMType
      New.IsGroupBaseChange (R := 𝓞 P.F)
        (New.Arakelov.complexBase (M.embK P.vacuumBottomCMType)) q :=
  ⟨(ERH.BottomCMModel.exists_bottomCMModelFamily P).choose_spec.choose,
    (ERH.BottomCMModel.exists_bottomCMModelFamily P).choose_spec.choose_spec.1⟩

/-- At every bottom CM type `Φ`, `(ERH.bottomCMModelFamily P).height Φ` equals the model-independent
complex Faltings height `complexFaltingsHeight (bottomCMVariety P)`. -/
theorem bottomCMModelFamily_height_eq (P : New.Parameters k) (Φ : P.BottomCMType) :
    (bottomCMModelFamily P).height Φ =
      New.Arakelov.complexFaltingsHeight (ERH.BottomCMModel.bottomCMVariety P) :=
  (ERH.BottomCMModel.exists_bottomCMModelFamily P).choose_spec.choose_spec.2.1 Φ

/-- Every stage `P.cmVariety s` admits an integral abelian-scheme model over the ring of integers
of `(ERH.bottomCMModelFamily P).K P.vacuumBottomCMType` with exact Serre-tensor Faltings height
`[P.E s : P.F] * (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType`. -/
theorem bottomCMModelFamily_stage_models (P : New.Parameters k) (s : ℕ) :
    let M := bottomCMModelFamily P
    ∃ (B : Over (Spec (of (𝓞 (M.K P.vacuumBottomCMType))))) (_ : New.IsAbelianScheme B)
      (_ : New.ModuleObj (𝓞 (P.E s)) B)
      (e : P.cmVariety s ≅ (Over.pullback (New.Arakelov.complexBase (M.embK P.vacuumBottomCMType))).obj B),
      New.IsLinear (R := 𝓞 (P.E s)) e.hom ∧
      New.Arakelov.faltingsHeight B =
        (Module.finrank P.F (P.E s) : ℝ) * M.height P.vacuumBottomCMType :=
  (ERH.BottomCMModel.exists_bottomCMModelFamily P).choose_spec.choose_spec.2.2 s

/-- For EVERY stage `s` and EVERY integral model `A_s` of `P.cmVariety s` with a height,
`faltingsHeight A_s = [P.E s : P.F] * (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType`. -/
theorem faltingsHeight_stage_eq_finrank_mul_bottomCMModelFamily (P : New.Parameters k) (s : ℕ)
    {L_s : Type} [Field L_s] [NumberField L_s] (σ_s : L_s →+* ℂ)
    {A_s : Over (Spec (of (𝓞 L_s)))} [New.IsAbelianScheme A_s] (hAs : New.Arakelov.HasHeight A_s)
    {p_s : (Over.map (New.Arakelov.complexBase σ_s)).obj (P.cmVariety s) ⟶ A_s}
    (hp_s : @New.IsGroupBaseChange _ _ (New.Arakelov.complexBase σ_s) A_s _ ℤ _
      New.instModuleObjInt (P.cmVariety s) _ New.instModuleObjInt p_s) :
    New.Arakelov.faltingsHeight A_s =
      (Module.finrank P.F (P.E s) : ℝ) * (bottomCMModelFamily P).height P.vacuumBottomCMType := by
  obtain ⟨emb, par, -, hsmul, hlat⟩ := ERH.BottomCMModel.bottomCMVariety_spec P
  have hq := (ERH.BottomCMModel.exists_bottomCMModelFamily P).choose_spec.choose_spec.1
  let q := (ERH.BottomCMModel.exists_bottomCMModelFamily P).choose_spec.choose
  exact (bottomCMModelFamily P).faltingsHeight_stage_eq_finrank_mul_of_hostVariety s
    emb par (ERH.BottomCMModel.bottomCMUniformisation P) hsmul hlat σ_s
    ((bottomCMModelFamily P).embK P.vacuumBottomCMType) hAs hp_s hq.toInt

end ERH
