import Conjectures.Liuxiv.WeilIntegralTopology
import Conjectures.Liuxiv.WeilParameterFieldOfDefinition
import Conjectures.Liuxiv.ProfiniteCocycleFiniteness
import Conjectures.Liuxiv.RegularRepresentationJordan
import Conjectures.Liuxiv.FunctorialityFromReciprocity
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Algebra.Group.Units

/-!
# Weil transfer: continuity, descent and a common coefficient field

Liu, liuxiv:2612.0205v2, Proposition 2.5, Step 1. Continuity of a section
in one faithful test yields continuity after arbitrary changes of coordinates
on the geometric kernel. Descent uses a pair of jointly faithful tests.
-/

open Liuxiv.WeilGroupDegree Liuxiv.WeilContinuousExtension Liuxiv.WeilIntegralTopology
open Liuxiv.WeilParameterFieldOfDefinition Liuxiv.ProfiniteCocycleFiniteness
open Liuxiv.RegularRepresentationJordan Liuxiv.LGroupHomomorphism
open Liuxiv.FunctorialityFromReciprocity SemidirectProduct

namespace Liuxiv.WeilTransferContinuity

section Matrices

variable {K G V U ι κ : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
  [AddCommGroup U] [Module K U] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

noncomputable def matRep (b : Module.Basis ι K V) (B : G →* Module.End K V) :
    G →* Matrix ι ι K :=
  (LinearMap.toMatrixAlgEquiv b).toMonoidHom.comp B

theorem regular_continuous [TopologicalSpace K] [IsTopologicalRing K]
    {X : Type*} [TopologicalSpace X]
    (b : Module.Basis ι K V) (e : Module.Basis κ K U)
    (B : G →* Module.End K V) (C : G →* Module.End K U) (hf : RegularOver B C)
    (x : X → G) (hx : Continuous fun t => matRep b B (x t))
    (hi : Continuous fun t => matRep b B (x t)⁻¹) :
    Continuous fun t => matRep e C (x t) := by
  have hv : Continuous fun t => matrixVariable b B (x t) := by
    apply continuous_pi
    rintro ⟨_ | _, i, j⟩
    · exact hi.matrix_elem i j
    · exact hx.matrix_elem i j
  apply continuous_matrix
  intro i j
  obtain ⟨Q, hQ⟩ := (regularOver_iff_matrix b e B C).mp hf i j
  exact (Q.continuous_eval.comp hv).congr fun t => (hQ (x t)).symm

end Matrices

section Cocycle

variable {Γ Δ G H : Type*} [Group Γ] [Group Δ] [Group G] [Group H]
  (c : Γ →* Multiplicative ProfiniteInt) (p : weilSubgroup c →* Δ)
  (φ : Δ →* MulAut G) (τ : Δ →* MulAut H)
  (d : WeilCocycleData (φ.comp p) (τ.comp p))
  [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [ZeroDimensionalSpace Γ]

theorem section_continuous
    {N : Type*} [NormedRing N] [NormedAlgebra ℝ N]
    (hc : ContinuousResidues c)
    (j : H ⋊[τ] Δ →* N) (hj : Function.Injective j)
    (hcont : Continuous fun g => j (cocycleSectionHom c p φ τ d (geomKerToWeil c g)))
    {Y : Type*} [TopologicalSpace Y] (f : H ⋊[τ] Δ → Y) :
    Continuous fun g => f (cocycleSectionHom c p φ τ d (geom c g)) := by
  let α := cocycleSectionHom c p φ τ d
  let F := (degHom c).ker.map α
  have hF : Finite F := geomKer_cocycle_image_finite c p φ τ d (closed_ker c hc) j hj hcont
  let T := j '' (F : Set (H ⋊[τ] Δ))
  have hT : T.Finite := (Set.toFinite (F : Set (H ⋊[τ] Δ))).image j
  have : DiscreteTopology T := isDiscrete_iff_discreteTopology.mp hT.isDiscrete
  let u : c.ker → T := fun g => ⟨j (α (geom c g)),
    ⟨_, ⟨geom c g, geomKerToWeil_mem_degKer c g, rfl⟩, rfl⟩⟩
  have hu : Continuous u := hcont.subtype_mk _
  have hf : Continuous (fun y : T => f (Function.invFun j y.val)) := continuous_of_discreteTopology
  exact (hf.comp hu).congr fun g => congrArg f (Function.leftInverse_invFun hj (α (geom c g)))

end Cocycle

section Transfer

variable {Γ Δ G H : Type*} [Group Γ] [Group Δ] [Group G] [Group H]
  (c : Γ →* Multiplicative ProfiniteInt) (p : weilSubgroup c →* Δ)
  (φ : Δ →* MulAut G) (τ : Δ →* MulAut H)
  (d : WeilCocycleData (φ.comp p) (τ.comp p))
  [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [ZeroDimensionalSpace Γ]
  {K V U ι κ : Type*} [Field K] [TopologicalSpace K] [IsTopologicalRing K]
  [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  (b : Module.Basis ι K V) (e : Module.Basis κ K U)
  (B : (G ⋊[φ] Δ) →* Module.End K V) (C : (H ⋊[τ] Δ) →* Module.End K U)

theorem transfer_continuous
    {N : Type*} [NormedRing N] [NormedAlgebra ℝ N]
    (hc : ContinuousResidues c)
    (j : H ⋊[τ] Δ →* N) (hj : Function.Injective j)
    (hcont : Continuous fun g => j (cocycleSectionHom c p φ τ d (geomKerToWeil c g)))
    (hf : RegularOver (B.comp inl) (C.comp (inl.comp d.f)))
    (ρ : weilSubgroup c →* G ⋊[φ] Δ) (hr : ∀ w, (ρ w).right = p w)
    (hρ : Continuous fun g => matRep b B (ρ (geom c g))) :
    Continuous fun g => matRep e C (transferParam p φ τ d ρ hr (geom c g)) := by
  let x := fun g : c.ker => (ρ (geom c g)).left
  let A := matRep b B
  let D := matRep e C
  have hs : Continuous fun g => A ((inr (p (geom c g)))⁻¹) :=
    section_continuous c p φ τ d hc j hj hcont (fun z => A ((inr z.right)⁻¹))
  have ht : Continuous fun g => A (inr (p (geom c g))) :=
    section_continuous c p φ τ d hc j hj hcont (fun z => A (inr z.right))
  have he (w) : ρ w * (inr (p w))⁻¹ = inl (ρ w).left := by
    rw [← hr, mul_inv_eq_iff_eq_mul]
    exact (inl_left_mul_inr_right _).symm
  have hx : Continuous fun g => A (inl (x g)) := by
    refine (hρ.mul hs).congr fun g => ?_
    change A (ρ (geom c g)) * A _ = _
    rw [← map_mul, he]
  have hi : Continuous fun g => A (inl (x g)⁻¹) := by
    refine (ht.mul (hρ.comp continuous_inv)).congr fun g => ?_
    change A _ * A (ρ (geom c g⁻¹)) = A (inl (ρ (geom c g)).left⁻¹)
    rw [← map_mul, map_inv inl, ← he, mul_inv_rev, inv_inv, map_inv (geom c), map_inv ρ]
  have hreg := regular_continuous b e (B.comp inl) (C.comp (inl.comp d.f)) hf x hx hi
  refine (hreg.mul (section_continuous c p φ τ d hc j hj hcont D)).congr fun g => ?_
  change D (inl (d.f (x g))) * D _ = D _
  rw [← map_mul]
  apply congrArg D
  exact SemidirectProduct.ext (by simp [x, cocycleSectionHom_apply, transferParam_apply, cosetMap])
    (one_mul _)

end Transfer

section Descent

variable {Γ Z A E : Type*} [Group Γ] [Group Z] [Group A] [Group E]
  [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]
  [TopologicalSpace A] [IsTopologicalGroup A] [T2Space A]
  [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
  (c : Γ →* Multiplicative ProfiniteInt)
  {P : Type*} (I : P → Subgroup Γ) (U : Set P)
  (hc : ContinuousResidues c) (hi : ∀ v ∈ U, I v ≤ c.ker)

theorem descend_pair (w₁ : weilSubgroup c) (hw₁ : degInt c w₁ = 1)
    (a : Z →* A) (b : Z →* E) (hsep : ∀ z, a z = 1 → b z = 1 → z = 1)
    (ρ : weilSubgroup c →* Z) (ha : WeilContinuous c (a.comp ρ))
    (hb : WeilContinuous c (b.comp ρ))
    (hu : ∀ v ∈ U, ∀ w : weilSubgroup c, w.val ∈ I v → ρ w = 1) :
    ∃! σ : weilSubgroup (quotientDegree c I U hc hi) →* Z,
      WeilContinuous _ (a.comp σ) ∧ WeilContinuous _ (b.comp σ) ∧
      σ.comp (restrictToOpen c I U hc hi) = ρ := by
  let q := restrictToOpen c I U hc hi
  have hq := restrictToOpen_surjective c I U hc hi
  have hd := dense_weil c w₁ hw₁ hc
  obtain ⟨s, ⟨hs, es⟩, _⟩ := (unramified_iff_descends c I U hc hi hd _ ha).mp
    (fun v hv w hw => by rw [MonoidHom.comp_apply, hu v hv w hw, map_one])
  obtain ⟨t, ⟨ht, et⟩, _⟩ := (unramified_iff_descends c I U hc hi hd _ hb).mp
    (fun v hv w hw => by rw [MonoidHom.comp_apply, hu v hv w hw, map_one])
  have hk : q.ker ≤ ρ.ker := by
    intro w hw
    have he : restrictToOpen c I U hc hi w = 1 := hw
    apply hsep
    · change (a.comp ρ) w = 1
      rw [← es, MonoidHom.comp_apply, he, map_one]
    · change (b.comp ρ) w = 1
      rw [← et, MonoidHom.comp_apply, he, map_one]
  let e := MonoidHom.liftOfSurjective (G₃ := Z) q hq
  let σ := e ⟨ρ, hk⟩
  have he : σ.comp q = ρ := congrArg Subtype.val (e.symm_apply_apply ⟨ρ, hk⟩)
  refine ⟨σ, ⟨?_, ?_, he⟩, fun ψ hψ => (MonoidHom.cancel_right hq).mp (hψ.2.2.trans he.symm)⟩
  · have h : a.comp σ = s := (MonoidHom.cancel_right hq).mp
      ((congrArg (a.comp) he).trans es.symm)
    rwa [h]
  · have h : b.comp σ = t := (MonoidHom.cancel_right hq).mp
      ((congrArg (b.comp) he).trans et.symm)
    rwa [h]

end Descent

section Linear

variable {Γ Z H Δ K V ι : Type*} [Group Γ] [Group Z] [Group H] [Group Δ]
  [Field K] [AddCommGroup V] [Module K V] [Fintype ι] [DecidableEq ι]

theorem continuous_matrix_units [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    [TopologicalSpace K] [IsTopologicalRing K] (c : Γ →* Multiplicative ProfiniteInt)
    (B : Z →* Matrix ι ι K) (r : weilSubgroup c →* Z)
    (h : Continuous fun g => B (r (geom c g))) :
    WeilContinuous c (B.toHomUnits.comp r) := by
  apply (weilContinuous_iff c _).mpr
  refine Units.continuous_iff.mpr ⟨h, ?_⟩
  refine (h.comp continuous_inv).congr fun g => ?_
  change B (r (geom c g⁻¹)) = B (r (geom c g))⁻¹
  rw [map_inv (geom c), map_inv r]

theorem detects_one (τ : Δ →* MulAut H)
    (b : Module.Basis ι K V) (B : H ⋊[τ] Δ →* Module.End K V)
    (hi : Function.Injective (B.comp inl))
    (z : H ⋊[τ] Δ) (h : (matRep b B).toHomUnits z = 1) (hr : rightHom z = 1) :
    z = 1 := by
  have hB : B z = 1 := by
    apply (LinearMap.toMatrixAlgEquiv b).injective
    rw [map_one]
    exact congrArg Units.val h
  have hz : inl z.left = z := by
    have he := inl_left_mul_inr_right z
    change z.right = 1 at hr
    rwa [hr, map_one, mul_one] at he
  have hl : z.left = 1 := by
    apply hi
    rw [MonoidHom.comp_apply, hz, hB, map_one]
  rw [← hz, hl, map_one]

end Linear

section Padic

variable {Γ Δ G H : Type*} [Group Γ] [Group Δ] [Group G] [Group H]
  (c : Γ →* Multiplicative ProfiniteInt) (p : weilSubgroup c →* Δ)
  (φ : Δ →* MulAut G) (τ : Δ →* MulAut H)
  (d : WeilCocycleData (φ.comp p) (τ.comp p))
  [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [ZeroDimensionalSpace Γ] [T2Space Γ]
  [TopologicalSpace Δ] [DiscreteTopology Δ]
  {ℓ : ℕ} [Fact ℓ.Prime] {V U ι κ : Type*}
  [AddCommGroup V] [Module (PadicAlgCl ℓ) V] [AddCommGroup U] [Module (PadicAlgCl ℓ) U]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  (b : Module.Basis ι (PadicAlgCl ℓ) V) (e : Module.Basis κ (PadicAlgCl ℓ) U)
  (B : (G ⋊[φ] Δ) →* Module.End (PadicAlgCl ℓ) V) (C : (H ⋊[τ] Δ) →* Module.End (PadicAlgCl ℓ) U)

theorem padic_transfer_iff
    {N : Type*} [NormedRing N] [NormedAlgebra ℝ N]
    (hc : ContinuousResidues c)
    (j : H ⋊[τ] Δ →* N) (hj : Function.Injective j)
    (hcont : Continuous fun g => j (cocycleSectionHom c p φ τ d (geomKerToWeil c g)))
    (hf : RegularOver (B.comp inl) (C.comp (inl.comp d.f)))
    (ρ : weilSubgroup c →* G ⋊[φ] Δ) (hr : ∀ w, (ρ w).right = p w)
    (hρ : Continuous fun g => matRep b B (ρ (geom c g)))
    (hiC : Function.Injective (C.comp inl))
    (w₁ : weilSubgroup c) (hw₁ : degInt c w₁ = 1)
    {P : Type*} (I : P → Subgroup Γ) (L : Set P)
    (hi : ∀ v ∈ L, I v ≤ c.ker)
    (hI : ∀ v ∈ L, ∀ w : weilSubgroup c, w.val ∈ I v → ρ w = 1) :
    (∀ v ∈ L, ∀ w : weilSubgroup c, w.val ∈ I v → d.a w = 1) ↔
    ∃! σ : weilSubgroup (quotientDegree c I L hc hi) →* H ⋊[τ] Δ,
      WeilContinuous _ ((matRep e C).toHomUnits.comp σ) ∧
      WeilContinuous _ (rightHom.comp σ) ∧
      σ.comp (restrictToOpen c I L hc hi) = transferParam p φ τ d ρ hr ∧
      (rightHom.comp σ).comp (restrictToOpen c I L hc hi) = p ∧
      ∃ E : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ), FiniteDimensional ℚ_[ℓ] E ∧
        ∀ w, (∀ a b, matRep e C (σ w) a b ∈ E) ∧ (∀ a b, (matRep e C (σ w))⁻¹ a b ∈ E) := by
  let r := transferParam p φ τ d ρ hr
  let A := matRep e C
  let q := restrictToOpen c I L hc hi
  have hq := restrictToOpen_surjective c I L hc hi
  have er : rightHom.comp r = p := MonoidHom.ext (transferParam_right p φ τ d ρ hr)
  constructor
  · intro ha
    have hu (v) (hv : v ∈ L) (w : weilSubgroup c) (hw : w.val ∈ I v) : r w = 1 :=
      transferParam_unramified p φ τ d ρ hr ((I v).comap (weilSubgroup c).subtype)
        (hI v hv) (ha v hv) w hw
    have ht := transfer_continuous c p φ τ d b e B C hc j hj hcont hf ρ hr hρ
    have hrw : WeilContinuous c (rightHom.comp r) := by
      rw [er, weilContinuous_iff]
      exact section_continuous c p φ τ d hc j hj hcont SemidirectProduct.right
    obtain ⟨σ, ⟨hA, hR, he⟩, uniq⟩ := descend_pair c I L hc hi w₁ hw₁ A.toHomUnits
      rightHom (detects_one τ e C hiC) r (continuous_matrix_units c A r ht) hrw hu
    refine ⟨σ, ⟨hA, hR, he, (congrArg (rightHom.comp) he).trans er, ?_⟩, ?_⟩
    · obtain ⟨E, hE, heE⟩ := padic_weil_coefficients c hc w₁ hw₁ (A.comp r) ht.matrix_elem
      refine ⟨E, hE, ?_⟩
      intro w
      obtain ⟨x, rfl⟩ := hq w
      rw [show σ (restrictToOpen c I L hc hi x) = r x from DFunLike.congr_fun he x]
      exact heE x
    · exact fun ψ hψ => uniq ψ ⟨hψ.1, hψ.2.1, hψ.2.2.1⟩
  · rintro ⟨σ, ⟨_, _, he, _⟩, _⟩ v hv w hw
    have hwq : q w = 1 := (ker_restrictToOpen c I L hc hi w).mpr (inertia_le I L v hv hw)
    have hw' : r w = 1 := by
      change transferParam p φ τ d ρ hr w = 1
      rw [← he, MonoidHom.comp_apply, show restrictToOpen c I L hc hi w = 1 from hwq, map_one]
    have hl := congrArg SemidirectProduct.left hw'
    change d.f (ρ w).left * d.a w = 1 at hl
    rw [hI v hv w hw] at hl
    change d.f 1 * d.a w = 1 at hl
    rwa [map_one, one_mul] at hl

end Padic

end Liuxiv.WeilTransferContinuity
