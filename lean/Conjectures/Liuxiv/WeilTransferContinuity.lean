import Conjectures.Liuxiv.WeilIntegralTopology
import Conjectures.Liuxiv.WeilParameterFieldOfDefinition
import Conjectures.Liuxiv.ProfiniteCocycleFiniteness
import Conjectures.Liuxiv.RegularRepresentationJordan
import Conjectures.Liuxiv.FunctorialityFromReciprocity
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Algebra.Group.Units

/-!
# Continuity and descent of the transferred Weil parameter

Liu, 2612.0205v2, Proposition 2.5. Continuity of the geometric section is
tested in a real normed algebra. The target matrix topology can be different.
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
    rintro ⟨s, i, j⟩
    cases s
    · exact hi.matrix_elem i j
    · exact hx.matrix_elem i j
  apply continuous_matrix
  intro i j
  obtain ⟨Q, hQ⟩ := (regularOver_iff_matrix b e B C).mp hf i j
  exact ((MvPolynomial.continuous_eval Q).comp hv).congr fun t => (hQ (x t)).symm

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
  classical
  let α := cocycleSectionHom c p φ τ d
  let L := (degHom c).ker.map α
  have hfin : Finite L := geomKer_cocycle_image_finite c p φ τ d (closed_ker c hc) j hj hcont
  let S := j '' (L : Set (H ⋊[τ] Δ))
  have hs : S.Finite := (Set.finite_coe_iff.mp hfin).image j
  have : DiscreteTopology S := isDiscrete_iff_discreteTopology.mp hs.isDiscrete
  have hm (g : c.ker) : j (α (geom c g)) ∈ S := by
    refine ⟨_, Subgroup.mem_map.mpr ⟨geom c g, ?_, rfl⟩, rfl⟩
    apply Multiplicative.toAdd.injective
    rw [degHom_apply]
    exact (degInt_eq_zero_iff c _).mpr g.property
  let u : c.ker → S := fun g => ⟨_, hm g⟩
  have hu : Continuous u := Continuous.subtype_mk hcont hm
  let F : S → Y := fun y => f (Function.invFun j y.val)
  have hF : Continuous F := continuous_of_discreteTopology
  exact (hF.comp hu).congr fun g => congrArg f (Function.leftInverse_invFun hj _)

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
  have hd (f : Δ → Matrix ι ι K) : Continuous fun g => f (p (geom c g)) :=
    section_continuous c p φ τ d hc j hj hcont (fun y => f y.right)
  let M := matRep b B
  let x := fun g => (ρ (geom c g)).left
  have hleft (g : c.ker) :
      ρ (geom c g) = inl (x g) * inr (p (geom c g)) :=
    SemidirectProduct.ext (by simp [x]) (by simp [hr])
  have hx : Continuous fun g => matRep b (B.comp inl) (x g) := by
    apply (hρ.mul (hd (fun δ => M (inr δ)⁻¹))).congr
    intro g
    change M (ρ (geom c g)) * M (inr (p (geom c g)))⁻¹ = M (inl (x g))
    rw [← map_mul, hleft, mul_inv_cancel_right]
  have hi : Continuous fun g => matRep b (B.comp inl) (x g)⁻¹ := by
    apply ((hd (fun δ => M (inr δ))).mul (hρ.comp continuous_inv)).congr
    intro g
    change M (inr (p (geom c g))) * M (ρ (geom c g⁻¹)) = M (inl (x g)⁻¹)
    rw [← map_mul, map_inv, map_inv, hleft, mul_inv_rev, mul_inv_cancel_left, map_inv inl]
  have hf' := regular_continuous b e _ _ hf x hx hi
  have ha := section_continuous c p φ τ d hc j hj hcont (matRep e C)
  apply (hf'.mul ha).congr
  intro g
  change matRep e C (inl (d.f (x g))) * matRep e C _ = _
  rw [← map_mul]
  apply congrArg (matRep e C)
  exact SemidirectProduct.ext (by simp [x, transferParam_apply, cosetMap, cocycleSectionHom])
    (by simp [transferParam_apply, cocycleSectionHom])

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
  have hd := dense_weil c w₁ hw₁ hc
  obtain ⟨α, ⟨hα, heα⟩, _⟩ := (unramified_iff_descends c I U hc hi hd _ ha).mp
    (fun v hv w hw => by rw [MonoidHom.comp_apply, hu v hv w hw, map_one])
  obtain ⟨β, ⟨hβ, heβ⟩, _⟩ := (unramified_iff_descends c I U hc hi hd _ hb).mp
    (fun v hv w hw => by rw [MonoidHom.comp_apply, hu v hv w hw, map_one])
  let q := restrictToOpen c I U hc hi
  have hq := restrictToOpen_surjective c I U hc hi
  have hk : q.ker ≤ ρ.ker := by
    intro w hw
    change restrictToOpen c I U hc hi w = 1 at hw
    apply hsep
    · change (a.comp ρ) w = 1
      rw [← heα, MonoidHom.comp_apply, hw, map_one]
    · change (b.comp ρ) w = 1
      rw [← heβ, MonoidHom.comp_apply, hw, map_one]
  obtain ⟨s, hs⟩ := hq.hasRightInverse
  let σ := q.liftOfRightInverse s hs ⟨ρ, hk⟩
  have he : σ.comp q = ρ := MonoidHom.liftOfRightInverse_comp q s hs ⟨ρ, hk⟩
  have ea : a.comp σ = α := (MonoidHom.cancel_right hq).mp
    ((congrArg (a.comp ·) he).trans heα.symm)
  have eb : b.comp σ = β := (MonoidHom.cancel_right hq).mp
    ((congrArg (b.comp ·) he).trans heβ.symm)
  exact ⟨σ, ⟨ea.symm ▸ hα, eb.symm ▸ hβ, he⟩,
    fun _ h => (MonoidHom.cancel_right hq).mp (h.2.2.trans he.symm)⟩

end Descent

section Linear

variable {Γ Z H Δ K V ι : Type*} [Group Γ] [Group Z] [Group H] [Group Δ]
  [Field K] [AddCommGroup V] [Module K V] [Fintype ι] [DecidableEq ι]

theorem continuous_matrix_units [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    [TopologicalSpace K] [IsTopologicalRing K] (c : Γ →* Multiplicative ProfiniteInt)
    (B : Z →* Matrix ι ι K) (r : weilSubgroup c →* Z)
    (h : Continuous fun g => B (r (geom c g))) :
    WeilContinuous c (B.toHomUnits.comp r) := by
  rw [weilContinuous_iff]
  apply Units.continuous_iff.mpr
  refine ⟨h, ?_⟩
  apply (h.comp continuous_inv).congr
  intro g
  change B (r (geom c g⁻¹)) = B (r (geom c g))⁻¹
  rw [map_inv, map_inv]

theorem detects_one (τ : Δ →* MulAut H)
    (b : Module.Basis ι K V) (B : H ⋊[τ] Δ →* Module.End K V)
    (hi : Function.Injective (B.comp inl))
    (z : H ⋊[τ] Δ) (h : (matRep b B).toHomUnits z = 1) (hr : rightHom z = 1) :
    z = 1 := by
  have hz : z = inl z.left := SemidirectProduct.ext rfl hr
  apply_fun Units.val at h
  have hm : B z = 1 := by
    apply (LinearMap.toMatrixAlgEquiv b).injective
    rw [map_one]
    exact h
  rw [hz] at hm ⊢
  have he : z.left = 1 := hi (hm.trans (map_one (B.comp inl)).symm)
  rw [he, map_one]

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
  let q := restrictToOpen c I L hc hi
  have hq := restrictToOpen_surjective c I L hc hi
  have hp : rightHom.comp r = p := rfl
  constructor
  · intro ha
    have ht := transfer_continuous c p φ τ d b e B C hc j hj hcont hf ρ hr hρ
    have hm := continuous_matrix_units c (matRep e C) r ht
    have hd : WeilContinuous c (rightHom.comp r) := by
      rw [weilContinuous_iff]
      exact section_continuous c p φ τ d hc j hj hcont (fun z => z.right)
    have hu (v : P) (hv : v ∈ L) (w : weilSubgroup c) (hw : w.val ∈ I v) : r w = 1 :=
      transferParam_unramified p φ τ d ρ hr ((I v).comap (weilSubgroup c).subtype)
        (hI v hv) (ha v hv) w hw
    obtain ⟨σ, ⟨h₁, h₂, hσ⟩, _⟩ := descend_pair c I L hc hi w₁ hw₁
      (matRep e C).toHomUnits rightHom (detects_one τ e C hiC) r hm hd hu
    have he : (rightHom.comp σ).comp q = p :=
      (congrArg (rightHom.comp ·) hσ).trans hp
    refine ⟨σ, ⟨h₁, h₂, hσ, he, ?_⟩, fun _ h =>
      (MonoidHom.cancel_right hq).mp (h.2.2.1.trans hσ.symm)⟩
    obtain ⟨E, hE, hcoeff⟩ := padic_weil_coefficients c hc w₁ hw₁ ((matRep e C).comp r)
      (fun a b => ht.matrix_elem a b)
    refine ⟨E, hE, fun w => ?_⟩
    obtain ⟨x, rfl⟩ := hq w
    have hx : σ (restrictToOpen c I L hc hi x) = r x := DFunLike.congr_fun hσ x
    rw [hx]
    exact hcoeff x
  · rintro ⟨σ, ⟨_, _, hσ, _⟩, _⟩ v hv w hw
    have hq1 : q w = 1 := (ker_restrictToOpen c I L hc hi w).mpr (inertia_le I L v hv hw)
    have he : r w = 1 := (DFunLike.congr_fun hσ w).symm.trans
      (show σ (q w) = 1 by rw [hq1, map_one])
    have hl := congrArg SemidirectProduct.left he
    change d.f (ρ w).left * d.a w = 1 at hl
    rw [hI v hv w hw] at hl
    simpa using hl

end Padic

end Liuxiv.WeilTransferContinuity
