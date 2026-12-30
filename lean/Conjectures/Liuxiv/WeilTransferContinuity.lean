import Conjectures.Liuxiv.WeilIntegralTopology
import Conjectures.Liuxiv.WeilParameterFieldOfDefinition
import Conjectures.Liuxiv.ProfiniteCocycleFiniteness
import Conjectures.Liuxiv.RegularRepresentationJordan
import Conjectures.Liuxiv.FunctorialityFromReciprocity
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Algebra.Group.Units

/-!
# Continuity and descent of the transferred Weil homomorphism

Liu 2612.0205v2, Set-up 2.1 and Proposition 2.5, Step 1 (p. 15).
The geometric cocycle section has finite image in an auxiliary real algebra.
We can then change coefficient topology, descend using two jointly faithful
tests, and obtain a single finite extension for the descended matrices.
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

/-- Matrix coefficients of a regular map are polynomials in the entries of
the source representation and its inverse in any given bases. -/
theorem regular_continuous [TopologicalSpace K] [IsTopologicalRing K]
    {X : Type*} [TopologicalSpace X]
    (b : Module.Basis ι K V) (e : Module.Basis κ K U)
    (B : G →* Module.End K V) (C : G →* Module.End K U) (hf : RegularOver B C)
    (x : X → G) (hx : Continuous fun t => matRep b B (x t))
    (hi : Continuous fun t => matRep b B (x t)⁻¹) :
    Continuous fun t => matRep e C (x t) := by
  apply continuous_matrix
  intro i j
  obtain ⟨Q, hQ⟩ := (regularOver_iff_matrix b e B C).mp hf i j
  have hv : Continuous fun t => matrixVariable b B (x t) := by
    apply continuous_pi
    rintro ⟨_ | _, a, d⟩
    · exact hi.matrix_elem a d
    · exact hx.matrix_elem a d
  exact ((MvPolynomial.continuous_eval Q).comp hv).congr fun t => (hQ _).symm

end Matrices

section Cocycle

variable {Γ Δ G H : Type*} [Group Γ] [Group Δ] [Group G] [Group H]
  (c : Γ →* Multiplicative ProfiniteInt) (p : weilSubgroup c →* Δ)
  (φ : Δ →* MulAut G) (τ : Δ →* MulAut H)
  (d : WeilCocycleData (φ.comp p) (τ.comp p))
  [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [ZeroDimensionalSpace Γ]

/-- A transfer of continuity between different topologies on the target.
The auxiliary real representation has finite image on the geometric kernel. -/
theorem section_continuous
    {N : Type*} [NormedRing N] [NormedAlgebra ℝ N]
    (hc : ContinuousResidues c)
    (j : H ⋊[τ] Δ →* N) (hj : Function.Injective j)
    (hcont : Continuous fun g => j (cocycleSectionHom c p φ τ d (geomKerToWeil c g)))
    {Y : Type*} [TopologicalSpace Y] (f : H ⋊[τ] Δ → Y) :
    Continuous fun g => f (cocycleSectionHom c p φ τ d (geom c g)) := by
  classical
  let α := cocycleSectionHom c p φ τ d
  let S := ((degHom c).ker.map α)
  have : Finite S := geomKer_cocycle_image_finite c p φ τ d (closed_ker c hc) j hj hcont
  let R := Set.range fun y : S => j y.val
  have : DiscreteTopology R := isDiscrete_iff_discreteTopology.mp
    (Set.finite_range (fun y : S => j y.val)).isDiscrete
  have he (g : c.ker) : j (α (geomKerToWeil c g)) ∈ R :=
    ⟨⟨_, Subgroup.mem_map.mpr ⟨_, geomKerToWeil_mem_degKer c g, rfl⟩⟩, rfl⟩
  have h : Continuous (fun y : R => f (Function.invFun j y.val)) := continuous_of_discreteTopology
  exact (h.comp (hcont.codRestrict he)).congr fun g =>
    congrArg f (Function.leftInverse_invFun hj _)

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

/-- Remove the splitting coordinate on the right before using regularity
of the map on the dual group. -/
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
  let y := fun g : c.ker => (inr (p (geom c g)) : G ⋊[φ] Δ)
  have hy : Continuous fun g => matRep b B (y g) :=
    section_continuous c p φ τ d hc j hj hcont (fun z => matRep b B (inr z.right))
  have hyi : Continuous fun g => matRep b B (y g)⁻¹ :=
    section_continuous c p φ τ d hc j hj hcont (fun z => matRep b B (inr z.right)⁻¹)
  have he (g : c.ker) : (inl (x g) : G ⋊[φ] Δ) * y g = ρ (geom c g) := by
    dsimp [x, y]
    rw [← hr, inl_left_mul_inr_right]
  have hx : Continuous fun g => matRep b (B.comp inl) (x g) := by
    apply (hρ.mul hyi).congr
    intro g
    change matRep b B _ * matRep b B _ = matRep b B (inl (x g))
    rw [← map_mul, ← he g, mul_inv_cancel_right]
  have hxi : Continuous fun g => matRep b (B.comp inl) (x g)⁻¹ := by
    apply (hy.mul (hρ.comp continuous_inv)).congr
    intro g
    change matRep b B _ * matRep b B (ρ (geom c g⁻¹)) = matRep b B (inl (x g)⁻¹)
    rw [← map_mul, map_inv, map_inv, ← he g, mul_inv_rev, mul_inv_cancel_left,
      map_inv (inl : G →* G ⋊[φ] Δ)]
  have hf' := regular_continuous b e _ _ hf x hx hxi
  have ha := section_continuous c p φ τ d hc j hj hcont (matRep e C)
  apply (hf'.mul ha).congr
  intro g
  change matRep e C (inl (d.f (x g))) * matRep e C ⟨_, _⟩ = _
  rw [← map_mul]
  apply congrArg
  exact SemidirectProduct.ext (by simp [x, mul_left, transferParam, cosetMap]) (by simp [mul_right, transferParam])

end Transfer

section Descent

variable {Γ Z A E : Type*} [Group Γ] [Group Z] [Group A] [Group E]
  [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]
  [TopologicalSpace A] [IsTopologicalGroup A] [T2Space A]
  [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
  (c : Γ →* Multiplicative ProfiniteInt)
  {P : Type*} (I : P → Subgroup Γ) (U : Set P)
  (hc : ContinuousResidues c) (hi : ∀ v ∈ U, I v ≤ c.ker)

/-- The two tests only have to detect the identity jointly. No topology
on the abstract target is needed. -/
theorem descend_pair (w₁ : weilSubgroup c) (hw₁ : degInt c w₁ = 1)
    (a : Z →* A) (b : Z →* E) (hsep : ∀ z, a z = 1 → b z = 1 → z = 1)
    (ρ : weilSubgroup c →* Z) (ha : WeilContinuous c (a.comp ρ))
    (hb : WeilContinuous c (b.comp ρ))
    (hu : ∀ v ∈ U, ∀ w : weilSubgroup c, w.val ∈ I v → ρ w = 1) :
    ∃! σ : weilSubgroup (quotientDegree c I U hc hi) →* Z,
      WeilContinuous _ (a.comp σ) ∧ WeilContinuous _ (b.comp σ) ∧
      σ.comp (restrictToOpen c I U hc hi) = ρ := by
  let q := restrictToOpen c I U hc hi
  have hq : Function.Surjective q := restrictToOpen_surjective c I U hc hi
  have hd := dense_weil c w₁ hw₁ hc
  obtain ⟨s, ⟨hs, hes⟩, _⟩ :=
    (unramified_iff_descends c I U hc hi hd _ ha).mp (by
      intro v hv w hw
      rw [MonoidHom.comp_apply, hu v hv w hw, map_one])
  obtain ⟨t, ⟨ht, het⟩, _⟩ :=
    (unramified_iff_descends c I U hc hi hd _ hb).mp (by
      intro v hv w hw
      rw [MonoidHom.comp_apply, hu v hv w hw, map_one])
  have hk : q.ker ≤ ρ.ker := by
    intro w hw
    apply MonoidHom.mem_ker.mpr
    apply hsep
    · change (a.comp ρ) w = 1
      rw [← hes, MonoidHom.comp_apply, MonoidHom.mem_ker.mp hw, map_one]
    · change (b.comp ρ) w = 1
      rw [← het, MonoidHom.comp_apply, MonoidHom.mem_ker.mp hw, map_one]
  let e := MonoidHom.liftOfSurjective (G₃ := Z) q hq
  let σ := e ⟨ρ, hk⟩
  have he : σ.comp q = ρ := congrArg Subtype.val (e.symm_apply_apply ⟨ρ, hk⟩)
  have ea : a.comp σ = s := by
    apply (MonoidHom.cancel_right hq).mp
    rw [MonoidHom.comp_assoc, he, hes]
  have eb : b.comp σ = t := by
    apply (MonoidHom.cancel_right hq).mp
    rw [MonoidHom.comp_assoc, he, het]
  refine ⟨σ, ⟨ea.symm ▸ hs, eb.symm ▸ ht, he⟩, ?_⟩
  exact fun _ h => (MonoidHom.cancel_right hq).mp (h.2.2.trans he.symm)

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
  exact Continuous.of_coeHom_comp h

/-- The dual-group test need only be faithful on the kernel of the right projection. -/
theorem detects_one (τ : Δ →* MulAut H)
    (b : Module.Basis ι K V) (B : H ⋊[τ] Δ →* Module.End K V)
    (hi : Function.Injective (B.comp inl))
    (z : H ⋊[τ] Δ) (h : (matRep b B).toHomUnits z = 1) (hr : rightHom z = 1) :
    z = 1 := by
  have he : (inl z.left : H ⋊[τ] Δ) = z := SemidirectProduct.ext rfl hr.symm
  have hm : matRep b B z = matRep b B 1 := (congrArg Units.val h).trans (map_one _).symm
  have hb : B z = B 1 := (LinearMap.toMatrixAlgEquiv b).injective hm
  have hx : z.left = 1 := hi (by simp only [MonoidHom.comp_apply, he, map_one, hb])
  rw [← he, hx, map_one]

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

/-- Step 1 of Proposition 2.5 on any allowed locus. The homomorphism
descends itself. Its matrix coefficients and the inverse coefficients on
the full quotient are defined over one finite extension. -/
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
  refine ⟨fun ha => ?_, ?_⟩
  · let r := transferParam p φ τ d ρ hr
    have hmat := transfer_continuous c p φ τ d b e B C hc j hj hcont hf ρ hr hρ
    have hm := continuous_matrix_units c (matRep e C) r hmat
    have hp : WeilContinuous c (rightHom.comp r) := by
      apply (weilContinuous_iff c _).mpr
      exact section_continuous c p φ τ d hc j hj hcont (fun z => z.right)
    have hu (v) (hv : v ∈ L) (w : weilSubgroup c) (hw : w.val ∈ I v) : r w = 1 :=
      transferParam_unramified p φ τ d ρ hr ((I v).comap (weilSubgroup c).subtype)
        (hI v hv) (ha v hv) w hw
    obtain ⟨σ, ⟨hs, ht, he⟩, huniq⟩ := descend_pair c I L hc hi w₁ hw₁
      (matRep e C).toHomUnits rightHom (detects_one τ e C hiC) r hm hp hu
    obtain ⟨E, hE, heE⟩ := padic_weil_coefficients c hc w₁ hw₁ ((matRep e C).comp r)
      (fun i k => hmat.matrix_elem i k)
    refine ⟨σ, ⟨hs, ht, he, ?_, E, hE, ?_⟩, fun y hy =>
      huniq y ⟨hy.1, hy.2.1, hy.2.2.1⟩⟩
    · rw [MonoidHom.comp_assoc, he]
      exact MonoidHom.ext (transferParam_right p φ τ d ρ hr)
    · intro w
      obtain ⟨x, rfl⟩ := restrictToOpen_surjective c I L hc hi w
      rw [show σ (restrictToOpen c I L hc hi x) = r x from DFunLike.congr_fun he x]
      exact heE x
  · rintro ⟨σ, ⟨_, _, he, _⟩, _⟩ v hv w hw
    have hk := (ker_restrictToOpen c I L hc hi w).mpr (inertia_le I L v hv hw)
    have ht : transferParam p φ τ d ρ hr w = 1 := by
      rw [← he, MonoidHom.comp_apply, MonoidHom.mem_ker.mp hk, map_one]
    have hx := congrArg (fun z : H ⋊[τ] Δ => z.left) ht
    change d.f (ρ w).left * d.a w = 1 at hx
    rw [hI v hv w hw] at hx
    change d.f 1 * d.a w = 1 at hx
    rwa [map_one, one_mul] at hx

end Padic

end Liuxiv.WeilTransferContinuity
