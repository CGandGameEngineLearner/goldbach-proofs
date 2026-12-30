import Conjectures.Liuxiv.RegularRepresentationReducibility
import Conjectures.Liuxiv.WeilTransferContinuity

/-!
# Continuous semisimple descent of the transferred Weil representation

Liu, 2612.0205v2, Setting 2.1 (pp. 7–9) and Proposition 2.5 (pp. 15–16).
Use the field isomorphism only for the algebraic argument. Topological descent
and the common finite field of definition stay over the original local field.
-/

namespace Liuxiv.WeilTransferSemisimplicity

open RegularRepresentationJordan FiniteIndexCompleteReducibility CommutingTwistReducibility
open ParameterTransferReductivity FunctorialityFromReciprocity WeilGroupDegree LGroupHomomorphism
open SemidirectProduct UnipotentRadicalCriterion RegularRepresentationReducibility
open WeilTransferContinuity WeilIntegralTopology WeilContinuousExtension ProfiniteCocycleFiniteness

local instance equivPair {K L : Type*} [Field K] [Field L] (e : K ≃+* L) :
    RingHomInvPair e.toRingHom e.symm.toRingHom := RingHomInvPair.of_ringEquiv e

section Scalars

variable {K L D V W U Z : Type*} [Field K] [Field L] [Group D]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module L W]
  [AddCommGroup U] [Module K U] [AddCommGroup Z] [Module L Z]
  (e : K ≃+* L) (P : V ≃ₛₗ[e.toRingHom] W) (Q : U ≃ₛₗ[e.toRingHom] Z)
  (R : D →* Module.End K V) (S : D →* Module.End K U)

def transport : D →* Module.End L W :=
  P.conjRingEquiv.toMonoidHom.comp R

theorem transport_apply (g : D) (v : V) :
    transport e P R g (P v) = P (R g v) := by
  change P (R g (P.symm (P v))) = _
  rw [P.symm_apply_apply]

theorem transport_reducible (N : Subgroup D) :
    IsCompletelyReducibleOn (transport e P R) N ↔ IsCompletelyReducibleOn R N := by
  let E := Submodule.orderIsoMapComap P
  have inv (X : Submodule L W) : IsSubgroupInvariant (transport e P R) N X ↔
      IsSubgroupInvariant R N (E.symm X) := by
    constructor
    · intro h g hg v hv
      change P (R g v) ∈ X
      rw [← transport_apply e P R]
      exact h g hg _ hv
    · intro h g hg w hw
      obtain ⟨v, rfl⟩ := P.surjective w
      rw [transport_apply]
      exact h g hg v hw
  constructor
  · intro h X hx
    obtain ⟨Y, hy, hp⟩ := h (E X) ((inv _).mpr (by rwa [E.symm_apply_apply]))
    exact ⟨E.symm Y, (inv _).mp hy, by simpa using E.symm.isCompl_iff.mp hp⟩
  · intro h X hx
    obtain ⟨Y, hy, hp⟩ := h (E.symm X) ((inv _).mp hx)
    exact ⟨E Y, (inv _).mpr (by rwa [E.symm_apply_apply]), by simpa using E.isCompl_iff.mp hp⟩

theorem transport_regular (hf : RegularOver R S) :
    RegularOver (transport e P R) (transport e Q S) := by
  -- Inverse coefficients must be transported together with direct coefficients.
  have push : ∀ f ∈ coefficientAlgebra R, (fun g => e (f g)) ∈
      coefficientAlgebra (transport e P R) := by
    intro f h
    induction h using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨v, l, he⟩ := hx
      let l' : Module.Dual L W := {
        toFun := fun w => e (l (P.symm w))
        map_add' := by intro x y; rw [P.symm.map_add, l.map_add, e.map_add]
        map_smul' := by
          intro c w
          rw [P.symm.map_smulₛₗ, map_smul, smul_eq_mul, map_mul]
          change e (e.symm c) * _ = c * _
          rw [e.apply_symm_apply] }
      have hl (g : D) : l' (transport e P R g (P v)) = e (l (R g v)) := by
        rw [transport_apply]
        change e (l (P.symm (P _))) = _
        rw [P.symm_apply_apply]
      apply Algebra.subset_adjoin
      refine ⟨P v, l', ?_⟩
      rcases he with rfl | rfl
      · exact Or.inl (funext fun g => (hl g).symm)
      · exact Or.inr (funext fun g => (hl g⁻¹).symm)
    | algebraMap c => exact (coefficientAlgebra _).algebraMap_mem (e c)
    | add x y _ _ hx hy =>
      simp only [Pi.add_apply, map_add]
      exact (coefficientAlgebra _).add_mem hx hy
    | mul x y _ _ hx hy =>
      simp only [Pi.mul_apply, map_mul]
      exact (coefficientAlgebra _).mul_mem hx hy
  intro z l
  obtain ⟨u, rfl⟩ := Q.surjective z
  let l' : Module.Dual K U := {
    toFun := fun u => e.symm (l (Q u))
    map_add' := by intro x y; rw [Q.map_add, l.map_add, e.symm.map_add]
    map_smul' := by
      intro c u
      rw [Q.map_smulₛₗ, map_smul, smul_eq_mul, map_mul]
      change e.symm (e c) * _ = c * _
      rw [e.symm_apply_apply] }
  have hl (g : D) : l (transport e Q S g (Q u)) = e (l' (S g u)) := by
    rw [transport_apply]
    exact (e.apply_symm_apply _).symm
  simp_rw [hl]
  exact push _ (hf u l')

end Scalars

theorem regular_pullback {K A D V U : Type} [Field K] [Group A] [Group D]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup U] [Module K U] [FiniteDimensional K U]
    (e : K ≃+* ℂ) (R : D →* Module.End K V) (S : D →* Module.End K U)
    (hf : RegularOver R S) (q : A →* D) (hs : IsCompletelyReducibleOn (R.comp q) ⊤) :
    IsCompletelyReducibleOn (S.comp q) ⊤ := by
  -- The new scalar actions leave the underlying additive groups unchanged.
  let := Module.compHom V e.symm.toRingHom
  let := Module.compHom U e.symm.toRingHom
  let P : V ≃ₛₗ[e.toRingHom] V :=
    { Equiv.refl V with
      map_add' := fun _ _ => rfl
      map_smul' := fun x v => (congrArg (fun y : K => y • v) (e.symm_apply_apply x)).symm }
  let Q : U ≃ₛₗ[e.toRingHom] U :=
    { Equiv.refl U with
      map_add' := fun _ _ => rfl
      map_smul' := fun x v => (congrArg (fun y : K => y • v) (e.symm_apply_apply x)).symm }
  have : FiniteDimensional ℂ V := Module.Finite.of_surjective P.toLinearMap P.surjective
  have : FiniteDimensional ℂ U := Module.Finite.of_surjective Q.toLinearMap Q.surjective
  exact (transport_reducible e Q (S.comp q) ⊤).mp
    (regular_restriction _ _ (transport_regular e P Q R S hf) q
      ((transport_reducible e P (R.comp q) ⊤).mpr hs))

theorem regular_over_field {K D V U : Type} [Field K] [Group D]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup U] [Module K U] [FiniteDimensional K U]
    (e : K ≃+* ℂ) (R : D →* Module.End K V) (S : D →* Module.End K U)
    (hf : RegularOver R S) (hs : IsCompletelyReducibleOn R ⊤) :
    IsCompletelyReducibleOn S ⊤ :=
  regular_pullback e R S hf (MonoidHom.id D) hs

variable {Γ Δ G H : Type} [Group Γ] [Group Δ] [Group G] [Group H]
  (c : Γ →* Multiplicative ProfiniteInt) (p : weilSubgroup c →* Δ)
  (φ : Δ →* MulAut G) (τ : Δ →* MulAut H)
  (d : WeilCocycleData (φ.comp p) (τ.comp p))
  [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [ZeroDimensionalSpace Γ] [T2Space Γ]
  [TopologicalSpace Δ] [DiscreteTopology Δ]
  {ℓ : ℕ} [Fact ℓ.Prime] {V U : Type} {ι κ : Type*}
  [AddCommGroup V] [Module (PadicAlgCl ℓ) V] [AddCommGroup U] [Module (PadicAlgCl ℓ) U]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  (b : Module.Basis ι (PadicAlgCl ℓ) V) (e : Module.Basis κ (PadicAlgCl ℓ) U)
  (B : (G ⋊[φ] Δ) →* Module.End (PadicAlgCl ℓ) V) (C : (H ⋊[τ] Δ) →* Module.End (PadicAlgCl ℓ) U)

theorem padic_semisimple_transfer_iff [Finite Δ]
    (ιℂ : PadicAlgCl ℓ ≃+* ℂ)
    {N : Type*} [NormedRing N] [NormedAlgebra ℝ N]
    (hc : ContinuousResidues c)
    (j : H ⋊[τ] Δ →* N) (hj : Function.Injective j)
    (hcont : Continuous fun g => j (cocycleSectionHom c p φ τ d (geomKerToWeil c g)))
    (hf : RegularOver (B.comp inl) (C.comp (inl.comp d.f)))
    (ρ : weilSubgroup c →* G ⋊[φ] Δ) (hr : ∀ w, (ρ w).right = p w)
    (hρ : Continuous fun g => matRep b B (ρ (geom c g)))
    (hs : IsCompletelyReducibleOn (B.comp ρ) ⊤)
    (ha : ∀ w : weilSubgroup c, (C ⟨d.a w, p w⟩).IsSemisimple)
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
      IsCompletelyReducibleOn (C.comp σ) ⊤ ∧
      TrivialUnipotentRadical (C.comp σ) ∧
      ∃ E : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ), FiniteDimensional ℚ_[ℓ] E ∧
        ∀ w, (∀ a b, matRep e C (σ w) a b ∈ E) ∧ (∀ a b, (matRep e C (σ w))⁻¹ a b ∈ E) := by
  have equiv := padic_transfer_iff c p φ τ d b e B C hc j hj hcont hf ρ hr hρ hiC w₁ hw₁ I L hi hI
  constructor
  · intro h
    obtain ⟨σ, ⟨hx, hy, he, hz, hE⟩, hu⟩ := equiv.mp h
    have : FiniteDimensional (PadicAlgCl ℓ) V := Module.Finite.of_basis b
    have : FiniteDimensional (PadicAlgCl ℓ) U := Module.Finite.of_basis e
    -- The compact geometric image and finite splitting quotient supply the two finiteness inputs.
    have hfin : Finite ((geomSubgroup c).map (alphaHom c p φ τ d)) :=
      geomKer_cocycle_image_finite c p φ τ d (closed_ker c hc) j hj hcont
    let m := orderOf (p w₁)
    have hm : 0 < m := orderOf_pos _
    have hpm : p (w₁ ^ m) = 1 := by rw [map_pow]; exact pow_orderOf_eq_one _
    have ht : (C (inl (a1 c p φ τ d w₁ m))).IsSemisimple := by
      have h' := ha (w₁ ^ m)
      rw [hpm] at h'
      exact h'
    have hsub := restrict_normal (B.comp ρ) p.ker hs
    have h0 : IsCompletelyReducibleOn ((B.comp inl).comp (kernelPart c p φ ρ hr)) ⊤ := by
      have heq : (B.comp inl).comp (kernelPart c p φ ρ hr) = (B.comp ρ).comp p.ker.subtype := by
        ext x : 1
        apply congrArg B
        ext
        · rfl
        · exact (hr x.val |>.trans x.property).symm
      rw [heq]
      intro X hx'
      obtain ⟨Y, hy', hp⟩ := hsub X (fun x h' => hx' ⟨x, h'⟩ trivial)
      exact ⟨Y, fun x _ => hy' x.val x.property, hp⟩
    have hker := regular_pullback ιℂ _ _ hf (kernelPart c p φ ρ hr) h0
    have hfull := transfer_completely_reducible c p φ τ d w₁ hw₁ m hm hpm hfin ρ hr C hker ht
    rw [← he] at hfull
    -- Surjectivity makes a complement on the original Weil group invariant downstairs.
    have hσ : IsCompletelyReducibleOn (C.comp σ) ⊤ := by
      intro X hX
      obtain ⟨Y, hY, hp⟩ := hfull X (fun x _ => hX _ trivial)
      refine ⟨Y, ?_, hp⟩
      intro g _
      obtain ⟨w, rfl⟩ := restrictToOpen_surjective c I L hc hi g
      exact hY w trivial
    refine ⟨σ, ⟨hx, hy, he, hz, hσ, radical_trivial _ hσ, hE⟩, ?_⟩
    rintro y ⟨a, b', c', d', _, _, e'⟩
    exact hu y ⟨a, b', c', d', e'⟩
  · rintro ⟨σ, ⟨_, _, he, _⟩, _⟩ v hv w hw
    have hk := (ker_restrictToOpen c I L hc hi w).mpr (inertia_le I L v hv hw)
    have ht : transferParam p φ τ d ρ hr w = 1 := by
      rw [← he, MonoidHom.comp_apply, hk, map_one]
    have ht' := congrArg SemidirectProduct.left ht
    change d.f (ρ w).left * d.a w = 1 at ht'
    simpa [hI v hv w hw] using ht'

end Liuxiv.WeilTransferSemisimplicity
