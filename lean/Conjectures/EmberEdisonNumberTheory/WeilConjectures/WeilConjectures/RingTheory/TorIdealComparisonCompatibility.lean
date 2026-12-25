/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/

module

public import Mathlib.CategoryTheory.Monoidal.Tor
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Ideal.Maps

import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.RingTheory.TorIdealQuotientChainMap
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.RingTheory.TorIdealCycleLift

/-! # Compatibility of Tor connecting formulas
Given a ring map `f : R → A` with `J = f(I) A`, an `f`-semilinear map `g : M → N` and free
resolutions of `M` and `N`, the induced map `Tor₁^R(M, R/I) → Tor₁^A(N, A/J)` is compatible
with the connecting maps into `I ⊗ M` and `J ⊗ N`.

## Implementation details

A semilinear comparison `φ₀` of the resolutions induces the quotient tensor chain map
`p ⊗ r ↦ φ₀ p ⊗ f r`; taking first homology gives `τ`. Lifting a cycle to `y` and writing `d y`
as a finite sum of ideal multiples, the two connecting formulas show `δA (τ t) = θ (δR t)`.
Injectivity of `δA` shows that every other semilinear comparison induces the same `τ`.

## References

* [Stacks, Tag 00M5]
* [Stacks, Tag 00M6]
* [Stacks, Tag 00LS]
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public section

universe u
open CategoryTheory CategoryTheory.MonoidalCategory
open scoped TensorProduct BigOperators
namespace ModuleCat

/-- Let `f : R → A` be a ring map with `J = f(I) A`, `g : M → N` an `f`-semilinear map, and
`δR`, `δA` the connecting maps `Tor₁(M, R/I) → I ⊗ M` and `Tor₁(N, A/J) → J ⊗ N` given by the
cycle-lift formulas, with `δA` injective. Then there is a map
`τ : Tor₁^R(M, R/I) → Tor₁^A(N, A/J)` with `δA ∘ τ = θ ∘ δR`, which on cycle classes is induced
by the quotient tensor chain map `p ⊗ r ↦ φ p ⊗ f r` of every semilinear comparison `φ` of the
resolutions. -/
theorem exists_tor_ideal_comparison_compatibility
    {R A : Type u} [CommRing R] [CommRing A]
    (f : R →+* A) (I : Ideal R) (J : Ideal A) (hJ : J = Ideal.map f I)
    (M : ModuleCat.{u} R) (N : ModuleCat.{u} A)
    (g : M →+ N) (hg : ∀ (r : R) (x : M), g (r • x) = f r • g x)
    (P : ProjectiveResolution M) (G : ProjectiveResolution N)
    (hP : ∀ n : ℕ, Module.Free R (P.complex.X n))
    (hG : ∀ n : ℕ, Module.Free A (G.complex.X n))
    (δR : (((Tor' (ModuleCat.{u} R) 1).obj M).obj (ModuleCat.of R (R ⧸ I))) →ₗ[R] (I ⊗[R] M))
    (δA : (((Tor' (ModuleCat.{u} A) 1).obj N).obj (ModuleCat.of A (A ⧸ J))) →ₗ[A] (J ⊗[A] N))
    (θ : (I ⊗[R] M) →+ (J ⊗[A] N))
    (hθ : ∀ (a : I) (x : M) (b : J), (b : A) = f a →
      θ (a ⊗ₜ[R] x) = b ⊗ₜ[A] g x)
    (hδA : Function.Injective δA)
    (hformulaR : ∀ (z : ((((tensoringRight (ModuleCat.{u} R)).obj (ModuleCat.of R (R ⧸
        I))).mapHomologicalComplex (ComplexShape.down ℕ)).obj P.complex).cycles 1)
        (y : P.complex.X 1) (k : ℕ) (a : Fin k → I) (p : Fin k → P.complex.X 0),
        ((((tensoringRight (ModuleCat.{u} R)).obj (ModuleCat.of R (R ⧸ I))).mapHomologicalComplex
          (ComplexShape.down ℕ)).obj P.complex).iCycles 1 z = y ⊗ₜ[R] (1 : R ⧸ I) →
        P.complex.d 1 0 y = ∑ j, (a j : R) • p j →
        δR ((P.isoLeftDerivedObj ((tensoringRight (ModuleCat.{u} R)).obj (ModuleCat.of R (R ⧸ I)))
          1).inv (((((tensoringRight (ModuleCat.{u} R)).obj (ModuleCat.of R (R ⧸
          I))).mapHomologicalComplex (ComplexShape.down ℕ)).obj P.complex).homologyπ 1 z)) =
          ∑ j, a j ⊗ₜ[R] P.π.f 0 (p j))
    (hformulaA : ∀ (z : ((((tensoringRight (ModuleCat.{u} A)).obj (ModuleCat.of A (A ⧸
        J))).mapHomologicalComplex (ComplexShape.down ℕ)).obj G.complex).cycles 1)
        (y : G.complex.X 1) (k : ℕ) (b : Fin k → J) (p : Fin k → G.complex.X 0),
        ((((tensoringRight (ModuleCat.{u} A)).obj (ModuleCat.of A (A ⧸ J))).mapHomologicalComplex
          (ComplexShape.down ℕ)).obj G.complex).iCycles 1 z = y ⊗ₜ[A] (1 : A ⧸ J) →
        G.complex.d 1 0 y = ∑ j, (b j : A) • p j →
        δA ((G.isoLeftDerivedObj ((tensoringRight (ModuleCat.{u} A)).obj (ModuleCat.of A (A ⧸ J)))
          1).inv (((((tensoringRight (ModuleCat.{u} A)).obj (ModuleCat.of A (A ⧸
          J))).mapHomologicalComplex (ComplexShape.down ℕ)).obj G.complex).homologyπ 1 z)) =
          ∑ j, b j ⊗ₜ[A] G.π.f 0 (p j))
    (φ₀ : ∀ n : ℕ, (P.complex.X n) →+ (G.complex.X n))
    (hφ₀ : ∀ (n : ℕ) (r : R) (p : P.complex.X n), φ₀ n (r • p) = f r • φ₀ n p)
    (hdφ₀ : ∀ (n : ℕ) (p : P.complex.X (n + 1)),
      G.complex.d (n + 1) n (φ₀ (n + 1) p) = φ₀ n (P.complex.d (n + 1) n p))
    (hπφ₀ : ∀ p : P.complex.X 0, G.π.f 0 (φ₀ 0 p) = g (P.π.f 0 p)) :
    ∃ τ : (((Tor' (ModuleCat.{u} R) 1).obj M).obj (ModuleCat.of R (R ⧸ I))) →+ (((Tor'
        (ModuleCat.{u} A) 1).obj N).obj (ModuleCat.of A (A ⧸ J))),
      (∀ φ : ∀ n : ℕ, (P.complex.X n) →+ (G.complex.X n),
        (∀ (n : ℕ) (r : R) (p : P.complex.X n), φ n (r • p) = f r • φ n p) →
        (∀ (n : ℕ) (p : P.complex.X (n + 1)),
          G.complex.d (n + 1) n (φ (n + 1) p) = φ n (P.complex.d (n + 1) n p)) →
        (∀ p : P.complex.X 0, G.π.f 0 (φ 0 p) = g (P.π.f 0 p)) →
        ∃ ψ :
          ((forget₂ (ModuleCat.{u} R) AddCommGrpCat).mapHomologicalComplex
            (ComplexShape.down ℕ)).obj ((((tensoringRight (ModuleCat.{u} R)).obj (ModuleCat.of R (R
              ⧸ I))).mapHomologicalComplex (ComplexShape.down ℕ)).obj P.complex) ⟶
          ((forget₂ (ModuleCat.{u} A) AddCommGrpCat).mapHomologicalComplex
            (ComplexShape.down ℕ)).obj ((((tensoringRight (ModuleCat.{u} A)).obj (ModuleCat.of A (A
              ⧸ J))).mapHomologicalComplex (ComplexShape.down ℕ)).obj G.complex),
          (∀ (n : ℕ) (p : P.complex.X n) (r : R),
            ψ.f n (p ⊗ₜ[R] Ideal.Quotient.mk I r) =
              φ n p ⊗ₜ[A] Ideal.Quotient.mk J (f r)) ∧
          (∀ (z : ((((tensoringRight (ModuleCat.{u} R)).obj (ModuleCat.of R (R ⧸
            I))).mapHomologicalComplex (ComplexShape.down ℕ)).obj P.complex).cycles 1)
            (w : ((((tensoringRight (ModuleCat.{u} A)).obj (ModuleCat.of A (A ⧸
              J))).mapHomologicalComplex (ComplexShape.down ℕ)).obj G.complex).cycles 1),
            ψ.f 1 (((((tensoringRight (ModuleCat.{u} R)).obj (ModuleCat.of R (R ⧸
              I))).mapHomologicalComplex (ComplexShape.down ℕ)).obj P.complex).iCycles 1 z) =
              ((((tensoringRight (ModuleCat.{u} A)).obj (ModuleCat.of A (A ⧸
                J))).mapHomologicalComplex (ComplexShape.down ℕ)).obj G.complex).iCycles 1 w →
            τ ((P.isoLeftDerivedObj ((tensoringRight (ModuleCat.{u} R)).obj (ModuleCat.of R (R ⧸
              I))) 1).inv (((((tensoringRight (ModuleCat.{u} R)).obj (ModuleCat.of R (R ⧸
              I))).mapHomologicalComplex (ComplexShape.down ℕ)).obj P.complex).homologyπ 1 z)) =
              ((G.isoLeftDerivedObj ((tensoringRight (ModuleCat.{u} A)).obj (ModuleCat.of A (A ⧸
                J))) 1).inv (((((tensoringRight (ModuleCat.{u} A)).obj (ModuleCat.of A (A ⧸
                J))).mapHomologicalComplex (ComplexShape.down ℕ)).obj G.complex).homologyπ 1 w)))) ∧
      (∀ t : (((Tor' (ModuleCat.{u} R) 1).obj M).obj (ModuleCat.of R (R ⧸ I))), 
        δA (τ t) = θ (δR t)) := by
  classical
  have _ := hg
  have _ := hP
  have _ := hG
  let C := (((tensoringRight (ModuleCat.{u} R)).obj
    (ModuleCat.of R (R ⧸ I))).mapHomologicalComplex (ComplexShape.down ℕ)).obj P.complex
  let D := (((tensoringRight (ModuleCat.{u} A)).obj
    (ModuleCat.of A (A ⧸ J))).mapHomologicalComplex (ComplexShape.down ℕ)).obj G.complex
  let eR := P.isoLeftDerivedObj
    ((tensoringRight (ModuleCat.{u} R)).obj (ModuleCat.of R (R ⧸ I))) 1
  let eA := G.isoLeftDerivedObj
    ((tensoringRight (ModuleCat.{u} A)).obj (ModuleCat.of A (A ⧸ J))) 1
  have hlocal (φ : ∀ n : ℕ, (P.complex.X n) →+ (G.complex.X n))
      (hφ : ∀ (n : ℕ) (r : R) (p : P.complex.X n), φ n (r • p) = f r • φ n p)
      (hdφ : ∀ (n : ℕ) (p : P.complex.X (n + 1)),
        G.complex.d (n + 1) n (φ (n + 1) p) = φ n (P.complex.d (n + 1) n p))
      (hπφ : ∀ p : P.complex.X 0, G.π.f 0 (φ 0 p) = g (P.π.f 0 p))
      (ψ : ((forget₂ (ModuleCat.{u} R) AddCommGrpCat).mapHomologicalComplex
        (ComplexShape.down ℕ)).obj C ⟶
        ((forget₂ (ModuleCat.{u} A) AddCommGrpCat).mapHomologicalComplex
          (ComplexShape.down ℕ)).obj D)
      (hψ : ∀ (n : ℕ) (p : P.complex.X n) (r : R),
        ψ.f n (p ⊗ₜ[R] Ideal.Quotient.mk I r) =
          φ n p ⊗ₜ[A] Ideal.Quotient.mk J (f r))
      (z : C.cycles 1) (w : D.cycles 1)
      (heq : ψ.f 1 (C.iCycles 1 z) = D.iCycles 1 w) :
      δA (eA.inv (D.homologyπ 1 w)) = θ (δR (eR.inv (C.homologyπ 1 z))) := by
    obtain ⟨y, k, a, p, hy, hdy⟩ := exists_quotient_cycle_lift I M P z
    let b : Fin k → J := fun j ↦ ⟨f (a j), by
      rw [hJ]
      exact Ideal.mem_map_of_mem f (a j).property⟩
    have hw : D.iCycles 1 w = φ 1 y ⊗ₜ[A] (1 : A ⧸ J) := by
      rw [← heq, hy]
      simpa only [map_one] using hψ 1 y 1
    have hd : G.complex.d 1 0 (φ 1 y) = ∑ j, (b j : A) • φ 0 (p j) := by
      rw [hdφ 0 y, hdy, map_sum]
      exact Finset.sum_congr rfl (fun j _ ↦ hφ 0 (a j) (p j))
    rw [hformulaA w (φ 1 y) k b (fun j ↦ φ 0 (p j)) hw hd,
      hformulaR z y k a p hy hdy, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [hθ (a j) (P.π.f 0 (p j)) (b j) rfl, hπφ]
  obtain ⟨ψ₀, hψ₀, hcycles₀⟩ :=
    exists_quotient_tensor_comparison f I J hJ M N P G φ₀ hφ₀ hdφ₀
  have hrange : ∀ t, ∃ v, δA v = θ (δR t) := by
    intro t
    obtain ⟨z, hz⟩ := (epi_iff_surjective (C.homologyπ 1)).mp inferInstance (eR.hom t)
    have ht : eR.inv (C.homologyπ 1 z) = t := by
      rw [hz]
      exact ConcreteCategory.congr_hom eR.hom_inv_id t
    obtain ⟨w, hw⟩ := hcycles₀ z
    refine ⟨eA.inv (D.homologyπ 1 w), ?_⟩
    rw [← ht]
    exact hlocal φ₀ hφ₀ hdφ₀ hπφ₀ ψ₀ hψ₀ z w hw
  let τ : (((Tor' (ModuleCat.{u} R) 1).obj M).obj (ModuleCat.of R (R ⧸ I))) →+
      (((Tor' (ModuleCat.{u} A) 1).obj N).obj (ModuleCat.of A (A ⧸ J))) :=
    { toFun := fun t ↦ (hrange t).choose
      map_zero' := by
        apply hδA
        simpa only [map_zero] using (hrange 0).choose_spec
      map_add' := by
        intro x y
        apply hδA
        rw [(hrange (x + y)).choose_spec, map_add, map_add, map_add,
          (hrange x).choose_spec, (hrange y).choose_spec] }
  have hcomm : ∀ t, δA (τ t) = θ (δR t) := fun t ↦ (hrange t).choose_spec
  refine ⟨τ, ?_, hcomm⟩
  intro φ hφ hdφ hπφ
  obtain ⟨ψ, hψ, _⟩ := exists_quotient_tensor_comparison f I J hJ M N P G φ hφ hdφ
  refine ⟨ψ, hψ, ?_⟩
  intro z w heq
  apply hδA
  rw [hcomm]
  exact (hlocal φ hφ hdφ hπφ ψ hψ z w heq).symm

end ModuleCat
