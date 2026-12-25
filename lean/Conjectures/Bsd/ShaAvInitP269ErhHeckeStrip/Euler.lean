import Conjectures.EmberEdisonNumberTheory.OaiErhArtinContinuation.Artin.Defs
import Conjectures.Bsd.ShaAvInitP269ErhHeckeStrip.ArithLocal2
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ArithPlace
import Mathlib.LinearAlgebra.Charpoly.Basic

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Conjectures.EmberEdisonNumberTheory.OaiErhArtinContinuation.Artin.Euler
in goldbach-proofs at a0ed1e273b, based on OpenAI/math at 0a7d702ba7.
Uses the BSD algebraic closure definition. Unneeded results omitted.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence

open Arith Local

namespace Artin

section
variable {k G : Type} [Field k] [Group G] [TopologicalSpace G]
  (A : Artin k G) (U : Subgroup G)

abbrev invariants : Submodule k A.V := (A.restrict U).ρ.invariants

theorem mem_invariants {x : A.V} :
    x ∈ A.invariants U ↔ ∀ g ∈ U, A.ρ g x = x :=
  ⟨fun h g hg => h ⟨g,hg⟩, fun h g => h g g.prop⟩

def onInvariants (g : G) (hg : g ∈ Subgroup.normalizer U) :
    Module.End k (A.invariants U) :=
  (A.ρ g).restrict (by
    intro x hx
    rw [mem_invariants] at hx ⊢
    intro u hu
    have huv := (Subgroup.mem_normalizer_iff''.mp hg u).mp hu
    calc
      _ = A.ρ (u*g) x := by rw [map_mul, Module.End.mul_apply]
      _ = A.ρ (g * (g⁻¹ * u * g)) x := by simp [← mul_assoc]
      _ = _ := by rw [map_mul, Module.End.mul_apply, hx _ huv])

def eulerWith (g : G) (hg : g ∈ Subgroup.normalizer U) : Polynomial k :=
  (A.onInvariants U g hg).charpoly.reverse

end

variable {K : IntermediateField ℚ ℂ} [NumberField K] {k : Type} [Field k]
  (A : Artin k (GK K)) (v : FinPlace K)

def localPoly : Polynomial k :=
  A.eulerWith (inertiaGroup v) (arithFrob v)
    (decompAt_le_normalizer K _ (arithFrobAt_mem_decompAt K _))

def localRank : ℕ :=
  Module.finrank k (A.invariants (decompGroup v))

end Artin

end OAI.NumberTheory.Transcendence
