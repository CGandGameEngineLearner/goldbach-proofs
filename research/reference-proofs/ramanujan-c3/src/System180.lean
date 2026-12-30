import Descend180
namespace ResearchSupport.Defs.Ramanujan.C3.Annulus
open Polynomial
noncomputable section
variable {K : Type} [NormedField K]
variable [IsUltrametricDist K]
local notation "ν" => NormedField.toAbsoluteValue K

open BoundedContinuousFunction
variable [CompleteSpace K] [IsAlgClosed K] {Y : Type} [TopologicalSpace Y]

structure System (Y K : Type) [TopologicalSpace Y] [NormedField K] where
  I : Type
  [nonempty : Nonempty I]
  k : I → Type
  [field : ∀ i, Field (k i)]
  [finite : ∀ i, Finite (k i)]
  layer : ∀ i, Stage Y (k i) K
  common : ∀ i j, ∃ m, ∀ r, r = i ∨ r = j →
    ∃ φ : LaurentSeries (k r) →+* LaurentSeries (k m),
      ∀ y, (layer r).g y = ((layer m).g y).comp φ

namespace System
attribute [local instance] System.nonempty System.field System.finite
variable (S : System Y K)

def finiteLayer (i : S.I) : Subring (Y →ᵇ K) := (S.layer i).algebra

theorem directed : Directed (· ≤ ·) S.finiteLayer := by
  intro i j
  obtain ⟨m,hm⟩ := S.common i j
  obtain ⟨φ,hφ⟩ := hm i (.inl rfl)
  obtain ⟨ψ,hψ⟩ := hm j (.inr rfl)
  exact ⟨m,(S.layer i).transition (S.layer m) φ hφ,(S.layer j).transition (S.layer m) ψ hψ⟩

def completed : Subring (Y →ᵇ K) := (⨆ i, S.finiteLayer i).topologicalClosure

theorem trivial (f : Y →ᵇ K) (hf : f ∈ S.completed) (he : IsIdempotentElem f) :
    f = 0 ∨ f = 1 := by
  change f ∈ closure ((⨆ i, S.finiteLayer i : Subring (Y →ᵇ K)) : Set (Y →ᵇ K)) at hf
  rw [Subring.coe_iSup_of_directed S.directed] at hf
  obtain ⟨i,hi⟩ := relative_descent S.finiteLayer
    (fun i => ((S.layer i).param.chart (S.layer i).j).closed) f hf he
  exact (S.layer i).criterion f hi he
#print axioms trivial
