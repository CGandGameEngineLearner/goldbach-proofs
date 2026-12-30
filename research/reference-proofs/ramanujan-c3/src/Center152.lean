import Realize152
namespace ResearchSupport.Defs.Ramanujan.C3.JointSelection
open Module MeasureTheory Set
open scoped ENNReal
noncomputable section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {K : Subgroup G} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

open scoped InnerProductSpace
def diagonal (π : G →* End ℂ V) (x : V) (g : G) := ⟪x,π g x⟫_ℂ

variable [SecondCountableTopology (ModCenter G)] [T2Space (ModCenter G)]
  [LocallyCompactSpace (ModCenter G)]

theorem square_diagonal {π : G →* End ℂ V} (h : SquareIntegrableModCenter π) :
    letI : MeasurableSpace (ModCenter G) := borel _
    ∃ (μ : Measure (ModCenter G)) (_ : μ.IsHaarMeasure) (x : V) (K : Subgroup G),
      x ≠ 0 ∧ IsOpen (K : Set G) ∧ (∀ a ∈ K, π a x = x) ∧
      ∀ K' : Subgroup G, IsOpen (K' : Set G) → ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] (R : Translation G E),
      L2Norm R μ → ∀ f, R.eval f = diagonal π x → ∀ b : Finset G → E,
      (∀ s, R.eval (b s) = cut K' s (diagonal π x)) → f ∈ closure (Set.range b) := by
  let : MeasurableSpace (ModCenter G) := borel _
  let : BorelSpace (ModCenter G) := ⟨rfl⟩
  obtain ⟨had,μ,hμ,hc⟩ := h
  have : Nontrivial V := had.1.1
  obtain ⟨x,hx⟩ := exists_ne (0 : V)
  let K := UnitaryTransport.stabilizer π x
  have ho : IsOpen (K : Set G) := had.2.1 x
  refine ⟨μ,hμ,x,K,hx,ho,fun _ ha => ha,?_⟩
  intro K' ho' E _ _ R hr f hf b hb
  obtain ⟨c,he,hm⟩ := hc x x
  apply realized_closure ho' R hr hm _ b
  · rw [hf];exact hb
  · rw [hf];exact diagonal_read x he

#print axioms square_diagonal
