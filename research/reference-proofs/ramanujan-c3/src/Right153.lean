import Invert153
namespace ResearchSupport.Defs.Ramanujan.C3.JointSelection
open Module MeasureTheory Set
open scoped ENNReal
noncomputable section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {K : Subgroup G} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

variable [SecondCountableTopology (ModCenter G)] [T2Space (ModCenter G)]
  [LocallyCompactSpace (ModCenter G)]
open GroupModel

theorem right_square {π : G →* End ℂ V} (h : SquareIntegrableModCenter π) (x : V) :
    letI : MeasurableSpace (ModCenter G) := borel _
    ∃ (μ : Measure (ModCenter G)) (_ : μ.IsHaarMeasure) (c : ModCenter G → ℝ),
      (∀ g : G, c ↑g = ‖diagonal π x g‖) ∧ MemLp c 2 μ.inv ∧
      (∀ a : ModCenter G, MemLp (fun q => c (q*a)) 2 μ.inv ∧
        eLpNorm (fun q => c (q*a)) 2 μ.inv = eLpNorm c 2 μ.inv) ∧
      ∀ K' : Subgroup G, IsOpen (K' : Set G) → ∀ (E : Type) [NormedAddCommGroup E]
        [InnerProductSpace ℂ E] (R : Translation G E),
      L2Norm R μ.inv → ∀ f, R.eval f = diagonal π x → ∀ b : Finset G → E,
      (∀ s, R.eval (b s) = cut K' s (diagonal π x)) → f ∈ closure (Set.range b) := by
  let : MeasurableSpace (ModCenter G) := borel _
  let : BorelSpace (ModCenter G) := ⟨rfl⟩
  obtain ⟨had,μ,hμ,hc⟩ := h
  obtain ⟨c,he,hm⟩ := hc x x
  have hi := diagonal_inv_mem had.2.2.1 x he hm
  refine ⟨μ,hμ,c,diagonal_read x he,hi,?_,?_⟩
  · intro a
    have hp := measurePreserving_mul_right μ.inv a
    exact ⟨hi.comp_measurePreserving hp,eLpNorm_comp_measurePreserving hi.aestronglyMeasurable hp⟩
  · intro K' ho' E _ _ R hr f hf b hb
    apply realized_closure ho' R hr hi _ b
    · rw [hf];exact hb
    · rw [hf];exact diagonal_read x he

#print axioms right_square
