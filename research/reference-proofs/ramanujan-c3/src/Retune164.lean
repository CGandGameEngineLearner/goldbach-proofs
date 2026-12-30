import Tune164
namespace ResearchSupport.Defs.Ramanujan.C3.JointSelection
open Module Filter Topology
noncomputable section
variable {r : ℕ} {I J : Type}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open MeasureTheory Set
open scoped ENNReal InnerProductSpace Classical
variable {Q N : Type} [Group N]

variable [TopologicalSpace N]

variable {G : Type} [Group G] {F : Horosphere r N}

namespace Iw
variable (A : Iw F G)

variable (y : SatTorus r) (hu : dualStar y = y)
theorem retune_parts (g : G) :
    ((A.retune y hu).parts g).a = (A.parts g).a ∧
    (A.retune y hu).χ ((A.retune y hu).parts g).z = A.χ (A.parts g).z := by
  let B := A.retune y hu
  obtain ⟨h,e⟩ := B.spec (n := (A.parts g).n) (a := (A.parts g).a)
    (z := (A.parts g).z) (k := (A.parts g).k) (A.parts g).eq
  exact ⟨congrArg Sigma.fst h,e⟩

variable {W : Type} [Fintype W] [Group W] (P : WeylAction r W)
theorem retune_cartan (h : A.CartanBound P) : (A.retune y hu).CartanBound P := by
  obtain ⟨ht,h⟩ := h
  refine ⟨ht,fun a q hq => ?_⟩
  obtain ⟨e,f⟩ := A.retune_parts y hu q.out
  unfold twist degree
  rw [e,f]
  exact h a q hq

variable [IsTopologicalGroup N] [MeasurableSpace N] [BorelSpace N]
  (μ : Measure N) [μ.IsHaarMeasure]
theorem retune_map (b : A.bi) :
    (A.retune y hu).sphericalMap μ b = A.sphericalMap μ b := by
  have he : (A.retune y hu).term μ = A.term μ := by
    funext q x
    obtain ⟨e,f⟩ := A.retune_parts y hu q.out
    unfold term
    rw [e,f]
    rfl
  change Finsupp.linearCombination ℂ ((A.retune y hu).term μ) b.val = _
  rw [he]
  rfl
#print axioms retune_cartan
#print axioms retune_map
