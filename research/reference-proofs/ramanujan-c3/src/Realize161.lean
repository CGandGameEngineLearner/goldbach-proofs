import Cartan161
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
variable (A : Iw F G) [TopologicalSpace G] [IsTopologicalGroup G]
  (ho : IsOpen (A.K : Set G)) (hc : IsCompact (A.K : Set G))

variable [IsTopologicalGroup N] [MeasurableSpace N] [BorelSpace N]
  (μ : Measure N) [μ.IsHaarMeasure] {W : Type} [Fintype W] [Group W] (P : WeylAction r W)


theorem realize_tests (hm : P.MonomialAction) (h : A.CartanBound P)
    (hs : A.Symmetric ho hc μ P) (y : SatTorus r) :
    ∃ b : ↥(WeylAction.probes r W) → A.bi, ∀ f ∈ WeylAction.probes r W,
      ∃ j ∈ Finset.univ, A.transform (A.fromBatch b) μ j = P.test y f := by
  have ht := A.triangular ho hc μ P h hs
  have hn : ∀ j : ↥(WeylAction.probes r W), ∃ k : A.bi, A.sphericalMap μ k = P.test y j.val :=
    fun j => P.test_mem hm y j.val (P.span_orbits ht)
  choose b hb using hn
  refine ⟨b,?_⟩
  intro f hf
  refine ⟨⟨f,hf⟩,Finset.mem_univ _,?_⟩
  rw [A.batch_transform,hb]

#print axioms realize_tests
