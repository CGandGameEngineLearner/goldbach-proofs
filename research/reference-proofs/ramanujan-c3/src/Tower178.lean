import NoSplit178
namespace ResearchSupport.Defs.Ramanujan.C3.Annulus
open Filter Topology
noncomputable section
variable {R : Type} [NormedCommRing R]

structure Tower (R : Type) [NormedCommRing R] where
  I : Type
  S : I → Subring R
  dense : Dense (⋃ i, (S i : Set R))
  K : I → Type
  [field : ∀ i, Field (K i)]
  chart : ∀ i, Chart (K i) R
  approx : ∀ i, (S i : Set R) = closure {x : R | ∃ p n, (chart i).eval p n = x}

theorem Tower.trivial (T : Tower R) (e : R) (he : IsIdempotentElem e) :
    e = 0 ∨ e = 1 := by
  have hc (i : T.I) : IsClosed (T.S i : Set R) := by
    rw [T.approx]
    exact isClosed_closure
  obtain ⟨i,hi⟩ := idempotent_descends T.S hc T.dense e he
  let _ := T.field i
  apply (T.chart i).trivial e he
  rw [← T.approx]
  exact hi
#print axioms Tower.trivial
