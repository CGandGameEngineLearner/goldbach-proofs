import Expansion156
namespace ResearchSupport.Defs.Ramanujan.C3.JointSelection
open Module Filter Topology
noncomputable section
variable {r : ℕ} {I J : Type}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open MeasureTheory Set
open scoped ENNReal InnerProductSpace Classical
variable {Q N : Type} [Group N] [MeasurableSpace N]

def PacketData (s : Finset I) (U : I → End ℂ E) (d : I → ℂ) (P : E → Prop) : Prop :=
  ∃ (r : ℕ) (N Q : Type) (_ : Group N) (_ : MeasurableSpace N) (_ : TopologicalSpace N)
    (C : Chart r N Q E) (X : Exhaust C), Nonempty (Expansion C s U d) ∧
    ∀ᶠ m in atTop, ∀ᶠ k in atTop, P (C.packet (X.H k) (cube r m))

theorem packets_to_boxes {s : Finset I} {U : I → End ℂ E} {d : I → ℂ} {P : E → Prop}
    (h : PacketData s U d P) : Nonempty (BoxData s U d P) := by
  obtain ⟨r,N,Q,_,_,_,C,X,⟨D⟩,hp⟩ := h
  obtain ⟨B,hB⟩ := D.bounded
  refine ⟨⟨r,D.J,D.t,D.w,D.u,D.value,B,hB,?_⟩⟩
  filter_upwards [hp] with m hm
  obtain ⟨k,hk,hf,hu⟩ := (hm.and ((X.fits (cube r m)).and (D.shift X m))).exists
  have hfin : C.μ (X.H k) ≠ ∞ := by
    intro he
    have ht := X.mass k
    rw [Measure.real,he,ENNReal.toReal_top] at ht
    exact lt_irrefl _ ht
  exact ⟨C.slice (X.H k),_,X.mass k,C.flat _ hf hfin,hk,fun i hi =>
    ⟨fun j hj => C.flat _ ((hu i hi).1 j hj) hfin,(hu i hi).2⟩⟩

#print axioms packets_to_boxes
