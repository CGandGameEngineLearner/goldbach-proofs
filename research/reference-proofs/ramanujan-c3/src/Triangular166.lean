import Spanning166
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

variable {W : Type} [Group W] (P : WeylAction r W)

namespace Chamber
variable {A P} {C : A.Chamber P}

theorem Tests.descend (T : C.Tests) (a : Lattice r) (q : G ⧸ A.K) (hq : q ∈ A.double a) :
    C.rep (A.degree q) (A.parts q.out).z = C.rep a 1 ∨ T.height (A.degree q) < T.height a := by
  obtain ⟨k,l,h⟩ := A.decompose_double a q hq
  have he (i) := (T.gauge i).width_comparison (a := a) (b := A.degree q)
    (z := (A.parts q.out).z) (n := (A.parts q.out).n) (k := k) (l := l) h
  by_cases hl : T.height (A.degree q) < T.height a
  · exact Or.inr hl
  left
  apply T.determine
  intro i
  apply (he i).2
  exact (he i).1.eq_or_lt.resolve_right fun hi =>
    hl (Finset.sum_lt_sum (fun j _ => (he j).1) ⟨i,Finset.mem_univ _,hi⟩)

end Chamber

def IntegralWeights : Prop := ∃ C : A.Chamber P, Nonempty C.Tests

theorem cartan_of_weights [Fintype W] (h : A.IntegralWeights P) : A.CartanBound P := by
  obtain ⟨C,⟨T⟩⟩ := h
  refine ⟨T.height,fun a q hq => ?_⟩
  rcases T.descend a q hq with e|lt
  · exact Or.inl (C.orbit_of_rep a _ _ e)
  · exact Or.inr lt
#print axioms cartan_of_weights
