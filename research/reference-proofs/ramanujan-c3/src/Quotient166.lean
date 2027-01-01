import Axes166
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

variable {d : ℕ} {p : Lattice r →ₗ[ℤ] Lattice d}
theorem quotient_action (H : C.QuotientAction p) :
    P.MonomialAction ∧ P.EffectiveModulo p := by
  constructor
  · intro w i
    obtain ⟨z,hz⟩ := H.lift w (axis164 i)
    exact ⟨_,_,coordinate w i _ z hz⟩
  · intro w hw
    have hn : ∃ i, p (H.mat w (axis164 i)) ≠ p (axis164 i) := by
      by_contra! e
      apply hw
      apply H.faithful
      apply (Pi.basisFun ℤ (Fin r)).ext
      intro i
      exact e i
    obtain ⟨i,hi⟩ := hn
    obtain ⟨z,hz⟩ := H.lift w (axis164 i)
    exact ⟨i,_,_,coordinate w i _ z hz,hi⟩

end Chamber
variable {d : ℕ}
def WeightData (p : Lattice r →ₗ[ℤ] Lattice d) : Prop :=
  ∃ C : A.Chamber P, Nonempty C.Tests ∧ Nonempty (C.QuotientAction p)

theorem weight_data [Fintype W] {p : Lattice r →ₗ[ℤ] Lattice d} (h : A.WeightData P p) :
    P.MonomialAction ∧ A.CartanBound P ∧ P.EffectiveModulo p := by
  obtain ⟨C,T,⟨H⟩⟩ := h
  obtain ⟨hm,he⟩ := Chamber.quotient_action H
  exact ⟨hm,A.cartan_of_weights P ⟨C,T⟩,he⟩
#print axioms weight_data
