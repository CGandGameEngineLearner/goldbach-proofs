import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.Euler

namespace LanglandsBCKit.LocalInterfaces

/-! The drop from the full dimension to inertia invariants in the
kernel of monodromy includes the Steinberg correction. A natural-valued
Swan input must be justified on the actual arithmetic filtration. -/

noncomputable section
namespace LanglandsBCLocal.Weil

variable {W V : Type*} [Group W] [TopologicalSpace W]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {d : W →* Multiplicative ℤ} {φ : W} {q : ℕ}

def cycleRank : Classes d φ q V → ℕ :=
  Quotient.lift (fun D : Parameter d φ q V => Module.finrank ℂ D.cycles) (by
    intro D E h
    obtain ⟨e, he⟩ := h
    exact (e.toLinearEquiv.ofSubmodules D.cycles E.cycles
      (Parameter.mapCycles e he)).finrank_eq)

theorem cycleRankLe (X : Classes d φ q V) : cycleRank X ≤ Module.finrank ℂ V := by
  induction X using Quotient.inductionOn with
  | _ D => exact D.cycles.finrank_le

def conductor (swan : Classes d φ q V → ℕ) (X : Classes d φ q V) : ℕ :=
  swan X + (Module.finrank ℂ V - cycleRank X)

theorem conductorBalance (swan : Classes d φ q V → ℕ) (X : Classes d φ q V) :
    conductor swan X + cycleRank X = swan X + Module.finrank ℂ V := by
  rw [conductor, add_assoc, Nat.sub_add_cancel (cycleRankLe X)]

omit [FiniteDimensional ℂ V] in
theorem noMonodromyLoss {D : Parameter d φ q V} (h : D.monodromy = 0) :
    D.cycles = Representation.invariants (D.rep.comp d.ker.subtype) := by
  rw [Parameter.cycles, h, LinearMap.ker_zero, inf_top_eq]

end LanglandsBCLocal.Weil
end

end LanglandsBCKit.LocalInterfaces
