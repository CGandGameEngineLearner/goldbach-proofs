import Average161
namespace ResearchSupport.Defs.Ramanujan.C3.JointSelection
open Module Filter Topology Set
open scoped Classical
noncomputable section
variable {r : ℕ} {I J W : Type} [Fintype W]

variable [Group W]
namespace WeylAction
variable (P : WeylAction r W)

def lower (ht : Lattice r → ℕ) (a : Lattice r) :=
  Submodule.span ℂ (P.orbitSum '' {b | ht b < ht a})

def Triangular (S : Submodule ℂ (SatTorus r → ℂ)) :=
  ∃ ht : Lattice r → ℕ, ∀ a, ∃ (c : ℂ) (f : SatTorus r → ℂ), c ≠ 0 ∧
    f ∈ P.lower ht a ∧ c • P.orbitSum a + f ∈ S

theorem span_orbits {S : Submodule ℂ (SatTorus r → ℂ)} (h : P.Triangular S) :
    ∀ a, P.orbitSum a ∈ S := by
  obtain ⟨ht,h⟩ := h
  intro a
  induction a using (measure ht).wf.induction with
  | h a ih =>
    obtain ⟨c,f,hc,hf,he⟩ := h a
    have hle : P.lower ht a ≤ S := by
      apply Submodule.span_le.mpr
      rintro _ ⟨b,hb,rfl⟩
      exact ih b hb
    have ht' := S.sub_mem he (hle hf)
    rw [add_sub_cancel_right] at ht'
    simpa only [inv_smul_smul₀ hc] using S.smul_mem c⁻¹ ht'

#print axioms span_orbits
