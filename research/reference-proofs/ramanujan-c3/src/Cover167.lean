import Evaluate167
namespace ResearchSupport.Defs.Ramanujan.C3.JointSelection
open Module Filter Topology Set
open scoped Classical
noncomputable section
variable {r : ℕ} {I J W : Type} [Fintype W]


variable [Group W]
namespace WeylAction
variable (P : WeylAction r W)

theorem cover_fixed {S : Submodule ℂ (SatTorus r → ℂ)} (h : P.Triangular S)
    (g : P.fixedRing) : g.val.val ∈ S := by
  have hm : laurent r ≤ S.comap P.total := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    exact P.span_orbits h a
  have ht : P.total g.val.val ∈ S := hm g.val.property
  have he : P.total g.val.val = (Fintype.card W : ℂ) • g.val.val := by
    funext x
    change (∑ w, g.val.val (P.act w x)) = _
    have hi (w) : g.val.val (P.act w x) = g.val.val x := g.property w x
    simp [hi]
  rw [he] at ht
  have hn : (Fintype.card W : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simpa only [inv_smul_smul₀ hn] using S.smul_mem (Fintype.card W : ℂ)⁻¹ ht
#print axioms cover_fixed
