import Center164
namespace ResearchSupport.Defs.Ramanujan.C3.JointSelection
open Module Filter Topology Set
open scoped Classical
noncomputable section
variable {r : ℕ} {I J W : Type} [Fintype W]


variable {m : ℕ} [Group W]
namespace WeylAction
variable (P : WeylAction r W) (D : Lattice r →ₗ[ℤ] Lattice m)

theorem select_center (he : P.EffectiveModulo D) (ω : LinearMap.ker D →+ Additive Circle) :
    ∃ y, P.Regular y ∧ dualStar y = y ∧
      ∀ a : LinearMap.ker D, monomial y a.val = ((ω a).toMul : ℂ) := by
  obtain ⟨t,ht⟩ := extend_center D ω
  obtain ⟨y,_,hr,hu,hc⟩ := P.regular_slice t D he (u := 1) univ_mem
  exact ⟨y,hr,hu,fun a => (hc _ a.property).trans (ht a)⟩
#print axioms select_center
