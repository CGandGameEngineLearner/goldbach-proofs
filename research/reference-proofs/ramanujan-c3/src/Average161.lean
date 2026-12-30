import Polynomial161
namespace ResearchSupport.Defs.Ramanujan.C3.JointSelection
open Module Filter Topology Set
open scoped Classical
noncomputable section
variable {r : ℕ} {I J W : Type} [Fintype W]

variable [Group W]
namespace WeylAction
variable (P : WeylAction r W)

def total : (SatTorus r → ℂ) →ₗ[ℂ] (SatTorus r → ℂ) where
  toFun f x := ∑ w, f (P.act w x)
  map_add' _ _ := by funext; simp [Finset.sum_add_distrib]
  map_smul' _ _ := by funext; simp [Finset.mul_sum]

def orbitSum (a : Lattice r) := P.total (powerFn a)

theorem test_mem (h : P.MonomialAction) (y : SatTorus r) (f : Dual ℂ (SpaceVec r))
    {S : Submodule ℂ (SatTorus r → ℂ)} (hs : ∀ a, P.orbitSum a ∈ S) :
    P.test y f ∈ S := by
  have hm : laurent r ≤ S.comap P.total := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    exact hs a
  have ht : P.total (P.test y f) ∈ S := hm (P.test_laurent h y f)
  have he : P.total (P.test y f) = (Fintype.card W : ℂ) • P.test y f := by
    funext x
    change (∑ w, P.test y f (P.act w x)) = _
    simp [P.test_inv]
  rw [he] at ht
  have hn : (Fintype.card W : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simpa only [inv_smul_smul₀ hn] using S.smul_mem (Fintype.card W : ℂ)⁻¹ ht

#print axioms test_mem
