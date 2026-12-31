import Mathlib.LinearAlgebra.RootSystem.GeckConstruction.Relations
import Mathlib.LinearAlgebra.StdBasis
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.ChevalleyAllTypes.RootStrings

noncomputable section
namespace LanglandsGroups.ChevalleyAllTypes.Integral

open RootPairing.GeckConstruction

variable {ι M N : Type*} [Fintype ι] [DecidableEq ι]
  [AddCommGroup M] [Module ℤ M] [AddCommGroup N] [Module ℤ N]
  {P : RootPairing ι ℤ M N} [P.IsCrystallographic] (b : P.Base)

/-- The Geck operator algebra generated over ℤ by h, e, f. -/
abbrev operators := lieAlgebra b

/-- The underlying representation lattice has one basis vector per simple
coroot and one per root. -/
def latticeBasis : Module.Basis (b.support ⊕ ι) ℤ (b.support ⊕ ι → ℤ) :=
  Pi.basisFun ℤ _

theorem jacobi (x y z : operators b) :
    ⁅x, ⁅y,z⁆⁆ + ⁅y, ⁅z,x⁆⁆ + ⁅z, ⁅x,y⁆⁆ = 0 := lie_jacobi x y z

local instance (priority := 100) {A : Type*} [Ring A] : LieRing A := LieRing.ofAssociativeRing

theorem simple_sl₂ [P.IsReduced] (i : b.support) :
    IsSl2Triple (h i) (e i) (f i) := isSl2Triple i

theorem string_action [P.IsReduced] (i : b.support) (j k : ι)
    (hk : P.root k = P.root i + P.root j) :
    ∃ m : ℤ, 1 ≤ m ∧ m ≤ 3 ∧ m = (P.chainBotCoeff i j : ℤ) + 1 ∧
      ⁅e i, latticeBasis b (.inr j)⁆ = m • latticeBasis b (.inr k) := by
  have hm := string_triangle P i j ⟨k,hk⟩
  dsimp only at hm
  refine ⟨_,by omega,by omega,rfl,?_⟩
  simpa only [latticeBasis, Pi.basisFun_apply, v] using e_lie_v_ne (b := b) hk

end LanglandsGroups.ChevalleyAllTypes.Integral
