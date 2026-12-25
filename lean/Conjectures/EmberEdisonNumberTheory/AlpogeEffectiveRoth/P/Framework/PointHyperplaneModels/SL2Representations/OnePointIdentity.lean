module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SL2Representations.IsMaxOrderIndexSet

@[expose] public section

open Polynomial
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.NatDegreeCMulLeOnePointTheory

variable {k k' : Type} [Field k] [Field k'] (φ : k →+* k')

theorem onePointEq (f g : k[X]) : maxNatDegree (f.map φ) (g.map φ) = maxNatDegree f g := by
  simp [maxNatDegree]

theorem elimVAddIdentity (l : OnePoint k) (f g : k[X]) : elimVAdd (l.map φ) (f.map φ) (g.map φ) = (elimVAdd l f g).map φ := by
  cases l <;> simp [elimVAdd]

theorem vAddIdentity_7 (b : OnePoint k) (D : ℕ) (q : k[X]) : vAdd (b.map φ) D (q.map φ) = vAdd b D q := by
  cases b
  · simp [vAdd]
  · exact (eq_rootMultiplicity_map φ.injective _).symm

theorem stepBoundIdentity_2 (a : ℕ) (b l : OnePoint k) (f g : k[X]) :
    stepBoundInProof_2 a (b.map φ) (l.map φ) (f.map φ) (g.map φ) = stepBoundInProof_2 a b l f g := by
  by_cases h₀ : elimVAdd l f g = 0 <;> simp [stepBoundInProof_2, onePointEq, elimVAddIdentity, vAddIdentity_7, h₀]

theorem algebraMapEqBaseChange (x y : k) : matrixIdentity_3 (φ x) (φ y) = (matrixIdentity_3 x y).map φ := by
  by_cases hx : x = 0 <;> simp [matrixIdentity_3, hx]

theorem onePointIdentity_12 (f g : k[X]) (s : OnePoint k) :
    onePoint_4 (f.map φ) (g.map φ) (s.map φ) = (onePoint_4 f g s).map φ := by
  cases s <;> simp [onePoint_4, onePointEq, algebraMapEqBaseChange]

end ArithmeticProofFramework.ResidueGeometry.NatDegreeCMulLeOnePointTheory
