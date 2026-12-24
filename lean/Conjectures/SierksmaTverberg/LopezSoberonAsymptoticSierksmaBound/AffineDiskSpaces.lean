import Mathlib

/-
Adapted from Pablo Soberón's formalization of A. Lopez and P. Soberón,
Asymptotically sharp bounds for the number of Tverberg partitions, arXiv:2612.22686.
SPDX-License-Identifier: Apache-2.0
License: https://www.apache.org/licenses/LICENSE-2.0
Source and license at the exact revision:
https://github.com/psoberon-math/asymptotic-sierksma-lean/tree/1709524d166daa31cb7108233faaafb819f62c0e
Each named section corresponds to the source file of that name in AsymptoticSierksma.
Changed module boundaries, library interfaces, selected proofs and instances for
the 4.36 environment. The quantitative prime input is furnished separately by
the public SubfishMediumPnt theorem. Only the affine lower bounds are targeted.
-/

/-! ### AffineDiskSpaces -/
section PortAffineDiskSpaces
/-! The actual Euclidean reduced and fixed targets of the affine cyclic test map. -/


noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- Reduced color arrays, with one zero-sum equation in every coordinate block. -/
def affineEuclideanReducedSpace (C J : Type*) [Fintype C] [Fintype J] :
    Submodule ℝ (EuclideanSpace ℝ (C×J)) := by
  refine ⟨⟨⟨{v | ∀j,∑c,v (c,j)=0}, ?_⟩, ?_⟩, ?_⟩
  · intro u v hu hv j
    simpa only [PiLp.add_apply,Finset.sum_add_distrib,hu j,hv j,add_zero]
  · intro j;simp
  · intro a v hv j
    simpa only [PiLp.smul_apply,smul_eq_mul,← Finset.mul_sum,hv j,mul_zero]

/-- Fixed vectors for translation of the moving colors. Fixed colors are
indexed by F; the moving coordinates are constant, and every block has sum zero. -/
def affineEuclideanFixedSpace (C F J : Type*) [Fintype C] [Fintype F] [Fintype J] :
    Submodule ℝ (EuclideanSpace ℝ ((C⊕F)×J)) := by
  refine ⟨⟨⟨{v | (∀j,∑c,v (c,j)=0) ∧ ∀a b j,v (Sum.inl a,j)=v (Sum.inl b,j)}, ?_⟩, ?_⟩, ?_⟩
  · intro u v hu hv
    constructor
    · intro j
      simpa only [PiLp.add_apply,Finset.sum_add_distrib,hu.1 j,hv.1 j,add_zero]
    · intro a b j
      simp only [PiLp.add_apply,hu.2 a b j,hv.2 a b j]
  · constructor <;> intros <;> simp
  · intro a v hv
    constructor
    · intro j
      simpa only [PiLp.smul_apply,smul_eq_mul,← Finset.mul_sum,hv.1 j,mul_zero]
    · intro b c j
      simp only [PiLp.smul_apply,hv.2 b c j]

end AsymptoticSierksma
end
end PortAffineDiskSpaces
