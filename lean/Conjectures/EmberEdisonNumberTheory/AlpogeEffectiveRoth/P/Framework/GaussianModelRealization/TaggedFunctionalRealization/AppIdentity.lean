module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.TaggedFunctionalRealization.TagPreorder
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.Matrix2

@[expose] public section

open Matrix Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.PreorderBlockTheory
open SubmoduleSystem SubmoduleSystem.Sub

variable {M N : SubmoduleSystem.{0} ℚ} {ι ι' κ μ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype μ]

theorem mulIdentity_217 (p : Matrix κ μ ℚ) (q : Matrix μ ι ℚ) (U : ι → M.Sub Unit) : (detNeZero_2 q U).map p = detNeZero_2 (p * q) U := by
  unfold detNeZero_2
  rw [Finset.apply_sup_eq_sup_comp (Sub.map p) (Sub.subDirectSumSubmodules p) (Sub.subEqBot_2 p)]
  refine Finset.sup_congr rfl fun i _ => ?_
  exact Sub.hIdentity p _ (U i)

theorem matrixIdentity_68 (q : Matrix μ ι ℚ) (q' : Matrix μ ι' ℚ) (U : ι → M.Sub Unit) (U' : ι' → M.Sub Unit) :
    detNeZero_2 (fromCols q q') (Sum.elim U U') = detNeZero_2 q U ⊔ detNeZero_2 q' U' := by
  unfold detNeZero_2
  rw [← Finset.univ_disjSum_univ, Finset.sup_disjSum]
  rfl

theorem matrixIdentity_65 [DecidableEq κ] (K : κ → M.Sub Unit) :
    detNeZero_2 (1 : Matrix κ κ ℚ) K = mvPolynomialIffEval (1 : Matrix κ κ ℚ) K := by
  refine le_antisymm (Finset.sup_le fun i _ => Finset.le_inf fun k _ => ?_) ?_
  · rintro _ ⟨x, hx, rfl⟩
    change (fun _ => ∑ m, (1 : Matrix κ κ ℚ) k m • ∑ u, (1 : Matrix κ κ ℚ) m i • x u) ∈ (K k).1
    by_cases h : k = i
    · subst h
      simpa [Matrix.one_apply] using hx
    · convert (K k).1.zero_mem using 1
      funext
      simp [Matrix.one_apply, h]
  · refine univLeB (fun k => of fun _ m => (1 : Matrix κ κ ℚ) k m)
      (fun k => of fun m _ => (1 : Matrix κ κ ℚ) m k) ?_
      fun k => Finset.le_sup (f := fun i => Sub.columnImage (fun m => (1 : Matrix κ κ ℚ) m i) (K i)) (mem_univ k)
    ext k l
    simp [Matrix.sum_apply, Matrix.mul_apply, Matrix.one_apply]

theorem comapSubmoduleEqMul (p : Matrix κ μ ℚ) (q : Matrix μ ι ℚ) (K : κ → M.Sub Unit) :
    (mvPolynomialIffEval p K).comap q = mvPolynomialIffEval (p * q) K := by
  unfold mvPolynomialIffEval
  rw [Finset.apply_inf_eq_inf_comp (Sub.comap q) (Sub.comapSubmoduleIdentity_3 q) (Sub.subEqTop_2 q)]
  refine Finset.inf_congr rfl fun i _ => ?_
  exact Sub.comapEqV _ q (K i)

theorem appIdentity_30 (φ : M.Hom N) (q : Matrix μ ι ℚ) (U : ι → M.Sub Unit) :
    φ.app μ (detNeZero_2 q U) = detNeZero_2 q (φ.app Unit ∘ U) := by
  unfold detNeZero_2
  rw [map_finset_sup]
  exact Finset.sup_congr rfl fun i _ => φ.app_map _ _

theorem appIdentity_24 (φ : M.Hom N) (p : Matrix κ μ ℚ) (K : κ → M.Sub Unit) :
    φ.app μ (mvPolynomialIffEval p K) = mvPolynomialIffEval p (φ.app Unit ∘ K) := by
  unfold mvPolynomialIffEval
  rw [map_finset_inf]
  exact Finset.inf_congr rfl fun i _ => φ.app_comap _ _

end ArithmeticProofFramework.FlatRealization.PreorderBlockTheory
