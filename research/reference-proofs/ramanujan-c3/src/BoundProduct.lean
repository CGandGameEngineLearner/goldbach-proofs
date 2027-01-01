import BoundShift
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  {k : Type} [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
  {η : G.group.adelic →* ℂˣ} (d : DualDegreeData k D η) (p : PlaceLift v)


theorem bound_functional {W : Type} (x : W → Fin m → ℂ)
    (h : ∀ i, ∃ R : ℝ, ∀ w, ‖x w i‖ ≤ R) (l : (Fin m → ℂ) →ₗ[ℂ] ℂ) :
    ∃ R : ℝ, ∀ w, ‖l (x w)‖ ≤ R := by
  choose R hR using h
  let b := Pi.basisFun ℂ (Fin m)
  refine ⟨∑ i, R i * ‖l (b i)‖,fun w => ?_⟩
  rw [← b.sum_repr (x w),map_sum]
  apply (norm_sum_le _ _).trans
  refine Finset.sum_le_sum (fun i _ => ?_)
  rw [map_smul,norm_smul]
  exact mul_le_mul_of_nonneg_right (hR i w) (norm_nonneg _)

theorem DualDegreeData.bound_product (x : p.weil → Fin m → ℂ)
    (h : ∀ l : (Fin m → ℂ) →ₗ[ℂ] ℂ, ∃ R : ℝ, ∀ w, ‖l (x w)‖ ≤ R)
    (l : (Fin m → ℂ) →ₗ[ℂ] ℂ) :
    ∃ R : ℝ, ∀ w, ‖l (((d.shift p w)⁻¹).val.val (x w))‖ ≤ R := by
  choose R hR using fun i => h (LinearMap.proj i)
  let b := Pi.basisFun ℂ (Fin m)
  have ht (j) := bound_functional (fun w => ((d.shift p w)⁻¹).val.val (Pi.single j 1))
    (fun i => d.unshift_bound p i j) l
  choose S hS using ht
  refine ⟨∑ i, |R i| * S i,fun w => ?_⟩
  rw [← b.sum_repr (x w),map_sum,map_sum]
  apply (norm_sum_le _ _).trans
  refine Finset.sum_le_sum (fun i _ => ?_)
  rw [map_smul,map_smul,norm_smul]
  exact mul_le_mul ((hR i w).trans (le_abs_self _)) (by simpa [b] using hS i w)
    (norm_nonneg _) (abs_nonneg _)
