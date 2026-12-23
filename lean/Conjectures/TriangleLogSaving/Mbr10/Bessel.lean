import Conjectures.TriangleLogSaving.Mbr10.Spread

/-
SPDX-License-Identifier: Apache-2.0
Proof development for Triangle Log Saving MBR10, December 2026.
Adaptations of Goldbach community proofs are identified at point of use.
Reference lsernau/abc-lean, commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16,
Apache License version 2.0. Complete attribution and license in the entry file.
-/

open Real Filter Finset
open scoped Classical RealInnerProductSpace
noncomputable section
namespace MBR.Rounding

variable {δ d : Type} [Fintype δ] [Fintype d]

def observe (W : δ → V d) : V δ →ₗ[ℝ] V d where
  toFun x := ∑ i, x i • W i
  map_add' x y := by simp [add_smul,sum_add_distrib]
  map_smul' a x := by simp [Finset.smul_sum,smul_smul]

theorem kernel_orthogonal (W : δ → V d) (h : 2*Fintype.card d < Fintype.card δ) :
    ∃ (m : ℕ) (v : Fin m → V δ), Fintype.card δ < 2*m ∧
      Orthonormal ℝ v ∧ ∀ j, ∑ i, v j i • W i = 0 := by
  let L := observe W
  let E := LinearMap.ker L
  let m := Module.finrank ℝ E
  let b := stdOrthonormalBasis ℝ E
  let v (j : Fin m) := (b j : V δ)
  have h₁ := LinearMap.finrank_range_add_finrank_ker L
  have h₂ := Submodule.finrank_le (LinearMap.range L)
  rw [finrank_euclideanSpace] at h₁ h₂
  refine ⟨m,v,?_,?_,?_⟩
  · change Fintype.card δ < 2*Module.finrank ℝ (LinearMap.ker L)
    omega
  · exact ⟨fun j => b.orthonormal.1 j,fun i j hij => b.orthonormal.2 hij⟩
  · intro j
    exact LinearMap.mem_ker.mp (b j).property

theorem matrix_bessel {m : ℕ} {v : Fin m → V δ} (hv : Orthonormal ℝ v)
    (A : δ → δ → ℝ) :
    ∑ j, sumSq (mv A (v j).ofLp) ≤ sizeSq A := by
  unfold sumSq sizeSq
  rw [sum_comm]
  apply sum_le_sum
  intro i _
  have hh := hv.sum_inner_products_le (s:=univ) (vec (A i))
  rw [EuclideanSpace.real_norm_sq_eq] at hh
  simpa only [ip,Real.norm_eq_abs,sq_abs,vec_apply,mv,mul_comm] using hh

theorem sq_entries (A : δ → δ → ℝ) (ha : ∀ i j, |A i j| ≤ 12) :
    sizeSq A ≤ 144*(Fintype.card δ:ℝ)^2 := by
  have h (i j : δ) : (A i j)^2 ≤ 144 := by
    have hh := pow_le_pow_left₀ (abs_nonneg (A i j)) (ha i j) 2
    rw [sq_abs] at hh
    linarith
  have hh := sum_le_sum (s:=univ) (fun i _ => sum_le_sum (s:=univ) (fun j _ => h i j))
  simp only [sum_const,card_univ,nsmul_eq_mul] at hh
  unfold sizeSq
  linarith

theorem low_dir (W : δ → V d) (h : 2*Fintype.card d < Fintype.card δ)
    (A : δ → δ → ℝ) (ha : ∀ i j, |A i j| ≤ 12) :
    ∃ u : δ → ℝ, sumSq u = 1 ∧ (∑ i, u i • W i) = 0 ∧
      |bilinear A u u| ≤ 20*√(Fintype.card δ:ℝ) := by
  obtain ⟨m,v,hm,hv,hw⟩ := kernel_orthogonal W h
  have hm' : (Fintype.card δ:ℝ) < 2*m := by exact_mod_cast hm
  have hd : 0 < (Fintype.card δ:ℝ) := by exact_mod_cast (show 0 < Fintype.card δ by omega)
  have h₁ := (matrix_bessel hv A).trans (sq_entries A ha)
  have h₂ : ∑ j, sumSq (mv A (v j).ofLp) <
      ∑ _j : Fin m, 400*(Fintype.card δ:ℝ) := by
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    nlinarith [mul_lt_mul_of_pos_right hm' hd]
  obtain ⟨j,_,hj⟩ := exists_lt_of_sum_lt h₂
  have hu : sumSq (v j).ofLp = 1 := by
    rw [sumSq,←EuclideanSpace.real_norm_sq_eq,hv.norm_eq_one,one_pow]
  refine ⟨(v j).ofLp,hu,hw j,?_⟩
  have hh := sum_mul_sq_le_sq_mul_sq univ (v j).ofLp (mv A (v j).ofLp)
  change (bilinear A (v j).ofLp (v j).ofLp)^2 ≤
    sumSq (v j).ofLp * sumSq (mv A (v j).ofLp) at hh
  rw [hu,one_mul] at hh
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,sq_sqrt hd.le]
  linarith

end MBR.Rounding
end
