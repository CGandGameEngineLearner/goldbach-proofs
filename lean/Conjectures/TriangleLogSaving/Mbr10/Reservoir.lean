import Conjectures.TriangleLogSaving.Mbr10.Interior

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
namespace MBR

abbrev V (d : Type) := EuclideanSpace ℝ d

def vec {d : Type} (x : d → ℝ) : V d := WithLp.toLp 2 x

@[simp] theorem vec_apply {d : Type} (x : d → ℝ) (i : d) : vec x i = x i := rfl

theorem ip {d : Type} [Fintype d] (x y : V d) : ⟪x,y⟫ = ∑ i, x i*y i := by
  rw [PiLp.inner_apply]
  simp [RCLike.inner_apply, mul_comm]

theorem v_sum {d ι : Type} [Fintype d] (s : Finset ι) (x : ι → V d) (i : d) :
    (∑ j ∈ s, x j) i = ∑ j ∈ s, x j i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih => rw [sum_insert hj,sum_insert hj,PiLp.add_apply,ih]

theorem greedy_aux {d : Type} [Fintype d] (x v : V d) {r : ℝ} (hr : |r| ≤ 1)
    (h : r * ⟪x,v⟫ ≤ 0) : ‖x + r • v‖^2 ≤ ‖x‖^2 + ‖v‖^2 := by
  rw [norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow]
  have : |r|^2 ≤ 1 := by nlinarith [abs_nonneg r]
  linarith [mul_le_mul_of_nonneg_right this (sq_nonneg ‖v‖)]

theorem greedy {d ι : Type} [Fintype d] (S : Finset ι) (v : ι → V d)
    {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    ∃ R : Finset ι, R ⊆ S ∧
    ‖(∑ i ∈ R, v i) - p • ∑ i ∈ S, v i‖^2 ≤ ∑ i ∈ S, ‖v i‖^2 := by
  induction S using Finset.induction_on with
  | empty => exact ⟨∅,by simp⟩
  | @insert i S hi ih =>
    obtain ⟨R,hR,h⟩ := ih
    let x := (∑ j ∈ R, v j) - p • ∑ j ∈ S, v j
    have hx : ‖x‖^2 + ‖v i‖^2 ≤ ∑ j ∈ insert i S, ‖v j‖^2 := by
      rw [sum_insert hi,add_comm]
      exact add_le_add_right h _
    rcases le_total 0 ⟪x,v i⟫ with h0|h0
    · refine ⟨R,hR.trans (subset_insert _ _),?_⟩
      rw [sum_insert hi,smul_add,add_comm (p • v i),←sub_sub,sub_eq_add_neg _ (p • v i),
        ←neg_smul]
      exact (greedy_aux x (v i) (r:=-p) (by rw [abs_neg,abs_of_nonneg hp]; exact hp')
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) h0)).trans hx
    · refine ⟨insert i R,insert_subset_insert i hR,?_⟩
      have hir : i ∉ R := fun hj => hi (hR hj)
      rw [sum_insert hir,sum_insert hi,smul_add,add_comm (v i),add_comm (p • v i),add_sub_add_comm,
        ←one_smul ℝ (v i),smul_smul,mul_one,←sub_smul]
      exact (greedy_aux x (v i) (r:=1-p) (by rw [abs_le]; constructor <;> linarith)
        (mul_nonpos_of_nonneg_of_nonpos (by linarith) h0)).trans hx

variable {d : Type} [Fintype d]

def lifted (a : ℝ) (v : V d) : V (Option (d × d)) :=
  vec (fun q => match q with
  | none => a
  | some (i,j) => v i * v j)

theorem lifted_inner (a b : ℝ) (x y : V d) :
    ⟪lifted a x,lifted b y⟫ = a*b + ⟪x,y⟫^2 := by
  rw [ip,Fintype.sum_option,Fintype.sum_prod_type,ip,sq,sum_mul]
  refine congrArg₂ (·+·) rfl ?_
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  change x i*x j*(y i*y j) = x i*y i*(x j*y j)
  ring

theorem lifted_norm (a : ℝ) (x : V d) :
    ‖lifted a x‖^2 = a^2 + (‖x‖^2)^2 := by
  rw [←real_inner_self_eq_norm_sq,lifted_inner,real_inner_self_eq_norm_sq,sq a]

theorem lifted_dual (x : V d) : ‖lifted 0 x‖ = ‖x‖^2 := by
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [lifted_norm,zero_pow (by decide : 2 ≠ 0),zero_add]

theorem lifted_one : ‖lifted 1 (0 : V d)‖ = 1 := by
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  simp [lifted_norm]

theorem pick_matrix {ι : Type} (S : Finset ι) (v : ι → V d) {p b a : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (ha : 0 ≤ a)
    (hb : ∀ i ∈ S, ‖v i‖^2 ≤ b)
    (hs : (S.card:ℝ) * (1+b^2) ≤ a^2) :
    ∃ R : Finset ι, R ⊆ S ∧ (R.card:ℝ) ≤ p*S.card+a ∧ ∀ w : V d,
      p*(∑ i ∈ S, ⟪w,v i⟫^2) - a*‖w‖^2 ≤ ∑ i ∈ R, ⟪w,v i⟫^2 := by
  let u (i : ι) := lifted 1 (v i)
  obtain ⟨R,hR,h⟩ := greedy S u hp hp'
  let x := (∑ i ∈ R, u i) - p • ∑ i ∈ S, u i
  have hx : ‖x‖ ≤ a := by
    refine (sq_le_sq₀ (by positivity) ha).mp (h.trans (le_trans ?_ hs))
    rw [←nsmul_eq_mul,←sum_const]
    apply sum_le_sum
    intro i hi
    unfold u
    rw [lifted_norm,one_pow]
    gcongr
    exact hb i hi
  have ht (c : ℝ) (w : V d) :
      |(∑ i ∈ R, (c+⟪w,v i⟫^2)) - p*(∑ i ∈ S, (c+⟪w,v i⟫^2))| ≤
      ‖lifted c w‖*a := by
    have hh := (abs_real_inner_le_norm (lifted c w) x).trans
      (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
    simpa only [x,u,inner_sub_right,real_inner_smul_right,inner_sum,lifted_inner,mul_one] using hh
  refine ⟨R,hR,?_,?_⟩
  · have h1 := ht 1 0
    simp [lifted_one] at h1
    linarith [(abs_le.mp h1).2]
  · intro w
    have hw := ht 0 w
    simp only [zero_add,lifted_dual] at hw
    linarith [(abs_le.mp hw).1]

end MBR
end
