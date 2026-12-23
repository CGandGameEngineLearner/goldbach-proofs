import Conjectures.TriangleLogSaving.Mbr10.Shield

/-
SPDX-License-Identifier: Apache-2.0
Proof development for Triangle Log Saving MBR10, December 2026.
Adaptations of Goldbach community proofs are identified at point of use.
Reference lsernau/abc-lean, commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16,
Apache License version 2.0. Complete attribution and license in the entry file.
-/

open Real Finset
open scoped Classical
noncomputable section
namespace MBR.Shield
variable {δ d : Type} [Fintype δ] [Fintype d]

def obs (W : δ → V d) (u : δ → ℝ) := ∑ i, u i • W i

theorem obs_eq (W : δ → V d) (u : δ → ℝ) (h : ∀ j, ∑ i, W i j * u i = 0) :
    obs W u = 0 := by
  apply PiLp.ext
  intro j
  rw [obs,v_sum]
  simpa only [PiLp.smul_apply,smul_eq_mul,mul_comm] using! h j

theorem obs_apply (A : δ → δ → ℝ) (W : δ → V d) (u : δ → ℝ)
    (h : ∀ j, ∑ i, (∑ k, W k j * A k i) * u i = 0) :
    obs W (mv A u) = 0 := by
  apply obs_eq
  intro j
  have hj := h j
  simp only [sum_mul,mul_assoc] at hj
  simp only [mv,mul_sum]
  rw [sum_comm]
  exact hj

omit [Fintype d] in
theorem obs_add (W : δ → V d) (u v : δ → ℝ) :
    obs W (u+v) = obs W u + obs W v := by simp [obs,add_smul,sum_add_distrib]

omit [Fintype d] in
theorem obs_sub (W : δ → V d) (u v : δ → ℝ) :
    obs W (u-v) = obs W u - obs W v := by simp [obs,sub_smul,sum_sub_distrib]

theorem polar_id (A : δ → δ → ℝ) (h : SymmetricForm A) (u v : δ → ℝ) :
    bilinear A (u+v) (u+v) - bilinear A (u-v) (u-v) = 4 * bilinear A v u := by
  have ha : bilinear A (u+v) (u+v) =
      bilinear A u u + bilinear A u v + (bilinear A v u + bilinear A v v) := by
    simp only [bilinear,mv,Pi.add_apply,add_mul,mul_add,sum_add_distrib]
    ring
  have hs : bilinear A (u-v) (u-v) =
      bilinear A u u - bilinear A u v - (bilinear A v u - bilinear A v v) := by
    simp only [bilinear,mv,Pi.sub_apply,sub_mul,mul_sub,sum_sub_distrib]
    ring
  rw [ha,hs,h u v]
  ring

theorem mv_sq (A : δ → δ → ℝ) (u : δ → ℝ) :
    bilinear A (mv A u) u = sumSq (mv A u) := by simp [bilinear,sumSq,sq]

theorem direction {b R c ε : ℝ} (h : Property b R c ε)
    (A : δ → δ → ℝ) (W : δ → V d) (hs : SymmetricForm A)
    (ha : Bounded A R) (ht : b*Fintype.card δ ≤ sizeSq A)
    (hw : 2*(Fintype.card d:ℝ) < c*Fintype.card δ) :
    ∃ x : δ → ℝ, (∀ i, |x i| ≤ 2) ∧ (∑ i, x i • W i) = 0 ∧
      ε * Fintype.card δ ≤ |bilinear A x x| := by
  let F (j : Bool × d) (i : δ) :=
    if j.1 then W i j.2 else ∑ k, W k j.2 * A k i
  obtain ⟨u,hu,hb,he⟩ := h δ (Bool × d) A F ha ht (by
    rw [Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat]
    exact hw)
  have ho : obs W u = 0 := obs_eq _ _ (fun j => hu (true,j))
  have ho' : obs W (mv A u) = 0 := obs_apply _ _ _ (fun j => hu (false,j))
  have hp := polar_id A hs u (mv A u)
  rw [mv_sq] at hp
  let v := mv A u
  have hbd (i : δ) : |u i| + |v i| ≤ 2 := by
    have hh : |v i| ≤ 1 := (hb i).2
    linarith [(hb i).1]
  by_cases hh : ε*Fintype.card δ ≤ |bilinear A (u+v) (u+v)|
  · refine ⟨u+v,fun i => (abs_add_le _ _).trans (hbd i),?_,hh⟩
    exact (obs_add W u v).trans (by rw [ho,show obs W v = 0 from ho',zero_add])
  · refine ⟨u-v,fun i => (abs_sub _ _).trans (hbd i),?_,?_⟩
    · exact (obs_sub W u v).trans (by rw [ho,show obs W v = 0 from ho',sub_zero])
    · unfold v at *
      linarith only [hh,he,hp,le_abs_self (bilinear A (u+mv A u) (u+mv A u)),
        neg_le_abs (bilinear A (u-mv A u) (u-mv A u)),abs_nonneg (bilinear A (u+mv A u) (u+mv A u))]

end MBR.Shield
end
