import Conjectures.TriangleLogSaving.Mbr10.Sparse

/-
SPDX-License-Identifier: Apache-2.0
Proof development for Triangle Log Saving MBR10, December 2026.
Adaptations of Goldbach community proofs are identified at point of use.
Reference lsernau/abc-lean, commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16,
Apache License version 2.0. Complete attribution and license in the entry file.
-/

open Real Finset Filter
open scoped Classical RealInnerProductSpace
noncomputable section
namespace MBR.Rounding
variable {ι d : Type} [Fintype d]

def mean (p : Act → ℝ) (v : Act → V d) := ∑ o, p o • v o

theorem mean_pure (v : Act → V d) (a : Act) : mean (pure a) v = v a := by
  simp [mean,pure,ite_smul]

theorem mean_dist {p : Act → ℝ} (hp : Law p) (v : Act → V d) {C : ℝ}
    (hc : ∀ a b, ‖v a-v b‖ ≤ C) (a : Act) : ‖v a-mean p v‖ ≤ C := by
  have he : v a - mean p v = ∑ o, p o • (v a - v o) := by
    simp only [smul_sub,sum_sub_distrib,←sum_smul,hp.2,one_smul,mean]
  rw [he]
  calc
    _ ≤ ∑ o, p o * C := by
      apply norm_sum_le_of_le
      intro o _
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hp.1 o)]
      exact mul_le_mul_of_nonneg_left (hc a o) (hp.1 o)
    _ = C := by rw [←sum_mul,hp.2,one_mul]

theorem row_choice {p : Act → ℝ} (hp : Law p) (v : Act → V d) {C : ℝ}
    (hc : ∀ a b, ‖v a-v b‖ ≤ C) (x : V d) :
    ∃ a, (¬splitRow p → p = pure a) ∧ ‖x+(v a-mean p v)‖^2 ≤
      ‖x‖^2 + if splitRow p then C^2 else 0 := by
  by_cases hn : splitRow p
  · obtain ⟨a,_,ha⟩ := exists_min_image univ (fun j => ⟪x,v j⟫) univ_nonempty
    have he : ⟪x,v a-mean p v⟫ ≤ 0 := by
      rw [inner_sub_right,sub_nonpos,mean,inner_sum]
      calc
        _ = ∑ o, p o * ⟪x,v a⟫ := by rw [←sum_mul,hp.2,one_mul]
        _ ≤ _ := sum_le_sum fun j hj => by
          rw [real_inner_smul_right]
          exact mul_le_mul_of_nonneg_left (ha _ hj) (hp.1 _)
    refine ⟨a,fun h => (h hn).elim,?_⟩
    rw [ite_eq_left hn,norm_add_sq_real]
    linarith [pow_le_pow_left₀ (norm_nonneg _) (mean_dist hp v hc a) 2]
  · obtain ⟨a,h⟩ := row_vertex hp hn
    refine ⟨a,fun _ => h,?_⟩
    rw [ite_eq_right hn,h,mean_pure,sub_self,add_zero,add_zero]

theorem discrete (U : Finset ι) (p : Plan ι) (f : ι → Act → V d)
    (hp : Valid U p) {C : ℝ} (hc : ∀ i ∈ U, ∀ a b, ‖f i a-f i b‖ ≤ C) :
    ∃ a : ι → Act, (∀ i ∈ U, ¬splitRow (p i) → p i = pure (a i)) ∧
      ‖(∑ i ∈ U, f i (a i))-total U f p‖^2 ≤ (mixedSet U p).card * C^2 := by
  suffices hh : ∃ a : ι → Act, (∀ i ∈ U, ¬splitRow (p i) → p i = pure (a i)) ∧
      ‖∑ i ∈ U, (f i (a i)-mean (p i) (f i))‖^2 ≤
        ∑ i ∈ U, (if splitRow (p i) then C^2 else 0) by
    obtain ⟨a,ha,he⟩ := hh
    rw [sum_sub_distrib,←sum_filter,sum_const,nsmul_eq_mul] at he
    exact ⟨a,ha,he⟩
  induction U using Finset.induction_on with
  | empty => exact ⟨fun _ => none,by simp⟩
  | @insert i S hi ih =>
    obtain ⟨a,ha,he⟩ := ih (fun j hj => hp j (mem_insert_of_mem hj))
      (fun j hj => hc j (mem_insert_of_mem hj))
    let x := ∑ j ∈ S, (f j (a j)-mean (p j) (f j))
    obtain ⟨b,hb,hb'⟩ := row_choice (hp i (mem_insert_self _ _)) (f i)
      (hc i (mem_insert_self _ _)) x
    let u (j : ι) := if j = i then b else a j
    have hu (j : ι) (hj : j ∈ S) : u j = a j := ite_eq_right (ne_of_mem_of_not_mem hj hi)
    refine ⟨u,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · simpa [u] using hb
      · rw [hu _ hj]
        exact ha _ hj
    · have hv : (∑ j ∈ S, (f j (u j)-mean (p j) (f j))) = x :=
        sum_congr rfl fun j hj => by rw [hu _ hj]
      rw [sum_insert hi,sum_insert hi,hv,show u i = b by simp [u],add_comm _ x]
      exact hb'.trans (by rw [add_comm _ (∑ j ∈ S, _)];exact add_le_add_left he _)

end MBR.Rounding
end
