import Mathlib

open Finset Filter
open scoped Topology

private lemma tilt_limit (y u d : ℝ) (h : ∀ t : ℝ, 0 < t → t < 1 → y ≤ u+t*d) : y ≤ u := by
  have ht : Tendsto (fun t : ℝ => u+t*d) (𝓝[>] 0) (𝓝 u) := by
    simpa using ((tendsto_nhdsWithin_of_tendsto_nhds (s:=Set.Ioi 0)
      (show Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0) from tendsto_id)).mul_const d).const_add u
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)]
    with t h0 h1
  exact h t h0 h1

theorem Conjectures.Goldbach.Cond2PowerCenter : (∀ (I H : Type) [Fintype I] [Nonempty I] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (x : I → H) (b : I → ℝ),
  ∃ w : I → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
    let c := ∑ i, w i • x i
    let u := (∑ i, w i * (‖x i‖^2 + b i)) - ‖c‖^2
    (∀ i, ‖x i - c‖^2 + b i ≤ u) ∧ (∀ i, 0 < w i → ‖x i - c‖^2 + b i = u)) := by
  classical
  intro I H _ _ _ _ x b
  let A := fun i => ‖x i‖^2 + b i
  let f : (I → ℝ) → ℝ := fun w => (∑ i, w i * A i) - ‖∑ i, w i • x i‖^2
  obtain ⟨j⟩ := ‹Nonempty I›
  have hn : (stdSimplex ℝ I).Nonempty := by
    refine ⟨fun i => if i = j then 1 else 0,?_,?_⟩
    · intro i;dsimp;split <;> norm_num
    simp
  obtain ⟨w,hw,hmax⟩ := (isCompact_stdSimplex ℝ I).exists_isMaxOn hn
    (show Continuous f by unfold f;fun_prop).continuousOn
  obtain ⟨hw0,hw1⟩ := hw
  let c := ∑ i, w i • x i
  let S := ∑ i, w i * A i
  let u := S - ‖c‖^2
  have hall (i : I) : ‖x i - c‖^2 + b i ≤ u := by
    apply tilt_limit _ _ (‖x i-c‖^2)
    intro t ht ht'
    let v := fun j => (1-t)*w j + if j=i then t else 0
    have hv : v ∈ stdSimplex ℝ I := by
      constructor
      · intro j
        exact add_nonneg (mul_nonneg (by linarith) (hw0 j)) (by split <;> linarith)
      simp [v,sum_add_distrib,← mul_sum,hw1]
    have hv1 : (∑ j, v j * A j) = (1-t)*S + t*A i := by
      simp [v,add_mul,ite_mul,sum_add_distrib,mul_assoc,← mul_sum,S]
    have hv2 : (∑ j, v j • x j) = (1-t) • c + t • x i := by
      simp [v,add_smul,ite_smul,sum_add_distrib,mul_smul,← smul_sum,c]
    have h := hmax hv
    change (∑ j, v j * A j) - ‖∑ j, v j • x j‖^2 ≤ S - ‖c‖^2 at h
    rw [hv1,hv2,norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,
      real_inner_comm (x i) c,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      mul_pow,mul_pow,sq_abs,sq_abs] at h
    rw [norm_sub_sq_real]
    unfold u
    apply le_of_mul_le_mul_left _ ht
    change (1-t)*S + t*(‖x i‖^2+b i) - _ ≤ _ at h
    linarith only [h]
  refine ⟨w,hw0,hw1,hall,?_⟩
  have he : ∑ i, w i * (‖x i-c‖^2+b i) = ∑ i, w i * u := by
    have hi : (∑ i, w i * inner ℝ (x i) c) = ‖c‖^2 := by
      simp_rw [← real_inner_smul_left, ← sum_inner]
      exact real_inner_self_eq_norm_sq c
    calc
      _ = ∑ i, (w i*A i - 2*(w i * inner ℝ (x i) c) + w i * ‖c‖^2) := by
        apply sum_congr rfl
        intro i _
        rw [norm_sub_sq_real]
        unfold A
        ring
      _ = _ := by
        rw [sum_add_distrib,sum_sub_distrib,← mul_sum,hi,← sum_mul,← sum_mul,hw1]
        unfold u S
        ring
  intro i hi
  exact mul_left_cancel₀ hi.ne' ((sum_eq_sum_iff_of_le
    (fun j _ => mul_le_mul_of_nonneg_left (hall j) (hw0 j))).mp he i (mem_univ _))
