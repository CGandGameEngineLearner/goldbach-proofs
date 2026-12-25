import Mathlib
open Finset
set_option maxHeartbeats 1200000 in
theorem Conjectures.Goldbach.RoughEvenPredSmoothAllocationInvariant : (by
  classical
  exact
    (∀ (N : ℕ) (s a : Fin N → ℝ) (γ : Fin N → ℝ → ℝ) (c2 R0 M : ℝ),
      0 ≤ c2 → (∀ i, 0 < s i) → (∀ i, 0 < a i ∧ a i ≤ c2 * s i) →
      (∀ i t, 0 ≤ γ i t ∧ γ i t ≤ 1) →
      (∀ i t, t ≤ 0 → γ i t = 0) → (∀ i t, 1 ≤ t → γ i t = 1) →
      0 ≤ R0 → R0 ≤ (∑ i : Fin N, a i) → 0 ≤ M →
      (∀ i : Fin N, (c2 + 1) * s i ≤ (∑ t ∈ Finset.univ.filter (fun t : Fin N => i < t), a t) + M) →
      ∀ δ : Fin N → Bool,
        let R : ℕ → ℝ := fun k =>
          R0 - ∑ t ∈ Finset.univ.filter (fun t : Fin N => t.val < k), if δ t then a t else 0
        let wt : ℝ := ∏ t : Fin N,
          if δ t then γ t ((R t.val - a t) / s t) else 1 - γ t ((R t.val - a t) / s t)
        0 < wt →
        (∀ k : ℕ, k ≤ N →
          0 ≤ R k ∧ R k ≤ (∑ t ∈ Finset.univ.filter (fun t : Fin N => k ≤ t.val), a t) + M) ∧
        (0 ≤ R N ∧ R N ≤ M) ∧
        (∀ E : ℝ, 0 < E → E * Real.exp (-M) ≤ E * Real.exp (-(R N)) ∧ E * Real.exp (-(R N)) ≤ E)) ∧
    (∀ (N : ℕ) (ρ g : Fin N → ℝ),
      (∀ i, 0 ≤ ρ i ∧ ρ i ≤ 1) → (∀ i, 0 ≤ g i ∧ g i ≤ 1) →
      (∑ δ : Fin N → Bool, ∏ i : Fin N, ρ i * (if δ i then g i else 1 - g i)) ≤ 1 ∧
      ((∀ i, ρ i = 1) →
        (∑ δ : Fin N → Bool, ∏ i : Fin N, ρ i * (if δ i then g i else 1 - g i)) = 1)) ∧
    (∀ (N : ℕ) (u v : Fin N → ℂ) (CF CM : ℝ), 0 ≤ CF → 0 ≤ CM →
      (∀ i, ‖u i‖ ≤ CF) → (∀ i, ‖v i‖ ≤ CF) → (∀ i, ‖u i - v i‖ ≤ CM) →
      ‖(∏ i : Fin N, u i) - (∏ i : Fin N, v i)‖ ≤ (N : ℝ) * CM * CF ^ (N - 1))) := by
  classical
  refine ⟨?_,?_,?_⟩
  · intro N s a γ c x M _ hs ha _ hz ho hx hu hm hb δ R wt hw
    have inv (k : ℕ) (hk : k ≤ N) : 0 ≤ R k ∧ R k ≤ (∑ t ∈ univ.filter (fun t : Fin N => k ≤ t.val), a t) + M := by
      induction k with
      | zero => simpa [R] using And.intro hx (hu.trans (le_add_of_nonneg_right hm))
      | succ k ih =>
        let i : Fin N := ⟨k,by omega⟩
        have hi : i.val = k := rfl
        have p := ih (by omega)
        have e : univ.filter (fun t : Fin N => t.val < k+1) = insert i (univ.filter (fun t : Fin N => t.val < k)) := by
          ext t; simp [Fin.ext_iff,hi]; omega
        have f : univ.filter (fun t : Fin N => k ≤ t.val) = insert i (univ.filter (fun t : Fin N => k+1 ≤ t.val)) := by
          ext t; simp [Fin.ext_iff,hi]; omega
        rw [f,sum_insert (by simp [hi])] at p
        have r : R (k+1) = R k - (if δ i then a i else 0) := by
          unfold R; rw [e,sum_insert (by simp [hi])]; ring
        have nz : (if δ i then γ i ((R k-a i)/s i) else 1-γ i ((R k-a i)/s i)) ≠ 0 := by
          intro h
          apply hw.ne'
          exact prod_eq_zero (mem_univ i) h
        rw [r]
        split <;> rename_i h
        · rw [if_pos h] at nz
          exact ⟨le_of_not_gt fun q => nz (hz i _ (div_nonpos_of_nonpos_of_nonneg q.le (hs i).le)),by linarith [p.2]⟩
        · rw [if_neg h] at nz
          have q : R k-a i < s i := by
            by_contra! z
            exact nz (sub_eq_zero.mpr (ho i _ ((one_le_div (hs i)).mpr z)).symm)
          have b := hb i
          change (c+1)*s i ≤ (∑ t ∈ univ.filter (fun t : Fin N => k+1 ≤ t.val), a t) + M at b
          exact ⟨by linarith [p.1],by linarith [(ha i).2]⟩
    have z := inv N le_rfl
    have em : univ.filter (fun t : Fin N => N ≤ t.val) = ∅ := by ext t; simp [t.isLt]
    rw [em,sum_empty,zero_add] at z
    refine ⟨inv,z,fun E h => ⟨mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg z.2)) h.le,?_⟩⟩
    exact mul_le_of_le_one_right h.le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr z.1))
  · intro N ρ g hr _
    let F := fun i (b : Bool) => ρ i * (if b then g i else 1-g i)
    have eq : (∑ δ : Fin N → Bool, ∏ i, F i (δ i)) = ∏ i, ρ i := by
      rw [← Fintype.prod_sum]
      apply prod_congr rfl
      intro i _
      simp [F,Fintype.sum_bool] <;> ring
    change (∑ δ : Fin N → Bool, ∏ i, F i (δ i)) ≤ 1 ∧ ((∀ i, ρ i = 1) → (∑ δ : Fin N → Bool, ∏ i, F i (δ i)) = 1)
    rw [eq]
    refine ⟨?_,fun h => by simp [h]⟩
    have b (S : Finset (Fin N)) : (∏ i ∈ S, ρ i) ≤ 1 := by
      induction S using Finset.induction_on with
      | empty => simp
      | @insert i T hi ht =>
        rw [prod_insert hi]
        exact (mul_le_of_le_one_right (hr i).1 ht).trans (hr i).2
    exact b univ
  · intro N u v C D hc hd hu hv hdiff
    have aux (S : Finset (Fin N)) : ‖(∏ i ∈ S,u i)-(∏ i ∈ S,v i)‖ ≤ (S.card:ℝ)*D*C^(S.card-1) := by
      induction S using Finset.induction_on with
      | empty => simp
      | @insert i S h ih =>
        rw [prod_insert h,prod_insert h,card_insert_of_notMem h,Nat.cast_succ,Nat.add_sub_cancel]
        by_cases e : S = ∅
        · simpa [e] using hdiff i
        have cp := card_pos.mpr (nonempty_iff_ne_empty.mpr e)
        have pu : ‖∏ j ∈ S,u j‖ ≤ C^S.card := by
          rw [norm_prod]
          clear ih cp e h
          induction S using Finset.induction_on with
          | empty => simp
          | @insert j T hj ht =>
            rw [prod_insert hj,card_insert_of_notMem hj,pow_succ,mul_comm (C^T.card) C]
            exact mul_le_mul (hu j) ht (prod_nonneg fun _ _ => norm_nonneg _) hc
        rw [show u i*(∏ j ∈ S,u j)-v i*(∏ j ∈ S,v j) = (u i-v i)*(∏ j ∈ S,u j)+v i*((∏ j ∈ S,u j)-(∏ j ∈ S,v j)) by ring]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul,norm_mul]
        refine (add_le_add (mul_le_mul (hdiff i) pu (norm_nonneg _) hd) (mul_le_mul (hv i) ih (norm_nonneg _) hc)).trans_eq ?_
        have pow : C^(S.card-1)*C = C^S.card := by rw [← pow_succ,Nat.sub_add_cancel cp]
        linear_combination (S.card:ℝ)*D*pow
    simpa using aux univ
