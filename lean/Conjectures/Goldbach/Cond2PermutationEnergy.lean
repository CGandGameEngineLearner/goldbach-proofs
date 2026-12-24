import Mathlib

private lemma card_perm_apply_eq {I : Type*} [Fintype I] [DecidableEq I] (i j1 j2 : I) :
    (Finset.univ.filter (fun σ : Equiv.Perm I => σ i = j1)).card =
    (Finset.univ.filter (fun σ : Equiv.Perm I => σ i = j2)).card := by
  apply Finset.card_bij (fun σ _ => Equiv.swap j1 j2 * σ)
  · intro σ hσ
    rw [Finset.mem_filter] at hσ ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    change Equiv.swap j1 j2 (σ i) = j2
    rw [hσ.2, Equiv.swap_apply_left]
  · intro σ1 _ σ2 _ h
    exact mul_left_cancel h
  · intro τ hτ
    rw [Finset.mem_filter] at hτ
    refine ⟨Equiv.swap j1 j2 * τ, ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      change Equiv.swap j1 j2 (τ i) = j1
      rw [hτ.2, Equiv.swap_apply_right]
    · simp only [← mul_assoc, Equiv.swap_mul_self, one_mul]

private lemma card_perm_apply_two_eq {I : Type*} [Fintype I] [DecidableEq I]
    {i k : I} (hik : i ≠ k) {j l1 l2 : I} (h1 : l1 ≠ j) (h2 : l2 ≠ j) :
    (Finset.univ.filter (fun σ : Equiv.Perm I => σ i = j ∧ σ k = l1)).card =
    (Finset.univ.filter (fun σ : Equiv.Perm I => σ i = j ∧ σ k = l2)).card := by
  have hj1 : j ≠ l1 := h1.symm
  have hj2 : j ≠ l2 := h2.symm
  apply Finset.card_bij (fun σ _ => Equiv.swap l1 l2 * σ)
  · intro σ hσ
    rw [Finset.mem_filter] at hσ ⊢
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · change Equiv.swap l1 l2 (σ i) = j
      rw [hσ.2.1, Equiv.swap_apply_of_ne_of_ne hj1 hj2]
    · change Equiv.swap l1 l2 (σ k) = l2
      rw [hσ.2.2, Equiv.swap_apply_left]
  · intro σ1 _ σ2 _ h
    exact mul_left_cancel h
  · intro τ hτ
    rw [Finset.mem_filter] at hτ
    refine ⟨Equiv.swap l1 l2 * τ, ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · change Equiv.swap l1 l2 (τ i) = j
        rw [hτ.2.1, Equiv.swap_apply_of_ne_of_ne hj1 hj2]
      · change Equiv.swap l1 l2 (τ k) = l1
        rw [hτ.2.2, Equiv.swap_apply_right]
    · simp only [← mul_assoc, Equiv.swap_mul_self, one_mul]

theorem Conjectures.Goldbach.Cond2PermutationEnergy : (∀ (I H : Type) [Fintype I] [DecidableEq I] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (x : I → I → H),
  let n : ℝ := Fintype.card I
  let m := n⁻¹ • (∑ i, ∑ j, x i j)
  let r := fun i j => x i j - n⁻¹ • (∑ l, x i l) - n⁻¹ • (∑ l, x l j) + n⁻¹ • m
  (n-1) * (∑ σ : Equiv.Perm I, ‖(∑ i, x i (σ i)) - m‖^2) =
    (Fintype.card (Equiv.Perm I) : ℝ) * ∑ i, ∑ j, ‖r i j‖^2) := by
  intro I H _ _ _ _ x n m r
  by_cases hn0 : Fintype.card I = 0
  · haveI : IsEmpty I := Fintype.card_eq_zero_iff.mp hn0
    have hsum_r : ∑ i : I, ∑ j : I, ‖r i j‖ ^ 2 = 0 := by
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
    have hsum_perm : ∑ σ : Equiv.Perm I, ‖(∑ i : I, x i (σ i)) - m‖ ^ 2 = 0 := by
      have hm : m = 0 := by
        simp only [m, Finset.univ_eq_empty, Finset.sum_empty, smul_zero]
      have hterm : ∀ σ : Equiv.Perm I, ‖(∑ i : I, x i (σ i)) - m‖ ^ 2 = 0 := by
        intro σ
        simp only [hm, Finset.univ_eq_empty, Finset.sum_empty, sub_zero, norm_zero, sq, mul_zero]
      exact Finset.sum_eq_zero fun σ _ => hterm σ
    rw [hsum_perm, hsum_r, mul_zero, mul_zero]
  · by_cases hn1 : Fintype.card I = 1
    · have hn_real : n = 1 := by
        change (Fintype.card I : ℝ) = 1
        rw [hn1, Nat.cast_one]
      haveI : Subsingleton I := Fintype.card_le_one_iff_subsingleton.mp (le_of_eq hn1)
      have hr0 : ∀ i j : I, r i j = 0 := by
        intro i j
        have hrow : ∑ l : I, x i l = x i j := by
          apply Finset.sum_eq_single j
          · intro l _ hl; exact absurd (Subsingleton.elim l j) hl
          · intro h; exact absurd (Finset.mem_univ j) h
        have hcol : ∑ l : I, x l j = x i j := by
          apply Finset.sum_eq_single i
          · intro l _ hl; exact absurd (Subsingleton.elim l i) hl
          · intro h; exact absurd (Finset.mem_univ i) h
        have htot : ∑ a : I, ∑ b : I, x a b = x i j := by
          rw [show (∑ a : I, ∑ b : I, x a b) = ∑ b : I, x i b by
            apply Finset.sum_eq_single i
            · intro a _ ha; exact absurd (Subsingleton.elim a i) ha
            · intro h; exact absurd (Finset.mem_univ i) h]
          exact hrow
        dsimp only [r, m]
        rw [hn_real, inv_one, one_smul, one_smul, one_smul, hrow, hcol, htot]
        simp only [one_smul, neg_smul]
        abel
      have hsum_r : ∑ i : I, ∑ j : I, ‖r i j‖ ^ 2 = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        apply Finset.sum_eq_zero
        intro j _
        rw [hr0 i j, norm_zero, sq, mul_zero]
      rw [hn_real, sub_self, zero_mul, hsum_r, mul_zero]
    · have hn_ge2 : 2 ≤ Fintype.card I := by omega
      have hn_ne0 : n ≠ 0 := by
        change (Fintype.card I : ℝ) ≠ 0
        exact Nat.cast_ne_zero.mpr hn0
      have hn_sub1_ne0 : n - 1 ≠ 0 := by
        have h : (2 : ℝ) ≤ n := by
          change (2 : ℝ) ≤ (Fintype.card I : ℝ)
          exact_mod_cast hn_ge2
        linarith
      have hr_row : ∀ i : I, ∑ j : I, r i j = 0 := by
        intro i
        dsimp only [r]
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, ← Finset.smul_sum]
        have h1 : (Fintype.card I) • (n⁻¹ • ∑ l : I, x i l) = ∑ l : I, x i l := by
          rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
          change (n * n⁻¹) • ∑ l : I, x i l = ∑ l : I, x i l
          rw [mul_inv_cancel₀ hn_ne0, one_smul]
        have h2 : (Fintype.card I) • (n⁻¹ • m) = m := by
          rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
          change (n * n⁻¹) • m = m
          rw [mul_inv_cancel₀ hn_ne0, one_smul]
        rw [h1, h2]
        have h3 : n⁻¹ • ∑ j : I, ∑ l : I, x l j = m := by
          dsimp only [m]
          rw [Finset.sum_comm]
        rw [h3]
        abel
      have hr_col : ∀ j : I, ∑ i : I, r i j = 0 := by
        intro j
        dsimp only [r]
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, ← Finset.smul_sum]
        have h1 : (Fintype.card I) • (n⁻¹ • ∑ l : I, x l j) = ∑ l : I, x l j := by
          rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
          change (n * n⁻¹) • ∑ l : I, x l j = ∑ l : I, x l j
          rw [mul_inv_cancel₀ hn_ne0, one_smul]
        have h2 : (Fintype.card I) • (n⁻¹ • m) = m := by
          rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
          change (n * n⁻¹) • m = m
          rw [mul_inv_cancel₀ hn_ne0, one_smul]
        rw [h1, h2]
        have h3 : n⁻¹ • ∑ i : I, ∑ l : I, x i l = m := rfl
        rw [h3]
        abel
      have hperm_eq : ∀ σ : Equiv.Perm I, (∑ i : I, x i (σ i)) - m = ∑ i : I, r i (σ i) := by
        intro σ
        dsimp only [r]
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, ← Finset.smul_sum]
        have hcol_perm : ∑ i : I, ∑ l : I, x l (σ i) = ∑ j : I, ∑ l : I, x l j :=
          Equiv.sum_comp σ (fun j => ∑ l : I, x l j)
        have h1 : n⁻¹ • ∑ i : I, ∑ l : I, x i l = m := rfl
        have h2 : n⁻¹ • ∑ i : I, ∑ l : I, x l (σ i) = m := by
          rw [hcol_perm, Finset.sum_comm]
        have h3 : (Fintype.card I) • (n⁻¹ • m) = m := by
          rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
          change (n * n⁻¹) • m = m
          rw [mul_inv_cancel₀ hn_ne0, one_smul]
        rw [h1, h2, h3]
        abel
      have hcard_pos : 0 < Fintype.card I := by omega
      let i0 : I := (Fintype.card_pos_iff.mp hcard_pos).some
      let c1 : ℕ := (Finset.univ.filter (fun σ : Equiv.Perm I => σ i0 = i0)).card
      have hc1 : ∀ i j : I, (Finset.univ.filter (fun σ : Equiv.Perm I => σ i = j)).card = c1 := by
        intro i j
        have hswap_i : (Finset.univ.filter (fun σ : Equiv.Perm I => σ i = j)).card =
            (Finset.univ.filter (fun σ : Equiv.Perm I => σ i0 = j)).card := by
          apply Finset.card_bij (fun σ _ => σ * Equiv.swap i0 i)
          · intro σ hσ
            rw [Finset.mem_filter] at hσ ⊢
            refine ⟨Finset.mem_univ _, ?_⟩
            change σ (Equiv.swap i0 i i0) = j
            rw [Equiv.swap_apply_left, hσ.2]
          · intro σ1 _ σ2 _ h
            exact mul_right_cancel h
          · intro τ hτ
            rw [Finset.mem_filter] at hτ
            refine ⟨τ * Equiv.swap i0 i, ?_, ?_⟩
            · rw [Finset.mem_filter]
              refine ⟨Finset.mem_univ _, ?_⟩
              change τ (Equiv.swap i0 i i) = j
              rw [Equiv.swap_apply_right, hτ.2]
            · simp only [mul_assoc, Equiv.swap_mul_self, mul_one]
        rw [hswap_i]
        exact card_perm_apply_eq i0 j i0
      have hN_eq : (Fintype.card (Equiv.Perm I) : ℝ) = n * (c1 : ℝ) := by
        have hpart : Fintype.card (Equiv.Perm I) =
            ∑ j : I, (Finset.univ.filter (fun σ : Equiv.Perm I => σ i0 = j)).card := by
          rw [← Finset.card_univ]
          have := Finset.card_eq_sum_card_fiberwise
            (s := (Finset.univ : Finset (Equiv.Perm I)))
            (t := (Finset.univ : Finset I))
            (f := fun σ => σ i0)
            (fun _ _ => Finset.mem_univ _)
          exact this
        have hsum_c1 : Fintype.card (Equiv.Perm I) = Fintype.card I * c1 := by
          rw [hpart]
          have : ∑ j : I, (Finset.univ.filter (fun σ : Equiv.Perm I => σ i0 = j)).card =
              ∑ _j : I, c1 := by
            apply Finset.sum_congr rfl
            intro j _
            exact hc1 i0 j
          rw [this, Finset.sum_const, Finset.card_univ, smul_eq_mul]
        change (Fintype.card (Equiv.Perm I) : ℝ) = (Fintype.card I : ℝ) * (c1 : ℝ)
        exact_mod_cast hsum_c1
      have h2_exists : ∃ k0 : I, k0 ≠ i0 := by
        have hcard_erase : 0 < (Finset.univ.erase i0).card := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ]
          omega
        rcases Finset.card_pos.mp hcard_erase with ⟨k0, hk0⟩
        exact ⟨k0, (Finset.mem_erase.mp hk0).1⟩
      rcases h2_exists with ⟨k0, hk0_ne⟩
      let c2 : ℕ := (Finset.univ.filter (fun σ : Equiv.Perm I => σ i0 = i0 ∧ σ k0 = k0)).card
      have hc2 : ∀ i k j l : I, i ≠ k → j ≠ l →
          (Finset.univ.filter (fun σ : Equiv.Perm I => σ i = j ∧ σ k = l)).card = c2 := by
        intro i k j l hik hjl
        let α : Equiv.Perm I := Equiv.swap i0 i
        let γ : Equiv.Perm I := Equiv.swap (α k0) k * α
        have hγ_i0 : γ i0 = i := by
          have h1 : α i0 = i := Equiv.swap_apply_left i0 i
          have h2 : i ≠ α k0 := by
            intro h
            exact hk0_ne (α.injective (by rw [h1, h])).symm
          change Equiv.swap (α k0) k (α i0) = i
          rw [h1, Equiv.swap_apply_of_ne_of_ne h2 hik]
        have hγ_k0 : γ k0 = k := by
          change Equiv.swap (α k0) k (α k0) = k
          exact Equiv.swap_apply_left (α k0) k
        let α' : Equiv.Perm I := Equiv.swap j i0
        let δ : Equiv.Perm I := Equiv.swap (α' l) k0 * α'
        have hδ_j : δ j = i0 := by
          have h1 : α' j = i0 := Equiv.swap_apply_left j i0
          have h2 : i0 ≠ α' l := by
            intro h
            exact hjl (α'.injective (by rw [h1, h]))
          change Equiv.swap (α' l) k0 (α' j) = i0
          rw [h1, Equiv.swap_apply_of_ne_of_ne h2 hk0_ne.symm]
        have hδ_l : δ l = k0 := by
          change Equiv.swap (α' l) k0 (α' l) = k0
          exact Equiv.swap_apply_left (α' l) k0
        apply Finset.card_bij (fun σ _ => δ * σ * γ)
        · intro σ hσ
          rw [Finset.mem_filter] at hσ ⊢
          refine ⟨Finset.mem_univ _, ?_, ?_⟩
          · change δ (σ (γ i0)) = i0
            rw [hγ_i0, hσ.2.1, hδ_j]
          · change δ (σ (γ k0)) = k0
            rw [hγ_k0, hσ.2.2, hδ_l]
        · intro σ1 _ σ2 _ h
          have h1 : δ * σ1 = δ * σ2 := mul_right_cancel h
          exact mul_left_cancel h1
        · intro τ hτ
          rw [Finset.mem_filter] at hτ
          refine ⟨δ⁻¹ * τ * γ⁻¹, ?_, ?_⟩
          · rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_, ?_⟩
            · have hgi : γ⁻¹ i = i0 := by
                rw [← hγ_i0]
                change (γ⁻¹ * γ) i0 = i0
                rw [inv_mul_cancel]
                rfl
              have hdj : δ⁻¹ i0 = j := by
                rw [← hδ_j]
                change (δ⁻¹ * δ) j = j
                rw [inv_mul_cancel]
                rfl
              change δ⁻¹ (τ (γ⁻¹ i)) = j
              rw [hgi, hτ.2.1, hdj]
            · have hgk : γ⁻¹ k = k0 := by
                rw [← hγ_k0]
                change (γ⁻¹ * γ) k0 = k0
                rw [inv_mul_cancel]
                rfl
              have hdl : δ⁻¹ k0 = l := by
                rw [← hδ_l]
                change (δ⁻¹ * δ) l = l
                rw [inv_mul_cancel]
                rfl
              change δ⁻¹ (τ (γ⁻¹ k)) = l
              rw [hgk, hτ.2.2, hdl]
          · simp only [mul_assoc, inv_mul_cancel, mul_one, mul_inv_cancel_left]
      have hc1_eq_c2 : (c1 : ℝ) = (n - 1) * (c2 : ℝ) := by
        have hpart : c1 = ∑ l ∈ Finset.univ.erase i0,
            (Finset.univ.filter (fun σ : Equiv.Perm I => σ i0 = i0 ∧ σ k0 = l)).card := by
          have h := Finset.card_eq_sum_card_fiberwise
            (s := Finset.univ.filter (fun σ : Equiv.Perm I => σ i0 = i0))
            (t := Finset.univ.erase i0)
            (f := fun σ => σ k0)
            (by
              intro σ hσ
              rw [Finset.mem_coe, Finset.mem_filter] at hσ
              rw [Finset.mem_coe, Finset.mem_erase]
              refine ⟨?_, Finset.mem_univ _⟩
              intro heq
              dsimp only at heq
              exact hk0_ne (σ.injective (by rw [heq, hσ.2])))
          dsimp only [c1]
          rw [h]
          apply Finset.sum_congr rfl
          intro l _
          congr 1
          ext σ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hsum : c1 = (Fintype.card I - 1) * c2 := by
          rw [hpart]
          have : ∑ l ∈ Finset.univ.erase i0,
              (Finset.univ.filter (fun σ : Equiv.Perm I => σ i0 = i0 ∧ σ k0 = l)).card =
              ∑ _l ∈ Finset.univ.erase i0, c2 := by
            apply Finset.sum_congr rfl
            intro l hl
            exact hc2 i0 k0 i0 l hk0_ne.symm (Finset.mem_erase.mp hl).1.symm
          rw [this, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i0),
            Finset.card_univ, smul_eq_mul]
        have hcast : (c1 : ℝ) = ((Fintype.card I - 1 : ℕ) : ℝ) * (c2 : ℝ) := by
          exact_mod_cast hsum
        rw [hcast, Nat.cast_sub (by omega : 1 ≤ Fintype.card I), Nat.cast_one]
      have hexpand : ∑ σ : Equiv.Perm I, ‖(∑ i : I, x i (σ i)) - m‖ ^ 2 =
          ∑ i : I, ∑ k : I, ∑ σ : Equiv.Perm I, inner ℝ (r i (σ i)) (r k (σ k)) := by
        have h1 : ∑ σ : Equiv.Perm I, ‖(∑ i : I, x i (σ i)) - m‖ ^ 2 =
            ∑ σ : Equiv.Perm I, ∑ i : I, ∑ k : I, inner ℝ (r i (σ i)) (r k (σ k)) := by
          apply Finset.sum_congr rfl
          intro σ _
          rw [hperm_eq σ, ← real_inner_self_eq_norm_sq, sum_inner]
          apply Finset.sum_congr rfl
          intro i _
          rw [inner_sum]
        rw [h1, Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_comm]
      have hdiag : ∀ i : I,
          ∑ σ : Equiv.Perm I, inner ℝ (r i (σ i)) (r i (σ i)) =
            (c1 : ℝ) * ∑ j : I, ‖r i j‖ ^ 2 := by
        intro i
        have hpart := Finset.sum_fiberwise_of_maps_to
          (s := (Finset.univ : Finset (Equiv.Perm I)))
          (t := (Finset.univ : Finset I))
          (g := fun σ => σ i)
          (f := fun σ => inner ℝ (r i (σ i)) (r i (σ i)))
          (fun _ _ => Finset.mem_univ _)
        rw [← hpart, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        have hcongr : ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm I => σ i = j),
            inner ℝ (r i (σ i)) (r i (σ i)) =
            ∑ _σ ∈ Finset.univ.filter (fun σ : Equiv.Perm I => σ i = j), ‖r i j‖ ^ 2 := by
          apply Finset.sum_congr rfl
          intro σ hσ
          rw [(Finset.mem_filter.mp hσ).2, real_inner_self_eq_norm_sq]
        rw [hcongr, Finset.sum_const, nsmul_eq_mul, hc1 i j]
      have hoff : ∀ i k : I, i ≠ k →
          ∑ σ : Equiv.Perm I, inner ℝ (r i (σ i)) (r k (σ k)) =
            -(c2 : ℝ) * ∑ j : I, inner ℝ (r i j) (r k j) := by
        intro i k hik
        have hpart := Finset.sum_fiberwise_of_maps_to
          (s := (Finset.univ : Finset (Equiv.Perm I)))
          (t := (Finset.univ : Finset I))
          (g := fun σ => σ i)
          (f := fun σ => inner ℝ (r i (σ i)) (r k (σ k)))
          (fun _ _ => Finset.mem_univ _)
        rw [← hpart, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        have hpart2 := Finset.sum_fiberwise_of_maps_to
          (s := Finset.univ.filter (fun σ : Equiv.Perm I => σ i = j))
          (t := Finset.univ.erase j)
          (g := fun σ => σ k)
          (f := fun σ => inner ℝ (r i (σ i)) (r k (σ k)))
          (by
            intro σ hσ
            rw [Finset.mem_filter] at hσ
            rw [Finset.mem_erase]
            refine ⟨?_, Finset.mem_univ _⟩
            intro heq
            exact hik (σ.injective (by rw [hσ.2, heq])))
        rw [← hpart2]
        have hinner_sum : ∑ l ∈ Finset.univ.erase j,
            ∑ σ ∈ (Finset.univ.filter (fun σ : Equiv.Perm I => σ i = j)).filter (fun σ => σ k = l),
              inner ℝ (r i (σ i)) (r k (σ k)) =
            (c2 : ℝ) * ∑ l ∈ Finset.univ.erase j, inner ℝ (r i j) (r k l) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro l hl
          have hset : (Finset.univ.filter (fun σ : Equiv.Perm I => σ i = j)).filter (fun σ => σ k = l) =
              Finset.univ.filter (fun σ : Equiv.Perm I => σ i = j ∧ σ k = l) := by
            ext σ
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hset]
          have hcongr : ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm I => σ i = j ∧ σ k = l),
              inner ℝ (r i (σ i)) (r k (σ k)) =
              ∑ _σ ∈ Finset.univ.filter (fun σ : Equiv.Perm I => σ i = j ∧ σ k = l),
                inner ℝ (r i j) (r k l) := by
            apply Finset.sum_congr rfl
            intro σ hσ
            rw [Finset.mem_filter] at hσ
            rw [hσ.2.1, hσ.2.2]
          rw [hcongr, Finset.sum_const, nsmul_eq_mul, hc2 i k j l hik (Finset.mem_erase.mp hl).1.symm]
        rw [hinner_sum, ← inner_sum]
        have hrow_erase : ∑ l ∈ Finset.univ.erase j, r k l = -r k j := by
          have hadd := Finset.add_sum_erase Finset.univ (fun l => r k l) (Finset.mem_univ j)
          rw [hr_row k] at hadd
          exact eq_neg_of_add_eq_zero_right hadd
        rw [hrow_erase, inner_neg_right]
        ring
      have htotal_var : ∑ σ : Equiv.Perm I, ‖(∑ i : I, x i (σ i)) - m‖ ^ 2 =
          ((c1 : ℝ) + (c2 : ℝ)) * ∑ i : I, ∑ j : I, ‖r i j‖ ^ 2 := by
        rw [hexpand]
        have hsplit : ∑ i : I, ∑ k : I, ∑ σ : Equiv.Perm I, inner ℝ (r i (σ i)) (r k (σ k)) =
            ∑ i : I, ((c1 : ℝ) * ∑ j : I, ‖r i j‖ ^ 2 +
              (-(c2 : ℝ) * ∑ k ∈ Finset.univ.erase i, ∑ j : I, inner ℝ (r i j) (r k j))) := by
          apply Finset.sum_congr rfl
          intro i _
          have hadd := (Finset.add_sum_erase Finset.univ
            (fun k => ∑ σ : Equiv.Perm I, inner ℝ (r i (σ i)) (r k (σ k)))
            (Finset.mem_univ i)).symm
          rw [hadd, hdiag i]
          congr 1
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k hk
          exact hoff i k (Finset.mem_erase.mp hk).1.symm
        rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        have hoff_total : ∑ i : I, ∑ k ∈ Finset.univ.erase i, ∑ j : I, inner ℝ (r i j) (r k j) =
            -∑ i : I, ∑ j : I, ‖r i j‖ ^ 2 := by
          calc ∑ i : I, ∑ k ∈ Finset.univ.erase i, ∑ j : I, inner ℝ (r i j) (r k j)
              = ∑ i : I, ∑ j : I, ∑ k ∈ Finset.univ.erase i, inner ℝ (r i j) (r k j) := by
                  apply Finset.sum_congr rfl
                  intro i _
                  exact Finset.sum_comm
            _ = ∑ i : I, ∑ j : I, inner ℝ (r i j) (∑ k ∈ Finset.univ.erase i, r k j) := by
                  apply Finset.sum_congr rfl
                  intro i _
                  apply Finset.sum_congr rfl
                  intro j _
                  rw [inner_sum]
            _ = ∑ i : I, ∑ j : I, -(‖r i j‖ ^ 2) := by
                  apply Finset.sum_congr rfl
                  intro i _
                  apply Finset.sum_congr rfl
                  intro j _
                  have herase : ∑ k ∈ Finset.univ.erase i, r k j = -r i j := by
                    have hadd := Finset.add_sum_erase Finset.univ (fun k => r k j) (Finset.mem_univ i)
                    rw [hr_col j] at hadd
                    exact eq_neg_of_add_eq_zero_right hadd
                  rw [herase, inner_neg_right, real_inner_self_eq_norm_sq]
            _ = -∑ i : I, ∑ j : I, ‖r i j‖ ^ 2 := by
                  simp only [Finset.sum_neg_distrib]
        rw [hoff_total]
        ring
      rw [htotal_var, hN_eq, hc1_eq_c2]
      ring
