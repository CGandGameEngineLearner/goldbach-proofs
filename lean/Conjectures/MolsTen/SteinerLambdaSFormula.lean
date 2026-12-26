import Mathlib

theorem Conjectures.MolsTen.SteinerLambdaSFormula : ∀ (v k t s lam lams b : ℕ) (B : Fin b → Finset (Fin v)) (S : Finset (Fin v)), (∀ i : Fin b, (B i).card = k) → (∀ T : Finset (Fin v), T.card = t → (Finset.univ.filter (fun i => T ⊆ B i)).card = lam) → S.card = s → s ≤ t → (Finset.univ.filter (fun i => S ⊆ B i)).card = lams → lams * Nat.choose (k - s) (t - s) = lam * Nat.choose (v - s) (t - s) := by
  intro v k t s lam lams b B S hcard hlam hScard hst hlams
  classical
  -- Count of t-sets between S and a fixed superset U of size u
  have hbetween : ∀ U : Finset (Fin v), S ⊆ U →
      (Finset.univ.filter (fun T : Finset (Fin v) =>
        T.card = t ∧ S ⊆ T ∧ T ⊆ U)).card
        = Nat.choose (U.card - s) (t - s) := by
    intro U hSU
    have hbij : (Finset.univ.filter (fun T : Finset (Fin v) =>
          T.card = t ∧ S ⊆ T ∧ T ⊆ U)).card
        = ((U \ S).powersetCard (t - s)).card := by
      apply Finset.card_bij (fun T _ => T \ S)
      · intro T hT
        rw [Finset.mem_filter] at hT
        obtain ⟨_, hTcard, hST, hTU⟩ := hT
        rw [Finset.mem_powersetCard]
        constructor
        · intro x hx
          rw [Finset.mem_sdiff] at hx ⊢
          exact ⟨hTU hx.1, hx.2⟩
        · rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hST, hTcard, hScard]
      · intro T₁ hT₁ T₂ hT₂ hEq
        rw [Finset.mem_filter] at hT₁ hT₂
        have h1 : S ∪ (T₁ \ S) = T₁ := Finset.union_sdiff_of_subset hT₁.2.2.1
        have h2 : S ∪ (T₂ \ S) = T₂ := Finset.union_sdiff_of_subset hT₂.2.2.1
        rw [← h1, ← h2, hEq]
      · intro W hW
        rw [Finset.mem_powersetCard] at hW
        refine ⟨S ∪ W, ?_, ?_⟩
        · rw [Finset.mem_filter]
          have hdisj : Disjoint S W := by
            rw [Finset.disjoint_left]
            intro x hxS hxW
            have hx := hW.1 hxW
            rw [Finset.mem_sdiff] at hx
            exact hx.2 hxS
          refine ⟨Finset.mem_univ _, ?_, Finset.subset_union_left, ?_⟩
          · rw [Finset.card_union_of_disjoint hdisj, hScard, hW.2]
            omega
          · apply Finset.union_subset hSU
            intro x hx
            have hx' := hW.1 hx
            rw [Finset.mem_sdiff] at hx'
            exact hx'.1
        · have hdisj : Disjoint S W := by
            rw [Finset.disjoint_left]
            intro x hxS hxW
            have hx := hW.1 hxW
            rw [Finset.mem_sdiff] at hx
            exact hx.2 hxS
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_union]
          constructor
          · rintro ⟨h | h, hS⟩
            · exact absurd h hS
            · exact h
          · intro hxW
            refine ⟨Or.inr hxW, ?_⟩
            intro hxS
            exact Finset.disjoint_left.mp hdisj hxS hxW
    rw [hbij, Finset.card_powersetCard, Finset.card_sdiff,
      Finset.inter_eq_left.mpr hSU, hScard]
  -- Double count pairs (i, T) with S ⊆ T ⊆ B i, |T| = t, via indicators
  set F := Finset.univ.filter (fun T : Finset (Fin v) => T.card = t ∧ S ⊆ T) with hF
  have hFcard : F.card = Nat.choose (v - s) (t - s) := by
    have h := hbetween Finset.univ (Finset.subset_univ S)
    have heq : Finset.univ.filter (fun T : Finset (Fin v) =>
          T.card = t ∧ S ⊆ T ∧ T ⊆ Finset.univ) = F := by
      ext T
      simp [hF, and_assoc]
    rw [heq, Finset.card_univ, Fintype.card_fin] at h
    exact h
  have hLHS : ∑ i : Fin b, ∑ T ∈ F, (if T ⊆ B i then 1 else 0)
      = lams * Nat.choose (k - s) (t - s) := by
    have hinner : ∀ i : Fin b,
        ∑ T ∈ F, (if T ⊆ B i then 1 else 0)
          = if S ⊆ B i then Nat.choose (k - s) (t - s) else 0 := by
      intro i
      rw [Finset.sum_boole]
      by_cases hSi : S ⊆ B i
      · rw [if_pos hSi]
        have heq : F.filter (fun T => T ⊆ B i)
            = Finset.univ.filter (fun T : Finset (Fin v) =>
                T.card = t ∧ S ⊆ T ∧ T ⊆ B i) := by
          ext T
          simp [hF, and_assoc]
        rw [heq, hbetween (B i) hSi, hcard i]
        exact Nat.cast_id _
      · rw [if_neg hSi]
        have hempty : F.filter (fun T => T ⊆ B i) = ∅ := by
          apply Finset.eq_empty_of_forall_notMem
          intro T hT
          rw [Finset.mem_filter] at hT
          rw [hF, Finset.mem_filter] at hT
          exact hSi (Finset.Subset.trans hT.1.2.2 hT.2)
        rw [hempty, Finset.card_empty]
        simp
    rw [Finset.sum_congr rfl (fun i _ => hinner i)]
    have hcong : ∀ i : Fin b,
        (if S ⊆ B i then Nat.choose (k - s) (t - s) else 0)
          = Nat.choose (k - s) (t - s) * (if S ⊆ B i then 1 else 0) := by
      intro i
      by_cases h : S ⊆ B i <;> simp [h]
    rw [Finset.sum_congr rfl (fun i _ => hcong i), ← Finset.mul_sum,
      Finset.sum_boole, hlams, Nat.cast_id]
    ring
  have hRHS : ∑ i : Fin b, ∑ T ∈ F, (if T ⊆ B i then 1 else 0)
      = lam * Nat.choose (v - s) (t - s) := by
    rw [Finset.sum_comm]
    have hinner : ∀ T ∈ F, ∑ i : Fin b, (if T ⊆ B i then 1 else 0) = lam := by
      intro T hT
      rw [hF, Finset.mem_filter] at hT
      rw [Finset.sum_boole, hlam T hT.2.1]
      exact Nat.cast_id _
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, hFcard, smul_eq_mul]
    ring
  rw [hLHS] at hRHS
  exact hRHS
