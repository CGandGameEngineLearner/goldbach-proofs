import Conjectures.TriangleLogSaving.Db10.Defs

open Finset
namespace PathB

private theorem fibers (E T : Finset ℕ) (p : ℕ → Prop) [DecidablePred p] (f : ℕ → ℕ) :
    (∑ v ∈ T, ((E.filter fun e => p e ∧ f e = v).card : ℝ)) =
      ((E.filter fun e => p e ∧ f e ∈ T).card : ℝ) := by
  simpa only [filter_filter, Nat.cast_sum] using
    congrArg Nat.cast (α := ℕ) (β := ℝ) (sum_card_fiberwise_eq_card_filter (E.filter p) T f)

theorem cut (s : ℕ) (E V : Finset ℕ) (i a b : ℕ → ℕ) (hs : 1 ≤ s)
    (he : ∀ e ∈ E, i e < s ∧ a e ∈ V ∧ b e ∈ V)
    (hn : ¬ ∃ g, route s E i a b g) : score E i ≤ loss s E V i a b := by
  classical
  let R := fun j => V.filter fun v => ∃ g, route j E i a b g ∧
    ∀ t, t+1 = j → b (g t) = v
  let F := fun j => E.filter fun e => i e = j ∧ a e ∈ R j
  have extend (j e : ℕ) (h : e ∈ F j) : b e ∈ R (j+1) := by
    obtain ⟨heE, hij, ha⟩ := mem_filter.mp h
    obtain ⟨_, g, hg, hb⟩ := mem_filter.mp ha
    refine mem_filter.mpr ⟨(he e heE).2.2, Function.update g j e, ⟨?_, ?_⟩, ?_⟩
    · intro t ht
      by_cases h : t = j
      · subst t
        simpa using And.intro heE hij
      · rw [Function.update_of_ne h]
        exact hg.1 t (by omega)
    · intro t ht
      rw [Function.update_of_ne (show t ≠ j by omega)]
      by_cases h : t+1 = j
      · rw [h, Function.update_self]
        exact hb t h
      · rw [Function.update_of_ne h]
        exact hg.2 t (by omega)
    · intro t ht
      simp [show t = j by omega]
  have bound (j : ℕ) : score E i ≤ (F j).card + loss (j+1) E V i a b := by
    induction j with
    | zero =>
      have h : E.filter (fun e => i e = 0) ⊆ F 0 := by
        intro e h
        obtain ⟨heE, hi⟩ := mem_filter.mp h
        refine mem_filter.mpr ⟨heE, hi, mem_filter.mpr ⟨(he e heE).2.1, i, ?_, ?_⟩⟩
        · simp [route]
        · simp
      simpa [score, loss] using (Nat.cast_le (α := ℝ)).mpr (card_le_card h)
    | succ j ih =>
      have hsub : F j ⊆ E.filter (fun e => i e+1 = j+1 ∧ b e ∈ R (j+1)) := by
        intro e h
        obtain ⟨heE, hi, _⟩ := mem_filter.mp h
        exact mem_filter.mpr ⟨heE, by omega, extend j e h⟩
      have hle := (Nat.cast_le (α := ℝ)).mpr (card_le_card hsub)
      have hsum : -(∑ v ∈ R (j+1), diff E i a b (j+1) v) ≤
          ∑ v ∈ V, |diff E i a b (j+1) v| := by
        rw [← sum_neg_distrib]
        exact (sum_le_sum fun v _ => neg_le_abs _).trans
          (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => abs_nonneg _)
      unfold diff at hsum
      rw [sum_sub_distrib, fibers, fibers] at hsum
      unfold loss at ih ⊢
      rw [sum_Ico_succ_top (show 1 ≤ j+1 by omega)]
      unfold F at ih hle ⊢
      unfold diff
      unfold diff at ih
      linarith
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show s ≠ 0 by omega)
  have hzero : F j = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e h
    obtain ⟨_, g, hg, _⟩ := mem_filter.mp (extend j e h)
    exact hn ⟨g, hg⟩
  simpa [hzero] using bound j

end PathB
