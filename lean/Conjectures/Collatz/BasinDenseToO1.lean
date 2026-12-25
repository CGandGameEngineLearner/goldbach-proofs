import Mathlib

theorem Conjectures.Collatz.BasinDenseToO1 : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let R : ℕ → ℕ → Prop := fun x t => ∃ k : ℕ, Tn k x = t; let cnt : ℕ → (ℕ → Prop) → ℕ := fun n p => (@Finset.filter ℕ p (fun i => Classical.propDecidable (p i)) (Finset.range n)).card; let F : ℕ → ℕ → ℝ := fun t X => (cnt X (fun i => R (i + 1) t) : ℝ); (∀ t : ℕ, 0 < t → t % 2 = 1 → t % 3 ≠ 0 → ∃ c : ℝ, 0 < c ∧ ∃ A : ℕ, ∀ X : ℕ, A ≤ X → c * X ≤ F t X) → (∀ ε : ℝ, 0 < ε → ∀ A : ℕ, ∃ X H : ℕ, A ≤ X ∧ 0 < X ∧ (1 - ε) * X ≤ (cnt X (fun i => ∃ k : ℕ, k ≤ H ∧ Tn k (i + 1) = 1) : ℝ)) → (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; ∀ x : ℕ, x ≥ 1 → ∃ k : ℕ, Tn k x = 1))) := by
  classical
  intro T f R cnt F hdens hfull
  change ∀ x : ℕ, x ≥ 1 → R x 1
  have hf (k x : ℕ) : f (k+1) x = T (f k x) := rfl
  have hadd (a b x : ℕ) : f (a+b) x = f b (f a x) := by
    induction b with
    | zero => rfl
    | succ b ih => rw [Nat.add_succ, hf, hf, ih]
  have hcycle (k : ℕ) : f k 1 = 1 ∨ f k 1 = 2 := by
    induction k with
    | zero => exact Or.inl rfl
    | succ k ih =>
      rw [hf]
      rcases ih with h | h
      · rw [h]
        exact Or.inr rfl
      · rw [h]
        exact Or.inl rfl
  have hback (x : ℕ) : R (T x) 1 → R x 1 := by
    rintro ⟨k, hk⟩
    refine ⟨1+k, ?_⟩
    rw [hadd]
    exact hk
  have hunit (t : ℕ) (ht : 0 < t) (hodd : t % 2 = 1) (h3 : t % 3 ≠ 0) : R t 1 := by
    by_contra hbad
    obtain ⟨c, hc, A, hA⟩ := hdens t ht hodd h3
    obtain ⟨X, H, hX, hXp, hden⟩ := hfull (c/2) (by linarith) A
    have hg := hA X hX
    let p (i : ℕ) := ∃ k : ℕ, k ≤ H ∧ f k (i+1) = 1
    let q (i : ℕ) := R (i+1) t
    let S := @Finset.filter ℕ p (fun i => Classical.propDecidable (p i)) (Finset.range X)
    let U := @Finset.filter ℕ q (fun i => Classical.propDecidable (q i)) (Finset.range X)
    have hs : Disjoint S U := by
      rw [Finset.disjoint_left]
      intro i hi hj
      obtain ⟨_, a, _, ha⟩ := (@Finset.mem_filter ℕ p (fun i => Classical.propDecidable (p i)) (Finset.range X) i).mp hi
      obtain ⟨_, b, hb⟩ := (@Finset.mem_filter ℕ q (fun i => Classical.propDecidable (q i)) (Finset.range X) i).mp hj
      apply hbad
      by_cases hab : a ≤ b
      · have h' : f (b-a) 1 = t := by rw [← ha, ← hadd, Nat.add_sub_of_le hab, hb]
        rcases hcycle (b-a) with h₁ | h₂
        · exact ⟨0, h'.symm.trans h₁⟩
        · have e : t = 2 := h'.symm.trans h₂
          exact ⟨1, by rw [e]; decide⟩
      · refine ⟨a-b, ?_⟩
        rw [← hb, ← hadd, Nat.add_sub_of_le (by omega : b ≤ a), ha]
    have hsub : S ∪ U ⊆ Finset.range X :=
      Finset.union_subset (@Finset.filter_subset ℕ p (fun i => Classical.propDecidable (p i)) _) (@Finset.filter_subset ℕ q (fun i => Classical.propDecidable (q i)) _)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hs, Finset.card_range] at hcard
    have hsum : (S.card : ℝ) + (U.card : ℝ) ≤ X := by exact_mod_cast hcard
    change (1-c/2) * (X : ℝ) ≤ (S.card : ℝ) at hden
    change c * (X : ℝ) ≤ (U.card : ℝ) at hg
    have hxreal : (0 : ℝ) < X := by exact_mod_cast hXp
    have hcx := mul_pos hc hxreal
    nlinarith
  have hnonthree (x : ℕ) (hp : 0 < x) (h3 : x % 3 ≠ 0) : R x 1 := by
    induction x using Nat.strong_induction_on with
    | ind x ih =>
      by_cases he : x % 2 = 0
      · apply hback
        have ht : T x = x/2 := by simp [T, he]
        rw [ht]
        exact ih _ (by omega) (by omega) (by omega)
      · exact hunit x hp (by omega) h3
  intro x hx
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    apply hback
    by_cases he : x % 2 = 0
    · have ht : T x = x/2 := by simp [T, he]
      rw [ht]
      exact ih _ (by omega) (by omega)
    · have ht : T x = (3*x+1)/2 := by simp [T, he]
      rw [ht]
      exact hnonthree _ (by omega) (by omega)
