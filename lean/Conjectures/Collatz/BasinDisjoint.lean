import Mathlib

theorem Conjectures.Collatz.BasinDisjoint : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let R : ℕ → ℕ → Prop := fun x t => ∃ k : ℕ, Tn k x = t; let cnt : ℕ → (ℕ → Prop) → ℕ := fun n p => (@Finset.filter ℕ p (fun i => Classical.propDecidable (p i)) (Finset.range n)).card; let F : ℕ → ℕ → ℝ := fun t X => (cnt X (fun i => R (i + 1) t) : ℝ); ∀ t : ℕ, ¬ R t 1 → ∀ X : ℕ, F 1 X + F t X ≤ X)) := by
  classical
  intro T U R cnt F t ht X
  have cat (a b x : ℕ) : U (a+b) x = U b (U a x) := by
    induction b with
    | zero => rfl
    | succ b ih =>
      change T (U (a+b) x) = T (U b (U a x))
      exact congrArg T ih
  have trap (k : ℕ) : U k 1 = 1 ∨ U k 1 = 2 := by
    induction k with
    | zero => exact Or.inl rfl
    | succ k ih =>
      change T (U k 1) = 1 ∨ T (U k 1) = 2
      rcases ih with h|h <;> rw [h]
      · exact Or.inr rfl
      · exact Or.inl rfl
  let A := (Finset.range X).filter fun i => R (i+1) 1
  let B := (Finset.range X).filter fun i => R (i+1) t
  have dis : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    obtain ⟨a,ha⟩ := (Finset.mem_filter.mp hi).2
    obtain ⟨b,hb⟩ := (Finset.mem_filter.mp hj).2
    apply ht
    rcases le_total b a with h|h
    · exact ⟨a-b,by rw [←hb,←cat,Nat.add_sub_of_le h,ha]⟩
    have hit : U (b-a) 1 = t := by rw [←ha,←cat,Nat.add_sub_of_le h,hb]
    rcases trap (b-a) with h1|h2
    · exact ⟨0,by rw [←hit,h1];rfl⟩
    · exact ⟨1,by rw [←hit,h2];change T 2 = 1;norm_num [T]⟩
  have card := Finset.card_le_card (show A ∪ B ⊆ Finset.range X from
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  rw [Finset.card_union_of_disjoint dis, Finset.card_range] at card
  change (A.card : ℝ) + B.card ≤ X
  exact_mod_cast card
