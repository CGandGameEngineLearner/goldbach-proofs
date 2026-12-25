import Mathlib

theorem Conjectures.Collatz.BasinCellsToDense : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let R : ℕ → ℕ → Prop := fun x t => ∃ k : ℕ, Tn k x = t; let cnt : ℕ → (ℕ → Prop) → ℕ := fun n p => (@Finset.filter ℕ p (fun i => Classical.propDecidable (p i)) (Finset.range n)).card; let F : ℕ → ℕ → ℝ := fun t X => (cnt X (fun i => R (i + 1) t) : ℝ); let L : ℕ → ℕ := fun X => Nat.ceil (Real.exp (Real.rpow (Real.log X) (1 / 9))); let K : ℕ → ℕ := fun X => Nat.floor ((2 * (X : ℝ)) / Real.rpow (Real.log X) (1 / 10)) / L X; let hi : ℕ → ℕ → ℕ → ℕ → ℕ := fun t X l k => cnt k (fun j => ∃ i : ℕ, i < l ∧ R (X + 1 + j * l + i) t); let lo : ℕ → ℕ → ℕ → ℕ → ℕ := fun t X l k => cnt k (fun j => ∀ i : ℕ, i < l → R (X + 1 + j * l + i) t); (∀ t : ℕ, 0 < t → ∀ ε : ℝ, 0 < ε → ∃ A : ℕ, ∀ X : ℕ, A ≤ X → 0 < X ∧ 0 < L X ∧ 0 < K X ∧ F t (2 * X) / (2 * (X : ℝ)) - ε ≤ (lo t X (L X) (K X) : ℝ) / K X ∧ (hi t X (L X) (K X) : ℝ) / K X ≤ F t (2 * X) / (2 * (X : ℝ)) + ε) → (∀ ε : ℝ, 0 < ε → ∀ A : ℕ, ∃ X : ℕ, A ≤ X ∧ 0 < X ∧ 0 < K X ∧ (1 - ε) * (K X : ℝ) ≤ hi 1 X (L X) (K X)) → ∀ ε : ℝ, 0 < ε → ∀ A : ℕ, ∃ X H : ℕ, A ≤ X ∧ 0 < X ∧ (1 - ε) * X ≤ (cnt X (fun i => ∃ k : ℕ, k ≤ H ∧ Tn k (i + 1) = 1) : ℝ))) := by
  classical
  intro T Tn R cnt F L K hi lo hcmp hhigh ε he A
  have hd : 0 < ε/2 := by linarith
  obtain ⟨B, hB⟩ := hcmp 1 (by omega) (ε/2) hd
  obtain ⟨X, hX, hXp, hK, hhi⟩ := hhigh (ε/2) hd (max A B)
  have hAX : A ≤ X := le_trans (le_max_left _ _) hX
  have hBX : B ≤ X := le_trans (le_max_right _ _) hX
  have hupper := (hB X hBX).2.2.2.2
  have hkpos : (0 : ℝ) < (K X : ℝ) := by exact_mod_cast hK
  have hxpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hXp
  have hlow : 1 - ε/2 ≤ (hi 1 X (L X) (K X) : ℝ) / (K X : ℝ) :=
    (le_div_iff₀ hkpos).2 hhi
  have hF : (1 - ε) * (2 * (X : ℝ)) ≤ F 1 (2*X) := by
    apply (le_div_iff₀ (by positivity : 0 < 2*(X : ℝ))).1
    linarith
  have bounded : ∀ N : ℕ, ∃ H : ℕ, ∀ x : ℕ, 1 ≤ x → x ≤ N →
      R x 1 → ∃ k : ℕ, k ≤ H ∧ Tn k x = 1 := by
    intro N
    induction N with
    | zero => exact ⟨0, fun x hp hl => by omega⟩
    | succ N ih =>
      obtain ⟨H, hH⟩ := ih
      by_cases hit : R (N+1) 1
      · obtain ⟨k, hk⟩ := hit
        refine ⟨max H k, ?_⟩
        intro x hp hl hx
        by_cases hh : x ≤ N
        · obtain ⟨j, hj, hEq⟩ := hH x hp hh hx
          exact ⟨j, le_trans hj (le_max_left _ _), hEq⟩
        · have hEq : x = N+1 := by omega
          exact ⟨k, le_max_right _ _, by simpa only [hEq] using hk⟩
      · refine ⟨H, ?_⟩
        intro x hp hl hx
        by_cases hh : x ≤ N
        · exact hH x hp hh hx
        · have hEq : x = N+1 := by omega
          exact (hit (hEq ▸ hx)).elim
  obtain ⟨H, hH⟩ := bounded (2*X)
  have hs :
      @Finset.filter ℕ (fun i => R (i+1) 1) (fun i => Classical.propDecidable (R (i+1) 1)) (Finset.range (2*X)) ⊆
      @Finset.filter ℕ (fun i => ∃ k : ℕ, k ≤ H ∧ Tn k (i+1) = 1)
        (fun i => Classical.propDecidable (∃ k : ℕ, k ≤ H ∧ Tn k (i+1) = 1)) (Finset.range (2*X)) := by
    intro i hi'
    obtain ⟨hiRange, hiR⟩ := Finset.mem_filter.mp hi'
    have hil := Finset.mem_range.mp hiRange
    exact (@Finset.mem_filter ℕ (fun i => ∃ k : ℕ, k ≤ H ∧ Tn k (i+1) = 1)
      (fun i => Classical.propDecidable (∃ k : ℕ, k ≤ H ∧ Tn k (i+1) = 1)) (Finset.range (2*X)) i).mpr
      ⟨hiRange, hH _ (by omega) (by omega) hiR⟩
  have hcount : F 1 (2*X) ≤ (cnt (2*X) (fun i => ∃ k : ℕ, k ≤ H ∧ Tn k (i+1) = 1) : ℝ) := by
    dsimp only [F, cnt]
    exact_mod_cast Finset.card_le_card hs
  refine ⟨2*X, H, by omega, by omega, ?_⟩
  push_cast
  exact hF.trans hcount
