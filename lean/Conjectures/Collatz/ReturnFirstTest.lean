import Mathlib



theorem Conjectures.Collatz.ReturnFirstTest : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let P : ℕ → ℕ → Bool := fun r y : ℕ => decide (0 < y ∧ 0 < ((Finset.Icc 1 r).filter (fun a : ℕ => (Tn a y : ℕ) = y)).card); let Y : ℕ → ℕ → Bool := fun r y : ℕ => P r (Tn 2 y) && !(P r (T y)); (∀ n r x : ℕ, Y r (Tn n x) = true ↔ P r (Tn (n + 2) x) = true ∧ (∀ i : ℕ, i < n + 2 → P r (Tn i x) = false)))) := by
  intro T U P Y n r x
  have step (x i : ℕ) : U i (T x) = T (U i x) := by
    induction i with
    | zero => rfl
    | succ i ih => exact congrArg T ih
  have pers (y : ℕ) (h : P r y = true) : P r (T y) = true := by
    simp only [P,decide_eq_true_eq,Finset.card_pos,Finset.Nonempty,Finset.mem_filter] at *
    obtain ⟨hy,a,ha,e⟩ := h
    exact ⟨by dsimp [T]; split <;> omega,a,ha,(step y a).trans (congrArg T e)⟩
  have later (i j : ℕ) (h : i ≤ j) (e : P r (U i x) = true) : P r (U j x) = true := by
    induction j, h using Nat.le_induction with
    | base => exact e
    | succ j _ ih => exact pers _ ih
  have ey : Y r (U n x) = true ↔ P r (U (n+2) x) = true ∧ P r (U (n+1) x) = false := by
    change (P r (U (n+2) x) && !(P r (U (n+1) x))) = true ↔ _
    simp
  rw [ey]
  refine and_congr_right fun _ => ⟨?_,fun h => h (n+1) (by omega)⟩
  intro hf i hi
  by_contra! h
  have eq : P r (U i x) = true := by simpa using h
  have a := later i (n+1) (by omega) eq
  simp [hf] at a
