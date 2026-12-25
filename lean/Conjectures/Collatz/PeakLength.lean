import Mathlib

theorem Conjectures.Collatz.PeakLength : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let O : ℕ → ℕ → Finset ℕ := fun t x => (Finset.range t).filter (fun i => Tn i x % 2 = 1); let W : ℕ → ℕ → ℕ := fun t x => (O t x).card; ∀ x A : ℕ, x ≥ 1 → A > 0 → Tn A x = x → A ≤ 2 * W A x)) := by
  classical
  let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2
  let f : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k
  let W : ℕ → ℕ → ℕ := fun t x =>
    ((Finset.range t).filter (fun i => f i x % 2 = 1)).card
  change ∀ x A : ℕ, x ≥ 1 → A > 0 → f A x = x → A ≤ 2 * W A x
  intro x A hx _ ha
  have hf (t : ℕ) : f (t+1) x = T (f t x) := rfl
  have hp (t : ℕ) : 1 ≤ f t x := by
    induction t with
    | zero => exact hx
    | succ t ih =>
      rw [hf]
      dsimp [T]
      split <;> omega
  have hw (t : ℕ) : W (t+1) x = W t x + (if f t x % 2 = 1 then 1 else 0) := by
    dsimp [W]
    rw [Finset.range_add_one, Finset.filter_insert]
    split
    · simp [Finset.card_insert_of_notMem (by simp : t ∉ (Finset.range t).filter (fun i => f i x % 2 = 1))]
    · simp
  have hb (t : ℕ) : 2^t * f t x ≤ 4^(W t x)*x := by
    induction t with
    | zero => simp [W, f]
    | succ t ih =>
      rw [hf, hw]
      have hpos := hp t
      by_cases ho : f t x % 2 = 1
      · rw [if_pos ho]
        have hstep : 2*T (f t x) ≤ 4 * f t x := by
          dsimp [T]
          split <;> omega
        calc
          2^(t+1)*T (f t x) = 2^t * (2*T (f t x)) := by ring
          _ ≤ 2^t*(4*f t x) := Nat.mul_le_mul_left _ hstep
          _ = 4*(2^t*f t x) := by ring
          _ ≤ 4*(4^(W t x)*x) := Nat.mul_le_mul_left _ ih
          _ = 4^(W t x+1)*x := by ring
      · rw [if_neg ho, Nat.add_zero]
        have hstep : 2*T (f t x) = f t x := by
          dsimp [T]
          split <;> omega
        calc
          2^(t+1)*T (f t x) = 2^t*(2*T (f t x)) := by ring
          _ = 2^t*f t x := by rw [hstep]
          _ ≤ _ := ih
  have hh := hb A
  rw [ha] at hh
  have hc := Nat.le_of_mul_le_mul_right hh (by omega : 0 < x)
  have hpow : (2 : ℕ)^A ≤ 2^(2*W A x) := by
    rw [pow_mul]
    exact hc
  exact (pow_le_pow_iff_right₀ (by decide : (1:ℕ) < 2)).mp hpow
