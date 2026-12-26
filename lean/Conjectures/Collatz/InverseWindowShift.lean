import Conjectures.Collatz.InverseWindowShift.Solve
import Conjectures.Collatz.InverseWindowShift.Far

theorem Conjectures.Collatz.InverseWindowShift : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let I : ℕ → Finset ℕ := fun n => Finset.Ico (2 ^ n) (2 ^ (n + 1)); let q : ℕ → ℕ := fun k => 2 * 3 ^ (k - 1); ∀ n m k y p L : ℕ, 0 < k → 0 < p → m ≤ n → 4 ≤ L → k ≤ 3 ^ (L * (L + 1) / 2) → 3 ^ (L + 4) * k ≤ m → 3 ^ k < y → y < 2 * 3 ^ k → y % 3 ≠ 0 → let l := min n (m + Nat.log 2 (3 ^ k)); let B : ℝ := (Nat.choose l k : ℝ) / (q k : ℝ); let U : ℕ → ℕ := fun a => ((I n).filter (fun x => a ≤ x ∧ x < a + 2 ^ m ∧ Tn n x = y)).card; let sep : (Fin p → ℕ) → Prop := fun a => ∀ i j : Fin p, i < j → a i + 2 ^ m ≤ a j; (∀ a : Fin p → ℕ, sep a → ∃ i : Fin p, (U (a i) : ℝ) ≤ B / (p : ℝ) + 600 * (k : ℝ) * B / (l : ℝ)) ∧ (p ≤ 2 → ∃ a : Fin p → ℕ, sep a ∧ ∀ i : Fin p, B / (p : ℝ) ≤ (U (a i) : ℝ) + 1 + 120 * k * B / ((p : ℝ) * l)) ∧ (3 ≤ p → ∀ a : Fin p → ℕ, sep a → ∃ i : Fin p, (U (a i) : ℝ) ≤ 400 * k * B / (l : ℝ)))) := by
  classical
  intro T X I q n m k y p L hk hp hm hl hc hn hlo hhi hy l B U sep
  have hw (a : ℕ) : U a = (IWIN.win m a (IWIN.pool n y)).card := by
    apply congrArg Finset.card
    ext x
    change x ∈ ((Finset.Ico (2 ^ n) (2 ^ (n + 1))).filter (fun x =>
      a ≤ x ∧ x < a + 2 ^ m ∧ Branch26.X n x = y)) ↔ _
    simp only [IWIN.win,IWIN.pool,Finset.mem_filter]
    tauto
  simp_rw [hw]
  exact IWIN.solve hk hp hm hl hc hn hlo hhi hy (IWIN.outside hk hm hl hc hn hlo hhi)
