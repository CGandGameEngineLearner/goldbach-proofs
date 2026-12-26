import Mathlib

theorem Conjectures.MolsTen.LmsrBoundedLoss : ∀ (n : ℕ) (b : ℝ) (q : Fin n → ℝ) (i : Fin n), 0 < b → q i - (b * Real.log (∑ j, Real.exp (q j / b)) - b * Real.log n) ≤ b * Real.log n := by
  intro n b q i hb
  have hexple : Real.exp (q i / b) ≤ ∑ j, Real.exp (q j / b) :=
    Finset.single_le_sum (fun j _ => (Real.exp_pos _).le) (Finset.mem_univ i)
  have hlog : q i / b ≤ Real.log (∑ j, Real.exp (q j / b)) := by
    have h := Real.log_le_log (Real.exp_pos _) hexple
    rwa [Real.log_exp] at h
  have hqi : q i ≤ b * Real.log (∑ j, Real.exp (q j / b)) := by
    have h := (div_le_iff₀ hb).mp hlog
    linarith [h]
  have hn : (1 : ℝ) ≤ n := by
    have hi := i.2
    exact_mod_cast (by omega : 1 ≤ n)
  have hlogn : 0 ≤ Real.log n := Real.log_nonneg hn
  have hprod : 0 ≤ b * Real.log n := mul_nonneg hb.le hlogn
  linarith
