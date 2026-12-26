import Mathlib

theorem Conjectures.GeneralizedRamanujan.JointScalarRead : (by
  classical
  exact ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (T : Module.End ℂ V) (x : V) (a b : ℂ) (k : ℕ), x ≠ 0 → T x=a • x → ((T-b • 1)^k) x=0 → a=b) := by
  intro V _ _ T x a b k hx he h
  have e (n : ℕ) : ((T - b • 1)^n) x = (a-b)^n • x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',mul_apply_eq_comp,ih,map_smul,pow_succ,mul_smul]
      simp [he,sub_smul]
  by_contra ne
  rw [e] at h
  exact (smul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr ne)) hx) h
