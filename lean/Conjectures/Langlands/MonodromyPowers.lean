import Mathlib

/-
Manuscript correspondence (EDGE-Public, function-field-ramanujan-and-reciprocity,
02-local-parameters/paper.md, Volume 2, V1):
If Frobenius F and monodromy N commute up to a scalar q (F * N = q • (N * F))
with q ≠ 0, then for all a b : ℕ,
  F^a * N^b = q^(a*b) • (N^b * F^a).
Step 1 proves the one-step twisted relation F^a * N = q^a • (N * F^a) by
induction on a; step 2 proves the general statement by induction on b.
-/
theorem Conjectures.Langlands.MonodromyPowers : (by
  classical
  exact ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (F N : Module.End ℂ V) (q : ℂ), q ≠ 0 → F*N=q • (N*F) → ∀ a b : ℕ, F^a*N^b=(q^(a*b)) • (N^b*F^a)) := by
  classical
  intro V _ _ F N q _hq h a b
  have hFn : ∀ a : ℕ, F ^ a * N = (q ^ a) • (N * F ^ a) := by
    intro a
    induction a with
    | zero => simp
    | succ a ih =>
      calc F ^ (a + 1) * N
          = (F * F ^ a) * N := by rw [pow_succ']
        _ = F * (F ^ a * N) := by rw [mul_assoc]
        _ = F * (q ^ a • (N * F ^ a)) := by rw [ih]
        _ = q ^ a • (F * (N * F ^ a)) := by rw [mul_smul_comm]
        _ = q ^ a • ((F * N) * F ^ a) := by rw [← mul_assoc]
        _ = q ^ a • ((q • (N * F)) * F ^ a) := by rw [h]
        _ = q ^ a • (q • ((N * F) * F ^ a)) := by rw [smul_mul_assoc]
        _ = (q ^ a * q) • ((N * F) * F ^ a) := by rw [smul_smul]
        _ = q ^ (a + 1) • ((N * F) * F ^ a) := by rw [pow_succ]
        _ = q ^ (a + 1) • (N * (F * F ^ a)) := by rw [mul_assoc]
        _ = q ^ (a + 1) • (N * F ^ (a + 1)) := by rw [← pow_succ']
  induction b with
  | zero => simp
  | succ b ih =>
    calc F ^ a * N ^ (b + 1)
        = F ^ a * (N ^ b * N) := by rw [pow_succ]
      _ = (F ^ a * N ^ b) * N := by rw [← mul_assoc]
      _ = (q ^ (a * b) • (N ^ b * F ^ a)) * N := by rw [ih]
      _ = q ^ (a * b) • ((N ^ b * F ^ a) * N) := by rw [smul_mul_assoc]
      _ = q ^ (a * b) • (N ^ b * (F ^ a * N)) := by rw [mul_assoc]
      _ = q ^ (a * b) • (N ^ b * (q ^ a • (N * F ^ a))) := by rw [hFn a]
      _ = q ^ (a * b) • (q ^ a • (N ^ b * (N * F ^ a))) := by rw [mul_smul_comm]
      _ = (q ^ (a * b) * q ^ a) • (N ^ b * (N * F ^ a)) := by rw [smul_smul]
      _ = (q ^ (a * b) * q ^ a) • ((N ^ b * N) * F ^ a) := by rw [← mul_assoc]
      _ = (q ^ (a * b) * q ^ a) • (N ^ (b + 1) * F ^ a) := by rw [← pow_succ]
      _ = q ^ (a * (b + 1)) • (N ^ (b + 1) * F ^ a) := by
            rw [← pow_add, ← Nat.mul_succ]
