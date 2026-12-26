import Mathlib

/-- EDGE-Public `papers/function-field-ramanujan-and-reciprocity/02-local-parameters/paper.md`
(commit 9eae387a), Volume 2, V1: iterating monodromy `N` on a Frobenius eigenvector `x`
with `F x = a • x` and `F (N y) = q • N (F y)` produces eigenvectors
`N^k x` with shifted eigenvalue `q^k * a`. -/
theorem Conjectures.Langlands.WeightChain : (by
  classical
  exact ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (F N : Module.End ℂ V) (q a : ℂ) (x : V), (∀ y, F (N y)=q • N (F y)) → F x=a • x → ∀ k : ℕ, F ((N^k) x)=(q^k*a) • ((N^k) x)) := by
  classical
  intro V _ _ F N q a x hFN hx k
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    have hstep : ((N ^ (k + 1)) x) = N ((N ^ k) x) := by
      rw [pow_succ']; rfl
    rw [hstep, hFN, ih, map_smul, smul_smul]
    congr 1
    rw [pow_succ']
    ring
