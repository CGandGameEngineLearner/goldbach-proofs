import Mathlib

theorem Conjectures.GeneralizedRamanujan.GalleryCoefficient : (by
  classical
  exact ∀ (V : ℕ → Type) [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] (T : ∀ i, V i →ₗ[ℂ] V (i+1)) (l : ∀ i, V i →ₗ[ℂ] ℂ) (c : ℕ → ℂ) (v : ∀ i, V i), (∀ i x, l (i+1) (T i x)=c i*l i x) → (∀ i, v (i+1)=T i (v i)) → ∀ n, l n (v n)=(∏ i ∈ Finset.range n, c i)*l 0 (v 0)) := by
  intro V _ _ T l c v hT hv n
  induction n with
  | zero => simp
  | succ n ih =>
      rw [hv n, hT n (v n), ih, Finset.prod_range_succ]
      ring
