import Mathlib

theorem Conjectures.GeneralizedRamanujan.LongestWeightTransport : (by
  classical
  exact ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (I : Type) (p : Equiv.Perm I) (T : I → Module.End ℂ V) (u : V ≃ₗ[ℂ] V) (a : I → ℂ) (k : I → ℕ) (v : V), (∀ i x, u (T i x)=T (p i) (u x)) → ((∀ i, ((T i-a i • 1)^(k i)) v=0) ↔ ∀ i, ((T (p i)-a i • 1)^(k i)) (u v)=0)) := by
  intro V _ _ I p T u a k v h
  have step : ∀ (i : I) (x : V), u ((T i - a i • 1) x) = (T (p i) - a i • 1) (u x) := by
    intro i x
    simp [h i x]
  have key : ∀ (i : I) (n : ℕ) (x : V), u (((T i - a i • 1)^n) x) = ((T (p i) - a i • 1)^n) (u x) := by
    intro i n
    induction n with
    | zero => intro x; simp
    | succ n ih =>
      intro x
      rw [pow_succ, pow_succ, mul_apply_eq_comp, mul_apply_eq_comp, ih, step]
  constructor
  · intro H i
    rw [← key i (k i) v, H i, map_zero]
  · intro H i
    have h0 : u (((T i - a i • 1)^(k i)) v) = 0 := by rw [key i (k i) v]; exact H i
    exact u.injective (by rw [h0, map_zero])
