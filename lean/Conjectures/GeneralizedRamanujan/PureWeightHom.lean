import Mathlib

theorem Conjectures.GeneralizedRamanujan.PureWeightHom : (by
  classical
  exact ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (W : Type) [AddCommGroup W] [Module ℂ W] (S : Module.End ℂ V) (T : Module.End ℂ W) (f : V →ₗ[ℂ] W) (a b : ℂ) (m n : ℕ), a ≠ b → (S-a • 1)^m=0 → (T-b • 1)^n=0 → (∀ x, f (S x)=T (f x)) → f=0) := by
  classical
  intro V _ _ W _ _ S T f a b m n hab hS hT hcomm
  have hshift : ∀ x : V, f ((S - a • (1 : Module.End ℂ V)) x) = (T - a • (1 : Module.End ℂ W)) (f x) := by
    intro x
    simp [hcomm x]
  have key : ∀ (k : ℕ) (x : V), f (((S - a • (1 : Module.End ℂ V)) ^ k) x) = (((T - a • (1 : Module.End ℂ W)) ^ k) (f x)) := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      rw [pow_succ', mul_apply_eq_comp, hshift, ih, pow_succ', mul_apply_eq_comp]
  have hB : ∀ x : V, ((T - a • (1 : Module.End ℂ W)) ^ m) (f x) = 0 := by
    intro x
    rw [← key m x, hS]
    simp
  have hinj : ∀ w : W, (T - a • (1 : Module.End ℂ W)) w = 0 → w = 0 := by
    intro w hw
    have hTw : (T - b • (1 : Module.End ℂ W)) w = (a - b) • w := by
      have h1 : T w - a • w = 0 := by simpa using hw
      have h2 : T w = a • w := sub_eq_zero.mp h1
      rw [show (T - b • (1 : Module.End ℂ W)) w = T w - b • w by simp]
      rw [h2, sub_smul]
    have hN : ∀ k : ℕ, ((T - b • (1 : Module.End ℂ W)) ^ k) w = (a - b) ^ k • w := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hTw, smul_smul, ← pow_succ]
    have h0 : ((T - b • (1 : Module.End ℂ W)) ^ n) w = 0 := by
      rw [hT]
      simp
    have hpow : (a - b) ^ n • w = 0 := by
      rw [← hN n]
      exact h0
    have hne : (a - b) ^ n ≠ 0 := pow_ne_zero n (sub_ne_zero.mpr hab)
    exact (smul_eq_zero.mp hpow).resolve_left hne
  have hzero : ∀ k : ℕ, ∀ y : W, ((T - a • (1 : Module.End ℂ W)) ^ k) y = 0 → y = 0 := by
    intro k
    induction k with
    | zero =>
      intro y hy
      simpa using hy
    | succ k ih =>
      intro y hy
      rw [pow_succ', mul_apply_eq_comp] at hy
      exact ih y (hinj _ hy)
  apply LinearMap.ext
  intro x
  have hx : ((T - a • (1 : Module.End ℂ W)) ^ m) (f x) = 0 := hB x
  simpa using hzero m (f x) hx
