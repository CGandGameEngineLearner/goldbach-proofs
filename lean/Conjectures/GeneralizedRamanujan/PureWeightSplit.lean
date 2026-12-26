import Mathlib

theorem Conjectures.GeneralizedRamanujan.PureWeightSplit : (by
  classical
  exact ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (T : Module.End ℂ V) [FiniteDimensional ℂ V] (L : Submodule ℂ V) (a b : ℂ) (m n : ℕ), a ≠ b → (∀ x ∈ L, T x ∈ L) → (∀ x ∈ L, ((T-a • 1)^m) x=0) → (∀ x, ((T-b • 1)^n) x ∈ L) → ∃ W : Submodule ℂ V, IsCompl L W ∧ ∀ x ∈ W, T x ∈ W) := by
  classical
  intro V _ _ T _ L a b m n hab _ hLa hLb
  let W : Submodule ℂ V := LinearMap.ker ((T - b • 1) ^ n)
  have hcop_lin : IsCoprime (Polynomial.X - Polynomial.C a : Polynomial ℂ) (Polynomial.X - Polynomial.C b) := by
    refine ⟨Polynomial.C (b - a)⁻¹, -Polynomial.C (b - a)⁻¹, ?_⟩
    have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
    have h : (Polynomial.C (b - a)⁻¹) * (Polynomial.X - Polynomial.C a) +
        (-Polynomial.C (b - a)⁻¹) * (Polynomial.X - Polynomial.C b) =
        Polynomial.C ((b - a)⁻¹ * (b - a)) := by
      simp only [map_mul, map_sub]
      ring
    rw [h, inv_mul_cancel₀ hne, map_one]
  have hcop : IsCoprime ((Polynomial.X - Polynomial.C a) ^ m : Polynomial ℂ) ((Polynomial.X - Polynomial.C b) ^ n) :=
    hcop_lin.pow
  obtain ⟨u, v, huv⟩ := hcop
  have ha_eval : Polynomial.aeval T ((Polynomial.X - Polynomial.C a) ^ m) = (T - a • 1) ^ m := by
    simp [Algebra.smul_def]
  have hb_eval : Polynomial.aeval T ((Polynomial.X - Polynomial.C b) ^ n) = (T - b • 1) ^ n := by
    simp [Algebra.smul_def]
  have hbez : ∀ x : V,
      ((Polynomial.aeval T u) (((T - a • 1) ^ m) x)) +
      ((Polynomial.aeval T v) (((T - b • 1) ^ n) x)) = x := by
    intro x
    have h := congrArg (Polynomial.aeval T) huv
    rw [map_add, map_mul, map_mul, map_one, ha_eval, hb_eval] at h
    have hx := congrArg (fun f : Module.End ℂ V => f x) h
    simpa [mul_apply_eq_comp] using hx
  have hdisj : Disjoint L W := by
    rw [Submodule.disjoint_def]
    intro x hxL hxW
    have hx1 : ((T - a • 1) ^ m) x = 0 := hLa x hxL
    have hx2 : ((T - b • 1) ^ n) x = 0 := hxW
    have := hbez x
    rw [hx1, hx2, map_zero, map_zero, add_zero] at this
    exact this.symm
  have hsup : L ⊔ W = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hLpart : (Polynomial.aeval T v) (((T - b • 1) ^ n) x) ∈ L := by
      have hcomm : Commute (Polynomial.aeval T v) ((T - b • 1) ^ n) := by
        rw [← hb_eval]
        exact Commute.map (Commute.all _ _) (Polynomial.aeval T)
      -- Wait: L is T-invariant, so it is aeval T v invariant
      have hinv_p : ∀ (p : Polynomial ℂ) (y : V), y ∈ L → (Polynomial.aeval T p) y ∈ L := by
        intro p
        induction p using Polynomial.induction_on with
        | C c => intro y hy; simpa [Algebra.smul_def] using L.smul_mem c hy
        | add p q ihp ihq =>
          intro y hy
          simpa [map_add] using (L.1.1.2 (ihp y hy) (ihq y hy))
        | monomial k c ih =>
          intro y hy
          have : Polynomial.aeval T (Polynomial.C c * Polynomial.X ^ (k + 1)) y =
              T (Polynomial.aeval T (Polynomial.C c * Polynomial.X ^ k) y) := by
            simp [pow_succ', map_mul, mul_apply_eq_comp]
          rw [this]
          exact ‹∀ x ∈ L, T x ∈ L› _ (ih y hy)
      exact hinv_p v _ (hLb x)
    have hWpart : (Polynomial.aeval T u) (((T - a • 1) ^ m) x) ∈ W := by
      change ((T - b • 1) ^ n) ((Polynomial.aeval T u) (((T - a • 1) ^ m) x)) = 0
      have hcomm : Commute ((T - b • 1) ^ n) (Polynomial.aeval T u * (T - a • 1) ^ m) := by
        rw [← ha_eval, ← hb_eval, ← map_mul]
        exact (Commute.all ((Polynomial.X - Polynomial.C b) ^ n) (u * (Polynomial.X - Polynomial.C a) ^ m)).map (Polynomial.aeval T)
      have hx := congrArg (fun f : Module.End ℂ V => f x) hcomm.eq
      simp only [mul_apply_eq_comp] at hx
      rw [hx]
      have hL_ax : ((T - b • 1) ^ n) x ∈ L := hLb x
      have h0 : ((T - a • 1) ^ m) (((T - b • 1) ^ n) x) = 0 := hLa _ hL_ax
      rw [h0, map_zero]
    have hx := hbez x
    rw [← hx, add_comm]
    exact Submodule.mem_sup.mpr ⟨_, hLpart, _, hWpart, rfl⟩
  refine ⟨W, ⟨hdisj, codisjoint_iff.mpr hsup⟩, fun x hx => ?_⟩
  change ((T - b • 1) ^ n) (T x) = 0
  have hcomm : Commute ((T - b • 1) ^ n) T :=
    (((Commute.refl T).sub_left ((Commute.one_left T).smul_left b)).pow_left n)
  have h := congrArg (fun f : Module.End ℂ V => f x) hcomm.eq
  have hx0 : ((T - b • 1) ^ n) x = 0 := hx
  simpa [mul_apply_eq_comp, hx0] using h
