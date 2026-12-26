import Mathlib

theorem Conjectures.GeneralizedRamanujan.WordAllSlots : (by
  classical
  exact ∀ (G : Type) [Group G] (I : Type) [Fintype I] [DecidableEq I] (d : G → ℤ) (t : G) (V W : Type) [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] (ρ : (I → G) →* Module.End ℂ V) (σ : (I → G) →* Module.End ℂ W) (f : V →ₗ[ℂ] W), (∀ x y, d (x*y)=d x+d y) → d t=1 → (∀ i g, d g=0 ∨ g=t → ∀ v, f (ρ (Function.update (fun _ => 1) i g) v)=σ (Function.update (fun _ => 1) i g) (f v)) → ∀ x v, f (ρ x v)=σ x (f v)) := by
  classical
  intro G _ I _ _ d t V W _ _ _ _ ρ σ f hd ht hgen
  have hgood : ∀ x y : I → G,
      (∀ v, f (ρ x v) = σ x (f v)) → (∀ v, f (ρ y v) = σ y (f v)) →
      ∀ v, f (ρ (x * y) v) = σ (x * y) (f v) := by
    intro x y hx hy v
    rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, hx, hy]
  have hinv : ∀ x : I → G, (∀ v, f (ρ x v) = σ x (f v)) → ∀ v, f (ρ x⁻¹ v) = σ x⁻¹ (f v) := by
    intro x hx v
    have h1 := hx (ρ x⁻¹ v)
    rw [show ρ x (ρ x⁻¹ v) = v from by
      have := congrArg (fun e : Module.End ℂ V => e v) (by rw [← map_mul, mul_inv_cancel, map_one] : ρ x * ρ x⁻¹ = 1)
      simpa [mul_apply_eq_comp] using this] at h1
    have h2 := congrArg (σ x⁻¹) h1
    rw [show σ x⁻¹ (σ x (f (ρ x⁻¹ v))) = f (ρ x⁻¹ v) from by
      have := congrArg (fun e : Module.End ℂ W => e (f (ρ x⁻¹ v))) (by rw [← map_mul, inv_mul_cancel, map_one] : σ x⁻¹ * σ x = 1)
      simpa [mul_apply_eq_comp] using this] at h2
    exact h2.symm
  have hd_pow : ∀ k : ℤ, d (t ^ k) = k := by
    intro k
    induction k using Int.induction_on with
    | zero =>
      have := hd 1 1
      rw [one_mul] at this
      simp only [zpow_zero]
      omega
    | succ n ih =>
      rw [zpow_add, zpow_one, hd, ih, ht]
    | pred n ih =>
      have h0 : d 1 = 0 := by have := hd 1 1; rw [one_mul] at this; omega
      have hti : d t⁻¹ = -1 := by
        have := hd t t⁻¹
        rw [mul_inv_cancel, h0, ht] at this
        omega
      rw [show (-(n : ℤ) - 1) = -(n : ℤ) + (-1) by omega, zpow_add, zpow_neg_one, hd, ih, hti]
  have hsingle_tpow : ∀ (i : I) (k : ℤ) (v : V),
      f (ρ (Function.update (fun _ => 1) i (t ^ k)) v) =
      σ (Function.update (fun _ => 1) i (t ^ k)) (f v) := by
    intro i k
    have hupd_mul : ∀ a b : G,
        Function.update (fun _ : I => (1 : G)) i (a * b) =
        Function.update (fun _ : I => (1 : G)) i a * Function.update (fun _ : I => (1 : G)) i b := by
      intro a b; ext j; by_cases hj : j = i <;> simp [hj]
    have hupd_one : Function.update (fun _ : I => (1 : G)) i (1 : G) = 1 := by
      ext j; by_cases hj : j = i <;> simp [hj]
    have hupd_inv : ∀ a : G,
        Function.update (fun _ : I => (1 : G)) i a⁻¹ = (Function.update (fun _ : I => (1 : G)) i a)⁻¹ := by
      intro a; ext j; by_cases hj : j = i <;> simp [hj]
    induction k using Int.induction_on with
    | zero =>
      intro v
      rw [zpow_zero, hupd_one, map_one, map_one]
      rfl
    | succ n ih =>
      rw [zpow_add, zpow_one, hupd_mul]
      exact hgood _ _ ih (hgen i t (Or.inr rfl))
    | pred n ih =>
      rw [show (-(n : ℤ) - 1) = -(n : ℤ) + (-1) by omega, zpow_add, zpow_neg_one, hupd_mul, hupd_inv]
      exact hgood _ _ ih (hinv _ (hgen i t (Or.inr rfl)))
  have hsingle : ∀ (i : I) (g : G) (v : V),
      f (ρ (Function.update (fun _ => 1) i g) v) = σ (Function.update (fun _ => 1) i g) (f v) := by
    intro i g
    let g0 : G := g * t ^ (-d g)
    have hg0 : d g0 = 0 := by
      dsimp [g0]
      rw [hd, hd_pow]
      omega
    have hdecomp : g = g0 * t ^ (d g) := by
      simp [g0, mul_assoc]
    have hupd_mul : Function.update (fun _ : I => (1 : G)) i (g0 * t ^ (d g)) =
        Function.update (fun _ : I => (1 : G)) i g0 * Function.update (fun _ : I => (1 : G)) i (t ^ (d g)) := by
      ext j; by_cases hj : j = i <;> simp [hj]
    rw [hdecomp, hupd_mul]
    exact hgood _ _ (hgen i g0 (Or.inl hg0)) (hsingle_tpow i (d g))
  intro x
  have hbuild : ∀ s : Finset I, ∀ v : V,
      f (ρ (fun j => if j ∈ s then x j else 1) v) =
      σ (fun j => if j ∈ s then x j else 1) (f v) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro v
      have : (fun j : I => if j ∈ (∅ : Finset I) then x j else 1) = 1 := by ext j; simp
      rw [this, map_one, map_one]
      rfl
    | @insert a s ha ih =>
      have hmul : (fun j : I => if j ∈ insert a s then x j else 1) =
          Function.update (fun _ : I => (1 : G)) a (x a) * (fun j : I => if j ∈ s then x j else 1) := by
        ext j
        by_cases hj : j = a
        · subst hj; simp [ha]
        · simp [hj]
      rw [hmul]
      exact hgood _ _ (hsingle a (x a)) ih
  have huniv : (fun j : I => if j ∈ (Finset.univ : Finset I) then x j else 1) = x := by
    ext j; simp
  simpa [huniv] using hbuild Finset.univ
