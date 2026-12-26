import Mathlib

theorem Conjectures.GeneralizedRamanujan.ConeRayRestriction : (by
  classical
  exact ∀ (d : ℕ) (T : Fin d → Module.End ℂ ((Fin d → ℕ) → ℂ)), (∀ i f x, T i f x=f (x+Pi.single i 1)) → ∀ (S : Module.End ℂ (ℕ → ℂ)), (∀ g n, S g n=g (n+1)) → ∀ (i : Fin d) (x : (Fin d → ℕ)) (f : (Fin d → ℕ) → ℂ) (z : ℂ) (k : ℕ), ((T i-z • 1)^k) f=0 → ((S-z • 1)^k) (fun n : ℕ => f (x+Pi.single i n))=0) := by
  intro d T hT S hS i x f z k hf
  let R : ((Fin d → ℕ) → ℂ) →ₗ[ℂ] (ℕ → ℂ) :=
    { toFun := fun g n => g (x + Pi.single i n)
      map_add' := by
        intro g g'
        ext n
        simp
      map_smul' := by
        intro c g
        ext n
        simp }
  have hRT : ∀ g, R (T i g) = S (R g) := by
    intro g
    ext n
    change (T i g) (x + Pi.single i n) = S (fun m : ℕ => g (x + Pi.single i m)) n
    calc
      (T i g) (x + Pi.single i n) = g ((x + Pi.single i n) + Pi.single i 1) := hT i g _
      _ = g (x + Pi.single i (n + 1)) := by rw [add_assoc, ← Pi.single_add]
      _ = S (fun m : ℕ => g (x + Pi.single i m)) n := (hS (fun m : ℕ => g (x + Pi.single i m)) n).symm
  have hstep : ∀ g : (Fin d → ℕ) → ℂ,
      R (((T i - z • (1 : Module.End ℂ ((Fin d → ℕ) → ℂ))) g)) =
        (S - z • (1 : Module.End ℂ (ℕ → ℂ))) (R g) := by
    intro g
    calc
      R (((T i - z • (1 : Module.End ℂ ((Fin d → ℕ) → ℂ))) g))
          = R (T i g - z • g) := by
              simp [LinearMap.sub_apply, LinearMap.smul_apply]
      _ = R (T i g) - R (z • g) := R.map_sub _ _
      _ = S (R g) - R (z • g) := by rw [hRT g]
      _ = S (R g) - z • R g := by rw [R.map_smul]
      _ = (S - z • (1 : Module.End ℂ (ℕ → ℂ))) (R g) := by
              simp [LinearMap.sub_apply, LinearMap.smul_apply]
  have hpow : ∀ k : ℕ,
      R ((((T i - z • (1 : Module.End ℂ ((Fin d → ℕ) → ℂ)))^k) f)) =
        (((S - z • (1 : Module.End ℂ (ℕ → ℂ)))^k) (R f)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [pow_succ', Module.End.mul_apply]
        rw [hstep]
        rw [ih]
        rw [pow_succ', Module.End.mul_apply]
  have hzero : R ((((T i - z • (1 : Module.End ℂ ((Fin d → ℕ) → ℂ)))^k) f)) = 0 := by
    rw [hf]
    exact R.map_zero
  rw [hpow k] at hzero
  simpa [R] using hzero
