import Conjectures.Collatz.DriftWeightedBoundary.Bound

theorem Conjectures.Collatz.DriftWeightedBoundary : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let U : ℕ → ℂ := fun x => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((Real.log (x : ℝ) / Real.log 2 : ℝ) : ℂ)); let D : ℕ → ℝ := fun h => ‖1 - (U 3) ^ h‖; ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset ℕ) (f : ℕ → ℝ), (∀ x ∈ S, 0 < x ∧ 0 ≤ f x ∧ f x ≤ 1) → (let B : ℝ := ∑ y ∈ S, max (0 : ℝ) (f y - ∑ x ∈ S.filter (fun x => T x = y), f x); let O : Finset ℕ := S.filter (fun x => x % 2 = 1); ∀ H : ℕ, 0 < H → (∑ h ∈ Finset.Icc 1 (2 * H), D h ^ 2 * ‖∑ x ∈ O, (f x : ℂ) * U x ^ h‖ ^ 2) ≤ C * ((H : ℝ) ^ (39 / 20 : ℝ) + (H : ℝ) * B ^ 2)))) := by
  classical
  exact ⟨16 + 36 * (DWB.scale * DWB.R)^2, by positivity,
    fun _ _ hf _ hH => DWB.final_bound hf hH⟩
