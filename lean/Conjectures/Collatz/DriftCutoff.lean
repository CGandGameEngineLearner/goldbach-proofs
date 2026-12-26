import Conjectures.Collatz.DriftCutoff.Spectrum

theorem Conjectures.Collatz.DriftCutoff : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let X : ℕ → ℕ → ℕ := fun n x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) n; let U : ℕ → ℂ := fun x => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((Real.log (x : ℝ) / Real.log 2 : ℝ) : ℂ)); let D : ℕ → ℝ := fun h => ‖1 - (U 3) ^ h‖; let R : ℕ → Finset ℕ := fun H => (Finset.Icc 1 (2 * H)).filter (fun h => (H : ℝ) * D h ^ 100 ≤ 1); let P : Finset ℕ → ℕ → ℂ := fun S h => ∑ y ∈ S, U y ^ h; let A : ℕ → Finset ℕ := fun B => ((((Finset.Icc 1 B).filter (fun y => ∀ i : ℕ, i ≤ B → X i y ≤ B)).image (X B)).filter (fun y => y % 2 = 1)); ((∃ M : ℕ, ∀ y n : ℕ, 1 ≤ y → 0 < n → X n y = y → y ≤ M) ↔ (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ H B : ℕ, 1 ≤ H → N ≤ H → (∑ h ∈ R H, ‖P (A B) h‖) ≤ ε * (H : ℝ))))) := by
  classical
  exact ⟨DCut.of_bound,DCut.of_uniform⟩
