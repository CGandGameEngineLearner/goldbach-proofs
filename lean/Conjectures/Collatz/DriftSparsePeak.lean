import Conjectures.Collatz.DriftSparsePeak.Concentration

theorem Conjectures.Collatz.DriftSparsePeak : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let U : ℕ → ℂ := fun x => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((Real.log (x : ℝ) / Real.log 2 : ℝ) : ℂ)); let D : ℕ → ℝ := fun h => ‖1 - (U 3) ^ h‖; ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ S : Finset ℕ, (∀ x ∈ S, 0 < x) → (let O := S.filter (fun x => x % 2 = 1); let n := O.card; let q := (S \ S.image T).card; N ≤ n → q ^ 40 ≤ n ^ 19 → ∃ h : ℕ, 1 ≤ h ∧ h ≤ 2 * n ∧ (n : ℝ) * D h ^ 100 ≤ 1 ∧ c * (n : ℝ) * Real.log (n : ℝ) ≤ ‖∑ x ∈ O, U x ^ h‖ ^ 2))) := by
  classical
  obtain ⟨N,hN⟩ := DSP.concentration
  refine ⟨1/9600,by norm_num,N+1,?_⟩
  intro S hs O n q hn hq
  have hE : (n:ℝ)^2 / 4 ≤ ∑ h ∈ DSP.R n, ‖DSP.P O h‖^2 := hN S hs (Nat.le_of_succ_le hn) hq
  obtain ⟨h,hh,hp⟩ := DSP.peak (by omega : 0 < n) hE
  obtain ⟨hi,he⟩ := Finset.mem_filter.mp hh
  exact ⟨h,(Finset.mem_Icc.mp hi).1,(Finset.mem_Icc.mp hi).2,he,hp⟩
