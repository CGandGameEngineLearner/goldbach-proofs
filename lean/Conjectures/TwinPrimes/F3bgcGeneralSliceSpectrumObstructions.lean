import Conjectures.TwinPrimes.F3bgcGeneralSliceSpectrumObstructions.Countermodel
-- SPDX-License-Identifier: Apache-2.0

/-
SPDX-License-Identifier: Apache-2.0
General slices, two-axis estimates and the partition countermodel over
the field of three elements. Based on Du, Wang and Shen, §7.
Source: https://hexagonmath.org/2612.02854v1.
Adapted from the quietsmile contributors' proof of 20 December 2026.
The spectral lower estimate now certifies positivity of both norms.
-/

theorem Conjectures.TwinPrimes.F3bgcGeneralSliceSpectrumObstructions : (by
  classical
  exact (
  let poly3 : ∀ (k : ℕ), (Fin k → ZMod 3) → Polynomial (ZMod 3) :=
    fun k c => ∑ i : Fin k, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ);
  let monic3 : ∀ (k : ℕ), (Fin k → ZMod 3) → Polynomial (ZMod 3) :=
    fun k c => Polynomial.X ^ k + poly3 k c;
  let monicSet3 : ℕ → Finset (Polynomial (ZMod 3)) := fun d =>
    @Finset.image (Fin d → ZMod 3) (Polynomial (ZMod 3)) (Classical.decEq _) (monic3 d) Finset.univ;
  let vecSet3 : ℕ → Finset (Polynomial (ZMod 3)) := fun d =>
    @Finset.image (Fin d → ZMod 3) (Polynomial (ZMod 3)) (Classical.decEq _) (poly3 d) Finset.univ;
  let primeSet3 : ℕ → Finset (Polynomial (ZMod 3)) := fun d =>
    @Finset.filter (Polynomial (ZMod 3)) (fun P => Irreducible P) (Classical.decPred _) (monicSet3 d);
  let mu3 : Polynomial (ZMod 3) → ℝ := fun F =>
    if ¬F.Monic then 0 else if ¬Squarefree F then 0
    else if (UniqueFactorizationMonoid.normalizedFactors F).card % 2 = 0 then 1 else -1;
  let lam3 : Polynomial (ZMod 3) → ℝ := fun F =>
    if ¬F.Monic then 0 else if (UniqueFactorizationMonoid.normalizedFactors F).card % 2 = 0 then 1 else -1;
  let vonM3 : Polynomial (ZMod 3) → ℝ := fun F =>
    if ¬F.Monic ∨ F.natDegree = 0 then 0 else
      let fac := (UniqueFactorizationMonoid.normalizedFactors F).toFinset;
      if fac.card = 1 then ((∑ p ∈ fac, p.natDegree : ℕ) : ℝ) else 0;
  (∀ (ε : ℝ) (isLam : Bool), 0 < ε → ε ≤ (1 : ℝ) / 10 →
    let f : Polynomial (ZMod 3) → ℝ := fun G => if isLam then lam3 G else mu3 G;
    ∃ (c_ε C_ε : ℝ) (n₀ : ℕ), 0 < c_ε ∧ 0 < C_ε ∧ ∀ (n D : ℕ) (lam₀ : ZMod 3) (h : Polynomial (ZMod 3)),
      n₀ ≤ n → (n % 3 = 0 ∨ n % 3 = 1) → lam₀ ≠ 0 →
      ((lam₀ = 1 ∧ h ≠ 0 ∧ h.natDegree < n) ∨ (lam₀ = -1 ∧ h.natDegree ≤ n ∧ h.coeff n = 2)) →
      (∃ i : ℕ, i % 3 = 2 ∧ h.coeff i ≠ 0) →
      (D : ℝ) ≤ ((2 : ℝ) / 3 - ε) * ((n / 3 : ℕ) : ℝ) →
      let Sh : Finset (Polynomial (ZMod 3)) := @Finset.filter (Polynomial (ZMod 3))
        (fun P => ∀ i : ℕ, i % 3 = 2 → (Polynomial.C lam₀ * P + h).coeff i = 0) (Classical.decPred _) (monicSet3 n);
      let s_n : ℕ := if n % 3 = 0 then 2 * (n / 3) else 2 * (n / 3) + 1;
      ∑ d ∈ monicSet3 D, |∑ P ∈ (@Finset.filter (Polynomial (ZMod 3)) (fun P => d ∣ P) (Classical.decPred _) Sh), mu3 P * f (Polynomial.C lam₀ * P + h)|
        ≤ C_ε * (3 : ℝ) ^ ((s_n : ℝ) - c_ε * (n : ℝ))) ∧
  (∀ (ε : ℝ), 0 < ε → ∃ (C_low C_up C_w c_w : ℝ) (m₀ : ℕ), 0 < C_low ∧ 0 < C_up ∧ 0 < C_w ∧ 0 < c_w ∧
    ∀ (m : ℕ), m₀ ≤ m →
    (∃ (u : Polynomial (ZMod 3) → ℂ) (v : Polynomial (ZMod 3) → ℂ),
      ‖∑ X ∈ monicSet3 m, ∑ Y ∈ vecSet3 m, star (u X) * (mu3 (X ^ 3 + Polynomial.X ^ 2 * Y ^ 3) : ℂ) * v Y‖ ≥
        C_low * (3 : ℝ) ^ ((3 : ℝ) * (m : ℝ) / 4 - ε * (m : ℝ)) *
          Real.sqrt (∑ X ∈ monicSet3 m, ‖u X‖ ^ 2) * Real.sqrt (∑ Y ∈ vecSet3 m, ‖v Y‖ ^ 2)) ∧
    (∀ (u : Polynomial (ZMod 3) → ℂ) (v : Polynomial (ZMod 3) → ℂ),
      ‖∑ X ∈ monicSet3 m, ∑ Y ∈ vecSet3 m, star (u X) * (mu3 (X ^ 3 + Polynomial.X ^ 2 * Y ^ 3) : ℂ) * v Y‖ ≤
        C_up * (3 : ℝ) ^ ((3 : ℝ) * (m : ℝ) / 4 + ε * (m : ℝ)) *
          Real.sqrt (∑ X ∈ monicSet3 m, ‖u X‖ ^ 2) * Real.sqrt (∑ Y ∈ vecSet3 m, ‖v Y‖ ^ 2)) ∧
    (∀ W ∈ vecSet3 m, W ≠ 0 →
      ∀ (ψX : Polynomial (ZMod 3) → (Fin m → ZMod 3)) (ψY : Polynomial (ZMod 3) → (Fin m → ZMod 3)),
        (∑ Y ∈ vecSet3 m, ‖∑ X ∈ monicSet3 m, (mu3 (X ^ 3 + Polynomial.X * W ^ 3 + Polynomial.X ^ 2 * Y ^ 3) : ℂ) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((∑ j : Fin m, (ψY Y j).val * ((X - Polynomial.X ^ m).coeff j.1).val : ℕ) : ℂ)) / 3)‖) +
        (∑ X ∈ monicSet3 m, ‖∑ Y ∈ vecSet3 m, (mu3 (X ^ 3 + Polynomial.X * W ^ 3 + Polynomial.X ^ 2 * Y ^ 3) : ℂ) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((∑ j : Fin m, (ψX X j).val * (Y.coeff j.1).val : ℕ) : ℂ)) / 3)‖)
        ≤ C_w * (3 : ℝ) ^ ((2 - c_w) * (m : ℝ)))) ∧
  (∃ (C_g : ℝ) (n₀ : ℕ), 0 < C_g ∧ ∀ n : ℕ, n₀ ≤ n →
    ∃ g : Polynomial (ZMod 3) → ℝ, (∀ F ∈ monicSet3 n, |g F| ≤ C_g) ∧
      (∀ P ∈ primeSet3 n, g P = 1) ∧
      (∀ d : Polynomial (ZMod 3), d.Monic → 3 * d.natDegree ≤ 2 * n →
        ∑ F ∈ (@Finset.filter (Polynomial (ZMod 3)) (fun F => d ∣ F) (Classical.decPred _) (monicSet3 n)), g F = 0) ∧
      (∀ d : Polynomial (ZMod 3), d.Monic → 9 * d.natDegree ≤ 2 * n →
        ∑ F ∈ (@Finset.filter (Polynomial (ZMod 3)) (fun F => d ∣ F) (Classical.decPred _) (monicSet3 n)), mu3 F * g F = 0))
)) := by
  classical
  refine ⟨GenThree.nonflat,?_,GenThree.Counter.countermodel⟩
  exact fun ε h => by
    obtain ⟨c,m₀,hc,hM⟩ := GenThree.axes_result h
    refine ⟨1,4,1,c,m₀,by norm_num,by norm_num,by norm_num,hc,fun m hm => ?_⟩
    have hv := (hM m hm).1
    simp only [GenThree.spec,GenThree.matrix,GenThree.axis,zero_pow (by decide : 3 ≠ 0),
      mul_zero,add_zero] at hv
    obtain ⟨u,v,_,_,hlo⟩ := hv.1
    exact ⟨⟨u,v,hlo⟩,hv.2,(hM m hm).2⟩
