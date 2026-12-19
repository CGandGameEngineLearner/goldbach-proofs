import OAI.NumberTheory.DirichletL.QuadraticSieve.IdealQuotients

namespace GoldbachPoissonTwoColumnSeparation

open OAI.EisensteinSchwartzPoisson OAI.FourierBridge MeasureTheory
open scoped BigOperators SchwartzMap

/-- The actual reciprocal product in the radial Fourier argument separates
into one log phase per positive column norm. The separating Fourier weight
is uniformly integrable and has uniform pointwise decay. -/
theorem reciprocal_columns_separation (Φ : 𝓢(ℝ, ℂ)) (A : ℝ) (hA : 0 ≤ A) (J : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R → ∃ b : 𝓢(ℝ, ℂ),
      (∀ x y : ℝ, 0 < x → 0 < y → |Real.log x| ≤ A → |Real.log y| ≤ A →
        paperRadialFourier Φ (R / (x * y)) = ∫ θ : ℝ,
          (logPhase θ (-Real.log x) * logPhase θ (-Real.log y)) * b θ) ∧
      Integrable (fun θ : ℝ => (1 + ‖θ‖) ^ J * ‖b θ‖) volume ∧
      (∫ θ : ℝ, (1 + ‖θ‖) ^ J * ‖b θ‖) ≤ C ∧
      ∀ θ : ℝ, (1 + ‖θ‖) ^ J * ‖b θ‖ ≤ C := by
  classical
  let V (_ : Fin 2) (z : ℝ) : ℂ := if |z| ≤ A then 1 else 0
  have hV (i : Fin 2) (z : ℝ) : V i z ≠ 0 → |z| ≤ A := by
    intro h
    by_contra! h'
    exact h (by simp [V, h'.not_ge])
  obtain ⟨C, hC, hSep⟩ := paperRadialFourier_log_separation_envelope Φ V
    (fun _ => -1) (fun _ => A) (fun _ => hA) hV 0 J
  refine ⟨C, hC, ?_⟩
  intro R hR
  obtain ⟨b, hEq, hI, hS, hP⟩ := hSep R hR
  refine ⟨b, ?_, hI, by simpa only [pow_zero, one_mul] using hS, ?_⟩
  · intro x y hx hy hX hY
    let u (j : Fin 2) : ℝ := if j = 0 then Real.log x else Real.log y
    have hV₀ : V 0 (u 0) = 1 := by simp [V, u, hX]
    have hV₁ : V 1 (u 1) = 1 := by simp [V, u, hY]
    have hLog := hEq u
    simp only [Fin.prod_univ_two, Fin.sum_univ_two, hV₀, hV₁, one_mul, neg_one_mul] at hLog
    have hu₀ : u 0 = Real.log x := by simp [u]
    have hu₁ : u 1 = Real.log y := by simp [u]
    rw [hu₀, hu₁] at hLog
    have hArg : R * Real.exp (-Real.log x + -Real.log y) = R / (x * y) := by
      rw [← neg_add, Real.exp_neg, Real.exp_add, Real.exp_log hx, Real.exp_log hy, div_eq_mul_inv]
    rw [hArg] at hLog
    exact hLog
  · intro θ
    simpa only [pow_zero, one_mul] using hP θ

/-- Once the pair filter has been expanded, the column sums commute
with the separating Fourier integral. -/
theorem finite_kernel_sum_eq_integral_product {ι κ : Type*}
    (F : Finset ι) (G : Finset κ) (f : ι → ℂ) (g : κ → ℂ)
    (x : ι → ℝ) (y : κ → ℝ) (b : ℝ → ℂ) (hB : Integrable b)
    (K : ι → κ → ℂ)
    (hK : ∀ i ∈ F, ∀ j ∈ G, K i j =
      ∫ θ : ℝ, (logPhase θ (x i) * logPhase θ (y j)) * b θ) :
    (∑ i ∈ F, ∑ j ∈ G, (f i * g j) * K i j) =
      ∫ θ : ℝ, ((∑ i ∈ F, f i * logPhase θ (x i)) *
        (∑ j ∈ G, g j * logPhase θ (y j))) * b θ := by
  let t (i : ι) (j : κ) (θ : ℝ) :=
    (f i * logPhase θ (x i)) * (g j * logPhase θ (y j)) * b θ
  have hI (i : ι) (j : κ) : Integrable (t i j) := by
    apply hB.bdd_mul
      (((logPhase_continuous_left (x i)).const_mul (f i)).mul
        ((logPhase_continuous_left (y j)).const_mul (g j))).aestronglyMeasurable
      (c := ‖f i‖ * ‖g j‖)
    exact Filter.Eventually.of_forall (fun θ => by
      change ‖(f i * logPhase θ (x i)) * (g j * logPhase θ (y j))‖ ≤ ‖f i‖ * ‖g j‖
      simp only [norm_mul, logPhase_norm, mul_one, le_rfl])
  calc
    _ = ∑ i ∈ F, ∑ j ∈ G, ∫ θ, t i j θ := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      rw [hK i hi j hj, ← integral_const_mul]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun θ => by dsimp only [t]; ring)
    _ = ∫ θ, ∑ i ∈ F, ∑ j ∈ G, t i j θ := by
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hI i j))]
      exact Finset.sum_congr rfl (fun i _ => (integral_finsetSum _ (fun j _ => hI i j)).symm)
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with θ
      simp only [t, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm

#print axioms reciprocal_columns_separation
#print axioms finite_kernel_sum_eq_integral_product

end GoldbachPoissonTwoColumnSeparation
