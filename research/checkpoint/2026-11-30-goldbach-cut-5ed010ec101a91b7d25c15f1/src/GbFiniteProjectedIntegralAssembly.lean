import GbActualMovingDivisorPool

namespace GoldbachFiniteProjectedIntegralAssembly

open OAI.ActualEisensteinCubic OAI.EisensteinEPrimaryPhase
open GoldbachActualMovingDivisorPool MeasureTheory
open scoped Classical BigOperators

local notation "Id" => Ideal O

theorem projected_finite_reorder
    (D : Finset ℕ) (U : ℕ → Finset O) (F : ℕ → O → Finset O)
    (T : O → Finset Id) (T₀ : Finset Id)
    (hT : ∀ j ∈ D, ∀ u ∈ U j, T u ⊆ T₀) (f : O → O → Coord → Coord → Id → ℂ) :
    (∑ j ∈ D, ∑ u ∈ U j, ∑ d ∈ F j u, ∑ r : Coord, ∑ s : Coord, ∑ Q ∈ T u, f u d r s Q) =
      ∑ Q ∈ T₀, ∑ j ∈ D, ∑ r : Coord, ∑ s : Coord, ∑ u ∈ U j, ∑ d ∈ F j u,
        if Q ∈ T u then f u d r s Q else 0 := by
  have hComm (j : ℕ) (hj : j ∈ D) :
      (∑ u ∈ U j, ∑ d ∈ F j u, ∑ r : Coord, ∑ s : Coord, ∑ Q ∈ T u, f u d r s Q) =
      ∑ Q ∈ T₀, ∑ r : Coord, ∑ s : Coord, ∑ u ∈ U j, ∑ d ∈ F j u,
        if Q ∈ T u then f u d r s Q else 0 := by
    calc
      _ = ∑ u ∈ U j, ∑ r : Coord, ∑ d ∈ F j u, ∑ s : Coord, ∑ Q ∈ T u, f u d r s Q :=
        Finset.sum_congr rfl (fun u _ => Finset.sum_comm)
      _ = ∑ r : Coord, ∑ u ∈ U j, ∑ d ∈ F j u, ∑ s : Coord, ∑ Q ∈ T u, f u d r s Q := Finset.sum_comm
      _ = ∑ r : Coord, ∑ s : Coord, ∑ u ∈ U j, ∑ d ∈ F j u, ∑ Q ∈ T u, f u d r s Q := by
        apply Finset.sum_congr rfl
        intro r _
        calc
          _ = ∑ u ∈ U j, ∑ s : Coord, ∑ d ∈ F j u, ∑ Q ∈ T u, f u d r s Q :=
            Finset.sum_congr rfl (fun u _ => Finset.sum_comm)
          _ = _ := Finset.sum_comm
      _ = ∑ r : Coord, ∑ s : Coord, ∑ Q ∈ T₀, ∑ u ∈ U j, ∑ d ∈ F j u,
          if Q ∈ T u then f u d r s Q else 0 := by
        apply Finset.sum_congr rfl
        intro r _
        exact Finset.sum_congr rfl (fun s _ => finite_moving_divisor_sum (U j) (F j) T T₀ (hT j hj)
          (fun u d Q => f u d r s Q))
      _ = _ := by
        calc
          _ = ∑ r : Coord, ∑ Q ∈ T₀, ∑ s : Coord, ∑ u ∈ U j, ∑ d ∈ F j u,
              if Q ∈ T u then f u d r s Q else 0 := Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
          _ = _ := Finset.sum_comm
  calc
    _ = ∑ j ∈ D, ∑ Q ∈ T₀, ∑ r : Coord, ∑ s : Coord, ∑ u ∈ U j, ∑ d ∈ F j u,
        if Q ∈ T u then f u d r s Q else 0 := Finset.sum_congr rfl hComm
    _ = _ := Finset.sum_comm

set_option maxHeartbeats 900000 in
/-- Move the Fourier integral through the finite shells and the exact
moving divisors, keeping the ray factors within each key integral. -/
theorem projected_finite_integral_reorder
    (D : Finset ℕ) (U : ℕ → Finset O) (F : ℕ → O → Finset O)
    (T : O → Finset Id) (T₀ : Finset Id)
    (hT : ∀ j ∈ D, ∀ u ∈ U j, T u ⊆ T₀) (f : O → O → Coord → Coord → Id → ℝ → ℂ)
    (hf : ∀ u d r s Q, Integrable (f u d r s Q)) :
    (∑ j ∈ D, ∑ u ∈ U j, ∑ d ∈ F j u, ∫ η : ℝ,
        ∑ r : Coord, ∑ s : Coord, ∑ Q ∈ T u, f u d r s Q η) =
      ∑ Q ∈ T₀, ∑ j ∈ D, ∫ η : ℝ,
        ∑ r : Coord, ∑ s : Coord, ∑ u ∈ U j, ∑ d ∈ F j u,
          if Q ∈ T u then f u d r s Q η else 0 := by
  let a (u d : O) (η : ℝ) := ∑ r : Coord, ∑ s : Coord, ∑ Q ∈ T u, f u d r s Q η
  let c (Q : Id) (j : ℕ) (η : ℝ) := ∑ r : Coord, ∑ s : Coord, ∑ u ∈ U j, ∑ d ∈ F j u,
    if Q ∈ T u then f u d r s Q η else 0
  have hA (u d : O) : Integrable (a u d) :=
    integrable_finsetSum _ (fun r _ => integrable_finsetSum _ (fun s _ =>
      integrable_finsetSum _ (fun Q _ => hf u d r s Q)))
  have hC (Q : Id) (j : ℕ) : Integrable (c Q j) :=
    integrable_finsetSum _ (fun r _ => integrable_finsetSum _ (fun s _ =>
      integrable_finsetSum _ (fun u _ => integrable_finsetSum _ (fun d _ => by
        by_cases hQ : Q ∈ T u
        · simp only [hQ, ite_true]; exact hf u d r s Q
        · simp only [hQ, ite_false]; exact integrable_zero _ _ _))))
  have hFirst : (∑ j ∈ D, ∑ u ∈ U j, ∑ d ∈ F j u, ∫ η : ℝ, a u d η) =
      ∫ η : ℝ, ∑ j ∈ D, ∑ u ∈ U j, ∑ d ∈ F j u, a u d η := by
    rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun u _ =>
      integrable_finsetSum _ (fun d _ => hA u d)))]
    apply Finset.sum_congr rfl
    intro j _
    rw [integral_finsetSum _ (fun u _ => integrable_finsetSum _ (fun d _ => hA u d))]
    exact Finset.sum_congr rfl (fun u _ => (integral_finsetSum _ (fun d _ => hA u d)).symm)
  have hLast : (∫ η : ℝ, ∑ Q ∈ T₀, ∑ j ∈ D, c Q j η) =
      ∑ Q ∈ T₀, ∑ j ∈ D, ∫ η : ℝ, c Q j η := by
    rw [integral_finsetSum _ (fun Q _ => integrable_finsetSum _ (fun j _ => hC Q j))]
    exact Finset.sum_congr rfl (fun Q _ => integral_finsetSum _ (fun j _ => hC Q j))
  refine hFirst.trans ((integral_congr_ae ?_).trans hLast)
  exact Filter.Eventually.of_forall (fun η =>
    projected_finite_reorder D U F T T₀ hT (fun u d r s Q => f u d r s Q η))

#print axioms projected_finite_integral_reorder

end GoldbachFiniteProjectedIntegralAssembly
