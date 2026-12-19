module

public import EHP.LengthContinuity

@[expose] public section

noncomputable section

open Polynomial Set MeasureTheory

namespace EHP

theorem continuousOn_length_of_coefficients {X : Type*} [TopologicalSpace X]
    (P : X → ℂ[X]) (S : Set X) (n : ℕ) (hn : 0 < n)
    (hp : ∀ x ∈ S, (P x).Monic) (hd : ∀ x ∈ S, (P x).natDegree = n)
    (hc : ∀ j : ℕ, ContinuousOn (fun x => (P x).coeff j) S) :
    ContinuousOn (fun x => length (P x)) S := by
  have ha : ContinuousOn (fun x => Polynomial.toFn n (P x)) S :=
    continuousOn_pi.mpr (fun j => hc j)
  have H := (continuous_length_coefficients n hn).comp_continuousOn ha
  apply H.congr
  intro x hx
  have he := monicFromCoefficients_toFn (P x) (hp x hx)
  rw [hd x hx] at he
  change length (P x) = length (monicFromCoefficients n (Polynomial.toFn n (P x)))
  rw [he]

end EHP
