module

public import EHP.FiniteLowSliceCoefficients
public import EHP.FiniteInterpolationHeights
public import EHP.TwoHeightCoefficientRecovery

@[expose] public section
noncomputable section
open Polynomial Complex Finset Set MeasureTheory

namespace EHP

/-- Two heights in the closure of the good slices bound every positive
coefficient lost under differentiation. -/
theorem finite_low_coefficients_from_many_slices (F : ℂ[X]) (k M : ℕ)
    (hk : 0<k) (hkn : k≤F.natDegree) (θ s H d B : ℝ) (hs : 0≤s) (hd : 0<d) (hB₀ : 0≤B)
    (hB : ∀ z : ℂ, ‖z‖≤Real.sqrt (s^2+H^2) → ‖(monicIteratedDerivative F k).eval z‖≤B)
    (T K U : ℕ → ℝ)
    (hT : ∀ i, i≤F.natDegree-k → ‖(polynomialHighPart F k).coeff (F.natDegree-i)‖≤T i)
    (E : Set ℝ) (hsub : E⊆Ioo 0 H) (hvol : ENNReal.ofReal d≤volume E)
    (hcounts : ∀ h∈E, ∀ j<k, M+j≤realRootCountIn
      (derivative^[j] (realSlice F (exp ((θ:ℂ)*I)) h)) (Icc (-s) s))
    (hK : ∀ j<k, ∃ l bs, j+(l+List.sum bs)=k ∧ admissibleInterpolationBlocks M j (l::bs) ∧
      (s^l*(2*s)^bs.sum/((l.factorial:ℝ)*((bs.map Nat.factorial).prod:ℝ))*
        ((F.natDegree.descFactorial k:ℝ)*B))/(j.factorial:ℝ)+
        ∑ i∈range (F.natDegree-k+1), T i*((F.natDegree-i).choose j:ℝ)*H^(F.natDegree-i-j) ≤ K j)
    (hrec : ∀ j, j+1<k → K (j+1)+2*K j/(d*(j+1:ℕ))+
      2*higherCoefficientTail k (j+1) H U≤U (j+1)) :
    ∀ j, 0<j → j<k → ‖(F-polynomialHighPart F k).coeff j‖≤U j := by
  let Q := F-polynomialHighPart F k
  let u := exp ((θ:ℂ)*I)
  have hu : ‖u‖=1 := by simp [u]
  have hdeg : Q.natDegree<k := by
    by_cases hQ : Q=0
    · simpa only [hQ,natDegree_zero] using hk
    · exact (Polynomial.natDegree_lt_iff_degree_lt hQ).mpr (polynomialHighPart_remainder_degree F k hkn)
  have hKE (h : ℝ) (hh : h∈E) (j : ℕ) (hj : j<k) : |(realSlice Q u h).coeff j|≤K j := by
    obtain ⟨l,bs,hsum,ha,hbound⟩ := hK j hj
    have hhH : |h|≤H := by rw [abs_of_pos (hsub hh).1]; exact (hsub hh).2.le
    exact (finite_low_slice_coeff F k hkn u hu s h H B hs hhH hB₀ hB T hT M
      (hcounts h hh) j l bs hsum ha).trans hbound
  have hclosed := realSlice_coeff_bound_closure Q θ E k K hKE
  obtain ⟨h₀,he₀,h₁,he₁,h₀₀,h₁H,hsep⟩ := separated_heights_in_closure E H d hd hsub hvol
  exact two_height_coefficient_recovery Q u hu k hdeg h₀ h₁ H d h₀₀ h₁H hd hsep K U
    (hclosed h₀ he₀) (hclosed h₁ he₁) hrec

/-- Recover the derivative of the low-degree remainder on a complex disk
from real zeros on a set of parallel slices. The quantitative hypothesis
on the heights is their measure; no regularity of the endpoint slices is
required. -/
theorem finite_low_derivative_from_many_slices (F : ℂ[X]) (k M : ℕ)
    (hk : 0<k) (hkn : k≤F.natDegree) (θ s H d B : ℝ) (hs : 0≤s) (hd : 0<d) (hB₀ : 0≤B)
    (hB : ∀ z : ℂ, ‖z‖≤Real.sqrt (s^2+H^2) → ‖(monicIteratedDerivative F k).eval z‖≤B)
    (T K U : ℕ → ℝ)
    (hT : ∀ i, i≤F.natDegree-k → ‖(polynomialHighPart F k).coeff (F.natDegree-i)‖≤T i)
    (E : Set ℝ) (hsub : E⊆Ioo 0 H) (hvol : ENNReal.ofReal d≤volume E)
    (hcounts : ∀ h∈E, ∀ j<k, M+j≤realRootCountIn
      (derivative^[j] (realSlice F (exp ((θ:ℂ)*I)) h)) (Icc (-s) s))
    (hK : ∀ j<k, ∃ l bs, j+(l+List.sum bs)=k ∧ admissibleInterpolationBlocks M j (l::bs) ∧
      (s^l*(2*s)^bs.sum/((l.factorial:ℝ)*((bs.map Nat.factorial).prod:ℝ))*
        ((F.natDegree.descFactorial k:ℝ)*B))/(j.factorial:ℝ)+
        ∑ i∈range (F.natDegree-k+1), T i*((F.natDegree-i).choose j:ℝ)*H^(F.natDegree-i-j) ≤ K j)
    (hrec : ∀ j, j+1<k → K (j+1)+2*K j/(d*(j+1:ℕ))+
      2*higherCoefficientTail k (j+1) H U≤U (j+1))
    (r : ℝ) (z : ℂ) (hz : ‖z‖≤r) :
    ‖(F-polynomialHighPart F k).derivative.eval z‖ ≤
      ∑ j∈range (k-1), (j+1:ℕ)*U (j+1)*r^j := by
  let Q := F-polynomialHighPart F k
  have hdeg : Q.natDegree<k := by
    by_cases hQ : Q=0
    · simpa only [hQ,natDegree_zero] using hk
    · exact (Polynomial.natDegree_lt_iff_degree_lt hQ).mpr (polynomialHighPart_remainder_degree F k hkn)
  exact disk_derivative_of_coefficient_bounds Q k hk hdeg U
    (finite_low_coefficients_from_many_slices F k M hk hkn θ s H d B hs hd hB₀ hB T K U hT
      E hsub hvol hcounts hK hrec) r z hz

end EHP
