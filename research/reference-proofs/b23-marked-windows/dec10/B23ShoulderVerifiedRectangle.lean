import B23ShoulderRowEstimate
import Conjectures.Goldbach.ChowlaMajorArcBilinearForm

namespace B23ShoulderVerifiedRectangle

open Filter Finset
open B23ShoulderSigned B23ShoulderRecords B23ShoulderCandidates
open B23ShoulderRectangle B23ShoulderGeometry
open scoped BigOperators Classical

/-- A common logarithmic saving applies to all retained labels in the original
or swapped orientation, with their original sharp windows. -/
theorem retained_rectangle_uniform {α Cβ G D ρ : ℝ}
    (hα : 0 < α) (hα' : α < 1) (hβ : 0 < Cβ) (hG : 0 < G) (hD : 0 < D) (hρ : D < ρ) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ C > (0 : ℝ),
      ∀ᶠ n : ℕ in atTop, Even n →
        ∀ (dir : Direction) (L R : ℕ × ℕ) (i i' j : ℕ) (P : Pattern) (E : ℝ) (g : Grid),
          let η := (Real.log (n : ℝ))^(-ρ)
          let δ := (Real.log (n : ℝ))^(-D)
          0 < cutoff n → (R.2 : ℝ) ≤ 2*(n : ℝ)^(2/3 : ℝ) →
          0 < (clipped L i).1 → 0 < (clipped L i).2 →
          0 < (clipped R i').1 → 0 < (clipped R i').2 →
          g ∈ kept (candidatePool dir α k n P) n P (boundsFor L R n i i') α δ Cβ η E j →
          ‖∑ t ∈ independentTuples dir α η Cβ k n j P g,
            leftCoeff α n P t.1.2 * ((bumpAt t.1.1 j * μ t.2.1 : ℝ) : ℂ) *
              rightCoeff t.2.2‖ ≤ C*(n : ℝ)*(Real.log (n : ℝ))^(-G) := by
  obtain ⟨k,hk,C,hC,N,hbound⟩ :=
    B23ShoulderRowEstimate.rectangle_of_major
      Conjectures.Goldbach.ChowlaMajorArcBilinearForm hα hα' hβ hG
  refine ⟨k,hk,C,hC,?_⟩
  filter_upwards [eventually_ge_atTop N, retained_window_geometry hα hα' hD hρ] with n hn hgeo
  intro heven dir L R i i' j P E g η δ hU hR hi₁ hi₂ hi'₁ hi'₂ hkeep
  exact hbound n hn heven dir η j P g
    (hgeo dir L R k i i' j P Cβ E g hk hU hR hi₁ hi₂ hi'₁ hi'₂ hkeep)

end B23ShoulderVerifiedRectangle
