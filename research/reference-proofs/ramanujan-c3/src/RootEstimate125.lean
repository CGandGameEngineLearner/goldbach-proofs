import ExtendRoot125
namespace ResearchSupport.Defs.Ramanujan.C3.DegreeRoot
open Polynomial Topology Filter
noncomputable section
variable {K : Type} [NormedField K] [IsAlgClosed K]
variable [IsUltrametricDist K]

def LocalRoot (d : ℕ) (f : Kˣ →* Kˣ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧
    ∀ x : Kˣ, ‖(x : K)-1‖ < r → ‖(f x : K)-1‖ < ε ∧ (f x)^d = x

theorem local_root (K : Type) [NormedField K] [IsAlgClosed K] [IsUltrametricDist K]
    (d : ℕ) (hd : 0 < d) : ∃ f : Kˣ →* Kˣ, LocalRoot d f := by
  obtain ⟨ε,he,hl,h⟩ := separate K d hd
  let S := principal K ε he hl
  obtain ⟨f,hf⟩ := extend_root (d := d) S h
  refine ⟨f,fun η hη => ⟨(min ε η)^d,pow_pos (lt_min he hη) _,?_⟩⟩
  intro x hx
  obtain ⟨y,hy,rfl⟩ := near_root hd (lt_min he hη) x hx
  rw [hf y (lt_min_iff.mp hy).1]
  exact ⟨(lt_min_iff.mp hy).2,rfl⟩

#print axioms local_root
