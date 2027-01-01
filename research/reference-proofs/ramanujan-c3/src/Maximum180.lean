import RootMax180
namespace ResearchSupport.Defs.Ramanujan.C3.Annulus
open Polynomial
noncomputable section
variable {K k : Type} [NormedField K] [Field k] [Finite k]
variable [IsUltrametricDist K]
local notation "ν" => NormedField.toAbsoluteValue K

def region (K : Type) [NormedField K] (a b : ℝ) := {u : K | ‖u‖ ∈ Set.Icc a b}

def fraction (p : K[X]) (n : ℕ) (u : K) := p.eval u / u ^ n

theorem upper {a b : ℝ} (ha : 0 < a) (p : K[X]) (n : ℕ)
    {u : K} (hu : u ∈ region K a b) :
    ‖fraction p n u‖ ≤ boundary ν a b p n := by
  rw [fraction,norm_div,norm_pow]
  exact (div_le_div_of_nonneg_right (eval_bound p u) (by positivity)).trans
    (gauss_bound ν p n ha hu)

variable [IsAlgClosed K] (j : k →+* K)
include j in
theorem lower (p : K[X]) (n : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (ea : ∃ t : K, ‖t‖ = a) (eb : ∃ t : K, ‖t‖ = b) :
    ∃ u ∈ region K a b, ‖fraction p n u‖ = boundary ν a b p n := by
  let _ := j.toAlgebra
  let i : AlgebraicClosure k →+* K := (IsAlgClosed.lift (R := k)).toRingHom
  have attain (r : ℝ) (hr : r ∈ Set.Icc a b) (e : ∃ t : K, ‖t‖ = r) :
      ∃ u ∈ region K a b, ‖fraction p n u‖ = gauss ν p n r := by
    obtain ⟨t,rfl⟩ := e
    obtain ⟨u,hu,h⟩ := circle_max i p t (ha.trans_le hr.1)
    exact ⟨u,show ‖u‖ ∈ Set.Icc a b from hu.symm ▸ hr,by
      rw [fraction,norm_div,norm_pow,h,hu,gauss]⟩
  unfold boundary
  rcases le_total (gauss ν p n a) (gauss ν p n b) with h|h
  · rw [max_eq_right h]
    exact attain b ⟨hab,le_rfl⟩ eb
  rw [max_eq_left h]
  exact attain a ⟨le_rfl,hab⟩ ea
#print axioms lower
#print axioms upper
