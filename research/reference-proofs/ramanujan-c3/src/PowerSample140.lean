import PolarConsequence139
namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}
namespace AmbientModels

open Matrix
variable {d : ℕ}


open scoped NNReal

def geom (a : ℝ≥0) : ℕ → ℂ := fun n => (a : ℂ)^n
def fourthChar (a : ℝ≥0) : Multiplicative ℕ →* ℂ where
  toFun n := geom a (4*n.toAdd)
  map_one' := by simp [geom]
  map_mul' x y := by simp [geom,mul_add,pow_add]

theorem fourth_injective : Function.Injective fourthChar := by
  intro a b h
  have e := DFunLike.congr_fun h (Multiplicative.ofAdd 1)
  change (a : ℂ)^(4*1 : ℕ) = (b : ℂ)^(4*1 : ℕ) at e
  have e' : (a : ℝ)^4 = (b : ℝ)^4 := by exact_mod_cast e
  apply Subtype.ext
  exact (pow_left_inj₀ a.property b.property (by decide : (4 : ℕ) ≠ 0)).mp e'

def expSpace : Submodule ℂ (ℕ → ℂ) := Submodule.span ℂ (Set.range geom)

theorem sample_four {f : ℕ → ℂ} (hf : f ∈ expSpace) (h : ∀ n : ℕ, f (4*n) = 0) :
    f = 0 := by
  obtain ⟨c,rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hf
  have hi := (linearIndependent_monoidHom (Multiplicative ℕ) ℂ).comp fourthChar fourth_injective
  have e : ∑ i ∈ c.support, c i • (fourthChar i : Multiplicative ℕ → ℂ) = 0 := by
    funext n
    have a := h n.toAdd
    simp only [Finsupp.sum,Finset.sum_apply,Pi.smul_apply] at a
    simp only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply]
    exact a
  have z := linearIndependent_iff'.mp hi c.support c e
  exact Finset.sum_eq_zero fun i hi => by simp [z i hi]

#print axioms sample_four
