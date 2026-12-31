-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.Foundations.SlidingFunctions.Consequences.IndependenceOfChoices

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Consequences
open Systems Matrix Module
variable {G : Type} [Group G] [Calculus] {f u x : G → ℂ}

theorem entry_mem {H : Subgroup G} {d} {ρ : H →* Matrix (Fin d) (Fin d) ℂ} (h : IsSemisimple ρ) (i j) :
    ∃ x ∈ translates H (char ρ), ∀ g : H, x g = ρ g i j :=
  ⟨_, (Characters.mem_translates_char h).2 ⟨single j i 1, rfl⟩, by simp [trace_mul_single]⟩

open MeasureTheory in
theorem integral_char [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] (h : IsChar ⊤ f) (c : Continuous f) : ∫ g, f g ∂μ = mult ⊤ f 1 := by
  classical
  have int {x : G → ℂ} (c : Continuous x) : Integrable x μ := c.integrable_of_hasCompactSupport (.of_compactSpace x)
  have cont {u} (m : u ∈ parts ⊤ f) := continuous_of_mem_translates (h.mem_translates (mem_parts.1 m)) c
  conv_lhs => rw [← h.sum_parts]; simp only [Finset.sum_apply, Pi.smul_apply, nsmul_eq_mul (α := ℂ)]
  rw [integral_finsetSum _ fun u m => (int (cont m)).const_mul _, Finset.sum_eq_single 1 (fun u m n => ?_) (by simp +contextual [mult_eq_zero.2])]
  · simp
  replace cont := cont m
  obtain ⟨d, ρ, i, rfl⟩ := isIrr_of_mem (mem_parts.1 m)
  obtain ⟨c, -, keep, kill⟩ := Characters.separate 1 {1} i
  have zero : ∑ g ∈ c.support, c g = 0 := by
    simpa [convolve, Finsupp.sum] using congrFun (kill 1 (by simp) (by simpa using isIrr_unit (H := (⊤ : Subgroup G))) n.symm) 1
  simp only [mul_one] at keep
  rw [integral_const_mul, ← keep]; simp only [convolve, Finsupp.sum]
  rw [integral_finsetSum _ fun g _ => int (by fun_prop)]
  simp [integral_const_mul, integral_mul_left_eq_self, ← Finset.sum_mul, zero]

variable (𝒞 : Subsemiring (G → ℂ)) (c : ∀ f ∈ 𝒞, IsChar ⊤ f)

def coefs : Subalgebra ℂ (G → ℂ) where
  carrier := {x | ∃ f ∈ 𝒞, x ∈ translates ⊤ f}
  mul_mem' := fun ⟨f, a, x⟩ ⟨g, b, y⟩ => ⟨_, mul_mem a b, Products.translates_mul (c f a) (c g b) ▸ Submodule.mul_mem_mul x y⟩
  add_mem' := fun ⟨f, a, x⟩ ⟨g, b, y⟩ => ⟨_, add_mem a b, by
    simp only [Characters.translates_eq (c _ (add_mem a b)) le_rfl, (c f a).pieces_add (c g b), Multiset.mem_add, iSup_or, iSup_sup_eq,
      ← Characters.translates_eq (c f a) le_rfl, ← Characters.translates_eq (c g b) le_rfl]
    exact Submodule.add_mem_sup x y⟩
  algebraMap_mem' a := ⟨1, one_mem _, Algebra.algebraMap_eq_smul_one (A := G → ℂ) a ▸ Submodule.smul_mem _ a self_mem_translates⟩

variable {𝒞 c}

end GaussianFoundations.SlidingFunctions.Consequences
