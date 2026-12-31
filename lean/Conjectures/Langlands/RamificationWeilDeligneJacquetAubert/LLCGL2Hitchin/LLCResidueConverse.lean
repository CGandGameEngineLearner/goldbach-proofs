
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.LLCGL2Hitchin.LLCConverse
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.LLCGL2Hitchin.TameRealization


/-!
# Local converse on the depth-zero labels

The determinant and all tame twists of the inverse Euler polynomial and
epsilon polynomial recover the label uniquely. Here the epsilon coefficient
is a finite-field Gauss sum for the trace of a nontrivial additive character.
-/


noncomputable section
namespace LanglandsGaloisGeo.LLCGL2Hitchin.DepthZero
open Fintype

variable {k E K : Type*} [Field k] [Field E] [Field K] [Fintype k] [Fintype E]
  [Algebra k E] [CharZero K] [HasEnoughRootsOfUnity K (Monoid.exponent kˣ)]
  {g : Eˣ} {ψ : AddChar k K}

theorem parameter_converse (h₂ : Module.finrank k E = 2) (hg : Converse.Generates g)
    (hψ : ψ ≠ 1) (b : Scale (card k) K) (σ τ : Parameter (card k) K)
    (hd : determinant σ = determinant τ)
    (hL : ∀ a, arithmeticLInv b (Converse.residueData h₂ hg ψ) (σ.twist a) =
      arithmeticLInv b (Converse.residueData h₂ hg ψ) (τ.twist a))
    (hε : ∀ a, arithmeticEpsilon b (Converse.residueData h₂ hg ψ) (σ.twist a) =
      arithmeticEpsilon b (Converse.residueData h₂ hg ψ) (τ.twist a)) :
    σ = τ := by
  rcases recover b rfl σ τ hd hL with h | ⟨d, e, rfl, rfl⟩
  · exact h
  · obtain ⟨hv, hc, he⟩ := recover_induced b rfl d e hd hε
    exact congrArg Parameter.induced (Prod.ext hv (Converse.extension_rigid h₂ hg hψ hc he))

theorem label_converse (h₂ : Module.finrank k E = 2) (hg : Converse.Generates g)
    (hψ : ψ ≠ 1) {b : Scale (card k) K} (π π' : Label b)
    (hc : central π = central π')
    (hL : ∀ a, labelLInv (Converse.residueData h₂ hg ψ) (π.twist a) =
      labelLInv (Converse.residueData h₂ hg ψ) (π'.twist a))
    (hε : ∀ a, labelEpsilon (Converse.residueData h₂ hg ψ) (π.twist a) =
      labelEpsilon (Converse.residueData h₂ hg ψ) (π'.twist a)) :
    π = π' := by
  apply correspond_injective
  apply parameter_converse h₂ hg hψ b
  · rwa [determinant_central, determinant_central]
  · intro a
    simpa only [match_LInv, correspond_twist] using hL a
  · intro a
    simpa only [match_epsilon, correspond_twist] using hε a

/-- A characterization of the label map by the local data, including
the one-dimensional boundary and the nontrivial rectifying sign. -/
theorem characterize (h₂ : Module.finrank k E = 2) (hg : Converse.Generates g)
    (hψ : ψ ≠ 1) {b : Scale (card k) K} (π : Label b) (σ : Parameter (card k) K) :
    correspond π = σ ↔
      central π = determinant σ ∧
      ∀ a, labelLInv (Converse.residueData h₂ hg ψ) (π.twist a) =
        arithmeticLInv b (Converse.residueData h₂ hg ψ) (σ.twist a) ∧
        labelEpsilon (Converse.residueData h₂ hg ψ) (π.twist a) =
        arithmeticEpsilon b (Converse.residueData h₂ hg ψ) (σ.twist a) := by
  constructor
  · rintro rfl
    exact ⟨(determinant_central π).symm, match_twisted _ π⟩
  · rintro ⟨hc, h⟩
    apply parameter_converse h₂ hg hψ b
    · exact (determinant_central π).trans hc
    · intro a
      exact (match_twisted _ π a).1.symm.trans (h a).1
    · intro a
      exact (match_twisted _ π a).2.symm.trans (h a).2

end LanglandsGaloisGeo.LLCGL2Hitchin.DepthZero
