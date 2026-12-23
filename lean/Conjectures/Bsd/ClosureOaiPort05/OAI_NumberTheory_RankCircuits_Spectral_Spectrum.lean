import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Basic.Real.Basic

/- Ported from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0)
   Original file: lean/OAI/NumberTheory/RankCircuits/Spectral/Spectrum.lean
   Original module: OAI.NumberTheory.RankCircuits.Spectral.Spectrum -/
section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Spectral

 
structure Spectrum (K : Type*) [Field K] (L Ω : Type*) [Fintype L] [DecidableEq L] where
  mat : (Ω → K) →ₐ[K] Matrix L L K
  den : ℕ
  den_pos : 0 < den
  fin (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v)
    {u} {b} (hu : ∀ p, v (u p) ≤ b) (i j) :
      v (den * mat u i j) ≤ b
  arch (v : AbsoluteValue K ℝ) (hv : ∀ n : ℕ, v n = n)
    {u} {b} (hu : ∀ p, v (u p) ≤ b) (i) :
      ∑ j, v (mat u i j) ≤ den * b ∧
      ∑ j, v (mat u j i) ≤ den * b

namespace Spectrum

variable {K L Ω Ω' : Type*} [Field K] [Fintype L] [DecidableEq L]

variable (s : Spectrum K L Ω)

 
def map (p : Ω → Ω') : Spectrum K L Ω' where
  mat := s.mat.comp (AlgHom.pi (fun x => Pi.evalAlgHom K (fun _ => K) (p x)))
  den := s.den
  den_pos := s.den_pos
  fin v hv _ _ hu := s.fin v hv (fun x => hu (p x))
  arch v hv _ _ hu := s.arch v hv (fun x => hu (p x))

@[simp] theorem map_mat (p : Ω → Ω') (u : Ω' → K) :
    (s.map p).mat u = s.mat (u ∘ p) := rfl

@[simp] theorem map_den (p : Ω → Ω') : (s.map p).den = s.den := rfl

 
def diag (K L : Type*) [Field K] [Fintype L] [DecidableEq L] : Spectrum K L L where
  mat := Matrix.diagonalAlgHom K
  den := 1
  den_pos := Nat.one_pos
  fin v _ u b hu i j := by
    rw [Nat.cast_one, one_mul, Matrix.diagonalAlgHom_apply, Matrix.diagonal_apply]
    split
    · exact hu i
    · rw [map_zero]
      exact (v.nonneg _).trans (hu i)
  arch v _ u b hu i := by
    simp [Matrix.diagonal_apply, apply_ite v, hu]

@[simp] theorem diag_mat (u : L → K) : (diag K L).mat u = Matrix.diagonal u := rfl
@[simp] theorem diag_den : (diag K L).den = 1 := rfl

end Spectrum

end OAI.NumberTheory.RankCircuits.Spectral
