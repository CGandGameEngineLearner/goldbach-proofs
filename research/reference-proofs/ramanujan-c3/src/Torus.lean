import Spectrum
import Part06
namespace ResearchSupport.Defs.Ramanujan.C3
open Module Reynolds
variable {m r : ℕ} {J : Subgroup (GLPoints m ℂ)}

theorem torus_trivial (T : TorusChart r J) (t : SplitPoints r ℂ)
    (ht : ∀ a : Weight r, (‖(wtEval a t : ℂ)‖ : ℂ) = (wtEval a t : ℂ))
    (h : ∀ z : ℂ, (asGL m (T.t t)).val.HasEigenvalue z → ‖z‖ = 1) : T.t t = 1 := by
  let A := torusCoefficients T
  apply Units.ext
  ext i j
  rw [A.expand]
  change _ = (1 : Square m) i j
  rw [← A.total]
  apply Finset.sum_congr rfl
  intro a ha
  by_cases hc : A.coeff a i j = 0
  · rw [hc,zero_mul]
  let x : Fin m → ℂ := fun k => A.coeff a k j
  have he : (asGL m (T.t t)).val.HasEigenvalue (wtEval a t : ℂ) := by
    apply Module.End.hasEigenvalue_of_hasEigenvector (x := x)
    rw [Module.End.hasEigenvector_iff]
    refine ⟨?_,fun e => hc (congrFun e i)⟩
    rw [Module.End.mem_eigenspace_iff]
    funext k
    change ((T.t t).val * A.coeff a) k j = (wtEval a t : ℂ) * A.coeff a k j
    rw [A.left_eigen t k j a ha,mul_comm]
    rfl
  have eq : (wtEval a t : ℂ) = 1 := by rw [← ht,h _ he]; simp
  change A.coeff a i j * (wtEval a t : ℂ) = _
  rw [eq,mul_one]
