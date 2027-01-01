
import Conjectures.Langlands.LafforgueExcursionDrinfeldWeightsChebotarev.Excursion.BrauerNesbitt
import Mathlib.LinearAlgebra.Matrix.Notation


noncomputable section
namespace LFInfra.Excursion

namespace Shear
open Matrix
variable (K : Type*) [Field K]

def matrix : Multiplicative ℤ →* Matrix (Fin 2) (Fin 2) K where
  toFun z := !![1, (z.toAdd : K); 0, 1]
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' x y := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm]

def rho : Representation K (Multiplicative ℤ) (Fin 2 → K) :=
  Matrix.toLinAlgEquiv'.toMonoidHom.comp (matrix K)

def trivial : Representation K (Multiplicative ℤ) (Fin 2 → K) := 1

def generator := Multiplicative.ofAdd (1 : ℤ)

theorem at_generator : matrix K generator = !![1,1;0,1] := by simp [matrix,generator]

theorem powers (n : ℤ) :
    (((matrix K).toHomUnits generator ^ n : (Matrix (Fin 2) (Fin 2) K)ˣ) :
      Matrix (Fin 2) (Fin 2) K) = !![1,(n : K);0,1] := by
  rw [← map_zpow, MonoidHom.coe_toHomUnits]
  simp [matrix,generator]

theorem power_traces (n : ℤ) :
    trace (↑((matrix K).toHomUnits generator ^ n) : Matrix (Fin 2) (Fin 2) K) = 2 ∧
    trace (↑((1 : (Matrix (Fin 2) (Fin 2) K)ˣ) ^ n) : Matrix (Fin 2) (Fin 2) K) = 2 := by
  rw [powers]
  simp [Matrix.trace, Fin.sum_univ_two, one_add_one_eq_two]

theorem equal_characters (g : Multiplicative ℤ) :
    (rho K).character g = (trivial K).character g := by
  change LinearMap.trace K _ (Matrix.toLin' (matrix K g)) =
    LinearMap.trace K _ (1 : Module.End K (Fin 2 → K))
  rw [Matrix.trace_toLin'_eq, LinearMap.trace_one]
  simp [matrix, Matrix.trace, Fin.sum_univ_two, one_add_one_eq_two]

theorem inequivalent : ¬Nonempty ((rho K).Equiv (trivial K)) := by
  rintro ⟨e⟩
  have h : rho K generator = 1 := LinearMap.ext fun x =>
    e.toLinearEquiv.injective (Representation.IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap generator x)
  have h' : matrix K generator = 1 :=
    Matrix.toLinAlgEquiv'.injective (h.trans (map_one _).symm)
  rw [at_generator] at h'
  simpa using congrArg (fun m => m 0 1) h'

theorem not_semisimple [CharZero K] : ¬ (rho K).IsSemisimpleRepresentation := by
  intro hs
  let e : Subrepresentation (trivial K) ≃o Submodule K (Fin 2 → K) :=
    { toFun := fun U => U.toSubmodule
      invFun := fun U => ⟨U, fun _ _ h => h⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  have : (trivial K).IsSemisimpleRepresentation := e.complementedLattice_iff.mpr inferInstance
  exact inequivalent K (brauerNesbitt _ _ (equal_characters K))

end Shear
end LFInfra.Excursion
