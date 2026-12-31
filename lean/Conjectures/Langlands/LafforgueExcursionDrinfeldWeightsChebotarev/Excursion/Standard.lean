
import Conjectures.Langlands.LafforgueExcursionDrinfeldWeightsChebotarev.Excursion.TorusAndGL2Reconstruction
import Conjectures.Langlands.LafforgueExcursionDrinfeldWeightsChebotarev.Excursion.BrauerNesbitt
import Mathlib.RepresentationTheory.Maschke
import Mathlib.GroupTheory.Perm.Fin


noncomputable section
namespace LFInfra.Excursion
variable {K G : Type*} [Field K] [Group G]
open Matrix

namespace Pseudo2

lemma cubicMat (x y z : Mat2 K) :
    (x*y*z).trace + (y*x*z).trace = x.trace * (y*z).trace + y.trace * (x*z).trace +
      ((x*y).trace - x.trace * y.trace) * z.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two]
  ring

def ofMatrix (M : G →* Mat2 K) : Pseudo2 K G where
  t g := (M g).trace
  d := (Matrix.detMonoidHom).comp M
  one := by simp
  cyc x y := by rw [map_mul, map_mul, trace_mul_comm]
  newton g := by
    change 2 * (M g).det = _
    simp only [map_mul, det_fin_two, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Fin.sum_univ_two]
    ring
  cubic x y z := by simpa only [map_mul] using cubicMat (M x) (M y) (M z)

theorem matrixCH (M : G →* Mat2 K) (g : G) :
    M g ^ 2 - (ofMatrix M).t g • M g + (ofMatrix M).d g • (1 : Mat2 K) = 0 := by
  change M g ^ 2 - (M g).trace • M g + (M g).det • (1 : Mat2 K) = 0
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pow_two, Matrix.trace, det_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem recover [CharZero K] (M : G →* Mat2 K)
    [(linearRep M).IsSemisimpleRepresentation] (s : (ofMatrix M).Split) :
    Nonempty ((linearRep s.factor.rep).Equiv (linearRep M)) := by
  have := s.factor.semisimple
  apply brauerNesbitt
  intro g
  change LinearMap.trace K _ (Matrix.toLin' (s.factor.rep g)) =
    LinearMap.trace K _ (Matrix.toLin' (M g))
  rw [trace_toLin'_eq, trace_toLin'_eq, s.factor.trace]
  rfl

end Pseudo2

namespace Standard
abbrev S3 := Equiv.Perm (Fin 3)
variable (K : Type*) [Field K]

def v (j : Fin 3) (i : Fin 2) : K := if j = i.castSucc then 1 else 0

/-- Action on the augmentation plane in the basis e₀−e₂, e₁−e₂. -/
def rep : S3 →* Mat2 K where
  toFun g := Matrix.of fun i j => v K (g j.castSucc) i - v K (g 2) i
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp [v]
  map_mul' g h := by
    ext i j
    have e (a : Fin 3) :
        ∑ k : Fin 2, (v K (g k.castSucc) i - v K (g 2) i) * v K a k =
        v K (g a) i - v K (g 2) i := by
      fin_cases a <;> simp [Fin.sum_univ_two, v]
    simp only [Matrix.mul_apply, Matrix.of_apply, Equiv.Perm.mul_apply, mul_sub,
      Finset.sum_sub_distrib, e]
    ring

lemma transposition : rep K (Equiv.swap 0 1) = !![0,1;1,0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rep,v,Equiv.swap_apply_def]

lemma cycle : rep K (Equiv.swap 0 1 * Equiv.swap 1 2) = !![-1,-1;1,0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rep,v,Equiv.swap_apply_def]

variable [CharZero K]

def split : (Pseudo2.ofMatrix (rep K)).Split where
  u := Equiv.swap 0 1
  l := 1
  m := -1
  ne := by norm_num
  tr := by
    change (rep K _).trace = _
    rw [transposition]
    simp [Matrix.trace, Fin.sum_univ_two]
  det := by
    change (rep K _).det = _
    rw [transposition]
    simp [det_fin_two]

theorem regression :
    Nonempty ((linearRep (split K).factor.rep).Equiv (linearRep (rep K))) :=
  Pseudo2.recover (rep K) (split K)

end Standard
end LFInfra.Excursion
