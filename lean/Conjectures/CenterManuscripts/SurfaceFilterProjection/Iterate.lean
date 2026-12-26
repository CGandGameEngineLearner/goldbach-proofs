import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterProjection.Family

namespace SFP
noncomputable section
open Filter Topology Finset
open Polynomial
namespace Frame
variable (A : Frame)
open SurfaceCore SurfaceCore.Cfg Chart
variable {W : ℕ → Prop} (S : Chart W) (P : S.Rows)
open SFD.Alt Matrix

def loopM (G : Cfg) (i j : Fin 3) := cycle G.α G.β G.γ i j
lemma loop_pow (G : Cfg) (i j : Fin 3) (n : ℕ) :
    wordMat G (alt i j (2*n)) = (loopM G i j + 1)^n := by
  induction n with
  | zero => simp [wordMat,alt]
  | succ n ih =>
    rw [Nat.mul_succ,alt,alt,word_cons,word_cons,word_cons,word_cons,ih,pow_succ']
    simp only [loopM,cycle,sub_add_cancel,pow_two,mul_assoc]

lemma loop_sum (a u : Word) (i j : Fin 3) (n : ℕ) (r s : Fin 3) :
    S.G.F^S.G.m ∣ wordMat S.G (a ++ alt i j (2*n) ++ u) r s -
      ∑ d ∈ range S.G.m, (wordMat S.G a * loopM S.G i j ^ d * wordMat S.G u) r s * (n.choose d:ℤ[X]) := by
  have ha (v w : Word) : wordMat S.G (v++w) = wordMat S.G v * wordMat S.G w := by
    rw [wordMat,wmat_append,map_mul];rfl
  rw [ha,ha,loop_pow,pow_formula]
  apply sum_congr_mod
  · intro d hd
    simp [Nat.choose_eq_zero_of_lt (show n < d by omega)]
  intro d hd
  exact ((pow_dvd_pow S.G.F hd).trans (window_div
    (A:=wordMat S.G a) (B:=wordMat S.G u) (cycle_div S.ok.Fα S.ok.Fβ S.ok.Fγ i j) d r s)).mul_right _

lemma fam_fixed (t : A.I → ℤ) (N : Mat ℤ[X]) :
    A.famMat (fun i => (evalRingHom (t i)).mapMatrix N) = (atP (A.zz t)).mapMatrix N :=
  Matrix.ext fun r s => (A.at_family (N r s) t).symm

lemma fam_term (G : Cfg) (t : A.I → ℤ) (a u : A.I → Word) (N : Mat ℤ[X]) (d : ℕ) (r s : Fin 3) :
    (A.mw G t a * (atP (A.zz t)).mapMatrix N ^ d * A.mw G t u) r s =
    A.familyZ (fun k => ((wordMat G (a k) * N^d * wordMat G (u k)) r s).eval (t k)) := by
  rw [mw,mw,← A.fam_fixed,← A.fam_pow,← A.fam_mul,← A.fam_mul]
  simp only [← map_pow,← map_mul]
  rfl

lemma repeated (t : A.I → ℤ) (a u : A.I → Word) (i j : Fin 3) (n : A.I → ℕ) (r s : Fin 3) :
    A.π S.G t (A.mw S.G t (fun k => a k ++ alt i j (2*n k) ++ u k) r s) =
    A.π S.G t (∑ d ∈ range S.G.m, (A.mw S.G t a * (atP (A.zz t)).mapMatrix
      (loopM S.G i j) ^ d * A.mw S.G t u) r s * A.natZ (fun k => (n k).choose d)) := by
  rw [A.πeq,← map_pow]
  change _ ∣ A.familyZ (A.wm S.G t _ r s) - _
  simp only [A.fam_term,natZ,← map_mul,← map_sum,← map_sub]
  apply A.fam_dvd
  intro k
  have h := Polynomial.eval_dvd (x:=t k) (loop_sum S (a k) (u k) i j (n k) r s)
  simp only [eval_sub,eval_finsetSum,eval_mul,eval_natCast] at h
  simp only [Pi.sub_apply,Finset.sum_apply,Pi.mul_apply]
  exact h


end Frame

end
end SFP
