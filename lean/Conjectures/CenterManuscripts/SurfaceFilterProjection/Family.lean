import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterProjection.Parameters

namespace SFP
noncomputable section
open Filter Topology Finset
open Polynomial hiding map_dvd
namespace Frame
variable (A : Frame)
open SurfaceCore SurfaceCore.Cfg Chart
variable {W : ℕ → Prop} (S : Chart W) (P : S.Rows)
open SFD.Alt Matrix

def natZ (n : A.I → ℕ) := A.familyZ (fun i => (n i:ℤ))

lemma nat_const (n : ℕ) : A.familyZ (fun _ => (n:ℤ)) = n := by rw [A.family_const];simp

lemma germ_binom (n : A.I → ℕ) (d : ℕ) :
    ∏ j ∈ range d, (A.natZ n - (j:A.R)) =
      (d.factorial:A.R) * A.natZ (fun i => (n i).choose d) := by
  have h (j : ℕ) : A.natZ n - (j:A.R) = A.familyZ (fun i => (n i:ℤ) - j) := by
    rw [← A.nat_const j, natZ,← map_sub];rfl
  simp only [h,← map_prod]
  rw [← A.nat_const d.factorial,natZ,← map_mul]
  congr 1;funext i
  rw [Finset.prod_apply,Pi.mul_apply,← descPochhammer_eval_eq_prod_range,
    descPochhammer_eval_eq_descFactorial,Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]

def famMat (M : A.I → Mat ℤ) : Mat A.R := Matrix.of fun i j => A.familyZ (fun u => M u i j)
lemma fam_mul (M N : A.I → Mat ℤ) :
    A.famMat (fun i => M i*N i) = A.famMat M * A.famMat N := by
  apply Matrix.ext; intro i j
  simp only [famMat,of_apply,Matrix.mul_apply,A.family_sum]
  apply Finset.sum_congr rfl;intro k _
  rw [← map_mul];rfl
lemma fam_one : A.famMat (fun _ => 1) = 1 := by
  apply Matrix.ext; intro i j
  simp [famMat,Matrix.one_apply,A.family_const]
lemma fam_pow (M : A.I → Mat ℤ) (n : ℕ) : A.famMat (fun i => M i^n) = A.famMat M ^ n := by
  induction n with
  | zero => simpa using A.fam_one
  | succ n ih =>
    simp only [pow_succ];rw [A.fam_mul,ih]

def mw (G : Cfg) (t : A.I → ℤ) (w : A.I → Word) :=
  A.famMat (fun i => (evalRingHom (t i)).mapMatrix (wordMat G (w i)))

lemma mw_mul (G : Cfg) (t : A.I → ℤ) (w v : A.I → Word) :
    A.mw G t (fun i => w i ++ v i) = A.mw G t w * A.mw G t v := by
  simp only [mw,wordMat,wmat_append,map_mul];rw [A.fam_mul]
lemma mw_nil (G : Cfg) (t : A.I → ℤ) : A.mw G t (fun _ => []) = 1 := by
  simp only [mw,wordMat,wmat_nil,map_one];exact A.fam_one

def wm (G : Cfg) (t : A.I → ℤ) (w : A.I → Word) (r s : Fin 3) :=
  fun i => (wordMat G (w i) r s).eval (t i)

def nu (G : Cfg) (t : A.I → ℤ) (w : A.I → Word) (j : Fin 3) :=
  A.familyZ (fun i => (G.nu (w i) j).eval (t i))

lemma at_family (p : ℤ[X]) (t : A.I → ℤ) :
    atP (A.zz t) p = A.familyZ (fun i => p.eval (t i)) := A.base_along p t
lemma fam_dvd (p : ℤ[X]) (t : A.I → ℤ) (x : A.I → ℤ) (h : ∀ i, p.eval (t i) ∣ x i) :
    atP (A.zz t) p ∣ A.familyZ x := by
  rw [A.at_family];exact map_dvd A.iZ (A.zdvd.mpr (Eventually.of_forall h))

abbrev π (G : Cfg) (t : A.I → ℤ) :=
  Ideal.Quotient.mk (Ideal.span ({atP (A.zz t) G.F ^ G.m} : Set A.R))
lemma πeq (G : Cfg) (t : A.I → ℤ) (x y : A.R) :
    A.π G t x = A.π G t y ↔ atP (A.zz t) G.F ^ G.m ∣ x-y :=
  Ideal.Quotient.eq.trans Ideal.mem_span_singleton

lemma nu_mw (t : A.I → ℤ) (w : A.I → Word) (j : Fin 3) :
    A.π S.G t (A.mw S.G t w j 2) = A.π S.G t (A.nu S.G t w j) := by
  rw [A.πeq,← map_pow]
  change atP _ S.G.S ∣ A.familyZ (A.wm S.G t w j 2) - A.familyZ _
  rw [← map_sub]
  apply A.fam_dvd
  intro i
  have h := Polynomial.eval_dvd (x:=t i) (dvd_sub_comm.mp ((fib_nu S.ok (w i)).2 j))
  rw [eval_sub] at h; exact h

lemma πtracks (G : Cfg) (t : A.I → ℤ) (w : A.I → Word) (B : WMat A.R) (hb : A.Tracks G w B) :
    (A.π G t).mapMatrix ((evalRingHom (A.zz t)).mapMatrix B) =
      (A.π G t).mapMatrix (A.mw G t w) :=
  Matrix.ext fun i j => (A.πeq G t _ _).mpr (hb t i j)

end Frame

end
end SFP
