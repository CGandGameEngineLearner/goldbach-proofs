import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterBarrier.Tests

namespace SFB
noncomputable section

open SurfaceCore SurfaceDigitLength Polynomial

variable {n : ℕ} {d : Args} {u : Z}

lemma Cost.pow (ha : Cost d n u) (i : ℕ) : Cost d (n+i) (u^i) := by
  induction i with
  | zero => simp;exact Cost.one _ _
  | succ j ih => rw [pow_succ,← Nat.add_assoc];exact ih.mul (ha.mono (by omega))

def pe (T : Z) (p : ℤ[X]) : Z := (p.eval T.1,p.eval T.2)

lemma cost_eval (p : ℤ[X]) : ∃ k : ℕ, ∀ {n : ℕ} {d : Args} {u : Z}, Cost d n u →
    Cost d (n+k) (pe u p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨j,hj⟩ := hp
    obtain ⟨k,hk⟩ := hq
    refine ⟨j+k+1,fun {n d u} h => ?_⟩
    rw [show pe u (p+q) = pe u p + pe u q by simp [pe,Prod.mk_add_mk], ← Nat.add_assoc]
    exact ((hj h).mono (by omega)).add ((hk h).mono (by omega))
  | monomial j a =>
    refine ⟨a.natAbs+j+1,fun {n d u} h => ?_⟩
    rw [show pe u (monomial j a) = both a * u^j by ext <;> simp [pe,both],← Nat.add_assoc]
    exact (Cost.const _ _ (by have := cap_gt (n+(a.natAbs+j));omega)).mul ((h.pow j).mono (by omega))

def tv (C A b e : ℕ) (t : Z) : Z := (Tv C A e b t.1,Tv C A e b t.2)
def costT (C A b e : ℕ) := C+b+e+2+A+2
lemma ctv (C A b e : ℕ) (d : Args) : Cost d (costT C A b e) (tv C A b e d.t) := by
  let n := C+b+e
  have small (j : ℕ) (hj : j ≤ n) : Cost d n (both j) :=
    Cost.const _ _ (by simpa using hj.trans (cap_gt n).le)
  have h1 := ((Cost.one d n).add (small e (by unfold n;omega))).add
    ((Cost.vars d n).1.mul (Cost.vars d n).1)
  have h2 := ((small C (by unfold n;omega)).mono (by omega)).mul (h1.pow A)
  have h3 := ((small b (by unfold n;omega)).mono (by omega)).add h2
  convert h3 using 1
  · rfl
  ext <;> simp [tv,Tv,both,pow_two]

def plist {D : Data} (X : Aux D) : List ℤ[X] :=
  [D.a,D.b,D.c,D.K,D.κ,D.α,D.β,D.cX,D.cY,X.W0,X.We,X.Wx,X.Wy,X.Wz,Polynomial.X^X.d]
def fixed {D : Data} (X : Aux D) (C A b : ℕ) :=
  costT C A b 0 + ((plist X).map fun p => (cost_eval p).choose).sum + X.M
def budget {D : Data} (X : Aux D) (C A b e : ℕ) := e + fixed X C A b

variable {D : Data} {X : Aux D} {C A b e : ℕ}
lemma coeffs (X : Aux D) (C A b e : ℕ) (d : Args) (p : ℤ[X]) (hp : p ∈ plist X) :
    Cost d (budget X C A b e) (pe (tv C A b e d.t) p) := by
  refine ((cost_eval p).choose_spec (ctv C A b e d)).mono ?_
  have hh : (cost_eval p).choose ≤ ((plist X).map fun q => (cost_eval q).choose).sum :=
    List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map.mpr ⟨p,hp,rfl⟩)
  unfold budget fixed costT;omega

def link (X : Aux D) (T : ℤ) (e : ℕ) (w : Word) (p : Pt) : Prop :=
  D.α.eval T + D.cX.eval T * p 0 = orbAt D w T 0 ∧
  D.β.eval T + D.cY.eval T * p 1 = orbAt D w T 1 ∧
  wnum X T e (p 0) (p 1) (p 2) = (X.M : ℤ) * orbAt D w T 2

lemma link.ev {w : Word} {T : ℤ} {p : Pt} (h : link X T e w p) :
    evP (pdOf X).P T e (p 0) (p 1) (p 2) = 0 := by
  rw [evP_pd,h.1,h.2.1,h.2.2,Gp_cub,← p_eq,orbAt,SurfaceDigitLength.cub_act,← kappa_eval,sub_self,mul_zero]

def duo (D : Data) (T : Z) (w v : Word) (i : I) : Z := (orbAt D w T.1 i,orbAt D v T.2 i)
def linP (D : Data) (i : I) := if i = 0 then D.a else if i = 1 then D.b else D.c

lemma roots {i j l : I} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (D : Data) (T : ℤ) (w : Word) :
    orbAt D (i::w) T i + orbAt D w T i = D.K.eval T * (orbAt D w T j * orbAt D w T l) + (linP D i).eval T ∧
    orbAt D (i::w) T i * orbAt D w T i =
    orbAt D w T j * orbAt D w T j + orbAt D w T l * orbAt D w T l -
    ((linP D j).eval T * orbAt D w T j + (linP D l).eval T * orbAt D w T l) - D.κ.eval T := by
  have hc : D.κ.eval T = cub (D.K.eval T) (D.a.eval T) (D.b.eval T) (D.c.eval T) (orbAt D w T) := by
    rw [orbAt,SurfaceDigitLength.cub_act,kappa_eval]
  rw [hc,show orbAt D (i::w) T i = D.K.eval T * oth (orbAt D w T) i +
    SurfaceDigitLength.lin (D.a.eval T) (D.b.eval T) (D.c.eval T) i - orbAt D w T i from vieta_self _ _ _ _ _ _,
    E.prod _ hij hil hjl]
  fin_cases i <;> fin_cases j <;> fin_cases l <;>
    simp [cub,linP,SurfaceDigitLength.lin] at hij hil hjl ⊢ <;> ring

end
end SFB
