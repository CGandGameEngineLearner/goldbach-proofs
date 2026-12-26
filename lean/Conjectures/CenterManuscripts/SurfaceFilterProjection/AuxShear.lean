import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterProjection.AuxLarge
import Conjectures.CenterManuscripts.SurfaceFilterProjection.AuxCubic
import Conjectures.CenterManuscripts.SurfaceFilterProjection.AuxRawMoves

namespace SFD
noncomputable section
open SFB SurfaceCore SurfaceDigitLength SurfaceFilterTrichotomy
open Polynomial
namespace Tilt
variable (R : Tilt)

def C (c r : ℕ) := c * (1+R.lenCost)^r + R.t0
def A (_ : Tilt) (r : ℕ) := r+1
def T (c r b e : ℕ) (t : ℤ) := Tv (R.C c r) (R.A r) e b t
def J (r : ℕ) := 1+(1+2*(2*R.A r))*R.D.K.natDegree
def start0 (c r b e : ℕ) := 2 + (2*cB R.D.K).natAbs + (b + R.C c r*(1+e)^R.A r)

lemma leC (c r : ℕ) : R.t0 ≤ R.C c r := by unfold C;omega
lemma size (c r b e : ℕ) (t : ℤ) : R.Large (R.T c r b e t) := by
  apply R.big;unfold T;have := R.leC c r;have := Tv_ge (R.C c r) (R.A r) e b t;omega

lemma env_good (c r b e : ℕ) (t : ℤ) : (env R.D (R.T c r b e t)).Good := by
  refine ⟨gh R.good _,?_⟩
  let U := R.T c r b e t
  intro j
  change seedAt R.D U j < Ks (R.D.K.eval U) (R.D.a.eval U) (R.D.b.eval U) (R.D.c.eval U) (seedAt R.D U)
  have h : Sg R.D U < KS R.D U := (R.size c r b e t).seed
  rw [Ks_eq,seedAt_val]
  have h1 := R.good.α_pos U; have h2 := R.good.β_pos U
  have h3 := R.good.γ_pos U; have h4 := R.good.S_pos U
  simp only [Sg,eval_add] at h
  fin_cases j <;> simp [eval_add] <;> linarith

-- The scale bound follows SurfaceFilterBarrier.Tail.fit.
lemma fit (c r b e t : ℕ) (ht : R.start0 c r b e ≤ t) :
    (env R.D (R.T c r b e t)).Fit t (R.J r) := by
  unfold start0 at ht
  have ht2 : (2:ℤ) ≤ t := by omega
  have ht' : (1:ℤ) ≤ t := by omega
  have h1 : (1:ℤ)+(e:ℤ)+(t:ℤ)^2 ≥ t := by nlinarith [Int.natCast_nonneg e]
  have hu := ((R.size c r b e t).base).T2
  refine ⟨R.env_good c r _ _ _,ht2,?_,?_⟩
  · have h2 := ((R.size c r b e t).base).Ks
    rw [← Ks_eq] at h2
    apply le_trans _ h2
    have hc : (1:ℤ) ≤ (R.C c r) := by have := R.t2;have := R.leC c r;omega
    unfold T Tv
    exact h1.trans ((le_self_pow₀ (ht'.trans h1) (by unfold A;omega : (R.A r) ≠ 0)).trans
      ((le_mul_of_one_le_left (by positivity) hc).trans (le_add_of_nonneg_left (by positivity))))
  · have h2 : (b:ℤ)+(R.C c r)*(1+(e:ℤ))^(R.A r) ≤ t := by
      exact_mod_cast (by omega : b+(R.C c r)*(1+e)^(R.A r) ≤ t)
    have h3 : (t:ℤ)+1 ≤ (t:ℤ)^2 := by nlinarith
    have h4 : R.T c r b e t ≤ (t:ℤ)^(1+2*(2*(R.A r))) := by
      rw [pow_add,pow_one,pow_mul]
      exact (Tv_le _ _ _ _ _).trans (mul_le_mul h2 (pow_le_pow_left₀ (by positivity) h3 _) (by positivity) (by positivity))
    change 2 * R.D.K.eval (R.T c r b e t) ≤ (t:ℤ)^(R.J r)
    have hk := (le_abs_self _).trans (abs_eval_le R.D.K (R.T c r b e t) (by omega))
    apply le_trans (mul_le_mul_of_nonneg_left hk (by decide : (0:ℤ) ≤ 2))
    rw [← mul_assoc,J,pow_add,pow_one,pow_mul]
    exact mul_le_mul (by omega) (pow_le_pow_left₀ (by omega) h4 _) (by positivity) (by positivity)


def f0 := Polynomial.X ^ R.d * (1+R.D.α+R.D.β)
def fe := (Polynomial.X : ℤ[X]) ^ R.d
def fx := Polynomial.X ^ R.d * (R.D.cX+R.B1)
def fy := Polynomial.X ^ R.d * R.D.cY
def shift (T : ℤ) (e : ℕ) (p : Pt) :=
  R.f0.eval T + R.fe.eval T * e + R.fx.eval T * p 0 + R.fy.eval T * p 1
def push (T : ℤ) (e : ℕ) (p : Pt) : Pt := ![p 0,p 1,p 2+R.shift T e p]
def pull (T : ℤ) (e : ℕ) (p : Pt) : Pt := ![p 0,p 1,p 2-R.shift T e p]

def sys (c r : ℕ) : Sys where
  D := R.D
  C := R.C c r
  A := R.A r
  A0 := R.D.α
  A1 := R.D.β
  B0 := R.D.cX
  B1 := R.B1
  B2 := R.D.cY
  M := R.M
  W0 := R.W0 - R.Wz * R.f0
  We := R.We - R.Wz * R.fe
  Wx := R.Wx - R.Wz * R.fx
  Wy := R.Wy - R.Wz * R.fy
  Wz := R.Wz
  B0pos b e t := (R.size c r b e t).base.pX
  B2pos b e t := (R.size c r b e t).base.pY
  Wzpos b e t := (R.size c r b e t).pZ
  env_good := R.env_good c r
  J := R.J r
  start0 := R.start0 c r
  pr_start0 := by
    open Primrec SFB.PR in
      exact to₂ (add (const _) (add fst (mul (const _) (pow (add (const 1) snd) (const _)))))
  fit := R.fit c r

lemma pull_push (T : ℤ) (e : ℕ) (p : Pt) : R.pull T e (R.push T e p) = p := by
  funext i;fin_cases i <;> simp [pull,push,shift]
lemma push_pull (T : ℤ) (e : ℕ) (p : Pt) : R.push T e (R.pull T e p) = p := by
  funext i;fin_cases i <;> simp [pull,push,shift]

variable {T : ℤ} {c r e : ℕ} {w : Word} {p : Pt}
lemma link_iff (c r : ℕ) : (R.sys c r).link T e w p ↔ R.raw T e w (R.pull T e p) := by
  simp only [Sys.link,sys,raw,pull,shift,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.head_cons,Matrix.tail_cons,eval_sub,eval_mul]
  apply and_congr_right;intro
  apply and_congr_right;intro
  exact iff_of_eq (congrArg (· = _) (by ring))

lemma push_link (c r : ℕ) (h : R.raw T e w p) : (R.sys c r).link T e w (R.push T e p) := by
  rw [R.link_iff c r,R.pull_push]
  exact h

def pushPoly (e : ℕ) (f : I → ℤ[X]) : I → ℤ[X] :=
  ![f 0,f 1,f 2 + (R.f0 + R.fe * e + R.fx * f 0 + R.fy * f 1)]
lemma eval_push (e : ℕ) (f : I → ℤ[X]) (T : ℤ) :
    (fun i => (R.pushPoly e f i).eval T) = R.push T e (fun i => (f i).eval T) := by
  funext i;fin_cases i <;> simp [pushPoly,push,shift]
lemma push_word (c r : ℕ) {f : I → ℤ[X]} (hf : ∀ T : ℤ, R.raw T e w (fun i => (f i).eval T)) :
    ∀ T : ℤ, (R.sys c r).link T e w (fun i => (R.pushPoly e f i).eval T) := by
  intro T;rw [R.eval_push]
  exact R.push_link c r (hf T)

set_option maxHeartbeats 700000 in
lemma key (h : (R.sys c r).link T e w p) :
    R.Wz.eval T * p 2 = (R.M : ℤ) * orbAt R.D w T 2 + (T ^ R.d * R.Wz.eval T - R.V0.eval T)
      + (T ^ R.d * R.Wz.eval T - R.We.eval T) * e + (T ^ R.d * R.Wz.eval T - R.gx.eval T) * orbAt R.D w T 0
      + (T ^ R.d * R.Wz.eval T - R.gy.eval T) * orbAt R.D w T 1 := by
  simp only [Sys.link,sys] at h
  rw [← h.1,← h.2.1,← h.2.2]
  simp only [V0,Wx,Wy,B1,f0,fe,fx,fy,eval_mul,eval_add,eval_sub,eval_X,eval_pow,eval_one]
  ring

end Tilt

end
end SFD
