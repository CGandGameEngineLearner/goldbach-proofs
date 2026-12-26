import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterProjection.AuxProjection

namespace SFD
noncomputable section
open SFB SurfaceCore SurfaceDigitLength SurfaceFilterTrichotomy

open Polynomial

/-- A triangular polynomial change of coordinates on an orbit. -/
structure Sys where
  D : Data
  C : ℕ
  A : ℕ
  A0 : ℤ[X]
  A1 : ℤ[X]
  B0 : ℤ[X]
  B1 : ℤ[X]
  B2 : ℤ[X]
  M : ℕ
  W0 : ℤ[X]
  We : ℤ[X]
  Wx : ℤ[X]
  Wy : ℤ[X]
  Wz : ℤ[X]
  B0pos : ∀ (b e : ℕ) (t : ℤ), 0 < B0.eval (Tv C A e b t)
  B2pos : ∀ (b e : ℕ) (t : ℤ), 0 < B2.eval (Tv C A e b t)
  Wzpos : ∀ (b e : ℕ) (t : ℤ), 0 < Wz.eval (Tv C A e b t)
  env_good : ∀ (b e : ℕ) (t : ℤ), (env D (Tv C A e b t)).Good
  J : ℕ
  start0 : ℕ → ℕ → ℕ
  pr_start0 : Primrec₂ start0
  fit : ∀ (b e t : ℕ), start0 b e ≤ t → (env D (Tv C A e b t)).Fit t J

namespace Sys
variable (S : Sys)
def T (b e : ℕ) (t : ℤ) := Tv S.C S.A e b t
lemma T_signed (b e : ℕ) (neg : Bool) (t : ℤ) : S.T b e (signed neg t) = S.T b e t := by
  cases neg <;> simp [signed,T,Tv]

def link (T : ℤ) (e : ℕ) (w : Word) (p : Pt) :=
  S.A0.eval T + S.B0.eval T * p 0 = orbAt S.D w T 0 ∧
  S.A1.eval T + S.B1.eval T * p 0 + S.B2.eval T * p 1 = orbAt S.D w T 1 ∧
  S.W0.eval T + S.We.eval T * e + S.Wx.eval T * p 0 + S.Wy.eval T * p 1 + S.Wz.eval T * p 2 =
    (S.M : ℤ) * orbAt S.D w T 2

def solves (b e : ℕ) (t : ℤ) (p : Pt) :=
  ∃ w : Word, Reduced w ∧ S.link (S.T b e t) e w p

def ok (b e : ℕ) (L : Tests) (t : ℤ) (p : Pt) :=
  S.solves b e t p ∧ test L (extend t p)

/-- A computable height beyond which a short linked word lifts identically. -/
structure Lift where
  cutoff : ℕ → ℕ → ℕ → ℕ
  pr_cutoff : Primrec (fun x : ℕ × ℕ × ℕ => cutoff x.1 x.2.1 x.2.2)
  lift : ∀ {b e n t : ℕ} {w : Word} {p : Pt}, 2 ≤ b → w.length ≤ n → Reduced w →
    cutoff b e n ≤ t → S.link (S.T b e t) e w p →
    ∃ f : I → ℤ[X], ∀ z : ℕ, S.link (S.T b e z) e w (fun i => (f i).eval (S.T b e z))

end Sys

end
end SFD
