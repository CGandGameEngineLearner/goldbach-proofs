
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.LLCGL2Hitchin.LLCGL2Bijection
import Mathlib.Algebra.Polynomial.Basic



/-!
# Algebra of depth-zero local factor formulas

We take u = q^{-s}, an additive character of conductor zero, and geometric
Frobenius. All L data are inverse Euler polynomials. A twisting character
is separated into its tame part and a character on principal units (trivial
or of conductor at least two). The Gauss coefficients are arbitrary inputs
for that fixed principal-unit character. This proves identities of formulas,
without deriving a local functional equation on representations.
-/


noncomputable section
open Polynomial
namespace LanglandsGaloisGeo.LLCGL2Hitchin.DepthZero

variable (q : ℕ) (K : Type*) [Field K]

structure GaussData where
  wild : ℕ
  not_one : wild ≠ 1
  base : inertia q K → K
  extension : Orbit q K → K

variable {q K} {b : Scale q K}

def conductor (G : GaussData q K) (a : inertia q K) : ℕ := by
  classical
  exact if G.wild = 0 then if a = 1 then 0 else 1 else G.wild

def extConductor (G : GaussData q K) := max 1 G.wild

theorem wild_conductor (G : GaussData q K) (h : G.wild ≠ 0) (a : inertia q K) :
    2 ≤ G.wild ∧ conductor G a = G.wild ∧ extConductor G = G.wild := by
  have hn := G.not_one
  have h2 : 2 ≤ G.wild := by omega
  exact ⟨h2, by simp [conductor, h], max_eq_right (by omega)⟩

def euler (G : GaussData q K) (x : Tame q K) : K[X] :=
  if conductor G x.2 = 0 then 1 - C x.1.val * X else 1

def tate (G : GaussData q K) (x : Tame q K) : K[X] :=
  let m := conductor G x.2
  if m = 0 then 1 else C (x.1.val ^ m * G.base x.2) * X ^ m

def product (f : Tame q K → K[X]) : Sym2 (Tame q K) → K[X] :=
  Sym2.lift ⟨fun x y => f x * f y, fun _ _ => mul_comm _ _⟩

def arithmeticLInv (b : Scale q K) (G : GaussData q K) : Parameter q K → K[X]
  | .split p => product (euler G) p
  | .special x => euler G (x * ur b.t⁻¹)
  | .induced _ => 1

def labelLInv (G : GaussData q K) : Label b → K[X]
  | .character x => euler G (x * ur b.t) * euler G (x * ur b.t⁻¹)
  | .principal p => product (euler G) p.val
  | .steinberg x => euler G (x * ur b.t⁻¹)
  | .cuspidal _ => 1

theorem match_LInv (G : GaussData q K) (π : Label b) :
    labelLInv G π = arithmeticLInv b G (correspond π) := by
  cases π <;> rfl

/-- For conductor zero the quotient by ker N has eigenvalue χ(ϖ) q^{1/2}. -/
def monodromy (b : Scale q K) (G : GaussData q K) (x : Tame q K) : K[X] :=
  if conductor G x.2 = 0 then -C (x.1.val * b.t.val) * X else 1

/-- Unramified quadratic induction with λ = 1 and u_E = u². -/
def inducedEpsilon (G : GaussData q K) (d : Regular q K) : K[X] :=
  C (d.1.val ^ extConductor G * G.extension d.2) * (X ^ 2) ^ extConductor G

def arithmeticEpsilon (b : Scale q K) (G : GaussData q K) : Parameter q K → K[X]
  | .split p => product (tate G) p
  | .special x => product (tate G) (boundary b x) * monodromy b G x
  | .induced d => inducedEpsilon G d

def labelEpsilon (G : GaussData q K) : Label b → K[X]
  | .character x => tate G x ^ 2
  | .principal p => product (tate G) p.val
  | .steinberg x =>
    if conductor G x.2 = 0 then -C (x.1.val * b.t.val) * X else tate G x ^ 2
  | .cuspidal d =>
    C ((-1 : K) ^ extConductor G * G.extension d.2 * d.1.val ^ extConductor G) *
      X ^ (2 * extConductor G)

theorem tate_shift (G : GaussData q K) (x : Tame q K) (u : Kˣ) :
    tate G (x * ur u) = tate G x * C (u.val ^ conductor G x.2) := by
  simp only [tate, ur, Prod.fst_mul, Prod.snd_mul, mul_one, Units.val_mul]
  split
  · next h => rw [h, pow_zero, C_1, one_mul]
  · rw [mul_pow, mul_right_comm (x.1.val ^ _), C_mul, mul_right_comm _ (C _)]

theorem product_boundary (b : Scale q K) (G : GaussData q K) (x : Tame q K) :
    product (tate G) (boundary b x) = tate G x ^ 2 := by
  change tate G (x * ur b.t) * tate G (x * ur b.t⁻¹) = _
  rw [tate_shift, tate_shift, mul_mul_mul_comm, ← C_mul, ← mul_pow,
    Units.mul_inv, one_pow, C_1, mul_one, sq]

theorem rectified_epsilon (b : Scale q K) (G : GaussData q K) (d : Regular q K) :
    labelEpsilon G (.cuspidal (b := b) d) = inducedEpsilon G (rectify d) := by
  simp only [labelEpsilon, inducedEpsilon, rectify, Units.val_neg, pow_mul]
  rw [neg_pow d.1.val, mul_right_comm]

theorem match_epsilon (G : GaussData q K) (π : Label b) :
    labelEpsilon G π = arithmeticEpsilon b G (correspond π) := by
  cases π with
  | character x => exact (product_boundary b G x).symm
  | principal p => rfl
  | steinberg x =>
    rw [correspond, arithmeticEpsilon, product_boundary, labelEpsilon, monodromy]
    split
    · next h => simp [tate, h]
    · rw [mul_one]
  | cuspidal d => exact rectified_epsilon b G d

/-- Formula matching for each tame twist and any additional principal-unit data. -/
theorem match_twisted (G : GaussData q K) (π : Label b) (a : Tame q K) :
    labelLInv G (π.twist a) = arithmeticLInv b G ((correspond π).twist a) ∧
    labelEpsilon G (π.twist a) = arithmeticEpsilon b G ((correspond π).twist a) := by
  rw [← correspond_twist]
  exact ⟨match_LInv G _, match_epsilon G _⟩

theorem wild_LInv (G : GaussData q K) (h : G.wild ≠ 0) (π : Label b) :
    labelLInv G π = 1 := by
  have e (x : Tame q K) : euler G x = 1 := by
    simp [euler, (wild_conductor G h x.2).2.1, h]
  rw [match_LInv]
  cases correspond π with
  | split p =>
    induction p using Sym2.ind with
    | _ x y => exact (congrArg₂ (· * ·) (e x) (e y)).trans (one_mul _)
  | special x => exact e _
  | induced d => rfl

end LanglandsGaloisGeo.LLCGL2Hitchin.DepthZero
