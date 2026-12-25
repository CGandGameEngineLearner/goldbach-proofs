import Conjectures.CenterManuscripts.SurfaceSpecializationDensity.SurfaceCore.LinesDefs
import Conjectures.CenterManuscripts.SurfaceSpecializationDensity.SurfaceCore.FibreCore

/-!
Main chain: the explicit construction (sub24), definitions only.

`Cfg` collects the tests (Lemma lines24), the centres (Centres module) and the interpolation
polynomials.  `A j`, `B j` (`j = 0,1,2,3` for the coefficient of `1, e, X, Y`) are `D0 G0`,
`D0 G1` at the base scale `D0 = 2 e2`; the final scale is `M = D1 = cst D0`, where `cst` is
divisible by the resultant product `Rres` used in the fibre argument.

Substitution (sub24), in normalized coordinates `(U,V,W) = (α,β,γ) + S (u,v,w)`:
`u = F^k X`, `v = F^(k+1) Y`, `w = W1 + F^(2k-1) G0 + F^(2k) G1 + H Z / D1`,
`W1 = 1 + (α v + β u)/2`, `H = F^(2k) F2`.

`Cfg.Ok W` lists every hypothesis used downstream (all of them are supplied by
`lines_ext`, `centres_exist` and Chinese remaindering).
-/

namespace SurfaceCore

open Polynomial

/-- Data of the construction. -/
structure Cfg where
  d : ℕ
  n : ℕ
  τ : Fin n → Test
  cs : Fin n → ℤ
  Dc : ℕ
  F : Polynomial ℤ
  α : Polynomial ℤ
  β : Polynomial ℤ
  γ : Polynomial ℤ
  K : Polynomial ℤ
  a : Polynomial ℤ
  b : Polynomial ℤ
  c : Polynomial ℤ
  ρ : Fin n → Polynomial ℚ
  e2 : ℕ
  cst : ℕ
  A : Fin 4 → Polynomial ℤ
  B : Fin 4 → Polynomial ℤ
  rr : Fin n → Fin n → ℤ

namespace Cfg

noncomputable section

variable (G : Cfg)

/-- `Z[T] -> Q[T]`. -/
abbrev toQ (f : Polynomial ℤ) : Polynomial ℚ := Polynomial.map (Int.castRingHom ℚ) f

/-- `k = 2d+2` (Lemma reflection24). -/
def k : ℕ := 2 * G.d + 2
/-- `S = F^m`; `m` is the value produced by `centres_exist (d+1)`. -/
def m : ℕ := 2 * (2 * (G.d + 1) + 2) + 2
def S : Polynomial ℤ := G.F ^ G.m
/-- The place of test `i`. -/
def fZ (i : Fin G.n) : Polynomial ℤ := (X - C (G.cs i)) ^ 2 - C (G.τ i).r
def fQ (i : Fin G.n) : Polynomial ℚ := toQ (G.fZ i)
/-- Product of the places of square tests. -/
def F2 : Polynomial ℤ := ∏ i ∈ Finset.univ.filter (fun i => (G.τ i).sq = true), G.fZ i
/-- Multiplicity of place `i` in `H`. -/
def bx (i : Fin G.n) : ℕ := if (G.τ i).sq then 2 * G.k + 1 else 2 * G.k
def H : Polynomial ℤ := G.F ^ (2 * G.k) * G.F2
/-- `D1`. -/
def M : ℕ := G.cst * (2 * G.e2)

/-! Base scale (`D0 = 2 e2`) affine coefficients, normalized so that the carry polynomial is
`Qb = D0 w - g0b - e geb - gxb u - gyb v`. -/
def g0b : Polynomial ℤ := C (2 * (G.e2 : ℤ)) + G.F ^ (2 * G.k - 1) * G.A 0 + G.F ^ (2 * G.k) * G.B 0
def geb : Polynomial ℤ := G.F ^ (2 * G.k - 1) * G.A 1 + G.F ^ (2 * G.k) * G.B 1
def gxb : Polynomial ℤ := C (G.e2 : ℤ) * G.β + G.F ^ (G.k - 1) * G.A 2 + G.F ^ G.k * G.B 2
def gyb : Polynomial ℤ := C (G.e2 : ℤ) * G.α + G.F ^ (G.k - 2) * G.A 3 + G.F ^ (G.k - 1) * G.B 3

/-! Final scale (`D1 = cst D0`). -/
def g0 : Polynomial ℤ := C (G.cst : ℤ) * G.g0b
def ge : Polynomial ℤ := C (G.cst : ℤ) * G.geb
def gx : Polynomial ℤ := C (G.cst : ℤ) * G.gxb
def gy : Polynomial ℤ := C (G.cst : ℤ) * G.gyb

def Mz : Polynomial ℤ := C (G.M : ℤ)

def cX : Polynomial ℤ := G.S * G.F ^ G.k
def cY : Polynomial ℤ := G.S * G.F ^ (G.k + 1)
/-- `D1` times the coefficients of the third forward coordinate. -/
def wt0 : Polynomial ℤ := G.Mz * G.γ + G.S * G.g0
def wte : Polynomial ℤ := G.S * G.ge
def wtx : Polynomial ℤ := G.S * G.F ^ G.k * G.gx
def wty : Polynomial ℤ := G.S * G.F ^ (G.k + 1) * G.gy
def wtz : Polynomial ℤ := G.S * G.H

/-- Value of the cubic at the seed. -/
def κ : Polynomial ℤ := cub G.K G.a G.b G.c ![G.α, G.β, G.γ + G.S]

def Ub : MvPolynomial (Fin 4) (Polynomial ℤ) :=
  MvPolynomial.C G.α + MvPolynomial.C G.cX * MvPolynomial.X 1
def Vb : MvPolynomial (Fin 4) (Polynomial ℤ) :=
  MvPolynomial.C G.β + MvPolynomial.C G.cY * MvPolynomial.X 2
def Wb : MvPolynomial (Fin 4) (Polynomial ℤ) :=
  MvPolynomial.C G.wt0 + MvPolynomial.C G.wte * MvPolynomial.X 0
    + MvPolynomial.C G.wtx * MvPolynomial.X 1 + MvPolynomial.C G.wty * MvPolynomial.X 2
    + MvPolynomial.C G.wtz * MvPolynomial.X 3

/-- `P = D1^2 (f(forward) - f(seed))`, integral coefficients. -/
def Pd : MvPolynomial (Fin 4) (Polynomial ℤ) :=
  MvPolynomial.C G.Mz ^ 2 * (G.Ub ^ 2 + G.Vb ^ 2) + G.Wb ^ 2
    - MvPolynomial.C G.Mz * MvPolynomial.C G.K * G.Ub * G.Vb * G.Wb
    - MvPolynomial.C G.Mz ^ 2 * MvPolynomial.C G.a * G.Ub
    - MvPolynomial.C G.Mz ^ 2 * MvPolynomial.C G.b * G.Vb
    - MvPolynomial.C G.Mz * MvPolynomial.C G.c * G.Wb
    - MvPolynomial.C G.Mz ^ 2 * MvPolynomial.C G.κ

/-- The data `D : Data` of the construction. -/
def data : Data where
  F := G.F
  S := G.S
  α := G.α
  β := G.β
  γ := G.γ
  K := G.K
  a := G.a
  b := G.b
  c := G.c
  cX := G.cX
  cY := G.cY
  w0 := C (1 / (G.M : ℚ)) * toQ G.wt0
  we := C (1 / (G.M : ℚ)) * toQ G.wte
  wx := C (1 / (G.M : ℚ)) * toQ G.wtx
  wy := C (1 / (G.M : ℚ)) * toQ G.wty
  wz := C (1 / (G.M : ℚ)) * toQ G.wtz
  q := (G.M : ℚ) ^ 2
  P := G.Pd

/-- Normalized coordinates of an orbit point: `orb w = (α, β, γ) + S ν`. -/
def nu (w : List (Fin 3)) (j : Fin 3) : Polynomial ℤ :=
  (G.data.orb w j - ![G.α, G.β, G.γ] j) /ₘ G.S

/-- Carry polynomial at base scale (`E_n` of densefibres24); at final scale it is
`cst * Qb = D1 ν2 - g0 - e ge - gx ν0 - gy ν1` (the `LiftHyp.Q` of Lift). -/
def Qb (e : ℕ) (w : List (Fin 3)) : Polynomial ℤ :=
  C (2 * (G.e2 : ℤ)) * G.nu w 2 - G.g0b - C (e : ℤ) * G.geb - G.gxb * G.nu w 0 - G.gyb * G.nu w 1

/-- `s` of (choice24). -/
def sdeg : ℕ := G.α.natDegree + G.β.natDegree + (G.γ + G.S).natDegree

/-- All hypotheses on the configuration. -/
structure Ok (W : ℕ → Prop) : Prop where
  -- tests (Lemma lines24, `lines_ext`)
  n_pos : 0 < G.n
  nonsq : ∀ i, ¬ IsSquare (G.τ i).r
  dir1 : ∀ (e : ℕ) (p q : P3), p.IsHomogeneous G.d → q.IsHomogeneous (G.d + 1) →
    (∀ i, (G.τ i).val p q e = 0) → W e
  dir2 : ∀ e : ℕ, W e → ∃ p q : P3, p.IsHomogeneous G.d ∧ q.IsHomogeneous (G.d + 1) ∧
    (∀ s, (2 : ℤ) ^ (2 * (2 * G.d + 2) + 1) ∣ p.coeff s) ∧
    (∀ s, (2 : ℤ) ^ (2 * (2 * G.d + 2) + 1) ∣ q.coeff s) ∧
    q.coeff (Finsupp.single 0 (G.d + 1)) = 0 ∧ ∀ i, (G.τ i).val p q e = 0
  solv : ∀ (e : ℕ) (i : Fin G.n), ∃ π κ : ℤ, (2 : ℤ) ^ (2 * (2 * G.d + 2) + 1) ∣ π ∧
    (2 : ℤ) ^ (2 * (2 * G.d + 2) + 1) ∣ κ ∧
    (G.τ i).val (MvPolynomial.C π * MvPolynomial.X 2 ^ G.d)
      (MvPolynomial.C κ * MvPolynomial.X 2 ^ (G.d + 1)) e = 0
  -- centres (`centres_exist (d+1)`)
  Dc_pos : 0 < G.Dc
  F_eq : G.F = ∏ i, G.fZ i
  F_monic : G.F.Monic
  F_root : ∀ t : ℤ, G.F.eval t ≠ 0
  cop : ∀ i j, i ≠ j → IsCoprime (G.fQ i) (G.fQ j)
  ρ2 : ∀ i, G.fQ i ^ (G.k + 4) ∣ G.ρ i ^ 2 - C (((G.τ i).r : ℤ) : ℚ)
  ρ1 : ∀ i, G.fQ i ∣ G.ρ i - (X - C ((G.cs i : ℤ) : ℚ))
  cα : ∀ i, G.fQ i ^ (G.k + 4) ∣ toQ G.α - toQ G.F * C (G.Dc : ℚ) * G.ρ i
  cβ : ∀ i, G.fQ i ^ (G.k + 4) ∣ toQ G.β - toQ G.F * C (G.Dc : ℚ) * C (((G.τ i).b : ℤ) : ℚ)
  cγ : ∀ i, G.fQ i ^ (G.k + 4) ∣ toQ G.γ - toQ G.F * C (G.Dc : ℚ)
  Fα : G.F ∣ G.α
  Fβ : G.F ∣ G.β
  Fγ : G.F ∣ G.γ
  α_monic : G.α.Monic
  β_monic : G.β.Monic
  γS_monic : (G.γ + G.S).Monic
  α_lt : G.α.natDegree < G.S.natDegree
  β_lt : G.β.natDegree < G.S.natDegree
  γ_lt : G.γ.natDegree < G.S.natDegree
  pos : ∀ t : ℤ, 0 < G.α.eval t ∧ 0 < G.β.eval t ∧ 0 < G.γ.eval t ∧ 0 < G.S.eval t
  cong_K : G.S ^ 2 ∣ G.K - 1
  cong_a : G.S ^ 2 ∣ G.a - (2 * G.α - G.β * G.γ)
  cong_b : G.S ^ 2 ∣ G.b - (2 * G.β - G.α * G.γ)
  cong_c : G.S ^ 2 ∣ G.c - (2 * G.γ - G.α * G.β)
  gap_a : 2 * G.sdeg < G.a.natDegree
  gap_b : G.sdeg + G.a.natDegree < G.b.natDegree
  gap_c : G.sdeg + G.b.natDegree < G.c.natDegree
  gap_K : G.sdeg + G.c.natDegree < G.K.natDegree
  K_monic : G.K.Monic
  growth : ∀ t : ℤ, 6 + |G.a.eval t| + |G.b.eval t| + |G.c.eval t|
    + 2 * (G.α.eval t + G.β.eval t + G.γ.eval t + G.S.eval t) < G.K.eval t
  -- interpolation (sub24) and the fibre constants
  e2_pos : 0 < G.e2
  cst_pos : 0 < G.cst
  bez : ∀ i j, i ≠ j → ∃ A B : Polynomial ℤ, A * G.fZ i + B * G.fZ j = C (G.rr i j)
  hcst : Rres G.rr G.bx ∣ (G.cst : ℤ)
  -- linear test: `G0 = B_i (mod f_i)`, written without denominators
  lin0 : ∀ i, (G.τ i).sq = false →
    G.fQ i ∣ toQ (G.A 0) - C (2 * (G.e2 : ℚ) * (G.τ i).c0)
  lin1 : ∀ i, (G.τ i).sq = false →
    G.fQ i ∣ toQ (G.A 1) - C (2 * (G.e2 : ℚ) * (G.τ i).c1)
  lin2 : ∀ i, (G.τ i).sq = false →
    G.fQ i ∣ C (((G.τ i).r : ℚ) * (G.Dc : ℚ) ^ G.k) * toQ (G.A 2)
      - C (2 * (G.e2 : ℚ) * (G.τ i).α) * G.ρ i
  lin3 : ∀ i, (G.τ i).sq = false →
    G.fQ i ∣ C (((G.τ i).r : ℚ) * (G.Dc : ℚ) ^ (G.k + 1)) * toQ (G.A 3)
      - C (2 * (G.e2 : ℚ) * (G.τ i).β) * G.ρ i
  -- square test: `G0 = 0 (mod f_i^2)`, `G1 = B_i / 2 (mod f_i)`
  sqA : ∀ i, (G.τ i).sq = true → ∀ j, G.fQ i ^ 2 ∣ toQ (G.A j)
  sq0 : ∀ i, (G.τ i).sq = true →
    G.fQ i ∣ toQ (G.B 0) - C ((G.e2 : ℚ) * (G.τ i).r * (G.Dc : ℚ) ^ (2 * G.k) * (G.τ i).c0)
  sq1 : ∀ i, (G.τ i).sq = true →
    G.fQ i ∣ toQ (G.B 1) - C ((G.e2 : ℚ) * (G.τ i).r * (G.Dc : ℚ) ^ (2 * G.k) * (G.τ i).c1)
  sq2 : ∀ i, (G.τ i).sq = true →
    G.fQ i ∣ toQ (G.B 2) - C ((G.e2 : ℚ) * (G.Dc : ℚ) ^ G.k * (G.τ i).α) * G.ρ i
  sq3 : ∀ i, (G.τ i).sq = true →
    G.fQ i ∣ toQ (G.B 3) - C ((G.e2 : ℚ) * (G.Dc : ℚ) ^ (G.k - 1) * (G.τ i).β) * G.ρ i

end

end Cfg

end SurfaceCore
