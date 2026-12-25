import Mathlib

/-!
# Manuscript Thm 2.1 (Zhu, Cubic surfaces, th:cubic24), shared statement

`SurfaceCore.Thm21` asserts: for every r.e. predicate `W` (no completeness needed)
there is an explicit construction `D : SurfaceCore.Data` satisfying `D.Good W`.

The construction is the one of section 2 of the manuscript.
* The Markov type cubic `f(U,V,W) = U^2+V^2+W^2-K U V W-a U-b V-c W` over `Z[T]`.
* The seed `(alpha, beta, gamma + S)`; the three Vieta involutions.
* The affine forward map `(e,X,Y,Z) -> (U,V,W)` of (sub24):
  `U = alpha + cX X`, `V = beta + cY Y`, `W = w0 + we e + wx X + wy Y + wz Z`,
  with `cX, cY` integral and the `w` coefficients rational polynomials in `T`.
* `P = q (f(forward) - f(seed))`, clearing numerical denominators.

Variables of `P` : index 0 is the input `e`, indices 1,2,3 are `X,Y,Z`.
This is the order used in all three surface tasks.

`Good` bundles what the three surface tasks need:
* `deg3`, `encode`, `integral` : Thm 2.1 over `Z[T]` and over characteristic zero fields;
  `thm21Field_of` turns this into `Thm21Field`, verbatim the shape used by
  surface-polynomial-encoding (its `task_of_field` does the ring transfer).
* `P_eq` : the identity relating `P` and the cubic.
* `orbit` : every solution over `Z[T]` comes from a reduced Vieta word on the seed.
* `long_words` : for `W e`, exact reduced words of every length (density proof of Thm 2.1).
* `lift` : manuscript Lemma lift25 (exactness from one large integer specialization).
* `fibre` : every integer specialization has an integer point in the seed orbit
  (first half of the proof of Thm densefibres24).
* explicit facts on the data (positivity, growth24, degree gaps, congruences).
-/

namespace SurfaceCore

open Polynomial

/-- The Markov type cubic `U^2+V^2+W^2-K U V W-a U-b V-c W`. -/
def cub {R : Type*} [CommRing R] (K a b c : R) (p : Fin 3 → R) : R :=
  p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 - K * p 0 * p 1 * p 2 - a * p 0 - b * p 1 - c * p 2

/-- The Vieta involution changing coordinate `i`. -/
def vieta {R : Type*} [CommRing R] (K a b c : R) (i : Fin 3) (p : Fin 3 → R) : Fin 3 → R :=
  fun j => if j = i then
    (if i = 0 then K * p 1 * p 2 + a - p 0
     else if i = 1 then K * p 0 * p 2 + b - p 1
     else K * p 0 * p 1 + c - p 2)
  else p j

/-- Action of a word, the rightmost letter (last list entry) acting first. -/
def act {R : Type*} [CommRing R] (K a b c : R) (w : List (Fin 3)) (p : Fin 3 → R) : Fin 3 → R :=
  w.foldr (fun i q => vieta K a b c i q) p

/-- A word is reduced if no two consecutive letters agree. -/
def Reduced (w : List (Fin 3)) : Prop :=
  ∀ (i : ℕ) (h : i + 1 < w.length), w[i] ≠ w[i + 1]

/-- The equation `P(e,x,y,z) = 0` over `R[T]`, coefficients mapped from `Z[T]`
(verbatim the shape used in the task statements). -/
def Enc (P : MvPolynomial (Fin 4) (Polynomial ℤ)) (R : Type) [CommRing R] (e : ℕ)
    (x y z : Polynomial R) : Prop :=
  MvPolynomial.eval₂ (Polynomial.mapRingHom (Int.castRingHom R)) ![(e : Polynomial R), x, y, z] P = 0

/-- Field form of Thm 2.1, verbatim the `Thm21Field` of surface-polynomial-encoding. -/
def Thm21Field : Prop :=
  ∀ W : ℕ → Prop, REPred W → ∃ P : MvPolynomial (Fin 4) (Polynomial ℤ), P.totalDegree = 3 ∧
    (∀ e : ℕ, W e ↔ ∃ x y z : Polynomial ℤ, Enc P ℤ e x y z) ∧
    ∀ (K : Type) [Field K] [CharZero K] (e : ℕ) (x y z : Polynomial K), Enc P K e x y z →
      ∀ u ∈ ({x, y, z} : Set (Polynomial K)), ∃ h : Polynomial ℤ, Polynomial.map (Int.castRingHom K) h = u

/-- The specialization at `T = t` of an integral triple, as rationals. -/
def at3 (t : ℤ) (p : Fin 3 → Polynomial ℤ) : Fin 3 → ℚ := fun i => (((p i).eval t : ℤ) : ℚ)

/-- The explicit data of the construction. -/
structure Data where
  /-- product of the irreducibles at the test places; `S` is a power of it -/
  F : Polynomial ℤ
  S : Polynomial ℤ
  /-- centres; the seed is `(alpha, beta, gamma + S)` -/
  α : Polynomial ℤ
  β : Polynomial ℤ
  γ : Polynomial ℤ
  /-- coefficients of the cubic -/
  K : Polynomial ℤ
  a : Polynomial ℤ
  b : Polynomial ℤ
  c : Polynomial ℤ
  /-- forward affine map -/
  cX : Polynomial ℤ
  cY : Polynomial ℤ
  w0 : Polynomial ℚ
  we : Polynomial ℚ
  wx : Polynomial ℚ
  wy : Polynomial ℚ
  wz : Polynomial ℚ
  /-- scaling clearing numerical denominators -/
  q : ℚ
  /-- the final polynomial; variables e, X, Y, Z -/
  P : MvPolynomial (Fin 4) (Polynomial ℤ)

namespace Data

noncomputable section

variable (D : Data)

/-- `Z[T] -> Q[T]`. -/
abbrev toQ (f : Polynomial ℤ) : Polynomial ℚ := Polynomial.map (Int.castRingHom ℚ) f

/-- The seed `(alpha, beta, gamma + S)`. -/
def seed : Fin 3 → Polynomial ℤ := ![D.α, D.β, D.γ + D.S]

/-- The word `w` applied to the seed over `Z[T]`. -/
def orb (w : List (Fin 3)) : Fin 3 → Polynomial ℤ := act D.K D.a D.b D.c w D.seed

/-- The forward map as polynomials in `e, X, Y, Z` (indices 0,1,2,3) over `Q[T]`. -/
def fwdPoly : Fin 3 → MvPolynomial (Fin 4) (Polynomial ℚ) :=
  ![MvPolynomial.C (toQ D.α) + MvPolynomial.C (toQ D.cX) * MvPolynomial.X 1,
    MvPolynomial.C (toQ D.β) + MvPolynomial.C (toQ D.cY) * MvPolynomial.X 2,
    MvPolynomial.C D.w0 + MvPolynomial.C D.we * MvPolynomial.X 0
      + MvPolynomial.C D.wx * MvPolynomial.X 1 + MvPolynomial.C D.wy * MvPolynomial.X 2
      + MvPolynomial.C D.wz * MvPolynomial.X 3]

/-- The forward map on polynomial points over `Q[T]`. -/
def fwdQ (e : ℕ) (x y z : Polynomial ℚ) : Fin 3 → Polynomial ℚ :=
  ![toQ D.α + toQ D.cX * x,
    toQ D.β + toQ D.cY * y,
    D.w0 + D.we * (e : Polynomial ℚ) + D.wx * x + D.wy * y + D.wz * z]

/-- The forward map at the integer specialization `T = t`, on rational points. -/
def fwdAt (t : ℤ) (e : ℕ) (x y z : ℚ) : Fin 3 → ℚ :=
  ![((D.α.eval t : ℤ) : ℚ) + ((D.cX.eval t : ℤ) : ℚ) * x,
    ((D.β.eval t : ℤ) : ℚ) + ((D.cY.eval t : ℤ) : ℚ) * y,
    D.w0.eval (t : ℚ) + D.we.eval (t : ℚ) * (e : ℚ) + D.wx.eval (t : ℚ) * x
      + D.wy.eval (t : ℚ) * y + D.wz.eval (t : ℚ) * z]

/-- The value of the cubic at the seed. -/
def κ : Polynomial ℤ := cub D.K D.a D.b D.c D.seed

/-- Sum of the degrees of the seed coordinates (the `s` of (choice24)). -/
def sdeg : ℕ := D.α.natDegree + D.β.natDegree + (D.γ + D.S).natDegree

/-- All properties used downstream. -/
structure Good (W : ℕ → Prop) : Prop where
  /-- total degree three in `e, X, Y, Z` -/
  deg3 : D.P.totalDegree = 3
  /-- Thm 2.1 over `Z[T]` -/
  encode : ∀ e : ℕ, W e ↔ ∃ x y z : Polynomial ℤ, Enc D.P ℤ e x y z
  /-- Thm 2.1, integrality over characteristic zero fields -/
  integral : ∀ (K : Type) [Field K] [CharZero K] (e : ℕ) (x y z : Polynomial K), Enc D.P K e x y z →
    ∀ u ∈ ({x, y, z} : Set (Polynomial K)), ∃ h : Polynomial ℤ, Polynomial.map (Int.castRingHom K) h = u
  /-- `P` is `q` times `f(forward) - f(seed)` -/
  q_ne : D.q ≠ 0
  P_eq : MvPolynomial.map (Polynomial.mapRingHom (Int.castRingHom ℚ)) D.P =
    MvPolynomial.C (Polynomial.C D.q) *
      (cub (MvPolynomial.C (toQ D.K)) (MvPolynomial.C (toQ D.a)) (MvPolynomial.C (toQ D.b))
          (MvPolynomial.C (toQ D.c)) D.fwdPoly - MvPolynomial.C (toQ D.κ))
  /-- polynomial solutions over `Z[T]` come from reduced words on the seed (descent24) -/
  orbit : ∀ (e : ℕ) (x y z : Polynomial ℤ), Enc D.P ℤ e x y z →
    ∃ w : List (Fin 3), Reduced w ∧
      D.fwdQ e (toQ x) (toQ y) (toQ z) = fun i => toQ (D.orb w i)
  /-- for `W e`, exact reduced words of every length -/
  long_words : ∀ e : ℕ, W e → ∀ N : ℕ, ∃ w : List (Fin 3), Reduced w ∧ N ≤ w.length ∧
    ∃ x y z : Polynomial ℤ, D.fwdQ e (toQ x) (toQ y) (toQ z) = fun i => toQ (D.orb w i)
  /-- manuscript Lemma lift25 -/
  lift : ∃ C r : ℕ, ∀ (e : ℕ) (w : List (Fin 3)) (t : ℤ),
    (C : ℤ) * (1 + (e : ℤ) + (w.length : ℤ)) ^ r < t →
    (∃ x y z : ℤ, D.fwdAt t e x y z = at3 t (D.orb w)) →
    ∃ x y z : Polynomial ℤ, D.fwdQ e (toQ x) (toQ y) (toQ z) = fun i => toQ (D.orb w i)
  /-- every integer specialization has an integer point in the seed orbit -/
  fibre : ∀ (e : ℕ) (t : ℤ), ∃ w : List (Fin 3), ∃ x y z : ℤ,
    D.fwdAt t e x y z = at3 t (D.orb w)
  /-- the affine map is invertible at every integer specialization -/
  cX_ne : ∀ t : ℤ, D.cX.eval t ≠ 0
  cY_ne : ∀ t : ℤ, D.cY.eval t ≠ 0
  wz_ne : ∀ t : ℤ, D.wz.eval (t : ℚ) ≠ 0
  /-- positivity of the centres and (growth24), at every integer -/
  α_pos : ∀ t : ℤ, 0 < D.α.eval t
  β_pos : ∀ t : ℤ, 0 < D.β.eval t
  γ_pos : ∀ t : ℤ, 0 < D.γ.eval t
  S_pos : ∀ t : ℤ, 0 < D.S.eval t
  growth : ∀ t : ℤ, 6 + |D.a.eval t| + |D.b.eval t| + |D.c.eval t|
    + 2 * (D.α.eval t + D.β.eval t + D.γ.eval t + D.S.eval t) < D.K.eval t
  /-- monic data and degree gaps (choice24) -/
  K_monic : D.K.Monic
  α_monic : D.α.Monic
  β_monic : D.β.Monic
  γS_monic : (D.γ + D.S).Monic
  S_monic : D.S.Monic
  F_monic : D.F.Monic
  F_deg : 0 < D.F.natDegree
  F_root : ∀ t : ℤ, D.F.eval t ≠ 0
  gap_a : 2 * D.sdeg < D.a.natDegree
  gap_b : D.sdeg + D.a.natDegree < D.b.natDegree
  gap_c : D.sdeg + D.b.natDegree < D.c.natDegree
  gap_K : D.sdeg + D.c.natDegree < D.K.natDegree
  /-- the centres have degree below `S` -/
  α_lt : D.α.natDegree < D.S.natDegree
  β_lt : D.β.natDegree < D.S.natDegree
  γ_lt : D.γ.natDegree < D.S.natDegree
  /-- the integral affine coefficients have degree below `K` (used for growth25) -/
  cX_lt : D.cX.natDegree < D.K.natDegree
  cY_lt : D.cY.natDegree < D.K.natDegree
  /-- signs and degree of the affine coefficients (requested by digit-length, growth25) -/
  cX_lc : 0 < D.cX.leadingCoeff
  cY_lc : 0 < D.cY.leadingCoeff
  wz_lc : 0 < D.wz.leadingCoeff
  wz_lt : D.wz.natDegree < D.K.natDegree
  /-- congruences of (choice24), modulo `S^2` -/
  cong_K : D.S ^ 2 ∣ D.K - 1
  cong_a : D.S ^ 2 ∣ D.a - (2 * D.α - D.β * D.γ)
  cong_b : D.S ^ 2 ∣ D.b - (2 * D.β - D.α * D.γ)
  cong_c : D.S ^ 2 ∣ D.c - (2 * D.γ - D.α * D.β)
  /-- the forward map is congruent to the seed modulo `S`, up to a fixed positive integer -/
  cong_fwd : D.S ∣ D.cX ∧ D.S ∣ D.cY ∧ ∃ M : ℕ, 0 < M ∧
    (∃ h : Polynomial ℤ, (M : Polynomial ℚ) * (D.w0 - toQ (D.γ + D.S)) = toQ (D.S * h)) ∧
    (∃ h : Polynomial ℤ, (M : Polynomial ℚ) * D.we = toQ (D.S * h)) ∧
    (∃ h : Polynomial ℤ, (M : Polynomial ℚ) * D.wx = toQ (D.S * h)) ∧
    (∃ h : Polynomial ℤ, (M : Polynomial ℚ) * D.wy = toQ (D.S * h)) ∧
    (∃ h : Polynomial ℤ, (M : Polynomial ℚ) * D.wz = toQ (D.S * h))

end

end Data

/-- Manuscript Thm 2.1 with the construction data exposed, for every r.e. `W`. -/
def Thm21 : Prop := ∀ W : ℕ → Prop, REPred W → ∃ D : Data, D.Good W

/-- The exposed form gives the field form used by surface-polynomial-encoding. -/
theorem thm21Field_of (h : Thm21) : Thm21Field := by
  intro W hW
  obtain ⟨D, hD⟩ := h W hW
  exact ⟨D.P, hD.deg3, hD.encode, hD.integral⟩

end SurfaceCore
