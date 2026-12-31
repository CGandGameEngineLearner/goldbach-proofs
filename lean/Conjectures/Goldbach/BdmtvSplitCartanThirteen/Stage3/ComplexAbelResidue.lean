import Mathlib
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.DeRhamBasis
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage2.KhuriMakdisi
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage3.ComplexCharts

-- SPDX-License-Identifier: Apache-2.0

/-!
# Stage 3 (Algebraic-Analytic Global Residue Theorem & Abel Differentiation on `Q_f(ℂ)`)

Proves the Global Residue Theorem for `(H / F) · ω_i` (`H, F` homogeneous cubics, `i ∈ Fin 3`)
and the resulting Abel differentiation identity `∑_j ω_i(Z_j'(u₀)) = 0` on `Q_f(ℂ)`, using ONLY:
1. Explicit `3 × 3` multiplication matrix `mulMatCubic` in `R[X]/(X³ + a₂ X² + a₁ X + a₀)`
   and its exact `ring`-verified determinant identity `det = F(r₀) F(r₁) F(r₂)` + Lagrange
   interpolation identity (avoiding any branch-point Puiseux expansions!).
2. Large-`‖y‖` asymptotic `O(‖y‖⁻²)` decay on all 3 unramified branches at `y = ∞`
   (`P₀ = [1:0:0], P₁ = [0:1:0], P₂ = [1:1:0]`), showing `resRatFuncInf (p_i / D) = 0`.
3. `ComplexResidue.ratFunc_residue_sum_eq_zero` on `ℙ¹_ℂ`.
-/

open Polynomial Set Filter Topology
open scoped Classical

namespace BdmtvSplitCartan13.Stage3

/-! ## 1. Homogeneous Cubics and Holomorphic 1-Form Numerators -/

/-- Monomial basis of homogeneous cubics in `(x, y, z)` (`Fin 10`):
`(Z³, Y Z², Y² Z, Y³, X Z², X Y Z, X Y², X² Z, X² Y, X³)`. -/
def evalV3 (c : Fin 10 → ℂ) (x y z : ℂ) : ℂ :=
  c 0 * z ^ 3 + c 1 * y * z ^ 2 + c 2 * y ^ 2 * z + c 3 * y ^ 3 +
  c 4 * x * z ^ 2 + c 5 * x * y * z + c 6 * x * y ^ 2 +
  c 7 * x ^ 2 * z + c 8 * x ^ 2 * y + c 9 * x ^ 3

/-- Partial derivative `∂/∂x (evalV3 c)`. -/
def evalV3Dx (c : Fin 10 → ℂ) (x y z : ℂ) : ℂ :=
  c 4 * z ^ 2 + c 5 * y * z + c 6 * y ^ 2 +
  2 * c 7 * x * z + 2 * c 8 * x * y + 3 * c 9 * x ^ 2

/-- Partial derivative `∂/∂y (evalV3 c)`. -/
def evalV3Dy (c : Fin 10 → ℂ) (x y z : ℂ) : ℂ :=
  c 1 * z ^ 2 + 2 * c 2 * y * z + 3 * c 3 * y ^ 2 +
  c 5 * x * z + 2 * c 6 * x * y + c 8 * x ^ 2

/-- Partial derivative `∂/∂z (evalV3 c)`. -/
def evalV3Dz (c : Fin 10 → ℂ) (x y z : ℂ) : ℂ :=
  3 * c 0 * z ^ 2 + 2 * c 1 * y * z + c 2 * y ^ 2 +
  2 * c 4 * x * z + c 5 * x * y + c 7 * x ^ 2

lemma evalV3_homog (c : Fin 10 → ℂ) (t x y z : ℂ) :
    evalV3 c (t * x) (t * y) (t * z) = t ^ 3 * evalV3 c x y z := by
  unfold evalV3; ring

/-- Numerator of the `i`-th canonical holomorphic 1-form `ω_i = M_i(x,y,z) · ω_unit`. -/
def omegaNum (i : Fin 3) (x y z : ℂ) : ℂ :=
  match i with
  | 0 => x
  | 1 => y
  | 2 => z

/-- `evalV3 c` viewed as a polynomial in `X` over `ℂ[Y]` at `Z = 1`. -/
noncomputable def evalV3PolyY (c : Fin 10 → ℂ) : (ℂ[X])[X] :=
  Polynomial.C (Polynomial.C (c 0) + Polynomial.C (c 1) * Polynomial.X +
      Polynomial.C (c 2) * Polynomial.X ^ 2 + Polynomial.C (c 3) * Polynomial.X ^ 3) +
  Polynomial.C (Polynomial.C (c 4) + Polynomial.C (c 5) * Polynomial.X +
      Polynomial.C (c 6) * Polynomial.X ^ 2) * Polynomial.X +
  Polynomial.C (Polynomial.C (c 7) + Polynomial.C (c 8) * Polynomial.X) * Polynomial.X ^ 2 +
  Polynomial.C (Polynomial.C (c 9)) * Polynomial.X ^ 3

lemma evalV3PolyY_eval (c : Fin 10 → ℂ) (x y : ℂ) :
    ((evalV3PolyY c).map (Polynomial.evalRingHom y)).eval x = evalV3 c x y 1 := by
  simp only [evalV3PolyY, evalV3, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.coe_evalRingHom]
  ring

/-- `omegaNum i` viewed as a polynomial in `X` over `ℂ[Y]` at `Z = 1`. -/
noncomputable def omegaNumPolyY (i : Fin 3) : (ℂ[X])[X] :=
  match i with
  | 0 => Polynomial.X
  | 1 => Polynomial.C Polynomial.X
  | 2 => 1

lemma omegaNumPolyY_eval (i : Fin 3) (x y : ℂ) :
    ((omegaNumPolyY i).map (Polynomial.evalRingHom y)).eval x = omegaNum i x y 1 := by
  fin_cases i <;> simp [omegaNumPolyY, omegaNum]

/-! ## 2. Explicit `3 × 3` Multiplication Matrix & Lagrange Trace Identities -/

/-- Multiplication matrix by `f₀ + f₁ X + f₂ X²` in the basis `(1, X, X²)` of
`R[X] / (X³ + a₂ X² + a₁ X + a₀)`. -/
def mulMatCubic {R : Type*} [CommRing R] (a₂ a₁ a₀ f₀ f₁ f₂ : R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 0 => f₀
    | 1, 0 => f₁
    | 2, 0 => f₂
    | 0, 1 => -a₀ * f₂
    | 1, 1 => f₀ - a₁ * f₂
    | 2, 1 => f₁ - a₂ * f₂
    | 0, 2 => -a₀ * f₁ + a₀ * a₂ * f₂
    | 1, 2 => -a₁ * f₁ + (a₁ * a₂ - a₀) * f₂
    | 2, 2 => f₀ - a₂ * f₁ + (a₂ ^ 2 - a₁) * f₂

lemma mulMatCubic_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (a₂ a₁ a₀ f₀ f₁ f₂ : R) :
    (mulMatCubic a₂ a₁ a₀ f₀ f₁ f₂).map φ =
      mulMatCubic (φ a₂) (φ a₁) (φ a₀) (φ f₀) (φ f₁) (φ f₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mulMatCubic]

/-- Exact polynomial identity: when `X³ + a₂ X² + a₁ X + a₀ = (X - r₀)(X - r₁)(X - r₂)`,
the determinant of `mulMatCubic` equals `f(r₀) * f(r₁) * f(r₂)` for ALL `r₀, r₁, r₂`
(including repeated roots!). -/
lemma mulMatCubic_det_roots {R : Type*} [CommRing R] (r₀ r₁ r₂ f₀ f₁ f₂ : R) :
    (mulMatCubic (-(r₀ + r₁ + r₂)) (r₀ * r₁ + r₀ * r₂ + r₁ * r₂) (-(r₀ * r₁ * r₂)) f₀ f₁ f₂).det =
      (f₀ + f₁ * r₀ + f₂ * r₀ ^ 2) * (f₀ + f₁ * r₁ + f₂ * r₁ ^ 2) *
      (f₀ + f₁ * r₂ + f₂ * r₂ ^ 2) := by
  rw [Matrix.det_fin_three]
  simp only [mulMatCubic, Matrix.of_apply]
  ring

/-- Column-vector action of `mulMatCubic` agrees with polynomial multiplication modulo
`X³ + a₂ X² + a₁ X + a₀`: evaluating at any root `r` of the cubic gives `f(r) * g(r)`. -/
lemma mulMatCubic_mulVec_eval {R : Type*} [CommRing R]
    (a₂ a₁ a₀ f₀ f₁ f₂ g₀ g₁ g₂ r : R)
    (hr : r ^ 3 + a₂ * r ^ 2 + a₁ * r + a₀ = 0) :
    let v := (mulMatCubic a₂ a₁ a₀ f₀ f₁ f₂).mulVec ![g₀, g₁, g₂]
    v 0 + v 1 * r + v 2 * r ^ 2 = (f₀ + f₁ * r + f₂ * r ^ 2) * (g₀ + g₁ * r + g₂ * r ^ 2) := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, mulMatCubic, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination -(f₂ * g₁ + f₁ * g₂ + (f₂ * r - a₂ * f₂) * g₂) * hr

/-- Adjugate column 0 of `mulMatCubic` satisfies `f(r) * A(r) = det` at every root `r`! -/
lemma mulMatCubic_adj_eval {R : Type*} [CommRing R]
    (a₂ a₁ a₀ f₀ f₁ f₂ r : R)
    (hr : r ^ 3 + a₂ * r ^ 2 + a₁ * r + a₀ = 0) :
    let M := mulMatCubic a₂ a₁ a₀ f₀ f₁ f₂
    let u := M.adjugate.mulVec ![1, 0, 0]
    (f₀ + f₁ * r + f₂ * r ^ 2) * (u 0 + u 1 * r + u 2 * r ^ 2) = M.det := by
  intro M u
  have hmul : M.mulVec u = M.det • ![1, 0, 0] := by
    dsimp only [u]
    rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hev := mulMatCubic_mulVec_eval a₂ a₁ a₀ f₀ f₁ f₂ (u 0) (u 1) (u 2) r hr
  have hu_eq : ![u 0, u 1, u 2] = u := by ext i; fin_cases i <;> rfl
  rw [hu_eq] at hev
  change (M.mulVec u) 0 + (M.mulVec u) 1 * r + (M.mulVec u) 2 * r ^ 2 = _ at hev
  rw [hmul] at hev
  simpa using hev.symm

/-- **Lagrange Interpolation Identity** for a quadratic `q(x) = q₀ + q₁ x + q₂ x²` on 3 distinct
points `r₀, r₁, r₂` in any field: the sum of `q(r_k) / ∏_{j ≠ k} (r_k - r_j)` equals `q₂`! -/
lemma lagrange_cubic_top_coeff {K : Type*} [Field K] {r₀ r₁ r₂ : K}
    (h01 : r₀ ≠ r₁) (h02 : r₀ ≠ r₂) (h12 : r₁ ≠ r₂) (q₀ q₁ q₂ : K) :
    (q₀ + q₁ * r₀ + q₂ * r₀ ^ 2) / ((r₀ - r₁) * (r₀ - r₂)) +
    (q₀ + q₁ * r₁ + q₂ * r₁ ^ 2) / ((r₁ - r₀) * (r₁ - r₂)) +
    (q₀ + q₁ * r₂ + q₂ * r₂ ^ 2) / ((r₂ - r₀) * (r₂ - r₁)) = q₂ := by
  have d01 : r₀ - r₁ ≠ 0 := sub_ne_zero.mpr h01
  have d02 : r₀ - r₂ ≠ 0 := sub_ne_zero.mpr h02
  have d12 : r₁ - r₂ ≠ 0 := sub_ne_zero.mpr h12
  have d10 : r₁ - r₀ ≠ 0 := sub_ne_zero.mpr h01.symm
  have d20 : r₂ - r₀ ≠ 0 := sub_ne_zero.mpr h02.symm
  have d21 : r₂ - r₁ ≠ 0 := sub_ne_zero.mpr h12.symm
  field_simp [d01, d02, d12, d10, d20, d21]
  ring

/-! ## 3. Rational Function Residues at Simple Poles and at `∞` -/

/-- If `q.eval a = 0` and `q.derivative.eval a ≠ 0`, then `resRatFunc a (p / q) = p.eval a / q.derivative.eval a`. -/
lemma resRatFunc_simple_pole (p q : ℂ[X]) (a : ℂ)
    (hq0 : q.eval a = 0) (hq' : q.derivative.eval a ≠ 0) :
    resRatFunc a (algebraMap ℂ[X] (RatFunc ℂ) p / algebraMap ℂ[X] (RatFunc ℂ) q) =
      p.eval a / q.derivative.eval a := by
  obtain ⟨q₁, hq_fac⟩ := Polynomial.dvd_iff_isRoot.mpr hq0
  have hq₁_eval : q₁.eval a = q.derivative.eval a := by
    have hd := congrArg (fun P => P.derivative.eval a) hq_fac
    simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero, one_mul, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero] at hd
    exact hd.symm
  have hq₁_ne : q₁.eval a ≠ 0 := hq₁_eval.symm ▸ hq'
  obtain ⟨p₁, hp_fac⟩ := Polynomial.dvd_iff_isRoot.mpr (show (p - Polynomial.C (p.eval a)).eval a = 0 by simp)
  have hp_eq : p = Polynomial.C (p.eval a) + (Polynomial.X - Polynomial.C a) * p₁ := by
    linear_combination hp_fac
  have hq₁_nz : algebraMap ℂ[X] (RatFunc ℂ) q₁ ≠ 0 := fun h0 =>
    hq₁_ne (by
      have : q₁ = 0 := (IsFractionRing.injective ℂ[X] (RatFunc ℂ)) (h0.trans (map_zero _).symm)
      simp [this])
  have hXa_nz : algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.X - Polynomial.C a) ≠ 0 := fun h0 => by
    have h1 : (Polynomial.X - Polynomial.C a : ℂ[X]) = 0 :=
      (IsFractionRing.injective ℂ[X] (RatFunc ℂ)) (h0.trans (map_zero _).symm)
    have h2 := congrArg (Polynomial.eval (a + 1)) h1
    simp at h2
  obtain ⟨q₂, hq₂⟩ := Polynomial.dvd_iff_isRoot.mpr (show (q₁ - Polynomial.C (q₁.eval a)).eval a = 0 by simp)
  have hq₁_split : q₁ = Polynomial.C (q₁.eval a) + (Polynomial.X - Polynomial.C a) * q₂ := by
    linear_combination hq₂
  set c : ℂ := p.eval a / q₁.eval a
  have hdecomp : algebraMap ℂ[X] (RatFunc ℂ) p / algebraMap ℂ[X] (RatFunc ℂ) q =
      RatFunc.C c * (algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.X - Polynomial.C a))⁻¹ +
      algebraMap ℂ[X] (RatFunc ℂ) (p₁ - Polynomial.C c * q₂) / algebraMap ℂ[X] (RatFunc ℂ) q₁ := by
    rw [hq_fac, map_mul]
    have hnum_id : p = Polynomial.C c * q₁ + (Polynomial.X - Polynomial.C a) * (p₁ - Polynomial.C c * q₂) := by
      rw [hp_eq, hq₁_split]
      have hc : c * q₁.eval a = p.eval a := div_mul_cancel₀ _ hq₁_ne
      have hC : Polynomial.C c * Polynomial.C (q₁.eval a) = Polynomial.C (p.eval a) := by
        rw [← map_mul, hc]
      linear_combination -hC
    rw [hnum_id, map_add, map_mul, map_mul, RatFunc.algebraMap_C]
    field_simp [hq₁_nz, hXa_nz]
  rw [hdecomp, resRatFunc_add, resRatFunc_smul]
  have h1 : resRatFunc a (algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.X - Polynomial.C a))⁻¹ = 1 := by
    have h := resRatFunc_pole_same a 1
    simpa [pow_one] using h
  have h2 : resRatFunc a (algebraMap ℂ[X] (RatFunc ℂ) (p₁ - Polynomial.C c * q₂) /
      algebraMap ℂ[X] (RatFunc ℂ) q₁) = 0 :=
    resRatFunc_eq_zero_of_eval_ne_zero a _ q₁ hq₁_ne
  rw [h1, h2, mul_one, add_zero]
  dsimp only [c]
  rw [hq₁_eval]

/-- If `p = 0` or `p.natDegree + 2 ≤ q.natDegree` (with `q ≠ 0`), then `resRatFuncInf (p / q) = 0`. -/
lemma resRatFuncInf_eq_zero_of_deg_le (p q : ℂ[X]) (hq : q ≠ 0)
    (hdeg : p = 0 ∨ p.natDegree + 2 ≤ q.natDegree) :
    resRatFuncInf (algebraMap ℂ[X] (RatFunc ℂ) p / algebraMap ℂ[X] (RatFunc ℂ) q) = 0 := by
  rcases hdeg with rfl | hle
  · simp [resRatFuncInf]
  · by_cases hp : p = 0
    · simp [hp, resRatFuncInf]
    · simp only [resRatFuncInf, map_div₀, laurentAtInf_algebraMap]
      have hord_ne0 : ∀ {s : LaurentSeries ℂ}, s ≠ 0 → s.coeff s.order ≠ 0 := by
        intro s hs
        simp only [HahnSeries.order, dite_eq_right (fun h => absurd h hs)]
        exact s.isPWO_support.isWF.min_mem (HahnSeries.support_nonempty_iff.mpr hs)
      have hord_poly : ∀ (r : ℂ[X]), r ≠ 0 →
          (polyToLaurentInf r).order = -(r.natDegree : ℤ) := by
        intro r hr
        have hne_s : polyToLaurentInf r ≠ 0 := fun h0 =>
          hr (polyToLaurentInf_injective (h0.trans (map_zero _).symm))
        have hlead : (polyToLaurentInf r).coeff (-(r.natDegree : ℤ)) ≠ 0 := by
          rw [polyToLaurentInf_coeff]
          have : (-(r.natDegree : ℤ) ≤ 0) := by omega
          simp [this, r.leadingCoeff_ne_zero.mpr hr]
        have hlt : ∀ m : ℤ, m < -(r.natDegree : ℤ) → (polyToLaurentInf r).coeff m = 0 := by
          intro m hm
          rw [polyToLaurentInf_coeff]
          have hm0 : m ≤ 0 := by omega
          simp only [hm0, ↓reduceIte]
          apply Polynomial.coeff_eq_zero_of_natDegree_lt
          omega
        apply le_antisymm
        · exact HahnSeries.order_le_of_coeff_ne_zero hlead
        · by_contra hbad
          push Not at hbad
          exact hord_ne0 hne_s (hlt _ hbad)
      have hp_s : polyToLaurentInf p ≠ 0 := fun h0 =>
        hp (polyToLaurentInf_injective (h0.trans (map_zero _).symm))
      have hq_s : polyToLaurentInf q ≠ 0 := fun h0 =>
        hq (polyToLaurentInf_injective (h0.trans (map_zero _).symm))
      have hq_inv_ord : (polyToLaurentInf q)⁻¹.order = -(polyToLaurentInf q).order := by
        have hmul := HahnSeries.order_mul hq_s (inv_ne_zero hq_s)
        rw [mul_inv_cancel₀ hq_s, HahnSeries.order_one] at hmul
        omega
      have hdiv_ord : (polyToLaurentInf p / polyToLaurentInf q).order =
          (q.natDegree : ℤ) - (p.natDegree : ℤ) := by
        rw [div_eq_mul_inv, HahnSeries.order_mul hp_s (inv_ne_zero hq_s),
          hq_inv_ord, hord_poly p hp, hord_poly q hq]
        ring
      have hc1 : (polyToLaurentInf p / polyToLaurentInf q).coeff 1 = 0 := by
        apply HahnSeries.coeff_eq_zero_of_lt_order
        rw [hdiv_ord]
        omega
      rw [hc1, neg_zero]

/-- If `‖p.eval y / q.eval y‖ ≤ C / ‖y‖²` for all sufficiently large `y : ℂ`, then
`p = 0 ∨ p.natDegree + 2 ≤ q.natDegree`. -/
lemma natDegree_add_two_le_of_div_bound (p q : ℂ[X]) (hq : q ≠ 0)
    {C R : ℝ} (hbd : ∀ y : ℂ, R ≤ ‖y‖ → q.eval y ≠ 0 → ‖p.eval y / q.eval y‖ ≤ C / ‖y‖ ^ 2) :
    p = 0 ∨ p.natDegree + 2 ≤ q.natDegree := by
  by_cases hp : p = 0
  · exact Or.inl hp
  · right
    by_contra hlt
    push Not at hlt
    have hpoly_asymp : ∀ (r : ℂ[X]), r ≠ 0 →
        ∃ Rr : ℝ, 1 ≤ Rr ∧ ∀ y : ℂ, Rr ≤ ‖y‖ →
          (‖r.leadingCoeff‖ / 2) * ‖y‖ ^ r.natDegree ≤ ‖r.eval y‖ ∧
          ‖r.eval y‖ ≤ (2 * ‖r.leadingCoeff‖) * ‖y‖ ^ r.natDegree := by
      intro r hr
      set lc := ‖r.leadingCoeff‖
      have hlc : 0 < lc := norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hr)
      set Ssum : ℝ := ∑ i ∈ Finset.range r.natDegree, ‖r.coeff i‖
      have hS0 : 0 ≤ Ssum := Finset.sum_nonneg fun _ _ => norm_nonneg _
      refine ⟨max 1 (2 * Ssum / lc + 1), le_max_left _ _, fun y hy => ?_⟩
      have hy1 : 1 ≤ ‖y‖ := le_trans (le_max_left _ _) hy
      have hy_big : 2 * Ssum / lc < ‖y‖ := lt_of_lt_of_le (by linarith) (le_trans (le_max_right _ _) hy)
      have hsplit : r.eval y = r.leadingCoeff * y ^ r.natDegree +
          ∑ i ∈ Finset.range r.natDegree, r.coeff i * y ^ i := by
        rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, add_comm]
        rfl
      have htail : ‖∑ i ∈ Finset.range r.natDegree, r.coeff i * y ^ i‖ ≤ (lc / 2) * ‖y‖ ^ r.natDegree := by
        cases hdeg : r.natDegree with
        | zero =>
          simp only [Finset.range_zero, Finset.sum_empty, norm_zero, pow_zero, mul_one]
          linarith
        | succ d =>
          have h1 : ‖∑ i ∈ Finset.range (d + 1), r.coeff i * y ^ i‖ ≤
              ∑ i ∈ Finset.range (d + 1), ‖r.coeff i‖ * ‖y‖ ^ i := by
            calc _ ≤ ∑ i ∈ Finset.range (d + 1), ‖r.coeff i * y ^ i‖ := norm_sum_le _ _
              _ = _ := by congr 1; ext i; rw [norm_mul, norm_pow]
          have h2 : ∑ i ∈ Finset.range (d + 1), ‖r.coeff i‖ * ‖y‖ ^ i ≤
              (∑ i ∈ Finset.range (d + 1), ‖r.coeff i‖) * ‖y‖ ^ d := by
            rw [Finset.sum_mul]
            refine Finset.sum_le_sum fun i hi => ?_
            have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hy1 hi_le) (norm_nonneg _)
          have h3 : Ssum * ‖y‖ ^ d ≤ (lc / 2) * ‖y‖ ^ (d + 1) := by
            rw [pow_succ]
            have hS_lt : Ssum ≤ (lc / 2) * ‖y‖ := by
              have h := (div_lt_iff₀ hlc).mp hy_big
              linarith
            have hpd : 0 ≤ ‖y‖ ^ d := by positivity
            nlinarith
          have hS_eq : ∑ i ∈ Finset.range (d + 1), ‖r.coeff i‖ = Ssum := by
            dsimp only [Ssum]; rw [hdeg]
          rw [hS_eq] at h2
          exact le_trans h1 (le_trans h2 h3)
      have hlead_norm : ‖r.leadingCoeff * y ^ r.natDegree‖ = lc * ‖y‖ ^ r.natDegree := by
        rw [norm_mul, norm_pow]
      constructor
      · have hrev := norm_sub_norm_le (r.leadingCoeff * y ^ r.natDegree)
          (-(∑ i ∈ Finset.range r.natDegree, r.coeff i * y ^ i))
        rw [sub_neg_eq_add, ← hsplit, norm_neg, hlead_norm] at hrev
        linarith
      · rw [hsplit]
        calc _ ≤ ‖r.leadingCoeff * y ^ r.natDegree‖ +
              ‖∑ i ∈ Finset.range r.natDegree, r.coeff i * y ^ i‖ := norm_add_le _ _
          _ ≤ lc * ‖y‖ ^ r.natDegree + (lc / 2) * ‖y‖ ^ r.natDegree := by rw [hlead_norm]; linarith
          _ ≤ (2 * lc) * ‖y‖ ^ r.natDegree := by nlinarith [pow_nonneg (norm_nonneg y) r.natDegree]
    obtain ⟨Rp, _, hRp⟩ := hpoly_asymp p hp
    obtain ⟨Rq, _, hRq⟩ := hpoly_asymp q hq
    set lcp := ‖p.leadingCoeff‖
    set lcq := ‖q.leadingCoeff‖
    have hlcp : 0 < lcp := norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hp)
    have hlcq : 0 < lcq := norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hq)
    set M : ℝ := max (max (max R 1) (max Rp Rq)) (4 * (max C 0 + 1) * lcq / lcp + 1)
    have hM1 : 1 ≤ M := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
    have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
    set y : ℂ := (M : ℂ)
    have hy_norm : ‖y‖ = M := by
      simp [y, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hMpos]
    have hq_bounds := hRq y (by rw [hy_norm]; exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))
    have hp_bounds := hRp y (by rw [hy_norm]; exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))
    have hqy_ne : q.eval y ≠ 0 := by
      intro h0
      rw [h0, norm_zero, hy_norm] at hq_bounds
      have hpos : 0 < (lcq / 2) * M ^ q.natDegree := by positivity
      linarith
    have hbd_y := hbd y (by rw [hy_norm]; exact le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hqy_ne
    rw [norm_div, hy_norm] at hbd_y
    rw [hy_norm] at hp_bounds hq_bounds
    have hqn_pos : 0 < ‖q.eval y‖ := norm_pos_iff.mpr hqy_ne
    have hC_le : C / M ^ 2 ≤ (max C 0 + 1) / M ^ 2 :=
      div_le_div_of_nonneg_right (by linarith [le_max_left C 0]) (by positivity)
    have hpos_C : 0 ≤ (max C 0 + 1) / M ^ 2 := by positivity
    have hstep : (lcp / 2) * M ^ (p.natDegree + 2) ≤ (max C 0 + 1) * (2 * lcq) * M ^ q.natDegree := by
      have hmul := (div_le_iff₀ hqn_pos).mp hbd_y
      have hA : (lcp / 2) * M ^ p.natDegree ≤ ((max C 0 + 1) / M ^ 2) * ((2 * lcq) * M ^ q.natDegree) := by
        calc (lcp / 2) * M ^ p.natDegree ≤ ‖p.eval y‖ := hp_bounds.1
          _ ≤ (C / M ^ 2) * ‖q.eval y‖ := hmul
          _ ≤ ((max C 0 + 1) / M ^ 2) * ‖q.eval y‖ := mul_le_mul_of_nonneg_right hC_le hqn_pos.le
          _ ≤ ((max C 0 + 1) / M ^ 2) * ((2 * lcq) * M ^ q.natDegree) :=
            mul_le_mul_of_nonneg_left hq_bounds.2 hpos_C
      have hM2 : 0 < M ^ 2 := by positivity
      have hmul2 := mul_le_mul_of_nonneg_right hA hM2.le
      have hrewL : (lcp / 2) * M ^ p.natDegree * M ^ 2 = (lcp / 2) * M ^ (p.natDegree + 2) := by
        rw [pow_add]; ring
      have hrewR : ((max C 0 + 1) / M ^ 2) * ((2 * lcq) * M ^ q.natDegree) * M ^ 2 =
          (max C 0 + 1) * (2 * lcq) * M ^ q.natDegree := by
        field_simp [hM2.ne']
      linarith
    have hpow_ge : M ^ (q.natDegree + 1) ≤ M ^ (p.natDegree + 2) :=
      pow_le_pow_right₀ hM1 (by omega)
    have hstep2 : (lcp / 2) * M ^ (q.natDegree + 1) ≤ (max C 0 + 1) * (2 * lcq) * M ^ q.natDegree :=
      le_trans (mul_le_mul_of_nonneg_left hpow_ge (by positivity)) hstep
    rw [pow_succ] at hstep2
    have hMq : 0 < M ^ q.natDegree := by positivity
    have hstep3 : (lcp / 2) * M ≤ (max C 0 + 1) * (2 * lcq) := by
      have : ((lcp / 2) * M) * M ^ q.natDegree ≤ ((max C 0 + 1) * (2 * lcq)) * M ^ q.natDegree := by
        linarith
      exact le_of_mul_le_mul_right this hMq
    have hMbig : 4 * (max C 0 + 1) * lcq / lcp < M :=
      lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hMbig2 : 4 * (max C 0 + 1) * lcq < M * lcp := (div_lt_iff₀ hlcp).mp hMbig
    linarith

/-! ## 4. Large-`‖y‖` Asymptotics of the 3 Branches of `Q_f(x, y, 1) = 0` -/

set_option maxHeartbeats 400000 in
/-- Every root `x` of `qfPoly x y 1 = 0` for `‖y‖ ≥ 100` lies within `30 / ‖y‖` of one of the
three exact asymptotic centers `0` (`P₁`), `y + 1` (`P₂`), or `y² - y + 2` (`P₀`). -/
lemma large_y_branch_classification {y x : ℂ} (hy : 100 ≤ ‖y‖) (hQ : qfPoly x y 1 = 0) :
    ‖x‖ ≤ 30 / ‖y‖ ∨ ‖x - (y + 1)‖ ≤ 30 / ‖y‖ ∨ ‖x - (y ^ 2 - y + 2)‖ ≤ 30 / ‖y‖ := by
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hd0, hd1, hd2⟩
  have hy_pos : 0 < ‖y‖ := by linarith
  have hid : x * (x - (y + 1)) * (x - (y ^ 2 - y + 2)) =
      -((y - 1) * x + (y ^ 2 - 3 * y + 1)) := by
    unfold qfPoly at hQ
    linear_combination hQ
  have hnorm_eq : ‖x‖ * ‖x - (y + 1)‖ * ‖x - (y ^ 2 - y + 2)‖ =
      ‖(y - 1) * x + (y ^ 2 - 3 * y + 1)‖ := by
    have h := congrArg norm hid
    rw [norm_mul, norm_mul, norm_neg] at h
    exact h
  have hrhs_le : ‖(y - 1) * x + (y ^ 2 - 3 * y + 1)‖ ≤ 2 * ‖y‖ * ‖x‖ + 2 * ‖y‖ ^ 2 := by
    have h1 : ‖y - 1‖ ≤ 2 * ‖y‖ := by
      have := norm_sub_le y 1; simp at this; linarith
    have h2 : ‖y ^ 2 - 3 * y + 1‖ ≤ 2 * ‖y‖ ^ 2 := by
      have ha := norm_add_le (y ^ 2 - 3 * y) 1
      have hb := norm_sub_le (y ^ 2) (3 * y)
      simp only [norm_pow, norm_mul, norm_one] at ha hb
      have h3 : ‖(3 : ℂ)‖ = 3 := by norm_num
      rw [h3] at hb
      nlinarith
    calc ‖(y - 1) * x + (y ^ 2 - 3 * y + 1)‖
        ≤ ‖(y - 1) * x‖ + ‖y ^ 2 - 3 * y + 1‖ := norm_add_le _ _
      _ = ‖y - 1‖ * ‖x‖ + ‖y ^ 2 - 3 * y + 1‖ := by rw [norm_mul]
      _ ≤ (2 * ‖y‖) * ‖x‖ + 2 * ‖y‖ ^ 2 := by nlinarith [norm_nonneg x]
  have h_y1 : ‖y + 1‖ ≤ 1.1 * ‖y‖ ∧ 0.9 * ‖y‖ ≤ ‖y + 1‖ := by
    have ha := norm_add_le y 1
    have hb := norm_sub_norm_le y (-1 : ℂ)
    simp at ha hb
    constructor <;> linarith
  have h_y2 : ‖y ^ 2 - y + 2‖ ≤ 1.1 * ‖y‖ ^ 2 ∧ 0.9 * ‖y‖ ^ 2 ≤ ‖y ^ 2 - y + 2‖ := by
    have htail : ‖-y + 2‖ ≤ 0.1 * ‖y‖ ^ 2 := by
      have := norm_add_le (-y) 2
      have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
      rw [norm_neg, h2] at this
      nlinarith
    have ha := norm_add_le (y ^ 2) (-y + 2)
    have hb := norm_sub_norm_le (y ^ 2) (y - 2)
    have hsub : y ^ 2 - (y - 2) = y ^ 2 - y + 2 := by ring
    have hadd : y ^ 2 + (-y + 2) = y ^ 2 - y + 2 := by ring
    have hneg : ‖y - 2‖ = ‖-y + 2‖ := by rw [← norm_neg]; congr 1; ring
    rw [hadd, norm_pow] at ha
    rw [hsub, norm_pow, hneg] at hb
    constructor <;> linarith
  -- Case split on which center x could be near
  by_cases hc0 : ‖x‖ ≤ ‖y‖ / 2
  · have h1 : ‖y‖ / 4 ≤ ‖x - (y + 1)‖ := by
      have := norm_sub_norm_le (y + 1) x; rw [norm_sub_rev] at this; linarith
    have h2 : ‖y‖ ^ 2 / 2 ≤ ‖x - (y ^ 2 - y + 2)‖ := by
      have := norm_sub_norm_le (y ^ 2 - y + 2) x; rw [norm_sub_rev] at this; nlinarith
    have hlhs : (30 / ‖y‖) * (‖y‖ / 4) * (‖y‖ ^ 2 / 2) ≤ ‖x‖ * ‖x - (y + 1)‖ * ‖x - (y ^ 2 - y + 2)‖ := by
      have hm1 : (30 / ‖y‖) * (‖y‖ / 4) ≤ ‖x‖ * ‖x - (y + 1)‖ :=
        mul_le_mul hd0.le h1 (by positivity) (norm_nonneg x)
      exact mul_le_mul hm1 h2 (by positivity) (by positivity)
    have hsimp : (30 / ‖y‖) * (‖y‖ / 4) * (‖y‖ ^ 2 / 2) = 3.75 * ‖y‖ ^ 2 := by
      field_simp [hy_pos.ne']; ring
    rw [hsimp, hnorm_eq] at hlhs
    nlinarith
  · push Not at hc0
    by_cases hc1 : ‖x - (y + 1)‖ ≤ ‖y‖ / 2
    · have hx_le : ‖x‖ ≤ 2 * ‖y‖ := by
        have := norm_add_le (x - (y + 1)) (y + 1); simp at this; linarith
      have h2 : ‖y‖ ^ 2 / 2 ≤ ‖x - (y ^ 2 - y + 2)‖ := by
        have := norm_sub_norm_le (y ^ 2 - y + 2) x; rw [norm_sub_rev] at this; nlinarith
      have hlhs : (‖y‖ / 2) * (30 / ‖y‖) * (‖y‖ ^ 2 / 2) ≤ ‖x‖ * ‖x - (y + 1)‖ * ‖x - (y ^ 2 - y + 2)‖ := by
        have hm1 : (‖y‖ / 2) * (30 / ‖y‖) ≤ ‖x‖ * ‖x - (y + 1)‖ :=
          mul_le_mul hc0.le hd1.le (by positivity) (norm_nonneg x)
        exact mul_le_mul hm1 h2 (by positivity) (by positivity)
      have hsimp : (‖y‖ / 2) * (30 / ‖y‖) * (‖y‖ ^ 2 / 2) = 7.5 * ‖y‖ ^ 2 := by
        field_simp [hy_pos.ne']; ring
      rw [hsimp, hnorm_eq] at hlhs
      nlinarith
    · push Not at hc1
      by_cases hc2 : ‖x - (y ^ 2 - y + 2)‖ ≤ ‖y‖ ^ 2 / 2
      · have hx_ge : ‖y‖ ^ 2 / 4 ≤ ‖x‖ := by
          have := norm_sub_norm_le (y ^ 2 - y + 2) (y ^ 2 - y + 2 - x)
          have hrew : y ^ 2 - y + 2 - (y ^ 2 - y + 2 - x) = x := by ring
          rw [hrew, norm_sub_rev] at this; nlinarith
        have hx_le : ‖x‖ ≤ 2 * ‖y‖ ^ 2 := by
          have := norm_add_le (x - (y ^ 2 - y + 2)) (y ^ 2 - y + 2)
          simp at this; nlinarith
        have h1 : ‖y‖ ^ 2 / 8 ≤ ‖x - (y + 1)‖ := by
          have := norm_sub_norm_le x (y + 1); nlinarith
        have hlhs : (‖y‖ ^ 2 / 4) * (‖y‖ ^ 2 / 8) * (30 / ‖y‖) ≤
            ‖x‖ * ‖x - (y + 1)‖ * ‖x - (y ^ 2 - y + 2)‖ := by
          have hm1 : (‖y‖ ^ 2 / 4) * (‖y‖ ^ 2 / 8) ≤ ‖x‖ * ‖x - (y + 1)‖ :=
            mul_le_mul hx_ge h1 (by positivity) (norm_nonneg x)
          exact mul_le_mul hm1 hd2.le (by positivity) (by positivity)
        have hsimp : (‖y‖ ^ 2 / 4) * (‖y‖ ^ 2 / 8) * (30 / ‖y‖) = (15 / 16) * ‖y‖ ^ 3 := by
          field_simp [hy_pos.ne']; ring
        -- Wait: rhs ≤ 2 ‖y‖ (2 ‖y‖²) + 2 ‖y‖² = 4 ‖y‖³ + 2 ‖y‖², whereas 15/16 < 4!!
        -- Use sharper ‖x - (y+1)‖ ≥ ‖y‖²/2 - ‖y‖ ≥ 0.4 ‖y‖² and ‖x‖ ≥ 0.4 ‖y‖² and 30 -> 30?
        -- WAIT! 0.4 * 0.4 * 30 = 4.8 > 4!! Check: 0.4 * 0.4 * 30 = 4.8!
        have hx_ge' : 0.4 * ‖y‖ ^ 2 ≤ ‖x‖ := by
          have := norm_sub_norm_le (y ^ 2 - y + 2) (y ^ 2 - y + 2 - x)
          have hrew : y ^ 2 - y + 2 - (y ^ 2 - y + 2 - x) = x := by ring
          rw [hrew, norm_sub_rev] at this; nlinarith
        have h1' : 0.35 * ‖y‖ ^ 2 ≤ ‖x - (y + 1)‖ := by
          have := norm_sub_norm_le x (y + 1); nlinarith
        have hx_le' : ‖x‖ ≤ 1.65 * ‖y‖ ^ 2 := by
          have := norm_add_le (x - (y ^ 2 - y + 2)) (y ^ 2 - y + 2)
          simp at this; nlinarith
        have hlhs' : (0.4 * ‖y‖ ^ 2) * (0.35 * ‖y‖ ^ 2) * (30 / ‖y‖) ≤
            ‖x‖ * ‖x - (y + 1)‖ * ‖x - (y ^ 2 - y + 2)‖ := by
          have hm1 : (0.4 * ‖y‖ ^ 2) * (0.35 * ‖y‖ ^ 2) ≤ ‖x‖ * ‖x - (y + 1)‖ :=
            mul_le_mul hx_ge' h1' (by positivity) (norm_nonneg x)
          exact mul_le_mul hm1 hd2.le (by positivity) (by positivity)
        have hsimp' : (0.4 * ‖y‖ ^ 2) * (0.35 * ‖y‖ ^ 2) * (30 / ‖y‖) = 4.2 * ‖y‖ ^ 3 := by
          field_simp [hy_pos.ne']; ring
        rw [hsimp', hnorm_eq] at hlhs'
        nlinarith [pow_nonneg hy_pos.le 3]
      · push Not at hc2
        by_cases hbig : ‖x‖ ≤ 3 * ‖y‖ ^ 2
        · have hlhs : (‖y‖ / 2) * (‖y‖ / 2) * (‖y‖ ^ 2 / 2) ≤
              ‖x‖ * ‖x - (y + 1)‖ * ‖x - (y ^ 2 - y + 2)‖ := by
            have hm1 : (‖y‖ / 2) * (‖y‖ / 2) ≤ ‖x‖ * ‖x - (y + 1)‖ :=
              mul_le_mul hc0.le hc1.le (by positivity) (norm_nonneg x)
            exact mul_le_mul hm1 hc2.le (by positivity) (by positivity)
          nlinarith [pow_nonneg hy_pos.le 3]
        · push Not at hbig
          have h1 : ‖x‖ / 2 ≤ ‖x - (y + 1)‖ := by
            have := norm_sub_norm_le x (y + 1); nlinarith
          have h2 : ‖x‖ / 2 ≤ ‖x - (y ^ 2 - y + 2)‖ := by
            have := norm_sub_norm_le x (y ^ 2 - y + 2); nlinarith
          have hlhs : ‖x‖ * (‖x‖ / 2) * (‖x‖ / 2) ≤
              ‖x‖ * ‖x - (y + 1)‖ * ‖x - (y ^ 2 - y + 2)‖ := by
            have hm1 : ‖x‖ * (‖x‖ / 2) ≤ ‖x‖ * ‖x - (y + 1)‖ :=
              mul_le_mul_of_nonneg_left h1 (norm_nonneg x)
            exact mul_le_mul hm1 h2 (by positivity) (by positivity)
          have hbound_x : 2 * ‖y‖ * ‖x‖ + 2 * ‖y‖ ^ 2 ≤ 3 * ‖y‖ * ‖x‖ := by nlinarith
          have hx_pos : 0 < ‖x‖ := by nlinarith
          have h1' : 12 * ‖y‖ < ‖x‖ ^ 2 := by nlinarith
          have hcube : 3 * ‖y‖ * ‖x‖ < ‖x‖ * (‖x‖ / 2) * (‖x‖ / 2) := by
            have hmul := mul_lt_mul_of_pos_left h1' hx_pos
            have hL : ‖x‖ * (12 * ‖y‖) = 4 * (3 * ‖y‖ * ‖x‖) := by ring
            have hR : ‖x‖ * ‖x‖ ^ 2 = 4 * (‖x‖ * (‖x‖ / 2) * (‖x‖ / 2)) := by ring
            linarith only [hmul, hL, hR]
          rw [hnorm_eq] at hlhs
          linarith only [hlhs, hrhs_le, hbound_x, hcube]

/-- Condition on `(H, F)` at the 3 points at infinity `{P₀, P₁, P₂}` ensuring `(H / F) · ω_i`
is regular at infinity (so `resRatFuncInf = 0`). -/
def RegularAtInf (H F : Fin 10 → ℂ) : Prop :=
  (evalV3 F 1 0 0 ≠ 0 ∨ (evalV3 F 1 0 0 = 0 ∧ evalV3Dy F 1 0 0 ≠ 0 ∧ evalV3 H 1 0 0 = 0)) ∧
  (evalV3 F 0 1 0 ≠ 0 ∨ (evalV3 F 0 1 0 = 0 ∧ evalV3Dz F 0 1 0 ≠ 0 ∧ evalV3 H 0 1 0 = 0)) ∧
  (evalV3 F 1 1 0 ≠ 0 ∨
    (evalV3 F 1 1 0 = 0 ∧ evalV3Dx F 1 1 0 + evalV3Dz F 1 1 0 ≠ 0 ∧ evalV3 H 1 1 0 = 0))

/-- Helper: bound `‖evalV3 H u v w‖` by `C_H * (max 1 ...)` — specifically a Lipschitz/Taylor
expansion of `evalV3 c` around any point `(x₀, y₀, z₀)`. -/
lemma evalV3_taylor_bound (c : Fin 10 → ℂ) (x₀ y₀ z₀ : ℂ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ dx dy dz : ℂ, ‖dx‖ ≤ 1 → ‖dy‖ ≤ 1 → ‖dz‖ ≤ 1 →
      ‖evalV3 c (x₀ + dx) (y₀ + dy) (z₀ + dz) -
        (evalV3 c x₀ y₀ z₀ + evalV3Dx c x₀ y₀ z₀ * dx +
          evalV3Dy c x₀ y₀ z₀ * dy + evalV3Dz c x₀ y₀ z₀ * dz)‖ ≤
      K * (‖dx‖ ^ 2 + ‖dy‖ ^ 2 + ‖dz‖ ^ 2) := by
  -- Expand the exact degree-2 and degree-3 remainder!
  let R (dx dy dz : ℂ) : ℂ :=
    evalV3 c (x₀ + dx) (y₀ + dy) (z₀ + dz) -
      (evalV3 c x₀ y₀ z₀ + evalV3Dx c x₀ y₀ z₀ * dx +
        evalV3Dy c x₀ y₀ z₀ * dy + evalV3Dz c x₀ y₀ z₀ * dz)
  have hR_eq : ∀ dx dy dz : ℂ, R dx dy dz =
      (3 * c 0 * z₀ + c 1 * y₀ + c 4 * x₀) * dz ^ 2 +
      (2 * c 1 * z₀ + 2 * c 2 * y₀ + c 5 * x₀) * dy * dz +
      (c 2 * z₀ + 3 * c 3 * y₀ + c 6 * x₀) * dy ^ 2 +
      (2 * c 4 * z₀ + c 5 * y₀ + 2 * c 7 * x₀) * dx * dz +
      (c 5 * z₀ + 2 * c 6 * y₀ + 2 * c 8 * x₀) * dx * dy +
      (c 7 * z₀ + c 8 * y₀ + 3 * c 9 * x₀) * dx ^ 2 +
      c 0 * dz ^ 3 + c 1 * dy * dz ^ 2 + c 2 * dy ^ 2 * dz + c 3 * dy ^ 3 +
      c 4 * dx * dz ^ 2 + c 5 * dx * dy * dz + c 6 * dx * dy ^ 2 +
      c 7 * dx ^ 2 * dz + c 8 * dx ^ 2 * dy + c 9 * dx ^ 3 := by
    intro dx dy dz; dsimp only [R]; unfold evalV3 evalV3Dx evalV3Dy evalV3Dz; ring
  set A : ℝ :=
    ‖3 * c 0 * z₀ + c 1 * y₀ + c 4 * x₀‖ +
    ‖2 * c 1 * z₀ + 2 * c 2 * y₀ + c 5 * x₀‖ +
    ‖c 2 * z₀ + 3 * c 3 * y₀ + c 6 * x₀‖ +
    ‖2 * c 4 * z₀ + c 5 * y₀ + 2 * c 7 * x₀‖ +
    ‖c 5 * z₀ + 2 * c 6 * y₀ + 2 * c 8 * x₀‖ +
    ‖c 7 * z₀ + c 8 * y₀ + 3 * c 9 * x₀‖ +
    ‖c 0‖ + ‖c 1‖ + ‖c 2‖ + ‖c 3‖ + ‖c 4‖ + ‖c 5‖ + ‖c 6‖ + ‖c 7‖ + ‖c 8‖ + ‖c 9‖
  refine ⟨A, by positivity, fun dx dy dz hdx hdy hdz => ?_⟩
  change ‖R dx dy dz‖ ≤ _
  rw [hR_eq]
  set S2 : ℝ := ‖dx‖ ^ 2 + ‖dy‖ ^ 2 + ‖dz‖ ^ 2
  have hxy : ‖dx‖ * ‖dy‖ ≤ S2 := by dsimp [S2]; nlinarith [sq_nonneg (‖dx‖ - ‖dy‖), sq_nonneg ‖dz‖]
  have hxz : ‖dx‖ * ‖dz‖ ≤ S2 := by dsimp [S2]; nlinarith [sq_nonneg (‖dx‖ - ‖dz‖), sq_nonneg ‖dy‖]
  have hyz : ‖dy‖ * ‖dz‖ ≤ S2 := by dsimp [S2]; nlinarith [sq_nonneg (‖dy‖ - ‖dz‖), sq_nonneg ‖dx‖]
  have hx2 : ‖dx‖ ^ 2 ≤ S2 := by dsimp [S2]; nlinarith [sq_nonneg ‖dy‖, sq_nonneg ‖dz‖]
  have hy2 : ‖dy‖ ^ 2 ≤ S2 := by dsimp [S2]; nlinarith [sq_nonneg ‖dx‖, sq_nonneg ‖dz‖]
  have hz2 : ‖dz‖ ^ 2 ≤ S2 := by dsimp [S2]; nlinarith [sq_nonneg ‖dx‖, sq_nonneg ‖dy‖]
  have hx3 : ‖dx‖ ^ 3 ≤ S2 := by nlinarith [sq_nonneg ‖dx‖]
  have hy3 : ‖dy‖ ^ 3 ≤ S2 := by nlinarith [sq_nonneg ‖dy‖]
  have hz3 : ‖dz‖ ^ 3 ≤ S2 := by nlinarith [sq_nonneg ‖dz‖]
  have hxy2 : ‖dx‖ * ‖dy‖ ^ 2 ≤ S2 := by nlinarith [sq_nonneg ‖dy‖]
  have hxz2 : ‖dx‖ * ‖dz‖ ^ 2 ≤ S2 := by nlinarith [sq_nonneg ‖dz‖]
  have hyz2 : ‖dy‖ * ‖dz‖ ^ 2 ≤ S2 := by nlinarith [sq_nonneg ‖dz‖]
  have hy2z : ‖dy‖ ^ 2 * ‖dz‖ ≤ S2 := by nlinarith [sq_nonneg ‖dy‖]
  have hx2z : ‖dx‖ ^ 2 * ‖dz‖ ≤ S2 := by nlinarith [sq_nonneg ‖dx‖]
  have hx2y : ‖dx‖ ^ 2 * ‖dy‖ ≤ S2 := by nlinarith [sq_nonneg ‖dx‖]
  have hxyz : ‖dx‖ * ‖dy‖ * ‖dz‖ ≤ S2 := by
    calc ‖dx‖ * ‖dy‖ * ‖dz‖ ≤ ‖dx‖ * ‖dy‖ * 1 := mul_le_mul_of_nonneg_left hdz (by positivity)
      _ = ‖dx‖ * ‖dy‖ := mul_one _
      _ ≤ S2 := hxy
  have htri : ∀ a b : ℂ, ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le
  -- Bound each of the 16 summands by its coefficient norm times S2
  have hsum : ‖(3 * c 0 * z₀ + c 1 * y₀ + c 4 * x₀) * dz ^ 2 +
      (2 * c 1 * z₀ + 2 * c 2 * y₀ + c 5 * x₀) * dy * dz +
      (c 2 * z₀ + 3 * c 3 * y₀ + c 6 * x₀) * dy ^ 2 +
      (2 * c 4 * z₀ + c 5 * y₀ + 2 * c 7 * x₀) * dx * dz +
      (c 5 * z₀ + 2 * c 6 * y₀ + 2 * c 8 * x₀) * dx * dy +
      (c 7 * z₀ + c 8 * y₀ + 3 * c 9 * x₀) * dx ^ 2 +
      c 0 * dz ^ 3 + c 1 * dy * dz ^ 2 + c 2 * dy ^ 2 * dz + c 3 * dy ^ 3 +
      c 4 * dx * dz ^ 2 + c 5 * dx * dy * dz + c 6 * dx * dy ^ 2 +
      c 7 * dx ^ 2 * dz + c 8 * dx ^ 2 * dy + c 9 * dx ^ 3‖ ≤
      ‖3 * c 0 * z₀ + c 1 * y₀ + c 4 * x₀‖ * ‖dz‖ ^ 2 +
      ‖2 * c 1 * z₀ + 2 * c 2 * y₀ + c 5 * x₀‖ * (‖dy‖ * ‖dz‖) +
      ‖c 2 * z₀ + 3 * c 3 * y₀ + c 6 * x₀‖ * ‖dy‖ ^ 2 +
      ‖2 * c 4 * z₀ + c 5 * y₀ + 2 * c 7 * x₀‖ * (‖dx‖ * ‖dz‖) +
      ‖c 5 * z₀ + 2 * c 6 * y₀ + 2 * c 8 * x₀‖ * (‖dx‖ * ‖dy‖) +
      ‖c 7 * z₀ + c 8 * y₀ + 3 * c 9 * x₀‖ * ‖dx‖ ^ 2 +
      ‖c 0‖ * ‖dz‖ ^ 3 + ‖c 1‖ * (‖dy‖ * ‖dz‖ ^ 2) + ‖c 2‖ * (‖dy‖ ^ 2 * ‖dz‖) + ‖c 3‖ * ‖dy‖ ^ 3 +
      ‖c 4‖ * (‖dx‖ * ‖dz‖ ^ 2) + ‖c 5‖ * (‖dx‖ * ‖dy‖ * ‖dz‖) + ‖c 6‖ * (‖dx‖ * ‖dy‖ ^ 2) +
      ‖c 7‖ * (‖dx‖ ^ 2 * ‖dz‖) + ‖c 8‖ * (‖dx‖ ^ 2 * ‖dy‖) + ‖c 9‖ * ‖dx‖ ^ 3 := by
    have h1 := norm_add_le
      ((3 * c 0 * z₀ + c 1 * y₀ + c 4 * x₀) * dz ^ 2 +
       (2 * c 1 * z₀ + 2 * c 2 * y₀ + c 5 * x₀) * dy * dz +
       (c 2 * z₀ + 3 * c 3 * y₀ + c 6 * x₀) * dy ^ 2 +
       (2 * c 4 * z₀ + c 5 * y₀ + 2 * c 7 * x₀) * dx * dz +
       (c 5 * z₀ + 2 * c 6 * y₀ + 2 * c 8 * x₀) * dx * dy +
       (c 7 * z₀ + c 8 * y₀ + 3 * c 9 * x₀) * dx ^ 2 +
       c 0 * dz ^ 3 + c 1 * dy * dz ^ 2 + c 2 * dy ^ 2 * dz + c 3 * dy ^ 3 +
       c 4 * dx * dz ^ 2 + c 5 * dx * dy * dz + c 6 * dx * dy ^ 2 +
       c 7 * dx ^ 2 * dz + c 8 * dx ^ 2 * dy) (c 9 * dx ^ 3)
    repeat
      refine le_trans (norm_add_le _ _) (add_le_add ?_ (by simp only [norm_mul, norm_pow, mul_assoc]; exact le_rfl))
    simp only [norm_mul, norm_pow, mul_assoc]; exact le_rfl
  refine le_trans hsum ?_
  dsimp only [A]
  have step : ∀ a b : ℝ, 0 ≤ a → b ≤ S2 → a * b ≤ a * S2 := fun a b ha hb =>
    mul_le_mul_of_nonneg_left hb ha
  have s01 := step _ _ (norm_nonneg (3 * c 0 * z₀ + c 1 * y₀ + c 4 * x₀)) hz2
  have s02 := step _ _ (norm_nonneg (2 * c 1 * z₀ + 2 * c 2 * y₀ + c 5 * x₀)) hyz
  have s03 := step _ _ (norm_nonneg (c 2 * z₀ + 3 * c 3 * y₀ + c 6 * x₀)) hy2
  have s04 := step _ _ (norm_nonneg (2 * c 4 * z₀ + c 5 * y₀ + 2 * c 7 * x₀)) hxz
  have s05 := step _ _ (norm_nonneg (c 5 * z₀ + 2 * c 6 * y₀ + 2 * c 8 * x₀)) hxy
  have s06 := step _ _ (norm_nonneg (c 7 * z₀ + c 8 * y₀ + 3 * c 9 * x₀)) hx2
  have s07 := step _ _ (norm_nonneg (c 0)) hz3
  have s08 := step _ _ (norm_nonneg (c 1)) hyz2
  have s09 := step _ _ (norm_nonneg (c 2)) hy2z
  have s10 := step _ _ (norm_nonneg (c 3)) hy3
  have s11 := step _ _ (norm_nonneg (c 4)) hxz2
  have s12 := step _ _ (norm_nonneg (c 5)) hxyz
  have s13 := step _ _ (norm_nonneg (c 6)) hxy2
  have s14 := step _ _ (norm_nonneg (c 7)) hx2z
  have s15 := step _ _ (norm_nonneg (c 8)) hx2y
  have s16 := step _ _ (norm_nonneg (c 9)) hx3
  linarith

/-- Helper: bound `‖H(p + d) / F(p + d)‖ ≤ C` along a curve `p + s * v + O(s²)`. -/
private lemma evalV3_ratio_curve_bound (H F : Fin 10 → ℂ)
    (x₀ y₀ z₀ vx vy vz : ℂ) (M : ℝ) (hM : 0 ≤ M)
    (hcond : evalV3 F x₀ y₀ z₀ ≠ 0 ∨
      (evalV3 F x₀ y₀ z₀ = 0 ∧
        evalV3Dx F x₀ y₀ z₀ * vx + evalV3Dy F x₀ y₀ z₀ * vy + evalV3Dz F x₀ y₀ z₀ * vz ≠ 0 ∧
        evalV3 H x₀ y₀ z₀ = 0)) :
    ∃ (C δ : ℝ), 0 < δ ∧ δ ≤ 1 ∧ ∀ (s dx dy dz : ℂ), 0 < ‖s‖ → ‖s‖ ≤ δ →
      ‖dx - s * vx‖ ≤ M * ‖s‖ ^ 2 → ‖dy - s * vy‖ ≤ M * ‖s‖ ^ 2 → ‖dz - s * vz‖ ≤ M * ‖s‖ ^ 2 →
      evalV3 F (x₀ + dx) (y₀ + dy) (z₀ + dz) ≠ 0 ∧
      ‖evalV3 H (x₀ + dx) (y₀ + dy) (z₀ + dz) / evalV3 F (x₀ + dx) (y₀ + dy) (z₀ + dz)‖ ≤ C := by
  obtain ⟨KF, hKF0, hKF⟩ := evalV3_taylor_bound F x₀ y₀ z₀
  obtain ⟨KH, hKH0, hKH⟩ := evalV3_taylor_bound H x₀ y₀ z₀
  set V : ℝ := ‖vx‖ + ‖vy‖ + ‖vz‖ + 1
  have hV : 1 ≤ V := by dsimp [V]; linarith [norm_nonneg vx, norm_nonneg vy, norm_nonneg vz]
  set L_F : ℝ := ‖evalV3Dx F x₀ y₀ z₀‖ + ‖evalV3Dy F x₀ y₀ z₀‖ + ‖evalV3Dz F x₀ y₀ z₀‖ + 1
  set L_H : ℝ := ‖evalV3Dx H x₀ y₀ z₀‖ + ‖evalV3Dy H x₀ y₀ z₀‖ + ‖evalV3Dz H x₀ y₀ z₀‖ + 1
  have hLF : 1 ≤ L_F := by
    dsimp [L_F]; linarith [norm_nonneg (evalV3Dx F x₀ y₀ z₀), norm_nonneg (evalV3Dy F x₀ y₀ z₀),
      norm_nonneg (evalV3Dz F x₀ y₀ z₀)]
  have hLH : 1 ≤ L_H := by
    dsimp [L_H]; linarith [norm_nonneg (evalV3Dx H x₀ y₀ z₀), norm_nonneg (evalV3Dy H x₀ y₀ z₀),
      norm_nonneg (evalV3Dz H x₀ y₀ z₀)]
  have hsmall : ∀ (s dx dy dz : ℂ), ‖s‖ ≤ min 1 (1 / (V + M + 1)) →
      ‖dx - s * vx‖ ≤ M * ‖s‖ ^ 2 → ‖dy - s * vy‖ ≤ M * ‖s‖ ^ 2 → ‖dz - s * vz‖ ≤ M * ‖s‖ ^ 2 →
      ‖dx‖ ≤ (V + M) * ‖s‖ ∧ ‖dy‖ ≤ (V + M) * ‖s‖ ∧ ‖dz‖ ≤ (V + M) * ‖s‖ ∧
      ‖dx‖ ≤ 1 ∧ ‖dy‖ ≤ 1 ∧ ‖dz‖ ≤ 1 := by
    intro s dx dy dz hs hdx hdy hdz
    have hs1 : ‖s‖ ≤ 1 := le_trans hs (min_le_left _ _)
    have hs2 : ‖s‖ ≤ 1 / (V + M + 1) := le_trans hs (min_le_right _ _)
    have hVM_pos : 0 < V + M + 1 := by linarith
    have hVM_le : (V + M) * ‖s‖ ≤ 1 := by
      have h1 : (V + M + 1) * ‖s‖ ≤ 1 := (le_div_iff₀' hVM_pos).mp hs2 |>.trans_eq (by ring)
      nlinarith [norm_nonneg s]
    have hsq : ‖s‖ ^ 2 ≤ ‖s‖ := by nlinarith [norm_nonneg s]
    have hbx : ‖dx‖ ≤ (V + M) * ‖s‖ := by
      have h := norm_add_le (dx - s * vx) (s * vx)
      rw [sub_add_cancel, norm_mul] at h
      have hv : ‖vx‖ ≤ V := by dsimp [V]; linarith [norm_nonneg vy, norm_nonneg vz]
      nlinarith [norm_nonneg s]
    have hby : ‖dy‖ ≤ (V + M) * ‖s‖ := by
      have h := norm_add_le (dy - s * vy) (s * vy)
      rw [sub_add_cancel, norm_mul] at h
      have hv : ‖vy‖ ≤ V := by dsimp [V]; linarith [norm_nonneg vx, norm_nonneg vz]
      nlinarith [norm_nonneg s]
    have hbz : ‖dz‖ ≤ (V + M) * ‖s‖ := by
      have h := norm_add_le (dz - s * vz) (s * vz)
      rw [sub_add_cancel, norm_mul] at h
      have hv : ‖vz‖ ≤ V := by dsimp [V]; linarith [norm_nonneg vx, norm_nonneg vy]
      nlinarith [norm_nonneg s]
    exact ⟨hbx, hby, hbz, le_trans hbx hVM_le, le_trans hby hVM_le, le_trans hbz hVM_le⟩
  rcases hcond with hF0 | ⟨hF0, hDF0, hH0⟩
  · set f0 := ‖evalV3 F x₀ y₀ z₀‖
    have hf0 : 0 < f0 := norm_pos_iff.mpr hF0
    set B : ℝ := L_F * (V + M) + 3 * KF * (V + M) ^ 2 + 1
    have hB : 1 ≤ B := by
      dsimp [B]; linarith [mul_nonneg (by linarith : 0 ≤ L_F) (by linarith : 0 ≤ V + M),
        mul_nonneg (by positivity : 0 ≤ 3 * KF) (sq_nonneg (V + M))]
    set δ : ℝ := min (min 1 (1 / (V + M + 1))) (f0 / (2 * B))
    have hδ_pos : 0 < δ := by dsimp [δ]; positivity
    set C_num : ℝ := ‖evalV3 H x₀ y₀ z₀‖ + L_H * (V + M) + 3 * KH * (V + M) ^ 2
    refine ⟨2 * C_num / f0, δ, hδ_pos, le_trans (min_le_left _ _) (min_le_left _ _),
      fun s dx dy dz hs_pos hs hdx hdy hdz => ?_⟩
    have hs_m : ‖s‖ ≤ min 1 (1 / (V + M + 1)) := le_trans hs (min_le_left _ _)
    have hs1 : ‖s‖ ≤ 1 := le_trans hs_m (min_le_left _ _)
    have hs_sq : ‖s‖ ^ 2 ≤ ‖s‖ := by nlinarith [norm_nonneg s]
    obtain ⟨hbx, hby, hbz, hdx1, hdy1, hdz1⟩ := hsmall s dx dy dz hs_m hdx hdy hdz
    have hF_t := hKF dx dy dz hdx1 hdy1 hdz1
    have hH_t := hKH dx dy dz hdx1 hdy1 hdz1
    have hsq_sum : ‖dx‖ ^ 2 + ‖dy‖ ^ 2 + ‖dz‖ ^ 2 ≤ 3 * (V + M) ^ 2 * ‖s‖ ^ 2 := by
      have h1 : ‖dx‖ ^ 2 ≤ ((V + M) * ‖s‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg dx) hbx 2
      have h2 : ‖dy‖ ^ 2 ≤ ((V + M) * ‖s‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg dy) hby 2
      have h3 : ‖dz‖ ^ 2 ≤ ((V + M) * ‖s‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg dz) hbz 2
      linarith [show ((V + M) * ‖s‖) ^ 2 = (V + M) ^ 2 * ‖s‖ ^ 2 by ring]
    have hF_diff : ‖evalV3 F (x₀ + dx) (y₀ + dy) (z₀ + dz) - evalV3 F x₀ y₀ z₀‖ ≤ f0 / 2 := by
      have hlin : ‖evalV3Dx F x₀ y₀ z₀ * dx + evalV3Dy F x₀ y₀ z₀ * dy + evalV3Dz F x₀ y₀ z₀ * dz‖ ≤
          L_F * (V + M) * ‖s‖ := by
        have ha := norm_add_le (evalV3Dx F x₀ y₀ z₀ * dx + evalV3Dy F x₀ y₀ z₀ * dy) (evalV3Dz F x₀ y₀ z₀ * dz)
        have hb := norm_add_le (evalV3Dx F x₀ y₀ z₀ * dx) (evalV3Dy F x₀ y₀ z₀ * dy)
        simp only [norm_mul] at ha hb
        have hx' := mul_le_mul_of_nonneg_left hbx (norm_nonneg (evalV3Dx F x₀ y₀ z₀))
        have hy' := mul_le_mul_of_nonneg_left hby (norm_nonneg (evalV3Dy F x₀ y₀ z₀))
        have hz' := mul_le_mul_of_nonneg_left hbz (norm_nonneg (evalV3Dz F x₀ y₀ z₀))
        have hposVM : 0 ≤ (V + M) * ‖s‖ := by positivity
        dsimp only [L_F]; linarith
      have hrem : KF * (‖dx‖ ^ 2 + ‖dy‖ ^ 2 + ‖dz‖ ^ 2) ≤ 3 * KF * (V + M) ^ 2 * ‖s‖ := by
        have h1 := mul_le_mul_of_nonneg_left hsq_sum hKF0
        have h2 := mul_le_mul_of_nonneg_left hs_sq (by positivity : 0 ≤ 3 * KF * (V + M) ^ 2)
        linarith
      have htri : ‖evalV3 F (x₀ + dx) (y₀ + dy) (z₀ + dz) - evalV3 F x₀ y₀ z₀‖ ≤
          ‖evalV3 F (x₀ + dx) (y₀ + dy) (z₀ + dz) -
            (evalV3 F x₀ y₀ z₀ + evalV3Dx F x₀ y₀ z₀ * dx +
              evalV3Dy F x₀ y₀ z₀ * dy + evalV3Dz F x₀ y₀ z₀ * dz)‖ +
          ‖evalV3Dx F x₀ y₀ z₀ * dx + evalV3Dy F x₀ y₀ z₀ * dy + evalV3Dz F x₀ y₀ z₀ * dz‖ := by
        have hrew : evalV3 F (x₀ + dx) (y₀ + dy) (z₀ + dz) - evalV3 F x₀ y₀ z₀ =
            (evalV3 F (x₀ + dx) (y₀ + dy) (z₀ + dz) -
              (evalV3 F x₀ y₀ z₀ + evalV3Dx F x₀ y₀ z₀ * dx +
                evalV3Dy F x₀ y₀ z₀ * dy + evalV3Dz F x₀ y₀ z₀ * dz)) +
            (evalV3Dx F x₀ y₀ z₀ * dx + evalV3Dy F x₀ y₀ z₀ * dy + evalV3Dz F x₀ y₀ z₀ * dz) := by ring
        rw [hrew]
        exact norm_add_le _ _
      have hBs : B * ‖s‖ ≤ f0 / 2 := by
        have hs_b : ‖s‖ ≤ f0 / (2 * B) := le_trans hs (min_le_right _ _)
        have := (le_div_iff₀ (by positivity : 0 < 2 * B)).mp hs_b
        linarith
      have hB_ge : (L_F * (V + M) + 3 * KF * (V + M) ^ 2) * ‖s‖ ≤ B * ‖s‖ :=
        mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) (norm_nonneg s)
      linarith
    have hF_low : f0 / 2 ≤ ‖evalV3 F (x₀ + dx) (y₀ + dy) (z₀ + dz)‖ := by
      have := norm_sub_norm_le (evalV3 F x₀ y₀ z₀) (evalV3 F x₀ y₀ z₀ - evalV3 F (x₀ + dx) (y₀ + dy) (z₀ + dz))
      rw [sub_sub_cancel, norm_sub_rev] at this
      linarith
    have hF_ne : evalV3 F (x₀ + dx) (y₀ + dy) (z₀ + dz) ≠ 0 := norm_pos_iff.mp (by linarith)
    have hH_up : ‖evalV3 H (x₀ + dx) (y₀ + dy) (z₀ + dz)‖ ≤ C_num := by
      have hlin : ‖evalV3Dx H x₀ y₀ z₀ * dx + evalV3Dy H x₀ y₀ z₀ * dy + evalV3Dz H x₀ y₀ z₀ * dz‖ ≤
          L_H * (V + M) := by
        have ha := norm_add_le (evalV3Dx H x₀ y₀ z₀ * dx + evalV3Dy H x₀ y₀ z₀ * dy) (evalV3Dz H x₀ y₀ z₀ * dz)
        have hb := norm_add_le (evalV3Dx H x₀ y₀ z₀ * dx) (evalV3Dy H x₀ y₀ z₀ * dy)
        simp only [norm_mul] at ha hb
        have hVM_s : (V + M) * ‖s‖ ≤ V + M := mul_le_of_le_one_right (by linarith) hs1
        have hx' := mul_le_mul_of_nonneg_left (le_trans hbx hVM_s) (norm_nonneg (evalV3Dx H x₀ y₀ z₀))
        have hy' := mul_le_mul_of_nonneg_left (le_trans hby hVM_s) (norm_nonneg (evalV3Dy H x₀ y₀ z₀))
        have hz' := mul_le_mul_of_nonneg_left (le_trans hbz hVM_s) (norm_nonneg (evalV3Dz H x₀ y₀ z₀))
        dsimp only [L_H]; linarith
      have hrem : KH * (‖dx‖ ^ 2 + ‖dy‖ ^ 2 + ‖dz‖ ^ 2) ≤ 3 * KH * (V + M) ^ 2 := by
        have h1 := mul_le_mul_of_nonneg_left hsq_sum hKH0
        have h2 := mul_le_mul_of_nonneg_left (le_trans hs_sq hs1) (by positivity : 0 ≤ 3 * KH * (V + M) ^ 2)
        linarith
      have htri := norm_add_le
        (evalV3 H (x₀ + dx) (y₀ + dy) (z₀ + dz) -
          (evalV3 H x₀ y₀ z₀ + evalV3Dx H x₀ y₀ z₀ * dx +
            evalV3Dy H x₀ y₀ z₀ * dy + evalV3Dz H x₀ y₀ z₀ * dz))
        (evalV3 H x₀ y₀ z₀ + (evalV3Dx H x₀ y₀ z₀ * dx +
            evalV3Dy H x₀ y₀ z₀ * dy + evalV3Dz H x₀ y₀ z₀ * dz))
      have hrew : (evalV3 H (x₀ + dx) (y₀ + dy) (z₀ + dz) -
          (evalV3 H x₀ y₀ z₀ + evalV3Dx H x₀ y₀ z₀ * dx +
            evalV3Dy H x₀ y₀ z₀ * dy + evalV3Dz H x₀ y₀ z₀ * dz)) +
          (evalV3 H x₀ y₀ z₀ + (evalV3Dx H x₀ y₀ z₀ * dx +
            evalV3Dy H x₀ y₀ z₀ * dy + evalV3Dz H x₀ y₀ z₀ * dz)) =
          evalV3 H (x₀ + dx) (y₀ + dy) (z₀ + dz) := by ring
      rw [hrew] at htri
      have htri2 := norm_add_le (evalV3 H x₀ y₀ z₀)
        (evalV3Dx H x₀ y₀ z₀ * dx + evalV3Dy H x₀ y₀ z₀ * dy + evalV3Dz H x₀ y₀ z₀ * dz)
      dsimp only [C_num]; linarith
    refine ⟨hF_ne, ?_⟩
    rw [norm_div]
    calc ‖evalV3 H (x₀ + dx) (y₀ + dy) (z₀ + dz)‖ / ‖evalV3 F (x₀ + dx) (y₀ + dy) (z₀ + dz)‖
        ≤ C_num / (f0 / 2) := by
          apply div_le_div₀ (by dsimp [C_num]; positivity) hH_up (by positivity) hF_low
      _ = 2 * C_num / f0 := by ring
  · set df0 := ‖evalV3Dx F x₀ y₀ z₀ * vx + evalV3Dy F x₀ y₀ z₀ * vy + evalV3Dz F x₀ y₀ z₀ * vz‖
    have hdf0 : 0 < df0 := norm_pos_iff.mpr hDF0
    set B : ℝ := L_F * M + 3 * KF * (V + M) ^ 2 + 1
    have hB : 1 ≤ B := by
      dsimp [B]; linarith [mul_nonneg (by linarith : 0 ≤ L_F) hM,
        mul_nonneg (by positivity : 0 ≤ 3 * KF) (sq_nonneg (V + M))]
    set δ : ℝ := min (min 1 (1 / (V + M + 1))) (df0 / (2 * B))
    have hδ_pos : 0 < δ := by dsimp [δ]; positivity
    set C_num : ℝ := L_H * (V + M) + 3 * KH * (V + M) ^ 2
    refine ⟨2 * C_num / df0, δ, hδ_pos, le_trans (min_le_left _ _) (min_le_left _ _),
      fun s dx dy dz hs_pos hs hdx hdy hdz => ?_⟩
    have hs_m : ‖s‖ ≤ min 1 (1 / (V + M + 1)) := le_trans hs (min_le_left _ _)
    have hs1 : ‖s‖ ≤ 1 := le_trans hs_m (min_le_left _ _)
    have hs_sq : ‖s‖ ^ 2 ≤ ‖s‖ := by nlinarith [norm_nonneg s]
    obtain ⟨hbx, hby, hbz, hdx1, hdy1, hdz1⟩ := hsmall s dx dy dz hs_m hdx hdy hdz
    have hF_t := hKF dx dy dz hdx1 hdy1 hdz1
    have hH_t := hKH dx dy dz hdx1 hdy1 hdz1
    have hsq_sum : ‖dx‖ ^ 2 + ‖dy‖ ^ 2 + ‖dz‖ ^ 2 ≤ 3 * (V + M) ^ 2 * ‖s‖ ^ 2 := by
      have h1 : ‖dx‖ ^ 2 ≤ ((V + M) * ‖s‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg dx) hbx 2
      have h2 : ‖dy‖ ^ 2 ≤ ((V + M) * ‖s‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg dy) hby 2
      have h3 : ‖dz‖ ^ 2 ≤ ((V + M) * ‖s‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg dz) hbz 2
      linarith [show ((V + M) * ‖s‖) ^ 2 = (V + M) ^ 2 * ‖s‖ ^ 2 by ring]
    set linF : ℂ := evalV3Dx F x₀ y₀ z₀ * vx + evalV3Dy F x₀ y₀ z₀ * vy + evalV3Dz F x₀ y₀ z₀ * vz
    have hF_diff : ‖evalV3 F (x₀ + dx) (y₀ + dy) (z₀ + dz) - linF * s‖ ≤ (df0 / 2) * ‖s‖ := by
      have hrew : evalV3 F (x₀ + dx) (y₀ + dy) (z₀ + dz) - linF * s =
          (evalV3 F (x₀ + dx) (y₀ + dy) (z₀ + dz) -
            (evalV3 F x₀ y₀ z₀ + evalV3Dx F x₀ y₀ z₀ * dx +
              evalV3Dy F x₀ y₀ z₀ * dy + evalV3Dz F x₀ y₀ z₀ * dz)) +
          (evalV3Dx F x₀ y₀ z₀ * (dx - s * vx) +
            evalV3Dy F x₀ y₀ z₀ * (dy - s * vy) + evalV3Dz F x₀ y₀ z₀ * (dz - s * vz)) := by
        rw [hF0]; dsimp only [linF]; ring
      rw [hrew]
      have herr : ‖evalV3Dx F x₀ y₀ z₀ * (dx - s * vx) +
          evalV3Dy F x₀ y₀ z₀ * (dy - s * vy) + evalV3Dz F x₀ y₀ z₀ * (dz - s * vz)‖ ≤
          L_F * M * ‖s‖ ^ 2 := by
        have ha := norm_add_le
          (evalV3Dx F x₀ y₀ z₀ * (dx - s * vx) + evalV3Dy F x₀ y₀ z₀ * (dy - s * vy))
          (evalV3Dz F x₀ y₀ z₀ * (dz - s * vz))
        have hb := norm_add_le
          (evalV3Dx F x₀ y₀ z₀ * (dx - s * vx)) (evalV3Dy F x₀ y₀ z₀ * (dy - s * vy))
        simp only [norm_mul] at ha hb
        have hx' := mul_le_mul_of_nonneg_left hdx (norm_nonneg (evalV3Dx F x₀ y₀ z₀))
        have hy' := mul_le_mul_of_nonneg_left hdy (norm_nonneg (evalV3Dy F x₀ y₀ z₀))
        have hz' := mul_le_mul_of_nonneg_left hdz (norm_nonneg (evalV3Dz F x₀ y₀ z₀))
        have hposM : 0 ≤ M * ‖s‖ ^ 2 := by positivity
        dsimp only [L_F]; linarith
      have hrem : KF * (‖dx‖ ^ 2 + ‖dy‖ ^ 2 + ‖dz‖ ^ 2) ≤ 3 * KF * (V + M) ^ 2 * ‖s‖ ^ 2 :=
        (mul_le_mul_of_nonneg_left hsq_sum hKF0).trans_eq (by ring)
      have hBs : B * ‖s‖ ≤ df0 / 2 := by
        have hs_b : ‖s‖ ≤ df0 / (2 * B) := le_trans hs (min_le_right _ _)
        have := (le_div_iff₀ (by positivity : 0 < 2 * B)).mp hs_b
        linarith
      have htri := norm_add_le
        (evalV3 F (x₀ + dx) (y₀ + dy) (z₀ + dz) -
          (evalV3 F x₀ y₀ z₀ + evalV3Dx F x₀ y₀ z₀ * dx +
            evalV3Dy F x₀ y₀ z₀ * dy + evalV3Dz F x₀ y₀ z₀ * dz))
        (evalV3Dx F x₀ y₀ z₀ * (dx - s * vx) +
          evalV3Dy F x₀ y₀ z₀ * (dy - s * vy) + evalV3Dz F x₀ y₀ z₀ * (dz - s * vz))
      have hB_ge : (L_F * M + 3 * KF * (V + M) ^ 2) * ‖s‖ ^ 2 ≤ B * ‖s‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) (sq_nonneg ‖s‖)
      have hB_s2 : B * ‖s‖ ^ 2 ≤ (df0 / 2) * ‖s‖ := by
        have := mul_le_mul_of_nonneg_right hBs (norm_nonneg s)
        linarith [show B * ‖s‖ * ‖s‖ = B * ‖s‖ ^ 2 by ring]
      linarith
    have hF_low : (df0 / 2) * ‖s‖ ≤ ‖evalV3 F (x₀ + dx) (y₀ + dy) (z₀ + dz)‖ := by
      have := norm_sub_norm_le (linF * s) (linF * s - evalV3 F (x₀ + dx) (y₀ + dy) (z₀ + dz))
      rw [sub_sub_cancel, norm_sub_rev, norm_mul] at this
      linarith
    have hF_ne : evalV3 F (x₀ + dx) (y₀ + dy) (z₀ + dz) ≠ 0 :=
      norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hF_low)
    have hH_up : ‖evalV3 H (x₀ + dx) (y₀ + dy) (z₀ + dz)‖ ≤ C_num * ‖s‖ := by
      have hlin : ‖evalV3Dx H x₀ y₀ z₀ * dx + evalV3Dy H x₀ y₀ z₀ * dy + evalV3Dz H x₀ y₀ z₀ * dz‖ ≤
          L_H * (V + M) * ‖s‖ := by
        have ha := norm_add_le (evalV3Dx H x₀ y₀ z₀ * dx + evalV3Dy H x₀ y₀ z₀ * dy) (evalV3Dz H x₀ y₀ z₀ * dz)
        have hb := norm_add_le (evalV3Dx H x₀ y₀ z₀ * dx) (evalV3Dy H x₀ y₀ z₀ * dy)
        simp only [norm_mul] at ha hb
        have hx' := mul_le_mul_of_nonneg_left hbx (norm_nonneg (evalV3Dx H x₀ y₀ z₀))
        have hy' := mul_le_mul_of_nonneg_left hby (norm_nonneg (evalV3Dy H x₀ y₀ z₀))
        have hz' := mul_le_mul_of_nonneg_left hbz (norm_nonneg (evalV3Dz H x₀ y₀ z₀))
        have hposVM : 0 ≤ (V + M) * ‖s‖ := by positivity
        dsimp only [L_H]; linarith
      have hrem : KH * (‖dx‖ ^ 2 + ‖dy‖ ^ 2 + ‖dz‖ ^ 2) ≤ 3 * KH * (V + M) ^ 2 * ‖s‖ := by
        have h1 := mul_le_mul_of_nonneg_left hsq_sum hKH0
        have h2 := mul_le_mul_of_nonneg_left hs_sq (by positivity : 0 ≤ 3 * KH * (V + M) ^ 2)
        linarith
      have htri := norm_add_le
        (evalV3 H (x₀ + dx) (y₀ + dy) (z₀ + dz) -
          (evalV3 H x₀ y₀ z₀ + evalV3Dx H x₀ y₀ z₀ * dx +
            evalV3Dy H x₀ y₀ z₀ * dy + evalV3Dz H x₀ y₀ z₀ * dz))
        (evalV3Dx H x₀ y₀ z₀ * dx + evalV3Dy H x₀ y₀ z₀ * dy + evalV3Dz H x₀ y₀ z₀ * dz)
      have hrew : (evalV3 H (x₀ + dx) (y₀ + dy) (z₀ + dz) -
          (evalV3 H x₀ y₀ z₀ + evalV3Dx H x₀ y₀ z₀ * dx +
            evalV3Dy H x₀ y₀ z₀ * dy + evalV3Dz H x₀ y₀ z₀ * dz)) +
          (evalV3Dx H x₀ y₀ z₀ * dx + evalV3Dy H x₀ y₀ z₀ * dy + evalV3Dz H x₀ y₀ z₀ * dz) =
          evalV3 H (x₀ + dx) (y₀ + dy) (z₀ + dz) := by rw [hH0]; ring
      rw [hrew] at htri
      dsimp only [C_num]; linarith
    refine ⟨hF_ne, ?_⟩
    rw [norm_div]
    calc ‖evalV3 H (x₀ + dx) (y₀ + dy) (z₀ + dz)‖ / ‖evalV3 F (x₀ + dx) (y₀ + dy) (z₀ + dz)‖
        ≤ (C_num * ‖s‖) / ((df0 / 2) * ‖s‖) := by
          apply div_le_div₀ (by dsimp [C_num]; positivity) hH_up (by positivity) hF_low
      _ = 2 * C_num / df0 := by field_simp [hs_pos.ne']

/-- Under `RegularAtInf H F`, on every branch `(x, y)` of `qfPoly x y 1 = 0` with `‖y‖`
sufficiently large, `‖H(x,y,1) * M_i(x,y,1) / (F(x,y,1) * qfDx(x,y,1))‖ ≤ C / ‖y‖²`. -/
private lemma large_y_integrand_bound (H F : Fin 10 → ℂ) (hreg : RegularAtInf H F) (i : Fin 3) :
    ∃ (C R : ℝ), 100 ≤ R ∧ ∀ (y x : ℂ), R ≤ ‖y‖ → qfPoly x y 1 = 0 →
      evalV3 F x y 1 ≠ 0 ∧ qfDx x y 1 ≠ 0 ∧
      ‖(evalV3 H x y 1 * omegaNum i x y 1) / (evalV3 F x y 1 * qfDx x y 1)‖ ≤ C / ‖y‖ ^ 2 := by
  obtain ⟨C0, δ0, hδ0, _, hP0⟩ := evalV3_ratio_curve_bound H F 1 0 0 0 1 0 50 (by norm_num) (by
    rcases hreg.1 with h | ⟨h1, h2, h3⟩
    · exact Or.inl h
    · exact Or.inr ⟨h1, by simpa using h2, h3⟩)
  obtain ⟨C1, δ1, hδ1, _, hP1⟩ := evalV3_ratio_curve_bound H F 0 1 0 0 0 1 50 (by norm_num) (by
    rcases hreg.2.1 with h | ⟨h1, h2, h3⟩
    · exact Or.inl h
    · exact Or.inr ⟨h1, by simpa using h2, h3⟩)
  obtain ⟨C2, δ2, hδ2, _, hP2⟩ := evalV3_ratio_curve_bound H F 1 1 0 1 0 1 50 (by norm_num) (by
    rcases hreg.2.2 with h | ⟨h1, h2, h3⟩
    · exact Or.inl h
    · exact Or.inr ⟨h1, by simpa using h2, h3⟩)
  set R : ℝ := max 100 (max (1 / δ0) (max (1 / δ1) (1 / δ2)))
  set C : ℝ := 4 * (max (max C0 0) (max (max C1 0) (max C2 0)))
  refine ⟨C, R, le_max_left _ _, fun y x hy hQ => ?_⟩
  have hy100 : 100 ≤ ‖y‖ := le_trans (le_max_left _ _) hy
  have hy_pos : 0 < ‖y‖ := by linarith
  have hy_ne : y ≠ 0 := norm_pos_iff.mp hy_pos
  have hs_pos : 0 < ‖y⁻¹‖ := by rw [norm_inv]; positivity
  have hs0 : ‖y⁻¹‖ ≤ δ0 := by
    rw [norm_inv]
    have : 1 / δ0 ≤ ‖y‖ := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hy)
    exact (inv_le_iff_one_le_mul₀ hy_pos).mpr ((div_le_iff₀ hδ0).mp this |>.trans_eq (mul_comm _ _))
  have hs1 : ‖y⁻¹‖ ≤ δ1 := by
    rw [norm_inv]
    have : 1 / δ1 ≤ ‖y‖ := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hy))
    exact (inv_le_iff_one_le_mul₀ hy_pos).mpr ((div_le_iff₀ hδ1).mp this |>.trans_eq (mul_comm _ _))
  have hs2 : ‖y⁻¹‖ ≤ δ2 := by
    rw [norm_inv]
    have : 1 / δ2 ≤ ‖y‖ := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hy))
    exact (inv_le_iff_one_le_mul₀ hy_pos).mpr ((div_le_iff₀ hδ2).mp this |>.trans_eq (mul_comm _ _))
  rcases large_y_branch_classification hy100 hQ with hb1 | hb2 | hb3
  · -- Branch 1: near P₁ = (0, 1, 0), rescale by y⁻¹
    have hdx : ‖x / y - y⁻¹ * 0‖ ≤ 50 * ‖y⁻¹‖ ^ 2 := by
      rw [mul_zero, sub_zero, norm_div, norm_inv, inv_pow, div_eq_mul_inv]
      have : ‖x‖ * ‖y‖⁻¹ ≤ (30 / ‖y‖) * ‖y‖⁻¹ := mul_le_mul_of_nonneg_right hb1 (by positivity)
      have hrew : (30 / ‖y‖) * ‖y‖⁻¹ = 30 * (‖y‖ ^ 2)⁻¹ := by field_simp [hy_pos.ne']
      linarith [show 0 ≤ (‖y‖ ^ 2)⁻¹ by positivity]
    obtain ⟨hF_sc, hrat⟩ := hP1 y⁻¹ (x / y) 0 y⁻¹ hs_pos hs1 hdx (by simp) (by simp)
    have hsc_F : evalV3 F (0 + x / y) (1 + 0) (0 + y⁻¹) = (y⁻¹) ^ 3 * evalV3 F x y 1 := by
      have ha : 0 + x / y = y⁻¹ * x := by field_simp [hy_ne]; ring
      have hb : (1 + 0 : ℂ) = y⁻¹ * y := by field_simp [hy_ne]; ring
      have hc : 0 + y⁻¹ = y⁻¹ * 1 := by ring
      rw [ha, hb, hc, evalV3_homog]
    have hsc_H : evalV3 H (0 + x / y) (1 + 0) (0 + y⁻¹) = (y⁻¹) ^ 3 * evalV3 H x y 1 := by
      have ha : 0 + x / y = y⁻¹ * x := by field_simp [hy_ne]; ring
      have hb : (1 + 0 : ℂ) = y⁻¹ * y := by field_simp [hy_ne]; ring
      have hc : 0 + y⁻¹ = y⁻¹ * 1 := by ring
      rw [ha, hb, hc, evalV3_homog]
    have hF_ne : evalV3 F x y 1 ≠ 0 := fun h0 => hF_sc (by rw [hsc_F, h0, mul_zero])
    have hrat' : ‖evalV3 H x y 1 / evalV3 F x y 1‖ ≤ C1 := by
      rw [hsc_H, hsc_F, mul_div_mul_left _ _ (pow_ne_zero 3 (inv_ne_zero hy_ne))] at hrat
      exact hrat
    have hdq : ‖y‖ ^ 3 / 2 ≤ ‖qfDx x y 1‖ := by
      have hrew : qfDx x y 1 = y ^ 3 + (3 * x ^ 2 - 2 * y ^ 2 * x - 6 * x + 2 * y + 1) := by
        unfold qfDx; ring
      rw [hrew]
      have hx1 : ‖x‖ ≤ 1 := le_trans hb1 (by rw [div_le_iff₀ hy_pos]; linarith)
      have htail : ‖3 * x ^ 2 - 2 * y ^ 2 * x - 6 * x + 2 * y + 1‖ ≤ ‖y‖ ^ 3 / 2 := by
        have ht1 := norm_add_le (3 * x ^ 2 - 2 * y ^ 2 * x - 6 * x + 2 * y) 1
        have ht2 := norm_add_le (3 * x ^ 2 - 2 * y ^ 2 * x - 6 * x) (2 * y)
        have ht3 := norm_sub_le (3 * x ^ 2 - 2 * y ^ 2 * x) (6 * x)
        have ht4 := norm_sub_le (3 * x ^ 2) (2 * y ^ 2 * x)
        simp only [norm_mul, norm_pow, norm_one, Complex.norm_ofNat] at ht1 ht2 ht3 ht4
        have hxy : ‖y‖ ^ 2 * ‖x‖ ≤ 30 * ‖y‖ := by
          have := mul_le_mul_of_nonneg_left hb1 (sq_nonneg ‖y‖)
          have hr : ‖y‖ ^ 2 * (30 / ‖y‖) = 30 * ‖y‖ := by field_simp [hy_pos.ne']
          linarith
        have hx2 : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
        have hy3 : 1000 * ‖y‖ ≤ ‖y‖ ^ 3 := by nlinarith [sq_nonneg ‖y‖]
        linarith
      have hrev := norm_sub_norm_le (y ^ 3) (-(3 * x ^ 2 - 2 * y ^ 2 * x - 6 * x + 2 * y + 1))
      rw [sub_neg_eq_add, norm_neg, norm_pow] at hrev
      linarith
    have hdq_ne : qfDx x y 1 ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hdq)
    have hM_le : ‖omegaNum i x y 1‖ ≤ ‖y‖ := by
      fin_cases i
      · simp only [omegaNum]; exact le_trans hb1 (by rw [div_le_iff₀ hy_pos]; nlinarith)
      · simp only [omegaNum]; exact le_rfl
      · simp only [omegaNum, norm_one]; linarith
    refine ⟨hF_ne, hdq_ne, ?_⟩
    rw [show (evalV3 H x y 1 * omegaNum i x y 1) / (evalV3 F x y 1 * qfDx x y 1) =
        (evalV3 H x y 1 / evalV3 F x y 1) * (omegaNum i x y 1 / qfDx x y 1) by ring,
      norm_mul]
    have h1 : ‖omegaNum i x y 1 / qfDx x y 1‖ ≤ 2 / ‖y‖ ^ 2 := by
      rw [norm_div]
      calc ‖omegaNum i x y 1‖ / ‖qfDx x y 1‖ ≤ ‖y‖ / (‖y‖ ^ 3 / 2) :=
            div_le_div₀ (by positivity) hM_le (by positivity) hdq
        _ = 2 / ‖y‖ ^ 2 := by field_simp [hy_pos.ne']
    have hC1 : max C1 0 * 2 ≤ C := by dsimp [C]; linarith [le_max_left (max C1 0) (max C2 0), le_max_right (max C0 0) (max (max C1 0) (max C2 0)), le_max_right C1 0]
    calc ‖evalV3 H x y 1 / evalV3 F x y 1‖ * ‖omegaNum i x y 1 / qfDx x y 1‖
        ≤ max C1 0 * (2 / ‖y‖ ^ 2) := mul_le_mul (le_trans hrat' (le_max_left _ _)) h1 (norm_nonneg _) (le_max_right _ _)
      _ = (max C1 0 * 2) / ‖y‖ ^ 2 := by ring
      _ ≤ C / ‖y‖ ^ 2 := div_le_div_of_nonneg_right hC1 (by positivity)
  · -- Branch 2: near P₂ = (1, 1, 0), rescale by y⁻¹
    have hdx : ‖(x / y - 1) - y⁻¹ * 1‖ ≤ 50 * ‖y⁻¹‖ ^ 2 := by
      have hrew : (x / y - 1) - y⁻¹ * 1 = (x - (y + 1)) / y := by field_simp [hy_ne]; ring
      rw [hrew, norm_div, norm_inv, inv_pow, div_eq_mul_inv]
      have : ‖x - (y + 1)‖ * ‖y‖⁻¹ ≤ (30 / ‖y‖) * ‖y‖⁻¹ := mul_le_mul_of_nonneg_right hb2 (by positivity)
      have hr : (30 / ‖y‖) * ‖y‖⁻¹ = 30 * (‖y‖ ^ 2)⁻¹ := by field_simp [hy_pos.ne']
      linarith [show 0 ≤ (‖y‖ ^ 2)⁻¹ by positivity]
    obtain ⟨hF_sc, hrat⟩ := hP2 y⁻¹ (x / y - 1) 0 y⁻¹ hs_pos hs2 hdx (by simp) (by simp)
    have hsc_F : evalV3 F (1 + (x / y - 1)) (1 + 0) (0 + y⁻¹) = (y⁻¹) ^ 3 * evalV3 F x y 1 := by
      have ha : 1 + (x / y - 1) = y⁻¹ * x := by field_simp [hy_ne]; ring
      have hb : (1 + 0 : ℂ) = y⁻¹ * y := by field_simp [hy_ne]; ring
      have hc : 0 + y⁻¹ = y⁻¹ * 1 := by ring
      rw [ha, hb, hc, evalV3_homog]
    have hsc_H : evalV3 H (1 + (x / y - 1)) (1 + 0) (0 + y⁻¹) = (y⁻¹) ^ 3 * evalV3 H x y 1 := by
      have ha : 1 + (x / y - 1) = y⁻¹ * x := by field_simp [hy_ne]; ring
      have hb : (1 + 0 : ℂ) = y⁻¹ * y := by field_simp [hy_ne]; ring
      have hc : 0 + y⁻¹ = y⁻¹ * 1 := by ring
      rw [ha, hb, hc, evalV3_homog]
    have hF_ne : evalV3 F x y 1 ≠ 0 := fun h0 => hF_sc (by rw [hsc_F, h0, mul_zero])
    have hrat' : ‖evalV3 H x y 1 / evalV3 F x y 1‖ ≤ C2 := by
      rw [hsc_H, hsc_F, mul_div_mul_left _ _ (pow_ne_zero 3 (inv_ne_zero hy_ne))] at hrat
      exact hrat
    set e : ℂ := x - (y + 1)
    have he1 : ‖e‖ ≤ 1 := le_trans hb2 (by rw [div_le_iff₀ hy_pos]; linarith)
    have hdq : ‖y‖ ^ 3 / 2 ≤ ‖qfDx x y 1‖ := by
      have hx_eq : x = y + 1 + e := by dsimp [e]; ring
      have hrew : qfDx x y 1 = (-y ^ 3) +
          (y ^ 2 + 2 * y - 2 + (-2 * y ^ 2 + 6 * y) * e + 3 * e ^ 2) := by
        rw [hx_eq]; unfold qfDx; ring
      rw [hrew]
      have htail : ‖y ^ 2 + 2 * y - 2 + (-2 * y ^ 2 + 6 * y) * e + 3 * e ^ 2‖ ≤ ‖y‖ ^ 3 / 2 := by
        have ht1 := norm_add_le (y ^ 2 + 2 * y - 2 + (-2 * y ^ 2 + 6 * y) * e) (3 * e ^ 2)
        have ht2 := norm_add_le (y ^ 2 + 2 * y - 2) ((-2 * y ^ 2 + 6 * y) * e)
        have ht3 := norm_sub_le (y ^ 2 + 2 * y) 2
        have ht4 := norm_add_le (y ^ 2) (2 * y)
        have ht5 := norm_add_le (-2 * y ^ 2) (6 * y)
        simp only [norm_mul, norm_pow, norm_neg, Complex.norm_ofNat] at ht1 ht2 ht3 ht4 ht5
        nlinarith [sq_nonneg ‖e‖, norm_nonneg e]
      have hrev := norm_sub_norm_le (-y ^ 3) (-(y ^ 2 + 2 * y - 2 + (-2 * y ^ 2 + 6 * y) * e + 3 * e ^ 2))
      rw [sub_neg_eq_add, norm_neg, norm_neg, norm_pow] at hrev
      linarith
    have hdq_ne : qfDx x y 1 ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hdq)
    have hM_le : ‖omegaNum i x y 1‖ ≤ 2 * ‖y‖ := by
      fin_cases i
      · simp only [omegaNum]
        have hx_eq : x = (y + 1) + e := by dsimp [e]; ring
        rw [hx_eq]
        have ha := norm_add_le (y + 1) e
        have hb := norm_add_le y 1
        simp only [norm_one] at hb
        linarith
      · simp only [omegaNum]; linarith
      · simp only [omegaNum, norm_one]; linarith
    refine ⟨hF_ne, hdq_ne, ?_⟩
    rw [show (evalV3 H x y 1 * omegaNum i x y 1) / (evalV3 F x y 1 * qfDx x y 1) =
        (evalV3 H x y 1 / evalV3 F x y 1) * (omegaNum i x y 1 / qfDx x y 1) by ring,
      norm_mul]
    have h1 : ‖omegaNum i x y 1 / qfDx x y 1‖ ≤ 4 / ‖y‖ ^ 2 := by
      rw [norm_div]
      calc ‖omegaNum i x y 1‖ / ‖qfDx x y 1‖ ≤ (2 * ‖y‖) / (‖y‖ ^ 3 / 2) :=
            div_le_div₀ (by positivity) hM_le (by positivity) hdq
        _ = 4 / ‖y‖ ^ 2 := by field_simp [hy_pos.ne']; ring
    have hC2 : max C2 0 * 4 ≤ C := by dsimp [C]; linarith [le_max_right (max C1 0) (max C2 0), le_max_right (max C0 0) (max (max C1 0) (max C2 0)), le_max_right C2 0]
    calc ‖evalV3 H x y 1 / evalV3 F x y 1‖ * ‖omegaNum i x y 1 / qfDx x y 1‖
        ≤ max C2 0 * (4 / ‖y‖ ^ 2) := mul_le_mul (le_trans hrat' (le_max_left _ _)) h1 (norm_nonneg _) (le_max_right _ _)
      _ = (max C2 0 * 4) / ‖y‖ ^ 2 := by ring
      _ ≤ C / ‖y‖ ^ 2 := div_le_div_of_nonneg_right hC2 (by positivity)
  · -- Branch 3: near P₀ = (1, 0, 0), rescale by x⁻¹
    set e : ℂ := x - (y ^ 2 - y + 2)
    have he1 : ‖e‖ ≤ 1 := le_trans hb3 (by rw [div_le_iff₀ hy_pos]; linarith)
    have hx_eq : x = y ^ 2 - y + 2 + e := by dsimp [e]; ring
    have hx_low : ‖y‖ ^ 2 / 2 ≤ ‖x‖ := by
      have ht : ‖-y + 2 + e‖ ≤ ‖y‖ ^ 2 / 2 := by
        have h1 := norm_add_le (-y + 2) e
        have h2 := norm_add_le (-y) 2
        simp only [norm_neg, Complex.norm_ofNat] at h2
        nlinarith
      have hrev := norm_sub_norm_le (y ^ 2) (-(-y + 2 + e))
      rw [sub_neg_eq_add, norm_neg, norm_pow] at hrev
      have hrew : y ^ 2 + (-y + 2 + e) = x := by rw [hx_eq]; ring
      rw [hrew] at hrev; linarith
    have hx_ne : x ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hx_low)
    have hdy : ‖y / x - y⁻¹ * 1‖ ≤ 50 * ‖y⁻¹‖ ^ 2 := by
      have hnum : y ^ 2 - x = y - 2 - e := by rw [hx_eq]; ring
      have hrew : y / x - y⁻¹ * 1 = (y - 2 - e) / (y * x) := by
        field_simp [hy_ne, hx_ne]; linear_combination hnum
      rw [hrew, norm_div, norm_mul, norm_inv, inv_pow]
      have hnum_le : ‖y - 2 - e‖ ≤ 2 * ‖y‖ := by
        have h1 := norm_sub_le (y - 2) e
        have h2 := norm_sub_le y 2
        simp only [Complex.norm_ofNat] at h2; linarith
      calc ‖y - 2 - e‖ / (‖y‖ * ‖x‖) ≤ (2 * ‖y‖) / (‖y‖ * (‖y‖ ^ 2 / 2)) :=
            div_le_div₀ (by positivity) hnum_le (by positivity) (mul_le_mul_of_nonneg_left hx_low hy_pos.le)
        _ = 4 * (‖y‖ ^ 2)⁻¹ := by field_simp [hy_pos.ne']; ring
        _ ≤ 50 * (‖y‖ ^ 2)⁻¹ := by nlinarith [show 0 ≤ (‖y‖ ^ 2)⁻¹ by positivity]
    have hdz : ‖x⁻¹ - y⁻¹ * 0‖ ≤ 50 * ‖y⁻¹‖ ^ 2 := by
      rw [mul_zero, sub_zero, norm_inv, norm_inv, inv_pow]
      calc ‖x‖⁻¹ ≤ (‖y‖ ^ 2 / 2)⁻¹ := inv_anti₀ (by positivity) hx_low
        _ = 2 * (‖y‖ ^ 2)⁻¹ := by field_simp [hy_pos.ne']
        _ ≤ 50 * (‖y‖ ^ 2)⁻¹ := by nlinarith [show 0 ≤ (‖y‖ ^ 2)⁻¹ by positivity]
    obtain ⟨hF_sc, hrat⟩ := hP0 y⁻¹ 0 (y / x) x⁻¹ hs_pos hs0 (by simp) hdy hdz
    have hsc_F : evalV3 F (1 + 0) (0 + y / x) (0 + x⁻¹) = (x⁻¹) ^ 3 * evalV3 F x y 1 := by
      have ha : (1 + 0 : ℂ) = x⁻¹ * x := by field_simp [hx_ne]; ring
      have hb : 0 + y / x = x⁻¹ * y := by field_simp [hx_ne]; ring
      have hc : 0 + x⁻¹ = x⁻¹ * 1 := by ring
      rw [ha, hb, hc, evalV3_homog]
    have hsc_H : evalV3 H (1 + 0) (0 + y / x) (0 + x⁻¹) = (x⁻¹) ^ 3 * evalV3 H x y 1 := by
      have ha : (1 + 0 : ℂ) = x⁻¹ * x := by field_simp [hx_ne]; ring
      have hb : 0 + y / x = x⁻¹ * y := by field_simp [hx_ne]; ring
      have hc : 0 + x⁻¹ = x⁻¹ * 1 := by ring
      rw [ha, hb, hc, evalV3_homog]
    have hF_ne : evalV3 F x y 1 ≠ 0 := fun h0 => hF_sc (by rw [hsc_F, h0, mul_zero])
    have hrat' : ‖evalV3 H x y 1 / evalV3 F x y 1‖ ≤ C0 := by
      rw [hsc_H, hsc_F, mul_div_mul_left _ _ (pow_ne_zero 3 (inv_ne_zero hx_ne))] at hrat
      exact hrat
    have hdq : ‖y‖ ^ 4 / 2 ≤ ‖qfDx x y 1‖ := by
      have hrew : qfDx x y 1 = y ^ 4 +
          (-3 * y ^ 3 + 5 * y ^ 2 - 4 * y + 1 + (4 * y ^ 2 - 6 * y + 6) * e + 3 * e ^ 2) := by
        rw [hx_eq]; unfold qfDx; ring
      rw [hrew]
      have htail : ‖-3 * y ^ 3 + 5 * y ^ 2 - 4 * y + 1 + (4 * y ^ 2 - 6 * y + 6) * e + 3 * e ^ 2‖ ≤
          ‖y‖ ^ 4 / 2 := by
        have ht1 := norm_add_le (-3 * y ^ 3 + 5 * y ^ 2 - 4 * y + 1 + (4 * y ^ 2 - 6 * y + 6) * e) (3 * e ^ 2)
        have ht2 := norm_add_le (-3 * y ^ 3 + 5 * y ^ 2 - 4 * y + 1) ((4 * y ^ 2 - 6 * y + 6) * e)
        have ht3 := norm_add_le (-3 * y ^ 3 + 5 * y ^ 2 - 4 * y) 1
        have ht4 := norm_sub_le (-3 * y ^ 3 + 5 * y ^ 2) (4 * y)
        have ht5 := norm_add_le (-3 * y ^ 3) (5 * y ^ 2)
        have ht6 := norm_add_le (4 * y ^ 2 - 6 * y) 6
        have ht7 := norm_sub_le (4 * y ^ 2) (6 * y)
        simp only [norm_mul, norm_pow, norm_one, norm_neg, Complex.norm_ofNat] at ht1 ht2 ht3 ht4 ht5 ht6 ht7
        nlinarith [sq_nonneg ‖e‖, norm_nonneg e, pow_nonneg hy_pos.le 3]
      have hrev := norm_sub_norm_le (y ^ 4)
        (-(-3 * y ^ 3 + 5 * y ^ 2 - 4 * y + 1 + (4 * y ^ 2 - 6 * y + 6) * e + 3 * e ^ 2))
      rw [sub_neg_eq_add, norm_neg, norm_pow] at hrev
      linarith
    have hdq_ne : qfDx x y 1 ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hdq)
    have hM_le : ‖omegaNum i x y 1‖ ≤ 2 * ‖y‖ ^ 2 := by
      fin_cases i
      · simp only [omegaNum]; rw [hx_eq]
        have h1 := norm_add_le (y ^ 2 - y + 2) e
        have h2 := norm_add_le (y ^ 2 - y) 2
        have h3 := norm_sub_le (y ^ 2) y
        simp only [Complex.norm_ofNat, norm_pow] at h2 h3
        nlinarith
      · simp only [omegaNum]; nlinarith
      · simp only [omegaNum, norm_one]; nlinarith
    refine ⟨hF_ne, hdq_ne, ?_⟩
    rw [show (evalV3 H x y 1 * omegaNum i x y 1) / (evalV3 F x y 1 * qfDx x y 1) =
        (evalV3 H x y 1 / evalV3 F x y 1) * (omegaNum i x y 1 / qfDx x y 1) by ring,
      norm_mul]
    have h1 : ‖omegaNum i x y 1 / qfDx x y 1‖ ≤ 4 / ‖y‖ ^ 2 := by
      rw [norm_div]
      calc ‖omegaNum i x y 1‖ / ‖qfDx x y 1‖ ≤ (2 * ‖y‖ ^ 2) / (‖y‖ ^ 4 / 2) :=
            div_le_div₀ (by positivity) hM_le (by positivity) hdq
        _ = 4 / ‖y‖ ^ 2 := by field_simp [hy_pos.ne']; ring
    have hC0 : max C0 0 * 4 ≤ C := by dsimp [C]; linarith [le_max_left (max C0 0) (max (max C1 0) (max C2 0)), le_max_right C0 0]
    calc ‖evalV3 H x y 1 / evalV3 F x y 1‖ * ‖omegaNum i x y 1 / qfDx x y 1‖
        ≤ max C0 0 * (4 / ‖y‖ ^ 2) := mul_le_mul (le_trans hrat' (le_max_left _ _)) h1 (norm_nonneg _) (le_max_right _ _)
      _ = (max C0 0 * 4) / ‖y‖ ^ 2 := by ring
      _ ≤ C / ‖y‖ ^ 2 := div_le_div_of_nonneg_right hC0 (by positivity)

/-! ## 5. Exact Global Residue Theorem & Abel Differentiation on `Q_f(ℂ)` -/

/-- The monic cubic `Q_f(X, y, 1) ∈ ℂ[X]` at fixed `y : ℂ`. -/
noncomputable def qfAtY (y : ℂ) : ℂ[X] :=
  (Stage2.qfPolyY ℂ).map (Polynomial.evalRingHom y)

lemma qfAtY_monic (y : ℂ) : (qfAtY y).Monic :=
  (Stage2.qfPolyY_monic ℂ).map _

lemma qfAtY_natDegree (y : ℂ) : (qfAtY y).natDegree = 3 := by
  rw [qfAtY, (Stage2.qfPolyY_monic ℂ).natDegree_map, Stage2.qfPolyY_natDegree]

lemma qfAtY_eval (x y : ℂ) : (qfAtY y).eval x = qfPoly x y 1 := by
  simp only [qfAtY, Stage2.qfPolyY, qfPoly, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_add,
    Polynomial.eval_sub, Polynomial.eval_neg, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat,
    Polynomial.coe_evalRingHom]
  ring

lemma qfAtY_deriv_eval (x y : ℂ) : (qfAtY y).derivative.eval x = qfDx x y 1 := by
  simp only [qfAtY, Stage2.qfPolyY, qfDx, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, Polynomial.derivative_add,
    Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_pow,
    Polynomial.derivative_X, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_neg,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_zero, Polynomial.eval_one, Polynomial.eval_ofNat,
    Polynomial.coe_evalRingHom, zero_mul, zero_add]
  ring

/-- Splitting a monic cubic `qfAtY y` into `(X - r₀)(X - r₁)(X - r₂)` over `ℂ`. -/
lemma qfAtY_exists_roots (y : ℂ) :
    ∃ r₀ r₁ r₂ : ℂ,
      qfAtY y = (Polynomial.X - Polynomial.C r₀) * (Polynomial.X - Polynomial.C r₁) *
        (Polynomial.X - Polynomial.C r₂) ∧
      -(r₀ + r₁ + r₂) = -y ^ 2 - 3 ∧
      r₀ * r₁ + r₀ * r₂ + r₁ * r₂ = y ^ 3 + 2 * y + 1 ∧
      -(r₀ * r₁ * r₂) = y ^ 2 - 3 * y + 1 := by
  have hsp := Polynomial.Splits.eq_prod_roots (IsAlgClosed.splits (qfAtY y))
  rw [(qfAtY_monic y).leadingCoeff, map_one, one_mul] at hsp
  have hcard : (qfAtY y).roots.card = 3 := by
    rw [← Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits _), qfAtY_natDegree]
  obtain ⟨r₀, hr₀⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < (qfAtY y).roots.card)
  set s₁ := (qfAtY y).roots.erase r₀
  have hs₁ : (qfAtY y).roots = r₀ ::ₘ s₁ := (Multiset.cons_erase hr₀).symm
  have hc₁ : s₁.card = 2 := by rw [hs₁, Multiset.card_cons] at hcard; omega
  obtain ⟨r₁, hr₁⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < s₁.card)
  set s₂ := s₁.erase r₁
  have hs₂ : s₁ = r₁ ::ₘ s₂ := (Multiset.cons_erase hr₁).symm
  have hc₂ : s₂.card = 1 := by rw [hs₂, Multiset.card_cons] at hc₁; omega
  obtain ⟨r₂, hr₂⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < s₂.card)
  set s₃ := s₂.erase r₂
  have hs₃ : s₂ = r₂ ::ₘ s₃ := (Multiset.cons_erase hr₂).symm
  have hs₃0 : s₃ = 0 := Multiset.card_eq_zero.mp (by rw [hs₃, Multiset.card_cons] at hc₂; omega)
  have hroots : (qfAtY y).roots = {r₀, r₁, r₂} := by
    rw [hs₁, hs₂, hs₃, hs₃0]; rfl
  rw [hroots] at hsp
  have hfac : qfAtY y = (Polynomial.X - Polynomial.C r₀) * (Polynomial.X - Polynomial.C r₁) *
      (Polynomial.X - Polynomial.C r₂) := by
    simpa [mul_assoc] using hsp
  have hval : ∀ x : ℂ, x ^ 3 + (-y ^ 2 - 3) * x ^ 2 + (y ^ 3 + 2 * y + 1) * x + (y ^ 2 - 3 * y + 1) =
      x ^ 3 + (-(r₀ + r₁ + r₂)) * x ^ 2 + (r₀ * r₁ + r₀ * r₂ + r₁ * r₂) * x + (-(r₀ * r₁ * r₂)) := by
    intro x
    have h1 := qfAtY_eval x y
    rw [hfac] at h1
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h1
    unfold qfPoly at h1
    linear_combination -h1
  have h0 := hval 0
  have h1 := hval 1
  have hm1 := hval (-1)
  refine ⟨r₀, r₁, r₂, hfac, ?_, ?_, ?_⟩
  · linear_combination -(h1 + hm1) / 2 + h0
  · linear_combination -(h1 - hm1) / 2
  · linear_combination -h0

lemma hasFDerivAt_qf_z1_yx' (p : ℂ × ℂ) :
    HasFDerivAt (fun q : ℂ × ℂ => qfPoly q.2 q.1 1)
      (qfDy p.2 p.1 1 • ContinuousLinearMap.fst ℂ ℂ ℂ +
       qfDx p.2 p.1 1 • ContinuousLinearMap.snd ℂ ℂ ℂ) p := by
  unfold qfPoly qfDy qfDx
  simp only [one_pow, mul_one]
  have h1 : HasFDerivAt (fun q : ℂ × ℂ => q.1) (ContinuousLinearMap.fst ℂ ℂ ℂ) p := hasFDerivAt_fst
  have h2 : HasFDerivAt (fun q : ℂ × ℂ => q.2) (ContinuousLinearMap.snd ℂ ℂ ℂ) p := hasFDerivAt_snd
  have hd := (((((((((h2.pow 3).sub ((h2.pow 2).mul (h1.pow 2))).sub
    ((hasFDerivAt_const (3 : ℂ) p).mul (h2.pow 2))).add
    (h2.mul (h1.pow 3))).add
    (((hasFDerivAt_const (2 : ℂ) p).mul h2).mul h1)).add
    h2).add
    (h1.pow 2)).sub
    ((hasFDerivAt_const (3 : ℂ) p).mul h1)).add
    (hasFDerivAt_const (1 : ℂ) p))
  convert hd using 1
  ext
  · simp; ring
  · simp; ring

set_option maxHeartbeats 600000 in
/-- **Global Residue Theorem for `(H / F) · ω_i` on `Q_f(ℂ)`**:
Suppose `H, F` are homogeneous cubics satisfying `RegularAtInf H F`, and `Z : Fin m → ℂ × ℂ`
lists all affine zeros `(x_j, y_j)` of `F` on `Q_f(x, y, 1) = 0`, all simple with `qfDx(Z_j) ≠ 0`
and pairwise distinct `y_j` (and no branch point of `y` at any `y_j`). Then for every `i : Fin 3`:
`∑ j : Fin m, (H(Z_j) * M_i(Z_j)) / (qfDx(Z_j) * dF_dy(Z_j)) = 0`! -/
theorem cubic_global_residue_zero (H F : Fin 10 → ℂ) (hreg : RegularAtInf H F)
    {m : ℕ} (Z : Fin m → ℂ × ℂ)
    (hQ : ∀ j, qfPoly (Z j).1 (Z j).2 1 = 0)
    (hF : ∀ j, evalV3 F (Z j).1 (Z j).2 1 = 0)
    (hDx : ∀ j, qfDx (Z j).1 (Z j).2 1 ≠ 0)
    (hSimple : ∀ j, evalV3Dy F (Z j).1 (Z j).2 1 -
      evalV3Dx F (Z j).1 (Z j).2 1 * (qfDy (Z j).1 (Z j).2 1 / qfDx (Z j).1 (Z j).2 1) ≠ 0)
    (hInjY : Function.Injective (fun j => (Z j).2))
    (hAll : ∀ x y : ℂ, qfPoly x y 1 = 0 → evalV3 F x y 1 = 0 → ∃ j, (Z j) = (x, y))
    (hUnram : ∀ (j : Fin m) (x : ℂ), qfPoly x (Z j).2 1 = 0 → qfDx x (Z j).2 1 ≠ 0)
    (i : Fin 3) :
    ∑ j : Fin m,
      (evalV3 H (Z j).1 (Z j).2 1 * omegaNum i (Z j).1 (Z j).2 1) /
      (qfDx (Z j).1 (Z j).2 1 *
        (evalV3Dy F (Z j).1 (Z j).2 1 -
          evalV3Dx F (Z j).1 (Z j).2 1 * (qfDy (Z j).1 (Z j).2 1 / qfDx (Z j).1 (Z j).2 1))) = 0 := by
  -- Build the 3×3 multiplication matrix M_F over ℂ[Y] for F(X, Y, 1) mod qfPolyY ℂ
  let F_red : (ℂ[X])[X] := Polynomial.modByMonic (evalV3PolyY F) (Stage2.qfPolyY ℂ)
  let a₂ : ℂ[X] := -Polynomial.X ^ 2 - 3
  let a₁ : ℂ[X] := Polynomial.X ^ 3 + 2 * Polynomial.X + 1
  let a₀ : ℂ[X] := Polynomial.X ^ 2 - 3 * Polynomial.X + 1
  let M_F : Matrix (Fin 3) (Fin 3) ℂ[X] :=
    mulMatCubic a₂ a₁ a₀ (F_red.coeff 0) (F_red.coeff 1) (F_red.coeff 2)
  let D : ℂ[X] := M_F.det
  let u_adj : Fin 3 → ℂ[X] := M_F.adjugate.mulVec ![1, 0, 0]
  let A_poly : (ℂ[X])[X] :=
    Polynomial.C (u_adj 0) + Polynomial.C (u_adj 1) * Polynomial.X +
    Polynomial.C (u_adj 2) * Polynomial.X ^ 2
  let Q_red : (ℂ[X])[X] :=
    Polynomial.modByMonic (evalV3PolyY H * omegaNumPolyY i * A_poly) (Stage2.qfPolyY ℂ)
  let p_i : ℂ[X] := Q_red.coeff 2
  -- Helper: evaluation of F_red at any root (x, y) of Q_f equals evalV3 F x y 1!
  have hF_red_eval : ∀ x y : ℂ, qfPoly x y 1 = 0 →
      (F_red.coeff 0).eval y + (F_red.coeff 1).eval y * x + (F_red.coeff 2).eval y * x ^ 2 =
        evalV3 F x y 1 := by
    intro x y hQxy
    have hdeg_lt : F_red.degree < (Stage2.qfPolyY ℂ).degree :=
      Polynomial.degree_modByMonic_lt _ (Stage2.qfPolyY_monic ℂ)
    have hnat_lt : F_red.natDegree < 3 := by
      by_cases h0 : F_red = 0
      · simp [h0]
      · rw [Polynomial.degree_eq_natDegree h0,
          Polynomial.degree_eq_natDegree (Stage2.qfPolyY_monic ℂ).ne_zero,
          Stage2.qfPolyY_natDegree] at hdeg_lt
        exact WithBot.coe_lt_coe.mp hdeg_lt
    have hdiv := Polynomial.modByMonic_add_div (evalV3PolyY F) (Stage2.qfPolyY ℂ)
    have hev := congrArg (fun P : (ℂ[X])[X] => (P.map (Polynomial.evalRingHom y)).eval x) hdiv
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.eval_add, Polynomial.eval_mul,
      evalV3PolyY_eval] at hev
    have hq0 : ((Stage2.qfPolyY ℂ).map (Polynomial.evalRingHom y)).eval x = 0 := by
      change (qfAtY y).eval x = 0; rw [qfAtY_eval, hQxy]
    rw [hq0, zero_mul, add_zero] at hev
    have hF_sum : (F_red.map (Polynomial.evalRingHom y)).eval x =
        (F_red.coeff 0).eval y + (F_red.coeff 1).eval y * x + (F_red.coeff 2).eval y * x ^ 2 := by
      rw [Polynomial.eval_eq_sum_range' (n := 3) (by
        calc (F_red.map (Polynomial.evalRingHom y)).natDegree ≤ F_red.natDegree := Polynomial.natDegree_map_le
          _ < 3 := hnat_lt)]
      simp [Finset.sum_range_succ, Polynomial.coeff_map]
    rw [← hF_sum, hev]
  -- Helper: D.eval y = F(r₀, y, 1) * F(r₁, y, 1) * F(r₂, y, 1) for ALL y : ℂ!
  have hD_eval_roots : ∀ y r₀ r₁ r₂ : ℂ,
      qfAtY y = (Polynomial.X - Polynomial.C r₀) * (Polynomial.X - Polynomial.C r₁) *
        (Polynomial.X - Polynomial.C r₂) →
      -(r₀ + r₁ + r₂) = -y ^ 2 - 3 →
      r₀ * r₁ + r₀ * r₂ + r₁ * r₂ = y ^ 3 + 2 * y + 1 →
      -(r₀ * r₁ * r₂) = y ^ 2 - 3 * y + 1 →
      D.eval y = evalV3 F r₀ y 1 * evalV3 F r₁ y 1 * evalV3 F r₂ y 1 := by
    intro y r₀ r₁ r₂ hfac ha2 ha1 ha0
    have hQr0 : qfPoly r₀ y 1 = 0 := by rw [← qfAtY_eval, hfac]; simp
    have hQr1 : qfPoly r₁ y 1 = 0 := by rw [← qfAtY_eval, hfac]; simp
    have hQr2 : qfPoly r₂ y 1 = 0 := by rw [← qfAtY_eval, hfac]; simp
    have hdet_map : D.eval y = (M_F.map (Polynomial.evalRingHom y)).det := by
      dsimp only [D]; exact RingHom.map_det (Polynomial.evalRingHom y) M_F
    rw [hdet_map]
    dsimp only [M_F]
    rw [mulMatCubic_map]
    have ea2 : Polynomial.evalRingHom y a₂ = -(r₀ + r₁ + r₂) := by
      simp [a₂, ha2]
    have ea1 : Polynomial.evalRingHom y a₁ = r₀ * r₁ + r₀ * r₂ + r₁ * r₂ := by
      simp [a₁, ha1]
    have ea0 : Polynomial.evalRingHom y a₀ = -(r₀ * r₁ * r₂) := by
      simp [a₀, ha0]
    rw [ea2, ea1, ea0, mulMatCubic_det_roots]
    simp only [Polynomial.coe_evalRingHom, hF_red_eval r₀ y hQr0, hF_red_eval r₁ y hQr1,
      hF_red_eval r₂ y hQr2]
  -- Helper: at ANY y with 3 distinct roots r₀, r₁, r₂ and D.eval y ≠ 0,
  -- p_i.eval y / D.eval y = ∑_{k=0}^2 (H(r_k, y, 1) * M_i(r_k, y, 1)) / (F(r_k, y, 1) * qfDx(r_k, y, 1))!
  have htrace_eval : ∀ y r₀ r₁ r₂ : ℂ,
      qfAtY y = (Polynomial.X - Polynomial.C r₀) * (Polynomial.X - Polynomial.C r₁) *
        (Polynomial.X - Polynomial.C r₂) →
      -(r₀ + r₁ + r₂) = -y ^ 2 - 3 →
      r₀ * r₁ + r₀ * r₂ + r₁ * r₂ = y ^ 3 + 2 * y + 1 →
      -(r₀ * r₁ * r₂) = y ^ 2 - 3 * y + 1 →
      r₀ ≠ r₁ → r₀ ≠ r₂ → r₁ ≠ r₂ → D.eval y ≠ 0 →
      p_i.eval y / D.eval y =
        (evalV3 H r₀ y 1 * omegaNum i r₀ y 1) / (evalV3 F r₀ y 1 * qfDx r₀ y 1) +
        (evalV3 H r₁ y 1 * omegaNum i r₁ y 1) / (evalV3 F r₁ y 1 * qfDx r₁ y 1) +
        (evalV3 H r₂ y 1 * omegaNum i r₂ y 1) / (evalV3 F r₂ y 1 * qfDx r₂ y 1) := by
    intro y r₀ r₁ r₂ hfac ha2 ha1 ha0 h01 h02 h12 hDy
    have hD_prod := hD_eval_roots y r₀ r₁ r₂ hfac ha2 ha1 ha0
    have hFr0 : evalV3 F r₀ y 1 ≠ 0 := fun h0 => hDy (by rw [hD_prod, h0, zero_mul, zero_mul])
    have hFr1 : evalV3 F r₁ y 1 ≠ 0 := fun h0 => hDy (by rw [hD_prod, h0, mul_zero, zero_mul])
    have hFr2 : evalV3 F r₂ y 1 ≠ 0 := fun h0 => hDy (by rw [hD_prod, h0, mul_zero])
    have hQ_eval_r : ∀ r : ℂ, qfPoly r y 1 = 0 →
        (Q_red.coeff 0).eval y + (Q_red.coeff 1).eval y * r + (Q_red.coeff 2).eval y * r ^ 2 =
          evalV3 H r y 1 * omegaNum i r y 1 * (D.eval y / evalV3 F r y 1) := by
      intro r hQr
      have hdeg_lt : Q_red.degree < (Stage2.qfPolyY ℂ).degree :=
        Polynomial.degree_modByMonic_lt _ (Stage2.qfPolyY_monic ℂ)
      have hnat_lt : Q_red.natDegree < 3 := by
        by_cases h0 : Q_red = 0
        · simp [h0]
        · rw [Polynomial.degree_eq_natDegree h0,
            Polynomial.degree_eq_natDegree (Stage2.qfPolyY_monic ℂ).ne_zero,
            Stage2.qfPolyY_natDegree] at hdeg_lt
          exact WithBot.coe_lt_coe.mp hdeg_lt
      have hdiv := Polynomial.modByMonic_add_div (evalV3PolyY H * omegaNumPolyY i * A_poly) (Stage2.qfPolyY ℂ)
      have hev := congrArg (fun P : (ℂ[X])[X] => (P.map (Polynomial.evalRingHom y)).eval r) hdiv
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.eval_add, Polynomial.eval_mul,
        evalV3PolyY_eval, omegaNumPolyY_eval] at hev
      have hq0 : ((Stage2.qfPolyY ℂ).map (Polynomial.evalRingHom y)).eval r = 0 := by
        change (qfAtY y).eval r = 0; rw [qfAtY_eval, hQr]
      rw [hq0, zero_mul, add_zero] at hev
      have hQ_sum : (Q_red.map (Polynomial.evalRingHom y)).eval r =
          (Q_red.coeff 0).eval y + (Q_red.coeff 1).eval y * r + (Q_red.coeff 2).eval y * r ^ 2 := by
        rw [Polynomial.eval_eq_sum_range' (n := 3) (by
          calc (Q_red.map (Polynomial.evalRingHom y)).natDegree ≤ Q_red.natDegree := Polynomial.natDegree_map_le
            _ < 3 := hnat_lt)]
        simp [Finset.sum_range_succ, Polynomial.coeff_map]
      rw [← hQ_sum, hev]
      -- Compute (A_poly.map (evalRingHom y)).eval r via mulMatCubic_adj_eval!
      have hA_eq : (A_poly.map (Polynomial.evalRingHom y)).eval r =
          (u_adj 0).eval y + (u_adj 1).eval y * r + (u_adj 2).eval y * r ^ 2 := by
        simp [A_poly]
      have hFA : evalV3 F r y 1 * ((A_poly.map (Polynomial.evalRingHom y)).eval r) = D.eval y := by
        rw [hA_eq, ← hF_red_eval r y hQr]
        have hr_cub : r ^ 3 + a₂.eval y * r ^ 2 + a₁.eval y * r + a₀.eval y = 0 := by
          simp only [a₂, a₁, a₀, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_neg,
            Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat,
            Polynomial.eval_one]
          unfold qfPoly at hQr; linear_combination hQr
        have hadj := mulMatCubic_adj_eval (a₂.eval y) (a₁.eval y) (a₀.eval y)
          ((F_red.coeff 0).eval y) ((F_red.coeff 1).eval y) ((F_red.coeff 2).eval y) r hr_cub
        have hM_map : mulMatCubic (a₂.eval y) (a₁.eval y) (a₀.eval y)
            ((F_red.coeff 0).eval y) ((F_red.coeff 1).eval y) ((F_red.coeff 2).eval y) =
            M_F.map (Polynomial.evalRingHom y) := (mulMatCubic_map (Polynomial.evalRingHom y) _ _ _ _ _ _).symm
        have hu_map : ∀ k : Fin 3, (u_adj k).eval y =
            ((M_F.map (Polynomial.evalRingHom y)).adjugate.mulVec ![1, 0, 0]) k := by
          intro k
          have h1 := RingHom.map_mulVec (Polynomial.evalRingHom y) M_F.adjugate ![1, 0, 0] k
          have h2 : M_F.adjugate.map (Polynomial.evalRingHom y) = (M_F.map (Polynomial.evalRingHom y)).adjugate :=
            RingHom.map_adjugate (Polynomial.evalRingHom y) M_F
          have h3 : (Polynomial.evalRingHom y) ∘ (![1, 0, 0] : Fin 3 → ℂ[X]) = ![1, 0, 0] := by
            ext j; fin_cases j <;> simp
          dsimp only [u_adj]
          change (Polynomial.evalRingHom y) (M_F.adjugate.mulVec ![1, 0, 0] k) = _
          rw [h1, h2, h3]
        have hD_map : D.eval y = (M_F.map (Polynomial.evalRingHom y)).det :=
          RingHom.map_det (Polynomial.evalRingHom y) M_F
        rw [hD_map]
        simpa only [hM_map, hu_map] using hadj
      have hFr_ne : evalV3 F r y 1 ≠ 0 := fun h0 => hDy (by rw [← hFA, h0, zero_mul])
      have hA_div : (A_poly.map (Polynomial.evalRingHom y)).eval r = D.eval y / evalV3 F r y 1 :=
        eq_div_of_mul_eq hFr_ne (by rw [mul_comm]; exact hFA)
      rw [hA_div]
    have hQr0 : qfPoly r₀ y 1 = 0 := by rw [← qfAtY_eval, hfac]; simp
    have hQr1 : qfPoly r₁ y 1 = 0 := by rw [← qfAtY_eval, hfac]; simp
    have hQr2 : qfPoly r₂ y 1 = 0 := by rw [← qfAtY_eval, hfac]; simp
    have hdx0 : qfDx r₀ y 1 = (r₀ - r₁) * (r₀ - r₂) := by
      rw [← qfAtY_deriv_eval, hfac]
      simp [Polynomial.derivative_mul, Polynomial.derivative_sub]
    have hdx1 : qfDx r₁ y 1 = (r₁ - r₀) * (r₁ - r₂) := by
      rw [← qfAtY_deriv_eval, hfac]
      simp [Polynomial.derivative_mul, Polynomial.derivative_sub]
    have hdx2 : qfDx r₂ y 1 = (r₂ - r₀) * (r₂ - r₁) := by
      rw [← qfAtY_deriv_eval, hfac]
      simp [Polynomial.derivative_mul, Polynomial.derivative_sub]
    have hlag := lagrange_cubic_top_coeff h01 h02 h12
      ((Q_red.coeff 0).eval y) ((Q_red.coeff 1).eval y) ((Q_red.coeff 2).eval y)
    rw [hQ_eval_r r₀ hQr0, hQ_eval_r r₁ hQr1, hQ_eval_r r₂ hQr2, ← hdx0, ← hdx1, ← hdx2] at hlag
    change (Q_red.coeff 2).eval y / D.eval y = _
    rw [← hlag]
    have hdx0_ne : qfDx r₀ y 1 ≠ 0 := by rw [hdx0]; exact mul_ne_zero (sub_ne_zero.mpr h01) (sub_ne_zero.mpr h02)
    have hdx1_ne : qfDx r₁ y 1 ≠ 0 := by rw [hdx1]; exact mul_ne_zero (sub_ne_zero.mpr h01.symm) (sub_ne_zero.mpr h12)
    have hdx2_ne : qfDx r₂ y 1 ≠ 0 := by rw [hdx2]; exact mul_ne_zero (sub_ne_zero.mpr h02.symm) (sub_ne_zero.mpr h12.symm)
    field_simp [hDy, hFr0, hFr1, hFr2, hdx0_ne, hdx1_ne, hdx2_ne]
  -- Step 1: D ≠ 0 and resRatFuncInf (p_i / D) = 0 using large_y_integrand_bound!
  obtain ⟨C_inf, R_inf, hR100, hbd_inf⟩ := large_y_integrand_bound H F hreg i
  have hD_ne : D ≠ 0 := by
    intro h0
    set y : ℂ := (R_inf : ℂ)
    have hy_norm : ‖y‖ = R_inf := by
      simp [y, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < R_inf)]
    obtain ⟨r₀, r₁, r₂, hfac, ha2, ha1, ha0⟩ := qfAtY_exists_roots y
    have hD0 := hD_eval_roots y r₀ r₁ r₂ hfac ha2 ha1 ha0
    rw [h0, Polynomial.eval_zero] at hD0
    have hQr0 : qfPoly r₀ y 1 = 0 := by rw [← qfAtY_eval, hfac]; simp
    have hQr1 : qfPoly r₁ y 1 = 0 := by rw [← qfAtY_eval, hfac]; simp
    have hQr2 : qfPoly r₂ y 1 = 0 := by rw [← qfAtY_eval, hfac]; simp
    have hf0 := (hbd_inf y r₀ (by linarith) hQr0).1
    have hf1 := (hbd_inf y r₁ (by linarith) hQr1).1
    have hf2 := (hbd_inf y r₂ (by linarith) hQr2).1
    exact mul_ne_zero (mul_ne_zero hf0 hf1) hf2 hD0.symm
  have hres_inf : resRatFuncInf (algebraMap ℂ[X] (RatFunc ℂ) p_i / algebraMap ℂ[X] (RatFunc ℂ) D) = 0 := by
    refine resRatFuncInf_eq_zero_of_deg_le p_i D hD_ne (natDegree_add_two_le_of_div_bound p_i D hD_ne
      (C := 3 * max C_inf 0) (R := R_inf) fun y hy hDy => ?_)
    obtain ⟨r₀, r₁, r₂, hfac, ha2, ha1, ha0⟩ := qfAtY_exists_roots y
    have hQr0 : qfPoly r₀ y 1 = 0 := by rw [← qfAtY_eval, hfac]; simp
    have hQr1 : qfPoly r₁ y 1 = 0 := by rw [← qfAtY_eval, hfac]; simp
    have hQr2 : qfPoly r₂ y 1 = 0 := by rw [← qfAtY_eval, hfac]; simp
    obtain ⟨_, hdx0, hb0⟩ := hbd_inf y r₀ hy hQr0
    obtain ⟨_, hdx1, hb1⟩ := hbd_inf y r₁ hy hQr1
    obtain ⟨_, hdx2, hb2⟩ := hbd_inf y r₂ hy hQr2
    have h01 : r₀ ≠ r₁ := fun h => hdx0 (by rw [← qfAtY_deriv_eval, hfac, h]; simp)
    have h02 : r₀ ≠ r₂ := fun h => hdx0 (by rw [← qfAtY_deriv_eval, hfac, h]; simp)
    have h12 : r₁ ≠ r₂ := fun h => hdx1 (by rw [← qfAtY_deriv_eval, hfac, h]; simp)
    rw [htrace_eval y r₀ r₁ r₂ hfac ha2 ha1 ha0 h01 h02 h12 hDy]
    have hC0 : C_inf ≤ max C_inf 0 := le_max_left _ _
    have htri1 := norm_add_le
      ((evalV3 H r₀ y 1 * omegaNum i r₀ y 1) / (evalV3 F r₀ y 1 * qfDx r₀ y 1) +
       (evalV3 H r₁ y 1 * omegaNum i r₁ y 1) / (evalV3 F r₁ y 1 * qfDx r₁ y 1))
      ((evalV3 H r₂ y 1 * omegaNum i r₂ y 1) / (evalV3 F r₂ y 1 * qfDx r₂ y 1))
    have htri2 := norm_add_le
      ((evalV3 H r₀ y 1 * omegaNum i r₀ y 1) / (evalV3 F r₀ y 1 * qfDx r₀ y 1))
      ((evalV3 H r₁ y 1 * omegaNum i r₁ y 1) / (evalV3 F r₁ y 1 * qfDx r₁ y 1))
    have hy2 : 0 ≤ ‖y‖ ^ 2 := by positivity
    have hleC : C_inf / ‖y‖ ^ 2 ≤ max C_inf 0 / ‖y‖ ^ 2 := div_le_div_of_nonneg_right hC0 hy2
    have hmul3 : 3 * max C_inf 0 / ‖y‖ ^ 2 = 3 * (max C_inf 0 / ‖y‖ ^ 2) := by ring
    calc _ ≤ C_inf / ‖y‖ ^ 2 + C_inf / ‖y‖ ^ 2 + C_inf / ‖y‖ ^ 2 := by linarith
      _ ≤ 3 * max C_inf 0 / ‖y‖ ^ 2 := by rw [hmul3]; linarith
  -- Step 2: Every root of D lies in S := Finset.univ.image (fun j => (Z j).2)!
  let S : Finset ℂ := Finset.univ.image (fun j => (Z j).2)
  have hS_roots : ∀ a : ℂ, D.eval a = 0 → a ∈ S := by
    intro a ha
    obtain ⟨r₀, r₁, r₂, hfac, ha2, ha1, ha0⟩ := qfAtY_exists_roots a
    rw [hD_eval_roots a r₀ r₁ r₂ hfac ha2 ha1 ha0] at ha
    have hQr0 : qfPoly r₀ a 1 = 0 := by rw [← qfAtY_eval, hfac]; simp
    have hQr1 : qfPoly r₁ a 1 = 0 := by rw [← qfAtY_eval, hfac]; simp
    have hQr2 : qfPoly r₂ a 1 = 0 := by rw [← qfAtY_eval, hfac]; simp
    rcases mul_eq_zero.mp ha with h01 | h2
    · rcases mul_eq_zero.mp h01 with h0 | h1
      · obtain ⟨j, hj⟩ := hAll r₀ a hQr0 h0
        exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, congrArg Prod.snd hj⟩
      · obtain ⟨j, hj⟩ := hAll r₁ a hQr1 h1
        exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, congrArg Prod.snd hj⟩
    · obtain ⟨j, hj⟩ := hAll r₂ a hQr2 h2
      exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, congrArg Prod.snd hj⟩
  -- Step 3: Evaluate resRatFunc (Z j).2 (p_i / D) at each j ∈ Fin m!
  have hres_j : ∀ j : Fin m,
      resRatFunc (Z j).2 (algebraMap ℂ[X] (RatFunc ℂ) p_i / algebraMap ℂ[X] (RatFunc ℂ) D) =
        (evalV3 H (Z j).1 (Z j).2 1 * omegaNum i (Z j).1 (Z j).2 1) /
        (qfDx (Z j).1 (Z j).2 1 *
          (evalV3Dy F (Z j).1 (Z j).2 1 -
            evalV3Dx F (Z j).1 (Z j).2 1 * (qfDy (Z j).1 (Z j).2 1 / qfDx (Z j).1 (Z j).2 1))) := by
    intro j
    set x₀ := (Z j).1; set y₀ := (Z j).2
    obtain ⟨r₀, r₁, r₂, hfac0, ha2_0, ha1_0, ha0_0⟩ := qfAtY_exists_roots y₀
    -- One of r₀, r₁, r₂ equals x₀; reorder so x0 = x₀ and the other two are x1, x2!
    have hx₀_root : x₀ = r₀ ∨ x₀ = r₁ ∨ x₀ = r₂ := by
      have h0 : (qfAtY y₀).eval x₀ = 0 := by rw [qfAtY_eval]; exact hQ j
      rw [hfac0] at h0
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h0
      rcases mul_eq_zero.mp h0 with h01 | h2
      · rcases mul_eq_zero.mp h01 with h0' | h1'
        · exact Or.inl (sub_eq_zero.mp h0')
        · exact Or.inr (Or.inl (sub_eq_zero.mp h1'))
      · exact Or.inr (Or.inr (sub_eq_zero.mp h2))
    obtain ⟨x1, x2, hfac_y0⟩ : ∃ x1 x2 : ℂ,
        qfAtY y₀ = (Polynomial.X - Polynomial.C x₀) * (Polynomial.X - Polynomial.C x1) *
          (Polynomial.X - Polynomial.C x2) := by
      rcases hx₀_root with rfl | rfl | rfl
      · exact ⟨r₁, r₂, hfac0⟩
      · exact ⟨r₀, r₂, by rw [hfac0]; ring⟩
      · exact ⟨r₀, r₁, by rw [hfac0]; ring⟩
    have hQ1 : qfPoly x1 y₀ 1 = 0 := by rw [← qfAtY_eval, hfac_y0]; simp
    have hQ2 : qfPoly x2 y₀ 1 = 0 := by rw [← qfAtY_eval, hfac_y0]; simp
    have h01 : x₀ ≠ x1 := fun h => hDx j (by
      change qfDx x₀ y₀ 1 = 0
      rw [← qfAtY_deriv_eval, hfac_y0, h]
      simp [Polynomial.derivative_mul, Polynomial.derivative_sub])
    have h02 : x₀ ≠ x2 := fun h => hDx j (by
      change qfDx x₀ y₀ 1 = 0
      rw [← qfAtY_deriv_eval, hfac_y0, h]
      simp [Polynomial.derivative_mul, Polynomial.derivative_sub])
    have h12 : x1 ≠ x2 := fun h => hUnram j x1 hQ1 (by
      change qfDx x1 y₀ 1 = 0
      rw [← qfAtY_deriv_eval, hfac_y0, h]
      simp [Polynomial.derivative_mul, Polynomial.derivative_sub])
    have hF1_ne : evalV3 F x1 y₀ 1 ≠ 0 := by
      intro h0
      obtain ⟨j', hj'⟩ := hAll x1 y₀ hQ1 h0
      have hEqY : (Z j').2 = (Z j).2 := by rw [hj']
      have hjj : j' = j := hInjY hEqY
      subst hjj
      exact h01 (by change (Z j').1 = x1; rw [hj'])
    have hF2_ne : evalV3 F x2 y₀ 1 ≠ 0 := by
      intro h0
      obtain ⟨j', hj'⟩ := hAll x2 y₀ hQ2 h0
      have hEqY : (Z j').2 = (Z j).2 := by rw [hj']
      have hjj : j' = j := hInjY hEqY
      subst hjj
      exact h02 (by change (Z j').1 = x2; rw [hj'])
    -- Build 3 local holomorphic root branches f0, f1, f2 around y₀ via holo_implicit_branch!
    have hG_sm : ContDiff ℂ (⊤ : ℕ∞) (fun q : ℂ × ℂ => qfPoly q.2 q.1 1) := by
      unfold qfPoly; fun_prop
    obtain ⟨rb0, _, f0, hrb0, _, hf0_0, hf0_p, _, hf0_sm, hf0_d⟩ :=
      holo_implicit_branch (fun q => qfPoly q.2 q.1 1) (fun q => qfDy q.2 q.1 1)
        (fun q => qfDx q.2 q.1 1) y₀ x₀ hG_sm hasFDerivAt_qf_z1_yx' (hQ j) (hDx j)
    obtain ⟨rb1, _, f1, hrb1, _, hf1_0, hf1_p, _, hf1_sm, hf1_d⟩ :=
      holo_implicit_branch (fun q => qfPoly q.2 q.1 1) (fun q => qfDy q.2 q.1 1)
        (fun q => qfDx q.2 q.1 1) y₀ x1 hG_sm hasFDerivAt_qf_z1_yx' hQ1 (hUnram j x1 hQ1)
    obtain ⟨rb2, _, f2, hrb2, _, hf2_0, hf2_p, _, hf2_sm, hf2_d⟩ :=
      holo_implicit_branch (fun q => qfPoly q.2 q.1 1) (fun q => qfDy q.2 q.1 1)
        (fun q => qfDx q.2 q.1 1) y₀ x2 hG_sm hasFDerivAt_qf_z1_yx' hQ2 (hUnram j x2 hQ2)
    have hf0_c : ContinuousAt f0 y₀ := hf0_sm.continuousOn.continuousAt (Metric.ball_mem_nhds y₀ hrb0)
    have hf1_c : ContinuousAt f1 y₀ := hf1_sm.continuousOn.continuousAt (Metric.ball_mem_nhds y₀ hrb1)
    have hf2_c : ContinuousAt f2 y₀ := hf2_sm.continuousOn.continuousAt (Metric.ball_mem_nhds y₀ hrb2)
    -- On a small neighborhood of y₀, f0 y, f1 y, f2 y are pairwise distinct roots of qfAtY y!
    have hne01 : { y | f0 y - f1 y ≠ 0 } ∈ 𝓝 y₀ :=
      (hf0_c.sub hf1_c).preimage_mem_nhds (isOpen_ne.mem_nhds (sub_ne_zero.mpr (by rw [hf0_0, hf1_0]; exact h01)))
    have hne02 : { y | f0 y - f2 y ≠ 0 } ∈ 𝓝 y₀ :=
      (hf0_c.sub hf2_c).preimage_mem_nhds (isOpen_ne.mem_nhds (sub_ne_zero.mpr (by rw [hf0_0, hf2_0]; exact h02)))
    have hne12 : { y | f1 y - f2 y ≠ 0 } ∈ 𝓝 y₀ :=
      (hf1_c.sub hf2_c).preimage_mem_nhds (isOpen_ne.mem_nhds (sub_ne_zero.mpr (by rw [hf1_0, hf2_0]; exact h12)))
    have hev_fac : ∀ᶠ y in 𝓝 y₀,
        qfAtY y = (Polynomial.X - Polynomial.C (f0 y)) * (Polynomial.X - Polynomial.C (f1 y)) *
          (Polynomial.X - Polynomial.C (f2 y)) ∧
        f0 y ≠ f1 y ∧ f0 y ≠ f2 y ∧ f1 y ≠ f2 y ∧
        -(f0 y + f1 y + f2 y) = -y ^ 2 - 3 ∧
        f0 y * f1 y + f0 y * f2 y + f1 y * f2 y = y ^ 3 + 2 * y + 1 ∧
        -(f0 y * f1 y * f2 y) = y ^ 2 - 3 * y + 1 := by
      filter_upwards [Metric.ball_mem_nhds y₀ hrb0, Metric.ball_mem_nhds y₀ hrb1,
        Metric.ball_mem_nhds y₀ hrb2, hne01, hne02, hne12] with y hy0 hy1 hy2 h01' h02' h12'
      have h01y : f0 y ≠ f1 y := sub_ne_zero.mp h01'
      have h02y : f0 y ≠ f2 y := sub_ne_zero.mp h02'
      have h12y : f1 y ≠ f2 y := sub_ne_zero.mp h12'
      have hdvd0 : Polynomial.X - Polynomial.C (f0 y) ∣ qfAtY y :=
        Polynomial.dvd_iff_isRoot.mpr (by rw [Polynomial.IsRoot, qfAtY_eval]; exact (hf0_p y hy0).1)
      have hdvd1 : Polynomial.X - Polynomial.C (f1 y) ∣ qfAtY y :=
        Polynomial.dvd_iff_isRoot.mpr (by rw [Polynomial.IsRoot, qfAtY_eval]; exact (hf1_p y hy1).1)
      have hdvd2 : Polynomial.X - Polynomial.C (f2 y) ∣ qfAtY y :=
        Polynomial.dvd_iff_isRoot.mpr (by rw [Polynomial.IsRoot, qfAtY_eval]; exact (hf2_p y hy2).1)
      have hcop01 : IsCoprime (Polynomial.X - Polynomial.C (f0 y)) (Polynomial.X - Polynomial.C (f1 y)) := by
        refine ⟨Polynomial.C ((f1 y - f0 y)⁻¹), Polynomial.C (-(f1 y - f0 y)⁻¹), ?_⟩
        have hne : f1 y - f0 y ≠ 0 := sub_ne_zero.mpr h01y.symm
        calc Polynomial.C (f1 y - f0 y)⁻¹ * (Polynomial.X - Polynomial.C (f0 y)) +
              Polynomial.C (-(f1 y - f0 y)⁻¹) * (Polynomial.X - Polynomial.C (f1 y))
            = Polynomial.C ((f1 y - f0 y)⁻¹ * (f1 y - f0 y)) := by
                simp only [map_sub, map_mul, map_neg]; ring
          _ = 1 := by rw [inv_mul_cancel₀ hne, map_one]
      have hcop02 : IsCoprime (Polynomial.X - Polynomial.C (f0 y)) (Polynomial.X - Polynomial.C (f2 y)) := by
        refine ⟨Polynomial.C ((f2 y - f0 y)⁻¹), Polynomial.C (-(f2 y - f0 y)⁻¹), ?_⟩
        have hne : f2 y - f0 y ≠ 0 := sub_ne_zero.mpr h02y.symm
        calc Polynomial.C (f2 y - f0 y)⁻¹ * (Polynomial.X - Polynomial.C (f0 y)) +
              Polynomial.C (-(f2 y - f0 y)⁻¹) * (Polynomial.X - Polynomial.C (f2 y))
            = Polynomial.C ((f2 y - f0 y)⁻¹ * (f2 y - f0 y)) := by
                simp only [map_sub, map_mul, map_neg]; ring
          _ = 1 := by rw [inv_mul_cancel₀ hne, map_one]
      have hcop12 : IsCoprime (Polynomial.X - Polynomial.C (f1 y)) (Polynomial.X - Polynomial.C (f2 y)) := by
        refine ⟨Polynomial.C ((f2 y - f1 y)⁻¹), Polynomial.C (-(f2 y - f1 y)⁻¹), ?_⟩
        have hne : f2 y - f1 y ≠ 0 := sub_ne_zero.mpr h12y.symm
        calc Polynomial.C (f2 y - f1 y)⁻¹ * (Polynomial.X - Polynomial.C (f1 y)) +
              Polynomial.C (-(f2 y - f1 y)⁻¹) * (Polynomial.X - Polynomial.C (f2 y))
            = Polynomial.C ((f2 y - f1 y)⁻¹ * (f2 y - f1 y)) := by
                simp only [map_sub, map_mul, map_neg]; ring
          _ = 1 := by rw [inv_mul_cancel₀ hne, map_one]
      have hdvd_prod : (Polynomial.X - Polynomial.C (f0 y)) * (Polynomial.X - Polynomial.C (f1 y)) *
          (Polynomial.X - Polynomial.C (f2 y)) ∣ qfAtY y :=
        (hcop02.mul_left hcop12).mul_dvd (hcop01.mul_dvd hdvd0 hdvd1) hdvd2
      obtain ⟨q, hq⟩ := hdvd_prod
      have hmonP : ((Polynomial.X - Polynomial.C (f0 y)) * (Polynomial.X - Polynomial.C (f1 y)) *
          (Polynomial.X - Polynomial.C (f2 y))).Monic :=
        ((Polynomial.monic_X_sub_C _).mul (Polynomial.monic_X_sub_C _)).mul (Polynomial.monic_X_sub_C _)
      have hdegP : ((Polynomial.X - Polynomial.C (f0 y)) * (Polynomial.X - Polynomial.C (f1 y)) *
          (Polynomial.X - Polynomial.C (f2 y))).natDegree = 3 := by
        rw [Polynomial.natDegree_mul ((Polynomial.monic_X_sub_C _).mul (Polynomial.monic_X_sub_C _)).ne_zero
          (Polynomial.monic_X_sub_C _).ne_zero,
          Polynomial.natDegree_mul (Polynomial.monic_X_sub_C _).ne_zero (Polynomial.monic_X_sub_C _).ne_zero,
          Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C]
      have hq_ne : q ≠ 0 := fun h0 => (qfAtY_monic y).ne_zero (by rw [hq, h0, mul_zero])
      have hdeg_q : q.natDegree = 0 := by
        have hsum := Polynomial.natDegree_mul hmonP.ne_zero hq_ne
        rw [← hq, qfAtY_natDegree, hdegP] at hsum; omega
      have hlc_q : q.leadingCoeff = 1 := by
        have := congrArg Polynomial.leadingCoeff hq
        rw [(qfAtY_monic y).leadingCoeff, Polynomial.leadingCoeff_mul, hmonP.leadingCoeff, one_mul] at this
        exact this.symm
      have hq1 : q = 1 := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg_q]
        have : q.coeff 0 = 1 := by rw [← hdeg_q]; exact hlc_q
        rw [this, map_one]
      have hfac : qfAtY y = (Polynomial.X - Polynomial.C (f0 y)) * (Polynomial.X - Polynomial.C (f1 y)) *
          (Polynomial.X - Polynomial.C (f2 y)) := by rw [hq, hq1, mul_one]
      have hval : ∀ x : ℂ, x ^ 3 + (-y ^ 2 - 3) * x ^ 2 + (y ^ 3 + 2 * y + 1) * x + (y ^ 2 - 3 * y + 1) =
          x ^ 3 + (-(f0 y + f1 y + f2 y)) * x ^ 2 +
            (f0 y * f1 y + f0 y * f2 y + f1 y * f2 y) * x + (-(f0 y * f1 y * f2 y)) := by
        intro x
        have h1 := qfAtY_eval x y
        rw [hfac] at h1
        simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h1
        unfold qfPoly at h1; linear_combination -h1
      refine ⟨hfac, h01y, h02y, h12y, ?_, ?_, ?_⟩
      · linear_combination -(hval 1 + hval (-1)) / 2 + hval 0
      · linear_combination -(hval 1 - hval (-1)) / 2
      · linear_combination -hval 0
    -- Compute D.eval y = F(f0 y, y, 1) * F(f1 y, y, 1) * F(f2 y, y, 1) near y₀, hence D.derivative.eval y₀!
    have hD_ev : (fun y => D.eval y) =ᶠ[𝓝 y₀]
        (fun y => evalV3 F (f0 y) y 1 * evalV3 F (f1 y) y 1 * evalV3 F (f2 y) y 1) := by
      filter_upwards [hev_fac] with y ⟨hfac, _, _, _, ha2, ha1, ha0⟩
      exact hD_eval_roots y (f0 y) (f1 y) (f2 y) hfac ha2 ha1 ha0
    -- Derivative of y ↦ evalV3 F (f0 y) y 1 at y₀!
    have hF_deriv : ∀ (f : ℂ → ℂ) (f' : ℂ), HasDerivAt f f' y₀ →
        HasDerivAt (fun y => evalV3 F (f y) y 1)
          (evalV3Dy F (f y₀) y₀ 1 + evalV3Dx F (f y₀) y₀ 1 * f') y₀ := by
      intro f f' hf
      unfold evalV3 evalV3Dy evalV3Dx
      simp only [one_pow, mul_one]
      have h1 := hasDerivAt_id y₀
      have hc := fun k : Fin 10 => hasDerivAt_const y₀ (F k)
      have hd := (((((((((hc 0).add
        ((hc 1).mul h1)).add
        ((hc 2).mul (h1.pow 2))).add
        ((hc 3).mul (h1.pow 3))).add
        ((hc 4).mul hf)).add
        (((hc 5).mul hf).mul h1)).add
        (((hc 6).mul hf).mul (h1.pow 2))).add
        ((hc 7).mul (hf.pow 2))).add
        (((hc 8).mul (hf.pow 2)).mul h1)).add
        ((hc 9).mul (hf.pow 3))
      exact hd.congr_deriv (by simp only [Pi.mul_apply, Pi.pow_apply, id_eq]; ring)
    have hd_f0 := hf0_d y₀ (Metric.mem_ball_self hrb0)
    have hd_f1 := hf1_d y₀ (Metric.mem_ball_self hrb1)
    have hd_f2 := hf2_d y₀ (Metric.mem_ball_self hrb2)
    have hdF0 := hF_deriv f0 _ hd_f0
    have hdF1 := hF_deriv f1 _ hd_f1
    have hdF2 := hF_deriv f2 _ hd_f2
    have hD_deriv_eq : D.derivative.eval y₀ =
        (evalV3Dy F x₀ y₀ 1 - evalV3Dx F x₀ y₀ 1 * (qfDy x₀ y₀ 1 / qfDx x₀ y₀ 1)) *
        evalV3 F x1 y₀ 1 * evalV3 F x2 y₀ 1 := by
      have hd_prod := (hdF0.mul hdF1).mul hdF2
      have hd_D : HasDerivAt (fun y => D.eval y) (D.derivative.eval y₀) y₀ := D.hasDerivAt y₀
      have huniq := (hd_D.congr_of_eventuallyEq hD_ev.symm).unique hd_prod
      simp only [Pi.mul_apply] at huniq
      rw [hf0_0, hf1_0, hf2_0] at huniq
      have hF0z : evalV3 F x₀ y₀ 1 = 0 := hF j
      rw [hF0z] at huniq
      linear_combination huniq
    have hD0 : D.eval y₀ = 0 := by
      have h0 : D.eval y₀ = evalV3 F (f0 y₀) y₀ 1 * evalV3 F (f1 y₀) y₀ 1 * evalV3 F (f2 y₀) y₀ 1 :=
        hD_ev.self_of_nhds
      rw [h0, hf0_0, hF j, zero_mul, zero_mul]
    have hD'_ne : D.derivative.eval y₀ ≠ 0 := by
      rw [hD_deriv_eq]
      exact mul_ne_zero (mul_ne_zero (hSimple j) hF1_ne) hF2_ne
    rw [resRatFunc_simple_pole p_i D y₀ hD0 hD'_ne]
    -- Evaluate p_i.eval y₀ by taking the limit of (y - y₀) * (p_i.eval y / D.eval y) as y → y₀ along 𝓝[≠] y₀!
    -- Even simpler: p_i.eval y = D.eval y * (3-term sum) on 𝓝[≠] y₀, and D.eval y / F(f0 y, y, 1) = F(f1 y, y, 1) * F(f2 y, y, 1)!!
    have hp_ev : ∀ᶠ y in 𝓝[≠] y₀,
        p_i.eval y =
          (evalV3 H (f0 y) y 1 * omegaNum i (f0 y) y 1 * evalV3 F (f1 y) y 1 * evalV3 F (f2 y) y 1) /
            qfDx (f0 y) y 1 +
          (evalV3 H (f1 y) y 1 * omegaNum i (f1 y) y 1 * evalV3 F (f0 y) y 1 * evalV3 F (f2 y) y 1) /
            qfDx (f1 y) y 1 +
          (evalV3 H (f2 y) y 1 * omegaNum i (f2 y) y 1 * evalV3 F (f0 y) y 1 * evalV3 F (f1 y) y 1) /
            qfDx (f2 y) y 1 := by
      have hD_ne_nhds : ∀ᶠ y in 𝓝[≠] y₀, D.eval y ≠ 0 := by
        have hopen : IsOpen ((D.roots.toFinset.erase y₀ : Set ℂ)ᶜ) :=
          (D.roots.toFinset.erase y₀).finite_toSet.isClosed.isOpen_compl
        have hmem : y₀ ∈ ((D.roots.toFinset.erase y₀ : Set ℂ)ᶜ) := by simp
        filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hmem), self_mem_nhdsWithin] with y hy hyne hD0'
        apply hy
        exact Finset.mem_erase.mpr ⟨hyne, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hD_ne).mpr hD0')⟩
      filter_upwards [nhdsWithin_le_nhds hev_fac, hD_ne_nhds] with y ⟨hfac, h01y, h02y, h12y, ha2, ha1, ha0⟩ hDy
      have htr := htrace_eval y (f0 y) (f1 y) (f2 y) hfac ha2 ha1 ha0 h01y h02y h12y hDy
      have hDp := hD_eval_roots y (f0 y) (f1 y) (f2 y) hfac ha2 ha1 ha0
      have hF0y : evalV3 F (f0 y) y 1 ≠ 0 := fun h0 => hDy (by rw [hDp, h0, zero_mul, zero_mul])
      have hF1y : evalV3 F (f1 y) y 1 ≠ 0 := fun h0 => hDy (by rw [hDp, h0, mul_zero, zero_mul])
      have hF2y : evalV3 F (f2 y) y 1 ≠ 0 := fun h0 => hDy (by rw [hDp, h0, mul_zero])
      have hdx0y : qfDx (f0 y) y 1 ≠ 0 := fun h0 => by
        rw [← qfAtY_deriv_eval, hfac] at h0
        simp [Polynomial.derivative_mul, Polynomial.derivative_sub, sub_eq_zero, h01y, h02y] at h0
      have hdx1y : qfDx (f1 y) y 1 ≠ 0 := fun h0 => by
        rw [← qfAtY_deriv_eval, hfac] at h0
        simp [Polynomial.derivative_mul, Polynomial.derivative_sub, sub_eq_zero, h01y.symm, h12y] at h0
      have hdx2y : qfDx (f2 y) y 1 ≠ 0 := fun h0 => by
        rw [← qfAtY_deriv_eval, hfac] at h0
        simp [Polynomial.derivative_mul, Polynomial.derivative_sub, sub_eq_zero, h02y.symm, h12y.symm] at h0
      have hmul := (div_eq_iff hDy).mp htr
      rw [hmul, hDp]
      field_simp [hF0y, hF1y, hF2y, hdx0y, hdx1y, hdx2y]
    -- Both sides of hp_ev are continuous at y₀, so taking Tendsto along 𝓝[≠] y₀ evaluates p_i.eval y₀!
    have hcont_ev3 : ∀ (c : Fin 10 → ℂ) (f : ℂ → ℂ), ContinuousAt f y₀ →
        ContinuousAt (fun y => evalV3 c (f y) y 1) y₀ := by
      intro c f hf; unfold evalV3; fun_prop
    have hcont_om : ∀ (f : ℂ → ℂ), ContinuousAt f y₀ →
        ContinuousAt (fun y => omegaNum i (f y) y 1) y₀ := by
      intro f hf; fin_cases i <;> simp only [omegaNum] <;> fun_prop
    have hcont_dx : ∀ (f : ℂ → ℂ), ContinuousAt f y₀ →
        ContinuousAt (fun y => qfDx (f y) y 1) y₀ := by
      intro f hf; unfold qfDx; fun_prop
    have hcont_rhs : ContinuousAt (fun y =>
          (evalV3 H (f0 y) y 1 * omegaNum i (f0 y) y 1 * evalV3 F (f1 y) y 1 * evalV3 F (f2 y) y 1) /
            qfDx (f0 y) y 1 +
          (evalV3 H (f1 y) y 1 * omegaNum i (f1 y) y 1 * evalV3 F (f0 y) y 1 * evalV3 F (f2 y) y 1) /
            qfDx (f1 y) y 1 +
          (evalV3 H (f2 y) y 1 * omegaNum i (f2 y) y 1 * evalV3 F (f0 y) y 1 * evalV3 F (f1 y) y 1) /
            qfDx (f2 y) y 1) y₀ := by
      refine (ContinuousAt.add (ContinuousAt.add ?_ ?_) ?_)
      · exact ((((hcont_ev3 H f0 hf0_c).mul (hcont_om f0 hf0_c)).mul (hcont_ev3 F f1 hf1_c)).mul
          (hcont_ev3 F f2 hf2_c)).div (hcont_dx f0 hf0_c) (by rw [hf0_0]; exact hDx j)
      · exact ((((hcont_ev3 H f1 hf1_c).mul (hcont_om f1 hf1_c)).mul (hcont_ev3 F f0 hf0_c)).mul
          (hcont_ev3 F f2 hf2_c)).div (hcont_dx f1 hf1_c) (by rw [hf1_0]; exact hUnram j x1 hQ1)
      · exact ((((hcont_ev3 H f2 hf2_c).mul (hcont_om f2 hf2_c)).mul (hcont_ev3 F f0 hf0_c)).mul
          (hcont_ev3 F f1 hf1_c)).div (hcont_dx f2 hf2_c) (by rw [hf2_0]; exact hUnram j x2 hQ2)
    have hp_val : p_i.eval y₀ =
        (evalV3 H x₀ y₀ 1 * omegaNum i x₀ y₀ 1 * evalV3 F x1 y₀ 1 * evalV3 F x2 y₀ 1) / qfDx x₀ y₀ 1 := by
      have ht1 : Tendsto (fun y => p_i.eval y) (𝓝[≠] y₀) (𝓝 (p_i.eval y₀)) :=
        p_i.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have ht2 := (hcont_rhs.tendsto.mono_left nhdsWithin_le_nhds).congr' (hp_ev.mono fun _ h => h.symm)
      have heq := tendsto_nhds_unique ht1 ht2
      rw [hf0_0, hf1_0, hf2_0, hF j] at heq
      simpa using heq
    rw [hp_val, hD_deriv_eq]
    have hSimp := hSimple j
    have hDxj := hDx j
    field_simp [hF1_ne, hF2_ne, hDxj, hSimp]
  -- Step 4: Apply ComplexResidue.ratFunc_residue_sum_eq_zero!
  have hsum_zero := ratFunc_residue_sum_eq_zero
    (algebraMap ℂ[X] (RatFunc ℂ) p_i / algebraMap ℂ[X] (RatFunc ℂ) D) S (fun a ha => by
      -- Every root of (p_i / D).denom divides D, hence is a root of D!
      have hdiv_eq : (algebraMap ℂ[X] (RatFunc ℂ) p_i / algebraMap ℂ[X] (RatFunc ℂ) D).num * D =
          p_i * (algebraMap ℂ[X] (RatFunc ℂ) p_i / algebraMap ℂ[X] (RatFunc ℂ) D).denom := by
        have h1 := RatFunc.num_div_denom (algebraMap ℂ[X] (RatFunc ℂ) p_i / algebraMap ℂ[X] (RatFunc ℂ) D)
        have hD_rf : algebraMap ℂ[X] (RatFunc ℂ) D ≠ 0 := fun h0 =>
          hD_ne ((IsFractionRing.injective ℂ[X] (RatFunc ℂ)) (h0.trans (map_zero _).symm))
        have hden_rf : algebraMap ℂ[X] (RatFunc ℂ)
            (algebraMap ℂ[X] (RatFunc ℂ) p_i / algebraMap ℂ[X] (RatFunc ℂ) D).denom ≠ 0 := fun h0 =>
          RatFunc.denom_ne_zero _ ((IsFractionRing.injective ℂ[X] (RatFunc ℂ)) (h0.trans (map_zero _).symm))
        apply IsFractionRing.injective ℂ[X] (RatFunc ℂ)
        rw [map_mul, map_mul]
        have h2 := (div_eq_div_iff hden_rf hD_rf).mp h1
        exact h2
      have hdvd : (algebraMap ℂ[X] (RatFunc ℂ) p_i / algebraMap ℂ[X] (RatFunc ℂ) D).denom ∣ D := by
        have hcop := RatFunc.isCoprime_num_denom
          (algebraMap ℂ[X] (RatFunc ℂ) p_i / algebraMap ℂ[X] (RatFunc ℂ) D)
        exact hcop.symm.dvd_of_dvd_mul_left ⟨p_i, by linear_combination hdiv_eq⟩
      rcases hdvd with ⟨q, hq⟩
      exact hS_roots a (by rw [hq, Polynomial.eval_mul, ha, zero_mul]))
  rw [hres_inf, add_zero] at hsum_zero
  rw [Finset.sum_image (fun a _ b _ h => hInjY h)] at hsum_zero
  simpa only [hres_j] using hsum_zero

/-- **Abel Differentiation Theorem for a 1-Parameter Family of Cubics on `Q_f(ℂ)`**:
If `u ↦ F u` is a differentiable family of cubics and `u ↦ Z j u = (x_j u, y_j u)` (`j : Fin m`)
are differentiable branches on `Q_f` with `evalV3 (F u) (x_j u) (y_j u) 1 = 0`, satisfying
`RegularAtInf (fun k => deriv (fun u => F u k) u₀) (F u₀)` and the simple-zero hypotheses at `u₀`,
then for every `i : Fin 3`:
`∑ j : Fin m, (omegaNum i (x_j u₀) (y_j u₀) 1 / qfDx (x_j u₀) (y_j u₀) 1) * deriv (fun u => (Z j u).2) u₀ = 0`! -/
theorem cubic_family_abel_deriv_zero {m : ℕ} (F : ℂ → Fin 10 → ℂ) (Z : Fin m → ℂ → ℂ × ℂ) (u₀ : ℂ)
    (hFd : ∀ k : Fin 10, DifferentiableAt ℂ (fun u => F u k) u₀)
    (hZd : ∀ j : Fin m, DifferentiableAt ℂ (fun u => (Z j u).1) u₀ ∧
      DifferentiableAt ℂ (fun u => (Z j u).2) u₀)
    (hQ : ∀ j u, qfPoly (Z j u).1 (Z j u).2 1 = 0)
    (hF : ∀ j u, evalV3 (F u) (Z j u).1 (Z j u).2 1 = 0)
    (hDx : ∀ j, qfDx (Z j u₀).1 (Z j u₀).2 1 ≠ 0)
    (hSimple : ∀ j, evalV3Dy (F u₀) (Z j u₀).1 (Z j u₀).2 1 -
      evalV3Dx (F u₀) (Z j u₀).1 (Z j u₀).2 1 *
        (qfDy (Z j u₀).1 (Z j u₀).2 1 / qfDx (Z j u₀).1 (Z j u₀).2 1) ≠ 0)
    (hInjY : Function.Injective (fun j => (Z j u₀).2))
    (hAll : ∀ x y : ℂ, qfPoly x y 1 = 0 → evalV3 (F u₀) x y 1 = 0 → ∃ j, (Z j u₀) = (x, y))
    (hUnram : ∀ (j : Fin m) (x : ℂ), qfPoly x (Z j u₀).2 1 = 0 → qfDx x (Z j u₀).2 1 ≠ 0)
    (hreg : RegularAtInf (fun k => deriv (fun u => F u k) u₀) (F u₀))
    (i : Fin 3) :
    ∑ j : Fin m,
      (omegaNum i (Z j u₀).1 (Z j u₀).2 1 / qfDx (Z j u₀).1 (Z j u₀).2 1) *
        deriv (fun u => (Z j u).2) u₀ = 0 := by
  let H : Fin 10 → ℂ := fun k => deriv (fun u => F u k) u₀
  have hres := cubic_global_residue_zero H (F u₀) hreg (fun j => Z j u₀)
    (fun j => hQ j u₀) (fun j => hF j u₀) hDx hSimple hInjY hAll hUnram i
  suffices hterm : ∀ j : Fin m,
      (omegaNum i (Z j u₀).1 (Z j u₀).2 1 / qfDx (Z j u₀).1 (Z j u₀).2 1) *
        deriv (fun u => (Z j u).2) u₀ =
      -((evalV3 H (Z j u₀).1 (Z j u₀).2 1 * omegaNum i (Z j u₀).1 (Z j u₀).2 1) /
        (qfDx (Z j u₀).1 (Z j u₀).2 1 *
          (evalV3Dy (F u₀) (Z j u₀).1 (Z j u₀).2 1 -
            evalV3Dx (F u₀) (Z j u₀).1 (Z j u₀).2 1 *
              (qfDy (Z j u₀).1 (Z j u₀).2 1 / qfDx (Z j u₀).1 (Z j u₀).2 1)))) by
    simp_rw [hterm, Finset.sum_neg_distrib, hres, neg_zero]
  intro j
  set x := fun u => (Z j u).1
  set y := fun u => (Z j u).2
  have hx' : HasDerivAt x (deriv x u₀) u₀ := (hZd j).1.hasDerivAt
  have hy' : HasDerivAt y (deriv y u₀) u₀ := (hZd j).2.hasDerivAt
  -- Differentiate qfPoly (x u) (y u) 1 = 0 at u₀: qfDx * x' + qfDy * y' = 0!
  have hQ_deriv : qfDx (x u₀) (y u₀) 1 * deriv x u₀ + qfDy (x u₀) (y u₀) 1 * deriv y u₀ = 0 := by
    have hd : HasDerivAt (fun u => qfPoly (x u) (y u) 1)
        (qfDx (x u₀) (y u₀) 1 * deriv x u₀ + qfDy (x u₀) (y u₀) 1 * deriv y u₀) u₀ := by
      unfold qfPoly qfDx qfDy
      simp only [one_pow, mul_one]
      have hd1 := ((((((((hx'.pow 3).sub ((hx'.pow 2).mul (hy'.pow 2))).sub
        ((hasDerivAt_const u₀ (3 : ℂ)).mul (hx'.pow 2))).add
        (hx'.mul (hy'.pow 3))).add
        (((hasDerivAt_const u₀ (2 : ℂ)).mul hx').mul hy')).add
        hx').add
        (hy'.pow 2)).sub
        ((hasDerivAt_const u₀ (3 : ℂ)).mul hy')).add
        (hasDerivAt_const u₀ (1 : ℂ))
      exact hd1.congr_deriv (by simp only [Pi.mul_apply, Pi.pow_apply]; ring)
    have h0 : (fun u => qfPoly (x u) (y u) 1) = fun _ => 0 := funext fun u => hQ j u
    rw [h0] at hd
    exact hd.unique (hasDerivAt_const u₀ (0 : ℂ))
  have hx'_eq : deriv x u₀ = -(qfDy (x u₀) (y u₀) 1 / qfDx (x u₀) (y u₀) 1) * deriv y u₀ := by
    have hDxj : qfDx (x u₀) (y u₀) 1 ≠ 0 := hDx j
    field_simp [hDxj]; linear_combination hQ_deriv
  -- Differentiate evalV3 (F u) (x u) (y u) 1 = 0 at u₀:
  -- evalV3 H + evalV3Dx (F u₀) * x' + evalV3Dy (F u₀) * y' = 0!
  have hF_deriv : evalV3 H (x u₀) (y u₀) 1 +
      evalV3Dx (F u₀) (x u₀) (y u₀) 1 * deriv x u₀ +
      evalV3Dy (F u₀) (x u₀) (y u₀) 1 * deriv y u₀ = 0 := by
    have hd : HasDerivAt (fun u => evalV3 (F u) (x u) (y u) 1)
        (evalV3 H (x u₀) (y u₀) 1 +
          evalV3Dx (F u₀) (x u₀) (y u₀) 1 * deriv x u₀ +
          evalV3Dy (F u₀) (x u₀) (y u₀) 1 * deriv y u₀) u₀ := by
      unfold evalV3 evalV3Dx evalV3Dy
      simp only [one_pow, mul_one]
      have hFk : ∀ k : Fin 10, HasDerivAt (fun u => F u k) (H k) u₀ := fun k => (hFd k).hasDerivAt
      have hd1 := (((((((((hFk 0).add
        ((hFk 1).mul hy')).add
        ((hFk 2).mul (hy'.pow 2))).add
        ((hFk 3).mul (hy'.pow 3))).add
        ((hFk 4).mul hx')).add
        (((hFk 5).mul hx').mul hy')).add
        (((hFk 6).mul hx').mul (hy'.pow 2))).add
        ((hFk 7).mul (hx'.pow 2))).add
        (((hFk 8).mul (hx'.pow 2)).mul hy')).add
        ((hFk 9).mul (hx'.pow 3))
      exact hd1.congr_deriv (by simp only [Pi.mul_apply, Pi.pow_apply]; ring)
    have h0 : (fun u => evalV3 (F u) (x u) (y u) 1) = fun _ => 0 := funext fun u => hF j u
    rw [h0] at hd
    exact hd.unique (hasDerivAt_const u₀ (0 : ℂ))
  rw [hx'_eq] at hF_deriv
  have hF_sol : evalV3 H (Z j u₀).1 (Z j u₀).2 1 =
      -(evalV3Dy (F u₀) (Z j u₀).1 (Z j u₀).2 1 -
        evalV3Dx (F u₀) (Z j u₀).1 (Z j u₀).2 1 *
          (qfDy (Z j u₀).1 (Z j u₀).2 1 / qfDx (Z j u₀).1 (Z j u₀).2 1)) *
      deriv y u₀ := by
    linear_combination hF_deriv
  have hDxj := hDx j
  have hSimp := hSimple j
  have hSimp' : qfDx (Z j u₀).1 (Z j u₀).2 1 * evalV3Dy (F u₀) (Z j u₀).1 (Z j u₀).2 1 -
      evalV3Dx (F u₀) (Z j u₀).1 (Z j u₀).2 1 * qfDy (Z j u₀).1 (Z j u₀).2 1 ≠ 0 := by
    intro h0; apply hSimp; field_simp [hDxj]; linear_combination h0
  rw [hF_sol]
  change (omegaNum i (Z j u₀).1 (Z j u₀).2 1 / qfDx (Z j u₀).1 (Z j u₀).2 1) * deriv y u₀ = _
  field_simp [hDxj, hSimp, hSimp']

end BdmtvSplitCartan13.Stage3
