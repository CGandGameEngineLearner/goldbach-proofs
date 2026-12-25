import Mathlib
import Conjectures.CenterManuscripts.PlaneGenusOneModel.U07
import Conjectures.CenterManuscripts.PlaneGenusOneModel.U06
import Conjectures.CenterManuscripts.GenusOnePullbackTable
import Conjectures.CenterManuscripts.PlaneGenusOneModel.VCubicPaddedDivisor
import Conjectures.CenterManuscripts.PlaneCandidateTables.NagellLutz
import Conjectures.CenterManuscripts.PlaneGenusOneModel.U23
import Conjectures.CenterManuscripts.PlaneCubicCompactQuery.VeluStrip
import Conjectures.CenterManuscripts.PlaneCubicCompactQuery.VeluBridge
import Conjectures.CenterManuscripts.PlaneGenusOneModel.U29
import Conjectures.CenterManuscripts.PlaneCubicCompactQuery.CoreFiveAdicMain

/- SPDX-License-Identifier: Apache-2.0
Adapted from CGandGameEngineLearner/goldbach-proofs (lean/Conjectures/CenterManuscripts/PlaneCubicCompactQuery.lean) at d712b11971
with namespace renamed to avoid duplicate declaration collision with ModelMarkedDegrees. -/

/-!
# PlaneCubicCompactQuery (`L-center-manuscripts-plane-cubic-compact-query`)

Taoyu Zhu, *Hilbert's Tenth Problem in Two Variables over the Rationals*, §6
(v7.2, `6a1c1f1dbf`).

Proof strategy (Mazur-free `p ≥ 17`):
1. Run `GenusOneMapSearch` to obtain a nonconstant rational map `C ⇢ E₀` to a
   short Weierstrass curve `E₀ / ℚ`, and pull back the `x`-coordinates of
   `NagellLutz.shortTorsionList E₀` via `GenusOnePullbackTable`.
2. If the pullback list is empty, return the input cubic `l` itself: if `Z l`
   were finite and nonempty, `GenusOneFiniteImageTarget` forces `E₀(ℚ)` finite,
   so every affine rational point of `C` would appear in the pullback list.
3. Otherwise we hold a smooth point `u₀ ∈ S l`. Apply the computable 5-adic
   terminating Vélu stripping loop (`VeluBridge.velu_strip_to_16` instantiated
   with `CoreHilbert.exists_prime_torsion_ge_17` and `CoreHilbert.velu_v5_j_step`)
   to reach a `ℚ`-isogenous short Weierstrass curve `E' / ℚ` with at most `15`
   distinct affine rational torsion points (and `1` point at infinity, `[none]`,
   total divisor degree `≤ 16`).
4. Apply the merged `CubicPaddedDivisor` theorem to the smooth plane cubic
   model of `E'`, its deduplicated affine torsion list `B'`, and `[none]`,
   producing `w` of degree `max 3 (B'.length + 1) ∈ [3, 16]` with
   `Z w ≃ Z(E') \ B'`.

The short-Weierstrass cubic irreducibility / non-rationality lemmas
(`poly_deriv_proportional`, `wronskian_zero`, `noParam`, `cubicOne`, `cubicDegree`,
`pointInf`) are adapted from the merged `Conjectures.CenterManuscripts.PlanePointedCubicReduction`.
-/

namespace Conjectures.CenterManuscripts.PccqAuxV1

open Conjectures.CenterManuscripts
open Conjectures.CenterManuscripts.PlaneCandidateTables
open Conjectures.CenterManuscripts.PlaneCandidateTables.JacobianDescent
  (shortCurve shortCurve_nonsingular_iff shortCurve_grad_ne_zero isElliptic_shortCurve_iff
   finite_zeros_of_finite_elliptic finite_of_algHom_elliptic)
open Polynomial

abbrev Code := List (ℤ × ℕ × ℕ)
abbrev Pt := ℚ × ℚ
abbrev DType := ℚ × ℚ × Code × Code × Code

noncomputable abbrev poly (l : Code) : MvPolynomial (Fin 2) ℤ :=
  (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 :
    ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum

noncomputable abbrev Z (l : Code) : Set Pt :=
  {u : Pt | MvPolynomial.aeval ![u.1, u.2] (poly l) = 0}

noncomputable abbrev absq (l : Code) : Prop :=
  Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l))

noncomputable abbrev high (l : Code) : Prop :=
  Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)) ∧
  ∀ E : WeierstrassCurve (AlgebraicClosure ℚ), ∀ [_h : E.IsElliptic],
    ∀ x y : E.toAffine.FunctionField,
      MvPolynomial.aeval ![x, y] (poly l) = 0 →
        IsAlgebraic (AlgebraicClosure ℚ) x ∧ IsAlgebraic (AlgebraicClosure ℚ) y

noncomputable abbrev K : Type := AlgebraicClosure ℚ

noncomputable abbrev par (l : Code) : Prop :=
  ∃ x y : RatFunc K, MvPolynomial.aeval ![x, y] (poly l) = 0 ∧ ¬ (IsAlgebraic K x ∧ IsAlgebraic K y)

noncomputable abbrev one (l : Code) : Prop := absq l ∧ ¬ high l ∧ ¬ par l

noncomputable abbrev bad (l : Code) (u : Pt) : Prop :=
  u ∈ Z l ∧ ∀ i : Fin 2, MvPolynomial.aeval ![u.1, u.2] (MvPolynomial.pderiv i (poly l)) = 0

noncomputable abbrev Cpred (l : Code) : Prop :=
  one l ∧ (poly l).totalDegree = 3 ∧ ∀ u, ¬ bad l u

noncomputable abbrev Dset (l : Code) : Set (Option ℚ) :=
  {v : Option ℚ |
    let x : ℚ := if v.isSome then 1 else 0
    let y : ℚ := v.getD 1
    ((l.filter (fun t => t.2.1 + t.2.2 == 3)).map
      (fun t => (t.1 : ℚ) * x ^ t.2.1 * y ^ t.2.2)).sum = 0}

def cubic (c a b : ℤ) : Code :=
  [(-c, 3, 0), (c, 0, 2), (-a, 1, 0), (-b, 0, 0)]

def shortCode (ab : ℚ × ℚ) : Code :=
  let dA : ℤ := Int.ofNat ab.1.den
  let dB : ℤ := Int.ofNat ab.2.den
  cubic (dA * dB) (ab.1.num * dB) (ab.2.num * dA)

lemma cShortCode : Computable shortCode := by
  have hdA : Computable (fun ab : ℚ × ℚ => Int.ofNat ab.1.den) :=
    NagellLutz.pIntOfNat.to_comp.comp (NagellLutz.cRatDen.comp Computable.fst)
  have hdB : Computable (fun ab : ℚ × ℚ => Int.ofNat ab.2.den) :=
    NagellLutz.pIntOfNat.to_comp.comp (NagellLutz.cRatDen.comp Computable.snd)
  have hc := NagellLutz.pIntMul.to_comp.comp hdA hdB
  have ha := NagellLutz.pIntMul.to_comp.comp (NagellLutz.cRatNum.comp Computable.fst) hdB
  have hb := NagellLutz.pIntMul.to_comp.comp (NagellLutz.cRatNum.comp Computable.snd) hdA
  have hneg {g : ℚ × ℚ → ℤ} (hg : Computable g) : Computable (fun ab => -g ab) :=
    NagellLutz.pIntNeg.to_comp.comp hg
  exact Computable.list_cons.comp ((hneg hc).pair (Computable.const (3, 0)))
    (Computable.list_cons.comp (hc.pair (Computable.const (0, 2)))
      (Computable.list_cons.comp ((hneg ha).pair (Computable.const (1, 0)))
        (Computable.list_cons.comp ((hneg hb).pair (Computable.const (0, 0)))
          (Computable.const ([] : Code)))))

private lemma cubicDegree (c a b : ℤ) (hc : c ≠ 0) :
    (poly (cubic c a b)).totalDegree = 3 := by
  simp only [poly, cubic, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    pow_zero, pow_one, mul_one, add_zero]
  have h : (MvPolynomial.C (-c) * (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ^ 3).totalDegree = 3 := by
    rw [MvPolynomial.totalDegree_mul_of_isDomain (by simp [hc]) (pow_ne_zero _ (MvPolynomial.X_ne_zero _)),
      MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X_pow, zero_add]
  rw [MvPolynomial.totalDegree_add_eq_left_of_totalDegree_lt, h]
  rw [h]
  apply lt_of_le_of_lt (MvPolynomial.totalDegree_add _ _)
  apply max_lt
  · exact lt_of_le_of_lt (MvPolynomial.totalDegree_mul _ _)
      (by rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X_pow]; decide)
  · apply lt_of_le_of_lt (MvPolynomial.totalDegree_add _ _)
    exact max_lt
      (lt_of_le_of_lt (MvPolynomial.totalDegree_mul _ _)
        (by rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]; decide))
      (by rw [MvPolynomial.totalDegree_C]; decide)

private lemma cubicEval {M : Type} [Field M] [CharZero M] (c a b : ℤ) (hc : c ≠ 0) (x y : M) :
    MvPolynomial.aeval ![x, y] (poly (cubic c a b)) = 0 ↔
      y ^ 2 = x ^ 3 + (a : M) / c * x + (b : M) / c := by
  have h : (c : M) ≠ 0 := by exact_mod_cast hc
  simp [poly, cubic]
  field_simp
  constructor <;> intro e <;> linear_combination e

private lemma pointInf (w : Code) (A B : ℚ) [(shortCurve A B).IsElliptic]
    (hz : ∀ x y, (x, y) ∈ Z w ↔ y ^ 2 = x ^ 3 + A * x + B) :
    (Z w).Infinite ↔ Infinite (shortCurve A B).toAffine.Point := by
  let E := (shortCurve A B).toAffine
  let g : Z w → E.Point := fun u => .some u.val.1 u.val.2
    ((shortCurve_nonsingular_iff _ _).mpr ((hz _ _).mp u.property))
  constructor
  · intro h
    have : Infinite (Z w) := h.to_subtype
    apply Infinite.of_injective g
    intro u v huv
    have eq := WeierstrassCurve.Affine.Point.some.inj huv
    exact Subtype.ext (Prod.ext eq.1 eq.2)
  · intro h hf
    have : Finite (Z w) := hf
    let f : Option (Z w) → E.Point := fun o => o.elim 0 g
    have sur : Function.Surjective f := by
      rintro (_ | ⟨x, y, hxy⟩)
      · exact ⟨none, rfl⟩
      · exact ⟨some ⟨(x, y), (hz x y).mpr ((shortCurve_nonsingular_iff x y).mp hxy)⟩, rfl⟩
    exact (not_finite_iff_infinite.mpr h) (Finite.of_surjective f sur)

private lemma poly_deriv_proportional {F : Type} [Field F] [CharZero F] (p q : F[X]) (hp : p ≠ 0)
    (h : p * derivative q = derivative p * q) : ∃ a : F, q = C a * p := by
  have hlc_deriv : ∀ f : F[X], 0 < f.natDegree →
      (derivative f).leadingCoeff = (f.natDegree : F) * f.leadingCoeff := by
    intro f hf
    have hnd : (derivative f).natDegree = f.natDegree - 1 := by
      apply le_antisymm (natDegree_derivative_le f)
      apply le_natDegree_of_ne_zero
      rw [coeff_derivative, Nat.sub_add_cancel hf]
      have hne1 : ((f.natDegree - 1 : ℕ) : F) + 1 ≠ 0 := by
        rw [Nat.cast_sub hf, Nat.cast_one, sub_add_cancel]
        exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt hf)
      have hne2 : f.coeff f.natDegree ≠ 0 :=
        leadingCoeff_ne_zero.mpr fun h0 => by simp [h0] at hf
      exact mul_ne_zero hne2 hne1
    rw [leadingCoeff, hnd, coeff_derivative, Nat.sub_add_cancel hf,
      leadingCoeff, Nat.cast_sub hf, Nat.cast_one]
    ring
  have hdeg : ∀ r : F[X], r ≠ 0 → p * derivative r = derivative p * r →
      r.natDegree = p.natDegree := by
    intro r hr hpr
    by_cases hp0 : p.natDegree = 0
    · have hdp : derivative p = 0 := derivative_eq_zero.mpr hp0
      rw [hdp, zero_mul] at hpr
      exact (derivative_eq_zero.mp ((mul_eq_zero.mp hpr).resolve_left hp)).trans hp0.symm
    · have hp_pos : 0 < p.natDegree := Nat.pos_of_ne_zero hp0
      have hdp0 : derivative p ≠ 0 := fun h0 => hp0 (derivative_eq_zero.mp h0)
      have hdr0 : derivative r ≠ 0 := fun h0 => by
        rw [h0, mul_zero] at hpr; exact mul_ne_zero hdp0 hr hpr.symm
      have hr0 : r.natDegree ≠ 0 := fun h0 => hdr0 (derivative_eq_zero.mpr h0)
      have hlc := congrArg leadingCoeff hpr
      rw [leadingCoeff_mul, leadingCoeff_mul, hlc_deriv p hp_pos,
        hlc_deriv r (Nat.pos_of_ne_zero hr0)] at hlc
      have hpl := leadingCoeff_ne_zero.mpr hp
      have hrl := leadingCoeff_ne_zero.mpr hr
      have hcast : (r.natDegree : F) = (p.natDegree : F) := by
        rw [← mul_assoc, mul_comm p.leadingCoeff] at hlc
        exact mul_right_cancel₀ hpl (mul_right_cancel₀ hrl hlc)
      exact_mod_cast hcast
  by_cases hq : q = 0
  · exact ⟨0, by simp [hq]⟩
  have hd : q.natDegree = p.natDegree := hdeg q hq h
  let a : F := q.leadingCoeff / p.leadingCoeff
  refine ⟨a, ?_⟩
  let r : F[X] := q - C a * p
  have hr_eq : p * derivative r = derivative p * r := by
    simp only [r, map_sub, derivative_mul, derivative_C, zero_mul, zero_add]
    linear_combination h
  have hr0 : r = 0 := by
    by_contra hr
    have hrd : r.natDegree = p.natDegree := hdeg r hr hr_eq
    have hcoeff : r.coeff p.natDegree = 0 := by
      simp only [r, coeff_sub, coeff_C_mul]
      rw [← hd, coeff_natDegree, hd, coeff_natDegree]
      have hpl := leadingCoeff_ne_zero.mpr hp
      dsimp only [a]; field_simp [hpl]; ring
    exact leadingCoeff_ne_zero.mpr hr (by rw [leadingCoeff, hrd, hcoeff])
  exact sub_eq_zero.mp hr0

private lemma wronskian_zero (a b : K) (disc : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    (p q r : K[X]) (hq : q ≠ 0) (hpq : IsCoprime p q)
    (hs : r ^ 2 = q * p ^ 3 + C a * p * q ^ 3 + C b * q ^ 4) :
    q * derivative p = derivative q * p := by
  let U := 3 * p ^ 2 * q + C a * q ^ 3
  let V := p ^ 3 + 3 * C a * p * q ^ 2 + 4 * C b * q ^ 3
  let W := q * derivative p - derivative q * p
  let S := 6 * C a * p ^ 2 - 9 * C b * p * q + 16 * C a ^ 2 * q ^ 2
  let R := -18 * C a * p * q + 27 * C b * q ^ 2
  let d := 4 * (4 * a ^ 3 + 27 * b ^ 2)
  have hd : d ≠ 0 := mul_ne_zero (by norm_num) disc
  have res : S * U + R * V = C d * q ^ 5 := by
    simp only [S, U, R, V, d, map_mul, map_add, map_pow, map_ofNat]; ring
  have der : U * derivative p + V * derivative q = 2 * r * derivative r := by
    have h := congrArg derivative hs
    simp only [derivative_add, derivative_mul, derivative_pow, derivative_C] at h
    norm_num at h; simp only [map_ofNat] at h; dsimp [U, V]; linear_combination -h
  have eu : p * U + q * V = 4 * r ^ 2 := by rw [hs]; unfold U V; ring
  have hu : U * W = r * (2 * q * derivative r - 4 * r * derivative q) := by
    unfold W; linear_combination q * der - derivative q * eu
  have hv : V * W = r * (4 * r * derivative p - 2 * p * derivative r) := by
    unfold W; linear_combination derivative p * eu - p * der
  have hcop : IsCoprime V q := by
    obtain ⟨s, t, e⟩ := (show IsCoprime (p ^ 3) q from hpq.pow_left)
    exact ⟨s, t - s * (3 * C a * p * q + 4 * C b * q ^ 2), by unfold V; linear_combination e⟩
  have hw : r ∣ W := by
    have hdv : r ∣ C d * q ^ 5 * W := by
      rw [← res, add_mul, mul_assoc, mul_assoc R, hu, hv]
      exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
        (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
    have hqv : r ∣ q ^ 5 * W := by
      convert dvd_mul_of_dvd_right hdv (C d⁻¹) using 1
      rw [← mul_assoc, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hd, map_one, one_mul]
    obtain ⟨s, t, e⟩ := (show IsCoprime V (q ^ 5) from hcop.pow_right)
    rw [← one_mul W, ← e, add_mul, mul_assoc, mul_assoc t]
    exact dvd_add (dvd_mul_of_dvd_right ⟨_, hv⟩ _) (dvd_mul_of_dvd_right hqv _)
  apply sub_eq_zero.mp; change W = 0
  by_contra hn
  obtain ⟨z, hz⟩ := hw
  have hr : r ≠ 0 := left_ne_zero_of_mul (hz ▸ hn : r * z ≠ 0)
  have hzn : z ≠ 0 := right_ne_zero_of_mul (hz ▸ hn : r * z ≠ 0)
  let m := max p.natDegree q.natDegree
  have hp : p.natDegree ≤ m := le_max_left _ _
  have hq' : q.natDegree ≤ m := le_max_right _ _
  have hm : 0 < m := by
    by_contra! he
    apply hn
    simp [W, derivative_of_natDegree_zero (show p.natDegree = 0 by omega),
      derivative_of_natDegree_zero (show q.natDegree = 0 by omega)]
  have hr' : r.natDegree ≤ 2 * m := by
    have h : (r ^ 2).natDegree ≤ 4 * m := by rw [hs]; compute_degree; omega
    rw [natDegree_pow] at h; omega
  have du : U * z = 2 * q * derivative r - 4 * r * derivative q := by
    apply mul_left_cancel₀ hr; rw [← hu, hz]; ring
  have dv : V * z = 4 * r * derivative p - 2 * p * derivative r := by
    apply mul_left_cancel₀ hr; rw [← hv, hz]; ring
  have dp := natDegree_derivative_le p
  have dq := natDegree_derivative_le q
  have dr := natDegree_derivative_le r
  have bu : (U * z).natDegree ≤ 3 * m - 1 := by rw [du]; compute_degree; omega
  have bv : (V * z).natDegree ≤ 3 * m - 1 := by rw [dv]; compute_degree; omega
  by_cases h : p.natDegree ≤ q.natDegree
  · have bs : S.natDegree ≤ 2 * m := by unfold S; compute_degree; omega
    have br : R.natDegree ≤ 2 * m := by unfold R; compute_degree; omega
    have hbound : (C d * q ^ 5 * z).natDegree ≤ 5 * m - 1 := by
      rw [← res, add_mul, mul_assoc, mul_assoc R]
      exact (natDegree_add_le _ _).trans
        (max_le (natDegree_mul_le.trans (by omega)) (natDegree_mul_le.trans (by omega)))
    rw [natDegree_mul (mul_ne_zero (by simp [hd]) (pow_ne_zero _ hq)) hzn,
      natDegree_mul (by simp [hd]) (pow_ne_zero _ hq), natDegree_pow] at hbound
    unfold m at *; omega
  · have hvd : V.natDegree = 3 * m := by
      have lt : (3 * C a * p * q ^ 2 + 4 * C b * q ^ 3).natDegree < (p ^ 3).natDegree := by
        rw [natDegree_pow]
        apply lt_of_le_of_lt (b := 3 * p.natDegree - 1)
        · compute_degree; omega
        omega
      unfold V; rw [add_assoc, natDegree_add_eq_left_of_natDegree_lt lt, natDegree_pow]
      unfold m; omega
    have hvn : V ≠ 0 := fun e => by rw [e, natDegree_zero] at hvd; omega
    rw [natDegree_mul hvn hzn, hvd] at bv; omega

private lemma noParam (a b : K) (disc : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (x y : RatFunc K)
    (h : y ^ 2 = x ^ 3 + algebraMap K (RatFunc K) a * x + algebraMap K (RatFunc K) b) :
    IsAlgebraic K x ∧ IsAlgebraic K y := by
  let p := x.num
  let q := x.denom
  let j := algebraMap K[X] (RatFunc K)
  have hj : Function.Injective j := IsFractionRing.injective _ _
  have hq : q ≠ 0 := RatFunc.denom_ne_zero x
  have hq' : j q ≠ 0 := (map_ne_zero_iff j hj).mpr hq
  have hx : j p / j q = x := RatFunc.num_div_denom x
  have hc (t : K) : j (C t) = algebraMap K (RatFunc K) t :=
    (IsScalarTower.algebraMap_apply K K[X] (RatFunc K) t).symm
  let f := q * p ^ 3 + C a * p * q ^ 3 + C b * q ^ 4
  have he : (y * j q ^ 2) ^ 2 = j f := by
    simp only [f, map_add, map_mul, map_pow, hc, mul_pow, h, ← hx]; field_simp
  have hi : IsIntegral K[X] (y * j q ^ 2) :=
    IsIntegral.of_pow (n := 2) (by norm_num) (by rw [he]; exact isIntegral_algebraMap)
  obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  have hs : r ^ 2 = f := hj (by rw [map_pow, show j r = y * j q ^ 2 from hr, he])
  obtain ⟨t, ht⟩ := poly_deriv_proportional q p hq
    (wronskian_zero a b disc p q r hq (RatFunc.isCoprime_num_denom x) hs)
  rw [ht, map_mul, hc, mul_div_cancel_right₀ _ hq'] at hx
  have ha : IsAlgebraic K x := hx ▸ isAlgebraic_algebraMap t
  refine ⟨ha, ?_⟩
  have hy : IsIntegral K (y ^ 2) := by
    rw [h]
    exact ((ha.isIntegral.pow 3).add (isIntegral_algebraMap.mul ha.isIntegral)).add
      isIntegral_algebraMap
  exact (IsIntegral.of_pow (by norm_num : 0 < 2) hy).isAlgebraic

open Conjectures.CenterManuscripts.PlaneHighAux (U V trU) in
private lemma cubicOne (c a b : ℤ) (hc : c ≠ 0)
    (disc : 4 * ((a : ℚ) / c) ^ 3 + 27 * ((b : ℚ) / c) ^ 2 ≠ 0) : one (cubic c a b) := by
  let A := (a : K) / c
  let B := (b : K) / c
  let E := shortCurve A B
  have hcK : (c : K) ≠ 0 := by exact_mod_cast hc
  have hd : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 := by
    have h := (map_ne_zero_iff (algebraMap ℚ K) (algebraMap ℚ K).injective).mpr disc
    simpa [A, B] using h
  have : E.IsElliptic := (isElliptic_shortCurve_iff A B).mpr hd
  refine ⟨?_, ?_, ?_⟩
  · let e := Bivariate.equivMvPolynomial K
    have hir : Irreducible (e E.toAffine.polynomial) :=
      (MulEquiv.irreducible_iff e.toMulEquiv).mpr E.toAffine.irreducible_polynomial
    have hunit : IsUnit (MvPolynomial.C (c : K) : MvPolynomial (Fin 2) K) :=
      (isUnit_iff_ne_zero.mpr hcK).map MvPolynomial.C
    unfold absq
    rw [show MvPolynomial.map (Int.castRingHom K) (poly (cubic c a b)) =
        MvPolynomial.C (c : K) * e E.toAffine.polynomial by
      have hA : MvPolynomial.C (c : K) * (MvPolynomial.C A : MvPolynomial (Fin 2) K) =
          MvPolynomial.C (a : K) := by rw [← map_mul, show (c : K) * A = a by unfold A; field_simp]
      have hB : MvPolynomial.C (c : K) * (MvPolynomial.C B : MvPolynomial (Fin 2) K) =
          MvPolynomial.C (b : K) := by rw [← map_mul, show (c : K) * B = b by unfold B; field_simp]
      simp only [map_intCast] at hA hB
      simp [poly, cubic, E, WeierstrassCurve.Affine.polynomial, e,
        Bivariate.equivMvPolynomial_C_C, Bivariate.equivMvPolynomial_C_X,
        Bivariate.equivMvPolynomial_X]
      linear_combination MvPolynomial.X 0 * hA + hB]
    exact (irreducible_isUnit_mul hunit).mpr hir
  · intro h
    let x := U E.toAffine
    let y := V E.toAffine
    have eq := Conjectures.CenterManuscripts.PlaneCandidateTables.JacobianDescent.shortCurve_V_sq A B
    have : CharZero E.toAffine.FunctionField :=
      charZero_of_injective_algebraMap (algebraMap K E.toAffine.FunctionField).injective
    have hz : MvPolynomial.aeval ![x, y] (poly (cubic c a b)) = 0 := by
      have h0 := (cubicEval c a b hc x y).mpr (by simpa [x, y, E, A, B] using eq)
      rw [← h0]; simp only [MvPolynomial.aeval_def]; congr 1; exact Subsingleton.elim _ _
    exact trU E.toAffine (h.2 E x y hz).1
  · rintro ⟨x, y, he, hn⟩
    apply hn; apply noParam A B hd
    have he' : @MvPolynomial.aeval ℤ (RatFunc K) (Fin 2) _ _ (Ring.toIntAlgebra (RatFunc K))
        ![x, y] (poly (cubic c a b)) = 0 := by
      rw [← he]; simp only [MvPolynomial.aeval_def]; congr 1; exact Subsingleton.elim _ _
    simpa [A, B] using (cubicEval c a b hc x y).mp he'

lemma shortCode_spec (A B : ℚ) (hΔ : VeluStrip.shortDisc A B ≠ 0) :
    let l := shortCode (A, B)
    Cpred l ∧
    (∀ x y : ℚ, (x, y) ∈ Z l ↔ y ^ 2 = x ^ 3 + A * x + B) ∧
    (∀ t : Option ℚ, t ∈ ([none] : List (Option ℚ)) ↔ t ∈ Dset l) ∧
    ((Z l).Infinite ↔ Infinite (shortCurve A B).toAffine.Point) := by
  have hdA_ne : (A.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr A.den_nz
  have hdB_ne : (B.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr B.den_nz
  let c : ℤ := Int.ofNat A.den * Int.ofNat B.den
  let a : ℤ := A.num * Int.ofNat B.den
  let b : ℤ := B.num * Int.ofNat A.den
  have hc_ne : c ≠ 0 := by
    dsimp [c]; exact mul_ne_zero (by exact_mod_cast A.den_nz) (by exact_mod_cast B.den_nz)
  have hcQ_ne : (c : ℚ) ≠ 0 := by exact_mod_cast hc_ne
  have ha : A = (a : ℚ) / c := by
    dsimp [a, c]; push_cast
    conv_lhs => rw [← Rat.num_div_den A]
    field_simp [hdA_ne, hdB_ne]
  have hb : B = (b : ℚ) / c := by
    dsimp [b, c]; push_cast
    conv_lhs => rw [← Rat.num_div_den B]
    field_simp [hdA_ne, hdB_ne]
  have hE : (shortCurve A B).IsElliptic :=
    (VeluBridge.shortDisc_ne_zero_iff_isElliptic A B).mp hΔ
  have hz : ∀ x y : ℚ, (x, y) ∈ Z (shortCode (A, B)) ↔ y ^ 2 = x ^ 3 + A * x + B := by
    intro x y; change MvPolynomial.aeval ![x, y] (poly (cubic c a b)) = 0 ↔ _
    rw [cubicEval c a b hc_ne x y, ← ha, ← hb]
  have hdisc : 4 * ((a : ℚ) / c) ^ 3 + 27 * ((b : ℚ) / c) ^ 2 ≠ 0 := by
    rw [← ha, ← hb]; exact (isElliptic_shortCurve_iff A B).mp hE
  have hnbad : ∀ v : Pt, ¬ bad (shortCode (A, B)) v := by
    rintro ⟨x, y⟩ ⟨hmem, hd⟩
    have hx := hd 0; have hy := hd 1
    have hn := (shortCurve_nonsingular_iff (a := A) (b := B) x y).mpr ((hz x y).mp hmem)
    simp [shortCode, cubic, poly] at hx hy
    have hy0 : 2 * y = 0 := by rw [hy]; ring
    have hx0 : 3 * x ^ 2 + A = 0 := by
      have hmul : (B.den : ℚ) * (3 * x ^ 2 * A.den + A.num) = 0 := by linear_combination -hx
      have h0 : 3 * x ^ 2 * A.den + A.num = 0 := (mul_eq_zero.mp hmul).resolve_left hdB_ne
      rw [ha]; dsimp [a, c]; push_cast
      field_simp [hdA_ne, hdB_ne]
      rw [mul_zero]; exact h0
    rcases shortCurve_grad_ne_zero hn with h | h
    · exact h hy0
    · exact h hx0
  have hD : ∀ t : Option ℚ, t ∈ ([none] : List (Option ℚ)) ↔ t ∈ Dset (shortCode (A, B)) := by
    intro t
    cases t with
    | none =>
      simp [Dset, shortCode, cubic]
    | some q =>
      simp [Dset, shortCode, cubic, hdA_ne, hdB_ne]
  exact ⟨⟨cubicOne c a b hc_ne hdisc, cubicDegree c a b hc_ne, hnbad⟩,
    hz, hD, pointInf (shortCode (A, B)) A B hz⟩

end Conjectures.CenterManuscripts.PccqAuxV1

open Conjectures.CenterManuscripts.PccqAuxV1 in
theorem Conjectures.CenterManuscripts.PlaneGenusOneModel.vPlaneCubicCompactQuery : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let Z := fun l : List (ℤ × ℕ × ℕ) => {u : ℚ × ℚ | MvPolynomial.aeval ![u.1,u.2] (poly l) = 0}; let absq := fun l => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)); let high := fun l : List (ℤ × ℕ × ℕ) => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)) ∧ ∀ E : WeierstrassCurve (AlgebraicClosure ℚ), ∀ [h : E.IsElliptic], ∀ x y : E.toAffine.FunctionField, MvPolynomial.aeval ![x,y] (poly l) = 0 → IsAlgebraic (AlgebraicClosure ℚ) x ∧ IsAlgebraic (AlgebraicClosure ℚ) y; let K := AlgebraicClosure ℚ; let par := fun l => ∃ x y : RatFunc K, MvPolynomial.aeval ![x,y] (poly l) = 0 ∧ ¬ (IsAlgebraic K x ∧ IsAlgebraic K y); let one := fun l => absq l ∧ ¬ high l ∧ ¬ par l; let bad := fun l (u : ℚ × ℚ) => u ∈ Z l ∧ ∀ i : Fin 2, MvPolynomial.aeval ![u.1,u.2] (MvPolynomial.pderiv i (poly l)) = 0; ∃ f : List (ℤ × ℕ × ℕ) →. List (ℤ × ℕ × ℕ), Partrec f ∧ ∀ l, one l → (poly l).totalDegree = 3 → (∀ v, ¬ bad l v) → ∃ w ∈ f l, one w ∧ (∀ v, ¬ bad w v) ∧ (3 ≤ (poly w).totalDegree ∧ (poly w).totalDegree ≤ 16) ∧ ((Z l).Infinite ↔ (Z w).Nonempty) ∧ ((Z l).Infinite ↔ (Z w).Infinite)) := by
  classical
  intro poly_ Z_ absq_ high_ K_ par_ one_ bad_
  obtain ⟨f1, hf1p, hf1s⟩ := Conjectures.CenterManuscripts.GenusOneMapSearch
  have hFinTarget := Conjectures.CenterManuscripts.GenusOneFiniteImageTarget
  obtain ⟨gpull, hgp, hgs⟩ := Conjectures.CenterManuscripts.GenusOnePullbackTable
  obtain ⟨pad, hpp, hps⟩ := Conjectures.CenterManuscripts.PlaneGenusOneModel.vCubicPaddedDivisor
  obtain ⟨strip, hstripp, hstrips⟩ := VeluBridge.velu_strip_to_16
    (fun {A₁ B₁ A₂ B₂} h1 h2 φ hfin =>
      @Conjectures.CenterManuscripts.PlaneCandidateTables.JacobianDescent.finite_of_algHom_elliptic
        A₁ B₁ A₂ B₂ h1 h2 φ hfin)
    CoreHilbert.exists_prime_torsion_ge_17
    CoreHilbert.velu_v5_j_step
  let torsXs : DType → List ℚ := fun t =>
    ((Conjectures.CenterManuscripts.PlaneCandidateTables.NagellLutz.shortTorsionList t.1 t.2.1).map Prod.fst).dedup
  have hfstMap : Primrec (fun l : List Pt => l.map Prod.fst) :=
    Primrec.list_map Primrec.id (Primrec.fst.comp Primrec.snd).to₂
  have cTorsXs : Computable torsXs :=
    VeluBridge.cDedup.comp (hfstMap.to_comp.comp
      (Computable.comp
        (f := fun ab : ℚ × ℚ => Conjectures.CenterManuscripts.PlaneCandidateTables.NagellLutz.shortTorsionList ab.1 ab.2)
        (g := fun t : DType => (t.1, t.2.1))
        Conjectures.CenterManuscripts.PlaneCandidateTables.NagellLutz.computable_shortTorsionList
        (Computable.fst.pair (Computable.fst.comp Computable.snd))))
  let stripArg : DType → Code × (List Pt × List (Option ℚ)) := fun t =>
    let res := strip (t.1, t.2.1)
    (shortCode (res.1, res.2.1),
      ((Conjectures.CenterManuscripts.PlaneCandidateTables.NagellLutz.shortTorsionList res.1 res.2.1).dedup,
        [none]))
  have cStripArg : Computable stripArg := by
    have hres : Computable (fun t : DType => strip (t.1, t.2.1)) :=
      hstripp.comp (Computable.fst.pair (Computable.fst.comp Computable.snd))
    have hAB : Computable (fun t : DType => ((strip (t.1, t.2.1)).1, (strip (t.1, t.2.1)).2.1)) :=
      (Computable.fst.comp hres).pair (Computable.fst.comp (Computable.snd.comp hres))
    have hcode : Computable (fun t : DType => shortCode ((strip (t.1, t.2.1)).1, (strip (t.1, t.2.1)).2.1)) :=
      cShortCode.comp hAB
    have hB : Computable (fun t : DType =>
        (Conjectures.CenterManuscripts.PlaneCandidateTables.NagellLutz.shortTorsionList
          (strip (t.1, t.2.1)).1 (strip (t.1, t.2.1)).2.1).dedup) :=
      VeluBridge.cDedup.comp
        (Computable.comp
          (f := fun ab : ℚ × ℚ => Conjectures.CenterManuscripts.PlaneCandidateTables.NagellLutz.shortTorsionList ab.1 ab.2)
          (g := fun t : DType => ((strip (t.1, t.2.1)).1, (strip (t.1, t.2.1)).2.1))
          Conjectures.CenterManuscripts.PlaneCandidateTables.NagellLutz.computable_shortTorsionList
          hAB)
    exact hcode.pair (hB.pair (Computable.const ([none] : List (Option ℚ))))
  let next : Code → DType → List Pt → Part Code := fun l t pull =>
    Option.casesOn pull.head? (Part.some l) fun _ => pad (stripArg t)
  have rNext : Partrec₂ (fun (lt : Code × DType) (pull : List Pt) => next lt.1 lt.2 pull) := by
    have hpp' : Partrec (fun (ltp : (Code × DType) × List Pt) => pad (stripArg ltp.1.2)) :=
      hpp.comp (cStripArg.comp (Computable.snd.comp Computable.fst))
    have rr : Partrec₂ (fun (ltp : (Code × DType) × List Pt) (_ : Pt) => pad (stripArg ltp.1.2)) :=
      hpp'.comp Computable.fst
    exact Partrec.optionCasesOn_right
      (Primrec.list_head?.to_comp.comp Computable.snd)
      (Computable.fst.comp Computable.fst) rr
  refine ⟨fun l => (f1 l).bind fun t => (gpull (l, t, torsXs t)).bind fun pull => next l t pull,
    hf1p.bind ((hgp.comp (Computable.fst.pair (Computable.snd.pair (cTorsXs.comp Computable.snd)))).bind rNext),
    ?_⟩
  intro l hl hdeg hnbad
  obtain ⟨t, ht, hgood⟩ := hf1s l hl
  have hEt : (Conjectures.CenterManuscripts.PlaneCandidateTables.JacobianDescent.shortCurve t.1 t.2.1).IsElliptic :=
    hgood.1
  have hΔt : VeluStrip.shortDisc t.1 t.2.1 ≠ 0 :=
    (VeluBridge.shortDisc_ne_zero_iff_isElliptic t.1 t.2.1).mpr hEt
  obtain ⟨pull, hpull, _, hpmem⟩ := hgs l hl t hgood (torsXs t)
  have hmem_l : ∀ u ∈ pull, u ∈ Z l ∧ ¬ bad l u := fun u hu => ((hpmem u).mp hu).1
  cases pull with
  | nil =>
    refine ⟨l, Part.mem_bind ht (Part.mem_bind hpull (Part.mem_some l)),
      hl, hnbad, by omega, ?_, Iff.rfl⟩
    refine ⟨Set.Infinite.nonempty, fun ⟨u, hu⟩ hfin => ?_⟩
    have hS : u ∈ {v : Pt | v ∈ Z l ∧ ¬ bad l v} := ⟨hu, hnbad u⟩
    have hWfin : Finite (Conjectures.CenterManuscripts.PlaneCandidateTables.JacobianDescent.shortCurve t.1 t.2.1).toAffine.Point :=
      hFinTarget l hl hfin ⟨u, hS⟩ t hgood
    have hhit : u ∈ ([] : List Pt) := (hpmem u).mpr ⟨hS, by
      by_cases hd : MvPolynomial.aeval ![u.1, u.2] (poly t.2.2.2.2) = 0
      · exact Or.inl hd
      · right
        have hevq : ∀ (m : Code),
            MvPolynomial.aeval ![u.1, u.2] (MvPolynomial.map (Int.castRingHom ℚ) (poly m)) =
              MvPolynomial.aeval ![u.1, u.2] (poly m) := fun m => by
          rw [← algebraMap_int_eq, MvPolynomial.aeval_map_algebraMap]
        obtain ⟨c, hc⟩ := hgood.2.2.2
        have h0 := congrArg (MvPolynomial.aeval ![u.1, u.2]) hc
        simp only [map_sub, map_add, map_mul, map_pow, MvPolynomial.aeval_C, hevq,
          Algebra.algebraMap_self, RingHom.id_apply] at h0
        have hz : MvPolynomial.aeval ![u.1, u.2] (poly l) = 0 := hu
        rw [hz, zero_mul] at h0
        set R := MvPolynomial.aeval ![u.1, u.2] (poly t.2.2.1)
        set Sv := MvPolynomial.aeval ![u.1, u.2] (poly t.2.2.2.1)
        set Dv := MvPolynomial.aeval ![u.1, u.2] (poly t.2.2.2.2)
        have hns : (Conjectures.CenterManuscripts.PlaneCandidateTables.JacobianDescent.shortCurve t.1 t.2.1).toAffine.Nonsingular
            (R / Dv) (Sv / Dv) := by
          rw [← WeierstrassCurve.Affine.equation_iff_nonsingular, WeierstrassCurve.Affine.equation_iff]
          simp only; field_simp [hd]; linear_combination h0
        let P : (Conjectures.CenterManuscripts.PlaneCandidateTables.JacobianDescent.shortCurve t.1 t.2.1).toAffine.Point :=
          WeierstrassCurve.Affine.Point.some (R / Dv) (Sv / Dv) hns
        have : Finite (Conjectures.CenterManuscripts.PlaneCandidateTables.JacobianDescent.shortCurve t.1 t.2.1).toAffine.Point := hWfin
        have hm := (Conjectures.CenterManuscripts.PlaneCandidateTables.NagellLutz.mem_shortTorsionList_iff
          t.1 t.2.1 (R / Dv) (Sv / Dv)).mpr ⟨hns, addOrderOf P, addOrderOf_pos P, addOrderOf_nsmul_eq_zero P⟩
        exact List.mem_dedup.mpr (List.mem_map.mpr ⟨(R / Dv, Sv / Dv), hm, rfl⟩)⟩
    simp at hhit
  | cons u₀ us =>
    have hu₀ : u₀ ∈ Z l ∧ ¬ bad l u₀ := hmem_l u₀ List.mem_cons_self
    obtain ⟨hΔ', hfinIff, _, _, hlen15, _⟩ := hstrips t.1 t.2.1 hΔt
    set res := strip (t.1, t.2.1)
    set A' := res.1
    set B' := res.2.1
    have hE' : (Conjectures.CenterManuscripts.PlaneCandidateTables.JacobianDescent.shortCurve A' B').IsElliptic :=
      (VeluBridge.shortDisc_ne_zero_iff_isElliptic A' B').mp hΔ'
    obtain ⟨hC', hz', hD', hinf'⟩ := shortCode_spec A' B' hΔ'
    let Blist : List Pt :=
      (Conjectures.CenterManuscripts.PlaneCandidateTables.NagellLutz.shortTorsionList A' B').dedup
    have hBmem : ∀ u ∈ Blist, u ∈ Z (shortCode (A', B')) := by
      intro u hu
      have hm : u ∈ Conjectures.CenterManuscripts.PlaneCandidateTables.NagellLutz.shortTorsionList A' B' :=
        List.mem_dedup.mp hu
      obtain ⟨hns, _⟩ := (Conjectures.CenterManuscripts.PlaneCandidateTables.NagellLutz.mem_shortTorsionList_iff
        A' B' u.1 u.2).mp hm
      exact (hz' u.1 u.2).mpr
        ((Conjectures.CenterManuscripts.PlaneCandidateTables.JacobianDescent.shortCurve_nonsingular_iff u.1 u.2).mp hns)
    have hpos : 0 < Blist.length + ([none] : List (Option ℚ)).length := by simp
    obtain ⟨w, hw, hwone, hwnbad, hwdeg, ⟨e⟩⟩ :=
      hps (shortCode (A', B')) Blist [none] hC' (List.nodup_dedup _) (List.nodup_singleton _)
        hBmem hD' hpos
    have hinfEq : (Z l).Infinite ↔ (Z (shortCode (A', B'))).Infinite := by
      have h1 : (Z l).Infinite ↔ Infinite
          (Conjectures.CenterManuscripts.PlaneCandidateTables.JacobianDescent.shortCurve t.1 t.2.1).toAffine.Point := by
        constructor
        · intro hi; by_contra hnf
          have hfinE : Finite
              (Conjectures.CenterManuscripts.PlaneCandidateTables.JacobianDescent.shortCurve t.1 t.2.1).toAffine.Point :=
            not_infinite_iff_finite.mp hnf
          obtain ⟨hd1, hnc, hwe⟩ := hgood.2
          have hwe' : MvPolynomial.map (Int.castRingHom ℚ) (poly l) ∣
              MvPolynomial.map (Int.castRingHom ℚ) (poly t.2.2.2.1) ^ 2 *
              MvPolynomial.map (Int.castRingHom ℚ) (poly t.2.2.2.2) ^ 3 -
              (MvPolynomial.map (Int.castRingHom ℚ) (poly t.2.2.1) ^ 3 +
               MvPolynomial.C t.1 * MvPolynomial.map (Int.castRingHom ℚ) (poly t.2.2.1) *
                 MvPolynomial.map (Int.castRingHom ℚ) (poly t.2.2.2.2) ^ 2 +
               MvPolynomial.C t.2.1 * MvPolynomial.map (Int.castRingHom ℚ) (poly t.2.2.2.2) ^ 3) *
              MvPolynomial.map (Int.castRingHom ℚ) (poly t.2.2.2.2) ^ 2 := by
            convert dvd_mul_of_dvd_left hwe (MvPolynomial.map (Int.castRingHom ℚ) (poly t.2.2.2.2) ^ 2) using 1
            ring
          exact hi (Conjectures.CenterManuscripts.PlaneCandidateTables.JacobianDescent.finite_zeros_of_finite_elliptic
            hl t.1 t.2.1 t.2.2.1 t.2.2.2.2 t.2.2.2.1 t.2.2.2.2 hd1 hd1 hnc hwe' hfinE)
        · intro hi hf
          exact (not_finite_iff_infinite.mpr hi) (hFinTarget l hl hf ⟨u₀, hu₀⟩ t hgood)
      have h2 : Infinite
          (Conjectures.CenterManuscripts.PlaneCandidateTables.JacobianDescent.shortCurve t.1 t.2.1).toAffine.Point ↔
          Infinite (Conjectures.CenterManuscripts.PlaneCandidateTables.JacobianDescent.shortCurve A' B').toAffine.Point := by
        rw [← not_finite_iff_infinite, ← not_finite_iff_infinite]
        exact not_congr hfinIff
      exact h1.trans (h2.trans hinf'.symm)
    have go : (Z (shortCode (A', B'))).Infinite → (Z w).Infinite := by
      intro hi
      have fr : ({x : Pt | x ∈ Blist}).Finite :=
        Blist.toFinset.finite_toSet.subset fun _ h => List.mem_toFinset.mpr h
      exact Set.infinite_coe_iff.mp (e.infinite_iff.mpr (Set.infinite_coe_iff.mpr (hi.sdiff fr)))
    have back : (Z w).Nonempty → (Z (shortCode (A', B'))).Infinite := by
      rintro ⟨z, hz⟩ hf
      obtain ⟨a, ha, hna⟩ := e ⟨z, hz⟩
      have hfinE' : Finite
          (Conjectures.CenterManuscripts.PlaneCandidateTables.JacobianDescent.shortCurve A' B').toAffine.Point := by
        by_contra hni
        exact (not_finite_iff_infinite.mp hni |> hinf'.mpr) hf
      have hns := (Conjectures.CenterManuscripts.PlaneCandidateTables.JacobianDescent.shortCurve_nonsingular_iff a.1 a.2).mpr
        ((hz' a.1 a.2).mp ha)
      let P : (Conjectures.CenterManuscripts.PlaneCandidateTables.JacobianDescent.shortCurve A' B').toAffine.Point :=
        WeierstrassCurve.Affine.Point.some a.1 a.2 hns
      have : Finite (Conjectures.CenterManuscripts.PlaneCandidateTables.JacobianDescent.shortCurve A' B').toAffine.Point := hfinE'
      have hm := (Conjectures.CenterManuscripts.PlaneCandidateTables.NagellLutz.mem_shortTorsionList_iff
        A' B' a.1 a.2).mpr ⟨hns, addOrderOf P, addOrderOf_pos P, addOrderOf_nsmul_eq_zero P⟩
      exact hna (List.mem_dedup.mpr hm)
    have hdegB : 3 ≤ (poly w).totalDegree ∧ (poly w).totalDegree ≤ 16 := by
      change (poly w).totalDegree = max 3 (Blist.length + ([none] : List (Option ℚ)).length) at hwdeg
      have hle : Blist.length ≤ 15 := hlen15
      simp only [List.length_singleton] at hwdeg
      omega
    exact ⟨w, Part.mem_bind ht (Part.mem_bind hpull hw), hwone, hwnbad, hdegB,
      ⟨fun i => (go (hinfEq.mp i)).nonempty, fun h => hinfEq.mpr (back h)⟩,
      ⟨fun i => go (hinfEq.mp i), fun h => hinfEq.mpr (back h.nonempty)⟩⟩
