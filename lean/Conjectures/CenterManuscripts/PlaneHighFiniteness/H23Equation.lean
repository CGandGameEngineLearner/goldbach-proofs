import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M117

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/Curve/Weierstrass/Equation.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open Finset LaurentSeries
open Modular (coeffSubring)
open HahnSeries (single)
open scoped LaurentSeries Polynomial

noncomputable section

namespace LaurentSeries

variable {R : Type*} [CommRing R] {y y' z z' : R⸨X⸩} {d e w : ℤ} {a b : R}
  (hy : StartsWith y d 1) (pos : 0 < w) (near : StartsWith (y' - y) (w + d) a)
include hy pos near

theorem StartsWith.mul_sub (hz : StartsWith z e 1) (near_z : StartsWith (z' - z) (w + e) b) :
    StartsWith (y' * z' - y * z) (w + (d + e)) (a + b) := by

  have first := near.mul hz
  have hy' : StartsWith y' d 1 := hy.le_orderTop_sub_iff.1 near.le_orderTop
  have second := hy'.mul near_z
  rw [add_left_comm, ← add_assoc] at second
  convert first.add second using 1 <;> ring

theorem StartsWith.pow_sub (n : ℕ) : StartsWith (y' ^ n - y ^ n) (w + n * d) (n * a) := by
  induction n with
  | zero => exact ⟨by simp, by simp⟩
  | succ n ih =>
    simpa [pow_succ, add_mul] using StartsWith.mul_sub (by simpa using hy.pow n) pos ih hy near

end LaurentSeries

theorem Nat.Coprime.mul_add_mul_injective {q k : ℕ} (coprime : q.Coprime k) :
    Function.Injective fun p : Fin q × ℕ ↦ p.1 * k + p.2 * q := by
  rintro ⟨i, j⟩ ⟨i', j'⟩ (eq : i * k + j * q = i' * k + j' * q)
  have congruent : i * k ≡ i' * k [MOD q] := by simpa [Nat.ModEq] using congr($eq % q)
  obtain rfl : i = i' :=
    Fin.ext ((congruent.cancel_right_of_coprime coprime).eq_of_lt_of_lt i.2 i'.2)
  simpa [i.pos.ne'] using eq

namespace Weierstrass

variable {R R' A B : Type*} [CommRing R] [CommRing R'] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R' B] {q k w : ℕ}

variable (q k) in

abbrev Term : Type := {p : Fin q × Fin k // p.1 * k + p.2 * q < k * q}

namespace Term

def swap : Term q k ≃ Term k q := (Equiv.prodComm ..).subtypeEquiv (by simp [add_comm, mul_comm])

theorem card_le : Fintype.card (Term q k) ≤ q * k := (Fintype.card_subtype_le _).trans (by simp)

variable (p : Term q k)

def weight : ℕ := k * q - (p.1.1 * k + p.1.2 * q)

def monomial (y f : A) : A := f ^ (p.1.1 : ℕ) * y ^ (p.1.2 : ℕ)

theorem weight_pos : 0 < p.weight := Nat.sub_pos_of_lt p.2

theorem weight_add : p.weight + (p.1.1 * k + p.1.2 * q) = k * q := Nat.sub_add_cancel p.2.le

theorem sum_filter_weight (coprime : q.Coprime k) (d : Term q k → R) :
    ∑ r with r.weight = p.weight, d r = d p := by
  refine sum_eq_single_of_mem p (by simp) fun r hr ne ↦ ?_
  have same : (r.1.1, (r.1.2 : ℕ)) = (p.1.1, (p.1.2 : ℕ)) :=
    coprime.mul_add_mul_injective (by grind [p.weight_add, r.weight_add])
  grind

theorem startsWith {y f : R⸨X⸩} (hy : StartsWith y (-q) 1) (hf : StartsWith f (-k) 1) :
    StartsWith (p.monomial y f) (p.weight - k * q) 1 := by
  have degree : (p.weight - k * q : ℤ) = p.1.1 * -k + p.1.2 * -q := by grind [p.weight_add]
  simpa [degree] using! (hf.pow p.1.1).mul (hy.pow p.1.2)

theorem coeff_sum_sub_mem {y f : R⸨X⸩} (hy : StartsWith y (-q) 1) (hf : StartsWith f (-k) 1)
    (coprime : q.Coprime k) {N : AddSubgroup R} {d : Term q k → R}
    (absorbs : ∀ a ∈ N, ∀ (p : Term q k) l, a * (p.monomial y f).coeff l ∈ N)
    (mem : ∀ l < (w - k * q : ℤ), (∑ p, d p • p.monomial y f).coeff l ∈ N) :
    (∑ p, d p • p.monomial y f).coeff (w - k * q) - ∑ p with p.weight = w, d p ∈ N := by

  induction w using Nat.strong_induction_on with | _ w ih
  have lower (p : Term q k) (lt : p.weight < w) : d p ∈ N := by
    simpa [p.sum_filter_weight coprime] using
      sub_mem (mem (p.weight - k * q) (by omega)) (ih _ lt fun l _ ↦ mem l (by omega))

  rw [HahnSeries.coeff_sum, sum_filter, ← sum_sub_distrib]
  refine sum_mem fun p _ ↦ ?_
  have monic := p.startsWith hy hf
  obtain lt | rfl | gt := lt_trichotomy p.weight w
  · simpa [lt.ne] using absorbs _ (lower p lt) p _
  · simp [monic.coeff_eq]
  · simp [monic.eq_zero (w - k * q) (by omega), gt.ne']

theorem map_monomial_lt {Γ : Type*} [CommMonoidWithZero Γ] [LinearOrder Γ] [ZeroLEOneClass Γ]
    [PosMulStrictMono Γ] [MulPosMono Γ] {v : A →*₀ Γ} (nonneg : ∀ a, 0 ≤ v a) {y : A}
    (large : 1 < v y) (f : A) : v (p.monomial y f) < max (v f ^ q) (v y ^ k) := by

  set M := max (v f ^ q) (v y ^ k)
  have one_lt : 1 < M := lt_max_of_lt_right (one_lt_pow₀ large p.1.2.pos.ne')
  refine lt_of_pow_lt_pow_left₀ (k * q) (zero_le_one.trans one_lt.le) ?_
  calc _ = (v f ^ q) ^ (p.1.1 * k) * (v y ^ k) ^ (p.1.2 * q) := by
        simp only [monomial, map_mul, map_pow, mul_pow, ← pow_mul]
        ac_rfl
    _ ≤ M ^ (p.1.1 * k + p.1.2 * q) := by
        rw [pow_add]
        gcongr <;> simp [M, nonneg, pow_nonneg]
    _ < M ^ (k * q) := pow_lt_pow_right₀ one_lt p.2

end Term

variable {c c' : Term q k → R}

variable (c) in

def IsRoot (y f : A) : Prop := f ^ q + ∑ p, c p • p.monomial y f = y ^ k

section Polynomial

open Polynomial
open scoped Polynomial.Bivariate

variable (c) in

def polynomial : R[X][Y] := Y ^ q + (∑ p, c p • p.monomial (C X : R[X][Y]) Y - C X ^ k)

theorem aevalAeval_polynomial_eq_zero {y f : A} :
    aevalAeval y f (polynomial c) = 0 ↔ IsRoot c y f := by
  simp [polynomial, IsRoot, Term.monomial, Algebra.smul_def, eval_finsetSum, ← add_sub_assoc,
    sub_eq_zero]

theorem evalEval_polynomial_eq_zero {v w : R} : (polynomial c).evalEval v w = 0 ↔ IsRoot c v w := by
  rw [← aevalAeval_polynomial_eq_zero, coe_aevalAeval_eq_evalEval]

variable (c) in

def different (y f : A) : A := aevalAeval y f (polynomial c).derivative

theorem different_eq {y f : A} : different c y f =
    q * f ^ (q - 1) + ∑ p, c p • (p.1.1 * (f ^ (p.1.1 - 1 : ℕ) * y ^ (p.1.2 : ℕ))) := by
  simp [different, polynomial, Term.monomial, derivative_pow, Algebra.smul_def, eval_finsetSum,
    mul_assoc]

theorem mul_different (y f : A) :
    f * different c y f = q * f ^ q + ∑ p, c p • (p.1.1 * p.monomial y f) := by
  have power (i : ℕ) (a) : f * (i * (f ^ (i - 1) * a)) = i * (f ^ i * a) := by
    cases i <;> simp [pow_succ', mul_assoc, mul_left_comm f]
  have leading : f * (q * f ^ (q - 1)) = q * f ^ q := by simpa using power q 1
  simp [different_eq, Term.monomial, mul_add, mul_sum, power, leading]

theorem different_eq_derivX {y f : A} :
    different c y f = -aevalAeval f y (Bivariate.derivX (polynomial (-c ∘ Term.swap))) := by
  rw [different_eq, ← Term.swap.sum_comp]
  simp [polynomial, Term.monomial, Term.swap, sub_eq_add_neg, mul_comm (f ^ _),
    mul_left_comm (y ^ _), eval_finsetSum, Algebra.smul_def (c _)]

theorem RingHom.map_different (e : R →+* R') (y f : R) :
    e (different c y f) = different (e ∘ c) (e y) (e f) := by
  simp [different_eq]

theorem AlgHom.map_different [Algebra R B] (φ : A →ₐ[R] B) (y f : A) :
    φ (different c y f) = different c (φ y) (φ f) := by
  simp [different_eq]

variable (c) in

def criticalPoints : Set (R × R) := {p | IsRoot c p.1 p.2 ∧ different c p.1 p.2 = 0}

theorem isMonicOfDegree_polynomial [Nontrivial R] (hq : 0 < q) :
    (polynomial c).IsMonicOfDegree q := by

  have term (p : Term q k) : (c p • p.monomial (C X : R[X][Y]) Y).natDegree ≤ q - 1 := by
    rw [Term.monomial]
    compute_degree
    omega
  refine (isMonicOfDegree_X_pow _ q).add_right ?_
  rw [← C_pow, natDegree_sub_C]
  exact (natDegree_sum_le_of_forall_le _ _ fun p _ ↦ term p).trans_lt (Nat.sub_one_lt hq.ne')

end Polynomial

namespace IsRoot

section Algebra

variable {y f : A} (h : IsRoot c y f)
include h

theorem map {e : R →+* R'} {φ : A →+* B} (hφ : ∀ r, φ (algebraMap R A r) = algebraMap R' B (e r)) :
    IsRoot (e ∘ c) (φ y) (φ f) := by
  simpa [IsRoot, Term.monomial, Algebra.smul_def, hφ] using congr(φ $h)

theorem algHom [Algebra R B] (φ : A →ₐ[R] B) : IsRoot c (φ y) (φ f) :=
  h.map (e := .id R) (φ := φ.toRingHom) φ.commutes

omit h in

theorem of_map {e : R →+* R'} {φ : A →+* B} (hφ : ∀ r, φ (algebraMap R A r) = algebraMap R' B (e r))
    (injective : Function.Injective φ) (h : IsRoot (e ∘ c) (φ y) (φ f)) : IsRoot c y f :=
  injective (by simpa [IsRoot, Term.monomial, Algebra.smul_def, hφ] using h)

theorem swap : IsRoot (-c ∘ Term.swap) f y := by
  rw [IsRoot, ← h, ← Term.swap.symm.sum_comp]
  simp [Term.monomial, Term.swap, mul_comm]

theorem smul (μ : R) : IsRoot (fun p ↦ μ ^ p.weight * c p) (μ ^ q • y) (μ ^ k • f) := by
  have term (p : Term q k) : (μ ^ p.weight * c p) • p.monomial (μ ^ q • y) (μ ^ k • f) =
      μ ^ (k * q) • c p • p.monomial y f := by
    simp only [Term.monomial, Algebra.smul_def, map_mul, map_pow, ← p.weight_add]
    ring
  simpa [IsRoot, term, smul_pow, ← pow_mul, mul_comm q, smul_sum] using congr(μ ^ (k * q) • $h)

end Algebra

section Valuation

variable {L Γ : Type*} [Field L] [Algebra R L] [LinearOrderedCommGroupWithZero Γ] {y f : L}
  {v : Valuation L Γ} (h : IsRoot c y f) (integral : ∀ p, v (algebraMap R L (c p)) ≤ 1)
  (pole : 1 < v y)
include h integral pole

omit h integral in

theorem valuation_sum_lt {a : Term q k → L} (le : ∀ p, v (a p) ≤ 1) :
    v (∑ p, a p * p.monomial y f) < max (v f ^ q) (v y ^ k) := by
  set M := max (v f ^ q) (v y ^ k)
  have pos : 0 < M := lt_max_of_lt_right (pow_pos (zero_lt_one.trans pole) k)
  refine v.map_sum_lt pos.ne' fun p _ ↦ ?_
  have monomial_lt : v (p.monomial y f) < M :=
    p.map_monomial_lt (v := v.toMonoidWithZeroHom) (fun _ ↦ zero_le) pole f
  grw [map_mul, le, one_mul, monomial_lt]

theorem valuation_pow_eq : v f ^ q = v y ^ k := by

  have lower : v (y ^ k - f ^ q) < max (v (f ^ q)) (v (y ^ k)) := by
    simpa only [← eq_sub_of_add_eq' h, Algebra.smul_def, map_pow] using
      valuation_sum_lt pole integral
  obtain lt | lt := lt_max_iff.1 lower
  · simpa using (v.map_eq_of_sub_lt lt).symm
  · simpa using v.map_eq_of_sub_lt ((v.map_sub_swap ..).trans_lt lt)

theorem valuation_mul_different (unit : v q = 1) : v (f * different c y f) = v (y ^ k) := by
  have same : v f ^ q = v y ^ k := h.valuation_pow_eq integral pole
  have lower : v (∑ p, c p • (p.1.1 * p.monomial y f)) < v (q * f ^ q) := by
    simpa [unit, same, Algebra.smul_def, mul_assoc] using valuation_sum_lt (f := f) pole
      fun p ↦ v.integer.mul_mem (integral p) (natCast_mem _ p.1.1)
  simp [mul_different, v.map_add_eq_of_lt_left lower, unit, same]

omit integral pole in

theorem mem_valuationSubring (hq : 0 < q) {U : ValuationSubring L}
    (integral : ∀ p, algebraMap R L (c p) ∈ U) (hy : y ∈ U) : f ∈ U := by

  simp only [← U.valuation_le_one_iff] at integral hy ⊢
  by_contra! pole
  have eq : U.valuation y ^ k = U.valuation f ^ q :=
    h.swap.valuation_pow_eq (by simp [integral]) pole
  exact (one_lt_pow₀ pole hq.ne').not_ge (eq ▸ pow_le_one' hy k)

end Valuation

variable {y y' f f' : R⸨X⸩} (h : IsRoot c y f) (hy : StartsWith y (-q) 1) (hf : StartsWith f (-k) 1)
include h hy hf

theorem startsWith_sum_sub (h' : IsRoot c' y' f') {w : ℤ} (pos : 0 < w) {α β}
    (near_y : StartsWith (y' - y) (w - q) β) (near_f : StartsWith (f' - f) (w - k) α) :
    StartsWith (∑ p, (c' p - c p) • p.monomial y f) (w - k * q) (k * β - q * α) := by

  let r := ∑ p, c' p • (p.monomial y' f' - p.monomial y f)
  have lower : StartsWith r (w - k * q) 0 := by
    refine startsWith_zero_iff.2 <| le_orderTop_iff.2 fun m hm ↦
      (HahnSeries.coeff_sum _).trans (sum_eq_zero fun p _ ↦ ?_)
    have change := StartsWith.mul_sub (by simpa using hf.pow p.1.1) pos (hf.pow_sub pos near_f _)
      (by simpa using hy.pow p.1.2) (hy.pow_sub pos near_y _)
    exact (change.smul _).eq_zero m (by grind)
  have top_y : StartsWith (y' ^ k - y ^ k) (w - k * q) (k * β) := by
    simpa [sub_eq_add_neg] using hy.pow_sub pos near_y k
  have top_f : StartsWith (f' ^ q - f ^ q) (w - k * q) (q * α) := by
    simpa [sub_eq_add_neg, mul_comm] using hf.pow_sub pos near_f q
  convert top_y.add ((top_f.add lower).smul (-1)) using 1
  · simp only [IsRoot, r, neg_one_smul, Algebra.smul_def, smul_eq_algebraMap_mul, map_sub,
      sub_mul, mul_sub, sum_sub_distrib] at h h' ⊢
    linear_combination h' - h
  · ring

theorem sum_sub_eq (coprime : q.Coprime k) (h' : IsRoot c' y' f') (pos : 0 < w) {α β}
    (near_y : StartsWith (y' - y) (w - q) β) (near_f : StartsWith (f' - f) (w - k) α) :
    ∑ p with p.weight = w, (c' p - c p) = k * β - q * α := by

  have start := h.startsWith_sum_sub hy hf h' (mod_cast pos) near_y near_f
  rw [← start.coeff_eq, eq_comm, ← sub_eq_zero]
  exact Term.coeff_sum_sub_mem hy hf coprime (N := ⊥) (by simp) start.eq_zero

theorem coeff_eq (coprime : q.Coprime k) (h' : IsRoot c' y f) : c' = c := funext fun p ↦ by
  simpa [p.sum_filter_weight coprime, sub_eq_zero] using
    h.sum_sub_eq hy hf coprime h' p.weight_pos ⟨by simp, rfl⟩ ⟨by simp, rfl⟩

theorem eq (hq : IsUnit (q : R)) (h' : IsRoot c y f') (hf' : StartsWith f' (-k) 1) : f' = f := by

  rw [← sub_eq_zero]
  by_contra ne
  have smaller : -k + 1 ≤ (f' - f).order :=
    le_of_le_orderTop (hf'.le_orderTop_sub hf) (mt HahnSeries.coeff_order_eq_zero.1 ne)
  obtain ⟨w, pos, order_eq⟩ : ∃ w > 0, (f' - f).order = w - k :=
    ⟨(f' - f).order + k, by omega⟩
  have first_order : q * (f' - f).coeff (f' - f).order = 0 := by
    simpa using (h.startsWith_sum_sub hy hf h' pos ⟨by simp, rfl⟩
      (order_eq ▸ startsWith_order (f' - f))).coeff_eq.symm
  exact ne (HahnSeries.coeff_order_eq_zero.1 (hq.mul_right_eq_zero.1 first_order))

theorem coeff_mem (coprime : q.Coprime k) {O : Subring R} (y_mem : y ∈ coeffSubring O)
    (f_mem : f ∈ coeffSubring O) (p : Term q k) : c p ∈ O := by

  have monomial_mem (p : Term q k) : p.monomial y f ∈ coeffSubring O :=
    mul_mem (pow_mem f_mem _) (pow_mem y_mem _)
  have total_mem : ∑ p, c p • p.monomial y f ∈ coeffSubring O := by
    simpa only [smul_eq_algebraMap_mul, ← Algebra.smul_def, eq_sub_of_add_eq' h] using
      sub_mem (pow_mem y_mem k) (pow_mem f_mem q)
  have congruent : (∑ p, c p • p.monomial y f).coeff (p.weight - k * q) - c p ∈ O := by
    simpa [p.sum_filter_weight coprime] using
      Term.coeff_sum_sub_mem hy hf coprime (N := O.toAddSubgroup) (w := p.weight)
        (fun a ha p l ↦ O.mul_mem ha (monomial_mem p l)) fun l _ ↦ total_mem l
  simpa using O.sub_mem (total_mem (p.weight - k * q)) congruent

end IsRoot

open IsLocalRing in

theorem exists_residue_mem_criticalPoints {K : Type*} [Field K] {W : ValuationSubring K}
    {c : Term q k → W} (unit : IsUnit (q : W)) {y f : K}
    (mem : (y, f) ∈ criticalPoints (W.subtype ∘ c)) :
    ∃ a b : W, a = y ∧ b = f ∧ (residue W a, residue W b) ∈ criticalPoints (residue W ∘ c) := by
  obtain ⟨root : IsRoot _ y f, critical : different _ y f = 0⟩ := mem

  have y_mem : W.valuation y ≤ 1 := not_lt.1 fun pole ↦ by
    have size := root.valuation_mul_different (fun p ↦ W.valuation_le_one (c p)) pole
      ((W.valuation_eq_one_iff _).1 unit)
    rw [critical, mul_zero, map_zero, map_pow] at size
    exact (pow_pos (zero_lt_one.trans pole) k).ne size
  lift y to W using (W.valuation_le_one_iff y).1 y_mem
  lift f to W using root.mem_valuationSubring (pos_of_ne_zero fun zero ↦ by simp [zero] at unit)
    (fun p ↦ (c p).2) y.2

  replace root : IsRoot c y f := .of_map (fun _ ↦ rfl) W.subtype_injective root
  replace critical : different c y f = 0 :=
    W.subtype_injective ((RingHom.map_different W.subtype y f).trans critical)
  exact ⟨y, f, rfl, rfl, root.map fun _ ↦ rfl, by simp [← RingHom.map_different, critical]⟩

section Family

variable {ι : Type*} {S : ι → Type*} [∀ i, CommRing (S i)]

theorem exists_startsWith_forall_eq {s : ∀ i, (S i)⸨X⸩} {n} (monic : ∀ i, StartsWith (s i) n 1) :
    ∃ y : (∀ i, S i)⸨X⸩, StartsWith y n 1 ∧ ∀ i, mapRingHom (Pi.evalRingHom S i) y = s i := by
  let c (m) (i) := (s i).coeff m
  have below (m) (hm : m < n) : c m = 0 := funext fun i ↦ (monic i).eq_zero m hm
  have bdd : BddBelow c.support := ⟨n, fun m ne ↦ not_lt.1 (mt (below m) ne)⟩

  refine ⟨.ofSuppBddBelow c bdd, ⟨le_orderTop_iff.2 below, ?_⟩, fun _ ↦ rfl⟩
  exact funext fun i ↦ (monic i).coeff_eq

theorem IsRoot.of_forall {y f : (∀ i, S i)⸨X⸩} {c : Term q k → ∀ i, S i}
    (root : ∀ i, IsRoot (c · i) (mapRingHom (Pi.evalRingHom S i) y)
      (mapRingHom (Pi.evalRingHom S i) f)) : IsRoot c y f := by

  let φ := RingHom.pi fun i ↦ mapRingHom (Pi.evalRingHom S i)
  have injective : Function.Injective φ :=
    fun _ _ eq ↦ HahnSeries.ext (funext₂ fun m i ↦ congr(($eq i).coeff m))
  exact .of_map (e := .id _) (fun _ ↦ funext fun _ ↦ mapRingHom_algebraMap ..) injective
    (funext fun i ↦ by simpa [IsRoot] using! root i)

end Family

open PowerSeries in

theorem isRoot_single_mul_coe_iff {s : R⟦X⟧} :
    IsRoot c (single (-q : ℤ) 1) (single (-k : ℤ) 1 * (s : R⸨X⸩)) ↔
    s ^ q + X * ∑ p, C (c p) * X ^ (p.weight - 1) * s ^ (p.1.1 : ℕ) = 1 := by

  calc _ ↔ IsRoot (algebraMap R R⸨X⸩ ∘ c) (single (-q : ℤ) 1)
          (single (-k : ℤ) 1 * (s : R⸨X⸩)) := by simp [IsRoot, Algebra.smul_def]
    _ ↔ IsRoot (fun p ↦ single (p.weight : ℤ) (c p)) (1 : R⸨X⸩) (s : R⸨X⸩) := by
        refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        ·
          simpa [← mul_assoc, algebraMap_eq_hahnSeriesC] using h.smul (single 1 1)
        ·
          simpa [Function.comp_def, algebraMap_eq_hahnSeriesC] using h.smul (single (-1) 1)
    _ ↔ _ := by

        rw [← (HahnSeries.ofPowerSeries_injective (Γ := ℤ)).eq_iff]
        simp [IsRoot, Term.monomial, mul_sum, ← mul_assoc, Nat.cast_pred (Term.weight_pos _)]

open PowerSeries in

theorem exists_startsWith_isRoot (c : Term q k → R) (dvd : ∀ p, (q : R) ^ 2 ∣ c p) :
    ∃ f : R⸨X⸩, StartsWith f (-k) 1 ∧ IsRoot c (single (-q : ℤ) 1) f := by

  choose a ha using dvd
  obtain rfl : c = _ := funext ha
  let G : Polynomial R⟦X⟧ := ∑ p, .C (C (a p) * X ^ (p.weight - 1)) * .X ^ (p.1.1 : ℕ)
  let F : Polynomial R⟦X⟧ := .X ^ q + .C ((q : R⟦X⟧) ^ 2 * X) * G - 1
  let u := 1 + q * G.derivative.eval 1 * (X : R⟦X⟧)
  have slope : F.derivative.eval 1 = q * u := by
    simp [F, u, Polynomial.derivative_X_pow, mul_add, sq, mul_assoc, mul_comm X]
  have unit : IsUnit u := by simp [u, isUnit_iff_constantCoeff]
  obtain ⟨ε, small, root⟩ := F.exists_isRoot_add (.span {X}) (a := 1) (c := X * G.eval 1) (d := q)
    (by simp [Ideal.mem_span_singleton]) (by simp [slope, unit]) (by simp [F, mul_assoc])
  set s := 1 + ε
  have monic : StartsWith (s : R⸨X⸩) 0 1 := by
    simpa [s, X_dvd_iff.1 (Ideal.mem_span_singleton.1 small)] using startsWith_ofPowerSeries s
  refine ⟨_, by simpa using (startsWith_single (-k) 1).mul monic, isRoot_single_mul_coe_iff.2 ?_⟩
  simpa [F, G, Polynomial.eval_finsetSum, sub_eq_zero, ← mul_sum, mul_assoc, mul_left_comm X]
    using root

theorem IsRoot.exists_mapRingHom_eq {e : R →+* R'} {f : R'⸨X⸩}
    (h : IsRoot (e ∘ c) (single (-q : ℤ) 1) f) (hf : StartsWith f (-k) 1) (hq : IsUnit (q : R'))
    (dvd : ∀ p, (q : R) ^ 2 ∣ c p) :
    ∃ s, StartsWith s (-k) 1 ∧ IsRoot c (single (-q : ℤ) 1) s ∧ mapRingHom e s = f := by

  obtain ⟨s, monic, solves⟩ := exists_startsWith_isRoot c dvd
  have image : IsRoot (e ∘ c) (single (-q : ℤ) 1) (mapRingHom e s) := by
    simpa using solves.map (mapRingHom_algebraMap e)
  exact ⟨s, monic, solves, h.eq (startsWith_single ..) hf hq image (by simpa using monic.map e)⟩

end Weierstrass
