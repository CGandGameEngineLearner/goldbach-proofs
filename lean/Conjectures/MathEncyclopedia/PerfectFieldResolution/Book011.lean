import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.Ring.Subring.Defs
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integer
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book002
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book003
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book004
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book006
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book009
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book010

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI, openai/math (https://github.com/openai/math).
-- Modules combined and updated for version 4.36.0 and Mathlib.


-- >>> OAI.RingTheory.Frobenius.Localization
section
/-!
# Localization of p-bases

We give elementary localization criteria for `IsPIndependent` and `IsPSpanning`.
Consequently p-bases localize and can be tested locally. Moreover, when Frobenius is finite,
p-spanning over a localization yields a *uniform* denominator for p-expansions.
-/

section

namespace OAI.RingTheory.Frobenius

variable {ι R : Type*} [Finite ι] [CommRing R] {p : ℕ} [NeZero p]

section

variable (M : Submonoid R) (S : Type*) [CommRing S] [Algebra R S] [IsLocalization M S]

private lemma exists_pth_eq {r s : R} (h : algebraMap R S r = algebraMap R S s) :
    ∃ m : M, (m : R) ^ p * r = (m : R) ^ p * s := by
  obtain ⟨m, hm⟩ := (IsLocalization.eq_iff_exists M S).mp h
  refine ⟨m, ?_⟩
  cases p with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ k => rw [pow_succ, mul_assoc, hm, mul_assoc]

omit [NeZero p] in
private lemma clear_two (c d : (ι → Fin p) → S) :
    ∃ m : M, ∃ c' d' : (ι → Fin p) → R,
      (fun e ↦ algebraMap R S (c' e)) = algebraMap R S m • c ∧
      (fun e ↦ algebraMap R S (d' e)) = algebraMap R S m • d := by
  obtain ⟨m, hm⟩ := IsLocalization.exist_integer_multiples_of_finite M
    (fun t : Bool × (ι → Fin p) ↦ (if t.1 then c else d) t.2)
  choose b hb using hm
  refine ⟨m, fun e ↦ b (true, e), fun e ↦ b (false, e), ?_, ?_⟩
  · funext e
    rw [hb, Algebra.smul_def]
    rfl
  · funext e
    rw [hb, Algebra.smul_def]
    rfl

lemma isPIndependent_localization_iff (x : ι → R) :
    IsPIndependent p (fun i ↦ algebraMap R S (x i)) ↔
      ∀ c d, pSum p x c = pSum p x d →
        ∀ e, ∃ m : M, (m : R) * c e = (m : R) * d e := by
  constructor
  · intro h c d he e
    have h' := congrArg (algebraMap R S) he
    rw [map_pSum, map_pSum] at h'
    exact (IsLocalization.eq_iff_exists M S).mp (congrFun (h h') e)
  intro h c d he
  obtain ⟨m, c', d', hc, hd⟩ := clear_two M S c d
  obtain ⟨n, hn⟩ := exists_pth_eq (p := p) M S (r := pSum p x c') (s := pSum p x d') (by
    rw [map_pSum, map_pSum, hc, hd, pSum_smul, pSum_smul, he])
  rw [← pSum_smul, ← pSum_smul] at hn
  funext e
  have he' := (IsLocalization.eq_iff_exists M S).mpr (h _ _ hn e)
  simp only [Pi.smul_apply, smul_eq_mul, map_mul] at he'
  have he'' := (IsLocalization.map_units S n).mul_right_inj.mp he'
  apply (IsLocalization.map_units S m).mul_right_inj.mp
  exact (congrFun hc e).symm.trans (he''.trans (congrFun hd e))

include M

lemma IsPIndependent.localization {x : ι → R} (h : IsPIndependent p x) :
    IsPIndependent p (fun i ↦ algebraMap R S (x i)) := by
  rw [isPIndependent_localization_iff M S]
  intro c d he e
  exact ⟨1, by rw [h he]⟩

private lemma exists_pth_lift (s : S) :
    ∃ m : M, ∃ r : R, algebraMap R S r = (algebraMap R S m) ^ p * s := by
  obtain ⟨⟨r, m⟩, h⟩ := IsLocalization.surj M s
  change s * algebraMap R S m = algebraMap R S r at h
  cases p with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ k =>
    exact ⟨m, (m : R) ^ k * r, by rw [map_mul, map_pow, ← h, mul_comm s, pow_succ, mul_assoc]⟩

lemma mem_range_pSum_localization_iff (x : ι → R) (r : R) :
    algebraMap R S r ∈ Set.range (pSum p (fun i ↦ algebraMap R S (x i))) ↔
      ∃ m : M, ∃ c, pSum p x c = (m : R) ^ p * r := by
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨m, c', _, hc', _⟩ := clear_two M S c c
    obtain ⟨n, hn⟩ := exists_pth_eq (p := p) M S (r := pSum p x c') (s := (m : R) ^ p * r)
      (by rw [map_pSum, hc', pSum_smul, hc, map_mul, map_pow])
    rw [← pSum_smul, ← mul_assoc, ← mul_pow] at hn
    exact ⟨n * m, _, hn⟩
  · rintro ⟨m, c, hc⟩
    obtain ⟨u, hu⟩ := (IsLocalization.map_units S m).exists_left_inv
    refine ⟨u • (fun e ↦ algebraMap R S (c e)), ?_⟩
    rw [pSum_smul, ← map_pSum, hc, map_mul, map_pow, ← mul_assoc, ← mul_pow, hu]
    simp

lemma isPSpanning_localization_iff (x : ι → R) :
    IsPSpanning p (fun i ↦ algebraMap R S (x i)) ↔
      ∀ r : R, ∃ m : M, ∃ c, pSum p x c = (m : R) ^ p * r := by
  simp_rw [← mem_range_pSum_localization_iff M S]
  constructor
  · exact fun h r ↦ h _
  · intro h s
    obtain ⟨m, r, hr⟩ := exists_pth_lift (p := p) M S s
    obtain ⟨c, hc⟩ := h r
    obtain ⟨u, hu⟩ := (IsLocalization.map_units S m).exists_left_inv
    exact ⟨u • c, by rw [pSum_smul, hc, hr, ← mul_assoc, ← mul_pow, hu, one_pow, one_mul]⟩

lemma IsPSpanning.localization {x : ι → R} (h : IsPSpanning p x) :
    IsPSpanning p (fun i ↦ algebraMap R S (x i)) := by
  rw [isPSpanning_localization_iff M S]
  exact fun r ↦ ⟨1, h _⟩

lemma IsPBasis.localization {x : ι → R} (h : IsPBasis p x) :
    IsPBasis p (fun i ↦ algebraMap R S (x i)) :=
  ⟨h.independent.localization M S, h.spanning.localization M S⟩

end

/-! ## Local-global -/

private lemma holds_of_local (P : R → Prop) (h0 : P 0)
    (hadd : ∀ a b, P a → P b → P (a + b)) (hmul : ∀ a b, P b → P (a * b))
    (hloc : ∀ J : Ideal R, [J.IsMaximal] → ∃ m : J.primeCompl, P m) : P 1 := by
  let I : Ideal R :=
    { carrier := {m | P m}
      zero_mem' := h0, add_mem' := fun ha hb ↦ hadd _ _ ha hb
      smul_mem' := hmul }
  change 1 ∈ I
  by_contra h
  obtain ⟨J, hj, hle⟩ := Ideal.exists_le_maximal I (by rintro e; exact h (e ▸ Submodule.mem_top))
  obtain ⟨m, hm⟩ := hloc J
  exact m.property (hle hm)

lemma IsPIndependent.of_localization_maximal {x : ι → R}
    (h : ∀ J : Ideal R, [J.IsMaximal] →
      IsPIndependent p (fun i ↦ algebraMap R (Localization.AtPrime J) (x i))) :
    IsPIndependent p x := by
  intro c d he
  funext e
  suffices 1 * c e = 1 * d e by simpa
  refine holds_of_local (fun m ↦ m * c e = m * d e) (by simp) ?_ ?_ ?_
  · intro a b ha hb
    rw [add_mul, add_mul, ha, hb]
  · intro a b hb
    rw [mul_assoc, mul_assoc, hb]
  · intro J hJ
    exact (isPIndependent_localization_iff J.primeCompl (Localization.AtPrime J) x).mp
      (h J) _ _ he e

lemma IsPSpanning.of_localization_maximal [IsFrobeniusExponent R p] {x : ι → R}
    (h : ∀ J : Ideal R, [J.IsMaximal] →
      IsPSpanning p (fun i ↦ algebraMap R (Localization.AtPrime J) (x i))) :
    IsPSpanning p x := by
  intro r
  suffices ∃ c, pSum p x c = 1 ^ p * r by simpa
  refine holds_of_local (fun m ↦ ∃ c, pSum p x c = m ^ p * r) ?_ ?_ ?_ ?_
  · exact ⟨0, by rw [pSum_zero, zero_pow (NeZero.ne p), zero_mul]⟩
  · rintro a b ⟨c, hc⟩ ⟨d, hd⟩
    exact ⟨c + d, by rw [pSum_add, hc, hd, IsFrobeniusExponent.add_pow, add_mul]⟩
  · rintro a b ⟨c, hc⟩
    exact ⟨a • c, by rw [pSum_smul, hc, mul_pow, mul_assoc]⟩
  · intro J hJ
    exact (isPSpanning_localization_iff J.primeCompl (Localization.AtPrime J) x).mp (h J) r

lemma IsPBasis.of_localization_maximal [IsFrobeniusExponent R p] {x : ι → R}
    (h : ∀ J : Ideal R, [J.IsMaximal] →
      IsPBasis p (fun i ↦ algebraMap R (Localization.AtPrime J) (x i))) :
    IsPBasis p x :=
  ⟨IsPIndependent.of_localization_maximal (fun J _ ↦ (h J).independent),
    IsPSpanning.of_localization_maximal (fun J _ ↦ (h J).spanning)⟩

/-! ## A uniform denominator -/

private lemma finite_span {S : Type*} [CommRing S] (f : R →+* S) (hf : f.Finite) :
    ∃ n, ∃ s : Fin n → S, ∀ y : S, ∃ a : Fin n → R, ∑ i, f (a i) * s i = y := by
  let := f.toAlgebra
  have : Module.Finite R S := hf
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := R) (M := S)
  exact ⟨n, s, fun y ↦ (Submodule.mem_span_range_iff_exists_fun R (x := y) (v := s)).mp
    (hs ▸ Submodule.mem_top)⟩

variable [IsFrobeniusExponent R p] {x : ι → R}

/-- A uniform denominator if Frobenius is finite and the tuple p-spans on localization. -/
lemma exists_pSum_denominator (M : Submonoid R) (S : Type*) [CommRing S]
    [Algebra R S] [IsLocalization M S] (hf : (frobeniusPower R p).Finite)
    (hx : IsPSpanning p (fun i ↦ algebraMap R S (x i))) :
    ∃ m : M, ∀ r : R, ∃ c, pSum p x c = (m : R) ^ p * r := by
  obtain ⟨n, s, hs⟩ := finite_span _ hf
  simp only [frobeniusPower_apply] at hs
  choose den c hc using (fun i ↦ (isPSpanning_localization_iff M S x).mp hx (s i))
  let m := ∏ i, den i
  have h i : ∃ d, pSum p x d = (m : R) ^ p * s i := by
    have : den i ∣ m := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    obtain ⟨u, hu⟩ := this
    rw [mul_comm] at hu
    exact ⟨(u : R) • c i, by rw [pSum_smul, hc, hu, Submonoid.coe_mul, mul_pow, mul_assoc]⟩
  choose d hd using h
  refine ⟨m, fun r ↦ ?_⟩
  obtain ⟨a, rfl⟩ := hs r
  refine ⟨∑ i, a i • d i, ?_⟩
  rw [pSum_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ ↦ by rw [pSum_smul, hd, mul_left_comm])

end OAI.RingTheory.Frobenius
end
-- <<< OAI.RingTheory.Frobenius.Localization


-- >>> OAI.RingTheory.Frobenius.MonomialBound
section
/-!
# Almost orthogonal p-bases

`PMonomialBound p x a` says that the monomials in `x` (exponents less than `p`) are
orthogonal up to factor `a` over p-th powers. Typically, we have
`hx : IsPBasis p x` and `hb : PMonomialBound p x a`. For nonzero `p`, `hb` alone
implies `1 ≤ a`. In characteristic `p`, `hb` implies p-independence as
soon as every component of `x` is nonzero.

This file proves elementary estimates, invariance under small motions of
the coordinates, and behavior of `PMonomialBound` under dense inclusions of fields.
-/

section

namespace OAI.RingTheory.Frobenius

open OAI.Analysis.Nonarchimedean
open Ultrametric (RelativelyClose)

variable {ι : Type*} [Finite ι] {p : ℕ} {a b u : ℝ}

section

variable {A : Type*} [SeminormedCommRing A] {x y : ι → A} {r : ι → ℝ}

theorem norm_pMonomial [NormOneClass A] [NormMulClass A] (x : ι → A) (e : ι → Fin p) :
    ‖pMonomial x e‖ = pMonomial (fun i ↦ ‖x i‖) e :=
  map_pMonomial normHom x e

theorem norm_pMonomial_le (h1 : ‖(1 : A)‖ ≤ 1) (hx : ∀ i, ‖x i‖ ≤ r i) (e : ι → Fin p) :
    ‖pMonomial x e‖ ≤ pMonomial r e := by
  let := Fintype.ofFinite ι
  rw [pMonomial_eq, pMonomial_eq]
  exact Ultrametric.prod h1 fun i _ ↦ Ultrametric.pow h1 (hx i) _

variable [IsUltrametricDist A]

/-- A common relative error bound for the factors bounds the error of each monomial. -/
theorem relativelyClose_pMonomial (h1 : ‖(1 : A)‖ ≤ 1) (hu : 0 ≤ u)
    (hx : ∀ i, RelativelyClose u (x i) (y i) (r i)) (e : ι → Fin p) :
    RelativelyClose u (pMonomial x e) (pMonomial y e) (pMonomial r e) := by
  let := Fintype.ofFinite ι
  rw [pMonomial_eq, pMonomial_eq, pMonomial_eq]
  exact RelativelyClose.prod h1 hu fun i _ ↦ RelativelyClose.pow h1 hu (hx i) _

theorem norm_pMonomial_sub_le (h1 : ‖(1 : A)‖ ≤ 1) (hu : 0 ≤ u)
    (hx : ∀ i, ‖x i‖ ≤ r i) (hy : ∀ i, ‖y i‖ ≤ r i)
    (he : ∀ i, ‖x i - y i‖ ≤ u * r i) (e : ι → Fin p) :
    ‖pMonomial x e - pMonomial y e‖ ≤ u * pMonomial r e :=
  (relativelyClose_pMonomial h1 hu (fun i ↦ ⟨hx i, hy i, he i⟩) e).error

end

theorem continuous_pSum {R : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    (p : ℕ) (x : ι → R) : Continuous (pSum p x) := by
  let := Fintype.ofFinite (ι → Fin p)
  rw [show pSum p x = _ from funext (pSum_eq p x)]
  exact continuous_finsetSum _ fun e _ ↦ ((continuous_apply e).pow p).mul_const _

variable {E L : Type*} [NormedField E] [NormedField L]

/-- Each term of a `pSum` has norm at most `a` times the norm of that sum.
No spanning assumption. Allows zero elements of `x`. -/
def PMonomialBound (p : ℕ) (x : ι → E) (a : ℝ) : Prop :=
  ∀ (c : (ι → Fin p) → E) (e : ι → Fin p), ‖c e ^ p * pMonomial x e‖ ≤ a * ‖pSum p x c‖

namespace PMonomialBound

variable {x y : ι → E}

/-- Bound one expresses orthogonality of the p-monomials. -/
theorem one_iff :
    PMonomialBound p x 1 ↔
      ∀ (c : (ι → Fin p) → E) e, ‖c e ^ p * pMonomial x e‖ ≤ ‖pSum p x c‖ := by
  simp only [PMonomialBound, one_mul]

theorem mono (h : PMonomialBound p x a) (hab : a ≤ b) : PMonomialBound p x b :=
  fun c e ↦ (h c e).trans (mul_le_mul_of_nonneg_right hab (norm_nonneg _))

theorem bound (h : PMonomialBound p x a) (c : (ι → Fin p) → E) (e : ι → Fin p) :
    ‖c e‖ ^ p * pMonomial (fun i ↦ ‖x i‖) e ≤ a * ‖pSum p x c‖ := by
  rw [← norm_pow, ← norm_pMonomial, ← norm_mul]
  exact h c e

theorem coeff (h : PMonomialBound p x a) (hx : IsPBasis p x) (z : E) (e : ι → Fin p) :
    ‖hx.coeff z e ^ p * pMonomial x e‖ ≤ a * ‖z‖ := by
  simpa only [hx.pSum_coeff] using h (hx.coeff z) e

theorem coeff_bound (h : PMonomialBound p x a) (hx : IsPBasis p x) (z : E) (e : ι → Fin p) :
    ‖hx.coeff z e‖ ^ p * pMonomial (fun i ↦ ‖x i‖) e ≤ a * ‖z‖ := by
  rw [← norm_pow, ← norm_pMonomial, ← norm_mul]
  exact h.coeff hx z e

/-- Descend through a norm-preserving inclusion. -/
theorem of_map (f : E →+* L) (hf : ∀ z, ‖f z‖ = ‖z‖)
    (h : PMonomialBound p (fun i ↦ f (x i)) a) : PMonomialBound p x a := by
  intro c e
  rw [← hf, ← hf (pSum ..), map_mul, map_pow, map_pMonomial, map_pSum]
  exact h (fun i ↦ f (c i)) e

/-- Extend a monomial bound along a dense ring homomorphism, checking the estimate on
coefficient families in the source ring. -/
theorem of_denseRange {R : Type*} [CommRing R] {x : ι → R} {a : ℝ}
    (f : R →+* E) (hd : DenseRange f)
    (h : ∀ (c : (ι → Fin p) → R) e,
      ‖f (c e ^ p * pMonomial x e)‖ ≤ a * ‖f (pSum p x c)‖) :
    PMonomialBound p (fun i => f (x i)) a := by
  intro c e
  refine (DenseRange.piMap fun _ => hd).induction_on c ?_ ?_
  · exact isClosed_le (((continuous_apply e).pow p).mul_const _).norm
      ((continuous_pSum _ _).norm.const_mul _)
  · intro d
    have hh := h d e
    rw [map_mul, map_pow, map_pMonomial, map_pSum] at hh
    exact hh

/-- Ascend through a norm-preserving inclusion with dense range. -/
theorem map (f : E →+* L) (hf : ∀ z, ‖f z‖ = ‖z‖) (hd : DenseRange f) (h : PMonomialBound p x a) :
    PMonomialBound p (fun i ↦ f (x i)) a := by
  apply of_denseRange f hd
  intro c e
  rw [hf, hf]
  exact h c e

variable [NeZero p]

theorem one_le (h : PMonomialBound p x a) : 1 ≤ a := by
  classical
  simpa only [pSum_single, pMonomial_zero, Pi.single_eq_same, one_pow, mul_one, norm_one] using
    h (Pi.single 0 1) 0

theorem pos (h : PMonomialBound p x a) : 0 < a :=
  zero_lt_one.trans_le h.one_le

theorem independent [IsFrobeniusExponent E p] (h : PMonomialBound p x a) (hx : ∀ i, x i ≠ 0) :
    IsPIndependent p x := by
  apply (isPIndependent_iff p x).mpr
  intro c hc
  ext e
  change c e = 0
  by_contra he
  have hn := h c e
  rw [hc, norm_zero, mul_zero, norm_le_zero_iff] at hn
  let := Fintype.ofFinite ι
  rw [pMonomial_eq] at hn
  exact mul_ne_zero (pow_ne_zero _ he)
    (Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (hx i)) hn

/-! ### Perturbation -/

variable [IsUltrametricDist E]

theorem norm_pSum_sub_le (h : PMonomialBound p x a) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hy : ∀ i, ‖y i - x i‖ ≤ u * ‖x i‖) (c : (ι → Fin p) → E) :
    ‖pSum p y c - pSum p x c‖ ≤ a * u * ‖pSum p x c‖ := by
  have hm (e : ι → Fin p) : RelativelyClose u (pMonomial y e) (pMonomial x e) ‖pMonomial x e‖ := by
    rw [norm_pMonomial]
    exact relativelyClose_pMonomial norm_one.le hu
      (fun i ↦ RelativelyClose.of_right hu' le_rfl (hy i)) e
  suffices RelativelyClose u (pSum p y c) (pSum p x c) (a * ‖pSum p x c‖) by
    rw [mul_assoc, mul_left_comm a u]
    exact this.error
  let := Fintype.ofFinite (ι → Fin p)
  rw [pSum_eq]
  nth_rw 1 [pSum_eq]
  refine RelativelyClose.sum hu (mul_nonneg h.pos.le (norm_nonneg _)) fun e _ ↦ ?_
  exact ((RelativelyClose.refl hu le_rfl).mul (hm e)).mono hu ((norm_mul _ _).ge.trans (h c e))

theorem norm_pSum_eq (h : PMonomialBound p x a) (hu : 0 ≤ u) (hu' : a * u < 1)
    (hy : ∀ i, ‖y i - x i‖ ≤ u * ‖x i‖) (c : (ι → Fin p) → E) :
    ‖pSum p y c‖ = ‖pSum p x c‖ :=
  Ultrametric.norm_eq_of_le (h.norm_pSum_sub_le hu
    ((le_mul_of_one_le_left hu h.one_le).trans hu'.le) hy c) hu'

/-- A relative perturbation by less than the reciprocal distortion preserves the bound. -/
theorem of_close (h : PMonomialBound p x a) (hu : 0 ≤ u) (hu' : a * u < 1)
    (hy : ∀ i, ‖y i - x i‖ ≤ u * ‖x i‖) : PMonomialBound p y a := by
  have hn : (fun i ↦ ‖y i‖) = (fun i ↦ ‖x i‖) :=
    funext fun i ↦ Ultrametric.norm_eq_of_le (hy i)
      ((le_mul_of_one_le_left hu h.one_le).trans_lt hu')
  intro c e
  rw [h.norm_pSum_eq hu hu' hy, norm_mul, norm_pMonomial, hn, norm_pow]
  exact h.bound c e

theorem independent_of_close [IsFrobeniusExponent E p]
    (h : PMonomialBound p x a) (hx : IsPIndependent p x)
    (hu : 0 ≤ u) (hu' : a * u < 1) (hy : ∀ i, ‖y i - x i‖ ≤ u * ‖x i‖) :
    IsPIndependent p y := by
  rw [isPIndependent_iff] at hx ⊢
  intro c hc
  apply hx c
  rw [← norm_eq_zero, ← h.norm_pSum_eq hu hu' hy, hc, norm_zero]

end PMonomialBound

end OAI.RingTheory.Frobenius
end
-- <<< OAI.RingTheory.Frobenius.MonomialBound


-- >>> OAI.RingTheory.Frobenius.PartialDerivative
section
/-!
# Derivations in p-coordinates

A p-basis gives part derivatives, and all absolute derivations possess
a unique expansion in this basis.
-/

section

namespace OAI.RingTheory.Frobenius

open Function

variable {R S : Type*} [CommRing R] [CommRing S]
variable {p : ℕ} [CharP R p]
variable {ι : Type*}

theorem IsPSpanning.evals_injective [Finite ι] {x : ι → R} (hx : IsPSpanning p x)
    (f : R →+* S) : Injective (AbsoluteDerivation.evals f x) := by
  intro D E h
  refine AbsoluteDerivation.dual_injective (hx.ringHom_ext ?_ ?_)
  · intro a
    exact TrivSqZeroExt.ext rfl
      ((D.apply_pow_charP_eq_zero p a).trans (E.apply_pow_charP_eq_zero p a).symm)
  · intro i
    exact TrivSqZeroExt.ext rfl (congrFun h i)

namespace IsPBasis

noncomputable section

variable [Fact p.Prime]

section
variable [Finite ι] {x : ι → R}

open TrivSqZeroExt in
/-- A derivation out of `R` is exactly a choice of values on a p-basis. -/
theorem evals_bijective (hx : IsPBasis p x) (f : R →+* S) :
    Bijective (AbsoluteDerivation.evals f x) := by
  refine ⟨hx.spanning.evals_injective _, fun v ↦ ?_⟩
  let σ : DualNumber S →+* S := (fstHom S S S).toRingHom
  have hchar : (p : S) = 0 := by
    rw [← map_natCast f, CharP.cast_eq_zero R p, map_zero]
  have hker (a : DualNumber S) (ha : a.fst = 0) : a ^ p = 0 := by
    ext
    · simp [ha, NeZero.ne]
    · rw [snd_pow, nsmul_eq_mul, hchar, zero_mul, snd_zero]
  obtain ⟨g, ⟨hg, he⟩, -⟩ := hx.existsUnique_lift σ (fun s ↦ ⟨(s, 0), rfl⟩) hker
    (by ext <;> simp [hchar]) f (fun i ↦ (f (x i), v i)) (fun _ ↦ rfl)
  have hf (r : R) : (g r).fst = f r := DFunLike.congr_fun hg r
  refine ⟨AbsoluteDerivation.ofDual g hf, ?_⟩
  funext i
  rw [AbsoluteDerivation.evals_apply, AbsoluteDerivation.ofDual_apply, he]
  rfl

/-- Coordinates on derivations by evaluation at a p-basis. -/
def evalsEquiv (hx : IsPBasis p x) (f : R →+* S) : AbsoluteDerivation f ≃ₗ[S] (ι → S) :=
  LinearEquiv.ofBijective _ (hx.evals_bijective f)

@[simp]
theorem evalsEquiv_apply (hx : IsPBasis p x) (f : R →+* S) (D : AbsoluteDerivation f) (i : ι) :
    hx.evalsEquiv f D i = D (x i) := rfl

@[simp]
theorem evalsEquiv_symm_apply (hx : IsPBasis p x) (f : R →+* S) (v : ι → S) (i : ι) :
    (hx.evalsEquiv f).symm v (x i) = v i :=
  congrFun ((hx.evalsEquiv f).apply_symm_apply v) i

open Classical in
/-- Partial derivative in p-coordinates. -/
def partialDerivative (hx : IsPBasis p x) (i : ι) : AbsoluteDerivation (RingHom.id R) :=
  (hx.evalsEquiv _).symm (fun j ↦ if j = i then 1 else 0)

theorem partialDerivative_x [DecidableEq ι] (hx : IsPBasis p x) (i j : ι) :
    hx.partialDerivative i (x j) = if j = i then 1 else 0 := by
  simp [partialDerivative]

@[simp]
theorem partialDerivative_self (hx : IsPBasis p x) (i : ι) : hx.partialDerivative i (x i) = 1 := by
  classical
  simp [partialDerivative_x]

@[simp]
theorem partialDerivative_of_ne (hx : IsPBasis p x) {i j : ι} (h : i ≠ j) :
    hx.partialDerivative i (x j) = 0 := by
  classical
  simp [partialDerivative_x, Ne.symm h]

/-- Partial derivatives are natural when the p-basis maps to a p-basis. -/
theorem map_partialDerivative [CharP S p] {F : Type*} [FunLike F R S] [RingHomClass F R S]
    (hx : IsPBasis p x) (f : F) (hy : IsPBasis p (fun i ↦ f (x i))) (i : ι) (a : R) :
    f (hx.partialDerivative i a) = hy.partialDerivative i (f a) := by
  classical
  let g : R →+* S := f
  have : (AbsoluteDerivation.postcomp g _ (hx.partialDerivative i) : AbsoluteDerivation g) =
      AbsoluteDerivation.precomp _ g (hy.partialDerivative i) := by
    apply hx.spanning.evals_injective g
    funext j
    change f (hx.partialDerivative i (x j)) = hy.partialDerivative i (f (x j))
    rw [hx.partialDerivative_x, apply_ite f, map_one, map_zero]
    exact (hy.partialDerivative_x i j).symm
  exact DFunLike.congr_fun this a

end

variable [Fintype ι] {x : ι → R}

/-- Chain rule / expansion in part derivatives. -/
theorem absoluteDerivation_eq_sum (hx : IsPBasis p x) {f : R →+* S}
    (D : AbsoluteDerivation f) (r : R) :
    D r = ∑ i, f (hx.partialDerivative i r) * D (x i) := by
  classical
  let d (i : ι) : AbsoluteDerivation f := AbsoluteDerivation.postcomp f _ (hx.partialDerivative i)
  have deq : D = ∑ i, D (x i) • d i := by
    apply hx.spanning.evals_injective f
    funext j
    simp [d, partialDerivative_x, apply_ite f]
  conv_lhs => rw [deq]
  simp [d, mul_comm]

end

end IsPBasis

/-! ## Effect on expansions -/

section
variable [Finite ι] [DecidableEq ι]

omit [CharP R p] in
private theorem pMonomial_derivative [NeZero p] (x : ι → R)
    (D : AbsoluteDerivation (RingHom.id R)) (i : ι) (hD : ∀ j, D (x j) = if j = i then 1 else 0)
    (e : ι → Fin p) :
    D (pMonomial x e) = (e i).val * pMonomial x (e - Pi.single i 1) ∧
      x i * D (pMonomial x e) = (e i).val * pMonomial x e := by
  cases nonempty_fintype ι
  let c (v : ι → Fin p) := ∏ j ∈ Finset.univ.erase i, x j ^ (v j).val
  have mon (v : ι → Fin p) : pMonomial x v = x i ^ (v i).val * c v := by
    rw [pMonomial_eq, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have d0 : D (c e) = 0 :=
    D.constants.prod_mem fun j hj ↦ D.constants.pow_mem
      ((hD j).trans (ite_eq_right (Finset.mem_erase.mp hj).1)) _
  have cc : c (e - Pi.single i 1) = c e := Finset.prod_congr rfl fun j hj ↦ by
    rw [Pi.sub_apply, Pi.single_eq_of_ne (Finset.mem_erase.mp hj).1, sub_zero]
  simp only [mon, cc, D.leibniz, D.leibniz_pow, hD, ite_true, d0, mul_zero, zero_add,
    RingHom.id_apply, mul_one, Pi.sub_apply, Pi.single_eq_same]
  by_cases h : e i = 0
  · simp [h]
  rw [Fin.val_sub_one_of_ne_zero h, mul_assoc]
  refine ⟨rfl, ?_⟩
  rw [mul_left_comm (x i), ← mul_assoc (x i), ← pow_succ',
    Nat.sub_add_cancel (Fin.val_pos_iff.mpr ((Fin.zero_le _).lt_of_ne (Ne.symm h)))]

omit [CharP R p] in
/-- Lowering formula, with exponents considered modulo p
(when the lowered exponent wraps around, the coefficient is zero). -/
theorem derivation_pMonomial [NeZero p] (D : AbsoluteDerivation (RingHom.id R))
    (x : ι → R) (i : ι)
    (hD : ∀ j, D (x j) = if j = i then 1 else 0) (e : ι → Fin p) :
    D (pMonomial x e) = (e i).val * pMonomial x (e - Pi.single i 1) :=
  (pMonomial_derivative x D i hD e).1

omit [CharP R p] in
theorem euler_pMonomial [NeZero p] (D : AbsoluteDerivation (RingHom.id R))
    (x : ι → R) (i : ι)
    (hD : ∀ j, D (x j) = if j = i then 1 else 0) (e : ι → Fin p) :
    x i * D (pMonomial x e) = (e i).val * pMonomial x e :=
  (pMonomial_derivative x D i hD e).2

variable [Fact p.Prime]

theorem derivation_pSum (D : AbsoluteDerivation (RingHom.id R)) (x : ι → R) (i : ι)
    (hD : ∀ j, D (x j) = if j = i then 1 else 0) (c : (ι → Fin p) → R) :
    D (pSum p x c) =
      pSum p x (fun e ↦ (e i + 1).val * c (e + Pi.single i 1)) := by
  cases nonempty_fintype ι
  rw [pSum_eq, pSum_eq, map_sum, ← Equiv.sum_comp (Equiv.addRight (Pi.single i (1 : Fin p)))]
  apply Finset.sum_congr rfl
  intro e _
  have np (n : ℕ) : (n : R) ^ p = n := map_natCast (frobeniusPower R p) _
  rw [D.leibniz, D.apply_pow_charP_eq_zero, derivation_pMonomial D x i hD]
  simp [np, mul_pow, mul_assoc, mul_left_comm]

namespace IsPBasis

variable {x : ι → R}

theorem partialDerivative_pMonomial (hx : IsPBasis p x) (i : ι) (e : ι → Fin p) :
    hx.partialDerivative i (pMonomial x e) = (e i).val * pMonomial x (e - Pi.single i 1) :=
  derivation_pMonomial _ _ i (hx.partialDerivative_x i) e

theorem coeff_partialDerivative (hx : IsPBasis p x) (i : ι) (r : R) (e : ι → Fin p) :
    hx.coeff (hx.partialDerivative i r) e = (e i + 1).val * hx.coeff r (e + Pi.single i 1) := by
  obtain ⟨c, rfl⟩ := hx.spanning r
  rw [derivation_pSum _ _ i (hx.partialDerivative_x i), coeff_pSum, coeff_pSum]

end IsPBasis

end

variable [Fact p.Prime]

theorem exists_int_mul_fin_eq_one (R : Type*) [CommRing R] [CharP R p]
    {a : Fin p} (ha : a ≠ 0) : ∃ n : ℤ, (n : R) * a.val = 1 := by
  have h : Nat.Coprime p a.val := (Fact.out (p := p.Prime)).coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (Fin.val_pos_iff.mpr ((Fin.zero_le _).lt_of_ne ha.symm)) a.isLt)
  use p.gcdB a.val
  rw [mul_comm]
  simpa [CharP.cast_eq_zero R p, h.gcd_eq_one] using
    congrArg (Int.cast (R := R)) (Nat.gcd_eq_gcd_ab p a.val).symm

namespace IsPBasis

variable [Finite ι] {x : ι → R}

theorem partialDerivative_eq_zero_iff (hx : IsPBasis p x) (i : ι) (r : R) :
    hx.partialDerivative i r = 0 ↔ ∀ e, e i ≠ 0 → hx.coeff r e = 0 := by
  classical
  constructor
  · intro h e he
    have h' := hx.coeff_partialDerivative i r (e - Pi.single i 1)
    rw [h, coeff_zero, Pi.zero_apply, Pi.sub_apply, Pi.single_eq_same,
      sub_add_cancel, sub_add_cancel] at h'
    obtain ⟨n, hn⟩ := exists_int_mul_fin_eq_one R he
    rw [← one_mul (hx.coeff _ _), ← hn, mul_assoc, ← h', mul_zero]
  · intro h
    apply hx.coeff_injective
    funext e
    rw [coeff_partialDerivative, coeff_zero, Pi.zero_apply]
    by_cases he : e i + 1 = 0
    · simp [he]
    rw [h (e + Pi.single i 1) (by simpa using he), mul_zero]

/-- Vanishing of all part derivatives detects p-th powers. -/
theorem partialDerivative_all_zero_iff (hx : IsPBasis p x) (r : R) :
    (∀ i, hx.partialDerivative i r = 0) ↔ ∃ s : R, s ^ p = r := by
  classical
  constructor
  · intro h
    use hx.coeff r 0
    apply hx.coeff_injective
    rw [hx.coeff_pow]
    funext e
    by_cases he : e = 0
    · rw [he, Pi.single_eq_same]
    rw [Pi.single_eq_of_ne he]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp he
    exact ((hx.partialDerivative_eq_zero_iff i r).mp (h i) e hi).symm
  · rintro ⟨s, rfl⟩ i
    exact AbsoluteDerivation.apply_pow_charP_eq_zero _ _ _

theorem partialDerivative_commute (hx : IsPBasis p x) (i j : ι) (r : R) :
    hx.partialDerivative i (hx.partialDerivative j r) =
      hx.partialDerivative j (hx.partialDerivative i r) := by
  classical
  by_cases h : i = j
  · rw [h]
  apply hx.coeff_injective
  funext e
  simp only [coeff_partialDerivative, Pi.add_apply, Pi.single_eq_of_ne h,
    Pi.single_eq_of_ne (Ne.symm h), add_zero]
  rw [mul_left_comm, add_right_comm]

end IsPBasis

end OAI.RingTheory.Frobenius
end
-- <<< OAI.RingTheory.Frobenius.PartialDerivative


-- >>> OAI.RingTheory.Frobenius.Jacobian
section
/-!
# p-coordinate Jacobians and change of p-basis

We show that derivations exhibiting the Kronecker delta on a family
allow extracting coefficients in p-expansions. Consequently a square
family in a ring already equipped with a p-basis is again a p-basis
if and only if the Jacobian is invertible.
-/

section

namespace OAI.RingTheory.Frobenius

open Function

variable {R S : Type*} [CommRing R] [CommRing S]
variable {p : ℕ} [Fact p.Prime] [CharP R p]
variable {ι κ η : Type*}

namespace IsPBasis

noncomputable section

section
variable [Finite ι] {x : ι → R}

/-- The Jacobian in p-coordinates. Each row consists of the part derivatives
of a single function. -/
def jacobian (hx : IsPBasis p x) (y : κ → R) : Matrix κ ι R :=
  Matrix.of fun j i ↦ hx.partialDerivative i (y j)

theorem jacobian_apply (hx : IsPBasis p x) (y : κ → R) (j : κ) (i : ι) :
    hx.jacobian y j i = hx.partialDerivative i (y j) := rfl

theorem jacobian_self [DecidableEq ι] (hx : IsPBasis p x) : hx.jacobian x = 1 := by
  ext
  exact hx.partialDerivative_x _ _

theorem map_jacobian [CharP S p] {F : Type*} [FunLike F R S] [RingHomClass F R S]
    (hx : IsPBasis p x) (f : F) (hy : IsPBasis p (fun i ↦ f (x i))) (z : κ → R) :
    (hx.jacobian z).map f = hy.jacobian (fun i ↦ f (z i)) :=
  Matrix.ext fun _ _ ↦ hx.map_partialDerivative f hy _ _

end

variable [Fintype ι] {x : ι → R}

theorem map_det_jacobian [CharP S p] [DecidableEq ι] {F : Type*} [FunLike F R S] [RingHomClass F R S]
    (hx : IsPBasis p x) (f : F) (hy : IsPBasis p (fun i ↦ f (x i))) (z : ι → R) :
    f (hx.jacobian z).det = (hy.jacobian (fun i ↦ f (z i))).det := by
  rw [← hx.map_jacobian f]
  exact (f : R →+* S).map_det _

/-- Chain rule for a map of rings equipped with p-bases. -/
theorem jacobian_map_chain [CharP S p] [Finite κ] {F : Type*}
    [FunLike F R S] [RingHomClass F R S]
    (hx : IsPBasis p x) (f : F) {y : κ → S} (hy : IsPBasis p y) (z : η → R) :
    hy.jacobian (fun i ↦ f (z i)) = (hx.jacobian z).map f * hy.jacobian (fun i ↦ f (x i)) :=
  Matrix.ext fun j i ↦ hx.absoluteDerivation_eq_sum
    (AbsoluteDerivation.precomp _ (f : R →+* S) (hy.partialDerivative i)) (z j)

/-- Chain rule for change of p-coordinates (from `x` to `y`). -/
theorem jacobian_chain [Finite κ] (hx : IsPBasis p x) {y : κ → R}
    (hy : IsPBasis p y) (z : η → R) :
    hy.jacobian z = hx.jacobian z * hy.jacobian x :=
  hx.jacobian_map_chain (RingHom.id R) hy z

theorem evals_eq_mulVec (hx : IsPBasis p x) (z : κ → R) {f : R →+* S} (D : AbsoluteDerivation f) :
    AbsoluteDerivation.evals f z D =
      ((hx.jacobian z).map f).mulVec (AbsoluteDerivation.evals f x D) :=
  funext fun i ↦ hx.absoluteDerivation_eq_sum D (z i)

theorem evals_surjective_iff (hx : IsPBasis p x) (z : ι → R) (f : R →+* S) [DecidableEq ι] :
    Surjective (AbsoluteDerivation.evals f z) ↔ IsUnit (f (hx.jacobian z).det) := by
  have : ⇑(AbsoluteDerivation.evals f z) =
      ((hx.jacobian z).map f).mulVec ∘ AbsoluteDerivation.evals f x :=
    funext (hx.evals_eq_mulVec z)
  rw [this, (hx.evals_bijective f).surjective.of_comp_iff,
    Matrix.mulVec_surjective_iff_isUnit, Matrix.isUnit_iff_isUnit_det, f.map_det]
  rfl

theorem evals_bijective_iff (hx : IsPBasis p x) (z : ι → R) (f : R →+* S) [DecidableEq ι] :
    Bijective (AbsoluteDerivation.evals f z) ↔ IsUnit (f (hx.jacobian z).det) := by
  constructor
  · exact fun h ↦ (hx.evals_surjective_iff z f).mp h.surjective
  · intro h
    refine ⟨?_, (hx.evals_surjective_iff z f).mpr h⟩
    intro D E hde
    rw [hx.evals_eq_mulVec z D, hx.evals_eq_mulVec z E] at hde
    apply (hx.evals_bijective f).injective
    rw [f.map_det, ← Matrix.isUnit_iff_isUnit_det] at h
    exact Matrix.mulVec_injective_of_isUnit h hde

end

end IsPBasis

/-! ## Coefficient extraction operators -/

section

/-- Composition of `n` elementary operators (lowerings or Euler factors).
Recording the recipe gives a crude bound on derivative use. -/
inductive CoefficientExtractor (y : ι → R)
    (d : ι → AbsoluteDerivation (RingHom.id R)) :
    ℕ → (R → R) → Prop
  | id : CoefficientExtractor y d 0 (fun a ↦ a)
  | lower {n t} (ht : CoefficientExtractor y d n t) (i : ι) (c : ℤ) :
      CoefficientExtractor y d (n + 1) (fun a ↦ t (c * d i a))
  | euler {n t} (ht : CoefficientExtractor y d n t) (i : ι) (c : ℤ) :
      CoefficientExtractor y d (n + 1) (fun a ↦ t (a - c * (y i * d i a)))

namespace CoefficientExtractor

variable {y : ι → R} {d : ι → AbsoluteDerivation (RingHom.id R)}
variable {n : ℕ} {t : R → R}

theorem add (h : CoefficientExtractor y d n t) (a b : R) : t (a + b) = t a + t b := by
  induction h generalizing a b with
  | id => rfl
  | lower _ _ _ ih => dsimp only; rw [map_add, mul_add, ih]
  | euler _ _ _ ih => dsimp only; rw [map_add, mul_add, mul_add, add_sub_add_comm, ih]

theorem pow_mul (h : CoefficientExtractor y d n t) (p : ℕ) [CharP R p] (a b : R) :
    t (a ^ p * b) = a ^ p * t b := by
  induction h generalizing b with
  | id => rfl
  | lower _ _ _ ih =>
    dsimp only
    rw [AbsoluteDerivation.leibniz, AbsoluteDerivation.apply_pow_charP_eq_zero, zero_mul, add_zero,
      RingHom.id_apply, mul_left_comm, ih]
  | euler _ i c ih =>
    dsimp only
    rw [AbsoluteDerivation.leibniz, AbsoluteDerivation.apply_pow_charP_eq_zero, zero_mul, add_zero,
      RingHom.id_apply,
      mul_left_comm (y i), mul_left_comm (c : R), ← mul_sub, ih]

theorem sub (h : CoefficientExtractor y d n t) (a b : R) : t (a - b) = t a - t b :=
  map_sub (AddMonoidHom.mk' _ h.add) _ _

theorem int_mul (h : CoefficientExtractor y d n t) (c : ℤ) (a : R) : t (c * a) = c * t a := by
  simp only [← zsmul_eq_mul]
  exact map_zsmul (AddMonoidHom.mk' _ h.add) _ _

theorem nat_mul (h : CoefficientExtractor y d n t) (c : ℕ) (a : R) : t (c * a) = c * t a := by
  simpa using h.int_mul c a

end CoefficientExtractor

variable [Fintype ι] [DecidableEq ι]
variable (y : ι → R)
    (d : ι → AbsoluteDerivation (RingHom.id R))
variable (hd : ∀ i j, d i (y j) = if j = i then 1 else 0)
include hd

private theorem extract_constant (s : Finset (ι → Fin p)) (hs : 0 ∉ s) :
    ∃ t, CoefficientExtractor y d s.card t ∧ t 1 = 1 ∧ ∀ f ∈ s, t (pMonomial y f) = 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨_, .id, rfl, by simp⟩
  | @insert f s hf ih =>
    simp only [Finset.mem_insert, not_or] at hs
    obtain ⟨t, ht, h1, h0⟩ := ih hs.2
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (Ne.symm hs.1)
    obtain ⟨c, hc⟩ := exists_int_mul_fin_eq_one R hi
    rw [Finset.card_insert_of_notMem hf]
    refine ⟨_, ht.euler i c, by simpa using h1, ?_⟩
    intro g hg
    rw [euler_pMonomial _ _ i (hd i), ht.sub, ht.int_mul, ht.nat_mul]
    rcases Finset.mem_insert.mp hg with rfl | hg
    · rw [← mul_assoc, hc, one_mul, sub_self]
    · rw [h0 g hg, mul_zero, mul_zero, sub_self]

/-- Extract p-th powers of expansion coefficients by boundedly many differentiations. -/
theorem exists_coefficientExtractor (e : ι → Fin p) :
    ∃ t, CoefficientExtractor y d (Fintype.card (ι → Fin p) - 1 + ∑ i, (e i).val) t ∧
      ∀ a, t (pSum p y a) = a e ^ p := by
  induction he : ∑ i, (e i).val using Nat.strong_induction_on generalizing e with
  | _ n ih =>
    by_cases he0 : e = 0
    · subst e
      simp only [Pi.zero_apply, Fin.val_zero, Finset.sum_const_zero] at he
      rw [← he, add_zero]
      obtain ⟨t, ht, h1, h0⟩ := extract_constant y d hd (Finset.univ.erase 0) (by simp)
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at ht
      refine ⟨t, ht, fun a ↦ ?_⟩
      rw [pSum_eq]
      apply Eq.trans (b := ∑ f, t (a f ^ p * pMonomial y f))
      · exact map_sum (AddMonoidHom.mk' _ ht.add) _ _
      simp only [ht.pow_mul p]
      rw [Finset.sum_eq_single 0 _ (by simp), pMonomial_zero, h1, mul_one]
      intro f hf h
      rw [h0 f (Finset.mem_erase.mpr ⟨h, hf⟩), mul_zero]
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp he0
      change e i ≠ 0 at hi
      obtain ⟨c, hc⟩ := exists_int_mul_fin_eq_one R hi
      have hdeg : (∑ j, ((e - Pi.single i 1 : ι → Fin p) j).val) + 1 = n := by
        have hpos : 0 < (e i).val := Fin.val_pos_iff.mpr ((Fin.zero_le _).lt_of_ne hi.symm)
        have : (∑ j : ι, if j = i then 1 else 0) = 1 := by simp
        rw [← he, ← this, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : j = i
        · simp [hj, Fin.val_sub_one_of_ne_zero hi, Nat.sub_add_cancel hpos]
        · simp [hj]
      obtain ⟨t, ht, h⟩ := ih _ (Nat.lt_of_succ_le hdeg.le) _ rfl
      rw [← hdeg, ← add_assoc]
      refine ⟨_, ht.lower i c, fun a ↦ ?_⟩
      have np (k : ℕ) : (k : R) ^ p = k := map_natCast (frobeniusPower R p) _
      rw [ht.int_mul, derivation_pSum _ _ i (hd i), h, Pi.sub_apply, Pi.single_eq_same,
        sub_add_cancel, sub_add_cancel, mul_pow, np, ← mul_assoc, hc, one_mul]

end

/-! ## Criteria -/

section
variable [Finite ι] [DecidableEq ι]

/-- Derivations exhibiting independence. -/
theorem isPIndependent_of_absoluteDerivation (p : ℕ) [Fact p.Prime] [CharP R p] [IsReduced R]
    (y : ι → R)
    (d : ι → AbsoluteDerivation (RingHom.id R))
    (hd : ∀ i j, d i (y j) = if j = i then 1 else 0) :
    IsPIndependent p y := by
  cases nonempty_fintype ι
  intro a b hab
  funext e
  obtain ⟨t, -, h⟩ := exists_coefficientExtractor y d hd e
  have : a e ^ p = b e ^ p := by rw [← h, ← h, hab]
  apply sub_eq_zero.mp
  exact IsNilpotent.eq_zero ⟨p, by rw [sub_pow_char, this, sub_self]⟩

namespace IsPBasis

/-- In a ring already equipped with a p-basis of a given size, derivations
suffice to exhibit a new p-basis of the same size. -/
theorem of_absoluteDerivation {x : ι → R} (hx : IsPBasis p x) (y : ι → R)
    (d : ι → AbsoluteDerivation (RingHom.id R))
    (hd : ∀ i j, d i (y j) = if j = i then 1 else 0) :
    IsPBasis p y := by
  have := hx.isReduced
  refine ⟨isPIndependent_of_absoluteDerivation p y d hd, ?_⟩
  cases nonempty_fintype ι
  -- Extraction operators give a left inverse for the transition matrix.
  choose t ht h using exists_coefficientExtractor y d hd (p := p)
  let A : Module.End R ((ι → Fin p) → R) :=
    { toFun := fun a ↦ hx.coeff (pSum p y a)
      map_add' := by intros; rw [pSum_add, coeff_add]
      map_smul' := by intros; rw [pSum_smul, coeff_pow_mul]; rfl }
  let B : Module.End R ((ι → Fin p) → R) :=
    { toFun := fun a e ↦ hx.coeff (t e (pSum p x a)) 0
      map_add' := by
        intro a b
        funext e
        rw [pSum_add, (ht e).add, coeff_add]
        rfl
      map_smul' := by
        intro r a
        funext e
        rw [pSum_smul, (ht e).pow_mul p, coeff_pow_mul]
        rfl }
  have hba : B * A = 1 := LinearMap.ext fun a ↦ funext fun e ↦ by
    change hx.coeff (t e (pSum p x (hx.coeff (pSum p y a)))) 0 = a e
    rw [hx.pSum_coeff, h, hx.coeff_pow, Pi.single_eq_same]
  -- Finite square, hence also right inverse.
  have hab : A * B = 1 := mul_eq_one_comm.mp hba
  exact fun r ↦ ⟨B (hx.coeff r), hx.coeff_injective (DFunLike.congr_fun hab (hx.coeff r))⟩

end IsPBasis
end

theorem isPIndependent_of_evals_surjective (p : ℕ) [Fact p.Prime] [CharP R p]
    [IsReduced R] [Finite ι] (y : ι → R)
    (h : Surjective (AbsoluteDerivation.evals (RingHom.id R) y)) : IsPIndependent p y := by
  classical
  choose d hd using fun i ↦ h (fun j ↦ if j = i then 1 else 0)
  exact isPIndependent_of_absoluteDerivation p y d (fun i j ↦ congrFun (hd i) j)

namespace IsPBasis

theorem isPBasis_iff_evals_surjective [Finite ι] {x : ι → R} (hx : IsPBasis p x) (y : ι → R) :
    IsPBasis p y ↔ Surjective (AbsoluteDerivation.evals (RingHom.id R) y) := by
  classical
  refine ⟨fun h ↦ (h.evals_bijective _).surjective, fun h ↦ ?_⟩
  choose d hd using fun i ↦ h (fun j ↦ if j = i then 1 else 0)
  exact hx.of_absoluteDerivation y d (fun i j ↦ congrFun (hd i) j)

/-- Jacobian criterion for change of p-basis. -/
protected theorem isPBasis_iff [Fintype ι] [DecidableEq ι]
    {x : ι → R} (hx : IsPBasis p x) (y : ι → R) :
    IsPBasis p y ↔ IsUnit (hx.jacobian y).det :=
  (hx.isPBasis_iff_evals_surjective y).trans (hx.evals_surjective_iff y _)

theorem det_jacobian_update [Fintype ι] [DecidableEq ι]
    {x : ι → R} (hx : IsPBasis p x) (i : ι) (a : R) :
    (hx.jacobian (update x i a)).det = hx.partialDerivative i a := by
  let U : Matrix ι ι R := 1
  have hj : hx.jacobian (update x i a) =
      U.updateRow i (∑ j, hx.partialDerivative j a • U j) := by
    ext j k
    by_cases hj : j = i
    · simp [jacobian_apply, hj, U, Matrix.one_apply]
    · simp [jacobian_apply, hj, U, Matrix.one_apply, partialDerivative_x]
  rw [hj, Matrix.det_updateRow_sum U i (fun j ↦ hx.partialDerivative j a)]
  simp [U]

theorem isPBasis_update_iff [Finite ι] [DecidableEq ι]
    {x : ι → R} (hx : IsPBasis p x) (i : ι) (a : R) :
    IsPBasis p (update x i a) ↔ IsUnit (hx.partialDerivative i a) := by
  cases nonempty_fintype ι
  rw [hx.isPBasis_iff, det_jacobian_update]

end IsPBasis

end OAI.RingTheory.Frobenius
end
-- <<< OAI.RingTheory.Frobenius.Jacobian


-- >>> OAI.RingTheory.Frobenius.Reindex
section
/-!
# Reindexing and iterating p-expansions

Splitting the indexing family into two parts factors each monomial and writes the
expansion as an iterated sum. Reindexing by a bijection also transports the
Cartier coefficients. Decomposing the exponents into digits combines a p-expansion
with a q-expansion and gives a basis for all iterates of Frobenius.
-/

section

namespace OAI.RingTheory.Frobenius

open Function

variable {ι κ M R : Type*} [Finite ι] [Finite κ] [CommMonoid M] [CommRing R] {p : ℕ}

/-! ## Index sum and option -/

lemma pMonomial_sum (x : ι ⊕ κ → M) (e : ι ⊕ κ → Fin p) :
    pMonomial x e =
      pMonomial (x ∘ Sum.inl) (e ∘ Sum.inl) * pMonomial (x ∘ Sum.inr) (e ∘ Sum.inr) := by
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  rw [pMonomial_eq, pMonomial_eq, pMonomial_eq, Fintype.prod_sum_type]
  rfl

lemma pMonomial_sum_elim (x : ι → M) (y : κ → M) (e : ι → Fin p) (f : κ → Fin p) :
    pMonomial (Sum.elim x y) (Sum.elim e f) = pMonomial x e * pMonomial y f :=
  pMonomial_sum _ _

lemma pMonomial_option (x : Option ι → M) (e : Option ι → Fin p) :
    pMonomial x e = pMonomial (x ∘ some) (e ∘ some) * x none ^ (e none).val := by
  let := Fintype.ofFinite ι
  rw [pMonomial_eq, pMonomial_eq, Fintype.prod_option, mul_comm]
  rfl

lemma pMonomial_option_elim' (y : M) (x : ι → M) (f : Fin p) (e : ι → Fin p) :
    pMonomial (Option.elim' y x) (Option.elim' f e) = pMonomial x e * y ^ f.val :=
  pMonomial_option _ _

lemma pSum_sum_type [Fintype (κ → Fin p)] (x : ι ⊕ κ → R)
    (c : (ι ⊕ κ → Fin p) → R) :
    pSum p x c = ∑ f, pSum p (x ∘ Sum.inl) (fun e ↦ c (Sum.elim e f)) *
      pMonomial (x ∘ Sum.inr) f := by
  let := Fintype.ofFinite (ι → Fin p)
  let := Fintype.ofFinite (ι ⊕ κ → Fin p)
  rw [pSum_eq, ← (Equiv.sumArrowEquivProdArrow ι κ (Fin p)).symm.sum_comp,
    Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [pSum_eq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [pMonomial_sum, ← mul_assoc]
  rfl

lemma pSum_sum_elim [Fintype (κ → Fin p)] (x : ι → R) (y : κ → R)
    (c : (ι ⊕ κ → Fin p) → R) :
    pSum p (Sum.elim x y) c = ∑ f, pSum p x (fun e ↦ c (Sum.elim e f)) * pMonomial y f :=
  pSum_sum_type _ _

lemma pSum_option (x : Option ι → R) (c : (Option ι → Fin p) → R) :
    pSum p x c = ∑ f, pSum p (x ∘ some) (fun e ↦ c (Option.elim' f e)) *
      x none ^ f.val := by
  let := Fintype.ofFinite (ι → Fin p)
  let := Fintype.ofFinite (Option ι → Fin p)
  let ϕ := Equiv.piOptionEquivProd (β := fun _ : Option ι ↦ Fin p)
  rw [pSum_eq, ← ϕ.symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [pSum_eq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have : ϕ.symm (f, e) = Option.elim' f e := by funext i; cases i <;> rfl
  rw [this, pMonomial_option, ← mul_assoc]
  rfl

lemma pSum_option_elim' (y : R) (x : ι → R) (c : (Option ι → Fin p) → R) :
    pSum p (Option.elim' y x) c =
      ∑ f, pSum p x (fun e ↦ c (Option.elim' f e)) * y ^ f.val :=
  pSum_option _ _

/-! ## Empty and singleton index -/

lemma pMonomial_of_isEmpty [IsEmpty ι] (x : ι → M) (e : ι → Fin p) : pMonomial x e = 1 := by
  let := Fintype.ofFinite ι
  rw [pMonomial_eq, Fintype.prod_empty]

lemma pSum_of_isEmpty [IsEmpty ι] (x : ι → R) (c : (ι → Fin p) → R) (e : ι → Fin p) :
    pSum p x c = c e ^ p := by
  classical
  rw [pSum_eq, Fintype.sum_unique, pMonomial_of_isEmpty, mul_one,
    Subsingleton.elim (default : ι → Fin p) e]

lemma pMonomial_of_unique [Unique ι] (x : ι → M) (e : ι → Fin p) :
    pMonomial x e = x default ^ (e default).val := by rw [pMonomial_eq, Fintype.prod_unique]

lemma pSum_of_unique [Unique ι] (x : ι → R) (c : (ι → Fin p) → R) :
    pSum p x c = ∑ j : Fin p, c (fun _ ↦ j) ^ p * x default ^ j.val := by
  classical
  rw [pSum_eq, ← (Equiv.funUnique ι (Fin p)).symm.sum_comp]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [pMonomial_of_unique]
  rfl

/-! ## Injective reindexing -/

section
variable [NeZero p]

lemma pMonomial_extend (x : κ → M) (e : ι → Fin p) {f : ι → κ} (hf : Injective f) :
    pMonomial x (extend f e 0) = pMonomial (x ∘ f) e := by
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  rw [pMonomial_eq, pMonomial_eq]
  symm
  refine Fintype.prod_of_injective f hf _ _ ?_ ?_
  · intro i hi
    rw [extend_apply' _ _ _ hi]
    simp
  · intro i
    rw [hf.extend_apply]
    rfl

omit [Finite ι] [Finite κ] in
private lemma exp_extend_injective {f : ι → κ} (hf : Injective f) :
    Injective (fun e : ι → Fin p ↦ extend f e 0) := by
  intro e d he
  funext i
  simpa only [hf.extend_apply] using congrFun he (f i)

lemma pSum_extend (x : κ → R) (c : (ι → Fin p) → R) {f : ι → κ} (hf : Injective f) :
    pSum p x (extend (fun e ↦ extend f e 0) c 0) = pSum p (x ∘ f) c := by
  let := Fintype.ofFinite (ι → Fin p)
  let := Fintype.ofFinite (κ → Fin p)
  rw [pSum_eq, pSum_eq]
  symm
  refine Fintype.sum_of_injective _ (exp_extend_injective hf) _ _ ?_ ?_
  · intro e he
    rw [extend_apply' _ _ _ he, Pi.zero_apply, zero_pow (NeZero.ne p), zero_mul]
  · intro e
    rw [(exp_extend_injective hf).extend_apply, pMonomial_extend _ _ hf]

variable {x : κ → R}

/-- A subfamily of a p-independent family is p-independent. -/
lemma IsPIndependent.subfamily (hx : IsPIndependent p x) (f : ι → κ) (hf : Injective f) :
    IsPIndependent p (x ∘ f) := by
  intro c d he
  rw [← pSum_extend _ _ hf, ← pSum_extend _ _ hf] at he
  funext e
  simpa only [(exp_extend_injective hf).extend_apply] using
    congrFun (hx he) (extend f e 0)

lemma IsPSpanning.of_subfamily (f : ι → κ) (hf : Injective f)
    (h : IsPSpanning p (x ∘ f)) :
    IsPSpanning p x := by
  intro r
  obtain ⟨c, rfl⟩ := h r
  exact ⟨_, pSum_extend _ _ hf⟩

lemma IsPIndependent.reindex (hx : IsPIndependent p x) (f : ι ≃ κ) :
    IsPIndependent p (x ∘ f) :=
  hx.subfamily f f.injective

lemma IsPSpanning.reindex (hx : IsPSpanning p x) (f : ι ≃ κ) :
    IsPSpanning p (x ∘ f) := by
  refine IsPSpanning.of_subfamily f.symm f.symm.injective ?_
  simpa [Function.comp_assoc] using hx

lemma IsPBasis.reindex (hx : IsPBasis p x) (f : ι ≃ κ) :
    IsPBasis p (x ∘ f) :=
  ⟨hx.independent.reindex f, hx.spanning.reindex f⟩

end

lemma pMonomial_reindex (x : κ → M) (f : ι ≃ κ) (e : ι → Fin p) :
    pMonomial (x ∘ f) e = pMonomial x (e ∘ f.symm) := by
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  rw [pMonomial_eq, pMonomial_eq]
  exact Fintype.prod_equiv f _ _ (by simp)

lemma pSum_reindex (x : κ → R) (f : ι ≃ κ) (c : (ι → Fin p) → R) :
    pSum p (x ∘ f) c = pSum p x (fun e ↦ c (e ∘ f)) := by
  let := Fintype.ofFinite (ι → Fin p)
  let := Fintype.ofFinite (κ → Fin p)
  rw [pSum_eq, pSum_eq]
  refine Fintype.sum_equiv (f.arrowCongr (Equiv.refl _)) _ _ fun e ↦ ?_
  rw [pMonomial_reindex]
  change _ = c ((e ∘ f.symm) ∘ f) ^ _ * pMonomial x (e ∘ f.symm)
  simp [Function.comp_assoc]

lemma IsPBasis.coeff_reindex [NeZero p] {x : κ → R} (hx : IsPBasis p x)
    (f : ι ≃ κ) (r : R) (e : ι → Fin p) :
    (hx.reindex f).coeff r e = hx.coeff r (e ∘ f.symm) := by
  have := ((hx.reindex f).pSum_coeff r).trans (hx.pSum_coeff r).symm
  rw [pSum_reindex] at this
  simpa [Function.comp_assoc] using congrFun (hx.1 this) (e ∘ f.symm)

/-! ## Iterating a p-expansion -/

variable {q : ℕ}

/-- Exponents for iterated Frobenius: pair low digits in `[0,p)` with high digits
in `[0,q)`, giving exponents in `[0,q*p)`. -/
def pDigitEquiv :
    ((ι → Fin p) × (ι → Fin q)) ≃ (ι → Fin (q * p)) :=
  (Equiv.prodComm _ _).trans ((Equiv.arrowProdEquivProdArrow ι (fun _ ↦ Fin q)
    (fun _ ↦ Fin p)).symm.trans ((Equiv.refl _).arrowCongr finProdFinEquiv))

omit [Finite ι] in
lemma pDigitEquiv_val (e : ι → Fin p) (f : ι → Fin q) (i : ι) :
    (pDigitEquiv (e, f) i).val = (e i).val + p * (f i).val := rfl

lemma pMonomial_pDigitEquiv (x : ι → M) (e : ι → Fin p) (f : ι → Fin q) :
    pMonomial x (pDigitEquiv (e, f)) = pMonomial x f ^ p * pMonomial x e := by
  let := Fintype.ofFinite ι
  rw [pMonomial_eq, pMonomial_eq, pMonomial_eq, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [pDigitEquiv_val, pow_add, pow_mul', mul_comm]

variable [NeZero p] [IsFrobeniusExponent R p]

lemma pSum_mul_index (x : ι → R) (c : (ι → Fin (q * p)) → R) :
    pSum (q * p) x c = pSum p x (fun e ↦ pSum q x (fun f ↦ c (pDigitEquiv (e, f)))) := by
  let := Fintype.ofFinite (ι → Fin p)
  let := Fintype.ofFinite (ι → Fin q)
  let := Fintype.ofFinite (ι → Fin (q * p))
  rw [pSum_eq, ← pDigitEquiv.sum_comp, Fintype.sum_prod_type]
  rw [pSum_eq (p := p)]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [pSum_eq, ← frobeniusPower_apply (p := p), map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [pMonomial_pDigitEquiv, pow_mul, frobeniusPower_apply, mul_pow, mul_assoc]

lemma IsPIndependent.mul_index {x : ι → R} (hq : IsPIndependent q x)
    (hp : IsPIndependent p x) : IsPIndependent (q * p) x := by
  intro c d he
  rw [pSum_mul_index, pSum_mul_index] at he
  funext e
  obtain ⟨⟨e, f⟩, rfl⟩ := pDigitEquiv.surjective e
  exact congrFun (hq (congrFun (hp he) e)) f

lemma IsPSpanning.mul_index {x : ι → R} (hq : IsPSpanning q x)
    (hp : IsPSpanning p x) : IsPSpanning (q * p) x := by
  intro r
  obtain ⟨c, rfl⟩ := hp r
  choose d hd using (fun e ↦ hq (c e))
  refine ⟨fun g ↦ uncurry d (pDigitEquiv.symm g), ?_⟩
  rw [pSum_mul_index]
  simp only [Equiv.symm_apply_apply, uncurry_apply_pair, hd]

lemma IsPBasis.mul_index {x : ι → R} (hq : IsPBasis q x)
    (hp : IsPBasis p x) : IsPBasis (q * p) x :=
  ⟨hq.independent.mul_index hp.independent, hq.spanning.mul_index hp.spanning⟩

lemma IsPBasis.coeff_mul_index {x : ι → R} (hq : IsPBasis q x) (hp : IsPBasis p x)
    (r : R) (e : ι → Fin p) (f : ι → Fin q) :
    (hq.mul_index hp).coeff r (pDigitEquiv (e, f)) = hq.coeff (hp.coeff r e) f := by
  have h := ((hq.mul_index hp).pSum_coeff r).trans (hp.pSum_coeff r).symm
  rw [pSum_mul_index] at h
  exact congrFun (hq.1 ((congrFun (hp.1 h) e).trans (hq.pSum_coeff _).symm)) f

lemma pSum_one_index (x : ι → R) (c : (ι → Fin 1) → R) :
    pSum 1 x c = c 0 := by
  classical
  let := Fintype.ofFinite ι
  rw [pSum_eq, Fintype.sum_unique, Subsingleton.elim (default : ι → Fin 1) 0, pMonomial_eq]
  simp

lemma isPBasis_one_index (x : ι → R) : IsPBasis 1 x := by
  constructor
  · intro c d h
    funext e
    rw [pSum_one_index, pSum_one_index] at h
    rw [Subsingleton.elim e 0, h]
  · intro r
    exact ⟨fun _ ↦ r, pSum_one_index _ _⟩

lemma IsPIndependent.pow {x : ι → R} (hx : IsPIndependent p x) (n : ℕ) :
    IsPIndependent (p ^ n) x := by
  induction n with
  | zero => rw [pow_zero]; exact (isPBasis_one_index x).independent
  | succ n ih => rw [pow_succ]; exact ih.mul_index hx

lemma IsPSpanning.pow {x : ι → R} (hx : IsPSpanning p x) (n : ℕ) :
    IsPSpanning (p ^ n) x := by
  induction n with
  | zero => rw [pow_zero]; exact (isPBasis_one_index x).spanning
  | succ n ih => rw [pow_succ]; exact ih.mul_index hx

lemma IsPBasis.pow {x : ι → R} (hx : IsPBasis p x) (n : ℕ) :
    IsPBasis (p ^ n) x :=
  ⟨hx.independent.pow n, hx.spanning.pow n⟩

end OAI.RingTheory.Frobenius
end
-- <<< OAI.RingTheory.Frobenius.Reindex


-- >>> OAI.AlgebraicGeometry.Resolution.Arcs.MonomialGrid
section
/-!
# Monomial grids and Cartier coefficients

A `MonomialGrid` consists of a p-basis of `L` and selected powers of its
elements that p-span the coefficient field `D`. On the selected (horizontal)
axes one reduces exponents modulo the corresponding powers of p. Bounding
the remaining (vertical) exponents by `N` gives a finite monomial basis for
the window of height `N`.

Cartier coefficients for the grid take the window of height `p * N` into
that of height `N`. For any polynomial p-basis, `MonomialGrid.exists_cartier_denominator`
gives a nonzero polynomial `J` such that each Cartier operator of that basis,
multiplied by `J`, preserves all sufficiently large windows of height `p * N`.

Suppose `D` is spherically complete and the coefficient ring contains units
of every positive norm. Then `MonomialGrid.exists_orthonormal_frame` pairs a
scaled monomial basis with an orthonormal one. The unitriangular change of
basis is used in the construction of Cartier frames.
-/

section
noncomputable section

namespace OAI.AlgebraicGeometry.Resolution.Arcs

open OAI.RingTheory.Frobenius Filter

variable {p n : ℕ} {D L : Type*}

/-- A p-basis of `L` with selected p-powers of its coordinates lying in `D`.
These powers p-span `D`. Their exponents give the horizontal side lengths of
a monomial grid, leaving the other axes unbounded. -/
structure MonomialGrid [Field L] (p : ℕ) (D : Type*) [Field D] [Algebra D L] (r : Fin n → L) where
  /-- A power of p on horizontal axes and zero on vertical axes. -/
  side : Fin n → ℕ
  shape : ∀ i, side i = 0 ∨ ∃ k, side i = p ^ k
  parameter : Fin n → D
  root : ∀ i, r i ^ side i = algebraMap D L (parameter i)
  spanning : IsPSpanning p parameter
  pBasis : IsPBasis p r

namespace MonomialGrid

section

variable [Field D] [Field L] [Algebra D L] {r : Fin n → L} (g : MonomialGrid p D r)

/-! ## Exponents and reduction -/

def monomial {M : Type*} [CommMonoid M] (r : Fin n → M) (e : Fin n → ℕ) :=
  ∏ i, r i ^ e i

lemma monomial_add {M : Type*} [CommMonoid M] (r : Fin n → M) (e f : Fin n → ℕ) :
    monomial r (e + f) = monomial r e * monomial r f := by
  simp [monomial, pow_add, Finset.prod_mul_distrib]

lemma carry (e f : Fin n → ℕ) :
    algebraMap D L (monomial g.parameter f) * monomial r e = monomial r (g.side * f + e) := by
  rw [monomial_add]
  simp [monomial, pow_mul, g.root]

/-- The range of reduced exponents (no restriction on vertical exponents). -/
def fundamental : Set (Fin n → ℕ) :=
  {e | ∀ i, e i % g.side i = e i}

def reduce (e : Fin n → ℕ) : g.fundamental :=
  ⟨fun i => e i % g.side i, fun _ => Nat.mod_mod ..⟩

lemma factor (e : Fin n → ℕ) :
    monomial r e = algebraMap D L (monomial g.parameter (fun i => e i / g.side i)) *
      monomial r (g.reduce e).1 := by
  rw [g.carry]
  exact congrArg (monomial r) (funext fun i => (Nat.div_add_mod _ _).symm)

/-- Bound on vertical exponents only. -/
def HasVerticalBound (N : ℕ) (e : Fin n → ℕ) : Prop :=
  ∀ i, g.side i = 0 → e i ≤ N

lemma hasVerticalBound_reduce {N} {e} (h : g.HasVerticalBound N e) : g.HasVerticalBound N (g.reduce e).1 :=
  fun i hi => (Nat.mod_le ..).trans (h i hi)

lemma bounded (e : g.fundamental) {N} (h : g.HasVerticalBound N e.1) (i) :
    e.1 i < g.side i + N + 1 := by
  rcases (g.side i).eq_zero_or_pos with h0 | h0
  · have := h i h0
    omega
  · rw [← e.2 i]
    exact (Nat.mod_lt _ h0).trans (by omega)

lemma finite_hasVerticalBound (N : ℕ) : Finite {e : g.fundamental // g.HasVerticalBound N e.1} :=
  Finite.of_injective (fun e i => (⟨e.1.1 i, g.bounded _ e.2 i⟩ : Fin _))
    (fun _ _ he => Subtype.ext (Subtype.ext (funext fun i =>
      congrArg Fin.val (congrFun he i))))

private lemma comparable (k : ℕ) (i) :
    g.side i ∣ p ^ k ∨ p ^ k ∣ g.side i := by
  rcases g.shape i with h | ⟨j, h⟩
  · exact Or.inr (h ▸ dvd_zero _)
  rw [h]
  exact (le_total j k).imp (pow_dvd_pow _) (pow_dvd_pow _)

private lemma separates (k : ℕ) (e f : g.fundamental) (t : Fin n → ℕ)
    (hf : ∀ i, f.1 i < p ^ k)
    (h : ∀ i, (g.side i * t i + f.1 i) % (p ^ k) = e.1 i) :
    e = f := by
  apply Subtype.ext
  funext i
  rcases g.comparable k i with hdiv | ⟨a, ha⟩
  · rw [← e.2 i, ← h, Nat.mod_mod_of_dvd _ hdiv, Nat.mul_add_mod, f.2 i]
  · rw [← h, ha, mul_assoc, Nat.mul_add_mod, Nat.mod_eq_of_lt (hf i)]

/-! ## Cartier coefficients of monomials -/

private lemma coeff_monomial_mem {q : ℕ} [NeZero q] (pBasis : IsPBasis q r)
    (i : Fin n → Fin q) (M : Submodule D L) (e : Fin n → ℕ)
    (h : (∀ j, e j % q = (i j).val) → monomial r (fun j => e j / q) ∈ M) :
    pBasis.coeff (monomial r e) i ∈ M := by
  let t (j) : Fin q := ⟨e j % q, Nat.mod_lt _ (NeZero.pos q)⟩
  have factor : monomial r e = monomial r (fun j => e j / q) ^ q * pMonomial r t := by
    simp only [monomial, pMonomial_eq, t, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    rw [← pow_mul', ← pow_add, Nat.div_add_mod]
  rw [factor, pBasis.coeff_pow_mul, pBasis.coeff_pMonomial, Pi.smul_apply]
  rcases eq_or_ne i t with rfl | hne
  · rw [Pi.single_eq_same, smul_eq_mul, mul_one]
    exact h (fun _ => rfl)
  · rw [Pi.single_eq_of_ne hne, smul_zero]
    exact M.zero_mem

/-- Cartier on a single term. Expand the scalar over q-th powers using horizontals.
The resulting shifts in exponents are horizontal and by whole side lengths. -/
private lemma coeff_term_mem {q : ℕ} [NeZero q] [IsFrobeniusExponent L q]
    (pBasis : IsPBasis q r) (hx : IsPSpanning q g.parameter)
    (i : Fin n → Fin q) (M : Submodule D L) (c : D) (e : Fin n → ℕ)
    (h : ∀ t : Fin n → ℕ,
      (∀ j, (g.side j * t j + e j) % q = (i j).val) →
      monomial r (fun j => (g.side j * t j + e j) / q) ∈ M) :
    pBasis.coeff (c • monomial r e) i ∈ M := by
  obtain ⟨d, rfl⟩ := hx c
  rw [Algebra.smul_def, pSum_eq, map_sum, Finset.sum_mul, pBasis.coeff_sum, Finset.sum_apply]
  apply M.sum_mem
  intro t _
  rw [map_mul, map_pow, mul_assoc, pBasis.coeff_pow_mul, Pi.smul_apply, smul_eq_mul,
    ← Algebra.smul_def]
  apply M.smul_mem
  rw [pMonomial_eq, ← monomial, g.carry]
  exact coeff_monomial_mem pBasis i M _ (h _)

/-- Distinct reduced exponents give D-linearly independent monomials. Use a
sufficiently large power q to separate their Cartier supports. -/
lemma linearIndependent [Fact p.Prime] [CharP D p] [CharP L p] :
    LinearIndependent D (fun e : g.fundamental => monomial r e.1) := by
  rw [linearIndependent_iff']
  intro s c h e he
  by_contra hne
  let k := s.sup (fun f => Finset.univ.sup f.val)
  have hk (f) (hf : f ∈ s) (j) : f.val j < p ^ k :=
    ((Finset.le_sup (f := f.val) (Finset.mem_univ j)).trans
      (Finset.le_sup (f := fun f => Finset.univ.sup f.val) hf)).trans_lt
      (Nat.lt_pow_self (Fact.out : p.Prime).one_lt)
  have pBasis := g.pBasis.pow k
  let i (j) : Fin (p ^ k) := ⟨_, hk e he j⟩
  have h' := congrArg (fun v => pBasis.coeff ((c e)⁻¹ • v) i) h
  rw [Finset.smul_sum, pBasis.coeff_sum, Finset.sum_apply,
    Finset.sum_eq_single_of_mem e he] at h'
  · rw [inv_smul_smul₀ hne, show monomial r e.val = pMonomial r i by rw [pMonomial_eq]; rfl,
      pBasis.coeff_pMonomial, Pi.single_eq_same, smul_zero, pBasis.coeff_zero, Pi.zero_apply] at h'
    exact one_ne_zero h'
  · intro f hf hne
    rw [smul_smul]
    exact g.coeff_term_mem pBasis (g.spanning.pow k) i ⊥ _ _
      (fun t h => False.elim (hne (g.separates k e f t (hk f hf) h).symm))

/-! ## Windows -/

section

variable (R : Type*) [CommRing R] [Algebra R L] {N M : ℕ}

/-- Span of monomials through vertical box degree N. -/
def window (N : ℕ) : Submodule R L :=
  Submodule.span R (monomial r '' {e | g.HasVerticalBound N e})

lemma window_mono : Monotone (g.window R) :=
  fun _ _ h => Submodule.span_mono
    (Set.image_mono (fun _ he i hi => (he i hi).trans h))

lemma monomial_mem {e} (h : g.HasVerticalBound N e) : monomial r e ∈ g.window R N :=
  Submodule.subset_span ⟨e, h, rfl⟩

lemma one_mem (N : ℕ) : 1 ∈ g.window R N := by
  simpa [monomial] using g.monomial_mem R (e := 0) (N := N) (by intro i hi; simp)

variable {R}

lemma mul_mem {x y} (hx : x ∈ g.window R N) (hy : y ∈ g.window R M) :
    x * y ∈ g.window R (N + M) := by
  have : g.window R N * g.window R M ≤ g.window R (N + M) := by
    unfold window
    rw [Submodule.span_mul_span]
    apply Submodule.span_mono
    rintro _ ⟨_, ⟨e, he, rfl⟩, _, ⟨f, hf, rfl⟩, rfl⟩
    exact ⟨e + f, fun i hi => add_le_add (he i hi) (hf i hi), monomial_add r e f⟩
  exact this (Submodule.mul_mem_mul hx hy)

variable (R)

/-- The ring consisting of the union of the windows. -/
def polynomial : Subring L := {
  carrier := {x | ∀ᶠ N in atTop, x ∈ g.window R N}
  zero_mem' := Eventually.of_forall fun _ => Submodule.zero_mem _
  one_mem' := Eventually.of_forall (g.one_mem R)
, add_mem' hx hy := Eventually.mono (Eventually.and hx hy)
    (fun _ h => Submodule.add_mem _ h.1 h.2)
  neg_mem' hx := Eventually.mono hx (fun _ => Submodule.neg_mem _)
  mul_mem' hx hy := by
    obtain ⟨N, hx⟩ := Eventually.exists hx
    obtain ⟨M, hy⟩ := Eventually.exists hy
    exact (eventually_ge_atTop (N + M)).mono
      (fun _ h => g.window_mono R h (g.mul_mem hx hy))
}

lemma mem_polynomial {x} :
    x ∈ g.polynomial R ↔ ∀ᶠ N in atTop, x ∈ g.window R N :=
  Iff.rfl

lemma algebraMap_mem_polynomial (c : R) : algebraMap R L c ∈ g.polynomial R :=
  Eventually.of_forall fun N => by
    simpa [Algebra.smul_def] using (g.window R N).smul_mem c (g.one_mem R N)

lemma variable_mem_polynomial (i) : r i ∈ g.polynomial R :=
  (eventually_ge_atTop 1).mono fun N h => by
    let e : Fin n → ℕ := Pi.single i (1 : ℕ)
    have hm : monomial r e = r i := by
      rw [monomial, Finset.prod_eq_single_of_mem i (Finset.mem_univ _)]
      · simp [e]
      · intro j _ hj
        simp [e, hj]
    rw [← hm]
    apply g.monomial_mem
    intro j _
    rcases eq_or_ne j i with rfl | hne
    · simpa [e] using h
    · simp [e, hne]

variable {R}

lemma polynomial_le {S : Subring L}
    (hR : ∀ c, algebraMap R L c ∈ S) (hr : ∀ i, r i ∈ S) :
    g.polynomial R ≤ S := by
  intro x hx
  obtain ⟨N, hw⟩ := ((g.mem_polynomial R).mp hx).exists
  clear hx
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨e, -, rfl⟩ := hx
    exact prod_mem fun i _ => pow_mem (hr i) _
  | zero => exact S.zero_mem
  | add _ _ _ _ hx hy => exact S.add_mem hx hy
  | smul _ _ _ hx =>
    rw [Algebra.smul_def]
    exact S.mul_mem (hR _) hx

lemma window_mem_polynomial {x N}
    (hx : x ∈ g.window R N) : x ∈ g.polynomial R :=
  (eventually_ge_atTop N).mono fun _ h => g.window_mono R h hx

variable (R)

/-- The reduced monomials suffice for the window. -/
lemma window_eq_span (hx : ∀ i, ∃ c : R, algebraMap R L c = algebraMap D L (g.parameter i))
    (N : ℕ) :
    g.window R N = Submodule.span R (Set.range (
      fun e : {e : g.fundamental // g.HasVerticalBound N e.1} => monomial r e.1.1)) := by
  apply le_antisymm
  · rw [window, Submodule.span_le]
    rintro _ ⟨e, he, rfl⟩
    choose d hd using hx
    have hc (f) : algebraMap D L (monomial g.parameter f) = algebraMap R L (monomial d f) := by
      simp [monomial, hd]
    rw [g.factor e, hc, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨⟨g.reduce e, g.hasVerticalBound_reduce he⟩, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨e, rfl⟩
    exact g.monomial_mem R e.2

end

section

variable [Fact p.Prime] [CharP L p]

/-- Cartier shrinks windows. -/
lemma coeff_mem_window {N : ℕ} {v} (hv : v ∈ g.window D (p * N)) (i) :
    g.pBasis.coeff v i ∈ g.window D N := by
  suffices ∀ c : D, g.pBasis.coeff (c • v) i ∈ g.window D N by
    simpa using this 1
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨e, he, rfl⟩ := hv
    intro c
    apply g.coeff_term_mem g.pBasis g.spanning
    intro t _
    exact g.monomial_mem D (fun j hj => Nat.div_le_of_le_mul (by simpa [hj] using he j hj))
  | zero => simp
  | add x y _ _ hx hy =>
    intro c
    rw [smul_add, g.pBasis.coeff_add]
    exact Submodule.add_mem _ (hx c) (hy c)
  | smul d _ _ ih =>
    intro c
    rw [smul_smul]
    exact ih _

lemma coeff_mem_polynomial {v} (hv : v ∈ g.polynomial D) (i) :
    g.pBasis.coeff v i ∈ g.polynomial D := by
  rw [g.mem_polynomial] at *
  exact hv.mono fun _ h => g.coeff_mem_window
    (g.window_mono D (Nat.le_mul_of_pos_left _ (NeZero.pos p)) h) _

/-! ## A common denominator for Cartier coefficients -/

open scoped Matrix in
/-- A common denominator for the Cartier operators of a polynomial p-basis.
For large `N`, the cleared operators preserve the window of height `p * N`.
The reduction in height absorbs the degrees of the adjugate matrix entries. -/
lemma exists_cartier_denominator {b : Fin n → L} (hb : IsPBasis p b)
    (h : ∀ i, b i ∈ g.polynomial D) :
    ∃ J ∈ g.polynomial D, J ≠ 0 ∧
      ∀ᶠ N in atTop, ∀ v ∈ g.window D (p * N), ∀ i,
        J * hb.coeff v i ∈ g.window D (p * N) := by
  let T : Matrix (Fin n → Fin p) (Fin n → Fin p) L :=
    Matrix.of fun i j => g.pBasis.coeff (pMonomial b j) i
  have transition (v) : T *ᵥ hb.coeff v = g.pBasis.coeff v := by
    have h' := congrArg g.pBasis.coeff (hb.pSum_coeff v)
    rw [pSum_eq, g.pBasis.coeff_sum] at h'
    rw [← h']
    ext i
    simp only [g.pBasis.coeff_pow_mul]
    simp [T, Matrix.mulVec, dotProduct, mul_comm]
  have unit : IsUnit T.det := by
    rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_surjective_iff_isUnit]
    intro v
    exact ⟨_, (transition _).trans (g.pBasis.coeff_pSum v)⟩
  have entry (i j) : T i j ∈ g.polynomial D := by
    apply g.coeff_mem_polynomial
    rw [pMonomial_eq]
    exact prod_mem (fun k _ => pow_mem (h k) _)
  have det_mem (A : Matrix (Fin n → Fin p) (Fin n → Fin p) L)
      (hA : ∀ i j, A i j ∈ g.polynomial D) :
      A.det ∈ g.polynomial D := by
    rw [Matrix.det_apply']
    exact sum_mem fun _ _ =>
      (g.polynomial D).mul_mem (intCast_mem _ _) (prod_mem fun _ _ => hA _ _)
  have adj : ∀ᶠ N in atTop, ∀ i j, T.adjugate i j ∈ g.window D N := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j =>
      (g.mem_polynomial D).mp ?_
    rw [Matrix.adjugate_apply]
    apply det_mem
    intro k t
    rw [Matrix.updateRow_apply, Pi.single_apply]
    split
    · split
      · exact (g.polynomial D).one_mem
      · exact zero_mem _
    · exact entry k t
  refine ⟨T.det, det_mem _ entry, unit.ne_zero, ?_⟩
  filter_upwards [adj] with N hN v hv i
  have : T.det • hb.coeff v = T.adjugate *ᵥ g.pBasis.coeff v := by
    rw [← transition, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
      Matrix.smul_mulVec, Matrix.one_mulVec]
  change (T.det • hb.coeff v) i ∈ _
  rw [this]
  have hle : N + N ≤ p * N := by
    simpa only [two_mul] using Nat.mul_le_mul_right N (Fact.out : p.Prime).two_le
  apply g.window_mono D hle
  exact Submodule.sum_mem _ fun j _ => g.mul_mem (hN i j) (g.coeff_mem_window hv j)

end

/-! ## Relations over a coefficient subring -/

/-- A system defined over a subring of a field has kernel spanned by vectors
over the subring (elementary elimination one equation at a time). -/
private lemma span_kernel {ι κ : Type*} [Fintype ι] (R : Subring D)
    (f : κ → (ι → D) →ₗ[D] D)
    (hf : ∀ j u, (∀ i, u i ∈ R) → f j u ∈ R)
    (s : Finset κ) (x : ι → D) (hx : ∀ j ∈ s, f j x = 0) :
    x ∈ Submodule.span D {u | (∀ i, u i ∈ R) ∧ ∀ j ∈ s, f j u = 0} := by
  classical
  let sols t := {u | (∀ i, u i ∈ R) ∧ ∀ j ∈ (t : Finset κ), f j u = 0}
  change x ∈ Submodule.span D (sols s)
  induction s using Finset.induction_on with
  | empty =>
    have e : ∑ i, x i • Pi.single i (1 : D) = x := by
      ext j
      simp [Pi.single_apply]
    rw [← e]
    apply Submodule.sum_mem
    intro i _
    apply Submodule.smul_mem
    refine Submodule.subset_span ⟨fun t => ?_, by simp⟩
    rw [Pi.single_apply]
    split
    · exact R.one_mem
    · exact R.zero_mem
  | @insert j s _ ih =>
    rw [Finset.forall_mem_insert] at hx
    have hs := ih hx.2
    by_cases hr : ∀ v ∈ sols s, f j v = 0
    · exact Submodule.span_mono (show sols s ⊆ sols (insert j s) from
        fun v hv => ⟨hv.1, (Finset.forall_mem_insert ..).mpr ⟨hr v hv, hv.2⟩⟩) hs
    push Not at hr
    obtain ⟨v, hv, hn⟩ := hr
    -- Project into the new kernel, scaled so as to preserve coordinateRing solutions.
    let π : (ι → D) →ₗ[D] (ι → D) :=
      f j v • LinearMap.id - (f j).smulRight v
    have hle : Submodule.span D (sols s) ≤
        (Submodule.span D (sols (insert j s))).comap π := by
      rw [Submodule.span_le]
      intro u hu
      change f j v • u - f j u • v ∈ Submodule.span D (sols (insert j s))
      refine Submodule.subset_span
        ⟨fun i => R.sub_mem (R.mul_mem (hf _ _ hv.1) (hu.1 i))
          (R.mul_mem (hf _ _ hu.1) (hv.1 i)), ?_⟩
      simp only [map_sub, map_smul, smul_eq_mul, Finset.forall_mem_insert]
      exact ⟨sub_eq_zero.mpr (mul_comm ..),
        fun k hk => by rw [hu.2 k hk, hv.2 k hk, mul_zero, mul_zero, sub_self]⟩
    have h : π x ∈ Submodule.span D (sols (insert j s)) := hle hs
    simpa [π, hx.1, Submodule.smul_mem_iff _ hn] using h

/-- Every D-linear relation among polynomials over a subring containing
the horizontal powers is spanned by relations over that subring. -/
lemma mem_span_relations [Fact p.Prime] [CharP D p] [CharP L p]
    (R : Subring D) (hx : ∀ i, g.parameter i ∈ R)
    {ι : Type*} [Fintype ι] (y : ι → L)
    (hy : ∀ i, y i ∈ g.polynomial R)
    (c : ι → D) (hc : ∑ i, c i • y i = 0) :
    c ∈ Submodule.span D {z | (∀ i, z i ∈ R) ∧ ∑ i, z i • y i = 0} := by
  simp only [g.mem_polynomial] at hy
  obtain ⟨N, hN⟩ := (eventually_all.mpr hy).exists
  let J := {e : g.fundamental // g.HasVerticalBound N e.1}
  have : Finite J := g.finite_hasVerticalBound N
  let := Fintype.ofFinite J
  let v (e : J) := monomial r e.1.1
  have hv : LinearIndependent D v :=
    g.linearIndependent.comp _ Subtype.val_injective
  rw [g.window_eq_span R (fun i => ⟨⟨_, hx i⟩, rfl⟩)] at hN
  choose a ha using fun i =>
    (Submodule.mem_span_range_iff_exists_fun R (v := v)).mp (hN i)
  let f (e : J) : (ι → D) →ₗ[D] D :=
    ∑ i, (a i e : D) • LinearMap.proj i
  have hf (e : J) (u) (hu : ∀ i, u i ∈ R) : f e u ∈ R := by
    simp only [f, LinearMap.sum_apply]
    exact sum_mem fun i _ => R.mul_mem (a i e).2 (hu i)
  have kernel (z) : (∀ e ∈ Finset.univ, f e z = 0) ↔ ∑ i, z i • y i = 0 := by
    have h : ∑ i, z i • y i = ∑ e, f e z • v e := by
      simp_rw [← ha, Finset.smul_sum]
      rw [Finset.sum_comm]
      simp only [f, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
        smul_eq_mul, Finset.sum_smul]
      exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun i _ => by
        rw [mul_comm, mul_smul]
        rfl
    rw [h]
    refine ⟨fun hz => Finset.sum_eq_zero fun e he => by rw [hz e he, zero_smul], ?_⟩
    exact fun hz e _ => Fintype.linearIndependent_iff.mp hv _ hz e
  simpa only [kernel] using span_kernel R f hf Finset.univ c ((kernel c).mpr hc)

end

/-!
## Orthonormal frames

Over a spherically complete field we can orthogonalize a finite independent
family by successive shears. Rescaling both families by units of the
coefficient ring gives an orthonormal family and preserves the original
span over that ring. Reversing the order makes the basis change upper
unitriangular.
-/

open OAI.Analysis.Nonarchimedean NormedSpace OAI.LinearAlgebra

variable [NormedField D] [NormedField L] [NormedAlgebra D L]

private lemma orthonormal_frame
    [IsUltrametricDist D] [IsUltrametricDist L] [SphericallyComplete D]
    (R : Subring D)
    (scale : ∀ t : ℝ, 0 < t → ∃ c ∈ R, c⁻¹ ∈ R ∧ ‖c‖ = t)
    {m : ℕ} {v : Fin m → L} (hv : LinearIndependent D v) :
    ∃ (y Y : Fin m → L) (g : Unitriangular m D),
      Y = (Unitriangular.map (algebraMap D L) g).actVec y ∧
      OrthonormalFamily D Y ∧
      Submodule.span R (Set.range v) = Submodule.span R (Set.range y) ∧
      Submodule.span D (Set.range v) = Submodule.span D (Set.range Y) := by
  obtain ⟨w, hw, hsh, -⟩ := exists_shear_nearOrthogonal
    (Nat.zero_le m) v (.isEmpty le_rfl)
    (le_refl 1) (.inr (inferInstance : SphericallyComplete D))
  have hp (i) : 0 < ‖w i‖ := by
    rw [norm_pos_iff]
    intro he
    apply hv.notMem_span i
    have := hsh (Submodule.span D (v '' {i}ᶜ)) i
      (fun j hj => Submodule.subset_span ⟨j, hj.ne, rfl⟩)
    simpa [he] using this
  choose c hc hi hn using fun i => scale _ (inv_pos.mpr (hp i))
  have hc0 (i) : c i ≠ 0 := by rw [← norm_pos_iff, hn]; exact inv_pos.mpr (hp i)
  let y (i : Fin m) := c i.rev • v i.rev
  let Y (i : Fin m) := c i.rev • w i.rev
  have recover (i) : v i = (c i)⁻¹ • y i.rev := by
    simp [y, inv_smul_smul₀ (hc0 _)]
  -- The shear becomes upper-triangular on reversing the tuple.
  let row (i : Fin m) (j : Fin m) := if i < j then y j else 0
  have mem (i) : Y i - y i ∈ Submodule.span D (Set.range (row i)) := by
    change c i.rev • w i.rev - c i.rev • v i.rev ∈ _
    rw [← smul_sub]
    apply Submodule.smul_mem
    apply hsh
    intro j hj
    rw [recover j]
    exact Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨j.rev, ite_eq_left (Fin.rev_lt_rev.mp (by simpa using hj))⟩)
  choose a ha using fun i => (Submodule.mem_span_range_iff_exists_fun D).mp (mem i)
  let g : Unitriangular m D :=
    { toMatrix := Matrix.of fun i j =>
        (if i < j then a i j else 0) + (if i = j then 1 else 0)
      diag_one := by simp
      below_diag_zero := fun h => by simp [h.not_gt, h.ne'] }
  refine ⟨y, Y, g, ?_, ?_, ?_, ?_⟩
  · ext i
    rw [Unitriangular.actVec_apply]
    simp only [g, Unitriangular.map_apply, Matrix.of_apply, ← Algebra.smul_def, add_smul,
      Finset.sum_add_distrib]
    have h := ha i
    simp only [row, smul_ite, smul_zero] at h
    simp [ite_smul, h]
  · refine ⟨(hw.smul c).comp _ Fin.rev_involutive.injective, fun i => ?_⟩
    dsimp [Y]
    rw [norm_smul, hn]
    exact inv_mul_cancel₀ (hp _).ne'
  · apply le_antisymm <;> rw [Submodule.span_le]
    · rintro _ ⟨i, rfl⟩
      rw [recover]
      exact Submodule.smul_mem _ (⟨_, hi i⟩ : R)
        (Submodule.subset_span (Set.mem_range_self _))
    · rintro _ ⟨i, rfl⟩
      exact Submodule.smul_mem _ (⟨_, hc i.rev⟩ : R)
        (Submodule.subset_span (Set.mem_range_self _))
  · rw [← hsh.span_eq]
    apply le_antisymm <;> rw [Submodule.span_le]
    · rintro _ ⟨i, rfl⟩
      simpa [Y, inv_smul_smul₀ (hc0 _)] using
        (Submodule.span D (Set.range Y)).smul_mem (c i)⁻¹
          (Submodule.subset_span (Set.mem_range_self i.rev))
    · rintro _ ⟨i, rfl⟩
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _))

/-- A unitriangular matrix over `D` carries generators of the window over `R`
to an orthonormal basis of the window over `D`. -/
theorem exists_orthonormal_frame
    [Fact p.Prime] [CharP D p] [CharP L p]
    [IsUltrametricDist D] [IsUltrametricDist L] [SphericallyComplete D]
    {r : Fin n → L} (t : MonomialGrid p D r)
    (R : Subring D) (hx : ∀ i, t.parameter i ∈ R)
    (scale : ∀ u : ℝ, 0 < u → ∃ c ∈ R, c⁻¹ ∈ R ∧ ‖c‖ = u)
    (N : ℕ) :
    ∃ (m : ℕ) (y Y : Fin m → L) (g : Unitriangular m D),
      Y = (Unitriangular.map (algebraMap D L) g).actVec y ∧
      OrthonormalFamily D Y ∧
      t.window R N = Submodule.span R (Set.range y) ∧
      t.window D N = Submodule.span D (Set.range Y) := by
  have := t.finite_hasVerticalBound N
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin
    {e : t.fundamental // t.HasVerticalBound N e.1}
  let v := fun e : {e : t.fundamental // t.HasVerticalBound N e.1} => monomial r e.1.1
  have hi : LinearIndependent D v :=
    t.linearIndependent.comp _ Subtype.val_injective
  rw [t.window_eq_span R (fun i => ⟨⟨_, hx i⟩, rfl⟩),
    t.window_eq_span D (fun _ => ⟨_, rfl⟩),
    ← e.symm.surjective.range_comp v]
  exact ⟨m, orthonormal_frame R scale (hi.comp _ e.symm.injective)⟩

end MonomialGrid

end OAI.AlgebraicGeometry.Resolution.Arcs
end
-- <<< OAI.AlgebraicGeometry.Resolution.Arcs.MonomialGrid


-- >>> OAI.RingTheory.Frobenius.Confinement
section
/-!
# Confinement for Frobenius-shrinking additive operators

Additive recurrences homogeneous of degree less than one under Frobenius
scaling improve certain approximations from a subfield. We show that the
error can be made at most one when the subfield is algebraically closed
or lies over a spherically complete field and the intermediate fields
containing a given finite tuple are p-spanned by that tuple.
-/

section

namespace OAI.RingTheory.Frobenius
open OAI.Analysis.Nonarchimedean NormedSpace

noncomputable section

universe u v

/-- If a Frobenius-shrinking recurrence over `K` strictly improves every approximation
to `y` with error bigger than one, then `y` is within one of `K`. -/
def Confined (p : ℕ) {M : Type u} [NormedField M] (K : Subfield M) : Prop :=
  ∀ {n : ℕ} {ι : Type v} [Fintype ι] (r : ι → ℕ) (G : ι → M →+ M),
    (∀ i, r i < p ^ n) →
    (∀ i t z, G i (t ^ (p ^ n) * z) = t ^ (r i) * G i z) →
    (∀ i, Set.MapsTo (G i) K K) →
    ∀ {c}, c ∈ K → ∀ y,
    (∀ z ∈ K, 1 < ‖y - z‖ → ‖y - (c - ∑ i, G i z)‖ < ‖y - z‖) →
    ∃ z ∈ K, ‖y - z‖ ≤ 1

section AlgClosed
open Polynomial

/-- Over an algebraically closed subfield one can find an actual fixed point by
looking on `Q`-th powers. -/
theorem confined_of_isAlgClosed (p : ℕ) [NeZero p] {M : Type*} [NormedField M] (K : Subfield M)
    [IsAlgClosed K] : Confined p K := by
  intro n ι _ r G hr hG hK c hc y hy
  let a (i) : K := ⟨G i 1, hK i K.one_mem⟩
  let F : K[X] := X ^ (p ^ n) - (C ⟨c, hc⟩ - ∑ i, C (a i) * X ^ r i)
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_root F (by
    intro h
    have := coeff_eq_zero_of_degree_lt (p := F) (n := p ^ n) (by
      rw [h]; exact_mod_cast NeZero.pos (p ^ n))
    simp [F, finsetSum_coeff, coeff_C, NeZero.ne, coeff_X_pow,
      fun i => (hr i).ne'] at this)
  simp only [IsRoot.def, F, eval_sub, eval_pow, eval_X, eval_C, eval_finsetSum,
    eval_mul, sub_eq_zero] at ht
  have hfix : c - ∑ i, G i (t.val ^ (p ^ n)) = t.val ^ (p ^ n) := by
    simpa [fun i => show G i (t.val ^ (p ^ n)) = _ by simpa using hG i t 1, a,
      mul_comm] using (congrArg K.subtype ht.symm)
  refine ⟨_, K.pow_mem t.property (p ^ n), le_of_not_gt fun h => ?_⟩
  simpa [hfix] using hy _ (K.pow_mem t.property (p ^ n)) h

end AlgClosed

lemma pMonomial_mem_subfield {τ M : Type*} [Finite τ] [Field M] {x : τ → M} {K : Subfield M}
    (hx : ∀ i, x i ∈ K) {q : ℕ} (e : τ → Fin q) : pMonomial x e ∈ K := by
  have := Fintype.ofFinite τ
  rw [pMonomial_eq]
  exact prod_mem fun _ _ => pow_mem (hx _) _

/-! ## Finite confinement over finitely generated fields

Use spaces of polynomials of bounded multidegree over the base field
`D` and divide by a common denominator.
-/

section Box

open Submodule

variable {D M τ : Type*} [Field D] [Field M] [Algebra D M] [Fintype τ]

private abbrev generatedField (D : Type*) [Field D] [Algebra D M] (t : τ → M) :=
  Subfield.closure (Set.range (algebraMap D M) ∪ Set.range t)

variable (D) (t : τ → M)

private def box (n : ℕ) : Submodule D M :=
  span D (Set.range (pMonomial (p := n + 1) t))

private lemma box_mon {n : ℕ} (e : τ → Fin (n + 1)) : pMonomial t e ∈ box D t n :=
  subset_span ⟨e, rfl⟩

private lemma box_one (n : ℕ) : 1 ∈ box D t n := by simpa using box_mon D t (n := n) 0

variable {D t}

private lemma box_mul {x y : M} {m n} (hx : x ∈ box D t m) (hy : y ∈ box D t n) :
    x * y ∈ box D t (m + n) := by
  suffices box D t m * box D t n ≤ box D t (m + n) from this (mul_mem_mul hx hy)
  unfold box
  rw [span_mul_span]
  apply span_mono
  rintro _ ⟨_, ⟨e, rfl⟩, _, ⟨f, rfl⟩, rfl⟩
  exact ⟨fun i => ⟨(e i).val + (f i).val, by omega⟩,
    by simp [pMonomial_eq, pow_add, Finset.prod_mul_distrib]⟩

private lemma box_pow {x : M} {n} (hx : x ∈ box D t n) (r : ℕ) :
    x ^ r ∈ box D t (r * n) := by
  induction r with
  | zero => rw [pow_zero]; exact box_one D t _
  | succ r h => rw [pow_succ, Nat.succ_mul]; exact box_mul h hx

private lemma box_mem {x : M} {n} (hx : x ∈ box D t n) : x ∈ generatedField D t := by
  induction hx using span_induction with
  | mem x hx =>
    obtain ⟨_, rfl⟩ := hx
    exact pMonomial_mem_subfield (fun i => Subfield.subset_closure (Or.inr ⟨i, rfl⟩)) _
  | zero => exact zero_mem _
  | add _ _ _ _ h h' => exact add_mem h h'
  | smul a _ _ h =>
    rw [Algebra.smul_def]
    exact mul_mem (Subfield.subset_closure (Or.inl ⟨a, rfl⟩)) h

private lemma exists_denominator {x : M} (hx : x ∈ generatedField D t) :
    ∃ n, ∃ d ∈ box D t n, d ≠ 0 ∧ d * x ∈ box D t n := by
  classical
  induction hx using Subfield.closure_induction with
  | mem x hx =>
    refine ⟨1, 1, box_one D t _, one_ne_zero, ?_⟩
    rw [one_mul]
    rcases hx with (⟨a, rfl⟩ | ⟨i, rfl⟩)
    · simpa [Algebra.smul_def] using Submodule.smul_mem _ a (box_one D t 1)
    · simpa [pMonomial_single] using box_mon D t (n := 1) (Pi.single i 1)
  | one => exact ⟨0, 1, box_one D t _, one_ne_zero, by rw [mul_one]; exact box_one D t _⟩
  | neg _ _ h =>
    obtain ⟨n, d, hd, h0, h⟩ := h
    exact ⟨n, d, hd, h0, by rw [mul_neg]; exact neg_mem h⟩
  | inv x _ h =>
    by_cases hx : x = 0
    · simpa [hx] using h
    obtain ⟨_, _, hd, h0, h⟩ := h
    exact ⟨_, _, h, mul_ne_zero h0 hx, by rwa [mul_inv_cancel_right₀ hx]⟩
  | add x y _ _ h g =>
    obtain ⟨_, d, hd, h0, h⟩ := h
    obtain ⟨_, e, he, g0, g⟩ := g
    exact ⟨_, _, box_mul hd he, mul_ne_zero h0 g0, by
      rw [show d * e * (x + y) = (d * x) * e + d * (e * y) by ring]
      exact add_mem (box_mul h he) (box_mul hd g)⟩
  | mul _ _ _ _ h g =>
    obtain ⟨_, _, hd, h0, h⟩ := h
    obtain ⟨_, _, he, g0, g⟩ := g
    exact ⟨_, _, box_mul hd he, mul_ne_zero h0 g0, by rw [mul_mul_mul_comm]; exact box_mul h g⟩

private lemma exists_common_denominator {s : Set M} (hs : s.Finite) (h : s ⊆ generatedField D t) :
    ∃ n, ∃ d ∈ box D t n, d ≠ 0 ∧ ∀ x ∈ s, d * x ∈ box D t n := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨0, 1, box_one D t _, one_ne_zero, by simp⟩
  | @insert a s _ _ ih =>
    obtain ⟨_, d, hd, h0, g⟩ := ih ((Set.subset_insert _ _).trans h)
    obtain ⟨_, e, he, g0, ha⟩ := exists_denominator (h (Set.mem_insert a s))
    refine ⟨_, _, box_mul hd he, mul_ne_zero h0 g0, ?_⟩
    rintro x (rfl | hx)
    · rw [mul_assoc]; exact box_mul hd ha
    · rw [mul_right_comm]; exact box_mul (g x hx) he

variable {β : Type*} [Finite β] {b : β → D}

/-- Degree calculation. It suffices to clear `G` on finitely many low-degree
monomials. -/
private lemma map_box {d : M} {n r Q : ℕ} (hQ : 0 < Q) (hb : IsPSpanning Q b)
    (G : M →+ M) (hG : ∀ a z, G (a ^ Q * z) = a ^ r * G z)
    (low : ∀ (i : β → Fin Q) (e : τ → Fin Q), d * G (pMonomial b i • pMonomial t e) ∈ box D t n)
    {x} (hx : x ∈ box D t (Q * n)) : d * G x ∈ box D t (r * n + n) := by
  suffices ∀ a : D, d * G (a • x) ∈ box D t (r * n + n) by simpa using this 1
  induction hx using span_induction with
  | zero => simp
  | add _ _ _ _ h g =>
    intro a
    rw [smul_add, map_add, mul_add]
    exact add_mem (h _) (g _)
  | smul _ _ _ h =>
    intro a
    rw [smul_smul]
    exact h _
  | mem x hx =>
    obtain ⟨e, rfl⟩ := hx
    let u (j : τ) : Fin (n + 1) := ⟨(e j).val / Q, by
      have := Nat.div_le_div_right (c := Q) (Nat.le_of_lt_succ (e j).isLt)
      rw [Nat.mul_div_cancel_left _ hQ] at this
      omega⟩
    let v (j : τ) : Fin Q := ⟨(e j).val % Q, Nat.mod_lt _ hQ⟩
    have split : pMonomial t e = pMonomial t u ^ Q * pMonomial t v := by
      simp only [pMonomial_eq, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [← pow_mul', ← pow_add]
      exact congrArg _ (Nat.div_add_mod _ _).symm
    intro a
    have := Fintype.ofFinite (β → Fin Q)
    obtain ⟨c, rfl⟩ := hb a
    rw [pSum_eq, Finset.sum_smul, map_sum, Finset.mul_sum]
    apply Submodule.sum_mem
    intro i _
    rw [split, mul_smul_mul_comm, ← smul_pow, hG, mul_left_comm]
    exact box_mul (box_pow (Submodule.smul_mem _ _ (box_mon D t u)) _) (low i v)

/-- A finite list of Frobenius-shrinking operators preserving a
finitely generated field `D(t)` also preserves a finite-dimensional space
`W = d^{-Q} box(Q n)` (division by fixed denominator) containing any given `c`.
Here `d` is chosen to clear finitely many low-degree images and `c` into
`box(n)`. Stability follows since, for `z ∈ W`,

`d^Q G(z) = d^(Q-1-r) (d G(d^Q z))`

and by `map_box` the RHS has factors of degrees
`≤ (Q-1-r) n` and `≤ r n + n`. -/
private lemma stable_finiteDimensional {Q : ℕ} (hQ : 0 < Q) (hb : IsPSpanning Q b)
    {ι : Type*} [Finite ι] (r : ι → ℕ) (G : ι → M →+ M) (hr : ∀ i, r i < Q)
    (hG : ∀ i a z, G i (a ^ Q * z) = a ^ (r i) * G i z)
    (hst : ∀ i, Set.MapsTo (G i) (generatedField D t) (generatedField D t))
    {c : M} (hc : c ∈ generatedField D t) :
    ∃ W : Submodule D M, W.FG ∧ (W : Set M) ⊆ generatedField D t ∧ c ∈ W ∧
      ∀ i, Set.MapsTo (G i) W W := by
  let low (j : ι × (β → Fin Q) × (τ → Fin Q)) := G j.1 (pMonomial b j.2.1 • pMonomial t j.2.2)
  obtain ⟨n, d, hd, h0, clear⟩ := exists_common_denominator ((Set.finite_range low).insert c) (by
    refine Set.insert_subset hc (Set.range_subset_iff.mpr fun _ => hst _ ?_)
    rw [Algebra.smul_def]
    exact mul_mem (Subfield.subset_closure (Or.inl ⟨_, rfl⟩))
      (pMonomial_mem_subfield (fun i => Subfield.subset_closure (Or.inr ⟨i, rfl⟩)) _))
  let W := (box D t (Q * n)).map (LinearMap.mulLeft D (d ^ Q)⁻¹)
  have hW (z) (hz : d ^ Q * z ∈ box D t (Q * n)) : z ∈ W :=
    mem_map.mpr ⟨_, hz, inv_mul_cancel_left₀ (pow_ne_zero _ h0) _⟩
  refine ⟨W, (fg_span (Set.finite_range _)).map _, ?_, hW c ?_, ?_⟩
  · rintro z ⟨x, hx, rfl⟩
    exact mul_mem (inv_mem (pow_mem (box_mem hd) Q)) (box_mem hx)
  · rw [show Q = Q - 1 + 1 by omega, pow_succ, mul_assoc, Nat.succ_mul]
    exact box_mul (box_pow hd _) (clear _ (Set.mem_insert ..))
  · intro i z hz
    have hz' : d ^ Q * z ∈ box D t (Q * n) := by
      obtain ⟨x, hx, rfl⟩ := mem_map.mp hz
      rwa [LinearMap.mulLeft_apply, mul_inv_cancel_left₀ (pow_ne_zero _ h0)]
    have key := map_box hQ hb _ (hG i)
      (fun j e => clear _ (.inr ⟨(i, j, e), rfl⟩)) hz'
    apply hW
    rw [show Q = Q - 1 - r i + (1 + r i) by have := hr i; omega,
      pow_add, pow_add, pow_one, mul_assoc, mul_assoc, ← hG i,
      Nat.add_mul, Nat.add_mul, one_mul, Nat.add_comm n]
    exact box_mul (box_pow hd _) key

end Box

/-- Confinement over a spherically complete base `D`, if all intermediate
fields containing `x` are p-spanned by `x`.

Given the recurrence, we first pass to a stable finitely generated intermediate field;
within that we can further confine to a finite-dimensional space. -/
theorem confined_of_spanning {D M : Type*}
    [NormedField D] [NormedField M] [NormedAlgebra D M]
    [IsUltrametricDist D] [SphericallyComplete D] [IsUltrametricDist M]
    {p : ℕ} [Fact p.Prime] [CharP D p] [CharP M p]
    {K : Subfield M} (hD : Set.range (algebraMap D M) ⊆ K)
    {β : Type*} [Finite β] {b : β → D} (hb : IsPSpanning p b)
    {τ : Type*} [Finite τ] {x : τ → M} (hx : ∀ j, x j ∈ K)
    (hspan : ∀ L : Subfield M, Set.range (algebraMap D M) ⊆ L → L ≤ K →
      ∀ h : ∀ j, x j ∈ L, IsPSpanning p (fun j => (⟨x j, h j⟩ : L))) :
    Confined p K := by
  intro n ι _ r G hr hG hK c hc y hy
  let low (j : ι × (τ → Fin (p ^ n))) := G j.1 (pMonomial x j.2)
  let s := insert c (Set.range x ∪ Set.range low)
  have hs : s ⊆ K :=
    Set.insert_subset hc (Set.union_subset (Set.range_subset_iff.mpr hx)
      (Set.range_subset_iff.mpr fun j => hK j.1 (pMonomial_mem_subfield hx _)))
  let : Fintype s := (((Set.finite_range x).union (Set.finite_range low)).insert c).fintype
  let L := generatedField D (Subtype.val : s → M)
  have le : L ≤ K := Subfield.closure_le.mpr
    (Set.union_subset hD (Set.range_subset_iff.mpr fun z => hs z.property))
  have inclusion : s ⊆ L := fun z hz => Subfield.subset_closure (Or.inr ⟨⟨z, hz⟩, rfl⟩)
  specialize hspan L (fun _ hz => Subfield.subset_closure (Or.inl hz)) le
    (fun j => inclusion (.inr (.inl ⟨j, rfl⟩)))
  have stable (i) : Set.MapsTo (G i) L L := by
    intro z hz
    obtain ⟨a, ha⟩ := hspan.pow n (⟨z, hz⟩ : L)
    have := Fintype.ofFinite (τ → Fin (p ^ n))
    rw [show z = L.subtype _ from congrArg L.subtype ha.symm,
      map_pSum, pSum_eq, map_sum]
    apply L.sum_mem
    intro e _
    rw [hG]
    exact mul_mem (pow_mem (a e).property _) (inclusion (.inr (.inr ⟨(i, e), rfl⟩)))
  obtain ⟨W, fg, sub, cW, st⟩ := stable_finiteDimensional (NeZero.pos _) (hb.pow n) r G hr hG stable
    (inclusion (Set.mem_insert ..))
  have := Module.Finite.iff_fg.mpr fg
  have := finiteDimensional_sphericallyComplete D W
  obtain ⟨z, best⟩ := SphericallyComplete.exists_best_approximation
    (f := fun z : W => z.val) (fun _ _ => rfl) y
  have hz := le (sub z.property)
  refine ⟨z, hz, le_of_not_gt fun h => (hy z hz h).not_ge ?_⟩
  rw [← dist_eq_norm, ← dist_eq_norm]
  exact best ⟨_, W.sub_mem cW (W.sum_mem fun i _ => st i z.property)⟩

end

end OAI.RingTheory.Frobenius
end
-- <<< OAI.RingTheory.Frobenius.Confinement


-- >>> OAI.RingTheory.Frobenius.Span
section
/-!
# The subring spanned by p-monomials

For a finite tuple `x` and a nonzero additive power map, `pSpan p x` is the
range of `pSum p x`. It is the smallest subring containing the tuple and
all p-th powers. In particular, it is the whole ring exactly when the tuple
is p-spanning.
-/

section

namespace OAI.RingTheory.Frobenius

noncomputable section

variable {R : Type*} [CommRing R] {ι : Type*}

private theorem mul_term_mem (p : ℕ) [NeZero p] [IsFrobeniusExponent R p]
    [Finite ι] (x : ι → R) (e f : ι → Fin p) (a b : R) :
    a ^ p * pMonomial x e * (b ^ p * pMonomial x f) ∈ (pSumHom p x).range := by
  classical
  let := Fintype.ofFinite ι
  let n i := (e i).val + (f i).val
  let r : ι → Fin p := fun i => ⟨n i % p, Nat.mod_lt _ (NeZero.pos p)⟩
  let h := ∏ i, x i ^ (n i / p)
  have hh : pMonomial x e * pMonomial x f = h ^ p * pMonomial x r := by
    rw [pMonomial_eq, pMonomial_eq, pMonomial_eq]
    dsimp [h]
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [← pow_add, ← pow_mul, ← pow_add, mul_comm (_ / p)]
    exact congrArg (fun a => x i ^ a) (Nat.div_add_mod (n i) p).symm
  refine ⟨Pi.single r (a * b * h), ?_⟩
  rw [pSumHom_apply, pSum_single, mul_pow, mul_pow, mul_assoc, ← hh, mul_mul_mul_comm]

variable [Finite ι]

/-- The subring generated by the coordinates and all `p`-th powers. -/
def pSpan (p : ℕ) [NeZero p] [IsFrobeniusExponent R p] (x : ι → R) : Subring R where
  __ := (pSumHom p x).range
  one_mem' := by
    classical
    exact ⟨Pi.single 0 (1 : R), by rw [pSumHom_apply, pSum_single, pMonomial_zero, one_pow, one_mul]⟩
  mul_mem' := by
    classical
    have := Fintype.ofFinite (ι → Fin p)
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    rw [pSumHom_apply, pSumHom_apply, pSum_eq, pSum_eq, Finset.sum_mul]
    change _ ∈ (pSumHom p x).range
    apply sum_mem
    intro e _
    rw [Finset.mul_sum]
    exact sum_mem fun f _ => mul_term_mem p x e f _ _

variable {p : ℕ} [NeZero p] [IsFrobeniusExponent R p] {x : ι → R}

theorem mem_pSpan {a : R} : a ∈ pSpan p x ↔ ∃ c, pSum p x c = a :=
  Iff.rfl

theorem pSum_mem_pSpan (p : ℕ) [NeZero p] [IsFrobeniusExponent R p] (x : ι → R)
    (c : (ι → Fin p) → R) : pSum p x c ∈ pSpan p x :=
  mem_pSpan.mpr ⟨_, rfl⟩

theorem pMonomial_mem_pSpan (x : ι → R) (e : ι → Fin p) : pMonomial x e ∈ pSpan p x := by
  classical
  exact mem_pSpan.mpr ⟨Pi.single e 1, by rw [pSum_single, one_pow, one_mul]⟩

theorem pow_mem_pSpan (p : ℕ) [NeZero p] [IsFrobeniusExponent R p] (x : ι → R) (a : R) :
    a ^ p ∈ pSpan p x := by
  classical
  exact mem_pSpan.mpr ⟨Pi.single 0 a, by rw [pSum_single, pMonomial_zero, mul_one]⟩

theorem mem_pSpan_self (p : ℕ) [NeZero p] [IsFrobeniusExponent R p] (x : ι → R) (i : ι) :
    x i ∈ pSpan p x := by
  classical
  rcases (NeZero.one_le : 1 ≤ p).eq_or_lt with h | h
  · subst p; simpa only [pow_one] using pow_mem_pSpan 1 x (x i)
  · have := Fact.mk h
    simpa only [pMonomial_single_one] using pMonomial_mem_pSpan x (Pi.single i (1 : Fin p))

theorem pSpan_le {S : Subring R} :
    pSpan p x ≤ S ↔ (∀ a : R, a ^ p ∈ S) ∧ (∀ i, x i ∈ S) := by
  classical
  let := Fintype.ofFinite ι
  refine ⟨fun h => ⟨fun a => h (pow_mem_pSpan p x a), fun i => h (mem_pSpan_self p x i)⟩, ?_⟩
  rintro ⟨h, h'⟩ _ (he : _ ∈ pSpan p x)
  obtain ⟨c, rfl⟩ := mem_pSpan.mp he
  rw [pSum_eq]
  refine sum_mem fun e _ => mul_mem (h _) ?_
  rw [pMonomial_eq]
  exact prod_mem fun i _ => pow_mem (h' i) _

theorem pSpan_le_pSpan {κ : Type*} [Finite κ] {y : κ → R} :
    pSpan p x ≤ pSpan p y ↔ ∀ i, x i ∈ pSpan p y := by
  rw [pSpan_le, and_iff_right (pow_mem_pSpan _ _)]

theorem pSpan_eq_top : pSpan p x = ⊤ ↔ IsPSpanning p x :=
  ⟨fun h r => mem_pSpan.mp (h.symm ▸ (show r ∈ (⊤ : Subring R) from trivial)),
   fun h => top_unique fun r _ => mem_pSpan.mpr (h r)⟩

end

end OAI.RingTheory.Frobenius
end
-- <<< OAI.RingTheory.Frobenius.Span


-- >>> OAI.AlgebraicGeometry.Resolution.Simultaneous.CartierFrame.Denominators
section
/-!
# Denominators for Cartier coefficients

A common denominator clears all Cartier coefficients of every element of the
coordinate ring. Its square also clears the coefficients of any element whose
denominator divides that square. This bound is stable under iteration.

Over a perfect field of positive characteristic a denominator exists for any
p-basis of the fraction field of a finite type domain. It suffices to test
p-monomials in a finite set of algebra generators.
-/

open OAI.RingTheory.Frobenius

section

namespace OAI.AlgebraicGeometry.Resolution.Simultaneous.CartierFrame

section

variable {k K : Type*} [Field k] [Field K] [Algebra k K]
variable {ι : Type*} [Finite ι] {p : ℕ} {x : ι → K}

/-- Multiplication by `d` places all Cartier coefficients of elements of `A` in `A`. -/
def IsDenominator (A : Subalgebra k K) (hx : IsPBasis p x) (d : K) : Prop :=
  ∀ ⦃f⦄, f ∈ A → ∀ i, d * hx.coeff f i ∈ A

variable {A : Subalgebra k K} {hx : IsPBasis p x} {d : K}

theorem IsDenominator.mul (hc : IsDenominator A hx d) {e : K} (he : e ∈ A) : IsDenominator A hx (d * e) := by
  intro f hf i
  rw [mul_comm d e, mul_assoc]
  exact mul_mem he (hc hf i)

/-- A denominator sends every element whose p-th power lies in the ring back into it. -/
theorem IsDenominator.mul_mem_of_pow_mem [NeZero p] (hc : IsDenominator A hx d) {f : K} (hf : f ^ p ∈ A) :
    d * f ∈ A := by
  classical
  simpa only [hx.coeff_pow, Pi.single_eq_same] using hc hf 0

/-- Cartier stability with twice the denominator exponent. -/
theorem IsDenominator.sq_mul_coeff_mem [Fact (1 < p)] (hc : IsDenominator A hx d) (hd : d ∈ A)
    {f : K} (hf : d ^ 2 * f ∈ A) (i) : d ^ 2 * hx.coeff f i ∈ A := by
  have hp : 2 ≤ p := Fact.out (p := 1 < p)
  have hf' : d ^ p * f ∈ A := by
    simpa only [← mul_assoc, ← pow_add, Nat.sub_add_cancel hp] using mul_mem (pow_mem hd (p - 2)) hf
  simpa only [hx.coeff_pow_mul, Pi.smul_apply, smul_eq_mul, ← mul_assoc, pow_two] using hc hf' i

/-- Denominator criterion in terms of expansions in `A`. -/
theorem isDenominator_iff_exists_pSum {y : ι → A} (hy : IsPBasis p (fun i => (y i : K))) (a : A) :
    IsDenominator A hy a ↔ ∀ f : A, ∃ c, pSum p y c = a ^ p * f := by
  constructor
  · intro h f
    let c (e : ι → Fin p) : A := ⟨a * hy.coeff f e, h f.prop e⟩
    refine ⟨c, Subtype.ext ?_⟩
    change A.val (pSum p y c) = (a : K) ^ p * (f : K)
    rw [map_pSum]
    change pSum p (fun i => (y i : K)) ((a : K) • hy.coeff f) = _
    rw [pSum_smul, hy.pSum_coeff]
  · intro h f hf e
    obtain ⟨c, hc⟩ := h ⟨f, hf⟩
    have h' := congrArg A.val hc
    rw [map_pSum] at h'
    change pSum p (fun i => (y i : K)) (fun e => (c e : K)) = (a : K) ^ p * f at h'
    have h'' := congrArg hy.coeff h'
    rw [hy.coeff_pSum, hy.coeff_pow_mul] at h''
    have h''' : (c e : K) = (a : K) * hy.coeff f e := congrFun h'' e
    rw [← h''']
    exact (c e).prop

theorem isDenominator_one_iff {y : ι → A} (hy : IsPBasis p (fun i => (y i : K))) :
    IsDenominator A hy 1 ↔ IsPBasis p y := by
  have h : IsPIndependent p y :=
    IsPIndependent.of_map A.val hy.independent Subtype.val_injective
  rw [isPBasis_iff, and_iff_right h]
  change IsDenominator A hy 1 ↔ ∀ f : A, ∃ c, pSum p y c = f
  simpa only [Subalgebra.coe_one, one_pow, one_mul] using isDenominator_iff_exists_pSum hy 1

end

/-! ## Existence on a finite type domain -/

variable {ι κ : Type*} [Finite ι] [Finite κ]

/-- Algebra generators over a perfect ring are also a p-spanning tuple. -/
theorem isPSpanning_of_adjoin {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (p : ℕ) [NeZero p] [IsFrobeniusExponent S p] [PerfectRing R p] {y : ι → S}
    (h : Algebra.adjoin R (Set.range y) = ⊤) : IsPSpanning p y := by
  intro b
  change b ∈ pSpan p y
  have hb : b ∈ Algebra.adjoin R (Set.range y) := by rw [h]; trivial
  induction hb using Algebra.adjoin_induction with
  | mem _ hb => obtain ⟨i, rfl⟩ := hb; exact mem_pSpan_self p y i
  | algebraMap r =>
    obtain ⟨a, rfl⟩ := (PerfectRing.bijective_frobenius (p := p)).2 r
    rw [map_pow]
    exact pow_mem_pSpan _ _ _
  | add _ _ _ _ ha hb => exact add_mem ha hb
  | mul _ _ _ _ ha hb => exact mul_mem ha hb

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {A : Subalgebra k K}
variable {x : ι → K} {d : K}

/-- Enough to clear Cartier coefficients of the p-monomials in any p-spanning tuple.
Indeed, Cartier is additive and satisfies `C(a^p * f) = a * C(f)`. -/
theorem isDenominator_of_isPSpanning {p : ℕ} [IsFrobeniusExponent K p] {hx : IsPBasis p x}
    {y : κ → A} (hy : IsPSpanning p y)
    (h : ∀ e i, d * hx.coeff (pMonomial (p := p) y e : A) i ∈ A) : IsDenominator A hx d := by
  intro f hf i
  obtain ⟨a, ha⟩ := hy ⟨f, hf⟩
  have he : A.val (pSum p y a) = f := congrArg A.val ha
  let := Fintype.ofFinite (κ → Fin p)
  rw [← he, pSum_eq, map_sum, hx.coeff_sum, Finset.sum_apply, Finset.mul_sum]
  refine sum_mem fun e _ => ?_
  rw [map_mul, map_pow, hx.coeff_pow_mul, Pi.smul_apply, smul_eq_mul, mul_left_comm]
  exact mul_mem (a e).prop (h e i)

variable (A) [IsFractionRing A K]

theorem exists_common_denominator {s : Set K} (hs : s.Finite) :
    ∃ a ∈ A, a ≠ 0 ∧ ∀ f ∈ s, a * f ∈ A := by
  obtain ⟨⟨a, hne⟩, ha⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors A)
    hs.toFinset
  refine ⟨a, a.prop, fun h => nonZeroDivisors.ne_zero hne (Subtype.ext h), fun f hf => ?_⟩
  obtain ⟨b, hb⟩ := ha f (hs.mem_toFinset.mpr hf)
  exact (show (b : K) = (a : K) * f from hb) ▸ b.prop

variable [Algebra.FiniteType k A] [PerfectField k] [Fact (ringChar k).Prime]

/-- A clearing denominator exists by finiteness of Frobenius. -/
theorem exists_denominator (hx : IsPBasis (ringChar k) x) : ∃ d ∈ A, d ≠ 0 ∧ IsDenominator A hx d := by
  have := charP_of_injective_algebraMap (algebraMap k K).injective (ringChar k)
  have := charP_of_injective_algebraMap (algebraMap k A).injective (ringChar k)
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := k) (A := A)
  let y (i : s) : A := i
  have hy : IsPSpanning (ringChar k) y := by
    apply isPSpanning_of_adjoin (R := k)
    simpa [y] using hs
  let f (j : (s → Fin (ringChar k)) × (ι → Fin (ringChar k))) : K :=
    hx.coeff (pMonomial y j.1 : A) j.2
  obtain ⟨d, hd, hne, hm⟩ := exists_common_denominator A (Set.finite_range f)
  exact ⟨d, hd, hne, isDenominator_of_isPSpanning hy (fun e i => hm _ (Set.mem_range_self (e, i)))⟩

end OAI.AlgebraicGeometry.Resolution.Simultaneous.CartierFrame
end
-- <<< OAI.AlgebraicGeometry.Resolution.Simultaneous.CartierFrame.Denominators

