import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Topology.MetricSpace.Contracting
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book004
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book005
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book006
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book007
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book010
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book012
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book013
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book019
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book020
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book021
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book022
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book023
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book024

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI, openai/math (https://github.com/openai/math).
-- Modules combined and updated for version 4.36.0 and Mathlib.


-- >>> OAI.AlgebraicGeometry.Resolution.Arcs.AdditiveRelations
section
/-!
# Polynomial approximation from additive relations

A bounded series satisfying an approximate additive relation admits a
polynomial approximation after extending an integral additive substitution,
provided its rescalings have sparse reduction. The error is at most one.
This is `exists_polynomial_approximation_in_extension`.

First consider a normalized relation with polynomial coefficients of norm one.
If every polynomial approximation has error greater than one, a truncation at
degree `N` leaves a nonzero tail. After rescaling, only the highest Frobenius
power `q` contributes to the reduced relation. The resulting reduced tail
`v` satisfies `F v^q = H` with `deg H ≤ deg F + N q`. Its translation
difference is polynomial, so `v` must be polynomial. The degree bound then
contradicts the vanishing of its first `N+1` coefficients.

For a general relation, normalize at the infimum of the approximation errors.
The normalized relation gives an approximation at this scale, with a strict
improvement if the infimum exceeds one. Projection back through the substitution
gives the desired bound.
-/

section

noncomputable section

namespace OAI.AlgebraicGeometry.Resolution.Arcs

open OAI.RingTheory OAI.RingTheory.Frobenius
open Filter OAI.Analysis.Nonarchimedean BoundedSeries
open scoped Topology

universe u

variable {K : Type u} [NormedField K] [IsUltrametricDist K]

/-! ## Truncation and the degree of the reduced tail -/

section Truncation

/-- The coefficients of the bounded series vanish beyond degree `n`. -/
private def DegreeBound (f : BoundedSeries K) (n : ℕ) : Prop :=
  ∀ i, n < i → coeff i f = 0

variable {f g : BoundedSeries K} {n m : ℕ}

private theorem DegreeBound.isPolynomial (hf : DegreeBound f n) : IsPolynomial f :=
  isPolynomial_iff_coeff.mpr ⟨n + 1, hf⟩

private theorem DegreeBound.mono (hf : DegreeBound f n) (h : n ≤ m) : DegreeBound f m :=
  fun i hi => hf i (h.trans_lt hi)

private theorem DegreeBound.sub (hf : DegreeBound f n) (hg : DegreeBound g n) : DegreeBound (f - g) n :=
  fun i hi => by rw [map_sub, hf i hi, hg i hi, sub_self]

private theorem DegreeBound.mul (hf : DegreeBound f n) (hg : DegreeBound g m) :
    DegreeBound (f * g) (n + m) := by
  change PowerSeries.HasDegreeLE (toPowerSeries (f * g)) _
  rw [map_mul]
  exact PowerSeries.HasDegreeLE.mul hf hg

private theorem DegreeBound.pow (hf : DegreeBound f n) (k : ℕ) : DegreeBound (f ^ k) (n * k) := by
  change PowerSeries.HasDegreeLE (toPowerSeries (f ^ k)) _
  rw [map_pow]
  exact PowerSeries.HasDegreeLE.pow hf k

private def head (f : BoundedSeries K) (n : ℕ) : BoundedSeries K :=
  ofPolynomial (PowerSeries.trunc (n + 1) (toPowerSeries f))

private theorem coeff_head (i : ℕ) : coeff i (head f n) = if i ≤ n then coeff i f else 0 := by
  simp only [head, coeff_ofPolynomial, PowerSeries.coeff_trunc, Nat.lt_succ_iff]
  rfl

private theorem deg_head (f : BoundedSeries K) (n : ℕ) : DegreeBound (head f n) n :=
  fun i hi => by rw [coeff_head, ite_eq_right hi.not_ge]

private theorem unit_trans (h : ‖f‖ = 1) (h' : ‖f - g‖ < 1) : ‖g‖ = 1 :=
  (Ultrametric.norm_eq (by rwa [norm_sub_rev, h])).trans h

private theorem trim {f : BoundedSeries K} (hf : IsPolynomial f) (hf1 : ‖f‖ = 1) :
    ∃ d F, DegreeBound F d ∧ ‖coeff d F‖ = 1 ∧ ‖F‖ = 1 ∧ ‖f - F‖ < 1 := by
  -- Take the last coefficient of norm 1.
  let s := {i | 1 ≤ ‖coeff i f‖}
  have hb : BddAbove s := by
    obtain ⟨n, hn⟩ := isPolynomial_iff_coeff.mp hf
    refine ⟨n, fun i hi => le_of_not_gt fun h => ?_⟩
    change 1 ≤ ‖coeff i f‖ at hi
    rw [hn i h.le, norm_zero] at hi
    exact not_le.mpr zero_lt_one hi
  have hne : s.Nonempty := by
    obtain ⟨i, hi⟩ := not_forall.mp (mt hf.isTate.norm_lt_iff.mpr (not_lt.mpr hf1.ge))
    exact ⟨i, not_lt.mp hi⟩
  let d := sSup s
  have he : ‖coeff d (head f d)‖ = 1 := by
    rw [coeff_head, ite_eq_left le_rfl]
    exact le_antisymm ((norm_coeff_le f d).trans hf1.le) (Nat.sSup_mem hne hb)
  have hs : ‖f - head f d‖ < 1 := by
    refine (hf.sub (deg_head _ _).isPolynomial).isTate.norm_lt_iff.mpr fun i => ?_
    rw [map_sub, coeff_head]; split
    · simp
    · rename_i hi
      rw [sub_zero]; exact lt_of_not_ge fun h => hi (le_csSup hb h)
  exact ⟨d, _, deg_head _ d, he, unit_trans hf1 hs, hs⟩

private theorem eventually_degreeBound {f : BoundedSeries K} (hf : IsPolynomial f) :
    ∀ᶠ n in atTop, DegreeBound f n := by
  obtain ⟨n, hn⟩ := isPolynomial_iff_coeff.mp hf
  exact (eventually_ge_atTop n).mono fun _ h i hi => hn i (h.trans hi.le)

/-- Evaluation of a linearized polynomial. -/
def additiveCombination (p : ℕ) {R : Type*} [CommRing R] (s : Finset ℕ) (P : ℕ → R) (z : R) : R :=
  ∑ i ∈ s, P i * z ^ p ^ i

/-- An additive relation with polynomial coefficients of norm one and polynomial
right-hand side. The error has norm at most one, strictly less if `strict` holds. -/
def NormalizedAdditiveRelation (p : ℕ) (strict : Prop) (z : BoundedSeries K) : Prop :=
  ∃ s P, s.Nonempty ∧ (∀ i ∈ s, IsPolynomial (P i) ∧ ‖P i‖ = 1) ∧
    ∃ H, IsPolynomial H ∧ ‖additiveCombination p s P z - H‖ ≤ 1 ∧
      (strict → ‖additiveCombination p s P z - H‖ < 1)

variable {p : ℕ} {strict : Prop} {z : BoundedSeries K}

theorem additiveCombination_map (p : ℕ) {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (s : Finset ℕ) (P : ℕ → R) (z : R) :
    additiveCombination p s (φ ∘ P) (φ z) = φ (additiveCombination p s P z) := by
  simp [additiveCombination]

theorem additiveCombination_mem {R : Type*} [CommRing R] {s : Finset ℕ} {P : ℕ → R} {T : Subring R}
    (p : ℕ) (h : ∀ i ∈ s, P i ∈ T) {z : R} (hz : z ∈ T) : additiveCombination p s P z ∈ T :=
  sum_mem fun i hi => mul_mem (h i hi) (pow_mem hz _)

theorem additiveCombination_sub (p : ℕ) [Fact p.Prime] {R : Type*} [CommRing R] [CharP R p]
    (s : Finset ℕ) (P : ℕ → R) (z a : R) :
    additiveCombination p s P (z - a) = additiveCombination p s P z - additiveCombination p s P a := by
  simp only [additiveCombination, sub_pow_char_pow, mul_sub, Finset.sum_sub_distrib]

variable [Fact p.Prime] [CharP K p]

theorem NormalizedAdditiveRelation.sub (hz : NormalizedAdditiveRelation p strict z)
    {a : BoundedSeries K} (ha : IsPolynomial a) :
    NormalizedAdditiveRelation p strict (z - a) := by
  obtain ⟨s, P, hs, hP, H, hH, h⟩ := hz
  have hp := additiveCombination_mem (T := polynomialSubring) p (fun i hi => (hP i hi).1) ha
  refine ⟨s, P, hs, hP, _, hH.sub hp, ?_⟩
  rwa [additiveCombination_sub, sub_sub_sub_cancel_right]

private theorem near_min {α : Type*} [Nonempty α] (v : α → ℝ) (h : ∀ a, 1 ≤ v a)
    {δ : ℝ} (hδ : δ < 1) : ∃ a, ∀ b, δ * v a < v b := by
  rcases le_or_gt δ 0 with hd | hd
  · let a := Classical.ofNonempty (α := α)
    exact ⟨a, fun b => lt_of_le_of_lt
      (mul_nonpos_of_nonpos_of_nonneg hd (zero_le_one.trans (h a))) (zero_lt_one.trans_le (h b))⟩
  obtain ⟨a, ha⟩ := exists_lt_of_ciInf_lt
    (show iInf v < iInf v / δ from
      (lt_div_iff₀ hd).mpr (mul_lt_of_lt_one_right (zero_lt_one.trans_le (le_ciInf h)) hδ))
  refine ⟨a, fun b => ((lt_div_iff₀' hd).mp ha).trans_le (ciInf_le ?_ b)⟩
  exact ⟨1, by rintro _ ⟨x, rfl⟩; exact h x⟩

/-- If no polynomial approximates up to error 1, after subtracting a
polynomial the series has zero coefficients up to `N`, yet `F u^q` agrees
to leading order with a polynomial of degree at most `deg F + N q`. -/
private theorem tail_degree_bound (hz : NormalizedAdditiveRelation p strict z)
    (hno : ∀ a : BoundedSeries K, IsPolynomial a → 1 < ‖z - a‖) :
    ∃ (a : BoundedSeries K), IsPolynomial a ∧
      ∃ N, (∀ i ≤ N, coeff i (z - a) = 0) ∧
        ∃ j d F, DegreeBound F d ∧ ‖F‖ = 1 ∧ ‖coeff d F‖ = 1 ∧
          ∃ G, DegreeBound G (d + N * p ^ j) ∧
            ‖F * (z - a) ^ p ^ j - G‖ < ‖z - a‖ ^ p ^ j := by
  obtain ⟨s, P, hs, hP, H, hH, herr, _⟩ := hz
  let j := s.max' hs
  have hj : j ∈ s := Finset.max'_mem s hs
  let q := p ^ j
  have hp := (Fact.out : p.Prime)
  have hq : 0 < q := pow_pos hp.pos _
  let t := s.erase j
  have ht : t ⊆ s := Finset.erase_subset _ _
  have hlt (i : ℕ) (hi : i ∈ t) : p ^ i < q :=
    pow_lt_pow_right₀ hp.one_lt (lt_of_le_of_ne (Finset.le_max' s i (ht hi))
      (Finset.mem_erase.mp hi).1)
  obtain ⟨d, F, hFd, hFc, hF, hδ⟩ := trim (hP j hj).1 (hP j hj).2
  -- Translations near enough to minimal norm to make trimming harmless.
  obtain ⟨a, ha⟩ := near_min (fun a : (polynomialSubring : Subring (BoundedSeries K)) => ‖z - a‖ ^ q)
    (fun a => one_le_pow₀ (hno _ a.property).le) hδ
  let w := z - a
  let G := H - additiveCombination p s P (a : BoundedSeries K)
  have he : ‖additiveCombination p s P w - G‖ ≤ 1 := by
    unfold w G
    rwa [additiveCombination_sub, sub_sub_sub_cancel_right]
  have hg : IsPolynomial G := hH.sub (additiveCombination_mem
      (T := polynomialSubring) p (fun i hi => (hP i hi).1) a.property)
  obtain ⟨N, hN, hg⟩ := (((eventually_all_finset t).mpr
    (fun i hi => eventually_degreeBound (hP i (ht hi)).1)).and (eventually_degreeBound hg)).exists
  let T := head w N
  have hT : DegreeBound T N := deg_head _ _
  have hpoly : IsPolynomial ((a : BoundedSeries K) + T) :=
    polynomialSubring.add_mem a.property hT.isPolynomial
  refine ⟨_, hpoly, N, ?_, j, d, F, hFd, hF, hFc, G - additiveCombination p t P T - F * T ^ q, ?_, ?_⟩
  · intro i hi
    rw [← sub_sub, map_sub, coeff_head, ite_eq_left hi]
    exact sub_self _
  · have hdeg : DegreeBound (additiveCombination p t P T) (d + N * q) := by
      intro k hk
      rw [additiveCombination, map_sum]
      apply Finset.sum_eq_zero
      intro i hi
      have hn : N + N * p ^ i ≤ N * q := by
        rw [add_comm, ← Nat.mul_succ]
        exact Nat.mul_le_mul_left _ (hlt i hi)
      exact (hN i hi).mul (hT.pow _) k ((hn.trans (Nat.le_add_left ..)).trans_lt hk)
    have hng : N ≤ d + N * q :=
      (Nat.le_mul_of_pos_right _ hq).trans (Nat.le_add_left ..)
    exact ((hg.mono hng).sub hdeg).sub (hFd.mul (hT.pow q))
  · -- The highest Frobenius term dominates.
    rw [← sub_sub]
    let u := w - T
    have hu : 1 < ‖u‖ := by simpa only [← sub_sub] using hno _ hpoly
    have he2 : ‖(P j - F) * w ^ q‖ < ‖u‖ ^ q := by
      rw [norm_mul, norm_pow]
      simpa only [← sub_sub] using ha ⟨_, hpoly⟩
    have he3 : ‖additiveCombination p t P u‖ < ‖u‖ ^ q := by
      have hpos := pow_pos (zero_lt_one.trans hu) q
      apply Ultrametric.sum_lt hpos
      intro i hi
      rw [norm_mul, norm_pow, (hP i (ht hi)).2, one_mul]
      exact pow_lt_pow_right₀ hu (hlt i hi)
    have e : additiveCombination p t P w + P j * w ^ q = additiveCombination p s P w :=
      Finset.sum_erase_add _ _ hj
    have e' : F * u ^ q - (G - additiveCombination p t P T - F * T ^ q) =
        additiveCombination p s P w - G - (P j - F) * w ^ q - additiveCombination p t P u := by
      unfold u
      rw [additiveCombination_sub p t P w T, ← e,
        show (w - T) ^ q = w ^ q - T ^ q from sub_pow_char_pow ..,
        mul_sub, sub_mul]
      abel
    change ‖F * u ^ q - _‖ < ‖u‖ ^ q
    rw [e']
    have : 1 < ‖u‖ ^ q := one_lt_pow₀ hu hq.ne'
    exact Ultrametric.sub_lt (Ultrametric.sub_lt (he.trans_lt this) he2) he3

/-! ## Sparse reduction and polynomial approximation -/

/-- The translation difference `w(X + Y) - w(X)` is polynomial in `X`. -/
def PolynomialTranslationDifference {R : Type*} [CommRing R] (w : PowerSeries R) : Prop :=
  PowerSeries.IsPolynomial (PowerSeries.translate w - PowerSeries.map PowerSeries.C w)

theorem PolynomialTranslationDifference.add_polynomial {R : Type*} [CommRing R] {w v : PowerSeries R}
    (h : PolynomialTranslationDifference w) (hv : PowerSeries.IsPolynomial v) :
    PolynomialTranslationDifference (w + v) := by
  unfold PolynomialTranslationDifference
  rw [map_add, map_add, add_sub_add_comm]
  exact h.add (hv.translate.sub (hv.map _))

/-- Sparseness at the large scales (and at scale 1 in strict mode). -/
structure SparseReduction (strict : Prop) (z : BoundedSeries K) : Prop where
  rescale_of_one_lt_norm (a) : IsPolynomial a → 1 < ‖z - a‖ →
    ∃ c : K, ‖C c * (z - a)‖ = 1 ∧ PolynomialTranslationDifference (reduceCoeff (C c * (z - a)))
  of_norm_le_one (hs : strict) (a) :
    IsPolynomial a → ‖z - a‖ ≤ 1 → PolynomialTranslationDifference (reduceCoeff (z - a))

section

private theorem sparse_degree (p : ℕ) [Fact p.Prime] {R : Type u} [Field R] [CharP R p]
    {d N j : ℕ} {F v : PowerSeries R} (hF : PowerSeries.IsPolynomial F)
    (hd : PowerSeries.coeff d F ≠ 0) (hv : PolynomialTranslationDifference v)
    (hN : ∀ i ≤ N, PowerSeries.coeff i v = 0)
    (hg : PowerSeries.HasDegreeLE (F * v ^ p ^ j) (d + N * p ^ j)) :
    F * v ^ p ^ j = 0 := by
  have hf : F ≠ 0 := fun h => hd (by rw [h, map_zero])
  have hq : 0 < p ^ j := pow_pos (Fact.out : p.Prime).pos _
  obtain ⟨v, rfl⟩ := Decimation.isPolynomial_of_mul_pow (p := p) hv hF hf hg.isPolynomial
  obtain ⟨f, rfl⟩ := hF
  have hf0 : f ≠ 0 := fun h => hf (by rw [h, Polynomial.coe_zero])
  by_cases h : v = 0
  · rw [h, Polynomial.coe_zero, zero_pow hq.ne', mul_zero]
  rw [← Polynomial.coe_pow, ← Polynomial.coe_mul, PowerSeries.hasDegreeLE_coe,
    Polynomial.natDegree_mul hf0 (pow_ne_zero _ h), Polynomial.natDegree_pow,
    Nat.mul_comm _ v.natDegree] at hg
  rw [Polynomial.coeff_coe] at hd
  have hgt : N < v.natDegree := lt_of_not_ge fun hle =>
    Polynomial.leadingCoeff_ne_zero.mpr h (by simpa using hN _ hle)
  exact (not_lt.mpr hg (add_lt_add_of_le_of_lt (Polynomial.le_natDegree_of_ne_zero hd)
    (mul_lt_mul_of_pos_right hgt hq))).elim

/-- At all scales >1, sparseness converts the degree estimate from `tail_degree_bound`
into polynomial approximation to error 1. -/
theorem NormalizedAdditiveRelation.exists_approximation (hz : NormalizedAdditiveRelation p strict z)
    (h : SparseReduction strict z) :
    ∃ a, IsPolynomial a ∧ ‖z - a‖ ≤ 1 := by
  by_contra! hn
  obtain ⟨a, ha, N, hN, j, d, F, hF, hF1, hd, G, hG, herr⟩ := tail_degree_bound hz hn
  obtain ⟨c, hv, hs⟩ := h.rescale_of_one_lt_norm a ha (hn a ha)
  let v := C c * (z - a)
  let q := p ^ j
  let H := C (c ^ q) * G
  have he : ‖F * v ^ q - H‖ < 1 := by
    unfold v H
    rw [mul_pow, mul_left_comm, map_pow, ← mul_sub, norm_mul, norm_pow]
    rw [norm_mul] at hv
    have hp : 0 < ‖C c‖ := pos_of_mul_pos_left (hv.symm ▸ zero_lt_one) (norm_nonneg _)
    calc
      _ < ‖C c‖ ^ q * ‖z - a‖ ^ q :=
        mul_lt_mul_of_pos_left herr (pow_pos hp _)
      _ = 1 := by rw [← mul_pow, hv, one_pow]
  have hvq : ‖v ^ q‖ = 1 := by rw [norm_pow, hv, one_pow]
  have hfv : ‖F * v ^ q‖ = 1 := by rw [norm_mul, hF1, hvq, one_mul]
  have hH : ‖H‖ = 1 := unit_trans hfv he
  have hr : reduceCoeff F * reduceCoeff v ^ q = reduceCoeff H := by
    rw [← reduceCoeff_pow hv.le, ← reduceCoeff_mul hF1.le hvq.le]
    exact reduceCoeff_eq_of_norm_sub_lt he
  have hh : IsPolynomial H := (isPolynomial_C _).mul hG.isPolynomial
  apply hh.isTate.reduceCoeff_ne_zero.mpr hH
  rw [← hr]
  apply sparse_degree p (d := d) (N := N) hF.isPolynomial.reduceCoeff _ hs
  · intro i hi
    rw [coeff_reduceCoeff hv.le, coeff_C_mul, hN i hi, mul_zero, Reduction.residue_zero]
  · rw [hr]
    intro i hi
    rw [coeff_reduceCoeff hH.le, coeff_C_mul, hG i hi, mul_zero, Reduction.residue_zero]
  · rw [coeff_reduceCoeff hF1.le]
    exact Reduction.residue_ne_zero.mpr hd

end

/-- Gain a relation after applying a substitution. Here we only need the
right-hand side to become polynomial under the substitution. -/
theorem normalizedAdditiveRelation_twistedMap (A : AdditiveSubstitution.Integral p K)
    {s : Finset ℕ} {P : ℕ → BoundedSeries K}
    (hs : s.Nonempty) (hP : ∀ i ∈ s, IsPolynomial (P i) ∧ ‖P i‖ = 1)
    {H : BoundedSeries K} (hH : H ∈ A.polynomialSubring)
    (h : ‖additiveCombination p s P z - H‖ ≤ 1) (hs' : strict → ‖additiveCombination p s P z - H‖ < 1) :
    NormalizedAdditiveRelation p strict (A.twistedMap z) := by
  refine ⟨s, A.twistedMap ∘ P, hs, fun i hi => ?_, A.twistedMap H, hH, ?_⟩
  · obtain ⟨ha, hb⟩ := hP i hi
    exact ⟨A.mem_polynomialSubring ha, by simp [hb]⟩
  · rw [additiveCombination_map, ← map_sub, A.norm_twistedMap]
    exact ⟨pow_le_one₀ (norm_nonneg _) h, fun hstrict =>
      pow_lt_one₀ (norm_nonneg _) (hs' hstrict) A.q_ne_zero⟩

theorem NormalizedAdditiveRelation.twistedMap (hz : NormalizedAdditiveRelation p strict z)
    (A : AdditiveSubstitution.Integral p K) :
    NormalizedAdditiveRelation p strict (A.twistedMap z) := by
  obtain ⟨s, P, hs, hP, H, hH, h, hs'⟩ := hz
  exact normalizedAdditiveRelation_twistedMap A hs hP (A.mem_polynomialSubring hH) h hs'

theorem reduceCoeff_sum_mul_pow {s : Finset ℕ} {P : ℕ → BoundedSeries K} (e : ℕ → ℕ)
    (hP : ∀ i ∈ s, IsPolynomial (P i) ∧ ‖P i‖ = 1) (hz : ‖z‖ ≤ 1) :
    reduceCoeff (∑ i ∈ s, P i * z ^ e i) = ∑ i ∈ s, reduceCoeff (P i) * reduceCoeff z ^ e i := by
  have ht i : ‖z ^ e i‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hz
  rw [reduceCoeff_sum]
  · exact Finset.sum_congr rfl fun i hi => by
      rw [reduceCoeff_mul (hP i hi).2.le (ht i), reduceCoeff_pow hz]
  · intro i hi
    rw [norm_mul, (hP i hi).2, one_mul]
    exact ht i

omit [CharP K p] in
/-- For a strict relation, vanishing of the reduction implies the norm is
strictly less than one. After factoring out the lowest Frobenius power,
the remaining factor has nonzero reduction. -/
theorem NormalizedAdditiveRelation.norm_lt_one_of_reduceCoeff_eq_zero
    (hz : NormalizedAdditiveRelation p strict z) (hstrict : strict) (hle : ‖z‖ ≤ 1)
    (hr : reduceCoeff z = 0) : ‖z‖ < 1 := by
  refine lt_of_le_of_ne hle fun he => ?_
  obtain ⟨s, P, hs, hP, H, hH, _, h⟩ := hz
  specialize h hstrict
  let j := s.min' hs
  have hj := Finset.min'_mem s hs
  let q := p ^ j
  let F := ∑ i ∈ s, P i * z ^ (p ^ i - q)
  have hp := (Fact.out : p.Prime)
  have hL : ‖additiveCombination p s P z‖ = 1 := by
    have : additiveCombination p s P z = F * z ^ q := by
      unfold F additiveCombination
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hqi : q ≤ p ^ i := Nat.pow_le_pow_right hp.pos (Finset.min'_le s i hi)
      rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hqi]
    rw [this, norm_mul, norm_pow, he, one_pow, mul_one]
    apply norm_eq_of_reduceCoeff_ne_zero
    unfold F
    rw [reduceCoeff_sum_mul_pow (fun i => p ^ i - q) hP hle, hr, Finset.sum_eq_single_of_mem j hj]
    · rw [show p ^ j - q = 0 from Nat.sub_self q, pow_zero, mul_one]
      exact (hP j hj).1.isTate.reduceCoeff_ne_zero.mpr (hP j hj).2
    · intro i hi hne
      have hlt : q < p ^ i := pow_lt_pow_right₀ hp.one_lt
        (lt_of_le_of_ne (Finset.min'_le s i hi) (Ne.symm hne))
      rw [zero_pow (Nat.sub_pos_of_lt hlt).ne', mul_zero]
  have : ‖H‖ = 1 := unit_trans hL h
  apply hH.isTate.reduceCoeff_ne_zero.mpr this
  rw [← reduceCoeff_eq_of_norm_sub_lt h, additiveCombination, reduceCoeff_sum_mul_pow (p ^ ·) hP hle, hr]
  exact Finset.sum_eq_zero fun i _ => by rw [zero_pow (pow_ne_zero _ hp.ne_zero), mul_zero]

variable {ι : Type} [Finite ι] {x : ι → ResidueRing K}

/-- In strict mode, after a substitution the reduction is polynomial. -/
theorem NormalizedAdditiveRelation.exists_polynomial_reduction
    (hz : NormalizedAdditiveRelation p strict z) (hx : IsPBasis p x) (hstrict : strict)
    (hle : ‖z‖ ≤ 1) (hsparse : PolynomialTranslationDifference (reduceCoeff z)) :
    ∃ A : AdditiveSubstitution.Integral p K, PowerSeries.IsPolynomial (reduceCoeff (A.twistedMap z)) := by
  obtain ⟨s, P, hs, hP, H, hH, _, h⟩ := hz
  have e : additiveCombination p s (reduceCoeff ∘ P) (reduceCoeff z) = reduceCoeff H :=
    (reduceCoeff_sum_mul_pow (p ^ ·) hP hle).symm.trans (reduceCoeff_eq_of_norm_sub_lt (h hstrict))
  have hpoly : PowerSeries.IsPolynomial (additiveCombination p s (reduceCoeff ∘ P) (reduceCoeff z)) :=
      e.symm ▸ hH.reduceCoeff
  obtain ⟨i, hi⟩ := hs
  have hne : reduceCoeff (P i) ≠ 0 := (hP i hi).1.isTate.reduceCoeff_ne_zero.mpr (hP i hi).2
  obtain ⟨B, hB⟩ :=
    Decimation.exists_substitution_of_additive_relation hx hsparse (fun j hj => (hP j hj).1.reduceCoeff)
    ⟨i, hi, hne⟩ hpoly
  obtain ⟨A, rfl⟩ := AdditiveSubstitution.Integral.exists_reduction B
  exact ⟨A, by rw [A.reduceCoeff_twistedMap]; exact hB⟩

/-- Given a relation and sparseness at all large scales, find a substitution
bringing the series within 1 of a polynomial (strictly, in strict mode). -/
theorem NormalizedAdditiveRelation.exists_polynomial_approximation (hx : IsPBasis p x)
    (hz : NormalizedAdditiveRelation p strict z) (h : SparseReduction strict z) :
    ∃ (A : AdditiveSubstitution.Integral p K) (b : BoundedSeries K), IsPolynomial b ∧
      ‖A.twistedMap z - b‖ ≤ 1 ∧ (strict → ‖A.twistedMap z - b‖ < 1) := by
  obtain ⟨a, ha, hle⟩ := hz.exists_approximation h
  by_cases hs : strict
  · have hu := hz.sub ha
    obtain ⟨A, hA⟩ := hu.exists_polynomial_reduction hx hs hle (h.of_norm_le_one hs _ ha hle)
    obtain ⟨b, hb, hr, hp⟩ := exists_reduceCoeff_isPolynomial hA
    have hle' := A.norm_twistedMap_le_one hle
    have hlt : ‖A.twistedMap z - (A.twistedMap a + b)‖ < 1 := by
      rw [← sub_sub, ← map_sub]
      exact ((hu.twistedMap A).sub hp).norm_lt_one_of_reduceCoeff_eq_zero hs (Ultrametric.sub hle' hb)
        (by rw [reduceCoeff_sub hle' hb, hr, sub_self])
    exact ⟨A, _, polynomialSubring.add_mem (A.mem_polynomialSubring ha) hp, hlt.le, fun _ => hlt⟩
  · exact ⟨AdditiveSubstitution.Integral.id p K, a, ha, by simpa, fun h' => False.elim (hs h')⟩

end Truncation

/-! ## Normalization at the infimum of the approximation errors -/

variable {z : BoundedSeries K} {a : K} {p : ℕ} [Fact p.Prime]

private theorem scale_relation [AllRadii K] (hz : ApproximateAdditiveRelation p z)
    (ha : 0 < ‖a‖) (hle : ‖a‖ ≤ 1) :
    ∃ s P, (∀ i ∈ s, IsPolynomial (P i) ∧ ‖P i‖ ≤ 1) ∧
      (∃ j ∈ s, ‖P j‖ = 1) ∧ ‖additiveCombination p s P (C a * z)‖ ≤ ‖a‖ := by
  obtain ⟨s, P, hP, ⟨j, hj, hj1⟩, h⟩ := hz
  let Q i := P i * (C a⁻¹) ^ p ^ i
  obtain ⟨k, hk, hm⟩ := Finset.exists_max_image s (fun i => ‖Q i‖) ⟨j, hj⟩
  have hk' : ‖a‖⁻¹ ≤ ‖Q k‖ := by
    refine le_trans ?_ (hm j hj)
    unfold Q
    rw [norm_mul, norm_pow, norm_C, norm_inv, hj1, one_mul]
    exact le_self_pow₀ ((one_le_inv₀ ha).mpr hle)
      (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  have hp := (inv_pos.mpr ha).trans_le hk'
  obtain ⟨b, hb⟩ : ∃ b : K, ‖b‖ = ‖Q k‖⁻¹ :=
    AllRadii.exists_norm_eq _ (inv_pos.mpr hp)
  refine ⟨s, fun i => C b * Q i, fun i hi => ⟨?_, ?_⟩, ⟨k, hk, ?_⟩, ?_⟩
  · exact (isPolynomial_C b).mul ((hP i hi).2.mul ((isPolynomial_C _).pow _))
  · rw [norm_mul, norm_C]
    rw [hb, inv_mul_le_iff₀ hp, mul_one]
    exact hm i hi
  · rw [norm_mul, norm_C]
    rw [hb, inv_mul_cancel₀ hp.ne']
  · unfold additiveCombination Q
    simp only [mul_assoc, ← mul_pow, ← mul_assoc (C _) (C _), ← map_mul,
      inv_mul_cancel₀ (norm_pos_iff.mp ha), map_one, one_mul, ← Finset.mul_sum]
    rw [norm_mul, norm_C]
    rw [hb]
    exact (mul_le_of_le_one_right (inv_nonneg.mpr hp.le) h).trans
      ((inv_le_comm₀ hp ha).mpr hk')

variable [CharP K p]

/-- Throw away terms with strictly smaller coefficients. Near the unit
scale those terms give values of norm strictly less than one; the same is
true near a substitution-polynomial after subtracting a substitution-polynomial. -/
theorem exists_normalization_radius [AllRadii K] (hz : ApproximateAdditiveRelation p z)
    (ha : 0 < ‖a‖) (hle : ‖a‖ ≤ 1) :
    ∃ r : ℝ, 1 < r ∧ ∀ (A : AdditiveSubstitution.Integral p K),
      ∀ d ∈ A.polynomialSubring, ‖C a * z - d‖ ≤ r →
      NormalizedAdditiveRelation p (‖a‖ < 1) (A.twistedMap (C a * z)) := by
  obtain ⟨s, P, hP, ⟨j, hj, hj1⟩, h⟩ := scale_relation hz ha hle
  let u := s.filter fun i => ‖P i‖ = 1
  let t := s.filter fun i => ¬ ‖P i‖ = 1
  have hnear : ∀ᶠ r : ℝ in 𝓝 1, ∀ i ∈ t, ‖P i‖ * r ^ p ^ i < 1 := by
    apply (eventually_all_finset t).mpr
    intro i hi
    have hc : ContinuousAt (fun r : ℝ => ‖P i‖ * r ^ p ^ i) 1 := by fun_prop
    apply hc.eventually_lt continuousAt_const
    simpa using lt_of_le_of_ne (hP i (Finset.mem_filter.mp hi).1).2 (Finset.mem_filter.mp hi).2
  obtain ⟨r, hr, ht⟩ := ((frequently_gt_nhds (1 : ℝ)).and_eventually hnear).exists
  refine ⟨r, hr, fun A d hd hdist => ?_⟩
  let v := C a * z
  have he : ‖additiveCombination p t P (v - d)‖ < 1 := by
    refine Ultrametric.sum_lt zero_lt_one (fun i hi => ?_)
    rw [norm_mul, norm_pow]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hdist _)
      (norm_nonneg _)).trans_lt (ht i hi)
  have e : additiveCombination p u P v - -additiveCombination p t P d =
      additiveCombination p s P v - additiveCombination p t P (v - d) := by
    have e' : additiveCombination p u P v + additiveCombination p t P v =
        additiveCombination p s P v := Finset.sum_filter_add_sum_filter_not ..
    rw [← e', additiveCombination_sub]; abel
  refine normalizedAdditiveRelation_twistedMap (s := u) (P := P) (z := v)
    (H := -additiveCombination p t P d) A
    ⟨j, Finset.mem_filter.mpr ⟨hj, hj1⟩⟩ ?_ ?_ ?_ ?_
  · intro i hi
    obtain ⟨hi, hi1⟩ := Finset.mem_filter.mp hi
    exact ⟨(hP i hi).1, hi1⟩
  · exact A.polynomialSubring.neg_mem (additiveCombination_mem p
      (fun i hi => A.mem_polynomialSubring (hP i (Finset.mem_filter.mp hi).1).1) hd)
  · rw [e]; exact Ultrametric.sub (h.trans hle) he.le
  · intro hs
    rw [e]; exact Ultrametric.sub_lt (h.trans_lt hs) he

variable {τ :ContractiveHom K (BoundedSeries K)} {A : AdditiveSubstitution.Integral p K}
  {ι : Type} [Finite ι] {x : ι → K}

/-- Every rescaling by a small scalar fixed by `τ`, after subtracting a
substitution polynomial to reach the unit ball, has sparse reduction. -/
def SparseRescaling (A : AdditiveSubstitution.Integral p K)
    (τ :ContractiveHom K (BoundedSeries K)) (z : BoundedSeries K) : Prop :=
  ∀ a : K, ‖a‖ < 1 → τ a = C a → ∀ d ∈ A.polynomialSubring, ‖C a * z - d‖ ≤ 1 →
    PolynomialTranslationDifference (reduceCoeff (A.twistedMap (C a * z - d)))

/-- Using projection we can allow arbitrary polynomials as shifts
after applying the substitution. -/
private theorem SparseRescaling.of_polynomial (h : SparseRescaling A τ z) (hx : IsOrthonormalPBasis p x)
    (ha : ‖a‖ < 1) (hfix : τ a = C a)
    {b : BoundedSeries K} (hb : IsPolynomial b) (hle : ‖A.twistedMap (C a * z) - b‖ ≤ 1) :
    PolynomialTranslationDifference (reduceCoeff (A.twistedMap (C a * z) - b)) := by
  obtain ⟨π, hπ⟩ := A.exists_projection hx.pBasis hx.bound
  have hp := hπ.norm_le_one hle
  rw [map_sub, hπ.twistedMap] at hp
  have hd := hπ.mem_polynomialSubring hb
  have e : A.twistedMap (C a * z) - b =
      A.twistedMap (C a * z - π b) + (A.twistedMap (π b) - b) := by rw [map_sub]; abel
  have h1 := A.norm_twistedMap_le_one hp
  have h2 : ‖A.twistedMap (π b) - b‖ ≤ 1 := by
    rw [e] at hle
    simpa using Ultrametric.sub hle h1
  rw [e, reduceCoeff_add h1 h2]
  exact (h a ha hfix _ hd hp).add_polynomial (IsPolynomial.sub hd hb).reduceCoeff

private theorem SparseRescaling.sparseReduction (h : SparseRescaling A τ z) (hx : IsOrthonormalPBasis p x)
    (hscale : ∀ r : ℝ, 0 < r → ∃ c : K, ‖c‖ = r ∧ τ c = C c)
    (ha : ‖a‖ ≤ 1) (hfix : τ a = C a) :
    SparseReduction (‖a‖ < 1) (A.twistedMap (C a * z)) where
  of_norm_le_one hs _ := h.of_polynomial hx hs hfix
  rescale_of_one_lt_norm b hb hgt := by
    let w := A.twistedMap (C a * z) - b
    let q := p ^ A.twist
    have hpos := zero_lt_one.trans hgt
    obtain ⟨c, hc, hc'⟩ := hscale (‖w‖⁻¹ ^ ((q : ℝ)⁻¹)) (by positivity)
    have he : ‖c‖ ^ q = ‖w‖⁻¹ := by rw [hc, Real.rpow_inv_natCast_pow (by positivity) A.q_ne_zero]
    have hclt : ‖c‖ < 1 := lt_of_not_ge fun hge =>
      (one_le_pow₀ hge).not_gt (he.trans_lt (inv_lt_one_of_one_lt₀ hgt))
    have hw : ‖C (c ^ q) * w‖ = 1 := by
      rw [norm_mul, norm_C, norm_pow, he, inv_mul_cancel₀ hpos.ne']
    refine ⟨_, hw, ?_⟩
    have e : C (c ^ q) * w = A.twistedMap (C (c * a) * z) - C (c ^ q) * b := by
      rw [map_mul C, mul_assoc, map_mul, A.twistedMap_C]; exact mul_sub ..
    rw [e] at hw ⊢
    have hca : ‖c * a‖ < 1 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) ha).trans_lt hclt
    exact h.of_polynomial hx hca (by simp [hc', hfix]) ((isPolynomial_C _).mul hb) hw.le

/-- An approximate additive relation and sparse rescalings give a polynomial
approximation with error at most one after extending the substitution. -/
theorem exists_polynomial_approximation_in_extension [AllRadii K] (hx : IsOrthonormalPBasis p x)
    (hscale : ∀ r : ℝ, 0 < r → ∃ c : K, ‖c‖ = r ∧ τ c = C c)
    (hz : ApproximateAdditiveRelation p z)
    (hs : ∀ B : AdditiveSubstitution.Integral p K, A.polynomialSubring ≤ B.polynomialSubring →
      SparseRescaling B τ z) :
    ∃ B : AdditiveSubstitution.Integral p K, A.polynomialSubring ≤ B.polynomialSubring ∧
      ∃ d ∈ B.polynomialSubring, ‖z - d‖ ≤ 1 := by
  by_contra! hn
  let T := {r | ∃ B : AdditiveSubstitution.Integral p K,
    A.polynomialSubring ≤ B.polynomialSubring ∧ ∃ d ∈ B.polynomialSubring, ‖z - d‖ = r}
  let r := sInf T
  have hne : T.Nonempty := ⟨_, A, le_rfl, 0, A.polynomialSubring.zero_mem, rfl⟩
  have hlow : 1 ∈ lowerBounds T := by
    rintro _ ⟨B, hB, d, hd, rfl⟩
    exact (hn B hB d hd).le
  have hr : 1 ≤ r := le_csInf hne (fun _ h => hlow h)
  have hp := zero_lt_one.trans_le hr
  obtain ⟨a, ha, ha'⟩ := hscale r⁻¹ (by positivity)
  have hap : 0 < ‖a‖ := by rw [ha]; positivity
  have hle : ‖a‖ ≤ 1 := ha.trans_le (inv_le_one_of_one_le₀ hr)
  obtain ⟨R, hR, H⟩ := exists_normalization_radius hz hap hle
  obtain ⟨_, ⟨B, hB, d, hd, rfl⟩, hd'⟩ :=
    exists_lt_of_csInf_lt hne (lt_mul_of_one_lt_right hp hR)
  specialize H B _ (B.polynomialSubring.mul_mem (B.C_mem_polynomialSubring a) hd) (by
    rw [← mul_sub, norm_mul, norm_C]
    rw [ha]; exact (inv_mul_le_iff₀ hp).mpr hd'.le)
  obtain ⟨D, b, hb, h1, h2⟩ :=
    H.exists_polynomial_approximation hx.residue ((hs B hB).sparseReduction hx hscale hle ha')
  rw [← B.twistedMap_trans D] at h1 h2
  -- Project to a new substitution-polynomial shift.
  let E := B.trans D
  have hE := hB.trans (B.polynomialSubring_le_trans D)
  obtain ⟨π, hπ⟩ := E.exists_projection hx.pBasis hx.bound
  let d' := C a⁻¹ * π b
  have hd' : d' ∈ E.polynomialSubring :=
    E.polynomialSubring.mul_mem (E.C_mem_polynomialSubring _) (hπ.mem_polynomialSubring hb)
  have e : ‖π (E.twistedMap (C a * z) - b)‖ = ‖a‖ * ‖z - d'‖ := by
    unfold d'
    rw [map_sub, hπ.twistedMap, ← norm_C a, ← norm_mul, mul_sub, ← mul_assoc,
      ← map_mul, mul_inv_cancel₀ (norm_pos_iff.mp hap), map_one, one_mul]
  have he := hπ.norm_le_one h1
  rw [e] at he
  have hlt : ‖a‖ < 1 := (lt_mul_of_one_lt_right hap (hn E hE d' hd')).trans_le he
  apply (h2 hlt).not_ge
  refine le_trans ?_ (hπ.norm_le _)
  rw [e]
  have hr' : r ≤ ‖z - d'‖ := csInf_le ⟨_, hlow⟩ ⟨E, hE, d', hd', rfl⟩
  exact one_le_pow₀ (by simpa [ha, le_inv_mul_iff₀ hp])

end OAI.AlgebraicGeometry.Resolution.Arcs
end
-- <<< OAI.AlgebraicGeometry.Resolution.Arcs.AdditiveRelations


-- >>> OAI.AlgebraicGeometry.Resolution.Arcs.Averaging
section
/-!
# Averaging marked automorphisms

For each marked automorphism `σ` of an unramified level `M/D`, take the residue of
`σ(a) - a` as its label. An equivariant retraction onto the open unit ball lifts the
labels to roots of an additive polynomial over `D`.

The corresponding Lagrange weights average the translates of a Tate-valued map
`β` on `M`. Contraction gives a unique perturbation `β` whose average fixes the
p-basis. Uniqueness gives equivariance under Galois automorphisms and translation
by the roots. After descent to `D`, the shift takes values in bounded series and the
average takes values in Tate series. The resulting interpolation formula is part of
`exists_averaging`.
-/

noncomputable section

namespace OAI.AlgebraicGeometry.Resolution.Arcs

open OAI.RingTheory.Frobenius OAI.RingTheory
open MarkedEmbedding
open OAI.Analysis.Nonarchimedean Unramified Reduction

section

/-! ## Galois action on bounded series and additive substitutions -/

variable {Z : Type*} [NormedField Z]
    {D M : Subfield Z} [Fact (D ≤ M)]
    {H : Subgroup (M ≃+* M)}

/-- Conjugation permutes a subgroup stable under the Galois action. -/
def galoisConj (hst : IsGaloisStable D H) (g : Gal(M/D)) : Equiv.Perm H :=
  (MulAut.conj g.toRingEquiv).toEquiv.subtypeEquiv fun σ => by
    refine ⟨hst g σ, fun h => ?_⟩
    have := hst g.symm _ h
    change g.toRingEquiv⁻¹ * (g.toRingEquiv * σ * g.toRingEquiv⁻¹) *
      (g.toRingEquiv⁻¹)⁻¹ ∈ H at this
    simpa [mul_assoc] using this

theorem galoisConj_apply (hst : IsGaloisStable D H) (g : Gal(M/D)) (σ : H) (x : M) :
    g (σ.val x) = (galoisConj hst g σ).val (g x) := by
  change _ = g (σ.val (g.symm (g x)))
  rw [g.symm_apply_apply]

variable [IsUltrametricDist Z]

open BoundedSeries


theorem isometry_map_inclusion : Isometry (map (ContractiveHom.algebraMap D M)) :=
  MvBoundedSeries.isometry_map ((ContractiveHom.algebraMap D M)).isometry

theorem norm_map_inclusion (v) : ‖map (ContractiveHom.algebraMap D M) v‖ = ‖v‖ :=
  (AddMonoidHomClass.isometry_iff_norm _).mp isometry_map_inclusion v

variable [CompleteSpace D]

/-- An element of the Galois group acts isometrically on an unramified level. -/
def galoisHom (hM : IsLevel D M) (g : Gal(M/D)) :ContractiveHom M M :=
  ContractiveHom.ofIsometry g.toAlgHom.toRingHom (hM.isometry g)

theorem exists_series_of_invariant (hM : IsLevel D M) (v : BoundedSeries M)
    (hv : ∀ g, map (galoisHom hM g) v = v) : ∃ w, map (ContractiveHom.algebraMap D M) w = v := by
  have := hM.finite
  have := hM.galois
  have (i : ℕ) : ∃ x, (ContractiveHom.algebraMap D M) x = coeff i v :=
    (IsGalois.mem_range_algebraMap_iff_fixed (F := D) _).mpr fun g => by
      change galoisHom hM g (coeff i v) = _
      rw [← coeff_map, hv]
  choose f hf using this
  refine ⟨ofCoeff f ⟨‖v‖, fun i => ?_⟩, ?_⟩
  · rw [← ((ContractiveHom.algebraMap D M)).norm_map, hf]; exact norm_coeff_le ..
  · exact BoundedSeries.ext (by simp [hf])

theorem exists_substitution_of_invariant (hM : IsLevel D M) {p : ℕ} (A : AdditiveSubstitution.Integral p M)
    (he : ∀ g, A.cover.map (galoisHom hM g).toRingHom = A.cover) :
    ∃ F : AdditiveSubstitution.Integral p D, F.map (ContractiveHom.algebraMap D M) = A := by
  obtain ⟨v, e⟩ := exists_series_of_invariant hM (ofPolynomial A.cover) (by simp [he])
  obtain ⟨f, rfl⟩ := (isPolynomial_map_iff ((ContractiveHom.algebraMap D M)).isometry.injective v).mp
    (e ▸ isPolynomial_ofPolynomial A.cover)
  have hf := ofPolynomial_injective ((map_ofPolynomial _ _).symm.trans e)
  have norm (x) : ‖((ContractiveHom.algebraMap D M)).toRingHom x‖ = ‖x‖ := ((ContractiveHom.algebraMap D M)).norm_map _
  have hu : ‖f.coeff 1‖ = 1 := by rw [← norm, ← Polynomial.coeff_map, hf]; exact A.linear_unit
  refine ⟨{
    twist := A.twist
    cover := f
    isAdditive := A.isAdditive.of_support_subset (by rw [← hf,
      Polynomial.support_map_of_injective _ (RingHom.injective _)])
    integral := by rw [← norm_map_inclusion (M := M), e]; exact A.integral
    linear_unit := hu
    linear_ne_zero := norm_pos_iff.mp (hu ▸ zero_lt_one)
    leading_unit := ?_ }, AdditiveSubstitution.Integral.ext rfl hf⟩
  rw [← norm, ← Polynomial.leadingCoeff_map_of_injective (RingHom.injective _), hf]
  exact A.leading_unit

/-! ## Equivariant labels -/

variable (p : ℕ) [Fact p.Prime] [CharP Z p]
include p

/-- Galois-equivariant additive retraction to the open unit ball. -/
theorem exists_equivariant_retraction (hM : IsLevel D M) :
    ∃ l : M →+ M, (∀ x, ‖l x‖ < 1) ∧ (∀ x, ‖x‖ < 1 → l x = x) ∧
      (∀ g : Gal(M/D), ∀ x, g (l x) = l (g x)) := by
  have := hM.finite
  let := Fintype.ofFinite Gal(M/D)
  let := (ZMod.castHom (dvd_refl p) M).toAlgebra
  let s : Submodule (ZMod p) M :=
    { carrier := {x | ‖x‖ < 1}
      zero_mem' := norm_zero.trans_lt zero_lt_one
    , add_mem' := fun {a b} ha hb => Set.mem_setOf.mpr (Ultrametric.add_lt ha hb)
      smul_mem' := by
        intro a x hx
        rw [← ZMod.natCast_zmod_val a, Nat.cast_smul_eq_nsmul]
        exact (IsUltrametricDist.norm_nsmul_le _ _).trans_lt hx }
  obtain ⟨f, hf⟩ := s.subtype.exists_leftInverse_of_injective (by simp)
  have fix (x) (hx : ‖x‖ < 1) : (f x : M) = x :=
    congrArg Subtype.val (DFunLike.congr_fun hf (⟨x, hx⟩ : s))
  -- Symmetrize using trace weights.
  obtain ⟨w, hw, one⟩ := hM.exists_sum_one
  let l (x) := ∑ g : Gal(M/D), g (w * f (g.symm x))
  refine ⟨⟨⟨l, by simp [l]⟩, by simp [l, mul_add, Finset.sum_add_distrib]⟩, ?_, ?_, ?_⟩
  · intro x
    apply Ultrametric.sum_lt zero_lt_one
    intro g _
    rw [hM.norm_map, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hw).trans_lt (f _).property
  · intro x hx
    have (g : Gal(M/D)) := fix (g.symm x) ((hM.norm_map _ _).trans_lt hx)
    change l x = _
    simp [l, this, ← Finset.sum_mul, one]
  · intro g x
    change g (l x) = l _
    simp only [l, map_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun h => ?_
    change _ = g (h (w * f (h.symm (g.symm (g x)))))
    rw [g.symm_apply_apply]

/-- The residue labels of the marked automorphisms lift equivariantly to roots of
one additive polynomial defined over the base. Multiplication in the group
corresponds to addition of the lifted roots. -/
theorem exists_galois_equivariant_roots [Fintype H] [Infinite M] (hM : IsLevel D M)
    (hst : IsGaloisStable D H) {Y} (hd : H ≤ automorphisms Y M) (a : D)
    (hgap : ∀ σ ∈ H, σ ≠ 1 → ‖σ (algebraMap D M a) - algebraMap D M a‖ = 1) :
    ∃ (N : AdditiveSubstitution.RootEnumeration p M H) (F : AdditiveSubstitution.Integral p D),
      F.map (ContractiveHom.algebraMap D M) = N.substitution ∧
      (∀ σ, residue (N.point σ) = residue (σ.val ((ContractiveHom.algebraMap D M) a) - (ContractiveHom.algebraMap D M) a)) ∧
      (∀ σ τ, N.point (σ * τ) = N.point σ + N.point τ) ∧
      ∀ g : Gal(M/D), ∀ σ, g (N.point σ) = N.point (galoisConj hst g σ) := by
  obtain ⟨l, bd, fix, eqv⟩ := exists_equivariant_retraction p hM
  let π := (AddMonoidHom.id M) - l
  let d (σ : H) := σ.val ((ContractiveHom.algebraMap D M) a) - (ContractiveHom.algebraMap D M) a
  let j := π ∘ d
  have gap (σ : H) (hne : σ ≠ 1) : ‖d σ‖ = 1 :=
    hgap σ σ.property (fun h => hne (Subtype.ext h))
  have hd' (σ) : ‖d σ‖ ≤ 1 := by
    rcases eq_or_ne σ 1 with rfl | h
    · simp [d]
    exact (gap σ h).le
  have hj (σ) : ‖j σ‖ ≤ 1 := Ultrametric.sub (hd' σ) (bd _).le
  have close (σ) : ‖d σ - j σ‖ < 1 := by simpa [j, π] using bd (d σ)
  have add (σ τ) : j (σ * τ) = j σ + j τ := by
    have cocycle : d (σ * τ) = σ.val (d τ) + d σ := by simp [d]
    rw [add_comm]
    simp only [j, Function.comp_apply]
    rw [cocycle, map_add, add_left_inj, ← sub_eq_zero, ← map_sub]
    apply sub_eq_zero.mpr
    obtain ⟨c, hc, h⟩ := (hd σ.property).1
    exact (fix _ ((h _).trans_lt ((mul_le_of_le_one_right hc.1.le (hd' τ)).trans_lt hc.2))).symm
  have sep : Pairwise fun σ τ => ‖j σ - j τ‖ = 1 := by
    intro σ τ h
    have eq : j σ - j τ = j (σ / τ) := by rw [sub_eq_iff_eq_add, ← add, div_mul_cancel]
    rw [eq, ← gap _ (div_ne_one.mpr h)]
    apply Ultrametric.norm_eq
    rw [gap _ (div_ne_one.mpr h), norm_sub_rev]
    apply close
  have gal_j (g : Gal(M/D)) (σ) : g (j σ) = j (galoisConj hst g σ) := by
    simp [j, d, π, eqv, galoisConj_apply hst]
  obtain ⟨N, hj', nod⟩ :=
    AdditiveSubstitution.RootEnumeration.exists_of_additive (p := p) j add hj sep
  obtain ⟨F, hF⟩ := exists_substitution_of_invariant hM N.substitution (fun g => by
    rw [nod, Lagrange.nodal, Polynomial.map_prod]
    refine Fintype.prod_equiv (galoisConj hst g) _ _ fun σ => ?_
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, ← gal_j]
    rfl)
  refine ⟨N, F, hF, ?_⟩
  rw [hj']
  exact ⟨fun σ => ((residue_eq_residue (hd' σ) (hj _)).mpr (close _)).symm, add, gal_j⟩

end

/-! ## Interpolating marked automorphisms -/

open BoundedSeries

universe u

/-- A shift and a simultaneous average for the marked automorphisms in `H`.

`shift` is a based motion at operator distance less than one from the inclusion.
`mean` takes values in the Tate algebra and agrees with `shift` on invariants.
Each automorphism `σ` has label equal to the residue of `σ(a) - a`.

If `∑ i, σ(xᵢ) yᵢ` is integral for every `σ`, then `∑ i, mean(xᵢ) shift(yᵢ)` is
integral as well. Composing its reduction with `cover` gives a polynomial of
degree less than the order of `H`. Its value at each label is the residue of the
sum for the corresponding automorphism. -/
structure Averaging (p : ℕ) {Z : Type u} [NormedField Z] [IsUltrametricDist Z]
    {D M : Subfield Z} [Fact (D ≤ M)] (H : Subgroup (M ≃+* M)) (a : D) where
  shift :ContractiveHom D (BoundedSeries D)
  mean : D → BoundedSeries D
  dist_shift_lt_one : dist shift C < 1
  constantCoeff_mean : ∀ x, constantCoeff (mean x) = x
  constantCoeff_shift : ∀ x, constantCoeff (shift x) = x
  isTate_mean : ∀ x, IsTate (mean x)
  mean_eq_shift_of_fixed : ∀ x, (∀ σ : H, σ.val (algebraMap D M x) = algebraMap D M x) → mean x = shift x
  residueLabel : H → ResidueRing M
  residueLabel_eq : ∀ σ, residueLabel σ = residue (σ.val (algebraMap D M a) - algebraMap D M a)
  residueLabel_mul : ∀ σ η, residueLabel (σ * η) = residueLabel σ + residueLabel η
  residueLabel_injective : Function.Injective residueLabel
  cover : Polynomial (ResidueRing D)
  isAdditive : IsAdditivePolynomial p cover
  linear_ne_zero : cover.coeff 1 ≠ 0
  degree_eq_card : cover.natDegree = Nat.card H
  interpolation {n : ℕ} (x y : Fin n → D) :
    let z (σ : H) := ∑ j, σ.val (algebraMap D M (x j)) * algebraMap D M (y j)
    let e := ∑ j, mean (x j) * shift (y j)
    (∀ σ, ‖z σ‖ ≤ 1) → ‖e‖ ≤ 1 ∧ ∃ P : Polynomial (ResidueRing D),
      P.natDegree < Nat.card H ∧ PowerSeries.reparam cover (reduceCoeff e) = P ∧
      ∀ σ, (P.map (ResidueRing.map (ContractiveHom.algebraMap D M))).eval (residueLabel σ) = residue (z σ)

section

variable {p : ℕ} {Z : Type*} [NormedField Z] [IsUltrametricDist Z]
    {D M : Subfield Z} {Y : Set Z}
    {H : Subgroup (M ≃+* M)} [Fintype H]
    (N : AdditiveSubstitution.RootEnumeration p M H)
    {ι : Type*}

section Averages

/-! ### The unique averaged perturbation -/

/-- Interpolate the values of `β` on the automorphism orbit of `x` with the Lagrange
weights of the lifted residue labels. -/
def weightedAverage (β :ContractiveHom M (Tate M 1)) (x : M) : Tate M 1 :=
  ∑ σ, N.tateWeight σ * β (σ.val x)

/-- The Tate-valued map `β` lies at operator distance less than one from the
constant map, and its Lagrange average fixes the prescribed p-basis `b`. -/
structure FixesBasisOnAverage (b : ι → M) (β :ContractiveHom M (Tate M 1)) : Prop where
  dist_lt_one : dist β Tate.C < 1
  weightedAverage_eq : ∀ i, weightedAverage N β (b i) = Tate.C (b i)

theorem existsUnique_average [Fact p.Prime] [CharP Z p] [CompleteSpace M] [Finite ι]
    (hd : H ≤ automorphisms Y M)
    {b : ι → M} (hb : IsPBasis p b) (hb' : PMonomialBound p b 1) :
    ∃! β, FixesBasisOnAverage N b β := by
  obtain ⟨c, hc, bd⟩ := IsClose.exists_uniform_bound fun σ : H => automorphisms.close (hd σ.property)
  change ∀ σ : H, ∀ x, ‖σ.val x - x‖ ≤ c * ‖x‖ at bd
  have hc₀ := hc.1.le
  -- Update β by resetting its p-basis values.
  let val (β :ContractiveHom M (Tate M 1)) (i : ι) :=
    Tate.C (b i) - ∑ σ, N.tateWeight σ * β (σ.val (b i) - b i)
  have aux (β) : ∃ γ :ContractiveHom M (Tate M 1), (∀ i, γ (b i) = val β i) ∧ dist γ Tate.C < 1 := by
    obtain ⟨γ, h, -, -, hγ⟩ := hb.exists_contractive_perturbation hb' Tate.C (val β) (fun i => by
      simp only [val, sub_sub_cancel_left, norm_neg]
      exact Ultrametric.sum (by positivity) fun σ _ =>
        (N.norm_mul_tateWeight ..).trans ((β.norm_le _).trans (bd σ _))) hc₀ (by simpa using hc.2)
    exact ⟨γ, h, hγ⟩
  choose step hval near using aux
  have close (β) {γ} (h : dist γ Tate.C < 1) : 1 * dist (step β) γ < 1 := by
    rw [one_mul]
    exact (IsUltrametricDist.dist_triangle_max ..).trans_lt
      (max_lt (near β) ((dist_comm ..).trans_lt h))
  have hcst : ContractingWith ⟨c, hc₀⟩ step := by
    refine ⟨hc.2, LipschitzWith.of_dist_le_mul fun β γ => ?_⟩
    change dist _ _ ≤ c * _
    rw [mul_comm, ← one_mul (dist β γ * _)]
    refine hb.dist_le_of_near hb' (close _ (near _)) (by positivity) fun i => ?_
    rw [hval, hval, norm_sub_rev]
    simp only [val, sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib, ← mul_sub, mul_assoc]
    exact Ultrametric.sum (by positivity) fun σ _ =>
      (N.norm_mul_tateWeight ..).trans ((β.norm_sub_le γ _).trans
        (mul_le_mul_of_nonneg_left (bd σ _) dist_nonneg))
  have iff (β) (i) : step β (b i) = β (b i) ↔ weightedAverage N β (b i) = Tate.C (b i) := by
    rw [hval]
    simp only [val, weightedAverage, map_sub, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      N.sum_tateWeight, one_mul]
    rw [sub_eq_iff_eq_add, add_sub_cancel]
    exact eq_comm
  have : Nonempty (ContractiveHom M (Tate M 1)) := ⟨Tate.C⟩
  let β := hcst.fixedPoint step
  have fix : step β = β := hcst.fixedPoint_isFixedPt
  refine ⟨β, ⟨fix ▸ near β, fun i => (iff β i).mp (by rw [fix])⟩, fun γ h => ?_⟩
  exact hcst.fixedPoint_unique (hb.ext_of_near hb' (close γ h.dist_lt_one)
    (fun i => (iff γ i).mpr (h.weightedAverage_eq i)))

/-! ### Symmetries and constant coefficients -/

variable {b : ι → M} {β :ContractiveHom M (Tate M 1)} (sol : FixesBasisOnAverage N b β)
    (uniq : ∀ γ, FixesBasisOnAverage N b γ → γ = β)

include sol

theorem constantCoeff_average [Fact p.Prime] [CharP Z p] [Finite ι]
    (hb : IsPBasis p b) (hb' : PMonomialBound p b 1)
    (add : ∀ σ η, N.point (σ * η) = N.point σ + N.point η)
    (x : M) :
    constantCoeff (ofTate (β x)) = x ∧
    constantCoeff (ofTate (weightedAverage N β x)) = x := by
  classical
  have one : N.point 1 = 0 := by simpa using (add 1 1).symm
  let π := (constantCoeff (R := M)).comp ofTate
  have tateWeight (σ) : π (N.tateWeight σ) = if σ = 1 then 1 else 0 := by
    by_cases h : σ = 1 <;>
      simpa [π, h, N.ofTate_tateWeight, constantCoeff_ofPolynomial, one,
        Polynomial.coeff_zero_eq_eval_zero] using N.eval_lagrangeWeight σ 1
  have eq (y) : π (weightedAverage N β y) = π (β y) := by simp [weightedAverage, tateWeight]
  have e : π.comp β = π.comp Tate.C :=
    hb.ext_of_near hb' (by rw [one_mul]; exact (π.dist_postcomp_le ..).trans_lt sol.dist_lt_one)
      (fun i => (eq _).symm.trans (congrArg π (sol.weightedAverage_eq i)))
  have h : π (β x) = x := by simpa [π] using DFunLike.congr_fun e x
  exact ⟨h, (eq _).trans h⟩

include uniq

/-- Translating by the negative of a root acts by the corresponding marked automorphism. -/
theorem translate_perturbation [CompleteSpace M]
    (hd : H ≤ automorphisms Y M)
    (add : ∀ σ η, N.point (σ * η) = N.point σ + N.point η)
    (σ : H) (x : M) : N.translate σ (β x) = β (σ.val x) := by
  have h := hd (σ⁻¹).property
  let d := ContractiveHom.ofIsometry (σ⁻¹).val.toRingHom (automorphisms.isometry h)
  let γ := (N.translate σ).comp (β.comp d)
  have e : γ = β := by
    apply uniq
    constructor
    · obtain ⟨c, hc, hd⟩ := h.1
      have near : dist d (ContractiveHom.id M) < 1 :=
        ((ContractiveHom.dist_le_iff hc.1.le).mpr hd).trans_lt hc.2
      have fix : (N.translate σ).comp (Tate.C.comp (ContractiveHom.id M)) = Tate.C :=
        ContractiveHom.ext (N.translate_C _)
      rw [← fix]
      exact ((N.translate σ).dist_postcomp_le ..).trans_lt
        ((β.dist_comp_le ..).trans_lt (max_lt sol.dist_lt_one near))
    · intro i
      rw [← N.translate_C σ, ← sol.weightedAverage_eq, weightedAverage, weightedAverage, map_sum]
      symm
      refine Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun η => ?_
      rw [map_mul, N.translate_tateWeight add]
      change _ = N.tateWeight (σ * η) * N.translate σ (β (σ.val.symm (σ.val (η.val (b i)))))
      rw [RingEquiv.symm_apply_apply]
  have he := DFunLike.congr_fun e (σ.val x)
  change N.translate σ (β (σ.val.symm (σ.val x))) = _ at he
  rwa [RingEquiv.symm_apply_apply] at he

/-- Galois equivariance on fixed inputs. -/
theorem galois_invariant_average [Fact (D ≤ M)] [CompleteSpace D]
    (hM : IsLevel D M) (hst : IsGaloisStable D H)
    (g : Gal(M/D)) (hg : ∀ σ, g (N.point σ) = N.point (galoisConj hst g σ))
    (hb : ∀ i, g (b i) = b i)
    (x : M) (hx : g x = x) :
    map (galoisHom hM g) (ofTate (β x)) = ofTate (β x) ∧
    map (galoisHom hM g) (ofTate (weightedAverage N β x)) = ofTate (weightedAverage N β x) := by
  let ρ := Tate.map (r := 1) (galoisHom hM g)
  have tateWeight (σ) : ρ (N.tateWeight σ) = N.tateWeight (galoisConj hst g σ) := N.map_tateWeight _ _ hg σ
  have c (z) : ρ (Tate.C z) = Tate.C (g z) := MvTate.map_C (galoisHom hM g) _
  let d := galoisHom hM g.symm
  let γ := ρ.comp (β.comp d)
  have act (z) : ρ (β z) = γ (g z) := congrArg (ρ ∘ β) (g.symm_apply_apply z).symm
  have act' (z) : ρ (weightedAverage N β z) = weightedAverage N γ (g z) := by
    rw [weightedAverage, weightedAverage, map_sum]
    exact Fintype.sum_equiv (galoisConj hst g) _ _ fun σ => by
      rw [map_mul, tateWeight, act, galoisConj_apply hst]
  have e : γ = β := by
    apply uniq
    constructor
    · have fix : ρ.comp (Tate.C.comp d) = Tate.C := ContractiveHom.ext fun z =>
        (c _).trans (congrArg Tate.C (g.apply_symm_apply z))
      rw [← fix]
      exact (ρ.dist_postcomp_le ..).trans_lt ((d.dist_precomp_le ..).trans_lt sol.dist_lt_one)
    · intro i
      rw [← hb, ← act', sol.weightedAverage_eq, c]
  have map_eq (v) : map (galoisHom hM g) (ofTate v) = ofTate (ρ v) := MvBoundedSeries.map_ofTate ..
  rw [map_eq, map_eq, act, act', hx, e]
  exact ⟨rfl, rfl⟩

end Averages

/-! ### Galois descent along F -/

variable [Fact (D ≤ M)] (F : AdditiveSubstitution.Integral p D)


/-- Substitute the additive polynomial `F.cover` and extend coefficients from `D` to `M`. -/
def embed (F : AdditiveSubstitution.Integral p D) (M : Subfield Z) [Fact (D ≤ M)] :
ContractiveHom (BoundedSeries D) (BoundedSeries M) :=
  (map (ContractiveHom.algebraMap D M)).comp (reparam (ofPolynomial F.cover))

variable [Fact p.Prime]

theorem norm_embed (v) : ‖embed F M v‖ = ‖v‖ := by
  rw [embed, ContractiveHom.comp_apply, norm_map_inclusion, norm_reparam F.isReversible]

theorem isometry_embed : Isometry (embed F M) :=
  (AddMonoidHomClass.isometry_iff_norm _).mpr (norm_embed F)

theorem lift_series [CompleteSpace D] (hM : IsLevel D M) (v : BoundedSeries M)
    (hv : ∀ g, map (galoisHom hM g) v = v) :
    ∃ u, embed F M u = v := by
  obtain ⟨w, rfl⟩ := exists_series_of_invariant hM v hv
  exact ⟨_, congrArg (map (ContractiveHom.algebraMap D M)) (reparam_compInverse_rightInverse F.isReversible w)⟩

theorem lift_hom [CompleteSpace D] (hM : IsLevel D M)
    (f :ContractiveHom D (BoundedSeries M)) (hf : ∀ z g, map (galoisHom hM g) (f z) = f z) :
    ∃ τ :ContractiveHom D (BoundedSeries D), (embed F M).comp τ = f := by
  choose t ht using fun z => lift_series F hM _ (hf z)
  have inj := (isometry_embed (M := M) F).injective
  refine ⟨{
    toFun := t
    map_zero' := inj (by simp [ht])
    map_one' := inj (by simp [ht])
    map_add' := fun _ _ => inj (by simp [ht])
    map_mul' := fun _ _ => inj (by simp [ht])
    norm_le' := fun z => ?_ }, ContractiveHom.ext ht⟩
  change ‖t z‖ ≤ _
  rw [← norm_embed (M := M) F, ht]; exact f.norm_le z

/-! ### Interpolation -/

open Lagrange Finset

/-- Interpolation formula with any integral tuple. -/
theorem reduction_interpolates (β :ContractiveHom M (Tate M 1)) (strict : dist β Tate.C < 1)
    (z : H → M) (hz : ∀ σ, ‖z σ‖ ≤ 1) (e : BoundedSeries D)
    (he : embed F M e = ofTate (∑ σ, N.tateWeight σ * β (z σ))) :
    ‖e‖ ≤ 1 ∧ ∃ P : Polynomial (ResidueRing D),
      P.natDegree < Nat.card H ∧ PowerSeries.reparam F.reduction.cover (reduceCoeff e) = P ∧
      ∀ σ, (P.map (ResidueRing.map (ContractiveHom.algebraMap D M))).eval (residue (N.point σ)) = residue (z σ) := by
  let : DecidableEq H := fun _ _ => Classical.propDecidable _
  let q := interpolate univ N.point z
  have hq : ofPolynomial q = ofTate (∑ σ, N.tateWeight σ * Tate.C (z σ)) := by
    simp only [q, interpolate_apply, map_sum, map_mul, ofPolynomial_C, N.ofTate_tateWeight, ofTate_C]
    exact sum_congr rfl fun _ _ => mul_comm ..
  have hqn : ‖ofPolynomial q‖ ≤ 1 := by
    rw [hq, norm_ofTate]
    exact Ultrametric.sum zero_le_one fun σ _ =>
      (N.norm_mul_tateWeight ..).trans ((Tate.C.norm_le _).trans (hz σ))
  have close : ‖embed F M e - ofPolynomial q‖ < 1 := by
    rw [he, hq, ← map_sub, norm_ofTate, ← sum_sub_distrib]
    refine Ultrametric.sum_lt zero_lt_one fun σ _ => ?_
    rw [← mul_sub]
    exact (N.norm_mul_tateWeight ..).trans_lt ((β.norm_sub_le Tate.C _).trans_lt
      ((mul_le_of_le_one_right dist_nonneg (hz _)).trans_lt strict))
  have hen : ‖e‖ ≤ 1 := by
    rw [← norm_embed (M := M) F, ← sub_add_cancel (embed F M e) (ofPolynomial q)]
    exact Ultrametric.add close.le hqn
  -- Thus the reduction after substitution is polynomial even over D.
  have eq := reduceCoeff_eq_of_norm_sub_lt close
  rw [embed, ContractiveHom.comp_apply, reduceCoeff_map _ ((ContractiveHom.norm_le _ _).trans hen),
    reduceCoeff_reparam F.constantCoeff_cover F.integral hen, F.reduceCoeff_cover,
      reduceCoeff_ofPolynomial hqn] at eq
  obtain ⟨P, hP⟩ := (PowerSeries.isPolynomial_map_iff (ResidueRing.map (ContractiveHom.algebraMap D M)).injective _).mp
    (eq ▸ PowerSeries.isPolynomial_coe (residuePolynomial q))
  have eq' : P.map (ResidueRing.map (ContractiveHom.algebraMap D M)) = residuePolynomial q := by
    apply Polynomial.coe_injective
    rw [← eq, ← hP]
    ext
    rw [PowerSeries.coeff_map, Polynomial.coeff_coe, Polynomial.coeff_coe, Polynomial.coeff_map]
  refine ⟨hen, P, ?_, hP.symm, fun σ => ?_⟩
  · rw [← Polynomial.natDegree_map_eq_of_injective (ResidueRing.map (ContractiveHom.algebraMap D M)).injective,
      eq', Nat.card_eq_fintype_card]
    refine (natDegree_residuePolynomial_le _).trans_lt ?_
    by_cases h : q = 0
    · rw [h, Polynomial.natDegree_zero]
      exact N.card_pos
    rw [Polynomial.natDegree_lt_iff_degree_lt h, ← card_univ]
    exact degree_interpolate_lt z N.point_injective.injOn
  · rw [eq', ← residue_eval hqn (N.norm_point_le_one _)]
    exact congrArg residue (eval_interpolate_at_node z N.point_injective.injOn (mem_univ _))

/-! ### Existence of simultaneous averaging -/

variable [CharP Z p]

theorem average [CompleteSpace D] [Infinite M] (hM : IsLevel D M)
    [Finite ι] {b : ι → D} (hb : IsPBasis p b) (hb' : PMonomialBound p b 1)
    (hst : IsGaloisStable D H) (hd : H ≤ automorphisms Y M) (a : D)
    (gap : ∀ σ ∈ H, σ ≠ 1 → ‖σ (algebraMap D M a) - algebraMap D M a‖ = 1) :
    Nonempty (Averaging p H a) := by
  have := hM.complete
  obtain ⟨N, F, hF, label, add, hg⟩ := exists_galois_equivariant_roots p hM hst hd a gap
  have pBasis := hM.isPBasis hb
  have bound := hM.pMonomialBound hb'
  obtain ⟨β, sol, uniq⟩ := existsUnique_average N hd pBasis bound
  have inv (x) (g) := galois_invariant_average N sol uniq hM hst g (hg g) (fun _ => g.commutes _) ((ContractiveHom.algebraMap D M) x)
    (g.commutes _)
  -- Descend.
  obtain ⟨τ, eq⟩ := lift_hom F hM (ofTate.comp (β.comp (ContractiveHom.algebraMap D M))) (fun x g => (inv x g).1)
  have hτ (x) : embed F M (τ x) = ofTate (β ((ContractiveHom.algebraMap D M) x)) := DFunLike.congr_fun eq x
  choose μ hμ using fun x => lift_series F hM _ (fun g => (inv x g).2)
  have test {v : BoundedSeries D} {x} (h : constantCoeff (embed F M v) = (ContractiveHom.algebraMap D M) x) :
      constantCoeff v = x := ((ContractiveHom.algebraMap D M)).isometry.injective (by simpa [embed] using h)
  have base := constantCoeff_average N sol pBasis bound add
  refine ⟨{
    shift := τ
    mean := μ
    dist_shift_lt_one := ?_
    constantCoeff_shift := fun x => test (by rw [hτ]; exact (base _).1)
    constantCoeff_mean := fun x => test (by rw [hμ]; exact (base _).2)
    isTate_mean := ?_
    mean_eq_shift_of_fixed := ?_
    residueLabel := fun σ => residue (N.point σ)
    residueLabel_eq := label
    residueLabel_mul := fun σ η => by rw [add, residue_add (N.norm_point_le_one _) (N.norm_point_le_one _)]
    residueLabel_injective := fun σ η e => by
      by_contra h
      exact ((residue_eq_residue (N.norm_point_le_one _) (N.norm_point_le_one _)).mp e).ne
        (N.norm_sub_eq_one h)
    cover := F.reduction.cover
    isAdditive := F.reduction.isAdditive
    linear_ne_zero := F.reduction.linear_ne_zero
    degree_eq_card := by
      rw [F.natDegree_cover_reduction, Nat.card_eq_fintype_card, ← N.degree_eq_card,
        ← hF, F.cover_map, Polynomial.natDegree_map_eq_of_injective (RingHom.injective _)]
    interpolation := ?_ }⟩
  · have hc : (embed F M).comp C = ofTate.comp (Tate.C.comp (ContractiveHom.algebraMap D M)) := by
      apply ContractiveHom.ext
      simp [embed]
    rw [← ContractiveHom.dist_postcomp (isometry_embed (M := M) F), eq, hc]
    exact (ofTate.dist_postcomp_le ..).trans_lt
      ((((ContractiveHom.algebraMap D M)).dist_precomp_le ..).trans_lt sol.dist_lt_one)
  · intro x
    have d := N.isTate_weighted_trace (β ((ContractiveHom.algebraMap D M) x))
    simp_rw [translate_perturbation N sol uniq hd add] at d
    change IsTate (reparam _ (ofTate (weightedAverage N β ((ContractiveHom.algebraMap D M) x)))) at d
    rw [← hμ, embed, ContractiveHom.comp_apply, map_reparam _ F.constantCoeff_cover F.integral,
      map_ofPolynomial, ← F.cover_map, hF, reparam_compInverse_leftInverse N.substitution.isReversible,
      isTate_map_iff ((ContractiveHom.algebraMap D M)).isometry] at d
    exact d
  · intro x hx
    change ∀ σ : H, σ.val ((ContractiveHom.algebraMap D M) x) = (ContractiveHom.algebraMap D M) x at hx
    apply (isometry_embed (M := M) F).injective
    simp only [hμ, hτ, weightedAverage, hx, ← sum_mul, N.sum_tateWeight, one_mul]
  · intro n x y z e hz
    refine reduction_interpolates N F β sol.dist_lt_one z hz e ?_
    simp only [e, z, map_sum, map_mul, hμ, hτ, weightedAverage, sum_mul, mul_sum, mul_assoc]
    exact sum_comm

end

/-- If the residue labels of a finite Galois-stable group are distinct, there
are a shift and an average interpolating that group on an unramified level. -/
theorem exists_averaging {p n : ℕ} [Fact p.Prime]
    {Z : Type u} [NormedField Z] [IsUltrametricDist Z]
    [CharP Z p] [IsAlgClosed Z] [CompleteSpace Z]
    {s : DefectField p n Z} {ι : Type} [Finite ι] {X : ι → Z} {D : Subfield Z}
    (h : s.CompleteCoordinateBasis X D) {M : Subfield Z} [Fact (D ≤ M)] (hM : IsLevel D M)
    {H : Subgroup (M ≃+* M)} [Finite H]
    (hst : IsGaloisStable D H) (hd : H ≤ automorphisms (s.coordinateRing X) M) (a : D)
    (gap : ∀ σ ∈ H, σ ≠ 1 → ‖σ (algebraMap D M a) - algebraMap D M a‖ = 1) :
    Nonempty (Averaging p H a) := by
  let := Fintype.ofFinite H
  have := h.sphericallyComplete
  have := h.infinite
  have : Infinite D := Infinite.of_surjective residue (fun x => by
    obtain ⟨y, -, rfl⟩ := exists_residue x
    exact ⟨y, rfl⟩)
  have := Infinite.of_injective _ (algebraMap D M).injective
  obtain ⟨b, hb⟩ := h.exists_orthonormalPBasis
  exact average hM hb.pBasis hb.bound hst hd a gap

end OAI.AlgebraicGeometry.Resolution.Arcs
end
-- <<< OAI.AlgebraicGeometry.Resolution.Arcs.Averaging


-- >>> OAI.AlgebraicGeometry.Resolution.Arcs.FrameRatioCriterion
section
/-!
# A displacement criterion for Cartier frame ratios

An integral frame ratio compares the image of a frame under a motion with a
frame defined over a Tate subring. If the reduced ratio fixes the frame data
and admits reparametrization, the formal square transfers strict displacement
from the compositum to the original field. The reduced ratio is then trivial.

* `CartierFrame.woundReduction` applies this argument to a constant motion. It rules out
  nonconstant based polynomial stabilizers of the reduced frame data.
* `CartierFrame.dist_lt_one_and_exists_tate_substitution` gives displacement
  strictly below one when the substituted reduction has polynomial translation
  ratio. Decimation yields a common additive substitution under which the
  motion takes values in the Tate algebra and the reduced ratio is polynomial.
-/

noncomputable section

namespace OAI.AlgebraicGeometry.Resolution.Arcs

open OAI.RingTheory.Frobenius OAI.RingTheory OAI.LinearAlgebra
open OAI.Analysis.Nonarchimedean BoundedSeries Reduction Decimation Plucker
open scoped OAI.Analysis.Nonarchimedean.Unramified

universe u

variable {p n : ℕ} [Fact p.Prime]
  {Z : Type u} [NormedField Z] [IsUltrametricDist Z] [CharP Z p]
  {s : DefectField p n Z} {ι : Type} [Finite ι] {X : ι → Z} {D : Subfield Z}

namespace Newton

/-- A based motion of the base field with trivial coefficient reduction. The integral
ratio records the discrepancy between the transported basis and a frame defined
over the Tate subring of the chosen substitution. -/
structure Motion (P : CartierFrame s X D) (h : s.CompleteCoordinateBasis X D) where
  substitution : AdditiveSubstitution.Integral p D
  hom :ContractiveHom D (BoundedSeries D)
  constantCoeff_hom : ∀ x, constantCoeff (hom x) = x
  trivialReduction : HasTrivialReduction hom
  coordinates_isTate : ∀ i, (hom ⟨X i, h.mem i⟩).IsTate
  ratio : Unitriangular P.size (BoundedSeries D)
  constantCoeff_ratio : Unitriangular.map constantCoeff.toRingHom ratio = 1
  norm_ratio_le_one : ‖ratio‖ ≤ 1
  frame_mem : ∀ i j, (ratio⁻¹ * Unitriangular.map hom.toRingHom P.basisChange) i j ∈ substitution.tateSubring

namespace Motion

variable {P : CartierFrame s X D} {h : s.CompleteCoordinateBasis X D} (m : Motion P h)

/-- Moving coordinates. -/
def movingData := P.action.act m.ratio⁻¹ (m.hom ∘ P.data)

/-- Reduced coordinates in the moving frame. -/
def reducedCoordinates := P.action.act m.ratio.reduceCoeff⁻¹ (PowerSeries.C ∘ residue ∘ P.data)

lemma mem_of_mem_coordinateRing (x : D) (hx : (x : Z) ∈ s.coordinateRing X) :
    m.hom x ∈ m.substitution.tateSubring := by
  refine h.coordinateRing_ind (m.substitution.tateSubring.comap m.hom.toRingHom) ?_ ?_ x hx
  · intro y hy
    obtain ⟨c, hc⟩ := constant_on_base m.hom h.ground_le ⟨_, hy⟩
    change m.hom y = _ at hc
    change m.hom y ∈ m.substitution.tateSubring
    exact hc ▸ m.substitution.C_mem_tateSubring c
  · rintro ⟨_, _⟩ ⟨i, rfl⟩
    exact m.substitution.mem_tateSubring (m.coordinates_isTate i)

lemma movingData_mem (i) : m.movingData i ∈ m.substitution.tateSubring := by
  change P.action.act _ (m.hom.toRingHom ∘ P.action.act P.basisChange P.originalData) i ∈ _
  rw [FrameAction.map_act, ← FrameAction.mul_act]
  exact P.action.act_mem _ m.frame_mem
    (fun j => m.mem_of_mem_coordinateRing _ (P.originalData_mem j)) i

lemma norm_movingData : ‖m.movingData‖ ≤ 1 :=
  P.action.norm_act_le ((Unitriangular.norm_inv _).trans_le m.norm_ratio_le_one) (norm_comp_le_one _ P.norm_data)

lemma reduceCoeff_movingData : reduceCoeff ∘ m.movingData = m.reducedCoordinates := by
  rw [movingData, FrameAction.reduceCoeff_act _ ((Unitriangular.norm_inv _).trans_le m.norm_ratio_le_one)
    (norm_comp_le_one _ P.norm_data),
    Unitriangular.reduceCoeff_inv m.norm_ratio_le_one]
  unfold reducedCoordinates
  congr 1
  exact funext fun i => m.trivialReduction _ ((norm_le_pi_norm _ i).trans P.norm_data)

lemma constantCoeff_reducedRatio : Unitriangular.map PowerSeries.constantCoeff m.ratio.reduceCoeff = 1 := by
  rw [Unitriangular.constantCoeff_reduceCoeff m.norm_ratio_le_one, m.constantCoeff_ratio,
    Unitriangular.reduction_one]

lemma reducedCoordinates_mem_polynomialSubring (i) :
    m.reducedCoordinates i ∈ m.substitution.reduction.polynomialSubring := by
  rw [← m.reduceCoeff_movingData]
  exact m.substitution.reduceCoeff_mem_polynomialSubring (m.movingData_mem i)

/-- The residue ratio stabilizes the residue coordinates. -/
def FixesReduction : Prop :=
  P.action.act m.ratio.reduceCoeff (PowerSeries.C ∘ residue ∘ P.data) = PowerSeries.C ∘ residue ∘ P.data

lemma error (hs : m.FixesReduction) (i) : ‖C (P.data i) - m.movingData i‖ < 1 := by
  have he : reduceCoeff ∘ m.movingData = PowerSeries.C ∘ residue ∘ P.data := by
    rw [m.reduceCoeff_movingData, reducedCoordinates]
    exact (congrArg (P.action.act _) hs.symm).trans (P.action.inv_act_act ..)
  rw [← m.substitution.reduceCoeff_eq_reduceCoeff_iff (m.substitution.C_mem_tateSubring _) (m.movingData_mem _)
    ((C.norm_le _).trans ((norm_le_pi_norm _ i).trans P.norm_data))
    ((norm_le_pi_norm _ i).trans m.norm_movingData), reduceCoeff_C]
  exact congrFun he.symm i

/-! ## Estimates from the jet and tube filtrations -/

/-- The substitution over the compositum. -/
def targetSubstitution := m.substitution.map (compositumEmbedding s D)

lemma isTateSubring_of_basis {K : Type*} [NormedField K] [IsUltrametricDist K] [CharP K p]
    {κ : Type*} [Finite κ] {x : κ → K} (hx : IsOrthonormalPBasis p x) (a : AdditiveSubstitution.Integral p K) :
    IsTateSubring p a.tateSubring :=
  ⟨a.isClosed_tateSubring, a.C_mem_tateSubring, a.X_mem_tateSubring, a.ball_induction hx.pBasis hx.bound⟩

lemma isTateSubring_source : IsTateSubring p m.substitution.tateSubring := by
  obtain ⟨_, hx⟩ := h.exists_orthonormalPBasis
  exact isTateSubring_of_basis hx _

lemma isTateSubring_target : IsTateSubring p m.targetSubstitution.tateSubring := isTateSubring_of_basis P.pBasis _

variable (q : FormalSquare P m.hom m.ratio)

lemma rotate :
    P.action.act (Unitriangular.map q.transport.toRingHom m.ratio) (q.transport ∘ m.movingData) =
      q.motion ∘ s.inclusion D ∘ P.data := by
  change P.action.act _ (q.transport.toRingHom ∘ m.movingData) = _
  rw [← FrameAction.map_act, movingData, FrameAction.act_inv_act]
  exact funext fun i => q.commute (P.data i)

lemma satisfiesEquations : SatisfiesEquations (q.transport ∘ m.movingData) q.vectors := by
  let M := Unitriangular.map q.transport.toRingHom m.ratio
  have h : SatisfiesEquations (P.action.act M (q.transport ∘ m.movingData)) (M.actVec q.vectors) := by
    rw [m.rotate q, q.frame]
    exact P.equations.map q.motion.toRingHom
  have hf := h.act M⁻¹
  rwa [FrameAction.inv_act_act, ← Unitriangular.actVec_mul, inv_mul_cancel, Unitriangular.actVec_one] at hf

lemma mark_eq :
    mark (q.transport ∘ m.movingData) q.vectors = q.motion ∘ mark (s.inclusion D ∘ P.data) P.vectors := by
  rw [← mark_act (Unitriangular.map q.transport.toRingHom m.ratio), m.rotate q, q.frame]
  exact (map_mark q.motion.toRingHom _ _).symm

/-- Estimates on a formal square. The transport respects the substituted Tate
rings and is uniformly close to the coefficient embedding. The lifted vectors
are Tate valued and reduce to the original frame vectors. -/
structure Estimates : Prop where
  strict : dist q.transport (BoundedSeries.map (compositumEmbedding s D)) < 1
  maps : ∀ x ∈ m.substitution.tateSubring, q.transport x ∈ m.targetSubstitution.tateSubring
  mem : ∀ i, q.vectors i ∈ m.targetSubstitution.tateSubring
  close : ∀ i, ‖q.vectors i - C (P.vectors i)‖ < 1

lemma estimates (hs : m.FixesReduction) : m.Estimates q := by
  have he : ‖C ∘ P.data - m.movingData‖ < 1 := (pi_norm_lt_iff zero_lt_one).mpr (m.error hs)
  obtain ⟨r, hr0, hr1⟩ := exists_between he
  have hi : ImprovesFiltration m.substitution.tateSubring q.transport q.vectors r :=
    improvesFiltration P q.constantCoeff_transport q.constantCoeff_vectors q.basis (m.satisfiesEquations q)
      (fun i => m.substitution.tateSubring.sub_mem (m.substitution.C_mem_tateSubring _) (m.movingData_mem i))
      (fun i => (norm_le_pi_norm (C ∘ P.data - m.movingData) i).trans hr0.le)
  have hd : dist q.transport (BoundedSeries.map (compositumEmbedding s D)) =
      dist (q.transport.comp C) (C.comp (compositumEmbedding s D)) := by
    rw [dist_eq_comp_C q.transport_X (map_X _)]
    exact congrArg _ (ContractiveHom.ext fun _ => map_C _ _)
  obtain ⟨hd, hm, hy, he⟩ := hi.dist_lt_one_and_mem
    ((pi_norm_le_iff_of_nonneg zero_le_one).mp q.norm_vectors_le_one)
    m.isTateSubring_source m.isTateSubring_target (preservesScales h.ground_le _)
    (ι := compositumEmbedding s D) q.constantCoeff_transport q.transport_X
    (fun x => (m.substitution.map_mem_tateSubring_iff _ x).mpr)
    hd.le ⟨(norm_nonneg _).trans_lt hr0, hr1⟩
  exact ⟨hd, hm, hy, fun i => by simpa only [q.constantCoeff_vectors] using he i⟩

/-! ## Consequences of the estimates -/

namespace Estimates

variable {m q}

/-- Image of coordinate frame under the motion `χ` belongs to the target subring. -/
lemma original_mem (he : m.Estimates q) (i) : q.motion (P.original i) ∈ m.targetSubstitution.tateSubring := by
  let N := (m.ratio⁻¹ * Unitriangular.map m.hom.toRingHom P.basisChange)⁻¹
  have hn : Unitriangular.map q.transport.toRingHom N =
      Unitriangular.map q.motion.toRingHom (Unitriangular.map (s.inclusion D) P.basisChange⁻¹) *
        Unitriangular.map q.transport.toRingHom m.ratio := by
    dsimp only [N]
    rw [mul_inv_rev, inv_inv, map_mul, ← map_inv]
    exact congrArg (· * _) (Unitriangular.ext fun _ _ => q.commute _)
  have hy : q.motion.toRingHom ∘ P.original = (Unitriangular.map q.transport.toRingHom N).actVec q.vectors := by
    rw [hn, Unitriangular.actVec_mul, q.frame, P.frame_inv, ← Unitriangular.actVec_map]
    rfl
  change (q.motion.toRingHom ∘ P.original) i ∈ _
  rw [hy, Unitriangular.actVec_apply]
  exact m.targetSubstitution.tateSubring.sum_mem fun j _ =>
    m.targetSubstitution.tateSubring.mul_mem (he.maps _ (Unitriangular.EntriesIn.inv m.frame_mem i j)) (he.mem j)

lemma coordinate_mem (he : m.Estimates q) (i) :
    q.motion (s.completedCoordinate D i) ∈ m.targetSubstitution.tateSubring := by
  obtain ⟨c, hc, heq⟩ := P.coordinate_cover i
  rw [← show ∑ j, s.inclusion D (c j) * P.original j =
    s.completedCoordinate D i from Subtype.ext heq, map_sum]
  apply m.targetSubstitution.tateSubring.sum_mem
  intro j _
  rw [map_mul, ← q.commute]
  exact m.targetSubstitution.tateSubring.mul_mem
    (he.maps _ (m.mem_of_mem_coordinateRing _ (hc j))) (he.original_mem j)

lemma reduction_transport (he : m.Estimates q) (x) (hx : ‖x‖ ≤ 1) :
    reduceCoeff (q.transport x) =
      PowerSeries.map (ResidueRing.map (compositumEmbedding s D)) (reduceCoeff x) := by
  rw [← reduceCoeff_map _ hx]
  exact reduceCoeff_eq_of_norm_sub_lt ((q.transport.norm_sub_le _ x).trans_lt
    ((mul_le_of_le_one_right dist_nonneg hx).trans_lt he.strict))

lemma reduction_vectors (he : m.Estimates q) :
    reduceCoeff ∘ q.vectors = PowerSeries.C ∘ residue ∘ P.vectors :=
  funext fun i => (reduceCoeff_eq_of_norm_sub_lt (he.close i)).trans (reduceCoeff_C _)

/-- Residue action on the orthonormal frame. -/
lemma reduction_frame (he : m.Estimates q) :
    reduceCoeff ∘ q.motion ∘ P.vectors =
    (Unitriangular.map (PowerSeries.map (ResidueRing.map (compositumEmbedding s D))) m.ratio.reduceCoeff).actVec
      (PowerSeries.C ∘ residue ∘ P.vectors) := by
  rw [← q.frame,
    Unitriangular.reduceCoeff_actVec ((Unitriangular.norm_map_le ..).trans m.norm_ratio_le_one)
      q.norm_vectors_le_one, he.reduction_vectors,
    Unitriangular.reduceCoeff_natural _ _ he.reduction_transport m.norm_ratio_le_one]

lemma reduction_inc (he : m.Estimates q) (x : D) (hx : ‖x‖ ≤ 1) :
    reduceCoeff (q.motion (s.inclusion D x)) = reduceCoeff (C (s.inclusion D x)) := by
  rw [← q.commute, he.reduction_transport _ ((m.hom.norm_le _).trans hx),
    m.trivialReduction _ hx, reduceCoeff_C,
    PowerSeries.map_C, ← residue_map _ hx]
  rfl

lemma reduction_dot {K : Type*} [NormedField K] [IsUltrametricDist K]
    {x y : Fin n → BoundedSeries K} (hx : ∀ i, ‖x i‖ ≤ 1) (hy : ∀ i, ‖y i‖ ≤ 1) :
    reduceCoeff (∑ i, x i * y i) = ∑ i, reduceCoeff (x i) * reduceCoeff (y i) := by
  rw [reduceCoeff_sum (fun i _ => norm_mul_le_of_left (hx i) (hy i))]
  exact Finset.sum_congr rfl fun i _ => reduceCoeff_mul (hx i) (hy i)

/-- A motion fixing the reduced frame also fixes the residues of the markers. -/
lemma reduction_marker (he : m.Estimates q) (hs : m.FixesReduction) (i : Fin s.residueRank) :
    let x := Subfield.inclusion (s.rational_le_completedField D h.ground_le) (s.markers i)
    reduceCoeff (q.motion x) = reduceCoeff (C x) := by
  intro x
  have hw j : reduceCoeff (q.transport (m.movingData j)) = reduceCoeff (C (s.inclusion D (P.data j))) := by
    rw [he.reduction_transport _ ((norm_le_pi_norm m.movingData j).trans m.norm_movingData),
      ← reduceCoeff_eq_of_norm_sub_lt (m.error hs j),
      ← reduceCoeff_map _ ((C.norm_le _).trans ((norm_le_pi_norm P.data j).trans P.norm_data)), map_C]
    rfl
  have hym j : reduceCoeff (q.vectors j) = reduceCoeff (C (P.vectors j)) :=
      reduceCoeff_eq_of_norm_sub_lt (he.close j)
  rw [show x = mark _ _ i from (Subtype.ext (P.mark_vectors_eq i)).symm]
  change reduceCoeff ((q.motion ∘ _) i) = _
  rw [← m.mark_eq q, mark, mark, map_sum]
  simp only [Function.comp_apply, map_mul]
  rw [reduction_dot, reduction_dot]
  · simp only [hw, hym]
  · exact fun j => (C.norm_le _).trans ((norm_le_pi_norm P.data (.inr (i, j))).trans P.norm_data)
  · exact fun j => (C.norm_le _).trans (P.orthonormal.norm_eq_one j).le
  · exact fun _ => (q.transport.norm_le _).trans ((norm_le_pi_norm m.movingData _).trans m.norm_movingData)
  · exact fun _ => (norm_le_pi_norm q.vectors _).trans q.norm_vectors_le_one

lemma reduction_basis_mem (he : m.Estimates q)
    (R : Subring (PowerSeries (ResidueRing (s.completedField D))))
    (hc : ∀ c, PowerSeries.C c ∈ R)
    (hv : ∀ i j, PowerSeries.map (ResidueRing.map (compositumEmbedding s D)) (m.ratio.reduceCoeff i j) ∈ R)
    (i) : reduceCoeff (q.motion (P.axis i)) ∈ R := by
  have hy j : (reduceCoeff ∘ q.motion ∘ P.vectors) j ∈ R := by
    rw [he.reduction_frame, Unitriangular.actVec_apply]
    exact R.sum_mem fun k _ => R.mul_mem (hv j k) (hc _)
  obtain ⟨d, hd, hn⟩ := P.exists_integral_coordinates _ (P.axis_mem_span i) (P.pBasis.unit i).le
  rw [← hd, map_sum]
  simp_rw [map_mul]
  rw [reduction_dot (fun j => (q.motion.norm_le _).trans (hn j))
    (fun j => (q.motion.norm_le _).trans (P.orthonormal.norm_eq_one j).le)]
  refine R.sum_mem fun j _ => R.mul_mem ?_ (hy j)
  rw [he.reduction_inc _ (hn j), reduceCoeff_C]
  exact hc _

omit [Fact p.Prime] [CharP Z p] [Finite ι] in
lemma independent (P : CartierFrame s X D) {d : Fin P.size → ResidueRing D}
    (hd : ∑ j, ResidueRing.map (compositumEmbedding s D) (d j) * residue (P.vectors j) = 0)
    (j) : d j = 0 := by
  choose c hc hc' using fun k => exists_residue (d k)
  let y k := compositumEmbedding s D (c k) * P.vectors k
  have hc'' k : ‖compositumEmbedding s D (c k)‖ ≤ 1 := hc k
  have hy k : ‖y k‖ ≤ 1 := norm_mul_le_of_left (hc'' k) (P.orthonormal.norm_eq_one k).le
  have hsum : ‖∑ k, y k‖ < 1 := by
    rw [← residue_eq_zero (Ultrametric.sum zero_le_one (fun k _ => hy k)),
      residue_sum (fun k _ => hy k)]
    refine (Finset.sum_congr rfl (fun k _ => ?_)).trans hd
    rw [residue_mul (hc'' k) (P.orthonormal.norm_eq_one k).le,
      residue_map _ (hc k), hc']
  rw [← hc', residue_eq_zero (hc j)]
  exact (P.orthonormal.coeff_le_univ c j).trans_lt hsum

lemma reducedRatio_eq_one (he : m.Estimates q) (hχ : HasTrivialReduction q.motion) : m.ratio.reduceCoeff = 1 := by
  apply Unitriangular.ext_lt
  intro i j hij
  rw [Unitriangular.one_apply_ne hij.ne]
  apply PowerSeries.ext
  intro t
  rw [map_zero]
  by_cases ht : t = 0
  · rw [ht, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      ← Unitriangular.map_apply, m.constantCoeff_reducedRatio,
      Unitriangular.one_apply_ne hij.ne]
  refine independent P (d := fun j => PowerSeries.coeff t (m.ratio.reduceCoeff i j)) ?_ j
  have hrow := congrArg (PowerSeries.coeff t) (congrFun he.reduction_frame i)
  simpa [Unitriangular.actVec_apply, hχ _ (P.orthonormal.norm_eq_one i).le, PowerSeries.coeff_C, ht]
    using hrow.symm

end Estimates

/-! ## Twist and detect -/

/-- Residue ratio a series in the auxiliary series of the substitution. -/
def HasReparametrizedReduction (m : Motion P h) : Prop :=
  ∀ i j, m.ratio.reduceCoeff i j ∈ (PowerSeries.reparam m.substitution.reduction.coordinate).range

lemma residue_twist {q : FormalSquare P m.hom m.ratio}
    (he : m.Estimates q) (hy : m.HasReparametrizedReduction) (i) :
    ∃ f, PowerSeries.map
      (iterateFrobenius (ResidueRing (s.completedField D)) p m.targetSubstitution.twist) f =
      reduceCoeff (m.targetSubstitution.twistedMap (q.motion (P.axis i))) := by
  have hb : reduceCoeff (q.motion (P.axis i)) ∈
      (PowerSeries.reparam m.targetSubstitution.reduction.coordinate).range := by
    apply he.reduction_basis_mem
    · exact fun c => ⟨PowerSeries.C c, PowerSeries.reparam_C _ _⟩
    · intro j k
      obtain ⟨f, hf⟩ := hy j k
      rw [← hf, PowerSeries.map_reparam _ m.substitution.reduction.constantCoeff_coordinate,
        m.substitution.reduction.map_coordinate, ← m.substitution.reduction_map]
      exact ⟨_, rfl⟩
  obtain ⟨f, hf⟩ := hb
  rw [m.targetSubstitution.reduceCoeff_twistedMap, ← hf,
    AdditiveSubstitution.twistedMap_reparam_coordinate, AdditiveSubstitution.Integral.twist_reduction,
    ← PowerSeries.reparam_map_iterateFrobenius, PowerSeries.reparam_X_pow m.targetSubstitution.q_ne_zero]
  exact ⟨_, PowerSeries.map_expand _ _ _ f⟩

variable [IsAlgClosed Z] [CompleteSpace Z]

lemma dist_motion_lt_one {q : FormalSquare P m.hom m.ratio} (he : m.Estimates q)
    (hs : m.FixesReduction) (hy : m.HasReparametrizedReduction) :
    (∀ x, q.motion x ∈ m.targetSubstitution.tateSubring) ∧ dist q.motion C < 1 := by
  have hnorm x : ‖m.targetSubstitution.twistedMap (q.motion x)‖ ≤ ‖x‖ ^ p ^ m.targetSubstitution.twist :=
    (m.targetSubstitution.norm_twistedMap _).trans_le
      (pow_le_pow_left₀ (norm_nonneg _) (q.motion.norm_le _) _)
  -- The moving frame recovers the generators so we have Tate motion
  -- on these generators after twisting (coordinate_mem); marker movement is
  -- residually trivial (reduction_marker); the hypothesis on the form of
  -- the residue ratio is designed exactly so after twisting we land
  -- in a power subfield on residual coefficients (residue_twist).
  obtain ⟨ht, c, -, hc, hd⟩ := exists_strict_bound_of_frobenius_twist s
    (s.rational_le_completedField D h.ground_le)
    (s.completedField_le_ultrapower D h.le) P.pBasis m.targetSubstitution.twist
    (m.targetSubstitution.twistedMap.comp q.motion.toRingHom)
    hnorm (by simp [q.constantCoeff_motion]) he.coordinate_mem
    (fun i => by
      dsimp only [RingHom.comp_apply, ContractiveHom.coe_toRingHom]
      rw [m.targetSubstitution.reduceCoeff_twistedMap, he.reduction_marker hs i, reduceCoeff_C,
        AdditiveSubstitution.twistedMap_C, AdditiveSubstitution.Integral.twist_reduction])
    (m.residue_twist he hy)
  refine ⟨ht, ?_⟩
  open Filter Topology in
  have hn : ∀ᶠ d : ℝ in 𝓝 1, 0 < d ∧ c < d ^ p ^ m.targetSubstitution.twist :=
    (lt_mem_nhds zero_lt_one).and
      ((continuous_id'.pow _).continuousAt.eventually_const_lt (by simpa))
  obtain ⟨d, hd1, hd0, hcd⟩ := hn.exists_lt
  refine lt_of_le_of_lt ((ContractiveHom.dist_le_iff hd0.le).mpr (fun x => ?_)) hd1
  apply le_of_pow_le_pow_left₀ m.targetSubstitution.q_ne_zero (by positivity)
  rw [mul_pow, ← m.targetSubstitution.norm_twistedMap, map_sub, m.targetSubstitution.twistedMap_C]
  exact (hd x).trans (mul_le_mul_of_nonneg_right hcd.le (by positivity))

/-- If the reduced ratio fixes the frame data and comes from a reparametrization,
it equals one. The motion has displacement below one and takes values in the
original Tate subring. -/
theorem reducedRatio_eq_one_of_fixesReduction (hs : m.FixesReduction) (hy : m.HasReparametrizedReduction) :
    m.ratio.reduceCoeff = 1 ∧ dist m.hom C < 1 ∧ ∀ x, m.hom x ∈ m.substitution.tateSubring := by
  obtain ⟨q⟩ := nonempty_formalSquare P m.hom m.constantCoeff_hom m.ratio m.constantCoeff_ratio m.norm_ratio_le_one
  have he := m.estimates q hs
  obtain ⟨ht, hd⟩ := m.dist_motion_lt_one he hs hy
  exact ⟨he.reducedRatio_eq_one (HasTrivialReduction.of_dist_lt_one hd),
    q.dist_lt_one_and_mem m.constantCoeff_hom m.isTateSubring_source m.isTateSubring_target
      (fun _ => (m.substitution.map_mem_tateSubring_iff _ _).mp) he.strict he.maps hd ht
      (preservesScales (h.ground_le.trans (s.le_completedField D)) _)⟩

/-- A polynomial correction carrying the reduced ratio to a reparametrized
stabilizer suffices for strict displacement and Tate membership. -/
theorem changeRatio (a : AdditiveSubstitution.Integral p D) (ha : m.substitution.tateSubring ≤ a.tateSubring)
    (e : Unitriangular P.size (PowerSeries (ResidueRing D)))
    (he0 : Unitriangular.map PowerSeries.constantCoeff e = 1)
    (hs : P.action.act e (PowerSeries.C ∘ residue ∘ P.data) = PowerSeries.C ∘ residue ∘ P.data)
    (hp : ∀ i j,
      (m.ratio.reduceCoeff⁻¹ * Unitriangular.map (PowerSeries.reparam a.reduction.coordinate) e) i j ∈
        a.reduction.polynomialSubring) :
    dist m.hom C < 1 ∧ (∀ x, m.hom x ∈ a.tateSubring) ∧
      (∀ i j, m.ratio.reduceCoeff i j ∈ a.reduction.polynomialSubring) := by
  let φ := PowerSeries.reparam a.reduction.coordinate
  have h0 : Unitriangular.map PowerSeries.constantCoeff (m.ratio.reduceCoeff⁻¹ * Unitriangular.map φ e) = 1 := by
    rw [map_mul, map_inv, m.constantCoeff_reducedRatio, inv_one, one_mul, ← Unitriangular.map_comp]
    rwa [show PowerSeries.constantCoeff.comp φ = PowerSeries.constantCoeff from
      RingHom.ext (PowerSeries.constantCoeff_reparam _)]
  -- Lift the residue correction.
  obtain ⟨g, gn, gr, g0, gt⟩ :=
    Unitriangular.exists_reduceCoeff_based h0 a.tateSubring a.C_mem_tateSubring fun i j => by
      obtain ⟨f, hf, hf', hf''⟩ := a.exists_reduceCoeff (hp i j)
      exact ⟨f, hf', hf'', a.polynomialSubring_le_tateSubring hf⟩
  let m' : Motion P h := {
    m with
    substitution := a
    ratio := m.ratio * g
    constantCoeff_ratio := by rw [map_mul, m.constantCoeff_ratio, g0, one_mul]
    norm_ratio_le_one := Unitriangular.mul_le m.norm_ratio_le_one gn
    frame_mem := by
      rw [mul_inv_rev, mul_assoc]
      exact Unitriangular.EntriesIn.mul (Unitriangular.EntriesIn.inv gt) (fun i j => ha (m.frame_mem i j))
  }
  -- Its effect on the residue ratio.
  have hv : m'.ratio.reduceCoeff = Unitriangular.map φ e := by
    dsimp only [m']
    rw [Unitriangular.reduceCoeff_mul m.norm_ratio_le_one gn, gr, mul_inv_cancel_left]
  have hs' : m'.FixesReduction := by
    have hφ : φ ∘ PowerSeries.C ∘ residue ∘ P.data = PowerSeries.C ∘ residue ∘ P.data :=
      funext fun i => PowerSeries.reparam_C _ _
    rw [FixesReduction, hv, ← hφ, ← FrameAction.map_act, hs]
  have hy : m'.HasReparametrizedReduction := by
    rw [HasReparametrizedReduction, hv]
    exact fun i j => ⟨e i j, rfl⟩
  obtain ⟨hv', hd, ht⟩ := m'.reducedRatio_eq_one_of_fixesReduction hs' hy
  rw [hv] at hv'
  refine ⟨hd, ht, ?_⟩
  rw [hv', mul_one] at hp
  simpa only [Unitriangular.EntriesIn, inv_inv] using Unitriangular.EntriesIn.inv hp

end Motion
end Newton

open Newton

variable [IsAlgClosed Z] [CompleteSpace Z]

/-! ## Wound reduction and the displacement criterion -/

/-- No nonconstant based polynomial path stabilizes the reduced Cartier frame data. -/
theorem CartierFrame.woundReduction (P : CartierFrame s X D)
    (h : s.CompleteCoordinateBasis X D) : P.action.WoundReduction P.data := by
  refine ⟨P.norm_data, (P.action.woundStabilizer_iff_polynomial_series _).mpr ?_⟩
  intro v hv hv0 hvs
  obtain ⟨g, gn, rfl, g0, gp⟩ := Unitriangular.exists_reduceCoeff_based_poly hv0 hv
  let a := AdditiveSubstitution.Integral.id p D
  let m : Motion P h := {
    substitution := a
    hom := C
    constantCoeff_hom := constantCoeff_C
    trivialReduction := fun x _ => reduceCoeff_C x
    coordinates_isTate := fun _ => isTate_C _
    ratio := g
    constantCoeff_ratio := g0
    norm_ratio_le_one := gn
    frame_mem := Unitriangular.EntriesIn.mul
      (Unitriangular.EntriesIn.inv (fun i j => a.polynomialSubring_le_tateSubring (a.mem_polynomialSubring (gp i j))))
      (fun i j => a.C_mem_tateSubring (P.basisChange i j))
  }
  refine (m.reducedRatio_eq_one_of_fixesReduction hvs ?_).1
  intro i j
  rw [show m.substitution.reduction.coordinate = PowerSeries.X by simp [m, a]]
  exact ⟨m.ratio.reduceCoeff i j, by simp⟩

/-- The displacement criterion for the ratio between a transported Cartier frame and a
Tate-valued frame. The inverse reduced ratio acts polynomially on the
reduced frame data after substitution.

If the substituted ratio has polynomial translation difference, then the motion
has displacement strictly below one. A common additive substitution makes
the motion Tate valued and the reduced ratio polynomial. When the initial
substitution is trivial and the reduced ratio is a formal homomorphism, the
orbit degree bounds the degree of this new substitution. -/
theorem CartierFrame.dist_lt_one_and_exists_tate_substitution
    (P : CartierFrame s X D) (h : s.CompleteCoordinateBasis X D)
    (τ :ContractiveHom D (BoundedSeries D)) (hτ : ∀ x, constantCoeff (τ x) = x)
    (hg : HasTrivialReduction τ) (ht : ∀ i, (τ ⟨X i, h.mem i⟩).IsTate)
    (a : AdditiveSubstitution.Integral p D) (f : Unitriangular P.size (BoundedSeries D))
    (f0 : Unitriangular.map constantCoeff.toRingHom f = P.basisChange)
    (ft : ∀ i j, f i j ∈ a.tateSubring)
    (hv : ‖Unitriangular.map τ.toRingHom P.basisChange / f‖ ≤ 1) :
    let v := (Unitriangular.map τ.toRingHom P.basisChange / f).reduceCoeff
    let w' := P.action.act v⁻¹ (PowerSeries.C ∘ residue ∘ P.data)
    (∀ i, w' i ∈ a.reduction.polynomialSubring) ∧
      (PolynomialTranslationRatio (Unitriangular.map a.reduction.twistedMap v) →
        dist τ C < 1 ∧
          ∃ B : AdditiveSubstitution.Integral p D,
            (∀ x, τ x ∈ B.tateSubring) ∧
            (∀ i j, v i j ∈ B.reduction.polynomialSubring) ∧
            (∀ d, a = AdditiveSubstitution.Integral.id p D →
              FormalAdditiveHom v → (∀ i, PowerSeries.HasDegreeLE (w' i) d) →
              B.cover.natDegree ≤ degreeBound p P.action (ResidueRing D) d)) := by
  let m : Motion P h := {
    substitution := a
    hom := τ
    constantCoeff_hom := hτ
    trivialReduction := hg
    coordinates_isTate := ht
    ratio := Unitriangular.map τ.toRingHom P.basisChange / f
    constantCoeff_ratio := by
      have e : constantCoeff.toRingHom.comp τ.toRingHom = RingHom.id D :=
        RingHom.ext hτ
      rw [map_div, f0, ← Unitriangular.map_comp, e, Unitriangular.map_id, div_eq_mul_inv, mul_inv_cancel]
    norm_ratio_le_one := hv
    frame_mem := by rw [inv_div, div_mul_cancel]; exact ft
  }
  refine ⟨m.reducedCoordinates_mem_polynomialSubring, fun hΔ => ?_⟩
  obtain ⟨_, hx⟩ := h.exists_orthonormalPBasis
  obtain ⟨b₀, e, he0, hs, hp, hd⟩ :=
    Decimation.exists_stabilizer_factor (U := P.action) (w := residue ∘ P.data)
      (A := a.reduction) hx.residue hΔ m.reducedCoordinates_mem_polynomialSubring
  obtain ⟨b, rfl⟩ := AdditiveSubstitution.Integral.exists_reduction b₀
  rw [← AdditiveSubstitution.Integral.reduction_trans] at hp
  obtain ⟨hdτ, htτ, hpv⟩ := m.changeRatio (a.trans b) (a.tateSubring_le_trans b) e he0 hs hp
  refine ⟨hdτ, a.trans b, htτ, hpv, fun d ha => ?_⟩
  rw [show a.trans b = b by rw [ha, AdditiveSubstitution.Integral.id_trans], ← b.natDegree_cover_reduction]
  exact hd d (by rw [ha, AdditiveSubstitution.Integral.reduction_id])

end OAI.AlgebraicGeometry.Resolution.Arcs
end
-- <<< OAI.AlgebraicGeometry.Resolution.Arcs.FrameRatioCriterion


-- >>> OAI.AlgebraicGeometry.Resolution.Arcs.EmbeddingBound
section
/-!
# A uniform bound for groups of marked automorphisms

Suppose a finite Galois-stable group of marked automorphisms has integral
ratios for a Cartier frame and distinct residue labels at a given element.
`MarkedEmbedding.card_le_degreeBound` bounds its order independently of the
unramified level.

Averaging interpolates the group after a separable additive substitution of degree
equal to the group order. Applied to the change of frame, interpolation gives a formal
group homomorphism with bounded-degree polynomial action. The frame ratio criterion
produces a substitution of bounded degree. Interpolation of a scalar separating the
automorphisms shows that this degree is at least the group order.
-/

noncomputable section

namespace OAI.AlgebraicGeometry.Resolution.Arcs.MarkedEmbedding

open OAI.RingTheory.Frobenius OAI.RingTheory OAI.LinearAlgebra
open OAI.Analysis.Nonarchimedean Unramified Decimation

universe u

section

/-!
## Interpolation of a formal additive homomorphism

Suppose an upper triangular series becomes polynomial (call this polynomial matrix `A`)
after a separable additive reparametrization `f`. We can prove a formal group law
by checking the law for `A` on a grid. We can also pass degree bounds on polynomial
observables from `A` to the series, dividing by the degree of `f`.
-/

section

variable {k : Type u} [Field k] {K R : Type*} [Field K] [CommRing R] [IsDomain R]
  {n : ℕ} {H : Type*} [Finite H]

section
open Polynomial

/-- Equality testing by interpolation in the extension field. -/
private theorem eq_poly (φ : k →+* K) {t : H → K} (ht : Function.Injective t) {F G : k[X]}
    (hf : F.natDegree < Nat.card H) (hg : G.natDegree < Nat.card H)
    (h : ∀ i, F.eval₂ φ (t i) = G.eval₂ φ (t i)) : F = G := by
  cases nonempty_fintype H
  refine map_injective φ φ.injective (eq_of_natDegree_lt_card_of_eval_eq _ _ ht ?_ ?_)
  · simpa only [eval_map]
  · rw [← Nat.card_eq_fintype_card]
    exact max_lt (natDegree_map_le.trans_lt hf) (natDegree_map_le.trans_lt hg)

/-- Interpolate in one variable at a time to extend a separated identity
from a grid of points. -/
private theorem grid (φ : k →+* R) {t : H → R} (ht : Function.Injective t)
    {P : k[X]} {I : Type*} [Fintype I] (L M : I → k[X])
    (dp : P.natDegree < Nat.card H)
    (dl : ∀ i, (L i).natDegree < Nat.card H) (dm : ∀ i, (M i).natDegree < Nat.card H)
    (h : ∀ a b, P.eval₂ φ (t a + t b) = ∑ i, (L i).eval₂ φ (t a) * (M i).eval₂ φ (t b))
    (x y : R) :
    P.eval₂ φ (x + y) = ∑ i, (L i).eval₂ φ x * (M i).eval₂ φ y := by
  cases nonempty_fintype H
  have extendOne (L : I → k[X]) (d : ∀ i, (L i).natDegree < Nat.card H) (c : I → R) (y : R)
      (e : ∀ a, P.eval₂ φ (t a + y) = ∑ i, (L i).eval₂ φ (t a) * c i) (x : R) :
      P.eval₂ φ (x + y) = ∑ i, (L i).eval₂ φ x * c i := by
    suffices taylor y (P.map φ) = ∑ i, (L i).map φ * C (c i) by
      simpa [taylor_apply, eval_map, eval_finsetSum] using congrArg (eval x) this
    refine eq_of_natDegree_lt_card_of_eval_eq _ _ ht ?_ ?_
    · simpa [taylor_apply, eval_map, eval_finsetSum]
    rw [← Nat.card_eq_fintype_card, natDegree_taylor, max_lt_iff]
    refine ⟨natDegree_map_le.trans_lt dp, ?_⟩
    refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ ?_) (Nat.pred_lt (by omega))
    intro i _
    exact (natDegree_mul_C_le _ _).trans (natDegree_map_le.trans (Nat.le_pred_of_lt (d i)))
  refine extendOne L dl _ y (fun a => ?_) x
  rw [add_comm]
  have e := extendOne M dm (fun i => (L i).eval₂ φ (t a)) (t a)
    (fun b => by rw [add_comm, h]; simp only [mul_comm]) y
  simpa only [mul_comm] using e

end

open PowerSeries OAI.RingTheory.PowerSeries
open scoped Polynomial
open Polynomial (hom_eval₂ eval₂RingHom)

variable {p : ℕ} [Fact p.Prime] [CharP k p] {f : k[X]}

/-- If the series is additive after applying a separable additive polynomial, it
was already additive (the error term is a root of the polynomial). -/
private theorem series_translate_additive (hf : IsAdditivePolynomial p f) (hf1 : f.coeff 1 ≠ 0)
    {b : k⟦X⟧} (h0 : constantCoeff b = 0)
    (he : translate (f.eval₂ C b) = map C (f.eval₂ C b) + C (f.eval₂ C b)) :
    translate b = map C b + C b := by
  let z := translate b - (map C b + C b)
  have tr : translate.comp C = C.comp (C (R := k)) := RingHom.ext fun _ => translate_C _
  have mp : (map C).comp C = C.comp (C (R := k)) := RingHom.ext fun x => map_C C x
  have hz : f.eval₂ (C.comp C) z = 0 := by
    rw [hom_eval₂, hom_eval₂, hom_eval₂, tr, mp] at he
    apply add_right_cancel (b := f.eval₂ (C.comp C) (map C b + C b))
    rw [← hf.eval₂_add, sub_add_cancel, he, zero_add, hf.eval₂_add]
  obtain ⟨g, rfl⟩ := Polynomial.X_dvd_iff.mpr hf.coeff_zero
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_X] at hz
  rcases mul_eq_zero.mp hz with h|h
  · exact sub_eq_zero.mp h
  exfalso
  have e := congrArg constantCoeff h
  rw [map_zero, hom_eval₂, show constantCoeff z = 0 by simp [z, h0],
      Polynomial.eval₂_at_zero] at e
  simp at e
  exact hf1 (by simpa using e)

/-- Interpolating the group law. We work with the inverse series; thus the
order of factors on the right in `h` (reversed). -/
private theorem formalHom (hf : IsAdditivePolynomial p f) (hf1 : f.coeff 1 ≠ 0)
    {v : Unitriangular n k⟦X⟧} {A : Unitriangular n k[X]}
    (he : ∀ i j, reparam f (v⁻¹ i j) = (A i j : k⟦X⟧))
    (hd : ∀ i j, (A i j).natDegree < Nat.card H)
    (φ : k →+* K) {t : H → K} (ht : Function.Injective t)
    (h : ∀ a b, Unitriangular.map (eval₂RingHom φ (t a + t b)) A =
      Unitriangular.map (eval₂RingHom φ (t b)) A * Unitriangular.map (eval₂RingHom φ (t a)) A) :
    FormalAdditiveHom v := by
  let z := compInverse (f : k⟦X⟧)
  have hz : constantCoeff z = 0 := constantCoeff_compInverse _
  have h0 : constantCoeff (f : k⟦X⟧) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe, hf.coeff_zero]
  have hu : IsUnit (coeff 1 (f : k⟦X⟧)) := by
    rwa [Polynomial.coeff_coe, isUnit_iff_ne_zero]
  have e : f.eval₂ C z = X :=
    (reparam_coe hz f).symm.trans (reparam_compInverse_right h0 hu)
  have trz := series_translate_additive hf hf1 hz (by rw [e, translate_X, map_X])
  have ev (i j) : v⁻¹ i j = (A i j).eval₂ C z := by
    rw [← reparam_compInverse_leftInverse h0 hu (v⁻¹ i j), he]
    exact reparam_coe hz _
  -- We have v⁻¹ = A(z) with z additive, so we're reduced to checking the
  -- group law for A evaluated in k⟦X⟧⟦X⟧.
  apply inv_injective
  rw [mul_inv_rev, ← map_inv, ← map_inv, ← map_inv]
  apply Unitriangular.ext
  intro i j
  rw [Unitriangular.mul_apply]
  have tr : translate.comp C = C.comp (C (R := k)) := RingHom.ext fun _ => translate_C _
  have mp : (map C).comp C = C.comp (C (R := k)) := RingHom.ext fun x => map_C C x
  simp only [Unitriangular.map_apply, ev, hom_eval₂, tr, mp]
  rw [trz, add_comm]
  -- We can check this over K, so that we have enough points to interpolate.
  let ι := C.comp (C (R := K))
  apply map_injective _ (map_injective _ φ.injective)
  have comm : (map (map φ)).comp (C.comp C) = ι.comp φ := RingHom.ext (by simp [ι])
  simp only [map_sum, map_mul, hom_eval₂, comm, map_add]
  refine grid _ (ι.injective.comp ht) (A i) (fun r => A r j)
    (hd _ _) (hd i) (fun r => hd _ _) ?_ _ _
  intro a b
  have e' := h b a
  rw [add_comm] at e'
  have e'' := congrArg (fun m : Unitriangular n K => ι (m i j)) e'
  simpa only [Unitriangular.mul_apply, Unitriangular.map_apply, Polynomial.coe_eval₂RingHom,
    map_sum, map_mul,
    hom_eval₂, map_add, Function.comp_apply] using e''

private theorem coeComp (F G : k[X]) :
    (F.comp G : k⟦X⟧) = F.eval₂ C G := by
  rw [← Polynomial.eval₂_C_X_eq_coe, Polynomial.eval₂_comp, Polynomial.eval₂_C_X_eq_coe]

/-- A degree bound on polynomial observables obtained from the action. -/
private theorem degree_act (hf : constantCoeff (f : k⟦X⟧) = 0) (hp : 0 < f.natDegree)
    {v : Unitriangular n k⟦X⟧} {A : Unitriangular n k[X]}
    (he : ∀ i j, reparam f (v i j) = (A i j : k⟦X⟧))
    (hd : ∀ i j, (A i j).natDegree < f.natDegree)
    {ι : Type} [Fintype ι] {w : ι → k} (U : FrameAction n ι) {i : ι}
    (hi : IsPolynomial (U.act v (C ∘ w) i)) :
    HasDegreeLE (U.act v (C ∘ w) i) U.degree := by
  obtain ⟨P, hP⟩ := hi
  rw [← hP, hasDegreeLE_coe]
  apply Nat.le_of_mul_le_mul_right _ hp
  have e : P.comp f = U.act A (Polynomial.C ∘ w) i := by
    apply Polynomial.coe_injective k
    rw [coeComp]
    change Polynomial.aeval _ P = Polynomial.coeToPowerSeries.ringHom _
    rw [← reparam_coe hf, hP, U.map_act_apply, U.map_act_apply]
    congr 1
    · exact Unitriangular.ext he
    · funext j
      simp
  rw [← Polynomial.natDegree_comp, e]
  exact U.degree_act (.of_entry fun i j => (hd i j).le) (fun _ => by simp) i

/-- A series becoming the coordinate after `f` requires substitution degree at least
the degree of `f` to become polynomial. This will ultimately control the
number of interpolation points. -/
private theorem le_substitution_degree (hf : constantCoeff (f : k⟦X⟧) = 0)
    (hf1 : f.coeff 1 ≠ 0) {z : k⟦X⟧} (hz : reparam f z = X)
    {A : AdditiveSubstitution p k} (h : z ∈ A.polynomialSubring) : f.natDegree ≤ A.cover.natDegree := by
  obtain ⟨P, hp⟩ := (A.mem_polynomialSubring_iff _).mp h
  have eq : f.eval₂ C z = X := by
    apply reparam_injective hf
    · rwa [Polynomial.coeff_coe, isUnit_iff_ne_zero]
    have hc : (reparam (f : k⟦X⟧)).comp C = C := RingHom.ext (by simp)
    rw [hom_eval₂, hc, hz, Polynomial.eval₂_C_X_eq_coe, reparam_X hf]
  let φ := iterateFrobenius k p A.twist
  have e : (f.map φ).comp P = A.cover := by
    have h' : C.comp φ = A.twistedMap.comp C := RingHom.ext (by simp [φ, iterateFrobenius_def])
    apply Polynomial.coe_injective k
    rw [coeComp, hp, Polynomial.eval₂_map, h', ← hom_eval₂, eq, A.twistedMap_X]
  apply Nat.le_of_dvd A.natDegree_cover_pos
  rw [← e, Polynomial.natDegree_comp, Polynomial.natDegree_map_eq_of_injective φ.injective]
  exact dvd_mul_right ..

end

/-! ## Interpolation on averaging outputs -/

open BoundedSeries

variable {Z : Type u} [NormedField Z] [IsUltrametricDist Z]
  {p n : ℕ} {M D : Subfield Z}

/-- The change in a frame matrix under the automorphism `σ`. -/
private def jump (g : Unitriangular n M) (σ : M ≃+* M) : Unitriangular n M :=
  Unitriangular.map σ.toRingHom g / g

/-- The jumps are a cocycle, so the reduced jumps form an anti-homomorphism. -/
private theorem reduction_jump_mul {g : Unitriangular n M} {σ η : M ≃+* M} {Y : Set Z}
    (hd : σ ∈ automorphisms Y M)
    (hσ : ‖jump g σ‖ ≤ 1) (hη : ‖jump g η‖ ≤ 1) :
    (jump g (σ * η)).reduction = (jump g η).reduction * (jump g σ).reduction := by
  have cocycle : jump g (σ * η) = Unitriangular.map σ.toRingHom (jump g η) * jump g σ := by
    unfold jump
    rw [map_div, div_mul_div_cancel]
    rfl
  have hn (i j) : ‖σ ((jump g η) i j)‖ ≤ 1 := by
    rw [automorphisms.norm hd]
    exact Unitriangular.norm_le_one_iff.mp hη i j
  rw [cocycle, Unitriangular.reduction_mul (Unitriangular.norm_le_one_iff.mpr hn) hσ]
  have e : (Unitriangular.map σ.toRingHom (jump g η)).reduction = (jump g η).reduction := by
    obtain ⟨c, hc, h⟩ := hd.1
    apply Unitriangular.ext
    intro i j
    have hx := Unitriangular.norm_le_one_iff.mp hη i j
    exact (Reduction.residue_eq_residue (hn i j) hx).mpr ((h _).trans_lt
      ((mul_le_of_le_one_right hc.1.le hx).trans_lt hc.2))
  rw [e]

variable [Fact (D ≤ M)] {H : Subgroup (M ≃+* M)} {a : D}
  (A : Averaging p H a)

private theorem mean_one : A.mean 1 = 1 := by rw [A.mean_eq_shift_of_fixed _ (by simp), map_one]

/-- The entrywise average of a unitriangular frame matrix. -/
private def mean (g : Unitriangular n D) : Unitriangular n (BoundedSeries D) where
  toMatrix := g.toMatrix.map A.mean
  diag_one i := by rw [Matrix.map_apply, g.diag_one, mean_one]
  below_diag_zero h := by
    rw [Matrix.map_apply, g.below_diag_zero h, A.mean_eq_shift_of_fixed _ (by simp), map_zero]

/-- Ratio tracking the effect of a shift with trivial reduction on the frame. -/
private def ratio (g : Unitriangular n D) : Unitriangular n (BoundedSeries D) :=
  Unitriangular.map A.shift.toRingHom g / mean A g

/-- The induced inclusion of residue fields. -/
private abbrev embed : ResidueRing D →+* ResidueRing M := ResidueRing.map (ContractiveHom.algebraMap D M)

/-- The averaging property applied to the entries of the inverse ratio.
Reparametrizing their reductions realizes the low-degree polynomial
interpolation of reduced jumps at the nodes. -/
private theorem interpolate (g : Unitriangular n D)
    (hg : ∀ σ ∈ H, ‖jump (Unitriangular.map (algebraMap D M) g) σ‖ ≤ 1) :
    ‖ratio A g‖ ≤ 1 ∧
    ∃ R : Unitriangular n (Polynomial (ResidueRing D)),
      (∀ i j, PowerSeries.reparam A.cover ((ratio A g).reduceCoeff⁻¹ i j) = R i j) ∧
      (∀ i j, (R i j).natDegree < Nat.card H) ∧
      ∀ σ : H, Unitriangular.map (Polynomial.eval₂RingHom embed (A.residueLabel σ)) R =
        (jump (Unitriangular.map (algebraMap D M) g) σ.val).reduction := by
  let h := (ratio A g)⁻¹
  let v := Unitriangular.map (PowerSeries.reparam A.cover) h.reduceCoeff
  let r (σ : H) := jump (Unitriangular.map (algebraMap D M) g) σ.val
  have aux (i j) : ‖h i j‖ ≤ 1 ∧ ∃ P : Polynomial (ResidueRing D),
      P.natDegree < Nat.card H ∧ v i j = P ∧
      ∀ σ, P.eval₂ embed (A.residueLabel σ) = (r σ).reduction i j := by
    have he : (∑ k, A.mean (g i k) * A.shift (g⁻¹ k j)) = h i j := by
      dsimp only [h, ratio]
      rw [inv_div, div_eq_mul_inv, ← map_inv]
      rfl
    have rz (σ : H) : (∑ k, σ.val (algebraMap D M (g i k)) *
        algebraMap D M (g⁻¹ k j)) = r σ i j := by
      dsimp only [r, jump]
      rw [div_eq_mul_inv, ← map_inv]
      rfl
    have hp := A.interpolation (g i) (fun k => g⁻¹ k j)
    simp only [rz, he, Polynomial.eval_map] at hp
    exact hp fun σ => Unitriangular.norm_le_one_iff.mp (hg _ σ.prop) i j
  have hn : ‖ratio A g‖ ≤ 1 := by
    rw [← Unitriangular.norm_inv]
    exact Unitriangular.norm_le_one_iff.mpr fun i j => (aux i j).1
  choose P hp hv he using fun i j => (aux i j).2
  let R : Unitriangular n (Polynomial (ResidueRing D)) := {
    toMatrix := Matrix.of P
    diag_one i := Polynomial.coe_injective _ (by rw [Matrix.of_apply, ← hv, Unitriangular.diag_one,
      Polynomial.coe_one])
    below_diag_zero h' := Polynomial.coe_injective _ (by rw [Matrix.of_apply, ← hv, v.below_diag_zero h',
      Polynomial.coe_zero])
  }
  rw [← Unitriangular.reduceCoeff_inv hn]
  exact ⟨hn, R, hv, hp, fun σ => Unitriangular.ext (fun i j => he i j σ)⟩

variable [Finite H]

/-- Scalar interpolation: the averaged jump of the separating element,
after reduction and reparametrization, must be exactly `X` as it is `X`
on the nodes. -/
private theorem interpolate_scalar (hh : 1 < Nat.card H)
    (ha : ∀ σ ∈ H, σ ≠ 1 → ‖σ (algebraMap D M a) - algebraMap D M a‖ = 1) :
    PowerSeries.reparam A.cover (reduceCoeff (A.mean a - A.shift a)) = PowerSeries.X := by
  have hi := A.interpolation ![a, 1] ![1, -a]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_one, map_neg,
    mean_one, one_mul, mul_one, ← sub_eq_add_neg, ← A.residueLabel_eq, Polynomial.eval_map] at hi
  obtain ⟨-, P, hd, he, hp⟩ := hi (fun σ => by
    by_cases h : σ.val = 1
    · simp [h]
    · exact (ha _ σ.prop h).le)
  have e : P = Polynomial.X := eq_poly embed A.residueLabel_injective hd
    (by rwa [Polynomial.natDegree_X]) (fun σ => by rw [hp, Polynomial.eval₂_X])
  rw [he, e, Polynomial.coe_X]

variable [Fact p.Prime] [CharP Z p] [IsAlgClosed Z] [CompleteSpace Z]
  {s : DefectField p n Z} {ι : Type} [Finite ι] {X : ι → Z}

/-! ## Conclusion -/

include A in
private theorem card_le_of_interpolation (h : s.CompleteCoordinateBasis X D) (P : CartierFrame s X D)
    (hd : H ≤ automorphisms (s.coordinateRing X) M)
    (hg : ∀ σ ∈ H, ‖jump (Unitriangular.map (algebraMap D M) P.basisChange) σ‖ ≤ 1)
    (ha : ∀ σ ∈ H, σ ≠ 1 → ‖σ (algebraMap D M a) - algebraMap D M a‖ = 1) :
    Nat.card H ≤ Decimation.degreeBound p P.action (ResidueRing D) P.action.degree := by
  let v := (ratio A P.basisChange).reduceCoeff
  have h0 : PowerSeries.constantCoeff (A.cover : PowerSeries (ResidueRing D)) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
      A.isAdditive.coeff_zero]
  -- Interpolate, obtaining `FormalAdditiveHom v`.
  obtain ⟨hn, R, he, hdeg, eval⟩ := interpolate A P.basisChange hg
  have hom : FormalAdditiveHom v := by
    refine formalHom A.isAdditive A.linear_ne_zero he hdeg embed A.residueLabel_injective (fun σ η => ?_)
    rw [← A.residueLabel_mul, eval, eval, eval]
    exact reduction_jump_mul (hd σ.prop) (hg _ σ.prop) (hg _ η.prop)
  -- Apply the frame ratio criterion to the shift and the mean.
  have ht (i) : (A.shift ⟨X i, h.mem i⟩).IsTate := by
    rw [← A.mean_eq_shift_of_fixed ⟨X i, h.mem i⟩ (fun σ => (hd σ.prop).2 _ (s.mem_coordinateRing X i))]
    exact A.isTate_mean _
  obtain ⟨poly, criterion⟩ := P.dist_lt_one_and_exists_tate_substitution h _ A.constantCoeff_shift
    (HasTrivialReduction.of_dist_lt_one A.dist_shift_lt_one) ht
    (AdditiveSubstitution.Integral.id p D)
    (mean A P.basisChange) (Unitriangular.ext fun _ _ => A.constantCoeff_mean _)
      (fun _ _ => AdditiveSubstitution.Integral.mem_tateSubring _ (A.isTate_mean _)) hn
  have delta : PolynomialTranslationRatio (Unitriangular.map
    (AdditiveSubstitution.Integral.id p D).reduction.twistedMap v) := by
    have e : Unitriangular.map (AdditiveSubstitution.Integral.id p D).reduction.twistedMap v = v :=
      Unitriangular.ext fun i j => by simp
    exact e.symm ▸ hom.polynomialTranslationRatio
  obtain ⟨-, B, tate, -, bound⟩ := criterion delta
  refine le_trans ?_ (bound _ rfl hom fun i => ?_)
  · -- The substitution degree bounds the order by scalar interpolation.
    rcases le_or_gt (Nat.card H) 1 with hle | hlt
    · exact hle.trans B.toAdditiveSubstitution.natDegree_cover_pos
    have htate := B.tateSubring.sub_mem (B.mem_tateSubring (A.isTate_mean a)) (tate a)
    rw [← B.natDegree_cover_reduction, ← A.degree_eq_card]
    exact le_substitution_degree h0 A.linear_ne_zero (interpolate_scalar A hlt ha)
      (B.reduceCoeff_mem_polynomialSubring htate)
  · -- Required degree bound follows from interpolation and polynomiality.
    apply degree_act h0 (Polynomial.le_natDegree_of_ne_zero A.linear_ne_zero) he (by rwa [A.degree_eq_card])
    rw [AdditiveSubstitution.Integral.reduction_id, AdditiveSubstitution.polynomialSubring_id] at poly
    exact poly i

end

/-- A Cartier frame bounds the order of any finite Galois-stable group of marked
automorphisms with integral frame ratios and distinct residue labels at `a`.
The upper bound depends only on the frame, uniformly in the unramified level. -/
theorem card_le_degreeBound {p n : ℕ} [Fact p.Prime] {Z : Type u}
    [NormedField Z] [IsUltrametricDist Z] [CharP Z p] [IsAlgClosed Z] [CompleteSpace Z]
    {s : DefectField p n Z} {ι : Type} [Finite ι] {X : ι → Z} {D : Subfield Z}
    (h : s.CompleteCoordinateBasis X D) (P : CartierFrame s X D)
    (M : Subfield Z) [Fact (D ≤ M)] (hM : IsLevel D M)
    (H : Subgroup (M ≃+* M)) [Finite H] (hs : IsGaloisStable D H)
    (hd : H ≤ automorphisms (s.coordinateRing X) M)
    (hg : ∀ σ ∈ H, let g := Unitriangular.map (algebraMap D M) P.basisChange;
      ‖Unitriangular.map σ.toRingHom g / g‖ ≤ 1)
    (a : D) (ha : ∀ σ ∈ H, σ ≠ 1 → ‖σ (algebraMap D M a) - algebraMap D M a‖ = 1) :
    Nat.card H ≤ Decimation.degreeBound p P.action (ResidueRing D) P.action.degree := by
  obtain ⟨A⟩ := exists_averaging h hM hs hd a ha
  exact card_le_of_interpolation A h P hd hg ha

end OAI.AlgebraicGeometry.Resolution.Arcs.MarkedEmbedding
end
-- <<< OAI.AlgebraicGeometry.Resolution.Arcs.EmbeddingBound
