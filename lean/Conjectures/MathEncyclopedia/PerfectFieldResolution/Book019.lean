import Mathlib.Algebra.BigOperators.WithTop
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.EssentialFiniteness
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Topology.MetricSpace.Contracting
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book001
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book002
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book003
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book005
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book006
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book010
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book011
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book012
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book013
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book016
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book017
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book018

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI, openai/math (https://github.com/openai/math).
-- Modules combined and updated for version 4.36.0 and Mathlib.


-- >>> OAI.RingTheory.Frobenius.SeriesLift
section
/-!
# Lifting a p-basis to formal series

The values of a ring map into formal series are determined by its constant term
and the lifted coordinates of a p-basis. The basis may be infinite, since at
any fixed order only finitely many coordinates affect a given element.
The first nonzero difference between lifts is computed by part derivatives.
-/

section
noncomputable section

namespace OAI.RingTheory.Frobenius

section Dependence

universe v

variable {p : ℕ} {ι R S : Type*} [CommRing R] [CommRing S] {x : ι → R}
open OAI.RingTheory.Frobenius.PBasis Finset

namespace PSpans

variable [Fact p.Prime] [CharP R p] (hx : PSpans p x)

open scoped Classical in
/-- Finite list of coordinates needed to express r over `(p^n)`th powers. -/
def coordinates (r : R) (n : ℕ) : Finset ι :=
  (hx.pow n r).choose.support.biUnion fun e => e.val.support

/-- To determine a ring map on r, its values on `(p^n)`th powers and on the
coordinates `deps hx r n` suffice. -/
theorem eq_of_coordinates (r : R) (n : ℕ) (f g : R →+* S)
    (hh : ∀ a, f (a ^ (p ^ n)) = g (a ^ (p ^ n)))
    (he : ∀ i ∈ hx.coordinates r n, f (x i) = g (x i)) :
    f r = g r := by
  classical
  let c := (hx.pow n r).choose
  have repr : PBasis.pExpansion _ x c = r := (hx.pow n r).choose_spec
  rw [← repr]
  simp only [PBasis.pExpansion, map_finsuppSum]
  refine sum_congr rfl fun e hec => ?_
  beta_reduce
  rw [map_mul, map_mul, hh, PBasis.map_powMonomial, PBasis.map_powMonomial]
  exact congrArg _ (PBasis.powMonomial_congr fun i hi => he i (mem_biUnion.mpr ⟨e, hec, hi⟩))

theorem sub_mem_of_coordinates (r : R) (n : ℕ) (f g : R →+* S) (I : Ideal S)
    (h : ∀ a, (f a - g a) ^ (p ^ n) ∈ I)
    (he : ∀ i ∈ hx.coordinates r n, f (x i) - g (x i) ∈ I) :
    f r - g r ∈ I := by
  cases subsingleton_or_nontrivial S
  · rw [Subsingleton.elim (f r - g r) 0]
    exact zero_mem _
  have : CharP S p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr
    (by rw [← map_natCast f, CharP.cast_eq_zero, map_zero])
  let q := Ideal.Quotient.mk I
  refine Ideal.Quotient.eq.mp
    (hx.eq_of_coordinates r n (q.comp f) (q.comp g) ?_ fun i hi => Ideal.Quotient.eq.mpr (he i hi))
  intro a
  rw [RingHom.comp_apply, RingHom.comp_apply, map_pow f, map_pow g]
  apply Ideal.Quotient.eq.mpr
  rw [← sub_pow_char_pow]
  exact h a

theorem sub_mem_pow_of_coordinates (r : R) (n : ℕ) (f g : R →+* S) (I : Ideal S)
    (h : ∀ a, f a - g a ∈ I)
    (he : ∀ i ∈ hx.coordinates r n, f (x i) - g (x i) ∈ I ^ n) :
    f r - g r ∈ I ^ n :=
  hx.sub_mem_of_coordinates r n f g (I ^ n)
    (fun a => Ideal.pow_le_pow_right (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
      (Ideal.pow_mem_pow (h a) _))
    he

end PSpans

namespace PBasis

variable [Fact p.Prime] [CharP R p]

/-- Agreement modulo a power of the ideal on finitely many coordinates suffices
for agreement on a chosen element, provided the maps agree modulo the ideal. -/
theorem exists_finite_coordinates (hx : PBasis p x) (r : R) (n : ℕ) :
    ∃ s : Finset ι, ∀ (S : Type v) [CommRing S] (f g : R →+* S) (I : Ideal S),
      (∀ a, f a - g a ∈ I) →
      (∀ i ∈ s, f (x i) - g (x i) ∈ I ^ n) →
      f r - g r ∈ I ^ n :=
  ⟨_, fun _ _ => hx.spans.sub_mem_pow_of_coordinates r n⟩

/-- For a nilpotent ideal the finite-coordinate test gives equality of the images. -/
theorem exists_finite_coordinates_of_nilpotent (hx : PBasis p x) (r : R) (n : ℕ) :
    ∃ s : Finset ι, ∀ (S : Type v) [CommRing S] (f g : R →+* S) (I : Ideal S),
      I ^ n = ⊥ →
      (∀ a, f a - g a ∈ I) →
      (∀ i ∈ s, f (x i) = g (x i)) →
      f r = g r := by
  obtain ⟨s, hs⟩ := exists_finite_coordinates.{v} hx r n
  refine ⟨s, fun S _ f g I hI h => ?_⟩
  simpa only [hI, Ideal.mem_bot, sub_eq_zero] using hs S f g I h

end PBasis

end Dependence

/-!
## Series-valued maps on a ring with p-basis

Lifts into series are parametrized by the lifted coordinate values
(`PBasis.existsUnique_mvSeriesLift` and `PBasis.existsUnique_seriesLift`).
We define the absolute Taylor series map `PBasis.taylor`.
-/

section Lifting

variable {p : ℕ} {ι R A : Type*} [CommRing R] [CommRing A]
variable [Fact p.Prime] [CharP R p] {x : ι → R}

section Mv

open MvPowerSeries

variable {σ : Type*}

theorem PSpans.mvSeries_coeff_eq_of_coordinates (hx : PSpans p x)
    {f g : R →+* MvPowerSeries σ A} (hc : ∀ r, constantCoeff (f r) = constantCoeff (g r))
    (n : ℕ) (r : R) (he : ∀ i ∈ hx.coordinates r n, ∀ d, d.degree ≤ n →
      coeff d (f (x i)) = coeff d (g (x i))) :
    ∀ d, d.degree ≤ n → coeff d (f r) = coeff d (g r) := by
  rw [← PowerSeries.jet_eq_iff, PowerSeries.jet, Ideal.Quotient.eq]
  refine hx.sub_mem_of_coordinates r n f g _ ?_ fun i hi =>
    Ideal.Quotient.eq.mp (PowerSeries.jet_eq_iff.mpr (he i hi))
  intro a
  rw [PowerSeries.mem_jetIdeal_iff]
  exact le_trans
    (Nat.cast_le.mpr (Nat.lt_pow_self (Fact.out : 1 < p)))
    (le_order_pow_of_constantCoeff_eq_zero _ (by rw [map_sub, hc, sub_self]))

/-- Two maps agreeing to degree n on a p-spanning family and to degree zero everywhere,
agree to degree n everywhere. -/
theorem PSpans.mvSeries_coeff_ext (hx : PSpans p x)
    {f g : R →+* MvPowerSeries σ A} (hc : ∀ r, constantCoeff (f r) = constantCoeff (g r))
    (n : ℕ) (he : ∀ i d, d.degree ≤ n → coeff d (f (x i)) = coeff d (g (x i))) :
    ∀ r d, d.degree ≤ n → coeff d (f r) = coeff d (g r) := by
  exact fun r => hx.mvSeries_coeff_eq_of_coordinates hc n r fun i _ => he i

theorem PSpans.mvSeries_ext (hx : PSpans p x)
    {f g : R →+* MvPowerSeries σ A} (hc : ∀ r, constantCoeff (f r) = constantCoeff (g r))
    (he : ∀ i, f (x i) = g (x i)) : f = g := by
  ext r d
  exact hx.mvSeries_coeff_ext hc d.degree (by intros; rw [he]) r d le_rfl

section

variable (hx : PBasis p x) (f : R →+* A) (y : ι → MvPowerSeries σ A)
  (hy : ∀ i, constantCoeff (y i) = f (x i))

include hx hy in
/-- The lifting property for maps into multivariate formal power series. -/
theorem PBasis.existsUnique_mvSeriesLift :
    ∃! g : R →+* MvPowerSeries σ A, (∀ r, constantCoeff (g r) = f r) ∧ ∀ i, g (x i) = y i := by
  let D (n : ℕ) := { g : R →+* PowerSeries.Jet σ A n // ∀ i, g (x i) = PowerSeries.jet n (y i) }
  let base (n : ℕ) : R →+* PowerSeries.Jet σ A n := (PowerSeries.jet n).comp (C.comp f)
  let g₀ : D 0 :=
    ⟨base 0, fun i ↦ PowerSeries.jet_zero_eq_iff.mpr
      (by rw [RingHom.comp_apply, constantCoeff_C, hy])⟩
  have step (n : ℕ) (g : D n) :
      ∃ g' : D (n + 1), (PowerSeries.jetCut (Nat.le_succ n)).comp g'.val = g.val := by
    have hchar : (p : PowerSeries.Jet σ A (n + 1)) = 0 := by
      rw [← map_natCast (base _), CharP.cast_eq_zero, map_zero]
    have := isFrobeniusExponent_of_cast_eq_zero hchar
    obtain ⟨g', ⟨hc, he⟩, -⟩ := hx.existsUnique_lift_of_frob
      (PowerSeries.jetCut (σ := σ) (A := A) (Nat.le_succ n))
      (PowerSeries.jetCut_surjective (σ := σ) (A := A) (Nat.le_succ n))
      (PowerSeries.jetCut_succ_pow (σ := σ) (A := A) (n := n) (Fact.out : 1 < p)) g.val
      (fun i ↦ PowerSeries.jet (n + 1) (y i)) (fun i ↦ by rw [PowerSeries.jetCut_jet, g.property])
    exact ⟨⟨g', he⟩, hc⟩
  choose s hs using step
  let seq (n : ℕ) : D n := Nat.rec g₀ s n
  obtain ⟨g, hg⟩ := PowerSeries.exists_jet_ringHom (fun n ↦ (seq n).val) (fun n ↦ hs n _)
  have hc (r : R) : constantCoeff (g r) = f r := by
    rw [← constantCoeff_C (σ := σ) (f r), ← PowerSeries.jet_zero_eq_iff]
    exact hg 0 r
  have he (i : ι) : g (x i) = y i :=
    PowerSeries.jet_ext (fun n ↦ (hg n _).trans ((seq n).property i))
  refine ⟨g, ⟨hc, he⟩, ?_⟩
  rintro g' ⟨hc', he'⟩
  exact hx.spans.mvSeries_ext
    (fun r ↦ (hc' r).trans (hc r).symm) (fun i ↦ (he' i).trans (he i).symm)

/-- Lift sending `x` to `y`, into multivariate formal power series. -/
noncomputable def PBasis.mvSeriesLift : R →+* MvPowerSeries σ A :=
  (hx.existsUnique_mvSeriesLift f y hy).exists.choose

theorem PBasis.constantCoeff_mvSeriesLift (r : R) :
    constantCoeff (hx.mvSeriesLift f y hy r) = f r :=
  (hx.existsUnique_mvSeriesLift f y hy).exists.choose_spec.1 r

theorem PBasis.mvSeriesLift_x (i : ι) :
    hx.mvSeriesLift f y hy (x i) = y i :=
  (hx.existsUnique_mvSeriesLift f y hy).exists.choose_spec.2 i

end

variable (hx : PBasis p x)

/-- The absolute Taylor map. -/
noncomputable def PBasis.taylor : R →+* MvPowerSeries ι R :=
  hx.mvSeriesLift (RingHom.id _) (fun i => C (x i) + X i) (by simp)

theorem PBasis.constantCoeff_taylor (r : R) :
    constantCoeff (hx.taylor r) = r :=
  hx.constantCoeff_mvSeriesLift _ _ _ _

theorem PBasis.taylor_x (i : ι) :
    hx.taylor (x i) = C (x i) + X i :=
  hx.mvSeriesLift_x _ _ _ _

end Mv

/-- Two maps agreeing to degree n on a p-spanning family and to degree zero everywhere,
agree to degree n everywhere. -/
theorem PSpans.series_coeff_ext (hx : PSpans p x)
    {f g : R →+* PowerSeries A} (hc : ∀ r, PowerSeries.constantCoeff (f r) = PowerSeries.constantCoeff (g r))
    (n : ℕ) (he : ∀ i d, d ≤ n → PowerSeries.coeff d (f (x i)) = PowerSeries.coeff d (g (x i))) :
    ∀ r d, d ≤ n → PowerSeries.coeff d (f r) = PowerSeries.coeff d (g r) := by
  intro r d hd
  refine hx.mvSeries_coeff_ext (σ := Unit) (f := f) (g := g) hc n ?_ r (Finsupp.single () d)
    (by simpa)
  intro i e
  rw [Finsupp.unique_single e]
  intro he'
  exact he i (e default) (by simpa using he')

theorem PSpans.series_ext (hx : PSpans p x)
    {f g : R →+* PowerSeries A} (hc : ∀ r, PowerSeries.constantCoeff (f r) = PowerSeries.constantCoeff (g r))
    (he : ∀ i, f (x i) = g (x i)) : f = g :=
  hx.mvSeries_ext (σ := Unit) (f := f) (g := g) hc he

variable (hx : PBasis p x) (f : R →+* A) (y : ι → PowerSeries A)
  (hy : ∀ i, PowerSeries.constantCoeff (y i) = f (x i))

include hx hy in
/-- The lifting property for maps into formal power series. -/
theorem PBasis.existsUnique_seriesLift :
    ∃! g : R →+* PowerSeries A, (∀ r, PowerSeries.constantCoeff (g r) = f r) ∧ ∀ i, g (x i) = y i :=
  hx.existsUnique_mvSeriesLift (σ := Unit) f y hy

/-- Lift sending `x` to `y`, into formal power series. -/
noncomputable def PBasis.seriesLift : R →+* PowerSeries A :=
  hx.mvSeriesLift (σ := Unit) f y hy

theorem PBasis.constantCoeff_seriesLift (r : R) :
    PowerSeries.constantCoeff (hx.seriesLift f y hy r) = f r :=
  hx.constantCoeff_mvSeriesLift (σ := Unit) f y hy r

theorem PBasis.seriesLift_x (i : ι) :
    hx.seriesLift f y hy (x i) = y i :=
  hx.mvSeriesLift_x (σ := Unit) f y hy i

end Lifting

/-!
## Linearization of maps into series

At the first differing order, the dependence of coefficients on
coordinates is linear with part-derivative coefficients.
-/

section Linearization

open MvPowerSeries in
private lemma coeff_mul_vanish_left {σ A : Type*} [CommSemiring A] (f g : MvPowerSeries σ A)
    (d : σ →₀ ℕ) (h : ∀ e, e.degree < d.degree → coeff e f = 0) :
    coeff d (f * g) = coeff d f * constantCoeff g := by
  classical
  rw [coeff_mul, Finset.sum_eq_single_of_mem (d, 0) (by simp)]
  · rw [coeff_zero_eq_constantCoeff_apply]
  · rintro ⟨a, b⟩ hab hn
    have hab' : a + b = d := Finset.mem_antidiagonal.mp hab
    apply mul_eq_zero_of_left
    apply h
    rw [← hab', map_add]
    have hb : b ≠ 0 := by rintro rfl; simp at hab'; exact hn (by rw [hab'])
    exact Nat.lt_add_of_pos_right (Nat.pos_of_ne_zero (mt (Finsupp.degree_eq_zero_iff _).mp hb))

namespace PBasis

variable {p : ℕ} {ι R A : Type*} [CommRing R] [CommRing A]
variable [Fact p.Prime] [CharP R p] {x : ι → R} (hx : PBasis p x)

section Mv

variable {σ : Type*}

open MvPowerSeries


lemma diff_mvSeries_coeff (φ ψ : R →+* MvPowerSeries σ A) (d : σ →₀ ℕ)
    (hc : ∀ r, constantCoeff (φ r) = constantCoeff (ψ r))
    (he : ∀ i e, e.degree < d.degree → MvPowerSeries.coeff e (φ (x i)) = MvPowerSeries.coeff e (ψ (x i))) (r : R) :
    MvPowerSeries.coeff d (φ r) - MvPowerSeries.coeff d (ψ r) =
      ∑ i ∈ (hx.gradient r).support,
        constantCoeff (φ (hx.partialDeriv i r)) * (MvPowerSeries.coeff d (φ (x i)) - MvPowerSeries.coeff d (ψ (x i))) := by
  have h (a : R) : ∀ e, e.degree < d.degree → MvPowerSeries.coeff e (φ a - ψ a) = 0 := by
    intro e hed
    rw [map_sub, sub_eq_zero]
    exact hx.spans.mvSeries_coeff_ext hc e.degree
      (fun i k hk => he i k (hk.trans_lt hed)) a e le_rfl
  let : Module R A := Module.compHom A (constantCoeff.comp φ)
  let d₀ := AddMonoidHom.mk' (fun a => MvPowerSeries.coeff d (φ a) - MvPowerSeries.coeff d (ψ a)) (by
    intros
    simp only [map_add]
    rw [add_sub_add_comm])
  let D : Derivation ℤ R A := Derivation.mk' d₀.toIntLinearMap (by
    intro a b
    change MvPowerSeries.coeff d _ - MvPowerSeries.coeff d _ = constantCoeff (φ a) * (MvPowerSeries.coeff d _ - MvPowerSeries.coeff d _) +
      constantCoeff (φ b) * (MvPowerSeries.coeff d _ - MvPowerSeries.coeff d _)
    rw [map_mul φ, map_mul ψ, ← map_sub, ← map_sub, ← map_sub,
      show φ a * φ b - ψ a * ψ b = (φ b - ψ b) * φ a + (φ a - ψ a) * ψ b by
        rw [sub_mul, sub_mul, mul_comm _ (φ a), mul_comm _ (φ a), sub_add_sub_cancel],
      map_add, coeff_mul_vanish_left _ _ _ (h b), coeff_mul_vanish_left _ _ _ (h a), ← hc,
      mul_comm, mul_comm _ (constantCoeff (φ b))])
  exact hx.derivation_eq_sum D r

lemma mvSeries_coeff_single (φ : R →+* MvPowerSeries σ A) (j : σ) (r : R) :
    MvPowerSeries.coeff (Finsupp.single j 1) (φ r) =
      ∑ i ∈ (hx.gradient r).support,
        constantCoeff (φ (hx.partialDeriv i r)) * MvPowerSeries.coeff (Finsupp.single j 1) (φ (x i)) := by
  have hd : (Finsupp.single j 1 : σ →₀ ℕ) ≠ 0 := by simp
  have he (a : R) (e : σ →₀ ℕ) (he : e.degree < (Finsupp.single j 1).degree) :
      MvPowerSeries.coeff e (φ a) = MvPowerSeries.coeff e (C (constantCoeff (φ a))) := by
    simp [Finsupp.degree_eq_zero_iff] at he
    rw [he, coeff_zero_C, coeff_zero_eq_constantCoeff_apply]
  simpa only [RingHom.comp_apply, coeff_C_of_ne_zero hd, sub_zero] using
    hx.diff_mvSeries_coeff φ (C.comp (constantCoeff.comp φ)) (Finsupp.single j 1)
      (fun a => (constantCoeff_C _).symm) (fun i => he (x i)) r

lemma coeff_taylor_single (j : ι) (r : R) :
    MvPowerSeries.coeff (Finsupp.single j 1) (hx.taylor r) = hx.partialDeriv j r := by
  classical
  have hd : (Finsupp.single j 1 : ι →₀ ℕ) ≠ 0 := by simp
  rw [hx.mvSeries_coeff_single]
  simp_rw [constantCoeff_taylor, taylor_x, map_add, coeff_C_of_ne_zero hd, zero_add,
    coeff_X, Finsupp.single_left_inj one_ne_zero, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  split
  · rfl
  · rename_i h
    exact (Finsupp.notMem_support_iff.mp h).symm

end Mv

lemma diff_series_coeff (φ ψ : R →+* PowerSeries A) (d : ℕ)
    (hc : ∀ r, PowerSeries.constantCoeff (φ r) = PowerSeries.constantCoeff (ψ r))
    (he : ∀ i e, e < d → PowerSeries.coeff e (φ (x i)) = PowerSeries.coeff e (ψ (x i))) (r : R) :
    PowerSeries.coeff d (φ r) - PowerSeries.coeff d (ψ r) =
      ∑ i ∈ (hx.gradient r).support,
        PowerSeries.constantCoeff (φ (hx.partialDeriv i r)) * (PowerSeries.coeff d (φ (x i)) - PowerSeries.coeff d (ψ (x i))) := by
  refine hx.diff_mvSeries_coeff (σ := Unit) φ ψ (Finsupp.single () d) hc ?_ r
  intro i e
  rw [Finsupp.unique_single e]
  intro h
  exact he i (e default) (by simpa using h)

lemma series_coeff_one (φ : R →+* PowerSeries A) (r : R) :
    PowerSeries.coeff 1 (φ r) =
      ∑ i ∈ (hx.gradient r).support,
        PowerSeries.constantCoeff (φ (hx.partialDeriv i r)) * PowerSeries.coeff 1 (φ (x i)) :=
  hx.mvSeries_coeff_single (σ := Unit) φ () r

lemma coeff_one_seriesLift (f : R →+* A) (y : ι → PowerSeries A)
    (hy : ∀ i, PowerSeries.constantCoeff (y i) = f (x i)) (r : R) :
    PowerSeries.coeff 1 (hx.seriesLift f y hy r) =
      ∑ i ∈ (hx.gradient r).support, f (hx.partialDeriv i r) * PowerSeries.coeff 1 (y i) := by
  rw [hx.series_coeff_one]
  simp_rw [constantCoeff_seriesLift, seriesLift_x]

end PBasis

end Linearization

end OAI.RingTheory.Frobenius
end
-- <<< OAI.RingTheory.Frobenius.SeriesLift

-- >>> OAI.RingTheory.Frobenius.PowerSeries
section
/-!
# Lifting a homomorphism to a formal power series ring

A homomorphism into the coefficient ring lifts uniquely to multivariate power
series once the lifts of a finite p-basis are specified. The construction for
arbitrary bases in `Frobenius.SeriesLift` specializes via the equivalence of
finite tuples and finitely supported expansions. Uniqueness for p-spanning
families also shows that perfect subrings map to constant series.
-/

section

namespace OAI.RingTheory.Frobenius

section Lift

variable {p : ℕ} {ι R A : Type*} [CommRing R] [CommRing A]
variable [Finite ι] [Fact p.Prime] [CharP R p] {x : ι → R}

/-- A p-spanning family determines lifts across a kernel killed by Frobenius. -/
theorem IsPSpanning.ext_of_lift {B : Type*} [CommRing B]
    (hx : IsPSpanning p x) (π : A →+* B) (hker : ∀ a, π a = 0 → a ^ p = 0)
    {f g : R →+* A} (h : π.comp f = π.comp g)
    (he : ∀ i, f (x i) = g (x i)) :
    f = g := by
  refine hx.ringHom_ext ?_ he
  intro r
  cases subsingleton_or_nontrivial A
  · exact Subsingleton.elim ..
  have : CharP A p := by
    apply (CharP.charP_iff_prime_eq_zero Fact.out).mpr
    rw [← map_natCast f, CharP.cast_eq_zero, map_zero]
  rw [map_pow, map_pow, ← sub_eq_zero, ← sub_pow_char]
  apply hker
  rw [map_sub, sub_eq_zero]
  exact DFunLike.congr_fun h r

section Mv

open MvPowerSeries OAI.RingTheory.PowerSeries
variable {σ : Type*}

theorem IsPSpanning.jet_ext (hx : IsPSpanning p x) {n : ℕ} {f g : R →+* Jet σ A n}
    (h : (jetCut (Nat.zero_le n)).comp f = (jetCut (Nat.zero_le n)).comp g)
    (he : ∀ i, f (x i) = g (x i)) :
    f = g := by
  induction n with
  | zero =>
    ext r
    simpa only [RingHom.comp_apply, jetCut_self] using DFunLike.congr_fun h r
  | succ n ih =>
    refine hx.ext_of_lift (jetCut (σ := σ) (A := A) (Nat.le_succ n))
      (jetCut_succ_pow (σ := σ) (A := A) (n := n) (Fact.out : 1 < p)) ?_ he
    apply ih
    · ext r
      simpa only [RingHom.comp_apply, jetCut_trans] using DFunLike.congr_fun h r
    · intro i
      rw [RingHom.comp_apply, RingHom.comp_apply, he]

/-- Two maps agreeing to degree n on a p-spanning family and to degree zero everywhere,
agree to degree n everywhere. -/
theorem IsPSpanning.mvPowerSeries_coeff_ext (hx : IsPSpanning p x)
    {f g : R →+* MvPowerSeries σ A} (hc : ∀ r, constantCoeff (f r) = constantCoeff (g r))
    (n : ℕ) (he : ∀ i d, d.degree ≤ n → coeff d (f (x i)) = coeff d (g (x i))) :
    ∀ r d, d.degree ≤ n → coeff d (f r) = coeff d (g r) :=
  (pSpans_iff_finite.mpr hx).mvSeries_coeff_ext hc n he

theorem IsPSpanning.mvPowerSeries_ext (hx : IsPSpanning p x)
    {f g : R →+* MvPowerSeries σ A} (hc : ∀ r, constantCoeff (f r) = constantCoeff (g r))
    (he : ∀ i, f (x i) = g (x i)) : f = g := by
  ext r d
  exact hx.mvPowerSeries_coeff_ext hc d.degree (by intros; rw [he]) r d le_rfl

section

variable (hx : IsPBasis p x) (f : R →+* A) (y : ι → MvPowerSeries σ A)
  (hy : ∀ i, constantCoeff (y i) = f (x i))

include hx hy in
/-- The lifting property for maps into multivariate formal power series. -/
theorem IsPBasis.existsUnique_mvPowerSeriesLift :
    ∃! g : R →+* MvPowerSeries σ A, (∀ r, constantCoeff (g r) = f r) ∧ ∀ i, g (x i) = y i :=
  (pBasis_iff_finite.mpr hx).existsUnique_mvSeriesLift f y hy

/-- Lift sending `x` to `y`, into multivariate formal power series. -/
noncomputable def IsPBasis.mvPowerSeriesLift : R →+* MvPowerSeries σ A :=
  (hx.existsUnique_mvPowerSeriesLift f y hy).exists.choose

theorem IsPBasis.constantCoeff_mvPowerSeriesLift (r : R) :
    constantCoeff (hx.mvPowerSeriesLift f y hy r) = f r :=
  (hx.existsUnique_mvPowerSeriesLift f y hy).exists.choose_spec.1 r

theorem IsPBasis.mvPowerSeriesLift_x (i : ι) :
    hx.mvPowerSeriesLift f y hy (x i) = y i :=
  (hx.existsUnique_mvPowerSeriesLift f y hy).exists.choose_spec.2 i

end
end Mv

/-- Two maps agreeing to degree n on a p-spanning family and to degree zero everywhere,
agree to degree n everywhere. -/
theorem IsPSpanning.powerSeries_coeff_ext (hx : IsPSpanning p x)
    {f g : R →+* PowerSeries A} (hc : ∀ r, PowerSeries.constantCoeff (f r) = PowerSeries.constantCoeff (g r))
    (n : ℕ) (he : ∀ i d, d ≤ n → PowerSeries.coeff d (f (x i)) = PowerSeries.coeff d (g (x i))) :
    ∀ r d, d ≤ n → PowerSeries.coeff d (f r) = PowerSeries.coeff d (g r) :=
  (pSpans_iff_finite.mpr hx).series_coeff_ext hc n he

theorem IsPSpanning.powerSeries_ext (hx : IsPSpanning p x)
    {f g : R →+* PowerSeries A} (hc : ∀ r, PowerSeries.constantCoeff (f r) = PowerSeries.constantCoeff (g r))
    (he : ∀ i, f (x i) = g (x i)) : f = g :=
  hx.mvPowerSeries_ext (σ := Unit) (f := f) (g := g) hc he

variable (hx : IsPBasis p x) (f : R →+* A) (y : ι → PowerSeries A)
  (hy : ∀ i, PowerSeries.constantCoeff (y i) = f (x i))

include hx hy in
/-- The lifting property for maps into formal power series. -/
theorem IsPBasis.existsUnique_powerSeriesLift :
    ∃! g : R →+* PowerSeries A, (∀ r, PowerSeries.constantCoeff (g r) = f r) ∧ ∀ i, g (x i) = y i :=
  hx.existsUnique_mvPowerSeriesLift (σ := Unit) f y hy

/-- Lift sending `x` to `y`, into formal power series. -/
noncomputable def IsPBasis.powerSeriesLift : R →+* PowerSeries A :=
  hx.mvPowerSeriesLift (σ := Unit) f y hy

theorem IsPBasis.constantCoeff_powerSeriesLift (r : R) :
    PowerSeries.constantCoeff (hx.powerSeriesLift f y hy r) = f r :=
  hx.constantCoeff_mvPowerSeriesLift (σ := Unit) f y hy r

theorem IsPBasis.powerSeriesLift_x (i : ι) :
    hx.powerSeriesLift f y hy (x i) = y i :=
  hx.mvPowerSeriesLift_x (σ := Unit) f y hy i

end Lift

section Perfect

/-! ## Maps from perfect rings to constants -/

variable {k R S : Type*} [CommRing k] [CommRing R] [CommRing S]

open MvPowerSeries in
theorem mvPowerSeries_apply_of_perfect {ι : Type*} (p : ℕ) [Fact p.Prime] [CharP k p]
    [PerfectRing k p] (f : k →+* R) (σ : R →+* MvPowerSeries ι S) (x : k) :
    σ (f x) = C (constantCoeff (σ (f x))) := by
  classical
  have h : IsPSpanning p (Empty.elim : Empty → k) := by
    intro a
    refine ⟨Pi.single 0 ((powMulEquiv k p).symm a), ?_⟩
    rw [pSum_single, pMonomial_zero, mul_one, powMulEquiv_symm_pow_p]
  have e : σ.comp f = C.comp (constantCoeff.comp (σ.comp f)) := by
    refine h.mvPowerSeries_ext ?_ (fun i ↦ i.elim)
    simp
  exact DFunLike.congr_fun e x

theorem powerSeries_apply_of_perfect (p : ℕ) [Fact p.Prime] [CharP k p]
    [PerfectRing k p] (f : k →+* R) (σ : R →+* PowerSeries S) (x : k) :
    σ (f x) = PowerSeries.C (PowerSeries.constantCoeff (σ (f x))) :=
  mvPowerSeries_apply_of_perfect (ι := Unit) p f σ x

end Perfect

end OAI.RingTheory.Frobenius
end
-- <<< OAI.RingTheory.Frobenius.PowerSeries

-- >>> OAI.AlgebraicGeometry.Resolution.Simultaneous.FormalMotion.Rescaling
section
/-!
# Rescaling formal motions into the coordinate ring

A motion on the fraction field which is polynomial on a p-basis preserves
the coordinate ring after a nonzero rescaling of its parameter.

If `d` clears the Cartier coefficients and `b^(p-1)` clears the Taylor
coefficients on the digit monomials, scaling by `(b d²)^p` makes every
positive Taylor coefficient carry `A / d²` into `b A`. An elementary shift
in a p-basis belonging to `A` needs only the factor `d^(2p)`.
-/

open OAI.RingTheory OAI.RingTheory.Frobenius

section

namespace OAI.AlgebraicGeometry.Resolution.Simultaneous.FormalMotion

open CartierFrame

variable {k K ι : Type*} [Field k] [Field K] [Algebra k K]
variable {A : Subalgebra k K} {x : ι → K} {d : K}

/-! ## Polynomial cutoffs -/

lemma taylor_pMonomial_eq_zero [Fintype ι] {p : ℕ} (σ : FormalMotion A) {d : ℕ}
    (cut : ∀ i (j : ℕ), d < j → σ.taylor j (x i) = 0)
    (e : ι → Fin p) (j) (hj : d * (Fintype.card ι * (p - 1)) < j) :
    σ.taylor j (pMonomial x e) = 0 := by
  refine (monomial_induction (fun n f => ∀ j, d * n < j → σ.taylor j f = 0)
    x ?_ (by simpa only [mul_one] using cut) ?_ e).elim
    (fun _ hn => hn.2 j (lt_of_le_of_lt (Nat.mul_le_mul_left d hn.1) hj))
  · intro j hj
    rw [mul_zero] at hj
    simp [hj.ne']
  · intro n m f g hf hg j hj
    rw [mul_add] at hj
    rw [σ.taylor_mul]
    refine Finset.sum_eq_zero ?_
    rintro ⟨r, s⟩ hrs
    replace hrs : r + s = j := Finset.mem_antidiagonal.mp hrs
    by_cases hr : d * n < r
    · exact mul_eq_zero_of_left (hf r hr) _
    exact mul_eq_zero_of_right _ (hg s (by omega))

lemma IsShift.taylor_eq_zero_of_one_lt {σ : FormalMotion A} {i : ι} (h : σ.IsShift x i d)
    (l) (j : ℕ) (hj : 1 < j) : σ.taylor j (x l) = 0 := by
  by_cases hl : l = i
  · rw [hl, h.taylor_move (by omega), ite_eq_right hj.ne']
  exact h.taylor_fix hl (by omega)

/-- Test a uniform motion margin on a shift: the only possibly nonzero term is explicit. -/
lemma IsShift.taylor_le {σ : FormalMotion A} {i : ι}
    {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    {v : LogValuation K Γ} {c b : Γ} (h : σ.IsShift x i d)
    (bound : v d + ↑(c + b) ≤ v (x i)) (l) (j : ℕ) (hj : 0 < j) :
    v (σ.taylor j (x l)) + ↑(j • c + b) ≤ v (x l) := by
  by_cases hl : l = i
  · rw [hl, h.taylor_move hj]
    split
    · rename_i hj
      rwa [hj, one_smul]
    · simp
  simp [h.taylor_fix hl hj]

/-! ## Rescaling -/

open PowerSeries


private lemma rescale_C (q a : K) : rescale q (C a) = C a := by
  ext j
  rw [coeff_rescale, coeff_C]
  cases j <;> simp

private lemma exists_rescale_generic (σ : (FormalMotion (⊤ : Subalgebra k K))) (q : K) :
    ∃ τ : (FormalMotion (⊤ : Subalgebra k K)), ∀ f, τ.series f = rescale q (σ.series f) := by
  let m := (rescale q).comp σ.series.toRingHom
  refine ⟨⟨⟨m, ?_⟩, ?_, fun _ _ _ => trivial⟩, fun _ => rfl⟩
  · intro a
    change rescale _ (σ.series _) = _
    rw [σ.series_algebraMap, rescale_C, PowerSeries.algebraMap_apply]
  · intro f
    change constantCoeff (rescale _ (σ.series _)) = _
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_rescale]
    simp

variable [Finite ι] [Fact (ringChar k).Prime] [CharP K (ringChar k)]
variable {hx : IsPBasis (ringChar k) x} {b : K}

private lemma exists_rescale (σ : (FormalMotion (⊤ : Subalgebra k K))) (hc : IsDenominator A hx d) (md : d ∈ A)
    (mb : b ∈ A) (hb : b ≠ 0)
    (mon : ∀ (e : ι → Fin (ringChar k)) j, b ^ ((ringChar k) - 1) * σ.taylor j (pMonomial x e) ∈ A) :
    ∃ τ : FormalMotion A, ∀ f, τ.series f = rescale ((b * d ^ 2) ^ (ringChar k)) (σ.series f) := by
  let q := (b * d ^ 2) ^ (ringChar k)
  have mq : q ∈ A := pow_mem (mul_mem mb (pow_mem md _)) _
  have hp : 2 ≤ ringChar k := (Fact.out : (ringChar k).Prime).two_le
  obtain ⟨τ, scale⟩ := exists_rescale_generic σ q
  suffices ∀ j, 0 < j → ∀ f, d ^ 2 * f ∈ A → τ.taylor j f * b⁻¹ ∈ A by
    refine ⟨⟨τ.series, τ.initial, ?_⟩, scale⟩
    intro j f hf
    change τ.taylor j f ∈ A
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rwa [τ.taylor_zero]
    rw [← inv_mul_cancel_right₀ hb (τ.taylor j f)]
    exact mul_mem (this j hj f (mul_mem (pow_mem md _) hf)) mb
  intro j
  induction j using Nat.strong_induction_on with | ind j ih =>
  intro hj f hf
  let := Fintype.ofFinite (ι → Fin (ringChar k))
  rw [← hx.pSum_coeff f, pSum_eq, map_sum, Finset.sum_mul]
  refine sum_mem fun e _ => ?_
  rw [τ.taylor_mul, Finset.sum_mul]
  refine sum_mem ?_
  rintro ⟨r, s⟩ hrs
  replace hrs : r + s = j := Finset.mem_antidiagonal.mp hrs
  dsimp only
  rw [τ.taylor_apply s, scale, coeff_rescale, ← σ.taylor_apply]
  have be : b ^ ((ringChar k) - 1) * b = b ^ ringChar k := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have me := hc.sq_mul_coeff_mem md hf e
  have mem_eq {x y : K} (e : x = y) (hy : y ∈ A) : x ∈ A := e.symm ▸ hy
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · -- Positive power of q clears the denominators.
    rw [τ.taylor_zero]
    refine mem_eq ?_
      (mul_mem (pow_mem me (ringChar k))
        (mul_mem (pow_mem mq (s - 1)) (mon e s)))
    apply mul_right_cancel₀ hb
    rw [inv_mul_cancel_right₀ hb, show q ^ s = q ^ (s - 1) * q by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
    unfold q
    rw [mul_pow (d ^ 2), mul_pow b, ← be]
    ring
  · -- Recurse at a lower positive order r/(ringChar k).
    rw [τ.taylor_char_pow]
    split
    · rename_i hdiv
      have pos : 0 < r / ringChar k := Nat.div_pos (Nat.le_of_dvd hr hdiv) (by omega)
      have smaller : r / (ringChar k) < j := (Nat.div_lt_self hr hp).trans_le (by omega)
      refine mem_eq ?_
        (mul_mem (pow_mem (ih _ smaller pos _ me) (ringChar k)) (mul_mem (pow_mem mq s) (mon e s)))
      apply mul_right_cancel₀ hb
      rw [inv_mul_cancel_right₀ hb]
      conv_lhs =>
        rw [← inv_mul_cancel_right₀ hb (τ.taylor _ _), mul_pow, ← be]
      ring
    · rw [zero_mul, zero_mul]
      exact zero_mem _

variable [PerfectField k]

/-- Rescale a motion polynomial on a (ringChar k)-basis so that it preserves the coordinate ring. -/
lemma exists_rescaling (A : Subalgebra k K) [Algebra.FiniteType k A] [IsFractionRing A K]
    (hx : IsPBasis (ringChar k) x) (σ : (FormalMotion (⊤ : Subalgebra k K))) {d : ℕ}
    (cut : ∀ i (j : ℕ), d < j → σ.taylor j (x i) = 0) :
    ∃ (q : K) (τ : FormalMotion A), q ≠ 0 ∧ ∀ j f, τ.taylor j f = σ.taylor j f * q ^ j := by
  obtain ⟨a, ma, ha, hc⟩ := exists_denominator A hx
  let := Fintype.ofFinite ι
  let N := d * (Fintype.card ι * ((ringChar k) - 1))
  let F (ij : (ι → Fin (ringChar k)) × Fin (N + 1)) := σ.taylor ij.2.val (pMonomial x ij.1)
  obtain ⟨b, mb, hb, h⟩ := exists_common_denominator A (Set.finite_range F)
  have mon (e : ι → Fin (ringChar k)) j : b ^ ((ringChar k) - 1) * σ.taylor j (pMonomial x e) ∈ A := by
    by_cases hj : N < j
    · rw [σ.taylor_pMonomial_eq_zero cut e j hj, mul_zero]
      exact zero_mem _
    have hp : 2 ≤ ringChar k := (Fact.out : (ringChar k).Prime).two_le
    rw [show (ringChar k) - 1 = (ringChar k) - 2 + 1 by omega, pow_succ, mul_assoc]
    exact mul_mem (pow_mem mb _) (h _ ⟨(e, ⟨j, by omega⟩), rfl⟩)
  obtain ⟨τ, scale⟩ := exists_rescale σ hc ma mb hb mon
  refine ⟨(b * a ^ 2) ^ (ringChar k), τ, pow_ne_zero _ (mul_ne_zero hb (pow_ne_zero _ ha)), fun j f => ?_⟩
  rw [taylor_apply, scale, coeff_rescale, taylor_apply, mul_comm]

/-! ## Elementary shifts -/

private lemma exists_top_shift (hx : IsPBasis (ringChar k) x) (i : ι) (q : K) :
    ∃ σ : FormalMotion (⊤ : Subalgebra k K), σ.IsShift x i q := by
  classical
  let y l : PowerSeries K := C (x l) + if l = i then C q * X else 0
  obtain ⟨σ, ⟨ini, move⟩, _⟩ :=
    hx.existsUnique_powerSeriesLift (RingHom.id K) y (by intro l; by_cases hl : l = i <;> simp [y, hl])
  have comm (a : k) : σ (algebraMap k K a) = algebraMap k (PowerSeries K) a := by
    rw [powerSeries_apply_of_perfect (ringChar k), ini, PowerSeries.algebraMap_apply]
    rfl
  let s : FormalMotion (⊤ : Subalgebra k K) :=
    ⟨⟨σ, comm⟩, ini, fun _ _ _ => trivial⟩
  have smove l : s.series (x l) = y l := move l
  exact ⟨s, ⟨by simp [smove, y], fun l hl => by simp [smove, y, hl]⟩⟩

/-- Shifting a basis coordinate by `d^(2p) X` preserves the ring when `d`
clears the Cartier coefficients and the coordinates lie in the ring. -/
lemma exists_shift_of_denominator (hc : IsDenominator A hx d) (md : d ∈ A)
    (mx : ∀ i, x i ∈ A) (i : ι) :
    ∃ σ : FormalMotion A, σ.IsShift x i (d ^ (2 * (ringChar k))) := by
  obtain ⟨σ, h⟩ := exists_top_shift hx i 1
  let := Fintype.ofFinite ι
  have mon (e : ι → Fin (ringChar k)) : ∀ j, (1 : K) ^ ((ringChar k) - 1) * σ.taylor j (pMonomial x e) ∈ A := by
    simp only [one_pow, one_mul]
    refine (monomial_induction (fun _ f => ∀ j, σ.taylor j f ∈ A) x ?_ ?_ ?_ e).elim
      (fun _ h => h.2)
    · intro j; by_cases hj : j = 0 <;> simp [hj]
    · intro l j
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · rw [σ.taylor_zero]; exact mx _
      by_cases hl : l = i
      · rw [hl, h.taylor_move hj]
        split <;> simp
      rw [h.taylor_fix hl hj]
      exact zero_mem _
    · intro _ _ f g hf hg j
      rw [σ.taylor_mul]
      exact sum_mem fun _ _ => mul_mem (hf _) (hg _)
  obtain ⟨τ, scale⟩ := exists_rescale σ hc md (one_mem A) one_ne_zero mon
  simp only [one_mul, ← pow_mul] at scale
  refine ⟨τ, ⟨?_, ?_⟩⟩
  · rw [scale, h.move, map_one, one_mul, map_add, rescale_C, rescale_X]
  · intro l hl
    rw [scale, h.fix _ hl, rescale_C]

/-- Each coordinate of a (ringChar k)-basis admits a nonzero shift preserving the ring. -/
lemma exists_shift (A : Subalgebra k K) [Algebra.FiniteType k A] [IsFractionRing A K]
    (hx : IsPBasis (ringChar k) x) (i : ι) :
    ∃ (σ : FormalMotion A) (d : K), d ≠ 0 ∧ σ.IsShift x i d := by
  obtain ⟨σ, h⟩ := exists_top_shift hx i 1
  obtain ⟨q, τ, hq, hc⟩ := σ.exists_rescaling A hx h.taylor_eq_zero_of_one_lt
  have scale f : τ.series f = rescale q (σ.series f) := by
    ext j
    rw [coeff_rescale, ← τ.taylor_apply, ← σ.taylor_apply, hc, mul_comm]
  refine ⟨τ, q, hq, ⟨?_, ?_⟩⟩
  · rw [scale, h.move, map_one, one_mul, map_add, rescale_C, rescale_X]
  · intro l hl
    rw [scale, h.fix _ hl, rescale_C]

omit [PerfectField k] in
/-- A nonconstant motion has a nonvanishing positive Taylor order on the (ringChar k)-basis. -/
lemma exists_nonzero_taylor_on_basis (σ : FormalMotion A) (hx : IsPBasis (ringChar k) x)
    (h : ∃ j : ℕ, 0 < j ∧ ∃ f, σ.taylor j f ≠ 0) :
    ∃ (i : ι) (j : ℕ), 0 < j ∧ σ.taylor j (x i) ≠ 0 := by
  by_contra! hy
  have self : σ.series.toRingHom = C := by
    refine hx.spanning.powerSeries_ext (fun f => ?_) (fun i => ?_)
    · rw [constantCoeff_C]
      exact σ.initial _
    · ext j
      change σ.taylor j _ = _
      rw [coeff_C]
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · simp
      rw [ite_eq_right hj.ne', hy i j hj]
  obtain ⟨j, hj, f, h⟩ := h
  have cf : σ.series f = C f := DFunLike.congr_fun self f
  apply h
  rw [σ.taylor_apply, cf, coeff_C, ite_eq_right hj.ne']

omit [CharP K (ringChar k)] in
lemma isAlgebraic_of_cutoff (σ : FormalMotion A) [Algebra.FiniteType k A] [IsFractionRing A K]
    (hx : IsPBasis (ringChar k) x) {d : ℕ}
    (cut : ∀ i (j : ℕ), d < j → σ.taylor j (x i) = 0) : σ.IsAlgebraic := by
  have : Algebra.EssFiniteType A K :=
    Algebra.EssFiniteType.of_isLocalization _ (nonZeroDivisors A)
  have := Algebra.EssFiniteType.comp k A K
  exact isAlgebraic_of_adjoin x (hx.isTranscendenceBasis k).isAlgebraic (fun i => ⟨d, cut i⟩)

end OAI.AlgebraicGeometry.Resolution.Simultaneous.FormalMotion
end
-- <<< OAI.AlgebraicGeometry.Resolution.Simultaneous.FormalMotion.Rescaling


-- >>> OAI.AlgebraicGeometry.Resolution.Simultaneous.CartierFrame.Contraction
section
/-!
# Contraction of formal motions on a Cartier frame

To test a formal motion for contraction, it suffices to test it on an
orthogonal p-basis. More generally, if each Cartier term exceeds the input
value by at most `C`, a margin of `2C` in the positive Taylor orders on
the basis gives a margin of `C` throughout the field.

In particular, a bound on the gain in logarithmic volume gives a criterion
for contraction of the elementary shifts. Conversely, contracting shifts
give an upper bound on that gain. We construct the shifts using the
common denominator of a frame.
-/

open OAI.RingTheory OAI.RingTheory.Frobenius OAI.RingTheory.Dimension

namespace OAI.AlgebraicGeometry.Resolution.Simultaneous.CartierFrame

open FormalMotion

variable {k K ι Γ : Type*} [Field k] [Field K] [Algebra k K]
variable [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
variable {A : Subalgebra k K} {σ : FormalMotion A} {v : LogValuation K Γ} {c b : Γ}
variable {x : ι → K} {i : ι} {d : K} {p : ℕ}

private lemma margin_iff {x y : WithBot Γ} {a : Γ} :
    x + ↑a ≤ y ↔ x ≤ y + ↑(-a) := by
  have h : (a : WithBot Γ) ≠ ⊥ := WithBot.coe_ne_bot
  rw [← WithBot.add_le_add_iff_right (x := x) h, add_assoc, ← WithBot.coe_add,
    neg_add_cancel, WithBot.coe_zero, add_zero]

private def Margin (σ : FormalMotion A) (v : LogValuation K Γ) (c b : Γ) (f : K) : Prop :=
  ∀ j, 0 < j → σ.weight v c j f + ↑b ≤ v f

private lemma Margin.le {f : K} (hf : Margin σ v c b f) (hb : 0 ≤ b) (j : ℕ) :
    σ.weight v c j f ≤ v f := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  exact (le_add_of_nonneg_right (WithBot.coe_nonneg.mpr hb)).trans (hf j hj)

private lemma Margin.mul {f g : K} (hf : Margin σ v c b f) (hg : Margin σ v c b g)
    (hb : 0 ≤ b) : Margin σ v c b (f * g) := by
  intro j hj
  rw [margin_iff, v.map_mul]
  refine σ.weight_mul_le v c fun r s hrs => margin_iff.mp ?_
  by_cases hr : 0 < r
  · rw [add_right_comm]
    exact add_le_add (hf r hr) (hg.le hb s)
  rw [add_assoc]
  exact add_le_add (hf.le hb r) (hg s (by omega))

section

variable [Fact p.Prime] [CharP K p]

section
variable [Finite ι]

/-- A margin twice the Cartier loss on the basis suffices for contraction on the field. -/
lemma contracts_of_cartierTerm_le (C : Γ) (hC : 0 ≤ C) (hx : IsPBasis p x)
    (loss : ∀ f e, v (hx.coeff f e ^ p * pMonomial x e) ≤ v f + ↑C)
    (bound : ∀ i (j : ℕ), 0 < j → v (σ.taylor j (x i)) + ↑(j • c + (C + C)) ≤ v (x i)) :
    σ.Contracts v c := by
  let := Fintype.ofFinite ι
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have nn := add_nonneg hC hC
  have one : Margin σ v c (C + C) 1 :=
    fun j hj => by simp [FormalMotion.weight_one, hj.ne']
  have vars (i) : Margin σ v c (C + C) (x i) := fun j hj => by
    rw [FormalMotion.weight, add_assoc, ← WithBot.coe_add]
    exact bound i j hj
  have mon (e : ι → Fin p) : Margin σ v c (C + C) (pMonomial x e) := by
    obtain ⟨_, _, he⟩ := monomial_induction (fun _ => Margin σ v c (C + C)) x
      one vars (fun hf hg => hf.mul hg nn) e
    exact he
  -- Stronger claim with a margin: giving back C suffices due to the
  -- Frobenius multiplication by p ≥ 2 at each recursive step.
  suffices ∀ f, Margin σ v c C f from fun j f => (this f).le hC j
  intro f j
  induction j using Nat.strong_induction_on generalizing f with | ind j ih =>
  intro hj
  rw [margin_iff]
  refine σ.weight_le_of_coeff v c hx fun e r s hrs => margin_iff.mp ?_
  apply (WithBot.add_le_add_iff_right (WithBot.coe_ne_bot (a := C))).mp
  rw [add_assoc, ← WithBot.coe_add]
  refine le_trans ?_ (loss f e)
  rw [v.map_mul, v.map_pow]
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [σ.weight_zero_apply, add_assoc]
    exact add_le_add le_rfl (mon e s (by simpa [← hrs] using hj))
  · rw [add_right_comm]
    refine add_le_add ?_ ((mon e).le nn s)
    have hlt : r < j := by
      have := Nat.mul_le_mul_right r hp
      omega
    have hmargin : C + C ≤ p • C := by
      simpa [two_smul] using nsmul_le_nsmul_left hC hp
    refine le_trans (add_le_add le_rfl (WithBot.coe_le_coe.mpr hmargin)) ?_
    rw [WithBot.coe_nsmul, ← smul_add]
    exact nsmul_le_nsmul_right (ih r hlt _ hr) p

lemma contracts_of_orthogonalPMonomials (hx : IsPBasis p x) (h : v.OrthogonalPMonomials p x)
    (bound : ∀ i (j : ℕ), 0 < j → v (σ.taylor j (x i)) + ↑(j • c) ≤ v (x i)) :
    σ.Contracts v c := by
  refine contracts_of_cartierTerm_le 0 le_rfl hx ?_ ?_
  · simpa only [WithBot.coe_zero, add_zero] using h.coeff hx
  simpa only [add_zero] using bound

lemma contracts_shift_of_orthogonalPMonomials (hx : IsPBasis p x) (h : v.OrthogonalPMonomials p x)
    (shift : σ.IsShift x i d) (bound : v d + ↑c ≤ v (x i)) :
    σ.Contracts v c := by
  apply contracts_of_orthogonalPMonomials hx h
  simpa only [add_zero] using shift.taylor_le (c := c) (b := 0) (v := v) (by rwa [add_zero])

end

variable [Fintype ι] [DecidableEq ι] {hx : IsPBasis p x}

lemma LogVolumeBound.contracts (h : LogVolumeBound v hx b)
    (bound : ∀ i (j : ℕ), 0 < j → v (σ.taylor j (x i)) +
      ↑(j • c + (2 * (Fintype.card ι * (p - 1))) • b) ≤ v (x i)) :
    σ.Contracts v c := by
  refine contracts_of_cartierTerm_le _ (nsmul_nonneg h.nonneg _) hx h.cartierTerm_le ?_
  simpa only [two_mul, add_nsmul] using bound

lemma LogVolumeBound.contracts_shift (h : LogVolumeBound v hx b) (shift : σ.IsShift x i d)
    (bound : v d + ↑(c + (2 * (Fintype.card ι * (p - 1))) • b) ≤ v (x i)) :
    σ.Contracts v c :=
  h.contracts (shift.taylor_le bound)

/-- Contracting each coordinate shift bounds the volume gain of any basis change. -/
lemma logVolumeBound_of_shift {σ : ι → FormalMotion A} {d : ι → K} {c : ι → Γ}
    (hx : IsPBasis p x) (shift : ∀ i, (σ i).IsShift x i (d i))
    (contract : ∀ i, (σ i).Contracts v (c i))
    (lb : ∀ i, v (x i) ≤ v (d i) + ↑(c i + b)) :
    LogVolumeBound v hx (Fintype.card ι • b) := by
  refine logVolumeBound_of_jacobianDet hx (fun i => v.le_value (x i)) (fun i => (contract i).deriv_le) ?_
  -- Diagonal Jacobian: bound for each column individually.
  have diag : (Matrix.of fun i j => (σ j).deriv (x i)) = Matrix.diagonal d := by
    ext i j
    by_cases hij : i = j
    · simp [hij, (shift j).deriv_move]
    · simp [hij, (shift j).deriv_fix hij]
  have sub : (∑ i, v.value (x i)) - (∑ i, c i) - Fintype.card ι • b =
      ∑ i, (v.value (x i) + -(c i + b)) := by
    simp only [← sub_eq_add_neg, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, sub_sub]
  rw [jacobianDet, diag, Matrix.det_diagonal, v.map_prod, sub, WithBot.coe_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [WithBot.coe_add, ← v.eq_value (hx.ne_zero i), margin_iff, neg_neg]
  exact lb i

end

/-! ## Coordinate shifts in a frame -/

section

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {A : Subalgebra k K}
variable [Fact (ringChar k).Prime] [CharP K (ringChar k)] [PerfectField k]

variable (F : CartierFrame A)

/-- Translate one frame coordinate by the parameter times the denominator to the power `2p`. -/
noncomputable def shift (i : Fin (enatTrdeg k K).toNat) : FormalMotion A :=
  (FormalMotion.exists_shift_of_denominator F.isDenominator F.denominator_mem F.coord_mem i).choose

lemma isShift (i) : (F.shift i).IsShift F.coord i (F.denominator ^ (2 * ringChar k)) :=
  (FormalMotion.exists_shift_of_denominator F.isDenominator F.denominator_mem F.coord_mem i).choose_spec

end

end OAI.AlgebraicGeometry.Resolution.Simultaneous.CartierFrame
end
-- <<< OAI.AlgebraicGeometry.Resolution.Simultaneous.CartierFrame.Contraction


-- >>> OAI.Analysis.Nonarchimedean.GaussCylinder.PBasis
section
/-!
# A dense p-basis for a Gauss cylinder

A p-basis with bounded distortion stays p-independent in the cylinder by
specialization of polynomial norms. The variable adds one independent element.
Over the perfect constants enriched by the scales, a separating transcendence
basis and a primitive element perturbed by a small multiple of the variable
generate a dense field. Newton iteration recovers the primitive element, hence
also the variable. These generators constitute a p-basis of the cylinder.
-/

open OAI.RingTheory OAI.RingTheory.Frobenius

noncomputable section

namespace OAI.Analysis.Nonarchimedean.GaussCylinder

universe u

open IntermediateField

variable {K F : Type u} [NormedField K] [NormedField F] [NormedAlgebra K F]
  {τ : ℝ × ℕ → F} (h : GaussCylinder K τ)


include h

/-! ## p-independence -/

variable [IsUltrametricDist F]

/-- The variable is not in the closed subfield generated using only exponents
divisible by `p`. Otherwise it could be strictly approximated by a fraction.
Clearing the denominator would contradict orthogonality, since shifting by the
variable gives disjoint support. -/
theorem variable_notMem_closure {p : ℕ} (hp : 1 < p) :
    (τ (0, 1)) ∉ closure (adjoin K (Set.range fun d ↦ τ (p • d)) : Set F) := by
  intro hm
  let t (d) := τ (p • d)
  have h₀ : t 0 = 1 := by simp [t, h.monomial_zero]
  have hadd a b : t (a + b) = t a * t b := by rw [← h.monomial_add, ← smul_add]
  obtain ⟨y, hy, hy'⟩ := Metric.mem_closure_iff.mp hm 1 zero_lt_one
  change y ∈ adjoin K (Set.range t) at hy
  obtain ⟨A, hA, B, hB, he⟩ := mem_adjoin_iff_div.mp (neg_mem hy)
  by_cases hb : B = 0
  · simp [hb] at he
    simp [he, h.norm_variable] at hy'
  have he' : B * -y = A := (mul_comm ..).trans ((eq_div_iff hb).mp he)
  rw [dist_eq_norm, ← mul_lt_mul_iff_right₀ (norm_pos_iff.mpr hb), ← norm_mul,
    sub_eq_add_neg, mul_add, he', mul_one, add_comm] at hy'
  apply hy'.not_ge
  let L (d : ℝ × ℕ) := p • d
  let R (d : ℝ × ℕ) := p • d + (0, 1)
  have hi : Function.Injective (Sum.elim L R) := by
    have hl : Function.Injective L := nsmul_right_injective (by omega)
    refine hl.sumElim (fun _ _ e ↦ hl (add_right_cancel e)) (fun a b e ↦ ?_)
    have e' : p * a.2 = p * b.2 + 1 := by
      simpa [L, R] using congrArg Prod.snd e
    replace e' := congrArg (· % p) e'
    rw [Nat.mul_mod_right, Nat.mul_add_mod, Nat.mod_eq_of_lt hp] at e'
    exact Nat.zero_ne_add_one _ e'
  obtain ⟨S, a, rfl⟩ := exists_sum_monomials h₀ hadd hA
  obtain ⟨T, b, rfl⟩ := exists_sum_monomials h₀ hadd hB
  rw [Finset.sum_mul]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _)
  intro j hj
  have bound := h.orthogonal hi (S.disjSum T) (Sum.elim a b) (.inr j)
    (Finset.inr_mem_disjSum.mpr hj)
  have formula d : τ (R d) = t d * τ (0, 1) := h.monomial_add _ _
  simp only [Finset.sum_disjSum, Sum.elim_inr, Sum.elim_inl, formula, ← mul_assoc] at bound
  rwa [norm_mul, h.norm_variable, mul_one] at bound

open MvPolynomial in
/-- At least one more p-independent element. `SpecializesPolynomialNorms` gives preservation of the
original quantitative bound. Then add the variable, using `variable_notMem_closure`. -/
theorem succ_le_pRank {p n : ℕ} [hp : Fact p.Prime] [CharP F p] {x : Fin n → K}
    (hx : IsPIndependent p x) (hb : ∃ a, PMonomialBound p x a) :
    n + 1 ≤ pRank p F := by
  suffices IsPIndependent p (Option.elim' (τ (0, 1)) ((algebraMap K F) ∘ x)) by
    simpa using this.card_le_pRank
  apply isPIndependent_option_iff.mpr
  constructor
  · obtain ⟨a, ha⟩ := hb
    refine PMonomialBound.independent (a := a) ?_ (fun i ↦ (map_ne_zero _).mpr (hx.ne_zero i))
    intro c e
    let A : MvPolynomial (Fin n → Fin p) K := X e ^ p * pMonomial (C ∘ x) e
    let B : MvPolynomial (Fin n → Fin p) K := pSum p (C ∘ x) X
    have closed : IsClosed {f : _ → ℝ | f A ≤ a * f B} :=
      isClosed_le (continuous_apply A) (continuous_const.mul (continuous_apply B))
    have bound : ‖aeval c A‖ ≤ a * ‖aeval c B‖ := by
      refine closure_minimal ?_ closed (h.specializes _ c)
      rintro _ ⟨y, rfl⟩
      simpa only [Set.mem_ofPred_eq, A, B, map_mul, map_pow, aeval_X, map_pMonomial, map_pSum,
        Function.comp_apply, aeval_C, Algebra.algebraMap_self_apply] using ha y e
    simpa only [A, B, map_mul, map_pow, aeval_X, map_pMonomial, map_pSum,
      Function.comp_def, aeval_C] using bound
  · intro hm
    let S := adjoin K (Set.range fun d ↦ τ (p • d))
    have le : pField p (Set.range ((algebraMap K F) ∘ x)) ≤ S.toSubfield.topologicalClosure := by
      refine pField_le.mpr ⟨fun y ↦ ?_, Set.range_subset_iff.mpr fun i ↦
        subset_closure (S.algebraMap_mem _)⟩
      refine closure_minimal ?_ (isClosed_closure.preimage (continuous_id.pow p)) (h.dense_adjoin y)
      change (adjoin K (Set.range τ)).toSubfield ≤
        S.toSubfield.topologicalClosure.comap (frobenius F p)
      apply adjoin_le_subfield
      · rintro _ ⟨b, rfl⟩
        exact subset_closure (pow_mem (S.algebraMap_mem b) _)
      · rintro _ ⟨d, rfl⟩
        change τ d ^ p ∈ S.toSubfield.topologicalClosure
        rw [h.monomial_pow]
        exact subset_closure (subset_adjoin _ _ (Set.mem_range_self d))
    exact h.variable_notMem_closure hp.out.one_lt (le hm)

/-! ## Rationality -/

omit h in
open Polynomial Metric in
/-- A Krasner-type recovery argument. A Newton update with coefficients
in the base field improves any sufficiently close approximation. -/
lemma mem_of_separable_of_close {B F : Type*} [Field B] [NontriviallyNormedField F] [Algebra B F]
    {x : F} (hx : IsSeparable B x) :
    ∃ ε > (0 : ℝ), ∀ (S : Subfield F), IsClosed (S : Set F) →
      (∀ b, algebraMap B F b ∈ S) → ∀ y ∈ S, ‖y - x‖ < ε → x ∈ S := by
  let P := minpoly B x
  have hx0 : aeval x P = 0 := minpoly.aeval B x
  obtain ⟨a, b, hab⟩ := hx
  let Q := X - b * P
  have hq : aeval x Q = x := by simp [Q, hx0]
  have hq' : aeval x (derivative Q) = 0 := by
    have : aeval x b * aeval x (derivative P) = 1 := by
      simpa [← show P = minpoly B x from rfl, hx0] using congrArg (aeval x) hab
    simp [Q, derivative_mul, hx0, this]
  -- One application of Q cuts the error in half. Thus a closed subfield with
  -- a sufficiently good approximation must have distance zero.
  obtain ⟨ε, hε, hQ⟩ := Metric.eventually_nhds_iff.mp
    ((Q.hasDerivAt_aeval x).isLittleO.bound one_half_pos)
  refine ⟨ε, hε, fun S hS halg y hym hy ↦ ?_⟩
  by_contra hout
  have hnn : (S : Set F).Nonempty := ⟨y, hym⟩
  have hp := (hS.notMem_iff_infDist_pos hnn).mp hout
  have hi : infDist x S < ε := (infDist_lt_iff hnn).mpr
    ⟨y, hym, by rwa [dist_comm, dist_eq_norm]⟩
  obtain ⟨w, hwm, hw⟩ := (infDist_lt_iff hnn).mp (lt_min hi (lt_two_mul_self hp))
  rw [dist_comm, lt_min_iff] at hw
  have hw' := hQ hw.1
  rw [hq, hq', smul_zero, sub_zero, ← dist_eq_norm, ← dist_eq_norm,
    dist_comm (aeval w Q)] at hw'
  have hm : aeval w Q ∈ S := by
    rw [aeval_eq_sum_range]
    apply sum_mem
    intro i _
    rw [Algebra.smul_def]
    exact mul_mem (halg _) (pow_mem hwm _)
  linarith only [hw.2, hw', infDist_le_dist_of_mem (x := x) (s := (S : Set F)) hm]

omit h in
open Set in
lemma isPSpanning_of_dense_adjoin {C Ω : Type*} [Field C] [NormedField Ω] [CompleteSpace Ω]
    [Algebra C Ω] (p : ℕ) [Fact p.Prime] [CharP Ω p] [PerfectRing C p]
    {I : Type*} [Finite I] {x : I → Ω}
    (hd : Dense (adjoin C (range x) : Set Ω)) :
    IsPSpanning p x := by
  have hl : (adjoin C (range x)).toSubfield ≤ pField p (range x) := by
    refine adjoin_le_subfield _ _ ?_ subset_pField
    rintro _ ⟨c, rfl⟩
    obtain ⟨d, rfl⟩ := (PerfectRing.bijective_frobenius (p := p)).surjective c
    beta_reduce
    rw [map_pow]
    exact pow_mem_pField p _ _
  intro a
  refine closure_minimal ?_ (isClosed_range_pSum p x) (hd a)
  exact fun _ ha ↦ mem_pField_range.mp (hl ha)

section

open Set

variable (k : Type u) [Field k] [Algebra k K]

omit [IsUltrametricDist F] in
/-- There is a perfect subfield containing the image of `k` and all scale
monomials. It realizes every positive radius. -/
theorem exists_perfect_subfield (p : ℕ) [hp : Fact p.Prime] [PerfectRing k p] [CharP F p] :
    ∃ C : Subfield F, (∀ a, (algebraMap K F) (algebraMap k K a) ∈ C) ∧ (∀ d, τ (d, 0) ∈ C) ∧
      PerfectRing C p ∧ AllRadii C := by
  let := Algebra.restrictScalars k K F
  let L := adjoin k (range fun d ↦ τ (d, 0))
  have mem d : τ (d, 0) ∈ L := subset_adjoin _ _ (mem_range_self d)
  refine ⟨L.toSubfield, L.algebraMap_mem, mem, ?_, ⟨fun r hr ↦ ?_⟩⟩
  · have le : L.toSubfield ≤ L.toSubfield.map (frobenius F p) := by
      apply adjoin_le_subfield
      · rintro _ ⟨a, rfl⟩
        obtain ⟨b, rfl⟩ := (PerfectRing.bijective_frobenius (p := p)).surjective a
        exact ⟨_, L.algebraMap_mem b, (map_pow _ b p).symm⟩
      · rintro _ ⟨d, rfl⟩
        refine ⟨_, mem (d / p), ?_⟩
        have pne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
        simp [frobenius_def, h.monomial_pow, Prod.smul_mk, nsmul_eq_mul, mul_div_cancel₀ _ pne]
    refine ⟨(frobenius L.toSubfield p).injective, fun a ↦ ?_⟩
    obtain ⟨b, hb, he⟩ := le a.property
    exact ⟨⟨b, hb⟩, Subtype.ext he⟩
  · obtain ⟨d, hd⟩ := h.exists_scale hr
    exact ⟨⟨_, mem d⟩, hd⟩

variable {p : ℕ} [Fact p.Prime] [CharP k p] [PerfectRing k p]
  [CharP F p]

/-- A p-basis of size `n` and bounded distortion on the base field yields
a p-basis of size `n + 1` generating a dense field over the enlarged constants. -/
theorem exists_dense_pBasis [Algebra.EssFiniteType k K] [CompleteSpace F]
    {n : ℕ} {x : Fin n → K}
    (hx : IsPBasis p x) (hb : ∃ a, PMonomialBound p x a)
    (C : Subfield F) [PerfectRing C p] (hc : ∀ a, (algebraMap K F) (algebraMap k K a) ∈ C)
    (hs : ∀ d, τ (d, 0) ∈ C) :
    ∃ y : Fin (n + 1) → F, IsPBasis p y ∧ Dense (adjoin C (range y) : Set F) := by
  let : NontriviallyNormedField F := {
    non_trivial := ⟨τ (1, 0), by rw [h.norm_monomial]; exact Real.one_lt_exp_iff.mpr zero_lt_one⟩ }
  let D := adjoin k (range x)
  have : Module.Finite D K :=
    Dimension.finite_of_isTranscendenceBasis (hx.isTranscendenceBasis k)
  have : Algebra.IsSeparable D K := hx.spanning.isSeparable_adjoin k
  obtain ⟨a, ha⟩ := Field.exists_primitive_element D K
  let := Algebra.restrictScalars D K F
  let i : K →ₐ[D] F := { (algebraMap K F) with commutes' := fun _ ↦ rfl }
  have sep : IsSeparable D ((algebraMap K F) a) := (Algebra.IsSeparable.isSeparable D a).map i i.injective
  obtain ⟨ε, hε, recov⟩ := mem_of_separable_of_close sep
  obtain ⟨b, hb'⟩ := h.exists_scale (half_pos hε)
  let w := (algebraMap K F) a + τ (b, 0) * (τ (0, 1))
  let y : Fin (n + 1) → F := Fin.cons w ((algebraMap K F) ∘ x)
  suffices hd : Dense (adjoin C (range y) : Set F) from
    ⟨y, (isPSpanning_of_dense_adjoin p hd).isPBasis
      (by simpa using h.succ_le_pRank hx.independent hb), hd⟩

  -- Begin recovering K in the closed subfield S.
  let W := adjoin C (range y)
  let S := W.toSubfield.topologicalClosure
  have closed : IsClosed (S : Set F) := W.toSubfield.isClosed_topologicalClosure
  have le : C ≤ S := fun u hu ↦ subset_closure (W.algebraMap_mem ⟨u, hu⟩)
  have hy j : y j ∈ S := subset_closure (subset_adjoin _ _ (mem_range_self j))
  have hw : w ∈ S := hy 0
  have dl : D.toSubfield ≤ S.comap (algebraMap K F) := by
    apply adjoin_le_subfield
    · rintro _ ⟨u, rfl⟩; exact le (hc u)
    · rintro _ ⟨j, rfl⟩
      change (algebraMap K F) (x j) ∈ S
      simpa only [y, Fin.cons_succ, Function.comp_apply] using hy j.succ
  have ham : (algebraMap K F) a ∈ S := by
    refine recov S closed (fun c ↦ dl c.property) w hw ?_
    unfold w
    rw [add_sub_cancel_left, norm_mul, h.norm_variable, hb', mul_one]
    exact half_lt_self hε
  have kl : D⟮a⟯.toSubfield ≤ S.comap (algebraMap K F) := by
    apply adjoin_le_subfield
    · rintro _ ⟨c, rfl⟩; exact dl c.property
    · exact singleton_subset_iff.mpr ham
  rw [ha] at kl
  have hz : (τ (0, 1)) ∈ S := by
    simpa only [w, add_sub_cancel_left, mul_div_cancel_left₀ _ (h.monomial_ne_zero _)] using
      div_mem (sub_mem hw ham) (le (hs b))
  have top : (adjoin K (range τ)).toSubfield ≤ S := by
    apply adjoin_le_subfield
    · rintro _ ⟨u, rfl⟩; exact kl (trivial : u ∈ (⊤ : IntermediateField D K))
    · rintro _ ⟨d, rfl⟩
      rw [h.monomial_eq_scale_mul_pow d]
      exact mul_mem (le (hs _)) (pow_mem hz _)
  exact fun u ↦ closure_minimal top closed (h.dense_adjoin u)

end

end OAI.Analysis.Nonarchimedean.GaussCylinder
end
-- <<< OAI.Analysis.Nonarchimedean.GaussCylinder.PBasis


-- >>> OAI.RingTheory.Frobenius.Perturbation
section
/-!
# Perturbing a ring homomorphism on a p-basis

A distortion bound on a p-basis lets us control the change of a ring
homomorphism by its change on the basis. We bound the error of linear
approximation by a derivation (`IsPBasis.quadratic_error`) and prove
uniqueness of a small perturbation with prescribed values on the basis
(`IsPBasis.perturb_unique`).

For a complete target, lift straight lines on the basis to a formal
deformation. The coefficient estimates give a radius of convergence
greater than one, so evaluation at one realizes the perturbation
(`IsPBasis.exists_perturbation`). For a complete ultrametric field, small
motions of its p-basis extend to isometric automorphisms fixing every
perfect subfield (`IsPBasis.exists_isometricEquiv_of_close`).
-/

namespace OAI.RingTheory.Frobenius

open OAI.Analysis.Nonarchimedean

section

variable {ι E A : Type*} [Finite ι] [NormedField E] {p : ℕ} {x : ι → E} {a : ℝ}

/-- Propagate a bound `P radius y` from a p-basis `x` and from p-th powers, through the
finite monomial expansion of any element. The cost in the radius is the basis distortion. -/
theorem IsPBasis.induction_on_norm [NeZero p] (hx : IsPBasis p x) (ha : PMonomialBound p x a)
    (P : ℝ → E → Prop)
    (basis : ∀ i, P ‖x i‖ (x i))
    (power : ∀ y, P ‖y ^ p‖ (y ^ p))
    (mul : ∀ y z, P ‖y‖ y → P ‖z‖ z → P ‖y * z‖ (y * z))
    (mono : ∀ y s, ‖y‖ ≤ s → P ‖y‖ y → P s y)
    (add : ∀ s y z, P s y → P s z → P s (y + z))
    (y : E) : P (a * ‖y‖) y := by
  classical
  let := Fintype.ofFinite ι
  have hone : P ‖(1 : E)‖ 1 := by simpa only [one_pow] using power 1
  have hpow (i : ι) (n : ℕ) : P ‖x i ^ n‖ (x i ^ n) := by
    induction n with
    | zero => rw [pow_zero]; exact hone
    | succ n ih => rw [pow_succ]; exact mul _ _ ih (basis i)
  obtain ⟨c, rfl⟩ := hx.spanning y
  conv => rhs; rw [pSum_eq]
  refine Finset.sum_induction_nonempty _ _ (add _) Finset.univ_nonempty fun e _ =>
    mono _ _ (ha c e) (mul _ _ (power _) ?_)
  rw [pMonomial_eq]
  exact Finset.prod_induction _ (fun z => P ‖z‖ z) mul hone fun i _ => hpow i _

variable [NormedCommRing A] [Fact p.Prime] [CharP E p] {u d : ℝ}

private theorem diff_nonneg {f g : E →+* A} (h : ∀ y, ‖g y - f y‖ ≤ d * ‖y‖) :
    0 ≤ d := by
  simpa only [norm_one, mul_one] using (norm_nonneg _).trans (h 1)

variable [IsUltrametricDist A]

/-- Linearization with errors on the basis. If the difference of two maps has operator
norm at most `d ≤ 1`, and on the p-basis agrees with a derivation up to errors of
relative size `u ≥ d²`, then the global error has operator norm at most `a * u`. -/
theorem IsPBasis.linearization_error
    (hx : IsPBasis p x) (ha : PMonomialBound p x a) (hd : d ≤ 1) (hu : d ^ 2 ≤ u)
    {f g : E →+* A} (hf : ∀ y, ‖f y‖ ≤ ‖y‖) (hg : ∀ y, ‖g y - f y‖ ≤ d * ‖y‖)
    (D : AbsoluteDerivation f) (hgx : ∀ i, ‖g (x i) - f (x i) - D (x i)‖ ≤ u * ‖x i‖)
    (y : E) : ‖g y - f y - D y‖ ≤ a * u * ‖y‖ := by
  have hp : p.Prime := Fact.out
  have hu₀ := (sq_nonneg _).trans hu
  rw [mul_comm a u, mul_assoc]
  refine hx.induction_on_norm ha (fun s z => ‖g z - f z - D z‖ ≤ u * s) hgx ?_ ?_
    (fun _ _ h h' => h'.trans (mul_le_mul_of_nonneg_left h hu₀)) ?_ y
  · -- On a p-th power the derivation is zero and the difference gains d^p ≤ u.
    intro z
    rcases subsingleton_or_nontrivial A with h | h
    · rw [Subsingleton.elim (_ - D _) 0, norm_zero]
      exact mul_nonneg hu₀ (norm_nonneg _)
    have := charP_of_injective_ringHom f.injective p
    rw [D.apply_pow_charP_eq_zero, sub_zero, map_pow, map_pow, ← sub_pow_char, norm_pow z]
    refine (norm_pow_le' _ hp.pos).trans ((pow_le_pow_left₀ (norm_nonneg _) (hg z) p).trans ?_)
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right
      ((pow_le_pow_of_le_one (diff_nonneg hg) hd hp.two_le).trans hu)
      (pow_nonneg (norm_nonneg _) _)
  · -- For a product the extra quadratic term costs only d² ≤ u.
    intro z w hz hw
    rw [show g (z * w) - f (z * w) - D (z * w) =
      (g z - f z - D z) * f w + f z * (g w - f w - D w) + (g z - f z) * (g w - f w)
      by rw [map_mul, map_mul, D.leibniz]; ring, norm_mul]
    apply Ultrametric.add
    · apply Ultrametric.add
      · rw [← mul_assoc]
        exact norm_mul_le_of_le hz (hf w)
      · rw [mul_left_comm]
        exact norm_mul_le_of_le (hf z) hw
    · refine (norm_mul_le_of_le (hg z) (hg w)).trans ?_
      rw [mul_mul_mul_comm, ← sq]
      exact mul_le_mul_of_nonneg_right hu (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  · intro _ z w hz hw
    rw [map_add, map_add, map_add, add_sub_add_comm, add_sub_add_comm]
    exact Ultrametric.add hz hw

/-- First-order approximation by the derivation realizing the prescribed differences on
the p-basis. -/
theorem IsPBasis.quadratic_error
    (hx : IsPBasis p x) (ha : PMonomialBound p x a) (hd : d ≤ 1)
    {f g : E →+* A} (hf : ∀ y, ‖f y‖ ≤ ‖y‖) (hg : ∀ y, ‖g y - f y‖ ≤ d * ‖y‖)
    (D : AbsoluteDerivation f) (hgx : ∀ i, D (x i) = g (x i) - f (x i))
    (y : E) : ‖g y - f y - D y‖ ≤ a * d ^ 2 * ‖y‖ := by
  refine hx.linearization_error ha hd le_rfl hf hg D (fun i => ?_) y
  rw [hgx, sub_self, norm_zero]
  exact mul_nonneg (sq_nonneg _) (norm_nonneg _)

/-- Lipschitz estimate: for sufficiently close maps, differences of values everywhere
are controlled by differences on the p-basis. -/
theorem IsPBasis.perturb_lipschitz
    (hx : IsPBasis p x) (ha : PMonomialBound p x a) (had : a * d < 1) (hu : 0 ≤ u)
    {f g : E →+* A} (hf : ∀ y, ‖f y‖ ≤ ‖y‖) (hg : ∀ y, ‖g y - f y‖ ≤ d * ‖y‖)
    (hgx : ∀ i, ‖g (x i) - f (x i)‖ ≤ u * ‖x i‖) :
    ∀ y, ‖g y - f y‖ ≤ a * u * ‖y‖ := by
  have ha₁ := ha.one_le
  have ha₀ := zero_le_one.trans ha₁
  let S := {e : ℝ | ∀ y, ‖g y - f y‖ ≤ e * ‖y‖}
  obtain ⟨e, he, hemin⟩ : ∃ e, IsLeast S e := by
    have hc : IsClosed S := by
      dsimp [S]
      rw [Set.ofPred_forall]
      refine isClosed_iInter fun y => ?_
      exact isClosed_le continuous_const (continuous_id.mul continuous_const)
    exact ⟨_, hc.isLeast_csInf ⟨d, hg⟩ ⟨0, fun _ h => diff_nonneg h⟩⟩
  have hae := (mul_le_mul_of_nonneg_left (hemin hg) ha₀).trans_lt had
  have he₁ := (le_mul_of_one_le_left (diff_nonneg he) ha₁).trans hae.le
  -- Linearization with the zero derivation gives e ≤ a max(e²,u).
  have hm : e ≤ a * max (e ^ 2) u := hemin <| by
    simpa only [S, Set.mem_ofPred_eq, AbsoluteDerivation.zero_apply, sub_zero] using
      hx.linearization_error ha he₁ (le_max_left _ u) hf he 0 (fun i => by
        rw [AbsoluteDerivation.zero_apply, sub_zero]
        exact (hgx i).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _)))
  have heu : e ≤ a * u := by
    rw [mul_max_of_nonneg _ _ ha₀, sq, ← mul_assoc] at hm
    by_contra! hh
    have he₀ := (mul_nonneg ha₀ hu).trans_lt hh
    exact (not_lt_of_ge hm) (max_lt (mul_lt_of_lt_one_left he₀ hae) hh)
  exact fun y => (he y).trans (mul_le_mul_of_nonneg_right heu (norm_nonneg _))

/-- Uniqueness of a sufficiently small perturbation agreeing on a p-basis. -/
theorem IsPBasis.perturb_unique
    (hx : IsPBasis p x) (ha : PMonomialBound p x a) (had : a * d < 1)
    {f g : E →+* A} (hf : ∀ y, ‖f y‖ ≤ ‖y‖) (hg : ∀ y, ‖g y - f y‖ ≤ d * ‖y‖)
    (hgx : ∀ i, f (x i) = g (x i)) : f = g := by
  refine RingHom.ext fun y => Eq.symm ?_
  simpa [sub_eq_zero] using hx.perturb_lipschitz ha had (le_refl 0) hf hg (by simp [hgx]) y

omit [IsUltrametricDist A] in
/-- Close maps agree on every element admitting iterated roots, in particular on any
perfect subfield. -/
theorem eq_of_iterated_roots (hd : d < 1)
    {f g : E →+* A} (hg : ∀ y, ‖g y - f y‖ ≤ d * ‖y‖)
    {y : E} (hy : ∀ n : ℕ, ∃ z, z ^ p ^ n = y) : g y = f y := by
  rcases subsingleton_or_nontrivial A with h | h
  · exact Subsingleton.elim ..
  have := charP_of_injective_ringHom f.injective p
  have hp : p.Prime := Fact.out
  have hg' (n : ℕ) : ‖g y - f y‖ ≤ d ^ p ^ n * ‖y‖ := by
    obtain ⟨z, rfl⟩ := hy n
    rw [map_pow, map_pow, ← sub_pow_char_pow, norm_pow z, ← mul_pow]
    exact (norm_pow_le' _ (pow_pos hp.pos _)).trans (pow_le_pow_left₀ (norm_nonneg _) (hg z) _)
  simpa [sub_eq_zero] using ge_of_tendsto'
    (((tendsto_pow_atTop_nhds_zero_of_lt_one (diff_nonneg hg) hd).comp
      (tendsto_pow_atTop_atTop_of_one_lt hp.one_lt)).mul_const ‖y‖) hg'

/-! ## Formal deformations -/

/-- Bounds on a initial of the coefficients. -/
private def CoefficientBounds (r : ℝ) (n : ℕ) (F : PowerSeries A) (s : ℝ) : Prop :=
  ∀ i, i ≤ n → ‖PowerSeries.coeff i F‖ * r ^ i ≤ s

variable {r : ℝ}

namespace CoefficientBounds

variable {n : ℕ} {F G : PowerSeries A} {s t : ℝ}

omit [IsUltrametricDist A] in
private theorem mono (h : CoefficientBounds r n F s) (hst : s ≤ t) : CoefficientBounds r n F t :=
  fun i hi => (h i hi).trans hst

private theorem weighted_add {w : ℝ} (hw : 0 ≤ w) (x y : A)
    (hx : ‖x‖ * w ≤ s) (hy : ‖y‖ * w ≤ s) : ‖x + y‖ * w ≤ s := by
  refine (mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_add_le_max x y) hw).trans ?_
  rw [max_mul_of_nonneg _ _ hw]
  exact max_le hx hy

private theorem add (hr : 0 ≤ r) (hF : CoefficientBounds r n F s) (hG : CoefficientBounds r n G s) :
    CoefficientBounds r n (F + G) s := by
  intro i hi
  rw [map_add]
  exact weighted_add (pow_nonneg hr _) _ _ (hF i hi) (hG i hi)

omit [IsUltrametricDist A] in
private theorem nonneg (hF : CoefficientBounds r n F s) : 0 ≤ s :=
  le_trans (by rw [pow_zero, mul_one]; exact norm_nonneg _) (hF 0 (Nat.zero_le _))

private theorem mul (hr : 0 ≤ r) (hF : CoefficientBounds r n F s) (hG : CoefficientBounds r n G t) :
    CoefficientBounds r n (F * G) (s * t) := by
  intro i hi
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_induction _ (fun z => ‖z‖ * r ^ i ≤ s * t)
    (weighted_add (pow_nonneg hr _)) ?_ ?_
  · rw [norm_zero, zero_mul]
    exact mul_nonneg hF.nonneg hG.nonneg
  · intro j hj
    obtain rfl := Finset.mem_antidiagonal.mp hj
    refine (mul_le_mul_of_nonneg_right (norm_mul_le ..) (pow_nonneg hr _)).trans ?_
    rw [pow_add, mul_mul_mul_comm]
    exact mul_le_mul (hF _ (by omega)) (hG _ (by omega))
      (mul_nonneg (norm_nonneg _) (pow_nonneg hr _)) hF.nonneg

omit [IsUltrametricDist A] in
/-- Frobenius improves a initial bound, both in size and in length. -/
private theorem frob [CharP A p] (hr : 0 ≤ r) (hF : CoefficientBounds r n F s) :
    CoefficientBounds r (n + 1) (F ^ p) (s ^ p) := by
  have hp : p.Prime := Fact.out
  have pow_eq : F ^ p = PowerSeries.map (frobenius A p) (PowerSeries.expand p hp.ne_zero F) :=
    (MvPowerSeries.map_frobenius_expand p hp.ne_zero).symm
  intro i hi
  rw [pow_eq, PowerSeries.coeff_map, PowerSeries.coeff_expand]
  split
  next h =>
    have hin : i / p ≤ n := Nat.lt_succ_iff.mp <|
      (Nat.div_le_div_right hi).trans_lt (Nat.div_lt_self (Nat.succ_pos n) hp.one_lt)
    rw [frobenius_def,
      show r ^ i = (r ^ (i / p)) ^ p by rw [← pow_mul, Nat.div_mul_cancel h]]
    refine (mul_le_mul_of_nonneg_right (norm_pow_le' _ hp.pos)
      (pow_nonneg (pow_nonneg hr _) _)).trans ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (pow_nonneg hr _)) (hF _ hin) _
  next =>
    rw [map_zero, norm_zero, zero_mul]
    exact pow_nonneg hF.nonneg _

end CoefficientBounds

/-- Compare two homomorphisms into a power series ring, coefficientwise at radius `r`.
Assume the first is norm nonincreasing. To get relative error `a*u` on every coefficient
of a difference, it suffices to have it on constant coefficients, and to have relative
error `u` on all coefficients when moving the members of a p-basis of distortion `a`
(with `a² u ≤ 1`). -/
theorem IsPBasis.norm_coeff_sub_le
    (hx : IsPBasis p x) (ha : PMonomialBound p x a)
    (hr : 0 ≤ r) (hu : 0 ≤ u) (hu' : a ^ 2 * u ≤ 1)
    {f g : E →+* PowerSeries A}
    (hf : ∀ y n, ‖PowerSeries.coeff n (f y)‖ * r ^ n ≤ ‖y‖)
    (hg : ∀ y, ‖PowerSeries.constantCoeff (g y - f y)‖ ≤ a * u * ‖y‖)
    (hgx : ∀ i n, ‖PowerSeries.coeff n (g (x i) - f (x i))‖ * r ^ n ≤ u * ‖x i‖)
    (y : E) (n : ℕ) :
    ‖PowerSeries.coeff n (g y - f y)‖ * r ^ n ≤ a * u * ‖y‖ := by
  have ha₀ := zero_le_one.trans ha.one_le
  have hau : a * u ≤ 1 := by
    rw [sq, mul_assoc] at hu'
    exact (le_mul_of_one_le_left (mul_nonneg ha₀ hu) ha.one_le).trans hu'
  have hu₁ := (le_mul_of_one_le_left hu ha.one_le).trans hau
  have hp : p.Prime := Fact.out
  rcases subsingleton_or_nontrivial A with h | h
  · rw [Subsingleton.elim (PowerSeries.coeff n _) 0, norm_zero, zero_mul]
    exact mul_nonneg (mul_nonneg ha₀ hu) (norm_nonneg _)
  have := charP_of_injective_ringHom (PowerSeries.constantCoeff.comp f).injective p
  have := charP_of_injective_ringHom f.injective p
  suffices CoefficientBounds r n (g y - f y) (a * u * ‖y‖) from this _ le_rfl
  induction n generalizing y with
  | zero =>
    intro i hi
    obtain rfl := Nat.eq_zero_of_le_zero hi
    rw [PowerSeries.coeff_zero_eq_constantCoeff, pow_zero, mul_one]
    exact hg _
  | succ n ih =>
    have hf' (z : E) : CoefficientBounds r (n + 1) (f z) ‖z‖ := fun i _ => hf z i
    rw [mul_comm a u, mul_assoc]
    -- To extend the bound a*u through index n+1, we propagate bound u through index
    -- n+1 on generators. On p-th powers this follows from the bound through n,
    -- since Frobenius shifts positive indices and (a*u)^p ≤ u.
    refine hx.induction_on_norm ha (fun s z => CoefficientBounds r (n + 1) (g z - f z) (u * s))
      (fun i j _ => hgx i j) ?_ ?_
      (fun _ _ h h' => h'.mono (mul_le_mul_of_nonneg_left h hu)) ?_ y
    · intro z
      rw [map_pow, map_pow, ← sub_pow_char, norm_pow z]
      refine ((ih z).frob hr).mono ?_
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg _) _)
      calc
        (a * u) ^ p ≤ (a * u) ^ 2 := pow_le_pow_of_le_one (mul_nonneg ha₀ hu) hau hp.two_le
        _ = a ^ 2 * u * u := by ring
        _ ≤ u := mul_le_of_le_one_left hu hu'
    · intro z w hz hw
      have hgw : CoefficientBounds r (n + 1) (g w) ‖w‖ := by
        rw [← sub_add_cancel (g w) (f w)]
        exact (hw.mono (mul_le_of_le_one_left (norm_nonneg _) hu₁)).add hr (hf' w)
      rw [show g (z * w) - f (z * w) = (g z - f z) * g w + f z * (g w - f w)
        by rw [map_mul, map_mul]; ring, norm_mul]
      apply CoefficientBounds.add hr
      · rw [← mul_assoc]
        exact hz.mul hr hgw
      · rw [mul_left_comm]
        exact (hf' z).mul hr hw
    · intro _ z w hz hw
      rw [map_add, map_add, add_sub_add_comm]
      exact hz.add hr hw

/-- Coefficient propagation for a formal deformation of a contractive homomorphism,
assuming bounds on a p-basis. -/
theorem IsPBasis.norm_coeff_le
    (hx : IsPBasis p x) (ha : PMonomialBound p x a)
    (hr : 0 ≤ r) (hu : 0 ≤ u) (hu' : a ^ 2 * u ≤ 1)
    {g : E →+* PowerSeries A}
    (hg : ∀ y, ‖PowerSeries.constantCoeff (g y)‖ ≤ ‖y‖)
    (hgx : ∀ i n, n ≠ 0 → ‖PowerSeries.coeff n (g (x i))‖ * r ^ n ≤ u * ‖x i‖)
    (y : E) (n : ℕ) (hn : n ≠ 0) :
    ‖PowerSeries.coeff n (g y)‖ * r ^ n ≤ a * u * ‖y‖ := by
  let f := PowerSeries.C.comp (PowerSeries.constantCoeff.comp g)
  have hf (z : E) (m : ℕ) : ‖PowerSeries.coeff m (f z)‖ * r ^ m ≤ ‖z‖ := by
    cases m with
    | zero => simpa [f] using hg z
    | succ => simp [f]
  have hg' (z : E) : ‖PowerSeries.constantCoeff (g z - f z)‖ ≤ a * u * ‖z‖ := by
    simpa [f] using mul_nonneg (mul_nonneg (zero_le_one.trans ha.one_le) hu) (norm_nonneg z)
  have hgx' (i : ι) (m : ℕ) :
      ‖PowerSeries.coeff m (g (x i) - f (x i))‖ * r ^ m ≤ u * ‖x i‖ := by
    cases m with
    | zero => simpa [f] using mul_nonneg hu (norm_nonneg (x i))
    | succ m => simpa [f] using hgx i _ (Nat.succ_ne_zero m)
  simpa [f, PowerSeries.coeff_C, hn] using hx.norm_coeff_sub_le ha hr hu hu' hf hg' hgx' y n

end

/-! ## Specializing a convergent deformation -/

variable {ι E A : Type*} [Finite ι] [NormedField E] {p : ℕ} [Fact p.Prime] [CharP E p]
variable {x : ι → E} {a u : ℝ}
variable [NormedCommRing A] [CompleteSpace A]

/-- Specialize an absolutely convergent formal deformation at 1. -/
private theorem specialize_one (F : E →+* PowerSeries A)
    (h : ∀ y, Summable (fun n => ‖PowerSeries.coeff n (F y)‖)) :
    ∃ g : E →+* A, ∀ y, g y = PowerSeries.constantCoeff (F y) + ∑' n : ℕ, PowerSeries.coeff (n + 1) (F y) := by
  let g : E →+* A := {
    toFun y := ∑' n, PowerSeries.coeff n (F y)
    map_one' := by simp [PowerSeries.coeff_one]
    map_mul' y z := by
      simp only [map_mul, PowerSeries.coeff_mul]
      exact (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (h y) (h z)).symm
    map_zero' := by simp
    map_add' y z := by
      simp only [map_add]
      exact (h y).of_norm.tsum_add (h z).of_norm
  }
  refine ⟨g, fun y => ?_⟩
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]
  exact (h y).of_norm.tsum_eq_zero_add

/-- Let `f` be a contracting map of a normed field into a complete ultrametric normed
commutative ring. Then any sufficiently small perturbation of the images of the members
of a p-basis `x` is realized by perturbing `f`.

For uniqueness, see `IsPBasis.perturb_unique` (here `a * (a * u) < 1`). -/
theorem IsPBasis.exists_perturbation [IsUltrametricDist A]
    (hx : IsPBasis p x) (ha : PMonomialBound p x a) (hu : 0 ≤ u) (hu' : a ^ 2 * u < 1)
    {f : E →+* A} (hf : ∀ y, ‖f y‖ ≤ ‖y‖)
    {Y : ι → A} (hY : ∀ i, ‖Y i - f (x i)‖ ≤ u * ‖x i‖) :
    ∃ g : E →+* A, (∀ y, ‖g y - f y‖ ≤ a * u * ‖y‖) ∧ ∀ i, g (x i) = Y i := by
  have hau := mul_nonneg (zero_le_one.trans ha.one_le) hu
  obtain ⟨F, hF, hFx⟩ : ∃ F : E →+* PowerSeries A,
      (∀ y, PowerSeries.constantCoeff (F y) = f y) ∧
      (∀ i, F (x i) = PowerSeries.C (f (x i)) + PowerSeries.monomial 1 (Y i - f (x i))) :=
    (hx.existsUnique_powerSeriesLift _ _ (fun i => by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, map_add, PowerSeries.coeff_C, PowerSeries.coeff_monomial]; simp)).exists
  -- Radius slightly larger than one still meets the smallness hypothesis.
  obtain ⟨r, hr, hr'⟩ : ∃ r : ℝ, 1 < r ∧ a ^ 2 * (u * r) < 1 := by
    have hc : Continuous (fun r => a ^ 2 * (u * r)) :=
      continuous_const.mul (continuous_const.mul continuous_id)
    exact ((hc.tendsto 1).eventually_lt_const (by rwa [mul_one])).exists_gt
  have hr₀ := zero_lt_one.trans hr
  have hb (y : E) (n : ℕ) :
      ‖PowerSeries.coeff (n + 1) (F y)‖ * r ^ n ≤ a * u * ‖y‖ := by
    refine le_of_mul_le_mul_right ?_ hr₀
    rw [mul_assoc, ← pow_succ, mul_right_comm _ ‖y‖, mul_assoc a u]
    refine hx.norm_coeff_le ha hr₀.le (mul_nonneg hu hr₀.le) hr'.le
      (fun z => by rw [hF]; exact hf z) ?_ y _ (Nat.succ_ne_zero n)
    intro i m hm
    rw [hFx, map_add, PowerSeries.coeff_C, ite_eq_right hm, zero_add, PowerSeries.coeff_monomial]
    split
    next h =>
      rw [h, pow_one, mul_right_comm u]
      exact mul_le_mul_of_nonneg_right (hY i) hr₀.le
    next =>
      rw [norm_zero, zero_mul]
      exact mul_nonneg (mul_nonneg hu hr₀.le) (norm_nonneg _)
  have hs (y : E) : Summable (fun n => ‖PowerSeries.coeff n (F y)‖) := by
    have hgeom := summable_geometric_of_lt_one (inv_nonneg.mpr hr₀.le) (inv_lt_one_of_one_lt₀ hr)
    refine (summable_nat_add_iff 1).mp <| Summable.of_nonneg_of_le
      (fun _ => norm_nonneg _) (fun n => ?_) (hgeom.mul_left (a * u * ‖y‖))
    rw [inv_pow, le_mul_inv_iff₀ (pow_pos hr₀ _)]
    exact hb y n
  obtain ⟨g, hg⟩ := specialize_one F hs
  refine ⟨g, fun y => ?_, fun i => ?_⟩
  · rw [hg, hF, add_sub_cancel_left]
    exact Ultrametric.tsum (mul_nonneg hau (norm_nonneg _)) fun n =>
      (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ hr.le)).trans (hb y n)
  · rw [hg, hF, hFx]
    simp [PowerSeries.coeff_monomial, -map_sub]

/-- An additive self-map close enough to the identity is surjective. -/
private theorem surjective_of_close_id {B : Type*} [NormedAddCommGroup B] [CompleteSpace B]
    {d : ℝ} (hd₀ : 0 ≤ d) (hd : d < 1)
    {f : B →+ B} (hf : ∀ z, ‖f z - z‖ ≤ d * ‖z‖) : Function.Surjective f := by
  intro y
  have h : ContractingWith ⟨d, hd₀⟩ (fun z => y - (f z - z)) := by
    refine ⟨hd, LipschitzWith.of_dist_le_mul fun z w => ?_⟩
    rw [dist_sub_left, dist_eq_norm, sub_sub_sub_comm, ← map_sub, dist_eq_norm]
    exact hf _
  let z := ContractingWith.fixedPoint _ h
  have hz : y - (f z - z) = z := h.fixedPoint_isFixedPt
  exact ⟨z, by rwa [sub_eq_iff_eq_add, add_sub_cancel, eq_comm] at hz⟩

/-- Realize a small change of p-basis by an isometric field automorphism. This automorphism
fixes every perfect subfield by `eq_of_iterated_roots`. -/
theorem IsPBasis.exists_isometricEquiv_of_close [IsUltrametricDist E] [CompleteSpace E]
    (hx : IsPBasis p x) (ha : PMonomialBound p x a) (hu : 0 ≤ u) (hu' : a ^ 2 * u < 1)
    {Y : ι → E} (hY : ∀ i, ‖Y i - x i‖ ≤ u * ‖x i‖) :
    ∃ e : E ≃+* E, (∀ y, ‖e y‖ = ‖y‖) ∧
      (∀ y, ‖e y - y‖ ≤ a * u * ‖y‖) ∧ ∀ i, e (x i) = Y i := by
  have hau₀ := mul_nonneg (zero_le_one.trans ha.one_le) hu
  have hau : a * u < 1 := by
    rw [sq, mul_assoc] at hu'
    exact (le_mul_of_one_le_left hau₀ ha.one_le).trans_lt hu'
  obtain ⟨g, hg, hgx⟩ := hx.exists_perturbation ha hu hu' (f := RingHom.id E) (fun _ => le_rfl) hY
  have hsurj : Function.Surjective g :=
    surjective_of_close_id hau₀ hau (f := g.toAddMonoidHom) hg
  exact ⟨RingEquiv.ofBijective g ⟨g.injective, hsurj⟩,
    fun y => Ultrametric.norm_eq_of_le (hg y) hau, hg, hgx⟩

end OAI.RingTheory.Frobenius
end
-- <<< OAI.RingTheory.Frobenius.Perturbation

-- >>> OAI.AlgebraicGeometry.Resolution.Approximation.Specialization
section
/-!
# Specializing a potent arc to pass finite tests

Truncate the arc on a p-basis of bounded distortion. The resulting perturbation
is uniformly small on the field. Thus the displacement still has supremum one
and we can prescribe finite bounds on the tails. A slight increase in the radius
preserves the strict finite bounds and produces a witness to failure of contraction.

Both conditions are open in the polynomial norms of finitely many coefficients on
the basis. Specializing those norms gives the desired motion over the ground field.
-/

open OAI.RingTheory.LogValuation OAI.RingTheory.Frobenius OAI.RingTheory OAI.Analysis.Nonarchimedean

namespace OAI.AlgebraicGeometry.Resolution.Approximation.Specialization

open Filter PowerSeries
open scoped Topology

universe u

variable {n p : ℕ}

/-- Motions polynomial on the indicated basis, violating contractivity despite
passing finite tests of contractivity and tail decay past the chosen degree bound. -/
def HasMotionForFiniteTests {K : Type u} [Field K] (w : LogValuation K ℝ)
    (x : Fin n → K) : Prop :=
  ∀ H : Set K, H.Finite → ∀ (N : ℝ) (J : ℕ → ℕ),
    ∃ (σ : K →+* PowerSeries K) (c : ℝ) (d : ℕ),
      (∀ y, constantCoeff (σ y) = y) ∧
      (∀ i j, d < j → coeff j (σ (x i)) = 0) ∧
      (∃ y j, w y < w (coeff j (σ y)) + ↑(j • c)) ∧
      ∀ f ∈ H, ∀ j ≤ J d,
        w (coeff j (σ f)) + ↑(j • c) ≤ w f ∧
        (d < j → w (coeff j (σ f)) + ↑(j • c) + ↑N ≤ w f)

variable {K : Type u} {Ω : Type*} [NormedField K] [NormedField Ω]

/-! ### Tests as open conditions -/

-- Multiplicative estimates represented in the product space of weighted norms.

def testRegion (H : Set K) (M : ℝ) (d N : ℕ) : Set (K → ℕ → ℝ) :=
  {w | ∀ y ∈ H, ∀ j ≤ N,
    y ≠ 0 → 0 < j → w y j < ‖y‖ ∧ (d < j → w y j < M * ‖y‖)}

def violation : Set (K → ℕ → ℝ) :=
  {w | ∃ y j, ‖y‖ < w y j}

variable {H : Set K} {M : ℝ} {d N : ℕ}

noncomputable def weights (a : K →+* PowerSeries Ω) (r : ℝ) (y : K) (j : ℕ) : ℝ :=
  ‖coeff j (a y)‖ * r ^ j

theorem isOpen_testRegion (hH : H.Finite) : IsOpen (testRegion H M d N) := by
  simp only [testRegion, Set.ofPred_forall, Set.ofPred_and]
  refine hH.isOpen_biInter fun y _ => (Set.finite_Iic N).isOpen_biInter fun j _ => ?_
  have hc : Continuous (fun w : K → ℕ → ℝ => w y j) :=
    (continuous_apply j).comp (continuous_apply y)
  exact isOpen_iInter_of_finite fun _ => isOpen_iInter_of_finite fun _ =>
    (isOpen_lt hc continuous_const).inter (isOpen_iInter_of_finite fun _ =>
      isOpen_lt hc continuous_const)

theorem isOpen_violation : IsOpen (violation (K := K)) := by
  simp only [violation, Set.ofPred_exists]
  exact isOpen_iUnion fun y => isOpen_iUnion fun j =>
    isOpen_lt continuous_const ((continuous_apply j).comp (continuous_apply y))

/-! ### Potency under small perturbations -/

section

variable [IsUltrametricDist Ω] {a b : K →+* PowerSeries Ω} {r q : ℝ}

theorem weights_le (hr : 0 < r) {y : K} {j : ℕ} {D : ℝ}
    (h : ‖coeff j (b y) - coeff j (a y)‖ * r ^ j ≤ D) :
    weights b r y j ≤ max D (weights a r y j) := by
  have hpow := (pow_pos hr j).le
  refine le_trans ?_ (max_le_max h le_rfl)
  unfold weights
  rw [← max_mul_of_nonneg _ _ hpow]
  refine mul_le_mul_of_nonneg_right ?_ hpow
  simpa only [sub_add_cancel] using
    IsUltrametricDist.norm_add_le_max (coeff j (b y) - coeff j (a y)) (coeff j (a y))

variable [Algebra K Ω]

-- Even after a small perturbation, increasing radius must lead to a violation.
theorem violation_of_close (ha : IsPotentArc r a) (hq : q < 1)
    (h : ∀ y j, ‖coeff j (b y) - coeff j (a y)‖ * r ^ j ≤ q * ‖y‖)
    {s : ℝ} (hs : r < s) : weights b s ∈ violation := by
  have hs0 := ha.radius_pos.trans hs
  have hrs : r / s < 1 := (div_lt_one hs0).mpr hs
  obtain ⟨y, j, hj, hv⟩ := ha.exists_displacement_gt _ (max_lt hq hrs)
  refine ⟨y, j, ?_⟩
  by_contra! hlo
  apply hv.not_ge
  rw [max_mul_of_nonneg _ _ (norm_nonneg _)]
  have he := h y j
  rw [norm_sub_rev] at he
  refine (weights_le ha.radius_pos he).trans (max_le_max le_rfl ?_)
  have hr0 : 0 ≤ r / s := (div_pos ha.radius_pos hs0).le
  calc
    weights b r y j = (r / s) ^ j * weights b s y j := by
      unfold weights
      rw [mul_left_comm, ← mul_pow, div_mul_cancel₀ _ hs0.ne']
    _ ≤ (r / s) ^ j * ‖y‖ := mul_le_mul_of_nonneg_left hlo (pow_nonneg hr0 j)
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_of_le_one hr0 hrs.le hj) (norm_nonneg _)

end

/-! ### Truncating on the p-basis -/

variable {x : Fin n → K} {A : ℝ}

theorem eventually_weight_le [Algebra K Ω] {r : ℝ} {a : K →+* PowerSeries Ω}
    (ha : IsPotentArc r a) {ε : ℝ} (hε : 0 < ε) (hH : H.Finite) :
    ∀ᶠ j in atTop, ∀ y ∈ H, ‖coeff j (a y)‖ * r ^ j ≤ ε * ‖y‖ := by
  refine hH.eventually_all.mpr fun y _ => ?_
  by_cases hy : y = 0
  · simp [hy]
  exact ((ha.weight_tendsto y).eventually_lt tendsto_const_nhds
    (mul_pos hε (norm_pos_iff.mpr hy))).mono fun _ h => h.le

/-- Truncating the basis images at a common order preserves the finite tests,
and a slight enlargement of the radius reveals a witness to noncontraction. -/
theorem exists_cutoff [Algebra K Ω] [IsUltrametricDist Ω] [Fact p.Prime] [CharP K p]
    {r : ℝ} {a : K →+* PowerSeries Ω}
    (hx : IsPBasis p x) (hb : PMonomialBound p x A) (ha : IsPotentArc r a)
    (hH : H.Finite) (hM : 0 < M) (J : ℕ → ℕ) :
    ∃ d : ℕ, ∀ b : K →+* PowerSeries Ω,
      (∀ y, constantCoeff (b y) = algebraMap K Ω y) →
      (∀ i j, coeff j (b (x i)) = if j ≤ d then coeff j (a (x i)) else 0) →
      ∃ s : ℝ, 0 < s ∧ weights b s ∈ testRegion H M d (J d) ∩ violation := by
  have hA := hb.pos
  have hr := ha.radius_pos
  obtain ⟨ε, hε, hε'⟩ := exists_between (show 0 < min (min (1 / A ^ 2) (1 / A)) (min M (M / A)) by
    positivity)
  rw [lt_min_iff, lt_min_iff, lt_min_iff, lt_div_iff₀' (sq_pos_of_pos hA),
    lt_div_iff₀' hA, lt_div_iff₀' hA] at hε'
  obtain ⟨d, hd⟩ := eventually_atTop.mp (eventually_weight_le ha hε (hH.union (Set.finite_range x)))
  refine ⟨d, fun b hbase hcoeff => ?_⟩
  -- Truncation is a small perturbation.
  have close : ∀ y j, ‖coeff j (b y) - coeff j (a y)‖ * r ^ j ≤ A * ε * ‖y‖ := by
    simp only [← map_sub]
    refine hx.norm_coeff_sub_le hb hr.le hε.le hε'.1.1.le ha.weight_le ?_ ?_
    · intro y
      rw [map_sub, hbase, ha.constantCoeff_eq, sub_self, norm_zero]
      positivity
    · intro i j
      rw [map_sub, hcoeff]
      split
      · rw [sub_self, norm_zero, zero_mul]
        positivity
      · rename_i hj
        rw [zero_sub, norm_neg]
        exact hd j (not_le.mp hj).le _ (.inr ⟨i, rfl⟩)
  -- Preserve finite tests, even through a small increase in radius.
  have hw : weights b r ∈ testRegion H M d (J d) := by
    intro y hy j _ hy₀ hj
    have hy₁ := norm_pos_iff.mpr hy₀
    have hl := weights_le hr (close y j)
    constructor
    · refine hl.trans_lt (max_lt (mul_lt_of_lt_one_left hy₁ hε'.1.2) ?_)
      exact Tate.coeff_lt_of_field hr a ha.weight_le ha.weight_tendsto hy₀ hj.ne'
    · intro hj'
      exact hl.trans_lt (max_lt (mul_lt_mul_of_pos_right hε'.2.2 hy₁)
        ((hd j hj'.le y (.inl hy)).trans_lt (mul_lt_mul_of_pos_right hε'.2.1 hy₁)))
  have hc : Continuous (weights b) :=
    continuous_pi fun _ => continuous_pi fun _ => continuous_const.mul (continuous_id'.pow _)
  have he : ∀ᶠ s in 𝓝[>] r, weights b s ∈ testRegion H M d (J d) :=
    nhdsWithin_le_nhds (((isOpen_testRegion hH).preimage hc).mem_nhds hw)
  obtain ⟨s, hs, hs'⟩ := (he.and (eventually_mem_set.mpr self_mem_nhdsWithin)).exists
  exact ⟨s, hr.trans hs', hs, violation_of_close ha hε'.1.2 close hs'⟩

/-! ### Specialization -/

open MvPolynomial (aeval)

section

variable [Algebra K Ω] {σ : Type} (η : K →+* PowerSeries (MvPolynomial σ K)) (z : σ → Ω)

noncomputable def evalArc : K →+* PowerSeries Ω :=
  (PowerSeries.map (aeval z).toRingHom).comp η

theorem coeff_evalArc (y : K) (j : ℕ) :
    coeff j (evalArc η z y) = aeval z (coeff j (η y)) := by
  rw [evalArc, RingHom.comp_apply, PowerSeries.coeff_map]
  rfl

theorem constantCoeff_evalArc (hη : ∀ y, constantCoeff (η y) = MvPolynomial.C y) (y : K) :
    constantCoeff (evalArc η z y) = algebraMap K Ω y := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_evalArc, PowerSeries.coeff_zero_eq_constantCoeff, hη,
    MvPolynomial.aeval_C]

theorem exists_specialization [Finite σ] (h : SpecializesPolynomialNorms K Ω)
    {U : Set (K → ℕ → ℝ)} (hU : IsOpen U)
    {s : ℝ} (hz : weights (evalArc η z) s ∈ U) :
    ∃ w : σ → K, weights (evalArc η w) s ∈ U := by
  let f (g : MvPolynomial σ K → ℝ) (y : K) (j : ℕ) := g (coeff j (η y)) * s ^ j
  have hf : Continuous f :=
    continuous_pi fun _ => continuous_pi fun _ => (continuous_apply _).mul continuous_const
  unfold weights at hz ⊢
  simp only [coeff_evalArc] at hz ⊢
  obtain ⟨_, hw, w, rfl⟩ := mem_closure_iff.mp (h σ z) _ (hU.preimage hf) hz
  exact ⟨w, hw⟩

end

variable [Fact p.Prime] [CharP K p]

/-- A potent arc over a specializing extension yields a motion over the
ground field passing any prescribed finite tests. -/
theorem hasMotionForFiniteTests_of_hasPotentExtension [IsUltrametricDist K]
    (hx : IsPBasis p x) (hb : PMonomialBound p x A) (hp : HasPotentExtension K) :
    HasMotionForFiniteTests (logNorm K) x := by
  intro H hH N J
  obtain ⟨Ω, _, _, _, hsim, r, a, ha⟩ := hp
  obtain ⟨d, hd⟩ := exists_cutoff hx hb ha hH (Real.exp_pos (-N)) J
  -- Universal arc with p-basis images of degree at most d.
  let σ := Fin n × Fin d
  let ψ (i : Fin n) : PowerSeries (MvPolynomial σ K) := PowerSeries.mk fun
    | 0 => MvPolynomial.C (x i)
    | j + 1 => if h : j < d then MvPolynomial.X (i, ⟨j, h⟩) else 0
  have hψ (i) : constantCoeff (ψ i) = MvPolynomial.C (x i) := by
    simp only [← PowerSeries.coeff_zero_eq_constantCoeff, ψ, coeff_mk]
  obtain ⟨η, hη, hηx⟩ := (hx.existsUnique_powerSeriesLift _ ψ hψ).exists
  -- One specialization is the desired truncation of a.
  let z (ij : σ) := coeff (ij.2.val + 1) (a (x ij.1))
  have hz (i j) : coeff j (evalArc η z (x i)) = if j ≤ d then coeff j (a (x i)) else 0 := by
    cases j with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_evalArc _ _ hη, ite_eq_left (Nat.zero_le d),
        ha.constantCoeff_eq]
    | succ j =>
      rw [coeff_evalArc, hηx]
      simp only [ψ, coeff_mk, Nat.succ_le_iff]
      by_cases h : j < d
      · rw [dite_eq_left h, MvPolynomial.aeval_X, ite_eq_left h]
      · rw [dite_eq_right h, map_zero, ite_eq_right h]
  obtain ⟨s, hs, hsu⟩ := hd _ (constantCoeff_evalArc _ _ hη) hz
  -- The finite tests transfer to a specialization over K.
  obtain ⟨w, hw⟩ :=
    exists_specialization _ _ hsim ((isOpen_testRegion hH).inter isOpen_violation) hsu
  have eqn (y : K) (j : ℕ) :
      expBot (logNorm K (coeff j (evalArc η w y)) + ↑(j • Real.log s)) =
        weights (evalArc η w) s y j := by
    rw [expBot_add, expBot_logNorm, expBot_coe, nsmul_eq_mul, Real.exp_nat_mul, Real.exp_log hs]
    rfl
  refine ⟨evalArc η w, Real.log s, d, constantCoeff_evalArc _ _ hη, ?_, ?_, ?_⟩
  · rintro i (_ | j) hj
    · exact (Nat.not_lt_zero d hj).elim
    rw [coeff_evalArc, hηx]
    simp only [ψ, coeff_mk, dite_eq_right (not_lt.mpr (Nat.lt_succ_iff.mp hj)), map_zero]
  · obtain ⟨y, j, h⟩ := hw.2
    exact ⟨y, j, by rwa [logNorm_lt, eqn]⟩
  · intro y hy j hj
    by_cases hy₀ : y = 0
    · simp [hy₀]
    by_cases hj₀ : j = 0
    · simp [hj₀, constantCoeff_evalArc _ _ hη]
    obtain ⟨h, h'⟩ := hw.1 y hy j hj hy₀ (Nat.pos_of_ne_zero hj₀)
    rw [le_logNorm, eqn]
    refine ⟨h.le, fun hj' => ?_⟩
    rw [le_logNorm, expBot_add, eqn, expBot_coe]
    rw [← le_div_iff₀ (Real.exp_pos N), div_eq_mul_inv, mul_comm ‖y‖, ← Real.exp_neg]
    exact (h' hj').le

end OAI.AlgebraicGeometry.Resolution.Approximation.Specialization
end
-- <<< OAI.AlgebraicGeometry.Resolution.Approximation.Specialization


-- >>> OAI.AlgebraicGeometry.Resolution.Arcs.MarkedEmbedding
section
/-!
# Marked embeddings and automorphisms

A marked embedding of a valued field has operator distance less than one from
the inclusion, fixes specified elements and lands in a finite unramified
extension. Close automorphisms fixing the marks form a subgroup. A common
orthogonal p-basis allows us to extend a close embedding to a close
automorphism of a larger field.

If the marks contain a finite p-basis of bounded distortion, the subgroup is
locally finite. Over a finite unramified extension we can adjoin the Galois
conjugates of finitely many marked automorphisms and still obtain a finite
group, preserving integrality of their ratios for any given frame over the base.
-/

section

namespace OAI.AlgebraicGeometry.Resolution.Arcs

open OAI.RingTheory.Frobenius OAI.RingTheory OAI.LinearAlgebra
open OAI.Analysis.Nonarchimedean Unramified

section

variable {Z : Type*} [NormedField Z] {D : Subfield Z}

/-- Strictly less than one away from the inclusion, in operator norm. -/
def MarkedEmbedding.IsClose (σ : D →+* Z) : Prop :=
  ∃ c ∈ Set.Ioo (0 : ℝ) 1, ∀ x : D, ‖σ x - (x : Z)‖ ≤ c * ‖x‖

/-- An embedding close to the inclusion that fixes the marks in `Y`
and takes values in a finite unramified extension of `D`. -/
structure MarkedEmbedding (Y : Set Z) (σ : D →+* Z) : Prop where
  close : MarkedEmbedding.IsClose σ
  fixed : ∀ x : D, (x : Z) ∈ Y → σ x = x
  level : InLevel D σ

end

namespace MarkedEmbedding

section Closeness

variable {Z : Type*} [NormedField Z] {C D M : Subfield Z}

namespace IsClose

variable {σ τ : D →+* Z}

theorem subtype (D : Subfield Z) : IsClose D.subtype :=
  ⟨_, ⟨one_half_pos, one_half_lt_one⟩, fun x => by
    rw [Subfield.coe_subtype, sub_self, norm_zero]
    exact mul_nonneg one_half_pos.le (norm_nonneg x)⟩

theorem restrict (h : IsClose σ) (hle : C ≤ D) :
    IsClose (σ.comp (Subfield.inclusion hle)) :=
  let ⟨c, hc, hb⟩ := h
  ⟨c, hc, fun x => hb (Subfield.inclusion hle x)⟩

variable [IsUltrametricDist Z]

theorem norm (h : IsClose σ) (x : D) : ‖σ x‖ = ‖x‖ :=
  let ⟨_, hc, hb⟩ := h
  Ultrametric.norm_eq_of_le (hb x) hc.2

theorem isometry (h : IsClose σ) : Isometry σ :=
  AddMonoidHomClass.isometry_of_norm _ h.norm

theorem exists_uniform_bound_sub (hσ : IsClose σ) (hτ : IsClose τ) :
    ∃ c ∈ Set.Ioo (0 : ℝ) 1, ∀ x, ‖σ x - τ x‖ ≤ c * ‖x‖ := by
  obtain ⟨a, ha, ha'⟩ := hσ
  obtain ⟨b, hb, hb'⟩ := hτ
  refine ⟨max a b, ⟨lt_max_of_lt_left ha.1, max_lt ha.2 hb.2⟩, fun x =>
    Ultrametric.trans ((ha' x).trans ?_) ?_⟩
  · gcongr; exact le_max_left ..
  · rw [norm_sub_rev]
    apply (hb' x).trans
    gcongr; exact le_max_right ..

omit [IsUltrametricDist Z] in
theorem exists_uniform_bound {ι : Type*} [Finite ι] {f : ι → D →+* Z}
    (h : ∀ i, IsClose (f i)) :
    ∃ c ∈ Set.Ioo (0 : ℝ) 1, ∀ i x, ‖f i x - (x : Z)‖ ≤ c * ‖x‖ := by
  choose r hr hb using h
  let s : ι → Set.Ioo (0 : ℝ) 1 := fun i => ⟨r i, hr i⟩
  have : Nonempty (Set.Ioo (0 : ℝ) 1) := ⟨_, one_half_pos, one_half_lt_one⟩
  obtain ⟨c, hc⟩ := (Set.finite_range s).bddAbove
  exact ⟨c, c.prop, fun i x => (hb i x).trans
    (mul_le_mul_of_nonneg_right (show s i ≤ c from hc ⟨i, rfl⟩) (norm_nonneg _))⟩

variable {p : ℕ} [Fact p.Prime] [CharP Z p]

/-- Close embeddings agreeing on a common orthogonal p-basis are equal. -/
theorem ext {ι : Type*} [Finite ι] {x : ι → D}
    (hσ : IsClose σ) (hτ : IsClose τ)
    (hx : IsPBasis p x) (hb : PMonomialBound p x 1) (h : ∀ i, σ (x i) = τ (x i)) :
    σ = τ := by
  obtain ⟨_, hc, H⟩ := hτ.exists_uniform_bound_sub hσ
  exact hx.perturb_unique hb ((one_mul _).trans_lt hc.2) (fun t => (hσ.norm t).le) H h

omit [IsUltrametricDist Z] in
theorem eq_of_perfect (h : IsClose σ) (hC : C ≤ D) [PerfectRing C p] (x : D)
    (hx : (x : Z) ∈ C) :
    σ x = (x : Z) := by
  obtain ⟨_, hc, e⟩ := h
  refine eq_of_iterated_roots (f := D.subtype) (p := p) hc.2 e (fun n => ?_)
  obtain ⟨y, hy⟩ := (iterateFrobeniusEquiv C p n).surjective ⟨x, hx⟩
  refine ⟨Subfield.inclusion hC y, ?_⟩
  rw [← map_pow, ← iterateFrobeniusEquiv_def, hy]
  rfl

end IsClose

/-- For this extension, an embedding close on the smaller field
is automatically close on the larger one. -/
def ReflectsCloseness (h : C ≤ D) : Prop :=
  ∀ σ : D →+* Z, IsClose (σ.comp (Subfield.inclusion h)) → IsClose σ

theorem ReflectsCloseness.refl (D : Subfield Z) : ReflectsCloseness (le_refl D) := fun _ h => h

theorem ReflectsCloseness.trans {h : C ≤ D} {i : D ≤ M} (hh : ReflectsCloseness h)
    (hi : ReflectsCloseness i) :
    ReflectsCloseness (h.trans i) := fun _ h => hi _ (hh _ h)

theorem ReflectsCloseness.of_fixed {h : C ≤ D} (hh : ReflectsCloseness h)
    {σ : D →+* Z} (hσ : ∀ x : C, σ (Subfield.inclusion h x) = x) : IsClose σ := by
  apply hh
  rw [show σ.comp (Subfield.inclusion h) = C.subtype from RingHom.ext hσ]
  exact IsClose.subtype _

variable [IsUltrametricDist Z]

/-- Close automorphisms fixing marked elements `Y`. -/
def automorphisms (Y : Set Z) (M : Subfield Z) : Subgroup (M ≃+* M) where
  carrier := {σ | (∃ c ∈ Set.Ioo (0 : ℝ) 1, ∀ x, ‖σ x - x‖ ≤ c * ‖x‖) ∧
    ∀ x : M, (x : Z) ∈ Y → σ x = x}
  one_mem' := ⟨IsClose.subtype M, fun _ _ => rfl⟩
  mul_mem' {σ τ} := by
    rintro ⟨⟨a, ha, e⟩, he⟩ ⟨⟨b, hb, f⟩, hf⟩
    refine ⟨⟨max a b, ⟨lt_max_of_lt_left ha.1, max_lt ha.2 hb.2⟩, fun x =>
      Ultrametric.trans ((e (τ x)).trans ?_) ((f x).trans ?_)⟩, ?_⟩
    · rw [Ultrametric.norm_eq_of_le (f x) hb.2]
      gcongr; exact le_max_left ..
    · gcongr; exact le_max_right ..
    · intro x hx
      rw [RingAut.mul_apply, hf x hx, he x hx]
  inv_mem' {σ} := by
    rintro ⟨⟨c, hc, e⟩, he⟩
    refine ⟨⟨c, hc, fun x => ?_⟩, fun x hx => σ.symm_apply_eq.mpr (he x hx).symm⟩
    obtain ⟨y, rfl⟩ := σ.surjective x
    rw [RingAut.inv_apply, σ.symm_apply_apply, norm_sub_rev, Ultrametric.norm_eq_of_le (e y) hc.2]
    exact e y

variable {Y : Set Z} {σ : M ≃+* M}

theorem mem_automorphisms :
    σ ∈ automorphisms Y M ↔
      (∃ c ∈ Set.Ioo (0 : ℝ) 1, ∀ x, ‖σ x - x‖ ≤ c * ‖x‖) ∧
      ∀ x : M, (x : Z) ∈ Y → σ x = x :=
  Iff.rfl

theorem automorphisms.close (h : σ ∈ automorphisms Y M) :
    IsClose (M.subtype.comp σ.toRingHom) := h.1

theorem automorphisms.norm (h : σ ∈ automorphisms Y M) (x : M) : ‖σ x‖ = ‖x‖ :=
  (automorphisms.close h).norm x

theorem automorphisms.isometry (h : σ ∈ automorphisms Y M) : Isometry σ :=
  AddMonoidHomClass.isometry_of_norm _ (automorphisms.norm h)

/-- The marked automorphism group is stable under conjugation by isometries fixing markings. -/
theorem automorphisms.conj (h : σ ∈ automorphisms Y M) (g : M ≃+* M)
    (hg : ∀ x, ‖g x‖ = ‖x‖)
    (hfix : ∀ x : M, (x : Z) ∈ Y → g x = x) :
    g * σ * g⁻¹ ∈ automorphisms Y M := by
  obtain ⟨⟨c, hc, e⟩, he⟩ := h
  refine ⟨⟨c, hc, fun x => ?_⟩, fun x hx => ?_⟩
  · obtain ⟨y, rfl⟩ := g.surjective x
    simpa [← map_sub, hg] using e y
  · simp [g.symm_apply_eq.mpr (hfix x hx).symm, he x hx, hfix x hx]

variable {p : ℕ} [Fact p.Prime] [CharP Z p] {ι : Type*} [Finite ι]

/-- Extend a close map as a close automorphism, given a common orthogonal p-basis. -/
theorem IsClose.extend [CompleteSpace M] (h : D ≤ M)
    {τ : D →+* Z} (hτ : IsClose τ) (hM : ∀ x, τ x ∈ M)
    {x : ι → D} (hx : IsPBasis p x) (hb : PMonomialBound p x 1)
    (hx' : IsPBasis p (Subfield.inclusion h ∘ x))
    (hb' : PMonomialBound p (Subfield.inclusion h ∘ x) 1) :
    ∃ σ : M ≃+* M, IsClose (M.subtype.comp σ.toRingHom) ∧
      ∀ z, (σ (Subfield.inclusion h z) : Z) = τ z := by
  obtain ⟨c, hc, e⟩ := id hτ
  obtain ⟨σ, -, hσ, y⟩ := hx'.exists_isometricEquiv_of_close hb' hc.1.le (by simpa using hc.2)
    (Y := fun i => ⟨τ (x i), hM _⟩) (fun i => e (x i))
  rw [one_mul] at hσ
  have q : IsClose (M.subtype.comp σ.toRingHom) := ⟨c, hc, hσ⟩
  exact ⟨σ, q, DFunLike.congr_fun ((q.restrict h).ext hτ hx hb
    (fun i => congrArg Subtype.val (y i)))⟩

end Closeness

/-! ## Restriction from an unramified extension -/

section Restriction

variable {Z : Type*} [NormedField Z] {D M : Subfield Z}

/-- The inclusion is the only close embedding into an unramified level fixing `Y`. -/
def IsRigid (Y : Set Z) (D : Subfield Z) : Prop :=
  ∀ σ : D →+* Z, MarkedEmbedding Y σ → σ = D.subtype

/-- Stability under conjugation by Galois. -/
def IsGaloisStable (D : Subfield Z) [Fact (D ≤ M)] (H : Subgroup (M ≃+* M)) : Prop :=
  ∀ γ : Gal(M/D), ∀ σ ∈ H, γ.toRingEquiv * σ * γ.toRingEquiv⁻¹ ∈ H

/-- Restriction of an automorphism at a level. -/
def restrictAutomorphism (D : Subfield Z) [Fact (D ≤ M)] (f : M ≃+* M) : D →+* Z :=
  (M.subtype.comp f.toRingHom).comp (algebraMap D M)

variable [Fact (D ≤ M)]

theorem restrictAutomorphism_apply (f : M ≃+* M) (x : D) :
    restrictAutomorphism D f x = (f (algebraMap D M x) : Z) := rfl

variable [IsUltrametricDist Z] {Y : Set Z} {f : M ≃+* M}

theorem automorphisms.restrict (h : f ∈ automorphisms Y M)
    (hL : IsLevel D M) :
    MarkedEmbedding Y (restrictAutomorphism D f) where
  close := (automorphisms.close h).restrict Fact.out
  fixed _ hx := congrArg Subtype.val (h.2 _ hx)
  level := ⟨M, inferInstance, hL, fun _ => (f _).prop⟩

theorem automorphisms.eq_one (h : f ∈ automorphisms Y M) (hL : IsLevel D M)
    (he : restrictAutomorphism D f = D.subtype) : f = 1 := by
  let g : Gal(M/D) := { f with commutes' := fun x => Subtype.ext (DFunLike.congr_fun he x) }
  suffices g = 1 from congrArg AlgEquiv.toRingEquiv this
  by_contra hn
  obtain ⟨x, hx, e⟩ := hL.faithful_on_residue g hn
  obtain ⟨c, hc, hf⟩ := h.1
  exact (hf x).not_gt ((mul_le_of_le_one_right hc.1.le hx).trans_lt (hc.2.trans_eq e.symm))

end Restriction

/-!
## Finite groups stable under Galois conjugation

Local finiteness follows by approximating the subgroup generated by any finite
family to successively smaller relative errors. The marked p-basis makes the
subgroup discrete, so distinct automorphisms must have distinct approximants.
-/

section

variable {p : ℕ} [Fact p.Prime] {Z : Type*} [NormedField Z]
  [IsUltrametricDist Z] [CharP Z p] {M : Subfield Z}

variable {Y : Set Z} {S : Set (M ≃+* M)}

include p in
private theorem exists_finite_approximants (hS : S.Finite) (h : ∀ g ∈ S, g ∈ automorphisms Y M) :
    ∃ c ∈ Set.Ioo (0 : ℝ) 1, ∀ n : ℕ,
      ∃ T : Set (M → M), T.Finite ∧
        ∀ w ∈ Subgroup.closure S, ∃ f ∈ T, ∀ x, ‖w x - f x‖ ≤ c^n * ‖x‖ := by
  let A := S ∪ (fun g => g⁻¹) '' S
  have hA : A.Finite := hS.union (hS.image _)
  have le : Subgroup.closure S ≤ automorphisms Y M :=
    (Subgroup.closure_le _).mpr (fun _ => h _)
  have := hA.to_subtype
  obtain ⟨c, hc, e⟩ := IsClose.exists_uniform_bound fun g : A => automorphisms.close <|
    le (show g.val ∈ Subgroup.closure S from g.prop.elim (fun hs => Subgroup.subset_closure hs)
      (by rintro ⟨_, hg, eq⟩; rw [← eq]; exact inv_mem (Subgroup.subset_closure hg)))
  refine ⟨c, hc, ?_⟩
  intro n
  induction n with
  | zero =>
    refine ⟨{0}, Set.finite_singleton _, fun w hw => ⟨0, rfl, fun x => ?_⟩⟩
    simp [automorphisms.norm (le hw)]
  | succ n ih =>
    obtain ⟨T, hT, ih⟩ := ih
    let δ (g : M ≃+* M) (f : M → M) := fun x => g (f x) - f x
    let : Algebra (ZMod p) M := (ZMod.castHom dvd_rfl M).toAlgebra
    let T' := Submodule.span (ZMod p) (insert id (Set.image2 δ A T))
    refine ⟨T', ((hA.image2 δ hT).insert id).submoduleSpan _, fun w hw => ?_⟩
    let P (w : M ≃+* M) := ∃ f ∈ T', ∀ x, ‖w x - f x‖ ≤ c^(n+1) * ‖x‖
    have step (g) (hg : g ∈ A) (v) (hv : v ∈ Subgroup.closure S) :
        P v → P (g * v) := by
      rintro ⟨f, hf, ef⟩
      obtain ⟨u, hu, eu⟩ := ih v hv
      refine ⟨δ g u + f, T'.add_mem (Submodule.subset_span
        (.inr ⟨_, hg, _, hu, rfl⟩)) hf, fun x => ?_⟩
      rw [show (g * v) x - (δ g u + f) x = (g (v x - u x) - (v x - u x)) + (v x - f x) by
        simp [δ]; abel]
      refine Ultrametric.add ((e ⟨g, hg⟩ (v x - u x)).trans ?_) (ef x)
      rw [pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left (eu x) hc.1.le
    refine Subgroup.closure_induction_left (p := fun w _ => P w) ?_
      (fun g hg => step g (.inl hg)) (fun _ hg => step _ (.inr ⟨_, hg, rfl⟩)) hw
    exact ⟨id, Submodule.subset_span (.inl rfl), fun x => by have := hc.1; simp; positivity⟩

/-- Local finiteness if a finite p-basis of finite distortion is marked. -/
theorem automorphisms.finite_closure {ι : Type*} [Finite ι] {x : ι → M} {a : ℝ}
    (hx : IsPBasis p x) (hb : PMonomialBound p x a) (hY : ∀ i, (x i : Z) ∈ Y)
    (hS : S.Finite) (h : ∀ g ∈ S, g ∈ automorphisms Y M) :
    Finite (Subgroup.closure S) := by
  have le : Subgroup.closure S ≤ automorphisms Y M :=
    (Subgroup.closure_le _).mpr (fun _ => h _)
  obtain ⟨c, hc, ap⟩ := exists_finite_approximants (p := p) hS h
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hc.1.le hc.2).const_mul a
  obtain ⟨n, hn⟩ := (ht.eventually_lt_const (by simp : a * 0 < 1)).exists
  obtain ⟨T, hT, ap⟩ := ap n
  have := hT.to_subtype
  choose f hf ef using fun w : Subgroup.closure S => ap w.1 w.2
  refine Finite.of_injective (fun w => (⟨f w, hf w⟩ : T)) (fun u v huv => Subtype.ext ?_)
  have hu := le u.prop
  have hv := le v.prop
  apply RingEquiv.toRingHom_injective
  refine hx.perturb_unique hb hn (fun y => (automorphisms.norm hu y).le) (fun y => ?_)
    (fun i => (hu.2 _ (hY i)).trans (hv.2 _ (hY i)).symm)
  refine Ultrametric.trans (ef v y) ?_
  rw [norm_sub_rev, ← show f u = f v from congrArg Subtype.val huv]
  exact ef u y

end

variable {Z : Type*} [NormedField Z] {n : ℕ}

theorem norm_map_ratio {W : Type*} [NormedField W]
    (f : W →+* Z) (hf : Isometry f) (a b : Unitriangular n W) :
    ‖Unitriangular.map f a / Unitriangular.map f b‖ = ‖a / b‖ := by
  rw [← map_div]
  exact Unitriangular.norm_map (ContractiveHom.ofIsometry f hf) hf _

variable {D M : Subfield Z}

theorem norm_restrict_ratio [Fact (D ≤ M)] (σ : M ≃+* M) (g : Unitriangular n D) :
    let g' := Unitriangular.map (algebraMap D M) g
    ‖Unitriangular.map (restrictAutomorphism D σ) g / Unitriangular.map D.subtype g‖ =
      ‖Unitriangular.map σ.toRingHom g' / g'‖ := by
  intro g'
  exact norm_map_ratio M.subtype (fun _ _ => rfl) (Unitriangular.map σ.toRingHom g') g'

variable [IsUltrametricDist Z]

/-- Isometries compatible with a frame form a subgroup. -/
private def frameAutomorphisms (g : Unitriangular n M) : Subgroup (M ≃+* M) where
  carrier := {σ | Isometry σ ∧ ‖Unitriangular.map σ.toRingHom g / g‖ ≤ 1}
  one_mem' := ⟨isometry_id, show ‖g / g‖ ≤ 1 by rw [div_self', norm_one]⟩
  mul_mem' {σ τ} := by
    rintro ⟨hs, hs'⟩ ⟨ht, ht'⟩
    exact ⟨hs.comp ht, Unitriangular.norm_div_le_trans
      ((norm_map_ratio σ.toRingHom hs (Unitriangular.map τ.toRingHom g) g).trans_le ht') hs'⟩
  inv_mem' {σ} := by
    rintro ⟨hs, hs'⟩
    refine ⟨fun x y => ?_, ?_⟩
    · rw [← hs.edist_eq]
      simp
    · rw [← norm_map_ratio σ.toRingHom hs, Unitriangular.norm_div_symm]
      rw [← Unitriangular.map_comp, show σ.toRingHom.comp (σ⁻¹).toRingHom = RingHom.id _ from
        RingHom.ext σ.apply_symm_apply]
      exact hs'

variable [Fact (D ≤ M)] {Y : Set Z}

/-- Generate a finite compatible Galois-stable group from finitely many marked embeddings. -/
theorem automorphisms.exists_finite_galoisStable [FiniteDimensional D M] [CompleteSpace M]
    (hY : Y ⊆ D) (iso : ∀ γ : Gal(M/D), Isometry γ)
    {p : ℕ} [Fact p.Prime] [CharP Z p] {ι : Type*} [Finite ι] {x : ι → M}
    (hx : IsPBasis p x) (hxY : ∀ i, (x i : Z) ∈ Y)
    {S : Set (M ≃+* M)} (hS : S.Finite) (hd : ∀ σ ∈ S, σ ∈ automorphisms Y M)
    (g : Unitriangular n D)
    (hc : ∀ σ ∈ S, ‖Unitriangular.map
      (restrictAutomorphism D σ) g / Unitriangular.map D.subtype g‖ ≤ 1) :
    ∃ H : Subgroup (M ≃+* M), S ⊆ H ∧ Finite H ∧ IsGaloisStable D H ∧ H ≤ automorphisms Y M ∧
      ∀ σ ∈ H, ‖Unitriangular.map
        (restrictAutomorphism D σ) g / Unitriangular.map D.subtype g‖ ≤ 1 := by
  let i : Gal(M/D) →* (M ≃+* M) := ⟨⟨AlgEquiv.toRingEquiv, rfl⟩, fun _ _ => rfl⟩
  let act := MulAut.conj.comp i
  let T := ⋃ γ, (act γ) '' S
  have hm (γ) (σ) (h : σ ∈ S) : act γ σ ∈ T := Set.mem_iUnion.mpr ⟨γ, _, h, rfl⟩
  let K := frameAutomorphisms (Unitriangular.map (algebraMap D M) g)
  have hK (γ : Gal(M/D)) : γ.toRingEquiv ∈ K := by
    refine ⟨iso γ, ?_⟩
    rw [← Unitriangular.map_comp, show γ.toRingEquiv.toRingHom.comp (algebraMap D M) =
      algebraMap D M from
      RingHom.ext γ.commutes, div_self', norm_one]
  have incl : Subgroup.closure T ≤ automorphisms Y M ⊓ K := by
    refine (Subgroup.closure_le _).mpr (fun τ ht => ?_)
    obtain ⟨γ, σ, hs, rfl⟩ := Set.mem_iUnion.mp ht
    have hk : σ ∈ K := ⟨automorphisms.isometry (hd _ hs),
        (norm_restrict_ratio σ g).symm.trans_le (hc _ hs)⟩
    refine ⟨automorphisms.conj (hd _ hs) γ.toRingEquiv
      ((iso γ).norm_map_of_map_zero (map_zero γ)) (fun x hx => γ.commutes ⟨x, hY hx⟩),
      K.mul_mem (K.mul_mem (hK γ) hk) (K.inv_mem (hK γ))⟩
  obtain ⟨_, hb⟩ := hx.independent.exists_pMonomialBound
  refine ⟨Subgroup.closure T, ?_, automorphisms.finite_closure hx hb hxY
    (Set.finite_iUnion fun _ => hS.image _) (fun _ h => (incl (Subgroup.subset_closure h)).1),
    ?_, incl.trans inf_le_left, fun σ h => (norm_restrict_ratio σ g).trans_le (incl h).2.2⟩
  · intro σ h
    apply Subgroup.subset_closure
    simpa using hm 1 σ h
  · intro γ
    change Subgroup.closure T ≤ (Subgroup.closure T).comap (act γ).toMonoidHom
    refine (Subgroup.closure_le _).mpr (fun τ ht => Subgroup.subset_closure ?_)
    obtain ⟨u, σ, hs, rfl⟩ := Set.mem_iUnion.mp ht
    change act γ (act u σ) ∈ T
    simpa [map_mul] using hm (γ * u) σ hs

end MarkedEmbedding

end OAI.AlgebraicGeometry.Resolution.Arcs
end
-- <<< OAI.AlgebraicGeometry.Resolution.Arcs.MarkedEmbedding

