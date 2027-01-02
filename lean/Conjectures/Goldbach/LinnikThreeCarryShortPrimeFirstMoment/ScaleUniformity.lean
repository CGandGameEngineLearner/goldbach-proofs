import Mathlib
import Conjectures.Goldbach.LinnikThreeUnconditional.Basic01
import Conjectures.Goldbach.LinnikThreeCarryShortPrimeFirstMoment.Reduction

/-!
# Scale parametrisation of the three-power first moment

The frozen target of
`L-goldbach-linnik-three-carry-short-prime-first-moment` needs the three-power
first moment at the exponent scale `Nat.log 2 N / 4`, whereas the chain
`Conjectures.Goldbach.LinnikThreeUnconditional` is written at the scale
`R124.Paper.cutoff N = floor (logb 2 (N / (16 * logb 2 N)))`.

This module proves that the assembly of the chain is scale uniform.  Every
structural ingredient is already stated for an arbitrary exponent bound `L`:

* `R124.Paper.v2_nonneg`, `real_raw`, `score_square`, `quantitative_of_raw`,
  `many_distinct` and `card_cube` take `L` as a parameter;
* the analytic side `Q`, `z`, `T`, `density`, `signed_abs`, `signed_integral`,
  `Q_le`, `Q_cont`, `density_cont`, `layer_integral`, `tailMass` and `RowBounds`
  are all parametric in `L`;
* `deleteCost` does not depend on `L` at all.

Only five analytic estimates are stated with `cutoff N`: the two moment
comparisons `M₂`, `M₃`, the tail mass bound `U`, the sieve upper bound
`PairUpper` and the side moment `SideMoment`.  This module defines their scale
parametrised counterparts and proves that they alone give
`Quantitative N (L N)` for an arbitrary scale function `L`.  Specialising to
`Lscale N = Nat.log 2 N / 4` and combining with `target_of_first_moment` of the
`Reduction` module yields the frozen target.

The reduction of `M₂'`, `M₃'` to a finite model is scale uniform as well, see
`two_main_terms'` below, because `R124.Paper.Local.corr3_lower` is stated for an
arbitrary exponent bound.

## What this does not prove

The five estimates are not proved in the repository, not even at the scale
`cutoff N`.  What the repository proves unconditionally is
`R124.Paper.three_powers`, that is `Existence`: for every sufficiently large
even `N` there is a single three-power shift `h` with `N = p + q + h` for two
distinct primes `p`, `q`.  The quantitative statement `R124.Paper.Claim`, which
is `Quantitative N (cutoff N)` for all sufficiently large even `N`, is derived
only from the hypotheses `Arithmetic Subtable.large`, `PairUpper` and
`SideMoment`; none of the three is instantiated.  The row table
`Rough.Cube.full_table` covers the 47 rows selected by `Subtable.small`, while
the 144 rows selected by `Subtable.large` are not verified.

The remaining obstacle inside the tower analysis is the field
`Ready.len : Real.log N <= cutoff N`.  It is used once, in `Ready.period`, in
order to turn `bill (pool N xi) / cutoff N` into `price * xi`.  At the scale
`Lscale` the same role is played by `log_le_eight_mul_Lscale` below, with the
constant 8 instead of 1, and `R124.Paper.Tower.choose` absorbs the enlarged
constant because it selects `xi = (eps / 2) / C` with `C := toll + fare + 1`.

Consequently the gap of the task is the analytic input of the circle method at
the small scale: the sieve upper bound, the side moment, the major arc
comparison and the 144 large rows.  The present module removes the scale
mismatch from the assembly, and the module `Obstruction` packages the result
into the single statement `target_of_estimates_at`.
-/
namespace Conjectures.Goldbach.LinnikThreeCarryShortPrimeFirstMoment

open Finset Filter Topology MeasureTheory
open scoped ArithmeticFunction.vonMangoldt
open R124.Paper

noncomputable section

/-- The exponent scale of the frozen statement. -/
def Lscale (N : ℕ) : ℕ := Nat.log 2 N / 4

/-- The tail mass of the residual kernel at the scale `L N`. -/
def U' (w : ℕ → ℝ) (L : ℕ → ℕ) (N : ℕ) (a : ℝ) : ℝ :=
  tailMass (density N (L N) w (residual N)) (fun x => ‖Q (L N) x‖) a

/-- The second moment comparison at the scale `L N`. -/
def M₂' (w : ℕ → ℝ) (L : ℕ → ℕ) (N : ℕ) : ℝ :=
  V₂ N (L N) w mang - V₂ N (L N) w (residual N)

/-- The third moment comparison at the scale `L N`. -/
def M₃' (w : ℕ → ℝ) (L : ℕ → ℕ) (N : ℕ) : ℝ :=
  V₃ N (L N) w mang - V₃ N (L N) w (residual N)

/-- The sieve upper bound at the scale `L N`. -/
def PairUpper' (L : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N in EvenLarge, ∀ t ∈ cube (L N),
    sieveScore N t ≤ (3.414 + ε) * side N t + ε

/-- The side moment at the scale `L N`. -/
def SideMoment' (L : ℕ → ℕ) : Prop :=
  Upper (fun N => avg3 (L N) (fun t => side N t ^ 2)) 10

/-! ## The residual bound is scale uniform -/

theorem residual_abs' {w : ℕ → ℝ} {L : ℕ → ℕ}
    (rows : RowBounds (U' w L) 0 R124.bands) :
    Upper (fun N => |signed N (L N) w (residual N)|)
      (196960748238200 / 200000000000000) := by
  have mass := layer_integral (fun N => density_cont N (L N) w (residual N))
    (fun N => (Q_cont (L N)).norm) (fun _ _ => by unfold density; positivity)
    (fun _ _ => norm_nonneg _) (fun N x => (Q_le (L N) x).trans (by norm_num)) rows
  intro ε he
  filter_upwards [mass ε he] with N h
  exact (signed_abs N (L N) w (residual N)).trans h

/-! ## The signed lower bound is scale uniform -/

theorem signed_lower' {w : ℕ → ℝ} {L : ℕ → ℕ}
    (m₂ : Upper (M₂' w L) (1 + 0.00934))
    (m₃ : Upper (fun N => -M₃' w L N) (-(1 - 0.00934)))
    (rows : RowBounds (U' w L) 0 R124.bands) :
    ∀ᶠ N in EvenLarge, (547:ℝ) / 100000 ≤ signed N (L N) w mang := by
  filter_upwards [m₂ 0.000001 (by norm_num), m₃ 0.000001 (by norm_num),
    residual_abs' rows 0.000001 (by norm_num)] with N h₂ h₃ ha
  have a := (abs_le.mp ha).1
  unfold M₂' at h₂
  unfold M₃' at h₃
  unfold signed at a
  unfold signed
  linarith only [h₂, h₃, a]

/-! ## The first moment is scale uniform -/

theorem real_first' {w : ℕ → ℝ} {L : ℕ → ℕ} (hw : ValidWeight w)
    (m₂ : Upper (M₂' w L) (1 + 0.00934))
    (m₃ : Upper (fun N => -M₃' w L N) (-(1 - 0.00934)))
    (rows : RowBounds (U' w L) 0 R124.bands) :
    ∀ᶠ N in EvenLarge, (521:ℝ) / 100000 ≤ avg3 (L N) (raw N w) := by
  filter_upwards [signed_lower' m₂ m₃ rows] with N h
  have v : 0 ≤ V₂ N (L N) w mang := v2_nonneg N (L N) hw
  change (521:ℝ) / 100000 ≤ V₃ N (L N) w mang
  unfold signed at h
  linarith only [h, v]

/-! ## The second moment is scale uniform -/

theorem real_second' {w : ℕ → ℝ} {L : ℕ → ℕ} (hw : ValidWeight w)
    (p : PairUpper' L) (s : SideMoment' L) (hpos : ∀ᶠ N in EvenLarge, 0 < L N) :
    ∀ᶠ N in EvenLarge, avg3 (L N) (fun t => score N w t ^ 2) ≤ 800000000 := by
  filter_upwards [p 0.01 (by norm_num), s 0.01 (by norm_num), hpos] with N hp hs hl
  have lp' : (0:ℝ) < (L N:ℝ) ^ 3 := by positivity
  unfold avg3 at *
  rw [div_le_iff₀ lp'] at hs ⊢
  have bound := sum_le_sum (s := cube (L N)) (fun t ht => score_square hw N t (hp t ht))
  rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, card_cube,
    Nat.cast_pow] at bound
  linarith only [bound, hs, lp']

/-! ## Assembly at an arbitrary scale -/

/-- The five analytic estimates at the scale `L` give `Quantitative N (L N)`. -/
theorem quantitative_of_scale {w : ℕ → ℝ} {L : ℕ → ℕ} (hw : ValidWeight w)
    (hbig : ∀ᶠ N in EvenLarge, 10 ^ 20 ≤ L N)
    (m₂ : Upper (M₂' w L) (1 + 0.00934))
    (m₃ : Upper (fun N => -M₃' w L N) (-(1 - 0.00934)))
    (rows : RowBounds (U' w L) 0 R124.bands)
    (p : PairUpper' L) (s : SideMoment' L) :
    ∀ᶠ N in EvenLarge, Quantitative N (L N) := by
  have hcost : ∀ᶠ N in EvenLarge, deleteCost N ≤ 1 / 100000 :=
    (deleteCost_tendsto.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1 / 100000))).filter_mono
      inf_le_left
  have hn : ∀ᶠ N in EvenLarge, 2 ≤ N := (eventually_ge_atTop 2).filter_mono inf_le_left
  have hpos : ∀ᶠ N in EvenLarge, 0 < L N := by
    filter_upwards [hbig] with N h
    omega
  filter_upwards [hn, hbig, hcost, real_first' hw m₂ m₃ rows, real_second' hw p s hpos]
    with N hN hl hc h1 h2
  exact quantitative_of_raw hw hN hl hc h1 h2

/-! ## The finite model comparison is scale uniform

The two moment comparisons `M₂`, `M₃` are reduced in the chain to a finite model
`f : ZMod q -> R` through `R124.Paper.Local.Comparison` and
`R124.Paper.Local.two_main_terms`.  The only scale dependent ingredient of that
reduction is the hypothesis `0 < cutoff N` used to feed `corr3_lower`, which is
itself stated for an arbitrary exponent bound.  Hence the reduction is scale
uniform as well.
-/

/-- The finite model comparison at the scale `L`. -/
def Comparison' (w : ℕ → ℝ) (L : ℕ → ℕ) (q : ℕ) [NeZero q] (f : ZMod q → ℝ) (ε : ℝ) : Prop :=
  (∑ x, f x = q) ∧ (∑ x, f x ^ 2 ≤ (1.00934 + ε) * q) ∧
    ∀ᶠ N in EvenLarge, M₂' w L N ≤ R124.Paper.Local.corr f N + ε ∧
      R124.Paper.Local.corr3 f N (L N) ≤ M₃' w L N + ε

/-- The two moment comparisons at the scale `L` follow from the finite model
comparison at the scale `L`. -/
theorem two_main_terms' {w : ℕ → ℝ} {L : ℕ → ℕ}
    (hpos : ∀ᶠ N in EvenLarge, 0 < L N)
    (models : ∀ ε : ℝ, 0 < ε →
      ∃ q : ℕ, ∃ _ : NeZero q, ∃ f : ZMod q → ℝ, Comparison' w L q f ε) :
    Upper (M₂' w L) (1 + 0.00934) ∧ Upper (fun N => -M₃' w L N) (-(1 - 0.00934)) := by
  constructor <;> intro ε he <;> obtain ⟨q, hq, f, m, e, approach⟩ := models (ε / 2) (by positivity)
  · filter_upwards [approach] with N h
    have upper := (R124.Paper.Local.correlation (N : ZMod q) m e).2
    linarith only [h.1, upper]
  · filter_upwards [approach, hpos] with N h hl
    have lower := R124.Paper.Local.corr3_lower N (by omega : 0 < L N) m e
    linarith only [h.2, lower]


/-! ## Specialisation to the scale of the frozen statement -/

theorem log_ge_eventually (k : ℕ) : ∀ᶠ N : ℕ in atTop, k ≤ Nat.log 2 N := by
  filter_upwards [eventually_ge_atTop (2 ^ k)] with N hN
  exact Nat.le_log_of_pow_le (by norm_num) hN

theorem hbig_scale : ∀ᶠ N : ℕ in atTop, 10 ^ 20 ≤ Lscale N := by
  filter_upwards [log_ge_eventually (4 * 10 ^ 20)] with N hN
  unfold Lscale
  omega

/-- The frozen target follows from the five analytic estimates at the exponent
scale `Nat.log 2 N / 4`. -/
theorem target_of_scale_estimates {w : ℕ → ℝ} (hw : ValidWeight w)
    (m₂ : Upper (M₂' w Lscale) (1 + 0.00934))
    (m₃ : Upper (fun N => -M₃' w Lscale N) (-(1 - 0.00934)))
    (rows : RowBounds (U' w Lscale) 0 R124.bands)
    (p : PairUpper' Lscale)
    (s : SideMoment' Lscale) :
    Target := by
  have hbig : ∀ᶠ N in EvenLarge, 10 ^ 20 ≤ Lscale N := hbig_scale.filter_mono inf_le_left
  have hQ := quantitative_of_scale hw hbig m₂ m₃ rows p s
  have hA := eventually_inf_principal.1 hQ
  have hB : ∀ᶠ N : ℕ in atTop, Even N → Quantitative N (Nat.log 2 N / 4) := by
    filter_upwards [hA] with N hN he
    exact hN (Nat.even_iff.mp he)
  exact target_of_first_moment hB

/-! ## The replacement for the field `len` of `Ready`

The tower analysis uses `Ready.len : Real.log N <= cutoff N` exactly once, in
`Ready.period`, in order to turn `bill (pool N xi) / cutoff N` into `price * xi`.
At the scale `Lscale` the same role is played by the inequality below, with the
constant 8 instead of 1.

The enlarged constant is harmless: `R124.Paper.Tower.choose` selects
`xi = (eps / 2) / C` with `C := toll + fare + 1`, so any fixed enlargement of
`fare` is absorbed by the adaptive choice of `xi`, and the conclusion
`overall N xi <= eps` is unchanged.
-/

theorem log_le_eight_mul_Lscale : ∀ᶠ N : ℕ in atTop,
    Real.log (N : ℝ) ≤ 8 * (Lscale N : ℝ) := by
  have hm : ∀ᶠ N : ℕ in atTop, 8 ≤ Nat.log 2 N := log_ge_eventually 8
  filter_upwards [hm] with N hN
  unfold Lscale
  have hfloor : Real.logb 2 (N : ℝ) ≤ (Nat.log 2 N : ℝ) + 1 := by
    have h1 : (Nat.log 2 N : ℝ) = (⌊Real.logb 2 (N : ℝ)⌋₊ : ℝ) := by
      exact_mod_cast (Real.natFloor_logb_natCast 2 N).symm
    rw [h1]
    have h2 := Nat.lt_floor_add_one (Real.logb 2 (N : ℝ))
    linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog21 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hN1 : 1 ≤ N := by
    by_contra h0
    have hz : N = 0 := by omega
    rw [hz] at hN
    simp at hN
  have hlogbnn : 0 ≤ Real.logb 2 (N : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast hN1)
  have hlogb : Real.logb 2 (N : ℝ) * Real.log 2 = Real.log (N : ℝ) := by
    rw [Real.logb]
    exact div_mul_cancel₀ (Real.log (N : ℝ)) hlog2.ne'
  have hlogN : Real.log (N : ℝ) ≤ (Nat.log 2 N : ℝ) + 1 := by
    have hmul : Real.logb 2 (N : ℝ) * Real.log 2 ≤ ((Nat.log 2 N : ℝ) + 1) * 1 := by
      have a : Real.logb 2 (N : ℝ) * Real.log 2 ≤ Real.logb 2 (N : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hlog21 hlogbnn
      have b : Real.logb 2 (N : ℝ) * 1 ≤ ((Nat.log 2 N : ℝ) + 1) * 1 := by linarith
      linarith
    linarith
  have hdivN : Nat.log 2 N + 1 ≤ 8 * (Nat.log 2 N / 4) := by omega
  have hdiv : (Nat.log 2 N : ℝ) + 1 ≤ 8 * ((Nat.log 2 N / 4 : ℕ) : ℝ) := by
    exact_mod_cast hdivN
  linarith


end

end Conjectures.Goldbach.LinnikThreeCarryShortPrimeFirstMoment
