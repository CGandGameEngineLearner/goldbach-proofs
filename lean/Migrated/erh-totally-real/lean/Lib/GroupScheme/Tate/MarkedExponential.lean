import Lib.GroupScheme.Tate.ScaledExponential
import Lib.GroupScheme.Tate.CharacterValuation
import Lib.GroupScheme.Tate.ScaledEndomorphisms
import Lib.GroupScheme.Tate.OccupiedRows
import Lib.GroupScheme.Tate.ScaledMulPi
import Lib.GroupScheme.Tate.LeadingCoefficient
import Mathlib

/-!
# The scaled exponential of `[p]` in marked parameters (node H1.A5′(d))

Source: `h1-full-proof-audit.md`, §5: "The scaled exponential is integral; modulo the maximal
ideal it is the sum of the pure Frobenius powers coming from earlier marked positions".

Setting: `p` a prime number, `h ≥ 1` rows of lengths `d s`, ramification index `ram ≥ 1`, an
ultrametric normed field `K`, an element `π0` of norm `p ^ (-1 / ram)`, and scalars `t s` of norm
`p ^ (-ρ s)`, where `ρ` is the radius of the row. The families `P` and `G` are the coordinate
series of the endomorphisms `[π]` and `[p]` in the marked parameters `X_(s,i)`. The scaled family
of `G` is `p · W`, with `W = ScaledEndomorphisms.W t π0 p G`.

This file assembles `Tate.ScaledEndomorphisms` (`W` is integral and `W x ≡ X x` modulo degree 2),
`Tate.CharacterValuation.W_shape` (the shape of `W` modulo the maximal ideal) and
`Tate.ScaledExponential` (the logarithm and the exponential of `p · W`).

* `exists_marked_exponential`: when the leading coefficients of `[π]` are units, the family
  `p · W` has an integral logarithm `L`, congruent to `W` modulo `p`, and an integral exponential
  `E`, the two-sided inverse of `L`, with `(p · W) ∘ E = E ∘ (p · X)`. In degree at least two, the
  series `E_(s,i)` with `i > 0` has no unit coefficient; the unit coefficients of `E_(s,0)` are
  at the exponents `p ^ gap s • m` with `m` the exponent of a unit coefficient of `E_(prev s,0)`;
  and the pure powers `X_(prev^k s,0) ^ p ^ (gap s + ⋯ + gap (prev^(k-1) s))` have unit
  coefficients in `E_(s,0)`.
* `exists_marked_exponential_of_point`: the same conclusion, when `‖p‖ = p⁻¹` and the last-row
  series of `[π]` vanish at a point `ξ` with `‖ξ_(s,0)‖ = p ^ (-ρ s)` and `ξ_(s,i) = 0` for
  `i > 0`; the scalars are `t s = ξ_(s,0)`.
-/

open Finset MvPowerSeries

open Tate.CarryWeightMinimum Tate.LeadingCoefficient Tate.ScaledMulPi Tate.ScaledEndomorphisms
  Tate.OccupiedRows Tate.CharacterValuation Tate.ScaledExponential

namespace Tate.MarkedExponential

/-- **The scaled exponential of `[p]` in marked parameters** (node H1.A5′(d); audit §5). Let `P`
and `G` be the coordinate series of `[π]` and `[p]` in the marked parameters, with the leading
coefficients of `[π]` units, and write the scaled family of `G` as `p · W`. Then `p · W` has a
logarithm `L` (`L x ≡ X x` modulo degree 2, `L x ∘ (p · W) = p · L x`) which is integral and
congruent to `W` modulo `p`, and `L` has a two-sided inverse `E`, which is integral, with
`E x ≡ X x` modulo degree 2 and `(p · W x) ∘ E = E x ∘ (p · X)`. Moreover, in degree at least two:
the coefficients of `E_(s,i)`, `i > 0`, have norm below one; the coefficient of `E_(s,0)` at `a`
has norm one exactly when `a = p ^ gap s • m` with the coefficient of `E_(prev s,0)` at `m` of
norm one; and the coefficient of `E_(s,0)` at the pure power
`X_(prev^k s,0) ^ p ^ (gap s + gap (prev s) + ⋯ + gap (prev^(k-1) s))` has norm one. -/
theorem exists_marked_exponential {p h ram : ℕ} {d : ℕ → ℕ} {K : Type*} [NormedField K]
    [IsUltrametricDist K] [hp : Fact p.Prime] (hh : 0 < h) (hram : 0 < ram) {t : ℕ → K} {π0 : K}
    (hπ : ‖π0‖ = (p : ℝ) ^ (-(1 / (ram : ℝ))))
    (ht : ∀ s < h, 0 < d s →
      ‖t s‖ = (p : ℝ) ^ (-((New.CarryWeight.radius p h (rowCost d ram) s : ℚ) : ℝ)))
    (hc0 : (p : K) ≠ 0) (hc : ‖(p : K)‖ ≤ ‖π0‖)
    {P G : Coord h d → MvPowerSeries (Coord h d) K}
    -- the endomorphism `[π]`
    (hPint : ∀ x a, ‖coeff a (P x)‖ ≤ 1) (hPconst : ∀ x, constantCoeff (P x) = 0)
    (hPchar : ∀ x a, coeff a (P x) ≠ 0 → ((p : ℤ) ^ h - 1) ∣
      (∑ s ∈ Finset.range h, (rowSum d (toFamily d a) s : ℤ) * (p : ℤ) ^ s) - (p : ℤ) ^ (x.1 : ℕ))
    (hshift : ∀ x y : Coord h d, (x.2 : ℕ) + 1 < d x.1 → coeff (Finsupp.single y 1) (P x) =
      if ((y.1 : ℕ) = x.1 ∧ (y.2 : ℕ) = (x.2 : ℕ) + 1) then 1 else 0)
    (hlast : ∀ x y : Coord h d, (x.2 : ℕ) + 1 = d x.1 → (y.1 : ℕ) = x.1 →
      ‖coeff (Finsupp.single y 1) (P x)‖ ≤ ‖π0‖ ^ (d x.1 - (y.2 : ℕ)))
    (hlast0 : ∀ x y : Coord h d, (x.2 : ℕ) + 1 = d x.1 → (y.1 : ℕ) = x.1 → (y.2 : ℕ) = 0 →
      ‖coeff (Finsupp.single y 1) (P x)‖ = ‖π0‖ ^ (d x.1 - (y.2 : ℕ)))
    -- the endomorphism `[p]`
    (hGint : ∀ x a, ‖coeff a (G x)‖ ≤ 1) (hGconst : ∀ x, constantCoeff (G x) = 0)
    (hGchar : ∀ x a, coeff a (G x) ≠ 0 → ((p : ℤ) ^ h - 1) ∣
      (∑ s ∈ Finset.range h, (rowSum d (toFamily d a) s : ℤ) * (p : ℤ) ^ s) - (p : ℤ) ^ (x.1 : ℕ))
    (hGlin : ∀ x y, coeff (Finsupp.single y 1) (G x) = if y = x then (p : K) else 0)
    (hcomm : ∀ x, (G x).subst P = (P x).subst G)
    (hlead : ∀ (s : Occ h d) (x : Coord h d), (x.1 : ℕ) = s.1 → (x.2 : ℕ) + 1 = d s.1 →
      ‖coeff (Finsupp.single (top (prevPerm s)) (p ^ gap s)) (P x)‖ = 1)
    (hpK : ‖(p : K)‖ < 1) :
    ∃ L E : Coord h d → MvPowerSeries (Coord h d) K,
      (∀ x, constantCoeff (L x) = 0) ∧
      (∀ x y, coeff (Finsupp.single y 1) (L x) = if y = x then 1 else 0) ∧
      (∀ x a, ‖coeff a (L x)‖ ≤ 1) ∧
      (∀ x, (L x).subst (fun y ↦ C (p : K) * W t π0 (p : K) G y) = C (p : K) * L x) ∧
      (∀ x a, ‖coeff a (L x) - coeff a (W t π0 (p : K) G x)‖ ≤ ‖(p : K)‖) ∧
      (∀ x a, ‖coeff a (E x)‖ ≤ 1) ∧ (∀ x, constantCoeff (E x) = 0) ∧
      (∀ x y, coeff (Finsupp.single y 1) (E x) = if y = x then 1 else 0) ∧
      (∀ x, (L x).subst E = X x) ∧ (∀ x, (E x).subst L = X x) ∧
      (∀ x, (C (p : K) * W t π0 (p : K) G x).subst E =
        (E x).subst (fun y ↦ C (p : K) * X y)) ∧
      (∀ x a, (x.2 : ℕ) ≠ 0 → 2 ≤ a.degree → ‖coeff a (E x)‖ < 1) ∧
      (∀ (s : Occ h d) (a : Coord h d →₀ ℕ), 2 ≤ a.degree →
        (‖coeff a (E (top s))‖ = 1 ↔
          ∃ m, a = p ^ gap s • m ∧ ‖coeff m (E (top (prevPerm s)))‖ = 1)) ∧
      ∀ (s : Occ h d) (k : ℕ),
        ‖coeff (Finsupp.single (top ((prevPerm : Equiv.Perm (Occ h d))^[k] s))
          (p ^ ∑ j ∈ Finset.range k, gap ((prevPerm : Equiv.Perm (Occ h d))^[j] s)))
          (E (top s))‖ = 1 := by
  have hp2 : 2 ≤ p := hp.out.two_le
  have hW := norm_coeff_W_le_one hp2 hh hram hπ ht hc0 hc hPint hPconst hPchar hshift hlast
    hlast0 hGint hGconst hGchar hGlin hcomm
  have hW0 := constantCoeff_W t π0 (p : K) hGconst
  have hW1 := coeff_single_W hp2 hπ ht hc0 hGlin
  obtain ⟨hWlt, hWeq⟩ := W_shape hp2 hh hram hπ ht hc0 hc hPint hPconst hPchar hshift hlast
    hlast0 hGint hGconst hGchar hGlin hcomm hlead
  obtain ⟨L, hL0, hL1, hfe, hL, hLW⟩ := exists_integral_logarithm hc0 hpK hW hW0 hW1
  obtain ⟨E, hE, hE0, hE1, hLE, hEL, hcommE, hWE'⟩ :=
    exists_integral_exponential hc0 hW0 hL0 hL1 hfe hL hLW
  have hWE : ∀ (x : Coord h d) (a : Coord h d →₀ ℕ),
      ‖coeff a ((W t π0 (p : K) G x).subst E) -
        coeff a (X x : MvPowerSeries (Coord h d) K)‖ < 1 :=
    fun x a ↦ (hWE' x a).trans_lt hpK
  have hg : ∀ s : Occ h d, 1 ≤ gap s := fun s ↦ (gap_spec s).1
  refine ⟨L, E, hL0, hL1, hL, hfe, hLW, hE, hE0, hE1, hLE, hEL, hcommE, fun x a hx ha ↦ ?_,
    fun s a ha ↦ ?_, fun s k ↦ ?_⟩
  · exact norm_coeff_exp_lt_one hW0 hW1 hWlt hE hE0 hWE
      (fun h0 ↦ hx ((mem_range_top_iff x).mp h0)) ha
  · exact norm_coeff_exp_eq_one_iff hpK top_injective hg hW0 hW1 hWlt hWeq hE hE0 hWE s ha
  · exact norm_coeff_exp_chain hpK top_injective hg hW0 hW1 hWlt hWeq hE hE0 hE1 hWE s k

/-- **The scaled exponential of `[p]` in marked parameters, from a torsion point** (node
H1.A5′(d); audit §5). Let `‖p‖ = p⁻¹`, let `P` and `G` be the coordinate series of `[π]` and `[p]`
in the marked parameters, and let `ξ` be a point with `‖ξ_(s,0)‖ = p ^ (-ρ s)` and `ξ_(s,i) = 0`
for `i > 0`, at which the last-row series of `[π]` vanish. Then there are scalars `t s` of norm
`p ^ (-ρ s)` (namely `t s = ξ_(s,0)`) for which the conclusion of `exists_marked_exponential`
holds: the scaled family `p · W` of `G` has an integral logarithm `L`, congruent to `W` modulo
`p`, with an integral two-sided inverse `E`, whose unit coefficients in degree at least two are
those of the pure Frobenius powers coming from the earlier occupied rows. -/
theorem exists_marked_exponential_of_point {p h ram : ℕ} {d : ℕ → ℕ} {K : Type*}
    [NormedField K] [IsUltrametricDist K] [hp : Fact p.Prime] (hh : 0 < h) (hram : 0 < ram)
    (hpKeq : ‖(p : K)‖ = (p : ℝ)⁻¹) {π0 : K} (hπ : ‖π0‖ = (p : ℝ) ^ (-(1 / (ram : ℝ))))
    {P G : Coord h d → MvPowerSeries (Coord h d) K}
    -- the endomorphism `[π]`
    (hPint : ∀ x a, ‖coeff a (P x)‖ ≤ 1) (hPconst : ∀ x, constantCoeff (P x) = 0)
    (hPchar : ∀ x a, coeff a (P x) ≠ 0 → ((p : ℤ) ^ h - 1) ∣
      (∑ s ∈ Finset.range h, (rowSum d (toFamily d a) s : ℤ) * (p : ℤ) ^ s) - (p : ℤ) ^ (x.1 : ℕ))
    (hshift : ∀ x y : Coord h d, (x.2 : ℕ) + 1 < d x.1 → coeff (Finsupp.single y 1) (P x) =
      if ((y.1 : ℕ) = x.1 ∧ (y.2 : ℕ) = (x.2 : ℕ) + 1) then 1 else 0)
    (hlast : ∀ x y : Coord h d, (x.2 : ℕ) + 1 = d x.1 → (y.1 : ℕ) = x.1 →
      ‖coeff (Finsupp.single y 1) (P x)‖ ≤ ‖π0‖ ^ (d x.1 - (y.2 : ℕ)))
    (hlast0 : ∀ x y : Coord h d, (x.2 : ℕ) + 1 = d x.1 → (y.1 : ℕ) = x.1 → (y.2 : ℕ) = 0 →
      ‖coeff (Finsupp.single y 1) (P x)‖ = ‖π0‖ ^ (d x.1 - (y.2 : ℕ)))
    -- the endomorphism `[p]`
    (hGint : ∀ x a, ‖coeff a (G x)‖ ≤ 1) (hGconst : ∀ x, constantCoeff (G x) = 0)
    (hGchar : ∀ x a, coeff a (G x) ≠ 0 → ((p : ℤ) ^ h - 1) ∣
      (∑ s ∈ Finset.range h, (rowSum d (toFamily d a) s : ℤ) * (p : ℤ) ^ s) - (p : ℤ) ^ (x.1 : ℕ))
    (hGlin : ∀ x y, coeff (Finsupp.single y 1) (G x) = if y = x then (p : K) else 0)
    (hcomm : ∀ x, (G x).subst P = (P x).subst G)
    -- the torsion point
    (ξ : Coord h d → K)
    (hξ : ∀ x : Coord h d, (x.2 : ℕ) = 0 → ‖ξ x‖ =
      (p : ℝ) ^ (-((New.CarryWeight.radius p h (rowCost d ram) (x.1 : ℕ) : ℚ) : ℝ)))
    (hξ0 : ∀ x : Coord h d, (x.2 : ℕ) ≠ 0 → ξ x = 0)
    (hPξ : ∀ x : Coord h d, (x.2 : ℕ) + 1 = d x.1 →
      HasSum (fun a : Coord h d →₀ ℕ ↦ coeff a (P x) * a.prod fun y n ↦ ξ y ^ n) 0) :
    ∃ t : ℕ → K, (∀ s < h, 0 < d s →
        ‖t s‖ = (p : ℝ) ^ (-((New.CarryWeight.radius p h (rowCost d ram) s : ℚ) : ℝ))) ∧
      ∃ L E : Coord h d → MvPowerSeries (Coord h d) K,
        (∀ x, constantCoeff (L x) = 0) ∧
        (∀ x y, coeff (Finsupp.single y 1) (L x) = if y = x then 1 else 0) ∧
        (∀ x a, ‖coeff a (L x)‖ ≤ 1) ∧
        (∀ x, (L x).subst (fun y ↦ C (p : K) * W t π0 (p : K) G y) = C (p : K) * L x) ∧
        (∀ x a, ‖coeff a (L x) - coeff a (W t π0 (p : K) G x)‖ ≤ ‖(p : K)‖) ∧
        (∀ x a, ‖coeff a (E x)‖ ≤ 1) ∧ (∀ x, constantCoeff (E x) = 0) ∧
        (∀ x y, coeff (Finsupp.single y 1) (E x) = if y = x then 1 else 0) ∧
        (∀ x, (L x).subst E = X x) ∧ (∀ x, (E x).subst L = X x) ∧
        (∀ x, (C (p : K) * W t π0 (p : K) G x).subst E =
          (E x).subst (fun y ↦ C (p : K) * X y)) ∧
        (∀ x a, (x.2 : ℕ) ≠ 0 → 2 ≤ a.degree → ‖coeff a (E x)‖ < 1) ∧
        (∀ (s : Occ h d) (a : Coord h d →₀ ℕ), 2 ≤ a.degree →
          (‖coeff a (E (top s))‖ = 1 ↔
            ∃ m, a = p ^ gap s • m ∧ ‖coeff m (E (top (prevPerm s)))‖ = 1)) ∧
        ∀ (s : Occ h d) (k : ℕ),
          ‖coeff (Finsupp.single (top ((prevPerm : Equiv.Perm (Occ h d))^[k] s))
            (p ^ ∑ j ∈ Finset.range k, gap ((prevPerm : Equiv.Perm (Occ h d))^[j] s)))
            (E (top s))‖ = 1 := by
  have hp2 : 2 ≤ p := hp.out.two_le
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
  have hpK1 : ‖(p : K)‖ < 1 := by
    rw [hpKeq]
    exact inv_lt_one_of_one_lt₀ hp1
  have hpne : (p : K) ≠ 0 := norm_ne_zero_iff.mp (by rw [hpKeq]; exact (inv_pos.mpr hp0).ne')
  have hc : ‖(p : K)‖ ≤ ‖π0‖ := by
    have hr : (1 : ℝ) ≤ (ram : ℝ) := by exact_mod_cast hram
    rw [hpKeq, hπ, ← Real.rpow_neg_one]
    refine Real.rpow_le_rpow_of_exponent_le hp1.le (neg_le_neg ?_)
    rw [div_le_one (by linarith)]
    exact hr
  obtain ⟨t, htdef⟩ : ∃ t : ℕ → K, ∀ s, t s =
      if hs : s < h ∧ 0 < d s then ξ ⟨⟨s, hs.1⟩, ⟨0, hs.2⟩⟩ else 1 := ⟨_, fun _ ↦ rfl⟩
  have ht : ∀ s < h, 0 < d s →
      ‖t s‖ = (p : ℝ) ^ (-((New.CarryWeight.radius p h (rowCost d ram) s : ℚ) : ℝ)) := by
    intro s hs hd
    rw [htdef, dite_eq_left ⟨hs, hd⟩]
    exact hξ _ rfl
  have hlead := norm_coeff_lead hp2 hh hram hπ hPint hPconst hPchar hlast0 ξ hξ hξ0 hPξ
  exact ⟨t, ht, exists_marked_exponential hh hram hπ ht hpne hc hPint hPconst hPchar hshift
    hlast hlast0 hGint hGconst hGchar hGlin hcomm hlead hpK1⟩

end Tate.MarkedExponential
