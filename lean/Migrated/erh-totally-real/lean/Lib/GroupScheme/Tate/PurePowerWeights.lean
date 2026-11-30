import Lib.General.NumberTheory.CarryWeight
import Lib.GroupScheme.Tate.CarryWeightMinimum
import Lib.GroupScheme.Tate.LeadingCoefficient
import Lib.GroupScheme.Tate.OccupiedRows
import Lib.GroupScheme.Tate.ScaledMulPi
import Mathlib

/-!
# The weights of the pure Frobenius powers

Setting: `p ≥ 2`, `h ≥ 1` rows of lengths `d s`, ramification index `ram`, radii
`ρ = radius p h (d / ram)`, a normed field `K`, `π0 : K` of norm `p ^ (-1 / ram)` and `t s : K` of
norm `p ^ (-ρ s)`, so that the scaling factor `lam (s, i) = t s * π0 ^ i` has norm
`p ^ (-(ρ s + i / ram))`.

The radii satisfy `p ^ E · ρ i = ρ (i + E) + ∑ e < E, p ^ (E - 1 - e) · d (i + e + 1) / ram`.

* `pow_mul_radius_of_free`: if the `E` rows after `i` are unoccupied, then
  `p ^ E · ρ i = ρ (i + E)`.
* `radius_le_pow_mul_radius`, `radius_lt_pow_mul_radius`: in general `ρ (i + E) ≤ p ^ E · ρ i`,
  with strict inequality when one of the `E` rows after `i` is occupied.
* `norm_mul_lam_pow_lt_one`: let `s₀` be an occupied row whose next `dd` rows are unoccupied, and
  let `cj` have the inverse norm of `lam (s₀, 0) ^ (p ^ dd)`. Then `cj · lam x ^ (p ^ k)` has norm
  below one for every other pure power `x ^ (p ^ k)` whose row `x + k` is the row `s₀ + dd`.

This is the comparison of the pure Frobenius powers used by the scaled-defect theorem
(node H1.G4).
-/

open Finset

open Tate.CarryWeightMinimum Tate.LeadingCoefficient Tate.OccupiedRows Tate.ScaledMulPi

namespace Tate.PurePowerWeights

variable {p h ram : ℕ} {d : ℕ → ℕ}

/-- If the `E` rows after the row `i` are unoccupied, then `p ^ E · ρ i = ρ (i + E)`. -/
theorem pow_mul_radius_of_free (hp : 2 ≤ p) (hh : 0 < h) {i E : ℕ}
    (hfree : ∀ n, 1 ≤ n → n ≤ E → d ((i + n) % h) = 0) :
    (p : ℚ) ^ E * New.CarryWeight.radius p h (rowCost d ram) i =
      New.CarryWeight.radius p h (rowCost d ram) ((i + E) % h) := by
  rw [New.CarryWeight.pow_mul_radius hp hh (rowCost d ram) i E, Finset.sum_eq_zero, add_zero]
  intro e he
  have he' : e < E := Finset.mem_range.mp he
  have h0 : d ((i + e + 1) % h) = 0 := hfree (e + 1) (by omega) (by omega)
  unfold rowCost
  rw [h0, Nat.cast_zero, zero_div, mul_zero]

/-- The radius of the row `i + E` is at most `p ^ E` times the radius of the row `i`. -/
theorem radius_le_pow_mul_radius (hp : 2 ≤ p) (hh : 0 < h) (d : ℕ → ℕ) (ram : ℕ) (i E : ℕ) :
    New.CarryWeight.radius p h (rowCost d ram) ((i + E) % h) ≤
      (p : ℚ) ^ E * New.CarryWeight.radius p h (rowCost d ram) i := by
  rw [New.CarryWeight.pow_mul_radius hp hh (rowCost d ram) i E]
  have hsum : 0 ≤ ∑ e ∈ range E, (p : ℚ) ^ (E - 1 - e) * rowCost d ram ((i + e + 1) % h) :=
    Finset.sum_nonneg fun e _ ↦ mul_nonneg (by positivity) (rowCost_nonneg d ram _)
  linarith

/-- If one of the `E` rows after the row `i` is occupied, then the radius of the row `i + E` is
less than `p ^ E` times the radius of the row `i`. -/
theorem radius_lt_pow_mul_radius (hp : 2 ≤ p) (hh : 0 < h) (hram : 0 < ram) {i E n : ℕ}
    (hn1 : 1 ≤ n) (hnE : n ≤ E) (hocc : 0 < d ((i + n) % h)) :
    New.CarryWeight.radius p h (rowCost d ram) ((i + E) % h) <
      (p : ℚ) ^ E * New.CarryWeight.radius p h (rowCost d ram) i := by
  rw [New.CarryWeight.pow_mul_radius hp hh (rowCost d ram) i E]
  have hp0 : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (by omega : 0 < p)
  have hidx : i + (n - 1) + 1 = i + n := by omega
  have hsum : 0 < ∑ e ∈ range E, (p : ℚ) ^ (E - 1 - e) * rowCost d ram ((i + e + 1) % h) := by
    refine Finset.sum_pos' (fun e _ ↦ mul_nonneg (by positivity) (rowCost_nonneg d ram _))
      ⟨n - 1, Finset.mem_range.mpr (by omega), ?_⟩
    rw [hidx]
    exact mul_pos (pow_pos hp0 _) ((rowCost_pos_iff d hram _).mp hocc)
  linarith

/-- The norm of a pure power of a scaling factor: `‖lam x‖ ^ (p ^ k)` is
`p ^ (-(p ^ k · (ρ s + i / ram)))` for `x = (s, i)`. -/
theorem norm_lam_pow {K : Type*} [NormedField K] (hp : 2 ≤ p) {t : ℕ → K} {π0 : K}
    (hπ : ‖π0‖ = (p : ℝ) ^ (-(1 / (ram : ℝ))))
    (ht : ∀ s < h, 0 < d s →
      ‖t s‖ = (p : ℝ) ^ (-((New.CarryWeight.radius p h (rowCost d ram) s : ℚ) : ℝ)))
    (x : Coord h d) (k : ℕ) :
    ‖lam t π0 x‖ ^ p ^ k =
      (p : ℝ) ^ ((-((p : ℚ) ^ k * (New.CarryWeight.radius p h (rowCost d ram) (x.1 : ℕ) +
        ((x.2 : ℕ) : ℚ) * (1 / (ram : ℚ)))) : ℚ) : ℝ) := by
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  rw [norm_lam hp hπ ht, ← Real.rpow_natCast, ← Real.rpow_mul hp0.le]
  congr 1
  push_cast
  ring

/-- **The other pure powers are small.** Let `s₀` be an occupied row whose next `dd` rows are
unoccupied, and let `cj` have the inverse norm of `lam (s₀, 0) ^ (p ^ dd)`. If the coordinate `x`
and the exponent `k` satisfy `x + k ≡ s₀ + dd` on the rows and `(x, k)` is not `((s₀, 0), dd)`,
then `‖cj‖ · ‖lam x‖ ^ (p ^ k) < 1`. -/
theorem norm_mul_lam_pow_lt_one {K : Type*} [NormedField K] (hp : 2 ≤ p) (hh : 0 < h)
    (hram : 0 < ram) {t : ℕ → K} {π0 : K}
    (hπ : ‖π0‖ = (p : ℝ) ^ (-(1 / (ram : ℝ))))
    (ht : ∀ s < h, 0 < d s →
      ‖t s‖ = (p : ℝ) ^ (-((New.CarryWeight.radius p h (rowCost d ram) s : ℚ) : ℝ)))
    (s₀ : Occ h d) {dd : ℕ} (hfree : ∀ n, 1 ≤ n → n ≤ dd → d (((s₀.1 : ℕ) + n) % h) = 0)
    {cj : K} (hcj : ‖cj‖ * ‖lam t π0 (top s₀)‖ ^ p ^ dd = 1) (x : Coord h d) (k : ℕ)
    (hrow : ((x.1 : ℕ) + k) % h = ((s₀.1 : ℕ) + dd) % h) (hne : ¬ (x = top s₀ ∧ k = dd)) :
    ‖cj‖ * ‖lam t π0 x‖ ^ p ^ k < 1 := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
  have hpq : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (by omega : 0 < p)
  have hrq : (0 : ℚ) < (ram : ℚ) := by exact_mod_cast hram
  have hx : (x.1 : ℕ) < h := x.1.isLt
  have hs : (s₀.1 : ℕ) < h := s₀.1.isLt
  have hdx : 0 < d (x.1 : ℕ) := Fin.pos x.2
  -- the norm of `cj` is positive
  have hc : 0 < ‖cj‖ := by
    rcases (norm_nonneg cj).lt_or_eq with h1 | h1
    · exact h1
    · rw [← h1, zero_mul] at hcj
      exact absurd hcj zero_ne_one
  -- the comparison of the weights
  have htop : (((top s₀).2 : ℕ) : ℚ) = 0 := by
    change ((0 : ℕ) : ℚ) = 0
    exact Nat.cast_zero
  have hq : (p : ℚ) ^ dd * (New.CarryWeight.radius p h (rowCost d ram) ((top s₀).1 : ℕ) +
        (((top s₀).2 : ℕ) : ℚ) * (1 / (ram : ℚ))) <
      (p : ℚ) ^ k * (New.CarryWeight.radius p h (rowCost d ram) (x.1 : ℕ) +
        ((x.2 : ℕ) : ℚ) * (1 / (ram : ℚ))) := by
    have h1 : (p : ℚ) ^ dd * New.CarryWeight.radius p h (rowCost d ram) ((top s₀).1 : ℕ) =
        New.CarryWeight.radius p h (rowCost d ram) (((s₀.1 : ℕ) + dd) % h) :=
      pow_mul_radius_of_free hp hh hfree
    have h2 := radius_le_pow_mul_radius (p := p) hp hh d ram (x.1 : ℕ) k
    rw [hrow] at h2
    rw [htop, zero_mul, add_zero, h1, mul_add]
    by_cases hx2 : (x.2 : ℕ) = 0
    · rw [hx2, Nat.cast_zero, zero_mul, mul_zero, add_zero]
      rcases lt_trichotomy k dd with hk | hk | hk
      · -- the row of `x` is one of the unoccupied rows after `s₀`
        exfalso
        have h3 : (x.1 : ℕ) + k ≡ (s₀.1 : ℕ) + (dd - k) + k [MOD h] := by
          have h4 : (s₀.1 : ℕ) + (dd - k) + k = (s₀.1 : ℕ) + dd := by omega
          rw [h4]
          exact hrow
        have h5 : (x.1 : ℕ) % h = ((s₀.1 : ℕ) + (dd - k)) % h := Nat.ModEq.add_right_cancel' k h3
        rw [Nat.mod_eq_of_lt hx] at h5
        have h6 := hfree (dd - k) (by omega) (by omega)
        rw [← h5] at h6
        omega
      · -- `x` is the coordinate `(s₀, 0)`
        exfalso
        subst hk
        have h5 : (x.1 : ℕ) % h = (s₀.1 : ℕ) % h := Nat.ModEq.add_right_cancel' k hrow
        rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hs] at h5
        exact hne ⟨coord_ext h5 hx2, rfl⟩
      · -- the occupied row `s₀` is among the `k` rows after the row of `x`
        have h3 : (x.1 : ℕ) + (k - dd) + dd ≡ (s₀.1 : ℕ) + dd [MOD h] := by
          have h4 : (x.1 : ℕ) + (k - dd) + dd = (x.1 : ℕ) + k := by omega
          rw [h4]
          exact hrow
        have h5 : ((x.1 : ℕ) + (k - dd)) % h = (s₀.1 : ℕ) % h :=
          Nat.ModEq.add_right_cancel' dd h3
        rw [Nat.mod_eq_of_lt hs] at h5
        have h6 : 0 < d (((x.1 : ℕ) + (k - dd)) % h) := by
          rw [h5]
          exact s₀.2
        have h7 := radius_lt_pow_mul_radius (p := p) (ram := ram) hp hh hram
          (i := (x.1 : ℕ)) (E := k) (n := k - dd) (by omega) (by omega) h6
        rw [hrow] at h7
        exact h7
    · have h3 : (0 : ℚ) < ((x.2 : ℕ) : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hx2
      have h4 : 0 < (p : ℚ) ^ k * (((x.2 : ℕ) : ℚ) * (1 / (ram : ℚ))) :=
        mul_pos (pow_pos hpq _) (mul_pos h3 (one_div_pos.mpr hrq))
      linarith
  -- the comparison of the norms
  have hlt : ‖lam t π0 x‖ ^ p ^ k < ‖lam t π0 (top s₀)‖ ^ p ^ dd := by
    rw [norm_lam_pow hp hπ ht x k, norm_lam_pow hp hπ ht (top s₀) dd]
    refine Real.rpow_lt_rpow_of_exponent_lt hp1 ?_
    exact_mod_cast neg_lt_neg hq
  calc ‖cj‖ * ‖lam t π0 x‖ ^ p ^ k < ‖cj‖ * ‖lam t π0 (top s₀)‖ ^ p ^ dd :=
        mul_lt_mul_of_pos_left hlt hc
    _ = 1 := hcj

end Tate.PurePowerWeights
