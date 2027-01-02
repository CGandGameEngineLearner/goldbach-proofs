import Mathlib
import Conjectures.Goldbach.LinnikThreeCarryExceptionTransfer
import Conjectures.Goldbach.LinnikThreeCarryShortPrimeFirstMoment.Transfer

/-!
# Characterisation of the frozen target

The frozen target `Target` of
`L-goldbach-linnik-three-carry-short-prime-first-moment` is a first moment lower
bound for the prime pair weight `R` over the three-carry shifts
`d e = 2^(e 0 + 1) + 2^e 1 + 2^e 2`, at the exponent scale
`Nat.log 2 N / 4`.

This module pins down how hard the target is.  Together with
`shortPrimeFirstMoment_of_target` of the `Transfer` module, it exhibits the
quantitative binary Goldbach lower bound as the exact obstruction:

* `target_of_primePairLower` : if every sufficiently large even `m` satisfies
  `R m >= b * m` for some fixed `b > 0`, then `Target` holds.  The proof is a
  direct application of the verified exception transfer
  `Conjectures.Goldbach.LinnikThreeCarryExceptionTransfer`, which bounds the
  number of exceptional `n` in `(X, 2X]` by twice the number of even `m` in
  `(X/2, X]` or `(X, 2X]` with `R m < b * m`.  Under the hypothesis that set is
  empty, so there are no exceptions at all.
* `shortPrimeFirstMoment_of_target` : conversely, `Target` supplies a single
  three-power shift with `R (N - h) >= c * N`.

So the target is implied by the quantitative binary Goldbach lower bound, and it
implies a single shift version of the three-power first moment.  Neither
direction is unconditional: `R m >= b * m` for every large even `m` is a
quantitative form of the binary Goldbach problem, and the verified three-power
chain only supplies a nonzero weight.

The reduction of the `Reduction` module reaches the same target from a
different input, namely `R124.Paper.Quantitative N (Nat.log 2 N / 4)`.  The
two routes are complementary descriptions of the same open core.
-/

namespace Conjectures.Goldbach.LinnikThreeCarryShortPrimeFirstMoment

open Finset

/-- The exponent range of the frozen statement. -/
def Lf (n : ℕ) : ℕ := Nat.log 2 n / 4

/-- The first moment over the three-carry shifts at scale `Lf n`. -/
noncomputable def S (n : ℕ) : ℝ :=
  let A := Fintype.piFinset (fun _ : Fin 3 => Finset.Icc 1 (Lf n))
  ∑ e ∈ A.filter (fun e => d e + 4 ≤ n), R (n - d e)

/-- The quantitative binary Goldbach lower bound: every sufficiently large even
`m` carries a prime pair weight of at least `b * m`. -/
def PrimePairLowerBound : Prop :=
  ∃ b : ℝ, 0 < b ∧ ∃ M₀ : ℕ, ∀ m : ℕ, M₀ ≤ m → Even m → b * (m : ℝ) ≤ R m

/-- The verified exception transfer, restated with the definitions of this
namespace. -/
private theorem exception_transfer (X : ℕ) (b : ℝ) (hX : 65536 ≤ X) (hb : 0 < b) :
    ((Finset.Ioc X (2 * X)).filter fun n =>
        Even n ∧ S n < b / 32 * (n : ℝ) * (Lf n : ℝ) ^ 3).card ≤
      2 * (((Finset.Ioc (X / 2) X).filter fun m => Even m ∧ R m < b * (m : ℝ)).card +
           ((Finset.Ioc ((2 * X) / 2) (2 * X)).filter fun m =>
             Even m ∧ R m < b * (m : ℝ)).card) :=
  Conjectures.Goldbach.LinnikThreeCarryExceptionTransfer X b hX hb

/-- If every sufficiently large even `m` satisfies `R m >= b * m`, then both
bad sets of the exception transfer are empty. -/
private theorem bad_empty {b : ℝ} {M₀ : ℕ}
    (hM : ∀ m : ℕ, M₀ ≤ m → Even m → b * (m : ℝ) ≤ R m)
    {Y : ℕ} (hY : 2 * M₀ ≤ Y) :
    (Finset.Ioc (Y / 2) Y).filter (fun m => Even m ∧ R m < b * (m : ℝ)) = ∅ := by
  rw [Finset.filter_eq_empty_iff]
  intro m hm
  have hmi := mem_Ioc.mp hm
  have hmM : M₀ ≤ m := by omega
  rintro ⟨hEven, hlt⟩
  have hge := hM m hmM hEven
  linarith

/-- The quantitative binary Goldbach lower bound implies the frozen target. -/
theorem target_of_primePairLower (h : PrimePairLowerBound) : Target := by
  obtain ⟨b, hb, M₀, hM⟩ := h
  refine ⟨b / 32, by positivity, max 131072 (4 * M₀), by omega, fun N hN he => ?_⟩
  dsimp only
  have hN4 : 4 * M₀ ≤ N := le_trans (le_max_right _ _) hN
  have hNbig : 131072 ≤ N := le_trans (le_max_left _ _) hN
  have hkex : ∃ k : ℕ, N = 2 * k := by
    obtain ⟨r, hr⟩ := he
    exact ⟨r, by omega⟩
  obtain ⟨k, hk⟩ := hkex
  let X := N / 2
  have hXk : X = k := by
    show N / 2 = k
    rw [hk]
    omega
  have hX2 : 2 * X = N := by omega
  have hXbig : 65536 ≤ X := by omega
  have hXb : 2 * M₀ ≤ X := by omega
  have hBX := bad_empty hM hXb
  have hB2X := bad_empty hM (Y := 2 * X) (by omega)
  have hc := exception_transfer X b hXbig hb
  rw [hBX, hB2X] at hc
  simp only [Finset.card_empty, add_zero, mul_zero] at hc
  have hE : (Finset.Ioc X (2 * X)).filter
      (fun n => Even n ∧ S n < b / 32 * (n : ℝ) * (Lf n : ℝ) ^ 3) = ∅ :=
    Finset.card_eq_zero.mp (Nat.le_zero.mp hc)
  have hNmem : N ∈ Finset.Ioc X (2 * X) := mem_Ioc.mpr ⟨by omega, by omega⟩
  have hge : b / 32 * (N : ℝ) * (Lf N : ℝ) ^ 3 ≤ S N := by
    by_contra hlt
    have hlt' : S N < b / 32 * (N : ℝ) * (Lf N : ℝ) ^ 3 := not_le.mp hlt
    have hmem : N ∈ (Finset.Ioc X (2 * X)).filter
        (fun n => Even n ∧ S n < b / 32 * (n : ℝ) * (Lf n : ℝ) ^ 3) :=
      mem_filter.mpr ⟨hNmem, ⟨he, hlt'⟩⟩
    rw [hE] at hmem
    simp at hmem
  exact hge

end Conjectures.Goldbach.LinnikThreeCarryShortPrimeFirstMoment
