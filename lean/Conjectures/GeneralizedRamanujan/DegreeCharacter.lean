import Mathlib

/-!
# Correspondence with the manuscript

EDGE-Public, `papers/function-field-ramanujan-and-reciprocity/04-temperedness/paper.md#L334`
(Volume 4, C3, generic temperedness).  Given a character `χ : G →* A`, an integer-valued
degree map `d : G → ℤ` (additive, with a degree-one lift `t`), and finiteness of the image of
`χ` on the degree-zero kernel `{x | d x = 0}`, we show that the twisted character
`x ↦ χ x / (χ t)^(d x)` again has finite image on all of `G`.

The proof is the one indicated in the brief: multiply `x` by the inverse degree power of the
lift `t`, i.e. pass to `y = x * t^(-(d x))`, which has degree zero, and note that
`χ y = χ x / (χ t)^(d x)`.
-/

theorem Conjectures.GeneralizedRamanujan.DegreeCharacter : (by
  classical
  exact ∀ (G : Type) [Group G] (A : Type) [CommGroup A] (χ : G →* A) (d : G → ℤ) (t : G), (∀ x y, d (x*y)=d x+d y) → d t=1 → (Set.image χ {x | d x=0}).Finite → (Set.range fun x => χ x / (χ t)^(d x)).Finite) := by
  classical
  intro G _ A _ χ d t hadd dt hfin
  -- `d 1 = 0`
  have h1 : d 1 = 0 := by
    have h := hadd 1 1
    rw [mul_one] at h
    omega
  -- `d t⁻¹ = -1`
  have hinv : d t⁻¹ = -1 := by
    have h := hadd t t⁻¹
    rw [mul_inv_cancel, h1] at h
    omega
  -- degree of natural powers of the lift
  have hpow_nat : ∀ n : ℕ, d (t ^ n) = (n : ℤ) := by
    intro n
    induction n with
    | zero => simpa using h1
    | succ n ih =>
      rw [pow_succ, hadd, ih, dt]
      push_cast
      ring
  -- degree of natural powers of the inverse lift
  have hpow_neg : ∀ n : ℕ, d ((t⁻¹) ^ n) = -(n : ℤ) := by
    intro n
    induction n with
    | zero => simpa using h1
    | succ n ih =>
      rw [pow_succ, hadd, ih, hinv]
      push_cast
      ring
  -- degree of all integral powers of the lift
  have hpow : ∀ z : ℤ, d (t ^ z) = z := by
    intro z
    cases z with
    | ofNat n => simpa using hpow_nat n
    | negSucc n =>
      rw [zpow_negSucc, ← inv_pow, hpow_neg]
      push_cast
      omega
  -- the corrected element has degree zero
  have key : ∀ x : G, d (x * t ^ (-(d x))) = 0 := by
    intro x
    rw [hadd, hpow]
    ring
  -- the twisted character factors through the degree-zero kernel
  apply hfin.subset
  rintro a ⟨x, rfl⟩
  refine ⟨x * t ^ (-(d x)), key x, ?_⟩
  rw [map_mul, map_zpow]
  show χ x * χ t ^ (-(d x)) = χ x / χ t ^ (d x)
  rw [div_eq_mul_inv, zpow_neg]
