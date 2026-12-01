import New.Colmez.LocalFourier
import Mathlib.MeasureTheory.Measure.Haar.DistribChar

/-!
# Scaling of the Haar measure of a local field, and the Fourier transform of a coset of a lattice

For a number field `K` and a finite place `w`, with the Haar measure of `K_w` that gives `O_w`
mass one and the local additive character `ψ_w`:

* `haarMod K w c`: the modulus of `c ∈ K_w^×`, the factor by which multiplication by `c` scales
  the Haar measure (Mathlib's `MeasureTheory.distribHaarChar`); it is multiplicative;
* `integral_units_mul`: `∫ f(c y) dy = (haarMod c)⁻¹ ∫ f(y) dy`;
* `latticeCoset K w b c`: the coset `b + c O_w`;
* `integral_latticeCoset_localAddChar`: `∫_{b + c O_w} ψ_w(a y) dy = ψ_w(a b) · haarMod c`
  if `ψ_w` is trivial on `a c O_w`, and `0` otherwise.

These are the one-variable computations for the Fourier transform of Schwartz–Bruhat functions
on `K_w^n` (finite combinations of characteristic functions of cosets), which the local Weil
representation uses at every finite place (Yuan–Zhang §6.1, Yuan–Zhang–Zhang §2.1.3).
-/

noncomputable section

namespace ERH.Colmez

open New NumberField MeasureTheory
open scoped Pointwise NNReal

variable (K : Type*) [Field K] [NumberField K] (w : FinPlace K)

/-- The modulus of `c ∈ K_w^×`: multiplication by `c` scales the Haar measure by `haarMod c`. -/
def haarMod (c : (LocField w)ˣ) : ℝ := (distribHaarChar (LocField w) c : ℝ≥0)

lemma haarMod_pos (c : (LocField w)ˣ) : 0 < haarMod K w c :=
  NNReal.coe_pos.2 distribHaarChar_pos

lemma haarMod_mul (c c' : (LocField w)ˣ) : haarMod K w (c * c') = haarMod K w c * haarMod K w c' := by
  simp [haarMod, map_mul]

@[simp] lemma haarMod_one : haarMod K w 1 = 1 := by simp [haarMod]

lemma haarMod_inv (c : (LocField w)ˣ) : haarMod K w c⁻¹ = (haarMod K w c)⁻¹ := by
  simp [haarMod, map_inv]

/-- Multiplication by `c` maps the Haar measure to `(haarMod c)⁻¹` times itself. -/
lemma map_units_mul_volume (c : (LocField w)ˣ) :
    Measure.map (fun y : LocField w ↦ (c : LocField w) * y) volume =
      (distribHaarChar (LocField w) c)⁻¹ • (volume : Measure (LocField w)) := by
  have hm : Measurable fun y : LocField w ↦ (c : LocField w) * y :=
    (continuous_const.mul continuous_id).measurable
  ext s hs
  rw [Measure.map_apply hm hs, smul_apply]
  have h1 : (fun y : LocField w ↦ (c : LocField w) * y) ⁻¹' s = c⁻¹ • s := by
    rw [← Set.preimage_smul]
    rfl
  rw [h1, ← distribHaarChar_mul volume c⁻¹ s, map_inv]
  rfl

/-- **Change of variables `y ↦ c y`.** -/
theorem integral_units_mul (c : (LocField w)ˣ) (f : LocField w → ℂ) :
    ∫ y, f ((c : LocField w) * y) = ((haarMod K w c)⁻¹ : ℝ) * ∫ y, f y := by
  have he : MeasurableEmbedding fun y : LocField w ↦ (c : LocField w) * y :=
    (Homeomorph.mulLeft₀ (c : LocField w) c.ne_zero).measurableEmbedding
  rw [← he.integral_map, map_units_mul_volume, integral_smul_nnreal_measure]
  simp [haarMod, NNReal.smul_def]

/-- The coset `b + c O_w` of the lattice `c O_w` of `K_w`. -/
def latticeCoset (b : LocField w) (c : (LocField w)ˣ) : Set (LocField w) :=
  {y | ((c⁻¹ : (LocField w)ˣ) : LocField w) * (y - b) ∈ LocInt w}

lemma mem_latticeCoset {b : LocField w} {c : (LocField w)ˣ} {y : LocField w} :
    y ∈ latticeCoset K w b c ↔ ((c⁻¹ : (LocField w)ˣ) : LocField w) * (y - b) ∈ LocInt w :=
  Iff.rfl

lemma measurableSet_latticeCoset (b : LocField w) (c : (LocField w)ˣ) :
    MeasurableSet (latticeCoset K w b c) := by
  have hc : Continuous fun y : LocField w ↦ ((c⁻¹ : (LocField w)ˣ) : LocField w) * (y - b) :=
    continuous_const.mul (continuous_id.sub continuous_const)
  exact ((Valued.isOpen_integer (LocField w)).preimage hc).measurableSet

/-- **The Fourier transform of the characteristic function of a coset `b + c O_w`.** -/
theorem integral_latticeCoset_localAddChar (a b : LocField w) (c : (LocField w)ˣ)
    [Decidable (∀ y ∈ LocInt w, localAddChar K w (a * (c : LocField w) * y) = 1)] :
    ∫ y in latticeCoset K w b c, ((localAddChar K w (a * y) : Circle) : ℂ) =
      ((localAddChar K w (a * b) : Circle) : ℂ) * (haarMod K w c : ℝ) *
        if ∀ y ∈ LocInt w, localAddChar K w (a * (c : LocField w) * y) = 1 then 1 else 0 := by
  have hmeas : MeasurableSet (LocInt w : Set (LocField w)) :=
    (Valued.isOpen_integer (LocField w)).measurableSet
  rw [← integral_indicator (measurableSet_latticeCoset K w b c)]
  -- translate by `b`, then scale by `c`
  let f : LocField w → ℂ := fun y ↦ (LocInt w : Set (LocField w)).indicator
    (fun _ ↦ (1 : ℂ)) (((c⁻¹ : (LocField w)ˣ) : LocField w) * y) *
      ((localAddChar K w (a * y) : Circle) : ℂ)
  have h1 : ∀ y : LocField w, (latticeCoset K w b c).indicator
      (fun y ↦ ((localAddChar K w (a * y) : Circle) : ℂ)) (y + b) =
      ((localAddChar K w (a * b) : Circle) : ℂ) * f y := fun y ↦ by
    by_cases hy : ((c⁻¹ : (LocField w)ˣ) : LocField w) * y ∈ (LocInt w : Set (LocField w))
    · have hy' : y + b ∈ latticeCoset K w b c := by
        rw [mem_latticeCoset, add_sub_cancel_right]
        exact hy
      simp only [f, Set.indicator_of_mem hy', Set.indicator_of_mem hy, one_mul]
      rw [mul_add, AddChar.map_add_eq_mul, Circle.coe_mul, mul_comm]
    · have hy' : y + b ∉ latticeCoset K w b c := by
        rw [mem_latticeCoset, add_sub_cancel_right]
        exact hy
      simp only [f, Set.indicator_of_notMem hy', Set.indicator_of_notMem hy, zero_mul, mul_zero]
  have h2 : ∀ y : LocField w, f ((c : LocField w) * y) = (LocInt w : Set (LocField w)).indicator
      (fun y ↦ ((localAddChar K w (a * (c : LocField w) * y) : Circle) : ℂ)) y := fun y ↦ by
    have h3 : ((c⁻¹ : (LocField w)ˣ) : LocField w) * ((c : LocField w) * y) = y := by
      rw [← mul_assoc, Units.inv_mul, one_mul]
    by_cases hy : y ∈ (LocInt w : Set (LocField w))
    · simp only [f, h3, Set.indicator_of_mem hy, one_mul, mul_assoc]
    · simp only [f, h3, Set.indicator_of_notMem hy, zero_mul]
  have h4 : ∫ y, f y = (haarMod K w c : ℝ) * ∫ y, f ((c : LocField w) * y) := by
    rw [integral_units_mul K w c f, ← mul_assoc]
    have hne : ((haarMod K w c : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (haarMod_pos K w c).ne'
    push_cast
    rw [mul_inv_cancel₀ hne, one_mul]
  rw [← integral_add_right_eq_self _ b]
  simp_rw [h1]
  rw [integral_const_mul, h4]
  simp_rw [h2]
  rw [integral_indicator hmeas, integral_localAddChar_mul K w (a * (c : LocField w)), mul_assoc]

end ERH.Colmez
