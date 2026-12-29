import Conjectures.Liuxiv.DeterminantJetSpecialization

/-!
# Truncation of power series jets

The determinant order fixes a level at which the constant term of each kernel
vector vanishes. A kernel relation at any finer level descends to that level
by truncation, which preserves the constant term.
-/

namespace Liuxiv.JetLevelReduction

open Liuxiv.DeterminantJetSpecialization Matrix

noncomputable section

variable (K : Type*) [Field K]

theorem xPow_succ_dvd {d e : ℕ} (h : d ≤ e) :
    (PowerSeries.X : PowerSeries K) ^ (d + 1) ∣ (PowerSeries.X : PowerSeries K) ^ (e + 1) :=
  pow_dvd_pow _ (Nat.succ_le_succ h)

theorem span_le_of_le {d e : ℕ} (h : d ≤ e) :
    Ideal.span ({(PowerSeries.X : PowerSeries K) ^ (e + 1)} : Set (PowerSeries K)) ≤
      Ideal.span ({(PowerSeries.X : PowerSeries K) ^ (d + 1)} : Set (PowerSeries K)) :=
  Ideal.span_singleton_le_span_singleton.mpr (xPow_succ_dvd K h)

/-- Forget coefficients of degrees greater than `d` in a jet of level `e`. -/
def truncate (d e : ℕ) (h : d ≤ e) : Jet K e →+* Jet K d :=
  Ideal.Quotient.factor (span_le_of_le K h)

theorem truncate_reduce (d e : ℕ) (h : d ≤ e) (f : PowerSeries K) :
    truncate K d e h (reduce K e f) = reduce K d f :=
  rfl

theorem truncate_surjective (d e : ℕ) (h : d ≤ e) :
    Function.Surjective (truncate K d e h) :=
  Ideal.Quotient.factor_surjective (span_le_of_le K h)

theorem truncate_atZero (d e : ℕ) (h : d ≤ e) (u : Jet K e) :
    atZero K d (truncate K d e h u) = atZero K e u := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective u
  rfl

theorem truncate_id (d : ℕ) :
    truncate K d d (le_refl d) = RingHom.id (Jet K d) :=
  Ideal.Quotient.factor_eq

theorem truncate_comp (d e g : ℕ) (hde : d ≤ e) (heg : e ≤ g) :
    (truncate K d e hde).comp (truncate K e g heg) = truncate K d g (hde.trans heg) :=
  Ideal.Quotient.factor_comp (span_le_of_le K heg) (span_le_of_le K hde)

/-- Matrix multiplication commutes with truncation of the entries and the vector. -/
theorem truncate_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d e : ℕ) (h : d ≤ e) (A : Matrix ι ι (PowerSeries K)) (u : ι → Jet K e) (i : ι) :
    ((A.map (reduce K d)) *ᵥ (fun j => truncate K d e h (u j))) i =
      truncate K d e h ((A.map (reduce K e) *ᵥ u) i) := by
  simp only [mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul, truncate_reduce]

/-- A kernel relation modulo `X^(e+1)` suffices as soon as `e` reaches the determinant order. -/
theorem kernel_atZero_of_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d e : ℕ) (hde : d ≤ e) (A : Matrix ι ι (PowerSeries K))
    (hord : A.det.order = (d : ℕ∞))
    (u : ι → Jet K e) (hu : (A.map (reduce K e)) *ᵥ u = 0) :
    ∀ i : ι, atZero K e (u i) = 0 := by
  have hd : (A.map (reduce K d)) *ᵥ (fun j => truncate K d e hde (u j)) = 0 := by
    funext i
    simp only [truncate_mulVec, hu, Pi.zero_apply, map_zero]
  intro i
  have hi := kernel_atZero d A hord _ hd i
  rwa [truncate_atZero] at hi

-- The order-one determinant already controls the constant term at level three.
example (u : Fin 1 → Jet ℚ 3)
    (hu : ((Matrix.diagonal ![(PowerSeries.X : PowerSeries ℚ)]).map (reduce ℚ 3)) *ᵥ u = 0) :
    ∀ i : Fin 1, atZero ℚ 3 (u i) = 0 := by
  apply kernel_atZero_of_le ℚ 1 3 (by decide) _ _ u hu
  rw [Matrix.det_fin_one, Matrix.diagonal_apply_eq, Nat.cast_one]
  exact PowerSeries.order_X

end

end Liuxiv.JetLevelReduction
