
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.GodementJacquetCS.FourierBase


/-!
# Trace duality and the transform of a translated rectangular lattice

The witness against membership in the dual lattice has just one nonzero entry.
The transpose on the array of precisions comes from the trace pairing.
-/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace LanglandsAutomorphic.GodementJacquetCS.MatrixFourier
open scoped MatrixFourier MatrixFourier.Data

namespace Data
variable {n : ℕ} {F : Type*} [NontriviallyNormedField F] [MeasurableSpace F]
  (D : Data F n)

def dual (m : Shape n) : Shape n := fun i j => -m j i

theorem dual_dual (m : Shape n) : dual (dual m) = m := by
  funext i j
  simp [dual]

theorem sum_dual (m : Shape n) :
    (∑ i, ∑ j, dual m i j) = -(∑ i, ∑ j, m i j) := by
  simp only [dual, Finset.sum_neg_distrib]
  rw [Finset.sum_comm]

theorem neg_mem_box {X : Mat F n} {m : Shape n} (h : X ∈ D.box m) : -X ∈ D.box m := by
  intro i j
  simpa using h i j

theorem add_mem_box [IsUltrametricDist F] {X Y : Mat F n} {m : Shape n}
    (h : X ∈ D.box m) (g : Y ∈ D.box m) : X + Y ∈ D.box m := by
  intro i j
  exact (IsUltrametricDist.norm_add_le_max (X i j) (Y i j)).trans (max_le (h i j) (g i j))

theorem add_box_iff [IsUltrametricDist F] {X : Mat F n} {m : Shape n} (h : X ∈ D.box m)
    (Y : Mat F n) : X + Y ∈ D.box m ↔ Y ∈ D.box m := by
  refine ⟨fun g => ?_, D.add_mem_box h⟩
  simpa using D.add_mem_box (D.neg_mem_box h) g

theorem tile_eq (A X : Mat F n) (m : Shape n) [Decidable (X - A ∈ D.box m)] :
    D.tile A m X = if X - A ∈ D.box m then 1 else 0 := by
  split <;> simp_all [tile, Set.indicator]

theorem detects_entry {a : F} {k : ℤ} (h : ‖D.π‖ ^ (-k) < ‖a‖) :
    ∃ b, ‖b‖ ≤ ‖D.π‖ ^ k ∧ D.ψ (b * a) ≠ 1 := by
  rw [zpow_neg, inv_lt_iff_one_lt_mul₀ (D.radius_pos _), mul_comm] at h
  obtain ⟨b, hb, hψ⟩ := D.detects (D.π ^ k * a) (by rw [norm_mul, norm_zpow]; exact h)
  refine ⟨b * D.π ^ k, ?_, by rw [mul_assoc]; exact hψ⟩
  rw [norm_mul, norm_zpow]
  exact mul_le_of_le_one_left (D.radius_pos _).le hb

theorem separates {Y : Mat F n} {m : Shape n} (h : Y ∉ D.box (dual m)) :
    ∃ X ∈ D.box m, D.ψ (X * Y).trace ≠ 1 := by
  change ¬ ∀ i j, ‖Y i j‖ ≤ ‖D.π‖ ^ (-m j i) at h
  push Not at h
  obtain ⟨i, j, hij⟩ := h
  obtain ⟨b, hb, hψ⟩ := D.detects_entry hij
  refine ⟨Matrix.single j i b, ?_, by simpa [Matrix.trace_single_mul] using hψ⟩
  intro l r
  rw [Matrix.single_apply]
  split
  · next he => obtain ⟨rfl, rfl⟩ := he; exact hb
  · rw [norm_zero]
    exact (D.radius_pos _).le

theorem trivial_pairing [IsUltrametricDist F] {X Y : Mat F n} {m : Shape n}
    (hX : X ∈ D.box m) (hY : Y ∈ D.box (dual m)) : D.ψ (X * Y).trace = 1 := by
  apply D.trivial
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ =>
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun j _ => ?_
  rw [norm_mul]
  refine (mul_le_mul (hX i j) (hY j i) (norm_nonneg _) (D.radius_pos _).le).trans ?_
  simp only [dual, zpow_neg, mul_inv_cancel₀ (D.radius_pos _).ne', le_refl]

theorem annihilator [IsUltrametricDist F] (m : Shape n) (Y : Mat F n) :
    Y ∈ D.box (dual m) ↔ ∀ X ∈ D.box m, D.ψ (X * Y).trace = 1 := by
  refine ⟨fun h _ hX => D.trivial_pairing hX h, fun h => ?_⟩
  by_contra hy
  obtain ⟨X, hx, he⟩ := D.separates hy
  exact he (h X hx)

variable [BorelSpace F] [SecondCountableTopology F] [ProperSpace F]

theorem fourier_translate (A : Mat F n) (f : Mat F n → ℂ) (Y : Mat F n) :
    D.fourier (fun X => f (X - A)) Y = D.fourier f Y * D.ψ (A * Y).trace := by
  unfold fourier
  rw [← integral_add_left_eq_self _ A, ← integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun X => ?_)
  simp only [add_sub_cancel_left, add_mul, Matrix.trace_add, D.add]
  ac_rfl

theorem integral_box (m : Shape n) :
    (∫ X, D.tile 0 m X ∂D.μ) = (D.q : ℂ) ^ (-(∑ i, ∑ j, m i j)) := by
  rw [D.tile_zero]
  convert (integral_indicator_const (μ := D.μ) (1 : ℂ) (D.measurable_box m)).trans
    (show D.μ.real (D.box m) • (1 : ℂ) = _ by rw [Complex.real_smul, mul_one, D.volume_box])

variable [IsUltrametricDist F]

theorem fourier_off {Y : Mat F n} {m : Shape n} (hy : Y ∉ D.box (dual m)) :
    D.fourier (D.tile 0 m) Y = 0 := by
  classical
  obtain ⟨A, hA, hψ⟩ := D.separates hy
  apply eq_zero_of_mul_eq_self_right hψ
  rw [← D.fourier_translate]
  have eq : (fun X => D.tile 0 m (X - A)) = D.tile 0 m := by
    funext X
    rw [D.tile_eq, D.tile_eq, sub_zero, sub_zero, sub_eq_neg_add, D.add_box_iff (D.neg_mem_box hA)]
  rw [eq]

theorem fourier_on {Y : Mat F n} {m : Shape n} (hy : Y ∈ D.box (dual m)) :
    D.fourier (D.tile 0 m) Y = (D.q : ℂ) ^ (-(∑ i, ∑ j, m i j)) := by
  classical
  rw [← D.integral_box]
  refine integral_congr_ae (Filter.Eventually.of_forall fun X => ?_)
  change D.tile 0 m X * D.ψ (X * Y).trace = D.tile 0 m X
  rw [D.tile_eq, sub_zero]
  split
  · next h => rw [D.trivial_pairing h hy, mul_one]
  · rw [zero_mul]

theorem fourier_tile (A : Mat F n) (m : Shape n) :
    D.fourier (D.tile A m) = fun Y =>
      (D.q : ℂ) ^ (-(∑ i, ∑ j, m i j)) * D.ψ (A * Y).trace * D.tile 0 (dual m) Y := by
  classical
  have eq : D.tile A m = fun X => D.tile 0 m (X - A) := by
    funext X
    rw [D.tile_eq, D.tile_eq, sub_zero]
  funext Y
  rw [eq, D.fourier_translate, D.tile_eq, sub_zero]
  split
  · next h => rw [D.fourier_on h, mul_one]
  · next h => rw [D.fourier_off h, zero_mul, mul_zero]

theorem fourier_cell (A : Mat F n) (k : ℤ) :
    D.fourier (D.cell A k) = fun Y =>
      (D.q : ℂ) ^ (-k * n ^ 2) * D.ψ (A * Y).trace * D.cell 0 (-k) Y := by
  have e : -(∑ _ : Fin n, ∑ _ : Fin n, k) = -k * n ^ 2 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [cell, D.fourier_tile, e]
  rfl

theorem fourier_standard : D.fourier D.standard = D.standard := by
  unfold standard
  rw [D.fourier_cell]
  simp [D.trivial 0 (by simp)]
