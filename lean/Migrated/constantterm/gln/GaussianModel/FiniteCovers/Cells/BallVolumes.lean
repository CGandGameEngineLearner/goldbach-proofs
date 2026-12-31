-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.FiniteCovers.Cells.Defs
import GaussianModel.FiniteCovers.Cells.LinearFlows
import Mathlib.MeasureTheory.Covering.Vitali

noncomputable section
namespace FiniteCoverTheory
open GaussianFoundations MeasureTheory Metric Set
variable {Z : Flow}

namespace Cells

variable (Z) in
theorem exists_coords [l : Linear Z] : ∃ (J : Type) (_ : Fintype J) (φ : J → Z → ℝ), (∀ j z t, φ j (z * Z.real t) = φ j z) ∧
    (∀ j x y, |φ j x - φ j y| ≤ dist x y) ∧ (∀ j z, |φ j z| ≤ 1) ∧
      ∃ K ≥ 1, ∀ x y, ∀ r ≥ 0, (∀ j, |φ j x - φ j y| ≤ r) → dist (Z.phase x) (Z.phase y) ≤ K * r := by
  have le (b : Bool) (c : ℂ) : |bif b then c.re else c.im| ≤ ‖c‖ := by cases b; exacts [c.abs_im_le_norm, c.abs_re_le_norm]
  refine ⟨Bool × Fin l.d × Fin l.d, inferInstance, fun j z => bif j.1 then ((l.π z).1 j.2.1 j.2.2).re else ((l.π z).1 j.2.1 j.2.2).im,
    fun _ _ _ => by simp [l.π_real], fun ⟨b, i, j⟩ x y => le_of_eq_of_le (by cases b <;> rfl) ((le b _).trans (Linear.norm_sub_le x y i j)),
    fun j z => (le ..).trans (entry_norm_bound_of_unitary (l.π z).2 ..), 2 * l.d + 1, by simp, fun x y r n h => ?_⟩
  have e (z) : l.π (Z.phase z) = l.π z := by simp [Z.phase_apply, l.π_real]
  rw [l.dist_eq, e, e]
  refine max_le (by simp; positivity) (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩)
  calc _ ≤ ∑ _ : Fin l.d, ∑ _ : Fin l.d, (r + r) ^ 2 := by
        gcongr with i _ j; exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add (h (true, i, j)) (h (false, i, j)))
    _ = (2 * l.d * r) ^ 2 := by simp; ring
    _ ≤ _ := by gcongr; simp

theorem volume_ball_eq (x y : Z) (r : ℝ) : volume (ball x r) = volume (ball y r) := by
  rw [← measure_preimage_mul volume (y * x⁻¹) (ball y r)]; simp

theorem volume_le_of_coords {J : Type} [Fintype J] (φ : J → Z → ℝ) {S : Set Z} {k : ℕ} {r : ℝ} (h : ∀ z ∈ S, ∀ j, φ j z ∈ Ico (0 : ℝ) k)
    (near : ∀ x y, (∀ j, |φ j x - φ j y| < 1) → dist x y < r) (y : Z) : volume S ≤ k ^ Fintype.card J * volume (ball y r) := by
  classical
  calc _ ≤ volume (⋃ f : J → Fin k, {z | ∀ j, ⌊φ j z⌋ = (f j).1}) := measure_mono fun z m =>
        mem_iUnion.2 ⟨fun j => ⟨_, (Nat.floor_lt (h z m j).1).2 (h z m j).2⟩, fun j => (Int.natCast_floor_eq_floor (h z m j).1).symm⟩
    _ ≤ ∑ _ : J → Fin k, volume (ball y r) := by
      refine (measure_iUnion_fintype_le ..).trans (Finset.sum_le_sum fun f _ => ?_)
      obtain e | ⟨x, m⟩ := eq_empty_or_nonempty {z | ∀ j, ⌊φ j z⌋ = (f j).1}
      · simp [e]
      · exact volume_ball_eq x y r ▸ measure_mono fun z n => near _ _ fun j => Int.abs_sub_lt_one_of_floor_eq_floor ((n j).trans (m j).symm)
    _ = _ := by simp

end Cells

namespace Linear
open Cells
variable (Z) [Linear Z]

theorem doubling : ∃ n : ℕ, ∀ (x y : Z) (r t : ℝ), 0 < r → 2 ≤ t → volume.real (ball x (t * r)) ≤ t ^ n * volume.real (ball y r) := by
  obtain ⟨J, _, φ, -, lip, -, K, k, near⟩ := exists_coords Z
  obtain ⟨n, big⟩ := pow_unbounded_of_one_lt (4 * K + 1) one_lt_two
  refine ⟨(n + 1) * Fintype.card (Option J), fun x y r t p l => ?_⟩
  let ψ (j : Option J) : Z → ℝ := j.elim Z.pos φ
  have q : 0 < r / (2 * K) := by positivity
  have := volume_le_of_coords (fun j z => (ψ j z - ψ j x + t * r) / (r / (2 * K))) (S := ball x (t * r)) (k := ⌈4 * K * t⌉₊) (r := r) (fun z m j => by
    have : |ψ j z - ψ j x| < t * r := lt_of_le_of_lt (by cases j; exacts [Z.abs_pos_sub_le .., lip ..]) m
    rw [abs_lt] at this
    refine ⟨div_nonneg (by linarith) q.le, lt_of_lt_of_le ((div_lt_iff₀ q).2 ?_) (Nat.le_ceil _)⟩
    field_simp; linarith) (fun a b h => by
    have h (j) : |ψ j a - ψ j b| ≤ r / (2 * K) := by simpa [← sub_div, abs_div _ (r / _), abs_of_pos q, div_le_one q] using (h j).le
    rw [dist_eq_max]
    exact max_lt ((h none).trans_lt (div_lt_self p (by linarith))) ((near a b _ q.le fun j => h (some j)).trans_lt (by field_simp; norm_num))) y
  refine (ENNReal.toReal_mono (by have := measure_ball_lt_top (μ := volume) (x := y) (r := r); finiteness) this).trans ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast, pow_mul, measureReal_def]
  gcongr
  have : 4 * K + 1 ≤ t ^ n := big.le.trans (by gcongr)
  rw [pow_succ]
  nlinarith [Nat.ceil_lt_add_one (show 0 ≤ 4 * K * t by positivity)]

end Linear
end FiniteCoverTheory
