-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.MaassForms.TwoLegs.Square.InducedIdeleClasses

noncomputable section
namespace Maass.Legs.Square
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places Filter Topology MeasureTheory
open GaussianFoundations.Ideles (Place pnorm primeClass flow toFlow)
open scoped ENNReal Pointwise

theorem measure_difference_le {X : Type*} [MeasurableSpace X] {μ : Measure X} {B : ℕ → Set X} {η : ℝ≥0∞} (h : ∀ j, μ (B j) ≤ η) :
    μ {v | ∃ d, ∀ j, v ∈ B j ∨ v ∈ B (d + j)} ≤ 4 * η := by
  rw [Set.ofPred_exists, measure_iUnion_eq_iSup_accumulate]
  refine iSup_le fun n => ?_
  let f j := (toMeasurable μ (B j)).indicator (1 : X → ℝ≥0∞)
  have m j : Measurable (f j) := measurable_one.indicator (measurableSet_toMeasurable ..)
  have one {j v} (k : v ∈ B j) : f j v = 1 := Set.indicator_of_mem (subset_toMeasurable _ _ k) _
  have := mul_meas_ge_le_lintegral (μ := μ) (f := fun v => 2 * ∑ j ∈ .range (2 * (n + 1)), f j v) (by fun_prop) (n + 1 : ℕ)
  rw [lintegral_const_mul _ (by fun_prop), lintegral_finsetSum _ fun j _ => m j] at this
  refine (ENNReal.mul_le_mul_iff_right (a := (n + 1 : ℕ)) (by simp) (by simp)).1 (le_trans ?_ (this.trans ?_))
  · refine mul_le_mul' le_rfl (measure_mono fun v k => ?_)
    obtain ⟨d, l, k⟩ := Set.mem_accumulate.1 k
    have := Finset.card_nsmul_le_sum (.range (n + 1)) (fun j => f j v + f (d + j) v) 1 fun j _ => by obtain k | k := k j <;> simp [one k]
    rw [Finset.card_range, nsmul_one, Finset.sum_add_distrib] at this
    refine this.trans ((add_le_add (Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))) ?_).trans_eq (two_mul _).symm)
    exact (le_add_self.trans_eq (Finset.sum_range_add (f · v) d _).symm).trans (Finset.sum_le_sum_of_subset (Finset.range_mono (by omega)))
  · simp only [f, lintegral_indicator_one (measurableSet_toMeasurable ..), measure_toMeasurable]
    grw [Finset.sum_le_card_nsmul _ _ _ fun j _ => h j]
    apply le_of_eq; simp; ring

variable {F : Type} [Field F] [NumberField F]

open Ideles in
theorem conjugate_classes (two : Module.finrank ℚ F = 2) {p : Nat.Primes} {𝔭 𝔮 : Place F} (ne : 𝔭 ≠ 𝔮) (a : pnorm 𝔭 = p) (b : pnorm 𝔮 = p) :
    real F (Real.log p) ^ 2 / (primeClass 𝔭 * primeClass 𝔮) ∈ U F 1 := by
  have p0 := prime_pos p
  let q : Fˣ := .mk0 p.1 (mod_cast p.2.ne_zero)
  obtain ⟨y, e⟩ := mul_right_surjective (primeIdele 𝔭 * primeIdele 𝔮) (diag q * realIdele F (Real.log p + Real.log p))
  have ar : arch y.1 = 1 := by
    have := congrArg (fun x : Idele F => arch x.1) e
    simp only [Units.val_mul, map_mul, arch_primeIdele, mul_one, arch_realIdele, diag_val, q, Units.val_mk0, map_natCast] at this
    rw [this, two, show -(Real.log p + Real.log p) / (2 : ℕ) = -Real.log p by ring, Real.exp_neg, Real.exp_log p0, ← map_natCast (algebraMap ℝ _), ← map_mul,
      mul_inv_cancel₀ p0.ne', map_one]
  have le v : ‖ev v y.1‖ ≤ 1 := by
    have := congrArg (fun x : Idele F => ‖ev v x.1‖) e
    simp only [Units.val_mul, map_mul, norm_mul, ev_realIdele, mul_one, diag_val, q, Units.val_mk0, map_natCast] at this
    have small (h : pnorm v = p) : ‖(p.1 : v.adicCompletion F)‖ ≤ (pnorm v : ℝ)⁻¹ := by
      rw [← norm_lt_one_iff]; simpa only [map_natCast] using (norm_int_lt_iff v _).2 (mem_primesAbove.1 (mem_primesAbove_of_eq h))
    obtain rfl | h := eq_or_ne v 𝔭
    · simpa [ev_primeIdele_ne ne, a, p0] using this.trans_le (small a)
    obtain rfl | k := eq_or_ne v 𝔮
    · simpa [ev_primeIdele_ne h, b, p0] using this.trans_le (small b)
    · simpa [ev_primeIdele_ne h, ev_primeIdele_ne k] using this.trans_le (norm_nat_le ..)
  have one : inorm y = 1 := by simpa [a, b, Real.exp_add, Real.exp_neg, Real.exp_log p0, p.2.ne_zero] using congrArg inorm e
  refine ⟨y, mem_level.2 ⟨ar, fun v => ⟨(le v).antisymm ?_, (norm_sub_le_max ..).trans (by simpa using le v)⟩⟩, eq_div_of_mul_eq' ?_⟩
  · simpa [one] using inorm_le (x := y) (r := 1) ⟨ar ▸ max_le (by simp [pi_norm_le_iff_of_nonneg]) (by simp [pi_norm_le_iff_of_nonneg]), le⟩ {v}
  · refine (congrArg (QuotientGroup.mk' _) e).trans ?_
    rw [map_mul, QuotientGroup.mk'_apply, show (diag q : Cl F) = 1 from (QuotientGroup.eq_one_iff _).2 ⟨q, rfl⟩, one_mul, sq, ← real_add]; rfl

namespace Family
variable {L : Lin} [World L] [Sheaves L] [Places L] [HasCopies L] {Θ : Integers.Theta L} {Z : Flow} {div : Place F → L.Div} {ι : Type} {N : Cover Θ Z}
  (C : Family div ι N)

end Family
end Maass.Legs.Square
