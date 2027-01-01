
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.TateFourier.ShellIntegral


noncomputable section
open MeasureTheory Set Filter Topology Function
open scoped Classical

namespace LFInfra.TateFourier

variable {F : Type*} [Field F] [TopologicalSpace F] [MeasurableSpace F]

namespace Datum
variable (D : Datum F) {f g : F → ℂ}

variable {χ : F →*₀ ℂ}

/-- A unit-trivial character gives the difference of nested balls. -/
theorem wave_unram (hχ : Unramified D χ) (k : ℤ) :
    D.wave χ k = D.basic 0 k - D.basic 0 (k+1) := by
  funext x
  simp only [Pi.sub_apply, D.basic_apply, sub_zero]
  by_cases h : x ∈ D.B (k+1)
  · have he := D.mono (by omega : k ≤ k+1) h
    have hx : x ∉ D.shell k := fun hx => hx.2 h
    simp [D.wave_off _ hx, he, h]
  by_cases he : x ∈ D.B k
  · have hx : x ∈ D.shell k := ⟨he,h⟩
    rw [D.wave_at _ hx, hχ _ ((D.scale_unit k x).mpr hx)]
    simp [h, he]
  · have hx : x ∉ D.shell k := fun hx => he hx.1
    simp [D.wave_off _ hx, he, h]

variable [IsTopologicalRing F] [T2Space F] [BorelSpace F]

theorem shell_volume (k : ℤ) :
    (∫ _ in D.shell k, (1 : ℂ) ∂D.μ) = D.Q ^ (-k) * D.mass := by
  let := D.haar
  have hs : MeasurableSet (D.shell k) :=
    (D.opened k).measurableSet.diff (D.opened _).measurableSet
  have he : (D.shell k).indicator (fun _ => (1 : ℂ)) =
      D.basic 0 k - D.basic 0 (k+1) := by
    funext x
    simp only [Set.indicator_apply, Pi.sub_apply, D.basic_apply, sub_zero]
    by_cases h : x ∈ D.B (k+1)
    · simp [shell, h, D.mono (show k ≤ k+1 by omega) h]
    · by_cases hx : x ∈ D.B k <;> simp [shell,h,hx]
  rw [← integral_indicator hs, he]
  simp only [Pi.sub_apply]
  rw [integral_sub (D.basic_test _ _).integrable (D.basic_test _ _).integrable,
    D.integral_basic_zero, D.integral_basic_zero, show -(k+1) = -k + -1 by omega,
    zpow_add₀ D.Q_ne, zpow_neg_one, mass]
  ring

theorem normalized_mass (k : ℤ) : D.mulIntegral (fun _ => 1) k = 1 := by
  rw [mulIntegral, D.shell_volume, zpow_neg]
  have := D.mass_ne
  have := zpow_ne_zero k D.Q_ne
  field_simp

theorem coeff_const (hχ : Unramified D χ) (k : ℤ) :
    D.coeff χ (fun _ => 1) k = 1 := by
  have hs : MeasurableSet (D.shell k) :=
    (D.opened k).measurableSet.diff (D.opened _).measurableSet
  refine Eq.trans ?_ (D.normalized_mass k)
  rw [coeff, pair, mulIntegral, ← integral_indicator hs]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ D.shell k
  · rw [D.wave_at _ hx, hχ _ ((D.scale_unit k x).mpr hx), indicator_of_mem hx, one_mul]
  · rw [D.wave_off _ hx, indicator_of_notMem hx, mul_zero]

theorem unram_tail (hχ : Unramified D χ) (hf : Test f) :
    Series.Tail (D.coeff χ f) (f 0) := by
  simpa using D.coeff_tail χ hf 1 (D.coeff_const hχ)

theorem ring_coeff (hχ : Unramified D χ) :
    D.coeff χ (D.basic 0 0) = fun k => if 0 ≤ k then 1 else 0 := by
  funext k
  by_cases hk : 0 ≤ k
  · rw [ite_eq_left hk, ← D.coeff_const hχ k]
    exact D.coeff_congr χ fun x hx => by simp [D.basic_apply, D.mono hk hx.1]
  · rw [ite_eq_right hk, D.coeff_congr χ (g := fun _ => 0) (k := k) (by
      intro x hx
      have h : x ∉ D.B 0 := fun he => hx.2 (D.mono (by omega : k+1 ≤ 0) he)
      simp [D.basic_apply,h])]
    simp [coeff, pair]

theorem zeta_ring (hχ : Unramified D χ) (u : ℂ) :
    D.zeta χ (D.basic 0 0) u = 1 / (1 - χ D.p * u) := by
  rw [zeta, D.ring_coeff hχ, Series.Z_geometric]

theorem ring_hasSum (hχ : Unramified D χ) {u : ℂ} (h : ‖χ D.p * u‖ < 1) :
    HasSum (fun k : ℤ => u ^ k * D.mulIntegral (fun x => D.basic 0 0 x * χ x) k)
      (1 / (1 - χ D.p * u)) := by
  rw [← D.zeta_ring hχ]
  exact D.zeta_hasSum (D.unram_tail hχ (D.basic_test _ _)) h

/-- Averaging on the dual ball is evaluation on the opposite ball. -/
theorem dual_ball (hf : Test f) (k : ℤ) :
    D.pair (D.FT f) (D.basic 0 k) = D.Q ^ (-k) * D.pair f (D.basic 0 (-k)) := by
  rw [D.pair_FT hf (D.basic_test _ _), ← D.pair_smul]
  exact congrArg (D.pair f) (funext (D.FT_ball k))

theorem unram_diff (hχ : Unramified D χ) (hf : Test f) (k : ℤ) :
    D.coeff (dual χ) (D.FT f) k - D.coeff (dual χ) (D.FT f) (k-1) =
      D.Q ^ k * (D.coeff χ f (-k) - D.coeff χ f (-k-1)) := by
  simp only [coeff, D.wave_unram hχ, D.wave_unram (D.dual_unram hχ),
    D.pair_sub hf (D.basic_test _ _) (D.basic_test _ _),
    D.pair_sub (D.FT_test hf) (D.basic_test _ _) (D.basic_test _ _), D.dual_ball hf]
  simp only [sub_add_cancel, show -(k+1) = -k-1 by omega, show -(k-1) = -k+1 by omega,
    zpow_sub₀ D.Q_ne, zpow_add₀ D.Q_ne, zpow_one, zpow_neg]
  have := D.mass_ne
  have := D.Q_ne
  have := zpow_ne_zero k D.Q_ne
  field_simp
  ring

end Datum

end LFInfra.TateFourier
