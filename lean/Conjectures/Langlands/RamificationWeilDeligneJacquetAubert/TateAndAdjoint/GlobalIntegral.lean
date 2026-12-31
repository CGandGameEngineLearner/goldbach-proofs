
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.TateAndAdjoint.Degree
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.TateAndAdjoint.Residue

/-! Unfolding over the compact degree-zero class group. The original
test function need not descend to idele classes. -/
noncomputable section
open Filter Topology
namespace LanglandsAutomorphic.TateAndAdjoint

open MeasureTheory
variable {F A K : Type*} [Field F] [CommRing A] [Algebra F A] [CommGroup K]
  [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K]
  [BorelSpace K] {D : AdelicData F A}

namespace DegreeModel
variable (M : DegreeModel D K) (μ : Measure K)
  [IsFiniteMeasure μ] [μ.IsInvInvariant] [μ.IsMulLeftInvariant]
  (χ : K →* ℂ) (hχ : Continuous χ) {f : A → ℂ} (hf : f ∈ D.S)

def coefficient (g : A → ℂ) (ρ : K → ℂ) (n : ℤ) :=
  ∫ k, theta F g (M.lift n k) * ρ k ∂μ

def mean := ∫ k, χ k ∂μ

omit [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [BorelSpace K] [IsFiniteMeasure μ] [μ.IsInvInvariant] [μ.IsMulLeftInvariant] in
theorem mean_trivial (h : ∀ k, χ k = 1) :
    mean μ χ = (μ.real Set.univ : ℂ) := by
  simp [mean, h, integral_const, Complex.real_smul]

omit [CompactSpace K] [IsFiniteMeasure μ] [μ.IsInvInvariant] in
theorem orthogonality (h : ∃ k, χ k ≠ 1) : mean μ χ = 0 := by
  obtain ⟨a, ha⟩ := h
  have e : χ a * mean μ χ = mean μ χ := by
    simpa only [map_mul, integral_const_mul, mean] using
      integral_mul_left_eq_self (μ := μ) (fun k => χ k) a
  exact (mul_eq_zero.mp (show (χ a - 1) * mean μ χ = 0 by rw [sub_mul, e, one_mul,
    sub_self])).resolve_left (sub_ne_zero.mpr ha)

omit [μ.IsMulLeftInvariant] in
include hχ hf in
theorem integrated_reflection (n : ℤ) :
    M.coefficient μ f χ n + f 0 * mean μ χ =
      (M.q ^ M.δ) ^ n * (M.coefficient μ (D.fourier f) (fun k => (χ k)⁻¹) (-n) +
        D.fourier f 0 * mean μ χ) := by
  have hi : Integrable (fun k => theta F f (M.lift n k) * χ k) μ :=
    ((M.smooth f hf n).mul hχ).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hj : Integrable (fun k => theta F (D.fourier f) (M.lift (-n) k⁻¹) * χ k) μ :=
    (((M.smooth _ (D.fourier_mem hf) (-n)).comp continuous_inv).mul hχ).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hc : Integrable (fun k => χ k) μ :=
    hχ.integrable_of_hasCompactSupport (.of_compactSpace _)
  have he : M.coefficient μ (D.fourier f) (fun k => (χ k)⁻¹) (-n) =
      ∫ k, theta F (D.fourier f) (M.lift (-n) k⁻¹) * χ k ∂μ := by
    unfold coefficient
    rw [← integral_inv_eq_self]
    have hinv (k : K) : χ k⁻¹ = (χ k)⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← map_mul]; simp)
    simp only [hinv, inv_inv]
  rw [he]
  unfold coefficient mean
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add hi (hc.const_mul _),
    ← integral_add hj (hc.const_mul _), ← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun k => by dsimp only; rw [← add_mul, M.reflect hf, mul_assoc, add_mul]

omit [IsTopologicalGroup K] [CompactSpace K] [BorelSpace K] [IsFiniteMeasure μ] [μ.IsInvInvariant] [μ.IsMulLeftInvariant] in
include hf in
theorem bound_exists :
    ∃ L : ℕ, ∀ n : ℕ, L < n →
      M.coefficient μ f χ (-n) = 0 ∧
      M.coefficient μ (D.fourier f) (fun k => (χ k)⁻¹) (-n) = 0 := by
  obtain ⟨b, hb⟩ := M.compact_support hf
  obtain ⟨c, hc⟩ := M.compact_support (D.fourier_mem hf)
  refine ⟨max b c, fun n hn => ?_⟩
  obtain ⟨h, h'⟩ := max_lt_iff.mp hn
  simp [coefficient, hb n h, hc n h']

def shells (hf : f ∈ D.S) (hχ : Continuous χ) : ShellPair where
  Q := M.q ^ M.δ
  A := f 0 * mean μ χ
  B := D.fourier f 0 * mean μ χ
  c := M.coefficient μ f χ
  d := M.coefficient μ (D.fourier f) (fun k => (χ k)⁻¹)
  N := (M.bound_exists μ χ hf).choose
  cutoff := (M.bound_exists μ χ hf).choose_spec
  reflection := M.integrated_reflection μ χ hχ hf
  nonzero := M.Q_ne

/-- Degree m is empty off δℤ. On degree δn the character is z^n χ(k). -/
def slice (g : A → ℂ) (ρ : K → ℂ) (z : ℂ) : ℤ → ℂ :=
  Function.extend (fun n : ℤ => (M.δ : ℤ) * n)
    (fun n => ∫ k, theta F g (M.lift n k) * (z ^ n * ρ k) ∂μ) 0

def globalZ (g : A → ℂ) (ρ : K → ℂ) (z u : ℂ) :=
  ∑' m : ℤ, u ^ m * M.slice μ g ρ z m

omit [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K] in
theorem degree_injective : Function.Injective (fun n : ℤ => (M.δ : ℤ) * n) :=
  mul_right_injective₀ (Int.natCast_ne_zero.mpr M.step)

omit [IsTopologicalGroup K] [CompactSpace K] [BorelSpace K] [IsFiniteMeasure μ] [μ.IsInvInvariant] [μ.IsMulLeftInvariant] in
theorem unfold_slice (g : A → ℂ) (ρ : K → ℂ) (z u : ℂ) (n : ℤ) :
    u ^ ((M.δ : ℤ) * n) * M.slice μ g ρ z (M.δ * n) =
      (z * u ^ M.δ) ^ n * M.coefficient μ g ρ n := by
  unfold slice coefficient
  rw [M.degree_injective.extend_apply, zpow_mul, zpow_natCast, mul_zpow, mul_comm (z ^ n),
    mul_assoc, ← integral_const_mul (z ^ n)]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall fun k => by ring

omit [IsTopologicalGroup K] [CompactSpace K] [BorelSpace K] [IsFiniteMeasure μ] [μ.IsInvInvariant] [μ.IsMulLeftInvariant] in
theorem sum_iff (g : A → ℂ) (ρ : K → ℂ) (z u v : ℂ) :
    HasSum (fun m => u ^ m * M.slice μ g ρ z m) v ↔
      HasSum (fun n => (z * u ^ M.δ) ^ n * M.coefficient μ g ρ n) v := by
  rw [← M.degree_injective.hasSum_iff]
  · simp only [Function.comp_def, M.unfold_slice]
  intro m hm
  simp [slice, Function.extend_apply' _ _ m hm]

omit [μ.IsMulLeftInvariant] in
theorem tate_hasSum (z u : ℂ) (hw : ‖z * u ^ M.δ‖ < 1)
    (hq : ‖M.q ^ M.δ * (z * u ^ M.δ)‖ < 1) :
    HasSum (fun m => u ^ m * M.slice μ f χ z m)
      ((M.shells μ χ hf hχ).Z (z * u ^ M.δ)) := by
  rw [M.sum_iff]
  exact (M.shells μ χ hf hχ).convergence hw hq

omit [μ.IsMulLeftInvariant] in
theorem tate_dual_hasSum (z u : ℂ) (hw : ‖z⁻¹ * u ^ M.δ‖ < 1)
    (hq : ‖M.q ^ M.δ * (z⁻¹ * u ^ M.δ)‖ < 1) :
    HasSum (fun m => u ^ m * M.slice μ (D.fourier f) (fun k => (χ k)⁻¹) z⁻¹ m)
      ((M.shells μ χ hf hχ).dual.Z (z⁻¹ * u ^ M.δ)) := by
  rw [M.sum_iff]
  exact (M.shells μ χ hf hχ).dual.convergence hw hq

omit [μ.IsMulLeftInvariant] in
theorem tate_FE (z u : ℂ) (hw : z * u ^ M.δ ≠ 0) (h₁ : 1 - z * u ^ M.δ ≠ 0)
    (h₂ : 1 - M.q ^ M.δ * (z * u ^ M.δ) ≠ 0) :
    (M.shells μ χ hf hχ).dual.Z (z⁻¹ * (M.q⁻¹ * u⁻¹) ^ M.δ) =
      (M.shells μ χ hf hχ).Z (z * u ^ M.δ) :=
  (M.shells μ χ hf hχ).global_FE rfl hw h₁ h₂

theorem ramified_laurent (z : ℂ) (h : ∃ k, χ k ≠ 1) :
    ∃ p : LaurentPolynomial ℂ, ∀ u : ℂˣ,
      (M.shells μ χ hf hχ).Z (z * (u : ℂ) ^ M.δ) =
        LaurentPolynomial.eval₂ (RingHom.id ℂ) u p := by
  apply ShellPair.laurent
  · exact mul_eq_zero_of_right _ (orthogonality μ χ h)
  · exact mul_eq_zero_of_right _ (orthogonality μ χ h)

end DegreeModel

end LanglandsAutomorphic.TateAndAdjoint

