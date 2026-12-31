
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.GodementJacquetCS.FourierSpace
import Mathlib.MeasureTheory.Integral.Prod


/-!
# Inversion and duality over the entire matrix Schwartz space

Linearity is used only after establishing Bochner integrability.
The adjointness identity is proved independently by absolute integrability on the product.
-/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace LanglandsAutomorphic.GodementJacquetCS.MatrixFourier
open scoped MatrixFourier MatrixFourier.Data

namespace Data
variable {n : ℕ} {F : Type*} [NontriviallyNormedField F] [MeasurableSpace F]
  (D : Data F n)

theorem fourier_zero : D.fourier 0 = 0 := by
  funext Y
  simp [fourier]

theorem fourier_smul (a : ℂ) (f : Mat F n → ℂ) :
    D.fourier (a • f) = a • D.fourier f := by
  funext Y
  simp only [fourier, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]

theorem fourier_modulate (A : Mat F n) (f : Mat F n → ℂ) (X : Mat F n) :
    D.fourier (fun Y => D.ψ (A * Y).trace * f Y) X = D.fourier f (A + X) := by
  unfold fourier
  refine integral_congr_ae (Filter.Eventually.of_forall fun Y => ?_)
  simp only [mul_add, Matrix.trace_add, D.add, Matrix.trace_mul_comm A Y]
  rw [mul_comm _ (f Y), mul_assoc]

variable [BorelSpace F] [SecondCountableTopology F] [ProperSpace F] [IsUltrametricDist F]

theorem integrable {f : Mat F n → ℂ} (hf : f ∈ D.schwartz) : Integrable f D.μ := by
  obtain ⟨hl, hc⟩ := D.mem_iff.mp hf
  exact hl.continuous.integrable_of_hasCompactSupport hc

theorem integrable_kernel {f : Mat F n → ℂ} (hf : f ∈ D.schwartz) (Y : Mat F n) :
    Integrable (fun X => f X * D.ψ (X * Y).trace) D.μ := by
  refine (D.integrable hf).mul_bdd (c := 1) ?_ (Filter.Eventually.of_forall fun _ => (D.norm_ψ _).le)
  exact (D.cont.comp (continuous_id.mul continuous_const).matrix_trace).aestronglyMeasurable

theorem fourier_add {f g : Mat F n → ℂ} (hf : f ∈ D.schwartz) (hg : g ∈ D.schwartz) :
    D.fourier (f + g) = D.fourier f + D.fourier g := by
  funext Y
  simp only [fourier, Pi.add_apply, add_mul]
  exact integral_add (D.integrable_kernel hf Y) (D.integrable_kernel hg Y)

theorem fourier_mem {f : Mat F n → ℂ} (hf : f ∈ D.schwartz) : D.fourier f ∈ D.schwartz := by
  induction hf using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨⟨A, k⟩, rfl⟩ := h
    rw [D.fourier_cell]
    simp only [mul_assoc]
    exact D.schwartz.smul_mem _ (D.modulate_mem A (D.cell_mem 0 (-k)))
  | zero => rw [D.fourier_zero]; exact D.schwartz.zero_mem
  | add _ _ x y h g => rw [D.fourier_add x y]; exact D.schwartz.add_mem h g
  | smul a _ _ h => rw [D.fourier_smul]; exact D.schwartz.smul_mem a h

theorem inversion_tile (A : Mat F n) (m : Shape n) :
    D.fourier (D.fourier (D.tile A m)) = fun X => D.tile A m (-X) := by
  classical
  let c := (D.q : ℂ) ^ (-(∑ i, ∑ j, m i j))
  have eq : D.fourier (D.tile A m) =
      c • (fun Y => D.ψ (A * Y).trace * D.tile 0 (dual m) Y) := by
    rw [D.fourier_tile]
    funext Y
    exact mul_assoc _ _ _
  rw [eq, D.fourier_smul]
  funext X
  rw [Pi.smul_apply, smul_eq_mul, D.fourier_modulate, D.fourier_tile, dual_dual, sum_dual]
  simp only [zero_mul, Matrix.trace_zero, D.trivial 0 (by simp), mul_one, c, zpow_neg,
    inv_inv, ← mul_assoc, inv_mul_cancel₀ (zpow_ne_zero _ D.q_ne), one_mul]
  rw [D.tile_eq, D.tile_eq, sub_zero, sub_eq_neg_add, ← neg_add]
  have h : -(A + X) ∈ D.box m ↔ A + X ∈ D.box m :=
    ⟨fun h => by simpa using D.neg_mem_box h, D.neg_mem_box⟩
  simp only [h]

theorem inversion {f : Mat F n → ℂ} (hf : f ∈ D.schwartz) :
    D.fourier (D.fourier f) = fun X => f (-X) := by
  induction hf using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨⟨A, k⟩, rfl⟩ := h
    exact D.inversion_tile A _
  | zero => rw [D.fourier_zero, D.fourier_zero]; rfl
  | add _ _ x y h g =>
    rw [D.fourier_add x y, D.fourier_add (D.fourier_mem x) (D.fourier_mem y), h, g]
    rfl
  | smul _ _ _ h =>
    rw [D.fourier_smul, D.fourier_smul, h]
    rfl

theorem parseval {f g : Mat F n → ℂ} (hf : f ∈ D.schwartz) (hg : g ∈ D.schwartz) :
    (∫ X, f X * D.fourier g X ∂D.μ) = ∫ Y, D.fourier f Y * g Y ∂D.μ := by
  let K X Y := f X * g Y * D.ψ (X * Y).trace
  have hK : Integrable (Function.uncurry K) (D.μ.prod D.μ) := by
    refine ((D.integrable hf).mul_prod (D.integrable hg)).mul_bdd
      (g := fun z => D.ψ (z.1 * z.2).trace) (c := 1) ?_
      (Filter.Eventually.of_forall fun _ => (D.norm_ψ _).le)
    exact (D.cont.comp (continuous_fst.mul continuous_snd).matrix_trace).aestronglyMeasurable
  calc
    _ = ∫ X, ∫ Y, K X Y ∂D.μ ∂D.μ := by
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun X => ?_
      simp only [K, fourier, mul_assoc, Matrix.trace_mul_comm X, integral_const_mul]
    _ = ∫ Y, ∫ X, K X Y ∂D.μ ∂D.μ := integral_integral_swap hK
    _ = _ := by
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun Y => ?_
      simp only [K, fourier, mul_right_comm (f _) (g Y), integral_mul_const]

end Data
end LanglandsAutomorphic.GodementJacquetCS.MatrixFourier
