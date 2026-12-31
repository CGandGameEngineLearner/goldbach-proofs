
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.GodementJacquetCS.Restriction
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.GodementJacquetCS.FourierInversion


/-!
# Fourier descent to the diagonal

Trace duality exchanges opposite entries. This preserves the off-diagonal
part of our asymmetric cutoffs exactly, before taking any limit. Hence
the whole matrix problem descends to simultaneous reflection on ℤⁿ.
-/
noncomputable section
open Finset Filter MeasureTheory
open LanglandsAutomorphic.GodementJacquetCS.MatrixFourier
namespace LanglandsAutomorphic.GodementJacquetCS.GJ
open scoped MatrixFourier MatrixFourier.Data

variable {n : ℕ} {F : Type*} [NontriviallyNormedField F] [MeasurableSpace F]
  (D : Data F n)

open Topology
variable [IsUltrametricDist F] [BorelSpace F] [SecondCountableTopology F] [ProperSpace F]
variable {f g : Mat F n → ℂ}

theorem cut_add (hf : f ∈ D.schwartz) (hg : g ∈ D.schwartz) (m : Indices n) (R : ℤ) :
    cut D (f + g) m R = cut D f m R + cut D g m R := by
  have key {u : Mat F n → ℂ} (hu : u ∈ D.schwartz) :
      Integrable (fun X => u X * D.tile 0 (window m R) X) D.μ := by
    obtain ⟨hl, hc⟩ := D.mem_iff.mp hu
    exact (hl.continuous.mul (D.tile_lc _ _).continuous).integrable_of_hasCompactSupport hc.mul_right
  simp only [cut, Pi.add_apply, add_mul, integral_add (key hf) (key hg), mul_add]

omit [IsUltrametricDist F] [ProperSpace F] [SecondCountableTopology F] [BorelSpace F] in
theorem cut_smul (a : ℂ) (m : Indices n) (R : ℤ) :
    cut D (a • f) m R = a * cut D f m R := by
  simp only [cut, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]
  ring

theorem converges (hf : f ∈ D.schwartz) (m : Indices n) :
    Tendsto (cut D f m) atTop (𝓝 (averages D f m)) := by
  suffices ∃ c, Tendsto (cut D f m) atTop (𝓝 c) by
    obtain ⟨c, hc⟩ := this
    rwa [averages, hc.limUnder_eq]
  induction hf using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨⟨A, k⟩, rfl⟩ := h
    exact ⟨_, tendsto_const_nhds.congr'
      (show cut D (D.cell A k) m =ᶠ[atTop] _ from stable_cell D m A k).symm⟩
  | zero =>
    refine ⟨0, ?_⟩
    simp [show cut D 0 m = fun _ => 0 by ext; simp [cut]]
  | add _ _ hx hy h g =>
    obtain ⟨a, ha⟩ := h
    obtain ⟨b, hb⟩ := g
    exact ⟨_, (ha.add hb).congr' (Eventually.of_forall fun R => (cut_add D hx hy m R).symm)⟩
  | smul c _ _ h =>
    obtain ⟨a, ha⟩ := h
    exact ⟨_, (ha.const_mul c).congr' (Eventually.of_forall fun R => (cut_smul D c m R).symm)⟩

theorem averages_add (hf : f ∈ D.schwartz) (hg : g ∈ D.schwartz) :
    averages D (f + g) = averages D f + averages D g := by
  funext m
  exact (((converges D hf m).add (converges D hg m)).congr'
    (Eventually.of_forall fun R => (cut_add D hf hg m R).symm)).limUnder_eq

theorem averages_smul (hf : f ∈ D.schwartz) (a : ℂ) :
    averages D (a • f) = a • averages D f := by
  funext m
  exact (((converges D hf m).const_mul a).congr'
    (Eventually.of_forall fun R => (cut_smul D a m R).symm)).limUnder_eq

theorem cut_reflection (hf : f ∈ D.schwartz) (m : Indices n) (R : ℤ) :
    cut D (D.fourier f) m R = (D.q : ℂ) ^ (∑ i, m i) * cut D f (-m) R := by
  have he : mass (normalize m R) + -mass (window m R) =
      (∑ i, m i) + mass (normalize (-m) R) := by
    rw [mass_window]
    have := mass_normal m R
    omega
  have h0 : D.ψ 0 = 1 := D.trivial 0 (by simp)
  simp only [cut, ← D.parseval hf (D.tile_mem 0 (window m R)), D.fourier_tile,
    dual_window, zero_mul, Matrix.trace_zero, h0, mul_one]
  simp_rw [mul_left_comm (f _) _ (D.tile _ _ _), integral_const_mul]
  rw [← mul_assoc, ← mul_assoc, ← zpow_add₀ D.q_ne, ← zpow_add₀ D.q_ne]
  exact congrArg (fun a : ℤ => (D.q : ℂ) ^ a * _) he

theorem reflection (hf : f ∈ D.schwartz) (m : Indices n) :
    averages D (D.fourier f) m = (D.q : ℂ) ^ (∑ i, m i) * averages D f (-m) :=
  (((converges D hf (-m)).const_mul _).congr'
    (Eventually.of_forall fun R => (cut_reflection D hf m R).symm)).limUnder_eq

theorem descent (hf : f ∈ D.schwartz) (t : Fin n → ℂ) :
    numerator D.q (star D.q t) (averages D (D.fourier f)) =
      numerator D.q t (averages D f) :=
  numerator_dual D.q_ne t _ _ (reflection D hf)

end LanglandsAutomorphic.GodementJacquetCS.GJ
