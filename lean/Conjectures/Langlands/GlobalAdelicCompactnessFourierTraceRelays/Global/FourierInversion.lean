import Conjectures.Langlands.GlobalAdelicCompactnessFourierTraceRelays.Global.FourierUniqueness
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

namespace LanglandsBCKit.GlobalInterfaces

/-! Orthogonality and uniform inversion under absolute summability.
The same uniqueness argument parametrizes all continuous characters. -/

noncomputable section
namespace LanglandsBCGlobal.Fourier

open MeasureTheory Topology
variable {A Q : Type*} [AddCommGroup A] [AddCommGroup Q] [TopologicalSpace Q]

variable [MeasurableSpace Q] [MeasurableAdd Q] (μ : Measure Q) [μ.IsAddLeftInvariant]

omit [TopologicalSpace Q] in
theorem vanish (ψ : AddChar Q ℂ) (ne : ψ ≠ 0) : ∫ x, ψ x ∂μ = 0 := by
  by_contra nz
  apply ne
  apply AddChar.ext
  intro y
  have e := integral_add_left_eq_self (μ := μ) ψ y
  simp only [AddChar.map_add_eq_mul, integral_const_mul] at e
  exact (mul_eq_right₀ nz).mp e

namespace Complete
variable [CompactSpace Q] [OpensMeasurableSpace Q] [IsProbabilityMeasure μ]
  {χ : A →+ AddChar Q ℂ} (h : Complete χ)

omit [MeasurableAdd Q] [μ.IsAddLeftInvariant] in
theorem diagonal (a : A) : h.coefficient μ a (h.wave a) = 1 := by
  rw [h.formula μ]
  have eq (x : Q) : h.wave a x * χ a (-x) = 1 := by
    change χ a x * χ a (-x) = 1
    rw [← AddChar.map_add_eq_mul,add_neg_cancel,AddChar.map_zero_eq_one]
  simp [eq]

theorem offDiagonal {a b : A} (ne : b ≠ a) : h.coefficient μ a (h.wave b) = 0 := by
  rw [h.formula μ]
  exact vanish μ (χ b - χ a) (sub_ne_zero.mpr (h.injective.ne ne))

variable [μ.IsOpenPosMeasure]

include h μ in
theorem exhausts (ψ : AddChar Q ℂ) (hc : Continuous ψ) : ∃! a, χ a = ψ := by
  apply existsUnique_of_exists_of_unique _ (fun a b ha hb => h.injective (ha.trans hb.symm))
  by_contra! ne
  let f : C(Q,ℂ) := ⟨ψ,hc⟩
  have eq : f = 0 := by
    apply h.uniqueness μ
    intro a
    rw [h.formula μ]
    exact vanish μ (ψ - χ a) (sub_ne_zero.mpr (ne a).symm)
  have he : ψ 0 = 0 := DFunLike.congr_fun eq 0
  exact one_ne_zero ((AddChar.map_zero_eq_one ψ).symm.trans he)

omit [MeasurableSpace Q] [MeasurableAdd Q] [OpensMeasurableSpace Q] in
theorem waveBound (a : A) : ‖h.wave a‖ ≤ 1 :=
  ((h.wave a).norm_le zero_le_one).mpr fun x => (h.unit a x).le

theorem uniform (f : C(Q,ℂ)) (sum : Summable (fun a => h.coefficient μ a f)) :
    HasSum (fun a => h.coefficient μ a f • h.wave a) f := by
  classical
  have s : Summable (fun a => h.coefficient μ a f • h.wave a) :=
    Summable.of_norm_bounded (summable_norm_iff.mpr sum) fun a =>
      (norm_smul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (h.waveBound a))
  obtain ⟨g,hg⟩ := s
  suffices e : g = f by rwa [e] at hg
  apply h.ext μ
  intro a
  apply (hg.mapL (h.coefficient μ a)).unique
  apply (hasSum_ite_eq a (h.coefficient μ a f)).congr_fun
  intro b
  rw [map_smul,smul_eq_mul]
  split
  · subst b
    rw [h.diagonal μ,mul_one]
  · rename_i ne
    rw [h.offDiagonal μ ne,mul_zero]

theorem point (f : C(Q,ℂ)) (sum : Summable (fun a => h.coefficient μ a f)) (x : Q) :
    HasSum (fun a => h.coefficient μ a f * χ a x) (f x) :=
  (h.uniform μ f sum).mapL (ContinuousMap.evalCLM ℂ x)

theorem atZero (f : C(Q,ℂ)) (sum : Summable (fun a => h.coefficient μ a f)) :
    HasSum (fun a => h.coefficient μ a f) (f 0) := by
  simpa only [AddChar.map_zero_eq_one,mul_one] using h.point μ f sum 0

end Complete
end LanglandsBCGlobal.Fourier
end

end LanglandsBCKit.GlobalInterfaces
