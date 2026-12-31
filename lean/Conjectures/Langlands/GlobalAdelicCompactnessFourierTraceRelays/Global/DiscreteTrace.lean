import Conjectures.Langlands.GlobalAdelicCompactnessFourierTraceRelays.Global.Trace

namespace LanglandsBCKit.GlobalInterfaces

/-! Counting measure and the case of no proper parabolics. -/

noncomputable section
namespace LanglandsBCGlobal.Arthur

open MeasureTheory Filter Polynomial

theorem constant (a : ℂ) : Asymptotic (fun _ => a) (C a) :=
  Asymptotic.exactExpansion Modes.zero (by simp)

variable {X I : Type*}

def noCuts (X : Type*) : Cuts ℕ X (fun _ : Empty => Unit) :=
  ⟨⟨fun p => Empty.elim p, fun p => Empty.elim p, fun p => Empty.elim p⟩,
    fun p => Empty.elim p, fun p => Empty.elim p⟩

def noOrbits (X : Type*) : Averages X (fun _ : Empty => Unit) (fun _ => Unit) :=
  ⟨⟨fun p => Empty.elim p, fun p => Empty.elim p⟩,fun p => Empty.elim p⟩

def compact (K : X → X → ℂ) : Kernels (noCuts X) (noOrbits X) :=
  ⟨id,⟨K,fun _ p => Empty.elim p⟩,fun p => Empty.elim p⟩

theorem compactGeometric (K : X → X → ℂ) (n : ℕ) (x : X) :
    (compact K).geometric n x = K x x := by
  simp [Kernels.geometric, Cuts.alternate, compact, Kernels.kernel]

theorem compactSpectral (K : X → X → ℂ) (n : ℕ) (x : X) :
    (compact K).spectral n x = K x x := by
  simp [Kernels.spectral, Averages.diagonal, Averages.truncate, Cuts.alternate, compact, Kernels.kernel]

theorem compactBoundary (K : X → X → ℂ) (n : ℕ) (x : X) : (compact K).boundary n x = 0 := by
  simp [Kernels.boundary]

namespace Expansion

variable [MeasurableSpace X] [MeasurableSpace I] [Countable X] [Countable I]
  [MeasurableSingletonClass X] [MeasurableSingletonClass I]

theorem counting :
    (Measure.count : Measure X).prod (Measure.count : Measure I) = Measure.count := by
  apply Measure.ext_of_singleton
  rintro ⟨x, i⟩
  rw [Measure.count_singleton, ← Set.singleton_prod_singleton, Measure.prod_prod,
    Measure.count_singleton, Measure.count_singleton, one_mul]

def series (K : ℕ → X → ℂ) (a : X → I → ℂ)
    (hs : Summable (Function.uncurry a)) (he : ∀ n x, ∑' i, a x i = K n x) :
    Expansion Measure.count (Measure.count : Measure I) K := by
  refine ⟨fun _ => a, Eventually.of_forall fun _ => ?_,
    Eventually.of_forall fun n => Eventually.of_forall fun x => ?_⟩
  · rw [counting]
    exact integrable_count_iff.mpr hs.norm
  · have hi : Integrable (a x) Measure.count :=
      integrable_count_iff.mpr (hs.prod_factor x).norm
    rw [integral_countable hi, ← he]
    simp [measureReal_def]

theorem seriesTrace [Fintype X] (K : ℕ → X → ℂ) (a : X → I → ℂ)
    (hs : Summable (Function.uncurry a)) (he : ∀ n x, ∑' i, a x i = K n x) (n : ℕ) :
    (series K a hs he).side n = ∑ x, K n x := by
  obtain ⟨m, hm⟩ := (series K a hs he).trace.exists
  rw [integral_count] at hm
  exact hm.trans (Finset.sum_congr rfl fun x _ => (he m x).symm.trans (he n x))

end Expansion
end LanglandsBCGlobal.Arthur
end

end LanglandsBCKit.GlobalInterfaces
