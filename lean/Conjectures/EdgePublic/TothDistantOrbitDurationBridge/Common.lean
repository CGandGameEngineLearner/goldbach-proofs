import Conjectures.EdgePublic.TothDistantOrbitDurationBridge.Law

noncomputable section
namespace DistantBridge

open MeasureTheory TothFarBridge
open scoped Classical

variable {d : ℕ}

def pinned (R : TothPTL.RWData d) (b : ℝ) (z : Fin d → ℤ) : ProbabilityMeasure (Paths d) :=
  (conditioned R.ν {ξ | disp R.N ξ b = z}).map fun ξ => clamped 1 (path R.N b ξ)

def drift (v : Y d) (w : W d) (q : ℚ) (i : Fin d) : ℝ :=
  (q : ℝ) * v i + rescale 1 w q i

def driftLaw (κ : Measure (W d)) [IsProbabilityMeasure κ] (v : Y d) :
    ProbabilityMeasure (Paths d) :=
  limitLaw κ (drift v) 1

lemma drift_meas (v : Y d) (q : ℚ) : Measurable (fun w => drift v w q) := by
  unfold drift rescale
  fun_prop

lemma pinned_integral (R : TothPTL.RWData d) (b : ℝ) (z : Fin d → ℤ)
    (hp : R.ν {ξ | disp R.N ξ b = z} ≠ 0)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {g : Paths d → E} (hg : Measurable g) :
    (∫ p, g p ∂(pinned R b z : Measure (Paths d))) =
      (R.ν.real {ξ | disp R.N ξ b = z})⁻¹ •
        (∫ ξ, if disp R.N ξ b = z then g (clamped 1 (path R.N b ξ)) else 0 ∂R.ν) := by
  have hs : MeasurableSet {ξ | disp R.N ξ b = z} :=
    (meas_disp R.hN_meas _) (measurableSet_singleton z)
  have he : (conditioned R.ν {ξ | disp R.N ξ b = z} : Measure R.Ξ) =
      ProbabilityTheory.cond R.ν {ξ | disp R.N ξ b = z} := by
    change (if R.ν {ξ | disp R.N ξ b = z} = 0 then R.ν else
      ProbabilityTheory.cond R.ν {ξ | disp R.N ξ b = z}) = _
    exact ite_eq_right hp
  rw [pinned, ProbabilityMeasure.toMeasure_map,
    integral_map (meas_clamped_path R.hN_meas _ _).aemeasurable hg.aestronglyMeasurable, he]
  rw [ProbabilityTheory.cond, integral_smul_measure, ← integral_indicator hs, ENNReal.toReal_inv]
  simp only [Set.indicator, Set.mem_ofPred_eq, measureReal_def]

def err (d : ℕ) (β : ℝ) : ℝ :=
  if d = 3 then β^(-(1:ℝ)/4) else if d = 4 then Real.log (2*β)/β else β^(1-(d:ℝ)/2)

def refArg (R : TothPTL.RWData d) (β : ℝ) (x y : TothPTL.Lat d) (F : ℝ → W d → ℝ) : ℝ :=
  let r := TothGreen.radius (y-x)
  ∑' j : ℕ, ∫ ξ, if TothFarBridge.disp R.N ξ (((j:ℝ)+1)*β) = y-x then
    F (((j:ℝ)+1)*β/r^2) (fun _i u i =>
      (TothFarBridge.disp R.N ξ (((u.val:ℝ)*((j:ℝ)+1))*β) i : ℝ)/r) else 0 ∂R.ν

end DistantBridge
end
