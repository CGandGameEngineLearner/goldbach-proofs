
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.ParabolicEisensteinTheta.ChangeOfVariables
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.ParabolicEisensteinTheta.SpecialHaar
import Mathlib.MeasureTheory.Measure.Haar.DistribChar



noncomputable section
namespace LFInfra.ParabolicEisensteinTheta

open MeasureTheory MeasureTheory.Measure
open scoped NNReal Classical Pointwise
namespace Haar
variable {n k : ℕ} {F : Type} [Field F] [TopologicalSpace F]
  [IsTopologicalRing F] [LocallyCompactSpace F]

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
/-- The normalized local absolute value scales additive Haar measure. -/
def absolute (F : Type) [Field F] [TopologicalSpace F] [IsTopologicalRing F]
    [LocallyCompactSpace F] : F →*₀ ℝ≥0 where
  toFun x := if h : x = 0 then 0 else distribHaarChar F (Units.mk0 x h)
  map_zero' := by simp
  map_one' := by simp
  map_mul' x y := by
    by_cases hx : x = 0
    · simp [hx]
    by_cases hy : y = 0
    · simp [hy]
    simp only [dite_eq_right hx,dite_eq_right hy,dite_eq_right (mul_ne_zero hx hy),
      Units.mk0_mul,map_mul]

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem normalized [MeasurableSpace F] [BorelSpace F]
    {O : AddSubgroup F} (c : IsCompact (O : Set F)) (o : IsOpen (O : Set F)) :
    Normalization (absolute F) addHaar O where
  compact := c
  opened := o
  scale a ha := by
    change _ = (↑(if h : a = 0 then (0 : ℝ≥0) else
      distribHaarChar F (Units.mk0 a h)) : ENNReal) * _
    rw [dite_eq_right ha,distribHaarChar_mul]
    rfl

variable [ContinuousInv₀ F] [T2Space F] [SecondCountableTopology F] (b : Shape n k)
  [LocallyCompactSpace (std b F)] {K : Subgroup (std b F)}
  {O : AddSubgroup F}

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem gl_haar (c : IsCompact (O : Set F)) (o : IsOpen (O : Set F)) (h : Level K)
    (p : std b F) : modularCharacter p = productLaw b (absolute F) p := by
  let := borel F
  have : BorelSpace F := ⟨rfl⟩
  exact gl b _ (Measure.pi fun _ => addHaar) (fun M s nz _ =>
    linear_scale (normalized c o) M nz s) h p

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem sl_haar [LocallyCompactSpace (special b F)]
    (c : IsCompact (O : Set F)) (o : IsOpen (O : Set F)) (h : Level K)
    (l : Level (K.comap (forgetSL b))) (p : special b F) :
    modularCharacter p = productLaw b (absolute F) (forgetSL b p) :=
  (kernel_modular _ _ (sl_image b) h l p).trans (gl_haar b c o h _)

end Haar

end LFInfra.ParabolicEisensteinTheta
end
