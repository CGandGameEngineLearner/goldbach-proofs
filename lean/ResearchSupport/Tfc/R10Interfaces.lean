import Mathlib

open MeasureTheory

namespace Conjectures.Tfc.SharedR10

abbrev I := Set.Icc (-1 : ℝ) 1
abbrev Field := ContinuousMap I ℝ

noncomputable abbrev μ : Measure I :=
  ((volume : Measure ℝ).comap (Subtype.val : I → ℝ)).withDensity
    (fun t => ENNReal.ofReal ((2 / Real.pi) * Real.sqrt (1 - t.val^2)))

noncomputable abbrev v (t : I) : ℝ := (1 + t.val) / 2

noncomputable abbrev U (l : ℕ) (t : I) : ℝ :=
  (Polynomial.Chebyshev.U ℝ (l : ℤ)).eval t.val

noncomputable abbrev cf (W : I → ℝ) (l : ℕ) : ℝ :=
  ∫ t, W t * U l t ∂μ

noncomputable abbrev w : ℝ → ℝ :=
  Function.invFun (fun s : ℝ => s + s^5)

noncomputable abbrev src (t : I) (s : ℝ) : ℝ :=
  let z := v t * s
  let b := if v t = 1 then 3 else min 3 ((12/25) * v t / (1 - v t))
  let c := max (-b) (min b z)
  let y := w c
  if v t = 0 then 0 else 5 / (v t)^2 * (y^3 + 3*y^2 / (1+5*y^4) * (z-c))

noncomputable abbrev ns (W : Field) (t : I) : ℝ := src t (W t)

abbrev graph (k : ℕ) (c : Fin k → ℝ) (W : Field) : Prop :=
  (∀ i : Fin k, cf W i = c i) ∧
  (∀ j : ℕ, k ≤ j → ((j : ℝ)+1) * cf W j = cf (ns W) j)

noncomputable abbrev field (k : ℕ) (c : Fin k → ℝ) : Field :=
  Classical.epsilon (graph k c)

noncomputable abbrev residual (k : ℕ) (c : Fin k → ℝ) (i : Fin k) : ℝ :=
  cf (ns (field k c)) i / ((i : ℝ)+1) - c i

end Conjectures.Tfc.SharedR10
