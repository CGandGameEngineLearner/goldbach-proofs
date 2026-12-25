import Conjectures.Cuts.Refute79862646144ed6bb44188e94.Wiener
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Topology.Connected.TotallyDisconnected

/- The proposition fixed by the Goldbach problem. -/
def Peres.Problem : Prop :=
by
  classical
  exact
    let F := ContinuousMap NNReal ℝ
    let Ω := F × F
    let X (f : Ω) (t : ℝ) : ℂ := (f.1 t.toNNReal : ℂ) + (f.2 t.toNNReal : ℂ) * Complex.I
    let I := Set.Icc (0:ℝ) 1
    let T (f : Ω) (u : ℝ) := X f '' Set.Icc 0 u
    let K (S : Set ℂ) := S \ {x | ∃ y : ℂ, y ∉ S ∧ x ∈ frontier (connectedComponentIn Sᶜ y)}
    let D (f : Ω) (u : ℝ) := connectedComponentIn (K (T f u))
    let E : Set Ω := {f | ¬IsTotallyDisconnected (K (T f 1))}
    let L := (MeasureTheory.volume : MeasureTheory.Measure ℝ)
    ∀ P : MeasureTheory.Measure F, MeasureTheory.IsProbabilityMeasure P →
    ProbabilityTheory.IsBrownianReal (fun t (x : F) => x t) P →
    let μ := P.prod P
    let U := (L.restrict I).prod (L.restrict I)
    let J := U.prod μ
    let S (z : (ℝ × ℝ) × Ω) := (fun a : ℂ => a + (z.1.1 : ℂ) + (z.1.2 : ℂ)*Complex.I) '' T z.2 1
    let B := {z : ((ℝ × ℝ) × Ω) × ((ℝ × ℝ) × Ω) | ∃ C : Set ℂ, C ⊆ S z.1 ∩ S z.2 ∧ IsCompact C ∧ IsConnected C ∧ ¬C.Subsingleton}
    0 < (J.prod J) B
      |> fun result =>
        let _ : Ω → ℝ → ℂ → Set ℂ := D
        let _ : Set Ω := E
        result
