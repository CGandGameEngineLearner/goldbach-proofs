import Conjectures.Cuts.Refute79862646144ed6bb44188e94.FirstPassage
import Conjectures.Cuts.Refute79862646144ed6bb44188e94.LocalProcess

/-!
# The field reduction

The hypotheses fall into three groups. FieldModel concerns observations
in the fixed square and the unit annulus. PatternInput concerns the
excursions and Dirichlet local-set representations. ResolutionInput
concerns the limiting law after localization.

No construction of the three inputs for Brownian paths is asserted here.
-/
open MeasureTheory Filter
open scoped Topology ENNReal
noncomputable section
namespace Peres

open GridMark Frame.Grid

structure FieldModel where
  E : Type
  [meas : MeasurableSpace E]
  [top : TopologicalSpace E]
  [polish : PolishSpace E]
  [borel : BorelSpace E]
  π : Measure E
  [prob : IsProbabilityMeasure π]
  T : Type
  [tmeas : MeasurableSpace T]
  μ : Measure T
  [annulusProb : IsProbabilityMeasure μ]
  H : Windows E
  G : Windows E
  U : Windows T
  V : Windows T
  observableH : Observable H
  observableG : Observable G
  diffuse : Diffuse π H
  regularH : ∀ᵐ e ∂π, GradientBound (fun n => H e n 0)
  regularG : ∀ᵐ e ∂π, GradientBound (fun n => G e n 0)
  shifts : Macroscopic.OuterShifts π H G
  circles : Circles π
  localFields : AnnulusProcess π μ H G U V circles

namespace FieldModel
instance (A : FieldModel) : MeasurableSpace A.E := A.meas
instance (A : FieldModel) : TopologicalSpace A.E := A.top
instance (A : FieldModel) : PolishSpace A.E := A.polish
instance (A : FieldModel) : BorelSpace A.E := A.borel
instance (A : FieldModel) : IsProbabilityMeasure A.π := A.prob
instance (A : FieldModel) : MeasurableSpace A.T := A.tmeas
instance (A : FieldModel) : IsProbabilityMeasure A.μ := A.annulusProb

/-- Five uses of the same passage argument. The first three use the
square law, the last two the normalized annulus law. -/
structure PatternInput (A : FieldModel) (p : ℝ) where
  main : FirstPassage p A.π central A.H A.G
  inner : FirstPassage p A.π innerBand (-A.H) A.G
  outer : FirstPassage p A.π outerBand (-A.H) A.G
  plus : FirstPassage p A.μ localBand A.U A.V
  minus : FirstPassage p A.μ localBand (-A.U) A.V

/-- Construct labels, signed projections, and correction data with
arbitrarily small location cost. The same extension must support all
logarithmic enlargements used at a given weak limit. -/
def ResolutionInput (A : FieldModel) : Prop :=
  ∀ L : ℝ, 0 ≤ L → ∀ N : Limit A.π A.H A.G L, ∃ B : Extension N,
    ∀ ε : ℝ, 0 < ε → ∃ a : ℕ, Nonempty (Resolution A.circles.fields B.sample a ε)

variable {A : FieldModel} {p : ℝ} (P : PatternInput A p)

include P in
theorem localized (hp : 0 < p) :
    ∃ L : ℝ, 0 ≤ L ∧ ∃ N : Limit A.π A.H A.G L,
      0 < (N.law : Measure (Raw A.E)) GridMark.interior := by
  apply GridMark.localize A.π A.H A.G A.observableH A.observableG
  exact large_scale_localization (P.main.frequent hp) (P.inner.frequent hp)
    (P.outer.frequent hp) A.shifts
    (A.regularH.mono fun _ h => Macroscopic.mesh_of_gradient h)
    (A.regularG.mono fun _ h => Macroscopic.mesh_of_gradient h)

include P in
theorem frames (hp : 0 < p) {L : ℝ} (hL : 0 ≤ L) (N : Limit A.π A.H A.G L)
    (B : Extension N) : Nonempty (LocalFrames A.circles.fields B.sample ℂ) := by
  have hm : ∀ l, MeasurableSet (both localBand A.U A.V l) :=
    fun l => (P.plus.measurable_display l).inter (P.minus.measurable_display l)
  obtain ⟨l, hn⟩ := A.localFields.net hm (P.plus.frequent hp) (P.minus.frequent hp)
  let b := 25 * |A.localFields.C| + 1
  have hb : 0 < b := by unfold b; positivity
  have hC : 25 * A.localFields.C ≤ b ^ 2 := by
    unfold b
    nlinarith [le_abs_self A.localFields.C, abs_nonneg A.localFields.C]
  exact local_frames N B A.circles A.observableH A.observableG A.diffuse hL
    l.property hb hC hn (A.localFields.control hm A.regularH A.regularG l b)

include P in
theorem not_positive (R : ResolutionInput A) : ¬ 0 < p := by
  intro hp
  obtain ⟨L, hL, N, hpos⟩ := localized P hp
  obtain ⟨B, hB⟩ := R L hL N
  obtain ⟨F⟩ := frames P hp hL N B
  exact hpos.ne' (null_of_extensions N B A.circles.fields F hB)

end FieldModel
end Peres
end
