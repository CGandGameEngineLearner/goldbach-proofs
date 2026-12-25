import Conjectures.Cuts.Refute79862646144ed6bb44188e94.LongLaw
import Conjectures.Cuts.Refute79862646144ed6bb44188e94.HistoryReduction

/-!
# A finite schedule of Brownian pieces

The comparison assumption is a lower bound for all measurable events of
a confined pair of path segments, with the previous accepted segments
retained. It makes no assertion about a common crossing or a closed loop
in the excursion sets. That implication is proved by geometric tiling.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Metric
open scoped NNReal Topology
namespace Peres

def confined (d : LongCrossingData) : Set Sample :=
  {z | trace z.1 ⊆ d.inner ∧ trace z.2 ⊆ d.inner}

theorem longEvent_confined (d : LongCrossingData) : longEvent d ⊆ confined d :=
  fun _ h => ⟨h.1, h.2.1⟩

def accepted {Ω : Type*} (d : LongCrossingData)
    (active : ℕ → Set Ω) (read : ℕ → Ω → Sample) (n : ℕ) : Set Ω :=
  {ω | ∀ j < n, ω ∈ active j ∧ read j ω ∈ longEvent d}

theorem accepted_measurable {Ω : Type*} [MeasurableSpace Ω] (d : LongCrossingData)
    {a : ℕ → Set Ω} {f : ℕ → Ω → Sample}
    (ha : ∀ j, MeasurableSet (a j)) (hf : ∀ j, Measurable (f j)) (n : ℕ) :
    MeasurableSet (accepted d a f n) := by
  simp only [accepted, Set.ofPred_forall]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    (ha j).inter ((measurable_longEvent d).preimage (hf j))

variable {P : Measure PathR} {d : LongCrossingData} {D : Pattern}
  {Z : SetPair D} {tiles : Set (ℂ → ℂ)}

/-- A realization of a finite family of small copies. A single trial
can consist of many successive steps. Only the complete trials, indexed
by i, are required to be independent. -/
structure Schedule (P : Measure PathR) (d : LongCrossingData)
    (Z : SetPair D) (tiles : Set (ℂ → ℂ)) where
  Ω : Type
  [meas : MeasurableSpace Ω]
  law : ℕ → Measure Ω
  [prob : ∀ k, IsProbabilityMeasure (law k)]
  sets : ℕ → Ω → Z.S
  sets_meas : ∀ k, Measurable (sets k)

  rate₁ : ℕ → ℝ≥0
  rate₂ : ℕ → ℝ≥0
  diverge₁ : Tendsto (fun k => (rate₁ k : ℝ)) atTop atTop
  diverge₂ : Tendsto (fun k => (rate₂ k : ℝ)) atTop atTop
  count₁ : ℕ → Ω → ℕ
  count₂ : ℕ → Ω → ℕ
  poisson₁ : ∀ k, HasLaw (count₁ k) (poissonMeasure (rate₁ k)) (law k)
  poisson₂ : ∀ k, HasLaw (count₂ k) (poissonMeasure (rate₂ k)) (law k)
  factor : ℝ
  positive : 0 < factor
  pieces : ℕ
  nonempty : 0 < pieces
  tile : ℕ → ℂ → ℂ
  visit : ∀ φ ∈ tiles, ∃ j < pieces, tile j = φ
  active : ℕ → ℕ → ℕ → Set Ω
  read : ℕ → ℕ → ℕ → Ω → Sample
  active_meas : ∀ k i j, MeasurableSet (active k i j)
  read_meas : ∀ k i j, Measurable (read k i j)
  independent : ∀ k, iIndepSet
    (fun i => accepted d (active k i) (read k i) pieces) (law k)
  comparison : ∀ k i j, j < pieces → ∀ s ⊆ confined d, MeasurableSet s →
    factor * (pairLaw P).real s * (law k).real (accepted d (active k i) (read k i) j) ≤
    (law k).real (accepted d (active k i) (read k i) j ∩
      (active k i j ∩ read k i j ⁻¹' s))
  embedded : ∀ k i ω, i < min (count₁ k ω) (count₂ k ω) →
    ∀ j < pieces, ω ∈ active k i j → read k i j ω ∈ confined d →
      tile j '' (d.map '' trace (read k i j ω).1) ⊆ Z.left (sets k ω) ∧
      tile j '' (d.map '' trace (read k i j ω).2) ⊆ Z.right (sets k ω)

namespace Schedule
instance (U : Schedule P d Z tiles) : MeasurableSpace U.Ω := U.meas
instance (U : Schedule P d Z tiles) (k : ℕ) : IsProbabilityMeasure (U.law k) := U.prob k

variable (A : Schedule P d Z tiles)

theorem step (k i j : ℕ) (hj : j < A.pieces) :
    A.factor * crossingProbability P d *
      (A.law k).real (accepted d (A.active k i) (A.read k i) j) ≤
      (A.law k).real (accepted d (A.active k i) (A.read k i) (j+1)) := by
  refine (A.comparison k i j hj (longEvent d) (longEvent_confined d)
    (measurable_longEvent d)).trans (measureReal_mono ?_)
  rintro ω ⟨h,ha,hx⟩ t ht
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ht) with hlt|rfl
  · exact h t hlt
  · exact ⟨ha, hx⟩

theorem covered
    (h : ∀ S, (∀ φ ∈ tiles, Provides d.rect S φ) → witnessed D S)
    (k i : ℕ) (ω : A.Ω) (hi : i < min (A.count₁ k ω) (A.count₂ k ω))
    (hs : ω ∈ accepted d (A.active k i) (A.read k i) A.pieces) :
    A.sets k ω ∈ Z.has := by
  apply h
  intro φ hφ
  obtain ⟨j,hj,rfl⟩ := A.visit φ hφ
  obtain ⟨ha,hc⟩ := hs j hj
  obtain ⟨hu,hv⟩ := A.embedded k i ω hi j hj ha (longEvent_confined d hc)
  exact LongCrossingData.Occurs.provides hc hu hv

def excursions (h : ∀ S, (∀ φ ∈ tiles, Provides d.rect S φ) → witnessed D S) :
    Excursions (crossingProbability P d) Z where
  Ω := A.Ω
  meas := A.meas
  law := A.law
  prob := A.prob
  sets := A.sets
  sets_meas := A.sets_meas
  rate₁ := A.rate₁
  rate₂ := A.rate₂
  diverge₁ := A.diverge₁
  diverge₂ := A.diverge₂
  count₁ := A.count₁
  count₂ := A.count₂
  poisson₁ := A.poisson₁
  poisson₂ := A.poisson₂
  trial k i := accepted d (A.active k i) (A.read k i) A.pieces
  measurable k i := accepted_measurable d (A.active_meas k i) (A.read_meas k i) _
  independent := A.independent
  factor := A.factor
  positive := A.positive
  pieces := A.pieces
  nonempty := A.nonempty
  route k i := accepted d (A.active k i) (A.read k i)
  start k i := by simp [accepted]
  step := A.step
  finish _ _ := Set.Subset.rfl
  covered := A.covered h

end Schedule

variable {E : Type*} [MeasurableSpace E] {π : Measure E} {H G : Windows E}

/-- The local-set side of the input is independent of the chosen
Brownian law, rectangle, placement and excursion schedule. -/
structure LocalSetLaw (π : Measure E) (D : Pattern) (H G : Windows E) where
  Z : SetPair D
  Ω : Type
  [meas : MeasurableSpace Ω]
  law : ℕ → Measure Ω
  [prob : ∀ k, IsProbabilityMeasure (law k)]
  base : ℕ → Ω → E
  projected : ∀ k, HasLaw (base k) π (law k)
  sets : ℕ → Ω → Z.S
  sets_meas : ∀ k, Measurable (sets k)
  a : ℕ → ℝ
  ψ₁ : ℕ → Windows Ω
  ψ₂ : ℕ → Windows Ω
  lower : ∀ k, ∀ᵐ ω ∂law k, ∀ᶠ n in atTop, ∀ t ∈ Residual.shifts n, ∀ C ∈ D, ∀ x ∈ C,
    -a k ≤ H (base k ω) n t x + G (base k ω) n t x - ψ₁ k ω n t x ∧
    -a k ≤ H (base k ω) n t x - G (base k ω) n t x - ψ₂ k ω n t x
  M : ℕ → ℝ
  left : ∀ k, ConditionalResidual.Input (law k) D (Z.left ∘ sets k) (ψ₁ k) (M k)
  right : ∀ k, ConditionalResidual.Input (law k) D (Z.right ∘ sets k) (ψ₂ k) (M k)
  measurable_display : ∀ L, MeasurableSet (display D H G L)

namespace LocalSetLaw
instance (U : LocalSetLaw π D H G) : MeasurableSpace U.Ω := U.meas
instance (U : LocalSetLaw π D H G) (k : ℕ) : IsProbabilityMeasure (U.law k) := U.prob k

variable (F : LocalSetLaw π D H G)

/-- Supply path segments for a finite family, all of whose transformed
source configurations fit in the indicated open set. The sets themselves
only have to agree in distribution with the local sets. -/
def Transport (O : Set ℂ) : Prop :=
  ∀ (P : Measure PathR), BrownianLaw P → ∀ d : LongCrossingData, d.Valid →
    ∀ R : Set (ℂ → ℂ), R.Finite → (∀ φ ∈ R, Fits d.source O 1 φ) →
      ∃ S : Schedule P d F.Z R, ∀ k,
        (F.law k).map (F.sets k) = (S.law k).map (S.sets k)

theorem passage {O : Set ℂ} (T : F.Transport O)
    (hp : BrownianLaw P) (hd : d.Valid)
    (tile : CanTile d.rect d.source O 1 (witnessed D)) :
    Nonempty (FirstPassage (crossingProbability P d) π D H G) := by
  obtain ⟨R,hR,hf,ht⟩ := tile
  obtain ⟨S,hs⟩ := T P hp d hd R hR hf
  exact ⟨{
    cloud := S.excursions ht
    representation := hs
    Z := F.Z
    Ω := F.Ω
    meas := F.meas
    law := F.law
    prob := F.prob
    base := F.base
    projected := F.projected
    sets := F.sets
    sets_meas := F.sets_meas
    a := F.a
    ψ₁ := F.ψ₁
    ψ₂ := F.ψ₂
    lower := F.lower
    M := F.M
    left := F.left
    right := F.right
    measurable_display := F.measurable_display
  }⟩

end LocalSetLaw

namespace FieldModel

/-- The square and the rescaled annulus use different base laws. -/
structure LocalSets (A : FieldModel) where
  main : LocalSetLaw A.π central A.H A.G
  inner : LocalSetLaw A.π innerBand (-A.H) A.G
  outer : LocalSetLaw A.π outerBand (-A.H) A.G
  plus : LocalSetLaw A.μ localBand A.U A.V
  minus : LocalSetLaw A.μ localBand (-A.U) A.V

namespace LocalSets

variable {A : FieldModel} (B : LocalSets A)

structure Transport (B : LocalSets A) : Prop where
  main : B.main.Transport (ball 0 4)
  inner : B.inner.Transport (ball 0 4)
  outer : B.outer.Transport (ball 0 4)
  plus : B.plus.Transport (ball 0 4 \ closedBall 0 1)
  minus : B.minus.Transport (ball 0 4 \ closedBall 0 1)

theorem inputs (T : B.Transport) (hp : BrownianLaw P) (hd : d.Valid) :
    Nonempty (A.PatternInput (crossingProbability P d)) := by
  obtain ⟨m⟩ := B.main.passage T.main hp hd (hd.canTile_central zero_lt_one)
  obtain ⟨i⟩ := B.inner.passage T.inner hp hd (hd.canTile_innerBand zero_lt_one)
  obtain ⟨o⟩ := B.outer.passage T.outer hp hd (hd.canTile_outerBand zero_lt_one)
  obtain ⟨u⟩ := B.plus.passage T.plus hp hd (hd.canTile_localBand zero_lt_one)
  obtain ⟨v⟩ := B.minus.passage T.minus hp hd (hd.canTile_localBand zero_lt_one)
  exact ⟨⟨m,i,o,u,v⟩⟩

end LocalSets
end FieldModel
end Peres
end
