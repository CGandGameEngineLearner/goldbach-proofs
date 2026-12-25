import Conjectures.Cuts.Refute79862646144ed6bb44188e94.ConditionalResidual

/-!
# Two representations of the same law of pairs of closed sets

Only equality in distribution is needed to pass a geometric event from
the excursion cloud to the local-set representation. The proof never
conditions a Gaussian residual on the realized list of excursions.
-/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal NNReal
noncomputable section
namespace Peres

variable {E : Type*} [MeasurableSpace E] {π : Measure E}
  {H G : Windows E} {D : Pattern} {p : ℝ}

/-- An encoding of the two random closed sets, shared by both laws. -/
structure SetPair (D : Pattern) where
  S : Type
  [meas : MeasurableSpace S]
  left : S → Set ℂ
  right : S → Set ℂ
  event : MeasurableSet {z | witnessed D (left z ∩ right z)}

instance (Z : SetPair D) : MeasurableSpace Z.S := Z.meas

def SetPair.has (Z : SetPair D) := {z | witnessed D (Z.left z ∩ Z.right z)}

/-- One round of the construction consists of two Poisson counts and a
sequence of trials. Advances along a prescribed finite itinerary have
conditional lower bounds, written without conditioning on a null event. -/
structure Excursions (p : ℝ) (Z : SetPair D) where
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
  trial : ℕ → ℕ → Set Ω
  measurable : ∀ k i, MeasurableSet (trial k i)
  independent : ∀ k, iIndepSet (trial k) (law k)
  factor : ℝ
  positive : 0 < factor
  pieces : ℕ
  nonempty : 0 < pieces
  route : ℕ → ℕ → ℕ → Set Ω
  start : ∀ k i, route k i 0 = Set.univ
  step : ∀ k i j, j < pieces →
    factor * p * (law k).real (route k i j) ≤ (law k).real (route k i (j+1))
  finish : ∀ k i, route k i pieces ⊆ trial k i
  covered : ∀ k i ω, i < min (count₁ k ω) (count₂ k ω) → ω ∈ trial k i →
    sets k ω ∈ Z.has

namespace Excursions
instance {Z : SetPair D} (U : Excursions p Z) : MeasurableSpace U.Ω := U.meas
instance {Z : SetPair D} (U : Excursions p Z) (k : ℕ) : IsProbabilityMeasure (U.law k) := U.prob k
variable {Z : SetPair D} (A : Excursions p Z)

theorem lower (hp : 0 < p) (k i : ℕ) :
    (A.factor * p) ^ A.pieces ≤ (A.law k).real (A.trial k i) := by
  have step (j : ℕ) (hj : j ≤ A.pieces) :
      (A.factor * p) ^ j ≤ (A.law k).real (A.route k i j) := by
    induction j with
    | zero => simp [A.start, Measure.real_def]
    | succ j ih =>
      rw [pow_succ']
      exact (mul_le_mul_of_nonneg_left (ih (by omega)) (mul_pos A.positive hp).le).trans
        (A.step k i j hj)
  exact (step _ le_rfl).trans (measureReal_mono (A.finish k i))

theorem amplification (hp : 0 < p) :
    Tendsto (fun k => (A.law k).real (A.sets k ⁻¹' Z.hasᶜ)) atTop (𝓝 0) := by
  exact Trials.amplify A.law A.trial (fun k ω => min (A.count₁ k ω) (A.count₂ k ω))
    (fun k => A.sets k ⁻¹' Z.has) (pow_pos (mul_pos A.positive hp) A.pieces)
    (Trials.poisson_pair_shortage A.law A.count₁ A.count₂ A.diverge₁ A.diverge₂
      A.poisson₁ A.poisson₂) A.independent A.measurable (A.lower hp) A.covered

end Excursions

/-- Dirichlet tests specify the residual laws before any quantitative
estimate. The common law is asserted only for the pair of sets. -/
structure FirstPassage (p : ℝ) (π : Measure E) (D : Pattern) (H G : Windows E) where
  Z : SetPair D
  cloud : Excursions p Z
  Ω : Type
  [meas : MeasurableSpace Ω]
  law : ℕ → Measure Ω
  [prob : ∀ k, IsProbabilityMeasure (law k)]
  base : ℕ → Ω → E
  projected : ∀ k, HasLaw (base k) π (law k)
  sets : ℕ → Ω → Z.S
  sets_meas : ∀ k, Measurable (sets k)
  representation : ∀ k, (law k).map (sets k) = (cloud.law k).map (cloud.sets k)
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

namespace FirstPassage
instance (U : FirstPassage p π D H G) : MeasurableSpace U.Ω := U.meas
instance (U : FirstPassage p π D H G) (k : ℕ) : IsProbabilityMeasure (U.law k) := U.prob k
variable (A : FirstPassage p π D H G)

def allowance (k : ℕ) := |A.a k| + |A.M k|

theorem same_probability (k : ℕ) :
    (A.law k).real (A.sets k ⁻¹' A.Z.hasᶜ) =
      (A.cloud.law k).real (A.cloud.sets k ⁻¹' A.Z.hasᶜ) := by
  have hm : MeasurableSet A.Z.has := A.Z.event
  rw [Measure.real_def, Measure.real_def, ← Measure.map_apply (A.sets_meas k) hm.compl,
    A.representation k, Measure.map_apply (A.cloud.sets_meas k) hm.compl]

theorem transfer (k : ℕ) :
    (A.sets k ⁻¹' A.Z.has) ≤ᵐ[A.law k] A.base k ⁻¹' display D H G (A.allowance k) := by
  filter_upwards [A.lower k, ConditionalResidual.pair A.left A.right k] with ω hl hr
  rintro ⟨C, hC, hs⟩
  refine ⟨C, hC, ?_⟩
  filter_upwards [hl, hr] with n hn hnr
  intro t ht x hx
  obtain ⟨hu,hv⟩ := hn t ht C hC x hx
  obtain ⟨hm,hm'⟩ := hnr t ht C hC hs x hx
  rw [sub_le_iff_le_add, abs_le]
  unfold allowance
  constructor <;> linarith [(abs_le.mp hm).1, (abs_le.mp hm').1, le_abs_self (A.a k),
    le_abs_self (A.M k)]

theorem failure_bound (k : ℕ) :
    π.real (display D H G (A.allowance k))ᶜ ≤ (A.law k).real (A.sets k ⁻¹' A.Z.hasᶜ) := by
  have he := (A.projected k).measureReal_eq
    (p := fun e => e ∉ display D H G (A.allowance k))
    (A.measurable_display _).compl
  change π.real {e | e ∉ display D H G (A.allowance k)} ≤ _
  rw [← he, Measure.real_def, Measure.real_def]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [A.transfer k] with ω h
  exact fun hbad hc => hbad (h hc)

include A in
theorem frequent (hp : 0 < p) : FrequentPattern π D H G := by
  intro ε hε
  obtain ⟨k, hk⟩ := ((A.cloud.amplification hp).eventually_lt_const hε).exists
  exact ⟨A.allowance k, add_nonneg (abs_nonneg _) (abs_nonneg _),
    (A.failure_bound k).trans_lt ((A.same_probability k).trans_lt hk)⟩

end FirstPassage
end Peres
end
