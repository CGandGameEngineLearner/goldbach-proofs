import Conjectures.Cuts.Refute79862646144ed6bb44188e94.Trials
import Conjectures.Cuts.Refute79862646144ed6bb44188e94.Residual

/-!
# Passing from an excursion coupling to a common sign pattern

This file neither assumes the existence of a pattern of positive probability
nor constructs a first passage set. The analytic input is an explicit
coupling, including residual bounds on all eligible continua, not a
conditional independence assertion about a field-selected point.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology ENNReal

namespace Peres
abbrev Pattern := Set (Set ℂ)
abbrev Windows (E : Type*) := E → ℕ → ℤ → ℂ → ℝ

def witnessed (D : Pattern) (F : Set ℂ) := ∃ C ∈ D, C ⊆ F

def display {E : Type*} (D : Pattern) (H G : Windows E) (L : ℝ) : Set E :=
  {e | ∃ C ∈ D, ∀ᶠ n in atTop, ∀ t ∈ Residual.shifts n, ∀ x ∈ C,
    |G e n t x| - L ≤ H e n t x}

variable {E : Type*} [MeasurableSpace E] {π : Measure E} {D : Pattern}
    {H G : Windows E} {p : ℝ}

omit [MeasurableSpace E] in
theorem display_mono {l L : ℝ} (h : l ≤ L) :
    display D H G l ⊆ display D H G L := by
  rintro e ⟨C, hC, he⟩
  refine ⟨C, hC, ?_⟩
  filter_upwards [he] with n hn
  exact fun t ht x hx => (sub_le_sub_left h _).trans (hn t ht x hx)

def FrequentPattern (π : Measure E) (D : Pattern) (H G : Windows E) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ L : ℝ, 0 ≤ L ∧ π.real (display D H G L)ᶜ < ε

/-- Joint representation of two clouds, first passage sets and fields.
The level and residuals are in units multiplied by √2. The auxiliary
space is allowed to vary with the prescribed pattern. -/
structure PassageCoupling (p : ℝ) (π : Measure E) (D : Pattern) (H G : Windows E) where
  Ω : Type
  [meas : MeasurableSpace Ω]
  law : ℕ → Measure Ω
  [prob : ∀ k, IsProbabilityMeasure (law k)]
  base : ℕ → Ω → E
  projected : ∀ k, HasLaw (base k) π (law k)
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
  comparison : ∀ k i, factor * p ^ pieces ≤ (law k).real (trial k i)
  F₁ : ℕ → Ω → Set ℂ
  F₂ : ℕ → Ω → Set ℂ
  covered : ∀ k i ω, i < min (count₁ k ω) (count₂ k ω) → ω ∈ trial k i →
    witnessed D (F₁ k ω ∩ F₂ k ω)
  a : ℕ → ℝ
  ψ₁ : ℕ → Windows Ω
  ψ₂ : ℕ → Windows Ω
  lower : ∀ k, ∀ᵐ ω ∂law k, ∀ᶠ n in atTop, ∀ t ∈ Residual.shifts n, ∀ C ∈ D, ∀ x ∈ C,
    -a k ≤ H (base k ω) n t x + G (base k ω) n t x - ψ₁ k ω n t x ∧
    -a k ≤ H (base k ω) n t x - G (base k ω) n t x - ψ₂ k ω n t x
  M : ℕ → ℝ
  residual : ∀ k, ∀ᵐ ω ∂law k, ∀ᶠ n in atTop, ∀ t ∈ Residual.shifts n,
    ∀ C ∈ D, C ⊆ F₁ k ω ∩ F₂ k ω → ∀ x ∈ C,
      |ψ₁ k ω n t x| ≤ M k ∧ |ψ₂ k ω n t x| ≤ M k
  measurable_display : ∀ L, MeasurableSet (display D H G L)

namespace PassageCoupling
instance (U : PassageCoupling p π D H G) : MeasurableSpace U.Ω := U.meas
instance (U : PassageCoupling p π D H G) (k : ℕ) : IsProbabilityMeasure (U.law k) := U.prob k
variable (A : PassageCoupling p π D H G)

def common (k : ℕ) := {ω | witnessed D (A.F₁ k ω ∩ A.F₂ k ω)}
def allowance (k : ℕ) := |A.a k| + |A.M k|

theorem shortage (N : ℕ) :
    Tendsto (fun k => (A.law k).real {ω | min (A.count₁ k ω) (A.count₂ k ω) < N})
      atTop (𝓝 0) :=
  Trials.poisson_pair_shortage A.law A.count₁ A.count₂ A.diverge₁ A.diverge₂
    A.poisson₁ A.poisson₂ N

theorem amplification (hp : 0 < p) :
    Tendsto (fun k => (A.law k).real (A.common k)ᶜ) atTop (𝓝 0) :=
  Trials.amplify A.law A.trial (fun k ω => min (A.count₁ k ω) (A.count₂ k ω))
    A.common (mul_pos A.positive (pow_pos hp A.pieces)) A.shortage
    A.independent A.measurable A.comparison A.covered

theorem transfer (k : ℕ) :
    A.common k ≤ᵐ[A.law k] A.base k ⁻¹' display D H G (A.allowance k) := by
  filter_upwards [A.lower k, A.residual k] with ω hl hr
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
    π.real (display D H G (A.allowance k))ᶜ ≤ (A.law k).real (A.common k)ᶜ := by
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
  obtain ⟨k, hk⟩ := ((A.amplification hp).eventually_lt_const hε).exists
  exact ⟨A.allowance k, add_nonneg (abs_nonneg _) (abs_nonneg _),
    (A.failure_bound k).trans_lt hk⟩

end PassageCoupling
end Peres
end
