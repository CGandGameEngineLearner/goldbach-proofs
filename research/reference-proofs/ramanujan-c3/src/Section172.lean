import Unfold172
namespace ResearchSupport.Defs.Ramanujan.C3.JointSelection
open MeasureTheory Set Filter Topology
open scoped Pointwise InnerProductSpace ComplexConjugate Classical
noncomputable section
variable {A B : Type} [Group A] [Group B]

open Module
variable {I J E H L : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup L] [InnerProductSpace ℂ L]
  [MeasurableSpace A]

def PeriodBatch (Γ : Subgroup A) (μ : Measure A) (D S : Set A) (u : Γ → A → ℂ)
    (ev : H → A → ℂ) (s : Finset I) (T : I → End ℂ E) (b : E)
    (R : I → End ℂ H) (y : H) : Prop :=
  ∃ (f : Option ↥s → A → ℂ) (a : ℝ), 0 < a ∧
    (∀ i, Function.support (f i) ⊆ S) ∧
    (∀ i, ev (batchVector s R y i) =ᵐ[μ.restrict D] periodSum u (f i)) ∧
    ∀ i j, Integrable (fun x => conj (f i x) * f j x) μ ∧
      (∫ x, conj (f i x) * f j x ∂μ) = (a : ℂ)^2 *
        ⟪batchVector s T b i,batchVector s T b j⟫_ℂ

theorem gram_of_period {Γ : Subgroup A} [Countable Γ] {μ : Measure A}
    [MeasurableConstSMul Γ A] [SMulInvariantMeasure Γ A μ] {D S : Set A}
    (hd : IsFundamentalDomain Γ D μ)
    (hs : ∀ x : A, ∀ a b : Γ, a • x ∈ S → b • x ∈ S → a = b)
    {u : Γ → A → ℂ} (hu : ∀ a x, conj (u a x) * u a x = 1)
    {ev : H → A → ℂ} (he : ∀ x y, ⟪x,y⟫_ℂ = ∫ g in D, conj (ev x g) * ev y g ∂μ)
    {s : Finset I} {T : I → End ℂ E} {b : E} {R : I → End ℂ H} {y : H}
    (h : PeriodBatch Γ μ D S u ev s T b R y) : BatchGram s T b R y := by
  obtain ⟨f,a,ha,hf,hv,hi⟩ := h
  refine ⟨a,ha,fun i j => ?_⟩
  rw [he,← (hi i j).2,← period_inner hd u hu S hs _ _ (hf i) (hf j) (hi i j).1]
  apply integral_congr_ae
  filter_upwards [hv i,hv j] with x hx hy
  simp only [hx,hy]
#print axioms gram_of_period
