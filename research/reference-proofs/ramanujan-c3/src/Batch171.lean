import Extend171
namespace ResearchSupport.Defs.Ramanujan.C3.JointSelection
open Module
open scoped InnerProductSpace ComplexConjugate Classical
noncomputable section
variable {I J E H : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def batchVector (s : Finset I) (T : I → End ℂ E) (b : E) : Option ↥s → E
  | none => b
  | some i => T i.val b

def BatchGram (s : Finset I) (T : I → End ℂ E) (b : E)
    (U : I → End ℂ H) (y : H) : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∀ i j,
    ⟪batchVector s U y i,batchVector s U y j⟫_ℂ =
    (a : ℂ)^2 * ⟪batchVector s T b i,batchVector s T b j⟫_ℂ

theorem lift_of_gram {s : Finset I} {T : I → End ℂ E} {b : E}
    {U : I → End ℂ H} {y : H} (h : BatchGram s T b U y) :
    Nonempty (BatchLift s T b U y) := by
  obtain ⟨a,ha,e⟩ := h
  obtain ⟨f,hf,hn⟩ := gram_extend _ _ a ha e
  refine ⟨⟨f,hf none,fun i hi => hf (some ⟨i,hi⟩),a,ha,fun x hx => hn x ?_⟩⟩
  refine Submodule.span_mono ?_ hx
  rintro z (rfl|⟨i,hi,rfl⟩)
  · exact ⟨none,rfl⟩
  · exact ⟨some ⟨i,hi⟩,rfl⟩
#print axioms lift_of_gram
