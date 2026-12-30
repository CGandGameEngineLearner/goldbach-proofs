import Shrink172
namespace ResearchSupport.Defs.Ramanujan.C3.JointSelection
open MeasureTheory Set Filter Topology
open scoped Pointwise InnerProductSpace ComplexConjugate Classical
noncomputable section
variable {A B : Type} [Group A] [Group B]

variable {X : Type} [MulAction A X]
def periodSum (u : A → X → ℂ) (f : X → ℂ) (x : X) : ℂ :=
  ∑' a, u a x * f (a • x)

theorem period_mul (u : A → X → ℂ) (hu : ∀ a x, conj (u a x) * u a x = 1)
    (S : Set X) (hs : ∀ x : X, ∀ a b : A, a • x ∈ S → b • x ∈ S → a = b)
    (f g : X → ℂ) (hf : Function.support f ⊆ S) (hg : Function.support g ⊆ S) (x : X) :
    conj (periodSum u f x) * periodSum u g x =
      ∑' a : A, conj (f (a • x)) * g (a • x) := by
  by_cases e : ∃ a : A, a • x ∈ S
  · obtain ⟨a,ha⟩ := e
    have z (l : X → ℂ) (hl : Function.support l ⊆ S) (b : A) (hb : b ≠ a) :
        l (b • x) = 0 := by
      by_contra h
      exact hb (hs x b a (hl h) ha)
    have ev (l : X → ℂ) (hl : Function.support l ⊆ S) :
        periodSum u l x = u a x * l (a • x) :=
      tsum_eq_single a (fun b hb => by rw [z l hl b hb,mul_zero])
    rw [ev f hf,ev g hg,tsum_eq_single a (fun b hb => by rw [z g hg b hb,mul_zero]),map_mul,
      mul_mul_mul_comm,hu,one_mul]
  · push Not at e
    have z (a : A) : g (a • x) = 0 := by
      by_contra h
      exact e a (hg h)
    simp [periodSum,z]
#print axioms period_mul
