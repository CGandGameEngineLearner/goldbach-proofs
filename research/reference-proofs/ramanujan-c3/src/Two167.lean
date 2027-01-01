import Normal167
namespace ResearchSupport.Defs.Ramanujan.C3.JointSelection
open Module Filter Topology
noncomputable section
variable {r : ℕ} {I J : Type}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open MeasureTheory Set
open scoped ENNReal InnerProductSpace Classical

namespace Resolution
variable [FiniteDimensional ℂ E]

theorem two_families (T : I → End ℂ E) (R : J → End ℂ E)
    (ht : ∀ i j, Commute (T i) (T j)) (hs : ∀ i j, Commute (star (T i)) (T j))
    (hr : ∀ i j, Commute (R i) (R j)) (hc : ∀ i j, Commute (T i) (R j))
    (ha : ∀ j, ∃ k, star (R j) = R k) (v : E) :
    ∃ (n : ℕ) (x : Fin n → E) (u : Fin n → I → ℂ) (w : Fin n → J → ℂ),
      (∑ a, x a) = v ∧ Orthogonal Finset.univ x ∧
      (∀ a i, T i (x a) = u a i • x a) ∧ ∀ a j, R j (x a) = w a j • x a := by
  let D : I ⊕ J → End ℂ E := Sum.elim T R
  have h : ∀ i j, Commute (D i) (D j) := by
    rintro (i|i) (j|j)
    · exact ht i j
    · exact hc i j
    · exact (hc j i).symm
    · exact hr i j
  have hstar : ∀ i j, Commute (star (D i)) (D j) := by
    rintro (i|i) j
    · rcases j with j|j
      · exact hs i j
      · obtain ⟨k,hk⟩ := ha j
        have e := (hc i k).star_star
        rw [← hk,star_star] at e
        exact e
    · obtain ⟨k,hk⟩ := ha i
      change Commute (star (R i)) (D j)
      rw [hk]
      exact h (.inr k) j
  obtain ⟨n,x,χ,hv,ho,he⟩ := resolve D h hstar v
  exact ⟨n,x,fun a i => χ a (.inl i),fun a j => χ a (.inr j),hv,ho,
    fun a i => he a (.inl i),fun a j => he a (.inr j)⟩
#print axioms two_families
