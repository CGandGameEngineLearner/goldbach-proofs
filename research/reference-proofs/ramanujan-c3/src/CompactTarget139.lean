import Minimax139
namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}
namespace AmbientModels

section
variable {L : Type} [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
    (E : L → ℝ) (H : Subgroup L)

def StrictMidpoint (C : ℝ) : Prop :=
  ∀ u : L, C < E u → ∃ p : L, ∀ x : L, 2 * E (x*p) < E x + E (x*u)

theorem small_conjugate (hc : Continuous E) (hn : ∀ x, 0 ≤ E x)
    (hp : ∀ c, IsCompact {x | E x ≤ c}) (hk : IsCompact (H : Set L))
    (C : ℝ) (hs : StrictMidpoint E C) :
    ∃ g : L, ∀ b ∈ H, E (g * b * g⁻¹) ≤ C := by
  obtain ⟨g,r,hg,hr⟩ := minimax E H hc hn hp hk
  refine ⟨g⁻¹, fun b hb => ?_⟩
  rw [inv_inv]
  by_contra! h
  obtain ⟨p,hp'⟩ := hs _ h
  obtain ⟨a,ha,e⟩ := hr (g*p)
  have ht := hp' (a*g)
  rw [mul_assoc a g p,show a*g*(g⁻¹*b*g) = a*b*g by group] at ht
  linarith only [ht,e,hg _ ha,hg _ (H.mul_mem ha hb)]

def MetricInput : Prop :=
  Continuous E ∧ (∀ x, 0 ≤ E x) ∧ (∀ c, IsCompact {x | E x ≤ c}) ∧ ∃ C, StrictMidpoint E C

def CommonTarget (L : Type) [Group L] [TopologicalSpace L] : Prop :=
  ∃ K : Set L, IsCompact K ∧ ∀ S : Subgroup L, IsCompact (S : Set L) →
    ∃ g : L, ∀ b ∈ S, g * b * g⁻¹ ∈ K

theorem common_target (h : MetricInput E) : CommonTarget L := by
  obtain ⟨hc,hn,hp,C,hs⟩ := h
  exact ⟨_,hp C,fun S hk => small_conjugate E S hc hn hp hk C hs⟩

#print axioms common_target
end
