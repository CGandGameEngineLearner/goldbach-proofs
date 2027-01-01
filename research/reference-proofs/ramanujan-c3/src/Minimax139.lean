import JointClosure139
namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}
namespace AmbientModels

section
variable {L : Type} [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
    (E : L → ℝ) (H : Subgroup L)

def envelope (r : ℝ) : Set (L × ℝ) :=
  {z | z.2 ≤ r ∧ ∀ b : H, E (b.val * z.1) ≤ z.2}

theorem compact_envelope (hc : Continuous E) (hn : ∀ x, 0 ≤ E x)
    (hp : ∀ c, IsCompact {x | E x ≤ c}) (r : ℝ) : IsCompact (envelope E H r) := by
  apply ((hp r).prod (isCompact_Icc (a := (0 : ℝ)) (b := r))).of_isClosed_subset
  · unfold envelope
    rw [Set.ofPred_and]
    refine (isClosed_le continuous_snd continuous_const).inter (ModelSpace.closed_all ?_)
    intro b
    exact isClosed_le (hc.comp (continuous_const.mul continuous_fst)) continuous_snd
  intro z hz
  have h : E z.1 ≤ z.2 := by simpa using hz.2 1
  exact ⟨h.trans hz.1,(hn _).trans h,hz.1⟩

theorem minimax (hc : Continuous E) (hn : ∀ x, 0 ≤ E x)
    (hp : ∀ c, IsCompact {x | E x ≤ c}) (hk : IsCompact (H : Set L)) :
    ∃ (g : L) (r : ℝ), (∀ b ∈ H, E (b*g) ≤ r) ∧ ∀ x : L, ∃ b ∈ H, r ≤ E (b*x) := by
  obtain ⟨c,hu⟩ := hk.bddAbove_image hc.continuousOn
  have he : (1,c) ∈ envelope E H c :=
    ⟨le_rfl,fun b => by change E (b.val * 1) ≤ c;rw [mul_one];exact hu ⟨_,b.property,rfl⟩⟩
  obtain ⟨z,hz,hm⟩ := (compact_envelope E H hc hn hp c).exists_isMinOn
    ⟨_,he⟩ continuous_snd.continuousOn
  refine ⟨z.1,z.2,fun b hb => hz.2 ⟨b,hb⟩,fun x => ?_⟩
  obtain ⟨b,hb,hb'⟩ := hk.exists_isMaxOn ⟨1,H.one_mem⟩
    (hc.comp (continuous_id.mul (continuous_const (y := x)))).continuousOn
  refine ⟨b,hb,?_⟩
  rcases le_total (E (b*x)) c with h|h
  · have hx : (x,E (b*x)) ∈ envelope E H c := ⟨h,fun a => hb' a.property⟩
    exact hm hx
  exact hz.1.trans h

#print axioms minimax
end
