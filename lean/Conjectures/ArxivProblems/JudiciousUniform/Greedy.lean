import Conjectures.ArxivProblems.JudiciousUniform.Change

/-!
Choose a vertex for which the sum of costs over all edges does not increase.
-/

noncomputable section
namespace UniformPartition
open Finset
open scoped Classical

variable {V : Type} [DecidableEq V] [Fintype V] {G : Finset V → Prop} {B U L : Finset V} {E : Finset (Finset V)}

lemma pick_next (up : Up G) (h : Ready G U L) (p : ∀ B ∈ E, NoBlocks G B)
    (hn : U.Nonempty) :
    ∃ x ∈ U, (∑ B ∈ E, after G B U L x) ≤ ∑ B ∈ E, cost G B U L := by
  have bound := sum_le_sum (s:=E) fun B hb => cost_sum up h (p B hb)
  rw [sum_comm,←mul_sum] at bound
  by_contra! bad
  have strict := sum_lt_sum_of_nonempty hn bad
  rw [sum_const,nsmul_eq_mul] at strict
  exact strict.not_ge bound

theorem run (up : Up G) (h : Ready G U L) (p : ∀ B ∈ E, NoBlocks G B) :
    ∃ T : Finset V, Ready G ∅ T ∧
      (∑ B ∈ E, cost G B ∅ T) ≤ ∑ B ∈ E, cost G B U L := by
  induction U using Finset.strongInductionOn generalizing L with
  | _ U ih =>
    rcases eq_empty_or_nonempty U with rfl|hn
    · exact ⟨L,h,le_rfl⟩
    obtain ⟨x,hx,e⟩ := pick_next up h p hn
    obtain ⟨T,hT,c⟩ := ih (U.erase x) (erase_ssubset hx) (h.step up x)
    exact ⟨T,hT,c.trans e⟩

def covered (E : Finset (Finset V)) (T : Finset V) :=
  E.filter fun B => ¬ Disjoint B T

lemma count (up : Up G) (h : Ready G ∅ L) (E : Finset (Finset V)) :
    (∑ B ∈ E, cost G B ∅ L) + (covered E L).card = (E.card:ℝ) := by
  have e : ((covered E L).card:ℝ) =
      ∑ B ∈ E, if Disjoint B L then (0:ℝ) else 1 := by
    unfold covered
    rw [card_filter]
    push_cast
    simp
  rw [e,←sum_add_distrib]
  refine (sum_congr (g:=fun _ => (1:ℝ)) rfl ?_).trans (by simp)
  intro B _
  rw [close up h]
  split <;> simp

theorem cover (up : Up G) (emp : ¬ G ∅) (p : ∀ B ∈ E, NoBlocks G B)
    {r : ℕ} (hr : 1 ≤ r) (sz : ∀ B ∈ E, B.card = r) :
    ∃ T, ¬ G T ∧ (r:ℝ)/(2*r-1)*E.card ≤ (covered E T).card := by
  have h : Ready G univ ∅ := ⟨emp, by simp, by simp⟩
  obtain ⟨T,g,c⟩ := run up h p
  have init (B) (hb : B ∈ E) :
      cost G B univ ∅ ≤ 1 - (r:ℝ)/(2*r-1) := by
    have e : 1 ≤ (B.card:ℝ) := by rw [sz B hb]; exact_mod_cast hr
    simpa only [sz B hb] using value_open e (p B hb)
  have a := c.trans (sum_le_sum init)
  rw [sum_const,nsmul_eq_mul] at a
  refine ⟨T,g.low,?_⟩
  linarith only [a,count up g E]

end UniformPartition

