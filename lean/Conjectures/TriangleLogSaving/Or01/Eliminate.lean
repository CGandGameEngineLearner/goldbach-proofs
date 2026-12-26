import Conjectures.TriangleLogSaving.Or01.Lower
import Conjectures.TriangleLogSaving.Or01.Residual
import Conjectures.TriangleLogSaving.Or01.Singles

namespace OR01
open Finset

/- For these trials only the repeated-center branch of hit is needed. -/
private def centered (a : ℕ) (t : Trial) : Bool :=
  let (x,y,z,u) := t
  (x == z) && (a.testBit x != a.testBit y) && (a.testBit x != a.testBit u)

private lemma centered_hit {C : Finset ℕ} {t : Trial}
    (h : centered (mark C) t = true) : hit C t := by
  have sep : ∀ a b : Bool, (a != b) = true → (a = true ↔ ¬ b = true) := by decide
  obtain ⟨x,y,z,u⟩ := t
  simp only [centered,Bool.and_eq_true,beq_iff_eq] at h
  simp only [hit,ite_eq_left h.1.1,← mem_mark]
  exact ⟨sep _ _ h.1.2,sep _ _ h.2⟩

set_option maxRecDepth 8192 in
private theorem paired : ∀ i ∈ range 11, ∃ u ∈ P, centered (mark (cand i)) u = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 60000000 in
private theorem covered : ∀ t ∈ singles,
    (∃ i ∈ range 11, centered (mark (cand i)) t = true) ∨ t ∈ residual := by
  decide +kernel

theorem eliminated {t : Trial} (h : t ∈ singles) (ht : t ∉ residual) :
    ∃ C ∈ E, hit C t ∧ ∃ u ∈ P, hit C u := by
  obtain ⟨i,hi,he⟩ := (covered t h).resolve_right ht
  obtain ⟨u,hu,hh⟩ := paired i hi
  exact ⟨cand i,admissible (mem_range.mp hi),centered_hit he,u,hu,centered_hit hh⟩

end OR01
