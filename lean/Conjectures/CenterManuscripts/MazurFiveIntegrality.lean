import Mathlib
import Conjectures.CenterManuscripts.PlaneMazurBound

open Conjectures.CenterManuscripts

theorem Conjectures.CenterManuscripts.MazurFiveIntegrality : (by
  classical
  exact ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∀ P : E.toAffine.Point, (addOrderOf P).Prime → 17 ≤ addOrderOf P → ¬ 5 ∣ E.j.den) := by
  intro E hE P hp hl _
  let T := {Q : E.toAffine.Point | ∃ n : ℕ, 0 < n ∧ n • Q = 0}
  obtain ⟨hf,hcard⟩ := PlaneMazurBound E
  have sub : (AddSubgroup.zmultiples P : Set E.toAffine.Point) ⊆ T := by
    rintro Q hQ
    obtain ⟨k,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hQ
    exact ⟨addOrderOf P,hp.pos,by rw [smul_comm,addOrderOf_nsmul_eq_zero,smul_zero]⟩
  have bound := (Set.ncard_le_ncard sub hf).trans hcard
  have eq : (AddSubgroup.zmultiples P : Set E.toAffine.Point).ncard = addOrderOf P :=
    Nat.card_zmultiples P
  rw [eq] at bound
  exact (show ¬ 17 ≤ 16 by decide) (hl.trans bound)
