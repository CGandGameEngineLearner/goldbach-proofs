import Mathlib
import Conjectures.CenterManuscripts.MazurElevenModel
import Conjectures.CenterManuscripts.MazurElevenRationalLocus
import Conjectures.CenterManuscripts.MazurThirteenModel
import Conjectures.CenterManuscripts.PlaneCubicCompactQuery.MzB07
import Conjectures.CenterManuscripts.PlaneMazurBound

open Conjectures.CenterManuscripts

theorem Conjectures.CenterManuscripts.MazurPrimeOrders : (by
  classical
  exact ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∀ P : E.toAffine.Point, (addOrderOf P).Prime → addOrderOf P ≤ 7) := by
  intro E hE P hp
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
  by_contra! hl
  have gap {p : ℕ} (pr : p.Prime) (h : 7 < p) (hb : p ≤ 16) : p = 11 ∨ p = 13 := by
    interval_cases p <;> first | decide | contradiction
  rcases gap hp hl bound with he|he
  · obtain ⟨x,y,heq,h₀,h₁⟩ := MazurElevenModel E P he
    exact (MazurElevenRationalLocus x y heq).elim h₀ h₁
  · obtain ⟨x,y,heq,h₀,h₁⟩ := MazurThirteenModel E P he
    exact (PlaneCubicCompactQuery.mzThirteenRationalLocus x y heq).elim h₀ h₁
