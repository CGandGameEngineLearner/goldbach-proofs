import Mathlib
import Conjectures.CenterManuscripts.MazurEighteenRationalLocus
import Conjectures.CenterManuscripts.MazurEighteenModel
import Conjectures.CenterManuscripts.MazurTateTwentyFiveObstruction
import Conjectures.CenterManuscripts.MazurTateOddCollision
import Conjectures.CenterManuscripts.MazurRemainingOrders.Locus49
import Conjectures.CenterManuscripts.MazurRemainingOrders.TateThirtyFive
import Conjectures.CenterManuscripts.MazurRemainingOrders.FortyNine

/- Combine the level 18 and level 25 results with the level 35 and level 49
   reductions. The last two share their common library with level 18 here.
   Adaptations of the previously verified proofs use the same authors and
   license notices as in the source modules. -/
open Conjectures.CenterManuscripts


theorem Conjectures.CenterManuscripts.MazurRemainingOrders : (by
  classical
  exact ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∀ P : E.toAffine.Point, addOrderOf P ∉ ([18, 25, 35, 49] : List ℕ)) := by
  intro E _ P ho
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
  have normalized : ∃ b c : ℚ, let W : WeierstrassCurve ℚ := ⟨1-c,-b,-b,0,0⟩
      b ≠ 0 ∧ W.Δ ≠ 0 ∧ ∃ h : W.toAffine.Nonsingular 0 0,
        addOrderOf (WeierstrassCurve.Affine.Point.some 0 0 h : W.toAffine.Point) = addOrderOf P := by
    have avoid (n : ℕ) (hp : 0 < n) (hn : n < 18) : n • P ≠ 0 := by
      intro hz
      have := Nat.le_of_dvd hp (addOrderOf_dvd_of_nsmul_eq_zero hz)
      omega
    have hd : P+P ≠ 0 := by rw [← two_nsmul]; exact avoid 2 (by decide) (by decide)
    have ht : P+P+P ≠ 0 := by
      simpa only [add_nsmul,one_nsmul,two_nsmul] using avoid (2+1) (by decide) (by decide)
    obtain ⟨b,c,u,hu,hb,h,e,he,hd',_⟩ :=
      MazurTorsion.Kubert.exists_tateNormalCurve_scaled E P hd ht
    refine ⟨b,c,hb,?_,h,(congrArg addOrderOf he.symm).trans (e.addOrderOf_eq P)⟩
    change (MazurTorsion.Kubert.tateNormalCurve b c).Δ ≠ 0
    rw [←hd']
    exact mul_ne_zero (pow_ne_zero _ hu) E.isUnit_Δ.ne_zero
  rcases ho with h18|h25|h35|h49
  · obtain ⟨x,y,h,h0,h1⟩ := MazurEighteenModel E P h18
    exact (MazurEighteenRationalLocus x y h).elim h0 h1
  · obtain ⟨b,c,hb,hΔ,h,he⟩ := normalized
    exact MazurTateTwentyFiveObstruction b c hb hΔ
      (MazurTateOddCollision 10 b c hb hΔ ⟨h,he.trans h25⟩)
  · obtain ⟨b,c,hb,hΔ,h,he⟩ := normalized
    exact MazurRemainingOrders.TateThirtyFive b c hb hΔ
      (MazurTateOddCollision 15 b c hb hΔ ⟨h,he.trans h35⟩)
  · obtain ⟨x,y,h,hx⟩ := MazurRemainingOrders.FortyNine E P h49
    exact hx (MazurRemainingOrders.Locus49 x y h)
