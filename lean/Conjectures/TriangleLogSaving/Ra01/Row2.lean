import Conjectures.TriangleLogSaving.Ra01.Dual2
import Conjectures.TriangleLogSaving.Ra01.Average
import Conjectures.TriangleLogSaving.Ra01.Paths

namespace RAOne
open Ra05Graph Ra05Bridge

def box2 : Box := ⟨10846101, 1096900, 13907972, 135, 381619825, 5791324, 22017⟩

set_option maxRecDepth 700 in
set_option maxHeartbeats 800000 in
lemma rowChecks2 : box2.rowsOK 35 = true := by decide +kernel
set_option maxRecDepth 700 in
set_option maxHeartbeats 800000 in
lemma quadChecks2 : box2.quadOK 176 = true := by decide +kernel
set_option maxRecDepth 700 in
set_option maxHeartbeats 800000 in
lemma winChecks2 : box2.wins 43 8 19 176 55216901 1000000000000 145008513 19514323920 2633662763160 := by
  decide +kernel

private lemma assume_bound (G : Fin 43 → Fin 43 → Bool) (y z : ℕ)
    (h : ∀ hp : 3 * 8 ≤ 43, (canonGoodPerms G 8 hp).card * y ≤ z) :
    count43 G * y ≤ z := by
  unfold count43
  apply h

set_option maxRecDepth 700 in
set_option maxHeartbeats 800000 in
lemma upper2 : count43 G2 * 1000000000000 ≤ 55216901 * (43:ℕ).factorial := by
  have hm := Box.numeric_moments 43 8 868 18010 145008513 19514323920 2633662763160
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply assume_bound
  intro hp
  exact box2.upper G2 (m:=35) (s:=19) (k:=8) (U:=176)
    (M:=868) (V:=18010) (B₀:=145008513) (B₁:=19514323920) (B₂:=2633662763160)
    (num:=55216901) (den:=1000000000000) cert2.1 cert2.2.1
    (by decide) (by decide) (by decide) hp
    graphData2 hm.1 hm.2.1 hm.2.2 rowChecks2 quadChecks2 winChecks2

end RAOne
