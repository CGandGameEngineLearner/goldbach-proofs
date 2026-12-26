import Conjectures.TriangleLogSaving.Ra01.Dual1
import Conjectures.TriangleLogSaving.Ra01.Average
import Conjectures.TriangleLogSaving.Ra01.Paths

namespace RAOne
open Ra05Graph Ra05Bridge

def box1 : Box := ⟨10846101, 1096900, 13907972, 133, 318408653, 4908901, 18967⟩

set_option maxRecDepth 700 in
set_option maxHeartbeats 800000 in
lemma rowChecks1 : box1.rowsOK 35 = true := by decide +kernel
set_option maxRecDepth 700 in
set_option maxHeartbeats 800000 in
lemma quadChecks1 : box1.quadOK 171 = true := by decide +kernel
set_option maxRecDepth 700 in
set_option maxHeartbeats 800000 in
lemma winChecks1 : box1.wins 43 8 19 171 39744023 1000000000000 145008513 19244540640 2560541624160 := by
  decide +kernel

private lemma assume_bound (G : Fin 43 → Fin 43 → Bool) (y z : ℕ)
    (h : ∀ hp : 3 * 8 ≤ 43, (canonGoodPerms G 8 hp).card * y ≤ z) :
    count43 G * y ≤ z := by
  unfold count43
  apply h

set_option maxRecDepth 700 in
set_option maxHeartbeats 800000 in
lemma upper1 : count43 G1 * 1000000000000 ≤ 39744023 * (43:ℕ).factorial := by
  have hm := Box.numeric_moments 43 8 856 17422 145008513 19244540640 2560541624160
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply assume_bound
  intro hp
  exact box1.upper G1 (m:=35) (s:=19) (k:=8) (U:=171)
    (M:=856) (V:=17422) (B₀:=145008513) (B₁:=19244540640) (B₂:=2560541624160)
    (num:=39744023) (den:=1000000000000) cert1.1 cert1.2.1
    (by decide) (by decide) (by decide) hp
    graphData1 hm.1 hm.2.1 hm.2.2 rowChecks1 quadChecks1 winChecks1

end RAOne
