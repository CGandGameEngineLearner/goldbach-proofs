import Conjectures.TriangleLogSaving.Ra01.Dual0
import Conjectures.TriangleLogSaving.Ra01.Average
import Conjectures.TriangleLogSaving.Ra01.Paths

namespace RAOne
open Ra05Graph Ra05Bridge

def box0 : Box := ⟨9930986, 1102000, 12790290, 246, 6529967339, 53397098, 109175⟩

set_option maxRecDepth 700 in
set_option maxHeartbeats 800000 in
lemma rowChecks0 : box0.rowsOK 32 = true := by decide +kernel
set_option maxRecDepth 700 in
set_option maxHeartbeats 800000 in
lemma quadChecks0 : box0.quadOK 309 = true := by decide +kernel
set_option maxRecDepth 700 in
set_option maxHeartbeats 800000 in
lemma winChecks0 : box0.wins 48 16 0 309 6834 1000000000000 2254848913647 554724816429696 136621329515670208 := by
  decide +kernel

private lemma assume_bound (G : Fin 48 → Fin 48 → Bool) (y z : ℕ)
    (h : ∀ hp : 3 * 16 ≤ 48, (canonGoodPerms G 16 hp).card * y ≤ z) :
    count48 G * y ≤ z := by
  unfold count48
  apply h

set_option maxRecDepth 700 in
set_option maxHeartbeats 800000 in
lemma upper0 : count48 G0 * 1000000000000 ≤ 6834 * (48:ℕ).factorial := by
  have hm := Box.numeric_moments 48 16 1084 24898 2254848913647 554724816429696 136621329515670208
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply assume_bound
  intro hp
  exact box0.upper G0 (m:=32) (s:=0) (k:=16) (U:=309)
    (M:=1084) (V:=24898) (B₀:=2254848913647) (B₁:=554724816429696) (B₂:=136621329515670208)
    (num:=6834) (den:=1000000000000) cert0.1 cert0.2.1
    (by decide) (by decide) (by decide) hp
    graphData0 hm.1 hm.2.1 hm.2.2 rowChecks0 quadChecks0 winChecks0

end RAOne
