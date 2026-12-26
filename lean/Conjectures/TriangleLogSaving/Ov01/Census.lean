import Conjectures.TriangleLogSaving.Ov01.First
import Conjectures.TriangleLogSaving.Ov01.North
import Conjectures.TriangleLogSaving.Ov01.East
import Conjectures.TriangleLogSaving.Ov01.South
import Conjectures.TriangleLogSaving.Ov01.West

namespace OV01

set_option maxRecDepth 8192 in
set_option maxHeartbeats 24000000 in
private theorem checked : audit (List.range 181) 187 495 :=
  (join (join (join (join (join check0 check1) (join check2 check3)) (join (join check4 check6) (join check7 check8))) (join (join (join check9 check10) (join check11 check12)) (join (join check13 check15) (join check17 check18)))) (join (join (join (join check19 check20) (join check21 check22)) (join (join check24 check26) (join check39 check53))) (join (join (join check68 check83) (join check100 check113)) (join (join check121 check129) (join check141 (join check154 check172))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 24000000 in
theorem count2 : doublets.length = 187 := checked.1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 24000000 in
theorem count3 : triplets.length = 495 ∧
    ∀ t ∈ triplets, certified t.1 t.2.1 t.2.2 := checked.2

end OV01
