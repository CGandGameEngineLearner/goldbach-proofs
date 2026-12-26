import Conjectures.Oeis.A153330Goal3.Middle.Engine

-- SPDX-License-Identifier: Apache-2.0
namespace A153330Goal3Proof

namespace Strata.Mid

set_option maxRecDepth 65536 in
set_option maxHeartbeats 52000000 in
private def zgroup1_0 : Done 5 ⟨16,1307,14,95498⟩ := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 52000000 in
private def zgroup1_1 : Done 5 ⟨16,34075,13,828994⟩ := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 52000000 in
private def zgroup1_2 : Done 5 ⟨16,17691,12,143471⟩ := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 52000000 in
private def zgroup1_3 : Done 5 ⟨16,50459,13,1227575⟩ := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 52000000 in
private def zgroup1_4 : Done 5 ⟨16,9499,12,77041⟩ := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 52000000 in
private def zgroup1_5 : Done 5 ⟨16,42267,13,1028285⟩ := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 52000000 in
private def zgroup1_6 : Done 6 ⟨15,25883,11,139934⟩ := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 52000000 in
private def zgroup1_7 : Done 6 ⟨15,5403,10,9739⟩ := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 52000000 in
private def zgroup1_8 : Done 6 ⟨15,21787,11,117791⟩ := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 52000000 in
private def zgroup1_9 : Done 6 ⟨15,13595,11,73504⟩ := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 52000000 in
private def zgroup1_10 : Done 5 ⟨16,29979,13,729350⟩ := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 52000000 in
private def zgroup1_11 : Done 5 ⟨16,62747,12,508837⟩ := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 52000000 in
private def zgroup1_12 : Done 6 ⟨15,3355,11,18146⟩ := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 52000000 in
private def zgroup1_13 : Done 6 ⟨15,19739,10,35573⟩ := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 52000000 in
private def zgroup1_14 : Done 5 ⟨16,11547,12,93649⟩ := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 52000000 in
private def zgroup1_15 : Done 5 ⟨16,44315,13,1078109⟩ := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 52000000 in
private def zgroup1_16 : Done 6 ⟨15,27931,11,151006⟩ := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 52000000 in
private def zgroup1_17 : Done 7 ⟨14,7451,9,8953⟩ := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 52000000 in
private def zgroup1_18 : Done 7 ⟨14,15643,10,56384⟩ := ⟨by decide +kernel⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
def done1 : Done 11 ⟨10,283,8,1822⟩ :=
  (fork 10 ⟨10,283,8,1822⟩
  (show Done 10 ⟨11,283,8,911⟩ from ⟨by decide +kernel⟩)
  (fork 9 ⟨11,1307,9,12575⟩
   (fork 8 ⟨12,1307,10,18863⟩
    (fork 7 ⟨13,1307,11,28295⟩
     (fork 6 ⟨14,1307,12,42443⟩
      (fork 5 ⟨15,1307,13,63665⟩
       zgroup1_0
       zgroup1_1)
      (fork 5 ⟨15,17691,12,286942⟩
       zgroup1_2
       zgroup1_3))
     (fork 6 ⟨14,9499,11,102721⟩
      (fork 5 ⟨15,9499,12,154082⟩
       zgroup1_4
       zgroup1_5)
      zgroup1_6))
    (fork 7 ⟨13,5403,10,38956⟩
     (fork 6 ⟨14,5403,10,19478⟩
      zgroup1_7
      zgroup1_8)
     (fork 6 ⟨14,13595,11,147008⟩
      zgroup1_9
      (fork 5 ⟨15,29979,12,486233⟩
       zgroup1_10
       zgroup1_11))))
   (fork 8 ⟨12,3355,9,16129⟩
    (fork 7 ⟨13,3355,10,24194⟩
     (fork 6 ⟨14,3355,10,12097⟩
      zgroup1_12
      zgroup1_13)
     (fork 6 ⟨14,11547,11,124865⟩
      (fork 5 ⟨15,11547,12,187298⟩
       zgroup1_14
       zgroup1_15)
      zgroup1_16))
    (fork 7 ⟨13,7451,9,17906⟩
     zgroup1_17
     zgroup1_18))))
end Strata.Mid

end A153330Goal3Proof
