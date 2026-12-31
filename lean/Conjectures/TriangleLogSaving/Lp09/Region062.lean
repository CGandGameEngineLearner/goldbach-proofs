import Conjectures.TriangleLogSaving.Lp09.Scan

namespace LP09

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts9300 : List Cut := [
  (0x40000004000000,(leaf [43957140551,15979040585])),
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x4000000000000000000000000000000,(leaf [16809541487])),
  nil,
  nil,
  nil,
  nil,
  (0x20800000020082800008888800441,(branchAt 416 (branchAt 137 (leaf [10879972821,107651631972,26564648240,356412916839]) (leaf [13006644079,39087569019,19298006299,356887716961])) (branchAt 615 (leaf [46543471,34048228356,73920218145,172369243144]) (leaf [30493251148,17083196273,77348760240,89727354041])))),
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x100000000000000,(leaf [69289395349])),
  nil,
  nil,
  nil]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16000 in
private theorem band09300 : Verified 9300 9325 :=
  of_run (data := cuts9300) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts9325 : List Cut := [
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x2203004246290040008000000804,(branchAt 265 (branchAt 96 (leaf [7010385355,16762682101,33362235861,12767406243]) (leaf [125777879752,65306982127,42053673564,87824335462])) (branchAt 450 (leaf [34567253811,41682670765,30792540861,89793636298]) (branchAt 829 (leaf [16400556344,41399925487]) (leaf [22667080945,121486794645,108837649180]))))),
  nil,
  nil,
  nil,
  nil]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16000 in
private theorem band09325 : Verified 9325 9350 :=
  of_run (data := cuts9325) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts9350 : List Cut := [
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x2,(leaf [33765418460])),
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16000 in
private theorem band09350 : Verified 9350 9375 :=
  of_run (data := cuts9350) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts9375 : List Cut := [
  (0x1081000008c44400,(branchAt 268 (branchAt 48 (leaf [167008911787,9992680480]) (leaf [35765763953,47339217747,26954220200])) (branchAt 518 (leaf [114267531037,12251503360,10996361445]) (leaf [203313545142,258345071764,25733908252])))),
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x20000000000000000000000800400000,(leaf [58895958,11987019052,12597175411])),
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x24040080040000400100000000090020,(branchAt 451 (branchAt 368 (leaf [34661911772,73061114954]) (leaf [246888143076,25828323504,125997746724])) (branchAt 852 (leaf [9033023006,59550373]) (leaf [17127133549,49150898102,8681264636])))),
  nil,
  nil,
  (0x400000000,(leaf [253305419678]))]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16000 in
private theorem band09375 : Verified 9375 9400 :=
  of_run (data := cuts9375) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts9400 : List Cut := [
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x940020000000408800008cc0a00080,(branchAt 444 (branchAt 161 (leaf [68997434629,75392680569,8605320538]) (leaf [32878213784,9520584302,12741983824,75241223333])) (branchAt 832 (leaf [19930486793,14107628270,25029421105,49564149]) (leaf [113908425142,40487203076,9596103012,27209379810])))),
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x10000000000800000000010000,(leaf [19839014328,76053424673,23185752875])),
  nil,
  nil,
  nil,
  nil,
  (0x100000038000800180000100,(branchAt 446 (leaf [7897968166,10807761473,11958810413,9993095636]) (leaf [20933297789,7711890101,50148044887,64247398434]))),
  nil,
  nil,
  nil,
  nil]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16000 in
private theorem band09400 : Verified 9400 9425 :=
  of_run (data := cuts9400) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts9425 : List Cut := [
  nil,
  (0x10000000400010000001008000020,(branchAt 590 (leaf [137133448264,10335948281,7822254961]) (leaf [12852035932,278049677193,28187438813]))),
  nil,
  nil,
  (0x1000400010000000,(leaf [26224385093,305323423992,21386317802])),
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16000 in
private theorem band09425 : Verified 9425 9450 :=
  of_run (data := cuts9425) (by decide +kernel) (by decide +kernel)

theorem Region062 : Verified 9300 9450 :=
  (join (join band09300 (join band09325 band09350)) (join band09375 (join band09400 band09425)))

end LP09
