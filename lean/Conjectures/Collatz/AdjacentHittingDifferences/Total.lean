import Conjectures.Collatz.AdjacentHittingDifferences.Valid
import Conjectures.Collatz.AdjacentHittingDifferences.Bounds
import Conjectures.Collatz.AdjacentHittingDifferences.EntryLeft
import Conjectures.Collatz.AdjacentHittingDifferences.EntryRight
import Conjectures.Collatz.AdjacentHittingDifferences.Lanes
import Conjectures.Collatz.AdjacentHittingDifferences.Units

-- PriceTotal
section
namespace FirstStops.High
open FirstStops.High.Plan FirstStops.High.Vector
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem piece_ok {a : Plan} {k r b : ℕ} (hk : k≤16)
    (h : a.test sky k r=true ∧ a.tally sky (rowBook amounts) (rowBook costs) k r = b) :
    Budget k r b := by
  rw [← h.2]
  exact plan_ok realLedger (by decide) cacheGood hk h.1

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path2r1 : Budget 2 1 0 := piece_ok (a:=d_path2r1) (by decide) ok_path2r1
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path7r7 : Budget 7 7 0 := piece_ok (a:=d_path7r7) (by decide) ok_path7r7
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path8r199 : Budget 8 199 564451164274140 := piece_ok (a:=d_path8r199) (by decide) ok_path8r199
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path9r583 : Budget 9 583 503091471210237 := piece_ok (a:=d_path9r583) (by decide) ok_path9r583
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path9r1351 : Budget 9 1351 1476887658245667 := piece_ok (a:=d_path9r1351) (by decide) ok_path9r1351
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path8r583 : Budget 8 583 1979979129455904 := box_pair (by decide) fee_path9r583 fee_path9r1351
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path7r199 : Budget 7 199 2544430293730044 := box_pair (by decide) fee_path8r199 fee_path8r583
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path6r7 : Budget 6 7 2544430293730044 := box_pair (by decide) fee_path7r7 fee_path7r199
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path9r103 : Budget 9 103 1545133168946988 := piece_ok (a:=d_path9r103) (by decide) ok_path9r103
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path9r871 : Budget 9 871 3160223878573062 := piece_ok (a:=d_path9r871) (by decide) ok_path9r871
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path8r103 : Budget 8 103 4705357047520050 := box_pair (by decide) fee_path9r103 fee_path9r871
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path9r487 : Budget 9 487 331279756740135 := piece_ok (a:=d_path9r487) (by decide) ok_path9r487
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path9r1255 : Budget 9 1255 1620950960585961 := piece_ok (a:=d_path9r1255) (by decide) ok_path9r1255
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path8r487 : Budget 8 487 1952230717326096 := box_pair (by decide) fee_path9r487 fee_path9r1255
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path7r103 : Budget 7 103 6657587764846146 := box_pair (by decide) fee_path8r103 fee_path8r487
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path8r295 : Budget 8 295 0 := piece_ok (a:=d_path8r295) (by decide) ok_path8r295
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path9r679 : Budget 9 679 1553895712365093 := piece_ok (a:=d_path9r679) (by decide) ok_path9r679
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path9r1447 : Budget 9 1447 535198783134078 := piece_ok (a:=d_path9r1447) (by decide) ok_path9r1447
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path8r679 : Budget 8 679 2089094495499171 := box_pair (by decide) fee_path9r679 fee_path9r1447
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path7r295 : Budget 7 295 2089094495499171 := box_pair (by decide) fee_path8r295 fee_path8r679
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path6r103 : Budget 6 103 8746682260345317 := box_pair (by decide) fee_path7r103 fee_path7r295
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path5r7 : Budget 5 7 11291112554075361 := box_pair (by decide) fee_path6r7 fee_path6r103
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path5r55 : Budget 5 55 0 := piece_ok (a:=d_path5r55) (by decide) ok_path5r55
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path4r7 : Budget 4 7 11291112554075361 := box_pair (by decide) fee_path5r7 fee_path5r55
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path9r31 : Budget 9 31 1546008643694862 := piece_ok (a:=d_path9r31) (by decide) ok_path9r31
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path9r799 : Budget 9 799 425901333565017 := piece_ok (a:=d_path9r799) (by decide) ok_path9r799
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path8r31 : Budget 8 31 1971909977259879 := box_pair (by decide) fee_path9r31 fee_path9r799
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path9r415 : Budget 9 415 1498700709652023 := piece_ok (a:=d_path9r415) (by decide) ok_path9r415
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path9r1183 : Budget 9 1183 3114790908090639 := piece_ok (a:=d_path9r1183) (by decide) ok_path9r1183
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path8r415 : Budget 8 415 4613491617742662 := box_pair (by decide) fee_path9r415 fee_path9r1183
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path7r31 : Budget 7 31 6585401595002541 := box_pair (by decide) fee_path8r31 fee_path8r415
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path7r223 : Budget 7 223 0 := piece_ok (a:=d_path7r223) (by decide) ok_path7r223
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path6r31 : Budget 6 31 6585401595002541 := box_pair (by decide) fee_path7r31 fee_path7r223
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path8r127 : Budget 8 127 3041168593949535 := piece_ok (a:=d_path8r127) (by decide) ok_path8r127
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path9r511 : Budget 9 511 3789497542240039 := piece_ok (a:=d_path9r511) (by decide) ok_path9r511
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path9r1279 : Budget 9 1279 2002139217468000 := piece_ok (a:=d_path9r1279) (by decide) ok_path9r1279
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path8r511 : Budget 8 511 5791636759708039 := box_pair (by decide) fee_path9r511 fee_path9r1279
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path7r127 : Budget 7 127 8832805353657574 := box_pair (by decide) fee_path8r127 fee_path8r511
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path8r319 : Budget 8 319 0 := piece_ok (a:=d_path8r319) (by decide) ok_path8r319
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path9r703 : Budget 9 703 1453602543022782 := piece_ok (a:=d_path9r703) (by decide) ok_path9r703
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path9r1471 : Budget 9 1471 3083823827199336 := piece_ok (a:=d_path9r1471) (by decide) ok_path9r1471
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path8r703 : Budget 8 703 4537426370222118 := box_pair (by decide) fee_path9r703 fee_path9r1471
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path7r319 : Budget 7 319 4537426370222118 := box_pair (by decide) fee_path8r319 fee_path8r703
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path6r127 : Budget 6 127 13370231723879692 := box_pair (by decide) fee_path7r127 fee_path7r319
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path5r31 : Budget 5 31 19955633318882233 := box_pair (by decide) fee_path6r31 fee_path6r127
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path6r79 : Budget 6 79 0 := piece_ok (a:=d_path6r79) (by decide) ok_path6r79
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path8r175 : Budget 8 175 432849776457078 := piece_ok (a:=d_path8r175) (by decide) ok_path8r175
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path9r559 : Budget 9 559 1508294841012090 := piece_ok (a:=d_path9r559) (by decide) ok_path9r559
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path9r1327 : Budget 9 1327 508648680788562 := piece_ok (a:=d_path9r1327) (by decide) ok_path9r1327
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path8r559 : Budget 8 559 2016943521800652 := box_pair (by decide) fee_path9r559 fee_path9r1327
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path7r175 : Budget 7 175 2449793298257730 := box_pair (by decide) fee_path8r175 fee_path8r559
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path9r367 : Budget 9 367 272269211113026 := piece_ok (a:=d_path9r367) (by decide) ok_path9r367
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path9r1135 : Budget 9 1135 1577567343143979 := piece_ok (a:=d_path9r1135) (by decide) ok_path9r1135
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path8r367 : Budget 8 367 1849836554257005 := box_pair (by decide) fee_path9r367 fee_path9r1135
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path9r751 : Budget 9 751 3159930020179995 := piece_ok (a:=d_path9r751) (by decide) ok_path9r751
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path9r1519 : Budget 9 1519 1527927145484022 := piece_ok (a:=d_path9r1519) (by decide) ok_path9r1519
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path8r751 : Budget 8 751 4687857165664017 := box_pair (by decide) fee_path9r751 fee_path9r1519
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path7r367 : Budget 7 367 6537693719921022 := box_pair (by decide) fee_path8r367 fee_path8r751
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path6r175 : Budget 6 175 8987487018178752 := box_pair (by decide) fee_path7r175 fee_path7r367
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path5r79 : Budget 5 79 8987487018178752 := box_pair (by decide) fee_path6r79 fee_path6r175
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path4r31 : Budget 4 31 28943120337060985 := box_pair (by decide) fee_path5r31 fee_path5r79
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path3r7 : Budget 3 7 40234232891136346 := box_pair (by decide) fee_path4r7 fee_path4r31
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path4r19 : Budget 4 19 0 := piece_ok (a:=d_path4r19) (by decide) ok_path4r19
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path7r43 : Budget 7 43 65299257212706 := piece_ok (a:=d_path7r43) (by decide) ok_path7r43
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path8r235 : Budget 8 235 970773769005930 := piece_ok (a:=d_path8r235) (by decide) ok_path8r235
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path8r619 : Budget 8 619 361175890543272 := piece_ok (a:=d_path8r619) (by decide) ok_path8r619
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path7r235 : Budget 7 235 1331949659549202 := box_pair (by decide) fee_path8r235 fee_path8r619
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path6r43 : Budget 6 43 1397248916761908 := box_pair (by decide) fee_path7r43 fee_path7r235
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path6r139 : Budget 6 139 0 := piece_ok (a:=d_path6r139) (by decide) ok_path6r139
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path5r43 : Budget 5 43 1397248916761908 := box_pair (by decide) fee_path6r43 fee_path6r139
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path9r91 : Budget 9 91 1305166883560299 := piece_ok (a:=d_path9r91) (by decide) ok_path9r91
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path9r859 : Budget 9 859 477322349861286 := piece_ok (a:=d_path9r859) (by decide) ok_path9r859
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path8r91 : Budget 8 91 1782489233421585 := box_pair (by decide) fee_path9r91 fee_path9r859
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path8r475 : Budget 8 475 0 := piece_ok (a:=d_path8r475) (by decide) ok_path8r475
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path7r91 : Budget 7 91 1782489233421585 := box_pair (by decide) fee_path8r91 fee_path8r475
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path9r283 : Budget 9 283 1791316044992262 := piece_ok (a:=d_path9r283) (by decide) ok_path9r283
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path9r1051 : Budget 9 1051 930965861560896 := piece_ok (a:=d_path9r1051) (by decide) ok_path9r1051
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path8r283 : Budget 8 283 2722281906553158 := box_pair (by decide) fee_path9r283 fee_path9r1051
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path8r667 : Budget 8 667 1345906546530543 := piece_ok (a:=d_path8r667) (by decide) ok_path8r667
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path7r283 : Budget 7 283 4068188453083701 := box_pair (by decide) fee_path8r283 fee_path8r667
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path6r91 : Budget 6 91 5850677686505286 := box_pair (by decide) fee_path7r91 fee_path7r283
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path7r187 : Budget 7 187 0 := piece_ok (a:=d_path7r187) (by decide) ok_path7r187
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path8r379 : Budget 8 379 508456886960214 := piece_ok (a:=d_path8r379) (by decide) ok_path8r379
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path9r763 : Budget 9 763 1325916657180000 := piece_ok (a:=d_path9r763) (by decide) ok_path9r763
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path9r1531 : Budget 9 1531 416804125105791 := piece_ok (a:=d_path9r1531) (by decide) ok_path9r1531
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path8r763 : Budget 8 763 1742720782285791 := box_pair (by decide) fee_path9r763 fee_path9r1531
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path7r379 : Budget 7 379 2251177669246005 := box_pair (by decide) fee_path8r379 fee_path8r763
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path6r187 : Budget 6 187 2251177669246005 := box_pair (by decide) fee_path7r187 fee_path7r379
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path5r91 : Budget 5 91 8101855355751291 := box_pair (by decide) fee_path6r91 fee_path6r187
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path4r43 : Budget 4 43 9499104272513199 := box_pair (by decide) fee_path5r43 fee_path5r91
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path3r19 : Budget 3 19 9499104272513199 := box_pair (by decide) fee_path4r19 fee_path4r43
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path2r7 : Budget 2 7 49733337163649545 := box_pair (by decide) fee_path3r7 fee_path3r19
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path1r1 : Budget 1 1 49733337163649545 := box_pair (by decide) fee_path2r1 fee_path2r7
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path1r4 : Budget 1 4 0 := piece_ok (a:=d_path1r4) (by decide) ok_path1r4
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path0r1 : Budget 0 1 49733337163649545 := box_pair (by decide) fee_path1r1 fee_path1r4
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path1r2 : Budget 1 2 0 := piece_ok (a:=d_path1r2) (by decide) ok_path1r2
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path2r5 : Budget 2 5 0 := piece_ok (a:=d_path2r5) (by decide) ok_path2r5
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path6r11 : Budget 6 11 0 := piece_ok (a:=d_path6r11) (by decide) ok_path6r11
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path8r107 : Budget 8 107 361175890543272 := piece_ok (a:=d_path8r107) (by decide) ok_path8r107
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path8r491 : Budget 8 491 970773769005930 := piece_ok (a:=d_path8r491) (by decide) ok_path8r491
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path7r107 : Budget 7 107 1331949659549202 := box_pair (by decide) fee_path8r107 fee_path8r491
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path7r299 : Budget 7 299 65299257212706 := piece_ok (a:=d_path7r299) (by decide) ok_path7r299
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path6r107 : Budget 6 107 1397248916761908 := box_pair (by decide) fee_path7r107 fee_path7r299
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path5r11 : Budget 5 11 1397248916761908 := box_pair (by decide) fee_path6r11 fee_path6r107
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path7r59 : Budget 7 59 0 := piece_ok (a:=d_path7r59) (by decide) ok_path7r59
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path9r251 : Budget 9 251 1325916657180000 := piece_ok (a:=d_path9r251) (by decide) ok_path9r251
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path9r1019 : Budget 9 1019 416804125105791 := piece_ok (a:=d_path9r1019) (by decide) ok_path9r1019
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path8r251 : Budget 8 251 1742720782285791 := box_pair (by decide) fee_path9r251 fee_path9r1019
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path8r635 : Budget 8 635 508456886960214 := piece_ok (a:=d_path8r635) (by decide) ok_path8r635
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path7r251 : Budget 7 251 2251177669246005 := box_pair (by decide) fee_path8r251 fee_path8r635
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path6r59 : Budget 6 59 2251177669246005 := box_pair (by decide) fee_path7r59 fee_path7r251
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path8r155 : Budget 8 155 1345906546530543 := piece_ok (a:=d_path8r155) (by decide) ok_path8r155
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path9r539 : Budget 9 539 930965861560896 := piece_ok (a:=d_path9r539) (by decide) ok_path9r539
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path9r1307 : Budget 9 1307 1791316044992262 := piece_ok (a:=d_path9r1307) (by decide) ok_path9r1307
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path8r539 : Budget 8 539 2722281906553158 := box_pair (by decide) fee_path9r539 fee_path9r1307
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path7r155 : Budget 7 155 4068188453083701 := box_pair (by decide) fee_path8r155 fee_path8r539
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path9r347 : Budget 9 347 477322349861286 := piece_ok (a:=d_path9r347) (by decide) ok_path9r347
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path9r1115 : Budget 9 1115 1305166883560299 := piece_ok (a:=d_path9r1115) (by decide) ok_path9r1115
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path8r347 : Budget 8 347 1782489233421585 := box_pair (by decide) fee_path9r347 fee_path9r1115
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path8r731 : Budget 8 731 0 := piece_ok (a:=d_path8r731) (by decide) ok_path8r731
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path7r347 : Budget 7 347 1782489233421585 := box_pair (by decide) fee_path8r347 fee_path8r731
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path6r155 : Budget 6 155 5850677686505286 := box_pair (by decide) fee_path7r155 fee_path7r347
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path5r59 : Budget 5 59 8101855355751291 := box_pair (by decide) fee_path6r59 fee_path6r155
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path4r11 : Budget 4 11 9499104272513199 := box_pair (by decide) fee_path5r11 fee_path5r59
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path4r35 : Budget 4 35 0 := piece_ok (a:=d_path4r35) (by decide) ok_path4r35
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path3r11 : Budget 3 11 9499104272513199 := box_pair (by decide) fee_path4r11 fee_path4r35
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path5r23 : Budget 5 23 0 := piece_ok (a:=d_path5r23) (by decide) ok_path5r23
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path9r71 : Budget 9 71 503091471210237 := piece_ok (a:=d_path9r71) (by decide) ok_path9r71
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path9r839 : Budget 9 839 1476887658245667 := piece_ok (a:=d_path9r839) (by decide) ok_path9r839
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path8r71 : Budget 8 71 1979979129455904 := box_pair (by decide) fee_path9r71 fee_path9r839
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path8r455 : Budget 8 455 564451164274140 := piece_ok (a:=d_path8r455) (by decide) ok_path8r455
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path7r71 : Budget 7 71 2544430293730044 := box_pair (by decide) fee_path8r71 fee_path8r455
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path7r263 : Budget 7 263 0 := piece_ok (a:=d_path7r263) (by decide) ok_path7r263
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path6r71 : Budget 6 71 2544430293730044 := box_pair (by decide) fee_path7r71 fee_path7r263
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path9r167 : Budget 9 167 1553895712365093 := piece_ok (a:=d_path9r167) (by decide) ok_path9r167
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path9r935 : Budget 9 935 535198783134078 := piece_ok (a:=d_path9r935) (by decide) ok_path9r935
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path8r167 : Budget 8 167 2089094495499171 := box_pair (by decide) fee_path9r167 fee_path9r935
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path8r551 : Budget 8 551 0 := piece_ok (a:=d_path8r551) (by decide) ok_path8r551
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path7r167 : Budget 7 167 2089094495499171 := box_pair (by decide) fee_path8r167 fee_path8r551
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path9r359 : Budget 9 359 3160223878573062 := piece_ok (a:=d_path9r359) (by decide) ok_path9r359
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path9r1127 : Budget 9 1127 1545133168946988 := piece_ok (a:=d_path9r1127) (by decide) ok_path9r1127
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path8r359 : Budget 8 359 4705357047520050 := box_pair (by decide) fee_path9r359 fee_path9r1127
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path9r743 : Budget 9 743 1620950960585961 := piece_ok (a:=d_path9r743) (by decide) ok_path9r743
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path9r1511 : Budget 9 1511 331279756740135 := piece_ok (a:=d_path9r1511) (by decide) ok_path9r1511
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path8r743 : Budget 8 743 1952230717326096 := box_pair (by decide) fee_path9r743 fee_path9r1511
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path7r359 : Budget 7 359 6657587764846146 := box_pair (by decide) fee_path8r359 fee_path8r743
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path6r167 : Budget 6 167 8746682260345317 := box_pair (by decide) fee_path7r167 fee_path7r359
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path5r71 : Budget 5 71 11291112554075361 := box_pair (by decide) fee_path6r71 fee_path6r167
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path4r23 : Budget 4 23 11291112554075361 := box_pair (by decide) fee_path5r23 fee_path5r71
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path9r47 : Budget 9 47 1508294841012090 := piece_ok (a:=d_path9r47) (by decide) ok_path9r47
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path9r815 : Budget 9 815 508648680788562 := piece_ok (a:=d_path9r815) (by decide) ok_path9r815
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path8r47 : Budget 8 47 2016943521800652 := box_pair (by decide) fee_path9r47 fee_path9r815
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path8r431 : Budget 8 431 432849776457078 := piece_ok (a:=d_path8r431) (by decide) ok_path8r431
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path7r47 : Budget 7 47 2449793298257730 := box_pair (by decide) fee_path8r47 fee_path8r431
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path9r239 : Budget 9 239 3159930020179995 := piece_ok (a:=d_path9r239) (by decide) ok_path9r239
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path9r1007 : Budget 9 1007 1527927145484022 := piece_ok (a:=d_path9r1007) (by decide) ok_path9r1007
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path8r239 : Budget 8 239 4687857165664017 := box_pair (by decide) fee_path9r239 fee_path9r1007
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path9r623 : Budget 9 623 1577567343143979 := piece_ok (a:=d_path9r623) (by decide) ok_path9r623
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path9r1391 : Budget 9 1391 272269211113026 := piece_ok (a:=d_path9r1391) (by decide) ok_path9r1391
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path8r623 : Budget 8 623 1849836554257005 := box_pair (by decide) fee_path9r623 fee_path9r1391
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path7r239 : Budget 7 239 6537693719921022 := box_pair (by decide) fee_path8r239 fee_path8r623
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path6r47 : Budget 6 47 8987487018178752 := box_pair (by decide) fee_path7r47 fee_path7r239
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path6r143 : Budget 6 143 0 := piece_ok (a:=d_path6r143) (by decide) ok_path6r143
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path5r47 : Budget 5 47 8987487018178752 := box_pair (by decide) fee_path6r47 fee_path6r143
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path7r95 : Budget 7 95 0 := piece_ok (a:=d_path7r95) (by decide) ok_path7r95
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path9r287 : Budget 9 287 425901333565017 := piece_ok (a:=d_path9r287) (by decide) ok_path9r287
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path9r1055 : Budget 9 1055 1546008643694862 := piece_ok (a:=d_path9r1055) (by decide) ok_path9r1055
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path8r287 : Budget 8 287 1971909977259879 := box_pair (by decide) fee_path9r287 fee_path9r1055
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path9r671 : Budget 9 671 3114790908090639 := piece_ok (a:=d_path9r671) (by decide) ok_path9r671
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path9r1439 : Budget 9 1439 1498700709652023 := piece_ok (a:=d_path9r1439) (by decide) ok_path9r1439
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path8r671 : Budget 8 671 4613491617742662 := box_pair (by decide) fee_path9r671 fee_path9r1439
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path7r287 : Budget 7 287 6585401595002541 := box_pair (by decide) fee_path8r287 fee_path8r671
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path6r95 : Budget 6 95 6585401595002541 := box_pair (by decide) fee_path7r95 fee_path7r287
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path9r191 : Budget 9 191 1453602543022782 := piece_ok (a:=d_path9r191) (by decide) ok_path9r191
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path9r959 : Budget 9 959 3083823827199336 := piece_ok (a:=d_path9r959) (by decide) ok_path9r959
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path8r191 : Budget 8 191 4537426370222118 := box_pair (by decide) fee_path9r191 fee_path9r959
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path8r575 : Budget 8 575 0 := piece_ok (a:=d_path8r575) (by decide) ok_path8r575
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path7r191 : Budget 7 191 4537426370222118 := box_pair (by decide) fee_path8r191 fee_path8r575
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path8r383 : Budget 8 383 3041168593949535 := piece_ok (a:=d_path8r383) (by decide) ok_path8r383
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path9r767 : Budget 9 767 2002139217468000 := piece_ok (a:=d_path9r767) (by decide) ok_path9r767
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path9r1535 : Budget 9 1535 3789497542240039 := piece_ok (a:=d_path9r1535) (by decide) ok_path9r1535
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path8r767 : Budget 8 767 5791636759708039 := box_pair (by decide) fee_path9r767 fee_path9r1535
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path7r383 : Budget 7 383 8832805353657574 := box_pair (by decide) fee_path8r383 fee_path8r767
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path6r191 : Budget 6 191 13370231723879692 := box_pair (by decide) fee_path7r191 fee_path7r383
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path5r95 : Budget 5 95 19955633318882233 := box_pair (by decide) fee_path6r95 fee_path6r191
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path4r47 : Budget 4 47 28943120337060985 := box_pair (by decide) fee_path5r47 fee_path5r95
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path3r23 : Budget 3 23 40234232891136346 := box_pair (by decide) fee_path4r23 fee_path4r47
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path2r11 : Budget 2 11 49733337163649545 := box_pair (by decide) fee_path3r11 fee_path3r23
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path1r5 : Budget 1 5 49733337163649545 := box_pair (by decide) fee_path2r5 fee_path2r11
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem fee_path0r2 : Budget 0 2 49733337163649545 := box_pair (by decide) fee_path1r2 fee_path1r5
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem exactBound :
    smallTotal (fun i => unitAbove 1024 i ∧ 12884901888≤i) cash
      (99466674327299090/1663958329797047418) := by
  have h := total_cash fee_path0r1 fee_path0r2
  norm_num [norm] at h ⊢
  exact h
end FirstStops.High
end

-- HighLow
section
namespace FirstStops.High

theorem low {x h : ℕ} (u : unitAbove 1024 x) (e : x<12884901888)
    (p : finish x h) : ratioQ 6 x h ≤ (12558:ℚ)/10000 := by
  have b := u.1
  have hb : 6<3*x := by omega
  by_cases a : x≤65536
  · exact shifted_to_q (a:=12558) (b:=10000) hb (by decide) (by decide)
      (edge_factor (c:=6) b (floor_plain a p)) (by decide)
  have v : 65536≤x := by omega
  by_cases hs : x<2^20
  · exact shifted_to_q (a:=12558) (b:=10000) hb (by decide) (by decide)
      (edge_factor (c:=6) v (mid_bound (by omega) hs p)) (by decide)
  by_cases ht : x<2^24
  · exact shifted_to_q (a:=12558) (b:=10000) hb (by decide) (by decide)
      (edge_factor (c:=6) v (measured24 (by omega) ht p)) (by decide)
  have q := shifted_plain (Gate.unit_shift Gate.UnitSecond.tested (by omega) e u.2 p)
  exact shifted_to_q (a:=12558) (b:=10000) hb (by decide) (by decide)
    (edge_factor (c:=6) (by omega : 3145728≤x) q) (by decide)

end FirstStops.High
end

-- HighProof
section
namespace FirstStops.High

theorem proved (n a b : ℕ) (hn : 0<n) (p : hits n a) (q : hits (n+1) b) :
    law n a b := by
  exact accurate_law (a:=1024) (B:=12884901888) (c:=6) (L:=12558/10000)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (fun _ _ => low) (fun _ hx he => cash_exit ⟨he,hx.2⟩) exactBound n a b hn p q

end FirstStops.High
end
