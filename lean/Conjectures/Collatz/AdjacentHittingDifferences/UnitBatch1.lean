import Conjectures.Collatz.AdjacentHittingDifferences.Lanes

-- UnitSecondGroup3
section
namespace FirstStops.Gate.UnitSecond
open Book
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_5863 : group 15 5863 := equip (split (back 0 5284) (split (slow 72) (slow 72))) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_55015 : group 16 55015 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_153319 : group 16 153319 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_55015 : group 15 55015 := pair fSecond_16_55015 fSecond_16_153319
theorem fSecond_14_5863 : group 14 5863 := pair fSecond_15_5863 fSecond_15_55015
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_30439 : group 16 30439 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_128743 : group 17 128743 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_325351 : group 17 325351 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_128743 : group 16 128743 := pair fSecond_17_128743 fSecond_17_325351
theorem fSecond_15_30439 : group 15 30439 := pair fSecond_16_30439 fSecond_16_128743
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_79591 : group 16 79591 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_177895 : group 16 177895 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_79591 : group 15 79591 := pair fSecond_16_79591 fSecond_16_177895
theorem fSecond_14_30439 : group 14 30439 := pair fSecond_15_30439 fSecond_15_79591
theorem fSecond_13_5863 : group 13 5863 := pair fSecond_14_5863 fSecond_14_30439
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_18151 : group 16 18151 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_116455 : group 16 116455 := equip (split (back 1 104929) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_18151 : group 15 18151 := pair fSecond_16_18151 fSecond_16_116455
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_67303 : group 15 67303 := equip (split (split (slow 72) (slow 72)) (back 0 149216)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_14_18151 : group 14 18151 := pair fSecond_15_18151 fSecond_15_67303
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_14_42727 : group 14 42727 := equip (split (back 0 25666) (split (back 0 82786) (split (slow 72) (slow 72)))) (by decide) (by decide) (by decide +kernel)
theorem fSecond_13_18151 : group 13 18151 := pair fSecond_14_18151 fSecond_14_42727
theorem fSecond_12_5863 : group 12 5863 := pair fSecond_13_5863 fSecond_13_18151
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_12007 : group 15 12007 := equip (split (back 0 10820) (split (slow 72) (slow 72))) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_61159 : group 16 61159 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_159463 : group 16 159463 := equip (split (slow 72) (back 1 320827)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_61159 : group 15 61159 := pair fSecond_16_61159 fSecond_16_159463
theorem fSecond_14_12007 : group 14 12007 := pair fSecond_15_12007 fSecond_15_61159
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_14_36583 : group 14 36583 := equip (split (split (split (slow 72) (slow 72)) (back 0 121537)) (back 0 51500)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_13_12007 : group 13 12007 := pair fSecond_14_12007 fSecond_14_36583
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_13_24295 : group 13 24295 := equip (back 0 19459) (by decide) (by decide) (by decide +kernel)
theorem fSecond_12_12007 : group 12 12007 := pair fSecond_13_12007 fSecond_13_24295
theorem fSecond_11_5863 : group 11 5863 := pair fSecond_12_5863 fSecond_12_12007
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_8_295 : group 8 295 := equip (back 0 281) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_13_679 : group 13 679 := equip (back 0 545) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_14_12967 : group 14 12967 := equip (split (back 0 7790) (split (back 0 55972) (split (slow 72) (slow 72)))) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_37543 : group 15 37543 := equip (split (split (slow 72) (slow 72)) (back 0 122402)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_86695 : group 16 86695 := equip (split (back 1 78115) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_184999 : group 16 184999 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_86695 : group 15 86695 := pair fSecond_16_86695 fSecond_16_184999
theorem fSecond_14_37543 : group 14 37543 := pair fSecond_15_37543 fSecond_15_86695
theorem fSecond_13_12967 : group 13 12967 := pair fSecond_14_12967 fSecond_14_37543
theorem fSecond_12_679 : group 12 679 := pair fSecond_13_679 fSecond_13_12967
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_6823 : group 16 6823 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_105127 : group 16 105127 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_6823 : group 15 6823 := pair fSecond_16_6823 fSecond_16_105127
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_55975 : group 17 55975 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_252583 : group 17 252583 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_55975 : group 16 55975 := pair fSecond_17_55975 fSecond_17_252583
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_154279 : group 16 154279 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_55975 : group 15 55975 := pair fSecond_16_55975 fSecond_16_154279
theorem fSecond_14_6823 : group 14 6823 := pair fSecond_15_6823 fSecond_15_55975
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_31399 : group 15 31399 := equip (split (split (slow 72) (slow 72)) (back 0 116866)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_80551 : group 16 80551 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_178855 : group 16 178855 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_80551 : group 15 80551 := pair fSecond_16_80551 fSecond_16_178855
theorem fSecond_14_31399 : group 14 31399 := pair fSecond_15_31399 fSecond_15_80551
theorem fSecond_13_6823 : group 13 6823 := pair fSecond_14_6823 fSecond_14_31399
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_14_19111 : group 14 19111 := equip (back 1 15307) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_43687 : group 16 43687 := equip (split (slow 72) (back 1 216511)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_141991 : group 16 141991 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_43687 : group 15 43687 := pair fSecond_16_43687 fSecond_16_141991
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_92839 : group 15 92839 := equip (split (back 0 83651) (split (slow 72) (slow 72))) (by decide) (by decide) (by decide +kernel)
theorem fSecond_14_43687 : group 14 43687 := pair fSecond_15_43687 fSecond_15_92839
theorem fSecond_13_19111 : group 13 19111 := pair fSecond_14_19111 fSecond_14_43687
theorem fSecond_12_6823 : group 12 6823 := pair fSecond_13_6823 fSecond_13_19111
theorem fSecond_11_679 : group 11 679 := pair fSecond_12_679 fSecond_12_6823
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_11_3751 : group 11 3751 := equip (back 1 2671) (by decide) (by decide) (by decide +kernel)
theorem fSecond_10_679 : group 10 679 := pair fSecond_11_679 fSecond_11_3751
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_2215 : group 16 2215 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_100519 : group 16 100519 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_2215 : group 15 2215 := pair fSecond_16_2215 fSecond_16_100519
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_51367 : group 17 51367 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_247975 : group 17 247975 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_51367 : group 16 51367 := pair fSecond_17_51367 fSecond_17_247975
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_149671 : group 16 149671 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_51367 : group 15 51367 := pair fSecond_16_51367 fSecond_16_149671
theorem fSecond_14_2215 : group 14 2215 := pair fSecond_15_2215 fSecond_15_51367
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_26791 : group 15 26791 := equip (split (split (slow 72) (slow 72)) (back 0 112714)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_75943 : group 16 75943 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_174247 : group 16 174247 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_75943 : group 15 75943 := pair fSecond_16_75943 fSecond_16_174247
theorem fSecond_14_26791 : group 14 26791 := pair fSecond_15_26791 fSecond_15_75943
theorem fSecond_13_2215 : group 13 2215 := pair fSecond_14_2215 fSecond_14_26791
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_14_14503 : group 14 14503 := equip (split (split (back 0 13069) (split (slow 72) (slow 72))) (back 0 38237)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_39079 : group 16 39079 := equip (split (slow 72) (back 1 212359)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_137383 : group 16 137383 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_39079 : group 15 39079 := pair fSecond_16_39079 fSecond_16_137383
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_88231 : group 15 88231 := equip (split (back 0 79499) (split (slow 72) (slow 72))) (by decide) (by decide) (by decide +kernel)
theorem fSecond_14_39079 : group 14 39079 := pair fSecond_15_39079 fSecond_15_88231
theorem fSecond_13_14503 : group 13 14503 := pair fSecond_14_14503 fSecond_14_39079
theorem fSecond_12_2215 : group 12 2215 := pair fSecond_13_2215 fSecond_13_14503
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_8359 : group 17 8359 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_204967 : group 17 204967 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_8359 : group 16 8359 := pair fSecond_17_8359 fSecond_17_204967
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_106663 : group 17 106663 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_303271 : group 17 303271 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_106663 : group 16 106663 := pair fSecond_17_106663 fSecond_17_303271
theorem fSecond_15_8359 : group 15 8359 := pair fSecond_16_8359 fSecond_16_106663
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_57511 : group 17 57511 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_254119 : group 17 254119 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_57511 : group 16 57511 := pair fSecond_17_57511 fSecond_17_254119
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_155815 : group 16 155815 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_57511 : group 15 57511 := pair fSecond_16_57511 fSecond_16_155815
theorem fSecond_14_8359 : group 14 8359 := pair fSecond_15_8359 fSecond_15_57511
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_32935 : group 16 32935 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_131239 : group 16 131239 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_32935 : group 15 32935 := pair fSecond_16_32935 fSecond_16_131239
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_82087 : group 16 82087 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_180391 : group 17 180391 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_376999 : group 17 376999 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_180391 : group 16 180391 := pair fSecond_17_180391 fSecond_17_376999
theorem fSecond_15_82087 : group 15 82087 := pair fSecond_16_82087 fSecond_16_180391
theorem fSecond_14_32935 : group 14 32935 := pair fSecond_15_32935 fSecond_15_82087
theorem fSecond_13_8359 : group 13 8359 := pair fSecond_14_8359 fSecond_14_32935
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_20647 : group 16 20647 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_118951 : group 16 118951 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_20647 : group 15 20647 := pair fSecond_16_20647 fSecond_16_118951
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_69799 : group 16 69799 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_168103 : group 17 168103 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_364711 : group 17 364711 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_168103 : group 16 168103 := pair fSecond_17_168103 fSecond_17_364711
theorem fSecond_15_69799 : group 15 69799 := pair fSecond_16_69799 fSecond_16_168103
theorem fSecond_14_20647 : group 14 20647 := pair fSecond_15_20647 fSecond_15_69799
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_45223 : group 15 45223 := equip (split (back 0 40748) (split (slow 72) (slow 72))) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_94375 : group 16 94375 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_192679 : group 16 192679 := equip (split (slow 72) (back 1 350755)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_94375 : group 15 94375 := pair fSecond_16_94375 fSecond_16_192679
theorem fSecond_14_45223 : group 14 45223 := pair fSecond_15_45223 fSecond_15_94375
theorem fSecond_13_20647 : group 13 20647 := pair fSecond_14_20647 fSecond_14_45223
theorem fSecond_12_8359 : group 12 8359 := pair fSecond_13_8359 fSecond_13_20647
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_5287 : group 16 5287 := equip (split (back 1 4765) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_103591 : group 16 103591 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_5287 : group 15 5287 := pair fSecond_16_5287 fSecond_16_103591
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_54439 : group 15 54439 := equip (split (back 0 49052) (split (slow 72) (slow 72))) (by decide) (by decide) (by decide +kernel)
theorem fSecond_14_5287 : group 14 5287 := pair fSecond_15_5287 fSecond_15_54439
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_14_29863 : group 14 29863 := equip (split (back 0 17939) (split (split (slow 72) (slow 72)) (back 0 159769))) (by decide) (by decide) (by decide +kernel)
theorem fSecond_13_5287 : group 13 5287 := pair fSecond_14_5287 fSecond_14_29863
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_13_17575 : group 13 17575 := equip (back 0 14077) (by decide) (by decide) (by decide +kernel)
theorem fSecond_12_5287 : group 12 5287 := pair fSecond_13_5287 fSecond_13_17575
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_11431 : group 15 11431 := equip (split (back 0 10301) (split (slow 72) (slow 72))) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_60583 : group 16 60583 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_158887 : group 16 158887 := equip (split (back 1 143161) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_60583 : group 15 60583 := pair fSecond_16_60583 fSecond_16_158887
theorem fSecond_14_11431 : group 14 11431 := pair fSecond_15_11431 fSecond_15_60583
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_14_36007 : group 14 36007 := equip (split (split (split (slow 72) (slow 72)) (back 0 121018)) (back 0 51154)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_13_11431 : group 13 11431 := pair fSecond_14_11431 fSecond_14_36007
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_23719 : group 16 23719 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_122023 : group 16 122023 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_23719 : group 15 23719 := pair fSecond_16_23719 fSecond_16_122023
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_72871 : group 16 72871 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_171175 : group 17 171175 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_367783 : group 17 367783 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_171175 : group 16 171175 := pair fSecond_17_171175 fSecond_17_367783
theorem fSecond_15_72871 : group 15 72871 := pair fSecond_16_72871 fSecond_16_171175
theorem fSecond_14_23719 : group 14 23719 := pair fSecond_15_23719 fSecond_15_72871
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_48295 : group 15 48295 := equip (split (back 0 43516) (split (slow 72) (slow 72))) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_97447 : group 16 97447 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_195751 : group 16 195751 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_97447 : group 15 97447 := pair fSecond_16_97447 fSecond_16_195751
theorem fSecond_14_48295 : group 14 48295 := pair fSecond_15_48295 fSecond_15_97447
theorem fSecond_13_23719 : group 13 23719 := pair fSecond_14_23719 fSecond_14_48295
theorem fSecond_12_11431 : group 12 11431 := pair fSecond_13_11431 fSecond_13_23719
theorem fSecond_11_5287 : group 11 5287 := pair fSecond_12_5287 fSecond_12_11431
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_10_1447 : group 10 1447 := equip (back 0 1031) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_14_2983 : group 14 2983 := equip (split (back 0 1793) (split (split (slow 72) (slow 72)) (back 0 135550))) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_27559 : group 15 27559 := equip (split (back 0 24833) (split (slow 72) (slow 72))) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_76711 : group 16 76711 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_175015 : group 16 175015 := equip (split (back 1 157693) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_76711 : group 15 76711 := pair fSecond_16_76711 fSecond_16_175015
theorem fSecond_14_27559 : group 14 27559 := pair fSecond_15_27559 fSecond_15_76711
theorem fSecond_13_2983 : group 13 2983 := pair fSecond_14_2983 fSecond_14_27559
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_13_15271 : group 13 15271 := equip (back 0 12232) (by decide) (by decide) (by decide +kernel)
theorem fSecond_12_2983 : group 12 2983 := pair fSecond_13_2983 fSecond_13_15271
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_12_9127 : group 12 9127 := equip (back 0 4874) (by decide) (by decide) (by decide +kernel)
theorem fSecond_11_2983 : group 11 2983 := pair fSecond_12_2983 fSecond_12_9127
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_6055 : group 16 6055 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_104359 : group 16 104359 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_6055 : group 15 6055 := pair fSecond_16_6055 fSecond_16_104359
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_55207 : group 15 55207 := equip (split (back 0 49744) (split (slow 72) (slow 72))) (by decide) (by decide) (by decide +kernel)
theorem fSecond_14_6055 : group 14 6055 := pair fSecond_15_6055 fSecond_15_55207
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_30631 : group 16 30631 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_128935 : group 16 128935 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_30631 : group 15 30631 := pair fSecond_16_30631 fSecond_16_128935
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_79783 : group 16 79783 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_178087 : group 17 178087 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_374695 : group 17 374695 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_178087 : group 16 178087 := pair fSecond_17_178087 fSecond_17_374695
theorem fSecond_15_79783 : group 15 79783 := pair fSecond_16_79783 fSecond_16_178087
theorem fSecond_14_30631 : group 14 30631 := pair fSecond_15_30631 fSecond_15_79783
theorem fSecond_13_6055 : group 13 6055 := pair fSecond_14_6055 fSecond_14_30631
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_18343 : group 15 18343 := equip (split (back 0 16529) (split (slow 72) (slow 72))) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_67495 : group 16 67495 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_165799 : group 16 165799 := equip (split (back 1 149389) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_67495 : group 15 67495 := pair fSecond_16_67495 fSecond_16_165799
theorem fSecond_14_18343 : group 14 18343 := pair fSecond_15_18343 fSecond_15_67495
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_14_42919 : group 14 42919 := equip (back 1 34375) (by decide) (by decide) (by decide +kernel)
theorem fSecond_13_18343 : group 13 18343 := pair fSecond_14_18343 fSecond_14_42919
theorem fSecond_12_6055 : group 12 6055 := pair fSecond_13_6055 fSecond_13_18343
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_12199 : group 16 12199 := equip (split (back 1 10993) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_110503 : group 16 110503 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_12199 : group 15 12199 := pair fSecond_16_12199 fSecond_16_110503
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_61351 : group 15 61351 := equip (split (back 0 55280) (split (slow 72) (slow 72))) (by decide) (by decide) (by decide +kernel)
theorem fSecond_14_12199 : group 14 12199 := pair fSecond_15_12199 fSecond_15_61351
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_14_36775 : group 14 36775 := equip (split (back 0 22091) (split (split (slow 72) (slow 72)) (back 0 165997))) (by decide) (by decide) (by decide +kernel)
theorem fSecond_13_12199 : group 13 12199 := pair fSecond_14_12199 fSecond_14_36775
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_13_24487 : group 13 24487 := equip (back 0 19613) (by decide) (by decide) (by decide +kernel)
theorem fSecond_12_12199 : group 12 12199 := pair fSecond_13_12199 fSecond_13_24487
theorem fSecond_11_6055 : group 11 6055 := pair fSecond_12_6055 fSecond_12_12199
theorem fSecond_10_2983 : group 10 2983 := pair fSecond_11_2983 fSecond_11_6055
theorem fSecond_9_1447 : group 9 1447 := pair fSecond_10_1447 fSecond_10_2983
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_5_55 : group 5 55 := equip (back 0 47) (by decide) (by decide) (by decide +kernel)
end FirstStops.Gate.UnitSecond
end

-- UnitSecondGroup4
section
namespace FirstStops.Gate.UnitSecond
open Book
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_31 : group 16 31 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_98335 : group 16 98335 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_31 : group 15 31 := pair fSecond_16_31 fSecond_16_98335
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_49183 : group 17 49183 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_245791 : group 17 245791 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_49183 : group 16 49183 := pair fSecond_17_49183 fSecond_17_245791
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_147487 : group 16 147487 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_49183 : group 15 49183 := pair fSecond_16_49183 fSecond_16_147487
theorem fSecond_14_31 : group 14 31 := pair fSecond_15_31 fSecond_15_49183
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_24607 : group 15 24607 := equip (split (split (slow 72) (slow 72)) (back 0 110746)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_73759 : group 16 73759 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_172063 : group 16 172063 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_73759 : group 15 73759 := pair fSecond_16_73759 fSecond_16_172063
theorem fSecond_14_24607 : group 14 24607 := pair fSecond_15_24607 fSecond_15_73759
theorem fSecond_13_31 : group 13 31 := pair fSecond_14_31 fSecond_14_24607
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_14_12319 : group 14 12319 := equip (split (split (back 0 11101) (split (slow 72) (slow 72))) (back 0 36925)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_36895 : group 16 36895 := equip (split (slow 72) (back 1 210391)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_135199 : group 16 135199 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_36895 : group 15 36895 := pair fSecond_16_36895 fSecond_16_135199
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_86047 : group 15 86047 := equip (split (back 0 77531) (split (slow 72) (slow 72))) (by decide) (by decide) (by decide +kernel)
theorem fSecond_14_36895 : group 14 36895 := pair fSecond_15_36895 fSecond_15_86047
theorem fSecond_13_12319 : group 13 12319 := pair fSecond_14_12319 fSecond_14_36895
theorem fSecond_12_31 : group 12 31 := pair fSecond_13_31 fSecond_13_12319
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_14_6175 : group 14 6175 := equip (split (back 0 3710) (split (back 0 49852) (split (slow 72) (slow 72)))) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_30751 : group 15 30751 := equip (split (split (slow 72) (slow 72)) (back 0 116282)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_79903 : group 16 79903 := equip (split (back 1 71995) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_178207 : group 16 178207 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_79903 : group 15 79903 := pair fSecond_16_79903 fSecond_16_178207
theorem fSecond_14_30751 : group 14 30751 := pair fSecond_15_30751 fSecond_15_79903
theorem fSecond_13_6175 : group 13 6175 := pair fSecond_14_6175 fSecond_14_30751
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_13_18463 : group 13 18463 := equip (back 0 14788) (by decide) (by decide) (by decide +kernel)
theorem fSecond_12_6175 : group 12 6175 := pair fSecond_13_6175 fSecond_13_18463
theorem fSecond_11_31 : group 11 31 := pair fSecond_12_31 fSecond_12_6175
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_3103 : group 15 3103 := equip (split (back 0 2797) (split (slow 72) (slow 72))) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_52255 : group 16 52255 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_150559 : group 16 150559 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_52255 : group 15 52255 := pair fSecond_16_52255 fSecond_16_150559
theorem fSecond_14_3103 : group 14 3103 := pair fSecond_15_3103 fSecond_15_52255
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_27679 : group 16 27679 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_125983 : group 17 125983 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_322591 : group 17 322591 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_125983 : group 16 125983 := pair fSecond_17_125983 fSecond_17_322591
theorem fSecond_15_27679 : group 15 27679 := pair fSecond_16_27679 fSecond_16_125983
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_76831 : group 16 76831 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_175135 : group 16 175135 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_76831 : group 15 76831 := pair fSecond_16_76831 fSecond_16_175135
theorem fSecond_14_27679 : group 14 27679 := pair fSecond_15_27679 fSecond_15_76831
theorem fSecond_13_3103 : group 13 3103 := pair fSecond_14_3103 fSecond_14_27679
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_15391 : group 16 15391 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_113695 : group 16 113695 := equip (split (slow 72) (back 1 279589)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_15391 : group 15 15391 := pair fSecond_16_15391 fSecond_16_113695
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_64543 : group 15 64543 := equip (split (split (slow 72) (slow 72)) (back 0 146729)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_14_15391 : group 14 15391 := pair fSecond_15_15391 fSecond_15_64543
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_14_39967 : group 14 39967 := equip (split (back 0 24008) (split (back 0 80299) (split (slow 72) (slow 72)))) (by decide) (by decide) (by decide +kernel)
theorem fSecond_13_15391 : group 13 15391 := pair fSecond_14_15391 fSecond_14_39967
theorem fSecond_12_3103 : group 12 3103 := pair fSecond_13_3103 fSecond_13_15391
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_9247 : group 16 9247 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_107551 : group 16 107551 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_9247 : group 15 9247 := pair fSecond_16_9247 fSecond_16_107551
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_58399 : group 17 58399 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_255007 : group 17 255007 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_58399 : group 16 58399 := pair fSecond_17_58399 fSecond_17_255007
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_156703 : group 16 156703 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_58399 : group 15 58399 := pair fSecond_16_58399 fSecond_16_156703
theorem fSecond_14_9247 : group 14 9247 := pair fSecond_15_9247 fSecond_15_58399
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_33823 : group 16 33823 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_132127 : group 17 132127 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_328735 : group 17 328735 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_132127 : group 16 132127 := pair fSecond_17_132127 fSecond_17_328735
theorem fSecond_15_33823 : group 15 33823 := pair fSecond_16_33823 fSecond_16_132127
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_82975 : group 17 82975 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_279583 : group 17 279583 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_82975 : group 16 82975 := pair fSecond_17_82975 fSecond_17_279583
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_181279 : group 17 181279 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_377887 : group 17 377887 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_181279 : group 16 181279 := pair fSecond_17_181279 fSecond_17_377887
theorem fSecond_15_82975 : group 15 82975 := pair fSecond_16_82975 fSecond_16_181279
theorem fSecond_14_33823 : group 14 33823 := pair fSecond_15_33823 fSecond_15_82975
theorem fSecond_13_9247 : group 13 9247 := pair fSecond_14_9247 fSecond_14_33823
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_21535 : group 15 21535 := equip (split (split (slow 72) (slow 72)) (back 0 107978)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_70687 : group 16 70687 := equip (split (back 1 63691) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_168991 : group 16 168991 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_70687 : group 15 70687 := pair fSecond_16_70687 fSecond_16_168991
theorem fSecond_14_21535 : group 14 21535 := pair fSecond_15_21535 fSecond_15_70687
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_46111 : group 17 46111 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_242719 : group 17 242719 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_46111 : group 16 46111 := pair fSecond_17_46111 fSecond_17_242719
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_144415 : group 16 144415 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_46111 : group 15 46111 := pair fSecond_16_46111 fSecond_16_144415
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_95263 : group 16 95263 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_193567 : group 16 193567 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_95263 : group 15 95263 := pair fSecond_16_95263 fSecond_16_193567
theorem fSecond_14_46111 : group 14 46111 := pair fSecond_15_46111 fSecond_15_95263
theorem fSecond_13_21535 : group 13 21535 := pair fSecond_14_21535 fSecond_14_46111
theorem fSecond_12_9247 : group 12 9247 := pair fSecond_13_9247 fSecond_13_21535
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_13_1567 : group 13 1567 := equip (back 0 1256) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_13855 : group 15 13855 := equip (split (back 0 12485) (split (slow 72) (slow 72))) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_63007 : group 16 63007 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_161311 : group 16 161311 := equip (split (back 1 145345) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_63007 : group 15 63007 := pair fSecond_16_63007 fSecond_16_161311
theorem fSecond_14_13855 : group 14 13855 := pair fSecond_15_13855 fSecond_15_63007
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_14_38431 : group 14 38431 := equip (split (split (split (slow 72) (slow 72)) (back 0 123202)) (back 0 52610)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_13_13855 : group 13 13855 := pair fSecond_14_13855 fSecond_14_38431
theorem fSecond_12_1567 : group 12 1567 := pair fSecond_13_1567 fSecond_13_13855
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_7711 : group 15 7711 := equip (split (back 0 6949) (split (slow 72) (slow 72))) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_56863 : group 16 56863 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_155167 : group 16 155167 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_56863 : group 15 56863 := pair fSecond_16_56863 fSecond_16_155167
theorem fSecond_14_7711 : group 14 7711 := pair fSecond_15_7711 fSecond_15_56863
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_32287 : group 16 32287 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_130591 : group 17 130591 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_327199 : group 17 327199 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_130591 : group 16 130591 := pair fSecond_17_130591 fSecond_17_327199
theorem fSecond_15_32287 : group 15 32287 := pair fSecond_16_32287 fSecond_16_130591
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_81439 : group 16 81439 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_179743 : group 16 179743 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_81439 : group 15 81439 := pair fSecond_16_81439 fSecond_16_179743
theorem fSecond_14_32287 : group 14 32287 := pair fSecond_15_32287 fSecond_15_81439
theorem fSecond_13_7711 : group 13 7711 := pair fSecond_14_7711 fSecond_14_32287
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_19999 : group 16 19999 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_118303 : group 16 118303 := equip (split (slow 72) (back 1 283741)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_19999 : group 15 19999 := pair fSecond_16_19999 fSecond_16_118303
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_69151 : group 15 69151 := equip (split (split (slow 72) (slow 72)) (back 0 150881)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_14_19999 : group 14 19999 := pair fSecond_15_19999 fSecond_15_69151
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_14_44575 : group 14 44575 := equip (back 1 35701) (by decide) (by decide) (by decide +kernel)
theorem fSecond_13_19999 : group 13 19999 := pair fSecond_14_19999 fSecond_14_44575
theorem fSecond_12_7711 : group 12 7711 := pair fSecond_13_7711 fSecond_13_19999
theorem fSecond_11_1567 : group 11 1567 := pair fSecond_12_1567 fSecond_12_7711
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_14_4639 : group 14 4639 := equip (split (split (split (slow 72) (slow 72)) (back 0 92755)) (back 0 32312)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_29215 : group 16 29215 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_127519 : group 16 127519 := equip (split (slow 72) (back 1 292045)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_29215 : group 15 29215 := pair fSecond_16_29215 fSecond_16_127519
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_78367 : group 15 78367 := equip (split (split (slow 72) (slow 72)) (back 0 159185)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_14_29215 : group 14 29215 := pair fSecond_15_29215 fSecond_15_78367
theorem fSecond_13_4639 : group 13 4639 := pair fSecond_14_4639 fSecond_14_29215
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_13_16927 : group 13 16927 := equip (back 0 13558) (by decide) (by decide) (by decide +kernel)
theorem fSecond_12_4639 : group 12 4639 := pair fSecond_13_4639 fSecond_13_16927
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_12_10783 : group 12 10783 := equip (back 0 5758) (by decide) (by decide) (by decide +kernel)
theorem fSecond_11_4639 : group 11 4639 := pair fSecond_12_4639 fSecond_12_10783
theorem fSecond_10_1567 : group 10 1567 := pair fSecond_11_1567 fSecond_11_4639
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_13_799 : group 13 799 := equip (back 0 641) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_14_13087 : group 14 13087 := equip (split (back 0 7862) (split (back 0 56080) (split (slow 72) (slow 72)))) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_37663 : group 15 37663 := equip (split (split (slow 72) (slow 72)) (back 0 122510)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_86815 : group 16 86815 := equip (split (back 1 78223) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_185119 : group 16 185119 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_86815 : group 15 86815 := pair fSecond_16_86815 fSecond_16_185119
theorem fSecond_14_37663 : group 14 37663 := pair fSecond_15_37663 fSecond_15_86815
theorem fSecond_13_13087 : group 13 13087 := pair fSecond_14_13087 fSecond_14_37663
theorem fSecond_12_799 : group 12 799 := pair fSecond_13_799 fSecond_13_13087
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_6943 : group 15 6943 := equip (split (split (slow 72) (slow 72)) (back 6 74927)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_56095 : group 17 56095 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_252703 : group 17 252703 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_56095 : group 16 56095 := pair fSecond_17_56095 fSecond_17_252703
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_154399 : group 16 154399 := equip (split (slow 72) (back 7 249887)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_56095 : group 15 56095 := pair fSecond_16_56095 fSecond_16_154399
theorem fSecond_14_6943 : group 14 6943 := pair fSecond_15_6943 fSecond_15_56095
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_31519 : group 15 31519 := equip (back 5 22439) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_80671 : group 16 80671 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_178975 : group 16 178975 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_80671 : group 15 80671 := pair fSecond_16_80671 fSecond_16_178975
theorem fSecond_14_31519 : group 14 31519 := pair fSecond_15_31519 fSecond_15_80671
theorem fSecond_13_6943 : group 13 6943 := pair fSecond_14_6943 fSecond_14_31519
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_14_19231 : group 14 19231 := equip (back 1 15403) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_43807 : group 16 43807 := equip (split (slow 72) (back 1 216619)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_142111 : group 16 142111 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_43807 : group 15 43807 := pair fSecond_16_43807 fSecond_16_142111
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_92959 : group 15 92959 := equip (split (back 0 83759) (split (slow 72) (slow 72))) (by decide) (by decide) (by decide +kernel)
theorem fSecond_14_43807 : group 14 43807 := pair fSecond_15_43807 fSecond_15_92959
theorem fSecond_13_19231 : group 13 19231 := pair fSecond_14_19231 fSecond_14_43807
theorem fSecond_12_6943 : group 12 6943 := pair fSecond_13_6943 fSecond_13_19231
theorem fSecond_11_799 : group 11 799 := pair fSecond_12_799 fSecond_12_6943
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_3871 : group 15 3871 := equip (split (split (slow 72) (slow 72)) (back 0 92063)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_53023 : group 16 53023 := equip (split (slow 72) (back 1 224923)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_151327 : group 16 151327 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_53023 : group 15 53023 := pair fSecond_16_53023 fSecond_16_151327
theorem fSecond_14_3871 : group 14 3871 := pair fSecond_15_3871 fSecond_15_53023
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_14_28447 : group 14 28447 := equip (split (split (back 0 25633) (split (slow 72) (slow 72))) (back 0 46613)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_13_3871 : group 13 3871 := pair fSecond_14_3871 fSecond_14_28447
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_13_16159 : group 13 16159 := equip (back 0 12943) (by decide) (by decide) (by decide +kernel)
theorem fSecond_12_3871 : group 12 3871 := pair fSecond_13_3871 fSecond_13_16159
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_12_10015 : group 12 10015 := equip (back 0 5348) (by decide) (by decide) (by decide +kernel)
theorem fSecond_11_3871 : group 11 3871 := pair fSecond_12_3871 fSecond_12_10015
theorem fSecond_10_799 : group 10 799 := pair fSecond_11_799 fSecond_11_3871
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_10_2335 : group 10 2335 := equip (back 0 1663) (by decide) (by decide) (by decide +kernel)
theorem fSecond_9_799 : group 9 799 := pair fSecond_10_799 fSecond_10_2335
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_14_415 : group 14 415 := equip (split (back 0 250) (split (back 0 44662) (split (slow 72) (slow 72)))) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_24991 : group 15 24991 := equip (split (split (slow 72) (slow 72)) (back 0 111092)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_74143 : group 16 74143 := equip (split (back 1 66805) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_172447 : group 16 172447 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_74143 : group 15 74143 := pair fSecond_16_74143 fSecond_16_172447
theorem fSecond_14_24991 : group 14 24991 := pair fSecond_15_24991 fSecond_15_74143
theorem fSecond_13_415 : group 13 415 := pair fSecond_14_415 fSecond_14_24991
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_12703 : group 16 12703 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_111007 : group 16 111007 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_12703 : group 15 12703 := pair fSecond_16_12703 fSecond_16_111007
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_61855 : group 15 61855 := equip (split (split (slow 72) (slow 72)) (back 0 144307)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_14_12703 : group 14 12703 := pair fSecond_15_12703 fSecond_15_61855
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_37279 : group 16 37279 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_135583 : group 16 135583 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_37279 : group 15 37279 := pair fSecond_16_37279 fSecond_16_135583
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_86431 : group 17 86431 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_283039 : group 17 283039 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_86431 : group 16 86431 := pair fSecond_17_86431 fSecond_17_283039
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_184735 : group 16 184735 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_86431 : group 15 86431 := pair fSecond_16_86431 fSecond_16_184735
theorem fSecond_14_37279 : group 14 37279 := pair fSecond_15_37279 fSecond_15_86431
theorem fSecond_13_12703 : group 13 12703 := pair fSecond_14_12703 fSecond_14_37279
theorem fSecond_12_415 : group 12 415 := pair fSecond_13_415 fSecond_13_12703
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_13_6559 : group 13 6559 := equip (back 0 5254) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_18847 : group 16 18847 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_117151 : group 16 117151 := equip (split (slow 72) (back 1 282703)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_18847 : group 15 18847 := pair fSecond_16_18847 fSecond_16_117151
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_67999 : group 15 67999 := equip (split (split (slow 72) (slow 72)) (back 0 149843)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_14_18847 : group 14 18847 := pair fSecond_15_18847 fSecond_15_67999
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_14_43423 : group 14 43423 := equip (split (back 0 26084) (split (back 0 83413) (split (slow 72) (slow 72)))) (by decide) (by decide) (by decide +kernel)
theorem fSecond_13_18847 : group 13 18847 := pair fSecond_14_18847 fSecond_14_43423
theorem fSecond_12_6559 : group 12 6559 := pair fSecond_13_6559 fSecond_13_18847
theorem fSecond_11_415 : group 11 415 := pair fSecond_12_415 fSecond_12_6559
end FirstStops.Gate.UnitSecond
end

-- UnitSecondGroup5
section
namespace FirstStops.Gate.UnitSecond
open Book
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_3487 : group 15 3487 := equip (split (back 0 3143) (split (slow 72) (slow 72))) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_52639 : group 16 52639 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_150943 : group 16 150943 := equip (split (back 1 136003) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_52639 : group 15 52639 := pair fSecond_16_52639 fSecond_16_150943
theorem fSecond_14_3487 : group 14 3487 := pair fSecond_15_3487 fSecond_15_52639
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_14_28063 : group 14 28063 := equip (split (split (split (slow 72) (slow 72)) (back 0 113860)) (back 0 46382)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_13_3487 : group 13 3487 := pair fSecond_14_3487 fSecond_14_28063
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_15775 : group 16 15775 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_114079 : group 16 114079 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_15775 : group 15 15775 := pair fSecond_16_15775 fSecond_16_114079
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_64927 : group 16 64927 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_163231 : group 17 163231 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_359839 : group 17 359839 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_163231 : group 16 163231 := pair fSecond_17_163231 fSecond_17_359839
theorem fSecond_15_64927 : group 15 64927 := pair fSecond_16_64927 fSecond_16_163231
theorem fSecond_14_15775 : group 14 15775 := pair fSecond_15_15775 fSecond_15_64927
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_40351 : group 15 40351 := equip (split (back 0 36358) (split (slow 72) (slow 72))) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_89503 : group 16 89503 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_187807 : group 16 187807 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_89503 : group 15 89503 := pair fSecond_16_89503 fSecond_16_187807
theorem fSecond_14_40351 : group 14 40351 := pair fSecond_15_40351 fSecond_15_89503
theorem fSecond_13_15775 : group 13 15775 := pair fSecond_14_15775 fSecond_14_40351
theorem fSecond_12_3487 : group 12 3487 := pair fSecond_13_3487 fSecond_13_15775
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_9631 : group 16 9631 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_107935 : group 16 107935 := equip (split (slow 72) (back 1 274399)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_9631 : group 15 9631 := pair fSecond_16_9631 fSecond_16_107935
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_58783 : group 15 58783 := equip (split (split (slow 72) (slow 72)) (back 0 141539)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_14_9631 : group 14 9631 := pair fSecond_15_9631 fSecond_15_58783
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_34207 : group 16 34207 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_132511 : group 16 132511 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_34207 : group 15 34207 := pair fSecond_16_34207 fSecond_16_132511
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_83359 : group 17 83359 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_279967 : group 17 279967 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_83359 : group 16 83359 := pair fSecond_17_83359 fSecond_17_279967
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_181663 : group 16 181663 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_83359 : group 15 83359 := pair fSecond_16_83359 fSecond_16_181663
theorem fSecond_14_34207 : group 14 34207 := pair fSecond_15_34207 fSecond_15_83359
theorem fSecond_13_9631 : group 13 9631 := pair fSecond_14_9631 fSecond_14_34207
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_21919 : group 17 21919 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_218527 : group 17 218527 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_21919 : group 16 21919 := pair fSecond_17_21919 fSecond_17_218527
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_120223 : group 17 120223 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_316831 : group 17 316831 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_120223 : group 16 120223 := pair fSecond_17_120223 fSecond_17_316831
theorem fSecond_15_21919 : group 15 21919 := pair fSecond_16_21919 fSecond_16_120223
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_71071 : group 16 71071 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_169375 : group 17 169375 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_365983 : group 17 365983 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_169375 : group 16 169375 := pair fSecond_17_169375 fSecond_17_365983
theorem fSecond_15_71071 : group 15 71071 := pair fSecond_16_71071 fSecond_16_169375
theorem fSecond_14_21919 : group 14 21919 := pair fSecond_15_21919 fSecond_15_71071
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_46495 : group 16 46495 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_144799 : group 16 144799 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_46495 : group 15 46495 := pair fSecond_16_46495 fSecond_16_144799
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_95647 : group 17 95647 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_292255 : group 17 292255 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_95647 : group 16 95647 := pair fSecond_17_95647 fSecond_17_292255
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_193951 : group 16 193951 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_95647 : group 15 95647 := pair fSecond_16_95647 fSecond_16_193951
theorem fSecond_14_46495 : group 14 46495 := pair fSecond_15_46495 fSecond_15_95647
theorem fSecond_13_21919 : group 13 21919 := pair fSecond_14_21919 fSecond_14_46495
theorem fSecond_12_9631 : group 12 9631 := pair fSecond_13_9631 fSecond_13_21919
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_1951 : group 16 1951 := equip (split (back 1 1759) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_100255 : group 16 100255 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_1951 : group 15 1951 := pair fSecond_16_1951 fSecond_16_100255
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_51103 : group 15 51103 := equip (split (back 0 46046) (split (slow 72) (slow 72))) (by decide) (by decide) (by decide +kernel)
theorem fSecond_14_1951 : group 14 1951 := pair fSecond_15_1951 fSecond_15_51103
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_14_26527 : group 14 26527 := equip (split (back 0 15935) (split (split (slow 72) (slow 72)) (back 0 156763))) (by decide) (by decide) (by decide +kernel)
theorem fSecond_13_1951 : group 13 1951 := pair fSecond_14_1951 fSecond_14_26527
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_13_14239 : group 13 14239 := equip (back 0 11405) (by decide) (by decide) (by decide +kernel)
theorem fSecond_12_1951 : group 12 1951 := pair fSecond_13_1951 fSecond_13_14239
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_8095 : group 15 8095 := equip (split (back 0 7295) (split (slow 72) (slow 72))) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_57247 : group 16 57247 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_155551 : group 16 155551 := equip (split (back 1 140155) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_57247 : group 15 57247 := pair fSecond_16_57247 fSecond_16_155551
theorem fSecond_14_8095 : group 14 8095 := pair fSecond_15_8095 fSecond_15_57247
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_14_32671 : group 14 32671 := equip (back 1 26167) (by decide) (by decide) (by decide +kernel)
theorem fSecond_13_8095 : group 13 8095 := pair fSecond_14_8095 fSecond_14_32671
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_20383 : group 16 20383 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_118687 : group 16 118687 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_20383 : group 15 20383 := pair fSecond_16_20383 fSecond_16_118687
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_69535 : group 16 69535 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_167839 : group 17 167839 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_364447 : group 17 364447 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_167839 : group 16 167839 := pair fSecond_17_167839 fSecond_17_364447
theorem fSecond_15_69535 : group 15 69535 := pair fSecond_16_69535 fSecond_16_167839
theorem fSecond_14_20383 : group 14 20383 := pair fSecond_15_20383 fSecond_15_69535
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_44959 : group 15 44959 := equip (split (back 0 40510) (split (slow 72) (slow 72))) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_94111 : group 16 94111 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_192415 : group 16 192415 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_94111 : group 15 94111 := pair fSecond_16_94111 fSecond_16_192415
theorem fSecond_14_44959 : group 14 44959 := pair fSecond_15_44959 fSecond_15_94111
theorem fSecond_13_20383 : group 13 20383 := pair fSecond_14_20383 fSecond_14_44959
theorem fSecond_12_8095 : group 12 8095 := pair fSecond_13_8095 fSecond_13_20383
theorem fSecond_11_1951 : group 11 1951 := pair fSecond_12_1951 fSecond_12_8095
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_13_5023 : group 13 5023 := equip (back 0 4024) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_17311 : group 15 17311 := equip (split (back 0 15599) (split (slow 72) (slow 72))) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_66463 : group 16 66463 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_164767 : group 16 164767 := equip (split (back 1 148459) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_66463 : group 15 66463 := pair fSecond_16_66463 fSecond_16_164767
theorem fSecond_14_17311 : group 14 17311 := pair fSecond_15_17311 fSecond_15_66463
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_14_41887 : group 14 41887 := equip (split (split (split (slow 72) (slow 72)) (back 0 126316)) (back 0 54686)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_13_17311 : group 13 17311 := pair fSecond_14_17311 fSecond_14_41887
theorem fSecond_12_5023 : group 12 5023 := pair fSecond_13_5023 fSecond_13_17311
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_12_11167 : group 12 11167 := equip (back 0 5963) (by decide) (by decide) (by decide +kernel)
theorem fSecond_11_5023 : group 11 5023 := pair fSecond_12_5023 fSecond_12_11167
theorem fSecond_10_1951 : group 10 1951 := pair fSecond_11_1951 fSecond_11_5023
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_1183 : group 15 1183 := equip (split (back 0 1067) (split (slow 72) (slow 72))) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_50335 : group 16 50335 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_148639 : group 16 148639 := equip (split (back 1 133927) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_50335 : group 15 50335 := pair fSecond_16_50335 fSecond_16_148639
theorem fSecond_14_1183 : group 14 1183 := pair fSecond_15_1183 fSecond_15_50335
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_14_25759 : group 14 25759 := equip (split (split (split (slow 72) (slow 72)) (back 0 111784)) (back 0 44998)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_13_1183 : group 13 1183 := pair fSecond_14_1183 fSecond_14_25759
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_13471 : group 16 13471 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_111775 : group 16 111775 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_13471 : group 15 13471 := pair fSecond_16_13471 fSecond_16_111775
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_62623 : group 16 62623 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_160927 : group 17 160927 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_357535 : group 17 357535 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_160927 : group 16 160927 := pair fSecond_17_160927 fSecond_17_357535
theorem fSecond_15_62623 : group 15 62623 := pair fSecond_16_62623 fSecond_16_160927
theorem fSecond_14_13471 : group 14 13471 := pair fSecond_15_13471 fSecond_15_62623
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_38047 : group 15 38047 := equip (split (back 0 34282) (split (slow 72) (slow 72))) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_87199 : group 16 87199 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_185503 : group 16 185503 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_87199 : group 15 87199 := pair fSecond_16_87199 fSecond_16_185503
theorem fSecond_14_38047 : group 14 38047 := pair fSecond_15_38047 fSecond_15_87199
theorem fSecond_13_13471 : group 13 13471 := pair fSecond_14_13471 fSecond_14_38047
theorem fSecond_12_1183 : group 12 1183 := pair fSecond_13_1183 fSecond_13_13471
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_7327 : group 16 7327 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_105631 : group 16 105631 := equip (split (slow 72) (back 1 272323)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_7327 : group 15 7327 := pair fSecond_16_7327 fSecond_16_105631
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_56479 : group 15 56479 := equip (split (split (slow 72) (slow 72)) (back 0 139463)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_14_7327 : group 14 7327 := pair fSecond_15_7327 fSecond_15_56479
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_31903 : group 16 31903 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_130207 : group 16 130207 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_31903 : group 15 31903 := pair fSecond_16_31903 fSecond_16_130207
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_81055 : group 17 81055 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_277663 : group 17 277663 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_81055 : group 16 81055 := pair fSecond_17_81055 fSecond_17_277663
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_179359 : group 16 179359 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_81055 : group 15 81055 := pair fSecond_16_81055 fSecond_16_179359
theorem fSecond_14_31903 : group 14 31903 := pair fSecond_15_31903 fSecond_15_81055
theorem fSecond_13_7327 : group 13 7327 := pair fSecond_14_7327 fSecond_14_31903
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_19615 : group 17 19615 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_216223 : group 17 216223 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_19615 : group 16 19615 := pair fSecond_17_19615 fSecond_17_216223
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_117919 : group 17 117919 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_314527 : group 17 314527 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_117919 : group 16 117919 := pair fSecond_17_117919 fSecond_17_314527
theorem fSecond_15_19615 : group 15 19615 := pair fSecond_16_19615 fSecond_16_117919
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_68767 : group 16 68767 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_167071 : group 17 167071 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_363679 : group 17 363679 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_167071 : group 16 167071 := pair fSecond_17_167071 fSecond_17_363679
theorem fSecond_15_68767 : group 15 68767 := pair fSecond_16_68767 fSecond_16_167071
theorem fSecond_14_19615 : group 14 19615 := pair fSecond_15_19615 fSecond_15_68767
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_44191 : group 16 44191 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_142495 : group 16 142495 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_44191 : group 15 44191 := pair fSecond_16_44191 fSecond_16_142495
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_93343 : group 17 93343 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_289951 : group 17 289951 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_93343 : group 16 93343 := pair fSecond_17_93343 fSecond_17_289951
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_191647 : group 16 191647 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_93343 : group 15 93343 := pair fSecond_16_93343 fSecond_16_191647
theorem fSecond_14_44191 : group 14 44191 := pair fSecond_15_44191 fSecond_15_93343
theorem fSecond_13_19615 : group 13 19615 := pair fSecond_14_19615 fSecond_14_44191
theorem fSecond_12_7327 : group 12 7327 := pair fSecond_13_7327 fSecond_13_19615
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_4255 : group 16 4255 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_102559 : group 16 102559 := equip (split (slow 72) (back 1 269555)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_4255 : group 15 4255 := pair fSecond_16_4255 fSecond_16_102559
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_53407 : group 17 53407 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_250015 : group 17 250015 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_53407 : group 16 53407 := pair fSecond_17_53407 fSecond_17_250015
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_151711 : group 16 151711 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_53407 : group 15 53407 := pair fSecond_16_53407 fSecond_16_151711
theorem fSecond_14_4255 : group 14 4255 := pair fSecond_15_4255 fSecond_15_53407
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_28831 : group 16 28831 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_127135 : group 17 127135 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_323743 : group 17 323743 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_127135 : group 16 127135 := pair fSecond_17_127135 fSecond_17_323743
theorem fSecond_15_28831 : group 15 28831 := pair fSecond_16_28831 fSecond_16_127135
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_77983 : group 17 77983 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_274591 : group 17 274591 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_77983 : group 16 77983 := pair fSecond_17_77983 fSecond_17_274591
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_176287 : group 17 176287 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_372895 : group 17 372895 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_176287 : group 16 176287 := pair fSecond_17_176287 fSecond_17_372895
theorem fSecond_15_77983 : group 15 77983 := pair fSecond_16_77983 fSecond_16_176287
theorem fSecond_14_28831 : group 14 28831 := pair fSecond_15_28831 fSecond_15_77983
theorem fSecond_13_4255 : group 13 4255 := pair fSecond_14_4255 fSecond_14_28831
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_16543 : group 15 16543 := equip (split (split (slow 72) (slow 72)) (back 0 103480)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_65695 : group 16 65695 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_163999 : group 16 163999 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_65695 : group 15 65695 := pair fSecond_16_65695 fSecond_16_163999
theorem fSecond_14_16543 : group 14 16543 := pair fSecond_15_16543 fSecond_15_65695
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_41119 : group 17 41119 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_237727 : group 17 237727 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_41119 : group 16 41119 := pair fSecond_17_41119 fSecond_17_237727
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_139423 : group 16 139423 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_41119 : group 15 41119 := pair fSecond_16_41119 fSecond_16_139423
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_90271 : group 16 90271 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_188575 : group 16 188575 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_90271 : group 15 90271 := pair fSecond_16_90271 fSecond_16_188575
theorem fSecond_14_41119 : group 14 41119 := pair fSecond_15_41119 fSecond_15_90271
theorem fSecond_13_16543 : group 13 16543 := pair fSecond_14_16543 fSecond_14_41119
theorem fSecond_12_4255 : group 12 4255 := pair fSecond_13_4255 fSecond_13_16543
end FirstStops.Gate.UnitSecond
end
