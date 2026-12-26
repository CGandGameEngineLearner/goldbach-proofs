import Conjectures.Collatz.AdjacentHittingDifferences.Lanes

-- UnitSecondGroup6
section
namespace FirstStops.Gate.UnitSecond
open Book
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_10399 : group 16 10399 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_108703 : group 16 108703 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_10399 : group 15 10399 := pair fSecond_16_10399 fSecond_16_108703
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_59551 : group 16 59551 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_157855 : group 17 157855 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_354463 : group 17 354463 :=
  valid (p:=⟨17, 32, 32736, 15, 104, [(55,15),(105,15)], 299, 580⟩)
    (tree:=slow 72) (k:=17) (r:=354463) (by unfold Program.Pass;decide)
    (by decide) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_157855 : group 16 157855 := pair fSecond_17_157855 fSecond_17_354463
theorem fSecond_15_59551 : group 15 59551 := pair fSecond_16_59551 fSecond_16_157855
theorem fSecond_14_10399 : group 14 10399 := pair fSecond_15_10399 fSecond_15_59551
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_34975 : group 17 34975 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_231583 : group 17 231583 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_34975 : group 16 34975 := pair fSecond_17_34975 fSecond_17_231583
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_133279 : group 16 133279 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_34975 : group 15 34975 := pair fSecond_16_34975 fSecond_16_133279
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_84127 : group 17 84127 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_280735 : group 17 280735 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_84127 : group 16 84127 := pair fSecond_17_84127 fSecond_17_280735
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_182431 : group 17 182431 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_379039 : group 17 379039 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_182431 : group 16 182431 := pair fSecond_17_182431 fSecond_17_379039
theorem fSecond_15_84127 : group 15 84127 := pair fSecond_16_84127 fSecond_16_182431
theorem fSecond_14_34975 : group 14 34975 := pair fSecond_15_34975 fSecond_15_84127
theorem fSecond_13_10399 : group 13 10399 := pair fSecond_14_10399 fSecond_14_34975
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_22687 : group 17 22687 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_219295 : group 17 219295 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_22687 : group 16 22687 := pair fSecond_17_22687 fSecond_17_219295
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_120991 : group 17 120991 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_317599 : group 17 317599 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_120991 : group 16 120991 := pair fSecond_17_120991 fSecond_17_317599
theorem fSecond_15_22687 : group 15 22687 := pair fSecond_16_22687 fSecond_16_120991
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_71839 : group 16 71839 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_170143 : group 17 170143 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_366751 : group 17 366751 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_170143 : group 16 170143 := pair fSecond_17_170143 fSecond_17_366751
theorem fSecond_15_71839 : group 15 71839 := pair fSecond_16_71839 fSecond_16_170143
theorem fSecond_14_22687 : group 14 22687 := pair fSecond_15_22687 fSecond_15_71839
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_47263 : group 17 47263 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_243871 : group 17 243871 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_47263 : group 16 47263 := pair fSecond_17_47263 fSecond_17_243871
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_145567 : group 17 145567 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_342175 : group 17 342175 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_145567 : group 16 145567 := pair fSecond_17_145567 fSecond_17_342175
theorem fSecond_15_47263 : group 15 47263 := pair fSecond_16_47263 fSecond_16_145567
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_96415 : group 17 96415 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_293023 : group 17 293023 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_96415 : group 16 96415 := pair fSecond_17_96415 fSecond_17_293023
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_194719 : group 17 194719 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_391327 : group 17 391327 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_194719 : group 16 194719 := pair fSecond_17_194719 fSecond_17_391327
theorem fSecond_15_96415 : group 15 96415 := pair fSecond_16_96415 fSecond_16_194719
theorem fSecond_14_47263 : group 14 47263 := pair fSecond_15_47263 fSecond_15_96415
theorem fSecond_13_22687 : group 13 22687 := pair fSecond_14_22687 fSecond_14_47263
theorem fSecond_12_10399 : group 12 10399 := pair fSecond_13_10399 fSecond_13_22687
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_14_2719 : group 14 2719 := equip (split (back 0 1634) (split (back 0 46738) (split (slow 72) (slow 72)))) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_27295 : group 15 27295 := equip (split (split (slow 72) (slow 72)) (back 0 113168)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_76447 : group 16 76447 := equip (split (back 1 68881) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_174751 : group 16 174751 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_76447 : group 15 76447 := pair fSecond_16_76447 fSecond_16_174751
theorem fSecond_14_27295 : group 14 27295 := pair fSecond_15_27295 fSecond_15_76447
theorem fSecond_13_2719 : group 13 2719 := pair fSecond_14_2719 fSecond_14_27295
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_13_15007 : group 13 15007 := equip (back 0 12020) (by decide) (by decide) (by decide +kernel)
theorem fSecond_12_2719 : group 12 2719 := pair fSecond_13_2719 fSecond_13_15007
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_14_8863 : group 14 8863 := equip (back 1 7099) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_33439 : group 16 33439 := equip (split (slow 72) (back 1 207277)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_131743 : group 16 131743 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_33439 : group 15 33439 := pair fSecond_16_33439 fSecond_16_131743
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_82591 : group 15 82591 := equip (split (back 0 74417) (split (slow 72) (slow 72))) (by decide) (by decide) (by decide +kernel)
theorem fSecond_14_33439 : group 14 33439 := pair fSecond_15_33439 fSecond_15_82591
theorem fSecond_13_8863 : group 13 8863 := pair fSecond_14_8863 fSecond_14_33439
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_21151 : group 15 21151 := equip (split (split (slow 72) (slow 72)) (back 0 107632)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_70303 : group 16 70303 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_168607 : group 16 168607 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_70303 : group 15 70303 := pair fSecond_16_70303 fSecond_16_168607
theorem fSecond_14_21151 : group 14 21151 := pair fSecond_15_21151 fSecond_15_70303
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_45727 : group 17 45727 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_242335 : group 17 242335 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_45727 : group 16 45727 := pair fSecond_17_45727 fSecond_17_242335
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_144031 : group 16 144031 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_45727 : group 15 45727 := pair fSecond_16_45727 fSecond_16_144031
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_94879 : group 16 94879 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_193183 : group 16 193183 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_94879 : group 15 94879 := pair fSecond_16_94879 fSecond_16_193183
theorem fSecond_14_45727 : group 14 45727 := pair fSecond_15_45727 fSecond_15_94879
theorem fSecond_13_21151 : group 13 21151 := pair fSecond_14_21151 fSecond_14_45727
theorem fSecond_12_8863 : group 12 8863 := pair fSecond_13_8863 fSecond_13_21151
theorem fSecond_11_2719 : group 11 2719 := pair fSecond_12_2719 fSecond_12_8863
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_5791 : group 16 5791 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_104095 : group 16 104095 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_5791 : group 15 5791 := pair fSecond_16_5791 fSecond_16_104095
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_54943 : group 17 54943 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_251551 : group 17 251551 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_54943 : group 16 54943 := pair fSecond_17_54943 fSecond_17_251551
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_153247 : group 16 153247 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_54943 : group 15 54943 := pair fSecond_16_54943 fSecond_16_153247
theorem fSecond_14_5791 : group 14 5791 := pair fSecond_15_5791 fSecond_15_54943
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_30367 : group 16 30367 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_128671 : group 17 128671 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_325279 : group 17 325279 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_128671 : group 16 128671 := pair fSecond_17_128671 fSecond_17_325279
theorem fSecond_15_30367 : group 15 30367 := pair fSecond_16_30367 fSecond_16_128671
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_79519 : group 17 79519 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_276127 : group 17 276127 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_79519 : group 16 79519 := pair fSecond_17_79519 fSecond_17_276127
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_177823 : group 17 177823 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_374431 : group 17 374431 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_177823 : group 16 177823 := pair fSecond_17_177823 fSecond_17_374431
theorem fSecond_15_79519 : group 15 79519 := pair fSecond_16_79519 fSecond_16_177823
theorem fSecond_14_30367 : group 14 30367 := pair fSecond_15_30367 fSecond_15_79519
theorem fSecond_13_5791 : group 13 5791 := pair fSecond_14_5791 fSecond_14_30367
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_18079 : group 15 18079 := equip (split (split (slow 72) (slow 72)) (back 0 104864)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_67231 : group 16 67231 := equip (split (back 1 60577) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_165535 : group 16 165535 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_67231 : group 15 67231 := pair fSecond_16_67231 fSecond_16_165535
theorem fSecond_14_18079 : group 14 18079 := pair fSecond_15_18079 fSecond_15_67231
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_42655 : group 17 42655 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_239263 : group 17 239263 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_42655 : group 16 42655 := pair fSecond_17_42655 fSecond_17_239263
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_140959 : group 16 140959 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_42655 : group 15 42655 := pair fSecond_16_42655 fSecond_16_140959
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_91807 : group 16 91807 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_190111 : group 16 190111 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_91807 : group 15 91807 := pair fSecond_16_91807 fSecond_16_190111
theorem fSecond_14_42655 : group 14 42655 := pair fSecond_15_42655 fSecond_15_91807
theorem fSecond_13_18079 : group 13 18079 := pair fSecond_14_18079 fSecond_14_42655
theorem fSecond_12_5791 : group 12 5791 := pair fSecond_13_5791 fSecond_13_18079
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_11935 : group 16 11935 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_110239 : group 16 110239 := equip (split (slow 72) (back 1 276475)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_11935 : group 15 11935 := pair fSecond_16_11935 fSecond_16_110239
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_61087 : group 15 61087 := equip (split (split (slow 72) (slow 72)) (back 0 143615)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_14_11935 : group 14 11935 := pair fSecond_15_11935 fSecond_15_61087
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_14_36511 : group 14 36511 := equip (split (back 0 21932) (split (back 0 77185) (split (slow 72) (slow 72)))) (by decide) (by decide) (by decide +kernel)
theorem fSecond_13_11935 : group 13 11935 := pair fSecond_14_11935 fSecond_14_36511
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_24223 : group 16 24223 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_122527 : group 17 122527 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_319135 : group 17 319135 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_122527 : group 16 122527 := pair fSecond_17_122527 fSecond_17_319135
theorem fSecond_15_24223 : group 15 24223 := pair fSecond_16_24223 fSecond_16_122527
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_73375 : group 16 73375 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_171679 : group 16 171679 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_73375 : group 15 73375 := pair fSecond_16_73375 fSecond_16_171679
theorem fSecond_14_24223 : group 14 24223 := pair fSecond_15_24223 fSecond_15_73375
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_48799 : group 16 48799 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_147103 : group 16 147103 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_48799 : group 15 48799 := pair fSecond_16_48799 fSecond_16_147103
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_97951 : group 15 97951 := equip (split (split (slow 72) (slow 72)) (back 0 176830)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_14_48799 : group 14 48799 := pair fSecond_15_48799 fSecond_15_97951
theorem fSecond_13_24223 : group 13 24223 := pair fSecond_14_24223 fSecond_14_48799
theorem fSecond_12_11935 : group 12 11935 := pair fSecond_13_11935 fSecond_13_24223
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_7_223 : group 7 223 := equip (back 5 167) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_14_127 : group 14 127 := equip (split (back 0 77) (split (split (slow 72) (slow 72)) (back 0 132976))) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_24703 : group 15 24703 := equip (split (back 0 22259) (split (slow 72) (slow 72))) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_73855 : group 16 73855 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_172159 : group 16 172159 := equip (split (back 1 155119) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_73855 : group 15 73855 := pair fSecond_16_73855 fSecond_16_172159
theorem fSecond_14_24703 : group 14 24703 := pair fSecond_15_24703 fSecond_15_73855
theorem fSecond_13_127 : group 13 127 := pair fSecond_14_127 fSecond_14_24703
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_13_12415 : group 13 12415 := equip (back 0 9944) (by decide) (by decide) (by decide +kernel)
theorem fSecond_12_127 : group 12 127 := pair fSecond_13_127 fSecond_13_12415
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_14_6271 : group 14 6271 := equip (back 1 5023) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_30847 : group 16 30847 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_129151 : group 16 129151 := equip (split (slow 72) (back 1 293515)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_30847 : group 15 30847 := pair fSecond_16_30847 fSecond_16_129151
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_79999 : group 15 79999 := equip (split (split (slow 72) (slow 72)) (back 0 160655)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_14_30847 : group 14 30847 := pair fSecond_15_30847 fSecond_15_79999
theorem fSecond_13_6271 : group 13 6271 := pair fSecond_14_6271 fSecond_14_30847
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_18559 : group 15 18559 := equip (split (back 0 16723) (split (slow 72) (slow 72))) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_67711 : group 16 67711 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_166015 : group 16 166015 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_67711 : group 15 67711 := pair fSecond_16_67711 fSecond_16_166015
theorem fSecond_14_18559 : group 14 18559 := pair fSecond_15_18559 fSecond_15_67711
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_43135 : group 16 43135 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_141439 : group 17 141439 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_338047 : group 17 338047 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_141439 : group 16 141439 := pair fSecond_17_141439 fSecond_17_338047
theorem fSecond_15_43135 : group 15 43135 := pair fSecond_16_43135 fSecond_16_141439
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_92287 : group 16 92287 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_190591 : group 16 190591 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_92287 : group 15 92287 := pair fSecond_16_92287 fSecond_16_190591
theorem fSecond_14_43135 : group 14 43135 := pair fSecond_15_43135 fSecond_15_92287
theorem fSecond_13_18559 : group 13 18559 := pair fSecond_14_18559 fSecond_14_43135
theorem fSecond_12_6271 : group 12 6271 := pair fSecond_13_6271 fSecond_13_18559
theorem fSecond_11_127 : group 11 127 := pair fSecond_12_127 fSecond_12_6271
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_3199 : group 16 3199 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_101503 : group 16 101503 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_3199 : group 15 3199 := pair fSecond_16_3199 fSecond_16_101503
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_52351 : group 16 52351 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_150655 : group 17 150655 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_347263 : group 17 347263 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_150655 : group 16 150655 := pair fSecond_17_150655 fSecond_17_347263
theorem fSecond_15_52351 : group 15 52351 := pair fSecond_16_52351 fSecond_16_150655
theorem fSecond_14_3199 : group 14 3199 := pair fSecond_15_3199 fSecond_15_52351
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_27775 : group 17 27775 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_224383 : group 17 224383 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_27775 : group 16 27775 := pair fSecond_17_27775 fSecond_17_224383
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_126079 : group 16 126079 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_27775 : group 15 27775 := pair fSecond_16_27775 fSecond_16_126079
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_76927 : group 17 76927 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_273535 : group 17 273535 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_76927 : group 16 76927 := pair fSecond_17_76927 fSecond_17_273535
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_175231 : group 17 175231 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_371839 : group 17 371839 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_175231 : group 16 175231 := pair fSecond_17_175231 fSecond_17_371839
theorem fSecond_15_76927 : group 15 76927 := pair fSecond_16_76927 fSecond_16_175231
theorem fSecond_14_27775 : group 14 27775 := pair fSecond_15_27775 fSecond_15_76927
theorem fSecond_13_3199 : group 13 3199 := pair fSecond_14_3199 fSecond_14_27775
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_15487 : group 15 15487 := equip (split (back 0 13955) (split (slow 72) (slow 72))) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_64639 : group 16 64639 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_162943 : group 16 162943 := equip (split (back 1 146815) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_64639 : group 15 64639 := pair fSecond_16_64639 fSecond_16_162943
theorem fSecond_14_15487 : group 14 15487 := pair fSecond_15_15487 fSecond_15_64639
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_40063 : group 16 40063 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_138367 : group 17 138367 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_334975 : group 17 334975 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_138367 : group 16 138367 := pair fSecond_17_138367 fSecond_17_334975
theorem fSecond_15_40063 : group 15 40063 := pair fSecond_16_40063 fSecond_16_138367
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_89215 : group 16 89215 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_187519 : group 16 187519 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_89215 : group 15 89215 := pair fSecond_16_89215 fSecond_16_187519
theorem fSecond_14_40063 : group 14 40063 := pair fSecond_15_40063 fSecond_15_89215
theorem fSecond_13_15487 : group 13 15487 := pair fSecond_14_15487 fSecond_14_40063
theorem fSecond_12_3199 : group 12 3199 := pair fSecond_13_3199 fSecond_13_15487
end FirstStops.Gate.UnitSecond
end

-- UnitSecondGroup7
section
namespace FirstStops.Gate.UnitSecond
open Book
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_9343 : group 16 9343 := equip (split (back 1 8419) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_107647 : group 16 107647 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_9343 : group 15 9343 := pair fSecond_16_9343 fSecond_16_107647
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_58495 : group 15 58495 := equip (split (back 0 52706) (split (slow 72) (slow 72))) (by decide) (by decide) (by decide +kernel)
theorem fSecond_14_9343 : group 14 9343 := pair fSecond_15_9343 fSecond_15_58495
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_14_33919 : group 14 33919 := equip (split (back 0 20375) (split (split (slow 72) (slow 72)) (back 0 163423))) (by decide) (by decide) (by decide +kernel)
theorem fSecond_13_9343 : group 13 9343 := pair fSecond_14_9343 fSecond_14_33919
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_21631 : group 17 21631 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_218239 : group 17 218239 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_21631 : group 16 21631 := pair fSecond_17_21631 fSecond_17_218239
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_119935 : group 16 119935 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_21631 : group 15 21631 := pair fSecond_16_21631 fSecond_16_119935
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_70783 : group 16 70783 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_169087 : group 16 169087 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_70783 : group 15 70783 := pair fSecond_16_70783 fSecond_16_169087
theorem fSecond_14_21631 : group 14 21631 := pair fSecond_15_21631 fSecond_15_70783
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_46207 : group 16 46207 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_144511 : group 16 144511 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_46207 : group 15 46207 := pair fSecond_16_46207 fSecond_16_144511
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_95359 : group 15 95359 := equip (split (back 0 85921) (split (slow 72) (slow 72))) (by decide) (by decide) (by decide +kernel)
theorem fSecond_14_46207 : group 14 46207 := pair fSecond_15_46207 fSecond_15_95359
theorem fSecond_13_21631 : group 13 21631 := pair fSecond_14_21631 fSecond_14_46207
theorem fSecond_12_9343 : group 12 9343 := pair fSecond_13_9343 fSecond_13_21631
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_1663 : group 16 1663 := equip (split (back 1 1499) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_99967 : group 16 99967 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_1663 : group 15 1663 := pair fSecond_16_1663 fSecond_16_99967
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_50815 : group 16 50815 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_149119 : group 17 149119 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_345727 : group 17 345727 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_149119 : group 16 149119 := pair fSecond_17_149119 fSecond_17_345727
theorem fSecond_15_50815 : group 15 50815 := pair fSecond_16_50815 fSecond_16_149119
theorem fSecond_14_1663 : group 14 1663 := pair fSecond_15_1663 fSecond_15_50815
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_26239 : group 17 26239 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_222847 : group 17 222847 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_26239 : group 16 26239 := pair fSecond_17_26239 fSecond_17_222847
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_124543 : group 16 124543 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_26239 : group 15 26239 := pair fSecond_16_26239 fSecond_16_124543
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_75391 : group 17 75391 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_271999 : group 17 271999 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_75391 : group 16 75391 := pair fSecond_17_75391 fSecond_17_271999
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_173695 : group 17 173695 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_370303 : group 17 370303 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_173695 : group 16 173695 := pair fSecond_17_173695 fSecond_17_370303
theorem fSecond_15_75391 : group 15 75391 := pair fSecond_16_75391 fSecond_16_173695
theorem fSecond_14_26239 : group 14 26239 := pair fSecond_15_26239 fSecond_15_75391
theorem fSecond_13_1663 : group 13 1663 := pair fSecond_14_1663 fSecond_14_26239
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_13951 : group 15 13951 := equip (split (back 0 12571) (split (slow 72) (slow 72))) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_63103 : group 16 63103 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_161407 : group 16 161407 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_63103 : group 15 63103 := pair fSecond_16_63103 fSecond_16_161407
theorem fSecond_14_13951 : group 14 13951 := pair fSecond_15_13951 fSecond_15_63103
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_38527 : group 16 38527 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_136831 : group 17 136831 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_333439 : group 17 333439 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_136831 : group 16 136831 := pair fSecond_17_136831 fSecond_17_333439
theorem fSecond_15_38527 : group 15 38527 := pair fSecond_16_38527 fSecond_16_136831
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_87679 : group 16 87679 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_185983 : group 16 185983 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_87679 : group 15 87679 := pair fSecond_16_87679 fSecond_16_185983
theorem fSecond_14_38527 : group 14 38527 := pair fSecond_15_38527 fSecond_15_87679
theorem fSecond_13_13951 : group 13 13951 := pair fSecond_14_13951 fSecond_14_38527
theorem fSecond_12_1663 : group 12 1663 := pair fSecond_13_1663 fSecond_13_13951
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_7807 : group 16 7807 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_106111 : group 16 106111 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_7807 : group 15 7807 := pair fSecond_16_7807 fSecond_16_106111
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_56959 : group 17 56959 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_253567 : group 17 253567 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_56959 : group 16 56959 := pair fSecond_17_56959 fSecond_17_253567
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_155263 : group 16 155263 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_56959 : group 15 56959 := pair fSecond_16_56959 fSecond_16_155263
theorem fSecond_14_7807 : group 14 7807 := pair fSecond_15_7807 fSecond_15_56959
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_32383 : group 16 32383 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_130687 : group 17 130687 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_327295 : group 17 327295 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_130687 : group 16 130687 := pair fSecond_17_130687 fSecond_17_327295
theorem fSecond_15_32383 : group 15 32383 := pair fSecond_16_32383 fSecond_16_130687
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_81535 : group 17 81535 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_278143 : group 17 278143 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_81535 : group 16 81535 := pair fSecond_17_81535 fSecond_17_278143
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_179839 : group 17 179839 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_376447 : group 17 376447 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_179839 : group 16 179839 := pair fSecond_17_179839 fSecond_17_376447
theorem fSecond_15_81535 : group 15 81535 := pair fSecond_16_81535 fSecond_16_179839
theorem fSecond_14_32383 : group 14 32383 := pair fSecond_15_32383 fSecond_15_81535
theorem fSecond_13_7807 : group 13 7807 := pair fSecond_14_7807 fSecond_14_32383
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_20095 : group 17 20095 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_216703 : group 17 216703 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_20095 : group 16 20095 := pair fSecond_17_20095 fSecond_17_216703
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_118399 : group 17 118399 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_315007 : group 17 315007 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_118399 : group 16 118399 := pair fSecond_17_118399 fSecond_17_315007
theorem fSecond_15_20095 : group 15 20095 := pair fSecond_16_20095 fSecond_16_118399
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_69247 : group 17 69247 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_265855 : group 17 265855 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_69247 : group 16 69247 := pair fSecond_17_69247 fSecond_17_265855
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_167551 : group 16 167551 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_69247 : group 15 69247 := pair fSecond_16_69247 fSecond_16_167551
theorem fSecond_14_20095 : group 14 20095 := pair fSecond_15_20095 fSecond_15_69247
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_44671 : group 17 44671 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_241279 : group 17 241279 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_44671 : group 16 44671 := pair fSecond_17_44671 fSecond_17_241279
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_142975 : group 17 142975 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_339583 : group 17 339583 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_142975 : group 16 142975 := pair fSecond_17_142975 fSecond_17_339583
theorem fSecond_15_44671 : group 15 44671 := pair fSecond_16_44671 fSecond_16_142975
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_93823 : group 17 93823 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_290431 : group 17 290431 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_93823 : group 16 93823 := pair fSecond_17_93823 fSecond_17_290431
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_192127 : group 17 192127 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_388735 : group 17 388735 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_192127 : group 16 192127 := pair fSecond_17_192127 fSecond_17_388735
theorem fSecond_15_93823 : group 15 93823 := pair fSecond_16_93823 fSecond_16_192127
theorem fSecond_14_44671 : group 14 44671 := pair fSecond_15_44671 fSecond_15_93823
theorem fSecond_13_20095 : group 13 20095 := pair fSecond_14_20095 fSecond_14_44671
theorem fSecond_12_7807 : group 12 7807 := pair fSecond_13_7807 fSecond_13_20095
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_4735 : group 16 4735 := equip (split (back 1 4267) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_103039 : group 16 103039 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_4735 : group 15 4735 := pair fSecond_16_4735 fSecond_16_103039
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_53887 : group 15 53887 := equip (split (back 0 48554) (split (slow 72) (slow 72))) (by decide) (by decide) (by decide +kernel)
theorem fSecond_14_4735 : group 14 4735 := pair fSecond_15_4735 fSecond_15_53887
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_29311 : group 16 29311 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_127615 : group 16 127615 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_29311 : group 15 29311 := pair fSecond_16_29311 fSecond_16_127615
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_78463 : group 16 78463 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_176767 : group 17 176767 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_373375 : group 17 373375 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_176767 : group 16 176767 := pair fSecond_17_176767 fSecond_17_373375
theorem fSecond_15_78463 : group 15 78463 := pair fSecond_16_78463 fSecond_16_176767
theorem fSecond_14_29311 : group 14 29311 := pair fSecond_15_29311 fSecond_15_78463
theorem fSecond_13_4735 : group 13 4735 := pair fSecond_14_4735 fSecond_14_29311
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_17023 : group 17 17023 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_213631 : group 17 213631 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_17023 : group 16 17023 := pair fSecond_17_17023 fSecond_17_213631
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_115327 : group 17 115327 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_311935 : group 17 311935 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_115327 : group 16 115327 := pair fSecond_17_115327 fSecond_17_311935
theorem fSecond_15_17023 : group 15 17023 := pair fSecond_16_17023 fSecond_16_115327
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_66175 : group 17 66175 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_262783 : group 17 262783 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_66175 : group 16 66175 := pair fSecond_17_66175 fSecond_17_262783
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_164479 : group 16 164479 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_66175 : group 15 66175 := pair fSecond_16_66175 fSecond_16_164479
theorem fSecond_14_17023 : group 14 17023 := pair fSecond_15_17023 fSecond_15_66175
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_41599 : group 16 41599 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_139903 : group 16 139903 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_41599 : group 15 41599 := pair fSecond_16_41599 fSecond_16_139903
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_90751 : group 16 90751 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_189055 : group 17 189055 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_385663 : group 17 385663 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_189055 : group 16 189055 := pair fSecond_17_189055 fSecond_17_385663
theorem fSecond_15_90751 : group 15 90751 := pair fSecond_16_90751 fSecond_16_189055
theorem fSecond_14_41599 : group 14 41599 := pair fSecond_15_41599 fSecond_15_90751
theorem fSecond_13_17023 : group 13 17023 := pair fSecond_14_17023 fSecond_14_41599
theorem fSecond_12_4735 : group 12 4735 := pair fSecond_13_4735 fSecond_13_17023
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_10879 : group 16 10879 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_109183 : group 16 109183 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_10879 : group 15 10879 := pair fSecond_16_10879 fSecond_16_109183
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_60031 : group 17 60031 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_256639 : group 17 256639 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_60031 : group 16 60031 := pair fSecond_17_60031 fSecond_17_256639
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_158335 : group 16 158335 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_60031 : group 15 60031 := pair fSecond_16_60031 fSecond_16_158335
theorem fSecond_14_10879 : group 14 10879 := pair fSecond_15_10879 fSecond_15_60031
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_35455 : group 15 35455 := equip (split (split (slow 72) (slow 72)) (back 0 120520)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_84607 : group 16 84607 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_182911 : group 16 182911 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_84607 : group 15 84607 := pair fSecond_16_84607 fSecond_16_182911
theorem fSecond_14_35455 : group 14 35455 := pair fSecond_15_35455 fSecond_15_84607
theorem fSecond_13_10879 : group 13 10879 := pair fSecond_14_10879 fSecond_14_35455
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_14_23167 : group 14 23167 := equip (split (split (back 0 20875) (split (slow 72) (slow 72))) (back 0 43441)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_47743 : group 16 47743 := equip (split (slow 72) (back 1 220165)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_146047 : group 16 146047 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_47743 : group 15 47743 := pair fSecond_16_47743 fSecond_16_146047
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_96895 : group 15 96895 := equip (split (back 0 87305) (split (slow 72) (slow 72))) (by decide) (by decide) (by decide +kernel)
theorem fSecond_14_47743 : group 14 47743 := pair fSecond_15_47743 fSecond_15_96895
theorem fSecond_13_23167 : group 13 23167 := pair fSecond_14_23167 fSecond_14_47743
theorem fSecond_12_10879 : group 12 10879 := pair fSecond_13_10879 fSecond_13_23167
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_9_895 : group 9 895 := equip (back 7 671) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_511 : group 16 511 := equip (split (back 1 461) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_98815 : group 16 98815 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_511 : group 15 511 := pair fSecond_16_511 fSecond_16_98815
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_49663 : group 16 49663 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_147967 : group 17 147967 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_344575 : group 17 344575 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_147967 : group 16 147967 := pair fSecond_17_147967 fSecond_17_344575
theorem fSecond_15_49663 : group 15 49663 := pair fSecond_16_49663 fSecond_16_147967
theorem fSecond_14_511 : group 14 511 := pair fSecond_15_511 fSecond_15_49663
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_25087 : group 17 25087 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_221695 : group 17 221695 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_25087 : group 16 25087 := pair fSecond_17_25087 fSecond_17_221695
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_123391 : group 16 123391 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_25087 : group 15 25087 := pair fSecond_16_25087 fSecond_16_123391
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_74239 : group 17 74239 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_270847 : group 17 270847 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_74239 : group 16 74239 := pair fSecond_17_74239 fSecond_17_270847
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_172543 : group 17 172543 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_369151 : group 17 369151 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_172543 : group 16 172543 := pair fSecond_17_172543 fSecond_17_369151
theorem fSecond_15_74239 : group 15 74239 := pair fSecond_16_74239 fSecond_16_172543
theorem fSecond_14_25087 : group 14 25087 := pair fSecond_15_25087 fSecond_15_74239
theorem fSecond_13_511 : group 13 511 := pair fSecond_14_511 fSecond_14_25087
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_12799 : group 15 12799 := equip (split (back 0 11533) (split (slow 72) (slow 72))) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_61951 : group 16 61951 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_160255 : group 16 160255 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_61951 : group 15 61951 := pair fSecond_16_61951 fSecond_16_160255
theorem fSecond_14_12799 : group 14 12799 := pair fSecond_15_12799 fSecond_15_61951
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_37375 : group 16 37375 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_135679 : group 17 135679 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_332287 : group 17 332287 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_135679 : group 16 135679 := pair fSecond_17_135679 fSecond_17_332287
theorem fSecond_15_37375 : group 15 37375 := pair fSecond_16_37375 fSecond_16_135679
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_86527 : group 16 86527 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_184831 : group 16 184831 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_86527 : group 15 86527 := pair fSecond_16_86527 fSecond_16_184831
theorem fSecond_14_37375 : group 14 37375 := pair fSecond_15_37375 fSecond_15_86527
theorem fSecond_13_12799 : group 13 12799 := pair fSecond_14_12799 fSecond_14_37375
theorem fSecond_12_511 : group 12 511 := pair fSecond_13_511 fSecond_13_12799
end FirstStops.Gate.UnitSecond
end

-- UnitSecondGroup8
section
namespace FirstStops.Gate.UnitSecond
open Book
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_6655 : group 16 6655 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_104959 : group 16 104959 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_6655 : group 15 6655 := pair fSecond_16_6655 fSecond_16_104959
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_55807 : group 17 55807 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_252415 : group 17 252415 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_55807 : group 16 55807 := pair fSecond_17_55807 fSecond_17_252415
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_154111 : group 16 154111 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_55807 : group 15 55807 := pair fSecond_16_55807 fSecond_16_154111
theorem fSecond_14_6655 : group 14 6655 := pair fSecond_15_6655 fSecond_15_55807
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_31231 : group 16 31231 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_129535 : group 17 129535 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_326143 : group 17 326143 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_129535 : group 16 129535 := pair fSecond_17_129535 fSecond_17_326143
theorem fSecond_15_31231 : group 15 31231 := pair fSecond_16_31231 fSecond_16_129535
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_80383 : group 17 80383 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_276991 : group 17 276991 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_80383 : group 16 80383 := pair fSecond_17_80383 fSecond_17_276991
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_178687 : group 17 178687 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_375295 : group 17 375295 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_178687 : group 16 178687 := pair fSecond_17_178687 fSecond_17_375295
theorem fSecond_15_80383 : group 15 80383 := pair fSecond_16_80383 fSecond_16_178687
theorem fSecond_14_31231 : group 14 31231 := pair fSecond_15_31231 fSecond_15_80383
theorem fSecond_13_6655 : group 13 6655 := pair fSecond_14_6655 fSecond_14_31231
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_18943 : group 17 18943 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_215551 : group 17 215551 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_18943 : group 16 18943 := pair fSecond_17_18943 fSecond_17_215551
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_117247 : group 17 117247 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_313855 : group 17 313855 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_117247 : group 16 117247 := pair fSecond_17_117247 fSecond_17_313855
theorem fSecond_15_18943 : group 15 18943 := pair fSecond_16_18943 fSecond_16_117247
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_68095 : group 17 68095 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_264703 : group 17 264703 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_68095 : group 16 68095 := pair fSecond_17_68095 fSecond_17_264703
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_166399 : group 16 166399 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_68095 : group 15 68095 := pair fSecond_16_68095 fSecond_16_166399
theorem fSecond_14_18943 : group 14 18943 := pair fSecond_15_18943 fSecond_15_68095
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_43519 : group 17 43519 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_240127 : group 17 240127 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_43519 : group 16 43519 := pair fSecond_17_43519 fSecond_17_240127
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_141823 : group 17 141823 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_338431 : group 17 338431 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_141823 : group 16 141823 := pair fSecond_17_141823 fSecond_17_338431
theorem fSecond_15_43519 : group 15 43519 := pair fSecond_16_43519 fSecond_16_141823
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_92671 : group 17 92671 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_289279 : group 17 289279 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_92671 : group 16 92671 := pair fSecond_17_92671 fSecond_17_289279
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_190975 : group 17 190975 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_387583 : group 17 387583 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_190975 : group 16 190975 := pair fSecond_17_190975 fSecond_17_387583
theorem fSecond_15_92671 : group 15 92671 := pair fSecond_16_92671 fSecond_16_190975
theorem fSecond_14_43519 : group 14 43519 := pair fSecond_15_43519 fSecond_15_92671
theorem fSecond_13_18943 : group 13 18943 := pair fSecond_14_18943 fSecond_14_43519
theorem fSecond_12_6655 : group 12 6655 := pair fSecond_13_6655 fSecond_13_18943
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_11_3583 : group 11 3583 := equip (back 9 2687) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_2047 : group 17 2047 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_198655 : group 17 198655 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_2047 : group 16 2047 := pair fSecond_17_2047 fSecond_17_198655
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_100351 : group 16 100351 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_2047 : group 15 2047 := pair fSecond_16_2047 fSecond_16_100351
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_51199 : group 17 51199 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_247807 : group 17 247807 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_51199 : group 16 51199 := pair fSecond_17_51199 fSecond_17_247807
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_149503 : group 17 149503 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_346111 : group 17 346111 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_149503 : group 16 149503 := pair fSecond_17_149503 fSecond_17_346111
theorem fSecond_15_51199 : group 15 51199 := pair fSecond_16_51199 fSecond_16_149503
theorem fSecond_14_2047 : group 14 2047 := pair fSecond_15_2047 fSecond_15_51199
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_26623 : group 17 26623 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_223231 : group 17 223231 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_26623 : group 16 26623 := pair fSecond_17_26623 fSecond_17_223231
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_124927 : group 17 124927 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_321535 : group 17 321535 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_124927 : group 16 124927 := pair fSecond_17_124927 fSecond_17_321535
theorem fSecond_15_26623 : group 15 26623 := pair fSecond_16_26623 fSecond_16_124927
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_75775 : group 17 75775 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_272383 : group 17 272383 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_75775 : group 16 75775 := pair fSecond_17_75775 fSecond_17_272383
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_174079 : group 17 174079 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_370687 : group 17 370687 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_174079 : group 16 174079 := pair fSecond_17_174079 fSecond_17_370687
theorem fSecond_15_75775 : group 15 75775 := pair fSecond_16_75775 fSecond_16_174079
theorem fSecond_14_26623 : group 14 26623 := pair fSecond_15_26623 fSecond_15_75775
theorem fSecond_13_2047 : group 13 2047 := pair fSecond_14_2047 fSecond_14_26623
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_13_14335 : group 13 14335 := equip (back 11 10751) (by decide) (by decide) (by decide +kernel)
theorem fSecond_12_2047 : group 12 2047 := pair fSecond_13_2047 fSecond_13_14335
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_8191 : group 17 8191 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_204799 : group 17 204799 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_8191 : group 16 8191 := pair fSecond_17_8191 fSecond_17_204799
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_106495 : group 17 106495 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_303103 : group 17 303103 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_106495 : group 16 106495 := pair fSecond_17_106495 fSecond_17_303103
theorem fSecond_15_8191 : group 15 8191 := pair fSecond_16_8191 fSecond_16_106495
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_57343 : group 15 57343 := equip (back 13 43007) (by decide) (by decide) (by decide +kernel)
theorem fSecond_14_8191 : group 14 8191 := pair fSecond_15_8191 fSecond_15_57343
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_32767 : group 16 32767 := equip (split (slow 72) (back 15 172031)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_131071 : group 17 131071 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_327679 : group 17 327679 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_131071 : group 16 131071 := pair fSecond_17_131071 fSecond_17_327679
theorem fSecond_15_32767 : group 15 32767 := pair fSecond_16_32767 fSecond_16_131071
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_81919 : group 16 81919 := equip (back 14 61439) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_180223 : group 17 180223 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_376831 : group 17 376831 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_180223 : group 16 180223 := pair fSecond_17_180223 fSecond_17_376831
theorem fSecond_15_81919 : group 15 81919 := pair fSecond_16_81919 fSecond_16_180223
theorem fSecond_14_32767 : group 14 32767 := pair fSecond_15_32767 fSecond_15_81919
theorem fSecond_13_8191 : group 13 8191 := pair fSecond_14_8191 fSecond_14_32767
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_14_20479 : group 14 20479 := equip (back 12 15359) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_45055 : group 17 45055 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_241663 : group 17 241663 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_45055 : group 16 45055 := pair fSecond_17_45055 fSecond_17_241663
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_143359 : group 17 143359 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_339967 : group 17 339967 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_143359 : group 16 143359 := pair fSecond_17_143359 fSecond_17_339967
theorem fSecond_15_45055 : group 15 45055 := pair fSecond_16_45055 fSecond_16_143359
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_94207 : group 17 94207 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_290815 : group 17 290815 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_94207 : group 16 94207 := pair fSecond_17_94207 fSecond_17_290815
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_192511 : group 17 192511 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_389119 : group 17 389119 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_192511 : group 16 192511 := pair fSecond_17_192511 fSecond_17_389119
theorem fSecond_15_94207 : group 15 94207 := pair fSecond_16_94207 fSecond_16_192511
theorem fSecond_14_45055 : group 14 45055 := pair fSecond_15_45055 fSecond_15_94207
theorem fSecond_13_20479 : group 13 20479 := pair fSecond_14_20479 fSecond_14_45055
theorem fSecond_12_8191 : group 12 8191 := pair fSecond_13_8191 fSecond_13_20479
theorem fSecond_11_2047 : group 11 2047 := pair fSecond_12_2047 fSecond_12_8191
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_12_5119 : group 12 5119 := equip (back 10 3839) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_11263 : group 17 11263 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_207871 : group 17 207871 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_11263 : group 16 11263 := pair fSecond_17_11263 fSecond_17_207871
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_109567 : group 16 109567 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_11263 : group 15 11263 := pair fSecond_16_11263 fSecond_16_109567
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_60415 : group 17 60415 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_257023 : group 17 257023 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_60415 : group 16 60415 := pair fSecond_17_60415 fSecond_17_257023
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_158719 : group 17 158719 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_355327 : group 17 355327 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_158719 : group 16 158719 := pair fSecond_17_158719 fSecond_17_355327
theorem fSecond_15_60415 : group 15 60415 := pair fSecond_16_60415 fSecond_16_158719
theorem fSecond_14_11263 : group 14 11263 := pair fSecond_15_11263 fSecond_15_60415
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_35839 : group 16 35839 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_134143 : group 17 134143 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_330751 : group 17 330751 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_134143 : group 16 134143 := pair fSecond_17_134143 fSecond_17_330751
theorem fSecond_15_35839 : group 15 35839 := pair fSecond_16_35839 fSecond_16_134143
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_84991 : group 16 84991 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_183295 : group 16 183295 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_84991 : group 15 84991 := pair fSecond_16_84991 fSecond_16_183295
theorem fSecond_14_35839 : group 14 35839 := pair fSecond_15_35839 fSecond_15_84991
theorem fSecond_13_11263 : group 13 11263 := pair fSecond_14_11263 fSecond_14_35839
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_23551 : group 17 23551 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_220159 : group 17 220159 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_23551 : group 16 23551 := pair fSecond_17_23551 fSecond_17_220159
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_121855 : group 17 121855 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_318463 : group 17 318463 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_121855 : group 16 121855 := pair fSecond_17_121855 fSecond_17_318463
theorem fSecond_15_23551 : group 15 23551 := pair fSecond_16_23551 fSecond_16_121855
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_72703 : group 17 72703 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_269311 : group 17 269311 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_72703 : group 16 72703 := pair fSecond_17_72703 fSecond_17_269311
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_171007 : group 17 171007 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_367615 : group 17 367615 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_171007 : group 16 171007 := pair fSecond_17_171007 fSecond_17_367615
theorem fSecond_15_72703 : group 15 72703 := pair fSecond_16_72703 fSecond_16_171007
theorem fSecond_14_23551 : group 14 23551 := pair fSecond_15_23551 fSecond_15_72703
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_48127 : group 16 48127 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_146431 : group 17 146431 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_343039 : group 17 343039 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_146431 : group 16 146431 := pair fSecond_17_146431 fSecond_17_343039
theorem fSecond_15_48127 : group 15 48127 := pair fSecond_16_48127 fSecond_16_146431
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_97279 : group 17 97279 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_293887 : group 17 293887 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_97279 : group 16 97279 := pair fSecond_17_97279 fSecond_17_293887
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_195583 : group 17 195583 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_392191 : group 17 392191 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_195583 : group 16 195583 := pair fSecond_17_195583 fSecond_17_392191
theorem fSecond_15_97279 : group 15 97279 := pair fSecond_16_97279 fSecond_16_195583
theorem fSecond_14_48127 : group 14 48127 := pair fSecond_15_48127 fSecond_15_97279
theorem fSecond_13_23551 : group 13 23551 := pair fSecond_14_23551 fSecond_14_48127
theorem fSecond_12_11263 : group 12 11263 := pair fSecond_13_11263 fSecond_13_23551
theorem fSecond_11_5119 : group 11 5119 := pair fSecond_12_5119 fSecond_12_11263
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_10_1279 : group 10 1279 := equip (back 8 959) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_14_2815 : group 14 2815 := equip (back 1 2255) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_27391 : group 16 27391 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_125695 : group 16 125695 := equip (split (slow 72) (back 1 290401)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_27391 : group 15 27391 := pair fSecond_16_27391 fSecond_16_125695
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_76543 : group 15 76543 := equip (split (split (slow 72) (slow 72)) (back 0 157541)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_14_27391 : group 14 27391 := pair fSecond_15_27391 fSecond_15_76543
theorem fSecond_13_2815 : group 13 2815 := pair fSecond_14_2815 fSecond_14_27391
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_15103 : group 15 15103 := equip (split (back 0 13609) (split (slow 72) (slow 72))) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_64255 : group 16 64255 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_162559 : group 16 162559 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_64255 : group 15 64255 := pair fSecond_16_64255 fSecond_16_162559
theorem fSecond_14_15103 : group 14 15103 := pair fSecond_15_15103 fSecond_15_64255
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_39679 : group 16 39679 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_137983 : group 17 137983 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_334591 : group 17 334591 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_137983 : group 16 137983 := pair fSecond_17_137983 fSecond_17_334591
theorem fSecond_15_39679 : group 15 39679 := pair fSecond_16_39679 fSecond_16_137983
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_88831 : group 16 88831 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_187135 : group 16 187135 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_88831 : group 15 88831 := pair fSecond_16_88831 fSecond_16_187135
theorem fSecond_14_39679 : group 14 39679 := pair fSecond_15_39679 fSecond_15_88831
theorem fSecond_13_15103 : group 13 15103 := pair fSecond_14_15103 fSecond_14_39679
theorem fSecond_12_2815 : group 12 2815 := pair fSecond_13_2815 fSecond_13_15103
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_8959 : group 16 8959 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_107263 : group 16 107263 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_8959 : group 15 8959 := pair fSecond_16_8959 fSecond_16_107263
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_58111 : group 17 58111 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_254719 : group 17 254719 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_58111 : group 16 58111 := pair fSecond_17_58111 fSecond_17_254719
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_156415 : group 16 156415 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_58111 : group 15 58111 := pair fSecond_16_58111 fSecond_16_156415
theorem fSecond_14_8959 : group 14 8959 := pair fSecond_15_8959 fSecond_15_58111
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_33535 : group 15 33535 := equip (split (split (slow 72) (slow 72)) (back 0 118790)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_82687 : group 16 82687 := equip (split (back 1 74503) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_180991 : group 16 180991 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_82687 : group 15 82687 := pair fSecond_16_82687 fSecond_16_180991
theorem fSecond_14_33535 : group 14 33535 := pair fSecond_15_33535 fSecond_15_82687
theorem fSecond_13_8959 : group 13 8959 := pair fSecond_14_8959 fSecond_14_33535
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_21247 : group 16 21247 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_119551 : group 16 119551 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_21247 : group 15 21247 := pair fSecond_16_21247 fSecond_16_119551
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_70399 : group 17 70399 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_267007 : group 17 267007 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_70399 : group 16 70399 := pair fSecond_17_70399 fSecond_17_267007
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_168703 : group 16 168703 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_70399 : group 15 70399 := pair fSecond_16_70399 fSecond_16_168703
theorem fSecond_14_21247 : group 14 21247 := pair fSecond_15_21247 fSecond_15_70399
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_45823 : group 16 45823 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_144127 : group 17 144127 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_340735 : group 17 340735 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_144127 : group 16 144127 := pair fSecond_17_144127 fSecond_17_340735
theorem fSecond_15_45823 : group 15 45823 := pair fSecond_16_45823 fSecond_16_144127
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_94975 : group 17 94975 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_291583 : group 17 291583 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_94975 : group 16 94975 := pair fSecond_17_94975 fSecond_17_291583
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_193279 : group 17 193279 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_389887 : group 17 389887 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_193279 : group 16 193279 := pair fSecond_17_193279 fSecond_17_389887
theorem fSecond_15_94975 : group 15 94975 := pair fSecond_16_94975 fSecond_16_193279
theorem fSecond_14_45823 : group 14 45823 := pair fSecond_15_45823 fSecond_15_94975
theorem fSecond_13_21247 : group 13 21247 := pair fSecond_14_21247 fSecond_14_45823
theorem fSecond_12_8959 : group 12 8959 := pair fSecond_13_8959 fSecond_13_21247
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_5887 : group 16 5887 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_104191 : group 17 104191 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_300799 : group 17 300799 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_104191 : group 16 104191 := pair fSecond_17_104191 fSecond_17_300799
theorem fSecond_15_5887 : group 15 5887 := pair fSecond_16_5887 fSecond_16_104191
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_55039 : group 17 55039 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_251647 : group 17 251647 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_55039 : group 16 55039 := pair fSecond_17_55039 fSecond_17_251647
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_153343 : group 17 153343 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_349951 : group 17 349951 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_153343 : group 16 153343 := pair fSecond_17_153343 fSecond_17_349951
theorem fSecond_15_55039 : group 15 55039 := pair fSecond_16_55039 fSecond_16_153343
theorem fSecond_14_5887 : group 14 5887 := pair fSecond_15_5887 fSecond_15_55039
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_30463 : group 17 30463 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_227071 : group 17 227071 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_30463 : group 16 30463 := pair fSecond_17_30463 fSecond_17_227071
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_128767 : group 16 128767 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_30463 : group 15 30463 := pair fSecond_16_30463 fSecond_16_128767
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_79615 : group 16 79615 := equip (split (back 1 71735) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_177919 : group 16 177919 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_79615 : group 15 79615 := pair fSecond_16_79615 fSecond_16_177919
theorem fSecond_14_30463 : group 14 30463 := pair fSecond_15_30463 fSecond_15_79615
theorem fSecond_13_5887 : group 13 5887 := pair fSecond_14_5887 fSecond_14_30463
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_18175 : group 17 18175 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_214783 : group 17 214783 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_18175 : group 16 18175 := pair fSecond_17_18175 fSecond_17_214783
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_116479 : group 16 116479 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_18175 : group 15 18175 := pair fSecond_16_18175 fSecond_16_116479
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_67327 : group 16 67327 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_165631 : group 16 165631 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_67327 : group 15 67327 := pair fSecond_16_67327 fSecond_16_165631
theorem fSecond_14_18175 : group 14 18175 := pair fSecond_15_18175 fSecond_15_67327
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_42751 : group 16 42751 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_141055 : group 16 141055 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_42751 : group 15 42751 := pair fSecond_16_42751 fSecond_16_141055
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_91903 : group 15 91903 := equip (split (back 0 82807) (split (slow 72) (slow 72))) (by decide) (by decide) (by decide +kernel)
theorem fSecond_14_42751 : group 14 42751 := pair fSecond_15_42751 fSecond_15_91903
theorem fSecond_13_18175 : group 13 18175 := pair fSecond_14_18175 fSecond_14_42751
theorem fSecond_12_5887 : group 12 5887 := pair fSecond_13_5887 fSecond_13_18175
end FirstStops.Gate.UnitSecond
end
