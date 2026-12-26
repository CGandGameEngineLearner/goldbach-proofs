import Conjectures.Collatz.AdjacentHittingDifferences.Lanes

-- UnitSecondGroup27
section
namespace FirstStops.Gate.UnitSecond
open Book
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_1007 : group 16 1007 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_99311 : group 16 99311 := equip (split (slow 72) (back 1 266629)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_1007 : group 15 1007 := pair fSecond_16_1007 fSecond_16_99311
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_50159 : group 15 50159 := equip (split (split (slow 72) (slow 72)) (back 0 133769)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_14_1007 : group 14 1007 := pair fSecond_15_1007 fSecond_15_50159
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_14_25583 : group 14 25583 := equip (split (back 0 15368) (split (back 0 67339) (split (slow 72) (slow 72)))) (by decide) (by decide) (by decide +kernel)
theorem fSecond_13_1007 : group 13 1007 := pair fSecond_14_1007 fSecond_14_25583
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_13_13295 : group 13 13295 := equip (back 0 10649) (by decide) (by decide) (by decide +kernel)
theorem fSecond_12_1007 : group 12 1007 := pair fSecond_13_1007 fSecond_13_13295
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_7151 : group 15 7151 := equip (split (split (slow 72) (slow 72)) (back 0 95018)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_56303 : group 16 56303 := equip (split (back 1 50731) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_154607 : group 16 154607 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_56303 : group 15 56303 := pair fSecond_16_56303 fSecond_16_154607
theorem fSecond_14_7151 : group 14 7151 := pair fSecond_15_7151 fSecond_15_56303
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_14_31727 : group 14 31727 := equip (back 1 25411) (by decide) (by decide) (by decide +kernel)
theorem fSecond_13_7151 : group 13 7151 := pair fSecond_14_7151 fSecond_14_31727
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_19439 : group 16 19439 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_117743 : group 16 117743 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_19439 : group 15 19439 := pair fSecond_16_19439 fSecond_16_117743
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_68591 : group 17 68591 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_265199 : group 17 265199 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_68591 : group 16 68591 := pair fSecond_17_68591 fSecond_17_265199
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_166895 : group 16 166895 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_68591 : group 15 68591 := pair fSecond_16_68591 fSecond_16_166895
theorem fSecond_14_19439 : group 14 19439 := pair fSecond_15_19439 fSecond_15_68591
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_44015 : group 15 44015 := equip (split (split (slow 72) (slow 72)) (back 0 128233)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_93167 : group 16 93167 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_191471 : group 16 191471 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_93167 : group 15 93167 := pair fSecond_16_93167 fSecond_16_191471
theorem fSecond_14_44015 : group 14 44015 := pair fSecond_15_44015 fSecond_15_93167
theorem fSecond_13_19439 : group 13 19439 := pair fSecond_14_19439 fSecond_14_44015
theorem fSecond_12_7151 : group 12 7151 := pair fSecond_13_7151 fSecond_13_19439
theorem fSecond_11_1007 : group 11 1007 := pair fSecond_12_1007 fSecond_12_7151
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_13_4079 : group 13 4079 := equip (back 0 3268) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_16367 : group 15 16367 := equip (split (split (slow 72) (slow 72)) (back 0 103322)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_65519 : group 16 65519 := equip (split (back 1 59035) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_163823 : group 16 163823 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_65519 : group 15 65519 := pair fSecond_16_65519 fSecond_16_163823
theorem fSecond_14_16367 : group 14 16367 := pair fSecond_15_16367 fSecond_15_65519
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_14_40943 : group 14 40943 := equip (split (split (back 0 36892) (split (slow 72) (slow 72))) (back 0 54119)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_13_16367 : group 13 16367 := pair fSecond_14_16367 fSecond_14_40943
theorem fSecond_12_4079 : group 12 4079 := pair fSecond_13_4079 fSecond_13_16367
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_12_10223 : group 12 10223 := equip (back 0 5459) (by decide) (by decide) (by decide +kernel)
theorem fSecond_11_4079 : group 11 4079 := pair fSecond_12_4079 fSecond_12_10223
theorem fSecond_10_1007 : group 10 1007 := pair fSecond_11_1007 fSecond_11_4079
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_2543 : group 15 2543 := equip (split (split (slow 72) (slow 72)) (back 0 90866)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_51695 : group 16 51695 := equip (split (back 1 46579) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_149999 : group 16 149999 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_51695 : group 15 51695 := pair fSecond_16_51695 fSecond_16_149999
theorem fSecond_14_2543 : group 14 2543 := pair fSecond_15_2543 fSecond_15_51695
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_14_27119 : group 14 27119 := equip (split (split (back 0 24436) (split (slow 72) (slow 72))) (back 0 45815)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_13_2543 : group 13 2543 := pair fSecond_14_2543 fSecond_14_27119
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_14831 : group 16 14831 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_113135 : group 16 113135 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_14831 : group 15 14831 := pair fSecond_16_14831 fSecond_16_113135
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_63983 : group 17 63983 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_260591 : group 17 260591 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_63983 : group 16 63983 := pair fSecond_17_63983 fSecond_17_260591
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_162287 : group 16 162287 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_63983 : group 15 63983 := pair fSecond_16_63983 fSecond_16_162287
theorem fSecond_14_14831 : group 14 14831 := pair fSecond_15_14831 fSecond_15_63983
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_39407 : group 15 39407 := equip (split (split (slow 72) (slow 72)) (back 0 124081)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_88559 : group 16 88559 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_186863 : group 16 186863 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_88559 : group 15 88559 := pair fSecond_16_88559 fSecond_16_186863
theorem fSecond_14_39407 : group 14 39407 := pair fSecond_15_39407 fSecond_15_88559
theorem fSecond_13_14831 : group 13 14831 := pair fSecond_14_14831 fSecond_14_39407
theorem fSecond_12_2543 : group 12 2543 := pair fSecond_13_2543 fSecond_13_14831
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_8687 : group 16 8687 := equip (split (slow 72) (back 1 184975)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_106991 : group 16 106991 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_8687 : group 15 8687 := pair fSecond_16_8687 fSecond_16_106991
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_57839 : group 15 57839 := equip (split (back 0 52115) (split (slow 72) (slow 72))) (by decide) (by decide) (by decide +kernel)
theorem fSecond_14_8687 : group 14 8687 := pair fSecond_15_8687 fSecond_15_57839
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_33263 : group 16 33263 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_131567 : group 16 131567 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_33263 : group 15 33263 := pair fSecond_16_33263 fSecond_16_131567
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_82415 : group 16 82415 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_180719 : group 17 180719 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_377327 : group 17 377327 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_180719 : group 16 180719 := pair fSecond_17_180719 fSecond_17_377327
theorem fSecond_15_82415 : group 15 82415 := pair fSecond_16_82415 fSecond_16_180719
theorem fSecond_14_33263 : group 14 33263 := pair fSecond_15_33263 fSecond_15_82415
theorem fSecond_13_8687 : group 13 8687 := pair fSecond_14_8687 fSecond_14_33263
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_20975 : group 17 20975 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_217583 : group 17 217583 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_20975 : group 16 20975 := pair fSecond_17_20975 fSecond_17_217583
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_119279 : group 17 119279 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_315887 : group 17 315887 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_119279 : group 16 119279 := pair fSecond_17_119279 fSecond_17_315887
theorem fSecond_15_20975 : group 15 20975 := pair fSecond_16_20975 fSecond_16_119279
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_70127 : group 17 70127 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_266735 : group 17 266735 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_70127 : group 16 70127 := pair fSecond_17_70127 fSecond_17_266735
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_168431 : group 16 168431 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_70127 : group 15 70127 := pair fSecond_16_70127 fSecond_16_168431
theorem fSecond_14_20975 : group 14 20975 := pair fSecond_15_20975 fSecond_15_70127
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_45551 : group 16 45551 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_143855 : group 16 143855 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_45551 : group 15 45551 := pair fSecond_16_45551 fSecond_16_143855
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_94703 : group 16 94703 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_193007 : group 17 193007 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_389615 : group 17 389615 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_193007 : group 16 193007 := pair fSecond_17_193007 fSecond_17_389615
theorem fSecond_15_94703 : group 15 94703 := pair fSecond_16_94703 fSecond_16_193007
theorem fSecond_14_45551 : group 14 45551 := pair fSecond_15_45551 fSecond_15_94703
theorem fSecond_13_20975 : group 13 20975 := pair fSecond_14_20975 fSecond_14_45551
theorem fSecond_12_8687 : group 12 8687 := pair fSecond_13_8687 fSecond_13_20975
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_13_5615 : group 13 5615 := equip (back 0 4498) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_17903 : group 16 17903 := equip (split (slow 72) (back 1 193279)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_116207 : group 16 116207 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_17903 : group 15 17903 := pair fSecond_16_17903 fSecond_16_116207
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_67055 : group 15 67055 := equip (split (back 0 60419) (split (slow 72) (slow 72))) (by decide) (by decide) (by decide +kernel)
theorem fSecond_14_17903 : group 14 17903 := pair fSecond_15_17903 fSecond_15_67055
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_14_42479 : group 14 42479 := equip (split (back 0 25517) (split (split (slow 72) (slow 72)) (back 0 171136))) (by decide) (by decide) (by decide +kernel)
theorem fSecond_13_17903 : group 13 17903 := pair fSecond_14_17903 fSecond_14_42479
theorem fSecond_12_5615 : group 12 5615 := pair fSecond_13_5615 fSecond_13_17903
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_11759 : group 16 11759 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_110063 : group 16 110063 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_11759 : group 15 11759 := pair fSecond_16_11759 fSecond_16_110063
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_60911 : group 15 60911 := equip (split (back 0 54883) (split (slow 72) (slow 72))) (by decide) (by decide) (by decide +kernel)
theorem fSecond_14_11759 : group 14 11759 := pair fSecond_15_11759 fSecond_15_60911
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_36335 : group 16 36335 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_134639 : group 16 134639 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_36335 : group 15 36335 := pair fSecond_16_36335 fSecond_16_134639
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_85487 : group 16 85487 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_183791 : group 17 183791 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_380399 : group 17 380399 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_183791 : group 16 183791 := pair fSecond_17_183791 fSecond_17_380399
theorem fSecond_15_85487 : group 15 85487 := pair fSecond_16_85487 fSecond_16_183791
theorem fSecond_14_36335 : group 14 36335 := pair fSecond_15_36335 fSecond_15_85487
theorem fSecond_13_11759 : group 13 11759 := pair fSecond_14_11759 fSecond_14_36335
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_24047 : group 15 24047 := equip (split (back 0 21668) (split (slow 72) (slow 72))) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_73199 : group 16 73199 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_171503 : group 16 171503 := equip (split (slow 72) (back 1 331675)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_73199 : group 15 73199 := pair fSecond_16_73199 fSecond_16_171503
theorem fSecond_14_24047 : group 14 24047 := pair fSecond_15_24047 fSecond_15_73199
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_14_48623 : group 14 48623 := equip (split (split (split (slow 72) (slow 72)) (back 0 132385)) (back 0 58732)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_13_24047 : group 13 24047 := pair fSecond_14_24047 fSecond_14_48623
theorem fSecond_12_11759 : group 12 11759 := pair fSecond_13_11759 fSecond_13_24047
theorem fSecond_11_5615 : group 11 5615 := pair fSecond_12_5615 fSecond_12_11759
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_13_623 : group 13 623 := equip (back 0 500) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_12911 : group 15 12911 := equip (split (split (slow 72) (slow 72)) (back 0 100208)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_62063 : group 16 62063 := equip (split (back 1 55921) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_160367 : group 16 160367 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_62063 : group 15 62063 := pair fSecond_16_62063 fSecond_16_160367
theorem fSecond_14_12911 : group 14 12911 := pair fSecond_15_12911 fSecond_15_62063
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_14_37487 : group 14 37487 := equip (split (split (back 0 33778) (split (slow 72) (slow 72))) (back 0 52043)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_13_12911 : group 13 12911 := pair fSecond_14_12911 fSecond_14_37487
theorem fSecond_12_623 : group 12 623 := pair fSecond_13_623 fSecond_13_12911
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_6767 : group 15 6767 := equip (split (split (slow 72) (slow 72)) (back 0 94672)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_55919 : group 16 55919 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_154223 : group 16 154223 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_55919 : group 15 55919 := pair fSecond_16_55919 fSecond_16_154223
theorem fSecond_14_6767 : group 14 6767 := pair fSecond_15_6767 fSecond_15_55919
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_31343 : group 17 31343 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_227951 : group 17 227951 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_31343 : group 16 31343 := pair fSecond_17_31343 fSecond_17_227951
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_129647 : group 16 129647 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_31343 : group 15 31343 := pair fSecond_16_31343 fSecond_16_129647
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_80495 : group 16 80495 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_178799 : group 16 178799 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_80495 : group 15 80495 := pair fSecond_16_80495 fSecond_16_178799
theorem fSecond_14_31343 : group 14 31343 := pair fSecond_15_31343 fSecond_15_80495
theorem fSecond_13_6767 : group 13 6767 := pair fSecond_14_6767 fSecond_14_31343
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_19055 : group 16 19055 := equip (split (slow 72) (back 1 194317)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_117359 : group 16 117359 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_19055 : group 15 19055 := pair fSecond_16_19055 fSecond_16_117359
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_68207 : group 15 68207 := equip (split (back 0 61457) (split (slow 72) (slow 72))) (by decide) (by decide) (by decide +kernel)
theorem fSecond_14_19055 : group 14 19055 := pair fSecond_15_19055 fSecond_15_68207
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_14_43631 : group 14 43631 := equip (back 1 34945) (by decide) (by decide) (by decide +kernel)
theorem fSecond_13_19055 : group 13 19055 := pair fSecond_14_19055 fSecond_14_43631
theorem fSecond_12_6767 : group 12 6767 := pair fSecond_13_6767 fSecond_13_19055
theorem fSecond_11_623 : group 11 623 := pair fSecond_12_623 fSecond_12_6767
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_14_3695 : group 14 3695 := equip (split (split (back 0 3331) (split (slow 72) (slow 72))) (back 0 31745)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_28271 : group 16 28271 := equip (split (slow 72) (back 1 202621)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_126575 : group 16 126575 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_28271 : group 15 28271 := pair fSecond_16_28271 fSecond_16_126575
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_77423 : group 15 77423 := equip (split (back 0 69761) (split (slow 72) (slow 72))) (by decide) (by decide) (by decide +kernel)
theorem fSecond_14_28271 : group 14 28271 := pair fSecond_15_28271 fSecond_15_77423
theorem fSecond_13_3695 : group 13 3695 := pair fSecond_14_3695 fSecond_14_28271
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_13_15983 : group 13 15983 := equip (back 0 12802) (by decide) (by decide) (by decide +kernel)
theorem fSecond_12_3695 : group 12 3695 := pair fSecond_13_3695 fSecond_13_15983
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_12_9839 : group 12 9839 := equip (back 0 5254) (by decide) (by decide) (by decide +kernel)
theorem fSecond_11_3695 : group 11 3695 := pair fSecond_12_3695 fSecond_12_9839
theorem fSecond_10_623 : group 10 623 := pair fSecond_11_623 fSecond_11_3695
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_2159 : group 15 2159 := equip (split (split (slow 72) (slow 72)) (back 0 90520)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_51311 : group 16 51311 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_149615 : group 16 149615 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_51311 : group 15 51311 := pair fSecond_16_51311 fSecond_16_149615
theorem fSecond_14_2159 : group 14 2159 := pair fSecond_15_2159 fSecond_15_51311
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_26735 : group 17 26735 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_223343 : group 17 223343 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_26735 : group 16 26735 := pair fSecond_17_26735 fSecond_17_223343
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_125039 : group 16 125039 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_26735 : group 15 26735 := pair fSecond_16_26735 fSecond_16_125039
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_75887 : group 16 75887 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_174191 : group 16 174191 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_75887 : group 15 75887 := pair fSecond_16_75887 fSecond_16_174191
theorem fSecond_14_26735 : group 14 26735 := pair fSecond_15_26735 fSecond_15_75887
theorem fSecond_13_2159 : group 13 2159 := pair fSecond_14_2159 fSecond_14_26735
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_14447 : group 16 14447 := equip (split (slow 72) (back 1 190165)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_112751 : group 16 112751 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_14447 : group 15 14447 := pair fSecond_16_14447 fSecond_16_112751
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_63599 : group 15 63599 := equip (split (back 0 57305) (split (slow 72) (slow 72))) (by decide) (by decide) (by decide +kernel)
theorem fSecond_14_14447 : group 14 14447 := pair fSecond_15_14447 fSecond_15_63599
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_14_39023 : group 14 39023 := equip (split (back 0 23441) (split (split (slow 72) (slow 72)) (back 0 168022))) (by decide) (by decide) (by decide +kernel)
theorem fSecond_13_14447 : group 13 14447 := pair fSecond_14_14447 fSecond_14_39023
theorem fSecond_12_2159 : group 12 2159 := pair fSecond_13_2159 fSecond_13_14447
end FirstStops.Gate.UnitSecond
end

-- UnitSecondGroup28
section
namespace FirstStops.Gate.UnitSecond
open Book
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_8303 : group 16 8303 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_106607 : group 16 106607 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_8303 : group 15 8303 := pair fSecond_16_8303 fSecond_16_106607
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_57455 : group 16 57455 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_155759 : group 17 155759 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_352367 : group 17 352367 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_155759 : group 16 155759 := pair fSecond_17_155759 fSecond_17_352367
theorem fSecond_15_57455 : group 15 57455 := pair fSecond_16_57455 fSecond_16_155759
theorem fSecond_14_8303 : group 14 8303 := pair fSecond_15_8303 fSecond_15_57455
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_32879 : group 17 32879 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_229487 : group 17 229487 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_32879 : group 16 32879 := pair fSecond_17_32879 fSecond_17_229487
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_131183 : group 16 131183 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_32879 : group 15 32879 := pair fSecond_16_32879 fSecond_16_131183
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_82031 : group 17 82031 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_278639 : group 17 278639 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_82031 : group 16 82031 := pair fSecond_17_82031 fSecond_17_278639
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_180335 : group 17 180335 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_376943 : group 17 376943 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_180335 : group 16 180335 := pair fSecond_17_180335 fSecond_17_376943
theorem fSecond_15_82031 : group 15 82031 := pair fSecond_16_82031 fSecond_16_180335
theorem fSecond_14_32879 : group 14 32879 := pair fSecond_15_32879 fSecond_15_82031
theorem fSecond_13_8303 : group 13 8303 := pair fSecond_14_8303 fSecond_14_32879
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_20591 : group 15 20591 := equip (split (back 0 18554) (split (slow 72) (slow 72))) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_69743 : group 16 69743 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_168047 : group 16 168047 := equip (split (slow 72) (back 1 328561)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_69743 : group 15 69743 := pair fSecond_16_69743 fSecond_16_168047
theorem fSecond_14_20591 : group 14 20591 := pair fSecond_15_20591 fSecond_15_69743
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_45167 : group 16 45167 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_143471 : group 17 143471 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_340079 : group 17 340079 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_143471 : group 16 143471 := pair fSecond_17_143471 fSecond_17_340079
theorem fSecond_15_45167 : group 15 45167 := pair fSecond_16_45167 fSecond_16_143471
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_94319 : group 16 94319 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_192623 : group 16 192623 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_94319 : group 15 94319 := pair fSecond_16_94319 fSecond_16_192623
theorem fSecond_14_45167 : group 14 45167 := pair fSecond_15_45167 fSecond_15_94319
theorem fSecond_13_20591 : group 13 20591 := pair fSecond_14_20591 fSecond_14_45167
theorem fSecond_12_8303 : group 12 8303 := pair fSecond_13_8303 fSecond_13_20591
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_14_5231 : group 14 5231 := equip (split (back 0 3143) (split (split (slow 72) (slow 72)) (back 0 137575))) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_29807 : group 15 29807 := equip (split (back 0 26858) (split (slow 72) (slow 72))) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_78959 : group 16 78959 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_177263 : group 16 177263 := equip (split (slow 72) (back 1 336865)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_78959 : group 15 78959 := pair fSecond_16_78959 fSecond_16_177263
theorem fSecond_14_29807 : group 14 29807 := pair fSecond_15_29807 fSecond_15_78959
theorem fSecond_13_5231 : group 13 5231 := pair fSecond_14_5231 fSecond_14_29807
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_13_17519 : group 13 17519 := equip (back 0 14032) (by decide) (by decide) (by decide +kernel)
theorem fSecond_12_5231 : group 12 5231 := pair fSecond_13_5231 fSecond_13_17519
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_14_11375 : group 14 11375 := equip (split (split (split (slow 72) (slow 72)) (back 0 98824)) (back 0 36358)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_35951 : group 16 35951 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_134255 : group 16 134255 := equip (split (back 1 120967) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_35951 : group 15 35951 := pair fSecond_16_35951 fSecond_16_134255
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_85103 : group 15 85103 := equip (split (split (slow 72) (slow 72)) (back 0 165254)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_14_35951 : group 14 35951 := pair fSecond_15_35951 fSecond_15_85103
theorem fSecond_13_11375 : group 13 11375 := pair fSecond_14_11375 fSecond_14_35951
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_23663 : group 15 23663 := equip (split (back 0 21322) (split (slow 72) (slow 72))) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_72815 : group 16 72815 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_171119 : group 16 171119 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_72815 : group 15 72815 := pair fSecond_16_72815 fSecond_16_171119
theorem fSecond_14_23663 : group 14 23663 := pair fSecond_15_23663 fSecond_15_72815
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_48239 : group 16 48239 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_146543 : group 17 146543 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_343151 : group 17 343151 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_146543 : group 16 146543 := pair fSecond_17_146543 fSecond_17_343151
theorem fSecond_15_48239 : group 15 48239 := pair fSecond_16_48239 fSecond_16_146543
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_97391 : group 16 97391 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_195695 : group 16 195695 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_97391 : group 15 97391 := pair fSecond_16_97391 fSecond_16_195695
theorem fSecond_14_48239 : group 14 48239 := pair fSecond_15_48239 fSecond_15_97391
theorem fSecond_13_23663 : group 13 23663 := pair fSecond_14_23663 fSecond_14_48239
theorem fSecond_12_11375 : group 12 11375 := pair fSecond_13_11375 fSecond_13_23663
theorem fSecond_11_5231 : group 11 5231 := pair fSecond_12_5231 fSecond_12_11375
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_9_1391 : group 9 1391 := equip (back 1 1321) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_6_143 : group 6 143 := equip (back 1 121) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_7_95 : group 7 95 := equip (back 5 71) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_10_287 : group 10 287 := equip (back 0 205) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_12_1823 : group 12 1823 := equip (back 0 974) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_13_7967 : group 13 7967 := equip (back 0 6382) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_20255 : group 16 20255 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_118559 : group 16 118559 := equip (split (back 1 106825) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_20255 : group 15 20255 := pair fSecond_16_20255 fSecond_16_118559
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_69407 : group 15 69407 := equip (split (split (slow 72) (slow 72)) (back 0 151112)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_14_20255 : group 14 20255 := pair fSecond_15_20255 fSecond_15_69407
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_14_44831 : group 14 44831 := equip (split (back 0 26930) (split (back 0 84682) (split (slow 72) (slow 72)))) (by decide) (by decide) (by decide +kernel)
theorem fSecond_13_20255 : group 13 20255 := pair fSecond_14_20255 fSecond_14_44831
theorem fSecond_12_7967 : group 12 7967 := pair fSecond_13_7967 fSecond_13_20255
theorem fSecond_11_1823 : group 11 1823 := pair fSecond_12_1823 fSecond_12_7967
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_4895 : group 15 4895 := equip (split (back 0 4412) (split (slow 72) (slow 72))) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_54047 : group 16 54047 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_152351 : group 16 152351 := equip (split (slow 72) (back 1 314419)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_54047 : group 15 54047 := pair fSecond_16_54047 fSecond_16_152351
theorem fSecond_14_4895 : group 14 4895 := pair fSecond_15_4895 fSecond_15_54047
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_14_29471 : group 14 29471 := equip (split (split (split (slow 72) (slow 72)) (back 0 115129)) (back 0 47228)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_13_4895 : group 13 4895 := pair fSecond_14_4895 fSecond_14_29471
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_13_17183 : group 13 17183 := equip (back 0 13763) (by decide) (by decide) (by decide +kernel)
theorem fSecond_12_4895 : group 12 4895 := pair fSecond_13_4895 fSecond_13_17183
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_11039 : group 16 11039 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_109343 : group 16 109343 := equip (split (back 1 98521) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_11039 : group 15 11039 := pair fSecond_16_11039 fSecond_16_109343
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_60191 : group 15 60191 := equip (split (split (slow 72) (slow 72)) (back 0 142808)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_14_11039 : group 14 11039 := pair fSecond_15_11039 fSecond_15_60191
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_14_35615 : group 14 35615 := equip (back 1 28525) (by decide) (by decide) (by decide +kernel)
theorem fSecond_13_11039 : group 13 11039 := pair fSecond_14_11039 fSecond_14_35615
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_23327 : group 16 23327 := equip (split (slow 72) (back 7 156575)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_121631 : group 17 121631 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_318239 : group 17 318239 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_121631 : group 16 121631 := pair fSecond_17_121631 fSecond_17_318239
theorem fSecond_15_23327 : group 15 23327 := pair fSecond_16_23327 fSecond_16_121631
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_72479 : group 15 72479 := equip (split (split (slow 72) (slow 72)) (back 6 121583)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_14_23327 : group 14 23327 := pair fSecond_15_23327 fSecond_15_72479
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_47903 : group 16 47903 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_146207 : group 16 146207 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_47903 : group 15 47903 := pair fSecond_16_47903 fSecond_16_146207
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_97055 : group 15 97055 := equip (back 5 69095) (by decide) (by decide) (by decide +kernel)
theorem fSecond_14_47903 : group 14 47903 := pair fSecond_15_47903 fSecond_15_97055
theorem fSecond_13_23327 : group 13 23327 := pair fSecond_14_23327 fSecond_14_47903
theorem fSecond_12_11039 : group 12 11039 := pair fSecond_13_11039 fSecond_13_23327
theorem fSecond_11_4895 : group 11 4895 := pair fSecond_12_4895 fSecond_12_11039
theorem fSecond_10_1823 : group 10 1823 := pair fSecond_11_1823 fSecond_11_4895
theorem fSecond_9_287 : group 9 287 := pair fSecond_10_287 fSecond_10_1823
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_1055 : group 17 1055 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_197663 : group 17 197663 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_1055 : group 16 1055 := pair fSecond_17_1055 fSecond_17_197663
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_99359 : group 16 99359 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_1055 : group 15 1055 := pair fSecond_16_1055 fSecond_16_99359
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_50207 : group 17 50207 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_246815 : group 17 246815 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_50207 : group 16 50207 := pair fSecond_17_50207 fSecond_17_246815
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_148511 : group 17 148511 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_345119 : group 17 345119 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_148511 : group 16 148511 := pair fSecond_17_148511 fSecond_17_345119
theorem fSecond_15_50207 : group 15 50207 := pair fSecond_16_50207 fSecond_16_148511
theorem fSecond_14_1055 : group 14 1055 := pair fSecond_15_1055 fSecond_15_50207
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_25631 : group 16 25631 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_123935 : group 17 123935 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_320543 : group 17 320543 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_123935 : group 16 123935 := pair fSecond_17_123935 fSecond_17_320543
theorem fSecond_15_25631 : group 15 25631 := pair fSecond_16_25631 fSecond_16_123935
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_74783 : group 16 74783 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_173087 : group 16 173087 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_74783 : group 15 74783 := pair fSecond_16_74783 fSecond_16_173087
theorem fSecond_14_25631 : group 14 25631 := pair fSecond_15_25631 fSecond_15_74783
theorem fSecond_13_1055 : group 13 1055 := pair fSecond_14_1055 fSecond_14_25631
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_13343 : group 16 13343 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_111647 : group 17 111647 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_308255 : group 17 308255 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_111647 : group 16 111647 := pair fSecond_17_111647 fSecond_17_308255
theorem fSecond_15_13343 : group 15 13343 := pair fSecond_16_13343 fSecond_16_111647
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_62495 : group 16 62495 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_160799 : group 16 160799 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_62495 : group 15 62495 := pair fSecond_16_62495 fSecond_16_160799
theorem fSecond_14_13343 : group 14 13343 := pair fSecond_15_13343 fSecond_15_62495
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_37919 : group 16 37919 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_136223 : group 16 136223 := equip (split (slow 72) (back 1 299887)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_37919 : group 15 37919 := pair fSecond_16_37919 fSecond_16_136223
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_87071 : group 15 87071 := equip (split (split (slow 72) (slow 72)) (back 0 167027)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_14_37919 : group 14 37919 := pair fSecond_15_37919 fSecond_15_87071
theorem fSecond_13_13343 : group 13 13343 := pair fSecond_14_13343 fSecond_14_37919
theorem fSecond_12_1055 : group 12 1055 := pair fSecond_13_1055 fSecond_13_13343
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_14_7199 : group 14 7199 := equip (split (back 0 4325) (split (split (slow 72) (slow 72)) (back 0 139348))) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_31775 : group 15 31775 := equip (split (back 0 28631) (split (slow 72) (slow 72))) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_80927 : group 16 80927 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_179231 : group 16 179231 := equip (split (back 1 161491) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_80927 : group 15 80927 := pair fSecond_16_80927 fSecond_16_179231
theorem fSecond_14_31775 : group 14 31775 := pair fSecond_15_31775 fSecond_15_80927
theorem fSecond_13_7199 : group 13 7199 := pair fSecond_14_7199 fSecond_14_31775
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_19487 : group 16 19487 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_117791 : group 16 117791 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_19487 : group 15 19487 := pair fSecond_16_19487 fSecond_16_117791
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_68639 : group 15 68639 := equip (split (back 0 61846) (split (slow 72) (slow 72))) (by decide) (by decide) (by decide +kernel)
theorem fSecond_14_19487 : group 14 19487 := pair fSecond_15_19487 fSecond_15_68639
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_44063 : group 16 44063 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_142367 : group 16 142367 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_44063 : group 15 44063 := pair fSecond_16_44063 fSecond_16_142367
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_93215 : group 16 93215 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_191519 : group 17 191519 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_388127 : group 17 388127 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_191519 : group 16 191519 := pair fSecond_17_191519 fSecond_17_388127
theorem fSecond_15_93215 : group 15 93215 := pair fSecond_16_93215 fSecond_16_191519
theorem fSecond_14_44063 : group 14 44063 := pair fSecond_15_44063 fSecond_15_93215
theorem fSecond_13_19487 : group 13 19487 := pair fSecond_14_19487 fSecond_14_44063
theorem fSecond_12_7199 : group 12 7199 := pair fSecond_13_7199 fSecond_13_19487
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_4127 : group 16 4127 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_102431 : group 16 102431 := equip (split (back 1 92293) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_4127 : group 15 4127 := pair fSecond_16_4127 fSecond_16_102431
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_53279 : group 15 53279 := equip (split (split (slow 72) (slow 72)) (back 0 136580)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_14_4127 : group 14 4127 := pair fSecond_15_4127 fSecond_15_53279
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_14_28703 : group 14 28703 := equip (split (back 0 17242) (split (back 0 70150) (split (slow 72) (slow 72)))) (by decide) (by decide) (by decide +kernel)
theorem fSecond_13_4127 : group 13 4127 := pair fSecond_14_4127 fSecond_14_28703
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_16415 : group 16 16415 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_114719 : group 17 114719 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_311327 : group 17 311327 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_114719 : group 16 114719 := pair fSecond_17_114719 fSecond_17_311327
theorem fSecond_15_16415 : group 15 16415 := pair fSecond_16_16415 fSecond_16_114719
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_65567 : group 16 65567 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_163871 : group 16 163871 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_65567 : group 15 65567 := pair fSecond_16_65567 fSecond_16_163871
theorem fSecond_14_16415 : group 14 16415 := pair fSecond_15_16415 fSecond_15_65567
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_40991 : group 16 40991 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_139295 : group 16 139295 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_40991 : group 15 40991 := pair fSecond_16_40991 fSecond_16_139295
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_90143 : group 15 90143 := equip (split (split (slow 72) (slow 72)) (back 0 169795)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_14_40991 : group 14 40991 := pair fSecond_15_40991 fSecond_15_90143
theorem fSecond_13_16415 : group 13 16415 := pair fSecond_14_16415 fSecond_14_40991
theorem fSecond_12_4127 : group 12 4127 := pair fSecond_13_4127 fSecond_13_16415
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_13_10271 : group 13 10271 := equip (back 0 8227) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_14_22559 : group 14 22559 := equip (split (split (split (slow 72) (slow 72)) (back 0 108901)) (back 0 43076)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_47135 : group 16 47135 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_145439 : group 16 145439 := equip (split (slow 72) (back 1 308191)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_47135 : group 15 47135 := pair fSecond_16_47135 fSecond_16_145439
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_96287 : group 15 96287 := equip (split (split (slow 72) (slow 72)) (back 0 175331)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_14_47135 : group 14 47135 := pair fSecond_15_47135 fSecond_15_96287
theorem fSecond_13_22559 : group 13 22559 := pair fSecond_14_22559 fSecond_14_47135
theorem fSecond_12_10271 : group 12 10271 := pair fSecond_13_10271 fSecond_13_22559
theorem fSecond_11_4127 : group 11 4127 := pair fSecond_12_4127 fSecond_12_10271
end FirstStops.Gate.UnitSecond
end

-- UnitSecondGroup29
section
namespace FirstStops.Gate.UnitSecond
open Book
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_12_2591 : group 12 2591 := equip (back 0 1384) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_13_8735 : group 13 8735 := equip (back 0 6997) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_14_21023 : group 14 21023 := equip (split (back 0 12629) (split (split (slow 72) (slow 72)) (back 0 151804))) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_45599 : group 15 45599 := equip (split (back 0 41087) (split (slow 72) (slow 72))) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_94751 : group 16 94751 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_193055 : group 16 193055 := equip (split (back 1 173947) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_94751 : group 15 94751 := pair fSecond_16_94751 fSecond_16_193055
theorem fSecond_14_45599 : group 14 45599 := pair fSecond_15_45599 fSecond_15_94751
theorem fSecond_13_21023 : group 13 21023 := pair fSecond_14_21023 fSecond_14_45599
theorem fSecond_12_8735 : group 12 8735 := pair fSecond_13_8735 fSecond_13_21023
theorem fSecond_11_2591 : group 11 2591 := pair fSecond_12_2591 fSecond_12_8735
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_14_5663 : group 14 5663 := equip (split (split (back 0 5104) (split (slow 72) (slow 72))) (back 0 32927)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_30239 : group 16 30239 := equip (split (back 1 27247) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_128543 : group 16 128543 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_30239 : group 15 30239 := pair fSecond_16_30239 fSecond_16_128543
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_79391 : group 15 79391 := equip (split (back 0 71534) (split (slow 72) (slow 72))) (by decide) (by decide) (by decide +kernel)
theorem fSecond_14_30239 : group 14 30239 := pair fSecond_15_30239 fSecond_15_79391
theorem fSecond_13_5663 : group 13 5663 := pair fSecond_14_5663 fSecond_14_30239
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_13_17951 : group 13 17951 := equip (back 0 14378) (by decide) (by decide) (by decide +kernel)
theorem fSecond_12_5663 : group 12 5663 := pair fSecond_13_5663 fSecond_13_17951
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_14_11807 : group 14 11807 := equip (back 1 9457) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_36383 : group 15 36383 := equip (split (back 0 32783) (split (slow 72) (slow 72))) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_85535 : group 16 85535 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_183839 : group 16 183839 := equip (split (back 1 165643) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_85535 : group 15 85535 := pair fSecond_16_85535 fSecond_16_183839
theorem fSecond_14_36383 : group 14 36383 := pair fSecond_15_36383 fSecond_15_85535
theorem fSecond_13_11807 : group 13 11807 := pair fSecond_14_11807 fSecond_14_36383
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_24095 : group 16 24095 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_122399 : group 16 122399 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_24095 : group 15 24095 := pair fSecond_16_24095 fSecond_16_122399
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_73247 : group 15 73247 := equip (split (back 0 65998) (split (slow 72) (slow 72))) (by decide) (by decide) (by decide +kernel)
theorem fSecond_14_24095 : group 14 24095 := pair fSecond_15_24095 fSecond_15_73247
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_48671 : group 16 48671 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_146975 : group 16 146975 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_48671 : group 15 48671 := pair fSecond_16_48671 fSecond_16_146975
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_97823 : group 16 97823 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_196127 : group 17 196127 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_392735 : group 17 392735 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_196127 : group 16 196127 := pair fSecond_17_196127 fSecond_17_392735
theorem fSecond_15_97823 : group 15 97823 := pair fSecond_16_97823 fSecond_16_196127
theorem fSecond_14_48671 : group 14 48671 := pair fSecond_15_48671 fSecond_15_97823
theorem fSecond_13_24095 : group 13 24095 := pair fSecond_14_24095 fSecond_14_48671
theorem fSecond_12_11807 : group 12 11807 := pair fSecond_13_11807 fSecond_13_24095
theorem fSecond_11_5663 : group 11 5663 := pair fSecond_12_5663 fSecond_12_11807
theorem fSecond_10_2591 : group 10 2591 := pair fSecond_11_2591 fSecond_11_5663
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_671 : group 16 671 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_98975 : group 16 98975 := equip (split (back 1 89179) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_671 : group 15 671 := pair fSecond_16_671 fSecond_16_98975
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_49823 : group 15 49823 := equip (split (split (slow 72) (slow 72)) (back 0 133466)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_14_671 : group 14 671 := pair fSecond_15_671 fSecond_15_49823
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_14_25247 : group 14 25247 := equip (back 1 20221) (by decide) (by decide) (by decide +kernel)
theorem fSecond_13_671 : group 13 671 := pair fSecond_14_671 fSecond_14_25247
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_12959 : group 16 12959 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_111263 : group 17 111263 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_307871 : group 17 307871 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_111263 : group 16 111263 := pair fSecond_17_111263 fSecond_17_307871
theorem fSecond_15_12959 : group 15 12959 := pair fSecond_16_12959 fSecond_16_111263
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_62111 : group 16 62111 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_160415 : group 16 160415 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_62111 : group 15 62111 := pair fSecond_16_62111 fSecond_16_160415
theorem fSecond_14_12959 : group 14 12959 := pair fSecond_15_12959 fSecond_15_62111
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_37535 : group 16 37535 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_135839 : group 16 135839 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_37535 : group 15 37535 := pair fSecond_16_37535 fSecond_16_135839
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_86687 : group 15 86687 := equip (split (split (slow 72) (slow 72)) (back 0 166681)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_14_37535 : group 14 37535 := pair fSecond_15_37535 fSecond_15_86687
theorem fSecond_13_12959 : group 13 12959 := pair fSecond_14_12959 fSecond_14_37535
theorem fSecond_12_671 : group 12 671 := pair fSecond_13_671 fSecond_13_12959
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_13_6815 : group 13 6815 := equip (back 0 5459) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_14_19103 : group 14 19103 := equip (split (split (split (slow 72) (slow 72)) (back 0 105787)) (back 0 41000)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_43679 : group 16 43679 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_141983 : group 16 141983 := equip (split (slow 72) (back 1 305077)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_43679 : group 15 43679 := pair fSecond_16_43679 fSecond_16_141983
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_92831 : group 15 92831 := equip (split (split (slow 72) (slow 72)) (back 0 172217)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_14_43679 : group 14 43679 := pair fSecond_15_43679 fSecond_15_92831
theorem fSecond_13_19103 : group 13 19103 := pair fSecond_14_19103 fSecond_14_43679
theorem fSecond_12_6815 : group 12 6815 := pair fSecond_13_6815 fSecond_13_19103
theorem fSecond_11_671 : group 11 671 := pair fSecond_12_671 fSecond_12_6815
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_14_3743 : group 14 3743 := equip (split (back 0 2249) (split (split (slow 72) (slow 72)) (back 0 136234))) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_28319 : group 15 28319 := equip (split (back 0 25517) (split (slow 72) (slow 72))) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_77471 : group 16 77471 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_175775 : group 16 175775 := equip (split (back 1 158377) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_77471 : group 15 77471 := pair fSecond_16_77471 fSecond_16_175775
theorem fSecond_14_28319 : group 14 28319 := pair fSecond_15_28319 fSecond_15_77471
theorem fSecond_13_3743 : group 13 3743 := pair fSecond_14_3743 fSecond_14_28319
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_16031 : group 16 16031 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_114335 : group 16 114335 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_16031 : group 15 16031 := pair fSecond_16_16031 fSecond_16_114335
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_65183 : group 15 65183 := equip (split (back 0 58732) (split (slow 72) (slow 72))) (by decide) (by decide) (by decide +kernel)
theorem fSecond_14_16031 : group 14 16031 := pair fSecond_15_16031 fSecond_15_65183
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_40607 : group 16 40607 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_138911 : group 16 138911 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_40607 : group 15 40607 := pair fSecond_16_40607 fSecond_16_138911
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_89759 : group 16 89759 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_188063 : group 17 188063 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_384671 : group 17 384671 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_188063 : group 16 188063 := pair fSecond_17_188063 fSecond_17_384671
theorem fSecond_15_89759 : group 15 89759 := pair fSecond_16_89759 fSecond_16_188063
theorem fSecond_14_40607 : group 14 40607 := pair fSecond_15_40607 fSecond_15_89759
theorem fSecond_13_16031 : group 13 16031 := pair fSecond_14_16031 fSecond_14_40607
theorem fSecond_12_3743 : group 12 3743 := pair fSecond_13_3743 fSecond_13_16031
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_9887 : group 16 9887 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_108191 : group 17 108191 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_304799 : group 17 304799 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_108191 : group 16 108191 := pair fSecond_17_108191 fSecond_17_304799
theorem fSecond_15_9887 : group 15 9887 := pair fSecond_16_9887 fSecond_16_108191
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_59039 : group 16 59039 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_157343 : group 16 157343 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_59039 : group 15 59039 := pair fSecond_16_59039 fSecond_16_157343
theorem fSecond_14_9887 : group 14 9887 := pair fSecond_15_9887 fSecond_15_59039
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_34463 : group 16 34463 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_132767 : group 16 132767 := equip (split (slow 72) (back 1 296773)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_34463 : group 15 34463 := pair fSecond_16_34463 fSecond_16_132767
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_83615 : group 15 83615 := equip (split (split (slow 72) (slow 72)) (back 0 163913)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_14_34463 : group 14 34463 := pair fSecond_15_34463 fSecond_15_83615
theorem fSecond_13_9887 : group 13 9887 := pair fSecond_14_9887 fSecond_14_34463
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_22175 : group 16 22175 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_120479 : group 17 120479 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_317087 : group 17 317087 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_120479 : group 16 120479 := pair fSecond_17_120479 fSecond_17_317087
theorem fSecond_15_22175 : group 15 22175 := pair fSecond_16_22175 fSecond_16_120479
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_71327 : group 16 71327 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_169631 : group 16 169631 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_71327 : group 15 71327 := pair fSecond_16_71327 fSecond_16_169631
theorem fSecond_14_22175 : group 14 22175 := pair fSecond_15_22175 fSecond_15_71327
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_46751 : group 17 46751 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_243359 : group 17 243359 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_46751 : group 16 46751 := pair fSecond_17_46751 fSecond_17_243359
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_145055 : group 17 145055 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_341663 : group 17 341663 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_145055 : group 16 145055 := pair fSecond_17_145055 fSecond_17_341663
theorem fSecond_15_46751 : group 15 46751 := pair fSecond_16_46751 fSecond_16_145055
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_95903 : group 16 95903 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_194207 : group 17 194207 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_390815 : group 17 390815 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_194207 : group 16 194207 := pair fSecond_17_194207 fSecond_17_390815
theorem fSecond_15_95903 : group 15 95903 := pair fSecond_16_95903 fSecond_16_194207
theorem fSecond_14_46751 : group 14 46751 := pair fSecond_15_46751 fSecond_15_95903
theorem fSecond_13_22175 : group 13 22175 := pair fSecond_14_22175 fSecond_14_46751
theorem fSecond_12_9887 : group 12 9887 := pair fSecond_13_9887 fSecond_13_22175
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_2207 : group 16 2207 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_100511 : group 17 100511 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_297119 : group 17 297119 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_100511 : group 16 100511 := pair fSecond_17_100511 fSecond_17_297119
theorem fSecond_15_2207 : group 15 2207 := pair fSecond_16_2207 fSecond_16_100511
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_51359 : group 17 51359 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_247967 : group 17 247967 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_51359 : group 16 51359 := pair fSecond_17_51359 fSecond_17_247967
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_149663 : group 17 149663 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_346271 : group 17 346271 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_149663 : group 16 149663 := pair fSecond_17_149663 fSecond_17_346271
theorem fSecond_15_51359 : group 15 51359 := pair fSecond_16_51359 fSecond_16_149663
theorem fSecond_14_2207 : group 14 2207 := pair fSecond_15_2207 fSecond_15_51359
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_26783 : group 17 26783 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_223391 : group 17 223391 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_26783 : group 16 26783 := pair fSecond_17_26783 fSecond_17_223391
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_125087 : group 16 125087 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_26783 : group 15 26783 := pair fSecond_16_26783 fSecond_16_125087
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_75935 : group 16 75935 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_174239 : group 16 174239 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_75935 : group 15 75935 := pair fSecond_16_75935 fSecond_16_174239
theorem fSecond_14_26783 : group 14 26783 := pair fSecond_15_26783 fSecond_15_75935
theorem fSecond_13_2207 : group 13 2207 := pair fSecond_14_2207 fSecond_14_26783
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_14495 : group 17 14495 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_211103 : group 17 211103 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_14495 : group 16 14495 := pair fSecond_17_14495 fSecond_17_211103
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_112799 : group 17 112799 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_309407 : group 17 309407 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_112799 : group 16 112799 := pair fSecond_17_112799 fSecond_17_309407
theorem fSecond_15_14495 : group 15 14495 := pair fSecond_16_14495 fSecond_16_112799
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_63647 : group 17 63647 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_260255 : group 17 260255 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_63647 : group 16 63647 := pair fSecond_17_63647 fSecond_17_260255
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_161951 : group 17 161951 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_358559 : group 17 358559 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_161951 : group 16 161951 := pair fSecond_17_161951 fSecond_17_358559
theorem fSecond_15_63647 : group 15 63647 := pair fSecond_16_63647 fSecond_16_161951
theorem fSecond_14_14495 : group 14 14495 := pair fSecond_15_14495 fSecond_15_63647
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_39071 : group 17 39071 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_235679 : group 17 235679 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_39071 : group 16 39071 := pair fSecond_17_39071 fSecond_17_235679
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_137375 : group 16 137375 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_39071 : group 15 39071 := pair fSecond_16_39071 fSecond_16_137375
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_88223 : group 17 88223 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_284831 : group 17 284831 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_88223 : group 16 88223 := pair fSecond_17_88223 fSecond_17_284831
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_186527 : group 17 186527 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_383135 : group 17 383135 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_186527 : group 16 186527 := pair fSecond_17_186527 fSecond_17_383135
theorem fSecond_15_88223 : group 15 88223 := pair fSecond_16_88223 fSecond_16_186527
theorem fSecond_14_39071 : group 14 39071 := pair fSecond_15_39071 fSecond_15_88223
theorem fSecond_13_14495 : group 13 14495 := pair fSecond_14_14495 fSecond_14_39071
theorem fSecond_12_2207 : group 12 2207 := pair fSecond_13_2207 fSecond_13_14495
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_8351 : group 16 8351 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_106655 : group 17 106655 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_303263 : group 17 303263 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_106655 : group 16 106655 := pair fSecond_17_106655 fSecond_17_303263
theorem fSecond_15_8351 : group 15 8351 := pair fSecond_16_8351 fSecond_16_106655
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_57503 : group 16 57503 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_155807 : group 16 155807 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_57503 : group 15 57503 := pair fSecond_16_57503 fSecond_16_155807
theorem fSecond_14_8351 : group 14 8351 := pair fSecond_15_8351 fSecond_15_57503
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_32927 : group 16 32927 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_131231 : group 16 131231 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_32927 : group 15 32927 := pair fSecond_16_32927 fSecond_16_131231
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_82079 : group 15 82079 := equip (split (split (slow 72) (slow 72)) (back 0 162529)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_14_32927 : group 14 32927 := pair fSecond_15_32927 fSecond_15_82079
theorem fSecond_13_8351 : group 13 8351 := pair fSecond_14_8351 fSecond_14_32927
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_20639 : group 16 20639 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_118943 : group 17 118943 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_315551 : group 17 315551 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_118943 : group 16 118943 := pair fSecond_17_118943 fSecond_17_315551
theorem fSecond_15_20639 : group 15 20639 := pair fSecond_16_20639 fSecond_16_118943
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_69791 : group 16 69791 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_168095 : group 16 168095 := equip (split (back 1 151457) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_69791 : group 15 69791 := pair fSecond_16_69791 fSecond_16_168095
theorem fSecond_14_20639 : group 14 20639 := pair fSecond_15_20639 fSecond_15_69791
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_45215 : group 17 45215 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_241823 : group 17 241823 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_45215 : group 16 45215 := pair fSecond_17_45215 fSecond_17_241823
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_143519 : group 17 143519 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_340127 : group 17 340127 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_143519 : group 16 143519 := pair fSecond_17_143519 fSecond_17_340127
theorem fSecond_15_45215 : group 15 45215 := pair fSecond_16_45215 fSecond_16_143519
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_94367 : group 16 94367 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_192671 : group 17 192671 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_389279 : group 17 389279 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_192671 : group 16 192671 := pair fSecond_17_192671 fSecond_17_389279
theorem fSecond_15_94367 : group 15 94367 := pair fSecond_16_94367 fSecond_16_192671
theorem fSecond_14_45215 : group 14 45215 := pair fSecond_15_45215 fSecond_15_94367
theorem fSecond_13_20639 : group 13 20639 := pair fSecond_14_20639 fSecond_14_45215
theorem fSecond_12_8351 : group 12 8351 := pair fSecond_13_8351 fSecond_13_20639
end FirstStops.Gate.UnitSecond
end
