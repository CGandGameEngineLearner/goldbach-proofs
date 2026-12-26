import Conjectures.Collatz.AdjacentHittingDifferences.Lanes

-- UnitSecondGroup15
section
namespace FirstStops.Gate.UnitSecond
open Book
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_859 : group 15 859 := equip (split (back 0 776) (split (slow 72) (slow 72))) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_50011 : group 16 50011 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_148315 : group 16 148315 := equip (split (slow 72) (back 1 310783)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_50011 : group 15 50011 := pair fSecond_16_50011 fSecond_16_148315
theorem fSecond_14_859 : group 14 859 := pair fSecond_15_859 fSecond_15_50011
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_14_25435 : group 14 25435 := equip (split (split (split (slow 72) (slow 72)) (back 0 111493)) (back 0 44804)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_13_859 : group 13 859 := pair fSecond_14_859 fSecond_14_25435
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_13_13147 : group 13 13147 := equip (back 0 10531) (by decide) (by decide) (by decide +kernel)
theorem fSecond_12_859 : group 12 859 := pair fSecond_13_859 fSecond_13_13147
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_12_7003 : group 12 7003 := equip (back 0 3740) (by decide) (by decide) (by decide +kernel)
theorem fSecond_11_859 : group 11 859 := pair fSecond_12_859 fSecond_12_7003
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_3931 : group 16 3931 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_102235 : group 16 102235 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_3931 : group 15 3931 := pair fSecond_16_3931 fSecond_16_102235
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_53083 : group 16 53083 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_151387 : group 17 151387 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_347995 : group 17 347995 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_151387 : group 16 151387 := pair fSecond_17_151387 fSecond_17_347995
theorem fSecond_15_53083 : group 15 53083 := pair fSecond_16_53083 fSecond_16_151387
theorem fSecond_14_3931 : group 14 3931 := pair fSecond_15_3931 fSecond_15_53083
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_28507 : group 15 28507 := equip (split (back 0 25687) (split (slow 72) (slow 72))) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_77659 : group 16 77659 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_175963 : group 16 175963 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_77659 : group 15 77659 := pair fSecond_16_77659 fSecond_16_175963
theorem fSecond_14_28507 : group 14 28507 := pair fSecond_15_28507 fSecond_15_77659
theorem fSecond_13_3931 : group 13 3931 := pair fSecond_14_3931 fSecond_14_28507
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_14_16219 : group 14 16219 := equip (back 1 12991) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_40795 : group 16 40795 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_139099 : group 16 139099 := equip (split (slow 72) (back 1 302479)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_40795 : group 15 40795 := pair fSecond_16_40795 fSecond_16_139099
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_89947 : group 15 89947 := equip (split (split (slow 72) (slow 72)) (back 0 169619)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_14_40795 : group 14 40795 := pair fSecond_15_40795 fSecond_15_89947
theorem fSecond_13_16219 : group 13 16219 := pair fSecond_14_16219 fSecond_14_40795
theorem fSecond_12_3931 : group 12 3931 := pair fSecond_13_3931 fSecond_13_16219
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_14_10075 : group 14 10075 := equip (split (back 0 6053) (split (split (slow 72) (slow 72)) (back 0 141940))) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_34651 : group 15 34651 := equip (split (back 0 31223) (split (slow 72) (slow 72))) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_83803 : group 16 83803 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_182107 : group 16 182107 := equip (split (back 1 164083) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_83803 : group 15 83803 := pair fSecond_16_83803 fSecond_16_182107
theorem fSecond_14_34651 : group 14 34651 := pair fSecond_15_34651 fSecond_15_83803
theorem fSecond_13_10075 : group 13 10075 := pair fSecond_14_10075 fSecond_14_34651
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_13_22363 : group 13 22363 := equip (back 0 17912) (by decide) (by decide) (by decide +kernel)
theorem fSecond_12_10075 : group 12 10075 := pair fSecond_13_10075 fSecond_13_22363
theorem fSecond_11_3931 : group 11 3931 := pair fSecond_12_3931 fSecond_12_10075
theorem fSecond_10_859 : group 10 859 := pair fSecond_11_859 fSecond_11_3931
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_10_2395 : group 10 2395 := equip (back 0 1706) (by decide) (by decide) (by decide +kernel)
theorem fSecond_9_859 : group 9 859 := pair fSecond_10_859 fSecond_10_2395
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_8_475 : group 8 475 := equip (back 0 452) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_11_283 : group 11 283 := equip (back 6 239) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_3355 : group 16 3355 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_101659 : group 16 101659 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_3355 : group 15 3355 := pair fSecond_16_3355 fSecond_16_101659
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_52507 : group 15 52507 := equip (split (back 0 47311) (split (slow 72) (slow 72))) (by decide) (by decide) (by decide +kernel)
theorem fSecond_14_3355 : group 14 3355 := pair fSecond_15_3355 fSecond_15_52507
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_27931 : group 16 27931 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_126235 : group 16 126235 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_27931 : group 15 27931 := pair fSecond_16_27931 fSecond_16_126235
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_77083 : group 16 77083 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_175387 : group 17 175387 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_371995 : group 17 371995 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_175387 : group 16 175387 := pair fSecond_17_175387 fSecond_17_371995
theorem fSecond_15_77083 : group 15 77083 := pair fSecond_16_77083 fSecond_16_175387
theorem fSecond_14_27931 : group 14 27931 := pair fSecond_15_27931 fSecond_15_77083
theorem fSecond_13_3355 : group 13 3355 := pair fSecond_14_3355 fSecond_14_27931
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_15643 : group 15 15643 := equip (split (back 0 14096) (split (slow 72) (slow 72))) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_64795 : group 16 64795 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_163099 : group 16 163099 := equip (split (slow 72) (back 1 324103)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_64795 : group 15 64795 := pair fSecond_16_64795 fSecond_16_163099
theorem fSecond_14_15643 : group 14 15643 := pair fSecond_15_15643 fSecond_15_64795
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_14_40219 : group 14 40219 := equip (split (split (split (slow 72) (slow 72)) (back 0 124813)) (back 0 53684)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_13_15643 : group 13 15643 := pair fSecond_14_15643 fSecond_14_40219
theorem fSecond_12_3355 : group 12 3355 := pair fSecond_13_3355 fSecond_13_15643
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_9499 : group 16 9499 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_107803 : group 17 107803 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_304411 : group 17 304411 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_107803 : group 16 107803 := pair fSecond_17_107803 fSecond_17_304411
theorem fSecond_15_9499 : group 15 9499 := pair fSecond_16_9499 fSecond_16_107803
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_58651 : group 16 58651 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_156955 : group 16 156955 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_58651 : group 15 58651 := pair fSecond_16_58651 fSecond_16_156955
theorem fSecond_14_9499 : group 14 9499 := pair fSecond_15_9499 fSecond_15_58651
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_34075 : group 17 34075 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_230683 : group 17 230683 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_34075 : group 16 34075 := pair fSecond_17_34075 fSecond_17_230683
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_132379 : group 17 132379 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_328987 : group 17 328987 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_132379 : group 16 132379 := pair fSecond_17_132379 fSecond_17_328987
theorem fSecond_15_34075 : group 15 34075 := pair fSecond_16_34075 fSecond_16_132379
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_83227 : group 16 83227 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_181531 : group 17 181531 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_378139 : group 17 378139 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_181531 : group 16 181531 := pair fSecond_17_181531 fSecond_17_378139
theorem fSecond_15_83227 : group 15 83227 := pair fSecond_16_83227 fSecond_16_181531
theorem fSecond_14_34075 : group 14 34075 := pair fSecond_15_34075 fSecond_15_83227
theorem fSecond_13_9499 : group 13 9499 := pair fSecond_14_9499 fSecond_14_34075
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_21787 : group 16 21787 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_120091 : group 16 120091 := equip (split (back 1 108205) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_21787 : group 15 21787 := pair fSecond_16_21787 fSecond_16_120091
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_70939 : group 15 70939 := equip (split (split (slow 72) (slow 72)) (back 0 152492)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_14_21787 : group 14 21787 := pair fSecond_15_21787 fSecond_15_70939
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_46363 : group 16 46363 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_144667 : group 16 144667 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_46363 : group 15 46363 := pair fSecond_16_46363 fSecond_16_144667
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_95515 : group 17 95515 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_292123 : group 17 292123 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_95515 : group 16 95515 := pair fSecond_17_95515 fSecond_17_292123
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_193819 : group 16 193819 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_95515 : group 15 95515 := pair fSecond_16_95515 fSecond_16_193819
theorem fSecond_14_46363 : group 14 46363 := pair fSecond_15_46363 fSecond_15_95515
theorem fSecond_13_21787 : group 13 21787 := pair fSecond_14_21787 fSecond_14_46363
theorem fSecond_12_9499 : group 12 9499 := pair fSecond_13_9499 fSecond_13_21787
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_1819 : group 17 1819 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_198427 : group 17 198427 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_1819 : group 16 1819 := pair fSecond_17_1819 fSecond_17_198427
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_100123 : group 16 100123 := equip (back 11 84479) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_1819 : group 15 1819 := pair fSecond_16_1819 fSecond_16_100123
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_50971 : group 17 50971 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_247579 : group 17 247579 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_50971 : group 16 50971 := pair fSecond_17_50971 fSecond_17_247579
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_149275 : group 16 149275 := equip (split (back 12 125951) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_50971 : group 15 50971 := pair fSecond_16_50971 fSecond_16_149275
theorem fSecond_14_1819 : group 14 1819 := pair fSecond_15_1819 fSecond_15_50971
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_26395 : group 15 26395 := equip (back 10 22271) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_75547 : group 17 75547 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_272155 : group 17 272155 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_75547 : group 16 75547 := pair fSecond_17_75547 fSecond_17_272155
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_173851 : group 17 173851 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_370459 : group 17 370459 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_173851 : group 16 173851 := pair fSecond_17_173851 fSecond_17_370459
theorem fSecond_15_75547 : group 15 75547 := pair fSecond_16_75547 fSecond_16_173851
theorem fSecond_14_26395 : group 14 26395 := pair fSecond_15_26395 fSecond_15_75547
theorem fSecond_13_1819 : group 13 1819 := pair fSecond_14_1819 fSecond_14_26395
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_14_14107 : group 14 14107 := equip (back 9 11903) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_38683 : group 17 38683 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_235291 : group 17 235291 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_38683 : group 16 38683 := pair fSecond_17_38683 fSecond_17_235291
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_136987 : group 17 136987 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_333595 : group 17 333595 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_136987 : group 16 136987 := pair fSecond_17_136987 fSecond_17_333595
theorem fSecond_15_38683 : group 15 38683 := pair fSecond_16_38683 fSecond_16_136987
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_87835 : group 17 87835 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_284443 : group 17 284443 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_87835 : group 16 87835 := pair fSecond_17_87835 fSecond_17_284443
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_186139 : group 16 186139 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_87835 : group 15 87835 := pair fSecond_16_87835 fSecond_16_186139
theorem fSecond_14_38683 : group 14 38683 := pair fSecond_15_38683 fSecond_15_87835
theorem fSecond_13_14107 : group 13 14107 := pair fSecond_14_14107 fSecond_14_38683
theorem fSecond_12_1819 : group 12 1819 := pair fSecond_13_1819 fSecond_13_14107
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_7963 : group 16 7963 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_106267 : group 17 106267 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_302875 : group 17 302875 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_106267 : group 16 106267 := pair fSecond_17_106267 fSecond_17_302875
theorem fSecond_15_7963 : group 15 7963 := pair fSecond_16_7963 fSecond_16_106267
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_57115 : group 16 57115 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_155419 : group 16 155419 := equip (split (slow 72) (back 1 317183)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_57115 : group 15 57115 := pair fSecond_16_57115 fSecond_16_155419
theorem fSecond_14_7963 : group 14 7963 := pair fSecond_15_7963 fSecond_15_57115
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_32539 : group 17 32539 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_229147 : group 17 229147 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_32539 : group 16 32539 := pair fSecond_17_32539 fSecond_17_229147
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_130843 : group 17 130843 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_327451 : group 17 327451 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_130843 : group 16 130843 := pair fSecond_17_130843 fSecond_17_327451
theorem fSecond_15_32539 : group 15 32539 := pair fSecond_16_32539 fSecond_16_130843
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_81691 : group 16 81691 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_179995 : group 17 179995 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_376603 : group 17 376603 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_179995 : group 16 179995 := pair fSecond_17_179995 fSecond_17_376603
theorem fSecond_15_81691 : group 15 81691 := pair fSecond_16_81691 fSecond_16_179995
theorem fSecond_14_32539 : group 14 32539 := pair fSecond_15_32539 fSecond_15_81691
theorem fSecond_13_7963 : group 13 7963 := pair fSecond_14_7963 fSecond_14_32539
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_13_20251 : group 13 20251 := equip (back 8 17087) (by decide) (by decide) (by decide +kernel)
theorem fSecond_12_7963 : group 12 7963 := pair fSecond_13_7963 fSecond_13_20251
theorem fSecond_11_1819 : group 11 1819 := pair fSecond_12_1819 fSecond_12_7963
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_12_4891 : group 12 4891 := equip (back 7 4127) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_11035 : group 15 11035 := equip (split (back 0 9944) (split (slow 72) (slow 72))) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_60187 : group 16 60187 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_158491 : group 16 158491 := equip (split (slow 72) (back 1 319951)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_60187 : group 15 60187 := pair fSecond_16_60187 fSecond_16_158491
theorem fSecond_14_11035 : group 14 11035 := pair fSecond_15_11035 fSecond_15_60187
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_35611 : group 16 35611 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_133915 : group 17 133915 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_330523 : group 17 330523 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_133915 : group 16 133915 := pair fSecond_17_133915 fSecond_17_330523
theorem fSecond_15_35611 : group 15 35611 := pair fSecond_16_35611 fSecond_16_133915
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_84763 : group 16 84763 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_183067 : group 16 183067 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_84763 : group 15 84763 := pair fSecond_16_84763 fSecond_16_183067
theorem fSecond_14_35611 : group 14 35611 := pair fSecond_15_35611 fSecond_15_84763
theorem fSecond_13_11035 : group 13 11035 := pair fSecond_14_11035 fSecond_14_35611
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_23323 : group 17 23323 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_219931 : group 17 219931 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_23323 : group 16 23323 := pair fSecond_17_23323 fSecond_17_219931
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_121627 : group 16 121627 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_23323 : group 15 23323 := pair fSecond_16_23323 fSecond_16_121627
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_72475 : group 17 72475 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_269083 : group 17 269083 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_72475 : group 16 72475 := pair fSecond_17_72475 fSecond_17_269083
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_170779 : group 17 170779 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_367387 : group 17 367387 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_170779 : group 16 170779 := pair fSecond_17_170779 fSecond_17_367387
theorem fSecond_15_72475 : group 15 72475 := pair fSecond_16_72475 fSecond_16_170779
theorem fSecond_14_23323 : group 14 23323 := pair fSecond_15_23323 fSecond_15_72475
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_47899 : group 16 47899 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_146203 : group 17 146203 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_342811 : group 17 342811 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_146203 : group 16 146203 := pair fSecond_17_146203 fSecond_17_342811
theorem fSecond_15_47899 : group 15 47899 := pair fSecond_16_47899 fSecond_16_146203
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_97051 : group 16 97051 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_195355 : group 16 195355 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_97051 : group 15 97051 := pair fSecond_16_97051 fSecond_16_195355
theorem fSecond_14_47899 : group 14 47899 := pair fSecond_15_47899 fSecond_15_97051
theorem fSecond_13_23323 : group 13 23323 := pair fSecond_14_23323 fSecond_14_47899
theorem fSecond_12_11035 : group 12 11035 := pair fSecond_13_11035 fSecond_13_23323
theorem fSecond_11_4891 : group 11 4891 := pair fSecond_12_4891 fSecond_12_11035
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_1051 : group 16 1051 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_99355 : group 16 99355 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_1051 : group 15 1051 := pair fSecond_16_1051 fSecond_16_99355
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_50203 : group 16 50203 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_148507 : group 17 148507 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_345115 : group 17 345115 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_148507 : group 16 148507 := pair fSecond_17_148507 fSecond_17_345115
theorem fSecond_15_50203 : group 15 50203 := pair fSecond_16_50203 fSecond_16_148507
theorem fSecond_14_1051 : group 14 1051 := pair fSecond_15_1051 fSecond_15_50203
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_25627 : group 17 25627 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_222235 : group 17 222235 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_25627 : group 16 25627 := pair fSecond_17_25627 fSecond_17_222235
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_123931 : group 16 123931 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_25627 : group 15 25627 := pair fSecond_16_25627 fSecond_16_123931
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_74779 : group 17 74779 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_271387 : group 17 271387 :=
  valid (p:=⟨17, 32, 32736, 15, 107, [(55,15),(105,15)], 296, 580⟩)
    (tree:=slow 72) (k:=17) (r:=271387) (by unfold Program.Pass;decide)
    (by decide) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_74779 : group 16 74779 := pair fSecond_17_74779 fSecond_17_271387
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_173083 : group 17 173083 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_369691 : group 17 369691 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_173083 : group 16 173083 := pair fSecond_17_173083 fSecond_17_369691
theorem fSecond_15_74779 : group 15 74779 := pair fSecond_16_74779 fSecond_16_173083
theorem fSecond_14_25627 : group 14 25627 := pair fSecond_15_25627 fSecond_15_74779
theorem fSecond_13_1051 : group 13 1051 := pair fSecond_14_1051 fSecond_14_25627
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_13339 : group 15 13339 := equip (split (back 0 12020) (split (slow 72) (slow 72))) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_62491 : group 16 62491 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_160795 : group 16 160795 := equip (split (slow 72) (back 1 322027)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_62491 : group 15 62491 := pair fSecond_16_62491 fSecond_16_160795
theorem fSecond_14_13339 : group 14 13339 := pair fSecond_15_13339 fSecond_15_62491
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_37915 : group 16 37915 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_136219 : group 17 136219 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_332827 : group 17 332827 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_136219 : group 16 136219 := pair fSecond_17_136219 fSecond_17_332827
theorem fSecond_15_37915 : group 15 37915 := pair fSecond_16_37915 fSecond_16_136219
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_87067 : group 16 87067 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_185371 : group 16 185371 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_87067 : group 15 87067 := pair fSecond_16_87067 fSecond_16_185371
theorem fSecond_14_37915 : group 14 37915 := pair fSecond_15_37915 fSecond_15_87067
theorem fSecond_13_13339 : group 13 13339 := pair fSecond_14_13339 fSecond_14_37915
theorem fSecond_12_1051 : group 12 1051 := pair fSecond_13_1051 fSecond_13_13339
end FirstStops.Gate.UnitSecond
end

-- UnitSecondGroup16
section
namespace FirstStops.Gate.UnitSecond
open Book
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_7195 : group 16 7195 := equip (split (slow 72) (back 1 183631)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_105499 : group 16 105499 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_7195 : group 15 7195 := pair fSecond_16_7195 fSecond_16_105499
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_56347 : group 15 56347 := equip (split (back 0 50771) (split (slow 72) (slow 72))) (by decide) (by decide) (by decide +kernel)
theorem fSecond_14_7195 : group 14 7195 := pair fSecond_15_7195 fSecond_15_56347
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_14_31771 : group 14 31771 := equip (split (back 0 19085) (split (split (slow 72) (slow 72)) (back 0 161488))) (by decide) (by decide) (by decide +kernel)
theorem fSecond_13_7195 : group 13 7195 := pair fSecond_14_7195 fSecond_14_31771
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_19483 : group 17 19483 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_216091 : group 17 216091 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_19483 : group 16 19483 := pair fSecond_17_19483 fSecond_17_216091
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_117787 : group 16 117787 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_19483 : group 15 19483 := pair fSecond_16_19483 fSecond_16_117787
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_68635 : group 16 68635 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_166939 : group 16 166939 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_68635 : group 15 68635 := pair fSecond_16_68635 fSecond_16_166939
theorem fSecond_14_19483 : group 14 19483 := pair fSecond_15_19483 fSecond_15_68635
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_44059 : group 16 44059 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_142363 : group 16 142363 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_44059 : group 15 44059 := pair fSecond_16_44059 fSecond_16_142363
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_93211 : group 15 93211 := equip (split (back 0 83986) (split (slow 72) (slow 72))) (by decide) (by decide) (by decide +kernel)
theorem fSecond_14_44059 : group 14 44059 := pair fSecond_15_44059 fSecond_15_93211
theorem fSecond_13_19483 : group 13 19483 := pair fSecond_14_19483 fSecond_14_44059
theorem fSecond_12_7195 : group 12 7195 := pair fSecond_13_7195 fSecond_13_19483
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_14_4123 : group 14 4123 := equip (split (split (split (slow 72) (slow 72)) (back 0 92290)) (back 0 32002)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_28699 : group 16 28699 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_127003 : group 16 127003 := equip (split (back 1 114433) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_28699 : group 15 28699 := pair fSecond_16_28699 fSecond_16_127003
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_77851 : group 15 77851 := equip (split (split (slow 72) (slow 72)) (back 0 158720)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_14_28699 : group 14 28699 := pair fSecond_15_28699 fSecond_15_77851
theorem fSecond_13_4123 : group 13 4123 := pair fSecond_14_4123 fSecond_14_28699
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_16411 : group 15 16411 := equip (split (back 0 14788) (split (slow 72) (slow 72))) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_65563 : group 16 65563 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_163867 : group 16 163867 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_65563 : group 15 65563 := pair fSecond_16_65563 fSecond_16_163867
theorem fSecond_14_16411 : group 14 16411 := pair fSecond_15_16411 fSecond_15_65563
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_40987 : group 16 40987 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_139291 : group 17 139291 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_335899 : group 17 335899 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_139291 : group 16 139291 := pair fSecond_17_139291 fSecond_17_335899
theorem fSecond_15_40987 : group 15 40987 := pair fSecond_16_40987 fSecond_16_139291
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_90139 : group 16 90139 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_188443 : group 16 188443 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_90139 : group 15 90139 := pair fSecond_16_90139 fSecond_16_188443
theorem fSecond_14_40987 : group 14 40987 := pair fSecond_15_40987 fSecond_15_90139
theorem fSecond_13_16411 : group 13 16411 := pair fSecond_14_16411 fSecond_14_40987
theorem fSecond_12_4123 : group 12 4123 := pair fSecond_13_4123 fSecond_13_16411
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_13_10267 : group 13 10267 := equip (back 0 8224) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_22555 : group 15 22555 := equip (split (back 0 20324) (split (slow 72) (slow 72))) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_71707 : group 16 71707 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_170011 : group 16 170011 := equip (split (slow 72) (back 1 330331)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_71707 : group 15 71707 := pair fSecond_16_71707 fSecond_16_170011
theorem fSecond_14_22555 : group 14 22555 := pair fSecond_15_22555 fSecond_15_71707
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_14_47131 : group 14 47131 := equip (split (split (split (slow 72) (slow 72)) (back 0 131041)) (back 0 57836)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_13_22555 : group 13 22555 := pair fSecond_14_22555 fSecond_14_47131
theorem fSecond_12_10267 : group 12 10267 := pair fSecond_13_10267 fSecond_13_22555
theorem fSecond_11_4123 : group 11 4123 := pair fSecond_12_4123 fSecond_12_10267
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_10_2587 : group 10 2587 := equip (back 5 2183) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_667 : group 16 667 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_98971 : group 17 98971 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_295579 : group 17 295579 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_98971 : group 16 98971 := pair fSecond_17_98971 fSecond_17_295579
theorem fSecond_15_667 : group 15 667 := pair fSecond_16_667 fSecond_16_98971
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_49819 : group 16 49819 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_148123 : group 16 148123 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_49819 : group 15 49819 := pair fSecond_16_49819 fSecond_16_148123
theorem fSecond_14_667 : group 14 667 := pair fSecond_15_667 fSecond_15_49819
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_25243 : group 16 25243 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_123547 : group 16 123547 := equip (split (back 1 111319) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_25243 : group 15 25243 := pair fSecond_16_25243 fSecond_16_123547
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_74395 : group 15 74395 := equip (split (split (slow 72) (slow 72)) (back 0 155606)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_14_25243 : group 14 25243 := pair fSecond_15_25243 fSecond_15_74395
theorem fSecond_13_667 : group 13 667 := pair fSecond_14_667 fSecond_14_25243
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_12955 : group 16 12955 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_111259 : group 17 111259 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_307867 : group 17 307867 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_111259 : group 16 111259 := pair fSecond_17_111259 fSecond_17_307867
theorem fSecond_15_12955 : group 15 12955 := pair fSecond_16_12955 fSecond_16_111259
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_62107 : group 16 62107 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_160411 : group 16 160411 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_62107 : group 15 62107 := pair fSecond_16_62107 fSecond_16_160411
theorem fSecond_14_12955 : group 14 12955 := pair fSecond_15_12955 fSecond_15_62107
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_37531 : group 17 37531 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_234139 : group 17 234139 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_37531 : group 16 37531 := pair fSecond_17_37531 fSecond_17_234139
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_135835 : group 17 135835 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_332443 : group 17 332443 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_135835 : group 16 135835 := pair fSecond_17_135835 fSecond_17_332443
theorem fSecond_15_37531 : group 15 37531 := pair fSecond_16_37531 fSecond_16_135835
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_86683 : group 16 86683 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_184987 : group 17 184987 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_381595 : group 17 381595 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_184987 : group 16 184987 := pair fSecond_17_184987 fSecond_17_381595
theorem fSecond_15_86683 : group 15 86683 := pair fSecond_16_86683 fSecond_16_184987
theorem fSecond_14_37531 : group 14 37531 := pair fSecond_15_37531 fSecond_15_86683
theorem fSecond_13_12955 : group 13 12955 := pair fSecond_14_12955 fSecond_14_37531
theorem fSecond_12_667 : group 12 667 := pair fSecond_13_667 fSecond_13_12955
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_6811 : group 16 6811 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_105115 : group 16 105115 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_6811 : group 15 6811 := pair fSecond_16_6811 fSecond_16_105115
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_55963 : group 15 55963 := equip (split (back 0 50425) (split (slow 72) (slow 72))) (by decide) (by decide) (by decide +kernel)
theorem fSecond_14_6811 : group 14 6811 := pair fSecond_15_6811 fSecond_15_55963
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_31387 : group 16 31387 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_129691 : group 16 129691 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_31387 : group 15 31387 := pair fSecond_16_31387 fSecond_16_129691
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_80539 : group 16 80539 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_178843 : group 17 178843 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_375451 : group 17 375451 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_178843 : group 16 178843 := pair fSecond_17_178843 fSecond_17_375451
theorem fSecond_15_80539 : group 15 80539 := pair fSecond_16_80539 fSecond_16_178843
theorem fSecond_14_31387 : group 14 31387 := pair fSecond_15_31387 fSecond_15_80539
theorem fSecond_13_6811 : group 13 6811 := pair fSecond_14_6811 fSecond_14_31387
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_19099 : group 15 19099 := equip (split (back 0 17210) (split (slow 72) (slow 72))) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_68251 : group 16 68251 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_166555 : group 16 166555 := equip (split (slow 72) (back 1 327217)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_68251 : group 15 68251 := pair fSecond_16_68251 fSecond_16_166555
theorem fSecond_14_19099 : group 14 19099 := pair fSecond_15_19099 fSecond_15_68251
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_14_43675 : group 14 43675 := equip (split (split (split (slow 72) (slow 72)) (back 0 127927)) (back 0 55760)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_13_19099 : group 13 19099 := pair fSecond_14_19099 fSecond_14_43675
theorem fSecond_12_6811 : group 12 6811 := pair fSecond_13_6811 fSecond_13_19099
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_3739 : group 16 3739 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_102043 : group 17 102043 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_298651 : group 17 298651 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_102043 : group 16 102043 := pair fSecond_17_102043 fSecond_17_298651
theorem fSecond_15_3739 : group 15 3739 := pair fSecond_16_3739 fSecond_16_102043
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_52891 : group 16 52891 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_151195 : group 16 151195 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_52891 : group 15 52891 := pair fSecond_16_52891 fSecond_16_151195
theorem fSecond_14_3739 : group 14 3739 := pair fSecond_15_3739 fSecond_15_52891
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_28315 : group 16 28315 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_126619 : group 16 126619 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_28315 : group 15 28315 := pair fSecond_16_28315 fSecond_16_126619
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_77467 : group 15 77467 := equip (split (split (slow 72) (slow 72)) (back 0 158374)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_14_28315 : group 14 28315 := pair fSecond_15_28315 fSecond_15_77467
theorem fSecond_13_3739 : group 13 3739 := pair fSecond_14_3739 fSecond_14_28315
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_14_16027 : group 14 16027 := equip (split (back 0 9628) (split (back 0 58729) (split (slow 72) (slow 72)))) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_40603 : group 15 40603 := equip (split (split (slow 72) (slow 72)) (back 0 125159)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_89755 : group 16 89755 := equip (split (slow 72) (back 1 258019)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_188059 : group 16 188059 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_89755 : group 15 89755 := pair fSecond_16_89755 fSecond_16_188059
theorem fSecond_14_40603 : group 14 40603 := pair fSecond_15_40603 fSecond_15_89755
theorem fSecond_13_16027 : group 13 16027 := pair fSecond_14_16027 fSecond_14_40603
theorem fSecond_12_3739 : group 12 3739 := pair fSecond_13_3739 fSecond_13_16027
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_14_9883 : group 14 9883 := equip (split (split (split (slow 72) (slow 72)) (back 0 97480)) (back 0 35462)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_34459 : group 16 34459 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_132763 : group 16 132763 := equip (split (back 1 119623) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_34459 : group 15 34459 := pair fSecond_16_34459 fSecond_16_132763
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_83611 : group 15 83611 := equip (split (split (slow 72) (slow 72)) (back 0 163910)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_14_34459 : group 14 34459 := pair fSecond_15_34459 fSecond_15_83611
theorem fSecond_13_9883 : group 13 9883 := pair fSecond_14_9883 fSecond_14_34459
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_13_22171 : group 13 22171 := equip (back 0 17758) (by decide) (by decide) (by decide +kernel)
theorem fSecond_12_9883 : group 12 9883 := pair fSecond_13_9883 fSecond_13_22171
theorem fSecond_11_3739 : group 11 3739 := pair fSecond_12_3739 fSecond_12_9883
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_12_2203 : group 12 2203 := equip (back 0 1177) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_14_8347 : group 14 8347 := equip (split (back 0 5015) (split (split (slow 72) (slow 72)) (back 0 140383))) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_32923 : group 15 32923 := equip (split (back 0 29666) (split (slow 72) (slow 72))) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_82075 : group 16 82075 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_180379 : group 16 180379 := equip (split (slow 72) (back 1 339673)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_82075 : group 15 82075 := pair fSecond_16_82075 fSecond_16_180379
theorem fSecond_14_32923 : group 14 32923 := pair fSecond_15_32923 fSecond_15_82075
theorem fSecond_13_8347 : group 13 8347 := pair fSecond_14_8347 fSecond_14_32923
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_13_20635 : group 13 20635 := equip (back 0 16528) (by decide) (by decide) (by decide +kernel)
theorem fSecond_12_8347 : group 12 8347 := pair fSecond_13_8347 fSecond_13_20635
theorem fSecond_11_2203 : group 11 2203 := pair fSecond_12_2203 fSecond_12_8347
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_13_5275 : group 13 5275 := equip (back 0 4226) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_17563 : group 16 17563 := equip (split (slow 72) (back 1 192973)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_115867 : group 16 115867 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_17563 : group 15 17563 := pair fSecond_16_17563 fSecond_16_115867
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_66715 : group 15 66715 := equip (split (back 0 60113) (split (slow 72) (slow 72))) (by decide) (by decide) (by decide +kernel)
theorem fSecond_14_17563 : group 14 17563 := pair fSecond_15_17563 fSecond_15_66715
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_14_42139 : group 14 42139 := equip (split (back 0 25313) (split (split (slow 72) (slow 72)) (back 0 170830))) (by decide) (by decide) (by decide +kernel)
theorem fSecond_13_17563 : group 13 17563 := pair fSecond_14_17563 fSecond_14_42139
theorem fSecond_12_5275 : group 12 5275 := pair fSecond_13_5275 fSecond_13_17563
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_11419 : group 16 11419 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_109723 : group 16 109723 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_11419 : group 15 11419 := pair fSecond_16_11419 fSecond_16_109723
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_60571 : group 15 60571 := equip (split (back 0 54577) (split (slow 72) (slow 72))) (by decide) (by decide) (by decide +kernel)
theorem fSecond_14_11419 : group 14 11419 := pair fSecond_15_11419 fSecond_15_60571
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_35995 : group 16 35995 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_134299 : group 16 134299 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_35995 : group 15 35995 := pair fSecond_16_35995 fSecond_16_134299
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_85147 : group 16 85147 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_183451 : group 17 183451 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_380059 : group 17 380059 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_183451 : group 16 183451 := pair fSecond_17_183451 fSecond_17_380059
theorem fSecond_15_85147 : group 15 85147 := pair fSecond_16_85147 fSecond_16_183451
theorem fSecond_14_35995 : group 14 35995 := pair fSecond_15_35995 fSecond_15_85147
theorem fSecond_13_11419 : group 13 11419 := pair fSecond_14_11419 fSecond_14_35995
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_23707 : group 15 23707 := equip (split (back 0 21362) (split (slow 72) (slow 72))) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_72859 : group 16 72859 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_171163 : group 16 171163 := equip (split (slow 72) (back 1 331369)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_72859 : group 15 72859 := pair fSecond_16_72859 fSecond_16_171163
theorem fSecond_14_23707 : group 14 23707 := pair fSecond_15_23707 fSecond_15_72859
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_14_48283 : group 14 48283 := equip (back 1 38671) (by decide) (by decide) (by decide +kernel)
theorem fSecond_13_23707 : group 13 23707 := pair fSecond_14_23707 fSecond_14_48283
theorem fSecond_12_11419 : group 12 11419 := pair fSecond_13_11419 fSecond_13_23707
theorem fSecond_11_5275 : group 11 5275 := pair fSecond_12_5275 fSecond_12_11419
theorem fSecond_10_2203 : group 10 2203 := pair fSecond_11_2203 fSecond_11_5275
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_9_1435 : group 9 1435 := equip (back 1 1363) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_7_187 : group 7 187 := equip (back 0 119) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_8_379 : group 8 379 := equip (back 0 361) (by decide) (by decide) (by decide +kernel)
end FirstStops.Gate.UnitSecond
end

-- UnitSecondGroup17
section
namespace FirstStops.Gate.UnitSecond
open Book
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_14_763 : group 14 763 := equip (split (split (split (slow 72) (slow 72)) (back 0 89263)) (back 0 29984)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_25339 : group 16 25339 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_123643 : group 16 123643 := equip (split (slow 72) (back 1 288553)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_25339 : group 15 25339 := pair fSecond_16_25339 fSecond_16_123643
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_74491 : group 15 74491 := equip (split (split (slow 72) (slow 72)) (back 0 155693)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_14_25339 : group 14 25339 := pair fSecond_15_25339 fSecond_15_74491
theorem fSecond_13_763 : group 13 763 := pair fSecond_14_763 fSecond_14_25339
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_13_13051 : group 13 13051 := equip (back 0 10454) (by decide) (by decide) (by decide +kernel)
theorem fSecond_12_763 : group 12 763 := pair fSecond_13_763 fSecond_13_13051
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_14_6907 : group 14 6907 := equip (back 1 5533) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_31483 : group 15 31483 := equip (split (split (slow 72) (slow 72)) (back 0 116942)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_80635 : group 16 80635 := equip (split (back 1 72655) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_178939 : group 16 178939 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_80635 : group 15 80635 := pair fSecond_16_80635 fSecond_16_178939
theorem fSecond_14_31483 : group 14 31483 := pair fSecond_15_31483 fSecond_15_80635
theorem fSecond_13_6907 : group 13 6907 := pair fSecond_14_6907 fSecond_14_31483
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_19195 : group 16 19195 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_117499 : group 16 117499 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_19195 : group 15 19195 := pair fSecond_16_19195 fSecond_16_117499
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_68347 : group 15 68347 := equip (split (split (slow 72) (slow 72)) (back 0 150157)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_14_19195 : group 14 19195 := pair fSecond_15_19195 fSecond_15_68347
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_43771 : group 16 43771 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_142075 : group 16 142075 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_43771 : group 15 43771 := pair fSecond_16_43771 fSecond_16_142075
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_92923 : group 17 92923 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_289531 : group 17 289531 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_92923 : group 16 92923 := pair fSecond_17_92923 fSecond_17_289531
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_191227 : group 16 191227 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_92923 : group 15 92923 := pair fSecond_16_92923 fSecond_16_191227
theorem fSecond_14_43771 : group 14 43771 := pair fSecond_15_43771 fSecond_15_92923
theorem fSecond_13_19195 : group 13 19195 := pair fSecond_14_19195 fSecond_14_43771
theorem fSecond_12_6907 : group 12 6907 := pair fSecond_13_6907 fSecond_13_19195
theorem fSecond_11_763 : group 11 763 := pair fSecond_12_763 fSecond_12_6907
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_11_3835 : group 11 3835 := equip (back 1 2731) (by decide) (by decide) (by decide +kernel)
theorem fSecond_10_763 : group 10 763 := pair fSecond_11_763 fSecond_11_3835
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_13_2299 : group 13 2299 := equip (back 5 2183) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_14587 : group 16 14587 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_112891 : group 16 112891 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_14587 : group 15 14587 := pair fSecond_16_14587 fSecond_16_112891
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_63739 : group 15 63739 := equip (split (split (slow 72) (slow 72)) (back 0 146005)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_14_14587 : group 14 14587 := pair fSecond_15_14587 fSecond_15_63739
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_39163 : group 16 39163 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_137467 : group 16 137467 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_39163 : group 15 39163 := pair fSecond_16_39163 fSecond_16_137467
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_88315 : group 17 88315 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_284923 : group 17 284923 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_88315 : group 16 88315 := pair fSecond_17_88315 fSecond_17_284923
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_186619 : group 16 186619 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_88315 : group 15 88315 := pair fSecond_16_88315 fSecond_16_186619
theorem fSecond_14_39163 : group 14 39163 := pair fSecond_15_39163 fSecond_15_88315
theorem fSecond_13_14587 : group 13 14587 := pair fSecond_14_14587 fSecond_14_39163
theorem fSecond_12_2299 : group 12 2299 := pair fSecond_13_2299 fSecond_13_14587
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_8443 : group 17 8443 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_205051 : group 17 205051 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_8443 : group 16 8443 := pair fSecond_17_8443 fSecond_17_205051
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_106747 : group 16 106747 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_8443 : group 15 8443 := pair fSecond_16_8443 fSecond_16_106747
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_57595 : group 16 57595 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_155899 : group 16 155899 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_57595 : group 15 57595 := pair fSecond_16_57595 fSecond_16_155899
theorem fSecond_14_8443 : group 14 8443 := pair fSecond_15_8443 fSecond_15_57595
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_14_33019 : group 14 33019 := equip (back 6 31343) (by decide) (by decide) (by decide +kernel)
theorem fSecond_13_8443 : group 13 8443 := pair fSecond_14_8443 fSecond_14_33019
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_20731 : group 17 20731 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_217339 : group 17 217339 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_20731 : group 16 20731 := pair fSecond_17_20731 fSecond_17_217339
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_119035 : group 16 119035 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_20731 : group 15 20731 := pair fSecond_16_20731 fSecond_16_119035
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_69883 : group 15 69883 := equip (back 7 66335) (by decide) (by decide) (by decide +kernel)
theorem fSecond_14_20731 : group 14 20731 := pair fSecond_15_20731 fSecond_15_69883
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_45307 : group 17 45307 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_241915 : group 17 241915 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_45307 : group 16 45307 := pair fSecond_17_45307 fSecond_17_241915
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_143611 : group 16 143611 := equip (split (back 9 136319) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_45307 : group 15 45307 := pair fSecond_16_45307 fSecond_16_143611
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_94459 : group 17 94459 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_291067 : group 17 291067 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_94459 : group 16 94459 := pair fSecond_17_94459 fSecond_17_291067
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_192763 : group 16 192763 := equip (back 8 182975) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_94459 : group 15 94459 := pair fSecond_16_94459 fSecond_16_192763
theorem fSecond_14_45307 : group 14 45307 := pair fSecond_15_45307 fSecond_15_94459
theorem fSecond_13_20731 : group 13 20731 := pair fSecond_14_20731 fSecond_14_45307
theorem fSecond_12_8443 : group 12 8443 := pair fSecond_13_8443 fSecond_13_20731
theorem fSecond_11_2299 : group 11 2299 := pair fSecond_12_2299 fSecond_12_8443
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_12_5371 : group 12 5371 := equip (back 4 5099) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_11515 : group 17 11515 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_208123 : group 17 208123 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_11515 : group 16 11515 := pair fSecond_17_11515 fSecond_17_208123
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_109819 : group 16 109819 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_11515 : group 15 11515 := pair fSecond_16_11515 fSecond_16_109819
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_60667 : group 16 60667 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_158971 : group 16 158971 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_60667 : group 15 60667 := pair fSecond_16_60667 fSecond_16_158971
theorem fSecond_14_11515 : group 14 11515 := pair fSecond_15_11515 fSecond_15_60667
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_36091 : group 16 36091 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_134395 : group 16 134395 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_36091 : group 15 36091 := pair fSecond_16_36091 fSecond_16_134395
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_85243 : group 15 85243 := equip (split (back 0 76807) (split (slow 72) (slow 72))) (by decide) (by decide) (by decide +kernel)
theorem fSecond_14_36091 : group 14 36091 := pair fSecond_15_36091 fSecond_15_85243
theorem fSecond_13_11515 : group 13 11515 := pair fSecond_14_11515 fSecond_14_36091
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_14_23803 : group 14 23803 := equip (split (back 0 14299) (split (split (slow 72) (slow 72)) (back 0 154309))) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_48379 : group 15 48379 := equip (split (back 0 43592) (split (slow 72) (slow 72))) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_97531 : group 16 97531 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_195835 : group 16 195835 := equip (split (slow 72) (back 1 353599)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_97531 : group 15 97531 := pair fSecond_16_97531 fSecond_16_195835
theorem fSecond_14_48379 : group 14 48379 := pair fSecond_15_48379 fSecond_15_97531
theorem fSecond_13_23803 : group 13 23803 := pair fSecond_14_23803 fSecond_14_48379
theorem fSecond_12_11515 : group 12 11515 := pair fSecond_13_11515 fSecond_13_23803
theorem fSecond_11_5371 : group 11 5371 := pair fSecond_12_5371 fSecond_12_11515
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_10_1531 : group 10 1531 := equip (back 0 1091) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_13_3067 : group 13 3067 := equip (back 0 2458) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_15355 : group 16 15355 := equip (split (back 1 13837) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_113659 : group 16 113659 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_15355 : group 15 15355 := pair fSecond_16_15355 fSecond_16_113659
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_64507 : group 15 64507 := equip (split (back 0 58124) (split (slow 72) (slow 72))) (by decide) (by decide) (by decide +kernel)
theorem fSecond_14_15355 : group 14 15355 := pair fSecond_15_15355 fSecond_15_64507
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_14_39931 : group 14 39931 := equip (split (back 0 23987) (split (split (slow 72) (slow 72)) (back 0 168841))) (by decide) (by decide) (by decide +kernel)
theorem fSecond_13_15355 : group 13 15355 := pair fSecond_14_15355 fSecond_14_39931
theorem fSecond_12_3067 : group 12 3067 := pair fSecond_13_3067 fSecond_13_15355
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_12_9211 : group 12 9211 := equip (back 0 4919) (by decide) (by decide) (by decide +kernel)
theorem fSecond_11_3067 : group 11 3067 := pair fSecond_12_3067 fSecond_12_9211
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_6139 : group 16 6139 := equip (split (back 1 5533) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_104443 : group 16 104443 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_6139 : group 15 6139 := pair fSecond_16_6139 fSecond_16_104443
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_55291 : group 15 55291 := equip (split (back 0 49820) (split (slow 72) (slow 72))) (by decide) (by decide) (by decide +kernel)
theorem fSecond_14_6139 : group 14 6139 := pair fSecond_15_6139 fSecond_15_55291
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_14_30715 : group 14 30715 := equip (back 1 24601) (by decide) (by decide) (by decide +kernel)
theorem fSecond_13_6139 : group 13 6139 := pair fSecond_14_6139 fSecond_14_30715
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_18427 : group 17 18427 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_215035 : group 17 215035 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_18427 : group 16 18427 := pair fSecond_17_18427 fSecond_17_215035
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_116731 : group 16 116731 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_18427 : group 15 18427 := pair fSecond_16_18427 fSecond_16_116731
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_67579 : group 16 67579 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_165883 : group 16 165883 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_67579 : group 15 67579 := pair fSecond_16_67579 fSecond_16_165883
theorem fSecond_14_18427 : group 14 18427 := pair fSecond_15_18427 fSecond_15_67579
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_43003 : group 16 43003 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_141307 : group 16 141307 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_43003 : group 15 43003 := pair fSecond_16_43003 fSecond_16_141307
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_92155 : group 15 92155 := equip (split (back 0 83035) (split (slow 72) (slow 72))) (by decide) (by decide) (by decide +kernel)
theorem fSecond_14_43003 : group 14 43003 := pair fSecond_15_43003 fSecond_15_92155
theorem fSecond_13_18427 : group 13 18427 := pair fSecond_14_18427 fSecond_14_43003
theorem fSecond_12_6139 : group 12 6139 := pair fSecond_13_6139 fSecond_13_18427
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_13_12283 : group 13 12283 := equip (back 0 9839) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_14_24571 : group 14 24571 := equip (split (split (back 0 22141) (split (slow 72) (slow 72))) (back 0 44285)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_49147 : group 16 49147 := equip (split (slow 72) (back 1 221431)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_147451 : group 16 147451 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_49147 : group 15 49147 := pair fSecond_16_49147 fSecond_16_147451
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_98299 : group 15 98299 := equip (split (back 0 88571) (split (slow 72) (slow 72))) (by decide) (by decide) (by decide +kernel)
theorem fSecond_14_49147 : group 14 49147 := pair fSecond_15_49147 fSecond_15_98299
theorem fSecond_13_24571 : group 13 24571 := pair fSecond_14_24571 fSecond_14_49147
theorem fSecond_12_12283 : group 12 12283 := pair fSecond_13_12283 fSecond_13_24571
theorem fSecond_11_6139 : group 11 6139 := pair fSecond_12_6139 fSecond_12_12283
theorem fSecond_10_3067 : group 10 3067 := pair fSecond_11_3067 fSecond_11_6139
theorem fSecond_9_1531 : group 9 1531 := pair fSecond_10_1531 fSecond_10_3067
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_1_4 : group 1 4 := equip (back 0 2) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_1_2 : group 1 2 := equip (back 0 1) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_2_5 : group 2 5 := equip (back 0 4) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_5_11 : group 5 11 := equip (back 0 10) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_7_59 : group 7 59 := equip (back 0 38) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_14_251 : group 14 251 := equip (back 6 239) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_24827 : group 16 24827 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_123131 : group 16 123131 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_24827 : group 15 24827 := pair fSecond_16_24827 fSecond_16_123131
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_73979 : group 17 73979 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_270587 : group 17 270587 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_73979 : group 16 73979 := pair fSecond_17_73979 fSecond_17_270587
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_172283 : group 16 172283 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_73979 : group 15 73979 := pair fSecond_16_73979 fSecond_16_172283
theorem fSecond_14_24827 : group 14 24827 := pair fSecond_15_24827 fSecond_15_73979
theorem fSecond_13_251 : group 13 251 := pair fSecond_14_251 fSecond_14_24827
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_12539 : group 16 12539 := equip (split (back 9 11903) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_110843 : group 17 110843 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_307451 : group 17 307451 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_110843 : group 16 110843 := pair fSecond_17_110843 fSecond_17_307451
theorem fSecond_15_12539 : group 15 12539 := pair fSecond_16_12539 fSecond_16_110843
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_61691 : group 16 61691 := equip (back 8 58559) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_159995 : group 17 159995 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_356603 : group 17 356603 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_159995 : group 16 159995 := pair fSecond_17_159995 fSecond_17_356603
theorem fSecond_15_61691 : group 15 61691 := pair fSecond_16_61691 fSecond_16_159995
theorem fSecond_14_12539 : group 14 12539 := pair fSecond_15_12539 fSecond_15_61691
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_37115 : group 15 37115 := equip (back 7 35231) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_86267 : group 17 86267 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_282875 : group 17 282875 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_86267 : group 16 86267 := pair fSecond_17_86267 fSecond_17_282875
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_184571 : group 16 184571 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_86267 : group 15 86267 := pair fSecond_16_86267 fSecond_16_184571
theorem fSecond_14_37115 : group 14 37115 := pair fSecond_15_37115 fSecond_15_86267
theorem fSecond_13_12539 : group 13 12539 := pair fSecond_14_12539 fSecond_14_37115
theorem fSecond_12_251 : group 12 251 := pair fSecond_13_251 fSecond_13_12539
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_6395 : group 16 6395 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_104699 : group 16 104699 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_6395 : group 15 6395 := pair fSecond_16_6395 fSecond_16_104699
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_55547 : group 16 55547 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_153851 : group 17 153851 :=
  valid (p:=⟨17, 32, 32736, 15, 110, [(55,15),(105,15)], 293, 580⟩)
    (tree:=slow 72) (k:=17) (r:=153851) (by unfold Program.Pass;decide)
    (by decide) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_350459 : group 17 350459 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_153851 : group 16 153851 := pair fSecond_17_153851 fSecond_17_350459
theorem fSecond_15_55547 : group 15 55547 := pair fSecond_16_55547 fSecond_16_153851
theorem fSecond_14_6395 : group 14 6395 := pair fSecond_15_6395 fSecond_15_55547
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_30971 : group 15 30971 := equip (split (back 0 27907) (split (slow 72) (slow 72))) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_80123 : group 16 80123 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_178427 : group 16 178427 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_80123 : group 15 80123 := pair fSecond_16_80123 fSecond_16_178427
theorem fSecond_14_30971 : group 14 30971 := pair fSecond_15_30971 fSecond_15_80123
theorem fSecond_13_6395 : group 13 6395 := pair fSecond_14_6395 fSecond_14_30971
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_13_18683 : group 13 18683 := equip (back 5 17735) (by decide) (by decide) (by decide +kernel)
theorem fSecond_12_6395 : group 12 6395 := pair fSecond_13_6395 fSecond_13_18683
theorem fSecond_11_251 : group 11 251 := pair fSecond_12_251 fSecond_12_6395
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_3323 : group 16 3323 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_101627 : group 16 101627 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_3323 : group 15 3323 := pair fSecond_16_3323 fSecond_16_101627
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_52475 : group 15 52475 := equip (split (split (slow 72) (slow 72)) (back 0 135856)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_14_3323 : group 14 3323 := pair fSecond_15_3323 fSecond_15_52475
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_27899 : group 16 27899 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_126203 : group 16 126203 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_27899 : group 15 27899 := pair fSecond_16_27899 fSecond_16_126203
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_77051 : group 17 77051 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_273659 : group 17 273659 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_77051 : group 16 77051 := pair fSecond_17_77051 fSecond_17_273659
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_175355 : group 16 175355 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_77051 : group 15 77051 := pair fSecond_16_77051 fSecond_16_175355
theorem fSecond_14_27899 : group 14 27899 := pair fSecond_15_27899 fSecond_15_77051
theorem fSecond_13_3323 : group 13 3323 := pair fSecond_14_3323 fSecond_14_27899
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_15611 : group 15 15611 := equip (split (split (slow 72) (slow 72)) (back 0 102641)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_64763 : group 16 64763 := equip (split (slow 72) (back 1 235501)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_163067 : group 16 163067 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_64763 : group 15 64763 := pair fSecond_16_64763 fSecond_16_163067
theorem fSecond_14_15611 : group 14 15611 := pair fSecond_15_15611 fSecond_15_64763
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_14_40187 : group 14 40187 := equip (split (split (back 0 36211) (split (slow 72) (slow 72))) (back 0 53665)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_13_15611 : group 13 15611 := pair fSecond_14_15611 fSecond_14_40187
theorem fSecond_12_3323 : group 12 3323 := pair fSecond_13_3323 fSecond_13_15611
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_12_9467 : group 12 9467 := equip (back 4 8987) (by decide) (by decide) (by decide +kernel)
theorem fSecond_11_3323 : group 11 3323 := pair fSecond_12_3323 fSecond_12_9467
end FirstStops.Gate.UnitSecond
end
