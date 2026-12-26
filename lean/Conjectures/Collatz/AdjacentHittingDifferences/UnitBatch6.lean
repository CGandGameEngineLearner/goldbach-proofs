import Conjectures.Collatz.AdjacentHittingDifferences.Lanes

-- UnitSecondGroup18
section
namespace FirstStops.Gate.UnitSecond
open Book
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_11_1787 : group 11 1787 := equip (back 1 1273) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_13_4859 : group 13 4859 := equip (back 0 3893) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_14_17147 : group 14 17147 := equip (split (back 0 10301) (split (split (slow 72) (slow 72)) (back 0 148312))) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_41723 : group 15 41723 := equip (split (back 0 37595) (split (slow 72) (slow 72))) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_90875 : group 16 90875 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_189179 : group 16 189179 := equip (split (back 1 170455) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_90875 : group 15 90875 := pair fSecond_16_90875 fSecond_16_189179
theorem fSecond_14_41723 : group 14 41723 := pair fSecond_15_41723 fSecond_15_90875
theorem fSecond_13_17147 : group 13 17147 := pair fSecond_14_17147 fSecond_14_41723
theorem fSecond_12_4859 : group 12 4859 := pair fSecond_13_4859 fSecond_13_17147
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_11003 : group 16 11003 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_109307 : group 16 109307 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_11003 : group 15 11003 := pair fSecond_16_11003 fSecond_16_109307
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_60155 : group 16 60155 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_158459 : group 17 158459 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_355067 : group 17 355067 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_158459 : group 16 158459 := pair fSecond_17_158459 fSecond_17_355067
theorem fSecond_15_60155 : group 15 60155 := pair fSecond_16_60155 fSecond_16_158459
theorem fSecond_14_11003 : group 14 11003 := pair fSecond_15_11003 fSecond_15_60155
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_35579 : group 15 35579 := equip (split (back 0 32059) (split (slow 72) (slow 72))) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_84731 : group 16 84731 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_183035 : group 16 183035 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_84731 : group 15 84731 := pair fSecond_16_84731 fSecond_16_183035
theorem fSecond_14_35579 : group 14 35579 := pair fSecond_15_35579 fSecond_15_84731
theorem fSecond_13_11003 : group 13 11003 := pair fSecond_14_11003 fSecond_14_35579
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_14_23291 : group 14 23291 := equip (back 1 18655) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_47867 : group 16 47867 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_146171 : group 16 146171 := equip (split (slow 72) (back 1 308851)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_47867 : group 15 47867 := pair fSecond_16_47867 fSecond_16_146171
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_97019 : group 15 97019 := equip (split (split (slow 72) (slow 72)) (back 0 175991)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_14_47867 : group 14 47867 := pair fSecond_15_47867 fSecond_15_97019
theorem fSecond_13_23291 : group 13 23291 := pair fSecond_14_23291 fSecond_14_47867
theorem fSecond_12_11003 : group 12 11003 := pair fSecond_13_11003 fSecond_13_23291
theorem fSecond_11_4859 : group 11 4859 := pair fSecond_12_4859 fSecond_12_11003
theorem fSecond_10_1787 : group 10 1787 := pair fSecond_11_1787 fSecond_11_4859
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_12_1019 : group 12 1019 := equip (back 0 545) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_14_7163 : group 14 7163 := equip (split (back 0 4304) (split (back 0 50743) (split (slow 72) (slow 72)))) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_31739 : group 15 31739 := equip (split (split (slow 72) (slow 72)) (back 0 117173)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_80891 : group 16 80891 := equip (split (slow 72) (back 1 250033)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_179195 : group 16 179195 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_80891 : group 15 80891 := pair fSecond_16_80891 fSecond_16_179195
theorem fSecond_14_31739 : group 14 31739 := pair fSecond_15_31739 fSecond_15_80891
theorem fSecond_13_7163 : group 13 7163 := pair fSecond_14_7163 fSecond_14_31739
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_13_19451 : group 13 19451 := equip (back 0 15580) (by decide) (by decide) (by decide +kernel)
theorem fSecond_12_7163 : group 12 7163 := pair fSecond_13_7163 fSecond_13_19451
theorem fSecond_11_1019 : group 11 1019 := pair fSecond_12_1019 fSecond_12_7163
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_13_4091 : group 13 4091 := equip (back 0 3278) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_16379 : group 16 16379 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_114683 : group 16 114683 := equip (split (back 1 103333) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_16379 : group 15 16379 := pair fSecond_16_16379 fSecond_16_114683
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_65531 : group 15 65531 := equip (split (split (slow 72) (slow 72)) (back 0 147620)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_14_16379 : group 14 16379 := pair fSecond_15_16379 fSecond_15_65531
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_14_40955 : group 14 40955 := equip (split (back 0 24602) (split (back 0 81190) (split (slow 72) (slow 72)))) (by decide) (by decide) (by decide +kernel)
theorem fSecond_13_16379 : group 13 16379 := pair fSecond_14_16379 fSecond_14_40955
theorem fSecond_12_4091 : group 12 4091 := pair fSecond_13_4091 fSecond_13_16379
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_10235 : group 16 10235 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_108539 : group 16 108539 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_10235 : group 15 10235 := pair fSecond_16_10235 fSecond_16_108539
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_59387 : group 15 59387 := equip (split (split (slow 72) (slow 72)) (back 0 142084)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_14_10235 : group 14 10235 := pair fSecond_15_10235 fSecond_15_59387
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_34811 : group 16 34811 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_133115 : group 16 133115 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_34811 : group 15 34811 := pair fSecond_16_34811 fSecond_16_133115
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_83963 : group 17 83963 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_280571 : group 17 280571 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_83963 : group 16 83963 := pair fSecond_17_83963 fSecond_17_280571
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_182267 : group 16 182267 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_83963 : group 15 83963 := pair fSecond_16_83963 fSecond_16_182267
theorem fSecond_14_34811 : group 14 34811 := pair fSecond_15_34811 fSecond_15_83963
theorem fSecond_13_10235 : group 13 10235 := pair fSecond_14_10235 fSecond_14_34811
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_22523 : group 15 22523 := equip (split (split (slow 72) (slow 72)) (back 0 108869)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_71675 : group 16 71675 := equip (split (slow 72) (back 1 241729)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_169979 : group 16 169979 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_71675 : group 15 71675 := pair fSecond_16_71675 fSecond_16_169979
theorem fSecond_14_22523 : group 14 22523 := pair fSecond_15_22523 fSecond_15_71675
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_14_47099 : group 14 47099 := equip (back 1 37723) (by decide) (by decide) (by decide +kernel)
theorem fSecond_13_22523 : group 13 22523 := pair fSecond_14_22523 fSecond_14_47099
theorem fSecond_12_10235 : group 12 10235 := pair fSecond_13_10235 fSecond_13_22523
theorem fSecond_11_4091 : group 11 4091 := pair fSecond_12_4091 fSecond_12_10235
theorem fSecond_10_1019 : group 10 1019 := pair fSecond_11_1019 fSecond_11_4091
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_10_2555 : group 10 2555 := equip (back 0 1820) (by decide) (by decide) (by decide +kernel)
theorem fSecond_9_1019 : group 9 1019 := pair fSecond_10_1019 fSecond_10_2555
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_8_635 : group 8 635 := equip (back 0 604) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_155 : group 15 155 := equip (split (split (slow 72) (slow 72)) (back 0 88715)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_49307 : group 16 49307 := equip (split (slow 72) (back 1 221575)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_147611 : group 16 147611 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_49307 : group 15 49307 := pair fSecond_16_49307 fSecond_16_147611
theorem fSecond_14_155 : group 14 155 := pair fSecond_15_155 fSecond_15_49307
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_14_24731 : group 14 24731 := equip (split (split (back 0 22285) (split (slow 72) (slow 72))) (back 0 44381)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_13_155 : group 13 155 := pair fSecond_14_155 fSecond_14_24731
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_13_12443 : group 13 12443 := equip (back 0 9967) (by decide) (by decide) (by decide +kernel)
theorem fSecond_12_155 : group 12 155 := pair fSecond_13_155 fSecond_13_12443
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_12_6299 : group 12 6299 := equip (back 0 3364) (by decide) (by decide) (by decide +kernel)
theorem fSecond_11_155 : group 11 155 := pair fSecond_12_155 fSecond_12_6299
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_3227 : group 16 3227 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_101531 : group 16 101531 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_3227 : group 15 3227 := pair fSecond_16_3227 fSecond_16_101531
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_52379 : group 17 52379 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_248987 : group 17 248987 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_52379 : group 16 52379 := pair fSecond_17_52379 fSecond_17_248987
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_150683 : group 16 150683 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_52379 : group 15 52379 := pair fSecond_16_52379 fSecond_16_150683
theorem fSecond_14_3227 : group 14 3227 := pair fSecond_15_3227 fSecond_15_52379
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_27803 : group 15 27803 := equip (split (split (slow 72) (slow 72)) (back 0 113626)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_76955 : group 16 76955 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_175259 : group 16 175259 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_76955 : group 15 76955 := pair fSecond_16_76955 fSecond_16_175259
theorem fSecond_14_27803 : group 14 27803 := pair fSecond_15_27803 fSecond_15_76955
theorem fSecond_13_3227 : group 13 3227 := pair fSecond_14_3227 fSecond_14_27803
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_14_15515 : group 14 15515 := equip (back 1 12427) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_40091 : group 16 40091 := equip (split (slow 72) (back 1 213271)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_138395 : group 16 138395 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_40091 : group 15 40091 := pair fSecond_16_40091 fSecond_16_138395
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_89243 : group 15 89243 := equip (split (back 0 80411) (split (slow 72) (slow 72))) (by decide) (by decide) (by decide +kernel)
theorem fSecond_14_40091 : group 14 40091 := pair fSecond_15_40091 fSecond_15_89243
theorem fSecond_13_15515 : group 13 15515 := pair fSecond_14_15515 fSecond_14_40091
theorem fSecond_12_3227 : group 12 3227 := pair fSecond_13_3227 fSecond_13_15515
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_14_9371 : group 14 9371 := equip (split (back 0 5630) (split (back 0 52732) (split (slow 72) (slow 72)))) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_33947 : group 15 33947 := equip (split (split (slow 72) (slow 72)) (back 0 119162)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_83099 : group 16 83099 := equip (split (back 1 74875) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_181403 : group 16 181403 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_83099 : group 15 83099 := pair fSecond_16_83099 fSecond_16_181403
theorem fSecond_14_33947 : group 14 33947 := pair fSecond_15_33947 fSecond_15_83099
theorem fSecond_13_9371 : group 13 9371 := pair fSecond_14_9371 fSecond_14_33947
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_13_21659 : group 13 21659 := equip (back 0 17348) (by decide) (by decide) (by decide +kernel)
theorem fSecond_12_9371 : group 12 9371 := pair fSecond_13_9371 fSecond_13_21659
theorem fSecond_11_3227 : group 11 3227 := pair fSecond_12_3227 fSecond_12_9371
theorem fSecond_10_155 : group 10 155 := pair fSecond_11_155 fSecond_11_3227
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_1691 : group 16 1691 := equip (split (back 1 1525) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_99995 : group 16 99995 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_1691 : group 15 1691 := pair fSecond_16_1691 fSecond_16_99995
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_50843 : group 15 50843 := equip (split (back 0 45812) (split (slow 72) (slow 72))) (by decide) (by decide) (by decide +kernel)
theorem fSecond_14_1691 : group 14 1691 := pair fSecond_15_1691 fSecond_15_50843
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_14_26267 : group 14 26267 := equip (split (back 0 15779) (split (split (slow 72) (slow 72)) (back 0 156529))) (by decide) (by decide) (by decide +kernel)
theorem fSecond_13_1691 : group 13 1691 := pair fSecond_14_1691 fSecond_14_26267
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_13_13979 : group 13 13979 := equip (back 0 11197) (by decide) (by decide) (by decide +kernel)
theorem fSecond_12_1691 : group 12 1691 := pair fSecond_13_1691 fSecond_13_13979
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_7835 : group 15 7835 := equip (split (back 0 7061) (split (slow 72) (slow 72))) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_56987 : group 16 56987 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_155291 : group 16 155291 := equip (split (back 1 139921) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_56987 : group 15 56987 := pair fSecond_16_56987 fSecond_16_155291
theorem fSecond_14_7835 : group 14 7835 := pair fSecond_15_7835 fSecond_15_56987
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_14_32411 : group 14 32411 := equip (split (split (split (slow 72) (slow 72)) (back 0 117778)) (back 0 48994)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_13_7835 : group 13 7835 := pair fSecond_14_7835 fSecond_14_32411
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_20123 : group 16 20123 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_118427 : group 16 118427 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_20123 : group 15 20123 := pair fSecond_16_20123 fSecond_16_118427
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_69275 : group 16 69275 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_167579 : group 17 167579 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_364187 : group 17 364187 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_167579 : group 16 167579 := pair fSecond_17_167579 fSecond_17_364187
theorem fSecond_15_69275 : group 15 69275 := pair fSecond_16_69275 fSecond_16_167579
theorem fSecond_14_20123 : group 14 20123 := pair fSecond_15_20123 fSecond_15_69275
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_44699 : group 15 44699 := equip (split (back 0 40276) (split (slow 72) (slow 72))) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_93851 : group 16 93851 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_192155 : group 16 192155 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_93851 : group 15 93851 := pair fSecond_16_93851 fSecond_16_192155
theorem fSecond_14_44699 : group 14 44699 := pair fSecond_15_44699 fSecond_15_93851
theorem fSecond_13_20123 : group 13 20123 := pair fSecond_14_20123 fSecond_14_44699
theorem fSecond_12_7835 : group 12 7835 := pair fSecond_13_7835 fSecond_13_20123
theorem fSecond_11_1691 : group 11 1691 := pair fSecond_12_1691 fSecond_12_7835
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_4763 : group 17 4763 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_201371 : group 17 201371 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_4763 : group 16 4763 := pair fSecond_17_4763 fSecond_17_201371
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_103067 : group 17 103067 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_299675 : group 17 299675 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_103067 : group 16 103067 := pair fSecond_17_103067 fSecond_17_299675
theorem fSecond_15_4763 : group 15 4763 := pair fSecond_16_4763 fSecond_16_103067
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_53915 : group 17 53915 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_250523 : group 17 250523 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_53915 : group 16 53915 := pair fSecond_17_53915 fSecond_17_250523
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_152219 : group 16 152219 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_53915 : group 15 53915 := pair fSecond_16_53915 fSecond_16_152219
theorem fSecond_14_4763 : group 14 4763 := pair fSecond_15_4763 fSecond_15_53915
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_29339 : group 16 29339 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_127643 : group 16 127643 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_29339 : group 15 29339 := pair fSecond_16_29339 fSecond_16_127643
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_78491 : group 16 78491 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_176795 : group 17 176795 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_373403 : group 17 373403 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_176795 : group 16 176795 := pair fSecond_17_176795 fSecond_17_373403
theorem fSecond_15_78491 : group 15 78491 := pair fSecond_16_78491 fSecond_16_176795
theorem fSecond_14_29339 : group 14 29339 := pair fSecond_15_29339 fSecond_15_78491
theorem fSecond_13_4763 : group 13 4763 := pair fSecond_14_4763 fSecond_14_29339
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_17051 : group 16 17051 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_115355 : group 16 115355 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_17051 : group 15 17051 := pair fSecond_16_17051 fSecond_16_115355
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_66203 : group 16 66203 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_164507 : group 17 164507 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_361115 : group 17 361115 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_164507 : group 16 164507 := pair fSecond_17_164507 fSecond_17_361115
theorem fSecond_15_66203 : group 15 66203 := pair fSecond_16_66203 fSecond_16_164507
theorem fSecond_14_17051 : group 14 17051 := pair fSecond_15_17051 fSecond_15_66203
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_41627 : group 15 41627 := equip (split (back 0 37508) (split (slow 72) (slow 72))) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_90779 : group 16 90779 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_189083 : group 16 189083 := equip (split (slow 72) (back 1 347515)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_90779 : group 15 90779 := pair fSecond_16_90779 fSecond_16_189083
theorem fSecond_14_41627 : group 14 41627 := pair fSecond_15_41627 fSecond_15_90779
theorem fSecond_13_17051 : group 13 17051 := pair fSecond_14_17051 fSecond_14_41627
theorem fSecond_12_4763 : group 12 4763 := pair fSecond_13_4763 fSecond_13_17051
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_14_10907 : group 14 10907 := equip (split (split (back 0 9829) (split (slow 72) (slow 72))) (back 0 36077)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_35483 : group 16 35483 := equip (split (slow 72) (back 1 209119)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_133787 : group 16 133787 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_35483 : group 15 35483 := pair fSecond_16_35483 fSecond_16_133787
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_84635 : group 15 84635 := equip (split (back 0 76259) (split (slow 72) (slow 72))) (by decide) (by decide) (by decide +kernel)
theorem fSecond_14_35483 : group 14 35483 := pair fSecond_15_35483 fSecond_15_84635
theorem fSecond_13_10907 : group 13 10907 := pair fSecond_14_10907 fSecond_14_35483
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_23195 : group 15 23195 := equip (split (split (slow 72) (slow 72)) (back 0 109474)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_72347 : group 16 72347 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_170651 : group 16 170651 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_72347 : group 15 72347 := pair fSecond_16_72347 fSecond_16_170651
theorem fSecond_14_23195 : group 14 23195 := pair fSecond_15_23195 fSecond_15_72347
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_47771 : group 17 47771 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_244379 : group 17 244379 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_47771 : group 16 47771 := pair fSecond_17_47771 fSecond_17_244379
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_146075 : group 16 146075 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_47771 : group 15 47771 := pair fSecond_16_47771 fSecond_16_146075
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_96923 : group 16 96923 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_195227 : group 16 195227 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_96923 : group 15 96923 := pair fSecond_16_96923 fSecond_16_195227
theorem fSecond_14_47771 : group 14 47771 := pair fSecond_15_47771 fSecond_15_96923
theorem fSecond_13_23195 : group 13 23195 := pair fSecond_14_23195 fSecond_14_47771
theorem fSecond_12_10907 : group 12 10907 := pair fSecond_13_10907 fSecond_13_23195
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_9_923 : group 9 923 := equip (back 1 877) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_10_539 : group 10 539 := equip (back 5 455) (by decide) (by decide) (by decide +kernel)
end FirstStops.Gate.UnitSecond
end

-- UnitSecondGroup19
section
namespace FirstStops.Gate.UnitSecond
open Book
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_13_2075 : group 13 2075 := equip (back 0 1663) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_14_14363 : group 14 14363 := equip (split (split (back 0 12943) (split (slow 72) (slow 72))) (back 0 38153)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_38939 : group 16 38939 := equip (split (slow 72) (back 1 212233)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_137243 : group 16 137243 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_38939 : group 15 38939 := pair fSecond_16_38939 fSecond_16_137243
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_88091 : group 15 88091 := equip (split (back 0 79373) (split (slow 72) (slow 72))) (by decide) (by decide) (by decide +kernel)
theorem fSecond_14_38939 : group 14 38939 := pair fSecond_15_38939 fSecond_15_88091
theorem fSecond_13_14363 : group 13 14363 := pair fSecond_14_14363 fSecond_14_38939
theorem fSecond_12_2075 : group 12 2075 := pair fSecond_13_2075 fSecond_13_14363
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_8219 : group 17 8219 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_204827 : group 17 204827 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_8219 : group 16 8219 := pair fSecond_17_8219 fSecond_17_204827
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_106523 : group 16 106523 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_8219 : group 15 8219 := pair fSecond_16_8219 fSecond_16_106523
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_57371 : group 16 57371 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_155675 : group 16 155675 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_57371 : group 15 57371 := pair fSecond_16_57371 fSecond_16_155675
theorem fSecond_14_8219 : group 14 8219 := pair fSecond_15_8219 fSecond_15_57371
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_32795 : group 16 32795 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_131099 : group 16 131099 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_32795 : group 15 32795 := pair fSecond_16_32795 fSecond_16_131099
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_81947 : group 15 81947 := equip (split (back 0 73837) (split (slow 72) (slow 72))) (by decide) (by decide) (by decide +kernel)
theorem fSecond_14_32795 : group 14 32795 := pair fSecond_15_32795 fSecond_15_81947
theorem fSecond_13_8219 : group 13 8219 := pair fSecond_14_8219 fSecond_14_32795
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_14_20507 : group 14 20507 := equip (split (back 0 12319) (split (split (slow 72) (slow 72)) (back 0 151339))) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_45083 : group 15 45083 := equip (split (back 0 40622) (split (slow 72) (slow 72))) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_94235 : group 16 94235 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_192539 : group 16 192539 := equip (split (slow 72) (back 1 350629)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_94235 : group 15 94235 := pair fSecond_16_94235 fSecond_16_192539
theorem fSecond_14_45083 : group 14 45083 := pair fSecond_15_45083 fSecond_15_94235
theorem fSecond_13_20507 : group 13 20507 := pair fSecond_14_20507 fSecond_14_45083
theorem fSecond_12_8219 : group 12 8219 := pair fSecond_13_8219 fSecond_13_20507
theorem fSecond_11_2075 : group 11 2075 := pair fSecond_12_2075 fSecond_12_8219
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_5147 : group 17 5147 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_201755 : group 17 201755 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_5147 : group 16 5147 := pair fSecond_17_5147 fSecond_17_201755
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_103451 : group 16 103451 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_5147 : group 15 5147 := pair fSecond_16_5147 fSecond_16_103451
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_54299 : group 16 54299 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_152603 : group 16 152603 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_54299 : group 15 54299 := pair fSecond_16_54299 fSecond_16_152603
theorem fSecond_14_5147 : group 14 5147 := pair fSecond_15_5147 fSecond_15_54299
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_29723 : group 16 29723 := equip (split (slow 72) (back 1 203929)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_128027 : group 16 128027 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_29723 : group 15 29723 := pair fSecond_16_29723 fSecond_16_128027
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_78875 : group 15 78875 := equip (split (back 0 71069) (split (slow 72) (slow 72))) (by decide) (by decide) (by decide +kernel)
theorem fSecond_14_29723 : group 14 29723 := pair fSecond_15_29723 fSecond_15_78875
theorem fSecond_13_5147 : group 13 5147 := pair fSecond_14_5147 fSecond_14_29723
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_17435 : group 17 17435 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_214043 : group 17 214043 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_17435 : group 16 17435 := pair fSecond_17_17435 fSecond_17_214043
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_115739 : group 16 115739 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_17435 : group 15 17435 := pair fSecond_16_17435 fSecond_16_115739
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_66587 : group 16 66587 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_164891 : group 16 164891 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_66587 : group 15 66587 := pair fSecond_16_66587 fSecond_16_164891
theorem fSecond_14_17435 : group 14 17435 := pair fSecond_15_17435 fSecond_15_66587
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_42011 : group 17 42011 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_238619 : group 17 238619 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_42011 : group 16 42011 := pair fSecond_17_42011 fSecond_17_238619
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_140315 : group 17 140315 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_336923 : group 17 336923 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_140315 : group 16 140315 := pair fSecond_17_140315 fSecond_17_336923
theorem fSecond_15_42011 : group 15 42011 := pair fSecond_16_42011 fSecond_16_140315
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_91163 : group 17 91163 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_287771 : group 17 287771 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_91163 : group 16 91163 := pair fSecond_17_91163 fSecond_17_287771
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_189467 : group 16 189467 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_91163 : group 15 91163 := pair fSecond_16_91163 fSecond_16_189467
theorem fSecond_14_42011 : group 14 42011 := pair fSecond_15_42011 fSecond_15_91163
theorem fSecond_13_17435 : group 13 17435 := pair fSecond_14_17435 fSecond_14_42011
theorem fSecond_12_5147 : group 12 5147 := pair fSecond_13_5147 fSecond_13_17435
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_11291 : group 16 11291 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_109595 : group 16 109595 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_11291 : group 15 11291 := pair fSecond_16_11291 fSecond_16_109595
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_60443 : group 15 60443 := equip (split (split (slow 72) (slow 72)) (back 0 143035)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_14_11291 : group 14 11291 := pair fSecond_15_11291 fSecond_15_60443
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_35867 : group 16 35867 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_134171 : group 16 134171 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_35867 : group 15 35867 := pair fSecond_16_35867 fSecond_16_134171
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_85019 : group 17 85019 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_281627 : group 17 281627 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_85019 : group 16 85019 := pair fSecond_17_85019 fSecond_17_281627
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_183323 : group 16 183323 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_85019 : group 15 85019 := pair fSecond_16_85019 fSecond_16_183323
theorem fSecond_14_35867 : group 14 35867 := pair fSecond_15_35867 fSecond_15_85019
theorem fSecond_13_11291 : group 13 11291 := pair fSecond_14_11291 fSecond_14_35867
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_23579 : group 15 23579 := equip (split (split (slow 72) (slow 72)) (back 0 109820)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_72731 : group 16 72731 := equip (split (back 1 65533) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_171035 : group 16 171035 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_72731 : group 15 72731 := pair fSecond_16_72731 fSecond_16_171035
theorem fSecond_14_23579 : group 14 23579 := pair fSecond_15_23579 fSecond_15_72731
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_14_48155 : group 14 48155 := equip (split (split (back 0 43390) (split (slow 72) (slow 72))) (back 0 58451)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_13_23579 : group 13 23579 := pair fSecond_14_23579 fSecond_14_48155
theorem fSecond_12_11291 : group 12 11291 := pair fSecond_13_11291 fSecond_13_23579
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_1307 : group 17 1307 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_197915 : group 17 197915 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_1307 : group 16 1307 := pair fSecond_17_1307 fSecond_17_197915
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_99611 : group 17 99611 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_296219 : group 17 296219 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_99611 : group 16 99611 := pair fSecond_17_99611 fSecond_17_296219
theorem fSecond_15_1307 : group 15 1307 := pair fSecond_16_1307 fSecond_16_99611
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_50459 : group 17 50459 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_247067 : group 17 247067 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_50459 : group 16 50459 := pair fSecond_17_50459 fSecond_17_247067
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_148763 : group 16 148763 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_50459 : group 15 50459 := pair fSecond_16_50459 fSecond_16_148763
theorem fSecond_14_1307 : group 14 1307 := pair fSecond_15_1307 fSecond_15_50459
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_25883 : group 16 25883 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_124187 : group 16 124187 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_25883 : group 15 25883 := pair fSecond_16_25883 fSecond_16_124187
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_75035 : group 16 75035 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_173339 : group 17 173339 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_369947 : group 17 369947 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_173339 : group 16 173339 := pair fSecond_17_173339 fSecond_17_369947
theorem fSecond_15_75035 : group 15 75035 := pair fSecond_16_75035 fSecond_16_173339
theorem fSecond_14_25883 : group 14 25883 := pair fSecond_15_25883 fSecond_15_75035
theorem fSecond_13_1307 : group 13 1307 := pair fSecond_14_1307 fSecond_14_25883
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_13595 : group 16 13595 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_111899 : group 16 111899 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_13595 : group 15 13595 := pair fSecond_16_13595 fSecond_16_111899
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_62747 : group 16 62747 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_161051 : group 17 161051 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_357659 : group 17 357659 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_161051 : group 16 161051 := pair fSecond_17_161051 fSecond_17_357659
theorem fSecond_15_62747 : group 15 62747 := pair fSecond_16_62747 fSecond_16_161051
theorem fSecond_14_13595 : group 14 13595 := pair fSecond_15_13595 fSecond_15_62747
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_38171 : group 15 38171 := equip (split (back 0 34394) (split (slow 72) (slow 72))) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_87323 : group 16 87323 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_185627 : group 16 185627 := equip (split (slow 72) (back 1 344401)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_87323 : group 15 87323 := pair fSecond_16_87323 fSecond_16_185627
theorem fSecond_14_38171 : group 14 38171 := pair fSecond_15_38171 fSecond_15_87323
theorem fSecond_13_13595 : group 13 13595 := pair fSecond_14_13595 fSecond_14_38171
theorem fSecond_12_1307 : group 12 1307 := pair fSecond_13_1307 fSecond_13_13595
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_14_7451 : group 14 7451 := equip (split (split (back 0 6715) (split (slow 72) (slow 72))) (back 0 34001)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_32027 : group 16 32027 := equip (split (slow 72) (back 1 206005)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_130331 : group 16 130331 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_32027 : group 15 32027 := pair fSecond_16_32027 fSecond_16_130331
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_81179 : group 15 81179 := equip (split (back 0 73145) (split (slow 72) (slow 72))) (by decide) (by decide) (by decide +kernel)
theorem fSecond_14_32027 : group 14 32027 := pair fSecond_15_32027 fSecond_15_81179
theorem fSecond_13_7451 : group 13 7451 := pair fSecond_14_7451 fSecond_14_32027
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_19739 : group 15 19739 := equip (split (split (slow 72) (slow 72)) (back 0 106360)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_68891 : group 16 68891 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_167195 : group 16 167195 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_68891 : group 15 68891 := pair fSecond_16_68891 fSecond_16_167195
theorem fSecond_14_19739 : group 14 19739 := pair fSecond_15_19739 fSecond_15_68891
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_44315 : group 17 44315 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_240923 : group 17 240923 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_44315 : group 16 44315 := pair fSecond_17_44315 fSecond_17_240923
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_142619 : group 16 142619 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_44315 : group 15 44315 := pair fSecond_16_44315 fSecond_16_142619
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_93467 : group 16 93467 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_191771 : group 16 191771 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_93467 : group 15 93467 := pair fSecond_16_93467 fSecond_16_191771
theorem fSecond_14_44315 : group 14 44315 := pair fSecond_15_44315 fSecond_15_93467
theorem fSecond_13_19739 : group 13 19739 := pair fSecond_14_19739 fSecond_14_44315
theorem fSecond_12_7451 : group 12 7451 := pair fSecond_13_7451 fSecond_13_19739
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_11_4379 : group 11 4379 := equip (back 6 3695) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_2843 : group 17 2843 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_199451 : group 17 199451 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_2843 : group 16 2843 := pair fSecond_17_2843 fSecond_17_199451
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_101147 : group 16 101147 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_2843 : group 15 2843 := pair fSecond_16_2843 fSecond_16_101147
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_51995 : group 16 51995 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_150299 : group 16 150299 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_51995 : group 15 51995 := pair fSecond_16_51995 fSecond_16_150299
theorem fSecond_14_2843 : group 14 2843 := pair fSecond_15_2843 fSecond_15_51995
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_27419 : group 16 27419 := equip (split (slow 72) (back 1 201853)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_125723 : group 16 125723 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_27419 : group 15 27419 := pair fSecond_16_27419 fSecond_16_125723
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_76571 : group 15 76571 := equip (split (back 0 68993) (split (slow 72) (slow 72))) (by decide) (by decide) (by decide +kernel)
theorem fSecond_14_27419 : group 14 27419 := pair fSecond_15_27419 fSecond_15_76571
theorem fSecond_13_2843 : group 13 2843 := pair fSecond_14_2843 fSecond_14_27419
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_15131 : group 17 15131 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_211739 : group 17 211739 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_15131 : group 16 15131 := pair fSecond_17_15131 fSecond_17_211739
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_113435 : group 16 113435 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_15131 : group 15 15131 := pair fSecond_16_15131 fSecond_16_113435
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_64283 : group 16 64283 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_162587 : group 16 162587 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_64283 : group 15 64283 := pair fSecond_16_64283 fSecond_16_162587
theorem fSecond_14_15131 : group 14 15131 := pair fSecond_15_15131 fSecond_15_64283
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_39707 : group 17 39707 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_236315 : group 17 236315 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_39707 : group 16 39707 := pair fSecond_17_39707 fSecond_17_236315
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_138011 : group 17 138011 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_334619 : group 17 334619 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_138011 : group 16 138011 := pair fSecond_17_138011 fSecond_17_334619
theorem fSecond_15_39707 : group 15 39707 := pair fSecond_16_39707 fSecond_16_138011
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_88859 : group 17 88859 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_285467 : group 17 285467 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_88859 : group 16 88859 := pair fSecond_17_88859 fSecond_17_285467
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_187163 : group 16 187163 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_88859 : group 15 88859 := pair fSecond_16_88859 fSecond_16_187163
theorem fSecond_14_39707 : group 14 39707 := pair fSecond_15_39707 fSecond_15_88859
theorem fSecond_13_15131 : group 13 15131 := pair fSecond_14_15131 fSecond_14_39707
theorem fSecond_12_2843 : group 12 2843 := pair fSecond_13_2843 fSecond_13_15131
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_12_8987 : group 12 8987 := equip (back 7 7583) (by decide) (by decide) (by decide +kernel)
theorem fSecond_11_2843 : group 11 2843 := pair fSecond_12_2843 fSecond_12_8987
end FirstStops.Gate.UnitSecond
end

-- UnitSecondGroup20
section
namespace FirstStops.Gate.UnitSecond
open Book
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_5915 : group 17 5915 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_202523 : group 17 202523 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_5915 : group 16 5915 := pair fSecond_17_5915 fSecond_17_202523
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_104219 : group 17 104219 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_300827 : group 17 300827 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_104219 : group 16 104219 := pair fSecond_17_104219 fSecond_17_300827
theorem fSecond_15_5915 : group 15 5915 := pair fSecond_16_5915 fSecond_16_104219
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_55067 : group 16 55067 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_153371 : group 17 153371 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_349979 : group 17 349979 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_153371 : group 16 153371 := pair fSecond_17_153371 fSecond_17_349979
theorem fSecond_15_55067 : group 15 55067 := pair fSecond_16_55067 fSecond_16_153371
theorem fSecond_14_5915 : group 14 5915 := pair fSecond_15_5915 fSecond_15_55067
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_14_30491 : group 14 30491 := equip (back 9 25727) (by decide) (by decide) (by decide +kernel)
theorem fSecond_13_5915 : group 13 5915 := pair fSecond_14_5915 fSecond_14_30491
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_18203 : group 16 18203 := equip (split (back 12 15359) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_116507 : group 17 116507 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_313115 : group 17 313115 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_116507 : group 16 116507 := pair fSecond_17_116507 fSecond_17_313115
theorem fSecond_15_18203 : group 15 18203 := pair fSecond_16_18203 fSecond_16_116507
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_67355 : group 17 67355 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_263963 : group 17 263963 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_67355 : group 16 67355 := pair fSecond_17_67355 fSecond_17_263963
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_165659 : group 16 165659 := equip (back 11 139775) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_67355 : group 15 67355 := pair fSecond_16_67355 fSecond_16_165659
theorem fSecond_14_18203 : group 14 18203 := pair fSecond_15_18203 fSecond_15_67355
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_42779 : group 17 42779 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_239387 : group 17 239387 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_42779 : group 16 42779 := pair fSecond_17_42779 fSecond_17_239387
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_141083 : group 17 141083 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_337691 : group 17 337691 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_141083 : group 16 141083 := pair fSecond_17_141083 fSecond_17_337691
theorem fSecond_15_42779 : group 15 42779 := pair fSecond_16_42779 fSecond_16_141083
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_91931 : group 15 91931 := equip (back 10 77567) (by decide) (by decide) (by decide +kernel)
theorem fSecond_14_42779 : group 14 42779 := pair fSecond_15_42779 fSecond_15_91931
theorem fSecond_13_18203 : group 13 18203 := pair fSecond_14_18203 fSecond_14_42779
theorem fSecond_12_5915 : group 12 5915 := pair fSecond_13_5915 fSecond_13_18203
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_13_12059 : group 13 12059 := equip (back 8 10175) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_24347 : group 16 24347 := equip (split (slow 72) (back 1 199085)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_122651 : group 16 122651 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_24347 : group 15 24347 := pair fSecond_16_24347 fSecond_16_122651
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_73499 : group 16 73499 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_171803 : group 17 171803 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_368411 : group 17 368411 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_171803 : group 16 171803 := pair fSecond_17_171803 fSecond_17_368411
theorem fSecond_15_73499 : group 15 73499 := pair fSecond_16_73499 fSecond_16_171803
theorem fSecond_14_24347 : group 14 24347 := pair fSecond_15_24347 fSecond_15_73499
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_48923 : group 17 48923 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_245531 : group 17 245531 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_48923 : group 16 48923 := pair fSecond_17_48923 fSecond_17_245531
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_147227 : group 16 147227 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_48923 : group 15 48923 := pair fSecond_16_48923 fSecond_16_147227
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_98075 : group 17 98075 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_294683 : group 17 294683 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_98075 : group 16 98075 := pair fSecond_17_98075 fSecond_17_294683
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_196379 : group 17 196379 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_392987 : group 17 392987 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_196379 : group 16 196379 := pair fSecond_17_196379 fSecond_17_392987
theorem fSecond_15_98075 : group 15 98075 := pair fSecond_16_98075 fSecond_16_196379
theorem fSecond_14_48923 : group 14 48923 := pair fSecond_15_48923 fSecond_15_98075
theorem fSecond_13_24347 : group 13 24347 := pair fSecond_14_24347 fSecond_14_48923
theorem fSecond_12_12059 : group 12 12059 := pair fSecond_13_12059 fSecond_13_24347
theorem fSecond_11_5915 : group 11 5915 := pair fSecond_12_5915 fSecond_12_12059
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_10_347 : group 10 347 := equip (back 0 248) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_1883 : group 15 1883 := equip (split (split (slow 72) (slow 72)) (back 0 90272)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_51035 : group 16 51035 := equip (split (back 1 45985) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_149339 : group 16 149339 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_51035 : group 15 51035 := pair fSecond_16_51035 fSecond_16_149339
theorem fSecond_14_1883 : group 14 1883 := pair fSecond_15_1883 fSecond_15_51035
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_14_26459 : group 14 26459 := equip (split (split (back 0 23842) (split (slow 72) (slow 72))) (back 0 45419)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_13_1883 : group 13 1883 := pair fSecond_14_1883 fSecond_14_26459
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_13_14171 : group 13 14171 := equip (back 0 11351) (by decide) (by decide) (by decide +kernel)
theorem fSecond_12_1883 : group 12 1883 := pair fSecond_13_1883 fSecond_13_14171
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_8027 : group 16 8027 := equip (split (slow 72) (back 1 184381)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_106331 : group 16 106331 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_8027 : group 15 8027 := pair fSecond_16_8027 fSecond_16_106331
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_57179 : group 15 57179 := equip (split (back 0 51521) (split (slow 72) (slow 72))) (by decide) (by decide) (by decide +kernel)
theorem fSecond_14_8027 : group 14 8027 := pair fSecond_15_8027 fSecond_15_57179
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_14_32603 : group 14 32603 := equip (back 1 26113) (by decide) (by decide) (by decide +kernel)
theorem fSecond_13_8027 : group 13 8027 := pair fSecond_14_8027 fSecond_14_32603
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_20315 : group 17 20315 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_216923 : group 17 216923 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_20315 : group 16 20315 := pair fSecond_17_20315 fSecond_17_216923
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_118619 : group 16 118619 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_20315 : group 15 20315 := pair fSecond_16_20315 fSecond_16_118619
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_69467 : group 16 69467 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_167771 : group 16 167771 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_69467 : group 15 69467 := pair fSecond_16_69467 fSecond_16_167771
theorem fSecond_14_20315 : group 14 20315 := pair fSecond_15_20315 fSecond_15_69467
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_44891 : group 16 44891 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_143195 : group 16 143195 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_44891 : group 15 44891 := pair fSecond_16_44891 fSecond_16_143195
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_94043 : group 15 94043 := equip (split (back 0 84736) (split (slow 72) (slow 72))) (by decide) (by decide) (by decide +kernel)
theorem fSecond_14_44891 : group 14 44891 := pair fSecond_15_44891 fSecond_15_94043
theorem fSecond_13_20315 : group 13 20315 := pair fSecond_14_20315 fSecond_14_44891
theorem fSecond_12_8027 : group 12 8027 := pair fSecond_13_8027 fSecond_13_20315
theorem fSecond_11_1883 : group 11 1883 := pair fSecond_12_1883 fSecond_12_8027
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_13_4955 : group 13 4955 := equip (back 0 3970) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_17243 : group 16 17243 := equip (split (slow 72) (back 1 192685)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_115547 : group 16 115547 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_17243 : group 15 17243 := pair fSecond_16_17243 fSecond_16_115547
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_66395 : group 15 66395 := equip (split (back 0 59825) (split (slow 72) (slow 72))) (by decide) (by decide) (by decide +kernel)
theorem fSecond_14_17243 : group 14 17243 := pair fSecond_15_17243 fSecond_15_66395
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_14_41819 : group 14 41819 := equip (split (back 0 25121) (split (split (slow 72) (slow 72)) (back 0 170542))) (by decide) (by decide) (by decide +kernel)
theorem fSecond_13_17243 : group 13 17243 := pair fSecond_14_17243 fSecond_14_41819
theorem fSecond_12_4955 : group 12 4955 := pair fSecond_13_4955 fSecond_13_17243
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_12_11099 : group 12 11099 := equip (back 0 5927) (by decide) (by decide) (by decide +kernel)
theorem fSecond_11_4955 : group 11 4955 := pair fSecond_12_4955 fSecond_12_11099
theorem fSecond_10_1883 : group 10 1883 := pair fSecond_11_1883 fSecond_11_4955
theorem fSecond_9_347 : group 9 347 := pair fSecond_10_347 fSecond_10_1883
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_1115 : group 16 1115 := equip (split (slow 72) (back 1 178153)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_99419 : group 16 99419 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_1115 : group 15 1115 := pair fSecond_16_1115 fSecond_16_99419
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_50267 : group 15 50267 := equip (split (back 0 45293) (split (slow 72) (slow 72))) (by decide) (by decide) (by decide +kernel)
theorem fSecond_14_1115 : group 14 1115 := pair fSecond_15_1115 fSecond_15_50267
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_14_25691 : group 14 25691 := equip (split (back 0 15433) (split (split (slow 72) (slow 72)) (back 0 156010))) (by decide) (by decide) (by decide +kernel)
theorem fSecond_13_1115 : group 13 1115 := pair fSecond_14_1115 fSecond_14_25691
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_13403 : group 17 13403 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_210011 : group 17 210011 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_13403 : group 16 13403 := pair fSecond_17_13403 fSecond_17_210011
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_111707 : group 16 111707 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_13403 : group 15 13403 := pair fSecond_16_13403 fSecond_16_111707
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_62555 : group 16 62555 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_160859 : group 16 160859 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_62555 : group 15 62555 := pair fSecond_16_62555 fSecond_16_160859
theorem fSecond_14_13403 : group 14 13403 := pair fSecond_15_13403 fSecond_15_62555
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_37979 : group 16 37979 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_136283 : group 16 136283 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_37979 : group 15 37979 := pair fSecond_16_37979 fSecond_16_136283
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_87131 : group 15 87131 := equip (split (back 0 78508) (split (slow 72) (slow 72))) (by decide) (by decide) (by decide +kernel)
theorem fSecond_14_37979 : group 14 37979 := pair fSecond_15_37979 fSecond_15_87131
theorem fSecond_13_13403 : group 13 13403 := pair fSecond_14_13403 fSecond_14_37979
theorem fSecond_12_1115 : group 12 1115 := pair fSecond_13_1115 fSecond_13_13403
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_13_7259 : group 13 7259 := equip (back 0 5815) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_14_19547 : group 14 19547 := equip (split (split (back 0 17614) (split (slow 72) (slow 72))) (back 0 41267)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_44123 : group 16 44123 := equip (split (back 1 39757) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_142427 : group 16 142427 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_44123 : group 15 44123 := pair fSecond_16_44123 fSecond_16_142427
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_93275 : group 15 93275 := equip (split (back 0 84044) (split (slow 72) (slow 72))) (by decide) (by decide) (by decide +kernel)
theorem fSecond_14_44123 : group 14 44123 := pair fSecond_15_44123 fSecond_15_93275
theorem fSecond_13_19547 : group 13 19547 := pair fSecond_14_19547 fSecond_14_44123
theorem fSecond_12_7259 : group 12 7259 := pair fSecond_13_7259 fSecond_13_19547
theorem fSecond_11_1115 : group 11 1115 := pair fSecond_12_1115 fSecond_12_7259
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_14_4187 : group 14 4187 := equip (split (back 0 2516) (split (back 0 48061) (split (slow 72) (slow 72)))) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_28763 : group 15 28763 := equip (split (split (slow 72) (slow 72)) (back 0 114491)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_77915 : group 16 77915 := equip (split (slow 72) (back 1 247351)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_176219 : group 16 176219 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_77915 : group 15 77915 := pair fSecond_16_77915 fSecond_16_176219
theorem fSecond_14_28763 : group 14 28763 := pair fSecond_15_28763 fSecond_15_77915
theorem fSecond_13_4187 : group 13 4187 := pair fSecond_14_4187 fSecond_14_28763
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_16475 : group 16 16475 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_114779 : group 16 114779 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_16475 : group 15 16475 := pair fSecond_16_16475 fSecond_16_114779
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_65627 : group 15 65627 := equip (split (split (slow 72) (slow 72)) (back 0 147706)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_14_16475 : group 14 16475 := pair fSecond_15_16475 fSecond_15_65627
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_41051 : group 16 41051 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_139355 : group 16 139355 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_41051 : group 15 41051 := pair fSecond_16_41051 fSecond_16_139355
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_90203 : group 17 90203 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_286811 : group 17 286811 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_90203 : group 16 90203 := pair fSecond_17_90203 fSecond_17_286811
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_188507 : group 16 188507 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_90203 : group 15 90203 := pair fSecond_16_90203 fSecond_16_188507
theorem fSecond_14_41051 : group 14 41051 := pair fSecond_15_41051 fSecond_15_90203
theorem fSecond_13_16475 : group 13 16475 := pair fSecond_14_16475 fSecond_14_41051
theorem fSecond_12_4187 : group 12 4187 := pair fSecond_13_4187 fSecond_13_16475
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_10331 : group 17 10331 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_206939 : group 17 206939 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_10331 : group 16 10331 := pair fSecond_17_10331 fSecond_17_206939
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_108635 : group 16 108635 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_10331 : group 15 10331 := pair fSecond_16_10331 fSecond_16_108635
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_59483 : group 16 59483 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_157787 : group 16 157787 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_59483 : group 15 59483 := pair fSecond_16_59483 fSecond_16_157787
theorem fSecond_14_10331 : group 14 10331 := pair fSecond_15_10331 fSecond_15_59483
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_34907 : group 16 34907 := equip (split (back 1 31453) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_133211 : group 16 133211 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_34907 : group 15 34907 := pair fSecond_16_34907 fSecond_16_133211
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_84059 : group 15 84059 := equip (split (back 0 75740) (split (slow 72) (slow 72))) (by decide) (by decide) (by decide +kernel)
theorem fSecond_14_34907 : group 14 34907 := pair fSecond_15_34907 fSecond_15_84059
theorem fSecond_13_10331 : group 13 10331 := pair fSecond_14_10331 fSecond_14_34907
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_22619 : group 17 22619 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_219227 : group 17 219227 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_22619 : group 16 22619 := pair fSecond_17_22619 fSecond_17_219227
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_120923 : group 16 120923 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_22619 : group 15 22619 := pair fSecond_16_22619 fSecond_16_120923
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_71771 : group 16 71771 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_170075 : group 16 170075 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_71771 : group 15 71771 := pair fSecond_16_71771 fSecond_16_170075
theorem fSecond_14_22619 : group 14 22619 := pair fSecond_15_22619 fSecond_15_71771
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_47195 : group 17 47195 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_243803 : group 17 243803 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_47195 : group 16 47195 := pair fSecond_17_47195 fSecond_17_243803
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_145499 : group 17 145499 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_342107 : group 17 342107 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_145499 : group 16 145499 := pair fSecond_17_145499 fSecond_17_342107
theorem fSecond_15_47195 : group 15 47195 := pair fSecond_16_47195 fSecond_16_145499
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_96347 : group 17 96347 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_292955 : group 17 292955 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_96347 : group 16 96347 := pair fSecond_17_96347 fSecond_17_292955
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_194651 : group 16 194651 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_96347 : group 15 96347 := pair fSecond_16_96347 fSecond_16_194651
theorem fSecond_14_47195 : group 14 47195 := pair fSecond_15_47195 fSecond_15_96347
theorem fSecond_13_22619 : group 13 22619 := pair fSecond_14_22619 fSecond_14_47195
theorem fSecond_12_10331 : group 12 10331 := pair fSecond_13_10331 fSecond_13_22619
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_14_2651 : group 14 2651 := equip (split (split (split (slow 72) (slow 72)) (back 0 90964)) (back 0 31118)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_27227 : group 16 27227 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_125531 : group 16 125531 := equip (split (back 1 113107) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_27227 : group 15 27227 := pair fSecond_16_27227 fSecond_16_125531
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_76379 : group 15 76379 := equip (split (split (slow 72) (slow 72)) (back 0 157394)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_14_27227 : group 14 27227 := pair fSecond_15_27227 fSecond_15_76379
theorem fSecond_13_2651 : group 13 2651 := pair fSecond_14_2651 fSecond_14_27227
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_13_14939 : group 13 14939 := equip (back 0 11966) (by decide) (by decide) (by decide +kernel)
theorem fSecond_12_2651 : group 12 2651 := pair fSecond_13_2651 fSecond_13_14939
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_14_8795 : group 14 8795 := equip (back 1 7045) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_33371 : group 15 33371 := equip (split (split (slow 72) (slow 72)) (back 0 118643)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_82523 : group 16 82523 := equip (split (slow 72) (back 1 251503)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_180827 : group 16 180827 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_82523 : group 15 82523 := pair fSecond_16_82523 fSecond_16_180827
theorem fSecond_14_33371 : group 14 33371 := pair fSecond_15_33371 fSecond_15_82523
theorem fSecond_13_8795 : group 13 8795 := pair fSecond_14_8795 fSecond_14_33371
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_21083 : group 16 21083 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_119387 : group 16 119387 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_21083 : group 15 21083 := pair fSecond_16_21083 fSecond_16_119387
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_15_70235 : group 15 70235 := equip (split (split (slow 72) (slow 72)) (back 0 151858)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_14_21083 : group 14 21083 := pair fSecond_15_21083 fSecond_15_70235
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_45659 : group 16 45659 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_143963 : group 16 143963 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_45659 : group 15 45659 := pair fSecond_16_45659 fSecond_16_143963
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_94811 : group 17 94811 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_17_291419 : group 17 291419 := equip (slow 72) (by decide) (by decide) (by decide +kernel)
theorem fSecond_16_94811 : group 16 94811 := pair fSecond_17_94811 fSecond_17_291419
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_16_193115 : group 16 193115 := equip (split (slow 72) (slow 72)) (by decide) (by decide) (by decide +kernel)
theorem fSecond_15_94811 : group 15 94811 := pair fSecond_16_94811 fSecond_16_193115
theorem fSecond_14_45659 : group 14 45659 := pair fSecond_15_45659 fSecond_15_94811
theorem fSecond_13_21083 : group 13 21083 := pair fSecond_14_21083 fSecond_14_45659
theorem fSecond_12_8795 : group 12 8795 := pair fSecond_13_8795 fSecond_13_21083
theorem fSecond_11_2651 : group 11 2651 := pair fSecond_12_2651 fSecond_12_8795
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_11_5723 : group 11 5723 := equip (back 1 4075) (by decide) (by decide) (by decide +kernel)
theorem fSecond_10_2651 : group 10 2651 := pair fSecond_11_2651 fSecond_11_5723
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_8_731 : group 8 731 := equip (back 0 695) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_4_35 : group 4 35 := equip (back 0 20) (by decide) (by decide) (by decide +kernel)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32000 in
theorem fSecond_5_23 : group 5 23 := equip (back 0 20) (by decide) (by decide) (by decide +kernel)
end FirstStops.Gate.UnitSecond
end
