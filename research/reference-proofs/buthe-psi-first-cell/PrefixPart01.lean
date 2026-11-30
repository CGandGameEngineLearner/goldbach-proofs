import PrefixData
namespace ButheAnchor.Seven.PrefixPart01
private theorem k0_1 : checkRun (blockTest smallWord) 4 256=true := by decide +kernel
private theorem k1_2 : checkRun (blockTest smallWord) 4 260=true := by decide +kernel
private theorem k0_2 : checkRun (blockTest smallWord) 8 256=true := checkRun_join (p:=blockTest smallWord) (s:=256) (n:=4) (m:=4) k0_1 k1_2
private theorem k2_3 : checkRun (blockTest smallWord) 4 264=true := by decide +kernel
private theorem k3_4 : checkRun (blockTest smallWord) 4 268=true := by decide +kernel
private theorem k2_4 : checkRun (blockTest smallWord) 8 264=true := checkRun_join (p:=blockTest smallWord) (s:=264) (n:=4) (m:=4) k2_3 k3_4
private theorem k0_4 : checkRun (blockTest smallWord) 16 256=true := checkRun_join (p:=blockTest smallWord) (s:=256) (n:=8) (m:=8) k0_2 k2_4
private theorem k4_5 : checkRun (blockTest smallWord) 4 272=true := by decide +kernel
private theorem k5_6 : checkRun (blockTest smallWord) 4 276=true := by decide +kernel
private theorem k4_6 : checkRun (blockTest smallWord) 8 272=true := checkRun_join (p:=blockTest smallWord) (s:=272) (n:=4) (m:=4) k4_5 k5_6
private theorem k6_7 : checkRun (blockTest smallWord) 4 280=true := by decide +kernel
private theorem k7_8 : checkRun (blockTest smallWord) 4 284=true := by decide +kernel
private theorem k6_8 : checkRun (blockTest smallWord) 8 280=true := checkRun_join (p:=blockTest smallWord) (s:=280) (n:=4) (m:=4) k6_7 k7_8
private theorem k4_8 : checkRun (blockTest smallWord) 16 272=true := checkRun_join (p:=blockTest smallWord) (s:=272) (n:=8) (m:=8) k4_6 k6_8
private theorem k0_8 : checkRun (blockTest smallWord) 32 256=true := checkRun_join (p:=blockTest smallWord) (s:=256) (n:=16) (m:=16) k0_4 k4_8
private theorem k8_9 : checkRun (blockTest smallWord) 4 288=true := by decide +kernel
private theorem k9_10 : checkRun (blockTest smallWord) 4 292=true := by decide +kernel
private theorem k8_10 : checkRun (blockTest smallWord) 8 288=true := checkRun_join (p:=blockTest smallWord) (s:=288) (n:=4) (m:=4) k8_9 k9_10
private theorem k10_11 : checkRun (blockTest smallWord) 4 296=true := by decide +kernel
private theorem k11_12 : checkRun (blockTest smallWord) 4 300=true := by decide +kernel
private theorem k10_12 : checkRun (blockTest smallWord) 8 296=true := checkRun_join (p:=blockTest smallWord) (s:=296) (n:=4) (m:=4) k10_11 k11_12
private theorem k8_12 : checkRun (blockTest smallWord) 16 288=true := checkRun_join (p:=blockTest smallWord) (s:=288) (n:=8) (m:=8) k8_10 k10_12
private theorem k12_13 : checkRun (blockTest smallWord) 4 304=true := by decide +kernel
private theorem k13_14 : checkRun (blockTest smallWord) 4 308=true := by decide +kernel
private theorem k12_14 : checkRun (blockTest smallWord) 8 304=true := checkRun_join (p:=blockTest smallWord) (s:=304) (n:=4) (m:=4) k12_13 k13_14
private theorem k14_15 : checkRun (blockTest smallWord) 4 312=true := by decide +kernel
private theorem k15_16 : checkRun (blockTest smallWord) 4 316=true := by decide +kernel
private theorem k14_16 : checkRun (blockTest smallWord) 8 312=true := checkRun_join (p:=blockTest smallWord) (s:=312) (n:=4) (m:=4) k14_15 k15_16
private theorem k12_16 : checkRun (blockTest smallWord) 16 304=true := checkRun_join (p:=blockTest smallWord) (s:=304) (n:=8) (m:=8) k12_14 k14_16
private theorem k8_16 : checkRun (blockTest smallWord) 32 288=true := checkRun_join (p:=blockTest smallWord) (s:=288) (n:=16) (m:=16) k8_12 k12_16
private theorem k0_16 : checkRun (blockTest smallWord) 64 256=true := checkRun_join (p:=blockTest smallWord) (s:=256) (n:=32) (m:=32) k0_8 k8_16
private theorem k16_17 : checkRun (blockTest smallWord) 4 320=true := by decide +kernel
private theorem k17_18 : checkRun (blockTest smallWord) 4 324=true := by decide +kernel
private theorem k16_18 : checkRun (blockTest smallWord) 8 320=true := checkRun_join (p:=blockTest smallWord) (s:=320) (n:=4) (m:=4) k16_17 k17_18
private theorem k18_19 : checkRun (blockTest smallWord) 4 328=true := by decide +kernel
private theorem k19_20 : checkRun (blockTest smallWord) 4 332=true := by decide +kernel
private theorem k18_20 : checkRun (blockTest smallWord) 8 328=true := checkRun_join (p:=blockTest smallWord) (s:=328) (n:=4) (m:=4) k18_19 k19_20
private theorem k16_20 : checkRun (blockTest smallWord) 16 320=true := checkRun_join (p:=blockTest smallWord) (s:=320) (n:=8) (m:=8) k16_18 k18_20
private theorem k20_21 : checkRun (blockTest smallWord) 4 336=true := by decide +kernel
private theorem k21_22 : checkRun (blockTest smallWord) 4 340=true := by decide +kernel
private theorem k20_22 : checkRun (blockTest smallWord) 8 336=true := checkRun_join (p:=blockTest smallWord) (s:=336) (n:=4) (m:=4) k20_21 k21_22
private theorem k22_23 : checkRun (blockTest smallWord) 4 344=true := by decide +kernel
private theorem k23_24 : checkRun (blockTest smallWord) 4 348=true := by decide +kernel
private theorem k22_24 : checkRun (blockTest smallWord) 8 344=true := checkRun_join (p:=blockTest smallWord) (s:=344) (n:=4) (m:=4) k22_23 k23_24
private theorem k20_24 : checkRun (blockTest smallWord) 16 336=true := checkRun_join (p:=blockTest smallWord) (s:=336) (n:=8) (m:=8) k20_22 k22_24
private theorem k16_24 : checkRun (blockTest smallWord) 32 320=true := checkRun_join (p:=blockTest smallWord) (s:=320) (n:=16) (m:=16) k16_20 k20_24
private theorem k24_25 : checkRun (blockTest smallWord) 4 352=true := by decide +kernel
private theorem k25_26 : checkRun (blockTest smallWord) 4 356=true := by decide +kernel
private theorem k24_26 : checkRun (blockTest smallWord) 8 352=true := checkRun_join (p:=blockTest smallWord) (s:=352) (n:=4) (m:=4) k24_25 k25_26
private theorem k26_27 : checkRun (blockTest smallWord) 4 360=true := by decide +kernel
private theorem k27_28 : checkRun (blockTest smallWord) 4 364=true := by decide +kernel
private theorem k26_28 : checkRun (blockTest smallWord) 8 360=true := checkRun_join (p:=blockTest smallWord) (s:=360) (n:=4) (m:=4) k26_27 k27_28
private theorem k24_28 : checkRun (blockTest smallWord) 16 352=true := checkRun_join (p:=blockTest smallWord) (s:=352) (n:=8) (m:=8) k24_26 k26_28
private theorem k28_29 : checkRun (blockTest smallWord) 4 368=true := by decide +kernel
private theorem k29_30 : checkRun (blockTest smallWord) 4 372=true := by decide +kernel
private theorem k28_30 : checkRun (blockTest smallWord) 8 368=true := checkRun_join (p:=blockTest smallWord) (s:=368) (n:=4) (m:=4) k28_29 k29_30
private theorem k30_31 : checkRun (blockTest smallWord) 4 376=true := by decide +kernel
private theorem k31_32 : checkRun (blockTest smallWord) 4 380=true := by decide +kernel
private theorem k30_32 : checkRun (blockTest smallWord) 8 376=true := checkRun_join (p:=blockTest smallWord) (s:=376) (n:=4) (m:=4) k30_31 k31_32
private theorem k28_32 : checkRun (blockTest smallWord) 16 368=true := checkRun_join (p:=blockTest smallWord) (s:=368) (n:=8) (m:=8) k28_30 k30_32
private theorem k24_32 : checkRun (blockTest smallWord) 32 352=true := checkRun_join (p:=blockTest smallWord) (s:=352) (n:=16) (m:=16) k24_28 k28_32
private theorem k16_32 : checkRun (blockTest smallWord) 64 320=true := checkRun_join (p:=blockTest smallWord) (s:=320) (n:=32) (m:=32) k16_24 k24_32
private theorem k0_32 : checkRun (blockTest smallWord) 128 256=true := checkRun_join (p:=blockTest smallWord) (s:=256) (n:=64) (m:=64) k0_16 k16_32
private theorem k32_33 : checkRun (blockTest smallWord) 4 384=true := by decide +kernel
private theorem k33_34 : checkRun (blockTest smallWord) 4 388=true := by decide +kernel
private theorem k32_34 : checkRun (blockTest smallWord) 8 384=true := checkRun_join (p:=blockTest smallWord) (s:=384) (n:=4) (m:=4) k32_33 k33_34
private theorem k34_35 : checkRun (blockTest smallWord) 4 392=true := by decide +kernel
private theorem k35_36 : checkRun (blockTest smallWord) 4 396=true := by decide +kernel
private theorem k34_36 : checkRun (blockTest smallWord) 8 392=true := checkRun_join (p:=blockTest smallWord) (s:=392) (n:=4) (m:=4) k34_35 k35_36
private theorem k32_36 : checkRun (blockTest smallWord) 16 384=true := checkRun_join (p:=blockTest smallWord) (s:=384) (n:=8) (m:=8) k32_34 k34_36
private theorem k36_37 : checkRun (blockTest smallWord) 4 400=true := by decide +kernel
private theorem k37_38 : checkRun (blockTest smallWord) 4 404=true := by decide +kernel
private theorem k36_38 : checkRun (blockTest smallWord) 8 400=true := checkRun_join (p:=blockTest smallWord) (s:=400) (n:=4) (m:=4) k36_37 k37_38
private theorem k38_39 : checkRun (blockTest smallWord) 4 408=true := by decide +kernel
private theorem k39_40 : checkRun (blockTest smallWord) 4 412=true := by decide +kernel
private theorem k38_40 : checkRun (blockTest smallWord) 8 408=true := checkRun_join (p:=blockTest smallWord) (s:=408) (n:=4) (m:=4) k38_39 k39_40
private theorem k36_40 : checkRun (blockTest smallWord) 16 400=true := checkRun_join (p:=blockTest smallWord) (s:=400) (n:=8) (m:=8) k36_38 k38_40
private theorem k32_40 : checkRun (blockTest smallWord) 32 384=true := checkRun_join (p:=blockTest smallWord) (s:=384) (n:=16) (m:=16) k32_36 k36_40
private theorem k40_41 : checkRun (blockTest smallWord) 4 416=true := by decide +kernel
private theorem k41_42 : checkRun (blockTest smallWord) 4 420=true := by decide +kernel
private theorem k40_42 : checkRun (blockTest smallWord) 8 416=true := checkRun_join (p:=blockTest smallWord) (s:=416) (n:=4) (m:=4) k40_41 k41_42
private theorem k42_43 : checkRun (blockTest smallWord) 4 424=true := by decide +kernel
private theorem k43_44 : checkRun (blockTest smallWord) 4 428=true := by decide +kernel
private theorem k42_44 : checkRun (blockTest smallWord) 8 424=true := checkRun_join (p:=blockTest smallWord) (s:=424) (n:=4) (m:=4) k42_43 k43_44
private theorem k40_44 : checkRun (blockTest smallWord) 16 416=true := checkRun_join (p:=blockTest smallWord) (s:=416) (n:=8) (m:=8) k40_42 k42_44
private theorem k44_45 : checkRun (blockTest smallWord) 4 432=true := by decide +kernel
private theorem k45_46 : checkRun (blockTest smallWord) 4 436=true := by decide +kernel
private theorem k44_46 : checkRun (blockTest smallWord) 8 432=true := checkRun_join (p:=blockTest smallWord) (s:=432) (n:=4) (m:=4) k44_45 k45_46
private theorem k46_47 : checkRun (blockTest smallWord) 4 440=true := by decide +kernel
private theorem k47_48 : checkRun (blockTest smallWord) 4 444=true := by decide +kernel
private theorem k46_48 : checkRun (blockTest smallWord) 8 440=true := checkRun_join (p:=blockTest smallWord) (s:=440) (n:=4) (m:=4) k46_47 k47_48
private theorem k44_48 : checkRun (blockTest smallWord) 16 432=true := checkRun_join (p:=blockTest smallWord) (s:=432) (n:=8) (m:=8) k44_46 k46_48
private theorem k40_48 : checkRun (blockTest smallWord) 32 416=true := checkRun_join (p:=blockTest smallWord) (s:=416) (n:=16) (m:=16) k40_44 k44_48
private theorem k32_48 : checkRun (blockTest smallWord) 64 384=true := checkRun_join (p:=blockTest smallWord) (s:=384) (n:=32) (m:=32) k32_40 k40_48
private theorem k48_49 : checkRun (blockTest smallWord) 4 448=true := by decide +kernel
private theorem k49_50 : checkRun (blockTest smallWord) 4 452=true := by decide +kernel
private theorem k48_50 : checkRun (blockTest smallWord) 8 448=true := checkRun_join (p:=blockTest smallWord) (s:=448) (n:=4) (m:=4) k48_49 k49_50
private theorem k50_51 : checkRun (blockTest smallWord) 4 456=true := by decide +kernel
private theorem k51_52 : checkRun (blockTest smallWord) 4 460=true := by decide +kernel
private theorem k50_52 : checkRun (blockTest smallWord) 8 456=true := checkRun_join (p:=blockTest smallWord) (s:=456) (n:=4) (m:=4) k50_51 k51_52
private theorem k48_52 : checkRun (blockTest smallWord) 16 448=true := checkRun_join (p:=blockTest smallWord) (s:=448) (n:=8) (m:=8) k48_50 k50_52
private theorem k52_53 : checkRun (blockTest smallWord) 4 464=true := by decide +kernel
private theorem k53_54 : checkRun (blockTest smallWord) 4 468=true := by decide +kernel
private theorem k52_54 : checkRun (blockTest smallWord) 8 464=true := checkRun_join (p:=blockTest smallWord) (s:=464) (n:=4) (m:=4) k52_53 k53_54
private theorem k54_55 : checkRun (blockTest smallWord) 4 472=true := by decide +kernel
private theorem k55_56 : checkRun (blockTest smallWord) 4 476=true := by decide +kernel
private theorem k54_56 : checkRun (blockTest smallWord) 8 472=true := checkRun_join (p:=blockTest smallWord) (s:=472) (n:=4) (m:=4) k54_55 k55_56
private theorem k52_56 : checkRun (blockTest smallWord) 16 464=true := checkRun_join (p:=blockTest smallWord) (s:=464) (n:=8) (m:=8) k52_54 k54_56
private theorem k48_56 : checkRun (blockTest smallWord) 32 448=true := checkRun_join (p:=blockTest smallWord) (s:=448) (n:=16) (m:=16) k48_52 k52_56
private theorem k56_57 : checkRun (blockTest smallWord) 4 480=true := by decide +kernel
private theorem k57_58 : checkRun (blockTest smallWord) 4 484=true := by decide +kernel
private theorem k56_58 : checkRun (blockTest smallWord) 8 480=true := checkRun_join (p:=blockTest smallWord) (s:=480) (n:=4) (m:=4) k56_57 k57_58
private theorem k58_59 : checkRun (blockTest smallWord) 4 488=true := by decide +kernel
private theorem k59_60 : checkRun (blockTest smallWord) 4 492=true := by decide +kernel
private theorem k58_60 : checkRun (blockTest smallWord) 8 488=true := checkRun_join (p:=blockTest smallWord) (s:=488) (n:=4) (m:=4) k58_59 k59_60
private theorem k56_60 : checkRun (blockTest smallWord) 16 480=true := checkRun_join (p:=blockTest smallWord) (s:=480) (n:=8) (m:=8) k56_58 k58_60
private theorem k60_61 : checkRun (blockTest smallWord) 4 496=true := by decide +kernel
private theorem k61_62 : checkRun (blockTest smallWord) 4 500=true := by decide +kernel
private theorem k60_62 : checkRun (blockTest smallWord) 8 496=true := checkRun_join (p:=blockTest smallWord) (s:=496) (n:=4) (m:=4) k60_61 k61_62
private theorem k62_63 : checkRun (blockTest smallWord) 4 504=true := by decide +kernel
private theorem k63_64 : checkRun (blockTest smallWord) 4 508=true := by decide +kernel
private theorem k62_64 : checkRun (blockTest smallWord) 8 504=true := checkRun_join (p:=blockTest smallWord) (s:=504) (n:=4) (m:=4) k62_63 k63_64
private theorem k60_64 : checkRun (blockTest smallWord) 16 496=true := checkRun_join (p:=blockTest smallWord) (s:=496) (n:=8) (m:=8) k60_62 k62_64
private theorem k56_64 : checkRun (blockTest smallWord) 32 480=true := checkRun_join (p:=blockTest smallWord) (s:=480) (n:=16) (m:=16) k56_60 k60_64
private theorem k48_64 : checkRun (blockTest smallWord) 64 448=true := checkRun_join (p:=blockTest smallWord) (s:=448) (n:=32) (m:=32) k48_56 k56_64
private theorem k32_64 : checkRun (blockTest smallWord) 128 384=true := checkRun_join (p:=blockTest smallWord) (s:=384) (n:=64) (m:=64) k32_48 k48_64
private theorem k0_64 : checkRun (blockTest smallWord) 256 256=true := checkRun_join (p:=blockTest smallWord) (s:=256) (n:=128) (m:=128) k0_32 k32_64
alias bound := k0_64
end ButheAnchor.Seven.PrefixPart01
