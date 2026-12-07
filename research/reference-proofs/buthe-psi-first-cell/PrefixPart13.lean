import PrefixData
namespace ButheAnchor.Seven.PrefixPart13
private theorem k0_1 : checkRun (blockTest smallWord) 4 3328=true := by decide +kernel
private theorem k1_2 : checkRun (blockTest smallWord) 4 3332=true := by decide +kernel
private theorem k0_2 : checkRun (blockTest smallWord) 8 3328=true := checkRun_join (p:=blockTest smallWord) (s:=3328) (n:=4) (m:=4) k0_1 k1_2
private theorem k2_3 : checkRun (blockTest smallWord) 4 3336=true := by decide +kernel
private theorem k3_4 : checkRun (blockTest smallWord) 4 3340=true := by decide +kernel
private theorem k2_4 : checkRun (blockTest smallWord) 8 3336=true := checkRun_join (p:=blockTest smallWord) (s:=3336) (n:=4) (m:=4) k2_3 k3_4
private theorem k0_4 : checkRun (blockTest smallWord) 16 3328=true := checkRun_join (p:=blockTest smallWord) (s:=3328) (n:=8) (m:=8) k0_2 k2_4
private theorem k4_5 : checkRun (blockTest smallWord) 4 3344=true := by decide +kernel
private theorem k5_6 : checkRun (blockTest smallWord) 4 3348=true := by decide +kernel
private theorem k4_6 : checkRun (blockTest smallWord) 8 3344=true := checkRun_join (p:=blockTest smallWord) (s:=3344) (n:=4) (m:=4) k4_5 k5_6
private theorem k6_7 : checkRun (blockTest smallWord) 4 3352=true := by decide +kernel
private theorem k7_8 : checkRun (blockTest smallWord) 4 3356=true := by decide +kernel
private theorem k6_8 : checkRun (blockTest smallWord) 8 3352=true := checkRun_join (p:=blockTest smallWord) (s:=3352) (n:=4) (m:=4) k6_7 k7_8
private theorem k4_8 : checkRun (blockTest smallWord) 16 3344=true := checkRun_join (p:=blockTest smallWord) (s:=3344) (n:=8) (m:=8) k4_6 k6_8
private theorem k0_8 : checkRun (blockTest smallWord) 32 3328=true := checkRun_join (p:=blockTest smallWord) (s:=3328) (n:=16) (m:=16) k0_4 k4_8
private theorem k8_9 : checkRun (blockTest smallWord) 4 3360=true := by decide +kernel
private theorem k9_10 : checkRun (blockTest smallWord) 4 3364=true := by decide +kernel
private theorem k8_10 : checkRun (blockTest smallWord) 8 3360=true := checkRun_join (p:=blockTest smallWord) (s:=3360) (n:=4) (m:=4) k8_9 k9_10
private theorem k10_11 : checkRun (blockTest smallWord) 4 3368=true := by decide +kernel
private theorem k11_12 : checkRun (blockTest smallWord) 4 3372=true := by decide +kernel
private theorem k10_12 : checkRun (blockTest smallWord) 8 3368=true := checkRun_join (p:=blockTest smallWord) (s:=3368) (n:=4) (m:=4) k10_11 k11_12
private theorem k8_12 : checkRun (blockTest smallWord) 16 3360=true := checkRun_join (p:=blockTest smallWord) (s:=3360) (n:=8) (m:=8) k8_10 k10_12
private theorem k12_13 : checkRun (blockTest smallWord) 4 3376=true := by decide +kernel
private theorem k13_14 : checkRun (blockTest smallWord) 4 3380=true := by decide +kernel
private theorem k12_14 : checkRun (blockTest smallWord) 8 3376=true := checkRun_join (p:=blockTest smallWord) (s:=3376) (n:=4) (m:=4) k12_13 k13_14
private theorem k14_15 : checkRun (blockTest smallWord) 4 3384=true := by decide +kernel
private theorem k15_16 : checkRun (blockTest smallWord) 4 3388=true := by decide +kernel
private theorem k14_16 : checkRun (blockTest smallWord) 8 3384=true := checkRun_join (p:=blockTest smallWord) (s:=3384) (n:=4) (m:=4) k14_15 k15_16
private theorem k12_16 : checkRun (blockTest smallWord) 16 3376=true := checkRun_join (p:=blockTest smallWord) (s:=3376) (n:=8) (m:=8) k12_14 k14_16
private theorem k8_16 : checkRun (blockTest smallWord) 32 3360=true := checkRun_join (p:=blockTest smallWord) (s:=3360) (n:=16) (m:=16) k8_12 k12_16
private theorem k0_16 : checkRun (blockTest smallWord) 64 3328=true := checkRun_join (p:=blockTest smallWord) (s:=3328) (n:=32) (m:=32) k0_8 k8_16
private theorem k16_17 : checkRun (blockTest smallWord) 4 3392=true := by decide +kernel
private theorem k17_18 : checkRun (blockTest smallWord) 4 3396=true := by decide +kernel
private theorem k16_18 : checkRun (blockTest smallWord) 8 3392=true := checkRun_join (p:=blockTest smallWord) (s:=3392) (n:=4) (m:=4) k16_17 k17_18
private theorem k18_19 : checkRun (blockTest smallWord) 4 3400=true := by decide +kernel
private theorem k19_20 : checkRun (blockTest smallWord) 4 3404=true := by decide +kernel
private theorem k18_20 : checkRun (blockTest smallWord) 8 3400=true := checkRun_join (p:=blockTest smallWord) (s:=3400) (n:=4) (m:=4) k18_19 k19_20
private theorem k16_20 : checkRun (blockTest smallWord) 16 3392=true := checkRun_join (p:=blockTest smallWord) (s:=3392) (n:=8) (m:=8) k16_18 k18_20
private theorem k20_21 : checkRun (blockTest smallWord) 4 3408=true := by decide +kernel
private theorem k21_22 : checkRun (blockTest smallWord) 4 3412=true := by decide +kernel
private theorem k20_22 : checkRun (blockTest smallWord) 8 3408=true := checkRun_join (p:=blockTest smallWord) (s:=3408) (n:=4) (m:=4) k20_21 k21_22
private theorem k22_23 : checkRun (blockTest smallWord) 4 3416=true := by decide +kernel
private theorem k23_24 : checkRun (blockTest smallWord) 4 3420=true := by decide +kernel
private theorem k22_24 : checkRun (blockTest smallWord) 8 3416=true := checkRun_join (p:=blockTest smallWord) (s:=3416) (n:=4) (m:=4) k22_23 k23_24
private theorem k20_24 : checkRun (blockTest smallWord) 16 3408=true := checkRun_join (p:=blockTest smallWord) (s:=3408) (n:=8) (m:=8) k20_22 k22_24
private theorem k16_24 : checkRun (blockTest smallWord) 32 3392=true := checkRun_join (p:=blockTest smallWord) (s:=3392) (n:=16) (m:=16) k16_20 k20_24
private theorem k24_25 : checkRun (blockTest smallWord) 4 3424=true := by decide +kernel
private theorem k25_26 : checkRun (blockTest smallWord) 4 3428=true := by decide +kernel
private theorem k24_26 : checkRun (blockTest smallWord) 8 3424=true := checkRun_join (p:=blockTest smallWord) (s:=3424) (n:=4) (m:=4) k24_25 k25_26
private theorem k26_27 : checkRun (blockTest smallWord) 4 3432=true := by decide +kernel
private theorem k27_28 : checkRun (blockTest smallWord) 4 3436=true := by decide +kernel
private theorem k26_28 : checkRun (blockTest smallWord) 8 3432=true := checkRun_join (p:=blockTest smallWord) (s:=3432) (n:=4) (m:=4) k26_27 k27_28
private theorem k24_28 : checkRun (blockTest smallWord) 16 3424=true := checkRun_join (p:=blockTest smallWord) (s:=3424) (n:=8) (m:=8) k24_26 k26_28
private theorem k28_29 : checkRun (blockTest smallWord) 4 3440=true := by decide +kernel
private theorem k29_30 : checkRun (blockTest smallWord) 4 3444=true := by decide +kernel
private theorem k28_30 : checkRun (blockTest smallWord) 8 3440=true := checkRun_join (p:=blockTest smallWord) (s:=3440) (n:=4) (m:=4) k28_29 k29_30
private theorem k30_31 : checkRun (blockTest smallWord) 4 3448=true := by decide +kernel
private theorem k31_32 : checkRun (blockTest smallWord) 4 3452=true := by decide +kernel
private theorem k30_32 : checkRun (blockTest smallWord) 8 3448=true := checkRun_join (p:=blockTest smallWord) (s:=3448) (n:=4) (m:=4) k30_31 k31_32
private theorem k28_32 : checkRun (blockTest smallWord) 16 3440=true := checkRun_join (p:=blockTest smallWord) (s:=3440) (n:=8) (m:=8) k28_30 k30_32
private theorem k24_32 : checkRun (blockTest smallWord) 32 3424=true := checkRun_join (p:=blockTest smallWord) (s:=3424) (n:=16) (m:=16) k24_28 k28_32
private theorem k16_32 : checkRun (blockTest smallWord) 64 3392=true := checkRun_join (p:=blockTest smallWord) (s:=3392) (n:=32) (m:=32) k16_24 k24_32
private theorem k0_32 : checkRun (blockTest smallWord) 128 3328=true := checkRun_join (p:=blockTest smallWord) (s:=3328) (n:=64) (m:=64) k0_16 k16_32
private theorem k32_33 : checkRun (blockTest smallWord) 4 3456=true := by decide +kernel
private theorem k33_34 : checkRun (blockTest smallWord) 4 3460=true := by decide +kernel
private theorem k32_34 : checkRun (blockTest smallWord) 8 3456=true := checkRun_join (p:=blockTest smallWord) (s:=3456) (n:=4) (m:=4) k32_33 k33_34
private theorem k34_35 : checkRun (blockTest smallWord) 4 3464=true := by decide +kernel
private theorem k35_36 : checkRun (blockTest smallWord) 4 3468=true := by decide +kernel
private theorem k34_36 : checkRun (blockTest smallWord) 8 3464=true := checkRun_join (p:=blockTest smallWord) (s:=3464) (n:=4) (m:=4) k34_35 k35_36
private theorem k32_36 : checkRun (blockTest smallWord) 16 3456=true := checkRun_join (p:=blockTest smallWord) (s:=3456) (n:=8) (m:=8) k32_34 k34_36
private theorem k36_37 : checkRun (blockTest smallWord) 4 3472=true := by decide +kernel
private theorem k37_38 : checkRun (blockTest smallWord) 4 3476=true := by decide +kernel
private theorem k36_38 : checkRun (blockTest smallWord) 8 3472=true := checkRun_join (p:=blockTest smallWord) (s:=3472) (n:=4) (m:=4) k36_37 k37_38
private theorem k38_39 : checkRun (blockTest smallWord) 4 3480=true := by decide +kernel
private theorem k39_40 : checkRun (blockTest smallWord) 4 3484=true := by decide +kernel
private theorem k38_40 : checkRun (blockTest smallWord) 8 3480=true := checkRun_join (p:=blockTest smallWord) (s:=3480) (n:=4) (m:=4) k38_39 k39_40
private theorem k36_40 : checkRun (blockTest smallWord) 16 3472=true := checkRun_join (p:=blockTest smallWord) (s:=3472) (n:=8) (m:=8) k36_38 k38_40
private theorem k32_40 : checkRun (blockTest smallWord) 32 3456=true := checkRun_join (p:=blockTest smallWord) (s:=3456) (n:=16) (m:=16) k32_36 k36_40
private theorem k40_41 : checkRun (blockTest smallWord) 4 3488=true := by decide +kernel
private theorem k41_42 : checkRun (blockTest smallWord) 4 3492=true := by decide +kernel
private theorem k40_42 : checkRun (blockTest smallWord) 8 3488=true := checkRun_join (p:=blockTest smallWord) (s:=3488) (n:=4) (m:=4) k40_41 k41_42
private theorem k42_43 : checkRun (blockTest smallWord) 4 3496=true := by decide +kernel
private theorem k43_44 : checkRun (blockTest smallWord) 4 3500=true := by decide +kernel
private theorem k42_44 : checkRun (blockTest smallWord) 8 3496=true := checkRun_join (p:=blockTest smallWord) (s:=3496) (n:=4) (m:=4) k42_43 k43_44
private theorem k40_44 : checkRun (blockTest smallWord) 16 3488=true := checkRun_join (p:=blockTest smallWord) (s:=3488) (n:=8) (m:=8) k40_42 k42_44
private theorem k44_45 : checkRun (blockTest smallWord) 4 3504=true := by decide +kernel
private theorem k45_46 : checkRun (blockTest smallWord) 4 3508=true := by decide +kernel
private theorem k44_46 : checkRun (blockTest smallWord) 8 3504=true := checkRun_join (p:=blockTest smallWord) (s:=3504) (n:=4) (m:=4) k44_45 k45_46
private theorem k46_47 : checkRun (blockTest smallWord) 4 3512=true := by decide +kernel
private theorem k47_48 : checkRun (blockTest smallWord) 4 3516=true := by decide +kernel
private theorem k46_48 : checkRun (blockTest smallWord) 8 3512=true := checkRun_join (p:=blockTest smallWord) (s:=3512) (n:=4) (m:=4) k46_47 k47_48
private theorem k44_48 : checkRun (blockTest smallWord) 16 3504=true := checkRun_join (p:=blockTest smallWord) (s:=3504) (n:=8) (m:=8) k44_46 k46_48
private theorem k40_48 : checkRun (blockTest smallWord) 32 3488=true := checkRun_join (p:=blockTest smallWord) (s:=3488) (n:=16) (m:=16) k40_44 k44_48
private theorem k32_48 : checkRun (blockTest smallWord) 64 3456=true := checkRun_join (p:=blockTest smallWord) (s:=3456) (n:=32) (m:=32) k32_40 k40_48
private theorem k48_49 : checkRun (blockTest smallWord) 4 3520=true := by decide +kernel
private theorem k49_50 : checkRun (blockTest smallWord) 4 3524=true := by decide +kernel
private theorem k48_50 : checkRun (blockTest smallWord) 8 3520=true := checkRun_join (p:=blockTest smallWord) (s:=3520) (n:=4) (m:=4) k48_49 k49_50
private theorem k50_51 : checkRun (blockTest smallWord) 4 3528=true := by decide +kernel
private theorem k51_52 : checkRun (blockTest smallWord) 4 3532=true := by decide +kernel
private theorem k50_52 : checkRun (blockTest smallWord) 8 3528=true := checkRun_join (p:=blockTest smallWord) (s:=3528) (n:=4) (m:=4) k50_51 k51_52
private theorem k48_52 : checkRun (blockTest smallWord) 16 3520=true := checkRun_join (p:=blockTest smallWord) (s:=3520) (n:=8) (m:=8) k48_50 k50_52
private theorem k52_53 : checkRun (blockTest smallWord) 4 3536=true := by decide +kernel
private theorem k53_54 : checkRun (blockTest smallWord) 4 3540=true := by decide +kernel
private theorem k52_54 : checkRun (blockTest smallWord) 8 3536=true := checkRun_join (p:=blockTest smallWord) (s:=3536) (n:=4) (m:=4) k52_53 k53_54
private theorem k54_55 : checkRun (blockTest smallWord) 4 3544=true := by decide +kernel
private theorem k55_56 : checkRun (blockTest smallWord) 4 3548=true := by decide +kernel
private theorem k54_56 : checkRun (blockTest smallWord) 8 3544=true := checkRun_join (p:=blockTest smallWord) (s:=3544) (n:=4) (m:=4) k54_55 k55_56
private theorem k52_56 : checkRun (blockTest smallWord) 16 3536=true := checkRun_join (p:=blockTest smallWord) (s:=3536) (n:=8) (m:=8) k52_54 k54_56
private theorem k48_56 : checkRun (blockTest smallWord) 32 3520=true := checkRun_join (p:=blockTest smallWord) (s:=3520) (n:=16) (m:=16) k48_52 k52_56
private theorem k56_57 : checkRun (blockTest smallWord) 4 3552=true := by decide +kernel
private theorem k57_58 : checkRun (blockTest smallWord) 4 3556=true := by decide +kernel
private theorem k56_58 : checkRun (blockTest smallWord) 8 3552=true := checkRun_join (p:=blockTest smallWord) (s:=3552) (n:=4) (m:=4) k56_57 k57_58
private theorem k58_59 : checkRun (blockTest smallWord) 4 3560=true := by decide +kernel
private theorem k59_60 : checkRun (blockTest smallWord) 4 3564=true := by decide +kernel
private theorem k58_60 : checkRun (blockTest smallWord) 8 3560=true := checkRun_join (p:=blockTest smallWord) (s:=3560) (n:=4) (m:=4) k58_59 k59_60
private theorem k56_60 : checkRun (blockTest smallWord) 16 3552=true := checkRun_join (p:=blockTest smallWord) (s:=3552) (n:=8) (m:=8) k56_58 k58_60
private theorem k60_61 : checkRun (blockTest smallWord) 4 3568=true := by decide +kernel
private theorem k61_62 : checkRun (blockTest smallWord) 4 3572=true := by decide +kernel
private theorem k60_62 : checkRun (blockTest smallWord) 8 3568=true := checkRun_join (p:=blockTest smallWord) (s:=3568) (n:=4) (m:=4) k60_61 k61_62
private theorem k62_63 : checkRun (blockTest smallWord) 4 3576=true := by decide +kernel
private theorem k63_64 : checkRun (blockTest smallWord) 4 3580=true := by decide +kernel
private theorem k62_64 : checkRun (blockTest smallWord) 8 3576=true := checkRun_join (p:=blockTest smallWord) (s:=3576) (n:=4) (m:=4) k62_63 k63_64
private theorem k60_64 : checkRun (blockTest smallWord) 16 3568=true := checkRun_join (p:=blockTest smallWord) (s:=3568) (n:=8) (m:=8) k60_62 k62_64
private theorem k56_64 : checkRun (blockTest smallWord) 32 3552=true := checkRun_join (p:=blockTest smallWord) (s:=3552) (n:=16) (m:=16) k56_60 k60_64
private theorem k48_64 : checkRun (blockTest smallWord) 64 3520=true := checkRun_join (p:=blockTest smallWord) (s:=3520) (n:=32) (m:=32) k48_56 k56_64
private theorem k32_64 : checkRun (blockTest smallWord) 128 3456=true := checkRun_join (p:=blockTest smallWord) (s:=3456) (n:=64) (m:=64) k32_48 k48_64
private theorem k0_64 : checkRun (blockTest smallWord) 256 3328=true := checkRun_join (p:=blockTest smallWord) (s:=3328) (n:=128) (m:=128) k0_32 k32_64
alias bound := k0_64
end ButheAnchor.Seven.PrefixPart13
