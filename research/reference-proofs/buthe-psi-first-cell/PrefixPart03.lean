import PrefixData
namespace ButheAnchor.Seven.PrefixPart03
private theorem k0_1 : checkRun (blockTest smallWord) 4 768=true := by decide +kernel
private theorem k1_2 : checkRun (blockTest smallWord) 4 772=true := by decide +kernel
private theorem k0_2 : checkRun (blockTest smallWord) 8 768=true := checkRun_join (p:=blockTest smallWord) (s:=768) (n:=4) (m:=4) k0_1 k1_2
private theorem k2_3 : checkRun (blockTest smallWord) 4 776=true := by decide +kernel
private theorem k3_4 : checkRun (blockTest smallWord) 4 780=true := by decide +kernel
private theorem k2_4 : checkRun (blockTest smallWord) 8 776=true := checkRun_join (p:=blockTest smallWord) (s:=776) (n:=4) (m:=4) k2_3 k3_4
private theorem k0_4 : checkRun (blockTest smallWord) 16 768=true := checkRun_join (p:=blockTest smallWord) (s:=768) (n:=8) (m:=8) k0_2 k2_4
private theorem k4_5 : checkRun (blockTest smallWord) 4 784=true := by decide +kernel
private theorem k5_6 : checkRun (blockTest smallWord) 4 788=true := by decide +kernel
private theorem k4_6 : checkRun (blockTest smallWord) 8 784=true := checkRun_join (p:=blockTest smallWord) (s:=784) (n:=4) (m:=4) k4_5 k5_6
private theorem k6_7 : checkRun (blockTest smallWord) 4 792=true := by decide +kernel
private theorem k7_8 : checkRun (blockTest smallWord) 4 796=true := by decide +kernel
private theorem k6_8 : checkRun (blockTest smallWord) 8 792=true := checkRun_join (p:=blockTest smallWord) (s:=792) (n:=4) (m:=4) k6_7 k7_8
private theorem k4_8 : checkRun (blockTest smallWord) 16 784=true := checkRun_join (p:=blockTest smallWord) (s:=784) (n:=8) (m:=8) k4_6 k6_8
private theorem k0_8 : checkRun (blockTest smallWord) 32 768=true := checkRun_join (p:=blockTest smallWord) (s:=768) (n:=16) (m:=16) k0_4 k4_8
private theorem k8_9 : checkRun (blockTest smallWord) 4 800=true := by decide +kernel
private theorem k9_10 : checkRun (blockTest smallWord) 4 804=true := by decide +kernel
private theorem k8_10 : checkRun (blockTest smallWord) 8 800=true := checkRun_join (p:=blockTest smallWord) (s:=800) (n:=4) (m:=4) k8_9 k9_10
private theorem k10_11 : checkRun (blockTest smallWord) 4 808=true := by decide +kernel
private theorem k11_12 : checkRun (blockTest smallWord) 4 812=true := by decide +kernel
private theorem k10_12 : checkRun (blockTest smallWord) 8 808=true := checkRun_join (p:=blockTest smallWord) (s:=808) (n:=4) (m:=4) k10_11 k11_12
private theorem k8_12 : checkRun (blockTest smallWord) 16 800=true := checkRun_join (p:=blockTest smallWord) (s:=800) (n:=8) (m:=8) k8_10 k10_12
private theorem k12_13 : checkRun (blockTest smallWord) 4 816=true := by decide +kernel
private theorem k13_14 : checkRun (blockTest smallWord) 4 820=true := by decide +kernel
private theorem k12_14 : checkRun (blockTest smallWord) 8 816=true := checkRun_join (p:=blockTest smallWord) (s:=816) (n:=4) (m:=4) k12_13 k13_14
private theorem k14_15 : checkRun (blockTest smallWord) 4 824=true := by decide +kernel
private theorem k15_16 : checkRun (blockTest smallWord) 4 828=true := by decide +kernel
private theorem k14_16 : checkRun (blockTest smallWord) 8 824=true := checkRun_join (p:=blockTest smallWord) (s:=824) (n:=4) (m:=4) k14_15 k15_16
private theorem k12_16 : checkRun (blockTest smallWord) 16 816=true := checkRun_join (p:=blockTest smallWord) (s:=816) (n:=8) (m:=8) k12_14 k14_16
private theorem k8_16 : checkRun (blockTest smallWord) 32 800=true := checkRun_join (p:=blockTest smallWord) (s:=800) (n:=16) (m:=16) k8_12 k12_16
private theorem k0_16 : checkRun (blockTest smallWord) 64 768=true := checkRun_join (p:=blockTest smallWord) (s:=768) (n:=32) (m:=32) k0_8 k8_16
private theorem k16_17 : checkRun (blockTest smallWord) 4 832=true := by decide +kernel
private theorem k17_18 : checkRun (blockTest smallWord) 4 836=true := by decide +kernel
private theorem k16_18 : checkRun (blockTest smallWord) 8 832=true := checkRun_join (p:=blockTest smallWord) (s:=832) (n:=4) (m:=4) k16_17 k17_18
private theorem k18_19 : checkRun (blockTest smallWord) 4 840=true := by decide +kernel
private theorem k19_20 : checkRun (blockTest smallWord) 4 844=true := by decide +kernel
private theorem k18_20 : checkRun (blockTest smallWord) 8 840=true := checkRun_join (p:=blockTest smallWord) (s:=840) (n:=4) (m:=4) k18_19 k19_20
private theorem k16_20 : checkRun (blockTest smallWord) 16 832=true := checkRun_join (p:=blockTest smallWord) (s:=832) (n:=8) (m:=8) k16_18 k18_20
private theorem k20_21 : checkRun (blockTest smallWord) 4 848=true := by decide +kernel
private theorem k21_22 : checkRun (blockTest smallWord) 4 852=true := by decide +kernel
private theorem k20_22 : checkRun (blockTest smallWord) 8 848=true := checkRun_join (p:=blockTest smallWord) (s:=848) (n:=4) (m:=4) k20_21 k21_22
private theorem k22_23 : checkRun (blockTest smallWord) 4 856=true := by decide +kernel
private theorem k23_24 : checkRun (blockTest smallWord) 4 860=true := by decide +kernel
private theorem k22_24 : checkRun (blockTest smallWord) 8 856=true := checkRun_join (p:=blockTest smallWord) (s:=856) (n:=4) (m:=4) k22_23 k23_24
private theorem k20_24 : checkRun (blockTest smallWord) 16 848=true := checkRun_join (p:=blockTest smallWord) (s:=848) (n:=8) (m:=8) k20_22 k22_24
private theorem k16_24 : checkRun (blockTest smallWord) 32 832=true := checkRun_join (p:=blockTest smallWord) (s:=832) (n:=16) (m:=16) k16_20 k20_24
private theorem k24_25 : checkRun (blockTest smallWord) 4 864=true := by decide +kernel
private theorem k25_26 : checkRun (blockTest smallWord) 4 868=true := by decide +kernel
private theorem k24_26 : checkRun (blockTest smallWord) 8 864=true := checkRun_join (p:=blockTest smallWord) (s:=864) (n:=4) (m:=4) k24_25 k25_26
private theorem k26_27 : checkRun (blockTest smallWord) 4 872=true := by decide +kernel
private theorem k27_28 : checkRun (blockTest smallWord) 4 876=true := by decide +kernel
private theorem k26_28 : checkRun (blockTest smallWord) 8 872=true := checkRun_join (p:=blockTest smallWord) (s:=872) (n:=4) (m:=4) k26_27 k27_28
private theorem k24_28 : checkRun (blockTest smallWord) 16 864=true := checkRun_join (p:=blockTest smallWord) (s:=864) (n:=8) (m:=8) k24_26 k26_28
private theorem k28_29 : checkRun (blockTest smallWord) 4 880=true := by decide +kernel
private theorem k29_30 : checkRun (blockTest smallWord) 4 884=true := by decide +kernel
private theorem k28_30 : checkRun (blockTest smallWord) 8 880=true := checkRun_join (p:=blockTest smallWord) (s:=880) (n:=4) (m:=4) k28_29 k29_30
private theorem k30_31 : checkRun (blockTest smallWord) 4 888=true := by decide +kernel
private theorem k31_32 : checkRun (blockTest smallWord) 4 892=true := by decide +kernel
private theorem k30_32 : checkRun (blockTest smallWord) 8 888=true := checkRun_join (p:=blockTest smallWord) (s:=888) (n:=4) (m:=4) k30_31 k31_32
private theorem k28_32 : checkRun (blockTest smallWord) 16 880=true := checkRun_join (p:=blockTest smallWord) (s:=880) (n:=8) (m:=8) k28_30 k30_32
private theorem k24_32 : checkRun (blockTest smallWord) 32 864=true := checkRun_join (p:=blockTest smallWord) (s:=864) (n:=16) (m:=16) k24_28 k28_32
private theorem k16_32 : checkRun (blockTest smallWord) 64 832=true := checkRun_join (p:=blockTest smallWord) (s:=832) (n:=32) (m:=32) k16_24 k24_32
private theorem k0_32 : checkRun (blockTest smallWord) 128 768=true := checkRun_join (p:=blockTest smallWord) (s:=768) (n:=64) (m:=64) k0_16 k16_32
private theorem k32_33 : checkRun (blockTest smallWord) 4 896=true := by decide +kernel
private theorem k33_34 : checkRun (blockTest smallWord) 4 900=true := by decide +kernel
private theorem k32_34 : checkRun (blockTest smallWord) 8 896=true := checkRun_join (p:=blockTest smallWord) (s:=896) (n:=4) (m:=4) k32_33 k33_34
private theorem k34_35 : checkRun (blockTest smallWord) 4 904=true := by decide +kernel
private theorem k35_36 : checkRun (blockTest smallWord) 4 908=true := by decide +kernel
private theorem k34_36 : checkRun (blockTest smallWord) 8 904=true := checkRun_join (p:=blockTest smallWord) (s:=904) (n:=4) (m:=4) k34_35 k35_36
private theorem k32_36 : checkRun (blockTest smallWord) 16 896=true := checkRun_join (p:=blockTest smallWord) (s:=896) (n:=8) (m:=8) k32_34 k34_36
private theorem k36_37 : checkRun (blockTest smallWord) 4 912=true := by decide +kernel
private theorem k37_38 : checkRun (blockTest smallWord) 4 916=true := by decide +kernel
private theorem k36_38 : checkRun (blockTest smallWord) 8 912=true := checkRun_join (p:=blockTest smallWord) (s:=912) (n:=4) (m:=4) k36_37 k37_38
private theorem k38_39 : checkRun (blockTest smallWord) 4 920=true := by decide +kernel
private theorem k39_40 : checkRun (blockTest smallWord) 4 924=true := by decide +kernel
private theorem k38_40 : checkRun (blockTest smallWord) 8 920=true := checkRun_join (p:=blockTest smallWord) (s:=920) (n:=4) (m:=4) k38_39 k39_40
private theorem k36_40 : checkRun (blockTest smallWord) 16 912=true := checkRun_join (p:=blockTest smallWord) (s:=912) (n:=8) (m:=8) k36_38 k38_40
private theorem k32_40 : checkRun (blockTest smallWord) 32 896=true := checkRun_join (p:=blockTest smallWord) (s:=896) (n:=16) (m:=16) k32_36 k36_40
private theorem k40_41 : checkRun (blockTest smallWord) 4 928=true := by decide +kernel
private theorem k41_42 : checkRun (blockTest smallWord) 4 932=true := by decide +kernel
private theorem k40_42 : checkRun (blockTest smallWord) 8 928=true := checkRun_join (p:=blockTest smallWord) (s:=928) (n:=4) (m:=4) k40_41 k41_42
private theorem k42_43 : checkRun (blockTest smallWord) 4 936=true := by decide +kernel
private theorem k43_44 : checkRun (blockTest smallWord) 4 940=true := by decide +kernel
private theorem k42_44 : checkRun (blockTest smallWord) 8 936=true := checkRun_join (p:=blockTest smallWord) (s:=936) (n:=4) (m:=4) k42_43 k43_44
private theorem k40_44 : checkRun (blockTest smallWord) 16 928=true := checkRun_join (p:=blockTest smallWord) (s:=928) (n:=8) (m:=8) k40_42 k42_44
private theorem k44_45 : checkRun (blockTest smallWord) 4 944=true := by decide +kernel
private theorem k45_46 : checkRun (blockTest smallWord) 4 948=true := by decide +kernel
private theorem k44_46 : checkRun (blockTest smallWord) 8 944=true := checkRun_join (p:=blockTest smallWord) (s:=944) (n:=4) (m:=4) k44_45 k45_46
private theorem k46_47 : checkRun (blockTest smallWord) 4 952=true := by decide +kernel
private theorem k47_48 : checkRun (blockTest smallWord) 4 956=true := by decide +kernel
private theorem k46_48 : checkRun (blockTest smallWord) 8 952=true := checkRun_join (p:=blockTest smallWord) (s:=952) (n:=4) (m:=4) k46_47 k47_48
private theorem k44_48 : checkRun (blockTest smallWord) 16 944=true := checkRun_join (p:=blockTest smallWord) (s:=944) (n:=8) (m:=8) k44_46 k46_48
private theorem k40_48 : checkRun (blockTest smallWord) 32 928=true := checkRun_join (p:=blockTest smallWord) (s:=928) (n:=16) (m:=16) k40_44 k44_48
private theorem k32_48 : checkRun (blockTest smallWord) 64 896=true := checkRun_join (p:=blockTest smallWord) (s:=896) (n:=32) (m:=32) k32_40 k40_48
private theorem k48_49 : checkRun (blockTest smallWord) 4 960=true := by decide +kernel
private theorem k49_50 : checkRun (blockTest smallWord) 4 964=true := by decide +kernel
private theorem k48_50 : checkRun (blockTest smallWord) 8 960=true := checkRun_join (p:=blockTest smallWord) (s:=960) (n:=4) (m:=4) k48_49 k49_50
private theorem k50_51 : checkRun (blockTest smallWord) 4 968=true := by decide +kernel
private theorem k51_52 : checkRun (blockTest smallWord) 4 972=true := by decide +kernel
private theorem k50_52 : checkRun (blockTest smallWord) 8 968=true := checkRun_join (p:=blockTest smallWord) (s:=968) (n:=4) (m:=4) k50_51 k51_52
private theorem k48_52 : checkRun (blockTest smallWord) 16 960=true := checkRun_join (p:=blockTest smallWord) (s:=960) (n:=8) (m:=8) k48_50 k50_52
private theorem k52_53 : checkRun (blockTest smallWord) 4 976=true := by decide +kernel
private theorem k53_54 : checkRun (blockTest smallWord) 4 980=true := by decide +kernel
private theorem k52_54 : checkRun (blockTest smallWord) 8 976=true := checkRun_join (p:=blockTest smallWord) (s:=976) (n:=4) (m:=4) k52_53 k53_54
private theorem k54_55 : checkRun (blockTest smallWord) 4 984=true := by decide +kernel
private theorem k55_56 : checkRun (blockTest smallWord) 4 988=true := by decide +kernel
private theorem k54_56 : checkRun (blockTest smallWord) 8 984=true := checkRun_join (p:=blockTest smallWord) (s:=984) (n:=4) (m:=4) k54_55 k55_56
private theorem k52_56 : checkRun (blockTest smallWord) 16 976=true := checkRun_join (p:=blockTest smallWord) (s:=976) (n:=8) (m:=8) k52_54 k54_56
private theorem k48_56 : checkRun (blockTest smallWord) 32 960=true := checkRun_join (p:=blockTest smallWord) (s:=960) (n:=16) (m:=16) k48_52 k52_56
private theorem k56_57 : checkRun (blockTest smallWord) 4 992=true := by decide +kernel
private theorem k57_58 : checkRun (blockTest smallWord) 4 996=true := by decide +kernel
private theorem k56_58 : checkRun (blockTest smallWord) 8 992=true := checkRun_join (p:=blockTest smallWord) (s:=992) (n:=4) (m:=4) k56_57 k57_58
private theorem k58_59 : checkRun (blockTest smallWord) 4 1000=true := by decide +kernel
private theorem k59_60 : checkRun (blockTest smallWord) 4 1004=true := by decide +kernel
private theorem k58_60 : checkRun (blockTest smallWord) 8 1000=true := checkRun_join (p:=blockTest smallWord) (s:=1000) (n:=4) (m:=4) k58_59 k59_60
private theorem k56_60 : checkRun (blockTest smallWord) 16 992=true := checkRun_join (p:=blockTest smallWord) (s:=992) (n:=8) (m:=8) k56_58 k58_60
private theorem k60_61 : checkRun (blockTest smallWord) 4 1008=true := by decide +kernel
private theorem k61_62 : checkRun (blockTest smallWord) 4 1012=true := by decide +kernel
private theorem k60_62 : checkRun (blockTest smallWord) 8 1008=true := checkRun_join (p:=blockTest smallWord) (s:=1008) (n:=4) (m:=4) k60_61 k61_62
private theorem k62_63 : checkRun (blockTest smallWord) 4 1016=true := by decide +kernel
private theorem k63_64 : checkRun (blockTest smallWord) 4 1020=true := by decide +kernel
private theorem k62_64 : checkRun (blockTest smallWord) 8 1016=true := checkRun_join (p:=blockTest smallWord) (s:=1016) (n:=4) (m:=4) k62_63 k63_64
private theorem k60_64 : checkRun (blockTest smallWord) 16 1008=true := checkRun_join (p:=blockTest smallWord) (s:=1008) (n:=8) (m:=8) k60_62 k62_64
private theorem k56_64 : checkRun (blockTest smallWord) 32 992=true := checkRun_join (p:=blockTest smallWord) (s:=992) (n:=16) (m:=16) k56_60 k60_64
private theorem k48_64 : checkRun (blockTest smallWord) 64 960=true := checkRun_join (p:=blockTest smallWord) (s:=960) (n:=32) (m:=32) k48_56 k56_64
private theorem k32_64 : checkRun (blockTest smallWord) 128 896=true := checkRun_join (p:=blockTest smallWord) (s:=896) (n:=64) (m:=64) k32_48 k48_64
private theorem k0_64 : checkRun (blockTest smallWord) 256 768=true := checkRun_join (p:=blockTest smallWord) (s:=768) (n:=128) (m:=128) k0_32 k32_64
alias bound := k0_64
end ButheAnchor.Seven.PrefixPart03
