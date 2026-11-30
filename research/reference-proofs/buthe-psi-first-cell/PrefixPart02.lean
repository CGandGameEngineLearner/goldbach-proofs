import PrefixData
namespace ButheAnchor.Seven.PrefixPart02
private theorem k0_1 : checkRun (blockTest smallWord) 4 512=true := by decide +kernel
private theorem k1_2 : checkRun (blockTest smallWord) 4 516=true := by decide +kernel
private theorem k0_2 : checkRun (blockTest smallWord) 8 512=true := checkRun_join (p:=blockTest smallWord) (s:=512) (n:=4) (m:=4) k0_1 k1_2
private theorem k2_3 : checkRun (blockTest smallWord) 4 520=true := by decide +kernel
private theorem k3_4 : checkRun (blockTest smallWord) 4 524=true := by decide +kernel
private theorem k2_4 : checkRun (blockTest smallWord) 8 520=true := checkRun_join (p:=blockTest smallWord) (s:=520) (n:=4) (m:=4) k2_3 k3_4
private theorem k0_4 : checkRun (blockTest smallWord) 16 512=true := checkRun_join (p:=blockTest smallWord) (s:=512) (n:=8) (m:=8) k0_2 k2_4
private theorem k4_5 : checkRun (blockTest smallWord) 4 528=true := by decide +kernel
private theorem k5_6 : checkRun (blockTest smallWord) 4 532=true := by decide +kernel
private theorem k4_6 : checkRun (blockTest smallWord) 8 528=true := checkRun_join (p:=blockTest smallWord) (s:=528) (n:=4) (m:=4) k4_5 k5_6
private theorem k6_7 : checkRun (blockTest smallWord) 4 536=true := by decide +kernel
private theorem k7_8 : checkRun (blockTest smallWord) 4 540=true := by decide +kernel
private theorem k6_8 : checkRun (blockTest smallWord) 8 536=true := checkRun_join (p:=blockTest smallWord) (s:=536) (n:=4) (m:=4) k6_7 k7_8
private theorem k4_8 : checkRun (blockTest smallWord) 16 528=true := checkRun_join (p:=blockTest smallWord) (s:=528) (n:=8) (m:=8) k4_6 k6_8
private theorem k0_8 : checkRun (blockTest smallWord) 32 512=true := checkRun_join (p:=blockTest smallWord) (s:=512) (n:=16) (m:=16) k0_4 k4_8
private theorem k8_9 : checkRun (blockTest smallWord) 4 544=true := by decide +kernel
private theorem k9_10 : checkRun (blockTest smallWord) 4 548=true := by decide +kernel
private theorem k8_10 : checkRun (blockTest smallWord) 8 544=true := checkRun_join (p:=blockTest smallWord) (s:=544) (n:=4) (m:=4) k8_9 k9_10
private theorem k10_11 : checkRun (blockTest smallWord) 4 552=true := by decide +kernel
private theorem k11_12 : checkRun (blockTest smallWord) 4 556=true := by decide +kernel
private theorem k10_12 : checkRun (blockTest smallWord) 8 552=true := checkRun_join (p:=blockTest smallWord) (s:=552) (n:=4) (m:=4) k10_11 k11_12
private theorem k8_12 : checkRun (blockTest smallWord) 16 544=true := checkRun_join (p:=blockTest smallWord) (s:=544) (n:=8) (m:=8) k8_10 k10_12
private theorem k12_13 : checkRun (blockTest smallWord) 4 560=true := by decide +kernel
private theorem k13_14 : checkRun (blockTest smallWord) 4 564=true := by decide +kernel
private theorem k12_14 : checkRun (blockTest smallWord) 8 560=true := checkRun_join (p:=blockTest smallWord) (s:=560) (n:=4) (m:=4) k12_13 k13_14
private theorem k14_15 : checkRun (blockTest smallWord) 4 568=true := by decide +kernel
private theorem k15_16 : checkRun (blockTest smallWord) 4 572=true := by decide +kernel
private theorem k14_16 : checkRun (blockTest smallWord) 8 568=true := checkRun_join (p:=blockTest smallWord) (s:=568) (n:=4) (m:=4) k14_15 k15_16
private theorem k12_16 : checkRun (blockTest smallWord) 16 560=true := checkRun_join (p:=blockTest smallWord) (s:=560) (n:=8) (m:=8) k12_14 k14_16
private theorem k8_16 : checkRun (blockTest smallWord) 32 544=true := checkRun_join (p:=blockTest smallWord) (s:=544) (n:=16) (m:=16) k8_12 k12_16
private theorem k0_16 : checkRun (blockTest smallWord) 64 512=true := checkRun_join (p:=blockTest smallWord) (s:=512) (n:=32) (m:=32) k0_8 k8_16
private theorem k16_17 : checkRun (blockTest smallWord) 4 576=true := by decide +kernel
private theorem k17_18 : checkRun (blockTest smallWord) 4 580=true := by decide +kernel
private theorem k16_18 : checkRun (blockTest smallWord) 8 576=true := checkRun_join (p:=blockTest smallWord) (s:=576) (n:=4) (m:=4) k16_17 k17_18
private theorem k18_19 : checkRun (blockTest smallWord) 4 584=true := by decide +kernel
private theorem k19_20 : checkRun (blockTest smallWord) 4 588=true := by decide +kernel
private theorem k18_20 : checkRun (blockTest smallWord) 8 584=true := checkRun_join (p:=blockTest smallWord) (s:=584) (n:=4) (m:=4) k18_19 k19_20
private theorem k16_20 : checkRun (blockTest smallWord) 16 576=true := checkRun_join (p:=blockTest smallWord) (s:=576) (n:=8) (m:=8) k16_18 k18_20
private theorem k20_21 : checkRun (blockTest smallWord) 4 592=true := by decide +kernel
private theorem k21_22 : checkRun (blockTest smallWord) 4 596=true := by decide +kernel
private theorem k20_22 : checkRun (blockTest smallWord) 8 592=true := checkRun_join (p:=blockTest smallWord) (s:=592) (n:=4) (m:=4) k20_21 k21_22
private theorem k22_23 : checkRun (blockTest smallWord) 4 600=true := by decide +kernel
private theorem k23_24 : checkRun (blockTest smallWord) 4 604=true := by decide +kernel
private theorem k22_24 : checkRun (blockTest smallWord) 8 600=true := checkRun_join (p:=blockTest smallWord) (s:=600) (n:=4) (m:=4) k22_23 k23_24
private theorem k20_24 : checkRun (blockTest smallWord) 16 592=true := checkRun_join (p:=blockTest smallWord) (s:=592) (n:=8) (m:=8) k20_22 k22_24
private theorem k16_24 : checkRun (blockTest smallWord) 32 576=true := checkRun_join (p:=blockTest smallWord) (s:=576) (n:=16) (m:=16) k16_20 k20_24
private theorem k24_25 : checkRun (blockTest smallWord) 4 608=true := by decide +kernel
private theorem k25_26 : checkRun (blockTest smallWord) 4 612=true := by decide +kernel
private theorem k24_26 : checkRun (blockTest smallWord) 8 608=true := checkRun_join (p:=blockTest smallWord) (s:=608) (n:=4) (m:=4) k24_25 k25_26
private theorem k26_27 : checkRun (blockTest smallWord) 4 616=true := by decide +kernel
private theorem k27_28 : checkRun (blockTest smallWord) 4 620=true := by decide +kernel
private theorem k26_28 : checkRun (blockTest smallWord) 8 616=true := checkRun_join (p:=blockTest smallWord) (s:=616) (n:=4) (m:=4) k26_27 k27_28
private theorem k24_28 : checkRun (blockTest smallWord) 16 608=true := checkRun_join (p:=blockTest smallWord) (s:=608) (n:=8) (m:=8) k24_26 k26_28
private theorem k28_29 : checkRun (blockTest smallWord) 4 624=true := by decide +kernel
private theorem k29_30 : checkRun (blockTest smallWord) 4 628=true := by decide +kernel
private theorem k28_30 : checkRun (blockTest smallWord) 8 624=true := checkRun_join (p:=blockTest smallWord) (s:=624) (n:=4) (m:=4) k28_29 k29_30
private theorem k30_31 : checkRun (blockTest smallWord) 4 632=true := by decide +kernel
private theorem k31_32 : checkRun (blockTest smallWord) 4 636=true := by decide +kernel
private theorem k30_32 : checkRun (blockTest smallWord) 8 632=true := checkRun_join (p:=blockTest smallWord) (s:=632) (n:=4) (m:=4) k30_31 k31_32
private theorem k28_32 : checkRun (blockTest smallWord) 16 624=true := checkRun_join (p:=blockTest smallWord) (s:=624) (n:=8) (m:=8) k28_30 k30_32
private theorem k24_32 : checkRun (blockTest smallWord) 32 608=true := checkRun_join (p:=blockTest smallWord) (s:=608) (n:=16) (m:=16) k24_28 k28_32
private theorem k16_32 : checkRun (blockTest smallWord) 64 576=true := checkRun_join (p:=blockTest smallWord) (s:=576) (n:=32) (m:=32) k16_24 k24_32
private theorem k0_32 : checkRun (blockTest smallWord) 128 512=true := checkRun_join (p:=blockTest smallWord) (s:=512) (n:=64) (m:=64) k0_16 k16_32
private theorem k32_33 : checkRun (blockTest smallWord) 4 640=true := by decide +kernel
private theorem k33_34 : checkRun (blockTest smallWord) 4 644=true := by decide +kernel
private theorem k32_34 : checkRun (blockTest smallWord) 8 640=true := checkRun_join (p:=blockTest smallWord) (s:=640) (n:=4) (m:=4) k32_33 k33_34
private theorem k34_35 : checkRun (blockTest smallWord) 4 648=true := by decide +kernel
private theorem k35_36 : checkRun (blockTest smallWord) 4 652=true := by decide +kernel
private theorem k34_36 : checkRun (blockTest smallWord) 8 648=true := checkRun_join (p:=blockTest smallWord) (s:=648) (n:=4) (m:=4) k34_35 k35_36
private theorem k32_36 : checkRun (blockTest smallWord) 16 640=true := checkRun_join (p:=blockTest smallWord) (s:=640) (n:=8) (m:=8) k32_34 k34_36
private theorem k36_37 : checkRun (blockTest smallWord) 4 656=true := by decide +kernel
private theorem k37_38 : checkRun (blockTest smallWord) 4 660=true := by decide +kernel
private theorem k36_38 : checkRun (blockTest smallWord) 8 656=true := checkRun_join (p:=blockTest smallWord) (s:=656) (n:=4) (m:=4) k36_37 k37_38
private theorem k38_39 : checkRun (blockTest smallWord) 4 664=true := by decide +kernel
private theorem k39_40 : checkRun (blockTest smallWord) 4 668=true := by decide +kernel
private theorem k38_40 : checkRun (blockTest smallWord) 8 664=true := checkRun_join (p:=blockTest smallWord) (s:=664) (n:=4) (m:=4) k38_39 k39_40
private theorem k36_40 : checkRun (blockTest smallWord) 16 656=true := checkRun_join (p:=blockTest smallWord) (s:=656) (n:=8) (m:=8) k36_38 k38_40
private theorem k32_40 : checkRun (blockTest smallWord) 32 640=true := checkRun_join (p:=blockTest smallWord) (s:=640) (n:=16) (m:=16) k32_36 k36_40
private theorem k40_41 : checkRun (blockTest smallWord) 4 672=true := by decide +kernel
private theorem k41_42 : checkRun (blockTest smallWord) 4 676=true := by decide +kernel
private theorem k40_42 : checkRun (blockTest smallWord) 8 672=true := checkRun_join (p:=blockTest smallWord) (s:=672) (n:=4) (m:=4) k40_41 k41_42
private theorem k42_43 : checkRun (blockTest smallWord) 4 680=true := by decide +kernel
private theorem k43_44 : checkRun (blockTest smallWord) 4 684=true := by decide +kernel
private theorem k42_44 : checkRun (blockTest smallWord) 8 680=true := checkRun_join (p:=blockTest smallWord) (s:=680) (n:=4) (m:=4) k42_43 k43_44
private theorem k40_44 : checkRun (blockTest smallWord) 16 672=true := checkRun_join (p:=blockTest smallWord) (s:=672) (n:=8) (m:=8) k40_42 k42_44
private theorem k44_45 : checkRun (blockTest smallWord) 4 688=true := by decide +kernel
private theorem k45_46 : checkRun (blockTest smallWord) 4 692=true := by decide +kernel
private theorem k44_46 : checkRun (blockTest smallWord) 8 688=true := checkRun_join (p:=blockTest smallWord) (s:=688) (n:=4) (m:=4) k44_45 k45_46
private theorem k46_47 : checkRun (blockTest smallWord) 4 696=true := by decide +kernel
private theorem k47_48 : checkRun (blockTest smallWord) 4 700=true := by decide +kernel
private theorem k46_48 : checkRun (blockTest smallWord) 8 696=true := checkRun_join (p:=blockTest smallWord) (s:=696) (n:=4) (m:=4) k46_47 k47_48
private theorem k44_48 : checkRun (blockTest smallWord) 16 688=true := checkRun_join (p:=blockTest smallWord) (s:=688) (n:=8) (m:=8) k44_46 k46_48
private theorem k40_48 : checkRun (blockTest smallWord) 32 672=true := checkRun_join (p:=blockTest smallWord) (s:=672) (n:=16) (m:=16) k40_44 k44_48
private theorem k32_48 : checkRun (blockTest smallWord) 64 640=true := checkRun_join (p:=blockTest smallWord) (s:=640) (n:=32) (m:=32) k32_40 k40_48
private theorem k48_49 : checkRun (blockTest smallWord) 4 704=true := by decide +kernel
private theorem k49_50 : checkRun (blockTest smallWord) 4 708=true := by decide +kernel
private theorem k48_50 : checkRun (blockTest smallWord) 8 704=true := checkRun_join (p:=blockTest smallWord) (s:=704) (n:=4) (m:=4) k48_49 k49_50
private theorem k50_51 : checkRun (blockTest smallWord) 4 712=true := by decide +kernel
private theorem k51_52 : checkRun (blockTest smallWord) 4 716=true := by decide +kernel
private theorem k50_52 : checkRun (blockTest smallWord) 8 712=true := checkRun_join (p:=blockTest smallWord) (s:=712) (n:=4) (m:=4) k50_51 k51_52
private theorem k48_52 : checkRun (blockTest smallWord) 16 704=true := checkRun_join (p:=blockTest smallWord) (s:=704) (n:=8) (m:=8) k48_50 k50_52
private theorem k52_53 : checkRun (blockTest smallWord) 4 720=true := by decide +kernel
private theorem k53_54 : checkRun (blockTest smallWord) 4 724=true := by decide +kernel
private theorem k52_54 : checkRun (blockTest smallWord) 8 720=true := checkRun_join (p:=blockTest smallWord) (s:=720) (n:=4) (m:=4) k52_53 k53_54
private theorem k54_55 : checkRun (blockTest smallWord) 4 728=true := by decide +kernel
private theorem k55_56 : checkRun (blockTest smallWord) 4 732=true := by decide +kernel
private theorem k54_56 : checkRun (blockTest smallWord) 8 728=true := checkRun_join (p:=blockTest smallWord) (s:=728) (n:=4) (m:=4) k54_55 k55_56
private theorem k52_56 : checkRun (blockTest smallWord) 16 720=true := checkRun_join (p:=blockTest smallWord) (s:=720) (n:=8) (m:=8) k52_54 k54_56
private theorem k48_56 : checkRun (blockTest smallWord) 32 704=true := checkRun_join (p:=blockTest smallWord) (s:=704) (n:=16) (m:=16) k48_52 k52_56
private theorem k56_57 : checkRun (blockTest smallWord) 4 736=true := by decide +kernel
private theorem k57_58 : checkRun (blockTest smallWord) 4 740=true := by decide +kernel
private theorem k56_58 : checkRun (blockTest smallWord) 8 736=true := checkRun_join (p:=blockTest smallWord) (s:=736) (n:=4) (m:=4) k56_57 k57_58
private theorem k58_59 : checkRun (blockTest smallWord) 4 744=true := by decide +kernel
private theorem k59_60 : checkRun (blockTest smallWord) 4 748=true := by decide +kernel
private theorem k58_60 : checkRun (blockTest smallWord) 8 744=true := checkRun_join (p:=blockTest smallWord) (s:=744) (n:=4) (m:=4) k58_59 k59_60
private theorem k56_60 : checkRun (blockTest smallWord) 16 736=true := checkRun_join (p:=blockTest smallWord) (s:=736) (n:=8) (m:=8) k56_58 k58_60
private theorem k60_61 : checkRun (blockTest smallWord) 4 752=true := by decide +kernel
private theorem k61_62 : checkRun (blockTest smallWord) 4 756=true := by decide +kernel
private theorem k60_62 : checkRun (blockTest smallWord) 8 752=true := checkRun_join (p:=blockTest smallWord) (s:=752) (n:=4) (m:=4) k60_61 k61_62
private theorem k62_63 : checkRun (blockTest smallWord) 4 760=true := by decide +kernel
private theorem k63_64 : checkRun (blockTest smallWord) 4 764=true := by decide +kernel
private theorem k62_64 : checkRun (blockTest smallWord) 8 760=true := checkRun_join (p:=blockTest smallWord) (s:=760) (n:=4) (m:=4) k62_63 k63_64
private theorem k60_64 : checkRun (blockTest smallWord) 16 752=true := checkRun_join (p:=blockTest smallWord) (s:=752) (n:=8) (m:=8) k60_62 k62_64
private theorem k56_64 : checkRun (blockTest smallWord) 32 736=true := checkRun_join (p:=blockTest smallWord) (s:=736) (n:=16) (m:=16) k56_60 k60_64
private theorem k48_64 : checkRun (blockTest smallWord) 64 704=true := checkRun_join (p:=blockTest smallWord) (s:=704) (n:=32) (m:=32) k48_56 k56_64
private theorem k32_64 : checkRun (blockTest smallWord) 128 640=true := checkRun_join (p:=blockTest smallWord) (s:=640) (n:=64) (m:=64) k32_48 k48_64
private theorem k0_64 : checkRun (blockTest smallWord) 256 512=true := checkRun_join (p:=blockTest smallWord) (s:=512) (n:=128) (m:=128) k0_32 k32_64
alias bound := k0_64
end ButheAnchor.Seven.PrefixPart02
