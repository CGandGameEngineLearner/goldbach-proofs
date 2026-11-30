import PrefixData
namespace ButheAnchor.Seven.PrefixPart10
private theorem k0_1 : checkRun (blockTest smallWord) 4 2560=true := by decide +kernel
private theorem k1_2 : checkRun (blockTest smallWord) 4 2564=true := by decide +kernel
private theorem k0_2 : checkRun (blockTest smallWord) 8 2560=true := checkRun_join (p:=blockTest smallWord) (s:=2560) (n:=4) (m:=4) k0_1 k1_2
private theorem k2_3 : checkRun (blockTest smallWord) 4 2568=true := by decide +kernel
private theorem k3_4 : checkRun (blockTest smallWord) 4 2572=true := by decide +kernel
private theorem k2_4 : checkRun (blockTest smallWord) 8 2568=true := checkRun_join (p:=blockTest smallWord) (s:=2568) (n:=4) (m:=4) k2_3 k3_4
private theorem k0_4 : checkRun (blockTest smallWord) 16 2560=true := checkRun_join (p:=blockTest smallWord) (s:=2560) (n:=8) (m:=8) k0_2 k2_4
private theorem k4_5 : checkRun (blockTest smallWord) 4 2576=true := by decide +kernel
private theorem k5_6 : checkRun (blockTest smallWord) 4 2580=true := by decide +kernel
private theorem k4_6 : checkRun (blockTest smallWord) 8 2576=true := checkRun_join (p:=blockTest smallWord) (s:=2576) (n:=4) (m:=4) k4_5 k5_6
private theorem k6_7 : checkRun (blockTest smallWord) 4 2584=true := by decide +kernel
private theorem k7_8 : checkRun (blockTest smallWord) 4 2588=true := by decide +kernel
private theorem k6_8 : checkRun (blockTest smallWord) 8 2584=true := checkRun_join (p:=blockTest smallWord) (s:=2584) (n:=4) (m:=4) k6_7 k7_8
private theorem k4_8 : checkRun (blockTest smallWord) 16 2576=true := checkRun_join (p:=blockTest smallWord) (s:=2576) (n:=8) (m:=8) k4_6 k6_8
private theorem k0_8 : checkRun (blockTest smallWord) 32 2560=true := checkRun_join (p:=blockTest smallWord) (s:=2560) (n:=16) (m:=16) k0_4 k4_8
private theorem k8_9 : checkRun (blockTest smallWord) 4 2592=true := by decide +kernel
private theorem k9_10 : checkRun (blockTest smallWord) 4 2596=true := by decide +kernel
private theorem k8_10 : checkRun (blockTest smallWord) 8 2592=true := checkRun_join (p:=blockTest smallWord) (s:=2592) (n:=4) (m:=4) k8_9 k9_10
private theorem k10_11 : checkRun (blockTest smallWord) 4 2600=true := by decide +kernel
private theorem k11_12 : checkRun (blockTest smallWord) 4 2604=true := by decide +kernel
private theorem k10_12 : checkRun (blockTest smallWord) 8 2600=true := checkRun_join (p:=blockTest smallWord) (s:=2600) (n:=4) (m:=4) k10_11 k11_12
private theorem k8_12 : checkRun (blockTest smallWord) 16 2592=true := checkRun_join (p:=blockTest smallWord) (s:=2592) (n:=8) (m:=8) k8_10 k10_12
private theorem k12_13 : checkRun (blockTest smallWord) 4 2608=true := by decide +kernel
private theorem k13_14 : checkRun (blockTest smallWord) 4 2612=true := by decide +kernel
private theorem k12_14 : checkRun (blockTest smallWord) 8 2608=true := checkRun_join (p:=blockTest smallWord) (s:=2608) (n:=4) (m:=4) k12_13 k13_14
private theorem k14_15 : checkRun (blockTest smallWord) 4 2616=true := by decide +kernel
private theorem k15_16 : checkRun (blockTest smallWord) 4 2620=true := by decide +kernel
private theorem k14_16 : checkRun (blockTest smallWord) 8 2616=true := checkRun_join (p:=blockTest smallWord) (s:=2616) (n:=4) (m:=4) k14_15 k15_16
private theorem k12_16 : checkRun (blockTest smallWord) 16 2608=true := checkRun_join (p:=blockTest smallWord) (s:=2608) (n:=8) (m:=8) k12_14 k14_16
private theorem k8_16 : checkRun (blockTest smallWord) 32 2592=true := checkRun_join (p:=blockTest smallWord) (s:=2592) (n:=16) (m:=16) k8_12 k12_16
private theorem k0_16 : checkRun (blockTest smallWord) 64 2560=true := checkRun_join (p:=blockTest smallWord) (s:=2560) (n:=32) (m:=32) k0_8 k8_16
private theorem k16_17 : checkRun (blockTest smallWord) 4 2624=true := by decide +kernel
private theorem k17_18 : checkRun (blockTest smallWord) 4 2628=true := by decide +kernel
private theorem k16_18 : checkRun (blockTest smallWord) 8 2624=true := checkRun_join (p:=blockTest smallWord) (s:=2624) (n:=4) (m:=4) k16_17 k17_18
private theorem k18_19 : checkRun (blockTest smallWord) 4 2632=true := by decide +kernel
private theorem k19_20 : checkRun (blockTest smallWord) 4 2636=true := by decide +kernel
private theorem k18_20 : checkRun (blockTest smallWord) 8 2632=true := checkRun_join (p:=blockTest smallWord) (s:=2632) (n:=4) (m:=4) k18_19 k19_20
private theorem k16_20 : checkRun (blockTest smallWord) 16 2624=true := checkRun_join (p:=blockTest smallWord) (s:=2624) (n:=8) (m:=8) k16_18 k18_20
private theorem k20_21 : checkRun (blockTest smallWord) 4 2640=true := by decide +kernel
private theorem k21_22 : checkRun (blockTest smallWord) 4 2644=true := by decide +kernel
private theorem k20_22 : checkRun (blockTest smallWord) 8 2640=true := checkRun_join (p:=blockTest smallWord) (s:=2640) (n:=4) (m:=4) k20_21 k21_22
private theorem k22_23 : checkRun (blockTest smallWord) 4 2648=true := by decide +kernel
private theorem k23_24 : checkRun (blockTest smallWord) 4 2652=true := by decide +kernel
private theorem k22_24 : checkRun (blockTest smallWord) 8 2648=true := checkRun_join (p:=blockTest smallWord) (s:=2648) (n:=4) (m:=4) k22_23 k23_24
private theorem k20_24 : checkRun (blockTest smallWord) 16 2640=true := checkRun_join (p:=blockTest smallWord) (s:=2640) (n:=8) (m:=8) k20_22 k22_24
private theorem k16_24 : checkRun (blockTest smallWord) 32 2624=true := checkRun_join (p:=blockTest smallWord) (s:=2624) (n:=16) (m:=16) k16_20 k20_24
private theorem k24_25 : checkRun (blockTest smallWord) 4 2656=true := by decide +kernel
private theorem k25_26 : checkRun (blockTest smallWord) 4 2660=true := by decide +kernel
private theorem k24_26 : checkRun (blockTest smallWord) 8 2656=true := checkRun_join (p:=blockTest smallWord) (s:=2656) (n:=4) (m:=4) k24_25 k25_26
private theorem k26_27 : checkRun (blockTest smallWord) 4 2664=true := by decide +kernel
private theorem k27_28 : checkRun (blockTest smallWord) 4 2668=true := by decide +kernel
private theorem k26_28 : checkRun (blockTest smallWord) 8 2664=true := checkRun_join (p:=blockTest smallWord) (s:=2664) (n:=4) (m:=4) k26_27 k27_28
private theorem k24_28 : checkRun (blockTest smallWord) 16 2656=true := checkRun_join (p:=blockTest smallWord) (s:=2656) (n:=8) (m:=8) k24_26 k26_28
private theorem k28_29 : checkRun (blockTest smallWord) 4 2672=true := by decide +kernel
private theorem k29_30 : checkRun (blockTest smallWord) 4 2676=true := by decide +kernel
private theorem k28_30 : checkRun (blockTest smallWord) 8 2672=true := checkRun_join (p:=blockTest smallWord) (s:=2672) (n:=4) (m:=4) k28_29 k29_30
private theorem k30_31 : checkRun (blockTest smallWord) 4 2680=true := by decide +kernel
private theorem k31_32 : checkRun (blockTest smallWord) 4 2684=true := by decide +kernel
private theorem k30_32 : checkRun (blockTest smallWord) 8 2680=true := checkRun_join (p:=blockTest smallWord) (s:=2680) (n:=4) (m:=4) k30_31 k31_32
private theorem k28_32 : checkRun (blockTest smallWord) 16 2672=true := checkRun_join (p:=blockTest smallWord) (s:=2672) (n:=8) (m:=8) k28_30 k30_32
private theorem k24_32 : checkRun (blockTest smallWord) 32 2656=true := checkRun_join (p:=blockTest smallWord) (s:=2656) (n:=16) (m:=16) k24_28 k28_32
private theorem k16_32 : checkRun (blockTest smallWord) 64 2624=true := checkRun_join (p:=blockTest smallWord) (s:=2624) (n:=32) (m:=32) k16_24 k24_32
private theorem k0_32 : checkRun (blockTest smallWord) 128 2560=true := checkRun_join (p:=blockTest smallWord) (s:=2560) (n:=64) (m:=64) k0_16 k16_32
private theorem k32_33 : checkRun (blockTest smallWord) 4 2688=true := by decide +kernel
private theorem k33_34 : checkRun (blockTest smallWord) 4 2692=true := by decide +kernel
private theorem k32_34 : checkRun (blockTest smallWord) 8 2688=true := checkRun_join (p:=blockTest smallWord) (s:=2688) (n:=4) (m:=4) k32_33 k33_34
private theorem k34_35 : checkRun (blockTest smallWord) 4 2696=true := by decide +kernel
private theorem k35_36 : checkRun (blockTest smallWord) 4 2700=true := by decide +kernel
private theorem k34_36 : checkRun (blockTest smallWord) 8 2696=true := checkRun_join (p:=blockTest smallWord) (s:=2696) (n:=4) (m:=4) k34_35 k35_36
private theorem k32_36 : checkRun (blockTest smallWord) 16 2688=true := checkRun_join (p:=blockTest smallWord) (s:=2688) (n:=8) (m:=8) k32_34 k34_36
private theorem k36_37 : checkRun (blockTest smallWord) 4 2704=true := by decide +kernel
private theorem k37_38 : checkRun (blockTest smallWord) 4 2708=true := by decide +kernel
private theorem k36_38 : checkRun (blockTest smallWord) 8 2704=true := checkRun_join (p:=blockTest smallWord) (s:=2704) (n:=4) (m:=4) k36_37 k37_38
private theorem k38_39 : checkRun (blockTest smallWord) 4 2712=true := by decide +kernel
private theorem k39_40 : checkRun (blockTest smallWord) 4 2716=true := by decide +kernel
private theorem k38_40 : checkRun (blockTest smallWord) 8 2712=true := checkRun_join (p:=blockTest smallWord) (s:=2712) (n:=4) (m:=4) k38_39 k39_40
private theorem k36_40 : checkRun (blockTest smallWord) 16 2704=true := checkRun_join (p:=blockTest smallWord) (s:=2704) (n:=8) (m:=8) k36_38 k38_40
private theorem k32_40 : checkRun (blockTest smallWord) 32 2688=true := checkRun_join (p:=blockTest smallWord) (s:=2688) (n:=16) (m:=16) k32_36 k36_40
private theorem k40_41 : checkRun (blockTest smallWord) 4 2720=true := by decide +kernel
private theorem k41_42 : checkRun (blockTest smallWord) 4 2724=true := by decide +kernel
private theorem k40_42 : checkRun (blockTest smallWord) 8 2720=true := checkRun_join (p:=blockTest smallWord) (s:=2720) (n:=4) (m:=4) k40_41 k41_42
private theorem k42_43 : checkRun (blockTest smallWord) 4 2728=true := by decide +kernel
private theorem k43_44 : checkRun (blockTest smallWord) 4 2732=true := by decide +kernel
private theorem k42_44 : checkRun (blockTest smallWord) 8 2728=true := checkRun_join (p:=blockTest smallWord) (s:=2728) (n:=4) (m:=4) k42_43 k43_44
private theorem k40_44 : checkRun (blockTest smallWord) 16 2720=true := checkRun_join (p:=blockTest smallWord) (s:=2720) (n:=8) (m:=8) k40_42 k42_44
private theorem k44_45 : checkRun (blockTest smallWord) 4 2736=true := by decide +kernel
private theorem k45_46 : checkRun (blockTest smallWord) 4 2740=true := by decide +kernel
private theorem k44_46 : checkRun (blockTest smallWord) 8 2736=true := checkRun_join (p:=blockTest smallWord) (s:=2736) (n:=4) (m:=4) k44_45 k45_46
private theorem k46_47 : checkRun (blockTest smallWord) 4 2744=true := by decide +kernel
private theorem k47_48 : checkRun (blockTest smallWord) 4 2748=true := by decide +kernel
private theorem k46_48 : checkRun (blockTest smallWord) 8 2744=true := checkRun_join (p:=blockTest smallWord) (s:=2744) (n:=4) (m:=4) k46_47 k47_48
private theorem k44_48 : checkRun (blockTest smallWord) 16 2736=true := checkRun_join (p:=blockTest smallWord) (s:=2736) (n:=8) (m:=8) k44_46 k46_48
private theorem k40_48 : checkRun (blockTest smallWord) 32 2720=true := checkRun_join (p:=blockTest smallWord) (s:=2720) (n:=16) (m:=16) k40_44 k44_48
private theorem k32_48 : checkRun (blockTest smallWord) 64 2688=true := checkRun_join (p:=blockTest smallWord) (s:=2688) (n:=32) (m:=32) k32_40 k40_48
private theorem k48_49 : checkRun (blockTest smallWord) 4 2752=true := by decide +kernel
private theorem k49_50 : checkRun (blockTest smallWord) 4 2756=true := by decide +kernel
private theorem k48_50 : checkRun (blockTest smallWord) 8 2752=true := checkRun_join (p:=blockTest smallWord) (s:=2752) (n:=4) (m:=4) k48_49 k49_50
private theorem k50_51 : checkRun (blockTest smallWord) 4 2760=true := by decide +kernel
private theorem k51_52 : checkRun (blockTest smallWord) 4 2764=true := by decide +kernel
private theorem k50_52 : checkRun (blockTest smallWord) 8 2760=true := checkRun_join (p:=blockTest smallWord) (s:=2760) (n:=4) (m:=4) k50_51 k51_52
private theorem k48_52 : checkRun (blockTest smallWord) 16 2752=true := checkRun_join (p:=blockTest smallWord) (s:=2752) (n:=8) (m:=8) k48_50 k50_52
private theorem k52_53 : checkRun (blockTest smallWord) 4 2768=true := by decide +kernel
private theorem k53_54 : checkRun (blockTest smallWord) 4 2772=true := by decide +kernel
private theorem k52_54 : checkRun (blockTest smallWord) 8 2768=true := checkRun_join (p:=blockTest smallWord) (s:=2768) (n:=4) (m:=4) k52_53 k53_54
private theorem k54_55 : checkRun (blockTest smallWord) 4 2776=true := by decide +kernel
private theorem k55_56 : checkRun (blockTest smallWord) 4 2780=true := by decide +kernel
private theorem k54_56 : checkRun (blockTest smallWord) 8 2776=true := checkRun_join (p:=blockTest smallWord) (s:=2776) (n:=4) (m:=4) k54_55 k55_56
private theorem k52_56 : checkRun (blockTest smallWord) 16 2768=true := checkRun_join (p:=blockTest smallWord) (s:=2768) (n:=8) (m:=8) k52_54 k54_56
private theorem k48_56 : checkRun (blockTest smallWord) 32 2752=true := checkRun_join (p:=blockTest smallWord) (s:=2752) (n:=16) (m:=16) k48_52 k52_56
private theorem k56_57 : checkRun (blockTest smallWord) 4 2784=true := by decide +kernel
private theorem k57_58 : checkRun (blockTest smallWord) 4 2788=true := by decide +kernel
private theorem k56_58 : checkRun (blockTest smallWord) 8 2784=true := checkRun_join (p:=blockTest smallWord) (s:=2784) (n:=4) (m:=4) k56_57 k57_58
private theorem k58_59 : checkRun (blockTest smallWord) 4 2792=true := by decide +kernel
private theorem k59_60 : checkRun (blockTest smallWord) 4 2796=true := by decide +kernel
private theorem k58_60 : checkRun (blockTest smallWord) 8 2792=true := checkRun_join (p:=blockTest smallWord) (s:=2792) (n:=4) (m:=4) k58_59 k59_60
private theorem k56_60 : checkRun (blockTest smallWord) 16 2784=true := checkRun_join (p:=blockTest smallWord) (s:=2784) (n:=8) (m:=8) k56_58 k58_60
private theorem k60_61 : checkRun (blockTest smallWord) 4 2800=true := by decide +kernel
private theorem k61_62 : checkRun (blockTest smallWord) 4 2804=true := by decide +kernel
private theorem k60_62 : checkRun (blockTest smallWord) 8 2800=true := checkRun_join (p:=blockTest smallWord) (s:=2800) (n:=4) (m:=4) k60_61 k61_62
private theorem k62_63 : checkRun (blockTest smallWord) 4 2808=true := by decide +kernel
private theorem k63_64 : checkRun (blockTest smallWord) 4 2812=true := by decide +kernel
private theorem k62_64 : checkRun (blockTest smallWord) 8 2808=true := checkRun_join (p:=blockTest smallWord) (s:=2808) (n:=4) (m:=4) k62_63 k63_64
private theorem k60_64 : checkRun (blockTest smallWord) 16 2800=true := checkRun_join (p:=blockTest smallWord) (s:=2800) (n:=8) (m:=8) k60_62 k62_64
private theorem k56_64 : checkRun (blockTest smallWord) 32 2784=true := checkRun_join (p:=blockTest smallWord) (s:=2784) (n:=16) (m:=16) k56_60 k60_64
private theorem k48_64 : checkRun (blockTest smallWord) 64 2752=true := checkRun_join (p:=blockTest smallWord) (s:=2752) (n:=32) (m:=32) k48_56 k56_64
private theorem k32_64 : checkRun (blockTest smallWord) 128 2688=true := checkRun_join (p:=blockTest smallWord) (s:=2688) (n:=64) (m:=64) k32_48 k48_64
private theorem k0_64 : checkRun (blockTest smallWord) 256 2560=true := checkRun_join (p:=blockTest smallWord) (s:=2560) (n:=128) (m:=128) k0_32 k32_64
alias bound := k0_64
end ButheAnchor.Seven.PrefixPart10
