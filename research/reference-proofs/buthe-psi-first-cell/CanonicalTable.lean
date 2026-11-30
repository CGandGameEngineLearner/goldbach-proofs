import TableResult
import Links00
import Links04
import Links08
import Links12
import Links16
import Links20
import Links24
import Links28
import Links32
import Links36
import Links40
import Links44
import Links48
import Links52
import Links56
import Links60
namespace ButheAnchor.Seven.Table
private theorem k0_1 : Agrees t0_1 0 4096 := Links00.part0
private theorem k1_2 : Agrees t1_2 4096 32768 := Links00.part1
private theorem k0_2 : Agrees t0_2 0 36864 := agrees_join (a:=0) (n:=4096) (m:=32768) (l:=t0_1) (r:=t1_2) k0_1 k1_2
private theorem k2_3 : Agrees t2_3 36864 32768 := Links00.part2
private theorem k3_4 : Agrees t3_4 69632 32768 := Links00.part3
private theorem k2_4 : Agrees t2_4 36864 65536 := agrees_join (a:=36864) (n:=32768) (m:=32768) (l:=t2_3) (r:=t3_4) k2_3 k3_4
private theorem k0_4 : Agrees t0_4 0 102400 := agrees_join (a:=0) (n:=36864) (m:=65536) (l:=t0_2) (r:=t2_4) k0_2 k2_4
private theorem k4_5 : Agrees t4_5 102400 32768 := Links04.part4
private theorem k5_6 : Agrees t5_6 135168 32768 := Links04.part5
private theorem k4_6 : Agrees t4_6 102400 65536 := agrees_join (a:=102400) (n:=32768) (m:=32768) (l:=t4_5) (r:=t5_6) k4_5 k5_6
private theorem k6_7 : Agrees t6_7 167936 32768 := Links04.part6
private theorem k7_8 : Agrees t7_8 200704 32768 := Links04.part7
private theorem k6_8 : Agrees t6_8 167936 65536 := agrees_join (a:=167936) (n:=32768) (m:=32768) (l:=t6_7) (r:=t7_8) k6_7 k7_8
private theorem k4_8 : Agrees t4_8 102400 131072 := agrees_join (a:=102400) (n:=65536) (m:=65536) (l:=t4_6) (r:=t6_8) k4_6 k6_8
private theorem k0_8 : Agrees t0_8 0 233472 := agrees_join (a:=0) (n:=102400) (m:=131072) (l:=t0_4) (r:=t4_8) k0_4 k4_8
private theorem k8_9 : Agrees t8_9 233472 32768 := Links08.part8
private theorem k9_10 : Agrees t9_10 266240 32768 := Links08.part9
private theorem k8_10 : Agrees t8_10 233472 65536 := agrees_join (a:=233472) (n:=32768) (m:=32768) (l:=t8_9) (r:=t9_10) k8_9 k9_10
private theorem k10_11 : Agrees t10_11 299008 32768 := Links08.part10
private theorem k11_12 : Agrees t11_12 331776 32768 := Links08.part11
private theorem k10_12 : Agrees t10_12 299008 65536 := agrees_join (a:=299008) (n:=32768) (m:=32768) (l:=t10_11) (r:=t11_12) k10_11 k11_12
private theorem k8_12 : Agrees t8_12 233472 131072 := agrees_join (a:=233472) (n:=65536) (m:=65536) (l:=t8_10) (r:=t10_12) k8_10 k10_12
private theorem k12_13 : Agrees t12_13 364544 32768 := Links12.part12
private theorem k13_14 : Agrees t13_14 397312 32768 := Links12.part13
private theorem k12_14 : Agrees t12_14 364544 65536 := agrees_join (a:=364544) (n:=32768) (m:=32768) (l:=t12_13) (r:=t13_14) k12_13 k13_14
private theorem k14_15 : Agrees t14_15 430080 32768 := Links12.part14
private theorem k15_16 : Agrees t15_16 462848 32768 := Links12.part15
private theorem k14_16 : Agrees t14_16 430080 65536 := agrees_join (a:=430080) (n:=32768) (m:=32768) (l:=t14_15) (r:=t15_16) k14_15 k15_16
private theorem k12_16 : Agrees t12_16 364544 131072 := agrees_join (a:=364544) (n:=65536) (m:=65536) (l:=t12_14) (r:=t14_16) k12_14 k14_16
private theorem k8_16 : Agrees t8_16 233472 262144 := agrees_join (a:=233472) (n:=131072) (m:=131072) (l:=t8_12) (r:=t12_16) k8_12 k12_16
private theorem k0_16 : Agrees t0_16 0 495616 := agrees_join (a:=0) (n:=233472) (m:=262144) (l:=t0_8) (r:=t8_16) k0_8 k8_16
private theorem k16_17 : Agrees t16_17 495616 32768 := Links16.part16
private theorem k17_18 : Agrees t17_18 528384 32768 := Links16.part17
private theorem k16_18 : Agrees t16_18 495616 65536 := agrees_join (a:=495616) (n:=32768) (m:=32768) (l:=t16_17) (r:=t17_18) k16_17 k17_18
private theorem k18_19 : Agrees t18_19 561152 32768 := Links16.part18
private theorem k19_20 : Agrees t19_20 593920 32768 := Links16.part19
private theorem k18_20 : Agrees t18_20 561152 65536 := agrees_join (a:=561152) (n:=32768) (m:=32768) (l:=t18_19) (r:=t19_20) k18_19 k19_20
private theorem k16_20 : Agrees t16_20 495616 131072 := agrees_join (a:=495616) (n:=65536) (m:=65536) (l:=t16_18) (r:=t18_20) k16_18 k18_20
private theorem k20_21 : Agrees t20_21 626688 32768 := Links20.part20
private theorem k21_22 : Agrees t21_22 659456 32768 := Links20.part21
private theorem k20_22 : Agrees t20_22 626688 65536 := agrees_join (a:=626688) (n:=32768) (m:=32768) (l:=t20_21) (r:=t21_22) k20_21 k21_22
private theorem k22_23 : Agrees t22_23 692224 32768 := Links20.part22
private theorem k23_24 : Agrees t23_24 724992 32768 := Links20.part23
private theorem k22_24 : Agrees t22_24 692224 65536 := agrees_join (a:=692224) (n:=32768) (m:=32768) (l:=t22_23) (r:=t23_24) k22_23 k23_24
private theorem k20_24 : Agrees t20_24 626688 131072 := agrees_join (a:=626688) (n:=65536) (m:=65536) (l:=t20_22) (r:=t22_24) k20_22 k22_24
private theorem k16_24 : Agrees t16_24 495616 262144 := agrees_join (a:=495616) (n:=131072) (m:=131072) (l:=t16_20) (r:=t20_24) k16_20 k20_24
private theorem k24_25 : Agrees t24_25 757760 32768 := Links24.part24
private theorem k25_26 : Agrees t25_26 790528 32768 := Links24.part25
private theorem k24_26 : Agrees t24_26 757760 65536 := agrees_join (a:=757760) (n:=32768) (m:=32768) (l:=t24_25) (r:=t25_26) k24_25 k25_26
private theorem k26_27 : Agrees t26_27 823296 32768 := Links24.part26
private theorem k27_28 : Agrees t27_28 856064 32768 := Links24.part27
private theorem k26_28 : Agrees t26_28 823296 65536 := agrees_join (a:=823296) (n:=32768) (m:=32768) (l:=t26_27) (r:=t27_28) k26_27 k27_28
private theorem k24_28 : Agrees t24_28 757760 131072 := agrees_join (a:=757760) (n:=65536) (m:=65536) (l:=t24_26) (r:=t26_28) k24_26 k26_28
private theorem k28_29 : Agrees t28_29 888832 32768 := Links28.part28
private theorem k29_30 : Agrees t29_30 921600 32768 := Links28.part29
private theorem k28_30 : Agrees t28_30 888832 65536 := agrees_join (a:=888832) (n:=32768) (m:=32768) (l:=t28_29) (r:=t29_30) k28_29 k29_30
private theorem k30_31 : Agrees t30_31 954368 32768 := Links28.part30
private theorem k31_32 : Agrees t31_32 987136 12864 := Links28.part31
private theorem k30_32 : Agrees t30_32 954368 45632 := agrees_join (a:=954368) (n:=32768) (m:=12864) (l:=t30_31) (r:=t31_32) k30_31 k31_32
private theorem k28_32 : Agrees t28_32 888832 111168 := agrees_join (a:=888832) (n:=65536) (m:=45632) (l:=t28_30) (r:=t30_32) k28_30 k30_32
private theorem k24_32 : Agrees t24_32 757760 242240 := agrees_join (a:=757760) (n:=131072) (m:=111168) (l:=t24_28) (r:=t28_32) k24_28 k28_32
private theorem k16_32 : Agrees t16_32 495616 504384 := agrees_join (a:=495616) (n:=262144) (m:=242240) (l:=t16_24) (r:=t24_32) k16_24 k24_32
private theorem k0_32 : Agrees t0_32 0 1000000 := agrees_join (a:=0) (n:=495616) (m:=504384) (l:=t0_16) (r:=t16_32) k0_16 k16_32
private theorem k32_33 : Agrees t32_33 1000000 4096 := Links32.part32
private theorem k33_34 : Agrees t33_34 1004096 32768 := Links32.part33
private theorem k32_34 : Agrees t32_34 1000000 36864 := agrees_join (a:=1000000) (n:=4096) (m:=32768) (l:=t32_33) (r:=t33_34) k32_33 k33_34
private theorem k34_35 : Agrees t34_35 1036864 32768 := Links32.part34
private theorem k35_36 : Agrees t35_36 1069632 32768 := Links32.part35
private theorem k34_36 : Agrees t34_36 1036864 65536 := agrees_join (a:=1036864) (n:=32768) (m:=32768) (l:=t34_35) (r:=t35_36) k34_35 k35_36
private theorem k32_36 : Agrees t32_36 1000000 102400 := agrees_join (a:=1000000) (n:=36864) (m:=65536) (l:=t32_34) (r:=t34_36) k32_34 k34_36
private theorem k36_37 : Agrees t36_37 1102400 32768 := Links36.part36
private theorem k37_38 : Agrees t37_38 1135168 32768 := Links36.part37
private theorem k36_38 : Agrees t36_38 1102400 65536 := agrees_join (a:=1102400) (n:=32768) (m:=32768) (l:=t36_37) (r:=t37_38) k36_37 k37_38
private theorem k38_39 : Agrees t38_39 1167936 32768 := Links36.part38
private theorem k39_40 : Agrees t39_40 1200704 32768 := Links36.part39
private theorem k38_40 : Agrees t38_40 1167936 65536 := agrees_join (a:=1167936) (n:=32768) (m:=32768) (l:=t38_39) (r:=t39_40) k38_39 k39_40
private theorem k36_40 : Agrees t36_40 1102400 131072 := agrees_join (a:=1102400) (n:=65536) (m:=65536) (l:=t36_38) (r:=t38_40) k36_38 k38_40
private theorem k32_40 : Agrees t32_40 1000000 233472 := agrees_join (a:=1000000) (n:=102400) (m:=131072) (l:=t32_36) (r:=t36_40) k32_36 k36_40
private theorem k40_41 : Agrees t40_41 1233472 32768 := Links40.part40
private theorem k41_42 : Agrees t41_42 1266240 32768 := Links40.part41
private theorem k40_42 : Agrees t40_42 1233472 65536 := agrees_join (a:=1233472) (n:=32768) (m:=32768) (l:=t40_41) (r:=t41_42) k40_41 k41_42
private theorem k42_43 : Agrees t42_43 1299008 32768 := Links40.part42
private theorem k43_44 : Agrees t43_44 1331776 32768 := Links40.part43
private theorem k42_44 : Agrees t42_44 1299008 65536 := agrees_join (a:=1299008) (n:=32768) (m:=32768) (l:=t42_43) (r:=t43_44) k42_43 k43_44
private theorem k40_44 : Agrees t40_44 1233472 131072 := agrees_join (a:=1233472) (n:=65536) (m:=65536) (l:=t40_42) (r:=t42_44) k40_42 k42_44
private theorem k44_45 : Agrees t44_45 1364544 32768 := Links44.part44
private theorem k45_46 : Agrees t45_46 1397312 32768 := Links44.part45
private theorem k44_46 : Agrees t44_46 1364544 65536 := agrees_join (a:=1364544) (n:=32768) (m:=32768) (l:=t44_45) (r:=t45_46) k44_45 k45_46
private theorem k46_47 : Agrees t46_47 1430080 32768 := Links44.part46
private theorem k47_48 : Agrees t47_48 1462848 32768 := Links44.part47
private theorem k46_48 : Agrees t46_48 1430080 65536 := agrees_join (a:=1430080) (n:=32768) (m:=32768) (l:=t46_47) (r:=t47_48) k46_47 k47_48
private theorem k44_48 : Agrees t44_48 1364544 131072 := agrees_join (a:=1364544) (n:=65536) (m:=65536) (l:=t44_46) (r:=t46_48) k44_46 k46_48
private theorem k40_48 : Agrees t40_48 1233472 262144 := agrees_join (a:=1233472) (n:=131072) (m:=131072) (l:=t40_44) (r:=t44_48) k40_44 k44_48
private theorem k32_48 : Agrees t32_48 1000000 495616 := agrees_join (a:=1000000) (n:=233472) (m:=262144) (l:=t32_40) (r:=t40_48) k32_40 k40_48
private theorem k48_49 : Agrees t48_49 1495616 32768 := Links48.part48
private theorem k49_50 : Agrees t49_50 1528384 32768 := Links48.part49
private theorem k48_50 : Agrees t48_50 1495616 65536 := agrees_join (a:=1495616) (n:=32768) (m:=32768) (l:=t48_49) (r:=t49_50) k48_49 k49_50
private theorem k50_51 : Agrees t50_51 1561152 32768 := Links48.part50
private theorem k51_52 : Agrees t51_52 1593920 32768 := Links48.part51
private theorem k50_52 : Agrees t50_52 1561152 65536 := agrees_join (a:=1561152) (n:=32768) (m:=32768) (l:=t50_51) (r:=t51_52) k50_51 k51_52
private theorem k48_52 : Agrees t48_52 1495616 131072 := agrees_join (a:=1495616) (n:=65536) (m:=65536) (l:=t48_50) (r:=t50_52) k48_50 k50_52
private theorem k52_53 : Agrees t52_53 1626688 32768 := Links52.part52
private theorem k53_54 : Agrees t53_54 1659456 32768 := Links52.part53
private theorem k52_54 : Agrees t52_54 1626688 65536 := agrees_join (a:=1626688) (n:=32768) (m:=32768) (l:=t52_53) (r:=t53_54) k52_53 k53_54
private theorem k54_55 : Agrees t54_55 1692224 32768 := Links52.part54
private theorem k55_56 : Agrees t55_56 1724992 32768 := Links52.part55
private theorem k54_56 : Agrees t54_56 1692224 65536 := agrees_join (a:=1692224) (n:=32768) (m:=32768) (l:=t54_55) (r:=t55_56) k54_55 k55_56
private theorem k52_56 : Agrees t52_56 1626688 131072 := agrees_join (a:=1626688) (n:=65536) (m:=65536) (l:=t52_54) (r:=t54_56) k52_54 k54_56
private theorem k48_56 : Agrees t48_56 1495616 262144 := agrees_join (a:=1495616) (n:=131072) (m:=131072) (l:=t48_52) (r:=t52_56) k48_52 k52_56
private theorem k56_57 : Agrees t56_57 1757760 32768 := Links56.part56
private theorem k57_58 : Agrees t57_58 1790528 32768 := Links56.part57
private theorem k56_58 : Agrees t56_58 1757760 65536 := agrees_join (a:=1757760) (n:=32768) (m:=32768) (l:=t56_57) (r:=t57_58) k56_57 k57_58
private theorem k58_59 : Agrees t58_59 1823296 32768 := Links56.part58
private theorem k59_60 : Agrees t59_60 1856064 32768 := Links56.part59
private theorem k58_60 : Agrees t58_60 1823296 65536 := agrees_join (a:=1823296) (n:=32768) (m:=32768) (l:=t58_59) (r:=t59_60) k58_59 k59_60
private theorem k56_60 : Agrees t56_60 1757760 131072 := agrees_join (a:=1757760) (n:=65536) (m:=65536) (l:=t56_58) (r:=t58_60) k56_58 k58_60
private theorem k60_61 : Agrees t60_61 1888832 32768 := Links60.part60
private theorem k61_62 : Agrees t61_62 1921600 32768 := Links60.part61
private theorem k60_62 : Agrees t60_62 1888832 65536 := agrees_join (a:=1888832) (n:=32768) (m:=32768) (l:=t60_61) (r:=t61_62) k60_61 k61_62
private theorem k62_63 : Agrees t62_63 1954368 32768 := Links60.part62
private theorem k63_64 : Agrees t63_64 1987136 12863 := Links60.part63
private theorem k62_64 : Agrees t62_64 1954368 45631 := agrees_join (a:=1954368) (n:=32768) (m:=12863) (l:=t62_63) (r:=t63_64) k62_63 k63_64
private theorem k60_64 : Agrees t60_64 1888832 111167 := agrees_join (a:=1888832) (n:=65536) (m:=45631) (l:=t60_62) (r:=t62_64) k60_62 k62_64
private theorem k56_64 : Agrees t56_64 1757760 242239 := agrees_join (a:=1757760) (n:=131072) (m:=111167) (l:=t56_60) (r:=t60_64) k56_60 k60_64
private theorem k48_64 : Agrees t48_64 1495616 504383 := agrees_join (a:=1495616) (n:=262144) (m:=242239) (l:=t48_56) (r:=t56_64) k48_56 k56_64
private theorem k32_64 : Agrees t32_64 1000000 999999 := agrees_join (a:=1000000) (n:=495616) (m:=504383) (l:=t32_48) (r:=t48_64) k32_48 k48_64
private theorem k0_64 : Agrees t0_64 0 1999999 := agrees_join (a:=0) (n:=1000000) (m:=999999) (l:=t0_32) (r:=t32_64) k0_32 k32_64
theorem identity (i : ℕ) (hi : i < 1999999) : supplied i=candidate i := k0_64 i (Nat.zero_le _) hi
end ButheAnchor.Seven.Table
