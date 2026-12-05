import PrefixData
namespace ButheAnchor.Seven.PrefixPart05
private theorem k0_1 : checkRun (blockTest smallWord) 4 1280=true := by decide +kernel
private theorem k1_2 : checkRun (blockTest smallWord) 4 1284=true := by decide +kernel
private theorem k0_2 : checkRun (blockTest smallWord) 8 1280=true := checkRun_join (p:=blockTest smallWord) (s:=1280) (n:=4) (m:=4) k0_1 k1_2
private theorem k2_3 : checkRun (blockTest smallWord) 4 1288=true := by decide +kernel
private theorem k3_4 : checkRun (blockTest smallWord) 4 1292=true := by decide +kernel
private theorem k2_4 : checkRun (blockTest smallWord) 8 1288=true := checkRun_join (p:=blockTest smallWord) (s:=1288) (n:=4) (m:=4) k2_3 k3_4
private theorem k0_4 : checkRun (blockTest smallWord) 16 1280=true := checkRun_join (p:=blockTest smallWord) (s:=1280) (n:=8) (m:=8) k0_2 k2_4
private theorem k4_5 : checkRun (blockTest smallWord) 4 1296=true := by decide +kernel
private theorem k5_6 : checkRun (blockTest smallWord) 4 1300=true := by decide +kernel
private theorem k4_6 : checkRun (blockTest smallWord) 8 1296=true := checkRun_join (p:=blockTest smallWord) (s:=1296) (n:=4) (m:=4) k4_5 k5_6
private theorem k6_7 : checkRun (blockTest smallWord) 4 1304=true := by decide +kernel
private theorem k7_8 : checkRun (blockTest smallWord) 4 1308=true := by decide +kernel
private theorem k6_8 : checkRun (blockTest smallWord) 8 1304=true := checkRun_join (p:=blockTest smallWord) (s:=1304) (n:=4) (m:=4) k6_7 k7_8
private theorem k4_8 : checkRun (blockTest smallWord) 16 1296=true := checkRun_join (p:=blockTest smallWord) (s:=1296) (n:=8) (m:=8) k4_6 k6_8
private theorem k0_8 : checkRun (blockTest smallWord) 32 1280=true := checkRun_join (p:=blockTest smallWord) (s:=1280) (n:=16) (m:=16) k0_4 k4_8
private theorem k8_9 : checkRun (blockTest smallWord) 4 1312=true := by decide +kernel
private theorem k9_10 : checkRun (blockTest smallWord) 4 1316=true := by decide +kernel
private theorem k8_10 : checkRun (blockTest smallWord) 8 1312=true := checkRun_join (p:=blockTest smallWord) (s:=1312) (n:=4) (m:=4) k8_9 k9_10
private theorem k10_11 : checkRun (blockTest smallWord) 4 1320=true := by decide +kernel
private theorem k11_12 : checkRun (blockTest smallWord) 4 1324=true := by decide +kernel
private theorem k10_12 : checkRun (blockTest smallWord) 8 1320=true := checkRun_join (p:=blockTest smallWord) (s:=1320) (n:=4) (m:=4) k10_11 k11_12
private theorem k8_12 : checkRun (blockTest smallWord) 16 1312=true := checkRun_join (p:=blockTest smallWord) (s:=1312) (n:=8) (m:=8) k8_10 k10_12
private theorem k12_13 : checkRun (blockTest smallWord) 4 1328=true := by decide +kernel
private theorem k13_14 : checkRun (blockTest smallWord) 4 1332=true := by decide +kernel
private theorem k12_14 : checkRun (blockTest smallWord) 8 1328=true := checkRun_join (p:=blockTest smallWord) (s:=1328) (n:=4) (m:=4) k12_13 k13_14
private theorem k14_15 : checkRun (blockTest smallWord) 4 1336=true := by decide +kernel
private theorem k15_16 : checkRun (blockTest smallWord) 4 1340=true := by decide +kernel
private theorem k14_16 : checkRun (blockTest smallWord) 8 1336=true := checkRun_join (p:=blockTest smallWord) (s:=1336) (n:=4) (m:=4) k14_15 k15_16
private theorem k12_16 : checkRun (blockTest smallWord) 16 1328=true := checkRun_join (p:=blockTest smallWord) (s:=1328) (n:=8) (m:=8) k12_14 k14_16
private theorem k8_16 : checkRun (blockTest smallWord) 32 1312=true := checkRun_join (p:=blockTest smallWord) (s:=1312) (n:=16) (m:=16) k8_12 k12_16
private theorem k0_16 : checkRun (blockTest smallWord) 64 1280=true := checkRun_join (p:=blockTest smallWord) (s:=1280) (n:=32) (m:=32) k0_8 k8_16
private theorem k16_17 : checkRun (blockTest smallWord) 4 1344=true := by decide +kernel
private theorem k17_18 : checkRun (blockTest smallWord) 4 1348=true := by decide +kernel
private theorem k16_18 : checkRun (blockTest smallWord) 8 1344=true := checkRun_join (p:=blockTest smallWord) (s:=1344) (n:=4) (m:=4) k16_17 k17_18
private theorem k18_19 : checkRun (blockTest smallWord) 4 1352=true := by decide +kernel
private theorem k19_20 : checkRun (blockTest smallWord) 4 1356=true := by decide +kernel
private theorem k18_20 : checkRun (blockTest smallWord) 8 1352=true := checkRun_join (p:=blockTest smallWord) (s:=1352) (n:=4) (m:=4) k18_19 k19_20
private theorem k16_20 : checkRun (blockTest smallWord) 16 1344=true := checkRun_join (p:=blockTest smallWord) (s:=1344) (n:=8) (m:=8) k16_18 k18_20
private theorem k20_21 : checkRun (blockTest smallWord) 4 1360=true := by decide +kernel
private theorem k21_22 : checkRun (blockTest smallWord) 4 1364=true := by decide +kernel
private theorem k20_22 : checkRun (blockTest smallWord) 8 1360=true := checkRun_join (p:=blockTest smallWord) (s:=1360) (n:=4) (m:=4) k20_21 k21_22
private theorem k22_23 : checkRun (blockTest smallWord) 4 1368=true := by decide +kernel
private theorem k23_24 : checkRun (blockTest smallWord) 4 1372=true := by decide +kernel
private theorem k22_24 : checkRun (blockTest smallWord) 8 1368=true := checkRun_join (p:=blockTest smallWord) (s:=1368) (n:=4) (m:=4) k22_23 k23_24
private theorem k20_24 : checkRun (blockTest smallWord) 16 1360=true := checkRun_join (p:=blockTest smallWord) (s:=1360) (n:=8) (m:=8) k20_22 k22_24
private theorem k16_24 : checkRun (blockTest smallWord) 32 1344=true := checkRun_join (p:=blockTest smallWord) (s:=1344) (n:=16) (m:=16) k16_20 k20_24
private theorem k24_25 : checkRun (blockTest smallWord) 4 1376=true := by decide +kernel
private theorem k25_26 : checkRun (blockTest smallWord) 4 1380=true := by decide +kernel
private theorem k24_26 : checkRun (blockTest smallWord) 8 1376=true := checkRun_join (p:=blockTest smallWord) (s:=1376) (n:=4) (m:=4) k24_25 k25_26
private theorem k26_27 : checkRun (blockTest smallWord) 4 1384=true := by decide +kernel
private theorem k27_28 : checkRun (blockTest smallWord) 4 1388=true := by decide +kernel
private theorem k26_28 : checkRun (blockTest smallWord) 8 1384=true := checkRun_join (p:=blockTest smallWord) (s:=1384) (n:=4) (m:=4) k26_27 k27_28
private theorem k24_28 : checkRun (blockTest smallWord) 16 1376=true := checkRun_join (p:=blockTest smallWord) (s:=1376) (n:=8) (m:=8) k24_26 k26_28
private theorem k28_29 : checkRun (blockTest smallWord) 4 1392=true := by decide +kernel
private theorem k29_30 : checkRun (blockTest smallWord) 4 1396=true := by decide +kernel
private theorem k28_30 : checkRun (blockTest smallWord) 8 1392=true := checkRun_join (p:=blockTest smallWord) (s:=1392) (n:=4) (m:=4) k28_29 k29_30
private theorem k30_31 : checkRun (blockTest smallWord) 4 1400=true := by decide +kernel
private theorem k31_32 : checkRun (blockTest smallWord) 4 1404=true := by decide +kernel
private theorem k30_32 : checkRun (blockTest smallWord) 8 1400=true := checkRun_join (p:=blockTest smallWord) (s:=1400) (n:=4) (m:=4) k30_31 k31_32
private theorem k28_32 : checkRun (blockTest smallWord) 16 1392=true := checkRun_join (p:=blockTest smallWord) (s:=1392) (n:=8) (m:=8) k28_30 k30_32
private theorem k24_32 : checkRun (blockTest smallWord) 32 1376=true := checkRun_join (p:=blockTest smallWord) (s:=1376) (n:=16) (m:=16) k24_28 k28_32
private theorem k16_32 : checkRun (blockTest smallWord) 64 1344=true := checkRun_join (p:=blockTest smallWord) (s:=1344) (n:=32) (m:=32) k16_24 k24_32
private theorem k0_32 : checkRun (blockTest smallWord) 128 1280=true := checkRun_join (p:=blockTest smallWord) (s:=1280) (n:=64) (m:=64) k0_16 k16_32
private theorem k32_33 : checkRun (blockTest smallWord) 4 1408=true := by decide +kernel
private theorem k33_34 : checkRun (blockTest smallWord) 4 1412=true := by decide +kernel
private theorem k32_34 : checkRun (blockTest smallWord) 8 1408=true := checkRun_join (p:=blockTest smallWord) (s:=1408) (n:=4) (m:=4) k32_33 k33_34
private theorem k34_35 : checkRun (blockTest smallWord) 4 1416=true := by decide +kernel
private theorem k35_36 : checkRun (blockTest smallWord) 4 1420=true := by decide +kernel
private theorem k34_36 : checkRun (blockTest smallWord) 8 1416=true := checkRun_join (p:=blockTest smallWord) (s:=1416) (n:=4) (m:=4) k34_35 k35_36
private theorem k32_36 : checkRun (blockTest smallWord) 16 1408=true := checkRun_join (p:=blockTest smallWord) (s:=1408) (n:=8) (m:=8) k32_34 k34_36
private theorem k36_37 : checkRun (blockTest smallWord) 4 1424=true := by decide +kernel
private theorem k37_38 : checkRun (blockTest smallWord) 4 1428=true := by decide +kernel
private theorem k36_38 : checkRun (blockTest smallWord) 8 1424=true := checkRun_join (p:=blockTest smallWord) (s:=1424) (n:=4) (m:=4) k36_37 k37_38
private theorem k38_39 : checkRun (blockTest smallWord) 4 1432=true := by decide +kernel
private theorem k39_40 : checkRun (blockTest smallWord) 4 1436=true := by decide +kernel
private theorem k38_40 : checkRun (blockTest smallWord) 8 1432=true := checkRun_join (p:=blockTest smallWord) (s:=1432) (n:=4) (m:=4) k38_39 k39_40
private theorem k36_40 : checkRun (blockTest smallWord) 16 1424=true := checkRun_join (p:=blockTest smallWord) (s:=1424) (n:=8) (m:=8) k36_38 k38_40
private theorem k32_40 : checkRun (blockTest smallWord) 32 1408=true := checkRun_join (p:=blockTest smallWord) (s:=1408) (n:=16) (m:=16) k32_36 k36_40
private theorem k40_41 : checkRun (blockTest smallWord) 4 1440=true := by decide +kernel
private theorem k41_42 : checkRun (blockTest smallWord) 4 1444=true := by decide +kernel
private theorem k40_42 : checkRun (blockTest smallWord) 8 1440=true := checkRun_join (p:=blockTest smallWord) (s:=1440) (n:=4) (m:=4) k40_41 k41_42
private theorem k42_43 : checkRun (blockTest smallWord) 4 1448=true := by decide +kernel
private theorem k43_44 : checkRun (blockTest smallWord) 4 1452=true := by decide +kernel
private theorem k42_44 : checkRun (blockTest smallWord) 8 1448=true := checkRun_join (p:=blockTest smallWord) (s:=1448) (n:=4) (m:=4) k42_43 k43_44
private theorem k40_44 : checkRun (blockTest smallWord) 16 1440=true := checkRun_join (p:=blockTest smallWord) (s:=1440) (n:=8) (m:=8) k40_42 k42_44
private theorem k44_45 : checkRun (blockTest smallWord) 4 1456=true := by decide +kernel
private theorem k45_46 : checkRun (blockTest smallWord) 4 1460=true := by decide +kernel
private theorem k44_46 : checkRun (blockTest smallWord) 8 1456=true := checkRun_join (p:=blockTest smallWord) (s:=1456) (n:=4) (m:=4) k44_45 k45_46
private theorem k46_47 : checkRun (blockTest smallWord) 4 1464=true := by decide +kernel
private theorem k47_48 : checkRun (blockTest smallWord) 4 1468=true := by decide +kernel
private theorem k46_48 : checkRun (blockTest smallWord) 8 1464=true := checkRun_join (p:=blockTest smallWord) (s:=1464) (n:=4) (m:=4) k46_47 k47_48
private theorem k44_48 : checkRun (blockTest smallWord) 16 1456=true := checkRun_join (p:=blockTest smallWord) (s:=1456) (n:=8) (m:=8) k44_46 k46_48
private theorem k40_48 : checkRun (blockTest smallWord) 32 1440=true := checkRun_join (p:=blockTest smallWord) (s:=1440) (n:=16) (m:=16) k40_44 k44_48
private theorem k32_48 : checkRun (blockTest smallWord) 64 1408=true := checkRun_join (p:=blockTest smallWord) (s:=1408) (n:=32) (m:=32) k32_40 k40_48
private theorem k48_49 : checkRun (blockTest smallWord) 4 1472=true := by decide +kernel
private theorem k49_50 : checkRun (blockTest smallWord) 4 1476=true := by decide +kernel
private theorem k48_50 : checkRun (blockTest smallWord) 8 1472=true := checkRun_join (p:=blockTest smallWord) (s:=1472) (n:=4) (m:=4) k48_49 k49_50
private theorem k50_51 : checkRun (blockTest smallWord) 4 1480=true := by decide +kernel
private theorem k51_52 : checkRun (blockTest smallWord) 4 1484=true := by decide +kernel
private theorem k50_52 : checkRun (blockTest smallWord) 8 1480=true := checkRun_join (p:=blockTest smallWord) (s:=1480) (n:=4) (m:=4) k50_51 k51_52
private theorem k48_52 : checkRun (blockTest smallWord) 16 1472=true := checkRun_join (p:=blockTest smallWord) (s:=1472) (n:=8) (m:=8) k48_50 k50_52
private theorem k52_53 : checkRun (blockTest smallWord) 4 1488=true := by decide +kernel
private theorem k53_54 : checkRun (blockTest smallWord) 4 1492=true := by decide +kernel
private theorem k52_54 : checkRun (blockTest smallWord) 8 1488=true := checkRun_join (p:=blockTest smallWord) (s:=1488) (n:=4) (m:=4) k52_53 k53_54
private theorem k54_55 : checkRun (blockTest smallWord) 4 1496=true := by decide +kernel
private theorem k55_56 : checkRun (blockTest smallWord) 4 1500=true := by decide +kernel
private theorem k54_56 : checkRun (blockTest smallWord) 8 1496=true := checkRun_join (p:=blockTest smallWord) (s:=1496) (n:=4) (m:=4) k54_55 k55_56
private theorem k52_56 : checkRun (blockTest smallWord) 16 1488=true := checkRun_join (p:=blockTest smallWord) (s:=1488) (n:=8) (m:=8) k52_54 k54_56
private theorem k48_56 : checkRun (blockTest smallWord) 32 1472=true := checkRun_join (p:=blockTest smallWord) (s:=1472) (n:=16) (m:=16) k48_52 k52_56
private theorem k56_57 : checkRun (blockTest smallWord) 4 1504=true := by decide +kernel
private theorem k57_58 : checkRun (blockTest smallWord) 4 1508=true := by decide +kernel
private theorem k56_58 : checkRun (blockTest smallWord) 8 1504=true := checkRun_join (p:=blockTest smallWord) (s:=1504) (n:=4) (m:=4) k56_57 k57_58
private theorem k58_59 : checkRun (blockTest smallWord) 4 1512=true := by decide +kernel
private theorem k59_60 : checkRun (blockTest smallWord) 4 1516=true := by decide +kernel
private theorem k58_60 : checkRun (blockTest smallWord) 8 1512=true := checkRun_join (p:=blockTest smallWord) (s:=1512) (n:=4) (m:=4) k58_59 k59_60
private theorem k56_60 : checkRun (blockTest smallWord) 16 1504=true := checkRun_join (p:=blockTest smallWord) (s:=1504) (n:=8) (m:=8) k56_58 k58_60
private theorem k60_61 : checkRun (blockTest smallWord) 4 1520=true := by decide +kernel
private theorem k61_62 : checkRun (blockTest smallWord) 4 1524=true := by decide +kernel
private theorem k60_62 : checkRun (blockTest smallWord) 8 1520=true := checkRun_join (p:=blockTest smallWord) (s:=1520) (n:=4) (m:=4) k60_61 k61_62
private theorem k62_63 : checkRun (blockTest smallWord) 4 1528=true := by decide +kernel
private theorem k63_64 : checkRun (blockTest smallWord) 4 1532=true := by decide +kernel
private theorem k62_64 : checkRun (blockTest smallWord) 8 1528=true := checkRun_join (p:=blockTest smallWord) (s:=1528) (n:=4) (m:=4) k62_63 k63_64
private theorem k60_64 : checkRun (blockTest smallWord) 16 1520=true := checkRun_join (p:=blockTest smallWord) (s:=1520) (n:=8) (m:=8) k60_62 k62_64
private theorem k56_64 : checkRun (blockTest smallWord) 32 1504=true := checkRun_join (p:=blockTest smallWord) (s:=1504) (n:=16) (m:=16) k56_60 k60_64
private theorem k48_64 : checkRun (blockTest smallWord) 64 1472=true := checkRun_join (p:=blockTest smallWord) (s:=1472) (n:=32) (m:=32) k48_56 k56_64
private theorem k32_64 : checkRun (blockTest smallWord) 128 1408=true := checkRun_join (p:=blockTest smallWord) (s:=1408) (n:=64) (m:=64) k32_48 k48_64
private theorem k0_64 : checkRun (blockTest smallWord) 256 1280=true := checkRun_join (p:=blockTest smallWord) (s:=1280) (n:=128) (m:=128) k0_32 k32_64
alias bound := k0_64
end ButheAnchor.Seven.PrefixPart05
