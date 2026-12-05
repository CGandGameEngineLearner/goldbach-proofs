import PrefixData
namespace ButheAnchor.Seven.PrefixPart00
private theorem k0_1 : checkRun (blockTest smallWord) 4 0=true := by decide +kernel
private theorem k1_2 : checkRun (blockTest smallWord) 4 4=true := by decide +kernel
private theorem k0_2 : checkRun (blockTest smallWord) 8 0=true := checkRun_join (p:=blockTest smallWord) (s:=0) (n:=4) (m:=4) k0_1 k1_2
private theorem k2_3 : checkRun (blockTest smallWord) 4 8=true := by decide +kernel
private theorem k3_4 : checkRun (blockTest smallWord) 4 12=true := by decide +kernel
private theorem k2_4 : checkRun (blockTest smallWord) 8 8=true := checkRun_join (p:=blockTest smallWord) (s:=8) (n:=4) (m:=4) k2_3 k3_4
private theorem k0_4 : checkRun (blockTest smallWord) 16 0=true := checkRun_join (p:=blockTest smallWord) (s:=0) (n:=8) (m:=8) k0_2 k2_4
private theorem k4_5 : checkRun (blockTest smallWord) 4 16=true := by decide +kernel
private theorem k5_6 : checkRun (blockTest smallWord) 4 20=true := by decide +kernel
private theorem k4_6 : checkRun (blockTest smallWord) 8 16=true := checkRun_join (p:=blockTest smallWord) (s:=16) (n:=4) (m:=4) k4_5 k5_6
private theorem k6_7 : checkRun (blockTest smallWord) 4 24=true := by decide +kernel
private theorem k7_8 : checkRun (blockTest smallWord) 4 28=true := by decide +kernel
private theorem k6_8 : checkRun (blockTest smallWord) 8 24=true := checkRun_join (p:=blockTest smallWord) (s:=24) (n:=4) (m:=4) k6_7 k7_8
private theorem k4_8 : checkRun (blockTest smallWord) 16 16=true := checkRun_join (p:=blockTest smallWord) (s:=16) (n:=8) (m:=8) k4_6 k6_8
private theorem k0_8 : checkRun (blockTest smallWord) 32 0=true := checkRun_join (p:=blockTest smallWord) (s:=0) (n:=16) (m:=16) k0_4 k4_8
private theorem k8_9 : checkRun (blockTest smallWord) 4 32=true := by decide +kernel
private theorem k9_10 : checkRun (blockTest smallWord) 4 36=true := by decide +kernel
private theorem k8_10 : checkRun (blockTest smallWord) 8 32=true := checkRun_join (p:=blockTest smallWord) (s:=32) (n:=4) (m:=4) k8_9 k9_10
private theorem k10_11 : checkRun (blockTest smallWord) 4 40=true := by decide +kernel
private theorem k11_12 : checkRun (blockTest smallWord) 4 44=true := by decide +kernel
private theorem k10_12 : checkRun (blockTest smallWord) 8 40=true := checkRun_join (p:=blockTest smallWord) (s:=40) (n:=4) (m:=4) k10_11 k11_12
private theorem k8_12 : checkRun (blockTest smallWord) 16 32=true := checkRun_join (p:=blockTest smallWord) (s:=32) (n:=8) (m:=8) k8_10 k10_12
private theorem k12_13 : checkRun (blockTest smallWord) 4 48=true := by decide +kernel
private theorem k13_14 : checkRun (blockTest smallWord) 4 52=true := by decide +kernel
private theorem k12_14 : checkRun (blockTest smallWord) 8 48=true := checkRun_join (p:=blockTest smallWord) (s:=48) (n:=4) (m:=4) k12_13 k13_14
private theorem k14_15 : checkRun (blockTest smallWord) 4 56=true := by decide +kernel
private theorem k15_16 : checkRun (blockTest smallWord) 4 60=true := by decide +kernel
private theorem k14_16 : checkRun (blockTest smallWord) 8 56=true := checkRun_join (p:=blockTest smallWord) (s:=56) (n:=4) (m:=4) k14_15 k15_16
private theorem k12_16 : checkRun (blockTest smallWord) 16 48=true := checkRun_join (p:=blockTest smallWord) (s:=48) (n:=8) (m:=8) k12_14 k14_16
private theorem k8_16 : checkRun (blockTest smallWord) 32 32=true := checkRun_join (p:=blockTest smallWord) (s:=32) (n:=16) (m:=16) k8_12 k12_16
private theorem k0_16 : checkRun (blockTest smallWord) 64 0=true := checkRun_join (p:=blockTest smallWord) (s:=0) (n:=32) (m:=32) k0_8 k8_16
private theorem k16_17 : checkRun (blockTest smallWord) 4 64=true := by decide +kernel
private theorem k17_18 : checkRun (blockTest smallWord) 4 68=true := by decide +kernel
private theorem k16_18 : checkRun (blockTest smallWord) 8 64=true := checkRun_join (p:=blockTest smallWord) (s:=64) (n:=4) (m:=4) k16_17 k17_18
private theorem k18_19 : checkRun (blockTest smallWord) 4 72=true := by decide +kernel
private theorem k19_20 : checkRun (blockTest smallWord) 4 76=true := by decide +kernel
private theorem k18_20 : checkRun (blockTest smallWord) 8 72=true := checkRun_join (p:=blockTest smallWord) (s:=72) (n:=4) (m:=4) k18_19 k19_20
private theorem k16_20 : checkRun (blockTest smallWord) 16 64=true := checkRun_join (p:=blockTest smallWord) (s:=64) (n:=8) (m:=8) k16_18 k18_20
private theorem k20_21 : checkRun (blockTest smallWord) 4 80=true := by decide +kernel
private theorem k21_22 : checkRun (blockTest smallWord) 4 84=true := by decide +kernel
private theorem k20_22 : checkRun (blockTest smallWord) 8 80=true := checkRun_join (p:=blockTest smallWord) (s:=80) (n:=4) (m:=4) k20_21 k21_22
private theorem k22_23 : checkRun (blockTest smallWord) 4 88=true := by decide +kernel
private theorem k23_24 : checkRun (blockTest smallWord) 4 92=true := by decide +kernel
private theorem k22_24 : checkRun (blockTest smallWord) 8 88=true := checkRun_join (p:=blockTest smallWord) (s:=88) (n:=4) (m:=4) k22_23 k23_24
private theorem k20_24 : checkRun (blockTest smallWord) 16 80=true := checkRun_join (p:=blockTest smallWord) (s:=80) (n:=8) (m:=8) k20_22 k22_24
private theorem k16_24 : checkRun (blockTest smallWord) 32 64=true := checkRun_join (p:=blockTest smallWord) (s:=64) (n:=16) (m:=16) k16_20 k20_24
private theorem k24_25 : checkRun (blockTest smallWord) 4 96=true := by decide +kernel
private theorem k25_26 : checkRun (blockTest smallWord) 4 100=true := by decide +kernel
private theorem k24_26 : checkRun (blockTest smallWord) 8 96=true := checkRun_join (p:=blockTest smallWord) (s:=96) (n:=4) (m:=4) k24_25 k25_26
private theorem k26_27 : checkRun (blockTest smallWord) 4 104=true := by decide +kernel
private theorem k27_28 : checkRun (blockTest smallWord) 4 108=true := by decide +kernel
private theorem k26_28 : checkRun (blockTest smallWord) 8 104=true := checkRun_join (p:=blockTest smallWord) (s:=104) (n:=4) (m:=4) k26_27 k27_28
private theorem k24_28 : checkRun (blockTest smallWord) 16 96=true := checkRun_join (p:=blockTest smallWord) (s:=96) (n:=8) (m:=8) k24_26 k26_28
private theorem k28_29 : checkRun (blockTest smallWord) 4 112=true := by decide +kernel
private theorem k29_30 : checkRun (blockTest smallWord) 4 116=true := by decide +kernel
private theorem k28_30 : checkRun (blockTest smallWord) 8 112=true := checkRun_join (p:=blockTest smallWord) (s:=112) (n:=4) (m:=4) k28_29 k29_30
private theorem k30_31 : checkRun (blockTest smallWord) 4 120=true := by decide +kernel
private theorem k31_32 : checkRun (blockTest smallWord) 4 124=true := by decide +kernel
private theorem k30_32 : checkRun (blockTest smallWord) 8 120=true := checkRun_join (p:=blockTest smallWord) (s:=120) (n:=4) (m:=4) k30_31 k31_32
private theorem k28_32 : checkRun (blockTest smallWord) 16 112=true := checkRun_join (p:=blockTest smallWord) (s:=112) (n:=8) (m:=8) k28_30 k30_32
private theorem k24_32 : checkRun (blockTest smallWord) 32 96=true := checkRun_join (p:=blockTest smallWord) (s:=96) (n:=16) (m:=16) k24_28 k28_32
private theorem k16_32 : checkRun (blockTest smallWord) 64 64=true := checkRun_join (p:=blockTest smallWord) (s:=64) (n:=32) (m:=32) k16_24 k24_32
private theorem k0_32 : checkRun (blockTest smallWord) 128 0=true := checkRun_join (p:=blockTest smallWord) (s:=0) (n:=64) (m:=64) k0_16 k16_32
private theorem k32_33 : checkRun (blockTest smallWord) 4 128=true := by decide +kernel
private theorem k33_34 : checkRun (blockTest smallWord) 4 132=true := by decide +kernel
private theorem k32_34 : checkRun (blockTest smallWord) 8 128=true := checkRun_join (p:=blockTest smallWord) (s:=128) (n:=4) (m:=4) k32_33 k33_34
private theorem k34_35 : checkRun (blockTest smallWord) 4 136=true := by decide +kernel
private theorem k35_36 : checkRun (blockTest smallWord) 4 140=true := by decide +kernel
private theorem k34_36 : checkRun (blockTest smallWord) 8 136=true := checkRun_join (p:=blockTest smallWord) (s:=136) (n:=4) (m:=4) k34_35 k35_36
private theorem k32_36 : checkRun (blockTest smallWord) 16 128=true := checkRun_join (p:=blockTest smallWord) (s:=128) (n:=8) (m:=8) k32_34 k34_36
private theorem k36_37 : checkRun (blockTest smallWord) 4 144=true := by decide +kernel
private theorem k37_38 : checkRun (blockTest smallWord) 4 148=true := by decide +kernel
private theorem k36_38 : checkRun (blockTest smallWord) 8 144=true := checkRun_join (p:=blockTest smallWord) (s:=144) (n:=4) (m:=4) k36_37 k37_38
private theorem k38_39 : checkRun (blockTest smallWord) 4 152=true := by decide +kernel
private theorem k39_40 : checkRun (blockTest smallWord) 4 156=true := by decide +kernel
private theorem k38_40 : checkRun (blockTest smallWord) 8 152=true := checkRun_join (p:=blockTest smallWord) (s:=152) (n:=4) (m:=4) k38_39 k39_40
private theorem k36_40 : checkRun (blockTest smallWord) 16 144=true := checkRun_join (p:=blockTest smallWord) (s:=144) (n:=8) (m:=8) k36_38 k38_40
private theorem k32_40 : checkRun (blockTest smallWord) 32 128=true := checkRun_join (p:=blockTest smallWord) (s:=128) (n:=16) (m:=16) k32_36 k36_40
private theorem k40_41 : checkRun (blockTest smallWord) 4 160=true := by decide +kernel
private theorem k41_42 : checkRun (blockTest smallWord) 4 164=true := by decide +kernel
private theorem k40_42 : checkRun (blockTest smallWord) 8 160=true := checkRun_join (p:=blockTest smallWord) (s:=160) (n:=4) (m:=4) k40_41 k41_42
private theorem k42_43 : checkRun (blockTest smallWord) 4 168=true := by decide +kernel
private theorem k43_44 : checkRun (blockTest smallWord) 4 172=true := by decide +kernel
private theorem k42_44 : checkRun (blockTest smallWord) 8 168=true := checkRun_join (p:=blockTest smallWord) (s:=168) (n:=4) (m:=4) k42_43 k43_44
private theorem k40_44 : checkRun (blockTest smallWord) 16 160=true := checkRun_join (p:=blockTest smallWord) (s:=160) (n:=8) (m:=8) k40_42 k42_44
private theorem k44_45 : checkRun (blockTest smallWord) 4 176=true := by decide +kernel
private theorem k45_46 : checkRun (blockTest smallWord) 4 180=true := by decide +kernel
private theorem k44_46 : checkRun (blockTest smallWord) 8 176=true := checkRun_join (p:=blockTest smallWord) (s:=176) (n:=4) (m:=4) k44_45 k45_46
private theorem k46_47 : checkRun (blockTest smallWord) 4 184=true := by decide +kernel
private theorem k47_48 : checkRun (blockTest smallWord) 4 188=true := by decide +kernel
private theorem k46_48 : checkRun (blockTest smallWord) 8 184=true := checkRun_join (p:=blockTest smallWord) (s:=184) (n:=4) (m:=4) k46_47 k47_48
private theorem k44_48 : checkRun (blockTest smallWord) 16 176=true := checkRun_join (p:=blockTest smallWord) (s:=176) (n:=8) (m:=8) k44_46 k46_48
private theorem k40_48 : checkRun (blockTest smallWord) 32 160=true := checkRun_join (p:=blockTest smallWord) (s:=160) (n:=16) (m:=16) k40_44 k44_48
private theorem k32_48 : checkRun (blockTest smallWord) 64 128=true := checkRun_join (p:=blockTest smallWord) (s:=128) (n:=32) (m:=32) k32_40 k40_48
private theorem k48_49 : checkRun (blockTest smallWord) 4 192=true := by decide +kernel
private theorem k49_50 : checkRun (blockTest smallWord) 4 196=true := by decide +kernel
private theorem k48_50 : checkRun (blockTest smallWord) 8 192=true := checkRun_join (p:=blockTest smallWord) (s:=192) (n:=4) (m:=4) k48_49 k49_50
private theorem k50_51 : checkRun (blockTest smallWord) 4 200=true := by decide +kernel
private theorem k51_52 : checkRun (blockTest smallWord) 4 204=true := by decide +kernel
private theorem k50_52 : checkRun (blockTest smallWord) 8 200=true := checkRun_join (p:=blockTest smallWord) (s:=200) (n:=4) (m:=4) k50_51 k51_52
private theorem k48_52 : checkRun (blockTest smallWord) 16 192=true := checkRun_join (p:=blockTest smallWord) (s:=192) (n:=8) (m:=8) k48_50 k50_52
private theorem k52_53 : checkRun (blockTest smallWord) 4 208=true := by decide +kernel
private theorem k53_54 : checkRun (blockTest smallWord) 4 212=true := by decide +kernel
private theorem k52_54 : checkRun (blockTest smallWord) 8 208=true := checkRun_join (p:=blockTest smallWord) (s:=208) (n:=4) (m:=4) k52_53 k53_54
private theorem k54_55 : checkRun (blockTest smallWord) 4 216=true := by decide +kernel
private theorem k55_56 : checkRun (blockTest smallWord) 4 220=true := by decide +kernel
private theorem k54_56 : checkRun (blockTest smallWord) 8 216=true := checkRun_join (p:=blockTest smallWord) (s:=216) (n:=4) (m:=4) k54_55 k55_56
private theorem k52_56 : checkRun (blockTest smallWord) 16 208=true := checkRun_join (p:=blockTest smallWord) (s:=208) (n:=8) (m:=8) k52_54 k54_56
private theorem k48_56 : checkRun (blockTest smallWord) 32 192=true := checkRun_join (p:=blockTest smallWord) (s:=192) (n:=16) (m:=16) k48_52 k52_56
private theorem k56_57 : checkRun (blockTest smallWord) 4 224=true := by decide +kernel
private theorem k57_58 : checkRun (blockTest smallWord) 4 228=true := by decide +kernel
private theorem k56_58 : checkRun (blockTest smallWord) 8 224=true := checkRun_join (p:=blockTest smallWord) (s:=224) (n:=4) (m:=4) k56_57 k57_58
private theorem k58_59 : checkRun (blockTest smallWord) 4 232=true := by decide +kernel
private theorem k59_60 : checkRun (blockTest smallWord) 4 236=true := by decide +kernel
private theorem k58_60 : checkRun (blockTest smallWord) 8 232=true := checkRun_join (p:=blockTest smallWord) (s:=232) (n:=4) (m:=4) k58_59 k59_60
private theorem k56_60 : checkRun (blockTest smallWord) 16 224=true := checkRun_join (p:=blockTest smallWord) (s:=224) (n:=8) (m:=8) k56_58 k58_60
private theorem k60_61 : checkRun (blockTest smallWord) 4 240=true := by decide +kernel
private theorem k61_62 : checkRun (blockTest smallWord) 4 244=true := by decide +kernel
private theorem k60_62 : checkRun (blockTest smallWord) 8 240=true := checkRun_join (p:=blockTest smallWord) (s:=240) (n:=4) (m:=4) k60_61 k61_62
private theorem k62_63 : checkRun (blockTest smallWord) 4 248=true := by decide +kernel
private theorem k63_64 : checkRun (blockTest smallWord) 4 252=true := by decide +kernel
private theorem k62_64 : checkRun (blockTest smallWord) 8 248=true := checkRun_join (p:=blockTest smallWord) (s:=248) (n:=4) (m:=4) k62_63 k63_64
private theorem k60_64 : checkRun (blockTest smallWord) 16 240=true := checkRun_join (p:=blockTest smallWord) (s:=240) (n:=8) (m:=8) k60_62 k62_64
private theorem k56_64 : checkRun (blockTest smallWord) 32 224=true := checkRun_join (p:=blockTest smallWord) (s:=224) (n:=16) (m:=16) k56_60 k60_64
private theorem k48_64 : checkRun (blockTest smallWord) 64 192=true := checkRun_join (p:=blockTest smallWord) (s:=192) (n:=32) (m:=32) k48_56 k56_64
private theorem k32_64 : checkRun (blockTest smallWord) 128 128=true := checkRun_join (p:=blockTest smallWord) (s:=128) (n:=64) (m:=64) k32_48 k48_64
private theorem k0_64 : checkRun (blockTest smallWord) 256 0=true := checkRun_join (p:=blockTest smallWord) (s:=0) (n:=128) (m:=128) k0_32 k32_64
alias bound := k0_64
end ButheAnchor.Seven.PrefixPart00
