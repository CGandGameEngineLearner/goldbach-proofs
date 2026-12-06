module
public import NumericPages
public section
namespace ButheNumeric.Fast
@[expose] def allAt (p : Nat→Bool) : Nat→Nat→Bool
  | 0,_ => true
  | n+1,a => p a && allAt p n (a+1)
def Within (p : Nat→Bool) (a b : Nat) := ∀ k, a ≤ k → k < b → p k=true
theorem within {p : Nat→Bool} {a n : Nat} (h : allAt p n a=true) : Within p a (a+n) := by
  induction n generalizing a with
  | zero => intro k l u; omega
  | succ n ih =>
    simp only [allAt,Bool.and_eq_true] at h; intro k l u
    by_cases e : k=a
    · exact e ▸ h.1
    · exact ih h.2 k (by omega) (by omega)
theorem wjoin {p : Nat→Bool} {a b c : Nat} (l : Within p a b) (r : Within p b c) : Within p a c := by
  intro i x y; by_cases h : i<b
  · exact l i x h
  · exact r i (by omega) y
private theorem vU0_1 : Within (fun k => wordU k == muWord k) 0 64 := within (a:=0) (n:=64) (by decide +kernel)
private theorem vU1_2 : Within (fun k => wordU k == muWord k) 64 128 := within (a:=64) (n:=64) (by decide +kernel)
private theorem vU2_3 : Within (fun k => wordU k == muWord k) 128 192 := within (a:=128) (n:=64) (by decide +kernel)
private theorem vU1_3 : Within (fun k => wordU k == muWord k) 64 192 := wjoin (b:=128) vU1_2 vU2_3
private theorem vU0_3 : Within (fun k => wordU k == muWord k) 0 192 := wjoin (b:=64) vU0_1 vU1_3
private theorem vU3_4 : Within (fun k => wordU k == muWord k) 192 256 := within (a:=192) (n:=64) (by decide +kernel)
private theorem vU4_5 : Within (fun k => wordU k == muWord k) 256 320 := within (a:=256) (n:=64) (by decide +kernel)
private theorem vU3_5 : Within (fun k => wordU k == muWord k) 192 320 := wjoin (b:=256) vU3_4 vU4_5
private theorem vU5_6 : Within (fun k => wordU k == muWord k) 320 384 := within (a:=320) (n:=64) (by decide +kernel)
private theorem vU6_7 : Within (fun k => wordU k == muWord k) 384 448 := within (a:=384) (n:=64) (by decide +kernel)
private theorem vU5_7 : Within (fun k => wordU k == muWord k) 320 448 := wjoin (b:=384) vU5_6 vU6_7
private theorem vU3_7 : Within (fun k => wordU k == muWord k) 192 448 := wjoin (b:=320) vU3_5 vU5_7
private theorem vU0_7 : Within (fun k => wordU k == muWord k) 0 448 := wjoin (b:=192) vU0_3 vU3_7
private theorem vU7_8 : Within (fun k => wordU k == muWord k) 448 512 := within (a:=448) (n:=64) (by decide +kernel)
private theorem vU8_9 : Within (fun k => wordU k == muWord k) 512 576 := within (a:=512) (n:=64) (by decide +kernel)
private theorem vU7_9 : Within (fun k => wordU k == muWord k) 448 576 := wjoin (b:=512) vU7_8 vU8_9
private theorem vU9_10 : Within (fun k => wordU k == muWord k) 576 640 := within (a:=576) (n:=64) (by decide +kernel)
private theorem vU10_11 : Within (fun k => wordU k == muWord k) 640 704 := within (a:=640) (n:=64) (by decide +kernel)
private theorem vU9_11 : Within (fun k => wordU k == muWord k) 576 704 := wjoin (b:=640) vU9_10 vU10_11
private theorem vU7_11 : Within (fun k => wordU k == muWord k) 448 704 := wjoin (b:=576) vU7_9 vU9_11
private theorem vU11_12 : Within (fun k => wordU k == muWord k) 704 768 := within (a:=704) (n:=64) (by decide +kernel)
private theorem vU12_13 : Within (fun k => wordU k == muWord k) 768 832 := within (a:=768) (n:=64) (by decide +kernel)
private theorem vU11_13 : Within (fun k => wordU k == muWord k) 704 832 := wjoin (b:=768) vU11_12 vU12_13
private theorem vU13_14 : Within (fun k => wordU k == muWord k) 832 896 := within (a:=832) (n:=64) (by decide +kernel)
private theorem vU14_15 : Within (fun k => wordU k == muWord k) 896 960 := within (a:=896) (n:=64) (by decide +kernel)
private theorem vU13_15 : Within (fun k => wordU k == muWord k) 832 960 := wjoin (b:=896) vU13_14 vU14_15
private theorem vU11_15 : Within (fun k => wordU k == muWord k) 704 960 := wjoin (b:=832) vU11_13 vU13_15
private theorem vU7_15 : Within (fun k => wordU k == muWord k) 448 960 := wjoin (b:=704) vU7_11 vU11_15
private theorem vU0_15 : Within (fun k => wordU k == muWord k) 0 960 := wjoin (b:=448) vU0_7 vU7_15
private theorem vU15_16 : Within (fun k => wordU k == muWord k) 960 1024 := within (a:=960) (n:=64) (by decide +kernel)
private theorem vU16_17 : Within (fun k => wordU k == muWord k) 1024 1088 := within (a:=1024) (n:=64) (by decide +kernel)
private theorem vU15_17 : Within (fun k => wordU k == muWord k) 960 1088 := wjoin (b:=1024) vU15_16 vU16_17
private theorem vU17_18 : Within (fun k => wordU k == muWord k) 1088 1152 := within (a:=1088) (n:=64) (by decide +kernel)
private theorem vU18_19 : Within (fun k => wordU k == muWord k) 1152 1216 := within (a:=1152) (n:=64) (by decide +kernel)
private theorem vU17_19 : Within (fun k => wordU k == muWord k) 1088 1216 := wjoin (b:=1152) vU17_18 vU18_19
private theorem vU15_19 : Within (fun k => wordU k == muWord k) 960 1216 := wjoin (b:=1088) vU15_17 vU17_19
private theorem vU19_20 : Within (fun k => wordU k == muWord k) 1216 1280 := within (a:=1216) (n:=64) (by decide +kernel)
private theorem vU20_21 : Within (fun k => wordU k == muWord k) 1280 1344 := within (a:=1280) (n:=64) (by decide +kernel)
private theorem vU19_21 : Within (fun k => wordU k == muWord k) 1216 1344 := wjoin (b:=1280) vU19_20 vU20_21
private theorem vU21_22 : Within (fun k => wordU k == muWord k) 1344 1408 := within (a:=1344) (n:=64) (by decide +kernel)
private theorem vU22_23 : Within (fun k => wordU k == muWord k) 1408 1472 := within (a:=1408) (n:=64) (by decide +kernel)
private theorem vU21_23 : Within (fun k => wordU k == muWord k) 1344 1472 := wjoin (b:=1408) vU21_22 vU22_23
private theorem vU19_23 : Within (fun k => wordU k == muWord k) 1216 1472 := wjoin (b:=1344) vU19_21 vU21_23
private theorem vU15_23 : Within (fun k => wordU k == muWord k) 960 1472 := wjoin (b:=1216) vU15_19 vU19_23
private theorem vU23_24 : Within (fun k => wordU k == muWord k) 1472 1536 := within (a:=1472) (n:=64) (by decide +kernel)
private theorem vU24_25 : Within (fun k => wordU k == muWord k) 1536 1600 := within (a:=1536) (n:=64) (by decide +kernel)
private theorem vU23_25 : Within (fun k => wordU k == muWord k) 1472 1600 := wjoin (b:=1536) vU23_24 vU24_25
private theorem vU25_26 : Within (fun k => wordU k == muWord k) 1600 1664 := within (a:=1600) (n:=64) (by decide +kernel)
private theorem vU26_27 : Within (fun k => wordU k == muWord k) 1664 1728 := within (a:=1664) (n:=64) (by decide +kernel)
private theorem vU25_27 : Within (fun k => wordU k == muWord k) 1600 1728 := wjoin (b:=1664) vU25_26 vU26_27
private theorem vU23_27 : Within (fun k => wordU k == muWord k) 1472 1728 := wjoin (b:=1600) vU23_25 vU25_27
private theorem vU27_28 : Within (fun k => wordU k == muWord k) 1728 1792 := within (a:=1728) (n:=64) (by decide +kernel)
private theorem vU28_29 : Within (fun k => wordU k == muWord k) 1792 1856 := within (a:=1792) (n:=64) (by decide +kernel)
private theorem vU27_29 : Within (fun k => wordU k == muWord k) 1728 1856 := wjoin (b:=1792) vU27_28 vU28_29
private theorem vU29_30 : Within (fun k => wordU k == muWord k) 1856 1920 := within (a:=1856) (n:=64) (by decide +kernel)
private theorem vU30_31 : Within (fun k => wordU k == muWord k) 1920 1984 := within (a:=1920) (n:=64) (by decide +kernel)
private theorem vU29_31 : Within (fun k => wordU k == muWord k) 1856 1984 := wjoin (b:=1920) vU29_30 vU30_31
private theorem vU27_31 : Within (fun k => wordU k == muWord k) 1728 1984 := wjoin (b:=1856) vU27_29 vU29_31
private theorem vU23_31 : Within (fun k => wordU k == muWord k) 1472 1984 := wjoin (b:=1728) vU23_27 vU27_31
private theorem vU15_31 : Within (fun k => wordU k == muWord k) 960 1984 := wjoin (b:=1472) vU15_23 vU23_31
private theorem vU0_31 : Within (fun k => wordU k == muWord k) 0 1984 := wjoin (b:=960) vU0_15 vU15_31
private theorem vU31_32 : Within (fun k => wordU k == muWord k) 1984 2048 := within (a:=1984) (n:=64) (by decide +kernel)
private theorem vU32_33 : Within (fun k => wordU k == muWord k) 2048 2112 := within (a:=2048) (n:=64) (by decide +kernel)
private theorem vU33_34 : Within (fun k => wordU k == muWord k) 2112 2176 := within (a:=2112) (n:=64) (by decide +kernel)
private theorem vU32_34 : Within (fun k => wordU k == muWord k) 2048 2176 := wjoin (b:=2112) vU32_33 vU33_34
private theorem vU31_34 : Within (fun k => wordU k == muWord k) 1984 2176 := wjoin (b:=2048) vU31_32 vU32_34
private theorem vU34_35 : Within (fun k => wordU k == muWord k) 2176 2240 := within (a:=2176) (n:=64) (by decide +kernel)
private theorem vU35_36 : Within (fun k => wordU k == muWord k) 2240 2304 := within (a:=2240) (n:=64) (by decide +kernel)
private theorem vU34_36 : Within (fun k => wordU k == muWord k) 2176 2304 := wjoin (b:=2240) vU34_35 vU35_36
private theorem vU36_37 : Within (fun k => wordU k == muWord k) 2304 2368 := within (a:=2304) (n:=64) (by decide +kernel)
private theorem vU37_38 : Within (fun k => wordU k == muWord k) 2368 2432 := within (a:=2368) (n:=64) (by decide +kernel)
private theorem vU36_38 : Within (fun k => wordU k == muWord k) 2304 2432 := wjoin (b:=2368) vU36_37 vU37_38
private theorem vU34_38 : Within (fun k => wordU k == muWord k) 2176 2432 := wjoin (b:=2304) vU34_36 vU36_38
private theorem vU31_38 : Within (fun k => wordU k == muWord k) 1984 2432 := wjoin (b:=2176) vU31_34 vU34_38
private theorem vU38_39 : Within (fun k => wordU k == muWord k) 2432 2496 := within (a:=2432) (n:=64) (by decide +kernel)
private theorem vU39_40 : Within (fun k => wordU k == muWord k) 2496 2560 := within (a:=2496) (n:=64) (by decide +kernel)
private theorem vU38_40 : Within (fun k => wordU k == muWord k) 2432 2560 := wjoin (b:=2496) vU38_39 vU39_40
private theorem vU40_41 : Within (fun k => wordU k == muWord k) 2560 2624 := within (a:=2560) (n:=64) (by decide +kernel)
private theorem vU41_42 : Within (fun k => wordU k == muWord k) 2624 2688 := within (a:=2624) (n:=64) (by decide +kernel)
private theorem vU40_42 : Within (fun k => wordU k == muWord k) 2560 2688 := wjoin (b:=2624) vU40_41 vU41_42
private theorem vU38_42 : Within (fun k => wordU k == muWord k) 2432 2688 := wjoin (b:=2560) vU38_40 vU40_42
private theorem vU42_43 : Within (fun k => wordU k == muWord k) 2688 2752 := within (a:=2688) (n:=64) (by decide +kernel)
private theorem vU43_44 : Within (fun k => wordU k == muWord k) 2752 2816 := within (a:=2752) (n:=64) (by decide +kernel)
private theorem vU42_44 : Within (fun k => wordU k == muWord k) 2688 2816 := wjoin (b:=2752) vU42_43 vU43_44
private theorem vU44_45 : Within (fun k => wordU k == muWord k) 2816 2880 := within (a:=2816) (n:=64) (by decide +kernel)
private theorem vU45_46 : Within (fun k => wordU k == muWord k) 2880 2944 := within (a:=2880) (n:=64) (by decide +kernel)
private theorem vU44_46 : Within (fun k => wordU k == muWord k) 2816 2944 := wjoin (b:=2880) vU44_45 vU45_46
private theorem vU42_46 : Within (fun k => wordU k == muWord k) 2688 2944 := wjoin (b:=2816) vU42_44 vU44_46
private theorem vU38_46 : Within (fun k => wordU k == muWord k) 2432 2944 := wjoin (b:=2688) vU38_42 vU42_46
private theorem vU31_46 : Within (fun k => wordU k == muWord k) 1984 2944 := wjoin (b:=2432) vU31_38 vU38_46
private theorem vU46_47 : Within (fun k => wordU k == muWord k) 2944 3008 := within (a:=2944) (n:=64) (by decide +kernel)
private theorem vU47_48 : Within (fun k => wordU k == muWord k) 3008 3072 := within (a:=3008) (n:=64) (by decide +kernel)
private theorem vU46_48 : Within (fun k => wordU k == muWord k) 2944 3072 := wjoin (b:=3008) vU46_47 vU47_48
private theorem vU48_49 : Within (fun k => wordU k == muWord k) 3072 3136 := within (a:=3072) (n:=64) (by decide +kernel)
private theorem vU49_50 : Within (fun k => wordU k == muWord k) 3136 3200 := within (a:=3136) (n:=64) (by decide +kernel)
private theorem vU48_50 : Within (fun k => wordU k == muWord k) 3072 3200 := wjoin (b:=3136) vU48_49 vU49_50
private theorem vU46_50 : Within (fun k => wordU k == muWord k) 2944 3200 := wjoin (b:=3072) vU46_48 vU48_50
private theorem vU50_51 : Within (fun k => wordU k == muWord k) 3200 3264 := within (a:=3200) (n:=64) (by decide +kernel)
private theorem vU51_52 : Within (fun k => wordU k == muWord k) 3264 3328 := within (a:=3264) (n:=64) (by decide +kernel)
private theorem vU50_52 : Within (fun k => wordU k == muWord k) 3200 3328 := wjoin (b:=3264) vU50_51 vU51_52
private theorem vU52_53 : Within (fun k => wordU k == muWord k) 3328 3392 := within (a:=3328) (n:=64) (by decide +kernel)
private theorem vU53_54 : Within (fun k => wordU k == muWord k) 3392 3456 := within (a:=3392) (n:=64) (by decide +kernel)
private theorem vU52_54 : Within (fun k => wordU k == muWord k) 3328 3456 := wjoin (b:=3392) vU52_53 vU53_54
private theorem vU50_54 : Within (fun k => wordU k == muWord k) 3200 3456 := wjoin (b:=3328) vU50_52 vU52_54
private theorem vU46_54 : Within (fun k => wordU k == muWord k) 2944 3456 := wjoin (b:=3200) vU46_50 vU50_54
private theorem vU54_55 : Within (fun k => wordU k == muWord k) 3456 3520 := within (a:=3456) (n:=64) (by decide +kernel)
private theorem vU55_56 : Within (fun k => wordU k == muWord k) 3520 3584 := within (a:=3520) (n:=64) (by decide +kernel)
private theorem vU54_56 : Within (fun k => wordU k == muWord k) 3456 3584 := wjoin (b:=3520) vU54_55 vU55_56
private theorem vU56_57 : Within (fun k => wordU k == muWord k) 3584 3648 := within (a:=3584) (n:=64) (by decide +kernel)
private theorem vU57_58 : Within (fun k => wordU k == muWord k) 3648 3712 := within (a:=3648) (n:=64) (by decide +kernel)
private theorem vU56_58 : Within (fun k => wordU k == muWord k) 3584 3712 := wjoin (b:=3648) vU56_57 vU57_58
private theorem vU54_58 : Within (fun k => wordU k == muWord k) 3456 3712 := wjoin (b:=3584) vU54_56 vU56_58
private theorem vU58_59 : Within (fun k => wordU k == muWord k) 3712 3776 := within (a:=3712) (n:=64) (by decide +kernel)
private theorem vU59_60 : Within (fun k => wordU k == muWord k) 3776 3840 := within (a:=3776) (n:=64) (by decide +kernel)
private theorem vU58_60 : Within (fun k => wordU k == muWord k) 3712 3840 := wjoin (b:=3776) vU58_59 vU59_60
private theorem vU60_61 : Within (fun k => wordU k == muWord k) 3840 3904 := within (a:=3840) (n:=64) (by decide +kernel)
private theorem vU61_62 : Within (fun k => wordU k == muWord k) 3904 3907 := within (a:=3904) (n:=3) (by decide +kernel)
private theorem vU60_62 : Within (fun k => wordU k == muWord k) 3840 3907 := wjoin (b:=3904) vU60_61 vU61_62
private theorem vU58_62 : Within (fun k => wordU k == muWord k) 3712 3907 := wjoin (b:=3840) vU58_60 vU60_62
private theorem vU54_62 : Within (fun k => wordU k == muWord k) 3456 3907 := wjoin (b:=3712) vU54_58 vU58_62
private theorem vU46_62 : Within (fun k => wordU k == muWord k) 2944 3907 := wjoin (b:=3456) vU46_54 vU54_62
private theorem vU31_62 : Within (fun k => wordU k == muWord k) 1984 3907 := wjoin (b:=2944) vU31_46 vU46_62
private theorem vU0_62 : Within (fun k => wordU k == muWord k) 0 3907 := wjoin (b:=1984) vU0_31 vU31_62
theorem wordU_eq (k : Nat) : wordU k=muWord k := by
  by_cases lo : k < 3907
  · exact eq_of_beq (vU0_62 k (Nat.zero_le _) lo)
  · simp only [wordU,ite_eq_right lo]
private theorem vS0_1 : Within (fun k => wordS k == smallWord k) 0 64 := within (a:=0) (n:=64) (by decide +kernel)
private theorem vS1_2 : Within (fun k => wordS k == smallWord k) 64 128 := within (a:=64) (n:=64) (by decide +kernel)
private theorem vS2_3 : Within (fun k => wordS k == smallWord k) 128 192 := within (a:=128) (n:=64) (by decide +kernel)
private theorem vS1_3 : Within (fun k => wordS k == smallWord k) 64 192 := wjoin (b:=128) vS1_2 vS2_3
private theorem vS0_3 : Within (fun k => wordS k == smallWord k) 0 192 := wjoin (b:=64) vS0_1 vS1_3
private theorem vS3_4 : Within (fun k => wordS k == smallWord k) 192 256 := within (a:=192) (n:=64) (by decide +kernel)
private theorem vS4_5 : Within (fun k => wordS k == smallWord k) 256 320 := within (a:=256) (n:=64) (by decide +kernel)
private theorem vS3_5 : Within (fun k => wordS k == smallWord k) 192 320 := wjoin (b:=256) vS3_4 vS4_5
private theorem vS5_6 : Within (fun k => wordS k == smallWord k) 320 384 := within (a:=320) (n:=64) (by decide +kernel)
private theorem vS6_7 : Within (fun k => wordS k == smallWord k) 384 448 := within (a:=384) (n:=64) (by decide +kernel)
private theorem vS5_7 : Within (fun k => wordS k == smallWord k) 320 448 := wjoin (b:=384) vS5_6 vS6_7
private theorem vS3_7 : Within (fun k => wordS k == smallWord k) 192 448 := wjoin (b:=320) vS3_5 vS5_7
private theorem vS0_7 : Within (fun k => wordS k == smallWord k) 0 448 := wjoin (b:=192) vS0_3 vS3_7
private theorem vS7_8 : Within (fun k => wordS k == smallWord k) 448 512 := within (a:=448) (n:=64) (by decide +kernel)
private theorem vS8_9 : Within (fun k => wordS k == smallWord k) 512 576 := within (a:=512) (n:=64) (by decide +kernel)
private theorem vS7_9 : Within (fun k => wordS k == smallWord k) 448 576 := wjoin (b:=512) vS7_8 vS8_9
private theorem vS9_10 : Within (fun k => wordS k == smallWord k) 576 640 := within (a:=576) (n:=64) (by decide +kernel)
private theorem vS10_11 : Within (fun k => wordS k == smallWord k) 640 704 := within (a:=640) (n:=64) (by decide +kernel)
private theorem vS9_11 : Within (fun k => wordS k == smallWord k) 576 704 := wjoin (b:=640) vS9_10 vS10_11
private theorem vS7_11 : Within (fun k => wordS k == smallWord k) 448 704 := wjoin (b:=576) vS7_9 vS9_11
private theorem vS11_12 : Within (fun k => wordS k == smallWord k) 704 768 := within (a:=704) (n:=64) (by decide +kernel)
private theorem vS12_13 : Within (fun k => wordS k == smallWord k) 768 832 := within (a:=768) (n:=64) (by decide +kernel)
private theorem vS11_13 : Within (fun k => wordS k == smallWord k) 704 832 := wjoin (b:=768) vS11_12 vS12_13
private theorem vS13_14 : Within (fun k => wordS k == smallWord k) 832 896 := within (a:=832) (n:=64) (by decide +kernel)
private theorem vS14_15 : Within (fun k => wordS k == smallWord k) 896 960 := within (a:=896) (n:=64) (by decide +kernel)
private theorem vS13_15 : Within (fun k => wordS k == smallWord k) 832 960 := wjoin (b:=896) vS13_14 vS14_15
private theorem vS11_15 : Within (fun k => wordS k == smallWord k) 704 960 := wjoin (b:=832) vS11_13 vS13_15
private theorem vS7_15 : Within (fun k => wordS k == smallWord k) 448 960 := wjoin (b:=704) vS7_11 vS11_15
private theorem vS0_15 : Within (fun k => wordS k == smallWord k) 0 960 := wjoin (b:=448) vS0_7 vS7_15
private theorem vS15_16 : Within (fun k => wordS k == smallWord k) 960 1024 := within (a:=960) (n:=64) (by decide +kernel)
private theorem vS16_17 : Within (fun k => wordS k == smallWord k) 1024 1088 := within (a:=1024) (n:=64) (by decide +kernel)
private theorem vS15_17 : Within (fun k => wordS k == smallWord k) 960 1088 := wjoin (b:=1024) vS15_16 vS16_17
private theorem vS17_18 : Within (fun k => wordS k == smallWord k) 1088 1152 := within (a:=1088) (n:=64) (by decide +kernel)
private theorem vS18_19 : Within (fun k => wordS k == smallWord k) 1152 1216 := within (a:=1152) (n:=64) (by decide +kernel)
private theorem vS17_19 : Within (fun k => wordS k == smallWord k) 1088 1216 := wjoin (b:=1152) vS17_18 vS18_19
private theorem vS15_19 : Within (fun k => wordS k == smallWord k) 960 1216 := wjoin (b:=1088) vS15_17 vS17_19
private theorem vS19_20 : Within (fun k => wordS k == smallWord k) 1216 1280 := within (a:=1216) (n:=64) (by decide +kernel)
private theorem vS20_21 : Within (fun k => wordS k == smallWord k) 1280 1344 := within (a:=1280) (n:=64) (by decide +kernel)
private theorem vS19_21 : Within (fun k => wordS k == smallWord k) 1216 1344 := wjoin (b:=1280) vS19_20 vS20_21
private theorem vS21_22 : Within (fun k => wordS k == smallWord k) 1344 1408 := within (a:=1344) (n:=64) (by decide +kernel)
private theorem vS22_23 : Within (fun k => wordS k == smallWord k) 1408 1472 := within (a:=1408) (n:=64) (by decide +kernel)
private theorem vS21_23 : Within (fun k => wordS k == smallWord k) 1344 1472 := wjoin (b:=1408) vS21_22 vS22_23
private theorem vS19_23 : Within (fun k => wordS k == smallWord k) 1216 1472 := wjoin (b:=1344) vS19_21 vS21_23
private theorem vS15_23 : Within (fun k => wordS k == smallWord k) 960 1472 := wjoin (b:=1216) vS15_19 vS19_23
private theorem vS23_24 : Within (fun k => wordS k == smallWord k) 1472 1536 := within (a:=1472) (n:=64) (by decide +kernel)
private theorem vS24_25 : Within (fun k => wordS k == smallWord k) 1536 1600 := within (a:=1536) (n:=64) (by decide +kernel)
private theorem vS23_25 : Within (fun k => wordS k == smallWord k) 1472 1600 := wjoin (b:=1536) vS23_24 vS24_25
private theorem vS25_26 : Within (fun k => wordS k == smallWord k) 1600 1664 := within (a:=1600) (n:=64) (by decide +kernel)
private theorem vS26_27 : Within (fun k => wordS k == smallWord k) 1664 1728 := within (a:=1664) (n:=64) (by decide +kernel)
private theorem vS25_27 : Within (fun k => wordS k == smallWord k) 1600 1728 := wjoin (b:=1664) vS25_26 vS26_27
private theorem vS23_27 : Within (fun k => wordS k == smallWord k) 1472 1728 := wjoin (b:=1600) vS23_25 vS25_27
private theorem vS27_28 : Within (fun k => wordS k == smallWord k) 1728 1792 := within (a:=1728) (n:=64) (by decide +kernel)
private theorem vS28_29 : Within (fun k => wordS k == smallWord k) 1792 1856 := within (a:=1792) (n:=64) (by decide +kernel)
private theorem vS27_29 : Within (fun k => wordS k == smallWord k) 1728 1856 := wjoin (b:=1792) vS27_28 vS28_29
private theorem vS29_30 : Within (fun k => wordS k == smallWord k) 1856 1920 := within (a:=1856) (n:=64) (by decide +kernel)
private theorem vS30_31 : Within (fun k => wordS k == smallWord k) 1920 1984 := within (a:=1920) (n:=64) (by decide +kernel)
private theorem vS29_31 : Within (fun k => wordS k == smallWord k) 1856 1984 := wjoin (b:=1920) vS29_30 vS30_31
private theorem vS27_31 : Within (fun k => wordS k == smallWord k) 1728 1984 := wjoin (b:=1856) vS27_29 vS29_31
private theorem vS23_31 : Within (fun k => wordS k == smallWord k) 1472 1984 := wjoin (b:=1728) vS23_27 vS27_31
private theorem vS15_31 : Within (fun k => wordS k == smallWord k) 960 1984 := wjoin (b:=1472) vS15_23 vS23_31
private theorem vS0_31 : Within (fun k => wordS k == smallWord k) 0 1984 := wjoin (b:=960) vS0_15 vS15_31
private theorem vS31_32 : Within (fun k => wordS k == smallWord k) 1984 2048 := within (a:=1984) (n:=64) (by decide +kernel)
private theorem vS32_33 : Within (fun k => wordS k == smallWord k) 2048 2112 := within (a:=2048) (n:=64) (by decide +kernel)
private theorem vS33_34 : Within (fun k => wordS k == smallWord k) 2112 2176 := within (a:=2112) (n:=64) (by decide +kernel)
private theorem vS32_34 : Within (fun k => wordS k == smallWord k) 2048 2176 := wjoin (b:=2112) vS32_33 vS33_34
private theorem vS31_34 : Within (fun k => wordS k == smallWord k) 1984 2176 := wjoin (b:=2048) vS31_32 vS32_34
private theorem vS34_35 : Within (fun k => wordS k == smallWord k) 2176 2240 := within (a:=2176) (n:=64) (by decide +kernel)
private theorem vS35_36 : Within (fun k => wordS k == smallWord k) 2240 2304 := within (a:=2240) (n:=64) (by decide +kernel)
private theorem vS34_36 : Within (fun k => wordS k == smallWord k) 2176 2304 := wjoin (b:=2240) vS34_35 vS35_36
private theorem vS36_37 : Within (fun k => wordS k == smallWord k) 2304 2368 := within (a:=2304) (n:=64) (by decide +kernel)
private theorem vS37_38 : Within (fun k => wordS k == smallWord k) 2368 2432 := within (a:=2368) (n:=64) (by decide +kernel)
private theorem vS36_38 : Within (fun k => wordS k == smallWord k) 2304 2432 := wjoin (b:=2368) vS36_37 vS37_38
private theorem vS34_38 : Within (fun k => wordS k == smallWord k) 2176 2432 := wjoin (b:=2304) vS34_36 vS36_38
private theorem vS31_38 : Within (fun k => wordS k == smallWord k) 1984 2432 := wjoin (b:=2176) vS31_34 vS34_38
private theorem vS38_39 : Within (fun k => wordS k == smallWord k) 2432 2496 := within (a:=2432) (n:=64) (by decide +kernel)
private theorem vS39_40 : Within (fun k => wordS k == smallWord k) 2496 2560 := within (a:=2496) (n:=64) (by decide +kernel)
private theorem vS38_40 : Within (fun k => wordS k == smallWord k) 2432 2560 := wjoin (b:=2496) vS38_39 vS39_40
private theorem vS40_41 : Within (fun k => wordS k == smallWord k) 2560 2624 := within (a:=2560) (n:=64) (by decide +kernel)
private theorem vS41_42 : Within (fun k => wordS k == smallWord k) 2624 2688 := within (a:=2624) (n:=64) (by decide +kernel)
private theorem vS40_42 : Within (fun k => wordS k == smallWord k) 2560 2688 := wjoin (b:=2624) vS40_41 vS41_42
private theorem vS38_42 : Within (fun k => wordS k == smallWord k) 2432 2688 := wjoin (b:=2560) vS38_40 vS40_42
private theorem vS42_43 : Within (fun k => wordS k == smallWord k) 2688 2752 := within (a:=2688) (n:=64) (by decide +kernel)
private theorem vS43_44 : Within (fun k => wordS k == smallWord k) 2752 2816 := within (a:=2752) (n:=64) (by decide +kernel)
private theorem vS42_44 : Within (fun k => wordS k == smallWord k) 2688 2816 := wjoin (b:=2752) vS42_43 vS43_44
private theorem vS44_45 : Within (fun k => wordS k == smallWord k) 2816 2880 := within (a:=2816) (n:=64) (by decide +kernel)
private theorem vS45_46 : Within (fun k => wordS k == smallWord k) 2880 2944 := within (a:=2880) (n:=64) (by decide +kernel)
private theorem vS44_46 : Within (fun k => wordS k == smallWord k) 2816 2944 := wjoin (b:=2880) vS44_45 vS45_46
private theorem vS42_46 : Within (fun k => wordS k == smallWord k) 2688 2944 := wjoin (b:=2816) vS42_44 vS44_46
private theorem vS38_46 : Within (fun k => wordS k == smallWord k) 2432 2944 := wjoin (b:=2688) vS38_42 vS42_46
private theorem vS31_46 : Within (fun k => wordS k == smallWord k) 1984 2944 := wjoin (b:=2432) vS31_38 vS38_46
private theorem vS46_47 : Within (fun k => wordS k == smallWord k) 2944 3008 := within (a:=2944) (n:=64) (by decide +kernel)
private theorem vS47_48 : Within (fun k => wordS k == smallWord k) 3008 3072 := within (a:=3008) (n:=64) (by decide +kernel)
private theorem vS46_48 : Within (fun k => wordS k == smallWord k) 2944 3072 := wjoin (b:=3008) vS46_47 vS47_48
private theorem vS48_49 : Within (fun k => wordS k == smallWord k) 3072 3136 := within (a:=3072) (n:=64) (by decide +kernel)
private theorem vS49_50 : Within (fun k => wordS k == smallWord k) 3136 3200 := within (a:=3136) (n:=64) (by decide +kernel)
private theorem vS48_50 : Within (fun k => wordS k == smallWord k) 3072 3200 := wjoin (b:=3136) vS48_49 vS49_50
private theorem vS46_50 : Within (fun k => wordS k == smallWord k) 2944 3200 := wjoin (b:=3072) vS46_48 vS48_50
private theorem vS50_51 : Within (fun k => wordS k == smallWord k) 3200 3264 := within (a:=3200) (n:=64) (by decide +kernel)
private theorem vS51_52 : Within (fun k => wordS k == smallWord k) 3264 3328 := within (a:=3264) (n:=64) (by decide +kernel)
private theorem vS50_52 : Within (fun k => wordS k == smallWord k) 3200 3328 := wjoin (b:=3264) vS50_51 vS51_52
private theorem vS52_53 : Within (fun k => wordS k == smallWord k) 3328 3392 := within (a:=3328) (n:=64) (by decide +kernel)
private theorem vS53_54 : Within (fun k => wordS k == smallWord k) 3392 3456 := within (a:=3392) (n:=64) (by decide +kernel)
private theorem vS52_54 : Within (fun k => wordS k == smallWord k) 3328 3456 := wjoin (b:=3392) vS52_53 vS53_54
private theorem vS50_54 : Within (fun k => wordS k == smallWord k) 3200 3456 := wjoin (b:=3328) vS50_52 vS52_54
private theorem vS46_54 : Within (fun k => wordS k == smallWord k) 2944 3456 := wjoin (b:=3200) vS46_50 vS50_54
private theorem vS54_55 : Within (fun k => wordS k == smallWord k) 3456 3520 := within (a:=3456) (n:=64) (by decide +kernel)
private theorem vS55_56 : Within (fun k => wordS k == smallWord k) 3520 3584 := within (a:=3520) (n:=64) (by decide +kernel)
private theorem vS54_56 : Within (fun k => wordS k == smallWord k) 3456 3584 := wjoin (b:=3520) vS54_55 vS55_56
private theorem vS56_57 : Within (fun k => wordS k == smallWord k) 3584 3648 := within (a:=3584) (n:=64) (by decide +kernel)
private theorem vS57_58 : Within (fun k => wordS k == smallWord k) 3648 3712 := within (a:=3648) (n:=64) (by decide +kernel)
private theorem vS56_58 : Within (fun k => wordS k == smallWord k) 3584 3712 := wjoin (b:=3648) vS56_57 vS57_58
private theorem vS54_58 : Within (fun k => wordS k == smallWord k) 3456 3712 := wjoin (b:=3584) vS54_56 vS56_58
private theorem vS58_59 : Within (fun k => wordS k == smallWord k) 3712 3776 := within (a:=3712) (n:=64) (by decide +kernel)
private theorem vS59_60 : Within (fun k => wordS k == smallWord k) 3776 3840 := within (a:=3776) (n:=64) (by decide +kernel)
private theorem vS58_60 : Within (fun k => wordS k == smallWord k) 3712 3840 := wjoin (b:=3776) vS58_59 vS59_60
private theorem vS60_61 : Within (fun k => wordS k == smallWord k) 3840 3904 := within (a:=3840) (n:=64) (by decide +kernel)
private theorem vS61_62 : Within (fun k => wordS k == smallWord k) 3904 3907 := within (a:=3904) (n:=3) (by decide +kernel)
private theorem vS60_62 : Within (fun k => wordS k == smallWord k) 3840 3907 := wjoin (b:=3904) vS60_61 vS61_62
private theorem vS58_62 : Within (fun k => wordS k == smallWord k) 3712 3907 := wjoin (b:=3840) vS58_60 vS60_62
private theorem vS54_62 : Within (fun k => wordS k == smallWord k) 3456 3907 := wjoin (b:=3712) vS54_58 vS58_62
private theorem vS46_62 : Within (fun k => wordS k == smallWord k) 2944 3907 := wjoin (b:=3456) vS46_54 vS54_62
private theorem vS31_62 : Within (fun k => wordS k == smallWord k) 1984 3907 := wjoin (b:=2944) vS31_46 vS46_62
private theorem vS0_62 : Within (fun k => wordS k == smallWord k) 0 3907 := wjoin (b:=1984) vS0_31 vS31_62
theorem wordS_eq (k : Nat) : wordS k=smallWord k := by
  by_cases lo : k < 3907
  · exact eq_of_beq (vS0_62 k (Nat.zero_le _) lo)
  · simp only [wordS,ite_eq_right lo]
private theorem vL0_1 : Within (fun k => wordL k == largeWord k) 0 64 := within (a:=0) (n:=64) (by decide +kernel)
private theorem vL1_2 : Within (fun k => wordL k == largeWord k) 64 128 := within (a:=64) (n:=64) (by decide +kernel)
private theorem vL2_3 : Within (fun k => wordL k == largeWord k) 128 192 := within (a:=128) (n:=64) (by decide +kernel)
private theorem vL1_3 : Within (fun k => wordL k == largeWord k) 64 192 := wjoin (b:=128) vL1_2 vL2_3
private theorem vL0_3 : Within (fun k => wordL k == largeWord k) 0 192 := wjoin (b:=64) vL0_1 vL1_3
private theorem vL3_4 : Within (fun k => wordL k == largeWord k) 192 256 := within (a:=192) (n:=64) (by decide +kernel)
private theorem vL4_5 : Within (fun k => wordL k == largeWord k) 256 320 := within (a:=256) (n:=64) (by decide +kernel)
private theorem vL3_5 : Within (fun k => wordL k == largeWord k) 192 320 := wjoin (b:=256) vL3_4 vL4_5
private theorem vL5_6 : Within (fun k => wordL k == largeWord k) 320 384 := within (a:=320) (n:=64) (by decide +kernel)
private theorem vL6_7 : Within (fun k => wordL k == largeWord k) 384 448 := within (a:=384) (n:=64) (by decide +kernel)
private theorem vL5_7 : Within (fun k => wordL k == largeWord k) 320 448 := wjoin (b:=384) vL5_6 vL6_7
private theorem vL3_7 : Within (fun k => wordL k == largeWord k) 192 448 := wjoin (b:=320) vL3_5 vL5_7
private theorem vL0_7 : Within (fun k => wordL k == largeWord k) 0 448 := wjoin (b:=192) vL0_3 vL3_7
private theorem vL7_8 : Within (fun k => wordL k == largeWord k) 448 512 := within (a:=448) (n:=64) (by decide +kernel)
private theorem vL8_9 : Within (fun k => wordL k == largeWord k) 512 576 := within (a:=512) (n:=64) (by decide +kernel)
private theorem vL7_9 : Within (fun k => wordL k == largeWord k) 448 576 := wjoin (b:=512) vL7_8 vL8_9
private theorem vL9_10 : Within (fun k => wordL k == largeWord k) 576 640 := within (a:=576) (n:=64) (by decide +kernel)
private theorem vL10_11 : Within (fun k => wordL k == largeWord k) 640 704 := within (a:=640) (n:=64) (by decide +kernel)
private theorem vL9_11 : Within (fun k => wordL k == largeWord k) 576 704 := wjoin (b:=640) vL9_10 vL10_11
private theorem vL7_11 : Within (fun k => wordL k == largeWord k) 448 704 := wjoin (b:=576) vL7_9 vL9_11
private theorem vL11_12 : Within (fun k => wordL k == largeWord k) 704 768 := within (a:=704) (n:=64) (by decide +kernel)
private theorem vL12_13 : Within (fun k => wordL k == largeWord k) 768 832 := within (a:=768) (n:=64) (by decide +kernel)
private theorem vL11_13 : Within (fun k => wordL k == largeWord k) 704 832 := wjoin (b:=768) vL11_12 vL12_13
private theorem vL13_14 : Within (fun k => wordL k == largeWord k) 832 896 := within (a:=832) (n:=64) (by decide +kernel)
private theorem vL14_15 : Within (fun k => wordL k == largeWord k) 896 960 := within (a:=896) (n:=64) (by decide +kernel)
private theorem vL13_15 : Within (fun k => wordL k == largeWord k) 832 960 := wjoin (b:=896) vL13_14 vL14_15
private theorem vL11_15 : Within (fun k => wordL k == largeWord k) 704 960 := wjoin (b:=832) vL11_13 vL13_15
private theorem vL7_15 : Within (fun k => wordL k == largeWord k) 448 960 := wjoin (b:=704) vL7_11 vL11_15
private theorem vL0_15 : Within (fun k => wordL k == largeWord k) 0 960 := wjoin (b:=448) vL0_7 vL7_15
private theorem vL15_16 : Within (fun k => wordL k == largeWord k) 960 1024 := within (a:=960) (n:=64) (by decide +kernel)
private theorem vL16_17 : Within (fun k => wordL k == largeWord k) 1024 1088 := within (a:=1024) (n:=64) (by decide +kernel)
private theorem vL17_18 : Within (fun k => wordL k == largeWord k) 1088 1152 := within (a:=1088) (n:=64) (by decide +kernel)
private theorem vL16_18 : Within (fun k => wordL k == largeWord k) 1024 1152 := wjoin (b:=1088) vL16_17 vL17_18
private theorem vL15_18 : Within (fun k => wordL k == largeWord k) 960 1152 := wjoin (b:=1024) vL15_16 vL16_18
private theorem vL18_19 : Within (fun k => wordL k == largeWord k) 1152 1216 := within (a:=1152) (n:=64) (by decide +kernel)
private theorem vL19_20 : Within (fun k => wordL k == largeWord k) 1216 1280 := within (a:=1216) (n:=64) (by decide +kernel)
private theorem vL18_20 : Within (fun k => wordL k == largeWord k) 1152 1280 := wjoin (b:=1216) vL18_19 vL19_20
private theorem vL20_21 : Within (fun k => wordL k == largeWord k) 1280 1344 := within (a:=1280) (n:=64) (by decide +kernel)
private theorem vL21_22 : Within (fun k => wordL k == largeWord k) 1344 1408 := within (a:=1344) (n:=64) (by decide +kernel)
private theorem vL20_22 : Within (fun k => wordL k == largeWord k) 1280 1408 := wjoin (b:=1344) vL20_21 vL21_22
private theorem vL18_22 : Within (fun k => wordL k == largeWord k) 1152 1408 := wjoin (b:=1280) vL18_20 vL20_22
private theorem vL15_22 : Within (fun k => wordL k == largeWord k) 960 1408 := wjoin (b:=1152) vL15_18 vL18_22
private theorem vL22_23 : Within (fun k => wordL k == largeWord k) 1408 1472 := within (a:=1408) (n:=64) (by decide +kernel)
private theorem vL23_24 : Within (fun k => wordL k == largeWord k) 1472 1536 := within (a:=1472) (n:=64) (by decide +kernel)
private theorem vL22_24 : Within (fun k => wordL k == largeWord k) 1408 1536 := wjoin (b:=1472) vL22_23 vL23_24
private theorem vL24_25 : Within (fun k => wordL k == largeWord k) 1536 1600 := within (a:=1536) (n:=64) (by decide +kernel)
private theorem vL25_26 : Within (fun k => wordL k == largeWord k) 1600 1664 := within (a:=1600) (n:=64) (by decide +kernel)
private theorem vL24_26 : Within (fun k => wordL k == largeWord k) 1536 1664 := wjoin (b:=1600) vL24_25 vL25_26
private theorem vL22_26 : Within (fun k => wordL k == largeWord k) 1408 1664 := wjoin (b:=1536) vL22_24 vL24_26
private theorem vL26_27 : Within (fun k => wordL k == largeWord k) 1664 1728 := within (a:=1664) (n:=64) (by decide +kernel)
private theorem vL27_28 : Within (fun k => wordL k == largeWord k) 1728 1792 := within (a:=1728) (n:=64) (by decide +kernel)
private theorem vL26_28 : Within (fun k => wordL k == largeWord k) 1664 1792 := wjoin (b:=1728) vL26_27 vL27_28
private theorem vL28_29 : Within (fun k => wordL k == largeWord k) 1792 1856 := within (a:=1792) (n:=64) (by decide +kernel)
private theorem vL29_30 : Within (fun k => wordL k == largeWord k) 1856 1920 := within (a:=1856) (n:=64) (by decide +kernel)
private theorem vL28_30 : Within (fun k => wordL k == largeWord k) 1792 1920 := wjoin (b:=1856) vL28_29 vL29_30
private theorem vL26_30 : Within (fun k => wordL k == largeWord k) 1664 1920 := wjoin (b:=1792) vL26_28 vL28_30
private theorem vL22_30 : Within (fun k => wordL k == largeWord k) 1408 1920 := wjoin (b:=1664) vL22_26 vL26_30
private theorem vL15_30 : Within (fun k => wordL k == largeWord k) 960 1920 := wjoin (b:=1408) vL15_22 vL22_30
private theorem vL0_30 : Within (fun k => wordL k == largeWord k) 0 1920 := wjoin (b:=960) vL0_15 vL15_30
private theorem vL30_31 : Within (fun k => wordL k == largeWord k) 1920 1984 := within (a:=1920) (n:=64) (by decide +kernel)
private theorem vL31_32 : Within (fun k => wordL k == largeWord k) 1984 2048 := within (a:=1984) (n:=64) (by decide +kernel)
private theorem vL32_33 : Within (fun k => wordL k == largeWord k) 2048 2112 := within (a:=2048) (n:=64) (by decide +kernel)
private theorem vL31_33 : Within (fun k => wordL k == largeWord k) 1984 2112 := wjoin (b:=2048) vL31_32 vL32_33
private theorem vL30_33 : Within (fun k => wordL k == largeWord k) 1920 2112 := wjoin (b:=1984) vL30_31 vL31_33
private theorem vL33_34 : Within (fun k => wordL k == largeWord k) 2112 2176 := within (a:=2112) (n:=64) (by decide +kernel)
private theorem vL34_35 : Within (fun k => wordL k == largeWord k) 2176 2240 := within (a:=2176) (n:=64) (by decide +kernel)
private theorem vL33_35 : Within (fun k => wordL k == largeWord k) 2112 2240 := wjoin (b:=2176) vL33_34 vL34_35
private theorem vL35_36 : Within (fun k => wordL k == largeWord k) 2240 2304 := within (a:=2240) (n:=64) (by decide +kernel)
private theorem vL36_37 : Within (fun k => wordL k == largeWord k) 2304 2368 := within (a:=2304) (n:=64) (by decide +kernel)
private theorem vL35_37 : Within (fun k => wordL k == largeWord k) 2240 2368 := wjoin (b:=2304) vL35_36 vL36_37
private theorem vL33_37 : Within (fun k => wordL k == largeWord k) 2112 2368 := wjoin (b:=2240) vL33_35 vL35_37
private theorem vL30_37 : Within (fun k => wordL k == largeWord k) 1920 2368 := wjoin (b:=2112) vL30_33 vL33_37
private theorem vL37_38 : Within (fun k => wordL k == largeWord k) 2368 2432 := within (a:=2368) (n:=64) (by decide +kernel)
private theorem vL38_39 : Within (fun k => wordL k == largeWord k) 2432 2496 := within (a:=2432) (n:=64) (by decide +kernel)
private theorem vL37_39 : Within (fun k => wordL k == largeWord k) 2368 2496 := wjoin (b:=2432) vL37_38 vL38_39
private theorem vL39_40 : Within (fun k => wordL k == largeWord k) 2496 2560 := within (a:=2496) (n:=64) (by decide +kernel)
private theorem vL40_41 : Within (fun k => wordL k == largeWord k) 2560 2624 := within (a:=2560) (n:=64) (by decide +kernel)
private theorem vL39_41 : Within (fun k => wordL k == largeWord k) 2496 2624 := wjoin (b:=2560) vL39_40 vL40_41
private theorem vL37_41 : Within (fun k => wordL k == largeWord k) 2368 2624 := wjoin (b:=2496) vL37_39 vL39_41
private theorem vL41_42 : Within (fun k => wordL k == largeWord k) 2624 2688 := within (a:=2624) (n:=64) (by decide +kernel)
private theorem vL42_43 : Within (fun k => wordL k == largeWord k) 2688 2752 := within (a:=2688) (n:=64) (by decide +kernel)
private theorem vL41_43 : Within (fun k => wordL k == largeWord k) 2624 2752 := wjoin (b:=2688) vL41_42 vL42_43
private theorem vL43_44 : Within (fun k => wordL k == largeWord k) 2752 2816 := within (a:=2752) (n:=64) (by decide +kernel)
private theorem vL44_45 : Within (fun k => wordL k == largeWord k) 2816 2880 := within (a:=2816) (n:=64) (by decide +kernel)
private theorem vL43_45 : Within (fun k => wordL k == largeWord k) 2752 2880 := wjoin (b:=2816) vL43_44 vL44_45
private theorem vL41_45 : Within (fun k => wordL k == largeWord k) 2624 2880 := wjoin (b:=2752) vL41_43 vL43_45
private theorem vL37_45 : Within (fun k => wordL k == largeWord k) 2368 2880 := wjoin (b:=2624) vL37_41 vL41_45
private theorem vL30_45 : Within (fun k => wordL k == largeWord k) 1920 2880 := wjoin (b:=2368) vL30_37 vL37_45
private theorem vL45_46 : Within (fun k => wordL k == largeWord k) 2880 2944 := within (a:=2880) (n:=64) (by decide +kernel)
private theorem vL46_47 : Within (fun k => wordL k == largeWord k) 2944 3008 := within (a:=2944) (n:=64) (by decide +kernel)
private theorem vL45_47 : Within (fun k => wordL k == largeWord k) 2880 3008 := wjoin (b:=2944) vL45_46 vL46_47
private theorem vL47_48 : Within (fun k => wordL k == largeWord k) 3008 3072 := within (a:=3008) (n:=64) (by decide +kernel)
private theorem vL48_49 : Within (fun k => wordL k == largeWord k) 3072 3136 := within (a:=3072) (n:=64) (by decide +kernel)
private theorem vL47_49 : Within (fun k => wordL k == largeWord k) 3008 3136 := wjoin (b:=3072) vL47_48 vL48_49
private theorem vL45_49 : Within (fun k => wordL k == largeWord k) 2880 3136 := wjoin (b:=3008) vL45_47 vL47_49
private theorem vL49_50 : Within (fun k => wordL k == largeWord k) 3136 3200 := within (a:=3136) (n:=64) (by decide +kernel)
private theorem vL50_51 : Within (fun k => wordL k == largeWord k) 3200 3264 := within (a:=3200) (n:=64) (by decide +kernel)
private theorem vL49_51 : Within (fun k => wordL k == largeWord k) 3136 3264 := wjoin (b:=3200) vL49_50 vL50_51
private theorem vL51_52 : Within (fun k => wordL k == largeWord k) 3264 3328 := within (a:=3264) (n:=64) (by decide +kernel)
private theorem vL52_53 : Within (fun k => wordL k == largeWord k) 3328 3392 := within (a:=3328) (n:=64) (by decide +kernel)
private theorem vL51_53 : Within (fun k => wordL k == largeWord k) 3264 3392 := wjoin (b:=3328) vL51_52 vL52_53
private theorem vL49_53 : Within (fun k => wordL k == largeWord k) 3136 3392 := wjoin (b:=3264) vL49_51 vL51_53
private theorem vL45_53 : Within (fun k => wordL k == largeWord k) 2880 3392 := wjoin (b:=3136) vL45_49 vL49_53
private theorem vL53_54 : Within (fun k => wordL k == largeWord k) 3392 3456 := within (a:=3392) (n:=64) (by decide +kernel)
private theorem vL54_55 : Within (fun k => wordL k == largeWord k) 3456 3520 := within (a:=3456) (n:=64) (by decide +kernel)
private theorem vL53_55 : Within (fun k => wordL k == largeWord k) 3392 3520 := wjoin (b:=3456) vL53_54 vL54_55
private theorem vL55_56 : Within (fun k => wordL k == largeWord k) 3520 3584 := within (a:=3520) (n:=64) (by decide +kernel)
private theorem vL56_57 : Within (fun k => wordL k == largeWord k) 3584 3648 := within (a:=3584) (n:=64) (by decide +kernel)
private theorem vL55_57 : Within (fun k => wordL k == largeWord k) 3520 3648 := wjoin (b:=3584) vL55_56 vL56_57
private theorem vL53_57 : Within (fun k => wordL k == largeWord k) 3392 3648 := wjoin (b:=3520) vL53_55 vL55_57
private theorem vL57_58 : Within (fun k => wordL k == largeWord k) 3648 3712 := within (a:=3648) (n:=64) (by decide +kernel)
private theorem vL58_59 : Within (fun k => wordL k == largeWord k) 3712 3776 := within (a:=3712) (n:=64) (by decide +kernel)
private theorem vL57_59 : Within (fun k => wordL k == largeWord k) 3648 3776 := wjoin (b:=3712) vL57_58 vL58_59
private theorem vL59_60 : Within (fun k => wordL k == largeWord k) 3776 3840 := within (a:=3776) (n:=64) (by decide +kernel)
private theorem vL60_61 : Within (fun k => wordL k == largeWord k) 3840 3904 := within (a:=3840) (n:=64) (by decide +kernel)
private theorem vL59_61 : Within (fun k => wordL k == largeWord k) 3776 3904 := wjoin (b:=3840) vL59_60 vL60_61
private theorem vL57_61 : Within (fun k => wordL k == largeWord k) 3648 3904 := wjoin (b:=3776) vL57_59 vL59_61
private theorem vL53_61 : Within (fun k => wordL k == largeWord k) 3392 3904 := wjoin (b:=3648) vL53_57 vL57_61
private theorem vL45_61 : Within (fun k => wordL k == largeWord k) 2880 3904 := wjoin (b:=3392) vL45_53 vL53_61
private theorem vL30_61 : Within (fun k => wordL k == largeWord k) 1920 3904 := wjoin (b:=2880) vL30_45 vL45_61
private theorem vL0_61 : Within (fun k => wordL k == largeWord k) 0 3904 := wjoin (b:=1920) vL0_30 vL30_61
private theorem vL61_62 : Within (fun k => wordL k == largeWord k) 3904 3968 := within (a:=3904) (n:=64) (by decide +kernel)
private theorem vL62_63 : Within (fun k => wordL k == largeWord k) 3968 4032 := within (a:=3968) (n:=64) (by decide +kernel)
private theorem vL63_64 : Within (fun k => wordL k == largeWord k) 4032 4096 := within (a:=4032) (n:=64) (by decide +kernel)
private theorem vL62_64 : Within (fun k => wordL k == largeWord k) 3968 4096 := wjoin (b:=4032) vL62_63 vL63_64
private theorem vL61_64 : Within (fun k => wordL k == largeWord k) 3904 4096 := wjoin (b:=3968) vL61_62 vL62_64
private theorem vL64_65 : Within (fun k => wordL k == largeWord k) 4096 4160 := within (a:=4096) (n:=64) (by decide +kernel)
private theorem vL65_66 : Within (fun k => wordL k == largeWord k) 4160 4224 := within (a:=4160) (n:=64) (by decide +kernel)
private theorem vL64_66 : Within (fun k => wordL k == largeWord k) 4096 4224 := wjoin (b:=4160) vL64_65 vL65_66
private theorem vL66_67 : Within (fun k => wordL k == largeWord k) 4224 4288 := within (a:=4224) (n:=64) (by decide +kernel)
private theorem vL67_68 : Within (fun k => wordL k == largeWord k) 4288 4352 := within (a:=4288) (n:=64) (by decide +kernel)
private theorem vL66_68 : Within (fun k => wordL k == largeWord k) 4224 4352 := wjoin (b:=4288) vL66_67 vL67_68
private theorem vL64_68 : Within (fun k => wordL k == largeWord k) 4096 4352 := wjoin (b:=4224) vL64_66 vL66_68
private theorem vL61_68 : Within (fun k => wordL k == largeWord k) 3904 4352 := wjoin (b:=4096) vL61_64 vL64_68
private theorem vL68_69 : Within (fun k => wordL k == largeWord k) 4352 4416 := within (a:=4352) (n:=64) (by decide +kernel)
private theorem vL69_70 : Within (fun k => wordL k == largeWord k) 4416 4480 := within (a:=4416) (n:=64) (by decide +kernel)
private theorem vL68_70 : Within (fun k => wordL k == largeWord k) 4352 4480 := wjoin (b:=4416) vL68_69 vL69_70
private theorem vL70_71 : Within (fun k => wordL k == largeWord k) 4480 4544 := within (a:=4480) (n:=64) (by decide +kernel)
private theorem vL71_72 : Within (fun k => wordL k == largeWord k) 4544 4608 := within (a:=4544) (n:=64) (by decide +kernel)
private theorem vL70_72 : Within (fun k => wordL k == largeWord k) 4480 4608 := wjoin (b:=4544) vL70_71 vL71_72
private theorem vL68_72 : Within (fun k => wordL k == largeWord k) 4352 4608 := wjoin (b:=4480) vL68_70 vL70_72
private theorem vL72_73 : Within (fun k => wordL k == largeWord k) 4608 4672 := within (a:=4608) (n:=64) (by decide +kernel)
private theorem vL73_74 : Within (fun k => wordL k == largeWord k) 4672 4736 := within (a:=4672) (n:=64) (by decide +kernel)
private theorem vL72_74 : Within (fun k => wordL k == largeWord k) 4608 4736 := wjoin (b:=4672) vL72_73 vL73_74
private theorem vL74_75 : Within (fun k => wordL k == largeWord k) 4736 4800 := within (a:=4736) (n:=64) (by decide +kernel)
private theorem vL75_76 : Within (fun k => wordL k == largeWord k) 4800 4864 := within (a:=4800) (n:=64) (by decide +kernel)
private theorem vL74_76 : Within (fun k => wordL k == largeWord k) 4736 4864 := wjoin (b:=4800) vL74_75 vL75_76
private theorem vL72_76 : Within (fun k => wordL k == largeWord k) 4608 4864 := wjoin (b:=4736) vL72_74 vL74_76
private theorem vL68_76 : Within (fun k => wordL k == largeWord k) 4352 4864 := wjoin (b:=4608) vL68_72 vL72_76
private theorem vL61_76 : Within (fun k => wordL k == largeWord k) 3904 4864 := wjoin (b:=4352) vL61_68 vL68_76
private theorem vL76_77 : Within (fun k => wordL k == largeWord k) 4864 4928 := within (a:=4864) (n:=64) (by decide +kernel)
private theorem vL77_78 : Within (fun k => wordL k == largeWord k) 4928 4992 := within (a:=4928) (n:=64) (by decide +kernel)
private theorem vL76_78 : Within (fun k => wordL k == largeWord k) 4864 4992 := wjoin (b:=4928) vL76_77 vL77_78
private theorem vL78_79 : Within (fun k => wordL k == largeWord k) 4992 5056 := within (a:=4992) (n:=64) (by decide +kernel)
private theorem vL79_80 : Within (fun k => wordL k == largeWord k) 5056 5120 := within (a:=5056) (n:=64) (by decide +kernel)
private theorem vL78_80 : Within (fun k => wordL k == largeWord k) 4992 5120 := wjoin (b:=5056) vL78_79 vL79_80
private theorem vL76_80 : Within (fun k => wordL k == largeWord k) 4864 5120 := wjoin (b:=4992) vL76_78 vL78_80
private theorem vL80_81 : Within (fun k => wordL k == largeWord k) 5120 5184 := within (a:=5120) (n:=64) (by decide +kernel)
private theorem vL81_82 : Within (fun k => wordL k == largeWord k) 5184 5248 := within (a:=5184) (n:=64) (by decide +kernel)
private theorem vL80_82 : Within (fun k => wordL k == largeWord k) 5120 5248 := wjoin (b:=5184) vL80_81 vL81_82
private theorem vL82_83 : Within (fun k => wordL k == largeWord k) 5248 5312 := within (a:=5248) (n:=64) (by decide +kernel)
private theorem vL83_84 : Within (fun k => wordL k == largeWord k) 5312 5376 := within (a:=5312) (n:=64) (by decide +kernel)
private theorem vL82_84 : Within (fun k => wordL k == largeWord k) 5248 5376 := wjoin (b:=5312) vL82_83 vL83_84
private theorem vL80_84 : Within (fun k => wordL k == largeWord k) 5120 5376 := wjoin (b:=5248) vL80_82 vL82_84
private theorem vL76_84 : Within (fun k => wordL k == largeWord k) 4864 5376 := wjoin (b:=5120) vL76_80 vL80_84
private theorem vL84_85 : Within (fun k => wordL k == largeWord k) 5376 5440 := within (a:=5376) (n:=64) (by decide +kernel)
private theorem vL85_86 : Within (fun k => wordL k == largeWord k) 5440 5504 := within (a:=5440) (n:=64) (by decide +kernel)
private theorem vL84_86 : Within (fun k => wordL k == largeWord k) 5376 5504 := wjoin (b:=5440) vL84_85 vL85_86
private theorem vL86_87 : Within (fun k => wordL k == largeWord k) 5504 5568 := within (a:=5504) (n:=64) (by decide +kernel)
private theorem vL87_88 : Within (fun k => wordL k == largeWord k) 5568 5632 := within (a:=5568) (n:=64) (by decide +kernel)
private theorem vL86_88 : Within (fun k => wordL k == largeWord k) 5504 5632 := wjoin (b:=5568) vL86_87 vL87_88
private theorem vL84_88 : Within (fun k => wordL k == largeWord k) 5376 5632 := wjoin (b:=5504) vL84_86 vL86_88
private theorem vL88_89 : Within (fun k => wordL k == largeWord k) 5632 5696 := within (a:=5632) (n:=64) (by decide +kernel)
private theorem vL89_90 : Within (fun k => wordL k == largeWord k) 5696 5760 := within (a:=5696) (n:=64) (by decide +kernel)
private theorem vL88_90 : Within (fun k => wordL k == largeWord k) 5632 5760 := wjoin (b:=5696) vL88_89 vL89_90
private theorem vL90_91 : Within (fun k => wordL k == largeWord k) 5760 5824 := within (a:=5760) (n:=64) (by decide +kernel)
private theorem vL91_92 : Within (fun k => wordL k == largeWord k) 5824 5888 := within (a:=5824) (n:=64) (by decide +kernel)
private theorem vL90_92 : Within (fun k => wordL k == largeWord k) 5760 5888 := wjoin (b:=5824) vL90_91 vL91_92
private theorem vL88_92 : Within (fun k => wordL k == largeWord k) 5632 5888 := wjoin (b:=5760) vL88_90 vL90_92
private theorem vL84_92 : Within (fun k => wordL k == largeWord k) 5376 5888 := wjoin (b:=5632) vL84_88 vL88_92
private theorem vL76_92 : Within (fun k => wordL k == largeWord k) 4864 5888 := wjoin (b:=5376) vL76_84 vL84_92
private theorem vL61_92 : Within (fun k => wordL k == largeWord k) 3904 5888 := wjoin (b:=4864) vL61_76 vL76_92
private theorem vL92_93 : Within (fun k => wordL k == largeWord k) 5888 5952 := within (a:=5888) (n:=64) (by decide +kernel)
private theorem vL93_94 : Within (fun k => wordL k == largeWord k) 5952 6016 := within (a:=5952) (n:=64) (by decide +kernel)
private theorem vL94_95 : Within (fun k => wordL k == largeWord k) 6016 6080 := within (a:=6016) (n:=64) (by decide +kernel)
private theorem vL93_95 : Within (fun k => wordL k == largeWord k) 5952 6080 := wjoin (b:=6016) vL93_94 vL94_95
private theorem vL92_95 : Within (fun k => wordL k == largeWord k) 5888 6080 := wjoin (b:=5952) vL92_93 vL93_95
private theorem vL95_96 : Within (fun k => wordL k == largeWord k) 6080 6144 := within (a:=6080) (n:=64) (by decide +kernel)
private theorem vL96_97 : Within (fun k => wordL k == largeWord k) 6144 6208 := within (a:=6144) (n:=64) (by decide +kernel)
private theorem vL95_97 : Within (fun k => wordL k == largeWord k) 6080 6208 := wjoin (b:=6144) vL95_96 vL96_97
private theorem vL97_98 : Within (fun k => wordL k == largeWord k) 6208 6272 := within (a:=6208) (n:=64) (by decide +kernel)
private theorem vL98_99 : Within (fun k => wordL k == largeWord k) 6272 6336 := within (a:=6272) (n:=64) (by decide +kernel)
private theorem vL97_99 : Within (fun k => wordL k == largeWord k) 6208 6336 := wjoin (b:=6272) vL97_98 vL98_99
private theorem vL95_99 : Within (fun k => wordL k == largeWord k) 6080 6336 := wjoin (b:=6208) vL95_97 vL97_99
private theorem vL92_99 : Within (fun k => wordL k == largeWord k) 5888 6336 := wjoin (b:=6080) vL92_95 vL95_99
private theorem vL99_100 : Within (fun k => wordL k == largeWord k) 6336 6400 := within (a:=6336) (n:=64) (by decide +kernel)
private theorem vL100_101 : Within (fun k => wordL k == largeWord k) 6400 6464 := within (a:=6400) (n:=64) (by decide +kernel)
private theorem vL99_101 : Within (fun k => wordL k == largeWord k) 6336 6464 := wjoin (b:=6400) vL99_100 vL100_101
private theorem vL101_102 : Within (fun k => wordL k == largeWord k) 6464 6528 := within (a:=6464) (n:=64) (by decide +kernel)
private theorem vL102_103 : Within (fun k => wordL k == largeWord k) 6528 6592 := within (a:=6528) (n:=64) (by decide +kernel)
private theorem vL101_103 : Within (fun k => wordL k == largeWord k) 6464 6592 := wjoin (b:=6528) vL101_102 vL102_103
private theorem vL99_103 : Within (fun k => wordL k == largeWord k) 6336 6592 := wjoin (b:=6464) vL99_101 vL101_103
private theorem vL103_104 : Within (fun k => wordL k == largeWord k) 6592 6656 := within (a:=6592) (n:=64) (by decide +kernel)
private theorem vL104_105 : Within (fun k => wordL k == largeWord k) 6656 6720 := within (a:=6656) (n:=64) (by decide +kernel)
private theorem vL103_105 : Within (fun k => wordL k == largeWord k) 6592 6720 := wjoin (b:=6656) vL103_104 vL104_105
private theorem vL105_106 : Within (fun k => wordL k == largeWord k) 6720 6784 := within (a:=6720) (n:=64) (by decide +kernel)
private theorem vL106_107 : Within (fun k => wordL k == largeWord k) 6784 6848 := within (a:=6784) (n:=64) (by decide +kernel)
private theorem vL105_107 : Within (fun k => wordL k == largeWord k) 6720 6848 := wjoin (b:=6784) vL105_106 vL106_107
private theorem vL103_107 : Within (fun k => wordL k == largeWord k) 6592 6848 := wjoin (b:=6720) vL103_105 vL105_107
private theorem vL99_107 : Within (fun k => wordL k == largeWord k) 6336 6848 := wjoin (b:=6592) vL99_103 vL103_107
private theorem vL92_107 : Within (fun k => wordL k == largeWord k) 5888 6848 := wjoin (b:=6336) vL92_99 vL99_107
private theorem vL107_108 : Within (fun k => wordL k == largeWord k) 6848 6912 := within (a:=6848) (n:=64) (by decide +kernel)
private theorem vL108_109 : Within (fun k => wordL k == largeWord k) 6912 6976 := within (a:=6912) (n:=64) (by decide +kernel)
private theorem vL107_109 : Within (fun k => wordL k == largeWord k) 6848 6976 := wjoin (b:=6912) vL107_108 vL108_109
private theorem vL109_110 : Within (fun k => wordL k == largeWord k) 6976 7040 := within (a:=6976) (n:=64) (by decide +kernel)
private theorem vL110_111 : Within (fun k => wordL k == largeWord k) 7040 7104 := within (a:=7040) (n:=64) (by decide +kernel)
private theorem vL109_111 : Within (fun k => wordL k == largeWord k) 6976 7104 := wjoin (b:=7040) vL109_110 vL110_111
private theorem vL107_111 : Within (fun k => wordL k == largeWord k) 6848 7104 := wjoin (b:=6976) vL107_109 vL109_111
private theorem vL111_112 : Within (fun k => wordL k == largeWord k) 7104 7168 := within (a:=7104) (n:=64) (by decide +kernel)
private theorem vL112_113 : Within (fun k => wordL k == largeWord k) 7168 7232 := within (a:=7168) (n:=64) (by decide +kernel)
private theorem vL111_113 : Within (fun k => wordL k == largeWord k) 7104 7232 := wjoin (b:=7168) vL111_112 vL112_113
private theorem vL113_114 : Within (fun k => wordL k == largeWord k) 7232 7296 := within (a:=7232) (n:=64) (by decide +kernel)
private theorem vL114_115 : Within (fun k => wordL k == largeWord k) 7296 7360 := within (a:=7296) (n:=64) (by decide +kernel)
private theorem vL113_115 : Within (fun k => wordL k == largeWord k) 7232 7360 := wjoin (b:=7296) vL113_114 vL114_115
private theorem vL111_115 : Within (fun k => wordL k == largeWord k) 7104 7360 := wjoin (b:=7232) vL111_113 vL113_115
private theorem vL107_115 : Within (fun k => wordL k == largeWord k) 6848 7360 := wjoin (b:=7104) vL107_111 vL111_115
private theorem vL115_116 : Within (fun k => wordL k == largeWord k) 7360 7424 := within (a:=7360) (n:=64) (by decide +kernel)
private theorem vL116_117 : Within (fun k => wordL k == largeWord k) 7424 7488 := within (a:=7424) (n:=64) (by decide +kernel)
private theorem vL115_117 : Within (fun k => wordL k == largeWord k) 7360 7488 := wjoin (b:=7424) vL115_116 vL116_117
private theorem vL117_118 : Within (fun k => wordL k == largeWord k) 7488 7552 := within (a:=7488) (n:=64) (by decide +kernel)
private theorem vL118_119 : Within (fun k => wordL k == largeWord k) 7552 7616 := within (a:=7552) (n:=64) (by decide +kernel)
private theorem vL117_119 : Within (fun k => wordL k == largeWord k) 7488 7616 := wjoin (b:=7552) vL117_118 vL118_119
private theorem vL115_119 : Within (fun k => wordL k == largeWord k) 7360 7616 := wjoin (b:=7488) vL115_117 vL117_119
private theorem vL119_120 : Within (fun k => wordL k == largeWord k) 7616 7680 := within (a:=7616) (n:=64) (by decide +kernel)
private theorem vL120_121 : Within (fun k => wordL k == largeWord k) 7680 7744 := within (a:=7680) (n:=64) (by decide +kernel)
private theorem vL119_121 : Within (fun k => wordL k == largeWord k) 7616 7744 := wjoin (b:=7680) vL119_120 vL120_121
private theorem vL121_122 : Within (fun k => wordL k == largeWord k) 7744 7808 := within (a:=7744) (n:=64) (by decide +kernel)
private theorem vL122_123 : Within (fun k => wordL k == largeWord k) 7808 7813 := within (a:=7808) (n:=5) (by decide +kernel)
private theorem vL121_123 : Within (fun k => wordL k == largeWord k) 7744 7813 := wjoin (b:=7808) vL121_122 vL122_123
private theorem vL119_123 : Within (fun k => wordL k == largeWord k) 7616 7813 := wjoin (b:=7744) vL119_121 vL121_123
private theorem vL115_123 : Within (fun k => wordL k == largeWord k) 7360 7813 := wjoin (b:=7616) vL115_119 vL119_123
private theorem vL107_123 : Within (fun k => wordL k == largeWord k) 6848 7813 := wjoin (b:=7360) vL107_115 vL115_123
private theorem vL92_123 : Within (fun k => wordL k == largeWord k) 5888 7813 := wjoin (b:=6848) vL92_107 vL107_123
private theorem vL61_123 : Within (fun k => wordL k == largeWord k) 3904 7813 := wjoin (b:=5888) vL61_92 vL92_123
private theorem vL0_123 : Within (fun k => wordL k == largeWord k) 0 7813 := wjoin (b:=3904) vL0_61 vL61_123
theorem wordL_eq (k : Nat) : wordL k=largeWord k := by
  by_cases lo : k < 7813
  · exact eq_of_beq (vL0_123 k (Nat.zero_le _) lo)
  · simp only [wordL,ite_eq_right lo]
end ButheNumeric.Fast
