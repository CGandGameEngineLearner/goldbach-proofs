import DiagonalCheck
namespace ButheAnchor.Seven.DiagPilot16384
private theorem b16384_0_1 : rowSum 61035156 16384 7812 1 128=(-20255) := run_cert (by decide +kernel)
private theorem b16384_1_2 : rowSum 61035156 16384 7812 129 128=305870 := run_cert (by decide +kernel)
private theorem b16384_2_3 : rowSum 61035156 16384 7812 257 128=(-257844) := run_cert (by decide +kernel)
private theorem b16384_1_3 : rowSum 61035156 16384 7812 129 256=48026 := row_join (v:=61035156) (i:=16384) (s:=7812) (a:=129) (n:=128) (m:=128) (l:=305870) (r:=(-257844)) b16384_1_2 b16384_2_3
private theorem b16384_0_3 : rowSum 61035156 16384 7812 1 384=27771 := row_join (v:=61035156) (i:=16384) (s:=7812) (a:=1) (n:=128) (m:=256) (l:=(-20255)) (r:=48026) b16384_0_1 b16384_1_3
private theorem b16384_3_4 : rowSum 61035156 16384 7812 385 128=(-276314) := run_cert (by decide +kernel)
private theorem b16384_4_5 : rowSum 61035156 16384 7812 513 128=390928 := run_cert (by decide +kernel)
private theorem b16384_3_5 : rowSum 61035156 16384 7812 385 256=114614 := row_join (v:=61035156) (i:=16384) (s:=7812) (a:=385) (n:=128) (m:=128) (l:=(-276314)) (r:=390928) b16384_3_4 b16384_4_5
private theorem b16384_5_6 : rowSum 61035156 16384 7812 641 128=(-149955) := run_cert (by decide +kernel)
private theorem b16384_6_7 : rowSum 61035156 16384 7812 769 128=141432 := run_cert (by decide +kernel)
private theorem b16384_5_7 : rowSum 61035156 16384 7812 641 256=(-8523) := row_join (v:=61035156) (i:=16384) (s:=7812) (a:=641) (n:=128) (m:=128) (l:=(-149955)) (r:=141432) b16384_5_6 b16384_6_7
private theorem b16384_3_7 : rowSum 61035156 16384 7812 385 512=106091 := row_join (v:=61035156) (i:=16384) (s:=7812) (a:=385) (n:=256) (m:=256) (l:=114614) (r:=(-8523)) b16384_3_5 b16384_5_7
private theorem b16384_0_7 : rowSum 61035156 16384 7812 1 896=133862 := row_join (v:=61035156) (i:=16384) (s:=7812) (a:=1) (n:=384) (m:=512) (l:=27771) (r:=106091) b16384_0_3 b16384_3_7
private theorem b16384_7_8 : rowSum 61035156 16384 7812 897 128=(-196758) := run_cert (by decide +kernel)
private theorem b16384_8_9 : rowSum 61035156 16384 7812 1025 128=(-121827) := run_cert (by decide +kernel)
private theorem b16384_7_9 : rowSum 61035156 16384 7812 897 256=(-318585) := row_join (v:=61035156) (i:=16384) (s:=7812) (a:=897) (n:=128) (m:=128) (l:=(-196758)) (r:=(-121827)) b16384_7_8 b16384_8_9
private theorem b16384_9_10 : rowSum 61035156 16384 7812 1153 128=260549 := run_cert (by decide +kernel)
private theorem b16384_10_11 : rowSum 61035156 16384 7812 1281 128=370064 := run_cert (by decide +kernel)
private theorem b16384_9_11 : rowSum 61035156 16384 7812 1153 256=630613 := row_join (v:=61035156) (i:=16384) (s:=7812) (a:=1153) (n:=128) (m:=128) (l:=260549) (r:=370064) b16384_9_10 b16384_10_11
private theorem b16384_7_11 : rowSum 61035156 16384 7812 897 512=312028 := row_join (v:=61035156) (i:=16384) (s:=7812) (a:=897) (n:=256) (m:=256) (l:=(-318585)) (r:=630613) b16384_7_9 b16384_9_11
private theorem b16384_11_12 : rowSum 61035156 16384 7812 1409 128=(-377663) := run_cert (by decide +kernel)
private theorem b16384_12_13 : rowSum 61035156 16384 7812 1537 128=(-310247) := run_cert (by decide +kernel)
private theorem b16384_11_13 : rowSum 61035156 16384 7812 1409 256=(-687910) := row_join (v:=61035156) (i:=16384) (s:=7812) (a:=1409) (n:=128) (m:=128) (l:=(-377663)) (r:=(-310247)) b16384_11_12 b16384_12_13
private theorem b16384_13_14 : rowSum 61035156 16384 7812 1665 128=26893 := run_cert (by decide +kernel)
private theorem b16384_14_15 : rowSum 61035156 16384 7812 1793 128=160770 := run_cert (by decide +kernel)
private theorem b16384_13_15 : rowSum 61035156 16384 7812 1665 256=187663 := row_join (v:=61035156) (i:=16384) (s:=7812) (a:=1665) (n:=128) (m:=128) (l:=26893) (r:=160770) b16384_13_14 b16384_14_15
private theorem b16384_11_15 : rowSum 61035156 16384 7812 1409 512=(-500247) := row_join (v:=61035156) (i:=16384) (s:=7812) (a:=1409) (n:=256) (m:=256) (l:=(-687910)) (r:=187663) b16384_11_13 b16384_13_15
private theorem b16384_7_15 : rowSum 61035156 16384 7812 897 1024=(-188219) := row_join (v:=61035156) (i:=16384) (s:=7812) (a:=897) (n:=512) (m:=512) (l:=312028) (r:=(-500247)) b16384_7_11 b16384_11_15
private theorem b16384_0_15 : rowSum 61035156 16384 7812 1 1920=(-54357) := row_join (v:=61035156) (i:=16384) (s:=7812) (a:=1) (n:=896) (m:=1024) (l:=133862) (r:=(-188219)) b16384_0_7 b16384_7_15
private theorem b16384_15_16 : rowSum 61035156 16384 7812 1921 128=259584 := run_cert (by decide +kernel)
private theorem b16384_16_17 : rowSum 61035156 16384 7812 2049 128=(-110194) := run_cert (by decide +kernel)
private theorem b16384_15_17 : rowSum 61035156 16384 7812 1921 256=149390 := row_join (v:=61035156) (i:=16384) (s:=7812) (a:=1921) (n:=128) (m:=128) (l:=259584) (r:=(-110194)) b16384_15_16 b16384_16_17
private theorem b16384_17_18 : rowSum 61035156 16384 7812 2177 128=(-67776) := run_cert (by decide +kernel)
private theorem b16384_18_19 : rowSum 61035156 16384 7812 2305 128=(-195362) := run_cert (by decide +kernel)
private theorem b16384_17_19 : rowSum 61035156 16384 7812 2177 256=(-263138) := row_join (v:=61035156) (i:=16384) (s:=7812) (a:=2177) (n:=128) (m:=128) (l:=(-67776)) (r:=(-195362)) b16384_17_18 b16384_18_19
private theorem b16384_15_19 : rowSum 61035156 16384 7812 1921 512=(-113748) := row_join (v:=61035156) (i:=16384) (s:=7812) (a:=1921) (n:=256) (m:=256) (l:=149390) (r:=(-263138)) b16384_15_17 b16384_17_19
private theorem b16384_19_20 : rowSum 61035156 16384 7812 2433 128=132105 := run_cert (by decide +kernel)
private theorem b16384_20_21 : rowSum 61035156 16384 7812 2561 128=98081 := run_cert (by decide +kernel)
private theorem b16384_19_21 : rowSum 61035156 16384 7812 2433 256=230186 := row_join (v:=61035156) (i:=16384) (s:=7812) (a:=2433) (n:=128) (m:=128) (l:=132105) (r:=98081) b16384_19_20 b16384_20_21
private theorem b16384_21_22 : rowSum 61035156 16384 7812 2689 128=(-321996) := run_cert (by decide +kernel)
private theorem b16384_22_23 : rowSum 61035156 16384 7812 2817 128=82823 := run_cert (by decide +kernel)
private theorem b16384_21_23 : rowSum 61035156 16384 7812 2689 256=(-239173) := row_join (v:=61035156) (i:=16384) (s:=7812) (a:=2689) (n:=128) (m:=128) (l:=(-321996)) (r:=82823) b16384_21_22 b16384_22_23
private theorem b16384_19_23 : rowSum 61035156 16384 7812 2433 512=(-8987) := row_join (v:=61035156) (i:=16384) (s:=7812) (a:=2433) (n:=256) (m:=256) (l:=230186) (r:=(-239173)) b16384_19_21 b16384_21_23
private theorem b16384_15_23 : rowSum 61035156 16384 7812 1921 1024=(-122735) := row_join (v:=61035156) (i:=16384) (s:=7812) (a:=1921) (n:=512) (m:=512) (l:=(-113748)) (r:=(-8987)) b16384_15_19 b16384_19_23
private theorem b16384_23_24 : rowSum 61035156 16384 7812 2945 128=153868 := run_cert (by decide +kernel)
private theorem b16384_24_25 : rowSum 61035156 16384 7812 3073 128=168977 := run_cert (by decide +kernel)
private theorem b16384_23_25 : rowSum 61035156 16384 7812 2945 256=322845 := row_join (v:=61035156) (i:=16384) (s:=7812) (a:=2945) (n:=128) (m:=128) (l:=153868) (r:=168977) b16384_23_24 b16384_24_25
private theorem b16384_25_26 : rowSum 61035156 16384 7812 3201 128=98862 := run_cert (by decide +kernel)
private theorem b16384_26_27 : rowSum 61035156 16384 7812 3329 128=(-53685) := run_cert (by decide +kernel)
private theorem b16384_25_27 : rowSum 61035156 16384 7812 3201 256=45177 := row_join (v:=61035156) (i:=16384) (s:=7812) (a:=3201) (n:=128) (m:=128) (l:=98862) (r:=(-53685)) b16384_25_26 b16384_26_27
private theorem b16384_23_27 : rowSum 61035156 16384 7812 2945 512=368022 := row_join (v:=61035156) (i:=16384) (s:=7812) (a:=2945) (n:=256) (m:=256) (l:=322845) (r:=45177) b16384_23_25 b16384_25_27
private theorem b16384_27_28 : rowSum 61035156 16384 7812 3457 128=(-116986) := run_cert (by decide +kernel)
private theorem b16384_28_29 : rowSum 61035156 16384 7812 3585 128=(-93201) := run_cert (by decide +kernel)
private theorem b16384_27_29 : rowSum 61035156 16384 7812 3457 256=(-210187) := row_join (v:=61035156) (i:=16384) (s:=7812) (a:=3457) (n:=128) (m:=128) (l:=(-116986)) (r:=(-93201)) b16384_27_28 b16384_28_29
private theorem b16384_29_30 : rowSum 61035156 16384 7812 3713 128=(-4092) := run_cert (by decide +kernel)
private theorem b16384_30_31 : rowSum 61035156 16384 7812 3841 128=(-64942) := run_cert (by decide +kernel)
private theorem b16384_29_31 : rowSum 61035156 16384 7812 3713 256=(-69034) := row_join (v:=61035156) (i:=16384) (s:=7812) (a:=3713) (n:=128) (m:=128) (l:=(-4092)) (r:=(-64942)) b16384_29_30 b16384_30_31
private theorem b16384_27_31 : rowSum 61035156 16384 7812 3457 512=(-279221) := row_join (v:=61035156) (i:=16384) (s:=7812) (a:=3457) (n:=256) (m:=256) (l:=(-210187)) (r:=(-69034)) b16384_27_29 b16384_29_31
private theorem b16384_23_31 : rowSum 61035156 16384 7812 2945 1024=88801 := row_join (v:=61035156) (i:=16384) (s:=7812) (a:=2945) (n:=512) (m:=512) (l:=368022) (r:=(-279221)) b16384_23_27 b16384_27_31
private theorem b16384_15_31 : rowSum 61035156 16384 7812 1921 2048=(-33934) := row_join (v:=61035156) (i:=16384) (s:=7812) (a:=1921) (n:=1024) (m:=1024) (l:=(-122735)) (r:=88801) b16384_15_23 b16384_23_31
private theorem b16384_0_31 : rowSum 61035156 16384 7812 1 3968=(-88291) := row_join (v:=61035156) (i:=16384) (s:=7812) (a:=1) (n:=1920) (m:=2048) (l:=(-54357)) (r:=(-33934)) b16384_0_15 b16384_15_31
private theorem b16384_31_32 : rowSum 61035156 16384 7812 3969 128=(-27758) := run_cert (by decide +kernel)
private theorem b16384_32_33 : rowSum 61035156 16384 7812 4097 128=55720 := run_cert (by decide +kernel)
private theorem b16384_33_34 : rowSum 61035156 16384 7812 4225 128=14332 := run_cert (by decide +kernel)
private theorem b16384_32_34 : rowSum 61035156 16384 7812 4097 256=70052 := row_join (v:=61035156) (i:=16384) (s:=7812) (a:=4097) (n:=128) (m:=128) (l:=55720) (r:=14332) b16384_32_33 b16384_33_34
private theorem b16384_31_34 : rowSum 61035156 16384 7812 3969 384=42294 := row_join (v:=61035156) (i:=16384) (s:=7812) (a:=3969) (n:=128) (m:=256) (l:=(-27758)) (r:=70052) b16384_31_32 b16384_32_34
private theorem b16384_34_35 : rowSum 61035156 16384 7812 4353 128=29599 := run_cert (by decide +kernel)
private theorem b16384_35_36 : rowSum 61035156 16384 7812 4481 128=21179 := run_cert (by decide +kernel)
private theorem b16384_34_36 : rowSum 61035156 16384 7812 4353 256=50778 := row_join (v:=61035156) (i:=16384) (s:=7812) (a:=4353) (n:=128) (m:=128) (l:=29599) (r:=21179) b16384_34_35 b16384_35_36
private theorem b16384_36_37 : rowSum 61035156 16384 7812 4609 128=(-6797) := run_cert (by decide +kernel)
private theorem b16384_37_38 : rowSum 61035156 16384 7812 4737 128=103497 := run_cert (by decide +kernel)
private theorem b16384_36_38 : rowSum 61035156 16384 7812 4609 256=96700 := row_join (v:=61035156) (i:=16384) (s:=7812) (a:=4609) (n:=128) (m:=128) (l:=(-6797)) (r:=103497) b16384_36_37 b16384_37_38
private theorem b16384_34_38 : rowSum 61035156 16384 7812 4353 512=147478 := row_join (v:=61035156) (i:=16384) (s:=7812) (a:=4353) (n:=256) (m:=256) (l:=50778) (r:=96700) b16384_34_36 b16384_36_38
private theorem b16384_31_38 : rowSum 61035156 16384 7812 3969 896=189772 := row_join (v:=61035156) (i:=16384) (s:=7812) (a:=3969) (n:=384) (m:=512) (l:=42294) (r:=147478) b16384_31_34 b16384_34_38
private theorem b16384_38_39 : rowSum 61035156 16384 7812 4865 128=(-70447) := run_cert (by decide +kernel)
private theorem b16384_39_40 : rowSum 61035156 16384 7812 4993 128=(-19976) := run_cert (by decide +kernel)
private theorem b16384_38_40 : rowSum 61035156 16384 7812 4865 256=(-90423) := row_join (v:=61035156) (i:=16384) (s:=7812) (a:=4865) (n:=128) (m:=128) (l:=(-70447)) (r:=(-19976)) b16384_38_39 b16384_39_40
private theorem b16384_40_41 : rowSum 61035156 16384 7812 5121 128=3553 := run_cert (by decide +kernel)
private theorem b16384_41_42 : rowSum 61035156 16384 7812 5249 128=44612 := run_cert (by decide +kernel)
private theorem b16384_40_42 : rowSum 61035156 16384 7812 5121 256=48165 := row_join (v:=61035156) (i:=16384) (s:=7812) (a:=5121) (n:=128) (m:=128) (l:=3553) (r:=44612) b16384_40_41 b16384_41_42
private theorem b16384_38_42 : rowSum 61035156 16384 7812 4865 512=(-42258) := row_join (v:=61035156) (i:=16384) (s:=7812) (a:=4865) (n:=256) (m:=256) (l:=(-90423)) (r:=48165) b16384_38_40 b16384_40_42
private theorem b16384_42_43 : rowSum 61035156 16384 7812 5377 128=(-6991) := run_cert (by decide +kernel)
private theorem b16384_43_44 : rowSum 61035156 16384 7812 5505 128=14080 := run_cert (by decide +kernel)
private theorem b16384_42_44 : rowSum 61035156 16384 7812 5377 256=7089 := row_join (v:=61035156) (i:=16384) (s:=7812) (a:=5377) (n:=128) (m:=128) (l:=(-6991)) (r:=14080) b16384_42_43 b16384_43_44
private theorem b16384_44_45 : rowSum 61035156 16384 7812 5633 128=(-25924) := run_cert (by decide +kernel)
private theorem b16384_45_46 : rowSum 61035156 16384 7812 5761 128=(-42153) := run_cert (by decide +kernel)
private theorem b16384_44_46 : rowSum 61035156 16384 7812 5633 256=(-68077) := row_join (v:=61035156) (i:=16384) (s:=7812) (a:=5633) (n:=128) (m:=128) (l:=(-25924)) (r:=(-42153)) b16384_44_45 b16384_45_46
private theorem b16384_42_46 : rowSum 61035156 16384 7812 5377 512=(-60988) := row_join (v:=61035156) (i:=16384) (s:=7812) (a:=5377) (n:=256) (m:=256) (l:=7089) (r:=(-68077)) b16384_42_44 b16384_44_46
private theorem b16384_38_46 : rowSum 61035156 16384 7812 4865 1024=(-103246) := row_join (v:=61035156) (i:=16384) (s:=7812) (a:=4865) (n:=512) (m:=512) (l:=(-42258)) (r:=(-60988)) b16384_38_42 b16384_42_46
private theorem b16384_31_46 : rowSum 61035156 16384 7812 3969 1920=86526 := row_join (v:=61035156) (i:=16384) (s:=7812) (a:=3969) (n:=896) (m:=1024) (l:=189772) (r:=(-103246)) b16384_31_38 b16384_38_46
private theorem b16384_46_47 : rowSum 61035156 16384 7812 5889 128=16565 := run_cert (by decide +kernel)
private theorem b16384_47_48 : rowSum 61035156 16384 7812 6017 128=(-13271) := run_cert (by decide +kernel)
private theorem b16384_46_48 : rowSum 61035156 16384 7812 5889 256=3294 := row_join (v:=61035156) (i:=16384) (s:=7812) (a:=5889) (n:=128) (m:=128) (l:=16565) (r:=(-13271)) b16384_46_47 b16384_47_48
private theorem b16384_48_49 : rowSum 61035156 16384 7812 6145 128=(-16224) := run_cert (by decide +kernel)
private theorem b16384_49_50 : rowSum 61035156 16384 7812 6273 128=(-26377) := run_cert (by decide +kernel)
private theorem b16384_48_50 : rowSum 61035156 16384 7812 6145 256=(-42601) := row_join (v:=61035156) (i:=16384) (s:=7812) (a:=6145) (n:=128) (m:=128) (l:=(-16224)) (r:=(-26377)) b16384_48_49 b16384_49_50
private theorem b16384_46_50 : rowSum 61035156 16384 7812 5889 512=(-39307) := row_join (v:=61035156) (i:=16384) (s:=7812) (a:=5889) (n:=256) (m:=256) (l:=3294) (r:=(-42601)) b16384_46_48 b16384_48_50
private theorem b16384_50_51 : rowSum 61035156 16384 7812 6401 128=19896 := run_cert (by decide +kernel)
private theorem b16384_51_52 : rowSum 61035156 16384 7812 6529 128=(-3734) := run_cert (by decide +kernel)
private theorem b16384_50_52 : rowSum 61035156 16384 7812 6401 256=16162 := row_join (v:=61035156) (i:=16384) (s:=7812) (a:=6401) (n:=128) (m:=128) (l:=19896) (r:=(-3734)) b16384_50_51 b16384_51_52
private theorem b16384_52_53 : rowSum 61035156 16384 7812 6657 128=(-2342) := run_cert (by decide +kernel)
private theorem b16384_53_54 : rowSum 61035156 16384 7812 6785 128=(-2513) := run_cert (by decide +kernel)
private theorem b16384_52_54 : rowSum 61035156 16384 7812 6657 256=(-4855) := row_join (v:=61035156) (i:=16384) (s:=7812) (a:=6657) (n:=128) (m:=128) (l:=(-2342)) (r:=(-2513)) b16384_52_53 b16384_53_54
private theorem b16384_50_54 : rowSum 61035156 16384 7812 6401 512=11307 := row_join (v:=61035156) (i:=16384) (s:=7812) (a:=6401) (n:=256) (m:=256) (l:=16162) (r:=(-4855)) b16384_50_52 b16384_52_54
private theorem b16384_46_54 : rowSum 61035156 16384 7812 5889 1024=(-28000) := row_join (v:=61035156) (i:=16384) (s:=7812) (a:=5889) (n:=512) (m:=512) (l:=(-39307)) (r:=11307) b16384_46_50 b16384_50_54
private theorem b16384_54_55 : rowSum 61035156 16384 7812 6913 128=(-2814) := run_cert (by decide +kernel)
private theorem b16384_55_56 : rowSum 61035156 16384 7812 7041 128=20559 := run_cert (by decide +kernel)
private theorem b16384_54_56 : rowSum 61035156 16384 7812 6913 256=17745 := row_join (v:=61035156) (i:=16384) (s:=7812) (a:=6913) (n:=128) (m:=128) (l:=(-2814)) (r:=20559) b16384_54_55 b16384_55_56
private theorem b16384_56_57 : rowSum 61035156 16384 7812 7169 128=9511 := run_cert (by decide +kernel)
private theorem b16384_57_58 : rowSum 61035156 16384 7812 7297 128=4101 := run_cert (by decide +kernel)
private theorem b16384_56_58 : rowSum 61035156 16384 7812 7169 256=13612 := row_join (v:=61035156) (i:=16384) (s:=7812) (a:=7169) (n:=128) (m:=128) (l:=9511) (r:=4101) b16384_56_57 b16384_57_58
private theorem b16384_54_58 : rowSum 61035156 16384 7812 6913 512=31357 := row_join (v:=61035156) (i:=16384) (s:=7812) (a:=6913) (n:=256) (m:=256) (l:=17745) (r:=13612) b16384_54_56 b16384_56_58
private theorem b16384_58_59 : rowSum 61035156 16384 7812 7425 128=714 := run_cert (by decide +kernel)
private theorem b16384_59_60 : rowSum 61035156 16384 7812 7553 128=(-1397) := run_cert (by decide +kernel)
private theorem b16384_58_60 : rowSum 61035156 16384 7812 7425 256=(-683) := row_join (v:=61035156) (i:=16384) (s:=7812) (a:=7425) (n:=128) (m:=128) (l:=714) (r:=(-1397)) b16384_58_59 b16384_59_60
private theorem b16384_60_61 : rowSum 61035156 16384 7812 7681 128=(-906) := run_cert (by decide +kernel)
private theorem b16384_61_62 : rowSum 61035156 16384 7812 7809 4=(-2) := run_cert (by decide +kernel)
private theorem b16384_60_62 : rowSum 61035156 16384 7812 7681 132=(-908) := row_join (v:=61035156) (i:=16384) (s:=7812) (a:=7681) (n:=128) (m:=4) (l:=(-906)) (r:=(-2)) b16384_60_61 b16384_61_62
private theorem b16384_58_62 : rowSum 61035156 16384 7812 7425 388=(-1591) := row_join (v:=61035156) (i:=16384) (s:=7812) (a:=7425) (n:=256) (m:=132) (l:=(-683)) (r:=(-908)) b16384_58_60 b16384_60_62
private theorem b16384_54_62 : rowSum 61035156 16384 7812 6913 900=29766 := row_join (v:=61035156) (i:=16384) (s:=7812) (a:=6913) (n:=512) (m:=388) (l:=31357) (r:=(-1591)) b16384_54_58 b16384_58_62
private theorem b16384_46_62 : rowSum 61035156 16384 7812 5889 1924=1766 := row_join (v:=61035156) (i:=16384) (s:=7812) (a:=5889) (n:=1024) (m:=900) (l:=(-28000)) (r:=29766) b16384_46_54 b16384_54_62
private theorem b16384_31_62 : rowSum 61035156 16384 7812 3969 3844=88292 := row_join (v:=61035156) (i:=16384) (s:=7812) (a:=3969) (n:=1920) (m:=1924) (l:=86526) (r:=1766) b16384_31_46 b16384_46_62
private theorem b16384_0_62 : rowSum 61035156 16384 7812 1 7812=1 := row_join (v:=61035156) (i:=16384) (s:=7812) (a:=1) (n:=3968) (m:=3844) (l:=(-88291)) (r:=88292) b16384_0_31 b16384_31_62
theorem r16384 : ValidRow 16384 := by
  have root : 7812 = (A/16384).sqrt := Nat.eq_sqrt.mpr (by decide +kernel)
  unfold ValidRow; rw [←root]; exact b16384_0_62
end ButheAnchor.Seven.DiagPilot16384
