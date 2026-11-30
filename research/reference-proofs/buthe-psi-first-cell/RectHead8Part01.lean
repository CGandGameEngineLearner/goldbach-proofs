module
public import RectOps
namespace ButheNumeric.Rect.RectHead8Part01
private theorem s0_1 : Sum (candidate 8) 32769 192 32888 := checked (by decide +kernel)
private theorem s1_2 : Sum (candidate 8) 32961 192 29622 := checked (by decide +kernel)
private theorem s0_2 : Sum (candidate 8) 32769 384 62510 := join (a:=32769) (n:=192) (m:=192) (z:=32888) (w:=29622) s0_1 s1_2
private theorem s2_3 : Sum (candidate 8) 33153 192 (-8664) := checked (by decide +kernel)
private theorem s3_4 : Sum (candidate 8) 33345 192 (-26473) := checked (by decide +kernel)
private theorem s4_5 : Sum (candidate 8) 33537 192 (-6757) := checked (by decide +kernel)
private theorem s3_5 : Sum (candidate 8) 33345 384 (-33230) := join (a:=33345) (n:=192) (m:=192) (z:=(-26473)) (w:=(-6757)) s3_4 s4_5
private theorem s2_5 : Sum (candidate 8) 33153 576 (-41894) := join (a:=33153) (n:=192) (m:=384) (z:=(-8664)) (w:=(-33230)) s2_3 s3_5
private theorem s0_5 : Sum (candidate 8) 32769 960 20616 := join (a:=32769) (n:=384) (m:=576) (z:=62510) (w:=(-41894)) s0_2 s2_5
private theorem s5_6 : Sum (candidate 8) 33729 192 2856 := checked (by decide +kernel)
private theorem s6_7 : Sum (candidate 8) 33921 192 21939 := checked (by decide +kernel)
private theorem s5_7 : Sum (candidate 8) 33729 384 24795 := join (a:=33729) (n:=192) (m:=192) (z:=2856) (w:=21939) s5_6 s6_7
private theorem s7_8 : Sum (candidate 8) 34113 192 30293 := checked (by decide +kernel)
private theorem s8_9 : Sum (candidate 8) 34305 192 (-2126) := checked (by decide +kernel)
private theorem s9_10 : Sum (candidate 8) 34497 192 14735 := checked (by decide +kernel)
private theorem s8_10 : Sum (candidate 8) 34305 384 12609 := join (a:=34305) (n:=192) (m:=192) (z:=(-2126)) (w:=14735) s8_9 s9_10
private theorem s7_10 : Sum (candidate 8) 34113 576 42902 := join (a:=34113) (n:=192) (m:=384) (z:=30293) (w:=12609) s7_8 s8_10
private theorem s5_10 : Sum (candidate 8) 33729 960 67697 := join (a:=33729) (n:=384) (m:=576) (z:=24795) (w:=42902) s5_7 s7_10
private theorem s0_10 : Sum (candidate 8) 32769 1920 88313 := join (a:=32769) (n:=960) (m:=960) (z:=20616) (w:=67697) s0_5 s5_10
private theorem s10_11 : Sum (candidate 8) 34689 192 33770 := checked (by decide +kernel)
private theorem s11_12 : Sum (candidate 8) 34881 192 39579 := checked (by decide +kernel)
private theorem s10_12 : Sum (candidate 8) 34689 384 73349 := join (a:=34689) (n:=192) (m:=192) (z:=33770) (w:=39579) s10_11 s11_12
private theorem s12_13 : Sum (candidate 8) 35073 192 39262 := checked (by decide +kernel)
private theorem s13_14 : Sum (candidate 8) 35265 192 2073 := checked (by decide +kernel)
private theorem s14_15 : Sum (candidate 8) 35457 192 (-15619) := checked (by decide +kernel)
private theorem s13_15 : Sum (candidate 8) 35265 384 (-13546) := join (a:=35265) (n:=192) (m:=192) (z:=2073) (w:=(-15619)) s13_14 s14_15
private theorem s12_15 : Sum (candidate 8) 35073 576 25716 := join (a:=35073) (n:=192) (m:=384) (z:=39262) (w:=(-13546)) s12_13 s13_15
private theorem s10_15 : Sum (candidate 8) 34689 960 99065 := join (a:=34689) (n:=384) (m:=576) (z:=73349) (w:=25716) s10_12 s12_15
private theorem s15_16 : Sum (candidate 8) 35649 192 (-31748) := checked (by decide +kernel)
private theorem s16_17 : Sum (candidate 8) 35841 192 (-76344) := checked (by decide +kernel)
private theorem s17_18 : Sum (candidate 8) 36033 192 (-97297) := checked (by decide +kernel)
private theorem s16_18 : Sum (candidate 8) 35841 384 (-173641) := join (a:=35841) (n:=192) (m:=192) (z:=(-76344)) (w:=(-97297)) s16_17 s17_18
private theorem s15_18 : Sum (candidate 8) 35649 576 (-205389) := join (a:=35649) (n:=192) (m:=384) (z:=(-31748)) (w:=(-173641)) s15_16 s16_18
private theorem s18_19 : Sum (candidate 8) 36225 192 (-92971) := checked (by decide +kernel)
private theorem s19_20 : Sum (candidate 8) 36417 192 (-71243) := checked (by decide +kernel)
private theorem s20_21 : Sum (candidate 8) 36609 192 (-57190) := checked (by decide +kernel)
private theorem s19_21 : Sum (candidate 8) 36417 384 (-128433) := join (a:=36417) (n:=192) (m:=192) (z:=(-71243)) (w:=(-57190)) s19_20 s20_21
private theorem s18_21 : Sum (candidate 8) 36225 576 (-221404) := join (a:=36225) (n:=192) (m:=384) (z:=(-92971)) (w:=(-128433)) s18_19 s19_21
private theorem s15_21 : Sum (candidate 8) 35649 1152 (-426793) := join (a:=35649) (n:=576) (m:=576) (z:=(-205389)) (w:=(-221404)) s15_18 s18_21
private theorem s10_21 : Sum (candidate 8) 34689 2112 (-327728) := join (a:=34689) (n:=960) (m:=1152) (z:=99065) (w:=(-426793)) s10_15 s15_21
private theorem s0_21 : Sum (candidate 8) 32769 4032 (-239415) := join (a:=32769) (n:=1920) (m:=2112) (z:=88313) (w:=(-327728)) s0_10 s10_21
private theorem s21_22 : Sum (candidate 8) 36801 192 (-69392) := checked (by decide +kernel)
private theorem s22_23 : Sum (candidate 8) 36993 192 (-51985) := checked (by decide +kernel)
private theorem s21_23 : Sum (candidate 8) 36801 384 (-121377) := join (a:=36801) (n:=192) (m:=192) (z:=(-69392)) (w:=(-51985)) s21_22 s22_23
private theorem s23_24 : Sum (candidate 8) 37185 192 (-57408) := checked (by decide +kernel)
private theorem s24_25 : Sum (candidate 8) 37377 192 (-71478) := checked (by decide +kernel)
private theorem s25_26 : Sum (candidate 8) 37569 192 (-89583) := checked (by decide +kernel)
private theorem s24_26 : Sum (candidate 8) 37377 384 (-161061) := join (a:=37377) (n:=192) (m:=192) (z:=(-71478)) (w:=(-89583)) s24_25 s25_26
private theorem s23_26 : Sum (candidate 8) 37185 576 (-218469) := join (a:=37185) (n:=192) (m:=384) (z:=(-57408)) (w:=(-161061)) s23_24 s24_26
private theorem s21_26 : Sum (candidate 8) 36801 960 (-339846) := join (a:=36801) (n:=384) (m:=576) (z:=(-121377)) (w:=(-218469)) s21_23 s23_26
private theorem s26_27 : Sum (candidate 8) 37761 192 (-109047) := checked (by decide +kernel)
private theorem s27_28 : Sum (candidate 8) 37953 192 (-113610) := checked (by decide +kernel)
private theorem s26_28 : Sum (candidate 8) 37761 384 (-222657) := join (a:=37761) (n:=192) (m:=192) (z:=(-109047)) (w:=(-113610)) s26_27 s27_28
private theorem s28_29 : Sum (candidate 8) 38145 192 (-110655) := checked (by decide +kernel)
private theorem s29_30 : Sum (candidate 8) 38337 192 (-119691) := checked (by decide +kernel)
private theorem s30_31 : Sum (candidate 8) 38529 192 (-122405) := checked (by decide +kernel)
private theorem s29_31 : Sum (candidate 8) 38337 384 (-242096) := join (a:=38337) (n:=192) (m:=192) (z:=(-119691)) (w:=(-122405)) s29_30 s30_31
private theorem s28_31 : Sum (candidate 8) 38145 576 (-352751) := join (a:=38145) (n:=192) (m:=384) (z:=(-110655)) (w:=(-242096)) s28_29 s29_31
private theorem s26_31 : Sum (candidate 8) 37761 960 (-575408) := join (a:=37761) (n:=384) (m:=576) (z:=(-222657)) (w:=(-352751)) s26_28 s28_31
private theorem s21_31 : Sum (candidate 8) 36801 1920 (-915254) := join (a:=36801) (n:=960) (m:=960) (z:=(-339846)) (w:=(-575408)) s21_26 s26_31
private theorem s31_32 : Sum (candidate 8) 38721 192 (-113191) := checked (by decide +kernel)
private theorem s32_33 : Sum (candidate 8) 38913 192 (-91843) := checked (by decide +kernel)
private theorem s31_33 : Sum (candidate 8) 38721 384 (-205034) := join (a:=38721) (n:=192) (m:=192) (z:=(-113191)) (w:=(-91843)) s31_32 s32_33
private theorem s33_34 : Sum (candidate 8) 39105 192 (-56200) := checked (by decide +kernel)
private theorem s34_35 : Sum (candidate 8) 39297 192 (-41086) := checked (by decide +kernel)
private theorem s35_36 : Sum (candidate 8) 39489 192 (-20170) := checked (by decide +kernel)
private theorem s34_36 : Sum (candidate 8) 39297 384 (-61256) := join (a:=39297) (n:=192) (m:=192) (z:=(-41086)) (w:=(-20170)) s34_35 s35_36
private theorem s33_36 : Sum (candidate 8) 39105 576 (-117456) := join (a:=39105) (n:=192) (m:=384) (z:=(-56200)) (w:=(-61256)) s33_34 s34_36
private theorem s31_36 : Sum (candidate 8) 38721 960 (-322490) := join (a:=38721) (n:=384) (m:=576) (z:=(-205034)) (w:=(-117456)) s31_33 s33_36
private theorem s36_37 : Sum (candidate 8) 39681 192 (-7318) := checked (by decide +kernel)
private theorem s37_38 : Sum (candidate 8) 39873 192 8292 := checked (by decide +kernel)
private theorem s38_39 : Sum (candidate 8) 40065 192 23648 := checked (by decide +kernel)
private theorem s37_39 : Sum (candidate 8) 39873 384 31940 := join (a:=39873) (n:=192) (m:=192) (z:=8292) (w:=23648) s37_38 s38_39
private theorem s36_39 : Sum (candidate 8) 39681 576 24622 := join (a:=39681) (n:=192) (m:=384) (z:=(-7318)) (w:=31940) s36_37 s37_39
private theorem s39_40 : Sum (candidate 8) 40257 192 36777 := checked (by decide +kernel)
private theorem s40_41 : Sum (candidate 8) 40449 192 44862 := checked (by decide +kernel)
private theorem s41_42 : Sum (candidate 8) 40641 192 67949 := checked (by decide +kernel)
private theorem s40_42 : Sum (candidate 8) 40449 384 112811 := join (a:=40449) (n:=192) (m:=192) (z:=44862) (w:=67949) s40_41 s41_42
private theorem s39_42 : Sum (candidate 8) 40257 576 149588 := join (a:=40257) (n:=192) (m:=384) (z:=36777) (w:=112811) s39_40 s40_42
private theorem s36_42 : Sum (candidate 8) 39681 1152 174210 := join (a:=39681) (n:=576) (m:=576) (z:=24622) (w:=149588) s36_39 s39_42
private theorem s31_42 : Sum (candidate 8) 38721 2112 (-148280) := join (a:=38721) (n:=960) (m:=1152) (z:=(-322490)) (w:=174210) s31_36 s36_42
private theorem s21_42 : Sum (candidate 8) 36801 4032 (-1063534) := join (a:=36801) (n:=1920) (m:=2112) (z:=(-915254)) (w:=(-148280)) s21_31 s31_42
private theorem s0_42 : Sum (candidate 8) 32769 8064 (-1302949) := join (a:=32769) (n:=4032) (m:=4032) (z:=(-239415)) (w:=(-1063534)) s0_21 s21_42
private theorem s42_43 : Sum (candidate 8) 40833 192 73006 := checked (by decide +kernel)
private theorem s43_44 : Sum (candidate 8) 41025 192 59915 := checked (by decide +kernel)
private theorem s42_44 : Sum (candidate 8) 40833 384 132921 := join (a:=40833) (n:=192) (m:=192) (z:=73006) (w:=59915) s42_43 s43_44
private theorem s44_45 : Sum (candidate 8) 41217 192 53155 := checked (by decide +kernel)
private theorem s45_46 : Sum (candidate 8) 41409 192 32393 := checked (by decide +kernel)
private theorem s46_47 : Sum (candidate 8) 41601 192 28543 := checked (by decide +kernel)
private theorem s45_47 : Sum (candidate 8) 41409 384 60936 := join (a:=41409) (n:=192) (m:=192) (z:=32393) (w:=28543) s45_46 s46_47
private theorem s44_47 : Sum (candidate 8) 41217 576 114091 := join (a:=41217) (n:=192) (m:=384) (z:=53155) (w:=60936) s44_45 s45_47
private theorem s42_47 : Sum (candidate 8) 40833 960 247012 := join (a:=40833) (n:=384) (m:=576) (z:=132921) (w:=114091) s42_44 s44_47
private theorem s47_48 : Sum (candidate 8) 41793 192 13070 := checked (by decide +kernel)
private theorem s48_49 : Sum (candidate 8) 41985 192 6290 := checked (by decide +kernel)
private theorem s47_49 : Sum (candidate 8) 41793 384 19360 := join (a:=41793) (n:=192) (m:=192) (z:=13070) (w:=6290) s47_48 s48_49
private theorem s49_50 : Sum (candidate 8) 42177 192 863 := checked (by decide +kernel)
private theorem s50_51 : Sum (candidate 8) 42369 192 2301 := checked (by decide +kernel)
private theorem s51_52 : Sum (candidate 8) 42561 192 5793 := checked (by decide +kernel)
private theorem s50_52 : Sum (candidate 8) 42369 384 8094 := join (a:=42369) (n:=192) (m:=192) (z:=2301) (w:=5793) s50_51 s51_52
private theorem s49_52 : Sum (candidate 8) 42177 576 8957 := join (a:=42177) (n:=192) (m:=384) (z:=863) (w:=8094) s49_50 s50_52
private theorem s47_52 : Sum (candidate 8) 41793 960 28317 := join (a:=41793) (n:=384) (m:=576) (z:=19360) (w:=8957) s47_49 s49_52
private theorem s42_52 : Sum (candidate 8) 40833 1920 275329 := join (a:=40833) (n:=960) (m:=960) (z:=247012) (w:=28317) s42_47 s47_52
private theorem s52_53 : Sum (candidate 8) 42753 192 2086 := checked (by decide +kernel)
private theorem s53_54 : Sum (candidate 8) 42945 192 (-13979) := checked (by decide +kernel)
private theorem s52_54 : Sum (candidate 8) 42753 384 (-11893) := join (a:=42753) (n:=192) (m:=192) (z:=2086) (w:=(-13979)) s52_53 s53_54
private theorem s54_55 : Sum (candidate 8) 43137 192 (-14224) := checked (by decide +kernel)
private theorem s55_56 : Sum (candidate 8) 43329 192 (-29569) := checked (by decide +kernel)
private theorem s56_57 : Sum (candidate 8) 43521 192 (-34295) := checked (by decide +kernel)
private theorem s55_57 : Sum (candidate 8) 43329 384 (-63864) := join (a:=43329) (n:=192) (m:=192) (z:=(-29569)) (w:=(-34295)) s55_56 s56_57
private theorem s54_57 : Sum (candidate 8) 43137 576 (-78088) := join (a:=43137) (n:=192) (m:=384) (z:=(-14224)) (w:=(-63864)) s54_55 s55_57
private theorem s52_57 : Sum (candidate 8) 42753 960 (-89981) := join (a:=42753) (n:=384) (m:=576) (z:=(-11893)) (w:=(-78088)) s52_54 s54_57
private theorem s57_58 : Sum (candidate 8) 43713 192 (-49732) := checked (by decide +kernel)
private theorem s58_59 : Sum (candidate 8) 43905 192 (-37248) := checked (by decide +kernel)
private theorem s59_60 : Sum (candidate 8) 44097 192 (-6490) := checked (by decide +kernel)
private theorem s58_60 : Sum (candidate 8) 43905 384 (-43738) := join (a:=43905) (n:=192) (m:=192) (z:=(-37248)) (w:=(-6490)) s58_59 s59_60
private theorem s57_60 : Sum (candidate 8) 43713 576 (-93470) := join (a:=43713) (n:=192) (m:=384) (z:=(-49732)) (w:=(-43738)) s57_58 s58_60
private theorem s60_61 : Sum (candidate 8) 44289 192 9222 := checked (by decide +kernel)
private theorem s61_62 : Sum (candidate 8) 44481 192 46239 := checked (by decide +kernel)
private theorem s62_63 : Sum (candidate 8) 44673 192 30516 := checked (by decide +kernel)
private theorem s61_63 : Sum (candidate 8) 44481 384 76755 := join (a:=44481) (n:=192) (m:=192) (z:=46239) (w:=30516) s61_62 s62_63
private theorem s60_63 : Sum (candidate 8) 44289 576 85977 := join (a:=44289) (n:=192) (m:=384) (z:=9222) (w:=76755) s60_61 s61_63
private theorem s57_63 : Sum (candidate 8) 43713 1152 (-7493) := join (a:=43713) (n:=576) (m:=576) (z:=(-93470)) (w:=85977) s57_60 s60_63
private theorem s52_63 : Sum (candidate 8) 42753 2112 (-97474) := join (a:=42753) (n:=960) (m:=1152) (z:=(-89981)) (w:=(-7493)) s52_57 s57_63
private theorem s42_63 : Sum (candidate 8) 40833 4032 177855 := join (a:=40833) (n:=1920) (m:=2112) (z:=275329) (w:=(-97474)) s42_52 s52_63
private theorem s63_64 : Sum (candidate 8) 44865 192 31787 := checked (by decide +kernel)
private theorem s64_65 : Sum (candidate 8) 45057 192 29215 := checked (by decide +kernel)
private theorem s63_65 : Sum (candidate 8) 44865 384 61002 := join (a:=44865) (n:=192) (m:=192) (z:=31787) (w:=29215) s63_64 s64_65
private theorem s65_66 : Sum (candidate 8) 45249 192 26418 := checked (by decide +kernel)
private theorem s66_67 : Sum (candidate 8) 45441 192 12273 := checked (by decide +kernel)
private theorem s67_68 : Sum (candidate 8) 45633 192 10383 := checked (by decide +kernel)
private theorem s66_68 : Sum (candidate 8) 45441 384 22656 := join (a:=45441) (n:=192) (m:=192) (z:=12273) (w:=10383) s66_67 s67_68
private theorem s65_68 : Sum (candidate 8) 45249 576 49074 := join (a:=45249) (n:=192) (m:=384) (z:=26418) (w:=22656) s65_66 s66_68
private theorem s63_68 : Sum (candidate 8) 44865 960 110076 := join (a:=44865) (n:=384) (m:=576) (z:=61002) (w:=49074) s63_65 s65_68
private theorem s68_69 : Sum (candidate 8) 45825 192 (-9060) := checked (by decide +kernel)
private theorem s69_70 : Sum (candidate 8) 46017 192 (-8063) := checked (by decide +kernel)
private theorem s70_71 : Sum (candidate 8) 46209 192 14113 := checked (by decide +kernel)
private theorem s69_71 : Sum (candidate 8) 46017 384 6050 := join (a:=46017) (n:=192) (m:=192) (z:=(-8063)) (w:=14113) s69_70 s70_71
private theorem s68_71 : Sum (candidate 8) 45825 576 (-3010) := join (a:=45825) (n:=192) (m:=384) (z:=(-9060)) (w:=6050) s68_69 s69_71
private theorem s71_72 : Sum (candidate 8) 46401 192 25794 := checked (by decide +kernel)
private theorem s72_73 : Sum (candidate 8) 46593 192 15985 := checked (by decide +kernel)
private theorem s73_74 : Sum (candidate 8) 46785 192 3156 := checked (by decide +kernel)
private theorem s72_74 : Sum (candidate 8) 46593 384 19141 := join (a:=46593) (n:=192) (m:=192) (z:=15985) (w:=3156) s72_73 s73_74
private theorem s71_74 : Sum (candidate 8) 46401 576 44935 := join (a:=46401) (n:=192) (m:=384) (z:=25794) (w:=19141) s71_72 s72_74
private theorem s68_74 : Sum (candidate 8) 45825 1152 41925 := join (a:=45825) (n:=576) (m:=576) (z:=(-3010)) (w:=44935) s68_71 s71_74
private theorem s63_74 : Sum (candidate 8) 44865 2112 152001 := join (a:=44865) (n:=960) (m:=1152) (z:=110076) (w:=41925) s63_68 s68_74
private theorem s74_75 : Sum (candidate 8) 46977 192 16033 := checked (by decide +kernel)
private theorem s75_76 : Sum (candidate 8) 47169 192 34657 := checked (by decide +kernel)
private theorem s74_76 : Sum (candidate 8) 46977 384 50690 := join (a:=46977) (n:=192) (m:=192) (z:=16033) (w:=34657) s74_75 s75_76
private theorem s76_77 : Sum (candidate 8) 47361 192 41613 := checked (by decide +kernel)
private theorem s77_78 : Sum (candidate 8) 47553 192 34875 := checked (by decide +kernel)
private theorem s78_79 : Sum (candidate 8) 47745 192 37412 := checked (by decide +kernel)
private theorem s77_79 : Sum (candidate 8) 47553 384 72287 := join (a:=47553) (n:=192) (m:=192) (z:=34875) (w:=37412) s77_78 s78_79
private theorem s76_79 : Sum (candidate 8) 47361 576 113900 := join (a:=47361) (n:=192) (m:=384) (z:=41613) (w:=72287) s76_77 s77_79
private theorem s74_79 : Sum (candidate 8) 46977 960 164590 := join (a:=46977) (n:=384) (m:=576) (z:=50690) (w:=113900) s74_76 s76_79
private theorem s79_80 : Sum (candidate 8) 47937 192 34971 := checked (by decide +kernel)
private theorem s80_81 : Sum (candidate 8) 48129 192 38115 := checked (by decide +kernel)
private theorem s81_82 : Sum (candidate 8) 48321 192 42603 := checked (by decide +kernel)
private theorem s80_82 : Sum (candidate 8) 48129 384 80718 := join (a:=48129) (n:=192) (m:=192) (z:=38115) (w:=42603) s80_81 s81_82
private theorem s79_82 : Sum (candidate 8) 47937 576 115689 := join (a:=47937) (n:=192) (m:=384) (z:=34971) (w:=80718) s79_80 s80_82
private theorem s82_83 : Sum (candidate 8) 48513 192 52870 := checked (by decide +kernel)
private theorem s83_84 : Sum (candidate 8) 48705 192 58935 := checked (by decide +kernel)
private theorem s84_85 : Sum (candidate 8) 48897 192 70116 := checked (by decide +kernel)
private theorem s83_85 : Sum (candidate 8) 48705 384 129051 := join (a:=48705) (n:=192) (m:=192) (z:=58935) (w:=70116) s83_84 s84_85
private theorem s82_85 : Sum (candidate 8) 48513 576 181921 := join (a:=48513) (n:=192) (m:=384) (z:=52870) (w:=129051) s82_83 s83_85
private theorem s79_85 : Sum (candidate 8) 47937 1152 297610 := join (a:=47937) (n:=576) (m:=576) (z:=115689) (w:=181921) s79_82 s82_85
private theorem s74_85 : Sum (candidate 8) 46977 2112 462200 := join (a:=46977) (n:=960) (m:=1152) (z:=164590) (w:=297610) s74_79 s79_85
private theorem s63_85 : Sum (candidate 8) 44865 4224 614201 := join (a:=44865) (n:=2112) (m:=2112) (z:=152001) (w:=462200) s63_74 s74_85
private theorem s42_85 : Sum (candidate 8) 40833 8256 792056 := join (a:=40833) (n:=4032) (m:=4224) (z:=177855) (w:=614201) s42_63 s63_85
private theorem s0_85 : Sum (candidate 8) 32769 16320 (-510893) := join (a:=32769) (n:=8064) (m:=8256) (z:=(-1302949)) (w:=792056) s0_42 s42_85
private theorem s85_86 : Sum (candidate 8) 49089 192 79220 := checked (by decide +kernel)
private theorem s86_87 : Sum (candidate 8) 49281 192 74053 := checked (by decide +kernel)
private theorem s85_87 : Sum (candidate 8) 49089 384 153273 := join (a:=49089) (n:=192) (m:=192) (z:=79220) (w:=74053) s85_86 s86_87
private theorem s87_88 : Sum (candidate 8) 49473 192 64877 := checked (by decide +kernel)
private theorem s88_89 : Sum (candidate 8) 49665 192 61463 := checked (by decide +kernel)
private theorem s89_90 : Sum (candidate 8) 49857 192 68207 := checked (by decide +kernel)
private theorem s88_90 : Sum (candidate 8) 49665 384 129670 := join (a:=49665) (n:=192) (m:=192) (z:=61463) (w:=68207) s88_89 s89_90
private theorem s87_90 : Sum (candidate 8) 49473 576 194547 := join (a:=49473) (n:=192) (m:=384) (z:=64877) (w:=129670) s87_88 s88_90
private theorem s85_90 : Sum (candidate 8) 49089 960 347820 := join (a:=49089) (n:=384) (m:=576) (z:=153273) (w:=194547) s85_87 s87_90
private theorem s90_91 : Sum (candidate 8) 50049 192 56159 := checked (by decide +kernel)
private theorem s91_92 : Sum (candidate 8) 50241 192 70041 := checked (by decide +kernel)
private theorem s90_92 : Sum (candidate 8) 50049 384 126200 := join (a:=50049) (n:=192) (m:=192) (z:=56159) (w:=70041) s90_91 s91_92
private theorem s92_93 : Sum (candidate 8) 50433 192 56115 := checked (by decide +kernel)
private theorem s93_94 : Sum (candidate 8) 50625 192 60384 := checked (by decide +kernel)
private theorem s94_95 : Sum (candidate 8) 50817 192 64765 := checked (by decide +kernel)
private theorem s93_95 : Sum (candidate 8) 50625 384 125149 := join (a:=50625) (n:=192) (m:=192) (z:=60384) (w:=64765) s93_94 s94_95
private theorem s92_95 : Sum (candidate 8) 50433 576 181264 := join (a:=50433) (n:=192) (m:=384) (z:=56115) (w:=125149) s92_93 s93_95
private theorem s90_95 : Sum (candidate 8) 50049 960 307464 := join (a:=50049) (n:=384) (m:=576) (z:=126200) (w:=181264) s90_92 s92_95
private theorem s85_95 : Sum (candidate 8) 49089 1920 655284 := join (a:=49089) (n:=960) (m:=960) (z:=347820) (w:=307464) s85_90 s90_95
private theorem s95_96 : Sum (candidate 8) 51009 192 65946 := checked (by decide +kernel)
private theorem s96_97 : Sum (candidate 8) 51201 192 68828 := checked (by decide +kernel)
private theorem s95_97 : Sum (candidate 8) 51009 384 134774 := join (a:=51009) (n:=192) (m:=192) (z:=65946) (w:=68828) s95_96 s96_97
private theorem s97_98 : Sum (candidate 8) 51393 192 50783 := checked (by decide +kernel)
private theorem s98_99 : Sum (candidate 8) 51585 192 54141 := checked (by decide +kernel)
private theorem s99_100 : Sum (candidate 8) 51777 192 60958 := checked (by decide +kernel)
private theorem s98_100 : Sum (candidate 8) 51585 384 115099 := join (a:=51585) (n:=192) (m:=192) (z:=54141) (w:=60958) s98_99 s99_100
private theorem s97_100 : Sum (candidate 8) 51393 576 165882 := join (a:=51393) (n:=192) (m:=384) (z:=50783) (w:=115099) s97_98 s98_100
private theorem s95_100 : Sum (candidate 8) 51009 960 300656 := join (a:=51009) (n:=384) (m:=576) (z:=134774) (w:=165882) s95_97 s97_100
private theorem s100_101 : Sum (candidate 8) 51969 192 54658 := checked (by decide +kernel)
private theorem s101_102 : Sum (candidate 8) 52161 192 63657 := checked (by decide +kernel)
private theorem s102_103 : Sum (candidate 8) 52353 192 59501 := checked (by decide +kernel)
private theorem s101_103 : Sum (candidate 8) 52161 384 123158 := join (a:=52161) (n:=192) (m:=192) (z:=63657) (w:=59501) s101_102 s102_103
private theorem s100_103 : Sum (candidate 8) 51969 576 177816 := join (a:=51969) (n:=192) (m:=384) (z:=54658) (w:=123158) s100_101 s101_103
private theorem s103_104 : Sum (candidate 8) 52545 192 54188 := checked (by decide +kernel)
private theorem s104_105 : Sum (candidate 8) 52737 192 44388 := checked (by decide +kernel)
private theorem s105_106 : Sum (candidate 8) 52929 192 35188 := checked (by decide +kernel)
private theorem s104_106 : Sum (candidate 8) 52737 384 79576 := join (a:=52737) (n:=192) (m:=192) (z:=44388) (w:=35188) s104_105 s105_106
private theorem s103_106 : Sum (candidate 8) 52545 576 133764 := join (a:=52545) (n:=192) (m:=384) (z:=54188) (w:=79576) s103_104 s104_106
private theorem s100_106 : Sum (candidate 8) 51969 1152 311580 := join (a:=51969) (n:=576) (m:=576) (z:=177816) (w:=133764) s100_103 s103_106
private theorem s95_106 : Sum (candidate 8) 51009 2112 612236 := join (a:=51009) (n:=960) (m:=1152) (z:=300656) (w:=311580) s95_100 s100_106
private theorem s85_106 : Sum (candidate 8) 49089 4032 1267520 := join (a:=49089) (n:=1920) (m:=2112) (z:=655284) (w:=612236) s85_95 s95_106
private theorem s106_107 : Sum (candidate 8) 53121 192 23046 := checked (by decide +kernel)
private theorem s107_108 : Sum (candidate 8) 53313 192 15421 := checked (by decide +kernel)
private theorem s106_108 : Sum (candidate 8) 53121 384 38467 := join (a:=53121) (n:=192) (m:=192) (z:=23046) (w:=15421) s106_107 s107_108
private theorem s108_109 : Sum (candidate 8) 53505 192 5544 := checked (by decide +kernel)
private theorem s109_110 : Sum (candidate 8) 53697 192 (-9015) := checked (by decide +kernel)
private theorem s110_111 : Sum (candidate 8) 53889 192 (-30404) := checked (by decide +kernel)
private theorem s109_111 : Sum (candidate 8) 53697 384 (-39419) := join (a:=53697) (n:=192) (m:=192) (z:=(-9015)) (w:=(-30404)) s109_110 s110_111
private theorem s108_111 : Sum (candidate 8) 53505 576 (-33875) := join (a:=53505) (n:=192) (m:=384) (z:=5544) (w:=(-39419)) s108_109 s109_111
private theorem s106_111 : Sum (candidate 8) 53121 960 4592 := join (a:=53121) (n:=384) (m:=576) (z:=38467) (w:=(-33875)) s106_108 s108_111
private theorem s111_112 : Sum (candidate 8) 54081 192 (-43203) := checked (by decide +kernel)
private theorem s112_113 : Sum (candidate 8) 54273 192 (-36359) := checked (by decide +kernel)
private theorem s113_114 : Sum (candidate 8) 54465 192 (-42334) := checked (by decide +kernel)
private theorem s112_114 : Sum (candidate 8) 54273 384 (-78693) := join (a:=54273) (n:=192) (m:=192) (z:=(-36359)) (w:=(-42334)) s112_113 s113_114
private theorem s111_114 : Sum (candidate 8) 54081 576 (-121896) := join (a:=54081) (n:=192) (m:=384) (z:=(-43203)) (w:=(-78693)) s111_112 s112_114
private theorem s114_115 : Sum (candidate 8) 54657 192 (-40794) := checked (by decide +kernel)
private theorem s115_116 : Sum (candidate 8) 54849 192 (-50069) := checked (by decide +kernel)
private theorem s116_117 : Sum (candidate 8) 55041 192 (-34670) := checked (by decide +kernel)
private theorem s115_117 : Sum (candidate 8) 54849 384 (-84739) := join (a:=54849) (n:=192) (m:=192) (z:=(-50069)) (w:=(-34670)) s115_116 s116_117
private theorem s114_117 : Sum (candidate 8) 54657 576 (-125533) := join (a:=54657) (n:=192) (m:=384) (z:=(-40794)) (w:=(-84739)) s114_115 s115_117
private theorem s111_117 : Sum (candidate 8) 54081 1152 (-247429) := join (a:=54081) (n:=576) (m:=576) (z:=(-121896)) (w:=(-125533)) s111_114 s114_117
private theorem s106_117 : Sum (candidate 8) 53121 2112 (-242837) := join (a:=53121) (n:=960) (m:=1152) (z:=4592) (w:=(-247429)) s106_111 s111_117
private theorem s117_118 : Sum (candidate 8) 55233 192 (-33117) := checked (by decide +kernel)
private theorem s118_119 : Sum (candidate 8) 55425 192 (-39897) := checked (by decide +kernel)
private theorem s117_119 : Sum (candidate 8) 55233 384 (-73014) := join (a:=55233) (n:=192) (m:=192) (z:=(-33117)) (w:=(-39897)) s117_118 s118_119
private theorem s119_120 : Sum (candidate 8) 55617 192 (-38490) := checked (by decide +kernel)
private theorem s120_121 : Sum (candidate 8) 55809 192 (-28490) := checked (by decide +kernel)
private theorem s121_122 : Sum (candidate 8) 56001 192 (-7598) := checked (by decide +kernel)
private theorem s120_122 : Sum (candidate 8) 55809 384 (-36088) := join (a:=55809) (n:=192) (m:=192) (z:=(-28490)) (w:=(-7598)) s120_121 s121_122
private theorem s119_122 : Sum (candidate 8) 55617 576 (-74578) := join (a:=55617) (n:=192) (m:=384) (z:=(-38490)) (w:=(-36088)) s119_120 s120_122
private theorem s117_122 : Sum (candidate 8) 55233 960 (-147592) := join (a:=55233) (n:=384) (m:=576) (z:=(-73014)) (w:=(-74578)) s117_119 s119_122
private theorem s122_123 : Sum (candidate 8) 56193 192 (-13112) := checked (by decide +kernel)
private theorem s123_124 : Sum (candidate 8) 56385 192 (-42363) := checked (by decide +kernel)
private theorem s124_125 : Sum (candidate 8) 56577 192 (-43902) := checked (by decide +kernel)
private theorem s123_125 : Sum (candidate 8) 56385 384 (-86265) := join (a:=56385) (n:=192) (m:=192) (z:=(-42363)) (w:=(-43902)) s123_124 s124_125
private theorem s122_125 : Sum (candidate 8) 56193 576 (-99377) := join (a:=56193) (n:=192) (m:=384) (z:=(-13112)) (w:=(-86265)) s122_123 s123_125
private theorem s125_126 : Sum (candidate 8) 56769 192 (-54024) := checked (by decide +kernel)
private theorem s126_127 : Sum (candidate 8) 56961 192 (-53971) := checked (by decide +kernel)
private theorem s127_128 : Sum (candidate 8) 57153 192 (-59609) := checked (by decide +kernel)
private theorem s126_128 : Sum (candidate 8) 56961 384 (-113580) := join (a:=56961) (n:=192) (m:=192) (z:=(-53971)) (w:=(-59609)) s126_127 s127_128
private theorem s125_128 : Sum (candidate 8) 56769 576 (-167604) := join (a:=56769) (n:=192) (m:=384) (z:=(-54024)) (w:=(-113580)) s125_126 s126_128
private theorem s122_128 : Sum (candidate 8) 56193 1152 (-266981) := join (a:=56193) (n:=576) (m:=576) (z:=(-99377)) (w:=(-167604)) s122_125 s125_128
private theorem s117_128 : Sum (candidate 8) 55233 2112 (-414573) := join (a:=55233) (n:=960) (m:=1152) (z:=(-147592)) (w:=(-266981)) s117_122 s122_128
private theorem s106_128 : Sum (candidate 8) 53121 4224 (-657410) := join (a:=53121) (n:=2112) (m:=2112) (z:=(-242837)) (w:=(-414573)) s106_117 s117_128
private theorem s85_128 : Sum (candidate 8) 49089 8256 610110 := join (a:=49089) (n:=4032) (m:=4224) (z:=1267520) (w:=(-657410)) s85_106 s106_128
private theorem s128_129 : Sum (candidate 8) 57345 192 (-63708) := checked (by decide +kernel)
private theorem s129_130 : Sum (candidate 8) 57537 192 (-67478) := checked (by decide +kernel)
private theorem s128_130 : Sum (candidate 8) 57345 384 (-131186) := join (a:=57345) (n:=192) (m:=192) (z:=(-63708)) (w:=(-67478)) s128_129 s129_130
private theorem s130_131 : Sum (candidate 8) 57729 192 (-85058) := checked (by decide +kernel)
private theorem s131_132 : Sum (candidate 8) 57921 192 (-81738) := checked (by decide +kernel)
private theorem s132_133 : Sum (candidate 8) 58113 192 (-79430) := checked (by decide +kernel)
private theorem s131_133 : Sum (candidate 8) 57921 384 (-161168) := join (a:=57921) (n:=192) (m:=192) (z:=(-81738)) (w:=(-79430)) s131_132 s132_133
private theorem s130_133 : Sum (candidate 8) 57729 576 (-246226) := join (a:=57729) (n:=192) (m:=384) (z:=(-85058)) (w:=(-161168)) s130_131 s131_133
private theorem s128_133 : Sum (candidate 8) 57345 960 (-377412) := join (a:=57345) (n:=384) (m:=576) (z:=(-131186)) (w:=(-246226)) s128_130 s130_133
private theorem s133_134 : Sum (candidate 8) 58305 192 (-72279) := checked (by decide +kernel)
private theorem s134_135 : Sum (candidate 8) 58497 192 (-83816) := checked (by decide +kernel)
private theorem s133_135 : Sum (candidate 8) 58305 384 (-156095) := join (a:=58305) (n:=192) (m:=192) (z:=(-72279)) (w:=(-83816)) s133_134 s134_135
private theorem s135_136 : Sum (candidate 8) 58689 192 (-80880) := checked (by decide +kernel)
private theorem s136_137 : Sum (candidate 8) 58881 192 (-76323) := checked (by decide +kernel)
private theorem s137_138 : Sum (candidate 8) 59073 192 (-86872) := checked (by decide +kernel)
private theorem s136_138 : Sum (candidate 8) 58881 384 (-163195) := join (a:=58881) (n:=192) (m:=192) (z:=(-76323)) (w:=(-86872)) s136_137 s137_138
private theorem s135_138 : Sum (candidate 8) 58689 576 (-244075) := join (a:=58689) (n:=192) (m:=384) (z:=(-80880)) (w:=(-163195)) s135_136 s136_138
private theorem s133_138 : Sum (candidate 8) 58305 960 (-400170) := join (a:=58305) (n:=384) (m:=576) (z:=(-156095)) (w:=(-244075)) s133_135 s135_138
private theorem s128_138 : Sum (candidate 8) 57345 1920 (-777582) := join (a:=57345) (n:=960) (m:=960) (z:=(-377412)) (w:=(-400170)) s128_133 s133_138
private theorem s138_139 : Sum (candidate 8) 59265 192 (-84230) := checked (by decide +kernel)
private theorem s139_140 : Sum (candidate 8) 59457 192 (-70469) := checked (by decide +kernel)
private theorem s138_140 : Sum (candidate 8) 59265 384 (-154699) := join (a:=59265) (n:=192) (m:=192) (z:=(-84230)) (w:=(-70469)) s138_139 s139_140
private theorem s140_141 : Sum (candidate 8) 59649 192 (-66580) := checked (by decide +kernel)
private theorem s141_142 : Sum (candidate 8) 59841 192 (-65073) := checked (by decide +kernel)
private theorem s142_143 : Sum (candidate 8) 60033 192 (-58541) := checked (by decide +kernel)
private theorem s141_143 : Sum (candidate 8) 59841 384 (-123614) := join (a:=59841) (n:=192) (m:=192) (z:=(-65073)) (w:=(-58541)) s141_142 s142_143
private theorem s140_143 : Sum (candidate 8) 59649 576 (-190194) := join (a:=59649) (n:=192) (m:=384) (z:=(-66580)) (w:=(-123614)) s140_141 s141_143
private theorem s138_143 : Sum (candidate 8) 59265 960 (-344893) := join (a:=59265) (n:=384) (m:=576) (z:=(-154699)) (w:=(-190194)) s138_140 s140_143
private theorem s143_144 : Sum (candidate 8) 60225 192 (-62403) := checked (by decide +kernel)
private theorem s144_145 : Sum (candidate 8) 60417 192 (-58178) := checked (by decide +kernel)
private theorem s145_146 : Sum (candidate 8) 60609 192 (-50805) := checked (by decide +kernel)
private theorem s144_146 : Sum (candidate 8) 60417 384 (-108983) := join (a:=60417) (n:=192) (m:=192) (z:=(-58178)) (w:=(-50805)) s144_145 s145_146
private theorem s143_146 : Sum (candidate 8) 60225 576 (-171386) := join (a:=60225) (n:=192) (m:=384) (z:=(-62403)) (w:=(-108983)) s143_144 s144_146
private theorem s146_147 : Sum (candidate 8) 60801 192 (-54552) := checked (by decide +kernel)
private theorem s147_148 : Sum (candidate 8) 60993 192 (-53435) := checked (by decide +kernel)
private theorem s148_149 : Sum (candidate 8) 61185 192 (-64959) := checked (by decide +kernel)
private theorem s147_149 : Sum (candidate 8) 60993 384 (-118394) := join (a:=60993) (n:=192) (m:=192) (z:=(-53435)) (w:=(-64959)) s147_148 s148_149
private theorem s146_149 : Sum (candidate 8) 60801 576 (-172946) := join (a:=60801) (n:=192) (m:=384) (z:=(-54552)) (w:=(-118394)) s146_147 s147_149
private theorem s143_149 : Sum (candidate 8) 60225 1152 (-344332) := join (a:=60225) (n:=576) (m:=576) (z:=(-171386)) (w:=(-172946)) s143_146 s146_149
private theorem s138_149 : Sum (candidate 8) 59265 2112 (-689225) := join (a:=59265) (n:=960) (m:=1152) (z:=(-344893)) (w:=(-344332)) s138_143 s143_149
private theorem s128_149 : Sum (candidate 8) 57345 4032 (-1466807) := join (a:=57345) (n:=1920) (m:=2112) (z:=(-777582)) (w:=(-689225)) s128_138 s138_149
private theorem s149_150 : Sum (candidate 8) 61377 192 (-76409) := checked (by decide +kernel)
private theorem s150_151 : Sum (candidate 8) 61569 192 (-61394) := checked (by decide +kernel)
private theorem s149_151 : Sum (candidate 8) 61377 384 (-137803) := join (a:=61377) (n:=192) (m:=192) (z:=(-76409)) (w:=(-61394)) s149_150 s150_151
private theorem s151_152 : Sum (candidate 8) 61761 192 (-64979) := checked (by decide +kernel)
private theorem s152_153 : Sum (candidate 8) 61953 192 (-66305) := checked (by decide +kernel)
private theorem s153_154 : Sum (candidate 8) 62145 192 (-58206) := checked (by decide +kernel)
private theorem s152_154 : Sum (candidate 8) 61953 384 (-124511) := join (a:=61953) (n:=192) (m:=192) (z:=(-66305)) (w:=(-58206)) s152_153 s153_154
private theorem s151_154 : Sum (candidate 8) 61761 576 (-189490) := join (a:=61761) (n:=192) (m:=384) (z:=(-64979)) (w:=(-124511)) s151_152 s152_154
private theorem s149_154 : Sum (candidate 8) 61377 960 (-327293) := join (a:=61377) (n:=384) (m:=576) (z:=(-137803)) (w:=(-189490)) s149_151 s151_154
private theorem s154_155 : Sum (candidate 8) 62337 192 (-49353) := checked (by decide +kernel)
private theorem s155_156 : Sum (candidate 8) 62529 192 (-44621) := checked (by decide +kernel)
private theorem s156_157 : Sum (candidate 8) 62721 192 (-52171) := checked (by decide +kernel)
private theorem s155_157 : Sum (candidate 8) 62529 384 (-96792) := join (a:=62529) (n:=192) (m:=192) (z:=(-44621)) (w:=(-52171)) s155_156 s156_157
private theorem s154_157 : Sum (candidate 8) 62337 576 (-146145) := join (a:=62337) (n:=192) (m:=384) (z:=(-49353)) (w:=(-96792)) s154_155 s155_157
private theorem s157_158 : Sum (candidate 8) 62913 192 (-45746) := checked (by decide +kernel)
private theorem s158_159 : Sum (candidate 8) 63105 192 (-34076) := checked (by decide +kernel)
private theorem s159_160 : Sum (candidate 8) 63297 192 (-42451) := checked (by decide +kernel)
private theorem s158_160 : Sum (candidate 8) 63105 384 (-76527) := join (a:=63105) (n:=192) (m:=192) (z:=(-34076)) (w:=(-42451)) s158_159 s159_160
private theorem s157_160 : Sum (candidate 8) 62913 576 (-122273) := join (a:=62913) (n:=192) (m:=384) (z:=(-45746)) (w:=(-76527)) s157_158 s158_160
private theorem s154_160 : Sum (candidate 8) 62337 1152 (-268418) := join (a:=62337) (n:=576) (m:=576) (z:=(-146145)) (w:=(-122273)) s154_157 s157_160
private theorem s149_160 : Sum (candidate 8) 61377 2112 (-595711) := join (a:=61377) (n:=960) (m:=1152) (z:=(-327293)) (w:=(-268418)) s149_154 s154_160
private theorem s160_161 : Sum (candidate 8) 63489 192 (-54015) := checked (by decide +kernel)
private theorem s161_162 : Sum (candidate 8) 63681 192 (-55295) := checked (by decide +kernel)
private theorem s160_162 : Sum (candidate 8) 63489 384 (-109310) := join (a:=63489) (n:=192) (m:=192) (z:=(-54015)) (w:=(-55295)) s160_161 s161_162
private theorem s162_163 : Sum (candidate 8) 63873 192 (-49796) := checked (by decide +kernel)
private theorem s163_164 : Sum (candidate 8) 64065 192 (-44050) := checked (by decide +kernel)
private theorem s164_165 : Sum (candidate 8) 64257 192 (-37931) := checked (by decide +kernel)
private theorem s163_165 : Sum (candidate 8) 64065 384 (-81981) := join (a:=64065) (n:=192) (m:=192) (z:=(-44050)) (w:=(-37931)) s163_164 s164_165
private theorem s162_165 : Sum (candidate 8) 63873 576 (-131777) := join (a:=63873) (n:=192) (m:=384) (z:=(-49796)) (w:=(-81981)) s162_163 s163_165
private theorem s160_165 : Sum (candidate 8) 63489 960 (-241087) := join (a:=63489) (n:=384) (m:=576) (z:=(-109310)) (w:=(-131777)) s160_162 s162_165
private theorem s165_166 : Sum (candidate 8) 64449 192 (-44197) := checked (by decide +kernel)
private theorem s166_167 : Sum (candidate 8) 64641 192 (-44222) := checked (by decide +kernel)
private theorem s167_168 : Sum (candidate 8) 64833 192 (-30160) := checked (by decide +kernel)
private theorem s166_168 : Sum (candidate 8) 64641 384 (-74382) := join (a:=64641) (n:=192) (m:=192) (z:=(-44222)) (w:=(-30160)) s166_167 s167_168
private theorem s165_168 : Sum (candidate 8) 64449 576 (-118579) := join (a:=64449) (n:=192) (m:=384) (z:=(-44197)) (w:=(-74382)) s165_166 s166_168
private theorem s168_169 : Sum (candidate 8) 65025 192 (-31028) := checked (by decide +kernel)
private theorem s169_170 : Sum (candidate 8) 65217 192 (-12715) := checked (by decide +kernel)
private theorem s170_171 : Sum (candidate 8) 65409 128 3225 := checked (by decide +kernel)
private theorem s169_171 : Sum (candidate 8) 65217 320 (-9490) := join (a:=65217) (n:=192) (m:=128) (z:=(-12715)) (w:=3225) s169_170 s170_171
private theorem s168_171 : Sum (candidate 8) 65025 512 (-40518) := join (a:=65025) (n:=192) (m:=320) (z:=(-31028)) (w:=(-9490)) s168_169 s169_171
private theorem s165_171 : Sum (candidate 8) 64449 1088 (-159097) := join (a:=64449) (n:=576) (m:=512) (z:=(-118579)) (w:=(-40518)) s165_168 s168_171
private theorem s160_171 : Sum (candidate 8) 63489 2048 (-400184) := join (a:=63489) (n:=960) (m:=1088) (z:=(-241087)) (w:=(-159097)) s160_165 s165_171
private theorem s149_171 : Sum (candidate 8) 61377 4160 (-995895) := join (a:=61377) (n:=2112) (m:=2048) (z:=(-595711)) (w:=(-400184)) s149_160 s160_171
private theorem s128_171 : Sum (candidate 8) 57345 8192 (-2462702) := join (a:=57345) (n:=4032) (m:=4160) (z:=(-1466807)) (w:=(-995895)) s128_149 s149_171
private theorem s85_171 : Sum (candidate 8) 49089 16448 (-1852592) := join (a:=49089) (n:=8256) (m:=8192) (z:=610110) (w:=(-2462702)) s85_128 s128_171
private theorem s0_171 : Sum (candidate 8) 32769 32768 (-2363485) := join (a:=32769) (n:=16320) (m:=16448) (z:=(-510893)) (w:=(-1852592)) s0_85 s85_171
public theorem bound : Sum (candidate 8) 32769 32768 (-2363485) := s0_171
end ButheNumeric.Rect.RectHead8Part01
