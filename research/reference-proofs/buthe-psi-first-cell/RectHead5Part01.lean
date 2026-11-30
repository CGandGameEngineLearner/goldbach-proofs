module
public import RectOps
namespace ButheNumeric.Rect.RectHead5Part01
private theorem s0_1 : Sum (candidate 5) 32769 192 46798 := checked (by decide +kernel)
private theorem s1_2 : Sum (candidate 5) 32961 192 42616 := checked (by decide +kernel)
private theorem s0_2 : Sum (candidate 5) 32769 384 89414 := join (a:=32769) (n:=192) (m:=192) (z:=46798) (w:=42616) s0_1 s1_2
private theorem s2_3 : Sum (candidate 5) 33153 192 33233 := checked (by decide +kernel)
private theorem s3_4 : Sum (candidate 5) 33345 192 45339 := checked (by decide +kernel)
private theorem s4_5 : Sum (candidate 5) 33537 192 32056 := checked (by decide +kernel)
private theorem s3_5 : Sum (candidate 5) 33345 384 77395 := join (a:=33345) (n:=192) (m:=192) (z:=45339) (w:=32056) s3_4 s4_5
private theorem s2_5 : Sum (candidate 5) 33153 576 110628 := join (a:=33153) (n:=192) (m:=384) (z:=33233) (w:=77395) s2_3 s3_5
private theorem s0_5 : Sum (candidate 5) 32769 960 200042 := join (a:=32769) (n:=384) (m:=576) (z:=89414) (w:=110628) s0_2 s2_5
private theorem s5_6 : Sum (candidate 5) 33729 192 58034 := checked (by decide +kernel)
private theorem s6_7 : Sum (candidate 5) 33921 192 86184 := checked (by decide +kernel)
private theorem s5_7 : Sum (candidate 5) 33729 384 144218 := join (a:=33729) (n:=192) (m:=192) (z:=58034) (w:=86184) s5_6 s6_7
private theorem s7_8 : Sum (candidate 5) 34113 192 96541 := checked (by decide +kernel)
private theorem s8_9 : Sum (candidate 5) 34305 192 96387 := checked (by decide +kernel)
private theorem s9_10 : Sum (candidate 5) 34497 192 87819 := checked (by decide +kernel)
private theorem s8_10 : Sum (candidate 5) 34305 384 184206 := join (a:=34305) (n:=192) (m:=192) (z:=96387) (w:=87819) s8_9 s9_10
private theorem s7_10 : Sum (candidate 5) 34113 576 280747 := join (a:=34113) (n:=192) (m:=384) (z:=96541) (w:=184206) s7_8 s8_10
private theorem s5_10 : Sum (candidate 5) 33729 960 424965 := join (a:=33729) (n:=384) (m:=576) (z:=144218) (w:=280747) s5_7 s7_10
private theorem s0_10 : Sum (candidate 5) 32769 1920 625007 := join (a:=32769) (n:=960) (m:=960) (z:=200042) (w:=424965) s0_5 s5_10
private theorem s10_11 : Sum (candidate 5) 34689 192 70050 := checked (by decide +kernel)
private theorem s11_12 : Sum (candidate 5) 34881 192 50926 := checked (by decide +kernel)
private theorem s10_12 : Sum (candidate 5) 34689 384 120976 := join (a:=34689) (n:=192) (m:=192) (z:=70050) (w:=50926) s10_11 s11_12
private theorem s12_13 : Sum (candidate 5) 35073 192 74050 := checked (by decide +kernel)
private theorem s13_14 : Sum (candidate 5) 35265 192 39425 := checked (by decide +kernel)
private theorem s14_15 : Sum (candidate 5) 35457 192 3158 := checked (by decide +kernel)
private theorem s13_15 : Sum (candidate 5) 35265 384 42583 := join (a:=35265) (n:=192) (m:=192) (z:=39425) (w:=3158) s13_14 s14_15
private theorem s12_15 : Sum (candidate 5) 35073 576 116633 := join (a:=35073) (n:=192) (m:=384) (z:=74050) (w:=42583) s12_13 s13_15
private theorem s10_15 : Sum (candidate 5) 34689 960 237609 := join (a:=34689) (n:=384) (m:=576) (z:=120976) (w:=116633) s10_12 s12_15
private theorem s15_16 : Sum (candidate 5) 35649 192 (-21932) := checked (by decide +kernel)
private theorem s16_17 : Sum (candidate 5) 35841 192 (-35773) := checked (by decide +kernel)
private theorem s17_18 : Sum (candidate 5) 36033 192 (-71109) := checked (by decide +kernel)
private theorem s16_18 : Sum (candidate 5) 35841 384 (-106882) := join (a:=35841) (n:=192) (m:=192) (z:=(-35773)) (w:=(-71109)) s16_17 s17_18
private theorem s15_18 : Sum (candidate 5) 35649 576 (-128814) := join (a:=35649) (n:=192) (m:=384) (z:=(-21932)) (w:=(-106882)) s15_16 s16_18
private theorem s18_19 : Sum (candidate 5) 36225 192 (-91705) := checked (by decide +kernel)
private theorem s19_20 : Sum (candidate 5) 36417 192 (-96858) := checked (by decide +kernel)
private theorem s20_21 : Sum (candidate 5) 36609 192 (-98177) := checked (by decide +kernel)
private theorem s19_21 : Sum (candidate 5) 36417 384 (-195035) := join (a:=36417) (n:=192) (m:=192) (z:=(-96858)) (w:=(-98177)) s19_20 s20_21
private theorem s18_21 : Sum (candidate 5) 36225 576 (-286740) := join (a:=36225) (n:=192) (m:=384) (z:=(-91705)) (w:=(-195035)) s18_19 s19_21
private theorem s15_21 : Sum (candidate 5) 35649 1152 (-415554) := join (a:=35649) (n:=576) (m:=576) (z:=(-128814)) (w:=(-286740)) s15_18 s18_21
private theorem s10_21 : Sum (candidate 5) 34689 2112 (-177945) := join (a:=34689) (n:=960) (m:=1152) (z:=237609) (w:=(-415554)) s10_15 s15_21
private theorem s0_21 : Sum (candidate 5) 32769 4032 447062 := join (a:=32769) (n:=1920) (m:=2112) (z:=625007) (w:=(-177945)) s0_10 s10_21
private theorem s21_22 : Sum (candidate 5) 36801 192 (-99539) := checked (by decide +kernel)
private theorem s22_23 : Sum (candidate 5) 36993 192 (-129528) := checked (by decide +kernel)
private theorem s21_23 : Sum (candidate 5) 36801 384 (-229067) := join (a:=36801) (n:=192) (m:=192) (z:=(-99539)) (w:=(-129528)) s21_22 s22_23
private theorem s23_24 : Sum (candidate 5) 37185 192 (-136066) := checked (by decide +kernel)
private theorem s24_25 : Sum (candidate 5) 37377 192 (-136772) := checked (by decide +kernel)
private theorem s25_26 : Sum (candidate 5) 37569 192 (-132886) := checked (by decide +kernel)
private theorem s24_26 : Sum (candidate 5) 37377 384 (-269658) := join (a:=37377) (n:=192) (m:=192) (z:=(-136772)) (w:=(-132886)) s24_25 s25_26
private theorem s23_26 : Sum (candidate 5) 37185 576 (-405724) := join (a:=37185) (n:=192) (m:=384) (z:=(-136066)) (w:=(-269658)) s23_24 s24_26
private theorem s21_26 : Sum (candidate 5) 36801 960 (-634791) := join (a:=36801) (n:=384) (m:=576) (z:=(-229067)) (w:=(-405724)) s21_23 s23_26
private theorem s26_27 : Sum (candidate 5) 37761 192 (-132011) := checked (by decide +kernel)
private theorem s27_28 : Sum (candidate 5) 37953 192 (-125636) := checked (by decide +kernel)
private theorem s26_28 : Sum (candidate 5) 37761 384 (-257647) := join (a:=37761) (n:=192) (m:=192) (z:=(-132011)) (w:=(-125636)) s26_27 s27_28
private theorem s28_29 : Sum (candidate 5) 38145 192 (-117911) := checked (by decide +kernel)
private theorem s29_30 : Sum (candidate 5) 38337 192 (-90148) := checked (by decide +kernel)
private theorem s30_31 : Sum (candidate 5) 38529 192 (-73920) := checked (by decide +kernel)
private theorem s29_31 : Sum (candidate 5) 38337 384 (-164068) := join (a:=38337) (n:=192) (m:=192) (z:=(-90148)) (w:=(-73920)) s29_30 s30_31
private theorem s28_31 : Sum (candidate 5) 38145 576 (-281979) := join (a:=38145) (n:=192) (m:=384) (z:=(-117911)) (w:=(-164068)) s28_29 s29_31
private theorem s26_31 : Sum (candidate 5) 37761 960 (-539626) := join (a:=37761) (n:=384) (m:=576) (z:=(-257647)) (w:=(-281979)) s26_28 s28_31
private theorem s21_31 : Sum (candidate 5) 36801 1920 (-1174417) := join (a:=36801) (n:=960) (m:=960) (z:=(-634791)) (w:=(-539626)) s21_26 s26_31
private theorem s31_32 : Sum (candidate 5) 38721 192 (-75838) := checked (by decide +kernel)
private theorem s32_33 : Sum (candidate 5) 38913 192 (-79692) := checked (by decide +kernel)
private theorem s31_33 : Sum (candidate 5) 38721 384 (-155530) := join (a:=38721) (n:=192) (m:=192) (z:=(-75838)) (w:=(-79692)) s31_32 s32_33
private theorem s33_34 : Sum (candidate 5) 39105 192 (-105019) := checked (by decide +kernel)
private theorem s34_35 : Sum (candidate 5) 39297 192 (-117240) := checked (by decide +kernel)
private theorem s35_36 : Sum (candidate 5) 39489 192 (-108888) := checked (by decide +kernel)
private theorem s34_36 : Sum (candidate 5) 39297 384 (-226128) := join (a:=39297) (n:=192) (m:=192) (z:=(-117240)) (w:=(-108888)) s34_35 s35_36
private theorem s33_36 : Sum (candidate 5) 39105 576 (-331147) := join (a:=39105) (n:=192) (m:=384) (z:=(-105019)) (w:=(-226128)) s33_34 s34_36
private theorem s31_36 : Sum (candidate 5) 38721 960 (-486677) := join (a:=38721) (n:=384) (m:=576) (z:=(-155530)) (w:=(-331147)) s31_33 s33_36
private theorem s36_37 : Sum (candidate 5) 39681 192 (-120625) := checked (by decide +kernel)
private theorem s37_38 : Sum (candidate 5) 39873 192 (-128603) := checked (by decide +kernel)
private theorem s38_39 : Sum (candidate 5) 40065 192 (-129853) := checked (by decide +kernel)
private theorem s37_39 : Sum (candidate 5) 39873 384 (-258456) := join (a:=39873) (n:=192) (m:=192) (z:=(-128603)) (w:=(-129853)) s37_38 s38_39
private theorem s36_39 : Sum (candidate 5) 39681 576 (-379081) := join (a:=39681) (n:=192) (m:=384) (z:=(-120625)) (w:=(-258456)) s36_37 s37_39
private theorem s39_40 : Sum (candidate 5) 40257 192 (-126289) := checked (by decide +kernel)
private theorem s40_41 : Sum (candidate 5) 40449 192 (-101024) := checked (by decide +kernel)
private theorem s41_42 : Sum (candidate 5) 40641 192 (-81637) := checked (by decide +kernel)
private theorem s40_42 : Sum (candidate 5) 40449 384 (-182661) := join (a:=40449) (n:=192) (m:=192) (z:=(-101024)) (w:=(-81637)) s40_41 s41_42
private theorem s39_42 : Sum (candidate 5) 40257 576 (-308950) := join (a:=40257) (n:=192) (m:=384) (z:=(-126289)) (w:=(-182661)) s39_40 s40_42
private theorem s36_42 : Sum (candidate 5) 39681 1152 (-688031) := join (a:=39681) (n:=576) (m:=576) (z:=(-379081)) (w:=(-308950)) s36_39 s39_42
private theorem s31_42 : Sum (candidate 5) 38721 2112 (-1174708) := join (a:=38721) (n:=960) (m:=1152) (z:=(-486677)) (w:=(-688031)) s31_36 s36_42
private theorem s21_42 : Sum (candidate 5) 36801 4032 (-2349125) := join (a:=36801) (n:=1920) (m:=2112) (z:=(-1174417)) (w:=(-1174708)) s21_31 s31_42
private theorem s0_42 : Sum (candidate 5) 32769 8064 (-1902063) := join (a:=32769) (n:=4032) (m:=4032) (z:=447062) (w:=(-2349125)) s0_21 s21_42
private theorem s42_43 : Sum (candidate 5) 40833 192 (-55661) := checked (by decide +kernel)
private theorem s43_44 : Sum (candidate 5) 41025 192 (-39679) := checked (by decide +kernel)
private theorem s42_44 : Sum (candidate 5) 40833 384 (-95340) := join (a:=40833) (n:=192) (m:=192) (z:=(-55661)) (w:=(-39679)) s42_43 s43_44
private theorem s44_45 : Sum (candidate 5) 41217 192 (-39168) := checked (by decide +kernel)
private theorem s45_46 : Sum (candidate 5) 41409 192 (-21818) := checked (by decide +kernel)
private theorem s46_47 : Sum (candidate 5) 41601 192 (-17637) := checked (by decide +kernel)
private theorem s45_47 : Sum (candidate 5) 41409 384 (-39455) := join (a:=41409) (n:=192) (m:=192) (z:=(-21818)) (w:=(-17637)) s45_46 s46_47
private theorem s44_47 : Sum (candidate 5) 41217 576 (-78623) := join (a:=41217) (n:=192) (m:=384) (z:=(-39168)) (w:=(-39455)) s44_45 s45_47
private theorem s42_47 : Sum (candidate 5) 40833 960 (-173963) := join (a:=40833) (n:=384) (m:=576) (z:=(-95340)) (w:=(-78623)) s42_44 s44_47
private theorem s47_48 : Sum (candidate 5) 41793 192 (-14151) := checked (by decide +kernel)
private theorem s48_49 : Sum (candidate 5) 41985 192 (-21736) := checked (by decide +kernel)
private theorem s47_49 : Sum (candidate 5) 41793 384 (-35887) := join (a:=41793) (n:=192) (m:=192) (z:=(-14151)) (w:=(-21736)) s47_48 s48_49
private theorem s49_50 : Sum (candidate 5) 42177 192 (-6965) := checked (by decide +kernel)
private theorem s50_51 : Sum (candidate 5) 42369 192 (-13000) := checked (by decide +kernel)
private theorem s51_52 : Sum (candidate 5) 42561 192 2044 := checked (by decide +kernel)
private theorem s50_52 : Sum (candidate 5) 42369 384 (-10956) := join (a:=42369) (n:=192) (m:=192) (z:=(-13000)) (w:=2044) s50_51 s51_52
private theorem s49_52 : Sum (candidate 5) 42177 576 (-17921) := join (a:=42177) (n:=192) (m:=384) (z:=(-6965)) (w:=(-10956)) s49_50 s50_52
private theorem s47_52 : Sum (candidate 5) 41793 960 (-53808) := join (a:=41793) (n:=384) (m:=576) (z:=(-35887)) (w:=(-17921)) s47_49 s49_52
private theorem s42_52 : Sum (candidate 5) 40833 1920 (-227771) := join (a:=40833) (n:=960) (m:=960) (z:=(-173963)) (w:=(-53808)) s42_47 s47_52
private theorem s52_53 : Sum (candidate 5) 42753 192 41724 := checked (by decide +kernel)
private theorem s53_54 : Sum (candidate 5) 42945 192 31873 := checked (by decide +kernel)
private theorem s52_54 : Sum (candidate 5) 42753 384 73597 := join (a:=42753) (n:=192) (m:=192) (z:=41724) (w:=31873) s52_53 s53_54
private theorem s54_55 : Sum (candidate 5) 43137 192 48772 := checked (by decide +kernel)
private theorem s55_56 : Sum (candidate 5) 43329 192 49532 := checked (by decide +kernel)
private theorem s56_57 : Sum (candidate 5) 43521 192 62427 := checked (by decide +kernel)
private theorem s55_57 : Sum (candidate 5) 43329 384 111959 := join (a:=43329) (n:=192) (m:=192) (z:=49532) (w:=62427) s55_56 s56_57
private theorem s54_57 : Sum (candidate 5) 43137 576 160731 := join (a:=43137) (n:=192) (m:=384) (z:=48772) (w:=111959) s54_55 s55_57
private theorem s52_57 : Sum (candidate 5) 42753 960 234328 := join (a:=42753) (n:=384) (m:=576) (z:=73597) (w:=160731) s52_54 s54_57
private theorem s57_58 : Sum (candidate 5) 43713 192 79787 := checked (by decide +kernel)
private theorem s58_59 : Sum (candidate 5) 43905 192 98623 := checked (by decide +kernel)
private theorem s59_60 : Sum (candidate 5) 44097 192 61751 := checked (by decide +kernel)
private theorem s58_60 : Sum (candidate 5) 43905 384 160374 := join (a:=43905) (n:=192) (m:=192) (z:=98623) (w:=61751) s58_59 s59_60
private theorem s57_60 : Sum (candidate 5) 43713 576 240161 := join (a:=43713) (n:=192) (m:=384) (z:=79787) (w:=160374) s57_58 s58_60
private theorem s60_61 : Sum (candidate 5) 44289 192 42510 := checked (by decide +kernel)
private theorem s61_62 : Sum (candidate 5) 44481 192 53588 := checked (by decide +kernel)
private theorem s62_63 : Sum (candidate 5) 44673 192 49157 := checked (by decide +kernel)
private theorem s61_63 : Sum (candidate 5) 44481 384 102745 := join (a:=44481) (n:=192) (m:=192) (z:=53588) (w:=49157) s61_62 s62_63
private theorem s60_63 : Sum (candidate 5) 44289 576 145255 := join (a:=44289) (n:=192) (m:=384) (z:=42510) (w:=102745) s60_61 s61_63
private theorem s57_63 : Sum (candidate 5) 43713 1152 385416 := join (a:=43713) (n:=576) (m:=576) (z:=240161) (w:=145255) s57_60 s60_63
private theorem s52_63 : Sum (candidate 5) 42753 2112 619744 := join (a:=42753) (n:=960) (m:=1152) (z:=234328) (w:=385416) s52_57 s57_63
private theorem s42_63 : Sum (candidate 5) 40833 4032 391973 := join (a:=40833) (n:=1920) (m:=2112) (z:=(-227771)) (w:=619744) s42_52 s52_63
private theorem s63_64 : Sum (candidate 5) 44865 192 38918 := checked (by decide +kernel)
private theorem s64_65 : Sum (candidate 5) 45057 192 66164 := checked (by decide +kernel)
private theorem s63_65 : Sum (candidate 5) 44865 384 105082 := join (a:=44865) (n:=192) (m:=192) (z:=38918) (w:=66164) s63_64 s64_65
private theorem s65_66 : Sum (candidate 5) 45249 192 90895 := checked (by decide +kernel)
private theorem s66_67 : Sum (candidate 5) 45441 192 106530 := checked (by decide +kernel)
private theorem s67_68 : Sum (candidate 5) 45633 192 105607 := checked (by decide +kernel)
private theorem s66_68 : Sum (candidate 5) 45441 384 212137 := join (a:=45441) (n:=192) (m:=192) (z:=106530) (w:=105607) s66_67 s67_68
private theorem s65_68 : Sum (candidate 5) 45249 576 303032 := join (a:=45249) (n:=192) (m:=384) (z:=90895) (w:=212137) s65_66 s66_68
private theorem s63_68 : Sum (candidate 5) 44865 960 408114 := join (a:=44865) (n:=384) (m:=576) (z:=105082) (w:=303032) s63_65 s65_68
private theorem s68_69 : Sum (candidate 5) 45825 192 103724 := checked (by decide +kernel)
private theorem s69_70 : Sum (candidate 5) 46017 192 96755 := checked (by decide +kernel)
private theorem s70_71 : Sum (candidate 5) 46209 192 98594 := checked (by decide +kernel)
private theorem s69_71 : Sum (candidate 5) 46017 384 195349 := join (a:=46017) (n:=192) (m:=192) (z:=96755) (w:=98594) s69_70 s70_71
private theorem s68_71 : Sum (candidate 5) 45825 576 299073 := join (a:=45825) (n:=192) (m:=384) (z:=103724) (w:=195349) s68_69 s69_71
private theorem s71_72 : Sum (candidate 5) 46401 192 73734 := checked (by decide +kernel)
private theorem s72_73 : Sum (candidate 5) 46593 192 45624 := checked (by decide +kernel)
private theorem s73_74 : Sum (candidate 5) 46785 192 30642 := checked (by decide +kernel)
private theorem s72_74 : Sum (candidate 5) 46593 384 76266 := join (a:=46593) (n:=192) (m:=192) (z:=45624) (w:=30642) s72_73 s73_74
private theorem s71_74 : Sum (candidate 5) 46401 576 150000 := join (a:=46401) (n:=192) (m:=384) (z:=73734) (w:=76266) s71_72 s72_74
private theorem s68_74 : Sum (candidate 5) 45825 1152 449073 := join (a:=45825) (n:=576) (m:=576) (z:=299073) (w:=150000) s68_71 s71_74
private theorem s63_74 : Sum (candidate 5) 44865 2112 857187 := join (a:=44865) (n:=960) (m:=1152) (z:=408114) (w:=449073) s63_68 s68_74
private theorem s74_75 : Sum (candidate 5) 46977 192 41114 := checked (by decide +kernel)
private theorem s75_76 : Sum (candidate 5) 47169 192 59750 := checked (by decide +kernel)
private theorem s74_76 : Sum (candidate 5) 46977 384 100864 := join (a:=46977) (n:=192) (m:=192) (z:=41114) (w:=59750) s74_75 s75_76
private theorem s76_77 : Sum (candidate 5) 47361 192 52001 := checked (by decide +kernel)
private theorem s77_78 : Sum (candidate 5) 47553 192 45969 := checked (by decide +kernel)
private theorem s78_79 : Sum (candidate 5) 47745 192 41396 := checked (by decide +kernel)
private theorem s77_79 : Sum (candidate 5) 47553 384 87365 := join (a:=47553) (n:=192) (m:=192) (z:=45969) (w:=41396) s77_78 s78_79
private theorem s76_79 : Sum (candidate 5) 47361 576 139366 := join (a:=47361) (n:=192) (m:=384) (z:=52001) (w:=87365) s76_77 s77_79
private theorem s74_79 : Sum (candidate 5) 46977 960 240230 := join (a:=46977) (n:=384) (m:=576) (z:=100864) (w:=139366) s74_76 s76_79
private theorem s79_80 : Sum (candidate 5) 47937 192 43789 := checked (by decide +kernel)
private theorem s80_81 : Sum (candidate 5) 48129 192 55689 := checked (by decide +kernel)
private theorem s81_82 : Sum (candidate 5) 48321 192 54216 := checked (by decide +kernel)
private theorem s80_82 : Sum (candidate 5) 48129 384 109905 := join (a:=48129) (n:=192) (m:=192) (z:=55689) (w:=54216) s80_81 s81_82
private theorem s79_82 : Sum (candidate 5) 47937 576 153694 := join (a:=47937) (n:=192) (m:=384) (z:=43789) (w:=109905) s79_80 s80_82
private theorem s82_83 : Sum (candidate 5) 48513 192 26068 := checked (by decide +kernel)
private theorem s83_84 : Sum (candidate 5) 48705 192 9158 := checked (by decide +kernel)
private theorem s84_85 : Sum (candidate 5) 48897 192 22108 := checked (by decide +kernel)
private theorem s83_85 : Sum (candidate 5) 48705 384 31266 := join (a:=48705) (n:=192) (m:=192) (z:=9158) (w:=22108) s83_84 s84_85
private theorem s82_85 : Sum (candidate 5) 48513 576 57334 := join (a:=48513) (n:=192) (m:=384) (z:=26068) (w:=31266) s82_83 s83_85
private theorem s79_85 : Sum (candidate 5) 47937 1152 211028 := join (a:=47937) (n:=576) (m:=576) (z:=153694) (w:=57334) s79_82 s82_85
private theorem s74_85 : Sum (candidate 5) 46977 2112 451258 := join (a:=46977) (n:=960) (m:=1152) (z:=240230) (w:=211028) s74_79 s79_85
private theorem s63_85 : Sum (candidate 5) 44865 4224 1308445 := join (a:=44865) (n:=2112) (m:=2112) (z:=857187) (w:=451258) s63_74 s74_85
private theorem s42_85 : Sum (candidate 5) 40833 8256 1700418 := join (a:=40833) (n:=4032) (m:=4224) (z:=391973) (w:=1308445) s42_63 s63_85
private theorem s0_85 : Sum (candidate 5) 32769 16320 (-201645) := join (a:=32769) (n:=8064) (m:=8256) (z:=(-1902063)) (w:=1700418) s0_42 s42_85
private theorem s85_86 : Sum (candidate 5) 49089 192 34294 := checked (by decide +kernel)
private theorem s86_87 : Sum (candidate 5) 49281 192 24254 := checked (by decide +kernel)
private theorem s85_87 : Sum (candidate 5) 49089 384 58548 := join (a:=49089) (n:=192) (m:=192) (z:=34294) (w:=24254) s85_86 s86_87
private theorem s87_88 : Sum (candidate 5) 49473 192 50353 := checked (by decide +kernel)
private theorem s88_89 : Sum (candidate 5) 49665 192 48409 := checked (by decide +kernel)
private theorem s89_90 : Sum (candidate 5) 49857 192 38286 := checked (by decide +kernel)
private theorem s88_90 : Sum (candidate 5) 49665 384 86695 := join (a:=49665) (n:=192) (m:=192) (z:=48409) (w:=38286) s88_89 s89_90
private theorem s87_90 : Sum (candidate 5) 49473 576 137048 := join (a:=49473) (n:=192) (m:=384) (z:=50353) (w:=86695) s87_88 s88_90
private theorem s85_90 : Sum (candidate 5) 49089 960 195596 := join (a:=49089) (n:=384) (m:=576) (z:=58548) (w:=137048) s85_87 s87_90
private theorem s90_91 : Sum (candidate 5) 50049 192 21796 := checked (by decide +kernel)
private theorem s91_92 : Sum (candidate 5) 50241 192 17092 := checked (by decide +kernel)
private theorem s90_92 : Sum (candidate 5) 50049 384 38888 := join (a:=50049) (n:=192) (m:=192) (z:=21796) (w:=17092) s90_91 s91_92
private theorem s92_93 : Sum (candidate 5) 50433 192 (-4917) := checked (by decide +kernel)
private theorem s93_94 : Sum (candidate 5) 50625 192 2082 := checked (by decide +kernel)
private theorem s94_95 : Sum (candidate 5) 50817 192 27991 := checked (by decide +kernel)
private theorem s93_95 : Sum (candidate 5) 50625 384 30073 := join (a:=50625) (n:=192) (m:=192) (z:=2082) (w:=27991) s93_94 s94_95
private theorem s92_95 : Sum (candidate 5) 50433 576 25156 := join (a:=50433) (n:=192) (m:=384) (z:=(-4917)) (w:=30073) s92_93 s93_95
private theorem s90_95 : Sum (candidate 5) 50049 960 64044 := join (a:=50049) (n:=384) (m:=576) (z:=38888) (w:=25156) s90_92 s92_95
private theorem s85_95 : Sum (candidate 5) 49089 1920 259640 := join (a:=49089) (n:=960) (m:=960) (z:=195596) (w:=64044) s85_90 s90_95
private theorem s95_96 : Sum (candidate 5) 51009 192 35964 := checked (by decide +kernel)
private theorem s96_97 : Sum (candidate 5) 51201 192 28397 := checked (by decide +kernel)
private theorem s95_97 : Sum (candidate 5) 51009 384 64361 := join (a:=51009) (n:=192) (m:=192) (z:=35964) (w:=28397) s95_96 s96_97
private theorem s97_98 : Sum (candidate 5) 51393 192 27902 := checked (by decide +kernel)
private theorem s98_99 : Sum (candidate 5) 51585 192 37443 := checked (by decide +kernel)
private theorem s99_100 : Sum (candidate 5) 51777 192 30948 := checked (by decide +kernel)
private theorem s98_100 : Sum (candidate 5) 51585 384 68391 := join (a:=51585) (n:=192) (m:=192) (z:=37443) (w:=30948) s98_99 s99_100
private theorem s97_100 : Sum (candidate 5) 51393 576 96293 := join (a:=51393) (n:=192) (m:=384) (z:=27902) (w:=68391) s97_98 s98_100
private theorem s95_100 : Sum (candidate 5) 51009 960 160654 := join (a:=51009) (n:=384) (m:=576) (z:=64361) (w:=96293) s95_97 s97_100
private theorem s100_101 : Sum (candidate 5) 51969 192 19736 := checked (by decide +kernel)
private theorem s101_102 : Sum (candidate 5) 52161 192 14133 := checked (by decide +kernel)
private theorem s102_103 : Sum (candidate 5) 52353 192 26234 := checked (by decide +kernel)
private theorem s101_103 : Sum (candidate 5) 52161 384 40367 := join (a:=52161) (n:=192) (m:=192) (z:=14133) (w:=26234) s101_102 s102_103
private theorem s100_103 : Sum (candidate 5) 51969 576 60103 := join (a:=51969) (n:=192) (m:=384) (z:=19736) (w:=40367) s100_101 s101_103
private theorem s103_104 : Sum (candidate 5) 52545 192 33058 := checked (by decide +kernel)
private theorem s104_105 : Sum (candidate 5) 52737 192 32901 := checked (by decide +kernel)
private theorem s105_106 : Sum (candidate 5) 52929 192 19490 := checked (by decide +kernel)
private theorem s104_106 : Sum (candidate 5) 52737 384 52391 := join (a:=52737) (n:=192) (m:=192) (z:=32901) (w:=19490) s104_105 s105_106
private theorem s103_106 : Sum (candidate 5) 52545 576 85449 := join (a:=52545) (n:=192) (m:=384) (z:=33058) (w:=52391) s103_104 s104_106
private theorem s100_106 : Sum (candidate 5) 51969 1152 145552 := join (a:=51969) (n:=576) (m:=576) (z:=60103) (w:=85449) s100_103 s103_106
private theorem s95_106 : Sum (candidate 5) 51009 2112 306206 := join (a:=51009) (n:=960) (m:=1152) (z:=160654) (w:=145552) s95_100 s100_106
private theorem s85_106 : Sum (candidate 5) 49089 4032 565846 := join (a:=49089) (n:=1920) (m:=2112) (z:=259640) (w:=306206) s85_95 s95_106
private theorem s106_107 : Sum (candidate 5) 53121 192 (-14120) := checked (by decide +kernel)
private theorem s107_108 : Sum (candidate 5) 53313 192 (-21832) := checked (by decide +kernel)
private theorem s106_108 : Sum (candidate 5) 53121 384 (-35952) := join (a:=53121) (n:=192) (m:=192) (z:=(-14120)) (w:=(-21832)) s106_107 s107_108
private theorem s108_109 : Sum (candidate 5) 53505 192 (-28736) := checked (by decide +kernel)
private theorem s109_110 : Sum (candidate 5) 53697 192 (-4780) := checked (by decide +kernel)
private theorem s110_111 : Sum (candidate 5) 53889 192 (-5498) := checked (by decide +kernel)
private theorem s109_111 : Sum (candidate 5) 53697 384 (-10278) := join (a:=53697) (n:=192) (m:=192) (z:=(-4780)) (w:=(-5498)) s109_110 s110_111
private theorem s108_111 : Sum (candidate 5) 53505 576 (-39014) := join (a:=53505) (n:=192) (m:=384) (z:=(-28736)) (w:=(-10278)) s108_109 s109_111
private theorem s106_111 : Sum (candidate 5) 53121 960 (-74966) := join (a:=53121) (n:=384) (m:=576) (z:=(-35952)) (w:=(-39014)) s106_108 s108_111
private theorem s111_112 : Sum (candidate 5) 54081 192 7635 := checked (by decide +kernel)
private theorem s112_113 : Sum (candidate 5) 54273 192 14399 := checked (by decide +kernel)
private theorem s113_114 : Sum (candidate 5) 54465 192 37847 := checked (by decide +kernel)
private theorem s112_114 : Sum (candidate 5) 54273 384 52246 := join (a:=54273) (n:=192) (m:=192) (z:=14399) (w:=37847) s112_113 s113_114
private theorem s111_114 : Sum (candidate 5) 54081 576 59881 := join (a:=54081) (n:=192) (m:=384) (z:=7635) (w:=52246) s111_112 s112_114
private theorem s114_115 : Sum (candidate 5) 54657 192 29460 := checked (by decide +kernel)
private theorem s115_116 : Sum (candidate 5) 54849 192 2673 := checked (by decide +kernel)
private theorem s116_117 : Sum (candidate 5) 55041 192 (-3384) := checked (by decide +kernel)
private theorem s115_117 : Sum (candidate 5) 54849 384 (-711) := join (a:=54849) (n:=192) (m:=192) (z:=2673) (w:=(-3384)) s115_116 s116_117
private theorem s114_117 : Sum (candidate 5) 54657 576 28749 := join (a:=54657) (n:=192) (m:=384) (z:=29460) (w:=(-711)) s114_115 s115_117
private theorem s111_117 : Sum (candidate 5) 54081 1152 88630 := join (a:=54081) (n:=576) (m:=576) (z:=59881) (w:=28749) s111_114 s114_117
private theorem s106_117 : Sum (candidate 5) 53121 2112 13664 := join (a:=53121) (n:=960) (m:=1152) (z:=(-74966)) (w:=88630) s106_111 s111_117
private theorem s117_118 : Sum (candidate 5) 55233 192 11324 := checked (by decide +kernel)
private theorem s118_119 : Sum (candidate 5) 55425 192 31905 := checked (by decide +kernel)
private theorem s117_119 : Sum (candidate 5) 55233 384 43229 := join (a:=55233) (n:=192) (m:=192) (z:=11324) (w:=31905) s117_118 s118_119
private theorem s119_120 : Sum (candidate 5) 55617 192 33471 := checked (by decide +kernel)
private theorem s120_121 : Sum (candidate 5) 55809 192 36223 := checked (by decide +kernel)
private theorem s121_122 : Sum (candidate 5) 56001 192 43860 := checked (by decide +kernel)
private theorem s120_122 : Sum (candidate 5) 55809 384 80083 := join (a:=55809) (n:=192) (m:=192) (z:=36223) (w:=43860) s120_121 s121_122
private theorem s119_122 : Sum (candidate 5) 55617 576 113554 := join (a:=55617) (n:=192) (m:=384) (z:=33471) (w:=80083) s119_120 s120_122
private theorem s117_122 : Sum (candidate 5) 55233 960 156783 := join (a:=55233) (n:=384) (m:=576) (z:=43229) (w:=113554) s117_119 s119_122
private theorem s122_123 : Sum (candidate 5) 56193 192 40891 := checked (by decide +kernel)
private theorem s123_124 : Sum (candidate 5) 56385 192 14620 := checked (by decide +kernel)
private theorem s124_125 : Sum (candidate 5) 56577 192 (-10918) := checked (by decide +kernel)
private theorem s123_125 : Sum (candidate 5) 56385 384 3702 := join (a:=56385) (n:=192) (m:=192) (z:=14620) (w:=(-10918)) s123_124 s124_125
private theorem s122_125 : Sum (candidate 5) 56193 576 44593 := join (a:=56193) (n:=192) (m:=384) (z:=40891) (w:=3702) s122_123 s123_125
private theorem s125_126 : Sum (candidate 5) 56769 192 (-17597) := checked (by decide +kernel)
private theorem s126_127 : Sum (candidate 5) 56961 192 (-14009) := checked (by decide +kernel)
private theorem s127_128 : Sum (candidate 5) 57153 192 (-39304) := checked (by decide +kernel)
private theorem s126_128 : Sum (candidate 5) 56961 384 (-53313) := join (a:=56961) (n:=192) (m:=192) (z:=(-14009)) (w:=(-39304)) s126_127 s127_128
private theorem s125_128 : Sum (candidate 5) 56769 576 (-70910) := join (a:=56769) (n:=192) (m:=384) (z:=(-17597)) (w:=(-53313)) s125_126 s126_128
private theorem s122_128 : Sum (candidate 5) 56193 1152 (-26317) := join (a:=56193) (n:=576) (m:=576) (z:=44593) (w:=(-70910)) s122_125 s125_128
private theorem s117_128 : Sum (candidate 5) 55233 2112 130466 := join (a:=55233) (n:=960) (m:=1152) (z:=156783) (w:=(-26317)) s117_122 s122_128
private theorem s106_128 : Sum (candidate 5) 53121 4224 144130 := join (a:=53121) (n:=2112) (m:=2112) (z:=13664) (w:=130466) s106_117 s117_128
private theorem s85_128 : Sum (candidate 5) 49089 8256 709976 := join (a:=49089) (n:=4032) (m:=4224) (z:=565846) (w:=144130) s85_106 s106_128
private theorem s128_129 : Sum (candidate 5) 57345 192 (-66943) := checked (by decide +kernel)
private theorem s129_130 : Sum (candidate 5) 57537 192 (-94470) := checked (by decide +kernel)
private theorem s128_130 : Sum (candidate 5) 57345 384 (-161413) := join (a:=57345) (n:=192) (m:=192) (z:=(-66943)) (w:=(-94470)) s128_129 s129_130
private theorem s130_131 : Sum (candidate 5) 57729 192 (-95838) := checked (by decide +kernel)
private theorem s131_132 : Sum (candidate 5) 57921 192 (-101031) := checked (by decide +kernel)
private theorem s132_133 : Sum (candidate 5) 58113 192 (-82911) := checked (by decide +kernel)
private theorem s131_133 : Sum (candidate 5) 57921 384 (-183942) := join (a:=57921) (n:=192) (m:=192) (z:=(-101031)) (w:=(-82911)) s131_132 s132_133
private theorem s130_133 : Sum (candidate 5) 57729 576 (-279780) := join (a:=57729) (n:=192) (m:=384) (z:=(-95838)) (w:=(-183942)) s130_131 s131_133
private theorem s128_133 : Sum (candidate 5) 57345 960 (-441193) := join (a:=57345) (n:=384) (m:=576) (z:=(-161413)) (w:=(-279780)) s128_130 s130_133
private theorem s133_134 : Sum (candidate 5) 58305 192 (-72995) := checked (by decide +kernel)
private theorem s134_135 : Sum (candidate 5) 58497 192 (-60741) := checked (by decide +kernel)
private theorem s133_135 : Sum (candidate 5) 58305 384 (-133736) := join (a:=58305) (n:=192) (m:=192) (z:=(-72995)) (w:=(-60741)) s133_134 s134_135
private theorem s135_136 : Sum (candidate 5) 58689 192 (-57302) := checked (by decide +kernel)
private theorem s136_137 : Sum (candidate 5) 58881 192 (-73173) := checked (by decide +kernel)
private theorem s137_138 : Sum (candidate 5) 59073 192 (-62132) := checked (by decide +kernel)
private theorem s136_138 : Sum (candidate 5) 58881 384 (-135305) := join (a:=58881) (n:=192) (m:=192) (z:=(-73173)) (w:=(-62132)) s136_137 s137_138
private theorem s135_138 : Sum (candidate 5) 58689 576 (-192607) := join (a:=58689) (n:=192) (m:=384) (z:=(-57302)) (w:=(-135305)) s135_136 s136_138
private theorem s133_138 : Sum (candidate 5) 58305 960 (-326343) := join (a:=58305) (n:=384) (m:=576) (z:=(-133736)) (w:=(-192607)) s133_135 s135_138
private theorem s128_138 : Sum (candidate 5) 57345 1920 (-767536) := join (a:=57345) (n:=960) (m:=960) (z:=(-441193)) (w:=(-326343)) s128_133 s133_138
private theorem s138_139 : Sum (candidate 5) 59265 192 (-51786) := checked (by decide +kernel)
private theorem s139_140 : Sum (candidate 5) 59457 192 (-47135) := checked (by decide +kernel)
private theorem s138_140 : Sum (candidate 5) 59265 384 (-98921) := join (a:=59265) (n:=192) (m:=192) (z:=(-51786)) (w:=(-47135)) s138_139 s139_140
private theorem s140_141 : Sum (candidate 5) 59649 192 (-67500) := checked (by decide +kernel)
private theorem s141_142 : Sum (candidate 5) 59841 192 (-66610) := checked (by decide +kernel)
private theorem s142_143 : Sum (candidate 5) 60033 192 (-82562) := checked (by decide +kernel)
private theorem s141_143 : Sum (candidate 5) 59841 384 (-149172) := join (a:=59841) (n:=192) (m:=192) (z:=(-66610)) (w:=(-82562)) s141_142 s142_143
private theorem s140_143 : Sum (candidate 5) 59649 576 (-216672) := join (a:=59649) (n:=192) (m:=384) (z:=(-67500)) (w:=(-149172)) s140_141 s141_143
private theorem s138_143 : Sum (candidate 5) 59265 960 (-315593) := join (a:=59265) (n:=384) (m:=576) (z:=(-98921)) (w:=(-216672)) s138_140 s140_143
private theorem s143_144 : Sum (candidate 5) 60225 192 (-92846) := checked (by decide +kernel)
private theorem s144_145 : Sum (candidate 5) 60417 192 (-103750) := checked (by decide +kernel)
private theorem s145_146 : Sum (candidate 5) 60609 192 (-117851) := checked (by decide +kernel)
private theorem s144_146 : Sum (candidate 5) 60417 384 (-221601) := join (a:=60417) (n:=192) (m:=192) (z:=(-103750)) (w:=(-117851)) s144_145 s145_146
private theorem s143_146 : Sum (candidate 5) 60225 576 (-314447) := join (a:=60225) (n:=192) (m:=384) (z:=(-92846)) (w:=(-221601)) s143_144 s144_146
private theorem s146_147 : Sum (candidate 5) 60801 192 (-111298) := checked (by decide +kernel)
private theorem s147_148 : Sum (candidate 5) 60993 192 (-108849) := checked (by decide +kernel)
private theorem s148_149 : Sum (candidate 5) 61185 192 (-114326) := checked (by decide +kernel)
private theorem s147_149 : Sum (candidate 5) 60993 384 (-223175) := join (a:=60993) (n:=192) (m:=192) (z:=(-108849)) (w:=(-114326)) s147_148 s148_149
private theorem s146_149 : Sum (candidate 5) 60801 576 (-334473) := join (a:=60801) (n:=192) (m:=384) (z:=(-111298)) (w:=(-223175)) s146_147 s147_149
private theorem s143_149 : Sum (candidate 5) 60225 1152 (-648920) := join (a:=60225) (n:=576) (m:=576) (z:=(-314447)) (w:=(-334473)) s143_146 s146_149
private theorem s138_149 : Sum (candidate 5) 59265 2112 (-964513) := join (a:=59265) (n:=960) (m:=1152) (z:=(-315593)) (w:=(-648920)) s138_143 s143_149
private theorem s128_149 : Sum (candidate 5) 57345 4032 (-1732049) := join (a:=57345) (n:=1920) (m:=2112) (z:=(-767536)) (w:=(-964513)) s128_138 s138_149
private theorem s149_150 : Sum (candidate 5) 61377 192 (-119772) := checked (by decide +kernel)
private theorem s150_151 : Sum (candidate 5) 61569 192 (-123659) := checked (by decide +kernel)
private theorem s149_151 : Sum (candidate 5) 61377 384 (-243431) := join (a:=61377) (n:=192) (m:=192) (z:=(-119772)) (w:=(-123659)) s149_150 s150_151
private theorem s151_152 : Sum (candidate 5) 61761 192 (-121123) := checked (by decide +kernel)
private theorem s152_153 : Sum (candidate 5) 61953 192 (-116646) := checked (by decide +kernel)
private theorem s153_154 : Sum (candidate 5) 62145 192 (-102390) := checked (by decide +kernel)
private theorem s152_154 : Sum (candidate 5) 61953 384 (-219036) := join (a:=61953) (n:=192) (m:=192) (z:=(-116646)) (w:=(-102390)) s152_153 s153_154
private theorem s151_154 : Sum (candidate 5) 61761 576 (-340159) := join (a:=61761) (n:=192) (m:=384) (z:=(-121123)) (w:=(-219036)) s151_152 s152_154
private theorem s149_154 : Sum (candidate 5) 61377 960 (-583590) := join (a:=61377) (n:=384) (m:=576) (z:=(-243431)) (w:=(-340159)) s149_151 s151_154
private theorem s154_155 : Sum (candidate 5) 62337 192 (-93159) := checked (by decide +kernel)
private theorem s155_156 : Sum (candidate 5) 62529 192 (-64188) := checked (by decide +kernel)
private theorem s156_157 : Sum (candidate 5) 62721 192 (-50087) := checked (by decide +kernel)
private theorem s155_157 : Sum (candidate 5) 62529 384 (-114275) := join (a:=62529) (n:=192) (m:=192) (z:=(-64188)) (w:=(-50087)) s155_156 s156_157
private theorem s154_157 : Sum (candidate 5) 62337 576 (-207434) := join (a:=62337) (n:=192) (m:=384) (z:=(-93159)) (w:=(-114275)) s154_155 s155_157
private theorem s157_158 : Sum (candidate 5) 62913 192 (-44393) := checked (by decide +kernel)
private theorem s158_159 : Sum (candidate 5) 63105 192 (-25665) := checked (by decide +kernel)
private theorem s159_160 : Sum (candidate 5) 63297 192 (-19643) := checked (by decide +kernel)
private theorem s158_160 : Sum (candidate 5) 63105 384 (-45308) := join (a:=63105) (n:=192) (m:=192) (z:=(-25665)) (w:=(-19643)) s158_159 s159_160
private theorem s157_160 : Sum (candidate 5) 62913 576 (-89701) := join (a:=62913) (n:=192) (m:=384) (z:=(-44393)) (w:=(-45308)) s157_158 s158_160
private theorem s154_160 : Sum (candidate 5) 62337 1152 (-297135) := join (a:=62337) (n:=576) (m:=576) (z:=(-207434)) (w:=(-89701)) s154_157 s157_160
private theorem s149_160 : Sum (candidate 5) 61377 2112 (-880725) := join (a:=61377) (n:=960) (m:=1152) (z:=(-583590)) (w:=(-297135)) s149_154 s154_160
private theorem s160_161 : Sum (candidate 5) 63489 192 (-8455) := checked (by decide +kernel)
private theorem s161_162 : Sum (candidate 5) 63681 192 (-1446) := checked (by decide +kernel)
private theorem s160_162 : Sum (candidate 5) 63489 384 (-9901) := join (a:=63489) (n:=192) (m:=192) (z:=(-8455)) (w:=(-1446)) s160_161 s161_162
private theorem s162_163 : Sum (candidate 5) 63873 192 8673 := checked (by decide +kernel)
private theorem s163_164 : Sum (candidate 5) 64065 192 17510 := checked (by decide +kernel)
private theorem s164_165 : Sum (candidate 5) 64257 192 30173 := checked (by decide +kernel)
private theorem s163_165 : Sum (candidate 5) 64065 384 47683 := join (a:=64065) (n:=192) (m:=192) (z:=17510) (w:=30173) s163_164 s164_165
private theorem s162_165 : Sum (candidate 5) 63873 576 56356 := join (a:=63873) (n:=192) (m:=384) (z:=8673) (w:=47683) s162_163 s163_165
private theorem s160_165 : Sum (candidate 5) 63489 960 46455 := join (a:=63489) (n:=384) (m:=576) (z:=(-9901)) (w:=56356) s160_162 s162_165
private theorem s165_166 : Sum (candidate 5) 64449 192 36860 := checked (by decide +kernel)
private theorem s166_167 : Sum (candidate 5) 64641 192 40483 := checked (by decide +kernel)
private theorem s167_168 : Sum (candidate 5) 64833 192 46038 := checked (by decide +kernel)
private theorem s166_168 : Sum (candidate 5) 64641 384 86521 := join (a:=64641) (n:=192) (m:=192) (z:=40483) (w:=46038) s166_167 s167_168
private theorem s165_168 : Sum (candidate 5) 64449 576 123381 := join (a:=64449) (n:=192) (m:=384) (z:=36860) (w:=86521) s165_166 s166_168
private theorem s168_169 : Sum (candidate 5) 65025 192 64185 := checked (by decide +kernel)
private theorem s169_170 : Sum (candidate 5) 65217 192 75087 := checked (by decide +kernel)
private theorem s170_171 : Sum (candidate 5) 65409 128 49393 := checked (by decide +kernel)
private theorem s169_171 : Sum (candidate 5) 65217 320 124480 := join (a:=65217) (n:=192) (m:=128) (z:=75087) (w:=49393) s169_170 s170_171
private theorem s168_171 : Sum (candidate 5) 65025 512 188665 := join (a:=65025) (n:=192) (m:=320) (z:=64185) (w:=124480) s168_169 s169_171
private theorem s165_171 : Sum (candidate 5) 64449 1088 312046 := join (a:=64449) (n:=576) (m:=512) (z:=123381) (w:=188665) s165_168 s168_171
private theorem s160_171 : Sum (candidate 5) 63489 2048 358501 := join (a:=63489) (n:=960) (m:=1088) (z:=46455) (w:=312046) s160_165 s165_171
private theorem s149_171 : Sum (candidate 5) 61377 4160 (-522224) := join (a:=61377) (n:=2112) (m:=2048) (z:=(-880725)) (w:=358501) s149_160 s160_171
private theorem s128_171 : Sum (candidate 5) 57345 8192 (-2254273) := join (a:=57345) (n:=4032) (m:=4160) (z:=(-1732049)) (w:=(-522224)) s128_149 s149_171
private theorem s85_171 : Sum (candidate 5) 49089 16448 (-1544297) := join (a:=49089) (n:=8256) (m:=8192) (z:=709976) (w:=(-2254273)) s85_128 s128_171
private theorem s0_171 : Sum (candidate 5) 32769 32768 (-1745942) := join (a:=32769) (n:=16320) (m:=16448) (z:=(-201645)) (w:=(-1544297)) s0_85 s85_171
public theorem bound : Sum (candidate 5) 32769 32768 (-1745942) := s0_171
end ButheNumeric.Rect.RectHead5Part01
