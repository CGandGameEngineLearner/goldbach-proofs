module
public import RectOps
namespace ButheNumeric.Rect.RectHead2Part07
private theorem s0_1 : Sum (candidate 2) 229377 192 (-65645) := checked (by decide +kernel)
private theorem s1_2 : Sum (candidate 2) 229569 192 (-61259) := checked (by decide +kernel)
private theorem s0_2 : Sum (candidate 2) 229377 384 (-126904) := join (a:=229377) (n:=192) (m:=192) (z:=(-65645)) (w:=(-61259)) s0_1 s1_2
private theorem s2_3 : Sum (candidate 2) 229761 192 (-62547) := checked (by decide +kernel)
private theorem s3_4 : Sum (candidate 2) 229953 192 (-65431) := checked (by decide +kernel)
private theorem s4_5 : Sum (candidate 2) 230145 192 (-65316) := checked (by decide +kernel)
private theorem s3_5 : Sum (candidate 2) 229953 384 (-130747) := join (a:=229953) (n:=192) (m:=192) (z:=(-65431)) (w:=(-65316)) s3_4 s4_5
private theorem s2_5 : Sum (candidate 2) 229761 576 (-193294) := join (a:=229761) (n:=192) (m:=384) (z:=(-62547)) (w:=(-130747)) s2_3 s3_5
private theorem s0_5 : Sum (candidate 2) 229377 960 (-320198) := join (a:=229377) (n:=384) (m:=576) (z:=(-126904)) (w:=(-193294)) s0_2 s2_5
private theorem s5_6 : Sum (candidate 2) 230337 192 (-69149) := checked (by decide +kernel)
private theorem s6_7 : Sum (candidate 2) 230529 192 (-67029) := checked (by decide +kernel)
private theorem s5_7 : Sum (candidate 2) 230337 384 (-136178) := join (a:=230337) (n:=192) (m:=192) (z:=(-69149)) (w:=(-67029)) s5_6 s6_7
private theorem s7_8 : Sum (candidate 2) 230721 192 (-68447) := checked (by decide +kernel)
private theorem s8_9 : Sum (candidate 2) 230913 192 (-73540) := checked (by decide +kernel)
private theorem s9_10 : Sum (candidate 2) 231105 192 (-80292) := checked (by decide +kernel)
private theorem s8_10 : Sum (candidate 2) 230913 384 (-153832) := join (a:=230913) (n:=192) (m:=192) (z:=(-73540)) (w:=(-80292)) s8_9 s9_10
private theorem s7_10 : Sum (candidate 2) 230721 576 (-222279) := join (a:=230721) (n:=192) (m:=384) (z:=(-68447)) (w:=(-153832)) s7_8 s8_10
private theorem s5_10 : Sum (candidate 2) 230337 960 (-358457) := join (a:=230337) (n:=384) (m:=576) (z:=(-136178)) (w:=(-222279)) s5_7 s7_10
private theorem s0_10 : Sum (candidate 2) 229377 1920 (-678655) := join (a:=229377) (n:=960) (m:=960) (z:=(-320198)) (w:=(-358457)) s0_5 s5_10
private theorem s10_11 : Sum (candidate 2) 231297 192 (-90014) := checked (by decide +kernel)
private theorem s11_12 : Sum (candidate 2) 231489 192 (-96252) := checked (by decide +kernel)
private theorem s10_12 : Sum (candidate 2) 231297 384 (-186266) := join (a:=231297) (n:=192) (m:=192) (z:=(-90014)) (w:=(-96252)) s10_11 s11_12
private theorem s12_13 : Sum (candidate 2) 231681 192 (-89222) := checked (by decide +kernel)
private theorem s13_14 : Sum (candidate 2) 231873 192 (-85586) := checked (by decide +kernel)
private theorem s14_15 : Sum (candidate 2) 232065 192 (-80036) := checked (by decide +kernel)
private theorem s13_15 : Sum (candidate 2) 231873 384 (-165622) := join (a:=231873) (n:=192) (m:=192) (z:=(-85586)) (w:=(-80036)) s13_14 s14_15
private theorem s12_15 : Sum (candidate 2) 231681 576 (-254844) := join (a:=231681) (n:=192) (m:=384) (z:=(-89222)) (w:=(-165622)) s12_13 s13_15
private theorem s10_15 : Sum (candidate 2) 231297 960 (-441110) := join (a:=231297) (n:=384) (m:=576) (z:=(-186266)) (w:=(-254844)) s10_12 s12_15
private theorem s15_16 : Sum (candidate 2) 232257 192 (-72355) := checked (by decide +kernel)
private theorem s16_17 : Sum (candidate 2) 232449 192 (-75465) := checked (by decide +kernel)
private theorem s17_18 : Sum (candidate 2) 232641 192 (-79205) := checked (by decide +kernel)
private theorem s16_18 : Sum (candidate 2) 232449 384 (-154670) := join (a:=232449) (n:=192) (m:=192) (z:=(-75465)) (w:=(-79205)) s16_17 s17_18
private theorem s15_18 : Sum (candidate 2) 232257 576 (-227025) := join (a:=232257) (n:=192) (m:=384) (z:=(-72355)) (w:=(-154670)) s15_16 s16_18
private theorem s18_19 : Sum (candidate 2) 232833 192 (-82307) := checked (by decide +kernel)
private theorem s19_20 : Sum (candidate 2) 233025 192 (-80690) := checked (by decide +kernel)
private theorem s20_21 : Sum (candidate 2) 233217 192 (-75337) := checked (by decide +kernel)
private theorem s19_21 : Sum (candidate 2) 233025 384 (-156027) := join (a:=233025) (n:=192) (m:=192) (z:=(-80690)) (w:=(-75337)) s19_20 s20_21
private theorem s18_21 : Sum (candidate 2) 232833 576 (-238334) := join (a:=232833) (n:=192) (m:=384) (z:=(-82307)) (w:=(-156027)) s18_19 s19_21
private theorem s15_21 : Sum (candidate 2) 232257 1152 (-465359) := join (a:=232257) (n:=576) (m:=576) (z:=(-227025)) (w:=(-238334)) s15_18 s18_21
private theorem s10_21 : Sum (candidate 2) 231297 2112 (-906469) := join (a:=231297) (n:=960) (m:=1152) (z:=(-441110)) (w:=(-465359)) s10_15 s15_21
private theorem s0_21 : Sum (candidate 2) 229377 4032 (-1585124) := join (a:=229377) (n:=1920) (m:=2112) (z:=(-678655)) (w:=(-906469)) s0_10 s10_21
private theorem s21_22 : Sum (candidate 2) 233409 192 (-68531) := checked (by decide +kernel)
private theorem s22_23 : Sum (candidate 2) 233601 192 (-71039) := checked (by decide +kernel)
private theorem s21_23 : Sum (candidate 2) 233409 384 (-139570) := join (a:=233409) (n:=192) (m:=192) (z:=(-68531)) (w:=(-71039)) s21_22 s22_23
private theorem s23_24 : Sum (candidate 2) 233793 192 (-74151) := checked (by decide +kernel)
private theorem s24_25 : Sum (candidate 2) 233985 192 (-78226) := checked (by decide +kernel)
private theorem s25_26 : Sum (candidate 2) 234177 192 (-86082) := checked (by decide +kernel)
private theorem s24_26 : Sum (candidate 2) 233985 384 (-164308) := join (a:=233985) (n:=192) (m:=192) (z:=(-78226)) (w:=(-86082)) s24_25 s25_26
private theorem s23_26 : Sum (candidate 2) 233793 576 (-238459) := join (a:=233793) (n:=192) (m:=384) (z:=(-74151)) (w:=(-164308)) s23_24 s24_26
private theorem s21_26 : Sum (candidate 2) 233409 960 (-378029) := join (a:=233409) (n:=384) (m:=576) (z:=(-139570)) (w:=(-238459)) s21_23 s23_26
private theorem s26_27 : Sum (candidate 2) 234369 192 (-88797) := checked (by decide +kernel)
private theorem s27_28 : Sum (candidate 2) 234561 192 (-82095) := checked (by decide +kernel)
private theorem s26_28 : Sum (candidate 2) 234369 384 (-170892) := join (a:=234369) (n:=192) (m:=192) (z:=(-88797)) (w:=(-82095)) s26_27 s27_28
private theorem s28_29 : Sum (candidate 2) 234753 192 (-80703) := checked (by decide +kernel)
private theorem s29_30 : Sum (candidate 2) 234945 192 (-81059) := checked (by decide +kernel)
private theorem s30_31 : Sum (candidate 2) 235137 192 (-81811) := checked (by decide +kernel)
private theorem s29_31 : Sum (candidate 2) 234945 384 (-162870) := join (a:=234945) (n:=192) (m:=192) (z:=(-81059)) (w:=(-81811)) s29_30 s30_31
private theorem s28_31 : Sum (candidate 2) 234753 576 (-243573) := join (a:=234753) (n:=192) (m:=384) (z:=(-80703)) (w:=(-162870)) s28_29 s29_31
private theorem s26_31 : Sum (candidate 2) 234369 960 (-414465) := join (a:=234369) (n:=384) (m:=576) (z:=(-170892)) (w:=(-243573)) s26_28 s28_31
private theorem s21_31 : Sum (candidate 2) 233409 1920 (-792494) := join (a:=233409) (n:=960) (m:=960) (z:=(-378029)) (w:=(-414465)) s21_26 s26_31
private theorem s31_32 : Sum (candidate 2) 235329 192 (-79823) := checked (by decide +kernel)
private theorem s32_33 : Sum (candidate 2) 235521 192 (-73546) := checked (by decide +kernel)
private theorem s31_33 : Sum (candidate 2) 235329 384 (-153369) := join (a:=235329) (n:=192) (m:=192) (z:=(-79823)) (w:=(-73546)) s31_32 s32_33
private theorem s33_34 : Sum (candidate 2) 235713 192 (-75344) := checked (by decide +kernel)
private theorem s34_35 : Sum (candidate 2) 235905 192 (-78155) := checked (by decide +kernel)
private theorem s35_36 : Sum (candidate 2) 236097 192 (-78299) := checked (by decide +kernel)
private theorem s34_36 : Sum (candidate 2) 235905 384 (-156454) := join (a:=235905) (n:=192) (m:=192) (z:=(-78155)) (w:=(-78299)) s34_35 s35_36
private theorem s33_36 : Sum (candidate 2) 235713 576 (-231798) := join (a:=235713) (n:=192) (m:=384) (z:=(-75344)) (w:=(-156454)) s33_34 s34_36
private theorem s31_36 : Sum (candidate 2) 235329 960 (-385167) := join (a:=235329) (n:=384) (m:=576) (z:=(-153369)) (w:=(-231798)) s31_33 s33_36
private theorem s36_37 : Sum (candidate 2) 236289 192 (-78424) := checked (by decide +kernel)
private theorem s37_38 : Sum (candidate 2) 236481 192 (-84021) := checked (by decide +kernel)
private theorem s38_39 : Sum (candidate 2) 236673 192 (-93907) := checked (by decide +kernel)
private theorem s37_39 : Sum (candidate 2) 236481 384 (-177928) := join (a:=236481) (n:=192) (m:=192) (z:=(-84021)) (w:=(-93907)) s37_38 s38_39
private theorem s36_39 : Sum (candidate 2) 236289 576 (-256352) := join (a:=236289) (n:=192) (m:=384) (z:=(-78424)) (w:=(-177928)) s36_37 s37_39
private theorem s39_40 : Sum (candidate 2) 236865 192 (-91173) := checked (by decide +kernel)
private theorem s40_41 : Sum (candidate 2) 237057 192 (-86382) := checked (by decide +kernel)
private theorem s41_42 : Sum (candidate 2) 237249 192 (-86435) := checked (by decide +kernel)
private theorem s40_42 : Sum (candidate 2) 237057 384 (-172817) := join (a:=237057) (n:=192) (m:=192) (z:=(-86382)) (w:=(-86435)) s40_41 s41_42
private theorem s39_42 : Sum (candidate 2) 236865 576 (-263990) := join (a:=236865) (n:=192) (m:=384) (z:=(-91173)) (w:=(-172817)) s39_40 s40_42
private theorem s36_42 : Sum (candidate 2) 236289 1152 (-520342) := join (a:=236289) (n:=576) (m:=576) (z:=(-256352)) (w:=(-263990)) s36_39 s39_42
private theorem s31_42 : Sum (candidate 2) 235329 2112 (-905509) := join (a:=235329) (n:=960) (m:=1152) (z:=(-385167)) (w:=(-520342)) s31_36 s36_42
private theorem s21_42 : Sum (candidate 2) 233409 4032 (-1698003) := join (a:=233409) (n:=1920) (m:=2112) (z:=(-792494)) (w:=(-905509)) s21_31 s31_42
private theorem s0_42 : Sum (candidate 2) 229377 8064 (-3283127) := join (a:=229377) (n:=4032) (m:=4032) (z:=(-1585124)) (w:=(-1698003)) s0_21 s21_42
private theorem s42_43 : Sum (candidate 2) 237441 192 (-84213) := checked (by decide +kernel)
private theorem s43_44 : Sum (candidate 2) 237633 192 (-80010) := checked (by decide +kernel)
private theorem s42_44 : Sum (candidate 2) 237441 384 (-164223) := join (a:=237441) (n:=192) (m:=192) (z:=(-84213)) (w:=(-80010)) s42_43 s43_44
private theorem s44_45 : Sum (candidate 2) 237825 192 (-74134) := checked (by decide +kernel)
private theorem s45_46 : Sum (candidate 2) 238017 192 (-70043) := checked (by decide +kernel)
private theorem s46_47 : Sum (candidate 2) 238209 192 (-68802) := checked (by decide +kernel)
private theorem s45_47 : Sum (candidate 2) 238017 384 (-138845) := join (a:=238017) (n:=192) (m:=192) (z:=(-70043)) (w:=(-68802)) s45_46 s46_47
private theorem s44_47 : Sum (candidate 2) 237825 576 (-212979) := join (a:=237825) (n:=192) (m:=384) (z:=(-74134)) (w:=(-138845)) s44_45 s45_47
private theorem s42_47 : Sum (candidate 2) 237441 960 (-377202) := join (a:=237441) (n:=384) (m:=576) (z:=(-164223)) (w:=(-212979)) s42_44 s44_47
private theorem s47_48 : Sum (candidate 2) 238401 192 (-68927) := checked (by decide +kernel)
private theorem s48_49 : Sum (candidate 2) 238593 192 (-70014) := checked (by decide +kernel)
private theorem s47_49 : Sum (candidate 2) 238401 384 (-138941) := join (a:=238401) (n:=192) (m:=192) (z:=(-68927)) (w:=(-70014)) s47_48 s48_49
private theorem s49_50 : Sum (candidate 2) 238785 192 (-69120) := checked (by decide +kernel)
private theorem s50_51 : Sum (candidate 2) 238977 192 (-61909) := checked (by decide +kernel)
private theorem s51_52 : Sum (candidate 2) 239169 192 (-65217) := checked (by decide +kernel)
private theorem s50_52 : Sum (candidate 2) 238977 384 (-127126) := join (a:=238977) (n:=192) (m:=192) (z:=(-61909)) (w:=(-65217)) s50_51 s51_52
private theorem s49_52 : Sum (candidate 2) 238785 576 (-196246) := join (a:=238785) (n:=192) (m:=384) (z:=(-69120)) (w:=(-127126)) s49_50 s50_52
private theorem s47_52 : Sum (candidate 2) 238401 960 (-335187) := join (a:=238401) (n:=384) (m:=576) (z:=(-138941)) (w:=(-196246)) s47_49 s49_52
private theorem s42_52 : Sum (candidate 2) 237441 1920 (-712389) := join (a:=237441) (n:=960) (m:=960) (z:=(-377202)) (w:=(-335187)) s42_47 s47_52
private theorem s52_53 : Sum (candidate 2) 239361 192 (-65789) := checked (by decide +kernel)
private theorem s53_54 : Sum (candidate 2) 239553 192 (-63612) := checked (by decide +kernel)
private theorem s52_54 : Sum (candidate 2) 239361 384 (-129401) := join (a:=239361) (n:=192) (m:=192) (z:=(-65789)) (w:=(-63612)) s52_53 s53_54
private theorem s54_55 : Sum (candidate 2) 239745 192 (-66071) := checked (by decide +kernel)
private theorem s55_56 : Sum (candidate 2) 239937 192 (-64811) := checked (by decide +kernel)
private theorem s56_57 : Sum (candidate 2) 240129 192 (-65364) := checked (by decide +kernel)
private theorem s55_57 : Sum (candidate 2) 239937 384 (-130175) := join (a:=239937) (n:=192) (m:=192) (z:=(-64811)) (w:=(-65364)) s55_56 s56_57
private theorem s54_57 : Sum (candidate 2) 239745 576 (-196246) := join (a:=239745) (n:=192) (m:=384) (z:=(-66071)) (w:=(-130175)) s54_55 s55_57
private theorem s52_57 : Sum (candidate 2) 239361 960 (-325647) := join (a:=239361) (n:=384) (m:=576) (z:=(-129401)) (w:=(-196246)) s52_54 s54_57
private theorem s57_58 : Sum (candidate 2) 240321 192 (-62518) := checked (by decide +kernel)
private theorem s58_59 : Sum (candidate 2) 240513 192 (-52821) := checked (by decide +kernel)
private theorem s59_60 : Sum (candidate 2) 240705 192 (-53666) := checked (by decide +kernel)
private theorem s58_60 : Sum (candidate 2) 240513 384 (-106487) := join (a:=240513) (n:=192) (m:=192) (z:=(-52821)) (w:=(-53666)) s58_59 s59_60
private theorem s57_60 : Sum (candidate 2) 240321 576 (-169005) := join (a:=240321) (n:=192) (m:=384) (z:=(-62518)) (w:=(-106487)) s57_58 s58_60
private theorem s60_61 : Sum (candidate 2) 240897 192 (-57784) := checked (by decide +kernel)
private theorem s61_62 : Sum (candidate 2) 241089 192 (-61658) := checked (by decide +kernel)
private theorem s62_63 : Sum (candidate 2) 241281 192 (-66780) := checked (by decide +kernel)
private theorem s61_63 : Sum (candidate 2) 241089 384 (-128438) := join (a:=241089) (n:=192) (m:=192) (z:=(-61658)) (w:=(-66780)) s61_62 s62_63
private theorem s60_63 : Sum (candidate 2) 240897 576 (-186222) := join (a:=240897) (n:=192) (m:=384) (z:=(-57784)) (w:=(-128438)) s60_61 s61_63
private theorem s57_63 : Sum (candidate 2) 240321 1152 (-355227) := join (a:=240321) (n:=576) (m:=576) (z:=(-169005)) (w:=(-186222)) s57_60 s60_63
private theorem s52_63 : Sum (candidate 2) 239361 2112 (-680874) := join (a:=239361) (n:=960) (m:=1152) (z:=(-325647)) (w:=(-355227)) s52_57 s57_63
private theorem s42_63 : Sum (candidate 2) 237441 4032 (-1393263) := join (a:=237441) (n:=1920) (m:=2112) (z:=(-712389)) (w:=(-680874)) s42_52 s52_63
private theorem s63_64 : Sum (candidate 2) 241473 192 (-63168) := checked (by decide +kernel)
private theorem s64_65 : Sum (candidate 2) 241665 192 (-61107) := checked (by decide +kernel)
private theorem s63_65 : Sum (candidate 2) 241473 384 (-124275) := join (a:=241473) (n:=192) (m:=192) (z:=(-63168)) (w:=(-61107)) s63_64 s64_65
private theorem s65_66 : Sum (candidate 2) 241857 192 (-62353) := checked (by decide +kernel)
private theorem s66_67 : Sum (candidate 2) 242049 192 (-58789) := checked (by decide +kernel)
private theorem s67_68 : Sum (candidate 2) 242241 192 (-50416) := checked (by decide +kernel)
private theorem s66_68 : Sum (candidate 2) 242049 384 (-109205) := join (a:=242049) (n:=192) (m:=192) (z:=(-58789)) (w:=(-50416)) s66_67 s67_68
private theorem s65_68 : Sum (candidate 2) 241857 576 (-171558) := join (a:=241857) (n:=192) (m:=384) (z:=(-62353)) (w:=(-109205)) s65_66 s66_68
private theorem s63_68 : Sum (candidate 2) 241473 960 (-295833) := join (a:=241473) (n:=384) (m:=576) (z:=(-124275)) (w:=(-171558)) s63_65 s65_68
private theorem s68_69 : Sum (candidate 2) 242433 192 (-47153) := checked (by decide +kernel)
private theorem s69_70 : Sum (candidate 2) 242625 192 (-48286) := checked (by decide +kernel)
private theorem s70_71 : Sum (candidate 2) 242817 192 (-52589) := checked (by decide +kernel)
private theorem s69_71 : Sum (candidate 2) 242625 384 (-100875) := join (a:=242625) (n:=192) (m:=192) (z:=(-48286)) (w:=(-52589)) s69_70 s70_71
private theorem s68_71 : Sum (candidate 2) 242433 576 (-148028) := join (a:=242433) (n:=192) (m:=384) (z:=(-47153)) (w:=(-100875)) s68_69 s69_71
private theorem s71_72 : Sum (candidate 2) 243009 192 (-55207) := checked (by decide +kernel)
private theorem s72_73 : Sum (candidate 2) 243201 192 (-57669) := checked (by decide +kernel)
private theorem s73_74 : Sum (candidate 2) 243393 192 (-55136) := checked (by decide +kernel)
private theorem s72_74 : Sum (candidate 2) 243201 384 (-112805) := join (a:=243201) (n:=192) (m:=192) (z:=(-57669)) (w:=(-55136)) s72_73 s73_74
private theorem s71_74 : Sum (candidate 2) 243009 576 (-168012) := join (a:=243009) (n:=192) (m:=384) (z:=(-55207)) (w:=(-112805)) s71_72 s72_74
private theorem s68_74 : Sum (candidate 2) 242433 1152 (-316040) := join (a:=242433) (n:=576) (m:=576) (z:=(-148028)) (w:=(-168012)) s68_71 s71_74
private theorem s63_74 : Sum (candidate 2) 241473 2112 (-611873) := join (a:=241473) (n:=960) (m:=1152) (z:=(-295833)) (w:=(-316040)) s63_68 s68_74
private theorem s74_75 : Sum (candidate 2) 243585 192 (-54734) := checked (by decide +kernel)
private theorem s75_76 : Sum (candidate 2) 243777 192 (-50710) := checked (by decide +kernel)
private theorem s74_76 : Sum (candidate 2) 243585 384 (-105444) := join (a:=243585) (n:=192) (m:=192) (z:=(-54734)) (w:=(-50710)) s74_75 s75_76
private theorem s76_77 : Sum (candidate 2) 243969 192 (-49994) := checked (by decide +kernel)
private theorem s77_78 : Sum (candidate 2) 244161 192 (-52853) := checked (by decide +kernel)
private theorem s78_79 : Sum (candidate 2) 244353 192 (-55819) := checked (by decide +kernel)
private theorem s77_79 : Sum (candidate 2) 244161 384 (-108672) := join (a:=244161) (n:=192) (m:=192) (z:=(-52853)) (w:=(-55819)) s77_78 s78_79
private theorem s76_79 : Sum (candidate 2) 243969 576 (-158666) := join (a:=243969) (n:=192) (m:=384) (z:=(-49994)) (w:=(-108672)) s76_77 s77_79
private theorem s74_79 : Sum (candidate 2) 243585 960 (-264110) := join (a:=243585) (n:=384) (m:=576) (z:=(-105444)) (w:=(-158666)) s74_76 s76_79
private theorem s79_80 : Sum (candidate 2) 244545 192 (-54997) := checked (by decide +kernel)
private theorem s80_81 : Sum (candidate 2) 244737 192 (-57477) := checked (by decide +kernel)
private theorem s81_82 : Sum (candidate 2) 244929 192 (-60019) := checked (by decide +kernel)
private theorem s80_82 : Sum (candidate 2) 244737 384 (-117496) := join (a:=244737) (n:=192) (m:=192) (z:=(-57477)) (w:=(-60019)) s80_81 s81_82
private theorem s79_82 : Sum (candidate 2) 244545 576 (-172493) := join (a:=244545) (n:=192) (m:=384) (z:=(-54997)) (w:=(-117496)) s79_80 s80_82
private theorem s82_83 : Sum (candidate 2) 245121 192 (-66902) := checked (by decide +kernel)
private theorem s83_84 : Sum (candidate 2) 245313 192 (-75354) := checked (by decide +kernel)
private theorem s84_85 : Sum (candidate 2) 245505 192 (-79207) := checked (by decide +kernel)
private theorem s83_85 : Sum (candidate 2) 245313 384 (-154561) := join (a:=245313) (n:=192) (m:=192) (z:=(-75354)) (w:=(-79207)) s83_84 s84_85
private theorem s82_85 : Sum (candidate 2) 245121 576 (-221463) := join (a:=245121) (n:=192) (m:=384) (z:=(-66902)) (w:=(-154561)) s82_83 s83_85
private theorem s79_85 : Sum (candidate 2) 244545 1152 (-393956) := join (a:=244545) (n:=576) (m:=576) (z:=(-172493)) (w:=(-221463)) s79_82 s82_85
private theorem s74_85 : Sum (candidate 2) 243585 2112 (-658066) := join (a:=243585) (n:=960) (m:=1152) (z:=(-264110)) (w:=(-393956)) s74_79 s79_85
private theorem s63_85 : Sum (candidate 2) 241473 4224 (-1269939) := join (a:=241473) (n:=2112) (m:=2112) (z:=(-611873)) (w:=(-658066)) s63_74 s74_85
private theorem s42_85 : Sum (candidate 2) 237441 8256 (-2663202) := join (a:=237441) (n:=4032) (m:=4224) (z:=(-1393263)) (w:=(-1269939)) s42_63 s63_85
private theorem s0_85 : Sum (candidate 2) 229377 16320 (-5946329) := join (a:=229377) (n:=8064) (m:=8256) (z:=(-3283127)) (w:=(-2663202)) s0_42 s42_85
private theorem s85_86 : Sum (candidate 2) 245697 192 (-81205) := checked (by decide +kernel)
private theorem s86_87 : Sum (candidate 2) 245889 192 (-74608) := checked (by decide +kernel)
private theorem s85_87 : Sum (candidate 2) 245697 384 (-155813) := join (a:=245697) (n:=192) (m:=192) (z:=(-81205)) (w:=(-74608)) s85_86 s86_87
private theorem s87_88 : Sum (candidate 2) 246081 192 (-70756) := checked (by decide +kernel)
private theorem s88_89 : Sum (candidate 2) 246273 192 (-64147) := checked (by decide +kernel)
private theorem s89_90 : Sum (candidate 2) 246465 192 (-59237) := checked (by decide +kernel)
private theorem s88_90 : Sum (candidate 2) 246273 384 (-123384) := join (a:=246273) (n:=192) (m:=192) (z:=(-64147)) (w:=(-59237)) s88_89 s89_90
private theorem s87_90 : Sum (candidate 2) 246081 576 (-194140) := join (a:=246081) (n:=192) (m:=384) (z:=(-70756)) (w:=(-123384)) s87_88 s88_90
private theorem s85_90 : Sum (candidate 2) 245697 960 (-349953) := join (a:=245697) (n:=384) (m:=576) (z:=(-155813)) (w:=(-194140)) s85_87 s87_90
private theorem s90_91 : Sum (candidate 2) 246657 192 (-58030) := checked (by decide +kernel)
private theorem s91_92 : Sum (candidate 2) 246849 192 (-64101) := checked (by decide +kernel)
private theorem s90_92 : Sum (candidate 2) 246657 384 (-122131) := join (a:=246657) (n:=192) (m:=192) (z:=(-58030)) (w:=(-64101)) s90_91 s91_92
private theorem s92_93 : Sum (candidate 2) 247041 192 (-69979) := checked (by decide +kernel)
private theorem s93_94 : Sum (candidate 2) 247233 192 (-66981) := checked (by decide +kernel)
private theorem s94_95 : Sum (candidate 2) 247425 192 (-60481) := checked (by decide +kernel)
private theorem s93_95 : Sum (candidate 2) 247233 384 (-127462) := join (a:=247233) (n:=192) (m:=192) (z:=(-66981)) (w:=(-60481)) s93_94 s94_95
private theorem s92_95 : Sum (candidate 2) 247041 576 (-197441) := join (a:=247041) (n:=192) (m:=384) (z:=(-69979)) (w:=(-127462)) s92_93 s93_95
private theorem s90_95 : Sum (candidate 2) 246657 960 (-319572) := join (a:=246657) (n:=384) (m:=576) (z:=(-122131)) (w:=(-197441)) s90_92 s92_95
private theorem s85_95 : Sum (candidate 2) 245697 1920 (-669525) := join (a:=245697) (n:=960) (m:=960) (z:=(-349953)) (w:=(-319572)) s85_90 s90_95
private theorem s95_96 : Sum (candidate 2) 247617 192 (-62464) := checked (by decide +kernel)
private theorem s96_97 : Sum (candidate 2) 247809 192 (-66343) := checked (by decide +kernel)
private theorem s95_97 : Sum (candidate 2) 247617 384 (-128807) := join (a:=247617) (n:=192) (m:=192) (z:=(-62464)) (w:=(-66343)) s95_96 s96_97
private theorem s97_98 : Sum (candidate 2) 248001 192 (-72772) := checked (by decide +kernel)
private theorem s98_99 : Sum (candidate 2) 248193 192 (-63633) := checked (by decide +kernel)
private theorem s99_100 : Sum (candidate 2) 248385 192 (-62445) := checked (by decide +kernel)
private theorem s98_100 : Sum (candidate 2) 248193 384 (-126078) := join (a:=248193) (n:=192) (m:=192) (z:=(-63633)) (w:=(-62445)) s98_99 s99_100
private theorem s97_100 : Sum (candidate 2) 248001 576 (-198850) := join (a:=248001) (n:=192) (m:=384) (z:=(-72772)) (w:=(-126078)) s97_98 s98_100
private theorem s95_100 : Sum (candidate 2) 247617 960 (-327657) := join (a:=247617) (n:=384) (m:=576) (z:=(-128807)) (w:=(-198850)) s95_97 s97_100
private theorem s100_101 : Sum (candidate 2) 248577 192 (-61820) := checked (by decide +kernel)
private theorem s101_102 : Sum (candidate 2) 248769 192 (-59172) := checked (by decide +kernel)
private theorem s102_103 : Sum (candidate 2) 248961 192 (-55790) := checked (by decide +kernel)
private theorem s101_103 : Sum (candidate 2) 248769 384 (-114962) := join (a:=248769) (n:=192) (m:=192) (z:=(-59172)) (w:=(-55790)) s101_102 s102_103
private theorem s100_103 : Sum (candidate 2) 248577 576 (-176782) := join (a:=248577) (n:=192) (m:=384) (z:=(-61820)) (w:=(-114962)) s100_101 s101_103
private theorem s103_104 : Sum (candidate 2) 249153 192 (-56090) := checked (by decide +kernel)
private theorem s104_105 : Sum (candidate 2) 249345 192 (-52671) := checked (by decide +kernel)
private theorem s105_106 : Sum (candidate 2) 249537 192 (-48043) := checked (by decide +kernel)
private theorem s104_106 : Sum (candidate 2) 249345 384 (-100714) := join (a:=249345) (n:=192) (m:=192) (z:=(-52671)) (w:=(-48043)) s104_105 s105_106
private theorem s103_106 : Sum (candidate 2) 249153 576 (-156804) := join (a:=249153) (n:=192) (m:=384) (z:=(-56090)) (w:=(-100714)) s103_104 s104_106
private theorem s100_106 : Sum (candidate 2) 248577 1152 (-333586) := join (a:=248577) (n:=576) (m:=576) (z:=(-176782)) (w:=(-156804)) s100_103 s103_106
private theorem s95_106 : Sum (candidate 2) 247617 2112 (-661243) := join (a:=247617) (n:=960) (m:=1152) (z:=(-327657)) (w:=(-333586)) s95_100 s100_106
private theorem s85_106 : Sum (candidate 2) 245697 4032 (-1330768) := join (a:=245697) (n:=1920) (m:=2112) (z:=(-669525)) (w:=(-661243)) s85_95 s95_106
private theorem s106_107 : Sum (candidate 2) 249729 192 (-46753) := checked (by decide +kernel)
private theorem s107_108 : Sum (candidate 2) 249921 192 (-49981) := checked (by decide +kernel)
private theorem s106_108 : Sum (candidate 2) 249729 384 (-96734) := join (a:=249729) (n:=192) (m:=192) (z:=(-46753)) (w:=(-49981)) s106_107 s107_108
private theorem s108_109 : Sum (candidate 2) 250113 192 (-48497) := checked (by decide +kernel)
private theorem s109_110 : Sum (candidate 2) 250305 192 (-44720) := checked (by decide +kernel)
private theorem s110_111 : Sum (candidate 2) 250497 192 (-42041) := checked (by decide +kernel)
private theorem s109_111 : Sum (candidate 2) 250305 384 (-86761) := join (a:=250305) (n:=192) (m:=192) (z:=(-44720)) (w:=(-42041)) s109_110 s110_111
private theorem s108_111 : Sum (candidate 2) 250113 576 (-135258) := join (a:=250113) (n:=192) (m:=384) (z:=(-48497)) (w:=(-86761)) s108_109 s109_111
private theorem s106_111 : Sum (candidate 2) 249729 960 (-231992) := join (a:=249729) (n:=384) (m:=576) (z:=(-96734)) (w:=(-135258)) s106_108 s108_111
private theorem s111_112 : Sum (candidate 2) 250689 192 (-43330) := checked (by decide +kernel)
private theorem s112_113 : Sum (candidate 2) 250881 192 (-47176) := checked (by decide +kernel)
private theorem s113_114 : Sum (candidate 2) 251073 192 (-49673) := checked (by decide +kernel)
private theorem s112_114 : Sum (candidate 2) 250881 384 (-96849) := join (a:=250881) (n:=192) (m:=192) (z:=(-47176)) (w:=(-49673)) s112_113 s113_114
private theorem s111_114 : Sum (candidate 2) 250689 576 (-140179) := join (a:=250689) (n:=192) (m:=384) (z:=(-43330)) (w:=(-96849)) s111_112 s112_114
private theorem s114_115 : Sum (candidate 2) 251265 192 (-56228) := checked (by decide +kernel)
private theorem s115_116 : Sum (candidate 2) 251457 192 (-55435) := checked (by decide +kernel)
private theorem s116_117 : Sum (candidate 2) 251649 192 (-54780) := checked (by decide +kernel)
private theorem s115_117 : Sum (candidate 2) 251457 384 (-110215) := join (a:=251457) (n:=192) (m:=192) (z:=(-55435)) (w:=(-54780)) s115_116 s116_117
private theorem s114_117 : Sum (candidate 2) 251265 576 (-166443) := join (a:=251265) (n:=192) (m:=384) (z:=(-56228)) (w:=(-110215)) s114_115 s115_117
private theorem s111_117 : Sum (candidate 2) 250689 1152 (-306622) := join (a:=250689) (n:=576) (m:=576) (z:=(-140179)) (w:=(-166443)) s111_114 s114_117
private theorem s106_117 : Sum (candidate 2) 249729 2112 (-538614) := join (a:=249729) (n:=960) (m:=1152) (z:=(-231992)) (w:=(-306622)) s106_111 s111_117
private theorem s117_118 : Sum (candidate 2) 251841 192 (-48910) := checked (by decide +kernel)
private theorem s118_119 : Sum (candidate 2) 252033 192 (-41996) := checked (by decide +kernel)
private theorem s117_119 : Sum (candidate 2) 251841 384 (-90906) := join (a:=251841) (n:=192) (m:=192) (z:=(-48910)) (w:=(-41996)) s117_118 s118_119
private theorem s119_120 : Sum (candidate 2) 252225 192 (-37476) := checked (by decide +kernel)
private theorem s120_121 : Sum (candidate 2) 252417 192 (-36921) := checked (by decide +kernel)
private theorem s121_122 : Sum (candidate 2) 252609 192 (-34293) := checked (by decide +kernel)
private theorem s120_122 : Sum (candidate 2) 252417 384 (-71214) := join (a:=252417) (n:=192) (m:=192) (z:=(-36921)) (w:=(-34293)) s120_121 s121_122
private theorem s119_122 : Sum (candidate 2) 252225 576 (-108690) := join (a:=252225) (n:=192) (m:=384) (z:=(-37476)) (w:=(-71214)) s119_120 s120_122
private theorem s117_122 : Sum (candidate 2) 251841 960 (-199596) := join (a:=251841) (n:=384) (m:=576) (z:=(-90906)) (w:=(-108690)) s117_119 s119_122
private theorem s122_123 : Sum (candidate 2) 252801 192 (-32273) := checked (by decide +kernel)
private theorem s123_124 : Sum (candidate 2) 252993 192 (-32786) := checked (by decide +kernel)
private theorem s124_125 : Sum (candidate 2) 253185 192 (-36931) := checked (by decide +kernel)
private theorem s123_125 : Sum (candidate 2) 252993 384 (-69717) := join (a:=252993) (n:=192) (m:=192) (z:=(-32786)) (w:=(-36931)) s123_124 s124_125
private theorem s122_125 : Sum (candidate 2) 252801 576 (-101990) := join (a:=252801) (n:=192) (m:=384) (z:=(-32273)) (w:=(-69717)) s122_123 s123_125
private theorem s125_126 : Sum (candidate 2) 253377 192 (-40060) := checked (by decide +kernel)
private theorem s126_127 : Sum (candidate 2) 253569 192 (-44167) := checked (by decide +kernel)
private theorem s127_128 : Sum (candidate 2) 253761 192 (-48528) := checked (by decide +kernel)
private theorem s126_128 : Sum (candidate 2) 253569 384 (-92695) := join (a:=253569) (n:=192) (m:=192) (z:=(-44167)) (w:=(-48528)) s126_127 s127_128
private theorem s125_128 : Sum (candidate 2) 253377 576 (-132755) := join (a:=253377) (n:=192) (m:=384) (z:=(-40060)) (w:=(-92695)) s125_126 s126_128
private theorem s122_128 : Sum (candidate 2) 252801 1152 (-234745) := join (a:=252801) (n:=576) (m:=576) (z:=(-101990)) (w:=(-132755)) s122_125 s125_128
private theorem s117_128 : Sum (candidate 2) 251841 2112 (-434341) := join (a:=251841) (n:=960) (m:=1152) (z:=(-199596)) (w:=(-234745)) s117_122 s122_128
private theorem s106_128 : Sum (candidate 2) 249729 4224 (-972955) := join (a:=249729) (n:=2112) (m:=2112) (z:=(-538614)) (w:=(-434341)) s106_117 s117_128
private theorem s85_128 : Sum (candidate 2) 245697 8256 (-2303723) := join (a:=245697) (n:=4032) (m:=4224) (z:=(-1330768)) (w:=(-972955)) s85_106 s106_128
private theorem s128_129 : Sum (candidate 2) 253953 192 (-52362) := checked (by decide +kernel)
private theorem s129_130 : Sum (candidate 2) 254145 192 (-53012) := checked (by decide +kernel)
private theorem s128_130 : Sum (candidate 2) 253953 384 (-105374) := join (a:=253953) (n:=192) (m:=192) (z:=(-52362)) (w:=(-53012)) s128_129 s129_130
private theorem s130_131 : Sum (candidate 2) 254337 192 (-53457) := checked (by decide +kernel)
private theorem s131_132 : Sum (candidate 2) 254529 192 (-57177) := checked (by decide +kernel)
private theorem s132_133 : Sum (candidate 2) 254721 192 (-56819) := checked (by decide +kernel)
private theorem s131_133 : Sum (candidate 2) 254529 384 (-113996) := join (a:=254529) (n:=192) (m:=192) (z:=(-57177)) (w:=(-56819)) s131_132 s132_133
private theorem s130_133 : Sum (candidate 2) 254337 576 (-167453) := join (a:=254337) (n:=192) (m:=384) (z:=(-53457)) (w:=(-113996)) s130_131 s131_133
private theorem s128_133 : Sum (candidate 2) 253953 960 (-272827) := join (a:=253953) (n:=384) (m:=576) (z:=(-105374)) (w:=(-167453)) s128_130 s130_133
private theorem s133_134 : Sum (candidate 2) 254913 192 (-61778) := checked (by decide +kernel)
private theorem s134_135 : Sum (candidate 2) 255105 192 (-51129) := checked (by decide +kernel)
private theorem s133_135 : Sum (candidate 2) 254913 384 (-112907) := join (a:=254913) (n:=192) (m:=192) (z:=(-61778)) (w:=(-51129)) s133_134 s134_135
private theorem s135_136 : Sum (candidate 2) 255297 192 (-51484) := checked (by decide +kernel)
private theorem s136_137 : Sum (candidate 2) 255489 192 (-56356) := checked (by decide +kernel)
private theorem s137_138 : Sum (candidate 2) 255681 192 (-53718) := checked (by decide +kernel)
private theorem s136_138 : Sum (candidate 2) 255489 384 (-110074) := join (a:=255489) (n:=192) (m:=192) (z:=(-56356)) (w:=(-53718)) s136_137 s137_138
private theorem s135_138 : Sum (candidate 2) 255297 576 (-161558) := join (a:=255297) (n:=192) (m:=384) (z:=(-51484)) (w:=(-110074)) s135_136 s136_138
private theorem s133_138 : Sum (candidate 2) 254913 960 (-274465) := join (a:=254913) (n:=384) (m:=576) (z:=(-112907)) (w:=(-161558)) s133_135 s135_138
private theorem s128_138 : Sum (candidate 2) 253953 1920 (-547292) := join (a:=253953) (n:=960) (m:=960) (z:=(-272827)) (w:=(-274465)) s128_133 s133_138
private theorem s138_139 : Sum (candidate 2) 255873 192 (-44498) := checked (by decide +kernel)
private theorem s139_140 : Sum (candidate 2) 256065 192 (-44554) := checked (by decide +kernel)
private theorem s138_140 : Sum (candidate 2) 255873 384 (-89052) := join (a:=255873) (n:=192) (m:=192) (z:=(-44498)) (w:=(-44554)) s138_139 s139_140
private theorem s140_141 : Sum (candidate 2) 256257 192 (-46111) := checked (by decide +kernel)
private theorem s141_142 : Sum (candidate 2) 256449 192 (-49212) := checked (by decide +kernel)
private theorem s142_143 : Sum (candidate 2) 256641 192 (-46632) := checked (by decide +kernel)
private theorem s141_143 : Sum (candidate 2) 256449 384 (-95844) := join (a:=256449) (n:=192) (m:=192) (z:=(-49212)) (w:=(-46632)) s141_142 s142_143
private theorem s140_143 : Sum (candidate 2) 256257 576 (-141955) := join (a:=256257) (n:=192) (m:=384) (z:=(-46111)) (w:=(-95844)) s140_141 s141_143
private theorem s138_143 : Sum (candidate 2) 255873 960 (-231007) := join (a:=255873) (n:=384) (m:=576) (z:=(-89052)) (w:=(-141955)) s138_140 s140_143
private theorem s143_144 : Sum (candidate 2) 256833 192 (-34382) := checked (by decide +kernel)
private theorem s144_145 : Sum (candidate 2) 257025 192 (-32293) := checked (by decide +kernel)
private theorem s145_146 : Sum (candidate 2) 257217 192 (-37025) := checked (by decide +kernel)
private theorem s144_146 : Sum (candidate 2) 257025 384 (-69318) := join (a:=257025) (n:=192) (m:=192) (z:=(-32293)) (w:=(-37025)) s144_145 s145_146
private theorem s143_146 : Sum (candidate 2) 256833 576 (-103700) := join (a:=256833) (n:=192) (m:=384) (z:=(-34382)) (w:=(-69318)) s143_144 s144_146
private theorem s146_147 : Sum (candidate 2) 257409 192 (-39210) := checked (by decide +kernel)
private theorem s147_148 : Sum (candidate 2) 257601 192 (-43163) := checked (by decide +kernel)
private theorem s148_149 : Sum (candidate 2) 257793 192 (-43824) := checked (by decide +kernel)
private theorem s147_149 : Sum (candidate 2) 257601 384 (-86987) := join (a:=257601) (n:=192) (m:=192) (z:=(-43163)) (w:=(-43824)) s147_148 s148_149
private theorem s146_149 : Sum (candidate 2) 257409 576 (-126197) := join (a:=257409) (n:=192) (m:=384) (z:=(-39210)) (w:=(-86987)) s146_147 s147_149
private theorem s143_149 : Sum (candidate 2) 256833 1152 (-229897) := join (a:=256833) (n:=576) (m:=576) (z:=(-103700)) (w:=(-126197)) s143_146 s146_149
private theorem s138_149 : Sum (candidate 2) 255873 2112 (-460904) := join (a:=255873) (n:=960) (m:=1152) (z:=(-231007)) (w:=(-229897)) s138_143 s143_149
private theorem s128_149 : Sum (candidate 2) 253953 4032 (-1008196) := join (a:=253953) (n:=1920) (m:=2112) (z:=(-547292)) (w:=(-460904)) s128_138 s138_149
private theorem s149_150 : Sum (candidate 2) 257985 192 (-46080) := checked (by decide +kernel)
private theorem s150_151 : Sum (candidate 2) 258177 192 (-44709) := checked (by decide +kernel)
private theorem s149_151 : Sum (candidate 2) 257985 384 (-90789) := join (a:=257985) (n:=192) (m:=192) (z:=(-46080)) (w:=(-44709)) s149_150 s150_151
private theorem s151_152 : Sum (candidate 2) 258369 192 (-42254) := checked (by decide +kernel)
private theorem s152_153 : Sum (candidate 2) 258561 192 (-42335) := checked (by decide +kernel)
private theorem s153_154 : Sum (candidate 2) 258753 192 (-48297) := checked (by decide +kernel)
private theorem s152_154 : Sum (candidate 2) 258561 384 (-90632) := join (a:=258561) (n:=192) (m:=192) (z:=(-42335)) (w:=(-48297)) s152_153 s153_154
private theorem s151_154 : Sum (candidate 2) 258369 576 (-132886) := join (a:=258369) (n:=192) (m:=384) (z:=(-42254)) (w:=(-90632)) s151_152 s152_154
private theorem s149_154 : Sum (candidate 2) 257985 960 (-223675) := join (a:=257985) (n:=384) (m:=576) (z:=(-90789)) (w:=(-132886)) s149_151 s151_154
private theorem s154_155 : Sum (candidate 2) 258945 192 (-42620) := checked (by decide +kernel)
private theorem s155_156 : Sum (candidate 2) 259137 192 (-43586) := checked (by decide +kernel)
private theorem s156_157 : Sum (candidate 2) 259329 192 (-34486) := checked (by decide +kernel)
private theorem s155_157 : Sum (candidate 2) 259137 384 (-78072) := join (a:=259137) (n:=192) (m:=192) (z:=(-43586)) (w:=(-34486)) s155_156 s156_157
private theorem s154_157 : Sum (candidate 2) 258945 576 (-120692) := join (a:=258945) (n:=192) (m:=384) (z:=(-42620)) (w:=(-78072)) s154_155 s155_157
private theorem s157_158 : Sum (candidate 2) 259521 192 (-28479) := checked (by decide +kernel)
private theorem s158_159 : Sum (candidate 2) 259713 192 (-28225) := checked (by decide +kernel)
private theorem s159_160 : Sum (candidate 2) 259905 192 (-29544) := checked (by decide +kernel)
private theorem s158_160 : Sum (candidate 2) 259713 384 (-57769) := join (a:=259713) (n:=192) (m:=192) (z:=(-28225)) (w:=(-29544)) s158_159 s159_160
private theorem s157_160 : Sum (candidate 2) 259521 576 (-86248) := join (a:=259521) (n:=192) (m:=384) (z:=(-28479)) (w:=(-57769)) s157_158 s158_160
private theorem s154_160 : Sum (candidate 2) 258945 1152 (-206940) := join (a:=258945) (n:=576) (m:=576) (z:=(-120692)) (w:=(-86248)) s154_157 s157_160
private theorem s149_160 : Sum (candidate 2) 257985 2112 (-430615) := join (a:=257985) (n:=960) (m:=1152) (z:=(-223675)) (w:=(-206940)) s149_154 s154_160
private theorem s160_161 : Sum (candidate 2) 260097 192 (-32222) := checked (by decide +kernel)
private theorem s161_162 : Sum (candidate 2) 260289 192 (-28406) := checked (by decide +kernel)
private theorem s160_162 : Sum (candidate 2) 260097 384 (-60628) := join (a:=260097) (n:=192) (m:=192) (z:=(-32222)) (w:=(-28406)) s160_161 s161_162
private theorem s162_163 : Sum (candidate 2) 260481 192 (-31952) := checked (by decide +kernel)
private theorem s163_164 : Sum (candidate 2) 260673 192 (-31580) := checked (by decide +kernel)
private theorem s164_165 : Sum (candidate 2) 260865 192 (-22742) := checked (by decide +kernel)
private theorem s163_165 : Sum (candidate 2) 260673 384 (-54322) := join (a:=260673) (n:=192) (m:=192) (z:=(-31580)) (w:=(-22742)) s163_164 s164_165
private theorem s162_165 : Sum (candidate 2) 260481 576 (-86274) := join (a:=260481) (n:=192) (m:=384) (z:=(-31952)) (w:=(-54322)) s162_163 s163_165
private theorem s160_165 : Sum (candidate 2) 260097 960 (-146902) := join (a:=260097) (n:=384) (m:=576) (z:=(-60628)) (w:=(-86274)) s160_162 s162_165
private theorem s165_166 : Sum (candidate 2) 261057 192 (-14059) := checked (by decide +kernel)
private theorem s166_167 : Sum (candidate 2) 261249 192 (-8351) := checked (by decide +kernel)
private theorem s167_168 : Sum (candidate 2) 261441 192 (-5744) := checked (by decide +kernel)
private theorem s166_168 : Sum (candidate 2) 261249 384 (-14095) := join (a:=261249) (n:=192) (m:=192) (z:=(-8351)) (w:=(-5744)) s166_167 s167_168
private theorem s165_168 : Sum (candidate 2) 261057 576 (-28154) := join (a:=261057) (n:=192) (m:=384) (z:=(-14059)) (w:=(-14095)) s165_166 s166_168
private theorem s168_169 : Sum (candidate 2) 261633 192 2333 := checked (by decide +kernel)
private theorem s169_170 : Sum (candidate 2) 261825 192 5695 := checked (by decide +kernel)
private theorem s170_171 : Sum (candidate 2) 262017 128 4714 := checked (by decide +kernel)
private theorem s169_171 : Sum (candidate 2) 261825 320 10409 := join (a:=261825) (n:=192) (m:=128) (z:=5695) (w:=4714) s169_170 s170_171
private theorem s168_171 : Sum (candidate 2) 261633 512 12742 := join (a:=261633) (n:=192) (m:=320) (z:=2333) (w:=10409) s168_169 s169_171
private theorem s165_171 : Sum (candidate 2) 261057 1088 (-15412) := join (a:=261057) (n:=576) (m:=512) (z:=(-28154)) (w:=12742) s165_168 s168_171
private theorem s160_171 : Sum (candidate 2) 260097 2048 (-162314) := join (a:=260097) (n:=960) (m:=1088) (z:=(-146902)) (w:=(-15412)) s160_165 s165_171
private theorem s149_171 : Sum (candidate 2) 257985 4160 (-592929) := join (a:=257985) (n:=2112) (m:=2048) (z:=(-430615)) (w:=(-162314)) s149_160 s160_171
private theorem s128_171 : Sum (candidate 2) 253953 8192 (-1601125) := join (a:=253953) (n:=4032) (m:=4160) (z:=(-1008196)) (w:=(-592929)) s128_149 s149_171
private theorem s85_171 : Sum (candidate 2) 245697 16448 (-3904848) := join (a:=245697) (n:=8256) (m:=8192) (z:=(-2303723)) (w:=(-1601125)) s85_128 s128_171
private theorem s0_171 : Sum (candidate 2) 229377 32768 (-9851177) := join (a:=229377) (n:=16320) (m:=16448) (z:=(-5946329)) (w:=(-3904848)) s0_85 s85_171
public theorem bound : Sum (candidate 2) 229377 32768 (-9851177) := s0_171
end ButheNumeric.Rect.RectHead2Part07
