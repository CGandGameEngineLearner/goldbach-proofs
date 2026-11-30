module
public import RectOps
import RectGroup000
import RectGroup001
import RectGroup002
import RectGroup003
import RectGroup004
import RectGroup005
import RectGroup006
import RectGroup007
import RectGroup008
import RectGroup009
import RectGroup010
import RectGroup011
import RectGroup012
import RectGroup013
import RectGroup014
import RectGroup015
import RectGroup016
import RectGroup017
import RectGroup018
import RectGroup019
import RectGroup020
import RectGroup021
import RectGroup022
import RectGroup023
import RectGroup024
import RectGroup025
import RectGroup026
import RectGroup027
import RectGroup028
import RectGroup029
import RectGroup030
import RectGroup031
import RectGroup032
import RectGroup033
import RectGroup034
import RectGroup035
import RectGroup036
import RectGroup037
import RectGroup038
import RectGroup039
import RectGroup040
import RectGroup041
import RectGroup042
import RectGroup043
import RectGroup044
import RectGroup045
import RectGroup046
import RectGroup047
import RectGroup048
import RectGroup049
import RectGroup050
import RectGroup051
import RectGroup052
import RectGroup053
import RectGroup054
import RectGroup055
import RectGroup056
import RectGroup057
import RectGroup058
import RectGroup059
import RectGroup060
import RectGroup061
import RectGroup062
import RectGroup063
import RectGroup064
import RectGroup065
import RectGroup066
import RectGroup067
import RectGroup068
import RectGroup069
import RectGroup070
import RectGroup071
import RectGroup072
import RectGroup073
import RectGroup074
import RectGroup075
import RectGroup076
import RectGroup077
import RectGroup078
import RectGroup079
import RectGroup080
import RectGroup081
import RectGroup082
import RectGroup083
import RectGroup084
import RectGroup085
import RectGroup086
import RectGroup087
import RectGroup088
import RectGroup089
import RectGroup090
import RectGroup091
import RectGroup092
import RectGroup093
import RectGroup094
import RectGroup095
import RectGroup096
import RectGroup097
import RectGroup098
import RectGroup099
import RectGroup100
import RectGroup101
import RectGroup102
import RectGroup103
import RectGroup104
import RectGroup105
import RectGroup106
import RectGroup107
import RectGroup108
import RectGroup109
import RectGroup110
import RectGroup111
import RectGroup112
import RectGroup113
import RectGroup114
import RectGroup115
import RectGroup116
import RectGroup117
import RectGroup118
import RectGroup119
import RectGroup120
import RectGroup121
import RectGroup122
import RectGroup123
import RectGroup124
import RectGroup125
import RectGroup126
import RectGroup127
import RectGroup128
import RectGroup129
import RectGroup130
import RectGroup131
import RectGroup132
import RectGroup133
import RectGroup134
import RectGroup135
import RectGroup136
import RectGroup137
import RectGroup138
import RectGroup139
import RectGroup140
import RectGroup141
import RectGroup142
import RectGroup143
import RectGroup144
import RectGroup145
import RectGroup146
import RectGroup147
import RectGroup148
import RectGroup149
import RectGroup150
import RectGroup151
import RectGroup152
import RectGroup153
import RectGroup154
import RectGroup155
import RectGroup156
import RectGroup157
import RectGroup158
import RectGroup159
import RectGroup160
import RectGroup161
import RectGroup162
import RectGroup163
import RectGroup164
import RectGroup165
import RectGroup166
import RectGroup167
import RectGroup168
import RectGroup169
import RectGroup170
import RectGroup171
import RectGroup172
import RectGroup173
import RectGroup174
import RectGroup175
import RectGroup176
import RectGroup177
import RectGroup178
import RectGroup179
import RectGroup180
import RectGroup181
import RectGroup182
import RectGroup183
import RectGroup184
import RectGroup185
import RectGroup186
import RectGroup187
import RectGroup188
import RectGroup189
import RectGroup190
import RectGroup191
import RectGroup192
import RectGroup193
import RectGroup194
import RectGroup195
import RectGroup196
import RectGroup197
import RectGroup198
import RectGroup199
import RectGroup200
import RectGroup201
import RectGroup202
import RectGroup203
import RectGroup204
import RectGroup205
import RectGroup206
import RectGroup207
import RectGroup208
import RectGroup209
import RectGroup210
import RectGroup211
import RectGroup212
import RectGroup213
import RectGroup214
import RectGroup215
import RectGroup216
import RectGroup217
import RectGroup218
import RectGroup219
import RectGroup220
import RectGroup221
import RectGroup222
import RectGroup223
import RectGroup224
import RectGroup225
import RectGroup226
import RectGroup227
import RectGroup228
import RectGroup229
import RectGroup230
import RectGroup231
import RectGroup232
import RectGroup233
import RectGroup234
import RectGroup235
import RectGroup236
import RectGroup237
import RectGroup238
import RectGroup239
import RectGroup240
import RectGroup241
import RectGroup242
import RectGroup243
import RectGroup244
import RectGroup245
import RectGroup246
import RectGroup247
import RectGroup248
import RectGroup249
import RectGroup250
import RectGroup251
import RectGroup252
import RectGroup253
import RectGroup254
import RectGroup255
import RectGroup256
namespace ButheNumeric.Rect
private theorem h0_1 : Mixed 2 151 := RectGroup000.rows
private theorem h1_2 : Mixed 151 397 := RectGroup001.rows
private theorem h0_2 : Mixed 2 397 := mixed_join (b:=151) h0_1 h1_2
private theorem h2_3 : Mixed 397 677 := RectGroup002.rows
private theorem h3_4 : Mixed 677 997 := RectGroup003.rows
private theorem h2_4 : Mixed 397 997 := mixed_join (b:=677) h2_3 h3_4
private theorem h0_4 : Mixed 2 997 := mixed_join (b:=397) h0_2 h2_4
private theorem h4_5 : Mixed 997 1319 := RectGroup004.rows
private theorem h5_6 : Mixed 1319 1663 := RectGroup005.rows
private theorem h4_6 : Mixed 997 1663 := mixed_join (b:=1319) h4_5 h5_6
private theorem h6_7 : Mixed 1663 2027 := RectGroup006.rows
private theorem h7_8 : Mixed 2027 2371 := RectGroup007.rows
private theorem h6_8 : Mixed 1663 2371 := mixed_join (b:=2027) h6_7 h7_8
private theorem h4_8 : Mixed 997 2371 := mixed_join (b:=1663) h4_6 h6_8
private theorem h0_8 : Mixed 2 2371 := mixed_join (b:=997) h0_4 h4_8
private theorem h8_9 : Mixed 2371 2729 := RectGroup008.rows
private theorem h9_10 : Mixed 2729 3121 := RectGroup009.rows
private theorem h8_10 : Mixed 2371 3121 := mixed_join (b:=2729) h8_9 h9_10
private theorem h10_11 : Mixed 3121 3517 := RectGroup010.rows
private theorem h11_12 : Mixed 3517 3881 := RectGroup011.rows
private theorem h10_12 : Mixed 3121 3881 := mixed_join (b:=3517) h10_11 h11_12
private theorem h8_12 : Mixed 2371 3881 := mixed_join (b:=3121) h8_10 h10_12
private theorem h12_13 : Mixed 3881 4261 := RectGroup012.rows
private theorem h13_14 : Mixed 4261 4673 := RectGroup013.rows
private theorem h12_14 : Mixed 3881 4673 := mixed_join (b:=4261) h12_13 h13_14
private theorem h14_15 : Mixed 4673 5077 := RectGroup014.rows
private theorem h15_16 : Mixed 5077 5483 := RectGroup015.rows
private theorem h14_16 : Mixed 4673 5483 := mixed_join (b:=5077) h14_15 h15_16
private theorem h12_16 : Mixed 3881 5483 := mixed_join (b:=4673) h12_14 h14_16
private theorem h8_16 : Mixed 2371 5483 := mixed_join (b:=3881) h8_12 h12_16
private theorem h0_16 : Mixed 2 5483 := mixed_join (b:=2371) h0_8 h8_16
private theorem h16_17 : Mixed 5483 5869 := RectGroup016.rows
private theorem h17_18 : Mixed 5869 6301 := RectGroup017.rows
private theorem h16_18 : Mixed 5483 6301 := mixed_join (b:=5869) h16_17 h17_18
private theorem h18_19 : Mixed 6301 6719 := RectGroup018.rows
private theorem h19_20 : Mixed 6719 7127 := RectGroup019.rows
private theorem h18_20 : Mixed 6301 7127 := mixed_join (b:=6719) h18_19 h19_20
private theorem h16_20 : Mixed 5483 7127 := mixed_join (b:=6301) h16_18 h18_20
private theorem h20_21 : Mixed 7127 7573 := RectGroup020.rows
private theorem h21_22 : Mixed 7573 8009 := RectGroup021.rows
private theorem h20_22 : Mixed 7127 8009 := mixed_join (b:=7573) h20_21 h21_22
private theorem h22_23 : Mixed 8009 8431 := RectGroup022.rows
private theorem h23_24 : Mixed 8431 8849 := RectGroup023.rows
private theorem h22_24 : Mixed 8009 8849 := mixed_join (b:=8431) h22_23 h23_24
private theorem h20_24 : Mixed 7127 8849 := mixed_join (b:=8009) h20_22 h22_24
private theorem h16_24 : Mixed 5483 8849 := mixed_join (b:=7127) h16_20 h20_24
private theorem h24_25 : Mixed 8849 9293 := RectGroup024.rows
private theorem h25_26 : Mixed 9293 9719 := RectGroup025.rows
private theorem h24_26 : Mixed 8849 9719 := mixed_join (b:=9293) h24_25 h25_26
private theorem h26_27 : Mixed 9719 10151 := RectGroup026.rows
private theorem h27_28 : Mixed 10151 10601 := RectGroup027.rows
private theorem h26_28 : Mixed 9719 10601 := mixed_join (b:=10151) h26_27 h27_28
private theorem h24_28 : Mixed 8849 10601 := mixed_join (b:=9719) h24_26 h26_28
private theorem h28_29 : Mixed 10601 11059 := RectGroup028.rows
private theorem h29_30 : Mixed 11059 11497 := RectGroup029.rows
private theorem h28_30 : Mixed 10601 11497 := mixed_join (b:=11059) h28_29 h29_30
private theorem h30_31 : Mixed 11497 11959 := RectGroup030.rows
private theorem h31_32 : Mixed 11959 12409 := RectGroup031.rows
private theorem h30_32 : Mixed 11497 12409 := mixed_join (b:=11959) h30_31 h31_32
private theorem h28_32 : Mixed 10601 12409 := mixed_join (b:=11497) h28_30 h30_32
private theorem h24_32 : Mixed 8849 12409 := mixed_join (b:=10601) h24_28 h28_32
private theorem h16_32 : Mixed 5483 12409 := mixed_join (b:=8849) h16_24 h24_32
private theorem h0_32 : Mixed 2 12409 := mixed_join (b:=5483) h0_16 h16_32
private theorem h32_33 : Mixed 12409 12821 := RectGroup032.rows
private theorem h33_34 : Mixed 12821 13259 := RectGroup033.rows
private theorem h32_34 : Mixed 12409 13259 := mixed_join (b:=12821) h32_33 h33_34
private theorem h34_35 : Mixed 13259 13723 := RectGroup034.rows
private theorem h35_36 : Mixed 13723 14221 := RectGroup035.rows
private theorem h34_36 : Mixed 13259 14221 := mixed_join (b:=13723) h34_35 h35_36
private theorem h32_36 : Mixed 12409 14221 := mixed_join (b:=13259) h32_34 h34_36
private theorem h36_37 : Mixed 14221 14683 := RectGroup036.rows
private theorem h37_38 : Mixed 14683 15131 := RectGroup037.rows
private theorem h36_38 : Mixed 14221 15131 := mixed_join (b:=14683) h36_37 h37_38
private theorem h38_39 : Mixed 15131 15559 := RectGroup038.rows
private theorem h39_40 : Mixed 15559 15991 := RectGroup039.rows
private theorem h38_40 : Mixed 15131 15991 := mixed_join (b:=15559) h38_39 h39_40
private theorem h36_40 : Mixed 14221 15991 := mixed_join (b:=15131) h36_38 h38_40
private theorem h32_40 : Mixed 12409 15991 := mixed_join (b:=14221) h32_36 h36_40
private theorem h40_41 : Mixed 15991 16453 := RectGroup040.rows
private theorem h41_42 : Mixed 16453 16943 := RectGroup041.rows
private theorem h40_42 : Mixed 15991 16943 := mixed_join (b:=16453) h40_41 h41_42
private theorem h42_43 : Mixed 16943 17401 := RectGroup042.rows
private theorem h43_44 : Mixed 17401 17891 := RectGroup043.rows
private theorem h42_44 : Mixed 16943 17891 := mixed_join (b:=17401) h42_43 h43_44
private theorem h40_44 : Mixed 15991 17891 := mixed_join (b:=16943) h40_42 h42_44
private theorem h44_45 : Mixed 17891 18307 := RectGroup044.rows
private theorem h45_46 : Mixed 18307 18797 := RectGroup045.rows
private theorem h44_46 : Mixed 17891 18797 := mixed_join (b:=18307) h44_45 h45_46
private theorem h46_47 : Mixed 18797 19373 := RectGroup046.rows
private theorem h47_48 : Mixed 19373 19777 := RectGroup047.rows
private theorem h46_48 : Mixed 18797 19777 := mixed_join (b:=19373) h46_47 h47_48
private theorem h44_48 : Mixed 17891 19777 := mixed_join (b:=18797) h44_46 h46_48
private theorem h40_48 : Mixed 15991 19777 := mixed_join (b:=17891) h40_44 h44_48
private theorem h32_48 : Mixed 12409 19777 := mixed_join (b:=15991) h32_40 h40_48
private theorem h48_49 : Mixed 19777 20231 := RectGroup048.rows
private theorem h49_50 : Mixed 20231 20743 := RectGroup049.rows
private theorem h48_50 : Mixed 19777 20743 := mixed_join (b:=20231) h48_49 h49_50
private theorem h50_51 : Mixed 20743 21191 := RectGroup050.rows
private theorem h51_52 : Mixed 21191 21649 := RectGroup051.rows
private theorem h50_52 : Mixed 20743 21649 := mixed_join (b:=21191) h50_51 h51_52
private theorem h48_52 : Mixed 19777 21649 := mixed_join (b:=20743) h48_50 h50_52
private theorem h52_53 : Mixed 21649 22111 := RectGroup052.rows
private theorem h53_54 : Mixed 22111 22619 := RectGroup053.rows
private theorem h52_54 : Mixed 21649 22619 := mixed_join (b:=22111) h52_53 h53_54
private theorem h54_55 : Mixed 22619 23053 := RectGroup054.rows
private theorem h55_56 : Mixed 23053 23563 := RectGroup055.rows
private theorem h54_56 : Mixed 22619 23563 := mixed_join (b:=23053) h54_55 h55_56
private theorem h52_56 : Mixed 21649 23563 := mixed_join (b:=22619) h52_54 h54_56
private theorem h48_56 : Mixed 19777 23563 := mixed_join (b:=21649) h48_52 h52_56
private theorem h56_57 : Mixed 23563 24001 := RectGroup056.rows
private theorem h57_58 : Mixed 24001 24473 := RectGroup057.rows
private theorem h56_58 : Mixed 23563 24473 := mixed_join (b:=24001) h56_57 h57_58
private theorem h58_59 : Mixed 24473 25013 := RectGroup058.rows
private theorem h59_60 : Mixed 25013 25523 := RectGroup059.rows
private theorem h58_60 : Mixed 24473 25523 := mixed_join (b:=25013) h58_59 h59_60
private theorem h56_60 : Mixed 23563 25523 := mixed_join (b:=24473) h56_58 h58_60
private theorem h60_61 : Mixed 25523 25997 := RectGroup060.rows
private theorem h61_62 : Mixed 25997 26459 := RectGroup061.rows
private theorem h60_62 : Mixed 25523 26459 := mixed_join (b:=25997) h60_61 h61_62
private theorem h62_63 : Mixed 26459 26927 := RectGroup062.rows
private theorem h63_64 : Mixed 26927 27479 := RectGroup063.rows
private theorem h62_64 : Mixed 26459 27479 := mixed_join (b:=26927) h62_63 h63_64
private theorem h60_64 : Mixed 25523 27479 := mixed_join (b:=26459) h60_62 h62_64
private theorem h56_64 : Mixed 23563 27479 := mixed_join (b:=25523) h56_60 h60_64
private theorem h48_64 : Mixed 19777 27479 := mixed_join (b:=23563) h48_56 h56_64
private theorem h32_64 : Mixed 12409 27479 := mixed_join (b:=19777) h32_48 h48_64
private theorem h0_64 : Mixed 2 27479 := mixed_join (b:=12409) h0_32 h32_64
private theorem h64_65 : Mixed 27479 27943 := RectGroup064.rows
private theorem h65_66 : Mixed 27943 28463 := RectGroup065.rows
private theorem h64_66 : Mixed 27479 28463 := mixed_join (b:=27943) h64_65 h65_66
private theorem h66_67 : Mixed 28463 28871 := RectGroup066.rows
private theorem h67_68 : Mixed 28871 29387 := RectGroup067.rows
private theorem h66_68 : Mixed 28463 29387 := mixed_join (b:=28871) h66_67 h67_68
private theorem h64_68 : Mixed 27479 29387 := mixed_join (b:=28463) h64_66 h66_68
private theorem h68_69 : Mixed 29387 29917 := RectGroup068.rows
private theorem h69_70 : Mixed 29917 30427 := RectGroup069.rows
private theorem h68_70 : Mixed 29387 30427 := mixed_join (b:=29917) h68_69 h69_70
private theorem h70_71 : Mixed 30427 30931 := RectGroup070.rows
private theorem h71_72 : Mixed 30931 31387 := RectGroup071.rows
private theorem h70_72 : Mixed 30427 31387 := mixed_join (b:=30931) h70_71 h71_72
private theorem h68_72 : Mixed 29387 31387 := mixed_join (b:=30427) h68_70 h70_72
private theorem h64_72 : Mixed 27479 31387 := mixed_join (b:=29387) h64_68 h68_72
private theorem h72_73 : Mixed 31387 31973 := RectGroup072.rows
private theorem h73_74 : Mixed 31973 32401 := RectGroup073.rows
private theorem h72_74 : Mixed 31387 32401 := mixed_join (b:=31973) h72_73 h73_74
private theorem h74_75 : Mixed 32401 32843 := RectGroup074.rows
private theorem h75_76 : Mixed 32843 33347 := RectGroup075.rows
private theorem h74_76 : Mixed 32401 33347 := mixed_join (b:=32843) h74_75 h75_76
private theorem h72_76 : Mixed 31387 33347 := mixed_join (b:=32401) h72_74 h74_76
private theorem h76_77 : Mixed 33347 33791 := RectGroup076.rows
private theorem h77_78 : Mixed 33791 34313 := RectGroup077.rows
private theorem h76_78 : Mixed 33347 34313 := mixed_join (b:=33791) h76_77 h77_78
private theorem h78_79 : Mixed 34313 34781 := RectGroup078.rows
private theorem h79_80 : Mixed 34781 35323 := RectGroup079.rows
private theorem h78_80 : Mixed 34313 35323 := mixed_join (b:=34781) h78_79 h79_80
private theorem h76_80 : Mixed 33347 35323 := mixed_join (b:=34313) h76_78 h78_80
private theorem h72_80 : Mixed 31387 35323 := mixed_join (b:=33347) h72_76 h76_80
private theorem h64_80 : Mixed 27479 35323 := mixed_join (b:=31387) h64_72 h72_80
private theorem h80_81 : Mixed 35323 35869 := RectGroup080.rows
private theorem h81_82 : Mixed 35869 36373 := RectGroup081.rows
private theorem h80_82 : Mixed 35323 36373 := mixed_join (b:=35869) h80_81 h81_82
private theorem h82_83 : Mixed 36373 36833 := RectGroup082.rows
private theorem h83_84 : Mixed 36833 37337 := RectGroup083.rows
private theorem h82_84 : Mixed 36373 37337 := mixed_join (b:=36833) h82_83 h83_84
private theorem h80_84 : Mixed 35323 37337 := mixed_join (b:=36373) h80_82 h82_84
private theorem h84_85 : Mixed 37337 37831 := RectGroup084.rows
private theorem h85_86 : Mixed 37831 38351 := RectGroup085.rows
private theorem h84_86 : Mixed 37337 38351 := mixed_join (b:=37831) h84_85 h85_86
private theorem h86_87 : Mixed 38351 38873 := RectGroup086.rows
private theorem h87_88 : Mixed 38873 39367 := RectGroup087.rows
private theorem h86_88 : Mixed 38351 39367 := mixed_join (b:=38873) h86_87 h87_88
private theorem h84_88 : Mixed 37337 39367 := mixed_join (b:=38351) h84_86 h86_88
private theorem h80_88 : Mixed 35323 39367 := mixed_join (b:=37337) h80_84 h84_88
private theorem h88_89 : Mixed 39367 39863 := RectGroup088.rows
private theorem h89_90 : Mixed 39863 40429 := RectGroup089.rows
private theorem h88_90 : Mixed 39367 40429 := mixed_join (b:=39863) h88_89 h89_90
private theorem h90_91 : Mixed 40429 40939 := RectGroup090.rows
private theorem h91_92 : Mixed 40939 41443 := RectGroup091.rows
private theorem h90_92 : Mixed 40429 41443 := mixed_join (b:=40939) h90_91 h91_92
private theorem h88_92 : Mixed 39367 41443 := mixed_join (b:=40429) h88_90 h90_92
private theorem h92_93 : Mixed 41443 41927 := RectGroup092.rows
private theorem h93_94 : Mixed 41927 42391 := RectGroup093.rows
private theorem h92_94 : Mixed 41443 42391 := mixed_join (b:=41927) h92_93 h93_94
private theorem h94_95 : Mixed 42391 42839 := RectGroup094.rows
private theorem h95_96 : Mixed 42839 43411 := RectGroup095.rows
private theorem h94_96 : Mixed 42391 43411 := mixed_join (b:=42839) h94_95 h95_96
private theorem h92_96 : Mixed 41443 43411 := mixed_join (b:=42391) h92_94 h94_96
private theorem h88_96 : Mixed 39367 43411 := mixed_join (b:=41443) h88_92 h92_96
private theorem h80_96 : Mixed 35323 43411 := mixed_join (b:=39367) h80_88 h88_96
private theorem h64_96 : Mixed 27479 43411 := mixed_join (b:=35323) h64_80 h80_96
private theorem h96_97 : Mixed 43411 43969 := RectGroup096.rows
private theorem h97_98 : Mixed 43969 44491 := RectGroup097.rows
private theorem h96_98 : Mixed 43411 44491 := mixed_join (b:=43969) h96_97 h97_98
private theorem h98_99 : Mixed 44491 44953 := RectGroup098.rows
private theorem h99_100 : Mixed 44953 45503 := RectGroup099.rows
private theorem h98_100 : Mixed 44491 45503 := mixed_join (b:=44953) h98_99 h99_100
private theorem h96_100 : Mixed 43411 45503 := mixed_join (b:=44491) h96_98 h98_100
private theorem h100_101 : Mixed 45503 46061 := RectGroup100.rows
private theorem h101_102 : Mixed 46061 46589 := RectGroup101.rows
private theorem h100_102 : Mixed 45503 46589 := mixed_join (b:=46061) h100_101 h101_102
private theorem h102_103 : Mixed 46589 47129 := RectGroup102.rows
private theorem h103_104 : Mixed 47129 47629 := RectGroup103.rows
private theorem h102_104 : Mixed 46589 47629 := mixed_join (b:=47129) h102_103 h103_104
private theorem h100_104 : Mixed 45503 47629 := mixed_join (b:=46589) h100_102 h102_104
private theorem h96_104 : Mixed 43411 47629 := mixed_join (b:=45503) h96_100 h100_104
private theorem h104_105 : Mixed 47629 48157 := RectGroup104.rows
private theorem h105_106 : Mixed 48157 48673 := RectGroup105.rows
private theorem h104_106 : Mixed 47629 48673 := mixed_join (b:=48157) h104_105 h105_106
private theorem h106_107 : Mixed 48673 49171 := RectGroup106.rows
private theorem h107_108 : Mixed 49171 49669 := RectGroup107.rows
private theorem h106_108 : Mixed 48673 49669 := mixed_join (b:=49171) h106_107 h107_108
private theorem h104_108 : Mixed 47629 49669 := mixed_join (b:=48673) h104_106 h106_108
private theorem h108_109 : Mixed 49669 50131 := RectGroup108.rows
private theorem h109_110 : Mixed 50131 50683 := RectGroup109.rows
private theorem h108_110 : Mixed 49669 50683 := mixed_join (b:=50131) h108_109 h109_110
private theorem h110_111 : Mixed 50683 51241 := RectGroup110.rows
private theorem h111_112 : Mixed 51241 51691 := RectGroup111.rows
private theorem h110_112 : Mixed 50683 51691 := mixed_join (b:=51241) h110_111 h111_112
private theorem h108_112 : Mixed 49669 51691 := mixed_join (b:=50683) h108_110 h110_112
private theorem h104_112 : Mixed 47629 51691 := mixed_join (b:=49669) h104_108 h108_112
private theorem h96_112 : Mixed 43411 51691 := mixed_join (b:=47629) h96_104 h104_112
private theorem h112_113 : Mixed 51691 52223 := RectGroup112.rows
private theorem h113_114 : Mixed 52223 52757 := RectGroup113.rows
private theorem h112_114 : Mixed 51691 52757 := mixed_join (b:=52223) h112_113 h113_114
private theorem h114_115 : Mixed 52757 53269 := RectGroup114.rows
private theorem h115_116 : Mixed 53269 53813 := RectGroup115.rows
private theorem h114_116 : Mixed 52757 53813 := mixed_join (b:=53269) h114_115 h115_116
private theorem h112_116 : Mixed 51691 53813 := mixed_join (b:=52757) h112_114 h114_116
private theorem h116_117 : Mixed 53813 54361 := RectGroup116.rows
private theorem h117_118 : Mixed 54361 54833 := RectGroup117.rows
private theorem h116_118 : Mixed 53813 54833 := mixed_join (b:=54361) h116_117 h117_118
private theorem h118_119 : Mixed 54833 55381 := RectGroup118.rows
private theorem h119_120 : Mixed 55381 55897 := RectGroup119.rows
private theorem h118_120 : Mixed 54833 55897 := mixed_join (b:=55381) h118_119 h119_120
private theorem h116_120 : Mixed 53813 55897 := mixed_join (b:=54833) h116_118 h118_120
private theorem h112_120 : Mixed 51691 55897 := mixed_join (b:=53813) h112_116 h116_120
private theorem h120_121 : Mixed 55897 56437 := RectGroup120.rows
private theorem h121_122 : Mixed 56437 56897 := RectGroup121.rows
private theorem h120_122 : Mixed 55897 56897 := mixed_join (b:=56437) h120_121 h121_122
private theorem h122_123 : Mixed 56897 57349 := RectGroup122.rows
private theorem h123_124 : Mixed 57349 57881 := RectGroup123.rows
private theorem h122_124 : Mixed 56897 57881 := mixed_join (b:=57349) h122_123 h123_124
private theorem h120_124 : Mixed 55897 57881 := mixed_join (b:=56897) h120_122 h122_124
private theorem h124_125 : Mixed 57881 58391 := RectGroup124.rows
private theorem h125_126 : Mixed 58391 58963 := RectGroup125.rows
private theorem h124_126 : Mixed 57881 58963 := mixed_join (b:=58391) h124_125 h125_126
private theorem h126_127 : Mixed 58963 59407 := RectGroup126.rows
private theorem h127_128 : Mixed 59407 59957 := RectGroup127.rows
private theorem h126_128 : Mixed 58963 59957 := mixed_join (b:=59407) h126_127 h127_128
private theorem h124_128 : Mixed 57881 59957 := mixed_join (b:=58963) h124_126 h126_128
private theorem h120_128 : Mixed 55897 59957 := mixed_join (b:=57881) h120_124 h124_128
private theorem h112_128 : Mixed 51691 59957 := mixed_join (b:=55897) h112_120 h120_128
private theorem h96_128 : Mixed 43411 59957 := mixed_join (b:=51691) h96_112 h112_128
private theorem h64_128 : Mixed 27479 59957 := mixed_join (b:=43411) h64_96 h96_128
private theorem h0_128 : Mixed 2 59957 := mixed_join (b:=27479) h0_64 h64_128
private theorem h128_129 : Mixed 59957 60521 := RectGroup128.rows
private theorem h129_130 : Mixed 60521 61043 := RectGroup129.rows
private theorem h128_130 : Mixed 59957 61043 := mixed_join (b:=60521) h128_129 h129_130
private theorem h130_131 : Mixed 61043 61613 := RectGroup130.rows
private theorem h131_132 : Mixed 61613 62137 := RectGroup131.rows
private theorem h130_132 : Mixed 61043 62137 := mixed_join (b:=61613) h130_131 h131_132
private theorem h128_132 : Mixed 59957 62137 := mixed_join (b:=61043) h128_130 h130_132
private theorem h132_133 : Mixed 62137 62701 := RectGroup132.rows
private theorem h133_134 : Mixed 62701 63299 := RectGroup133.rows
private theorem h132_134 : Mixed 62137 63299 := mixed_join (b:=62701) h132_133 h133_134
private theorem h134_135 : Mixed 63299 63709 := RectGroup134.rows
private theorem h135_136 : Mixed 63709 64283 := RectGroup135.rows
private theorem h134_136 : Mixed 63299 64283 := mixed_join (b:=63709) h134_135 h135_136
private theorem h132_136 : Mixed 62137 64283 := mixed_join (b:=63299) h132_134 h134_136
private theorem h128_136 : Mixed 59957 64283 := mixed_join (b:=62137) h128_132 h132_136
private theorem h136_137 : Mixed 64283 64891 := RectGroup136.rows
private theorem h137_138 : Mixed 64891 65413 := RectGroup137.rows
private theorem h136_138 : Mixed 64283 65413 := mixed_join (b:=64891) h136_137 h137_138
private theorem h138_139 : Mixed 65413 65867 := RectGroup138.rows
private theorem h139_140 : Mixed 65867 66463 := RectGroup139.rows
private theorem h138_140 : Mixed 65413 66463 := mixed_join (b:=65867) h138_139 h139_140
private theorem h136_140 : Mixed 64283 66463 := mixed_join (b:=65413) h136_138 h138_140
private theorem h140_141 : Mixed 66463 66977 := RectGroup140.rows
private theorem h141_142 : Mixed 66977 67489 := RectGroup141.rows
private theorem h140_142 : Mixed 66463 67489 := mixed_join (b:=66977) h140_141 h141_142
private theorem h142_143 : Mixed 67489 67967 := RectGroup142.rows
private theorem h143_144 : Mixed 67967 68581 := RectGroup143.rows
private theorem h142_144 : Mixed 67489 68581 := mixed_join (b:=67967) h142_143 h143_144
private theorem h140_144 : Mixed 66463 68581 := mixed_join (b:=67489) h140_142 h142_144
private theorem h136_144 : Mixed 64283 68581 := mixed_join (b:=66463) h136_140 h140_144
private theorem h128_144 : Mixed 59957 68581 := mixed_join (b:=64283) h128_136 h136_144
private theorem h144_145 : Mixed 68581 69143 := RectGroup144.rows
private theorem h145_146 : Mixed 69143 69737 := RectGroup145.rows
private theorem h144_146 : Mixed 68581 69737 := mixed_join (b:=69143) h144_145 h145_146
private theorem h146_147 : Mixed 69737 70229 := RectGroup146.rows
private theorem h147_148 : Mixed 70229 70783 := RectGroup147.rows
private theorem h146_148 : Mixed 69737 70783 := mixed_join (b:=70229) h146_147 h147_148
private theorem h144_148 : Mixed 68581 70783 := mixed_join (b:=69737) h144_146 h146_148
private theorem h148_149 : Mixed 70783 71287 := RectGroup148.rows
private theorem h149_150 : Mixed 71287 71789 := RectGroup149.rows
private theorem h148_150 : Mixed 70783 71789 := mixed_join (b:=71287) h148_149 h149_150
private theorem h150_151 : Mixed 71789 72269 := RectGroup150.rows
private theorem h151_152 : Mixed 72269 72823 := RectGroup151.rows
private theorem h150_152 : Mixed 71789 72823 := mixed_join (b:=72269) h150_151 h151_152
private theorem h148_152 : Mixed 70783 72823 := mixed_join (b:=71789) h148_150 h150_152
private theorem h144_152 : Mixed 68581 72823 := mixed_join (b:=70783) h144_148 h148_152
private theorem h152_153 : Mixed 72823 73379 := RectGroup152.rows
private theorem h153_154 : Mixed 73379 73907 := RectGroup153.rows
private theorem h152_154 : Mixed 72823 73907 := mixed_join (b:=73379) h152_153 h153_154
private theorem h154_155 : Mixed 73907 74441 := RectGroup154.rows
private theorem h155_156 : Mixed 74441 74933 := RectGroup155.rows
private theorem h154_156 : Mixed 73907 74933 := mixed_join (b:=74441) h154_155 h155_156
private theorem h152_156 : Mixed 72823 74933 := mixed_join (b:=73907) h152_154 h154_156
private theorem h156_157 : Mixed 74933 75527 := RectGroup156.rows
private theorem h157_158 : Mixed 75527 76031 := RectGroup157.rows
private theorem h156_158 : Mixed 74933 76031 := mixed_join (b:=75527) h156_157 h157_158
private theorem h158_159 : Mixed 76031 76603 := RectGroup158.rows
private theorem h159_160 : Mixed 76603 77171 := RectGroup159.rows
private theorem h158_160 : Mixed 76031 77171 := mixed_join (b:=76603) h158_159 h159_160
private theorem h156_160 : Mixed 74933 77171 := mixed_join (b:=76031) h156_158 h158_160
private theorem h152_160 : Mixed 72823 77171 := mixed_join (b:=74933) h152_156 h156_160
private theorem h144_160 : Mixed 68581 77171 := mixed_join (b:=72823) h144_152 h152_160
private theorem h128_160 : Mixed 59957 77171 := mixed_join (b:=68581) h128_144 h144_160
private theorem h160_161 : Mixed 77171 77641 := RectGroup160.rows
private theorem h161_162 : Mixed 77641 78173 := RectGroup161.rows
private theorem h160_162 : Mixed 77171 78173 := mixed_join (b:=77641) h160_161 h161_162
private theorem h162_163 : Mixed 78173 78779 := RectGroup162.rows
private theorem h163_164 : Mixed 78779 79309 := RectGroup163.rows
private theorem h162_164 : Mixed 78173 79309 := mixed_join (b:=78779) h162_163 h163_164
private theorem h160_164 : Mixed 77171 79309 := mixed_join (b:=78173) h160_162 h162_164
private theorem h164_165 : Mixed 79309 79829 := RectGroup164.rows
private theorem h165_166 : Mixed 79829 80329 := RectGroup165.rows
private theorem h164_166 : Mixed 79309 80329 := mixed_join (b:=79829) h164_165 h165_166
private theorem h166_167 : Mixed 80329 80849 := RectGroup166.rows
private theorem h167_168 : Mixed 80849 81359 := RectGroup167.rows
private theorem h166_168 : Mixed 80329 81359 := mixed_join (b:=80849) h166_167 h167_168
private theorem h164_168 : Mixed 79309 81359 := mixed_join (b:=80329) h164_166 h166_168
private theorem h160_168 : Mixed 77171 81359 := mixed_join (b:=79309) h160_164 h164_168
private theorem h168_169 : Mixed 81359 81929 := RectGroup168.rows
private theorem h169_170 : Mixed 81929 82457 := RectGroup169.rows
private theorem h168_170 : Mixed 81359 82457 := mixed_join (b:=81929) h168_169 h169_170
private theorem h170_171 : Mixed 82457 82997 := RectGroup170.rows
private theorem h171_172 : Mixed 82997 83537 := RectGroup171.rows
private theorem h170_172 : Mixed 82457 83537 := mixed_join (b:=82997) h170_171 h171_172
private theorem h168_172 : Mixed 81359 83537 := mixed_join (b:=82457) h168_170 h170_172
private theorem h172_173 : Mixed 83537 84131 := RectGroup172.rows
private theorem h173_174 : Mixed 84131 84653 := RectGroup173.rows
private theorem h172_174 : Mixed 83537 84653 := mixed_join (b:=84131) h172_173 h173_174
private theorem h174_175 : Mixed 84653 85213 := RectGroup174.rows
private theorem h175_176 : Mixed 85213 85751 := RectGroup175.rows
private theorem h174_176 : Mixed 84653 85751 := mixed_join (b:=85213) h174_175 h175_176
private theorem h172_176 : Mixed 83537 85751 := mixed_join (b:=84653) h172_174 h174_176
private theorem h168_176 : Mixed 81359 85751 := mixed_join (b:=83537) h168_172 h172_176
private theorem h160_176 : Mixed 77171 85751 := mixed_join (b:=81359) h160_168 h168_176
private theorem h176_177 : Mixed 85751 86297 := RectGroup176.rows
private theorem h177_178 : Mixed 86297 86861 := RectGroup177.rows
private theorem h176_178 : Mixed 85751 86861 := mixed_join (b:=86297) h176_177 h177_178
private theorem h178_179 : Mixed 86861 87433 := RectGroup178.rows
private theorem h179_180 : Mixed 87433 87917 := RectGroup179.rows
private theorem h178_180 : Mixed 86861 87917 := mixed_join (b:=87433) h178_179 h179_180
private theorem h176_180 : Mixed 85751 87917 := mixed_join (b:=86861) h176_178 h178_180
private theorem h180_181 : Mixed 87917 88609 := RectGroup180.rows
private theorem h181_182 : Mixed 88609 89107 := RectGroup181.rows
private theorem h180_182 : Mixed 87917 89107 := mixed_join (b:=88609) h180_181 h181_182
private theorem h182_183 : Mixed 89107 89627 := RectGroup182.rows
private theorem h183_184 : Mixed 89627 90121 := RectGroup183.rows
private theorem h182_184 : Mixed 89107 90121 := mixed_join (b:=89627) h182_183 h183_184
private theorem h180_184 : Mixed 87917 90121 := mixed_join (b:=89107) h180_182 h182_184
private theorem h176_184 : Mixed 85751 90121 := mixed_join (b:=87917) h176_180 h180_184
private theorem h184_185 : Mixed 90121 90677 := RectGroup184.rows
private theorem h185_186 : Mixed 90677 91243 := RectGroup185.rows
private theorem h184_186 : Mixed 90121 91243 := mixed_join (b:=90677) h184_185 h185_186
private theorem h186_187 : Mixed 91243 91813 := RectGroup186.rows
private theorem h187_188 : Mixed 91813 92363 := RectGroup187.rows
private theorem h186_188 : Mixed 91243 92363 := mixed_join (b:=91813) h186_187 h187_188
private theorem h184_188 : Mixed 90121 92363 := mixed_join (b:=91243) h184_186 h186_188
private theorem h188_189 : Mixed 92363 92821 := RectGroup188.rows
private theorem h189_190 : Mixed 92821 93329 := RectGroup189.rows
private theorem h188_190 : Mixed 92363 93329 := mixed_join (b:=92821) h188_189 h189_190
private theorem h190_191 : Mixed 93329 93941 := RectGroup190.rows
private theorem h191_192 : Mixed 93941 94463 := RectGroup191.rows
private theorem h190_192 : Mixed 93329 94463 := mixed_join (b:=93941) h190_191 h191_192
private theorem h188_192 : Mixed 92363 94463 := mixed_join (b:=93329) h188_190 h190_192
private theorem h184_192 : Mixed 90121 94463 := mixed_join (b:=92363) h184_188 h188_192
private theorem h176_192 : Mixed 85751 94463 := mixed_join (b:=90121) h176_184 h184_192
private theorem h160_192 : Mixed 77171 94463 := mixed_join (b:=85751) h160_176 h176_192
private theorem h128_192 : Mixed 59957 94463 := mixed_join (b:=77171) h128_160 h160_192
private theorem h192_193 : Mixed 94463 95009 := RectGroup192.rows
private theorem h193_194 : Mixed 95009 95507 := RectGroup193.rows
private theorem h192_194 : Mixed 94463 95507 := mixed_join (b:=95009) h192_193 h193_194
private theorem h194_195 : Mixed 95507 96017 := RectGroup194.rows
private theorem h195_196 : Mixed 96017 96601 := RectGroup195.rows
private theorem h194_196 : Mixed 95507 96601 := mixed_join (b:=96017) h194_195 h195_196
private theorem h192_196 : Mixed 94463 96601 := mixed_join (b:=95507) h192_194 h194_196
private theorem h196_197 : Mixed 96601 97169 := RectGroup196.rows
private theorem h197_198 : Mixed 97169 97787 := RectGroup197.rows
private theorem h196_198 : Mixed 96601 97787 := mixed_join (b:=97169) h196_197 h197_198
private theorem h198_199 : Mixed 97787 98369 := RectGroup198.rows
private theorem h199_200 : Mixed 98369 98897 := RectGroup199.rows
private theorem h198_200 : Mixed 97787 98897 := mixed_join (b:=98369) h198_199 h199_200
private theorem h196_200 : Mixed 96601 98897 := mixed_join (b:=97787) h196_198 h198_200
private theorem h192_200 : Mixed 94463 98897 := mixed_join (b:=96601) h192_196 h196_200
private theorem h200_201 : Mixed 98897 99401 := RectGroup200.rows
private theorem h201_202 : Mixed 99401 99961 := RectGroup201.rows
private theorem h200_202 : Mixed 98897 99961 := mixed_join (b:=99401) h200_201 h201_202
private theorem h202_203 : Mixed 99961 100519 := RectGroup202.rows
private theorem h203_204 : Mixed 100519 101117 := RectGroup203.rows
private theorem h202_204 : Mixed 99961 101117 := mixed_join (b:=100519) h202_203 h203_204
private theorem h200_204 : Mixed 98897 101117 := mixed_join (b:=99961) h200_202 h202_204
private theorem h204_205 : Mixed 101117 101611 := RectGroup204.rows
private theorem h205_206 : Mixed 101611 102107 := RectGroup205.rows
private theorem h204_206 : Mixed 101117 102107 := mixed_join (b:=101611) h204_205 h205_206
private theorem h206_207 : Mixed 102107 102647 := RectGroup206.rows
private theorem h207_208 : Mixed 102647 103319 := RectGroup207.rows
private theorem h206_208 : Mixed 102107 103319 := mixed_join (b:=102647) h206_207 h207_208
private theorem h204_208 : Mixed 101117 103319 := mixed_join (b:=102107) h204_206 h206_208
private theorem h200_208 : Mixed 98897 103319 := mixed_join (b:=101117) h200_204 h204_208
private theorem h192_208 : Mixed 94463 103319 := mixed_join (b:=98897) h192_200 h200_208
private theorem h208_209 : Mixed 103319 103913 := RectGroup208.rows
private theorem h209_210 : Mixed 103913 104417 := RectGroup209.rows
private theorem h208_210 : Mixed 103319 104417 := mixed_join (b:=103913) h208_209 h209_210
private theorem h210_211 : Mixed 104417 104947 := RectGroup210.rows
private theorem h211_212 : Mixed 104947 105517 := RectGroup211.rows
private theorem h210_212 : Mixed 104417 105517 := mixed_join (b:=104947) h210_211 h211_212
private theorem h208_212 : Mixed 103319 105517 := mixed_join (b:=104417) h208_210 h210_212
private theorem h212_213 : Mixed 105517 106123 := RectGroup212.rows
private theorem h213_214 : Mixed 106123 106657 := RectGroup213.rows
private theorem h212_214 : Mixed 105517 106657 := mixed_join (b:=106123) h212_213 h213_214
private theorem h214_215 : Mixed 106657 107137 := RectGroup214.rows
private theorem h215_216 : Mixed 107137 107837 := RectGroup215.rows
private theorem h214_216 : Mixed 106657 107837 := mixed_join (b:=107137) h214_215 h215_216
private theorem h212_216 : Mixed 105517 107837 := mixed_join (b:=106657) h212_214 h214_216
private theorem h208_216 : Mixed 103319 107837 := mixed_join (b:=105517) h208_212 h212_216
private theorem h216_217 : Mixed 107837 108347 := RectGroup216.rows
private theorem h217_218 : Mixed 108347 108917 := RectGroup217.rows
private theorem h216_218 : Mixed 107837 108917 := mixed_join (b:=108347) h216_217 h217_218
private theorem h218_219 : Mixed 108917 109433 := RectGroup218.rows
private theorem h219_220 : Mixed 109433 109937 := RectGroup219.rows
private theorem h218_220 : Mixed 108917 109937 := mixed_join (b:=109433) h218_219 h219_220
private theorem h216_220 : Mixed 107837 109937 := mixed_join (b:=108917) h216_218 h218_220
private theorem h220_221 : Mixed 109937 110581 := RectGroup220.rows
private theorem h221_222 : Mixed 110581 111121 := RectGroup221.rows
private theorem h220_222 : Mixed 109937 111121 := mixed_join (b:=110581) h220_221 h221_222
private theorem h222_223 : Mixed 111121 111731 := RectGroup222.rows
private theorem h223_224 : Mixed 111731 112247 := RectGroup223.rows
private theorem h222_224 : Mixed 111121 112247 := mixed_join (b:=111731) h222_223 h223_224
private theorem h220_224 : Mixed 109937 112247 := mixed_join (b:=111121) h220_222 h222_224
private theorem h216_224 : Mixed 107837 112247 := mixed_join (b:=109937) h216_220 h220_224
private theorem h208_224 : Mixed 103319 112247 := mixed_join (b:=107837) h208_216 h216_224
private theorem h192_224 : Mixed 94463 112247 := mixed_join (b:=103319) h192_208 h208_224
private theorem h224_225 : Mixed 112247 112877 := RectGroup224.rows
private theorem h225_226 : Mixed 112877 113341 := RectGroup225.rows
private theorem h224_226 : Mixed 112247 113341 := mixed_join (b:=112877) h224_225 h225_226
private theorem h226_227 : Mixed 113341 113957 := RectGroup226.rows
private theorem h227_228 : Mixed 113957 114571 := RectGroup227.rows
private theorem h226_228 : Mixed 113341 114571 := mixed_join (b:=113957) h226_227 h227_228
private theorem h224_228 : Mixed 112247 114571 := mixed_join (b:=113341) h224_226 h226_228
private theorem h228_229 : Mixed 114571 115117 := RectGroup228.rows
private theorem h229_230 : Mixed 115117 115679 := RectGroup229.rows
private theorem h228_230 : Mixed 114571 115679 := mixed_join (b:=115117) h228_229 h229_230
private theorem h230_231 : Mixed 115679 116167 := RectGroup230.rows
private theorem h231_232 : Mixed 116167 116791 := RectGroup231.rows
private theorem h230_232 : Mixed 115679 116791 := mixed_join (b:=116167) h230_231 h231_232
private theorem h228_232 : Mixed 114571 116791 := mixed_join (b:=115679) h228_230 h230_232
private theorem h224_232 : Mixed 112247 116791 := mixed_join (b:=114571) h224_228 h228_232
private theorem h232_233 : Mixed 116791 117329 := RectGroup232.rows
private theorem h233_234 : Mixed 117329 117841 := RectGroup233.rows
private theorem h232_234 : Mixed 116791 117841 := mixed_join (b:=117329) h232_233 h233_234
private theorem h234_235 : Mixed 117841 118423 := RectGroup234.rows
private theorem h235_236 : Mixed 118423 119033 := RectGroup235.rows
private theorem h234_236 : Mixed 117841 119033 := mixed_join (b:=118423) h234_235 h235_236
private theorem h232_236 : Mixed 116791 119033 := mixed_join (b:=117841) h232_234 h234_236
private theorem h236_237 : Mixed 119033 119627 := RectGroup236.rows
private theorem h237_238 : Mixed 119627 120103 := RectGroup237.rows
private theorem h236_238 : Mixed 119033 120103 := mixed_join (b:=119627) h236_237 h237_238
private theorem h238_239 : Mixed 120103 120709 := RectGroup238.rows
private theorem h239_240 : Mixed 120709 121189 := RectGroup239.rows
private theorem h238_240 : Mixed 120103 121189 := mixed_join (b:=120709) h238_239 h239_240
private theorem h236_240 : Mixed 119033 121189 := mixed_join (b:=120103) h236_238 h238_240
private theorem h232_240 : Mixed 116791 121189 := mixed_join (b:=119033) h232_236 h236_240
private theorem h224_240 : Mixed 112247 121189 := mixed_join (b:=116791) h224_232 h232_240
private theorem h240_241 : Mixed 121189 121711 := RectGroup240.rows
private theorem h241_242 : Mixed 121711 122267 := RectGroup241.rows
private theorem h240_242 : Mixed 121189 122267 := mixed_join (b:=121711) h240_241 h241_242
private theorem h242_243 : Mixed 122267 122839 := RectGroup242.rows
private theorem h243_244 : Mixed 122839 123427 := RectGroup243.rows
private theorem h242_244 : Mixed 122267 123427 := mixed_join (b:=122839) h242_243 h243_244
private theorem h240_244 : Mixed 121189 123427 := mixed_join (b:=122267) h240_242 h242_244
private theorem h244_245 : Mixed 123427 123953 := RectGroup244.rows
private theorem h245_246 : Mixed 123953 124513 := RectGroup245.rows
private theorem h244_246 : Mixed 123427 124513 := mixed_join (b:=123953) h244_245 h245_246
private theorem h246_247 : Mixed 124513 125101 := RectGroup246.rows
private theorem h247_248 : Mixed 125101 125651 := RectGroup247.rows
private theorem h246_248 : Mixed 124513 125651 := mixed_join (b:=125101) h246_247 h247_248
private theorem h244_248 : Mixed 123427 125651 := mixed_join (b:=124513) h244_246 h246_248
private theorem h240_248 : Mixed 121189 125651 := mixed_join (b:=123427) h240_244 h244_248
private theorem h248_249 : Mixed 125651 126199 := RectGroup248.rows
private theorem h249_250 : Mixed 126199 126751 := RectGroup249.rows
private theorem h248_250 : Mixed 125651 126751 := mixed_join (b:=126199) h248_249 h249_250
private theorem h250_251 : Mixed 126751 127399 := RectGroup250.rows
private theorem h251_252 : Mixed 127399 127913 := RectGroup251.rows
private theorem h250_252 : Mixed 126751 127913 := mixed_join (b:=127399) h250_251 h251_252
private theorem h248_252 : Mixed 125651 127913 := mixed_join (b:=126751) h248_250 h250_252
private theorem h252_253 : Mixed 127913 128473 := RectGroup252.rows
private theorem h253_254 : Mixed 128473 128993 := RectGroup253.rows
private theorem h252_254 : Mixed 127913 128993 := mixed_join (b:=128473) h252_253 h253_254
private theorem h254_255 : Mixed 128993 129529 := RectGroup254.rows
private theorem h255_256 : Mixed 129529 130127 := RectGroup255.rows
private theorem h256_257 : Mixed 130127 130573 := RectGroup256.rows
private theorem h255_257 : Mixed 129529 130573 := mixed_join (b:=130127) h255_256 h256_257
private theorem h254_257 : Mixed 128993 130573 := mixed_join (b:=129529) h254_255 h255_257
private theorem h252_257 : Mixed 127913 130573 := mixed_join (b:=128993) h252_254 h254_257
private theorem h248_257 : Mixed 125651 130573 := mixed_join (b:=127913) h248_252 h252_257
private theorem h240_257 : Mixed 121189 130573 := mixed_join (b:=125651) h240_248 h248_257
private theorem h224_257 : Mixed 112247 130573 := mixed_join (b:=121189) h224_240 h240_257
private theorem h192_257 : Mixed 94463 130573 := mixed_join (b:=112247) h192_224 h224_257
private theorem h128_257 : Mixed 59957 130573 := mixed_join (b:=94463) h128_192 h192_257
private theorem h0_257 : Mixed 2 130573 := mixed_join (b:=59957) h0_128 h128_257
public theorem all_rows : Mixed 2 130573 := h0_257
end ButheNumeric.Rect
