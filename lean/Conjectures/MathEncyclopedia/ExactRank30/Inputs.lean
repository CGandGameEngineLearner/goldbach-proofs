import Conjectures.MathEncyclopedia.ExactRank30.R00
import Conjectures.MathEncyclopedia.ExactRank30.R01
import Conjectures.MathEncyclopedia.ExactRank30.R02
import Conjectures.MathEncyclopedia.ExactRank30.R03
import Conjectures.MathEncyclopedia.ExactRank30.R04
import Conjectures.MathEncyclopedia.ExactRank30.R05
import Conjectures.MathEncyclopedia.ExactRank30.R06
import Conjectures.MathEncyclopedia.ExactRank30.R07
import Conjectures.MathEncyclopedia.ExactRank30.R08
import Conjectures.MathEncyclopedia.ExactRank30.R09
import Conjectures.MathEncyclopedia.ExactRank30.R10
import Conjectures.MathEncyclopedia.ExactRank30.R11
import Conjectures.MathEncyclopedia.ExactRank30.R12
import Conjectures.MathEncyclopedia.ExactRank30.R13
import Conjectures.MathEncyclopedia.ExactRank30.R14
import Conjectures.MathEncyclopedia.ExactRank30.R15
import Conjectures.MathEncyclopedia.ExactRank30.R16
import Conjectures.MathEncyclopedia.ExactRank30.R17
import Conjectures.MathEncyclopedia.ExactRank30.R18
import Conjectures.MathEncyclopedia.ExactRank30.R19
import Conjectures.MathEncyclopedia.ExactRank30.R20
import Conjectures.MathEncyclopedia.ExactRank30.R21
import Conjectures.MathEncyclopedia.ExactRank30.R22
import Conjectures.MathEncyclopedia.ExactRank30.R23
import Conjectures.MathEncyclopedia.ExactRank30.R24
import Conjectures.MathEncyclopedia.ExactRank30.R25
import Conjectures.MathEncyclopedia.ExactRank30.R26
import Conjectures.MathEncyclopedia.ExactRank30.R27
import Conjectures.MathEncyclopedia.ExactRank30.R28
import Conjectures.MathEncyclopedia.ExactRank30.R29
import Conjectures.MathEncyclopedia.ExactRank30.R30
import Conjectures.MathEncyclopedia.ExactRank30.R31
import Conjectures.MathEncyclopedia.ExactRank30.R32
import Conjectures.MathEncyclopedia.ExactRank30.R33
import Conjectures.MathEncyclopedia.ExactRank30.R34
import Conjectures.MathEncyclopedia.ExactRank30.R35
import Conjectures.MathEncyclopedia.ExactRank30.R36
import Conjectures.MathEncyclopedia.ExactRank30.R37
import Conjectures.MathEncyclopedia.ExactRank30.R38
import Conjectures.MathEncyclopedia.ExactRank30.R39
import Conjectures.MathEncyclopedia.ExactRank30.R40
import Conjectures.MathEncyclopedia.ExactRank30.R41
import Conjectures.MathEncyclopedia.ExactRank30.R42
import Conjectures.MathEncyclopedia.ExactRank30.R43
import Conjectures.MathEncyclopedia.ExactRank30.R44
import Conjectures.MathEncyclopedia.ExactRank30.R45
import Conjectures.MathEncyclopedia.ExactRank30.R46
import Conjectures.MathEncyclopedia.ExactRank30.R47
import Conjectures.MathEncyclopedia.ExactRank30.R48
import Conjectures.MathEncyclopedia.ExactRank30.X0
import Conjectures.MathEncyclopedia.ExactRank30.X1
import Conjectures.MathEncyclopedia.ExactRank30.X2
import Conjectures.MathEncyclopedia.ExactRank30.X3
import Conjectures.MathEncyclopedia.ExactRank30.X4
import Conjectures.MathEncyclopedia.ExactRank30.X5
import Conjectures.MathEncyclopedia.ExactRank30.X6
import Conjectures.MathEncyclopedia.ExactRank30.X7
import Conjectures.MathEncyclopedia.ExactRank30.X8
import Conjectures.MathEncyclopedia.ExactRank30.X9
import Conjectures.MathEncyclopedia.ExactRank30.X10
import Conjectures.MathEncyclopedia.ExactRank30.X11
import Conjectures.MathEncyclopedia.ExactRank30.X12
import Conjectures.MathEncyclopedia.ExactRank30.X13
import Conjectures.MathEncyclopedia.ExactRank30.X14
import Conjectures.MathEncyclopedia.ExactRank30.X15
import Conjectures.MathEncyclopedia.ExactRank30.X16
import Conjectures.MathEncyclopedia.ExactRank30.X17
import Conjectures.MathEncyclopedia.ExactRank30.X18
import Conjectures.MathEncyclopedia.ExactRank30.X19
import Conjectures.MathEncyclopedia.ExactRank30.X20
import Conjectures.MathEncyclopedia.ExactRank30.X21
import Conjectures.MathEncyclopedia.ExactRank30.X22
import Conjectures.MathEncyclopedia.ExactRank30.X23
import Conjectures.MathEncyclopedia.ExactRank30.X24
import Conjectures.MathEncyclopedia.ExactRank30.X25
import Conjectures.MathEncyclopedia.ExactRank30.X26
import Conjectures.MathEncyclopedia.ExactRank30.X27
import Conjectures.MathEncyclopedia.ExactRank30.X28
import Conjectures.MathEncyclopedia.ExactRank30.X29
import Conjectures.MathEncyclopedia.ExactRank30.X30
import Conjectures.MathEncyclopedia.ExactRank30.X31
import Conjectures.MathEncyclopedia.ExactRank30.X32
import Conjectures.MathEncyclopedia.ExactRank30.X33
import Conjectures.MathEncyclopedia.ExactRank30.X34

namespace Elkies30.Cert.Stored
def z3 : Tree := oct 0 0 0 0 0 0 0 0
def z5 : Tree := .n (.n z3 z3) (.n z3 z3)
def z7 : Tree := .n (.n z5 z5) (.n z5 z5)
def sZero : Tree := .n (.n (.n z7 z7) (.n z7 z7)) (.n (.n z7 z7) (.n z7 z7))
def data : Tree := (.n (.n (.n (.n (.n (.n s00 s01) (.n s02 s03)) (.n (.n s04 s05) (.n s06 s07))) (.n (.n (.n s08 s09) (.n s10 s11)) (.n (.n s12 s13) (.n s14 s15)))) (.n (.n (.n (.n s16 s17) (.n s18 s19)) (.n (.n s20 s21) (.n s22 s23))) (.n (.n (.n s24 s25) (.n s26 s27)) (.n (.n s28 s29) (.n s30 s31))))) (.n (.n (.n (.n (.n s32 s33) (.n s34 s35)) (.n (.n s36 s37) (.n s38 s39))) (.n (.n (.n s40 s41) (.n s42 s43)) (.n (.n s44 s45) (.n s46 s47)))) (.n (.n (.n (.n s48 sZero) (.n sZero sZero)) (.n (.n sZero sZero) (.n sZero sZero))) (.n (.n (.n sZero sZero) (.n sZero sZero)) (.n (.n sZero sZero) (.n sZero sZero))))))
def x0 : Tree := oct xr0 xr1 xr2 xr3 xr4 xr5 xr6 xr7
def x1 : Tree := oct xr8 xr9 xr10 xr11 xr12 xr13 xr14 xr15
def x2 : Tree := oct xr16 xr17 xr18 xr19 xr20 xr21 xr22 xr23
def x3 : Tree := oct xr24 xr25 xr26 xr27 xr28 xr29 xr30 xr31
def x4 : Tree := oct xr32 xr33 xr34 xr35 xr36 xr37 xr38 xr39
def x5 : Tree := oct xr40 xr41 xr42 xr43 xr44 xr45 xr46 xr47
def x6 : Tree := oct xr48 xr49 xr50 xr51 xr52 xr53 xr54 xr55
def x7 : Tree := oct xr56 xr57 xr58 xr59 xr60 xr61 xr62 xr63
def x8 : Tree := oct xr64 xr65 xr66 xr67 xr68 xr69 xr70 xr71
def x9 : Tree := oct xr72 xr73 xr74 xr75 xr76 xr77 xr78 xr79
def x10 : Tree := oct xr80 xr81 xr82 xr83 xr84 xr85 xr86 xr87
def x11 : Tree := oct xr88 xr89 xr90 xr91 xr92 xr93 xr94 xr95
def x12 : Tree := oct xr96 xr97 xr98 xr99 xr100 xr101 xr102 xr103
def x13 : Tree := oct xr104 xr105 xr106 xr107 xr108 xr109 xr110 xr111
def x14 : Tree := oct xr112 xr113 xr114 xr115 xr116 xr117 xr118 xr119
def x15 : Tree := oct xr120 xr121 xr122 xr123 xr124 xr125 xr126 xr127
def x16 : Tree := oct xr128 xr129 xr130 xr131 xr132 xr133 xr134 xr135
def x17 : Tree := oct xr136 xr137 xr138 xr139 xr140 xr141 xr142 xr143
def x18 : Tree := oct xr144 xr145 xr146 xr147 xr148 xr149 xr150 xr151
def x19 : Tree := oct xr152 xr153 xr154 xr155 xr156 xr157 xr158 xr159
def x20 : Tree := oct xr160 xr161 xr162 xr163 xr164 xr165 xr166 xr167
def x21 : Tree := oct xr168 xr169 xr170 xr171 xr172 xr173 xr174 xr175
def x22 : Tree := oct xr176 xr177 xr178 xr179 xr180 xr181 xr182 xr183
def x23 : Tree := oct xr184 xr185 xr186 xr187 xr188 xr189 xr190 xr191
def x24 : Tree := oct xr192 xr193 xr194 xr195 xr196 xr197 xr198 xr199
def x25 : Tree := oct xr200 xr201 xr202 xr203 xr204 xr205 xr206 xr207
def x26 : Tree := oct xr208 xr209 xr210 xr211 xr212 xr213 xr214 xr215
def x27 : Tree := oct xr216 xr217 xr218 xr219 xr220 xr221 xr222 xr223
def x28 : Tree := oct xr224 xr225 xr226 xr227 xr228 xr229 xr230 xr231
def x29 : Tree := oct xr232 xr233 xr234 xr235 xr236 xr237 xr238 xr239
def x30 : Tree := oct xr240 xr241 xr242 xr243 xr244 xr245 xr246 xr247
def x31 : Tree := oct xr248 xr249 xr250 xr251 xr252 xr253 xr254 xr255
def x32 : Tree := oct xr256 xr257 xr258 xr259 xr260 xr261 xr262 xr263
def x33 : Tree := oct xr264 xr265 xr266 xr267 xr268 xr269 xr270 xr271
def x34 : Tree := oct xr272 xr273 xr274 xr275 xr276 xr277 xr278 xr279
def x35 : Tree := oct xr280 xr281 xr282 xr283 xr284 xr285 xr286 xr287
def x36 : Tree := oct xr288 xr289 xr290 xr291 xr292 xr293 xr294 xr295
def x37 : Tree := oct xr296 xr297 xr298 xr299 xr300 xr301 xr302 xr303
def x38 : Tree := oct xr304 xr305 xr306 xr307 xr308 xr309 xr310 xr311
def x39 : Tree := oct xr312 xr313 xr314 xr315 xr316 xr317 xr318 xr319
def x40 : Tree := oct xr320 xr321 xr322 xr323 xr324 xr325 xr326 xr327
def x41 : Tree := oct xr328 xr329 xr330 xr331 xr332 xr333 xr334 xr335
def x42 : Tree := oct xr336 xr337 xr338 xr339 xr340 xr341 xr342 xr343
def x43 : Tree := oct xr344 xr345 xr346 xr347 xr348 xr349 xr350 xr351
def x44 : Tree := oct xr352 xr353 xr354 xr355 xr356 xr357 xr358 xr359
def x45 : Tree := oct xr360 xr361 xr362 xr363 xr364 xr365 xr366 xr367
def x46 : Tree := oct xr368 xr369 xr370 xr371 xr372 xr373 xr374 xr375
def x47 : Tree := oct xr376 xr377 xr378 xr379 xr380 xr381 xr382 xr383
def x48 : Tree := oct xr384 xr385 xr386 xr387 xr388 xr389 xr390 xr391
def x49 : Tree := oct xr392 xr393 xr394 xr395 xr396 xr397 xr398 xr399
def x50 : Tree := oct xr400 xr401 xr402 xr403 xr404 xr405 xr406 xr407
def x51 : Tree := oct xr408 xr409 xr410 xr411 xr412 xr413 xr414 xr415
def x52 : Tree := oct xr416 xr417 xr418 xr419 xr420 xr421 xr422 xr423
def x53 : Tree := oct xr424 xr425 xr426 xr427 xr428 xr429 xr430 xr431
def x54 : Tree := oct xr432 xr433 xr434 xr435 xr436 xr437 xr438 xr439
def x55 : Tree := oct xr440 xr441 xr442 xr443 xr444 xr445 xr446 xr447
def x56 : Tree := oct xr448 xr449 xr450 xr451 xr452 xr453 xr454 xr455
def x57 : Tree := oct xr456 xr457 xr458 xr459 xr460 xr461 xr462 xr463
def x58 : Tree := oct xr464 xr465 xr466 xr467 xr468 xr469 xr470 xr471
def x59 : Tree := oct xr472 xr473 xr474 xr475 xr476 xr477 xr478 xr479
def x60 : Tree := oct xr480 xr481 xr482 xr483 xr484 xr485 xr486 xr487
def x61 : Tree := oct xr488 xr489 xr490 xr491 xr492 xr493 xr494 xr495
def x62 : Tree := oct xr496 xr497 xr498 xr499 xr500 xr501 xr502 xr503
def x63 : Tree := oct xr504 xr505 xr506 xr507 xr508 xr509 xr510 xr511
def x64 : Tree := oct xr512 xr513 xr514 xr515 xr516 xr517 xr518 xr519
def x65 : Tree := oct xr520 xr521 xr522 xr523 xr524 xr525 xr526 xr527
def x66 : Tree := oct xr528 xr529 xr530 xr531 xr532 xr533 xr534 xr535
def x67 : Tree := oct xr536 xr537 xr538 xr539 xr540 xr541 xr542 xr543
def x68 : Tree := oct xr544 xr545 xr546 xr547 xr548 xr549 xr550 xr551
def x69 : Tree := oct xr552 xr553 xr554 xr555 xr556 xr557 xr558 xr559
def x70 : Tree := oct xr560 xr561 xr562 xr563 xr564 xr565 xr566 xr567
def x71 : Tree := oct xr568 xr569 xr570 xr571 xr572 xr573 xr574 xr575
def x72 : Tree := oct xr576 xr577 xr578 xr579 xr580 xr581 xr582 xr583
def x73 : Tree := oct xr584 xr585 xr586 xr587 xr588 xr589 xr590 xr591
def x74 : Tree := oct xr592 xr593 xr594 xr595 xr596 xr597 xr598 xr599
def x75 : Tree := oct xr600 xr601 xr602 xr603 xr604 xr605 xr606 xr607
def x76 : Tree := oct xr608 xr609 xr610 xr611 xr612 xr613 xr614 xr615
def x77 : Tree := oct xr616 xr617 xr618 xr619 xr620 xr621 xr622 xr623
def x78 : Tree := oct xr624 xr625 xr626 xr627 xr628 xr629 xr630 xr631
def x79 : Tree := oct xr632 xr633 xr634 xr635 xr636 xr637 xr638 xr639
def x80 : Tree := oct xr640 xr641 xr642 xr643 xr644 xr645 xr646 xr647
def x81 : Tree := oct xr648 xr649 xr650 xr651 xr652 xr653 xr654 xr655
def x82 : Tree := oct xr656 xr657 xr658 xr659 xr660 xr661 xr662 xr663
def x83 : Tree := oct xr664 xr665 xr666 xr667 xr668 xr669 xr670 xr671
def x84 : Tree := oct xr672 xr673 xr674 xr675 xr676 xr677 xr678 xr679
def x85 : Tree := oct xr680 xr681 xr682 xr683 xr684 xr685 xr686 xr687
def x86 : Tree := oct xr688 xr689 xr690 xr691 xr692 xr693 xr694 xr695
def x87 : Tree := oct xr696 xr697 xr698 xr699 xr700 xr701 xr702 xr703
def x88 : Tree := oct xr704 xr705 xr706 xr707 xr708 xr709 xr710 xr711
def x89 : Tree := oct xr712 xr713 xr714 xr715 xr716 xr717 xr718 xr719
def x90 : Tree := oct xr720 xr721 xr722 xr723 xr724 xr725 xr726 xr727
def x91 : Tree := oct xr728 xr729 xr730 xr731 xr732 xr733 xr734 xr735
def x92 : Tree := oct xr736 xr737 xr738 xr739 xr740 xr741 xr742 xr743
def x93 : Tree := oct xr744 xr745 xr746 xr747 xr748 xr749 xr750 xr751
def x94 : Tree := oct xr752 xr753 xr754 xr755 xr756 xr757 xr758 xr759
def x95 : Tree := oct xr760 xr761 xr762 xr763 xr764 xr765 xr766 xr767
def x96 : Tree := oct xr768 xr769 xr770 xr771 xr772 xr773 xr774 xr775
def x97 : Tree := oct xr776 xr777 xr778 xr779 xr780 xr781 xr782 xr783
def x98 : Tree := oct xr784 xr785 xr786 xr787 xr788 xr789 xr790 xr791
def x99 : Tree := oct xr792 xr793 xr794 xr795 xr796 xr797 xr798 xr799
def x100 : Tree := oct xr800 xr801 xr802 xr803 xr804 xr805 xr806 xr807
def x101 : Tree := oct xr808 xr809 xr810 xr811 xr812 xr813 xr814 xr815
def x102 : Tree := oct xr816 xr817 xr818 xr819 xr820 xr821 xr822 xr823
def x103 : Tree := oct xr824 xr825 xr826 xr827 xr828 xr829 xr830 xr831
def x104 : Tree := oct xr832 xr833 xr834 xr835 xr836 xr837 xr838 xr839
def x105 : Tree := oct xr840 xr841 xr842 xr843 xr844 xr845 xr846 xr847
def x106 : Tree := oct xr848 xr849 xr850 xr851 xr852 xr853 xr854 xr855
def x107 : Tree := oct xr856 xr857 xr858 xr859 xr860 xr861 xr862 xr863
def x108 : Tree := oct xr864 xr865 xr866 xr867 xr868 xr869 xr870 xr871
def x109 : Tree := oct xr872 xr873 xr874 xr875 xr876 xr877 xr878 xr879
def x110 : Tree := oct xr880 xr881 xr882 xr883 xr884 xr885 xr886 xr887
def x111 : Tree := oct xr888 xr889 xr890 xr891 xr892 xr893 xr894 xr895
def x112 : Tree := oct xr896 xr897 xr898 xr899 xr900 xr901 xr902 xr903
def x113 : Tree := oct xr904 xr905 xr906 xr907 xr908 xr909 xr910 xr911
def x114 : Tree := oct xr912 xr913 xr914 xr915 xr916 xr917 xr918 xr919
def x115 : Tree := oct xr920 xr921 xr922 xr923 xr924 xr925 xr926 xr927
def x116 : Tree := oct xr928 xr929 xr930 xr931 xr932 xr933 xr934 xr935
def x117 : Tree := oct xr936 xr937 xr938 xr939 xr940 xr941 xr942 xr943
def x118 : Tree := oct xr944 xr945 xr946 xr947 xr948 xr949 xr950 xr951
def x119 : Tree := oct xr952 xr953 xr954 xr955 xr956 xr957 xr958 xr959
def x120 : Tree := oct xr960 xr961 xr962 xr963 xr964 xr965 xr966 xr967
def x121 : Tree := oct xr968 xr969 xr970 xr971 xr972 xr973 xr974 xr975
def x122 : Tree := oct xr976 xr977 xr978 xr979 xr980 xr981 xr982 xr983
def x123 : Tree := oct xr984 xr985 xr986 xr987 xr988 xr989 xr990 xr991
def x124 : Tree := oct xr992 xr993 xr994 xr995 xr996 xr997 xr998 xr999
def x125 : Tree := oct xr1000 xr1001 xr1002 xr1003 xr1004 xr1005 xr1006 xr1007
def x126 : Tree := oct xr1008 xr1009 xr1010 xr1011 xr1012 xr1013 xr1014 xr1015
def x127 : Tree := oct xr1016 xr1017 xr1018 xr1019 xr1020 xr1021 xr1022 xr1023
def x128 : Tree := oct xr1024 xr1025 xr1026 xr1027 xr1028 xr1029 xr1030 xr1031
def x129 : Tree := oct xr1032 xr1033 xr1034 xr1035 xr1036 xr1037 xr1038 xr1039
def x130 : Tree := oct xr1040 xr1041 xr1042 xr1043 xr1044 xr1045 xr1046 xr1047
def x131 : Tree := oct xr1048 xr1049 xr1050 xr1051 xr1052 xr1053 xr1054 xr1055
def x132 : Tree := oct xr1056 xr1057 xr1058 xr1059 xr1060 xr1061 xr1062 xr1063
def x133 : Tree := oct xr1064 xr1065 xr1066 xr1067 xr1068 xr1069 xr1070 xr1071
def x134 : Tree := oct xr1072 xr1073 xr1074 xr1075 xr1076 xr1077 xr1078 xr1079
def x135 : Tree := oct xr1080 xr1081 xr1082 xr1083 xr1084 xr1085 xr1086 xr1087
def x136 : Tree := oct xr1088 xr1089 xr1090 xr1091 xr1092 xr1093 xr1094 xr1095
def x137 : Tree := oct xr1096 xr1097 xr1098 xr1099 xr1100 xr1101 xr1102 xr1103
def x138 : Tree := oct xr1104 xr1105 xr1106 xr1107 xr1108 xr1109 xr1110 xr1111
def x139 : Tree := oct xr1112 xr1113 xr1114 xr1115 xr1116 xr1117 xr1118 xr1119
def x140 : Tree := oct xr1120 xr1121 xr1122 xr1123 xr1124 xr1125 xr1126 xr1127
def x141 : Tree := oct xr1128 xr1129 xr1130 xr1131 xr1132 xr1133 xr1134 xr1135
def x142 : Tree := oct xr1136 xr1137 xr1138 xr1139 xr1140 xr1141 xr1142 xr1143
def x143 : Tree := oct xr1144 xr1145 xr1146 xr1147 xr1148 xr1149 xr1150 xr1151
def x144 : Tree := oct xr1152 xr1153 xr1154 xr1155 xr1156 xr1157 xr1158 xr1159
def x145 : Tree := oct xr1160 xr1161 xr1162 xr1163 xr1164 xr1165 xr1166 xr1167
def x146 : Tree := oct xr1168 xr1169 xr1170 xr1171 xr1172 xr1173 xr1174 xr1175
def x147 : Tree := oct xr1176 xr1177 xr1178 xr1179 xr1180 xr1181 xr1182 xr1183
def x148 : Tree := oct xr1184 xr1185 xr1186 xr1187 xr1188 xr1189 xr1190 xr1191
def x149 : Tree := oct xr1192 xr1193 xr1194 xr1195 xr1196 xr1197 xr1198 xr1199
def x150 : Tree := oct xr1200 xr1201 xr1202 xr1203 xr1204 xr1205 xr1206 xr1207
def x151 : Tree := oct xr1208 xr1209 xr1210 xr1211 xr1212 xr1213 xr1214 xr1215
def x152 : Tree := oct xr1216 xr1217 xr1218 xr1219 xr1220 xr1221 xr1222 xr1223
def x153 : Tree := oct xr1224 xr1225 xr1226 xr1227 xr1228 xr1229 xr1230 xr1231
def x154 : Tree := oct xr1232 xr1233 xr1234 xr1235 xr1236 xr1237 xr1238 xr1239
def x155 : Tree := oct xr1240 xr1241 xr1242 xr1243 xr1244 xr1245 xr1246 xr1247
def x156 : Tree := oct xr1248 xr1249 xr1250 xr1251 xr1252 xr1253 xr1254 xr1255
def x157 : Tree := oct xr1256 xr1257 xr1258 xr1259 xr1260 xr1261 xr1262 xr1263
def x158 : Tree := oct xr1264 xr1265 xr1266 xr1267 xr1268 xr1269 xr1270 xr1271
def x159 : Tree := oct xr1272 xr1273 xr1274 xr1275 xr1276 xr1277 xr1278 xr1279
def x160 : Tree := oct xr1280 xr1281 xr1282 xr1283 xr1284 xr1285 xr1286 xr1287
def x161 : Tree := oct xr1288 xr1289 xr1290 xr1291 xr1292 xr1293 xr1294 xr1295
def x162 : Tree := oct xr1296 xr1297 xr1298 xr1299 xr1300 xr1301 xr1302 xr1303
def x163 : Tree := oct xr1304 xr1305 xr1306 xr1307 xr1308 xr1309 xr1310 xr1311
def x164 : Tree := oct xr1312 xr1313 xr1314 xr1315 xr1316 xr1317 xr1318 xr1319
def x165 : Tree := oct xr1320 xr1321 xr1322 xr1323 xr1324 xr1325 xr1326 xr1327
def x166 : Tree := oct xr1328 xr1329 xr1330 xr1331 xr1332 xr1333 xr1334 xr1335
def x167 : Tree := oct xr1336 xr1337 xr1338 xr1339 xr1340 xr1341 xr1342 xr1343
def x168 : Tree := oct xr1344 xr1345 xr1346 xr1347 xr1348 xr1349 xr1350 xr1351
def x169 : Tree := oct xr1352 xr1353 xr1354 xr1355 xr1356 xr1357 xr1358 xr1359
def x170 : Tree := oct xr1360 xr1361 xr1362 xr1363 xr1364 xr1365 xr1366 xr1367
def x171 : Tree := oct xr1368 xr1369 xr1370 xr1371 xr1372 xr1373 xr1374 xr1375
def x172 : Tree := oct xr1376 xr1377 xr1378 xr1379 xr1380 xr1381 xr1382 xr1383
def x173 : Tree := oct xr1384 xr1385 xr1386 xr1387 xr1388 xr1389 xr1390 xr1391
def x174 : Tree := oct xr1392 xr1393 xr1394 xr1395 xr1396 xr1397 xr1398 xr1399
def x175 : Tree := oct xr1400 xr1401 xr1402 xr1403 xr1404 xr1405 xr1406 xr1407
def x176 : Tree := oct xr1408 xr1409 xr1410 xr1411 xr1412 xr1413 xr1414 xr1415
def x177 : Tree := oct xr1416 xr1417 xr1418 xr1419 xr1420 xr1421 xr1422 xr1423
def x178 : Tree := oct xr1424 xr1425 xr1426 xr1427 xr1428 xr1429 xr1430 xr1431
def x179 : Tree := oct xr1432 xr1433 xr1434 xr1435 xr1436 xr1437 xr1438 xr1439
def x180 : Tree := oct xr1440 xr1441 xr1442 xr1443 xr1444 xr1445 xr1446 xr1447
def x181 : Tree := oct xr1448 xr1449 xr1450 xr1451 xr1452 xr1453 xr1454 xr1455
def x182 : Tree := oct xr1456 xr1457 xr1458 xr1459 xr1460 xr1461 xr1462 xr1463
def x183 : Tree := oct xr1464 xr1465 xr1466 xr1467 xr1468 xr1469 xr1470 xr1471
def x184 : Tree := oct xr1472 xr1473 xr1474 xr1475 xr1476 xr1477 xr1478 xr1479
def x185 : Tree := oct xr1480 xr1481 xr1482 xr1483 xr1484 xr1485 xr1486 xr1487
def x186 : Tree := oct xr1488 xr1489 xr1490 xr1491 xr1492 xr1493 xr1494 xr1495
def x187 : Tree := oct xr1496 xr1497 xr1498 xr1499 xr1500 xr1501 xr1502 xr1503
def x188 : Tree := oct xr1504 xr1505 xr1506 xr1507 xr1508 xr1509 xr1510 xr1511
def x189 : Tree := oct xr1512 xr1513 xr1514 xr1515 xr1516 xr1517 xr1518 xr1519
def x190 : Tree := oct xr1520 xr1521 xr1522 xr1523 xr1524 xr1525 xr1526 xr1527
def x191 : Tree := oct xr1528 xr1529 xr1530 xr1531 xr1532 xr1533 xr1534 xr1535
def x192 : Tree := oct xr1536 xr1537 xr1538 xr1539 xr1540 xr1541 xr1542 xr1543
def x193 : Tree := oct xr1544 xr1545 xr1546 xr1547 xr1548 xr1549 xr1550 xr1551
def x194 : Tree := oct xr1552 xr1553 xr1554 xr1555 xr1556 xr1557 xr1558 xr1559
def x195 : Tree := oct xr1560 xr1561 xr1562 xr1563 xr1564 xr1565 xr1566 xr1567
def x196 : Tree := oct xr1568 xr1569 xr1570 xr1571 xr1572 xr1573 xr1574 xr1575
def x197 : Tree := oct xr1576 xr1577 xr1578 xr1579 xr1580 xr1581 xr1582 xr1583
def x198 : Tree := oct xr1584 xr1585 xr1586 xr1587 xr1588 xr1589 xr1590 xr1591
def x199 : Tree := oct xr1592 xr1593 xr1594 xr1595 xr1596 xr1597 xr1598 xr1599
def x200 : Tree := oct xr1600 xr1601 xr1602 xr1603 xr1604 xr1605 xr1606 xr1607
def x201 : Tree := oct xr1608 xr1609 xr1610 xr1611 xr1612 xr1613 xr1614 xr1615
def x202 : Tree := oct xr1616 xr1617 xr1618 xr1619 xr1620 xr1621 xr1622 xr1623
def x203 : Tree := oct xr1624 xr1625 xr1626 xr1627 xr1628 xr1629 xr1630 xr1631
def x204 : Tree := oct xr1632 xr1633 xr1634 xr1635 xr1636 xr1637 xr1638 xr1639
def x205 : Tree := oct xr1640 xr1641 xr1642 xr1643 xr1644 xr1645 xr1646 xr1647
def x206 : Tree := oct xr1648 xr1649 xr1650 xr1651 xr1652 xr1653 xr1654 xr1655
def x207 : Tree := oct xr1656 xr1657 xr1658 xr1659 xr1660 xr1661 xr1662 xr1663
def x208 : Tree := oct xr1664 xr1665 xr1666 xr1667 xr1668 xr1669 xr1670 xr1671
def x209 : Tree := oct xr1672 xr1673 xr1674 xr1675 xr1676 xr1677 xr1678 xr1679
def x210 : Tree := oct xr1680 xr1681 xr1682 xr1683 xr1684 xr1685 xr1686 xr1687
def x211 : Tree := oct xr1688 xr1689 xr1690 xr1691 xr1692 xr1693 xr1694 xr1695
def x212 : Tree := oct xr1696 xr1697 xr1698 xr1699 xr1700 xr1701 xr1702 xr1703
def x213 : Tree := oct xr1704 xr1705 xr1706 xr1707 xr1708 xr1709 xr1710 xr1711
def x214 : Tree := oct xr1712 xr1713 xr1714 xr1715 xr1716 xr1717 xr1718 xr1719
def x215 : Tree := oct xr1720 xr1721 xr1722 xr1723 xr1724 xr1725 xr1726 xr1727
def x216 : Tree := oct xr1728 xr1729 xr1730 xr1731 xr1732 xr1733 xr1734 xr1735
def x217 : Tree := oct xr1736 xr1737 xr1738 xr1739 xr1740 xr1741 xr1742 xr1743
def x218 : Tree := oct xr1744 xr1745 xr1746 xr1747 xr1748 xr1749 xr1750 xr1751
def x219 : Tree := oct xr1752 xr1753 xr1754 xr1755 xr1756 xr1757 xr1758 xr1759
def x220 : Tree := oct xr1760 xr1761 xr1762 xr1763 xr1764 xr1765 xr1766 xr1767
def x221 : Tree := oct xr1768 xr1769 xr1770 xr1771 xr1772 xr1773 xr1774 xr1775
def x222 : Tree := oct xr1776 xr1777 xr1778 xr1779 xr1780 xr1781 xr1782 xr1783
def x223 : Tree := oct xr1784 xr1785 xr1786 xr1787 xr1788 xr1789 xr1790 xr1791
def x224 : Tree := oct xr1792 xr1793 xr1794 xr1795 xr1796 xr1797 xr1798 xr1799
def x225 : Tree := oct xr1800 xr1801 xr1802 xr1803 xr1804 xr1805 xr1806 xr1807
def x226 : Tree := oct xr1808 xr1809 xr1810 xr1811 xr1812 xr1813 xr1814 xr1815
def x227 : Tree := oct xr1816 xr1817 xr1818 xr1819 xr1820 xr1821 xr1822 xr1823
def x228 : Tree := oct xr1824 xr1825 xr1826 xr1827 xr1828 xr1829 xr1830 xr1831
def x229 : Tree := oct xr1832 xr1833 xr1834 xr1835 xr1836 xr1837 xr1838 xr1839
def x230 : Tree := oct xr1840 xr1841 xr1842 xr1843 xr1844 xr1845 xr1846 xr1847
def x231 : Tree := oct xr1848 xr1849 xr1850 xr1851 xr1852 xr1853 xr1854 xr1855
def x232 : Tree := oct xr1856 xr1857 xr1858 xr1859 xr1860 xr1861 xr1862 xr1863
def x233 : Tree := oct xr1864 xr1865 xr1866 xr1867 xr1868 xr1869 xr1870 xr1871
def x234 : Tree := oct xr1872 xr1873 xr1874 xr1875 xr1876 xr1877 xr1878 xr1879
def x235 : Tree := oct xr1880 xr1881 xr1882 xr1883 xr1884 xr1885 xr1886 xr1887
def x236 : Tree := oct xr1888 xr1889 xr1890 xr1891 xr1892 xr1893 xr1894 xr1895
def x237 : Tree := oct xr1896 xr1897 xr1898 xr1899 xr1900 xr1901 xr1902 xr1903
def x238 : Tree := oct xr1904 xr1905 xr1906 xr1907 xr1908 xr1909 xr1910 xr1911
def x239 : Tree := oct xr1912 xr1913 xr1914 xr1915 xr1916 xr1917 xr1918 xr1919
def x240 : Tree := oct xr1920 xr1921 xr1922 xr1923 xr1924 xr1925 xr1926 xr1927
def x241 : Tree := oct xr1928 xr1929 xr1930 xr1931 xr1932 xr1933 xr1934 xr1935
def x242 : Tree := oct xr1936 xr1937 xr1938 xr1939 xr1940 xr1941 xr1942 xr1943
def x243 : Tree := oct xr1944 xr1945 xr1946 xr1947 xr1948 xr1949 xr1950 xr1951
def x244 : Tree := oct xr1952 xr1953 xr1954 xr1955 xr1956 xr1957 xr1958 xr1959
def x245 : Tree := oct xr1960 xr1961 xr1962 xr1963 xr1964 xr1965 xr1966 xr1967
def x246 : Tree := oct xr1968 xr1969 xr1970 xr1971 xr1972 xr1973 xr1974 xr1975
def x247 : Tree := oct xr1976 xr1977 xr1978 xr1979 xr1980 xr1981 xr1982 xr1983
def x248 : Tree := oct xr1984 xr1985 xr1986 xr1987 xr1988 xr1989 xr1990 xr1991
def x249 : Tree := oct xr1992 xr1993 xr1994 xr1995 xr1996 xr1997 xr1998 xr1999
def x250 : Tree := oct xr2000 xr2001 xr2002 xr2003 xr2004 xr2005 xr2006 xr2007
def x251 : Tree := oct xr2008 xr2009 xr2010 xr2011 xr2012 xr2013 xr2014 xr2015
def x252 : Tree := oct xr2016 xr2017 xr2018 xr2019 xr2020 xr2021 xr2022 xr2023
def x253 : Tree := oct xr2024 xr2025 xr2026 xr2027 xr2028 xr2029 xr2030 xr2031
def x254 : Tree := oct xr2032 xr2033 xr2034 xr2035 xr2036 xr2037 xr2038 xr2039
def x255 : Tree := oct xr2040 xr2041 xr2042 xr2043 xr2044 xr2045 xr2046 xr2047
def x256 : Tree := oct xr2048 xr2049 xr2050 xr2051 xr2052 xr2053 xr2054 xr2055
def x257 : Tree := oct xr2056 xr2057 xr2058 xr2059 xr2060 xr2061 xr2062 xr2063
def x258 : Tree := oct xr2064 xr2065 xr2066 xr2067 xr2068 xr2069 xr2070 xr2071
def x259 : Tree := oct xr2072 xr2073 xr2074 xr2075 xr2076 xr2077 xr2078 xr2079
def x260 : Tree := oct xr2080 xr2081 xr2082 xr2083 xr2084 xr2085 xr2086 xr2087
def x261 : Tree := oct xr2088 xr2089 xr2090 xr2091 xr2092 xr2093 xr2094 xr2095
def x262 : Tree := oct xr2096 xr2097 xr2098 xr2099 xr2100 xr2101 xr2102 xr2103
def x263 : Tree := oct xr2104 xr2105 xr2106 xr2107 xr2108 xr2109 xr2110 xr2111
def x264 : Tree := oct xr2112 xr2113 xr2114 xr2115 xr2116 xr2117 xr2118 xr2119
def x265 : Tree := oct xr2120 xr2121 xr2122 xr2123 xr2124 xr2125 xr2126 xr2127
def x266 : Tree := oct xr2128 xr2129 xr2130 xr2131 xr2132 xr2133 xr2134 xr2135
def x267 : Tree := oct xr2136 xr2137 xr2138 xr2139 xr2140 xr2141 xr2142 xr2143
def x268 : Tree := oct xr2144 xr2145 xr2146 xr2147 xr2148 xr2149 xr2150 xr2151
def x269 : Tree := oct xr2152 xr2153 xr2154 xr2155 xr2156 xr2157 xr2158 xr2159
def x270 : Tree := oct xr2160 xr2161 xr2162 xr2163 xr2164 xr2165 xr2166 xr2167
def x271 : Tree := oct xr2168 xr2169 xr2170 xr2171 xr2172 xr2173 xr2174 xr2175
def x272 : Tree := oct xr2176 xr2177 xr2178 xr2179 xr2180 xr2181 xr2182 xr2183
def x273 : Tree := oct xr2184 xr2185 xr2186 xr2187 xr2188 xr2189 xr2190 xr2191
def x274 : Tree := oct xr2192 xr2193 xr2194 xr2195 xr2196 xr2197 xr2198 xr2199
def x275 : Tree := oct xr2200 xr2201 xr2202 xr2203 xr2204 xr2205 xr2206 xr2207
def x276 : Tree := oct xr2208 xr2209 xr2210 xr2211 xr2212 xr2213 xr2214 xr2215
def x277 : Tree := oct xr2216 xr2217 xr2218 xr2219 xr2220 xr2221 xr2222 xr2223
def x278 : Tree := oct xr2224 xr2225 xr2226 xr2227 xr2228 xr2229 xr2230 xr2231
def x279 : Tree := oct xr2232 xr2233 xr2234 xr2235 xr2236 xr2237 xr2238 xr2239
def x280 : Tree := oct xr2240 xr2241 xr2242 xr2243 xr2244 xr2245 xr2246 xr2247
def x281 : Tree := oct xr2248 xr2249 xr2250 xr2251 xr2252 xr2253 xr2254 xr2255
def x282 : Tree := oct xr2256 xr2257 xr2258 xr2259 xr2260 xr2261 xr2262 xr2263
def x283 : Tree := oct xr2264 xr2265 xr2266 xr2267 xr2268 xr2269 xr2270 xr2271
def x284 : Tree := oct xr2272 xr2273 xr2274 xr2275 xr2276 xr2277 xr2278 xr2279
def x285 : Tree := oct xr2280 xr2281 xr2282 xr2283 xr2284 xr2285 xr2286 xr2287
def x286 : Tree := oct xr2288 xr2289 xr2290 xr2291 xr2292 xr2293 xr2294 xr2295
def x287 : Tree := oct xr2296 xr2297 xr2298 xr2299 xr2300 xr2301 xr2302 xr2303
def x288 : Tree := oct xr2304 xr2305 xr2306 xr2307 xr2308 xr2309 xr2310 xr2311
def x289 : Tree := oct xr2312 xr2313 xr2314 xr2315 xr2316 xr2317 xr2318 xr2319
def x290 : Tree := oct xr2320 xr2321 xr2322 xr2323 xr2324 xr2325 xr2326 xr2327
def x291 : Tree := oct xr2328 xr2329 xr2330 xr2331 xr2332 xr2333 xr2334 xr2335
def x292 : Tree := oct xr2336 xr2337 xr2338 xr2339 xr2340 xr2341 xr2342 xr2343
def x293 : Tree := oct xr2344 xr2345 xr2346 xr2347 xr2348 xr2349 xr2350 xr2351
def x294 : Tree := oct xr2352 xr2353 xr2354 xr2355 xr2356 xr2357 xr2358 xr2359
def x295 : Tree := oct xr2360 xr2361 xr2362 xr2363 xr2364 xr2365 xr2366 xr2367
def x296 : Tree := oct xr2368 xr2369 xr2370 xr2371 xr2372 xr2373 xr2374 xr2375
def x297 : Tree := oct xr2376 xr2377 xr2378 xr2379 xr2380 xr2381 xr2382 xr2383
def x298 : Tree := oct xr2384 xr2385 xr2386 xr2387 xr2388 xr2389 xr2390 xr2391
def x299 : Tree := oct xr2392 xr2393 xr2394 xr2395 xr2396 xr2397 xr2398 xr2399
def x300 : Tree := oct xr2400 xr2401 xr2402 xr2403 xr2404 xr2405 xr2406 xr2407
def x301 : Tree := oct xr2408 xr2409 xr2410 xr2411 xr2412 xr2413 xr2414 xr2415
def x302 : Tree := oct xr2416 xr2417 xr2418 xr2419 xr2420 xr2421 xr2422 xr2423
def x303 : Tree := oct xr2424 xr2425 xr2426 xr2427 xr2428 xr2429 xr2430 xr2431
def x304 : Tree := oct xr2432 xr2433 xr2434 xr2435 xr2436 xr2437 xr2438 xr2439
def x305 : Tree := oct xr2440 xr2441 xr2442 xr2443 xr2444 xr2445 xr2446 xr2447
def x306 : Tree := oct xr2448 xr2449 xr2450 xr2451 xr2452 xr2453 xr2454 xr2455
def x307 : Tree := oct xr2456 xr2457 xr2458 xr2459 xr2460 xr2461 xr2462 xr2463
def x308 : Tree := oct xr2464 xr2465 xr2466 xr2467 xr2468 xr2469 xr2470 xr2471
def x309 : Tree := oct xr2472 xr2473 xr2474 xr2475 xr2476 xr2477 xr2478 xr2479
def x310 : Tree := oct xr2480 xr2481 xr2482 xr2483 xr2484 xr2485 xr2486 xr2487
def x311 : Tree := oct xr2488 xr2489 xr2490 xr2491 xr2492 xr2493 xr2494 xr2495
def x312 : Tree := oct xr2496 xr2497 xr2498 xr2499 xr2500 xr2501 xr2502 xr2503
def x313 : Tree := oct xr2504 xr2505 xr2506 xr2507 xr2508 xr2509 xr2510 xr2511
def x314 : Tree := oct xr2512 xr2513 xr2514 xr2515 xr2516 xr2517 xr2518 xr2519
def x315 : Tree := oct xr2520 xr2521 xr2522 xr2523 xr2524 xr2525 xr2526 xr2527
def x316 : Tree := oct xr2528 xr2529 xr2530 xr2531 xr2532 xr2533 xr2534 xr2535
def x317 : Tree := oct xr2536 xr2537 xr2538 xr2539 xr2540 xr2541 xr2542 xr2543
def x318 : Tree := oct xr2544 xr2545 xr2546 xr2547 xr2548 xr2549 xr2550 xr2551
def x319 : Tree := oct xr2552 xr2553 xr2554 xr2555 xr2556 xr2557 xr2558 xr2559
def x320 : Tree := oct xr2560 xr2561 xr2562 xr2563 xr2564 xr2565 xr2566 xr2567
def x321 : Tree := oct xr2568 xr2569 xr2570 xr2571 xr2572 xr2573 xr2574 xr2575
def x322 : Tree := oct xr2576 xr2577 xr2578 xr2579 xr2580 xr2581 xr2582 xr2583
def x323 : Tree := oct xr2584 xr2585 xr2586 xr2587 xr2588 xr2589 xr2590 xr2591
def x324 : Tree := oct xr2592 xr2593 xr2594 xr2595 xr2596 xr2597 xr2598 xr2599
def x325 : Tree := oct xr2600 xr2601 xr2602 xr2603 xr2604 xr2605 xr2606 xr2607
def x326 : Tree := oct xr2608 xr2609 xr2610 xr2611 xr2612 xr2613 xr2614 xr2615
def x327 : Tree := oct xr2616 xr2617 xr2618 xr2619 xr2620 xr2621 xr2622 xr2623
def x328 : Tree := oct xr2624 xr2625 xr2626 xr2627 xr2628 xr2629 xr2630 xr2631
def x329 : Tree := oct xr2632 xr2633 xr2634 xr2635 xr2636 xr2637 xr2638 xr2639
def x330 : Tree := oct xr2640 xr2641 xr2642 xr2643 xr2644 xr2645 xr2646 xr2647
def x331 : Tree := oct xr2648 xr2649 xr2650 xr2651 xr2652 xr2653 xr2654 xr2655
def x332 : Tree := oct xr2656 xr2657 xr2658 xr2659 xr2660 xr2661 xr2662 xr2663
def x333 : Tree := oct xr2664 xr2665 xr2666 xr2667 xr2668 xr2669 xr2670 xr2671
def x334 : Tree := oct xr2672 xr2673 xr2674 xr2675 xr2676 xr2677 xr2678 xr2679
def x335 : Tree := oct xr2680 xr2681 xr2682 xr2683 xr2684 xr2685 xr2686 xr2687
def x336 : Tree := oct xr2688 xr2689 xr2690 xr2691 xr2692 xr2693 xr2694 xr2695
def x337 : Tree := oct xr2696 xr2697 xr2698 xr2699 xr2700 xr2701 xr2702 xr2703
def x338 : Tree := oct xr2704 xr2705 xr2706 xr2707 xr2708 xr2709 xr2710 xr2711
def x339 : Tree := oct xr2712 xr2713 xr2714 xr2715 xr2716 xr2717 xr2718 xr2719
def x340 : Tree := oct xr2720 xr2721 xr2722 xr2723 xr2724 xr2725 xr2726 xr2727
def x341 : Tree := oct xr2728 xr2729 xr2730 xr2731 xr2732 xr2733 xr2734 xr2735
def x342 : Tree := oct xr2736 xr2737 xr2738 xr2739 xr2740 xr2741 xr2742 xr2743
def x343 : Tree := oct xr2744 xr2745 xr2746 xr2747 xr2748 xr2749 xr2750 xr2751
def x344 : Tree := oct xr2752 xr2753 xr2754 xr2755 xr2756 xr2757 xr2758 xr2759
def x345 : Tree := oct xr2760 xr2761 xr2762 xr2763 xr2764 xr2765 xr2766 xr2767
def x346 : Tree := oct xr2768 xr2769 xr2770 xr2771 xr2772 xr2773 xr2774 xr2775
def x347 : Tree := oct xr2776 xr2777 xr2778 xr2779 xr2780 xr2781 xr2782 xr2783
def x348 : Tree := oct xr2784 xr2785 xr2786 xr2787 xr2788 xr2789 xr2790 xr2791
def x349 : Tree := oct xr2792 xr2793 xr2794 xr2795 xr2796 xr2797 xr2798 xr2799
def x350 : Tree := oct xr2800 xr2801 xr2802 xr2803 xr2804 xr2805 xr2806 xr2807
def x351 : Tree := oct xr2808 xr2809 xr2810 xr2811 xr2812 xr2813 xr2814 xr2815
def x352 : Tree := oct xr2816 xr2817 xr2818 xr2819 xr2820 xr2821 xr2822 xr2823
def x353 : Tree := oct xr2824 xr2825 xr2826 xr2827 xr2828 xr2829 xr2830 xr2831
def x354 : Tree := oct xr2832 xr2833 xr2834 xr2835 xr2836 xr2837 xr2838 xr2839
def x355 : Tree := oct xr2840 xr2841 xr2842 xr2843 xr2844 xr2845 xr2846 xr2847
def x356 : Tree := oct xr2848 xr2849 xr2850 xr2851 xr2852 xr2853 xr2854 xr2855
def x357 : Tree := oct xr2856 xr2857 xr2858 xr2859 xr2860 xr2861 xr2862 xr2863
def x358 : Tree := oct xr2864 xr2865 xr2866 xr2867 xr2868 xr2869 xr2870 xr2871
def x359 : Tree := oct xr2872 xr2873 xr2874 xr2875 xr2876 xr2877 xr2878 xr2879
def x360 : Tree := oct xr2880 xr2881 xr2882 xr2883 xr2884 xr2885 xr2886 xr2887
def x361 : Tree := oct xr2888 xr2889 xr2890 xr2891 xr2892 xr2893 xr2894 xr2895
def x362 : Tree := oct xr2896 xr2897 xr2898 xr2899 xr2900 xr2901 xr2902 xr2903
def x363 : Tree := oct xr2904 xr2905 xr2906 xr2907 xr2908 xr2909 xr2910 xr2911
def x364 : Tree := oct xr2912 xr2913 xr2914 xr2915 xr2916 xr2917 xr2918 xr2919
def x365 : Tree := oct xr2920 xr2921 xr2922 xr2923 xr2924 xr2925 xr2926 xr2927
def x366 : Tree := oct xr2928 xr2929 xr2930 xr2931 xr2932 xr2933 xr2934 xr2935
def x367 : Tree := oct xr2936 xr2937 xr2938 xr2939 xr2940 xr2941 xr2942 xr2943
def x368 : Tree := oct xr2944 xr2945 xr2946 xr2947 xr2948 xr2949 xr2950 xr2951
def x369 : Tree := oct xr2952 xr2953 xr2954 xr2955 xr2956 xr2957 xr2958 xr2959
def x370 : Tree := oct xr2960 xr2961 xr2962 xr2963 xr2964 xr2965 xr2966 xr2967
def x371 : Tree := oct xr2968 xr2969 xr2970 xr2971 xr2972 xr2973 xr2974 xr2975
def x372 : Tree := oct xr2976 xr2977 xr2978 xr2979 xr2980 xr2981 xr2982 xr2983
def x373 : Tree := oct xr2984 xr2985 xr2986 xr2987 xr2988 xr2989 xr2990 xr2991
def x374 : Tree := oct xr2992 xr2993 xr2994 xr2995 xr2996 xr2997 xr2998 xr2999
def x375 : Tree := oct xr3000 xr3001 xr3002 xr3003 xr3004 xr3005 xr3006 xr3007
def x376 : Tree := oct xr3008 xr3009 xr3010 xr3011 xr3012 xr3013 xr3014 xr3015
def x377 : Tree := oct xr3016 xr3017 xr3018 xr3019 xr3020 xr3021 xr3022 xr3023
def x378 : Tree := oct xr3024 xr3025 xr3026 xr3027 xr3028 xr3029 xr3030 xr3031
def x379 : Tree := oct xr3032 xr3033 xr3034 xr3035 xr3036 xr3037 xr3038 xr3039
def x380 : Tree := oct xr3040 xr3041 xr3042 xr3043 xr3044 xr3045 xr3046 xr3047
def x381 : Tree := oct xr3048 xr3049 xr3050 xr3051 xr3052 xr3053 xr3054 xr3055
def x382 : Tree := oct xr3056 xr3057 xr3058 xr3059 xr3060 xr3061 xr3062 xr3063
def x383 : Tree := oct xr3064 xr3065 xr3066 xr3067 xr3068 xr3069 xr3070 xr3071
def x384 : Tree := oct xr3072 xr3073 xr3074 xr3075 xr3076 xr3077 xr3078 xr3079
def x385 : Tree := oct xr3080 xr3081 xr3082 xr3083 xr3084 xr3085 xr3086 xr3087
def x386 : Tree := oct xr3088 xr3089 xr3090 xr3091 xr3092 xr3093 xr3094 xr3095
def x387 : Tree := oct xr3096 xr3097 xr3098 xr3099 xr3100 xr3101 xr3102 xr3103
def x388 : Tree := oct xr3104 xr3105 xr3106 xr3107 xr3108 xr3109 xr3110 xr3111
def x389 : Tree := oct xr3112 xr3113 xr3114 xr3115 xr3116 xr3117 xr3118 xr3119
def x390 : Tree := oct xr3120 xr3121 xr3122 xr3123 xr3124 xr3125 xr3126 xr3127
def x391 : Tree := oct xr3128 xr3129 xr3130 xr3131 xr3132 xr3133 xr3134 xr3135
def x392 : Tree := oct xr3136 xr3137 xr3138 xr3139 xr3140 xr3141 xr3142 xr3143
def x393 : Tree := oct xr3144 xr3145 xr3146 xr3147 xr3148 xr3149 xr3150 xr3151
def x394 : Tree := oct xr3152 xr3153 xr3154 xr3155 xr3156 xr3157 xr3158 xr3159
def x395 : Tree := oct xr3160 xr3161 xr3162 xr3163 xr3164 xr3165 xr3166 xr3167
def x396 : Tree := oct xr3168 xr3169 xr3170 xr3171 xr3172 xr3173 xr3174 xr3175
def x397 : Tree := oct xr3176 xr3177 xr3178 xr3179 xr3180 xr3181 xr3182 xr3183
def x398 : Tree := oct xr3184 xr3185 xr3186 xr3187 xr3188 xr3189 xr3190 xr3191
def x399 : Tree := oct xr3192 xr3193 xr3194 xr3195 xr3196 xr3197 xr3198 xr3199
def x400 : Tree := oct xr3200 xr3201 xr3202 xr3203 xr3204 xr3205 xr3206 xr3207
def x401 : Tree := oct xr3208 xr3209 xr3210 xr3211 xr3212 xr3213 xr3214 xr3215
def x402 : Tree := oct xr3216 xr3217 xr3218 xr3219 xr3220 xr3221 xr3222 xr3223
def x403 : Tree := oct xr3224 xr3225 xr3226 xr3227 xr3228 xr3229 xr3230 xr3231
def x404 : Tree := oct xr3232 xr3233 xr3234 xr3235 xr3236 xr3237 xr3238 xr3239
def x405 : Tree := oct xr3240 xr3241 xr3242 xr3243 xr3244 xr3245 xr3246 xr3247
def x406 : Tree := oct xr3248 xr3249 xr3250 xr3251 xr3252 xr3253 xr3254 xr3255
def x407 : Tree := oct xr3256 xr3257 xr3258 xr3259 xr3260 xr3261 xr3262 xr3263
def x408 : Tree := oct xr3264 xr3265 xr3266 xr3267 xr3268 xr3269 xr3270 xr3271
def x409 : Tree := oct xr3272 xr3273 xr3274 xr3275 xr3276 xr3277 xr3278 xr3279
def x410 : Tree := oct xr3280 xr3281 xr3282 xr3283 xr3284 xr3285 xr3286 xr3287
def x411 : Tree := oct xr3288 xr3289 xr3290 xr3291 xr3292 xr3293 xr3294 xr3295
def x412 : Tree := oct xr3296 xr3297 xr3298 xr3299 xr3300 xr3301 xr3302 xr3303
def x413 : Tree := oct xr3304 xr3305 xr3306 xr3307 xr3308 xr3309 xr3310 xr3311
def x414 : Tree := oct xr3312 xr3313 xr3314 xr3315 xr3316 xr3317 xr3318 xr3319
def x415 : Tree := oct xr3320 xr3321 xr3322 xr3323 xr3324 xr3325 xr3326 xr3327
def x416 : Tree := oct xr3328 xr3329 xr3330 xr3331 xr3332 xr3333 xr3334 xr3335
def x417 : Tree := oct xr3336 xr3337 xr3338 xr3339 xr3340 xr3341 xr3342 xr3343
def x418 : Tree := oct xr3344 xr3345 xr3346 xr3347 xr3348 xr3349 xr3350 xr3351
def x419 : Tree := oct xr3352 xr3353 xr3354 xr3355 xr3356 xr3357 xr3358 xr3359
def x420 : Tree := oct xr3360 xr3361 xr3362 xr3363 xr3364 xr3365 xr3366 xr3367
def x421 : Tree := oct xr3368 xr3369 xr3370 xr3371 xr3372 xr3373 xr3374 xr3375
def x422 : Tree := oct xr3376 xr3377 xr3378 xr3379 xr3380 xr3381 xr3382 xr3383
def x423 : Tree := oct xr3384 xr3385 xr3386 xr3387 xr3388 xr3389 xr3390 xr3391
def x424 : Tree := oct xr3392 xr3393 xr3394 xr3395 xr3396 xr3397 xr3398 xr3399
def x425 : Tree := oct xr3400 xr3401 xr3402 xr3403 xr3404 xr3405 xr3406 xr3407
def x426 : Tree := oct xr3408 xr3409 xr3410 xr3411 xr3412 xr3413 xr3414 xr3415
def x427 : Tree := oct xr3416 xr3417 xr3418 xr3419 xr3420 xr3421 xr3422 xr3423
def x428 : Tree := oct xr3424 xr3425 xr3426 xr3427 xr3428 xr3429 xr3430 xr3431
def x429 : Tree := oct xr3432 xr3433 xr3434 xr3435 xr3436 xr3437 xr3438 xr3439
def x430 : Tree := oct xr3440 xr3441 xr3442 xr3443 xr3444 xr3445 xr3446 xr3447
def x431 : Tree := oct xr3448 xr3449 xr3450 xr3451 xr3452 xr3453 xr3454 xr3455
def x432 : Tree := oct xr3456 xr3457 xr3458 xr3459 xr3460 xr3461 xr3462 xr3463
def x433 : Tree := oct xr3464 xr3465 xr3466 xr3467 xr3468 xr3469 xr3470 xr3471
def x434 : Tree := oct xr3472 xr3473 xr3474 xr3475 xr3476 xr3477 xr3478 xr3479
def x435 : Tree := oct xr3480 xr3481 xr3482 xr3483 xr3484 xr3485 xr3486 xr3487
def x436 : Tree := oct xr3488 xr3489 xr3490 xr3491 xr3492 xr3493 xr3494 xr3495
def x437 : Tree := oct xr3496 xr3497 xr3498 xr3499 xr3500 xr3501 xr3502 xr3503
def x438 : Tree := oct xr3504 xr3505 xr3506 xr3507 xr3508 xr3509 xr3510 xr3511
def x439 : Tree := oct xr3512 xr3513 xr3514 xr3515 xr3516 xr3517 xr3518 xr3519
def x440 : Tree := oct xr3520 xr3521 xr3522 xr3523 xr3524 xr3525 xr3526 xr3527
def x441 : Tree := oct xr3528 xr3529 xr3530 xr3531 xr3532 xr3533 xr3534 xr3535
def x442 : Tree := oct xr3536 xr3537 xr3538 xr3539 xr3540 xr3541 xr3542 xr3543
def x443 : Tree := oct xr3544 xr3545 xr3546 xr3547 xr3548 xr3549 xr3550 xr3551
def x444 : Tree := oct xr3552 xr3553 xr3554 xr3555 xr3556 xr3557 xr3558 xr3559
def x445 : Tree := oct xr3560 xr3561 xr3562 xr3563 xr3564 xr3565 xr3566 xr3567
def x446 : Tree := oct xr3568 xr3569 xr3570 xr3571 xr3572 xr3573 xr3574 xr3575
def x447 : Tree := oct xr3576 xr3577 xr3578 xr3579 xr3580 xr3581 xr3582 xr3583
def x448 : Tree := oct xr3584 xr3585 xr3586 xr3587 xr3588 xr3589 xr3590 xr3591
def x449 : Tree := oct xr3592 xr3593 xr3594 xr3595 xr3596 xr3597 xr3598 xr3599
def x450 : Tree := oct xr3600 xr3601 xr3602 xr3603 xr3604 xr3605 xr3606 xr3607
def x451 : Tree := oct xr3608 xr3609 xr3610 xr3611 xr3612 xr3613 xr3614 xr3615
def x452 : Tree := oct xr3616 xr3617 xr3618 xr3619 xr3620 xr3621 xr3622 xr3623
def x453 : Tree := oct xr3624 xr3625 xr3626 xr3627 xr3628 xr3629 xr3630 xr3631
def x454 : Tree := oct xr3632 xr3633 xr3634 xr3635 xr3636 xr3637 xr3638 xr3639
def x455 : Tree := oct xr3640 xr3641 xr3642 xr3643 xr3644 xr3645 xr3646 xr3647
def x456 : Tree := oct xr3648 xr3649 xr3650 xr3651 xr3652 xr3653 xr3654 xr3655
def x457 : Tree := oct xr3656 xr3657 xr3658 xr3659 xr3660 xr3661 xr3662 xr3663
def x458 : Tree := oct xr3664 xr3665 xr3666 xr3667 xr3668 xr3669 xr3670 xr3671
def x459 : Tree := oct xr3672 xr3673 xr3674 xr3675 xr3676 xr3677 xr3678 xr3679
def x460 : Tree := oct xr3680 xr3681 xr3682 xr3683 xr3684 xr3685 xr3686 xr3687
def x461 : Tree := oct xr3688 xr3689 xr3690 xr3691 xr3692 xr3693 xr3694 xr3695
def x462 : Tree := oct xr3696 xr3697 xr3698 xr3699 xr3700 xr3701 xr3702 xr3703
def x463 : Tree := oct xr3704 xr3705 xr3706 xr3707 xr3708 xr3709 xr3710 xr3711
def x464 : Tree := oct xr3712 xr3713 xr3714 xr3715 xr3716 xr3717 xr3718 xr3719
def x465 : Tree := oct xr3720 xr3721 xr3722 xr3723 xr3724 xr3725 xr3726 xr3727
def x466 : Tree := oct xr3728 xr3729 xr3730 xr3731 xr3732 xr3733 xr3734 xr3735
def x467 : Tree := oct xr3736 xr3737 xr3738 xr3739 xr3740 xr3741 xr3742 xr3743
def x468 : Tree := oct xr3744 xr3745 xr3746 xr3747 xr3748 xr3749 xr3750 xr3751
def x469 : Tree := oct xr3752 xr3753 xr3754 xr3755 xr3756 xr3757 xr3758 xr3759
def x470 : Tree := oct xr3760 xr3761 xr3762 xr3763 xr3764 xr3765 xr3766 xr3767
def x471 : Tree := oct xr3768 xr3769 xr3770 xr3771 xr3772 xr3773 xr3774 xr3775
def x472 : Tree := oct xr3776 xr3777 xr3778 xr3779 xr3780 xr3781 xr3782 xr3783
def x473 : Tree := oct xr3784 xr3785 xr3786 xr3787 xr3788 xr3789 xr3790 xr3791
def x474 : Tree := oct xr3792 xr3793 xr3794 xr3795 xr3796 xr3797 xr3798 xr3799
def x475 : Tree := oct xr3800 xr3801 xr3802 xr3803 xr3804 xr3805 xr3806 xr3807
def x476 : Tree := oct xr3808 xr3809 xr3810 xr3811 xr3812 xr3813 xr3814 xr3815
def x477 : Tree := oct xr3816 xr3817 xr3818 xr3819 xr3820 xr3821 xr3822 xr3823
def x478 : Tree := oct xr3824 xr3825 xr3826 xr3827 xr3828 xr3829 xr3830 xr3831
def x479 : Tree := oct xr3832 xr3833 xr3834 xr3835 xr3836 xr3837 xr3838 xr3839
def x480 : Tree := oct xr3840 xr3841 xr3842 xr3843 xr3844 xr3845 xr3846 xr3847
def x481 : Tree := oct xr3848 xr3849 xr3850 xr3851 xr3852 xr3853 xr3854 xr3855
def x482 : Tree := oct xr3856 xr3857 xr3858 xr3859 xr3860 xr3861 xr3862 xr3863
def x483 : Tree := oct xr3864 xr3865 xr3866 xr3867 xr3868 xr3869 xr3870 xr3871
def x484 : Tree := oct xr3872 xr3873 xr3874 xr3875 xr3876 xr3877 xr3878 xr3879
def x485 : Tree := oct xr3880 xr3881 xr3882 xr3883 xr3884 xr3885 xr3886 xr3887
def x486 : Tree := oct xr3888 xr3889 xr3890 xr3891 xr3892 xr3893 xr3894 xr3895
def x487 : Tree := oct xr3896 xr3897 xr3898 xr3899 xr3900 xr3901 xr3902 xr3903
def x488 : Tree := oct xr3904 xr3905 xr3906 xr3907 xr3908 xr3909 xr3910 xr3911
def x489 : Tree := oct xr3912 xr3913 xr3914 xr3915 xr3916 xr3917 xr3918 xr3919
def x490 : Tree := oct xr3920 xr3921 xr3922 xr3923 xr3924 xr3925 xr3926 xr3927
def x491 : Tree := oct xr3928 xr3929 xr3930 xr3931 xr3932 xr3933 xr3934 xr3935
def x492 : Tree := oct xr3936 xr3937 xr3938 xr3939 xr3940 xr3941 xr3942 xr3943
def x493 : Tree := oct xr3944 xr3945 xr3946 xr3947 xr3948 xr3949 xr3950 xr3951
def x494 : Tree := oct xr3952 xr3953 xr3954 xr3955 xr3956 xr3957 xr3958 xr3959
def x495 : Tree := oct xr3960 xr3961 xr3962 xr3963 xr3964 xr3965 xr3966 xr3967
def x496 : Tree := oct xr3968 xr3969 xr3970 xr3971 xr3972 xr3973 xr3974 xr3975
def x497 : Tree := oct xr3976 xr3977 xr3978 xr3979 xr3980 xr3981 xr3982 xr3983
def x498 : Tree := oct xr3984 xr3985 xr3986 xr3987 xr3988 xr3989 xr3990 xr3991
def x499 : Tree := oct xr3992 xr3993 xr3994 xr3995 xr3996 xr3997 xr3998 xr3999
def x500 : Tree := oct xr4000 xr4001 xr4002 xr4003 xr4004 xr4005 xr4006 xr4007
def x501 : Tree := oct xr4008 xr4009 xr4010 xr4011 xr4012 xr4013 xr4014 xr4015
def x502 : Tree := oct xr4016 xr4017 xr4018 xr4019 xr4020 xr4021 xr4022 xr4023
def x503 : Tree := oct xr4024 xr4025 xr4026 xr4027 xr4028 xr4029 xr4030 xr4031
def x504 : Tree := oct xr4032 xr4033 xr4034 xr4035 xr4036 xr4037 xr4038 xr4039
def x505 : Tree := oct xr4040 xr4041 xr4042 xr4043 xr4044 xr4045 xr4046 xr4047
def x506 : Tree := oct xr4048 xr4049 xr4050 xr4051 xr4052 xr4053 xr4054 xr4055
def x507 : Tree := oct xr4056 xr4057 xr4058 xr4059 xr4060 xr4061 xr4062 xr4063
def x508 : Tree := oct xr4064 xr4065 xr4066 xr4067 xr4068 xr4069 xr4070 xr4071
def x509 : Tree := oct xr4072 xr4073 xr4074 xr4075 xr4076 xr4077 xr4078 xr4079
def x510 : Tree := oct xr4080 xr4081 xr4082 xr4083 xr4084 xr4085 xr4086 xr4087
def x511 : Tree := oct xr4088 xr4089 xr4090 xr4091 xr4092 xr4093 xr4094 xr4095
def x512 : Tree := oct xr4096 xr4097 xr4098 xr4099 xr4100 xr4101 xr4102 xr4103
def x513 : Tree := oct xr4104 xr4105 xr4106 xr4107 xr4108 xr4109 xr4110 xr4111
def x514 : Tree := oct xr4112 xr4113 xr4114 xr4115 xr4116 xr4117 xr4118 xr4119
def x515 : Tree := oct xr4120 xr4121 xr4122 xr4123 xr4124 xr4125 xr4126 xr4127
def x516 : Tree := oct xr4128 xr4129 xr4130 xr4131 xr4132 xr4133 xr4134 xr4135
def x517 : Tree := oct xr4136 xr4137 xr4138 xr4139 xr4140 xr4141 xr4142 xr4143
def x518 : Tree := oct xr4144 xr4145 xr4146 xr4147 xr4148 xr4149 xr4150 xr4151
def x519 : Tree := oct xr4152 xr4153 xr4154 xr4155 xr4156 xr4157 xr4158 xr4159
def x520 : Tree := oct xr4160 xr4161 xr4162 xr4163 xr4164 xr4165 xr4166 xr4167
def x521 : Tree := oct xr4168 xr4169 xr4170 xr4171 xr4172 xr4173 xr4174 xr4175
def x522 : Tree := oct xr4176 xr4177 xr4178 xr4179 xr4180 xr4181 xr4182 xr4183
def x523 : Tree := oct xr4184 xr4185 xr4186 xr4187 xr4188 xr4189 xr4190 xr4191
def x524 : Tree := oct xr4192 xr4193 xr4194 xr4195 xr4196 xr4197 xr4198 xr4199
def x525 : Tree := oct xr4200 xr4201 xr4202 xr4203 xr4204 xr4205 xr4206 xr4207
def x526 : Tree := oct xr4208 xr4209 xr4210 xr4211 xr4212 xr4213 xr4214 xr4215
def x527 : Tree := oct xr4216 xr4217 xr4218 xr4219 xr4220 xr4221 xr4222 xr4223
def x528 : Tree := oct xr4224 xr4225 xr4226 xr4227 xr4228 xr4229 xr4230 xr4231
def x529 : Tree := oct xr4232 xr4233 xr4234 xr4235 xr4236 xr4237 xr4238 xr4239
def x530 : Tree := oct xr4240 xr4241 xr4242 xr4243 xr4244 xr4245 xr4246 xr4247
def x531 : Tree := oct xr4248 xr4249 xr4250 xr4251 xr4252 xr4253 xr4254 xr4255
def x532 : Tree := oct xr4256 xr4257 xr4258 xr4259 xr4260 xr4261 xr4262 xr4263
def x533 : Tree := oct xr4264 xr4265 xr4266 xr4267 xr4268 xr4269 xr4270 xr4271
def x534 : Tree := oct xr4272 xr4273 xr4274 xr4275 xr4276 xr4277 xr4278 xr4279
def x535 : Tree := oct xr4280 xr4281 xr4282 xr4283 xr4284 xr4285 xr4286 xr4287
def x536 : Tree := oct xr4288 xr4289 xr4290 xr4291 xr4292 xr4293 xr4294 xr4295
def x537 : Tree := oct xr4296 xr4297 xr4298 xr4299 xr4300 xr4301 xr4302 xr4303
def x538 : Tree := oct xr4304 xr4305 xr4306 xr4307 xr4308 xr4309 xr4310 xr4311
def x539 : Tree := oct xr4312 xr4313 xr4314 xr4315 xr4316 xr4317 xr4318 xr4319
def x540 : Tree := oct xr4320 xr4321 xr4322 xr4323 xr4324 xr4325 xr4326 xr4327
def x541 : Tree := oct xr4328 xr4329 xr4330 xr4331 xr4332 xr4333 xr4334 xr4335
def x542 : Tree := oct xr4336 xr4337 xr4338 xr4339 xr4340 xr4341 xr4342 xr4343
def x543 : Tree := oct xr4344 xr4345 xr4346 xr4347 xr4348 xr4349 xr4350 xr4351
def x544 : Tree := oct xr4352 xr4353 xr4354 xr4355 xr4356 xr4357 xr4358 xr4359
def x545 : Tree := oct xr4360 xr4361 xr4362 xr4363 xr4364 xr4365 xr4366 xr4367
def x546 : Tree := oct xr4368 xr4369 xr4370 xr4371 xr4372 xr4373 xr4374 xr4375
def x547 : Tree := oct xr4376 xr4377 xr4378 xr4379 xr4380 xr4381 xr4382 xr4383
def x548 : Tree := oct xr4384 xr4385 xr4386 xr4387 xr4388 xr4389 xr4390 xr4391
def x549 : Tree := oct xr4392 xr4393 xr4394 xr4395 xr4396 xr4397 xr4398 xr4399
def x550 : Tree := oct xr4400 xr4401 xr4402 xr4403 xr4404 xr4405 xr4406 xr4407
def x551 : Tree := oct xr4408 xr4409 xr4410 xr4411 xr4412 xr4413 xr4414 xr4415
def x552 : Tree := oct xr4416 xr4417 xr4418 xr4419 xr4420 xr4421 xr4422 xr4423
def x553 : Tree := oct xr4424 xr4425 xr4426 xr4427 xr4428 xr4429 xr4430 xr4431
def x554 : Tree := oct xr4432 xr4433 xr4434 xr4435 xr4436 xr4437 xr4438 xr4439
def x555 : Tree := oct xr4440 xr4441 xr4442 xr4443 xr4444 xr4445 xr4446 xr4447
def x556 : Tree := oct xr4448 xr4449 xr4450 xr4451 xr4452 xr4453 xr4454 xr4455
def x557 : Tree := oct xr4456 xr4457 xr4458 xr4459 xr4460 xr4461 xr4462 xr4463
def x558 : Tree := oct xr4464 xr4465 xr4466 xr4467 xr4468 xr4469 xr4470 xr4471
def x559 : Tree := oct xr4472 xr4473 xr4474 xr4475 xr4476 xr4477 xr4478 xr4479
def x560 : Tree := oct xr4480 xr4481 xr4482 xr4483 xr4484 xr4485 xr4486 xr4487
def x561 : Tree := oct xr4488 xr4489 xr4490 xr4491 xr4492 xr4493 xr4494 xr4495
def x562 : Tree := oct xr4496 xr4497 xr4498 xr4499 xr4500 xr4501 xr4502 xr4503
def x563 : Tree := oct xr4504 xr4505 xr4506 xr4507 xr4508 xr4509 xr4510 xr4511
def x564 : Tree := oct xr4512 xr4513 xr4514 xr4515 xr4516 xr4517 xr4518 xr4519
def x565 : Tree := oct xr4520 xr4521 xr4522 xr4523 xr4524 xr4525 xr4526 xr4527
def x566 : Tree := oct xr4528 xr4529 xr4530 xr4531 xr4532 xr4533 xr4534 xr4535
def x567 : Tree := oct xr4536 xr4537 xr4538 xr4539 xr4540 xr4541 xr4542 xr4543
def x568 : Tree := oct xr4544 xr4545 xr4546 xr4547 xr4548 xr4549 xr4550 xr4551
def x569 : Tree := oct xr4552 xr4553 xr4554 xr4555 xr4556 xr4557 xr4558 xr4559
def x570 : Tree := oct xr4560 xr4561 xr4562 xr4563 xr4564 xr4565 xr4566 xr4567
def x571 : Tree := oct xr4568 xr4569 xr4570 xr4571 xr4572 xr4573 xr4574 xr4575
def x572 : Tree := oct xr4576 xr4577 xr4578 xr4579 xr4580 xr4581 xr4582 xr4583
def x573 : Tree := oct xr4584 xr4585 xr4586 xr4587 xr4588 xr4589 xr4590 xr4591
def x574 : Tree := oct xr4592 xr4593 xr4594 xr4595 xr4596 xr4597 xr4598 xr4599
def x575 : Tree := oct xr4600 xr4601 xr4602 xr4603 xr4604 xr4605 xr4606 xr4607
def x576 : Tree := oct xr4608 xr4609 xr4610 xr4611 xr4612 xr4613 xr4614 xr4615
def x577 : Tree := oct xr4616 xr4617 xr4618 xr4619 xr4620 xr4621 xr4622 xr4623
def x578 : Tree := oct xr4624 xr4625 xr4626 xr4627 xr4628 xr4629 xr4630 xr4631
def x579 : Tree := oct xr4632 xr4633 xr4634 xr4635 xr4636 xr4637 xr4638 xr4639
def x580 : Tree := oct xr4640 xr4641 xr4642 xr4643 xr4644 xr4645 xr4646 xr4647
def x581 : Tree := oct xr4648 xr4649 xr4650 xr4651 xr4652 xr4653 xr4654 xr4655
def x582 : Tree := oct xr4656 xr4657 xr4658 xr4659 xr4660 xr4661 xr4662 xr4663
def x583 : Tree := oct xr4664 xr4665 xr4666 xr4667 xr4668 xr4669 xr4670 xr4671
def x584 : Tree := oct xr4672 xr4673 xr4674 xr4675 xr4676 xr4677 xr4678 xr4679
def chart : Tree := (.n (.n (.n (.n (.n (.n (.n (.n (.n (.n x0 x1) (.n x2 x3)) (.n (.n x4 x5) (.n x6 x7))) (.n (.n (.n x8 x9) (.n x10 x11)) (.n (.n x12 x13) (.n x14 x15)))) (.n (.n (.n (.n x16 x17) (.n x18 x19)) (.n (.n x20 x21) (.n x22 x23))) (.n (.n (.n x24 x25) (.n x26 x27)) (.n (.n x28 x29) (.n x30 x31))))) (.n (.n (.n (.n (.n x32 x33) (.n x34 x35)) (.n (.n x36 x37) (.n x38 x39))) (.n (.n (.n x40 x41) (.n x42 x43)) (.n (.n x44 x45) (.n x46 x47)))) (.n (.n (.n (.n x48 x49) (.n x50 x51)) (.n (.n x52 x53) (.n x54 x55))) (.n (.n (.n x56 x57) (.n x58 x59)) (.n (.n x60 x61) (.n x62 x63)))))) (.n (.n (.n (.n (.n (.n x64 x65) (.n x66 x67)) (.n (.n x68 x69) (.n x70 x71))) (.n (.n (.n x72 x73) (.n x74 x75)) (.n (.n x76 x77) (.n x78 x79)))) (.n (.n (.n (.n x80 x81) (.n x82 x83)) (.n (.n x84 x85) (.n x86 x87))) (.n (.n (.n x88 x89) (.n x90 x91)) (.n (.n x92 x93) (.n x94 x95))))) (.n (.n (.n (.n (.n x96 x97) (.n x98 x99)) (.n (.n x100 x101) (.n x102 x103))) (.n (.n (.n x104 x105) (.n x106 x107)) (.n (.n x108 x109) (.n x110 x111)))) (.n (.n (.n (.n x112 x113) (.n x114 x115)) (.n (.n x116 x117) (.n x118 x119))) (.n (.n (.n x120 x121) (.n x122 x123)) (.n (.n x124 x125) (.n x126 x127))))))) (.n (.n (.n (.n (.n (.n (.n x128 x129) (.n x130 x131)) (.n (.n x132 x133) (.n x134 x135))) (.n (.n (.n x136 x137) (.n x138 x139)) (.n (.n x140 x141) (.n x142 x143)))) (.n (.n (.n (.n x144 x145) (.n x146 x147)) (.n (.n x148 x149) (.n x150 x151))) (.n (.n (.n x152 x153) (.n x154 x155)) (.n (.n x156 x157) (.n x158 x159))))) (.n (.n (.n (.n (.n x160 x161) (.n x162 x163)) (.n (.n x164 x165) (.n x166 x167))) (.n (.n (.n x168 x169) (.n x170 x171)) (.n (.n x172 x173) (.n x174 x175)))) (.n (.n (.n (.n x176 x177) (.n x178 x179)) (.n (.n x180 x181) (.n x182 x183))) (.n (.n (.n x184 x185) (.n x186 x187)) (.n (.n x188 x189) (.n x190 x191)))))) (.n (.n (.n (.n (.n (.n x192 x193) (.n x194 x195)) (.n (.n x196 x197) (.n x198 x199))) (.n (.n (.n x200 x201) (.n x202 x203)) (.n (.n x204 x205) (.n x206 x207)))) (.n (.n (.n (.n x208 x209) (.n x210 x211)) (.n (.n x212 x213) (.n x214 x215))) (.n (.n (.n x216 x217) (.n x218 x219)) (.n (.n x220 x221) (.n x222 x223))))) (.n (.n (.n (.n (.n x224 x225) (.n x226 x227)) (.n (.n x228 x229) (.n x230 x231))) (.n (.n (.n x232 x233) (.n x234 x235)) (.n (.n x236 x237) (.n x238 x239)))) (.n (.n (.n (.n x240 x241) (.n x242 x243)) (.n (.n x244 x245) (.n x246 x247))) (.n (.n (.n x248 x249) (.n x250 x251)) (.n (.n x252 x253) (.n x254 x255)))))))) (.n (.n (.n (.n (.n (.n (.n (.n x256 x257) (.n x258 x259)) (.n (.n x260 x261) (.n x262 x263))) (.n (.n (.n x264 x265) (.n x266 x267)) (.n (.n x268 x269) (.n x270 x271)))) (.n (.n (.n (.n x272 x273) (.n x274 x275)) (.n (.n x276 x277) (.n x278 x279))) (.n (.n (.n x280 x281) (.n x282 x283)) (.n (.n x284 x285) (.n x286 x287))))) (.n (.n (.n (.n (.n x288 x289) (.n x290 x291)) (.n (.n x292 x293) (.n x294 x295))) (.n (.n (.n x296 x297) (.n x298 x299)) (.n (.n x300 x301) (.n x302 x303)))) (.n (.n (.n (.n x304 x305) (.n x306 x307)) (.n (.n x308 x309) (.n x310 x311))) (.n (.n (.n x312 x313) (.n x314 x315)) (.n (.n x316 x317) (.n x318 x319)))))) (.n (.n (.n (.n (.n (.n x320 x321) (.n x322 x323)) (.n (.n x324 x325) (.n x326 x327))) (.n (.n (.n x328 x329) (.n x330 x331)) (.n (.n x332 x333) (.n x334 x335)))) (.n (.n (.n (.n x336 x337) (.n x338 x339)) (.n (.n x340 x341) (.n x342 x343))) (.n (.n (.n x344 x345) (.n x346 x347)) (.n (.n x348 x349) (.n x350 x351))))) (.n (.n (.n (.n (.n x352 x353) (.n x354 x355)) (.n (.n x356 x357) (.n x358 x359))) (.n (.n (.n x360 x361) (.n x362 x363)) (.n (.n x364 x365) (.n x366 x367)))) (.n (.n (.n (.n x368 x369) (.n x370 x371)) (.n (.n x372 x373) (.n x374 x375))) (.n (.n (.n x376 x377) (.n x378 x379)) (.n (.n x380 x381) (.n x382 x383))))))) (.n (.n (.n (.n (.n (.n (.n x384 x385) (.n x386 x387)) (.n (.n x388 x389) (.n x390 x391))) (.n (.n (.n x392 x393) (.n x394 x395)) (.n (.n x396 x397) (.n x398 x399)))) (.n (.n (.n (.n x400 x401) (.n x402 x403)) (.n (.n x404 x405) (.n x406 x407))) (.n (.n (.n x408 x409) (.n x410 x411)) (.n (.n x412 x413) (.n x414 x415))))) (.n (.n (.n (.n (.n x416 x417) (.n x418 x419)) (.n (.n x420 x421) (.n x422 x423))) (.n (.n (.n x424 x425) (.n x426 x427)) (.n (.n x428 x429) (.n x430 x431)))) (.n (.n (.n (.n x432 x433) (.n x434 x435)) (.n (.n x436 x437) (.n x438 x439))) (.n (.n (.n x440 x441) (.n x442 x443)) (.n (.n x444 x445) (.n x446 x447)))))) (.n (.n (.n (.n (.n (.n x448 x449) (.n x450 x451)) (.n (.n x452 x453) (.n x454 x455))) (.n (.n (.n x456 x457) (.n x458 x459)) (.n (.n x460 x461) (.n x462 x463)))) (.n (.n (.n (.n x464 x465) (.n x466 x467)) (.n (.n x468 x469) (.n x470 x471))) (.n (.n (.n x472 x473) (.n x474 x475)) (.n (.n x476 x477) (.n x478 x479))))) (.n (.n (.n (.n (.n x480 x481) (.n x482 x483)) (.n (.n x484 x485) (.n x486 x487))) (.n (.n (.n x488 x489) (.n x490 x491)) (.n (.n x492 x493) (.n x494 x495)))) (.n (.n (.n (.n x496 x497) (.n x498 x499)) (.n (.n x500 x501) (.n x502 x503))) (.n (.n (.n x504 x505) (.n x506 x507)) (.n (.n x508 x509) (.n x510 x511))))))))) (.n (.n (.n (.n (.n (.n (.n (.n (.n x512 x513) (.n x514 x515)) (.n (.n x516 x517) (.n x518 x519))) (.n (.n (.n x520 x521) (.n x522 x523)) (.n (.n x524 x525) (.n x526 x527)))) (.n (.n (.n (.n x528 x529) (.n x530 x531)) (.n (.n x532 x533) (.n x534 x535))) (.n (.n (.n x536 x537) (.n x538 x539)) (.n (.n x540 x541) (.n x542 x543))))) (.n (.n (.n (.n (.n x544 x545) (.n x546 x547)) (.n (.n x548 x549) (.n x550 x551))) (.n (.n (.n x552 x553) (.n x554 x555)) (.n (.n x556 x557) (.n x558 x559)))) (.n (.n (.n (.n x560 x561) (.n x562 x563)) (.n (.n x564 x565) (.n x566 x567))) (.n (.n (.n x568 x569) (.n x570 x571)) (.n (.n x572 x573) (.n x574 x575)))))) (.n (.n (.n (.n (.n (.n x576 x577) (.n x578 x579)) (.n (.n x580 x581) (.n x582 x583))) (.n (.n (.n x584 z3) (.n z3 z3)) (.n (.n z3 z3) (.n z3 z3)))) (.n (.n (.n (.n z3 z3) (.n z3 z3)) (.n (.n z3 z3) (.n z3 z3))) (.n (.n (.n z3 z3) (.n z3 z3)) (.n (.n z3 z3) (.n z3 z3))))) (.n (.n (.n (.n (.n z3 z3) (.n z3 z3)) (.n (.n z3 z3) (.n z3 z3))) (.n (.n (.n z3 z3) (.n z3 z3)) (.n (.n z3 z3) (.n z3 z3)))) (.n (.n (.n (.n z3 z3) (.n z3 z3)) (.n (.n z3 z3) (.n z3 z3))) (.n (.n (.n z3 z3) (.n z3 z3)) (.n (.n z3 z3) (.n z3 z3))))))) (.n (.n (.n (.n (.n (.n (.n z3 z3) (.n z3 z3)) (.n (.n z3 z3) (.n z3 z3))) (.n (.n (.n z3 z3) (.n z3 z3)) (.n (.n z3 z3) (.n z3 z3)))) (.n (.n (.n (.n z3 z3) (.n z3 z3)) (.n (.n z3 z3) (.n z3 z3))) (.n (.n (.n z3 z3) (.n z3 z3)) (.n (.n z3 z3) (.n z3 z3))))) (.n (.n (.n (.n (.n z3 z3) (.n z3 z3)) (.n (.n z3 z3) (.n z3 z3))) (.n (.n (.n z3 z3) (.n z3 z3)) (.n (.n z3 z3) (.n z3 z3)))) (.n (.n (.n (.n z3 z3) (.n z3 z3)) (.n (.n z3 z3) (.n z3 z3))) (.n (.n (.n z3 z3) (.n z3 z3)) (.n (.n z3 z3) (.n z3 z3)))))) (.n (.n (.n (.n (.n (.n z3 z3) (.n z3 z3)) (.n (.n z3 z3) (.n z3 z3))) (.n (.n (.n z3 z3) (.n z3 z3)) (.n (.n z3 z3) (.n z3 z3)))) (.n (.n (.n (.n z3 z3) (.n z3 z3)) (.n (.n z3 z3) (.n z3 z3))) (.n (.n (.n z3 z3) (.n z3 z3)) (.n (.n z3 z3) (.n z3 z3))))) (.n (.n (.n (.n (.n z3 z3) (.n z3 z3)) (.n (.n z3 z3) (.n z3 z3))) (.n (.n (.n z3 z3) (.n z3 z3)) (.n (.n z3 z3) (.n z3 z3)))) (.n (.n (.n (.n z3 z3) (.n z3 z3)) (.n (.n z3 z3) (.n z3 z3))) (.n (.n (.n z3 z3) (.n z3 z3)) (.n (.n z3 z3) (.n z3 z3)))))))) (.n (.n (.n (.n (.n (.n (.n (.n z3 z3) (.n z3 z3)) (.n (.n z3 z3) (.n z3 z3))) (.n (.n (.n z3 z3) (.n z3 z3)) (.n (.n z3 z3) (.n z3 z3)))) (.n (.n (.n (.n z3 z3) (.n z3 z3)) (.n (.n z3 z3) (.n z3 z3))) (.n (.n (.n z3 z3) (.n z3 z3)) (.n (.n z3 z3) (.n z3 z3))))) (.n (.n (.n (.n (.n z3 z3) (.n z3 z3)) (.n (.n z3 z3) (.n z3 z3))) (.n (.n (.n z3 z3) (.n z3 z3)) (.n (.n z3 z3) (.n z3 z3)))) (.n (.n (.n (.n z3 z3) (.n z3 z3)) (.n (.n z3 z3) (.n z3 z3))) (.n (.n (.n z3 z3) (.n z3 z3)) (.n (.n z3 z3) (.n z3 z3)))))) (.n (.n (.n (.n (.n (.n z3 z3) (.n z3 z3)) (.n (.n z3 z3) (.n z3 z3))) (.n (.n (.n z3 z3) (.n z3 z3)) (.n (.n z3 z3) (.n z3 z3)))) (.n (.n (.n (.n z3 z3) (.n z3 z3)) (.n (.n z3 z3) (.n z3 z3))) (.n (.n (.n z3 z3) (.n z3 z3)) (.n (.n z3 z3) (.n z3 z3))))) (.n (.n (.n (.n (.n z3 z3) (.n z3 z3)) (.n (.n z3 z3) (.n z3 z3))) (.n (.n (.n z3 z3) (.n z3 z3)) (.n (.n z3 z3) (.n z3 z3)))) (.n (.n (.n (.n z3 z3) (.n z3 z3)) (.n (.n z3 z3) (.n z3 z3))) (.n (.n (.n z3 z3) (.n z3 z3)) (.n (.n z3 z3) (.n z3 z3))))))) (.n (.n (.n (.n (.n (.n (.n z3 z3) (.n z3 z3)) (.n (.n z3 z3) (.n z3 z3))) (.n (.n (.n z3 z3) (.n z3 z3)) (.n (.n z3 z3) (.n z3 z3)))) (.n (.n (.n (.n z3 z3) (.n z3 z3)) (.n (.n z3 z3) (.n z3 z3))) (.n (.n (.n z3 z3) (.n z3 z3)) (.n (.n z3 z3) (.n z3 z3))))) (.n (.n (.n (.n (.n z3 z3) (.n z3 z3)) (.n (.n z3 z3) (.n z3 z3))) (.n (.n (.n z3 z3) (.n z3 z3)) (.n (.n z3 z3) (.n z3 z3)))) (.n (.n (.n (.n z3 z3) (.n z3 z3)) (.n (.n z3 z3) (.n z3 z3))) (.n (.n (.n z3 z3) (.n z3 z3)) (.n (.n z3 z3) (.n z3 z3)))))) (.n (.n (.n (.n (.n (.n z3 z3) (.n z3 z3)) (.n (.n z3 z3) (.n z3 z3))) (.n (.n (.n z3 z3) (.n z3 z3)) (.n (.n z3 z3) (.n z3 z3)))) (.n (.n (.n (.n z3 z3) (.n z3 z3)) (.n (.n z3 z3) (.n z3 z3))) (.n (.n (.n z3 z3) (.n z3 z3)) (.n (.n z3 z3) (.n z3 z3))))) (.n (.n (.n (.n (.n z3 z3) (.n z3 z3)) (.n (.n z3 z3) (.n z3 z3))) (.n (.n (.n z3 z3) (.n z3 z3)) (.n (.n z3 z3) (.n z3 z3)))) (.n (.n (.n (.n z3 z3) (.n z3 z3)) (.n (.n z3 z3) (.n z3 z3))) (.n (.n (.n z3 z3) (.n z3 z3)) (.n (.n z3 z3) (.n z3 z3))))))))))
def opfirst0 : List Nat := [0x562216e3fe815f9, 0x2a579b5ae1c91ef4, 0xf7e6d073603a87d9, 0x948781299646e06e, 0xc12e062247b8dccf, 0xcfc31370b70931c, 0x922384ffae5947f, 0x89cd064f556f1be4, 0x1749f8e77444031e, 0x97f037902d437b5d, 0x4b062db90f48c7d4, 0xc6b0ca5131daa109, 0xcd32d66a681a5164, 0xc8887269cd8c6b1, 0x1eac44bf127f74af, 0x9a0fff8e2730545d, 0xea4affe96c193431, 0x25e05458b48253d, 0x80181ec2bebfe757, 0x4d7e0dcb676b0ed5, 0xd6a338247dbc9de9, 0x2878cb381507af53, 0x2ff34f2045b2f57b, 0x2bb54e180147c35b, 0xa529270949439a8e, 0x5bbb5fc251d4a808, 0x1891552f25cbfe43, 0x8230a8a5e5ab014a, 0x8d2c128a449dece1, 0x7cd38e4c9a13e72a, 0x480ac2969f638736, 0x34abf9d2e4894e86, 0xdddc91723164754f, 0x3edeb6e207a07a95, 0xa3ca8afb2a5c1e15, 0x6afd48ddf72347c9, 0x2dff45f7a8cc3e30, 0x86eafd28b4e456aa, 0xcd8d5c60610c8b08, 0xff92e233e579a48b, 0x787146ccc9915f2d, 0xb603ff47582c5141, 0x79d00dd68f39b724, 0x34614c5ba74dccfa, 0xa497824039e77fd6, 0x531a264cc49165f5, 0x1aa52b1f8f08f7ae, 0x48ba6cde424e0781, 0x6292727167ed22f2, 0xf39d410a0d37e5ee, 0xcd76ff81a9138760, 0xd1196e624ed3e0d0, 0xd38ab693ce75e352, 0x8878b430dae2e567, 0xa7bd5ef6fc19d511, 0xa66dbb035f51b112, 0xc6ef2cb45474d51b, 0xf556d89b0a0ac90, 0xc11395d50a4e632b, 0xe9273b1007971ff8, 0x6688f277e7e6afd3, 0x215f0a10385bfea3, 0x494a23d6b304341a, 0x8eb2237c80a20246, 0x3fd2b6913cc6d83b, 0x95820403804232d8, 0xb0939dc235ccc40, 0xb9f4cb937d457c6a, 0xda93ba71db2f5b27, 0xb6a111df23c2c9bf, 0x7056a47aca604419, 0xd56eec488ff7635, 0x41ff76fd7a89deb, 0xab9fda54485e23fa, 0xde67a0df3b646aee, 0x7235de50ed5cd961, 0x41eb7b1beff2281c, 0x107872662e1d638, 0xe1b7bdfe25239ff1, 0x2b5f7fd51b07df41, 0x6980f166ec508128, 0xb1e843b0eac7fcb6, 0x25472cce330fafdc, 0x68b43db04829f74f, 0x829fc7e67fa26caf, 0x38c29ab99620bd83, 0x3358c70a2f97096c, 0xff8ca3e026cb256e, 0x7b82bb79889e616a, 0x2119d02b9b83454d, 0x3655f06e35a28d8c, 0x88b73b1186cc8bc9, 0x5d0d36b69ac28be4, 0x51f6b92fa0bad0d5, 0xb6a3500d47016a3c, 0x57201898089fdc35, 0xfabadb5c6b71b4ff, 0xdfac3f07a99247c3, 0xef155bced5c44bed, 0xfb2b0ef77eb477d, 0xbd8666f0378858a2, 0xbc69e8cb947fd62, 0x60e373af2b2510b3, 0x9d4acb403bab343d, 0xf2aea5bdc699b038, 0xba17d335fbfa539f, 0x7256e05c5b02de8c, 0x851eea72b781da4, 0x1de1c1ac4851a71f, 0x506f91f43ededb12, 0x2416c663c04a5d84, 0x18a4ae504454df07, 0x8edbea8cc620186e, 0x551b2a6923cb39d3, 0xdb80bf081840aef, 0xe3c8883675bb0eda, 0x1754af017c77d6db, 0x27458e61ade63916, 0x8e2dd870e8f40c1e, 0xe4ec8f01c758f775, 0xc68bc582d89a74b9, 0x88cd2742bc1f04d3, 0x7ecd102471ea833d, 0x6fbf2e299f3d2a59, 0x487d78e97e3f96bc, 0xf86e7b647ad7dfcc, 0xad5d11e3788116ab, 0xdcf218dddefba6a2]
def opfirst1 : List Nat := [0xb126951e3bcf76ab, 0xbfec660676939d40, 0xc22fba960d459eaa, 0x81e81f79b1d16e8b, 0xc53f30a3a62834c2, 0x67af0a1b78488b97, 0x48424044995cf813, 0xfb956d4423219aa, 0x35d50f68012b20c9, 0xd7d877c52195d536, 0xc751b8a1abaf658d, 0x309ce05aa8df40da, 0xfe46f587928db51b, 0xe0523a945a3fb6c8, 0x9ba53ae890abff57, 0x6daa3fb47e80fc8a, 0xc27a4aca51ec6a3a, 0x39e1e77e718eb62a, 0xb0c561f319154082, 0xc9ecb0a37dfd24c1, 0x6f42bc3b8027c622, 0x886860abb0983c95, 0xab9b239a288bcfad, 0x9d1cb92be96582ad, 0xdf18cc05f9d8b1eb, 0x539b70eebe19e040, 0x27c8a6aa73097e20, 0x54c68f2f2c6de730, 0xdcf1b8c129232ac0, 0x22176650696f870b, 0x75b3ccf165f2c37e, 0xbb24a96a64aceb1d, 0xaa16b50411205799, 0x364101ef03f7fc63, 0xb90a224190f51505, 0x177a6a44efcd1156, 0xb52fb13bed7d6207, 0x43e6b9562e9a7724, 0xf6ef3136b1dcd06e, 0x785115bee0d29017, 0xfc18089980e630a6, 0x868c16febaed7cd7, 0x5b828725b87968af, 0x4090384468e5b664, 0xef38f82cce413fab, 0x74b88c754e04a2e1, 0x2b85d894f6b3f4ed, 0x5099304c7135fadf, 0x98c0b7c62693d208, 0xd9d0ea2fa6d835d3, 0xfe4bf2b3a092a480, 0x204b85cc7e59be8d, 0xabaca5d402c19ce2, 0x1c6187587a5b298d, 0x651795796b8147bd, 0x6bdcaa30e0b41913, 0xd874d39065ffe9b5, 0xafe5e74cb5013bbc, 0x1f8583a52a609478, 0x3c81377b153ab4f4, 0x5816b7b6e9b5cd76, 0xf9746a3d52241f9e, 0x2ae91d76f8fc35ab, 0x97ee46fa6fbb5b35, 0x6023015d2918f1c4, 0xd3491320c5b004db, 0xfdefbc8545726fb5, 0x79c3fdad58fdf8c, 0x907cdbe5ec851a8, 0xea30d40a6c4f1539, 0x787e1bca3f7a08d8, 0xa718733664f31529, 0xf4aa84b3662dff7e, 0x500e4f13729416d8, 0x64a7fa49e1af51d6, 0x458e70205ab2dfe, 0xf0f7d8903efee2ff, 0xa3b9b10a67877a8c, 0xae84d5ebde4b9d80, 0x8b98a322d59f09ac, 0xfcc70efda42e3d54, 0x11c6a1ddce9d0ebb, 0xc0bbf8da9ab2ec56, 0xa1a4694b953ac5c7, 0x88d8d0badd43c12a, 0x1599df5c7d359aa9, 0x1bb7f66af91cbe03, 0xb750fde8b4e23d0d, 0x4ea21f949c9ab7fc, 0x61dd5c14a62dcb6e, 0x696ecb6fb30340af, 0x2feaad50f415227e, 0x39182775f2f95b8d, 0xfd8c9cf5ac01248b, 0xdba753244389ec56, 0x5337967715f08e30, 0x47db1056c5ab44dc, 0xdb62b828230ec1e0, 0x60c89224400fdb39, 0x90fcae5874e250ad, 0x3941eb5ad6355306, 0x2ba1beaae58c66a0, 0xe81f7f53bea77d0d, 0x3b3c4778844e5091, 0x6c2dc086bd9bff95, 0x18fd3aee383b9eb1, 0xd9ef716303e9c659, 0x4ab9e681f0041a31, 0x4da52b6147aac2d0, 0x6a332639c15c81ec, 0x9d0720738196416b, 0x7c18c19b21ceb69, 0x19ea07fb0bd09d9c, 0x6e954d0ab8627879, 0x9c46e0e16f211e89, 0x4db46c78a0e3dc1, 0xb5c30ada1d88c5f3, 0xdb98536dea1375d6, 0x31d9d81bfc902198, 0xa27cef64ebd3d67a, 0xe0fb3de21664e35e, 0xa4d633760c14678c, 0x8bea444b69fb9b97, 0x110290468a36c85b, 0x7a35ce485d2bd866, 0xd3d43ae41c8d3161, 0x1394b94479f3b398, 0x532352794fe96725]
def opfirst2 : List Nat := [0x92f4ba9d565fe253, 0x40a769206e9b6179, 0x149c21a77c5e9deb, 0x93362df6a0fb37ae, 0xd8e8ebe193431fac, 0xcceca4f3cd8cb4fe, 0xfbb323b0f23826a6, 0xcef7542be49f920f, 0xf8deeef10b3d44ff, 0x8ad1d6b130f9f67, 0x213e7c46f3a0395b, 0x21a979f61050b8b3, 0xd4569b9edcf53fa, 0x1038e4c9491817fd, 0xa86d6a1c3b951f86, 0x65473e0d8ea47290, 0x5da0d24f4cdaddaa, 0x886d3f70c13192d0, 0x2739339cd346ed3c, 0x5d2a855b1b4b7e96, 0x6df69f05562c8749, 0x2b533a48fb094635, 0x4bee54d622ad927d, 0xb7021e03f11936fe, 0x292778fee5735ed5, 0x59970609e16a42f6, 0xdcfbb07e5f5d0d2b, 0xd7be963e55590d44, 0x895cee769d6c072c, 0xda94170e4a262f56, 0x83d4ea43767a1c5d, 0x561bd1a11123f11a, 0xb2eb2f908a660e73, 0x302ac82072e6c1a5, 0x9cee94152f0b464c, 0x8e0c98e8a27664e7, 0xd47c3e74afa39f89, 0xb3f37910e4bf1d67, 0xd1b58d1fb0b82ea4, 0x9bff97c3f192e07, 0x653831c57633b5e4, 0xd3448546be67ca7a, 0x2765dba3ad418280, 0x2d80b04543ae0821, 0xbcf718d95a013905, 0xbbe29714e5630bcd, 0xe4ae83ee4ea27978, 0x9da6643d6dae4285, 0x997b69b594888d32, 0xc69ee9ff3e6ce195, 0x7aca0790129a780b, 0xc440a1da03bbff8, 0x8b5606c336e8d14f, 0x55fb181564139842, 0x568f064b4605e231, 0x1f22322375c8825d, 0x903eb8ed109b142d, 0xece07d04d7d5213c, 0x327ec37a5447e058, 0xbcacf329db6ca88d, 0xe7ceef8c89d5dc27, 0x5a3893e927c840b8, 0xbb327cecf6118d75, 0x294aa7cbfe77d18a, 0x31e29a2cee9bf06c, 0x18d150676ac34bba, 0x44825030f57db4a2, 0x6bc0a911dc8ba8c6, 0x9cadc05b1d025d4e, 0xc3ef8581c61fc18e, 0x656d4c629caa9f7f, 0xd96aa5bf3aa129bd, 0x7ff2a079f702bb82, 0x78d81b51769a2d3f, 0xad076eb2c2ce4fd9, 0x6ff8a5d9b0bcee43, 0x563e066db46f63a6, 0x7254834dde7e0bc3, 0xbbbc9f2ae61345c3, 0xf0b1a99aa4357019, 0x5547160d14d7086b, 0x10a7f1f0c029ca40, 0x3a229ac7f8c575c3, 0x87b30e65eff4fc61, 0x6ca4b904327d977a, 0x1c4a1114cefb448b, 0x750204db19e742ca, 0x115f7bfbe8cd2e43, 0xc098624f1f63e8c3, 0x1e65f309c686ce14, 0xcd70960a7dd6a523, 0x33efcb4c32e5fdd4, 0xc5bd8d62354abb75, 0x9acab7b3971ab542, 0xc0284f6249f21dfc, 0xde0da7fce36fb44e, 0x26bd6f076a473fb, 0x4e6b7348e977cd13, 0xa2334f07ec922619, 0xbbb60249e9a10420, 0x5dcdd454e30f2b82, 0xcb07e40eaca1497a, 0x88fdc2ff69498166, 0x93313eb5f0ec026d, 0x207bda2a1f91f337, 0x3b6dbfcc74681860, 0x7610c721c3e4ac7c, 0x7fc575d12c86cea7, 0x44c12e68c90763f2, 0x7733a002bbaa6312, 0x5abf97a9441ca80e, 0x1f5388aaa15d044, 0xb0a0fc8ae9d808a4, 0x49cfc08bce66b70, 0xb868bceab540ec4a, 0xedceb30ecb8ceead, 0x487a678884d9072a, 0x1b6940a4820da055, 0x13aee031401ba1bf, 0x3ee59c7c0c8fb976, 0x450eb8cc63665b2e, 0x100609dcbb55ef6a, 0x5082c06c37d076a, 0x98bbe337ee87b3a8, 0xdaa6a711bcc45c81, 0x33c16d4224b74c97, 0x228edc5e72e6694e, 0xbdd4757a06ebecde]
def opfirst3 : List Nat := [0xbb8c80edfe380957, 0x969cdf1c8b68a88d, 0xd4e7e91e6b7a7e8e, 0xba373a5ab07a0308, 0x79bd05ffffaba4f, 0x123cc0dc1eba1dad, 0x8fd54bc5b6957be3, 0x184fd21e67edc1cd, 0xc98348a39285c6e1, 0x14be4313f8e76f6e, 0xd32cf95fc492225c, 0x711417d30520c3ef, 0xdb145fda9474e67a, 0x12f887b26ad28e62, 0x5b9c7fb62de14a5d, 0xa94b51756373182f, 0xe878ab24b991346f, 0xa0f2b2edeeaf2d57, 0x5a39e3734bce99c8, 0x913f8bd65c8ee6db, 0x8a209966cdf596b4, 0x727be18433bcc237, 0x9d7dfc94b6ea069f, 0xd4738fca74ff9b66, 0xd64dd974170638b7, 0x70bdaa51ee030c81, 0x1297e0b4bccd81f7, 0xc1b590b2a96753fe, 0x1d29ba5c2c4c378c, 0xd7b82ae4fb642517, 0x282c58f80d02b030, 0xc291b975fcbeaeab, 0x94351aa2517c17bf, 0xa7fffdf7a24b2f6f, 0xe3f9cfa91e8dc96, 0xf86fa54f396b1eeb, 0x6ad5c6a0f8f5d2a9, 0x2428395f18b2e333, 0xc3994c5df34febf1, 0x60bd6b6f49e135ab, 0x35b137bf2fda20e7, 0x99dfbb1d42770869, 0x75c86ab26245a033, 0xa514b9e4afa2b8df, 0xf79a67a7781640ba, 0x4d53421ac51cbbc4, 0x1b10d61633fcba76, 0x7c516ce691858f2b, 0x48c65f80d3743d1c, 0x19e0f8d255510ea1, 0xf02ec9c44df981c3, 0x3d02b034a43e0ce4, 0x16cefb54815ebfd6, 0xa0ae573df85dc2e9, 0x5eda6d4742763a30, 0x401d3cc6a16954b8, 0xf0f13fac3a7b2f4a, 0xf073841197b8b9fb, 0x77727db66c155c28, 0x92ebf1d84e074b44, 0x244ef92933532278, 0x4c0951886ef4bc52, 0xb2528120bb4b2b1d, 0xf533fb4e5c262202, 0x4a9606af225864cc, 0xc64f58332b1e95a1, 0x81dc20824b504d17, 0x1fa2b2e90ae748c3, 0x78a6ab64bcc8bf40, 0x2431a542e4a7ef91, 0x5828f36e24dd1708, 0x54706f295e60839d, 0x6a0bca7350e4b355, 0xd056d84aa82d1e12, 0x40caf10d06105759, 0x1a2f9c9f1e6cb264, 0x33936d6a0fddff3f, 0x2b934e0822fbe462, 0x23e555f197cc431b, 0x1d8e236aa3529ad6, 0xfc1ea09940d34ca7, 0x813097ba715117c5, 0xd9dccf762279f321, 0xda0019d13719297, 0xc7dc2a09c857867e, 0xb4bd9fffc42540a0, 0xdcadf2200279b2a2, 0xc15eba62022ea72f, 0x373ba01d608e5de1, 0xf21338deb3ee54ad, 0x7b55912b93671880, 0x5a2a329d36453a93, 0xdf565a5a69bc219, 0xab7bb467d59c2529, 0xc912c7dcc5239f06, 0x9b03c9ec863a92c4, 0xe6a4fe8f04470c2c, 0xbd431dc1662d411b, 0xefc486dd493b88ae, 0x75ca4c6efed08236, 0x4db744f574d7cd71, 0x53aa326847028429, 0xc18f52c84553307a, 0x81e7dbab3a4032f6, 0xf3e1ee17e2cbe66a, 0x80bfe6ec048720d5, 0x22cbc99a0860b4ea, 0xc6f2e4e03ab77c3f, 0x8d0681a53eda26cd, 0xe5d34dc2d6fa7847, 0x753b44c648ea9a65, 0x6ee89dc90e9eb7c5, 0xbbf944a56128ad31, 0xc6ee245b3a6226ad, 0x7eaa5464e9686b7b, 0xc5b25db069a138a7, 0x8a1ae089ab331760, 0x5b9315cc542861c6, 0xe1d697953cc6c77b, 0xa60117d828c5a92e, 0x528f8ca3616f640c, 0xd776b0c8df432120, 0x54134404b4588bfa, 0xc802284a2c5db855, 0x5e1ad9dc659fd0a, 0x5e5778041c8dfa8a, 0xb5252f0d60688452, 0xf240523362ae6ad2]
def opfirst4 : List Nat := [0xf17a6c7c14cbd5a8, 0xed49a90810defac7, 0x238a0bf378878f4d, 0x8e6b87e316fdccdf, 0x4697ac71bc0b260e, 0xa29de531095ffe34, 0xb76e14d7c8a50a88, 0x833d36678975a471, 0x858894b8786a0bdd, 0xb96eb092a5a9ddfb, 0xe252808c5d74752, 0x16839ae1fb67b6da, 0x27f1773cca23976a, 0xa57ae6fbb738cbc, 0x95dfad5b5dc5cabb, 0xf297b4b97a303994, 0xd0bc5fb4468be5f9, 0xf70b1b432bc42989, 0xf55dc4a1be6a59b6, 0x1dfa10daba9998ad, 0xc6657368ac39f125, 0x33fa937f968344fd, 0x5422c15f48113101, 0xf335a64a5965b2ea, 0x1ce7607211bb18e8, 0xfedd99a9055cef63, 0x7d59ee7ea87faf9b, 0xe9e663a62e6b9baa, 0xef3f1b8d55067c1, 0x4c9d24398322b07, 0xb4b7bc2b45e42c5, 0x3b07329368649b8d, 0x4a80d9bd75f8d8c2, 0xd256e9116c8b8229, 0xa3576a2670e5f707, 0x545beb76829b485c, 0x273784246d42d2e3, 0x72748d9e68f538ed, 0xfb1cb74bfa45d23f, 0x7d6a18a6f530a4c6, 0xed7bf59c5308fa70, 0x4bb2c555f3e3c811, 0xabb8d542a5a92e3b, 0x772968c9e8555472, 0x1fd35357f447a65f, 0x38e3844e5da9121a, 0x595c669ba8e6b406, 0x602e22d5eaa337bf, 0xabdf0d60c0d1fcca, 0xa055590dd1db3fd3, 0x3d835a6e92d30646, 0xbf2d857ae796f5d0, 0xd4d6f987c139b610, 0x7008be0b9971a449, 0x314f1f0b45853e26, 0x84dc3a8a29724035, 0x1fff262bb76b0a8d, 0x48fc9761e270b9c2, 0xfe6ab03c550c70b, 0x2a8ba713878e9f6b, 0x452974bc9f6205ac, 0x1dc7569c5f25658f, 0xac6cdff847395e9c, 0xa7dc8c516e6eee0, 0x1446efd7c1e88d03, 0xab5012868476c3a, 0xacc76035bc7e77c8, 0x5a6f585b2af167ea, 0x55aef3d66fdedac, 0x99b926f321c0d0ff, 0xf288a29a54af1a41, 0x83e494afd81b7fe6, 0x6b1a3c058f6ad433]
def first : List Nat := opfirst0 ++ opfirst1 ++ opfirst2 ++ opfirst3 ++ opfirst4
def opsecond0 : List Nat := [0x8a39e8d2685ad6a4, 0x63d8515dbc2a71e9, 0x8f1f5a31ea8ef340, 0xca8b56c34569665c, 0x9a275f45ae46ffed, 0x3909c666deec5910, 0x73dba48843f89271, 0x5206a4c3fe6d2fde, 0xad246021434eb95e, 0xa41025842eb65b53, 0xe97fbbf50515a354, 0x2c18ac2355c6bdfa, 0xe706531aff1bc4a2, 0x55f6a5d24dd403d, 0xf81c2c5708ea680c, 0xd722fceed26345fa, 0x7954091fc56d0dff, 0x8b469c86c13e7d7a, 0x8d269a858980c9ba, 0xac14ed15b04fcc45, 0x3771b97c87230b1c, 0xee6a4ad162a6964, 0x6b0a835eb864b59e, 0x5a2fcc9e1a26ca59, 0x1b92b35230f269de, 0xe4488f57347606fa, 0xe1f309c83c1155f6, 0x9a5b3dbe124b7adc, 0x9868fbea152e7bcc, 0xc1352d69c9d4ce36, 0x643c1f19fbcf9353, 0xc283fa8bfba9b4b9, 0x59d4a8ab95aa1c10, 0xc8b4126911e78610, 0xdcc4fe5c4952d3ed, 0x82f9625ce4619383, 0x1cd7b5f1a14d8557, 0xe7c92fc679462a09, 0xefc8d0324f3ef1e1, 0x9502e1262d3c300f, 0xc601f7ad15927810, 0xb1e141c1bb2c9953, 0x1e97569e8bbe334b, 0xc4a8335e23432c81, 0xca2996d656c937f0, 0x1293211889be7f6c, 0x472c334ad5f89d9b, 0x966bee6931da9855, 0x1a1237e00516b38a, 0xea76a28088180a2b, 0x237ec05f6fef2e6a, 0x8eeb6ed038811c44, 0x6d894be5e377c6f4, 0x3477c160d0aa924b, 0x65facf0d98bf3074, 0x496bd553d301408a, 0x6590fe44e3479561, 0xfbd228995db332c1, 0x9b48cbe9f3a824f9, 0xd994f3035b378bea, 0xb1a35d116cc0947c, 0x7d549c78ceded020, 0xbd87c6034974f966, 0x764e74df4d61e231, 0x8136c1e3c92656a6, 0xf9b1136cb9afb223, 0x74fa07c2df71e9e1, 0x3a8cb8231abcd364, 0x804efdbc028cc8ab, 0x9bf9a72b353a3fc7, 0x9cd0d370b69ae485, 0x9cf9abd09350e027, 0x5048c9313f63902d, 0xca66e8528cb977f4, 0x1f068211f6465331, 0xa7f3e66da860ac87, 0xaf9d40c036b3fbf9, 0xb6603561326b4bff, 0xcb26364854e8f245, 0x203c948e1856ef6b, 0x8e030e9f74fc46f8, 0x1170fa34048212f8, 0xd2d4a38ad99f68e7, 0xc24ab4574eb78167, 0xef8e9f903387f3f4, 0x56f9e648d474d25c, 0x8643ac9151d0ec1f, 0xcc2484f40c7f1972, 0xe7ce84bf9f7ab915, 0x9fcaf180848bf6dc, 0x4275e58dc89f9a79, 0x36066486c95727f1, 0x790a96a7829bda5e, 0x9b4aa6e95ce5ac9a, 0x10ca0d1ffa13055a, 0x8490e06e6c2bf8c8, 0xda6e92531982b11f, 0x1a3d80c65a146890, 0x64198f69e85cacf5, 0xa15a4071e4f2c0ac, 0xfe51a52ea41d608c, 0x98f96c4e3667c52c, 0xeb232a903ad9b0ac, 0xefaba41e76aa3a1b, 0x28e393508707fec9, 0xdd8cf8ffce666a33, 0x79f6872932469fc8, 0x534918f35a87c3d7, 0x2b93770964cd9fdf, 0x2f094b71686224ca, 0x9512a019c010ff23, 0xeb6bafbe959a5653, 0xa6d6948c9e1a2b14, 0x81ba1f172d2b6fde, 0xf71836566b74a759, 0xe88cc48f5546c173, 0xac7d3d2fa2c1ed5a, 0x44a2d3a1d94b2fcb, 0x9fb749cf8776e258, 0x2bdc84bd46170dbe, 0x93f38efc2cdda7c9, 0x94184af273675568, 0x25462679d968310f, 0x51d5b316e99345d3, 0x20856d01c2505c43, 0xa04b340d9215e142, 0x18603f92c4c3b899, 0xfb2d75ded1b4b646]
def opsecond1 : List Nat := [0xb58f086ccbfcd20f, 0x3ce310738dea1f43, 0x1af9aec8a2810355, 0xf3602006f4a72fbe, 0xc6331027ecca44ff, 0x38ff220b70274f78, 0x2c470944f4a4119b, 0x2eb23dfc69cc2629, 0x5aca44aa718356a1, 0x6ff64dc8ab4969a2, 0xfc55e0ee7e7407d6, 0xcf7cf3b9e0389f7a, 0x93a2cbc65b47ea53, 0xb296d85e117663bc, 0xcf5a6e25d47830d6, 0x40177bad3c645630, 0x45cc7a646fcb5f1b, 0x148b93c375e4752, 0xc0fb5372fe10bcfd, 0x201e5e2475f8da90, 0xc89aa6f96cd93aac, 0x48b506d6097825ce, 0x2322f0521c2f24c6, 0x9bef812629f298b0, 0x776c4c25615e2f93, 0x7bc73d393fd8aa3a, 0x613936250127ed22, 0x2e7717b16810e302, 0xb1cba1968bcaeb4e, 0xabb3bb02175859cf, 0x2a48759f49979a37, 0x17bef9c356a8a75d, 0x9a6fb146a8713d53, 0x94b048cf42b5b97, 0x7f6091c8844898a7, 0x21dc7ca3856c8077, 0x6f60e78c6ca94bf7, 0x68b737c566f5ddbd, 0x1a38a86a4f0f7bd1, 0x7efcc9d8a3a49da5, 0x2c43b15619df1373, 0x2c89d6ee2352d7d1, 0xff0a75a1a29a812c, 0xfdd59f9d5e83ed17, 0x4eee24ead4a3560c, 0x1a374e1cf9185885, 0x9bec36ce85d68690, 0xc7226f7458c3ab38, 0xeddb4f0b78a11814, 0x2ac7147fbae8f42e, 0x989daa661b3c09b9, 0xcb3c0ee680ecc4d7, 0x79fe90a42bb79943, 0x298bfb527360479f, 0xf9b2ec1d496f0321, 0x1c4b5c06befa8c4c, 0x1bd9a8583f7633f3, 0x5545b480f09e1537, 0x5c18b1eefc5ac56b, 0xc224170396b33c2e, 0x4a871bcf0111aafe, 0x3f614657f11ae17c, 0x35690e8ab5a6ec95, 0x2b6be12224da58ab, 0xdc5d740f037c9d20, 0x5b0c05f2b0e083e8, 0x1491efa2680d4fd, 0xb3c0b0f514b6c25b, 0x6984e9c758224649, 0xb15261dcc7161e9e, 0x356ed409e2ecc80c, 0xbb9902adc2685117, 0x4e4f03e0a6ca952d, 0x40c4fd07f9d663db, 0xa5bf011c4babcb17, 0x7cadb6f1b25b998b, 0x8f10e8550c08c176, 0xf1b634e1b464ef43, 0x997791311acb174, 0xb737e64561c4b3bc, 0x5a433cdcabf65b2, 0xd06aaac633be88a5, 0xb2da6d0ae95f918c, 0x9a80dd48b502db0, 0x6b5e3870cfd32149, 0xa78bc18c9d84602, 0xd05aca0b67821361, 0x876fe2a4c7421b56, 0x39e6461d7baa5361, 0x823c381ca4ca9799, 0x9442135790ee8a6, 0xa67986a345ac35de, 0x1caad3e054d613a3, 0x4812441947f9292f, 0x30f0c3eb5821d9c7, 0x46e38536fd9645bc, 0xccb44601d7779373, 0xaaa2a94b660139de, 0xee74d7d8826b5c13, 0x71efc9b07393ae2d, 0x4fc71bbf39fa18fb, 0x9a5b0dc07a6d1fe7, 0x17902c861dc283a3, 0x946893bbc0ba9d7e, 0xc261138403ceeb9e, 0xb6b5eb332119a0c3, 0xe172951333c4847a, 0x97a8cd760634306f, 0x409310d0b608327b, 0x223a90f46555143f, 0x85a33c0eeb5eaab6, 0xfccbb733f312f5c5, 0x72b9165203657bcc, 0x6a18c8529b04670, 0x2ac8a19e94b8a0a2, 0x1ed9714394bed5ad, 0x50a109e7e138516d, 0x89672ecec67315c2, 0x5bdfac09a16a082a, 0xc35dc0b242f5d595, 0x7ebca17915382432, 0xdb39d4e8ebcd6d14, 0xdb96f5a344928561, 0xfc2ae7d429dfaaf8, 0x3c134d5f2a78eb3b, 0x586ff7e368595b92, 0x675009910378665e, 0xf1846199b87834ca]
def opsecond2 : List Nat := [0xf990029f1a83ca5b, 0xb9c421e7380106b6, 0x85cc4ff433b7a050, 0x7df7b4f288322a5d, 0xf8584caeaae79d07, 0x17190858cba312f2, 0x4aee43a69bc1313b, 0x6e037de2f0064a1c, 0x15de986d31ee506, 0xe67ec0d69ac78487, 0xbaf5db06038f02fb, 0x9dc1e0c589658c36, 0x5add8029ac474a8e, 0x3d4de592f526a76e, 0x59c285c610e8a04, 0xcfbd5dfdfa127cc2, 0x7c8a92b4cdd6b5a, 0x1c31a394658735c5, 0xf24ce7bfcf9acab1, 0x7bb13ce6e34672f9, 0xd6b4b3e88b23baa5, 0x7b1d09eaf06e1e25, 0xf2f595d1e54e3d4b, 0x4f2eaebab717a21e, 0xc0214914a7e4178, 0x56d08596bd1b27ce, 0xdfc727f7242a4379, 0x7be98677334e0e3, 0xa1876d27d43cd0ff, 0xda33184e5f3b3824, 0x7ddad230efee139d, 0x63bfd90a427a4b29, 0x9d6bdd52a62145bf, 0x851691299e04236b, 0xb45c302ef706fdec, 0xa0f0a18f909dd81d, 0x97be0b5f82999aeb, 0x38d0cdeec39df6a2, 0x60a2ba6449405a52, 0xc79d0479faea4cb7, 0xefab0ed46631e093, 0x6eb0e3b395f435a5, 0xae34d516964662ec, 0x49b4691fb90ba8f4, 0xea46a20238170747, 0x9718f3c048ff6091, 0x55331785d867e64d, 0xa8d6306e370915f, 0xadff500b5a82933a, 0x6f0e314494628433, 0x2eab0a6a9f7882af, 0xf5e99cd7945cc6d0, 0xc703d970a8a3eae4, 0x840903474113e1b8, 0x887b46c8c0d7f152, 0x51c40efe166e1e35, 0xdde87321db6215e6, 0x73f04425436fff3c, 0xaa043fe3ea3552e1, 0xc76825f1447ce174, 0xcab7791de76eef1a, 0x6174091286a206dd, 0x673be0e5ac58f842, 0x5467a1f069ebd4fd, 0xe73d5724db5cc44, 0x4fc52668f1750851, 0xdc875230a09edacf, 0x6f280274837d3646, 0x25b2f7e16af91ce, 0x3cd2ef59b004c295, 0xbfe853f3b66b2196, 0xe4d4c72638b118eb, 0xb4dc4d66b757795e, 0x1239efb9b78c7e67, 0x1e4bf030f20c3764, 0xc52e166ad7f2078f, 0xcad252d8608e37a3, 0x5aa6db41ed46e484, 0xec400435c8ed2986, 0xe02bc26a24681207, 0x94e42cc2a6b9f4bf, 0xd229a1f4a4d17b9f, 0xccdbed4cd2ae2fde, 0xb550ec038bc0a12b, 0x86027ac034bcb7de, 0xe1f7b0cadbfa1e36, 0xe289f2e8e3a68e3b, 0x6f7a924ba812d614, 0x1336e54035707c54, 0x5d650a6c0e273988, 0x55569add0b9b0532, 0xde842b61ee765c2f, 0x6d4bc436b3db246e, 0xfafb6abef7746fb0, 0x860690d73654c992, 0xf9080e8c57d62eea, 0xe216bf189c8201bd, 0xbf06313fa957a89d, 0xd0b0af805ec9bbd, 0x9315fd9f5a2655fb, 0x2a61c594a6224aba, 0xbda0e6e19555f956, 0xcaed3b05e68af7a2, 0xa10cd6ae81b3b729, 0x3fd5cafd3ac9d97b, 0x19cd85531175b3b5, 0x330356c8ba0b5b1e, 0xd85f68f9ab976db, 0xfcd07a94cd3b77d9, 0x460f71b4e22c73a7, 0x8bd7fc58a824e879, 0xd23b41912af75bad, 0x9cc4cb4901720d2e, 0x7b851bbbe371b0a3, 0xeda5a6333dbd89e5, 0x63ddbf6b3d79b76, 0x6341e22d83b99e5d, 0xc1b2ac6beddd7c5e, 0xb72b931a74a15a3a, 0xff44b754aec778bd, 0x230db8150e799df3, 0xe0eddeabf52e12cf, 0xe946a4c739a9e54e, 0x47b3cd776d19ab25, 0x440c13abdc32e8e1, 0x5f52e18dfb8b3783, 0x451d9decd48f2d0a, 0xb57e91f26614b43e]
def opsecond3 : List Nat := [0x7b0e72c2da979168, 0x228e5356722d9eb, 0x91aafc2c34f7532e, 0xe4e391564ed1459e, 0x50eee99b8826de9, 0xb15874ac405a7cea, 0x4624ad177de04037, 0xf9cf9b844af4488c, 0x2998a47fb497995e, 0x6b0bbacb91fe10bd, 0x735a25f3c62482df, 0x73fc48e7268a937d, 0x14a5ff2f5217493a, 0xc3ac634c28ba78e3, 0x5229c050649c8578, 0x20cb90e3928d6214, 0x7ec9921fc37660a, 0xa74ffdfe3e22257a, 0x509a6a9f01536086, 0x856f2f881903485e, 0xb371bde5619fc3e6, 0x5b954872b2e5070a, 0x1989ea8bb42cc3ee, 0xa6c38a3fb4d20de6, 0xfe916c4e2cce32d7, 0x1547dad2e6c00d9c, 0x6d2c59fffb7e47ed, 0xed2b6cca8bf346a3, 0xf222793931eedb19, 0x5ccdba9b229da282, 0x7ab0b5471f190e87, 0x7fc57c86f41109b6, 0xbd4539b34838dd91, 0xe05ed3b291af7582, 0x438b7d67208a2fad, 0xba33a559fffdfb20, 0x4a0a784cea7f5936, 0x7673640a2f3bea28, 0x7d48de17cdc22b34, 0x37bf6d9267b90173, 0xe030a4e1478c7f7b, 0xb2e59c3f76358375, 0x8740f120cdae7004, 0x104f658f82958a69, 0x6799953a71237b81, 0x6e2cf78209e14d11, 0xe2343e64823cf7fe, 0x3e858074459ff659, 0xb56d61c601949659, 0x1506b555ab5defdc, 0xaf2defad62697ccc, 0xdb142c62f1b08ce4, 0xad4b3e56faf03830, 0x5bd9be38bdb9107, 0x5c1f7de92a317426, 0x4ce5e9feac908598, 0xeb26b3bd491b9eb1, 0x8f508676d5053b81, 0x7a7ff258e8f618c7, 0x6f58c2101db8591a, 0xf8b47d9bf4944402, 0xba9559a52205c7aa, 0x15f675e862ef53a4, 0x95db110db9ea9b56, 0x52016caf37840402, 0x70d38962cccd7bad, 0x2e4af608b66011c4, 0xaf358081a8e185f1, 0xa12743bacee72423, 0x6626754a30c872c9, 0xebe404751ca07f32, 0x4638eb02b5c1795a, 0xac4c5d5504185a68, 0xf2caba77cfa8666e, 0xa74b93c288946b30, 0x85a2c59370fffa33, 0x27a03e4b243f4345, 0x2816d87803a85a9a, 0x767ad4daab9edb24, 0xe8b11f9f9985a157, 0xa3f1f7d11344110f, 0xb9c3cc0773e23463, 0xd6b9d56e10a351ae, 0xd801e960e4a798ae, 0x9cfef952e3e038e, 0xcf0bbbc8deecb81f, 0xe0ada28892909acc, 0xf6760c70b52e96da, 0xc795453c655f73c2, 0xf69a323e1a45af4a, 0x25b4a13543de5457, 0xef560d3c21604a72, 0x878d7f5ea45fdf3a, 0xb1ddfad75ef6b2fb, 0x7fe83638120815e4, 0x5ea86b758a56db43, 0xeac64365790eae10, 0xe0754707a3061c0e, 0xb61ca778044e05e7, 0x4a0f5a2f89ab043e, 0x71f291ae470b7f06, 0x609f1353bd4c06cf, 0x41ea675fefa8dc91, 0x475dbea2df3fb11d, 0xa1e58d1c6da9a0b6, 0xb6b27227df41e94c, 0xd943a265115fd57d, 0xa2ea8d0d7bf5a75d, 0x8898a650a7e87204, 0xb9d6a57651348159, 0x51ce0642271dd66f, 0xa9dee6ea1c1b0e6d, 0xcce816e4ebde0942, 0x9992b99322a66fa2, 0xda21b055a8a4d43a, 0x2b8c62de33c31388, 0x5823ee3464b35aad, 0x889a4c2fd43ed179, 0x31d5c2f832cca933, 0xfff4668e7bdf43a3, 0x876066a0d0b80b14, 0xb7b33bcebf1243ec, 0x60ed1a5b59917bc3, 0xe352c05a3c90bdcf, 0x99b5f06e0c11d523, 0xbddcc1dafc40571f, 0x994ad5958ec7a1c6, 0x6d79d439f20f71ec]
def opsecond4 : List Nat := [0x419085bfe405e3ef, 0xa2c9efc0a3e19332, 0xb927a18aecf36728, 0xd4b05190a7b19518, 0x64794f7077bf0882, 0x7e7d2767a5524cf6, 0x9875695b03cfa025, 0x9c44d03719a7b9bf, 0xe4f23c9398d5354e, 0x309887d43be3ec55, 0x74d440a6bfe542d, 0xfe13dd9d1c05d6b7, 0x728dc487fe998338, 0xbe6baacdcf0672f5, 0x77705729a918e514, 0x6f11ac6850a9cc66, 0xef300cf86bbfbe23, 0x5c17383c76b0f9bd, 0xbe99f6df80cddc39, 0xe2c0f7197a06239c, 0x3a84c8304077a5dc, 0x9561eb0243b46e24, 0xf43af1840ba23994, 0x66d6559259b67ceb, 0xde899e25e48e2cf7, 0xfa1214e373f0d1ab, 0xc6224d1daad10eaf, 0x3150bcff0b6616f7, 0xd54b6a6211446942, 0xb6d936a7e8eb8fed, 0x31925689e0375c38, 0x19ecf159c90f3e72, 0x3cfe714beaa0c95b, 0x95bc35b612a8e517, 0x2e6bcc2909bdb7b5, 0x12eb4b4ceeda5f51, 0xa97998e3b3a03b5c, 0x7a9bc72ace690110, 0xb26cb6db44a8e32f, 0xeed4d6b6c623b308, 0x18455474b73b8491, 0x81e994d00fdc6fb2, 0xf021c67532f6afa3, 0x6b973267ca4cc7c8, 0xf825fba85a0ef090, 0xf694347bbb3958b0, 0x150d626b13ce34ea, 0x4a7468aabfd26f18, 0x4ac939b64fb70e11, 0x8330680b76e63554, 0x1d62cfd4ef4e9398, 0x4c7ae6ccd4f99ded, 0x87585e2f5578e07b, 0xf2b305dd1ba4280d, 0xb5dd41583e069691, 0xeab5ef813709714e, 0xbc6c0df208fcb8cb, 0x86213744122f60b6, 0x6736bbe607cdb350, 0xdc485e7a0d6770be, 0xc234ebee25283b47, 0x15702cc2595ebdb1, 0x9d0b9e321ebc3bf9, 0xccacbc4e6ca6af14, 0x56921149ce7fe694, 0xc856391e21367b1a, 0x835ac5e0c4cadb7a, 0xc9e9dc2a446f1df1, 0xf6a8eabd74c1e588, 0xb8ecfb3cb9b6eecc, 0x3bdcf127bdd55eef, 0x6dcc9d8763c03da6, 0x879d6614e01d0ab, 0x14100b0c12]
def second : List Nat := opsecond0 ++ opsecond1 ++ opsecond2 ++ opsecond3 ++ opsecond4
end Elkies30.Cert.Stored
