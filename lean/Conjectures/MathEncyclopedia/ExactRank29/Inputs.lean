import Conjectures.MathEncyclopedia.ExactRank29.R00
import Conjectures.MathEncyclopedia.ExactRank29.R01
import Conjectures.MathEncyclopedia.ExactRank29.R02
import Conjectures.MathEncyclopedia.ExactRank29.R03
import Conjectures.MathEncyclopedia.ExactRank29.R04
import Conjectures.MathEncyclopedia.ExactRank29.R05
import Conjectures.MathEncyclopedia.ExactRank29.R06
import Conjectures.MathEncyclopedia.ExactRank29.R07
import Conjectures.MathEncyclopedia.ExactRank29.R08
import Conjectures.MathEncyclopedia.ExactRank29.R09
import Conjectures.MathEncyclopedia.ExactRank29.R10
import Conjectures.MathEncyclopedia.ExactRank29.R11
import Conjectures.MathEncyclopedia.ExactRank29.R12
import Conjectures.MathEncyclopedia.ExactRank29.R13
import Conjectures.MathEncyclopedia.ExactRank29.R14
import Conjectures.MathEncyclopedia.ExactRank29.R15
import Conjectures.MathEncyclopedia.ExactRank29.R16
import Conjectures.MathEncyclopedia.ExactRank29.R17
import Conjectures.MathEncyclopedia.ExactRank29.R18
import Conjectures.MathEncyclopedia.ExactRank29.R19
import Conjectures.MathEncyclopedia.ExactRank29.R20
import Conjectures.MathEncyclopedia.ExactRank29.R21
import Conjectures.MathEncyclopedia.ExactRank29.R22
import Conjectures.MathEncyclopedia.ExactRank29.R23
import Conjectures.MathEncyclopedia.ExactRank29.R24
import Conjectures.MathEncyclopedia.ExactRank29.R25
import Conjectures.MathEncyclopedia.ExactRank29.R26
import Conjectures.MathEncyclopedia.ExactRank29.R27
import Conjectures.MathEncyclopedia.ExactRank29.R28
import Conjectures.MathEncyclopedia.ExactRank29.R29
import Conjectures.MathEncyclopedia.ExactRank29.R30
import Conjectures.MathEncyclopedia.ExactRank29.R31
import Conjectures.MathEncyclopedia.ExactRank29.R32
import Conjectures.MathEncyclopedia.ExactRank29.R33
import Conjectures.MathEncyclopedia.ExactRank29.R34
import Conjectures.MathEncyclopedia.ExactRank29.R35
import Conjectures.MathEncyclopedia.ExactRank29.R36
import Conjectures.MathEncyclopedia.ExactRank29.R37
import Conjectures.MathEncyclopedia.ExactRank29.R38
import Conjectures.MathEncyclopedia.ExactRank29.R39
import Conjectures.MathEncyclopedia.ExactRank29.R40
import Conjectures.MathEncyclopedia.ExactRank29.R41
import Conjectures.MathEncyclopedia.ExactRank29.R42
import Conjectures.MathEncyclopedia.ExactRank29.R43
import Conjectures.MathEncyclopedia.ExactRank29.R44
import Conjectures.MathEncyclopedia.ExactRank29.R45
import Conjectures.MathEncyclopedia.ExactRank29.X0
import Conjectures.MathEncyclopedia.ExactRank29.X1
import Conjectures.MathEncyclopedia.ExactRank29.X2
import Conjectures.MathEncyclopedia.ExactRank29.X3
import Conjectures.MathEncyclopedia.ExactRank29.X4
import Conjectures.MathEncyclopedia.ExactRank29.X5
import Conjectures.MathEncyclopedia.ExactRank29.X6
import Conjectures.MathEncyclopedia.ExactRank29.X7
import Conjectures.MathEncyclopedia.ExactRank29.X8
import Conjectures.MathEncyclopedia.ExactRank29.X9
import Conjectures.MathEncyclopedia.ExactRank29.X10
import Conjectures.MathEncyclopedia.ExactRank29.X11
import Conjectures.MathEncyclopedia.ExactRank29.X12
import Conjectures.MathEncyclopedia.ExactRank29.X13
import Conjectures.MathEncyclopedia.ExactRank29.X14
import Conjectures.MathEncyclopedia.ExactRank29.X15
import Conjectures.MathEncyclopedia.ExactRank29.X16
import Conjectures.MathEncyclopedia.ExactRank29.X17
import Conjectures.MathEncyclopedia.ExactRank29.X18
import Conjectures.MathEncyclopedia.ExactRank29.X19
import Conjectures.MathEncyclopedia.ExactRank29.X20
import Conjectures.MathEncyclopedia.ExactRank29.X21
import Conjectures.MathEncyclopedia.ExactRank29.X22
import Conjectures.MathEncyclopedia.ExactRank29.X23
import Conjectures.MathEncyclopedia.ExactRank29.X24
import Conjectures.MathEncyclopedia.ExactRank29.X25
import Conjectures.MathEncyclopedia.ExactRank29.X26
import Conjectures.MathEncyclopedia.ExactRank29.X27
import Conjectures.MathEncyclopedia.ExactRank29.X28
import Conjectures.MathEncyclopedia.ExactRank29.X29
import Conjectures.MathEncyclopedia.ExactRank29.X30
import Conjectures.MathEncyclopedia.ExactRank29.X31
import Conjectures.MathEncyclopedia.ExactRank29.X32
import Conjectures.MathEncyclopedia.ExactRank29.X33
import Conjectures.MathEncyclopedia.ExactRank29.X34
import Conjectures.MathEncyclopedia.ExactRank29.X35

namespace Elkies29.Cert.Stored
def z3 : Tree := oct 0 0 0 0 0 0 0 0
def z5 : Tree := .n (.n z3 z3) (.n z3 z3)
def z7 : Tree := .n (.n z5 z5) (.n z5 z5)
def sZero : Tree := .n (.n (.n z7 z7) (.n z7 z7)) (.n (.n z7 z7) (.n z7 z7))
def data : Tree := (.n (.n (.n (.n (.n (.n s00 s01) (.n s02 s03)) (.n (.n s04 s05) (.n s06 s07))) (.n (.n (.n s08 s09) (.n s10 s11)) (.n (.n s12 s13) (.n s14 s15)))) (.n (.n (.n (.n s16 s17) (.n s18 s19)) (.n (.n s20 s21) (.n s22 s23))) (.n (.n (.n s24 s25) (.n s26 s27)) (.n (.n s28 s29) (.n s30 s31))))) (.n (.n (.n (.n (.n s32 s33) (.n s34 s35)) (.n (.n s36 s37) (.n s38 s39))) (.n (.n (.n s40 s41) (.n s42 s43)) (.n (.n s44 s45) (.n sZero sZero)))) (.n (.n (.n (.n sZero sZero) (.n sZero sZero)) (.n (.n sZero sZero) (.n sZero sZero))) (.n (.n (.n sZero sZero) (.n sZero sZero)) (.n (.n sZero sZero) (.n sZero sZero))))))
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
def chart : Tree := (.n (.n (.n (.n (.n (.n (.n (.n (.n (.n x0 x1) (.n x2 x3)) (.n (.n x4 x5) (.n x6 x7))) (.n (.n (.n x8 x9) (.n x10 x11)) (.n (.n x12 x13) (.n x14 x15)))) (.n (.n (.n (.n x16 x17) (.n x18 x19)) (.n (.n x20 x21) (.n x22 x23))) (.n (.n (.n x24 x25) (.n x26 x27)) (.n (.n x28 x29) (.n x30 x31))))) (.n (.n (.n (.n (.n x32 x33) (.n x34 x35)) (.n (.n x36 x37) (.n x38 x39))) (.n (.n (.n x40 x41) (.n x42 x43)) (.n (.n x44 x45) (.n x46 x47)))) (.n (.n (.n (.n x48 x49) (.n x50 x51)) (.n (.n x52 x53) (.n x54 x55))) (.n (.n (.n x56 x57) (.n x58 x59)) (.n (.n x60 x61) (.n x62 x63)))))) (.n (.n (.n (.n (.n (.n x64 x65) (.n x66 x67)) (.n (.n x68 x69) (.n x70 x71))) (.n (.n (.n x72 x73) (.n x74 x75)) (.n (.n x76 x77) (.n x78 x79)))) (.n (.n (.n (.n x80 x81) (.n x82 x83)) (.n (.n x84 x85) (.n x86 x87))) (.n (.n (.n x88 x89) (.n x90 x91)) (.n (.n x92 x93) (.n x94 x95))))) (.n (.n (.n (.n (.n x96 x97) (.n x98 x99)) (.n (.n x100 x101) (.n x102 x103))) (.n (.n (.n x104 x105) (.n x106 x107)) (.n (.n x108 x109) (.n x110 x111)))) (.n (.n (.n (.n x112 x113) (.n x114 x115)) (.n (.n x116 x117) (.n x118 x119))) (.n (.n (.n x120 x121) (.n x122 x123)) (.n (.n x124 x125) (.n x126 x127))))))) (.n (.n (.n (.n (.n (.n (.n x128 x129) (.n x130 x131)) (.n (.n x132 x133) (.n x134 x135))) (.n (.n (.n x136 x137) (.n x138 x139)) (.n (.n x140 x141) (.n x142 x143)))) (.n (.n (.n (.n x144 x145) (.n x146 x147)) (.n (.n x148 x149) (.n x150 x151))) (.n (.n (.n x152 x153) (.n x154 x155)) (.n (.n x156 x157) (.n x158 x159))))) (.n (.n (.n (.n (.n x160 x161) (.n x162 x163)) (.n (.n x164 x165) (.n x166 x167))) (.n (.n (.n x168 x169) (.n x170 x171)) (.n (.n x172 x173) (.n x174 x175)))) (.n (.n (.n (.n x176 x177) (.n x178 x179)) (.n (.n x180 x181) (.n x182 x183))) (.n (.n (.n x184 x185) (.n x186 x187)) (.n (.n x188 x189) (.n x190 x191)))))) (.n (.n (.n (.n (.n (.n x192 x193) (.n x194 x195)) (.n (.n x196 x197) (.n x198 x199))) (.n (.n (.n x200 x201) (.n x202 x203)) (.n (.n x204 x205) (.n x206 x207)))) (.n (.n (.n (.n x208 x209) (.n x210 x211)) (.n (.n x212 x213) (.n x214 x215))) (.n (.n (.n x216 x217) (.n x218 x219)) (.n (.n x220 x221) (.n x222 x223))))) (.n (.n (.n (.n (.n x224 x225) (.n x226 x227)) (.n (.n x228 x229) (.n x230 x231))) (.n (.n (.n x232 x233) (.n x234 x235)) (.n (.n x236 x237) (.n x238 x239)))) (.n (.n (.n (.n x240 x241) (.n x242 x243)) (.n (.n x244 x245) (.n x246 x247))) (.n (.n (.n x248 x249) (.n x250 x251)) (.n (.n x252 x253) (.n x254 x255)))))))) (.n (.n (.n (.n (.n (.n (.n (.n x256 x257) (.n x258 x259)) (.n (.n x260 x261) (.n x262 x263))) (.n (.n (.n x264 x265) (.n x266 x267)) (.n (.n x268 x269) (.n x270 x271)))) (.n (.n (.n (.n x272 x273) (.n x274 x275)) (.n (.n x276 x277) (.n x278 x279))) (.n (.n (.n x280 x281) (.n x282 x283)) (.n (.n x284 x285) (.n x286 x287))))) (.n (.n (.n (.n (.n x288 x289) (.n x290 x291)) (.n (.n x292 x293) (.n x294 x295))) (.n (.n (.n x296 x297) (.n x298 x299)) (.n (.n x300 x301) (.n x302 x303)))) (.n (.n (.n (.n x304 x305) (.n x306 x307)) (.n (.n x308 x309) (.n x310 x311))) (.n (.n (.n x312 x313) (.n x314 x315)) (.n (.n x316 x317) (.n x318 x319)))))) (.n (.n (.n (.n (.n (.n x320 x321) (.n x322 x323)) (.n (.n x324 x325) (.n x326 x327))) (.n (.n (.n x328 x329) (.n x330 x331)) (.n (.n x332 x333) (.n x334 x335)))) (.n (.n (.n (.n x336 x337) (.n x338 x339)) (.n (.n x340 x341) (.n x342 x343))) (.n (.n (.n x344 x345) (.n x346 x347)) (.n (.n x348 x349) (.n x350 x351))))) (.n (.n (.n (.n (.n x352 x353) (.n x354 x355)) (.n (.n x356 x357) (.n x358 x359))) (.n (.n (.n x360 x361) (.n x362 x363)) (.n (.n x364 x365) (.n x366 x367)))) (.n (.n (.n (.n x368 x369) (.n x370 x371)) (.n (.n x372 x373) (.n x374 x375))) (.n (.n (.n x376 x377) (.n x378 x379)) (.n (.n x380 x381) (.n x382 x383))))))) (.n (.n (.n (.n (.n (.n (.n x384 x385) (.n x386 x387)) (.n (.n x388 x389) (.n x390 x391))) (.n (.n (.n x392 x393) (.n x394 x395)) (.n (.n x396 x397) (.n x398 x399)))) (.n (.n (.n (.n x400 x401) (.n x402 x403)) (.n (.n x404 x405) (.n x406 x407))) (.n (.n (.n x408 x409) (.n x410 x411)) (.n (.n x412 x413) (.n x414 x415))))) (.n (.n (.n (.n (.n x416 x417) (.n x418 x419)) (.n (.n x420 x421) (.n x422 x423))) (.n (.n (.n x424 x425) (.n x426 x427)) (.n (.n x428 x429) (.n x430 x431)))) (.n (.n (.n (.n x432 x433) (.n x434 x435)) (.n (.n x436 x437) (.n x438 x439))) (.n (.n (.n x440 x441) (.n x442 x443)) (.n (.n x444 x445) (.n x446 x447)))))) (.n (.n (.n (.n (.n (.n x448 x449) (.n x450 x451)) (.n (.n x452 x453) (.n x454 x455))) (.n (.n (.n x456 x457) (.n x458 x459)) (.n (.n x460 x461) (.n x462 x463)))) (.n (.n (.n (.n x464 x465) (.n x466 x467)) (.n (.n x468 x469) (.n x470 x471))) (.n (.n (.n x472 x473) (.n x474 x475)) (.n (.n x476 x477) (.n x478 x479))))) (.n (.n (.n (.n (.n x480 x481) (.n x482 x483)) (.n (.n x484 x485) (.n x486 x487))) (.n (.n (.n x488 x489) (.n x490 x491)) (.n (.n x492 x493) (.n x494 x495)))) (.n (.n (.n (.n x496 x497) (.n x498 x499)) (.n (.n x500 x501) (.n x502 x503))) (.n (.n (.n x504 x505) (.n x506 x507)) (.n (.n x508 x509) (.n x510 x511))))))))) (.n (.n (.n (.n (.n (.n (.n (.n (.n x512 x513) (.n x514 x515)) (.n (.n x516 x517) (.n x518 x519))) (.n (.n (.n x520 x521) (.n x522 x523)) (.n (.n x524 x525) (.n x526 x527)))) (.n (.n (.n (.n x528 x529) (.n x530 x531)) (.n (.n x532 x533) (.n x534 x535))) (.n (.n (.n x536 x537) (.n x538 x539)) (.n (.n x540 x541) (.n x542 x543))))) (.n (.n (.n (.n (.n x544 x545) (.n x546 x547)) (.n (.n x548 x549) (.n x550 x551))) (.n (.n (.n x552 x553) (.n x554 x555)) (.n (.n x556 x557) (.n x558 x559)))) (.n (.n (.n (.n x560 x561) (.n x562 x563)) (.n (.n x564 x565) (.n z3 z3))) (.n (.n (.n z3 z3) (.n z3 z3)) (.n (.n z3 z3) (.n z3 z3)))))) (.n (.n (.n (.n (.n (.n z3 z3) (.n z3 z3)) (.n (.n z3 z3) (.n z3 z3))) (.n (.n (.n z3 z3) (.n z3 z3)) (.n (.n z3 z3) (.n z3 z3)))) (.n (.n (.n (.n z3 z3) (.n z3 z3)) (.n (.n z3 z3) (.n z3 z3))) (.n (.n (.n z3 z3) (.n z3 z3)) (.n (.n z3 z3) (.n z3 z3))))) (.n (.n (.n (.n (.n z3 z3) (.n z3 z3)) (.n (.n z3 z3) (.n z3 z3))) (.n (.n (.n z3 z3) (.n z3 z3)) (.n (.n z3 z3) (.n z3 z3)))) (.n (.n (.n (.n z3 z3) (.n z3 z3)) (.n (.n z3 z3) (.n z3 z3))) (.n (.n (.n z3 z3) (.n z3 z3)) (.n (.n z3 z3) (.n z3 z3))))))) (.n (.n (.n (.n (.n (.n (.n z3 z3) (.n z3 z3)) (.n (.n z3 z3) (.n z3 z3))) (.n (.n (.n z3 z3) (.n z3 z3)) (.n (.n z3 z3) (.n z3 z3)))) (.n (.n (.n (.n z3 z3) (.n z3 z3)) (.n (.n z3 z3) (.n z3 z3))) (.n (.n (.n z3 z3) (.n z3 z3)) (.n (.n z3 z3) (.n z3 z3))))) (.n (.n (.n (.n (.n z3 z3) (.n z3 z3)) (.n (.n z3 z3) (.n z3 z3))) (.n (.n (.n z3 z3) (.n z3 z3)) (.n (.n z3 z3) (.n z3 z3)))) (.n (.n (.n (.n z3 z3) (.n z3 z3)) (.n (.n z3 z3) (.n z3 z3))) (.n (.n (.n z3 z3) (.n z3 z3)) (.n (.n z3 z3) (.n z3 z3)))))) (.n (.n (.n (.n (.n (.n z3 z3) (.n z3 z3)) (.n (.n z3 z3) (.n z3 z3))) (.n (.n (.n z3 z3) (.n z3 z3)) (.n (.n z3 z3) (.n z3 z3)))) (.n (.n (.n (.n z3 z3) (.n z3 z3)) (.n (.n z3 z3) (.n z3 z3))) (.n (.n (.n z3 z3) (.n z3 z3)) (.n (.n z3 z3) (.n z3 z3))))) (.n (.n (.n (.n (.n z3 z3) (.n z3 z3)) (.n (.n z3 z3) (.n z3 z3))) (.n (.n (.n z3 z3) (.n z3 z3)) (.n (.n z3 z3) (.n z3 z3)))) (.n (.n (.n (.n z3 z3) (.n z3 z3)) (.n (.n z3 z3) (.n z3 z3))) (.n (.n (.n z3 z3) (.n z3 z3)) (.n (.n z3 z3) (.n z3 z3)))))))) (.n (.n (.n (.n (.n (.n (.n (.n z3 z3) (.n z3 z3)) (.n (.n z3 z3) (.n z3 z3))) (.n (.n (.n z3 z3) (.n z3 z3)) (.n (.n z3 z3) (.n z3 z3)))) (.n (.n (.n (.n z3 z3) (.n z3 z3)) (.n (.n z3 z3) (.n z3 z3))) (.n (.n (.n z3 z3) (.n z3 z3)) (.n (.n z3 z3) (.n z3 z3))))) (.n (.n (.n (.n (.n z3 z3) (.n z3 z3)) (.n (.n z3 z3) (.n z3 z3))) (.n (.n (.n z3 z3) (.n z3 z3)) (.n (.n z3 z3) (.n z3 z3)))) (.n (.n (.n (.n z3 z3) (.n z3 z3)) (.n (.n z3 z3) (.n z3 z3))) (.n (.n (.n z3 z3) (.n z3 z3)) (.n (.n z3 z3) (.n z3 z3)))))) (.n (.n (.n (.n (.n (.n z3 z3) (.n z3 z3)) (.n (.n z3 z3) (.n z3 z3))) (.n (.n (.n z3 z3) (.n z3 z3)) (.n (.n z3 z3) (.n z3 z3)))) (.n (.n (.n (.n z3 z3) (.n z3 z3)) (.n (.n z3 z3) (.n z3 z3))) (.n (.n (.n z3 z3) (.n z3 z3)) (.n (.n z3 z3) (.n z3 z3))))) (.n (.n (.n (.n (.n z3 z3) (.n z3 z3)) (.n (.n z3 z3) (.n z3 z3))) (.n (.n (.n z3 z3) (.n z3 z3)) (.n (.n z3 z3) (.n z3 z3)))) (.n (.n (.n (.n z3 z3) (.n z3 z3)) (.n (.n z3 z3) (.n z3 z3))) (.n (.n (.n z3 z3) (.n z3 z3)) (.n (.n z3 z3) (.n z3 z3))))))) (.n (.n (.n (.n (.n (.n (.n z3 z3) (.n z3 z3)) (.n (.n z3 z3) (.n z3 z3))) (.n (.n (.n z3 z3) (.n z3 z3)) (.n (.n z3 z3) (.n z3 z3)))) (.n (.n (.n (.n z3 z3) (.n z3 z3)) (.n (.n z3 z3) (.n z3 z3))) (.n (.n (.n z3 z3) (.n z3 z3)) (.n (.n z3 z3) (.n z3 z3))))) (.n (.n (.n (.n (.n z3 z3) (.n z3 z3)) (.n (.n z3 z3) (.n z3 z3))) (.n (.n (.n z3 z3) (.n z3 z3)) (.n (.n z3 z3) (.n z3 z3)))) (.n (.n (.n (.n z3 z3) (.n z3 z3)) (.n (.n z3 z3) (.n z3 z3))) (.n (.n (.n z3 z3) (.n z3 z3)) (.n (.n z3 z3) (.n z3 z3)))))) (.n (.n (.n (.n (.n (.n z3 z3) (.n z3 z3)) (.n (.n z3 z3) (.n z3 z3))) (.n (.n (.n z3 z3) (.n z3 z3)) (.n (.n z3 z3) (.n z3 z3)))) (.n (.n (.n (.n z3 z3) (.n z3 z3)) (.n (.n z3 z3) (.n z3 z3))) (.n (.n (.n z3 z3) (.n z3 z3)) (.n (.n z3 z3) (.n z3 z3))))) (.n (.n (.n (.n (.n z3 z3) (.n z3 z3)) (.n (.n z3 z3) (.n z3 z3))) (.n (.n (.n z3 z3) (.n z3 z3)) (.n (.n z3 z3) (.n z3 z3)))) (.n (.n (.n (.n z3 z3) (.n z3 z3)) (.n (.n z3 z3) (.n z3 z3))) (.n (.n (.n z3 z3) (.n z3 z3)) (.n (.n z3 z3) (.n z3 z3))))))))))
def opfirst0 : List Nat := [0x51a02e62b5ba6bb7, 0x10ebfa8a3b0ab8b4, 0x47e114f9dae5a979, 0x6dceaae7339e89fb, 0xdaafb464fc091463, 0xcceffaa06a387ef6, 0x1d985a6492e7c71f, 0xcdde99a07f606788, 0x9a59b3e24a795526, 0xb93cfdac2a6a3579, 0x3e476d7e6f01e13, 0xcfc7c8bd8ab3a9e9, 0x29dfbb0ef0e5f983, 0x3ac3bb6c1883d06a, 0xdec02c9c5d177def, 0x57f57dfd6154de06, 0x8db1a6cf9982c8dd, 0xd671d5cbabb1e61, 0x3ecc55fd27c7e0d, 0xe475dbc0ede77e30, 0x19543ffce6f6fa63, 0xf2f6fbda8284b9af, 0x54a9923d9d29f063, 0x792ed60ffd371e01, 0x53e655f5c19c45b9, 0x95f59261528965d1, 0x1acd0ad9734cd465, 0xe64cd8d0c3789f29, 0xe20579b374c8fed5, 0xb30e7428541e25fd, 0xcc72963047a03d37, 0x9f50554bea1af3b4, 0x41e2db6bd7c2c6ed, 0x1fd74349e8e72d77, 0xc259fd9e9683531b, 0x4d234ee0d951b85f, 0xc4760d09bee9914e, 0x639146107b5219f5, 0x8a472450d2cbb3b0, 0xdfd716f80d6619ef, 0xabbed53edb8b7479, 0x3c4b52861bc6edf7, 0xd2281cacef3f65b6, 0x5fdba29bd293189f, 0x838b5df354fe38a9, 0x9b02faeee17e0857, 0x74cae3bb41ab1b98, 0xc89388f1a7a2a8f2, 0xcc35370737d2510, 0x51b207bc13193f34, 0xf29e94bd27d22fc4, 0x1e2b97c706ddaf42, 0x774c6566a3b40f15, 0x632a0f15c218754e, 0xc730ce46fd55aca0, 0x1a0480f31fb6d31c, 0xaa1de9a225addc09, 0x271da98f47692136, 0xb6e285fa3423acda, 0xaff8ad4303d79e1a, 0xcaaf0e3d8edc7524, 0x67068b81b5cb2839, 0x7afcaa360c6d58f8, 0xb36a7267644adb27, 0x998e865ba6e33510, 0x73ff84be0c1002b7, 0x14ef6a53a2048e41, 0x7817ed4e1a15bec7, 0xc88889eaef13b71b, 0x1ab0f3c23710d5c0, 0x496b61f93ba7e11e, 0xf19e22c7a2c5cc13, 0xda36f2a2f1ddaf58, 0x289f47b099018b9, 0xde7569a943673ddd, 0x9e61095603ded9ca, 0x3bde3120fc344d83, 0x4063702deaa32fde, 0xae914cb0f031f422, 0xabb0e0e31229b244, 0x6e2ab4a412a327de, 0xd04fe68ee15d2986, 0xf4d6e0525a62b716, 0xf00b5f22aa3b67b1, 0xf292e4867a50cd54, 0xd01ca4473954ca5a, 0xd04ebe0f1fc6940d, 0xdf90a16d46aa9e1e, 0x746b787c420a33f, 0x27568d5a4d1cb5fe, 0x56c01647743c824e, 0x577150c6d63cdaff, 0x93d8beb4bfe6063c, 0x9095e26b160c84dc, 0xbeb8c7bb360477d, 0x90221b254b6b5968, 0xc7fb4aa14642cd3f, 0x47b8ebd1a0f5f466, 0xc457029a5f2f2262, 0x460c5e8c3ac158c2, 0x301b8b4ca33fd782, 0x632317f7be89ff5a, 0x5f254a5a28e77814, 0xaa63699430c4d8f8, 0x10d498b9d1a51f8c, 0xe33fde9345ccda96, 0x6e627ae16573d7a7, 0x79459a3761363b52, 0x59c741583de0b749, 0xaa9370a2e49ec714, 0xe2b54de9aae899b3, 0x2a8af9521982d563, 0x7636c8aa243a2b4b, 0x4d0b10b93eedd691, 0x4bf6d1fcc9d53424, 0xc8c9dc8330b6adaa, 0xf623523ca6fd1134, 0xa3853ca48dcdfd18, 0x3de80d348747100a, 0x4414f204e3c71709, 0x23dd0f32ae752122, 0x1bf65b98f171d2f9, 0xea96f8684681ebb3, 0xac5b38a1d77dd0bc, 0x883d6a201fcbabd3, 0x8577326073dfd08f, 0x6cb7b5af9eaa8906, 0xd1b3cf691d5906b2]
def opfirst1 : List Nat := [0x60aadbbfe0c4eca5, 0x65889b4a8380f1ae, 0xe801fbbd8f1e43e, 0x53279c3f58f39a59, 0x4efcffbe1e0b9f4f, 0x6ace46256b872751, 0xa32581d8367aa833, 0x57d03bd221cc260c, 0xc320b424bc422a7e, 0xbc743fd0c1d6a937, 0x764313bf79699856, 0xec1d59b3c735b117, 0xe5a5bbc827b21f0e, 0xecca8510c5209087, 0xc03efd628b1fdbc9, 0x38449d1be99a8710, 0xc69a70c02d6d1372, 0x28cab706c6fb4ba1, 0xd44627e3ec6d432a, 0x7d9322f33199dd12, 0x4ae3315e716c468d, 0xa0ba0b129fb77593, 0x34891a018a0bb86e, 0xe9bc445c494edf8b, 0x4499c5c07482c2a1, 0xc5fa1521a4e5c804, 0x178e63198d8f68b9, 0xddbda76a2a5e0167, 0xbd9165ca4bdb619c, 0x7535a24f816fe387, 0xa47c5f2dec88c60c, 0x9084af104898cf25, 0xc76e4724ea406136, 0x7a9a68ae04cd1585, 0xe748eb08a579e027, 0x8273558f400f0c7b, 0x3449905e2ff1feb2, 0x859a84882f648b71, 0xbd1e4f1ac3cf636a, 0x2259bb520c1369c4, 0xd3e2177ebc2ab76d, 0xb752db36f663b376, 0x2114291d47767cb0, 0x2a458124c3bb4a6c, 0xa75414fb7245651b, 0xc4dabef94f100944, 0x1dc6e6cfc7d9802e, 0xd342582213ae3b71, 0xdc8598a1db55e71e, 0xcb444b7fe9fd93bf, 0xee1a6bafaceb51c5, 0x3bc18e8cb180daee, 0xd7a105cb24c16c6d, 0x42e55b5d254165c8, 0x3a173f873c86b672, 0x8595c738a4cf2c40, 0x2786c4c5023f498a, 0x5afbac0c996ad133, 0x212773dc55bb0e05, 0xacffde6a1e262b70, 0x23015e8c09333182, 0x90433a964f40bb89, 0x752738a2e4c6dd4a, 0x5bdb2a011352513c, 0x346ecfb63a5d31cc, 0xa42c4cf5f846e491, 0x2714cd714d114521, 0x685d165e5706cc4f, 0x9d539f6943abbd70, 0xefeb474b182a95b5, 0x3efe0d0b8055247f, 0xc4bdfabc2d5b74ba, 0x29a706f9e4d8d476, 0x2070f2c16c90de09, 0x89c72eb93f4bfc33, 0xa98c1f1e56cf1aba, 0x37e3f5d0fb264ab4, 0x8e9ec7cc6846c12, 0xe420d16971a75805, 0x79a6785451c97b76, 0x578cd7e7d55ef0ed, 0x5479f17e6fd7fe3e, 0x6a82ff0c8190efa1, 0xbc0597d0d386e42a, 0xfef01fb97be2285a, 0x5b71d18895124d6f, 0x5bd1d98807013f79, 0x822b7b58dfdb429b, 0x4d42afe3f90afa76, 0xa4b2cb3c63087bf4, 0x2b50c426cd7ee985, 0x8f927a2d316aee23, 0x8f63ffab326b0ac9, 0x1f419056619d6f01, 0x98d131665439ce89, 0xa1d042bd1073450d, 0xb269f46fa4980e49, 0x4b02b0ff4a6658f4, 0x72e1e8c316879c8b, 0x86f74976774da70a, 0xcfdd68fb336ac6b4, 0xa28cab7146ae72f, 0x8a4d1c209b73fe10, 0x32adde1c09075865, 0xb849eb8ab58381fd, 0xfc7bcdf150b191d5, 0xc1f6cc7a0f3ce0f7, 0xad4299d51b02dac4, 0x12db2989c52ed2f1, 0x226cea5e0dcab738, 0x5e7846ecf922c48e, 0x644aa51df913c3af, 0xe370e0d19c29b7e8, 0xa6f468207cc6a7c3, 0x8e1979f2c34b0e01, 0x668b16d550a403ea, 0x8beb51e6ced3bcf1, 0x6a878c11408fc525, 0x48191078d05caf11, 0xb6a4fda61de54f3f, 0x1388395d164fc11c, 0xf87a395498dd9aa4, 0x9f4c2d43b4ace803, 0x5bd8c515f4177c48, 0x26d8fd6374100fb5, 0x34e7f870b18fab86, 0x6452b35707a6efe7, 0x529ef2905907c4b2]
def opfirst2 : List Nat := [0xcec9037e1127c8c5, 0x681c2aaba765c40, 0x1654c712407b610b, 0xb5541d2e1f24ab9f, 0x3e7223067adadd87, 0xbdc18b4d0cf15fa0, 0xf965aed3c6d4b2a1, 0xe0a5f989ff7921f3, 0x9a58b3568490601c, 0xfae1df750e06d4ce, 0xea68b3a57f13d4ca, 0x3da19f3713e920df, 0x7c87c464bd3b15cf, 0x12dc608d2bb88bd, 0xe5fe64fcf4dbf31a, 0xf7c46203cc91e08f, 0xa5dc3a8a9bdddaeb, 0x17611cdf7f1d6586, 0xae54e156d3761f5e, 0xc160e56c068721f8, 0x62569461f0bfdce6, 0xf21ae14376ac887, 0xea1018a2ad15de88, 0xcec34dc80787e1f, 0x855932806de52bfd, 0xa393ffaf415ad9d1, 0x33cdf01f637919de, 0xa71a559412de2f67, 0xa0b889e248c34d04, 0x64f4548512b304b8, 0xf82d214e962e36cb, 0xb7ea084483570d51, 0x78baf2b327b761b5, 0xd84004a827c91cce, 0x1b78550654815639, 0x3a1e6bb582c40b76, 0x4ad77f09edd0bfab, 0xe62ecde0b9e74163, 0x9514b64d65fea5e7, 0x1b39bcda81577283, 0x8a02977a1566bb0e, 0xc3e21683dd82f0d3, 0x84b7c04580f0d93b, 0x3e896de1349ed69f, 0x1ce154a588bbc151, 0xc4b0f4e7e5c51978, 0x32683ece23c1acea, 0xfb4b48c397646623, 0x96ad03201e0b77ac, 0xc220475a57c1fb76, 0xbe92ad3ee7a58de0, 0x3ed6be5b9b7f54b4, 0x163542d70d119bed, 0xac18f937b2ed8e43, 0xe36e0358146348e5, 0x3ac1a7e0e3a5b62e, 0x638dae0e0a7a1b7d, 0xb3586f268f3a13d6, 0xbfa037c090ba42bc, 0x9b7b04d16bfd1fec, 0x504b87c14dde05ae, 0x821d38e59b578b99, 0x71739bd3e71803d7, 0x236df3cbed2c27d6, 0x383ef67d79a48a24, 0xd50ea35c25747e42, 0x658de9a3504887af, 0x4eee6a12cf7b62be, 0x7592ae778b142e34, 0x1f7e6b8476b7ee3f, 0xd5dc4577e689827, 0x72374eb8b060e135, 0x6ebe03ac8cffea4c, 0x9bfb7a09cc1f5683, 0xeb1020d076c98c26, 0xa17e1a7b466a7f16, 0xf462d8387eb444e7, 0x3c4203c2b5157b6f, 0x74e796a91bae14e9, 0xffc242d7a084bf54, 0xf6b3b56031117ab1, 0x53f9692b4de2ff89, 0xf1ab038f6ae55fc, 0x4fde62fbb1c989c5, 0xfbc34f120e54b976, 0x150842e78a21f50d, 0x545234569879cb44, 0x320cc5c39899a4ed, 0x510481467d0e6a0, 0x38d6d1acdafddf04, 0xae20fff07a46ca5b, 0x4977ca45476a914c, 0x33e75a5648ac3118, 0x6a713378d0a0372f, 0x73298e0b6620fa62, 0xf7c6dc6db3ac600c, 0x877d1aa98fe2dd28, 0x808f03eacd6e7055, 0x65cd4ac2f8d9d29a, 0xa743daee14cf04ab, 0xcaae9efeefee4738, 0x58a1e5ff09ded3e2, 0x9cfbc2ab74f328d, 0x55cecad8a149f192, 0xd40ad1ee14a44b23, 0xf0f75a2ef113eb6c, 0xa47504248b58e342, 0xebba77a08d0806c, 0x27964407553db513, 0x79d771db6fbe5e62, 0x3db8ec52c9900ae3, 0xd57bbbf285b6969e, 0xfb35f0584b4e0a87, 0x1e2522021047c7cf, 0x51449d8e14b5662a, 0xc6f82dd0a5e0651f, 0x774ff3db80eac098, 0x921122e1ec8587eb, 0x4ce37b275adda43, 0x473d0ce6428cddba, 0x9dfb8780bd397356, 0xd272226e0987882c, 0xc734bf460ea3ab1d, 0xb449102565d796c2, 0x60f687486416dfc, 0xafbf6d0f0acb88a4, 0xf8cb634fe93eaca9, 0xaa37491dcc40244d]
def opfirst3 : List Nat := [0xb9e602bc998249b0, 0x334bde28a09a796f, 0xc92fcf7260c4aae4, 0x7942a615312b161e, 0xdb891d2f67841280, 0x66b13621b856d993, 0x384625228610e650, 0x7b2758f6a69efff1, 0x33d181bba6a74e5d, 0x6a8b18843fd587b2, 0xa2423ef7274e41bd, 0x33c4513d14467ab8, 0x3b67889ab88fe7ed, 0xae1928528f3f1cf4, 0x14eb3a2ba481d7d8, 0x17a18a8c9f5d833, 0xc8ffbe97f9f74c1c, 0xdef67cd99793a21, 0x3b7d9df95530ce66, 0x2a6ab4ff8e44ee8c, 0xf105661355c1be21, 0x9d66ed12dc3bd09c, 0x390a229cd012b550, 0x5b824dbd5fc5e763, 0x51dd2619c9b83a35, 0x6a1a2a9bd34ac690, 0x9c63c0e3b8fb422b, 0xe9720d6a77efe537, 0x521fdccc7fa84c4e, 0x8ac63101a360c46a, 0xdd77f13bfde83378, 0xb0ffb19dbe2b1060, 0x8de348dc8714973d, 0xd9a1ff8bb4374134, 0x79cdae39fbbe9c65, 0xde3b59a4e9045363, 0x7b1ce5a385fc034f, 0xb091f2a7d96bbd7d, 0x516e9e0a676ce0bd, 0x877721cd0c88f90b, 0xb256b1f8f974b832, 0x601bc1aceb4f2c87, 0x6487971b525c54c9, 0x151e1a444dcc35be, 0xd2bebc06c497e217, 0x438382a05a1afc6e, 0x84115cb107fd13d, 0x52b5b8c05ec37fa4, 0x798d56d7ecf913ef, 0xdf7fb049d2b3edb1, 0xab28f3d0bab92604, 0xd1c668f4acf561d4, 0x49fccdf0cb41dee8, 0xb49d21c794c9bf37, 0x11eff601714fa391, 0xa7f05a61d4cd37e1, 0x314f4e3d9a5ab47d, 0x62bc180f731987a1, 0x7c430a396afccb97, 0xbf36761a033da826, 0x3d03309590bd5f92, 0xe2c992e1f2a2db27, 0xda627e14798c1661, 0x54ecf9944b88939b, 0x4699936f4efb92e3, 0xff8bf7018dc19d89, 0x418dfdefb64f9726, 0xfda831690980208b, 0x3ef934be4b717821, 0x6f8e185f7d630e6c, 0x3a340b6813ad91b2, 0x5da0f80604a51d9, 0x9843cb5c2c7ca637, 0xb5112c71b2562510, 0x2122ae868222713, 0x43995cbc64625b0d, 0xfa0506b1d85774d0, 0x6cf674e1a9d94de3, 0x4392ef989d1803e8, 0x5a6e4097eea1e6cb, 0x110f995792d93bd7, 0xb36f47a84ee8cf8, 0xe396caf518573c4d, 0xe6916260d0a2285e, 0x28f02d2f55f47114, 0xedf757952e80df83, 0x3be41d02c78596a9, 0x47a80df498a99b85, 0x4d9fadf06caa2af2, 0x55f20211f8d2fcd5, 0xbde1bb1870b18a90, 0x28c1c6a951ac9120, 0x9724b5f0efcf773c, 0x79a1ff17d1cab91c, 0xd5f85425471ad991, 0x9f6c963fe1036dd2, 0x6c245d90178b4cb5, 0xb7ba96ee33472622, 0xc1d5ad651bdf0192, 0xd4958586e356dd12, 0xfcea9b9d6566c858, 0xae4c926863569aa9, 0x977f5b48ebafe3ee, 0x5e07e71b57df80dd, 0x7c8cefccba9fb48f, 0x1aee5fa8f293857f, 0x959c1f59b52e0a3e, 0x1ffdac2b9f75fb0b, 0x6d3bdafdaf8d93e, 0xd0b0e0941735138c, 0xea8f237749528da0, 0xadb12efda5460d1a, 0x9ca9b36e58654d79, 0x65d4ccaaefc1990f, 0x30686993ecc323eb, 0xd976caa9cfc17249, 0x3a7517c4880a4857, 0x22ac329744e0692f, 0xe767e6fc9046e0e3, 0x6d5547c34f3c458f, 0x2c594ebaef025653, 0x498d19202ef14d8a, 0x45b7de8dbec2cc65, 0xd1ded0607be1f043, 0xa60ac1ce38285d04, 0xbfe94ada2b309b96, 0x3ecfaffac03876da, 0xf378250cb9cf4d79]
def opfirst4 : List Nat := [0x3c4616c13443e825, 0x9c541cc0c92fff70, 0xcb482de377d2703e, 0x4a41f7b34ca531b4, 0x7fc2cf922852dea7, 0x33f05573fbc503fa, 0x2b7e023424859b42, 0x625c55bf9408e10c, 0xaae7597ca31e9029, 0x7dc38ee620e27796, 0xb05f1e4b4591acec, 0xc30edf53eedc3a6e, 0xdd27aed7ba867b6e, 0xbcc662b54dac80a1, 0x5a369294139ed6ef, 0x38a9020cb9580174, 0x5aece316a9a3a738, 0xd6acb7f738ba12f2, 0xdbbc2271dae4995, 0x1f5582645b91d361, 0x41560b24b9b8b6b0, 0x38afc79bb34148dd, 0xa935a0bcc5921de9, 0x3ee5480f90a80816, 0x1c5944e30bb65b9f, 0xea38b6d44c913c54, 0x88e5c22b526913b2, 0xdf423f3478b38690, 0xc7ac22a176f22420, 0xcdb8146c981e0bee, 0xd06a894ac83a693e, 0xb4d94472805437bd, 0x8891831cac6073b, 0x3d46b5c3792271cf, 0xe9d9b8794aaaed23, 0x80a6b2e68f6d331c, 0xbc36924be73c9d30, 0x70b779db1272f984, 0x9b3c0f955930d1ea, 0x337ef0eb0498cc4a, 0x1605785e6f6dd787, 0x3fcb8a29cffcb624, 0x1065bf98307692d1, 0xb57c8459b6433ad9, 0x6a7e46d2427b0bf2, 0x37dcbc9d553fa91b, 0x125363b497eb8a14, 0x63ec698d462c5822, 0x7d9d7102b767170b, 0x624c6ead065cfe30, 0x91b095a43a2d4e3b, 0x8e3e6c181b87bdc8, 0xa9df50d4919409a1, 0xbdcc3d9d5b6b096d]
def first : List Nat := opfirst0 ++ opfirst1 ++ opfirst2 ++ opfirst3 ++ opfirst4
def opsecond0 : List Nat := [0xebab98b07d4148e8, 0xaffb1ee4be029e05, 0x90d45083816a294, 0x14b3d45eacdeb6ff, 0x752a14ce8187258d, 0xae664ab6e122e395, 0x779da7a9559140cd, 0x931c5a448330b65b, 0x9eaec24368bdf791, 0xc8be3ec66829a286, 0xb20f5a77b1048dd9, 0x5f20aa8892866cc7, 0x7cf682270b017338, 0x6e0160de4b2127ee, 0x798b80fd39a386b1, 0x12fafcc4273205bd, 0xdf257d9d03851eef, 0x179dd487fc690ca9, 0xa1f76a971514b8b6, 0xda087e51679c0fce, 0xf8ad747029027f9e, 0x1375197d0d8b4bb, 0xf2ad023c0ae0d280, 0xd49062638f6c5db5, 0xb4c2dc9f6b64e158, 0x98d928cd21c50680, 0xe67e86e7de2255fb, 0x3e3f0724ea71470b, 0xd362ae3b8990f85d, 0x34d00328508e98db, 0x6a40c64c29ff184e, 0x8cd066175e61580f, 0xb2186c927e1e9637, 0xb8eee8f6f213fb2, 0xdb7ab5ce6102ed12, 0x4c4f673ee14b51e7, 0x86264e5f766e0cf, 0x1e8f619d31b70449, 0x89177221996c0a11, 0xfd6403c24c5634f4, 0x688eeea5c9a83896, 0x991906aefd5c3084, 0x706f2ed9d0accb8c, 0xe4fcb1c332f60b22, 0x974acf5a6e962d14, 0xc428a8225bd2173b, 0x6bfad62e0dbae6df, 0xc7a839e4174b4889, 0x3fcd74ed7d51940b, 0x8cdc9b0c26c1e665, 0x2c3efe9bbf280bfb, 0xf8fd807e874ec19b, 0xdd14f6de9ab9d7f1, 0xc2c8c0fc6731ef32, 0xee75edf8fa85d0b7, 0xbb5a761a8261518, 0x75c698205da559b2, 0xc3d8b21cfe08531a, 0x20a923c745b42612, 0x3ba8b352b48b2950, 0x41c3fecd1b7f459f, 0x5e01e03e07e53549, 0x49a60b5d210211bf, 0x469798aa73e0c47d, 0x1843716d480d914, 0xe0c4f50885914df3, 0x690545995e9ba68e, 0x3be0efbdc4a3cdec, 0x6716f4ded99297c2, 0xafb2382048fe09ec, 0x6ab514393585349, 0xf14acfbc3061de53, 0x73400756cab30420, 0x24680121eb037c39, 0x99323d117e6baa44, 0xf5b51e3b355ad1b3, 0xef744efed18bddd6, 0x727a993d41f8ce7e, 0x46784b1228aa3452, 0xcbb9b4bb063295b1, 0x32751f3eb2e9ff72, 0x8d6855618851b3c9, 0xe01741e1ec52cdaf, 0x5ef3669cafdc2e3f, 0x624e6185020f3fec, 0xf28ac503c219419c, 0x232fadd9fdc15e8a, 0xc282e809ea46db3b, 0xdd9d78bd5f4464c, 0xc01e89fd50d233ee, 0xf2bd5990549ef883, 0x246904a60a65f296, 0x30ab704c1e501fa3, 0xa60ffae236a2f21e, 0xe22015272d8b80c7, 0xc5b85b17b5b0a6d1, 0xee708445b033a287, 0xf0ec1f3be7124cc7, 0xff03d0e7c2c462f8, 0xd6ee54a99c50bcbd, 0x726e4f1306ddac26, 0x3bd1f3d28a133025, 0xdc47f7efff977980, 0x3d2cb6a8bc60f280, 0xb9fbf4c721de2c7b, 0xa0b12dcf0f763035, 0x1cb681bf3f4c5d21, 0xe745f5bbd86b617d, 0x694974a790350468, 0xed9bd52e6e302fee, 0xd15e90578251db62, 0x5a1e25c18b139234, 0xfc5aed1cd93150f7, 0x586be269279e6dde, 0x234fb04d74f8461c, 0x15b7cbd866b0dde8, 0xede624f48be11a8d, 0x46bcd2e5e56f53b, 0xc7cb0b3ed46e3681, 0xfa9f98757b57c71a, 0xfdc6a34f0ccddfc4, 0xef61c526512f4d7f, 0xa964df42c226014, 0x3b69c3717c63cd4c, 0xf471bda82abbe3fc, 0xae8b11fcabe92ece, 0x5769355ba2f87061, 0x8e2da2af74ec49f5]
def opsecond1 : List Nat := [0x14d74ccf3322b73c, 0x154f58d22d6b78a4, 0xd0ccf78f184f342a, 0xd2b144f6db9d0d38, 0xb00c10655332ab5e, 0x6e0b106f665dd942, 0x995d85cbe8430e09, 0xcfd978cd3ba40f4f, 0x86efcc810b4f81f, 0xf436e73e40194c94, 0x26dbb04cf9162dc4, 0xf9e44ca6f3757350, 0xb825f4fb8f93be28, 0x33f9fc63eb6535c, 0xac902e0aa4d92374, 0x91a4b3103b78875e, 0x6672d8bb0669b692, 0x3595b2fb9edf7b1c, 0x452f3bec7ca60a9c, 0xc0a1d8f1c407d47f, 0xc985b4d0b2fcc02, 0xf39bf7d349551f2f, 0xa8cdf555254b4f09, 0x24669623baeb3905, 0x5b201ce4281fb85d, 0x37bb8b610aaab276, 0xc350b4118a832374, 0x5423b7469f970ddb, 0xcaee818a5d58e73d, 0xcca61b9578014d2d, 0x5b826cf152af2e26, 0xcbe91e94e5464704, 0xd3c74886dcefea73, 0x7188b145f106952, 0xebdbdcb613017c2c, 0xb92093e7576712b5, 0xf7b93cac3bff709e, 0x7bf7dc18131ad49b, 0xb08aa71012d8ed4b, 0x58686145622528bf, 0xdb79842359f24922, 0xb5f6bd35db7fe3f9, 0xe9b8e4099e564688, 0x9796bd563960ca34, 0x428f7fa645b3c692, 0x97f2bda6099ca30, 0x557d6b78af951a56, 0x32d3bbc777941352, 0x60bc83d20d120862, 0xa2012c3358c7aa9a, 0x90e71866011520d0, 0x2b7f08748ac80cd8, 0x48511a577f11c05, 0x99f35a28e55c6bc8, 0x3daf103ea3c590cf, 0x974b862363b9ebf8, 0xee50877da8697bb, 0x761f2dc42e8620f1, 0x5b9a02d024c436b1, 0x39ba64f88c94d89e, 0x16ea0c1ffbf83194, 0xd1c757b78c0ffae2, 0x3cb76a7b6b5d0f89, 0x2d015cec41128729, 0x7aa44a5a6067b291, 0x88cfc71a3ca05785, 0x621e25be046bd038, 0x2b071cd8fff273e7, 0x51e6836b021d3571, 0xb40bf85ce4fed325, 0x14c9300b825c25e3, 0x4a97bf1da0e912c9, 0xd0cc1954ea1e177f, 0xf4a37a230a7189cc, 0x50b4ab68038ef2e3, 0xbbe490ba67fba193, 0xd2ca8905fd01f76b, 0x7340346b160224ab, 0x1bf6b7abce3d343c, 0xbee78ec3773bb8cd, 0x2e0ae7a8ab3adbd3, 0xd4da3d48f32fc1cd, 0x25f37a262fff146c, 0x14ced01faec00339, 0x684f33adb0383ddb, 0x65ea919467bce6af, 0x3a7dba92f0cc3f35, 0xf10249e7ddc11512, 0x28bc99744dd5935f, 0x763afa214b055ae0, 0x55ab2b2c4ba3f7c0, 0xa3880c07f449724a, 0x5b6c6fc79ea7ea67, 0xc5ddde0c3e501fd3, 0x31c4da4a5c83235f, 0x39c54fa04de06c75, 0xc663ef223acf274e, 0x8b56bbc6b92605dc, 0xb98f508e1592baaa, 0xaae87cc90fb722be, 0x80ed2d70317c3a45, 0x88222d3decce8d9, 0x189229f9f7392058, 0xad01256c02eab5e3, 0x686912c9a80abcff, 0x1a421526302311c2, 0x59fa25c9ffb15706, 0xdf71255d857b546, 0xcd26f81a962d1bf5, 0xeff350b8cdde9611, 0x518173e62d3598a5, 0xbf817fe4c6db6e59, 0xdb7c94192cf4bcfd, 0xcb3a776e8cd6fabb, 0x22e8613550254bfa, 0x52d5810e95677790, 0xd19f4d8760c244cf, 0xda0fb8f6c681620, 0x65215eb7f9a8d9e4, 0x8d464fa805c94913, 0x2a6447535194605d, 0xf48916fc3e33afed, 0xf76c4f80b414a7d6, 0x7361d9274bdf369e, 0xb6504e462eb00fd2, 0x61c4e00288db1520, 0x5a1ec3cf0f1be6b2, 0x52d3f7ca4fc62f84]
def opsecond2 : List Nat := [0x1f8db14d28a3c2b9, 0x31380d6a1492a09e, 0x4c23db9b7c50e221, 0xf4550af0e86d0bc4, 0x1f8b1e59e2130b0e, 0x58034ae326e55679, 0xb47e3dd3a7d8395d, 0x3acf522df3026314, 0x24fa41923e08e9e6, 0x77b2155f71c89b08, 0x788d60e3faa8d3c3, 0xb7a87f8f10a4663c, 0x24ef0bf623f84ef9, 0x1f8477be48889949, 0x74c323202e503a5c, 0x2601d36ae6eae9e3, 0x6b9d676cc53d3288, 0x934a77cc59fcf8fb, 0xf2baae30cff6ec60, 0xe3104da2d5a33356, 0xba99761a458660f2, 0xd7e248e72c450a91, 0xc06379c0edf6adc, 0x885b6971ddee7804, 0x18930ec0f56f4afe, 0x90dbdf3a3791ce1a, 0xe92908cb5057dd44, 0xc90a66e2209c501b, 0x6383f3b879788481, 0x6ca6e99cf5096ab2, 0x69273bfe1ecfc03f, 0x45b076e73e5951c2, 0xb7fb9eaed483f6a4, 0xd4e25b8ab07a4a6a, 0x4b77e4fd62b87856, 0x3ab717c3768308eb, 0xa4b69ad11e35e097, 0x10473ae35281543b, 0x41a3b9ccc4f205aa, 0xd8f06b85e1145ce8, 0x95d3a57851ce9d7, 0x2e1b4972d2f93921, 0x45c2c6bdef09284b, 0x39aaeeaf13be27c7, 0x71e7d49f8663d56d, 0xe3f55d1ce059b8d2, 0xf97f83e2ab1dbbc5, 0xb10521f8a4fbcda9, 0x91afa3b27c19bf55, 0x87351f50a0de0f2d, 0x2f4ca38d4aaad4af, 0x62c4b9afd1f126a7, 0xae3b27373284771e, 0x34a2d768a6d86bbd, 0xc376b2aff4067cc0, 0x3371ae6d4155626b, 0xa3a297162a6b2ea9, 0x72aa9f4bd7aff47f, 0xc68ea7d4930aacd, 0x8a3fca44696f2a80, 0x5172adea6849ebda, 0xf29b8ca219ee2723, 0xea68cb7ba26b390d, 0xa4b03756fcdd3fa3, 0x51ad079d4c384184, 0x2858da534713a84f, 0xf140b081a9c8724d, 0x7597ec528b6fb579, 0xcdc84478f7f6d134, 0xbd0fddf85b7ff2aa, 0x3c9aa76a0e60d35, 0x8605ac67ad7061b0, 0x4cdb3aa6dc46cdf2, 0xdcffbcbf9d268188, 0xb360e043305b61dd, 0x138a3c0324e58395, 0xbcfe044180a7688, 0x5e4963c96d030908, 0x972731e4063b11b, 0x78d8ab95819c33b3, 0xd84aead4990a5282, 0x13465dfec62299b5, 0x608830efbbd97a0b, 0x8e1fdc0f4f67bc3b, 0xa09a50c69d3f254c, 0xc48b5ee8d4542382, 0xe13c78e5c3762118, 0x9eb2aa878848934c, 0x9ec99b849435d713, 0xc62e25f81d3f45af, 0x83db233f9df4a966, 0xc8f8166b58c7699a, 0xe3b1fca096851e5b, 0x786fd1892e0baf27, 0x3c82f30506faa8ed, 0x3093c9697416b45c, 0xf9745e66da59db86, 0x484197e4f1be1d93, 0xd4a8d2a2c225e38e, 0xcd831ec70f5ef739, 0xb6e164544b192534, 0x2da66a2675e665ac, 0xdbaafef3c618468, 0x13ed7143a622ec5f, 0x8783d67cc3d8c6a9, 0x873288277073faa8, 0xe670b0d0295dd99c, 0xc5ed753d5f7ab416, 0x32d190c4db040f34, 0xfdb31f48b11e2a17, 0xaf5a7464a2ebf0ca, 0xda4b66ab1ca3e2ed, 0xf7a2457901630f7f, 0x9ff1f954d4639921, 0x8290ff8f83d74334, 0xf3199a127ff2b6e7, 0xb26083534b8e7d30, 0x11ab3d49f2e56e12, 0x39a2a37f170deaec, 0x4f1250cf2c15196, 0xe76638900d93c23e, 0x7cce7d9c18f711cd, 0xf0f839839fe6cad3, 0x12091e2fd52215b9, 0xe0baf9ff277576d7, 0x29edd474d88ce5be, 0x41fa5ff99acde13d, 0x941decdecfbee0a]
def opsecond3 : List Nat := [0xc79e74ddceee81a7, 0x44e868215eb03864, 0x4cd4b422b1f5db8b, 0xa56b74f2be3f4e89, 0x742359d0851bd7b7, 0xf4cb111aaa171b1e, 0xaad6cddddff171c8, 0x7399e0ad232a306b, 0xb3df69c76d8ef4ee, 0x87c962638026d705, 0x3ed9be82edeb9bf5, 0x9764d4550ee86dff, 0xfc1e422537dfda99, 0x329abeb08006cd85, 0xd866120a908a2b1, 0xe27fa55ca316ba81, 0x5e5bb229f0b60c2a, 0xb8c5571959465de2, 0x6656077a5f36bdfd, 0xd87c16e84f5f8aa6, 0xac13802dbc4bf398, 0x83c4ac26715fd8d2, 0x9cccbc05d60361f4, 0x30935714ee962e64, 0x84c68c919687c42f, 0xc7b5845cbbcc944e, 0x3364829102125d9e, 0x3566193ab73e7afe, 0x37c087e7d1ece2cd, 0x27baa4635d0da7a5, 0x7c802cc58e336583, 0x97a3aadc87e71120, 0xee914645b4ebdadd, 0xd6420aab0d5f0424, 0x4ed802d6ad146bf2, 0xfc9e240208a6a265, 0x5109f960f1dce803, 0xbbb3ea83c6966e55, 0xe99123ab8430bd5f, 0x285e8b40e05a6a87, 0xc297539b882d12cc, 0x99737bb4b9fcc8bd, 0x4220dd14a429c8cb, 0x8493e27f23fad0cd, 0x3d0967a0d96c953b, 0x2c10a2caa8f843d2, 0x632d93a00c8b7a72, 0x44df6fab86da9560, 0xffdc255ef2c00309, 0xf009c36bb38535e6, 0x475601ff49ddaa09, 0x98b7059a2b963b48, 0xb12df7d83371873e, 0x4b4206d3370b808e, 0x1191fdd16404c28, 0x237f6104930da2f0, 0xabcca43e51a8f37f, 0x7bba84b89206e6dd, 0x17083e8d247efc54, 0x45e4f39cdf1c42b9, 0x2d1a3a3d449df109, 0xabd8c6a3e62430fb, 0x2230752ac6f0320b, 0xdc90abc23c5cc0b6, 0x87cb59be25b67aa1, 0x2a2fc6e6ee68fc9f, 0xf55355b20eb189b6, 0x64f7b7cf8402f183, 0x4d541c5eb950c0a9, 0x3959c28c18a3e112, 0x3826b7672d6e3c96, 0x82aef0e60727e353, 0xf86f279035d5f4a1, 0xdff6cf980e0b0297, 0xc0b1c95f6c957cd8, 0xfe92a911712deb55, 0x20ba6d23ac116083, 0x2af4be3f02da7e84, 0x8c3bd34ee533a744, 0x6f1046651ecefa02, 0xad2b0de07453cdb7, 0x24d00f8f3f426d05, 0x1176b7a57891bfa, 0x41817a1b51a58805, 0x4e2ed74f092578ab, 0x4e6d60d19121f785, 0x8eb85f1e0e8f7e85, 0x592d08c77f6f7d55, 0x986f1aa1f53c326e, 0x1b98d370aa363443, 0x9f4e800bfc9be2aa, 0x33e91395470b35cb, 0xa0e7d1286583cc48, 0x9c4711a6f9a797e5, 0x19a0301eff14b0d9, 0x7dc81b355afa4b6e, 0xf07ede92a4c0f7f8, 0xc812a41ad1a25363, 0xbef15f78a418efb5, 0x67b1e6ad09cfd5fe, 0xfa4a13bd76feb21d, 0x5ae1c31215be33a2, 0xa8ac2a137c738eda, 0xbb606611535e3d67, 0x5186660b5590d46c, 0xfbafabfc79e2616f, 0x60c97822b48d7a53, 0x678cdde1227dcca7, 0x83d39285d6bd9eab, 0xc763c45bd09d4094, 0x6f02769b6905d228, 0x516ba524f2e72025, 0x9ae359d75d63bc68, 0xc45655ee83c11a82, 0x9675a054c8bc3f07, 0x3328d7aca144fc40, 0xbcacc9c24b6134f5, 0xb4632edc24bd6414, 0xbfe01a12f5e3397a, 0x939a9984c9a8b7f5, 0xa4aebe2d42e16c9f, 0xe4b7f5ec6b03c224, 0xfcae9f3630eb2a2e, 0xcc7430163eec50ad, 0xb389a3a87d0ac849, 0x4a4f0c266af994e1, 0x1d89ee822ecfcc1, 0x3c363597e6309687]
def opsecond4 : List Nat := [0xc4b226ef5c1ff6ba, 0x90d4cf5e401775c9, 0xd221c894da5258d5, 0x121d542aaa5288e9, 0x896afc94355b8150, 0xbeb9d206cffea8ba, 0xb981f0ac57a29cb6, 0x1368ac6f6e9a942f, 0xa99ac2cc9bee5ce6, 0xbd143a9d421bbad4, 0xdc84ece123af6c87, 0x812cab0c97eb8c8f, 0x8429c483e1b0509, 0x2c2ace0f5e21171b, 0x61176603dad7f7ad, 0x3410ad0f6988c1f8, 0x3c988fef285bb81d, 0xb42c77b7e31f5a29, 0x4935edae0d5f5eb1, 0x7d58af406d02d41b, 0xe3b217e663e96131, 0xd5e969e5c4941557, 0x6523d750e885e957, 0x1f7d0e74b4b09c2e, 0x3d904ac8e08099ab, 0x80d98d5f87916ee7, 0xbe1d7190dd116673, 0x839aeae8b9e96f42, 0xbabdaec850e626c9, 0x1d9e868c1932c080, 0xee72d39fb41f7797, 0xa505a4e7b70c6529, 0xa30908f18ec670b5, 0x642407354f554d99, 0xdb76f51938697eb6, 0x819cbf18f3ad47c0, 0x68614244bf988e17, 0xc1525fc387537498, 0xf2509a3221ad3182, 0x85e87e782dceba29, 0xddd4e5f7c1ef8913, 0x49cac913cf02f543, 0x8a577ffe02acf494, 0x51f3a0274bc9887f, 0x93c663978eee5a88, 0x35e1db5c12ca2db6, 0x371d6d6b4291dba9, 0x365dceb85f86758b, 0x4adc91b8b0f61620, 0x6bb98b5a1af8ce0f, 0x25d179feabdc48be, 0xe9733d847b21cf33, 0x3574a920659e3e36, 0x630d4b85cc7dc462, 0xef1bfbf691c72ce8]
def second : List Nat := opsecond0 ++ opsecond1 ++ opsecond2 ++ opsecond3 ++ opsecond4
end Elkies29.Cert.Stored
