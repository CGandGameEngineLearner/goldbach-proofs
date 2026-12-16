module

public import EHP.Certificates.QuinticDiskData

@[expose] public section
namespace EHP.Certificates.QuinticDisk

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

theorem d10b0039 : Covered 10 534 ⟨0,32,⟨73728,98304⟩,⟨0,24576⟩⟩ :=
  ⟨(.realPart (.imagPart (.imagPart (.angle (.packed 0 0 894976 219136) (.angle (.packed 0 0 901120 208896) (.packed 657592 0 901120 0))) (.angle (.packed 0 0 917504 204800) (.packed 0 0 917504 182272))) (.imagPart (.packed 0 0 927744 169984) (.packed 0 0 952320 157696))) (.imagPart (.imagPart (.angle (.packed 710891 0 835584 192512) (.packed 774332 0 829440 0)) (.angle (.angle (.packed 661760 0 868352 192512) (.packed 717022 0 866304 0)) (.packed 739546 0 854016 0))) (.angle (.imagPart (.angle (.realPart (.packed 0 0 919552 192512) (.packed 702730 0 892928 180224)) (.packed 620825 0 890880 169984)) (.imagPart (.angle (.packed 0 0 917504 180224) (.packed 698609 0 915456 0)) .outside)) (.imagPart (.packed 676102 0 876544 139264) (.imagPart (.packed 723184 0 901120 0) .outside))))), by decide +kernel⟩

theorem d10b0040 : Covered 10 534 ⟨32,64,⟨73728,98304⟩,⟨0,24576⟩⟩ :=
  ⟨(.realPart (.imagPart (.angle (.imagPart (.packed 673973 0 890880 0) (.packed 614626 0 913408 155648)) (.packed 581861 0 876544 122880)) (.angle (.imagPart (.angle (.packed 0 0 944128 159744) (.packed 651466 0 940032 0)) (.angle (.packed 0 0 966656 147456) (.packed 0 0 962560 133120))) (.imagPart (.packed 678082 0 923648 0) (.packed 614642 0 942080 98304)))) (.imagPart (.angle (.packed 729301 0 813056 0) (.packed 802966 0 790528 0)) (.imagPart (.packed 743657 0 827392 0) (.angle (.packed 745698 0 884736 0) (.packed 827561 0 862208 0))))), by decide +kernel⟩

theorem d10b0041 : Covered 10 534 ⟨0,64,⟨49152,98304⟩,⟨24576,49152⟩⟩ :=
  ⟨(.angle (.imagPart (.imagPart (.packed 874681 0 540672 94208) (.angle (.packed 833751 0 638976 110592) (.packed 878764 0 608256 0))) (.realPart (.imagPart (.imagPart (.packed 839911 0 743424 0) (.packed 801030 0 768000 106496)) (.imagPart (.angle (.packed 784644 0 823296 133120) (.packed 860368 0 804864 0)) .outside)) (.imagPart (.angle (.packed 903408 0 694272 0) (.packed 958657 0 663552 0)) (.imagPart (.packed 911616 0 710656 0) .outside)))) (.imagPart (.imagPart (.packed 925794 0 442369 0) (.angle (.packed 915577 0 567296 0) (.packed 948294 0 512017 0))) (.imagPart (.angle (.packed 886952 0 618496 0) (.packed 931955 0 557094 0)) (.angle (.realPart (.packed 841948 0 774144 0) (.packed 979127 0 671757 0)) (.realPart (.packed 911519 0 735235 0) (.packed 1028225 0 604215 0)))))), by decide +kernel⟩

theorem d10b0042 : Covered 10 534 ⟨0,32,⟨49152,73728⟩,⟨49152,98304⟩⟩ :=
  ⟨(.imagPart (.realPart (.realPart (.packed 1073315 0 411648 0) (.angle (.packed 1163404 0 309289 0) (.realPart (.packed 1185886 0 321578 0) (.imagPart (.packed 1241148 0 0 0) (.angle (.packed 1239102 0 0 0) (.packed 1247269 0 0 0)))))) (.angle (.realPart (.imagPart (.angle (.imagPart (.packed 1267796 0 0 0) (.realPart (.packed 1265753 0 262218 0) .outside)) (.packed 1269832 0 0 0)) (.angle (.realPart (.packed 1255533 0 294979 0) .outside) (.packed 1267797 0 0 0))) .outside) (.angle (.packed 1265737 0 0 0) (.packed 1275945 0 0 0)))) (.realPart (.realPart (.angle (.packed 1052853 0 542720 0) (.packed 1085578 0 487432 0)) (.angle (.packed 1145003 0 399399 0) (.angle (.packed 1175665 0 340040 0) (.imagPart (.realPart (.packed 1206328 0 428067 0) (.packed 1247284 0 0 0)) (.packed 1204295 0 325734 0))))) .outside)), by decide +kernel⟩

theorem d10b0043 : Covered 10 534 ⟨32,64,⟨49152,73728⟩,⟨49152,98304⟩⟩ :=
  ⟨(.imagPart (.angle (.imagPart (.packed 1138708 0 0 0) (.angle (.angle (.packed 1140758 0 0 0) (.packed 1144846 0 0 0)) (.packed 1146890 0 0 0))) (.packed 1138688 0 0 0)) (.angle (.realPart (.realPart (.packed 1112149 0 399416 0) (.imagPart (.packed 1214509 0 0 0) (.angle (.packed 1216562 0 0 0) (.packed 1226783 0 0 0)))) .outside) (.imagPart (.packed 1153038 0 0 0) (.angle (.packed 1157143 0 0 0) (.packed 1165320 0 0 0))))), by decide +kernel⟩

theorem d10b0044 : Covered 10 534 ⟨0,64,⟨73728,98304⟩,⟨49152,98304⟩⟩ :=
  ⟨(.imagPart (.realPart (.realPart (.angle (.angle (.packed 1022171 0 604160 0) (.packed 1065133 0 548882 0)) (.angle (.packed 1101946 0 460868 0) (.angle (.packed 1136701 0 415838 0) (.imagPart (.packed 1167382 0 0 0) (.packed 1169444 0 0 0))))) .outside) .outside) .outside), by decide +kernel⟩

theorem d10b0045 : Covered 10 534 ⟨64,128,⟨0,49152⟩,⟨0,98304⟩⟩ :=
  ⟨(.realPart (.imagPart (.angle (.packed 722944 110592 231424 112640) (.realPart (.packed 727040 0 468992 0) (.packed 862208 180224 165888 0))) (.realPart (.angle (.packed 688128 0 534528 0) (.packed 724992 0 454656 0)) (.angle (.angle (.packed 942080 0 282624 0) (.packed 950272 90112 182295 0)) (.realPart (.packed 942080 110592 176161 0) (.packed 1032192 120832 0 0))))) (.realPart (.angle (.packed 4424890580992 43008 0 0) (.imagPart (.packed 4141959872512 163840 0 0) (.packed 1085440 110592 0 0))) (.angle (.packed 4999858040832 0 0 0) (.packed 4647960248320 100352 0 0)))), by decide +kernel⟩

theorem d10b0046 : Covered 10 534 ⟨64,96,⟨49152,98304⟩,⟨0,49152⟩⟩ :=
  ⟨(.imagPart (.realPart (.imagPart (.packed 743468 0 643072 0) (.packed 716907 0 671744 0)) (.realPart (.angle (.packed 921638 0 514048 0) (.packed 950272 0 432158 0)) (.imagPart (.angle (.packed 1067008 0 407577 0) (.packed 1079296 0 288850 0)) (.angle (.packed 1069066 0 428094 0) (.packed 1087488 28672 0 0))))) (.realPart (.imagPart (.angle (.packed 706701 0 763904 0) (.packed 770136 0 727042 0)) (.imagPart (.packed 729256 0 757782 0) (.angle (.packed 741541 0 833536 0) (.packed 809077 0 796697 0)))) (.imagPart (.angle (.packed 970819 0 456797 0) (.realPart (.packed 1001501 0 579639 0) (.angle (.packed 1099781 0 419953 0) (.packed 1110016 0 0 0)))) (.imagPart (.angle (.packed 999501 0 546905 0) (.angle (.packed 1036324 0 524393 0) (.packed 1050646 0 442514 0))) .outside)))), by decide +kernel⟩

theorem d10b0047 : Covered 10 534 ⟨96,128,⟨49152,98304⟩,⟨0,49152⟩⟩ :=
  ⟨(.imagPart (.realPart (.angle (.packed 733196 0 557057 0) (.packed 772096 0 471083 0)) (.imagPart (.angle (.realPart (.packed 1003520 0 481295 0) (.packed 1087488 102400 0 0)) (.packed 1011712 118784 0 0)) (.angle (.realPart (.packed 1015808 0 481343 0) (.packed 1101824 0 0 0)) (.packed 1030144 81920 0 0)))) (.imagPart (.realPart (.angle (.packed 817200 0 679970 0) (.packed 854032 0 614474 0)) (.angle (.realPart (.packed 1028096 0 471153 0) (.packed 1114112 0 0 0)) (.packed 1048576 45056 0 0))) (.realPart (.angle (.packed 817240 0 700481 0) (.packed 866352 0 612468 0)) (.imagPart (.angle (.realPart (.packed 1058827 0 563311 0) (.packed 1142784 0 0 0)) (.packed 1079296 24576 0 0)) .outside)))), by decide +kernel⟩

theorem d10b0048 : Covered 10 534 ⟨64,128,⟨49152,98304⟩,⟨49152,98304⟩⟩ :=
  ⟨(.imagPart (.angle (.packed 1114117 0 0 0) (.packed 1138688 0 0 0)) (.imagPart (.angle (.angle (.packed 1159196 0 0 0) (.packed 1179648 0 0 0)) (.packed 1185792 0 0 0)) .outside)), by decide +kernel⟩

end EHP.Certificates.QuinticDisk
