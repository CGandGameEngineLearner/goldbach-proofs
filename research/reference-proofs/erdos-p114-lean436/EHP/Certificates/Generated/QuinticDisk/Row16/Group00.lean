module

public import EHP.Certificates.QuinticDiskData

@[expose] public section
namespace EHP.Certificates.QuinticDisk

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

theorem d16b0000 : Covered 16 783 ⟨0,32,⟨-98304,-49152⟩,⟨-98304,-73728⟩⟩ :=
  ⟨(.realPart .outside (.imagPart .outside (.imagPart .outside (.angle (.angle (.realPart (.imagPart .outside (.angle (.packed 0 0 475136 1130496) (.packed 0 79872 475136 1118208))) (.angle (.imagPart (.imagPart (.packed 0 0 456704 1150976) (.packed 0 0 466944 1140736)) (.imagPart (.packed 0 0 481280 1128448) (.packed 0 0 495616 1118208))) (.packed 18432 67584 428032 1103872))) (.imagPart (.packed 26624 124928 403456 1069056) (.packed 22528 118784 421888 1042432))) (.angle (.imagPart (.packed 0 190464 403456 1038336) (.packed 0 182272 421888 1011712)) (.packed 49152 217088 389120 970752)))))), by decide +kernel⟩

theorem d16b0001 : Covered 16 783 ⟨0,32,⟨-98304,-73728⟩,⟨-73728,-61440⟩⟩ :=
  ⟨.outside, by decide +kernel⟩

theorem d16b0002 : Covered 16 783 ⟨0,32,⟨-98304,-86016⟩,⟨-61440,-49152⟩⟩ :=
  ⟨.outside, by decide +kernel⟩

theorem d16b0003 : Covered 16 783 ⟨0,2,⟨-86016,-73728⟩,⟨-61440,-55296⟩⟩ :=
  ⟨(.imagPart .outside (.angle (.realPart (.imagPart .outside (.imagPart .outside (.packed 0 0 430080 1181696))) (.imagPart (.imagPart .outside (.realPart .outside (.packed 0 0 425984 1185792))) (.realPart (.packed 0 0 423936 1181696) (.imagPart (.packed 0 0 434176 1181696) (.packed 0 0 440320 1177600))))) (.packed 30720 47104 374784 1163264))), by decide +kernel⟩

theorem d16b0004 : Covered 16 783 ⟨0,2,⟨-86016,-73728⟩,⟨-55296,-49152⟩⟩ :=
  ⟨(.imagPart (.imagPart .outside (.realPart .outside (.imagPart .outside (.angle (.realPart (.imagPart .outside (.packed 0 0 419840 1183744)) (.imagPart (.realPart .outside (.packed 0 0 421888 1183744)) (.realPart (.packed 0 0 425984 1183744) (.packed 0 0 425984 1181696)))) (.packed 0 57344 401408 1175552))))) (.angle (.realPart (.imagPart (.imagPart (.realPart .outside (.imagPart .outside (.packed 0 0 428032 1183744))) (.realPart (.packed 0 0 425984 1181696) (.imagPart (.packed 0 0 430080 1181696) (.packed 0 0 434176 1177600)))) (.imagPart (.realPart (.packed 0 0 432128 1177600) (.packed 0 0 432128 1173504)) (.realPart (.packed 0 0 440320 1173504) (.packed 0 0 438272 1167360)))) (.imagPart (.imagPart (.realPart (.imagPart (.packed 0 0 423936 1181696) (.packed 0 0 425984 1179648)) (.imagPart (.realPart (.packed 0 0 430080 1181696) (.packed 0 0 428032 1177600)) (.packed 403623 0 425984 1175552))) (.imagPart (.packed 391335 0 419840 1169408) (.packed 413851 0 421888 1167360))) (.imagPart (.imagPart (.packed 428180 0 425984 1163264) (.packed 440462 0 428032 1161216)) (.packed 417945 0 425984 1157120)))) (.imagPart (.packed 36864 53248 382976 1159168) (.packed 34816 51200 393216 1148928)))), by decide +kernel⟩

theorem d16b0005 : Covered 16 783 ⟨2,4,⟨-86016,-73728⟩,⟨-61440,-49152⟩⟩ :=
  ⟨(.imagPart (.realPart .outside (.packed 43008 69632 350208 1163264)) (.realPart (.packed 38912 67584 372736 1159168) (.packed 38912 67584 368640 1142784))), by decide +kernel⟩

theorem d16b0006 : Covered 16 783 ⟨4,8,⟨-86016,-73728⟩,⟨-61440,-49152⟩⟩ :=
  ⟨(.imagPart (.packed 49152 102400 327680 1138688) (.packed 45056 98304 344064 1118208)), by decide +kernel⟩

theorem d16b0007 : Covered 16 783 ⟨8,16,⟨-86016,-73728⟩,⟨-61440,-49152⟩⟩ :=
  ⟨(.imagPart (.packed 53248 147456 321536 1118208) (.packed 47104 141312 335872 1095680)), by decide +kernel⟩

theorem d16b0008 : Covered 16 783 ⟨16,32,⟨-86016,-73728⟩,⟨-61440,-49152⟩⟩ :=
  ⟨(.angle (.packed 59392 188416 307200 1071104) (.packed 69632 243712 307200 1044480)), by decide +kernel⟩

theorem d16b0009 : Covered 16 783 ⟨0,8,⟨-73728,-49152⟩,⟨-73728,-61440⟩⟩ :=
  ⟨(.imagPart (.angle (.realPart (.imagPart .outside (.realPart (.packed 0 0 438272 1165312) (.imagPart (.packed 0 0 448512 1167360) (.packed 0 0 462848 1157120)))) (.angle (.imagPart (.realPart (.imagPart .outside (.packed 0 0 440320 1175552)) (.imagPart (.packed 0 0 425984 1177600) (.packed 0 0 438272 1167360))) (.realPart (.imagPart (.packed 0 0 454656 1165312) (.packed 0 0 466944 1155072)) (.imagPart (.packed 0 0 452608 1157120) (.packed 0 0 466944 1146880)))) (.imagPart (.packed 0 63488 397312 1153024) (.packed 0 61440 417792 1132544)))) (.imagPart (.packed 36864 92160 366592 1122304) (.packed 32768 88064 385024 1099776))) (.realPart (.angle (.imagPart (.realPart (.packed 0 0 462848 1142784) (.imagPart (.packed 0 0 477184 1146880) (.packed 0 0 491520 1136640))) (.realPart (.packed 0 0 493568 1122304) (.packed 0 0 493568 1114112))) (.imagPart (.packed 0 83968 440320 1114112) (.packed 0 79872 466944 1091584))) (.angle (.imagPart (.realPart (.imagPart (.packed 0 0 475136 1138688) (.packed 0 0 491520 1128448)) (.imagPart (.packed 0 0 475136 1130496) (.packed 0 0 491520 1120256))) (.imagPart (.packed 397442 0 479232 1099776) (.packed 428146 0 497664 1087488))) (.imagPart (.packed 0 83968 438272 1099776) (.packed 0 79872 466944 1077248))))), by decide +kernel⟩

theorem d16b0010 : Covered 16 783 ⟨8,16,⟨-73728,-49152⟩,⟨-73728,-61440⟩⟩ :=
  ⟨(.imagPart (.imagPart (.packed 38912 135168 360448 1097728) (.packed 32768 131072 376832 1073152)) (.realPart (.imagPart (.packed 0 124928 430080 1087488) (.packed 0 120832 454656 1064960)) (.imagPart (.packed 0 124928 425984 1075200) (.packed 0 120832 454656 1052672)))), by decide +kernel⟩

theorem d16b0011 : Covered 16 783 ⟨0,8,⟨-73728,-61440⟩,⟨-61440,-49152⟩⟩ :=
  ⟨(.angle (.realPart (.angle (.imagPart (.angle (.realPart (.imagPart (.imagPart (.packed 0 0 436224 1177600) (.packed 0 0 442368 1171456)) (.imagPart (.packed 0 0 450560 1167360) (.packed 0 0 456704 1161216))) (.imagPart (.realPart (.packed 0 0 436224 1171456) (.packed 0 0 436224 1167360)) (.imagPart (.packed 0 0 448512 1159168) (.packed 0 0 456704 1153024)))) (.packed 28672 43008 393216 1142784)) (.imagPart (.imagPart (.packed 395405 0 436224 1138688) (.packed 415873 0 442368 1132544)) (.packed 381075 0 442368 1122304))) (.imagPart (.packed 34816 63488 391168 1138688) (.packed 28672 61440 415744 1116160))) (.imagPart (.angle (.angle (.imagPart (.imagPart (.packed 403606 0 413696 1144832) (.packed 428169 0 419840 1140736)) (.realPart (.packed 376996 0 438272 1144832) (.packed 430227 0 438272 1136640))) (.imagPart (.packed 32768 49152 405504 1136640) (.packed 30720 49152 417792 1126400))) (.packed 34816 63488 389120 1122304)) (.angle (.imagPart (.packed 407706 0 428032 1116160) (.packed 450690 0 444416 1105920)) (.packed 28672 61440 413696 1101824)))) (.imagPart (.realPart (.packed 0 94208 387072 1128448) (.packed 38912 94208 385024 1112064)) (.realPart (.packed 0 90112 409600 1105920) (.packed 32768 90112 409600 1091584)))), by decide +kernel⟩

theorem d16b0012 : Covered 16 783 ⟨0,8,⟨-61440,-49152⟩,⟨-61440,-49152⟩⟩ :=
  ⟨(.angle (.realPart (.imagPart (.imagPart (.angle (.packed 426108 0 456704 1112064) (.packed 415879 0 456704 1105920)) (.packed 419977 0 466944 1095680)) (.imagPart (.packed 450681 0 483328 1083392) (.packed 471149 0 501760 1073152))) (.imagPart (.imagPart (.packed 446607 0 452608 1089536) (.packed 475263 0 471040 1079296)) (.packed 446605 0 473088 1056768))) (.imagPart (.realPart (.packed 0 83968 436224 1085440) (.packed 28672 83968 438272 1069056)) (.realPart (.packed 0 79872 468992 1062912) (.packed 415913 79872 473088 1046528)))), by decide +kernel⟩

theorem d16b0013 : Covered 16 783 ⟨8,16,⟨-73728,-49152⟩,⟨-61440,-49152⟩⟩ :=
  ⟨(.imagPart (.imagPart (.packed 40960 135168 354304 1073152) (.realPart (.packed 0 131072 399360 1083392) (.packed 34816 131072 399360 1071104))) (.imagPart (.realPart (.packed 0 126976 425984 1062912) (.packed 30720 126976 425984 1048576)) (.realPart (.packed 0 120832 454656 1040384) (.packed 0 120832 458752 1026048)))), by decide +kernel⟩

theorem d16b0014 : Covered 16 783 ⟨16,32,⟨-73728,-49152⟩,⟨-73728,-49152⟩⟩ :=
  ⟨(.imagPart (.realPart (.angle (.packed 43008 176128 346112 1042432) (.packed 55296 229376 346112 1013760)) (.angle (.imagPart (.packed 0 202752 352256 1050624) (.packed 53248 196608 370688 1028096)) (.packed 59392 229376 335872 997376))) (.realPart (.angle (.imagPart (.packed 0 190464 393216 1021952) (.packed 40960 182272 415744 997376)) (.packed 51200 215040 376832 962560)) (.angle (.imagPart (.packed 47104 190464 393216 1003520) (.packed 43008 182272 419840 978944)) (.imagPart (.packed 0 241664 389120 978944) (.packed 0 233472 415744 954368))))), by decide +kernel⟩

theorem d16b0015 : Covered 16 783 ⟨0,4,⟨-98304,-92160⟩,⟨-49152,-24576⟩⟩ :=
  ⟨.outside, by decide +kernel⟩

theorem d16b0016 : Covered 16 783 ⟨0,2,⟨-92160,-86016⟩,⟨-49152,-36864⟩⟩ :=
  ⟨(.realPart .outside (.imagPart .outside (.realPart .outside (.imagPart .outside (.angle (.realPart (.imagPart .outside (.imagPart (.packed 450743 0 395264 1169408) (.packed 460978 0 397312 1169408))) (.imagPart (.imagPart (.packed 465078 0 391168 1167360) (.packed 473265 0 393216 1167360)) (.packed 456891 0 391168 1165312))) (.packed 45056 59392 376832 1161216)))))), by decide +kernel⟩

theorem d16b0017 : Covered 16 783 ⟨0,2,⟨-92160,-86016⟩,⟨-36864,-24576⟩⟩ :=
  ⟨(.angle (.realPart (.imagPart (.realPart .outside (.imagPart .outside (.imagPart .outside (.packed 481473 0 374784 1155072)))) (.realPart (.imagPart (.imagPart (.realPart .outside (.packed 463044 0 382976 1163264)) (.imagPart (.packed 477365 0 382976 1159168) (.packed 485553 0 382976 1159168))) (.imagPart (.packed 471225 0 382976 1157120) (.packed 487601 0 385024 1153024))) (.imagPart (.imagPart (.packed 497848 0 376832 1153024) (.packed 510129 0 380928 1148928)) (.packed 485567 0 376832 1144832)))) (.imagPart (.imagPart (.realPart .outside (.realPart (.packed 512203 0 366592 1148928) (.packed 542913 0 366592 1142784))) (.imagPart (.packed 524471 0 364544 1136640) (.packed 534705 0 366592 1134592))) (.imagPart (.packed 514237 0 364544 1128448) (.packed 536751 0 370688 1124352)))) (.imagPart (.realPart (.realPart .outside (.packed 43008 57344 352256 1153024)) (.imagPart (.realPart .outside (.packed 495828 61440 362496 1140736)) (.realPart (.packed 45056 59392 366592 1144832) (.packed 532673 0 368640 1134592)))) (.realPart (.imagPart (.packed 45056 59392 360448 1144832) (.packed 45056 59392 366592 1138688)) (.imagPart (.packed 501956 59392 364544 1126400) (.packed 528565 0 370688 1122304))))), by decide +kernel⟩

theorem d16b0018 : Covered 16 783 ⟨2,4,⟨-92160,-86016⟩,⟨-49152,-24576⟩⟩ :=
  ⟨(.realPart (.imagPart .outside (.packed 51200 79872 331776 1142784)) (.imagPart (.realPart (.packed 55296 81920 342016 1146880) (.packed 55296 81920 344064 1128448)) (.realPart (.packed 53248 79872 352256 1136640) (.packed 53248 79872 354304 1118208)))), by decide +kernel⟩

theorem d16b0019 : Covered 16 783 ⟨0,1,⟨-86016,-82944⟩,⟨-49152,-43008⟩⟩ :=
  ⟨(.realPart .outside (.imagPart .outside (.realPart (.imagPart .outside (.imagPart (.realPart .outside (.packed 411830 0 413696 1179648)) (.packed 403640 0 409600 1177600))) (.imagPart (.imagPart (.realPart .outside (.packed 428212 0 409600 1177600)) (.packed 420021 0 405504 1175552)) (.imagPart (.packed 434350 0 407552 1173504) (.packed 444585 0 409600 1171456)))))), by decide +kernel⟩

theorem d16b0020 : Covered 16 783 ⟨0,1,⟨-82944,-79872⟩,⟨-49152,-43008⟩⟩ :=
  ⟨(.realPart (.imagPart (.realPart (.imagPart .outside (.realPart .outside (.imagPart (.packed 0 0 421888 1183744) (.packed 0 0 423936 1181696)))) (.imagPart (.realPart (.imagPart .outside (.realPart .outside (.packed 0 0 421888 1181696))) (.imagPart (.realPart .outside (.packed 409778 0 419840 1181696)) (.packed 415919 0 419840 1179648))) (.imagPart (.packed 409775 0 415744 1177600) (.packed 422056 0 417792 1175552)))) (.realPart (.imagPart (.imagPart (.packed 395441 0 419840 1179648) (.packed 411816 0 419840 1177600)) (.realPart (.packed 0 0 423936 1179648) (.packed 405678 0 423936 1177600))) (.imagPart (.imagPart (.packed 432291 0 417792 1175552) (.packed 438431 0 419840 1173504)) (.packed 424103 0 417792 1171456)))) (.imagPart (.imagPart (.imagPart (.packed 422062 0 401408 1169408) (.packed 432297 0 403456 1167360)) (.packed 407733 0 403456 1165312)) (.imagPart (.packed 434344 0 405504 1163264) (.packed 450719 0 409600 1159168)))), by decide +kernel⟩

theorem d16b0021 : Covered 16 783 ⟨0,1,⟨-86016,-79872⟩,⟨-43008,-36864⟩⟩ :=
  ⟨(.imagPart (.realPart (.imagPart (.realPart (.imagPart .outside (.imagPart (.packed 417980 0 401408 1173504) (.packed 434355 0 403456 1173504))) (.imagPart (.imagPart (.packed 436409 0 397312 1171456) (.packed 448690 0 399360 1171456)) (.imagPart (.packed 456877 0 401408 1169408) (.packed 465065 0 403456 1169408)))) (.imagPart (.imagPart (.packed 446638 0 395264 1165312) (.packed 454825 0 397312 1163264)) (.packed 436402 0 397312 1161216))) (.imagPart (.imagPart (.realPart (.packed 438461 0 395264 1167360) (.packed 475313 0 395264 1161216)) (.packed 463025 0 391168 1157120)) (.imagPart (.packed 477353 0 393216 1155072) (.packed 489634 0 397312 1153024)))) (.imagPart (.imagPart (.packed 454824 0 385024 1144832) (.packed 469153 0 389120 1142784)) (.packed 442543 0 387072 1138688))), by decide +kernel⟩

theorem d16b0022 : Covered 16 783 ⟨1,2,⟨-86016,-79872⟩,⟨-49152,-36864⟩⟩ :=
  ⟨(.realPart (.imagPart (.packed 38912 55296 362496 1163264) (.packed 38912 53248 370688 1153024)) (.imagPart (.packed 40960 55296 362496 1146880) (.realPart (.packed 38912 53248 385024 1148928) (.packed 38912 53248 385024 1140736)))), by decide +kernel⟩

theorem d16b0023 : Covered 16 783 ⟨0,2,⟨-79872,-73728⟩,⟨-49152,-36864⟩⟩ :=
  ⟨(.angle (.realPart (.imagPart (.realPart (.imagPart (.imagPart (.packed 413863 0 411648 1165312) (.packed 432286 0 415744 1163264)) (.imagPart (.packed 444566 0 417792 1161216) (.packed 454800 0 421888 1159168))) (.imagPart (.packed 415921 0 405504 1155072) (.packed 452765 0 413696 1148928))) (.imagPart (.packed 434331 0 403456 1138688) (.packed 456847 0 409600 1134592))) (.imagPart (.imagPart (.packed 471199 0 393216 1132544) (.packed 491668 0 399360 1128448)) (.packed 454824 0 397312 1116160))) (.realPart (.imagPart (.packed 36864 53248 382976 1142784) (.packed 34816 51200 393216 1132544)) (.imagPart (.realPart (.packed 36864 53248 397312 1138688) (.packed 36864 53248 397312 1130496)) (.packed 442544 51200 397312 1116160)))), by decide +kernel⟩

theorem d16b0024 : Covered 16 783 ⟨2,4,⟨-86016,-73728⟩,⟨-49152,-36864⟩⟩ :=
  ⟨(.imagPart (.realPart (.packed 43008 69632 348160 1148928) (.imagPart (.packed 49152 77824 360448 1142784) (.packed 47104 77824 370688 1132544))) (.realPart (.imagPart (.packed 45056 75776 380928 1138688) (.packed 43008 73728 391168 1128448)) (.imagPart (.packed 45056 75776 382976 1122304) (.packed 43008 73728 395264 1112064)))), by decide +kernel⟩

theorem d16b0025 : Covered 16 783 ⟨0,4,⟨-86016,-73728⟩,⟨-36864,-24576⟩⟩ :=
  ⟨(.angle (.imagPart (.angle (.realPart (.imagPart (.imagPart (.imagPart (.packed 499882 0 376832 1138688) (.packed 510116 0 380928 1136640)) (.packed 489647 0 378880 1130496)) (.imagPart (.packed 512162 0 385024 1126400) (.packed 528537 0 391168 1120256))) (.imagPart (.imagPart (.packed 553125 0 376832 1118208) (.packed 567452 0 382976 1114112)) (.packed 542891 0 378880 1103872))) (.imagPart (.imagPart (.realPart (.packed 43008 57344 372736 1134592) (.packed 549034 0 376832 1116160)) (.packed 477367 57344 362496 1103872)) (.imagPart (.packed 503976 0 368640 1099776) (.packed 522398 0 372736 1093632)))) (.imagPart (.imagPart (.packed 528543 0 378880 1087488) (.packed 542871 0 382976 1083392)) (.packed 518308 0 382976 1073152))) (.imagPart (.imagPart (.realPart (.packed 51200 77824 362496 1126400) (.packed 51200 79872 364544 1107968)) (.realPart (.packed 47104 77824 372736 1116160) (.packed 495822 77824 376832 1097728))) (.imagPart (.realPart (.packed 45056 75776 385024 1103872) (.packed 546993 0 389120 1087488)) (.packed 499890 73728 380928 1069056)))), by decide +kernel⟩

theorem d16b0026 : Covered 16 783 ⟨4,8,⟨-98304,-73728⟩,⟨-49152,-24576⟩⟩ :=
  ⟨(.imagPart (.imagPart .outside (.realPart (.packed 57344 106496 311296 1132544) (.realPart (.packed 57344 106496 325632 1128448) (.packed 57344 106496 327680 1112064)))) (.realPart (.imagPart (.realPart (.packed 51200 102400 344064 1138688) (.packed 51200 102400 344064 1124352)) (.realPart (.packed 45056 98304 362496 1118208) (.packed 45056 98304 364544 1101824))) (.imagPart (.imagPart (.packed 59392 112640 344064 1093632) (.packed 55296 110592 354304 1083392)) (.imagPart (.realPart (.packed 53248 108544 380928 1097728) (.packed 53248 108544 385024 1081344)) (.realPart (.packed 49152 106496 393216 1087488) (.packed 532678 106496 399360 1071104)))))), by decide +kernel⟩

theorem d16b0027 : Covered 16 783 ⟨8,16,⟨-98304,-73728⟩,⟨-49152,-24576⟩⟩ :=
  ⟨(.imagPart (.imagPart .outside (.realPart (.packed 63488 153600 303104 1114112) (.packed 65536 153600 307200 1087488))) (.realPart (.imagPart (.packed 55296 147456 319488 1093632) (.realPart (.packed 49152 143360 354304 1099776) (.packed 49152 143360 354304 1085440))) (.imagPart (.realPart (.packed 57344 149504 335872 1091584) (.packed 59392 149504 339968 1075200)) (.realPart (.packed 51200 143360 356352 1069056) (.packed 51200 143360 360448 1054720))))), by decide +kernel⟩

theorem d16b0028 : Covered 16 783 ⟨0,2,⟨-98304,-86016⟩,⟨-24576,0⟩⟩ :=
  ⟨(.angle (.imagPart (.imagPart .outside (.realPart (.imagPart (.realPart .outside (.packed 616634 0 350208 1114112)) (.realPart (.packed 544968 0 352256 1126400) (.packed 630961 0 356352 1107968))) (.packed 657600 0 337920 1069056))) (.realPart (.imagPart (.imagPart (.packed 567483 0 350208 1099776) (.packed 583856 0 354304 1093632)) (.realPart (.packed 553155 0 360448 1105920) (.packed 635054 0 362496 1087488))) (.imagPart (.packed 680112 0 348160 1058816) (.packed 698531 0 358400 1048576)))) (.imagPart (.imagPart .outside (.realPart (.realPart (.imagPart .outside (.packed 532687 61440 352256 1124352)) (.packed 2277297401856 57344 342016 1107968)) (.packed 649414 0 337920 1067008))) (.realPart (.imagPart (.imagPart (.packed 557249 0 348160 1097728) (.packed 575670 0 354304 1091584)) (.packed 538827 55296 350208 1081344)) (.realPart (.packed 2483464212480 51200 337920 1067008) (.packed 688332 0 337920 1048576))))), by decide +kernel⟩

theorem d16b0029 : Covered 16 783 ⟨2,4,⟨-98304,-86016⟩,⟨-24576,0⟩⟩ :=
  ⟨(.imagPart (.imagPart .outside (.realPart (.realPart (.realPart (.packed 57344 83968 342016 1132544) (.packed 57344 83968 344064 1124352)) (.imagPart (.packed 583892 0 348160 1110016) (.packed 604360 0 354304 1103872))) (.packed 624857 83968 337920 1064960))) (.realPart (.imagPart (.realPart (.realPart (.packed 55296 81920 352256 1122304) (.packed 55296 81920 354304 1114112)) (.packed 565471 81920 350208 1093632)) (.imagPart (.packed 567489 0 358400 1083392) (.packed 583863 0 362496 1079296))) (.imagPart (.packed 657606 0 348160 1054720) (.packed 680119 0 356352 1044480)))), by decide +kernel⟩

end EHP.Certificates.QuinticDisk
