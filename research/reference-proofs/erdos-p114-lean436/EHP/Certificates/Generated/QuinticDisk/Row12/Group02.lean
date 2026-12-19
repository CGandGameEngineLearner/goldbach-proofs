module

public import EHP.Certificates.QuinticDiskData

@[expose] public section
namespace EHP.Certificates.QuinticDisk

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

theorem d12b0039 : Covered 12 585 ⟨0,64,⟨49152,98304⟩,⟨49152,98304⟩⟩ :=
  ⟨(.imagPart (.angle (.realPart (.imagPart (.angle (.packed 1114248 0 425984 0) (.packed 1136729 0 350228 0)) (.angle (.packed 1093800 0 489472 0) (.packed 1122427 0 411680 0))) (.imagPart (.realPart (.angle (.angle (.packed 1273973 0 270388 0) (.realPart (.packed 1284188 0 346130 0) (.imagPart (.packed 1333311 0 0 0) .outside))) (.imagPart (.packed 1304623 0 0 0) (.angle (.packed 1302577 0 0 0) (.packed 1310743 0 0 0)))) .outside) .outside)) (.imagPart (.angle (.realPart (.imagPart (.packed 1169414 0 254022 0) (.packed 1167383 0 274514 0)) (.packed 1306634 0 0 0)) (.angle (.packed 1171456 26624 0 0) (.packed 1177600 49152 0 0))) (.realPart (.realPart (.packed 1138777 0 376895 0) (.angle (.angle (.packed 1230891 0 372791 0) (.packed 1241108 0 0 0)) (.packed 1247238 0 0 0))) .outside))) (.imagPart (.realPart (.angle (.realPart (.packed 1059040 0 598016 0) .outside) (.realPart (.angle (.packed 1136744 0 555025 0) (.packed 1165364 0 467009 0)) .outside)) .outside) .outside)), by decide +kernel⟩

theorem d12b0040 : Covered 12 585 ⟨64,128,⟨0,49152⟩,⟨0,98304⟩⟩ :=
  ⟨(.imagPart (.realPart (.angle (.packed 776192 0 327680 180224) (.packed 718848 196608 278528 131072)) (.angle (.realPart (.packed 1089536 131072 0 0) (.packed 5120675282944 0 0 0)) (.realPart (.packed 1024000 190464 0 0) (.packed 4785667833856 169984 0 0)))) (.realPart (.realPart (.packed 704512 0 468992 71680) (.angle (.packed 970752 0 299008 0) (.angle (.packed 993280 0 296960 0) (.packed 993280 0 219141 0)))) (.angle (.packed 1132544 71680 0 0) (.realPart (.packed 1114112 135168 0 0) (.packed 1230848 0 0 0))))), by decide +kernel⟩

theorem d12b0041 : Covered 12 585 ⟨64,128,⟨49152,98304⟩,⟨0,49152⟩⟩ :=
  ⟨(.imagPart (.angle (.realPart (.angle (.packed 710729 0 708608 0) (.packed 759825 0 677888 0)) (.imagPart (.packed 1003520 0 399386 0) (.angle (.packed 1013767 0 536582 0) (.packed 1034240 0 466988 0)))) (.realPart (.packed 776192 0 534540 0) (.imagPart (.realPart (.packed 1024000 0 466967 0) (.packed 1103872 112640 0 0)) (.realPart (.packed 1036288 0 430169 0) (.angle (.packed 1130496 0 325746 0) (.packed 1138688 126976 0 0)))))) (.angle (.realPart (.imagPart (.packed 759934 0 755712 0) (.angle (.packed 753817 0 841728 0) (.packed 821347 0 806912 0))) (.angle (.imagPart (.packed 1011756 0 567331 0) (.packed 1007698 0 602171 0)) (.imagPart (.packed 1040392 0 473173 0) (.realPart (.packed 1042473 0 684074 0) (.packed 1132566 0 479356 0))))) (.realPart (.imagPart (.packed 851999 0 653363 0) (.angle (.packed 872505 0 761886 0) (.packed 913430 0 702533 0))) (.imagPart (.realPart (.angle (.packed 1060864 0 596019 0) (.packed 1079296 0 499815 0)) (.angle (.packed 1144832 53248 0 0) (.packed 1157120 92160 0 0))) (.imagPart (.realPart (.angle (.packed 1089536 0 657470 0) (.packed 1110016 0 577644 0)) (.angle (.packed 1169408 34816 0 0) (.packed 1185792 77824 0 0))) .outside))))), by decide +kernel⟩

theorem d12b0042 : Covered 12 585 ⟨64,128,⟨49152,98304⟩,⟨49152,98304⟩⟩ :=
  ⟨(.imagPart (.angle (.imagPart (.packed 1171456 49152 0 0) (.angle (.packed 1183744 24576 0 0) (.packed 1198080 0 0 0))) (.packed 1165312 88064 0 0)) (.imagPart (.angle (.angle (.imagPart (.packed 1202176 0 0 0) (.angle (.packed 1210373 0 0 0) (.packed 1218560 0 0 0))) (.packed 1206272 0 0 0)) (.packed 1210368 0 0 0)) .outside)), by decide +kernel⟩

end EHP.Certificates.QuinticDisk
