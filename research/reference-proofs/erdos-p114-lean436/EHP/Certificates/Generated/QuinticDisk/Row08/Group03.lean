module

public import EHP.Certificates.QuinticDiskData

@[expose] public section
namespace EHP.Certificates.QuinticDisk

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

theorem d08b0055 : Covered 8 482 ⟨32,64,⟨49152,73728⟩,⟨49152,98304⟩⟩ :=
  ⟨(.imagPart (.imagPart (.packed 1097780 0 0 0) (.angle (.packed 1099830 0 0 0) (.packed 1118223 0 0 0))) (.angle (.imagPart (.angle (.angle (.packed 1101878 0 0 0) (.packed 1108013 0 0 0)) (.packed 1112106 0 0 0)) (.angle (.imagPart (.angle (.packed 1110073 0 0 0) (.packed 1116209 0 0 0)) (.angle (.imagPart (.packed 1114171 0 0 0) (.packed 1114174 0 0 0)) (.packed 1114169 0 0 0))) (.packed 1110074 0 0 0))) (.angle (.packed 1103919 0 0 0) (.packed 1114140 0 0 0)))), by decide +kernel⟩

theorem d08b0056 : Covered 8 482 ⟨0,64,⟨73728,98304⟩,⟨49152,98304⟩⟩ :=
  ⟨(.imagPart (.realPart (.realPart (.angle (.angle (.angle (.packed 968932 0 573442 0) (.packed 997580 0 544789 0)) (.angle (.packed 1022132 0 509995 0) (.packed 1042587 0 462917 0))) (.angle (.realPart (.packed 1061007 0 438363 0) (.angle (.packed 1112185 0 385135 0) (.imagPart (.packed 1151044 0 0 0) .outside))) (.imagPart (.angle (.packed 1122360 0 0 0) (.packed 1134632 0 0 0)) (.imagPart (.packed 1128517 0 0 0) .outside)))) .outside) .outside) .outside), by decide +kernel⟩

theorem d08b0057 : Covered 8 482 ⟨64,128,⟨0,49152⟩,⟨0,98304⟩⟩ :=
  ⟨(.realPart (.imagPart (.realPart (.packed 634880 0 307200 116736) (.realPart (.packed 839680 75776 98304 0) (.angle (.packed 964608 96256 0 0) (.packed 917504 153600 0 0)))) (.imagPart (.realPart (.packed 667648 0 389120 0) (.angle (.angle (.packed 929792 0 210960 0) (.packed 933888 110592 0 0)) (.packed 921600 126976 0 0))) (.realPart (.angle (.packed 688148 0 540672 0) (.packed 729088 0 458753 0)) (.angle (.realPart (.packed 921600 0 352274 0) (.packed 1015808 0 0 0)) (.packed 937984 86016 0 0))))) (.imagPart (.realPart (.angle (.packed 4270271758336 0 0 0) (.packed 3943854243840 133120 0 0)) (.angle (.packed 4871025829888 0 0 0) (.angle (.packed 19748286565580013568 0 0 0) (.packed 4493442045952 149504 0 0)))) (.angle (.packed 1067008 0 0 0) (.packed 991232 0 0 0)))), by decide +kernel⟩

theorem d08b0058 : Covered 8 482 ⟨64,96,⟨49152,73728⟩,⟨0,49152⟩⟩ :=
  ⟨(.realPart (.imagPart (.packed 659547 0 569344 0) (.angle (.packed 641160 0 667648 0) (.packed 704594 0 626700 0))) (.imagPart (.realPart (.packed 919575 0 337998 0) (.packed 1019907 0 0 0)) (.angle (.realPart (.packed 925751 0 518183 0) (.imagPart (.packed 1050637 0 0 0) (.packed 1052701 0 0 0))) (.realPart (.packed 954387 0 419932 0) (.packed 1050624 0 0 0))))), by decide +kernel⟩

theorem d08b0059 : Covered 8 482 ⟨64,96,⟨73728,98304⟩,⟨0,49152⟩⟩ :=
  ⟨(.realPart (.imagPart (.imagPart (.angle (.packed 698500 0 727040 0) (.packed 753755 0 688152 0)) (.angle (.packed 678049 0 747526 0) (.packed 747633 0 704548 0))) (.realPart (.angle (.imagPart (.packed 647363 0 866304 0) (.angle (.packed 630994 0 905216 0) (.packed 696493 0 892928 0))) (.angle (.packed 649401 0 847872 0) (.packed 708756 0 829455 0))) (.angle (.packed 745664 0 747547 0) (.packed 829570 0 692289 0)))) (.imagPart (.angle (.realPart (.packed 919649 0 559168 0) (.realPart (.packed 1028166 0 424058 0) (.imagPart (.packed 1097765 0 0 0) (.packed 1099829 0 0 0)))) (.realPart (.packed 956471 0 424073 0) (.packed 1058848 0 0 0))) (.imagPart (.realPart (.angle (.packed 952422 0 634947 0) (.packed 989249 0 542839 0)) (.imagPart (.angle (.angle (.packed 1071163 0 526439 0) (.packed 1085484 0 0 0)) (.packed 1093667 0 0 0)) .outside)) .outside))), by decide +kernel⟩

theorem d08b0060 : Covered 8 482 ⟨96,128,⟨49152,98304⟩,⟨0,49152⟩⟩ :=
  ⟨(.imagPart (.realPart (.imagPart (.packed 731144 0 438336 0) (.angle (.packed 749611 0 571438 0) (.packed 786444 0 487517 0))) (.imagPart (.packed 952320 47104 0 0) (.angle (.packed 976896 14336 0 0) (.packed 993280 0 0 0)))) (.imagPart (.realPart (.angle (.packed 747607 0 587859 0) (.angle (.packed 804907 0 567392 0) (.packed 825371 0 508033 0))) (.angle (.imagPart (.packed 1007621 0 0 0) (.angle (.packed 1017871 0 0 0) (.packed 1030146 0 0 0))) (.packed 1011712 0 0 0))) (.realPart (.realPart (.angle (.packed 741506 0 776244 0) (.packed 806994 0 714846 0)) (.angle (.packed 884819 0 604277 0) (.imagPart (.packed 952348 0 567438 0) (.packed 960554 0 559269 0)))) (.imagPart (.angle (.angle (.realPart (.packed 1024029 0 512137 0) (.packed 1114122 0 0 0)) (.packed 1038351 0 0 0)) (.packed 1044485 0 0 0)) .outside)))), by decide +kernel⟩

theorem d08b0061 : Covered 8 482 ⟨64,128,⟨49152,98304⟩,⟨49152,98304⟩⟩ :=
  ⟨(.imagPart (.angle (.packed 1079329 0 0 0) (.packed 1107968 0 0 0)) (.imagPart (.angle (.packed 1116222 0 0 0) (.packed 1157120 0 0 0)) .outside)), by decide +kernel⟩

end EHP.Certificates.QuinticDisk
