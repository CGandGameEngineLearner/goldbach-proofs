module

public import EHP.Certificates.QuinticDiskData

@[expose] public section
namespace EHP.Certificates.QuinticDisk

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

theorem d04b0122 : Covered 4 335 ⟨96,128,⟨49152,73728⟩,⟨0,49152⟩⟩ :=
  ⟨(.realPart (.imagPart (.imagPart (.realPart (.packed 600142 0 460896 0) (.packed 753696 0 0 0)) (.realPart (.angle (.packed 614492 0 567356 0) (.packed 659514 0 501859 0)) (.imagPart (.packed 776232 0 0 0) (.angle (.packed 788522 0 0 0) (.packed 813074 0 0 0))))) (.imagPart (.realPart (.angle (.packed 608373 0 581708 0) (.packed 665678 0 503931 0)) (.angle (.realPart (.packed 776256 0 438407 0) (.packed 839727 0 0 0)) (.packed 806948 0 0 0))) (.realPart (.angle (.packed 600207 0 598107 0) (.angle (.packed 677979 0 573545 0) (.packed 702538 0 528515 0))) (.angle (.realPart (.packed 780370 0 440478 0) (.packed 845888 0 0 0)) (.packed 817203 0 0 0))))) (.imagPart (.packed 851992 0 0 0) (.packed 864319 0 0 0))), by decide +kernel⟩

theorem d04b0123 : Covered 4 335 ⟨96,112,⟨73728,98304⟩,⟨0,24576⟩⟩ :=
  ⟨(.imagPart (.realPart (.imagPart (.angle (.packed 602270 0 655438 0) (.packed 649347 0 624738 0)) (.angle (.packed 585914 0 673881 0) (.packed 647319 0 641134 0))) (.imagPart (.realPart (.angle (.packed 788574 0 555126 0) (.packed 811086 0 489625 0)) (.packed 852048 0 0 0)) (.realPart (.angle (.packed 792687 0 573569 0) (.packed 817245 0 499881 0)) (.imagPart (.packed 874578 0 0 0) (.packed 876634 0 0 0))))) (.realPart (.imagPart (.imagPart (.angle (.packed 639148 0 710745 0) (.packed 686226 0 680044 0)) (.angle (.packed 635064 0 718941 0) (.packed 686235 0 688241 0))) (.imagPart (.angle (.packed 626885 0 729186 0) (.packed 686244 0 696438 0)) .outside)) (.imagPart (.realPart (.angle (.packed 794751 0 592012 0) (.packed 823404 0 508088 0)) (.imagPart (.angle (.packed 882780 0 0 0) (.packed 903245 0 0 0)) (.imagPart (.packed 890978 0 0 0) (.packed 893029 0 0 0)))) (.imagPart (.realPart (.packed 817285 0 555188 0) (.imagPart (.angle (.packed 897123 0 0 0) (.packed 917588 0 0 0)) .outside)) .outside)))), by decide +kernel⟩

theorem d04b0124 : Covered 4 335 ⟨112,128,⟨73728,98304⟩,⟨0,24576⟩⟩ :=
  ⟨(.imagPart (.imagPart (.realPart (.angle (.packed 684141 0 585849 0) (.packed 712794 0 528536 0)) (.packed 825410 0 0 0)) (.realPart (.imagPart (.packed 710770 0 565403 0) (.packed 712826 0 565412 0)) (.imagPart (.packed 849989 0 0 0) (.packed 854092 0 0 0)))) (.imagPart (.realPart (.imagPart (.angle (.packed 723068 0 641154 0) (.packed 753769 0 592030 0)) (.angle (.packed 725124 0 647304 0) (.packed 757872 0 594087 0))) (.imagPart (.packed 860243 0 0 0) (.angle (.packed 868437 0 0 0) (.packed 888902 0 0 0)))) (.imagPart (.realPart (.angle (.packed 729227 0 653455 0) (.packed 761974 0 596143 0)) (.angle (.packed 872539 0 0 0) (.packed 893004 0 0 0))) .outside))), by decide +kernel⟩

theorem d04b0125 : Covered 4 335 ⟨96,128,⟨73728,98304⟩,⟨24576,49152⟩⟩ :=
  ⟨(.imagPart (.angle (.packed 882777 0 0 0) (.packed 919605 0 0 0)) (.imagPart (.packed 915557 0 0 0) .outside)), by decide +kernel⟩

theorem d04b0126 : Covered 4 335 ⟨64,128,⟨49152,98304⟩,⟨49152,98304⟩⟩ :=
  ⟨(.imagPart (.packed 974983 0 0 0) (.imagPart (.packed 1020041 0 0 0) .outside)), by decide +kernel⟩

end EHP.Certificates.QuinticDisk
