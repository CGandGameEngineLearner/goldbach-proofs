module

public import EHP.Certificates.QuinticDiskData

@[expose] public section
namespace EHP.Certificates.QuinticDisk

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

theorem d05b0098 : Covered 5 380 ⟨64,96,⟨86016,98304⟩,⟨24576,49152⟩⟩ :=
  ⟨(.imagPart (.angle (.realPart (.realPart (.packed 858265 0 569462 0) (.angle (.packed 929917 0 522370 0) (.angle (.packed 954470 0 497808 0) (.packed 964701 0 428211 0)))) (.imagPart (.packed 999527 0 0 0) .outside)) (.angle (.imagPart (.angle (.realPart (.packed 933974 0 420023 0) (.packed 1038398 0 0 0)) (.packed 944207 0 0 0)) (.angle (.realPart (.packed 936030 0 446644 0) .outside) (.imagPart (.packed 952400 0 0 0) (.packed 954452 0 0 0)))) (.imagPart (.packed 950347 0 0 0) (.packed 952402 0 0 0)))) .outside), by decide +kernel⟩

theorem d05b0099 : Covered 5 380 ⟨96,128,⟨49152,73728⟩,⟨0,49152⟩⟩ :=
  ⟨(.realPart (.imagPart (.realPart (.angle (.packed 610378 0 567328 0) (.packed 657445 0 503879 0)) (.imagPart (.angle (.packed 798725 0 0 0) (.packed 817152 0 0 0)) (.angle (.packed 806936 0 370815 0) (.packed 827392 0 0 0)))) (.realPart (.angle (.angle (.packed 602235 0 634924 0) (.packed 641121 0 606270 0)) (.angle (.packed 671819 0 571475 0) (.packed 698425 0 526446 0))) (.angle (.realPart (.packed 776262 0 456828 0) (.imagPart (.packed 870428 0 0 0) (.packed 876588 0 0 0))) (.imagPart (.packed 837648 0 0 0) (.packed 847904 0 0 0))))) (.imagPart (.packed 880644 0 0 0) (.packed 892970 0 0 0))), by decide +kernel⟩

theorem d05b0100 : Covered 5 380 ⟨96,112,⟨73728,98304⟩,⟨0,24576⟩⟩ :=
  ⟨(.imagPart (.realPart (.imagPart (.packed 665728 0 667721 0) (.packed 659607 0 682070 0)) (.realPart (.angle (.packed 784487 0 569454 0) (.packed 811091 0 501907 0)) (.imagPart (.angle (.packed 886840 0 508031 0) (.packed 903210 0 0 0)) (.angle (.packed 892999 0 520333 0) (.packed 911416 0 0 0))))) (.realPart (.imagPart (.packed 649390 0 696419 0) (.angle (.packed 653498 0 753748 0) (.packed 708762 0 723048 0))) (.imagPart (.realPart (.packed 829551 0 592013 0) (.angle (.packed 899158 0 536729 0) (.angle (.packed 919620 0 0 0) (.packed 929852 0 0 0)))) (.realPart (.packed 831616 0 604314 0) (.angle (.packed 903269 0 553125 0) (.angle (.packed 927825 0 520373 0) (.packed 938057 0 0 0))))))), by decide +kernel⟩

theorem d05b0101 : Covered 5 380 ⟨112,128,⟨73728,98304⟩,⟨0,24576⟩⟩ :=
  ⟨(.imagPart (.realPart (.imagPart (.packed 727127 0 600180 0) (.packed 731240 0 604294 0)) (.imagPart (.imagPart (.packed 870437 0 0 0) (.packed 874540 0 0 0)) (.imagPart (.angle (.packed 884784 0 0 0) (.packed 899107 0 0 0)) (.angle (.packed 888886 0 0 0) (.packed 905257 0 0 0))))) (.realPart (.imagPart (.packed 737400 0 608408 0) (.angle (.packed 749697 0 684159 0) (.packed 782444 0 635035 0))) (.imagPart (.angle (.realPart (.packed 880711 0 549028 0) (.packed 935991 0 0 0)) (.packed 899128 0 0 0)) (.imagPart (.angle (.realPart (.packed 903242 0 606361 0) (.packed 956474 0 0 0)) (.packed 921659 0 0 0)) .outside)))), by decide +kernel⟩

theorem d05b0102 : Covered 5 380 ⟨96,128,⟨73728,98304⟩,⟨24576,49152⟩⟩ :=
  ⟨(.imagPart (.imagPart (.packed 929845 0 0 0) (.packed 936005 0 0 0)) (.imagPart (.angle (.packed 952395 0 0 0) (.packed 983084 0 0 0)) .outside)), by decide +kernel⟩

theorem d05b0103 : Covered 5 380 ⟨64,128,⟨49152,98304⟩,⟨49152,98304⟩⟩ :=
  ⟨(.imagPart (.angle (.packed 1013852 0 0 0) (.packed 1056768 0 0 0)) (.imagPart (.packed 1040506 0 0 0) .outside)), by decide +kernel⟩

end EHP.Certificates.QuinticDisk
