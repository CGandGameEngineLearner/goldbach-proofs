module

public import EHP.Certificates.QuinticDiskData

@[expose] public section
namespace EHP.Certificates.QuinticDisk

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

theorem d01b0323 : Covered 1 136 ⟨120,128,⟨92160,98304⟩,⟨0,12288⟩⟩ :=
  ⟨(.imagPart (.realPart (.realPart (.angle (.imagPart (.angle (.packed 547046 0 618680 0) (.packed 583891 0 600258 0)) (.angle (.packed 545004 0 622778 0) (.packed 585943 0 604357 0))) (.imagPart (.angle (.packed 608455 0 575695 0) (.packed 626877 0 538850 0)) (.angle (.packed 610506 0 579793 0) (.packed 630976 0 540901 0)))) (.imagPart (.imagPart (.packed 657591 0 0 0) (.packed 659641 0 0 0)) (.imagPart (.packed 659642 0 0 0) (.angle (.packed 663737 0 0 0) (.packed 690346 0 0 0))))) (.packed 690353 0 0 0)) .outside), by decide +kernel⟩

theorem d01b0324 : Covered 1 136 ⟨112,128,⟨86016,98304⟩,⟨12288,24576⟩⟩ :=
  ⟨(.imagPart (.packed 704689 0 0 0) (.packed 710847 0 0 0)), by decide +kernel⟩

theorem d01b0325 : Covered 1 136 ⟨96,128,⟨73728,98304⟩,⟨24576,49152⟩⟩ :=
  ⟨(.imagPart (.packed 745653 0 0 0) (.packed 739545 0 0 0)), by decide +kernel⟩

theorem d01b0326 : Covered 1 136 ⟨64,128,⟨49152,98304⟩,⟨49152,98304⟩⟩ :=
  ⟨(.imagPart (.packed 884935 0 0 0) (.imagPart (.packed 942268 0 0 0) .outside)), by decide +kernel⟩

end EHP.Certificates.QuinticDisk
