module

public import EHP.Certificates.Generated.QuinticDisk.Row00
public import EHP.Certificates.Generated.QuinticDisk.Row01
public import EHP.Certificates.Generated.QuinticDisk.Row02
public import EHP.Certificates.Generated.QuinticDisk.Row03
public import EHP.Certificates.Generated.QuinticDisk.Row04
public import EHP.Certificates.Generated.QuinticDisk.Row05
public import EHP.Certificates.Generated.QuinticDisk.Row06
public import EHP.Certificates.Generated.QuinticDisk.Row07
public import EHP.Certificates.Generated.QuinticDisk.Row08
public import EHP.Certificates.Generated.QuinticDisk.Row09
public import EHP.Certificates.Generated.QuinticDisk.Row10
public import EHP.Certificates.Generated.QuinticDisk.Row11
public import EHP.Certificates.Generated.QuinticDisk.Row12
public import EHP.Certificates.Generated.QuinticDisk.Row13
public import EHP.Certificates.Generated.QuinticDisk.Row14
public import EHP.Certificates.Generated.QuinticDisk.Row15
public import EHP.Certificates.Generated.QuinticDisk.Row16
public import EHP.Certificates.Generated.QuinticDisk.Row17
public import EHP.Certificates.Generated.QuinticDisk.Row18
public import EHP.Certificates.Generated.QuinticDisk.Row19
public import EHP.Certificates.Generated.QuinticDisk.Row20
public import EHP.Certificates.Generated.QuinticDisk.Row21
public import EHP.Certificates.Generated.QuinticDisk.Row22
public import EHP.Certificates.Generated.QuinticDisk.Row23
public import EHP.Certificates.Generated.QuinticDisk.Row24
public import EHP.Certificates.Generated.QuinticDisk.Row25
public import EHP.Certificates.Generated.QuinticDisk.Row26
public import EHP.Certificates.Generated.QuinticDisk.Row27
public import EHP.Certificates.Generated.QuinticDisk.Row28
public import EHP.Certificates.Generated.QuinticDisk.Row29
public import EHP.Certificates.Generated.QuinticDisk.Row30
public import EHP.Certificates.Generated.QuinticDisk.Row31

@[expose] public section
namespace EHP.Certificates.QuinticDisk

def units : ℕ → ℕ
  | 0 => 0
  | 1 => 136
  | 2 => 226
  | 3 => 284
  | 4 => 335
  | 5 => 380
  | 6 => 412
  | 7 => 450
  | 8 => 482
  | 9 => 514
  | 10 => 534
  | 11 => 565
  | 12 => 585
  | 13 => 604
  | 14 => 623
  | 15 => 674
  | 16 => 783
  | 17 => 834
  | 18 => 879
  | 19 => 904
  | 20 => 936
  | 21 => 962
  | 22 => 981
  | 23 => 994
  | 24 => 1007
  | 25 => 1026
  | 26 => 1039
  | 27 => 1039
  | 28 => 1052
  | 29 => 1058
  | 30 => 1064
  | 31 => 1071
  | _ => 0

set_option maxHeartbeats 3000000 in
theorem all_rows (i : ℕ) (hi : i < 32) : Covered i (units i) root := by
  interval_cases i
  · exact row00
  · exact row01
  · exact row02
  · exact row03
  · exact row04
  · exact row05
  · exact row06
  · exact row07
  · exact row08
  · exact row09
  · exact row10
  · exact row11
  · exact row12
  · exact row13
  · exact row14
  · exact row15
  · exact row16
  · exact row17
  · exact row18
  · exact row19
  · exact row20
  · exact row21
  · exact row22
  · exact row23
  · exact row24
  · exact row25
  · exact row26
  · exact row27
  · exact row28
  · exact row29
  · exact row30
  · exact row31

set_option maxRecDepth 4096 in
theorem total_units : ∑ i ∈ Finset.range 64, units (i/2) = 44866 := by
  decide +kernel

end EHP.Certificates.QuinticDisk
