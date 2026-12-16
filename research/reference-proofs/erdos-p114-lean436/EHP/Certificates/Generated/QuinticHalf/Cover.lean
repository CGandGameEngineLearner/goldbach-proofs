module

public import EHP.Certificates.Generated.QuinticHalf.Row000
public import EHP.Certificates.Generated.QuinticHalf.Row001
public import EHP.Certificates.Generated.QuinticHalf.Row002
public import EHP.Certificates.Generated.QuinticHalf.Row003
public import EHP.Certificates.Generated.QuinticHalf.Row004
public import EHP.Certificates.Generated.QuinticHalf.Row005
public import EHP.Certificates.Generated.QuinticHalf.Row006
public import EHP.Certificates.Generated.QuinticHalf.Row007
public import EHP.Certificates.Generated.QuinticHalf.Row008
public import EHP.Certificates.Generated.QuinticHalf.Row009
public import EHP.Certificates.Generated.QuinticHalf.Row010
public import EHP.Certificates.Generated.QuinticHalf.Row011
public import EHP.Certificates.Generated.QuinticHalf.Row012
public import EHP.Certificates.Generated.QuinticHalf.Row013
public import EHP.Certificates.Generated.QuinticHalf.Row014
public import EHP.Certificates.Generated.QuinticHalf.Row015
public import EHP.Certificates.Generated.QuinticHalf.Row016
public import EHP.Certificates.Generated.QuinticHalf.Row017
public import EHP.Certificates.Generated.QuinticHalf.Row018
public import EHP.Certificates.Generated.QuinticHalf.Row019
public import EHP.Certificates.Generated.QuinticHalf.Row020
public import EHP.Certificates.Generated.QuinticHalf.Row021
public import EHP.Certificates.Generated.QuinticHalf.Row022
public import EHP.Certificates.Generated.QuinticHalf.Row023
public import EHP.Certificates.Generated.QuinticHalf.Row024
public import EHP.Certificates.Generated.QuinticHalf.Row025
public import EHP.Certificates.Generated.QuinticHalf.Row026
public import EHP.Certificates.Generated.QuinticHalf.Row027
public import EHP.Certificates.Generated.QuinticHalf.Row028
public import EHP.Certificates.Generated.QuinticHalf.Row029
public import EHP.Certificates.Generated.QuinticHalf.Row030
public import EHP.Certificates.Generated.QuinticHalf.Row031
public import EHP.Certificates.Generated.QuinticHalf.Row032
public import EHP.Certificates.Generated.QuinticHalf.Row033
public import EHP.Certificates.Generated.QuinticHalf.Row034
public import EHP.Certificates.Generated.QuinticHalf.Row035
public import EHP.Certificates.Generated.QuinticHalf.Row036
public import EHP.Certificates.Generated.QuinticHalf.Row037
public import EHP.Certificates.Generated.QuinticHalf.Row038
public import EHP.Certificates.Generated.QuinticHalf.Row039
public import EHP.Certificates.Generated.QuinticHalf.Row040
public import EHP.Certificates.Generated.QuinticHalf.Row041
public import EHP.Certificates.Generated.QuinticHalf.Row042
public import EHP.Certificates.Generated.QuinticHalf.Row043
public import EHP.Certificates.Generated.QuinticHalf.Row044
public import EHP.Certificates.Generated.QuinticHalf.Row045
public import EHP.Certificates.Generated.QuinticHalf.Row046
public import EHP.Certificates.Generated.QuinticHalf.Row047
public import EHP.Certificates.Generated.QuinticHalf.Row048
public import EHP.Certificates.Generated.QuinticHalf.Row049
public import EHP.Certificates.Generated.QuinticHalf.Row050
public import EHP.Certificates.Generated.QuinticHalf.Row051
public import EHP.Certificates.Generated.QuinticHalf.Row052
public import EHP.Certificates.Generated.QuinticHalf.Row053
public import EHP.Certificates.Generated.QuinticHalf.Row054
public import EHP.Certificates.Generated.QuinticHalf.Row055
public import EHP.Certificates.Generated.QuinticHalf.Row056
public import EHP.Certificates.Generated.QuinticHalf.Row057
public import EHP.Certificates.Generated.QuinticHalf.Row058
public import EHP.Certificates.Generated.QuinticHalf.Row059
public import EHP.Certificates.Generated.QuinticHalf.Row060
public import EHP.Certificates.Generated.QuinticHalf.Row061
public import EHP.Certificates.Generated.QuinticHalf.Row062
public import EHP.Certificates.Generated.QuinticHalf.Row063

@[expose] public section
namespace EHP.Certificates.QuinticHalf

def units : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 39
  | 4 => 109
  | 5 => 224
  | 6 => 284
  | 7 => 334
  | 8 => 369
  | 9 => 399
  | 10 => 429
  | 11 => 454
  | 12 => 474
  | 13 => 489
  | 14 => 514
  | 15 => 529
  | 16 => 579
  | 17 => 609
  | 18 => 644
  | 19 => 684
  | 20 => 739
  | 21 => 779
  | 22 => 804
  | 23 => 834
  | 24 => 854
  | 25 => 874
  | 26 => 894
  | 27 => 909
  | 28 => 929
  | 29 => 949
  | 30 => 959
  | 31 => 974
  | 32 => 989
  | 33 => 999
  | 34 => 1014
  | 35 => 1019
  | 36 => 1034
  | 37 => 1039
  | 38 => 1049
  | 39 => 1054
  | 40 => 1064
  | 41 => 1069
  | 42 => 1079
  | 43 => 1084
  | 44 => 1094
  | 45 => 1094
  | 46 => 1099
  | 47 => 1114
  | 48 => 1119
  | 49 => 1119
  | 50 => 1124
  | 51 => 1134
  | 52 => 1134
  | 53 => 1134
  | 54 => 1134
  | 55 => 1144
  | 56 => 1149
  | 57 => 1149
  | 58 => 1149
  | 59 => 1149
  | 60 => 1149
  | 61 => 1149
  | 62 => 1149
  | 63 => 1149
  | _ => 0

set_option maxHeartbeats 3000000 in
theorem all_rows (i : ℕ) (hi : i < 64) : Covered i (units i) root := by
  interval_cases i
  · exact row000
  · exact row001
  · exact row002
  · exact row003
  · exact row004
  · exact row005
  · exact row006
  · exact row007
  · exact row008
  · exact row009
  · exact row010
  · exact row011
  · exact row012
  · exact row013
  · exact row014
  · exact row015
  · exact row016
  · exact row017
  · exact row018
  · exact row019
  · exact row020
  · exact row021
  · exact row022
  · exact row023
  · exact row024
  · exact row025
  · exact row026
  · exact row027
  · exact row028
  · exact row029
  · exact row030
  · exact row031
  · exact row032
  · exact row033
  · exact row034
  · exact row035
  · exact row036
  · exact row037
  · exact row038
  · exact row039
  · exact row040
  · exact row041
  · exact row042
  · exact row043
  · exact row044
  · exact row045
  · exact row046
  · exact row047
  · exact row048
  · exact row049
  · exact row050
  · exact row051
  · exact row052
  · exact row053
  · exact row054
  · exact row055
  · exact row056
  · exact row057
  · exact row058
  · exact row059
  · exact row060
  · exact row061
  · exact row062
  · exact row063

set_option maxRecDepth 4096 in
theorem total_units : ∑ i ∈ Finset.range 64, units i = 52789 := by
  decide +kernel

end EHP.Certificates.QuinticHalf
