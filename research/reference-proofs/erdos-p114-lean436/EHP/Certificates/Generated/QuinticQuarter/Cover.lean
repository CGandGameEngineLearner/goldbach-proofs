module

public import EHP.Certificates.Generated.QuinticQuarter.Row000
public import EHP.Certificates.Generated.QuinticQuarter.Row001
public import EHP.Certificates.Generated.QuinticQuarter.Row002
public import EHP.Certificates.Generated.QuinticQuarter.Row003
public import EHP.Certificates.Generated.QuinticQuarter.Row004
public import EHP.Certificates.Generated.QuinticQuarter.Row005
public import EHP.Certificates.Generated.QuinticQuarter.Row006
public import EHP.Certificates.Generated.QuinticQuarter.Row007
public import EHP.Certificates.Generated.QuinticQuarter.Row008
public import EHP.Certificates.Generated.QuinticQuarter.Row009
public import EHP.Certificates.Generated.QuinticQuarter.Row010
public import EHP.Certificates.Generated.QuinticQuarter.Row011
public import EHP.Certificates.Generated.QuinticQuarter.Row012
public import EHP.Certificates.Generated.QuinticQuarter.Row013
public import EHP.Certificates.Generated.QuinticQuarter.Row014
public import EHP.Certificates.Generated.QuinticQuarter.Row015
public import EHP.Certificates.Generated.QuinticQuarter.Row016
public import EHP.Certificates.Generated.QuinticQuarter.Row017
public import EHP.Certificates.Generated.QuinticQuarter.Row018
public import EHP.Certificates.Generated.QuinticQuarter.Row019
public import EHP.Certificates.Generated.QuinticQuarter.Row020
public import EHP.Certificates.Generated.QuinticQuarter.Row021
public import EHP.Certificates.Generated.QuinticQuarter.Row022
public import EHP.Certificates.Generated.QuinticQuarter.Row023
public import EHP.Certificates.Generated.QuinticQuarter.Row024
public import EHP.Certificates.Generated.QuinticQuarter.Row025
public import EHP.Certificates.Generated.QuinticQuarter.Row026
public import EHP.Certificates.Generated.QuinticQuarter.Row027
public import EHP.Certificates.Generated.QuinticQuarter.Row028
public import EHP.Certificates.Generated.QuinticQuarter.Row029
public import EHP.Certificates.Generated.QuinticQuarter.Row030
public import EHP.Certificates.Generated.QuinticQuarter.Row031
public import EHP.Certificates.Generated.QuinticQuarter.Row032
public import EHP.Certificates.Generated.QuinticQuarter.Row033
public import EHP.Certificates.Generated.QuinticQuarter.Row034
public import EHP.Certificates.Generated.QuinticQuarter.Row035
public import EHP.Certificates.Generated.QuinticQuarter.Row036
public import EHP.Certificates.Generated.QuinticQuarter.Row037
public import EHP.Certificates.Generated.QuinticQuarter.Row038
public import EHP.Certificates.Generated.QuinticQuarter.Row039
public import EHP.Certificates.Generated.QuinticQuarter.Row040
public import EHP.Certificates.Generated.QuinticQuarter.Row041
public import EHP.Certificates.Generated.QuinticQuarter.Row042
public import EHP.Certificates.Generated.QuinticQuarter.Row043
public import EHP.Certificates.Generated.QuinticQuarter.Row044
public import EHP.Certificates.Generated.QuinticQuarter.Row045
public import EHP.Certificates.Generated.QuinticQuarter.Row046
public import EHP.Certificates.Generated.QuinticQuarter.Row047
public import EHP.Certificates.Generated.QuinticQuarter.Row048
public import EHP.Certificates.Generated.QuinticQuarter.Row049
public import EHP.Certificates.Generated.QuinticQuarter.Row050
public import EHP.Certificates.Generated.QuinticQuarter.Row051
public import EHP.Certificates.Generated.QuinticQuarter.Row052
public import EHP.Certificates.Generated.QuinticQuarter.Row053
public import EHP.Certificates.Generated.QuinticQuarter.Row054
public import EHP.Certificates.Generated.QuinticQuarter.Row055
public import EHP.Certificates.Generated.QuinticQuarter.Row056
public import EHP.Certificates.Generated.QuinticQuarter.Row057
public import EHP.Certificates.Generated.QuinticQuarter.Row058
public import EHP.Certificates.Generated.QuinticQuarter.Row059
public import EHP.Certificates.Generated.QuinticQuarter.Row060
public import EHP.Certificates.Generated.QuinticQuarter.Row061
public import EHP.Certificates.Generated.QuinticQuarter.Row062
public import EHP.Certificates.Generated.QuinticQuarter.Row063

@[expose] public section
namespace EHP.Certificates.QuinticQuarter

def units : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 45
  | 4 => 98
  | 5 => 143
  | 6 => 184
  | 7 => 220
  | 8 => 264
  | 9 => 352
  | 10 => 438
  | 11 => 489
  | 12 => 533
  | 13 => 571
  | 14 => 609
  | 15 => 642
  | 16 => 671
  | 17 => 697
  | 18 => 722
  | 19 => 746
  | 20 => 767
  | 21 => 792
  | 22 => 811
  | 23 => 830
  | 24 => 849
  | 25 => 866
  | 26 => 884
  | 27 => 900
  | 28 => 914
  | 29 => 929
  | 30 => 943
  | 31 => 956
  | 32 => 970
  | 33 => 981
  | 34 => 991
  | 35 => 1004
  | 36 => 1014
  | 37 => 1023
  | 38 => 1030
  | 39 => 1041
  | 40 => 1050
  | 41 => 1057
  | 42 => 1063
  | 43 => 1072
  | 44 => 1078
  | 45 => 1085
  | 46 => 1089
  | 47 => 1096
  | 48 => 1102
  | 49 => 1106
  | 50 => 1112
  | 51 => 1115
  | 52 => 1119
  | 53 => 1122
  | 54 => 1125
  | 55 => 1128
  | 56 => 1131
  | 57 => 1134
  | 58 => 1136
  | 59 => 1138
  | 60 => 1139
  | 61 => 1140
  | 62 => 1141
  | 63 => 1141
  | _ => 0

set_option maxHeartbeats 3000000 in
theorem all_rows (i : ℕ) (hi : i < 64) : Row i (units i) := by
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
theorem total_units : ∑ i ∈ Finset.range 64, units i = 52538 := by
  decide +kernel

end EHP.Certificates.QuinticQuarter
