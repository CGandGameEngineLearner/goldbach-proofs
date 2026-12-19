import Conjectures.Goldbach.F8Direct.FixedAutoIntervals
import Conjectures.Goldbach.F8Direct.FixedIntegerLogs23

namespace F8Direct.FixedTrigs
open FixedPoint

def cert1105 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1972464217633104,1972464221573776⟩ 4461

theorem trig1105 : Contains FixedConstants.scale ⟨-77302200919589,-77298152921684⟩
    (Real.cos (1000*Real.log (1105:ℝ))) ∧
    Contains FixedConstants.scale ⟨270652051908648,270653204517843⟩
      (Real.sin (1000*Real.log (1105:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1972464217633104,1972464221573776⟩ cert1105 = true := by decide
  have h := FixedTrigCertificate.sound cert1105 FixedIntegerLogs.log1105 hc
  exact h

def cert1106 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1972718830926554,1972718834867222⟩ 4462

theorem trig1106 : Contains FixedConstants.scale ⟨-260550062646027,-260548477163961⟩
    (Real.cos (1000*Real.log (1106:ℝ))) ∧
    Contains FixedConstants.scale ⟨106497906938648,106502003539376⟩
      (Real.sin (1000*Real.log (1106:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1972718830926554,1972718834867222⟩ cert1106 = true := by decide
  have h := FixedTrigCertificate.sound cert1106 FixedIntegerLogs.log1106 hc
  exact h

def cert1108 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1973227367608180,1973227371548844⟩ 4463

theorem trig1108 : Contains FixedConstants.scale ⟨-42660374379044,-42656362198215⟩
    (Real.cos (1000*Real.log (1108:ℝ))) ∧
    Contains FixedConstants.scale ⟨-278224025906738,-278223370081038⟩
      (Real.sin (1000*Real.log (1108:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1973227367608180,1973227371548844⟩ cert1108 = true := by decide
  have h := FixedTrigCertificate.sound cert1108 FixedIntegerLogs.log1108 hc
  exact h

def cert1109 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1973481292952212,1973481294641076⟩ 4463

theorem trig1109 : Contains FixedConstants.scale ⟨191859354863098,191861262860156⟩
    (Real.cos (1000*Real.log (1109:ℝ))) ∧
    Contains FixedConstants.scale ⟨-205956449264076,-205955125238632⟩
      (Real.sin (1000*Real.log (1109:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1973481292952212,1973481294641076⟩ cert1109 = true := by decide
  have h := FixedTrigCertificate.sound cert1109 FixedIntegerLogs.log1109 hc
  exact h

def cert1111 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1973988454631379,1973988457502443⟩ 4465

theorem trig1111 : Contains FixedConstants.scale ⟨156555593310921,156558690053785⟩
    (Real.cos (1000*Real.log (1111:ℝ))) ∧
    Contains FixedConstants.scale ⟨233917965699757,233919715946071⟩
      (Real.sin (1000*Real.log (1111:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1973988454631379,1973988457502443⟩ cert1111 = true := by decide
  have h := FixedTrigCertificate.sound cert1111 FixedIntegerLogs.log1111 hc
  exact h

def cert1112 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1974241692383296,1974241697449860⟩ 4465

theorem trig1112 : Contains FixedConstants.scale ⟨-85835640856876,-85830436521043⟩
    (Real.cos (1000*Real.log (1112:ℝ))) ∧
    Contains FixedConstants.scale ⟨268067931703076,268069558043786⟩
      (Real.sin (1000*Real.log (1112:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1974241692383296,1974241697449860⟩ cert1112 = true := by decide
  have h := FixedTrigCertificate.sound cert1112 FixedIntegerLogs.log1112 hc
  exact h

def cert1114 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1974747488751696,1974747491566460⟩ 4466

theorem trig1114 : Contains FixedConstants.scale ⟨-241997653022395,-241996087596338⟩
    (Real.cos (1000*Real.log (1114:ℝ))) ∧
    Contains FixedConstants.scale ⟨-143757120656005,-143754112853961⟩
      (Real.sin (1000*Real.log (1114:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1974747488751696,1974747491566460⟩ cert1114 = true := by decide
  have h := FixedTrigCertificate.sound cert1114 FixedIntegerLogs.log1114 hc
  exact h

def cert1115 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1975000045948264,1975000048763032⟩ 4467

theorem trig1115 : Contains FixedConstants.scale ⟨-38584618789896,-38581738845794⟩
    (Real.cos (1000*Real.log (1115:ℝ))) ∧
    Contains FixedConstants.scale ⟨-278818264176242,-278817820827657⟩
      (Real.sin (1000*Real.log (1115:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1975000045948264,1975000048763032⟩ cert1115 = true := by decide
  have h := FixedTrigCertificate.sound cert1115 FixedIntegerLogs.log1115 hc
  exact h

def cert1117 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1975504482088372,1975504483777236⟩ 4468

theorem trig1117 : Contains FixedConstants.scale ⟨280486877986276,280487075826738⟩
    (Real.cos (1000*Real.log (1117:ℝ))) ∧
    Contains FixedConstants.scale ⟨23562197100531,23563944239633⟩
      (Real.sin (1000*Real.log (1117:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1975504482088372,1975504483777236⟩ cert1117 = true := by decide
  have h := FixedTrigCertificate.sound cert1117 FixedIntegerLogs.log1117 hc
  exact h

def cert1118 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1975756360153023,1975756364149987⟩ 4469

theorem trig1118 : Contains FixedConstants.scale ⟨157097541137225,157101832096008⟩
    (Real.cos (1000*Real.log (1118:ℝ))) ∧
    Contains FixedConstants.scale ⟨233553602153758,233556025983180⟩
      (Real.sin (1000*Real.log (1118:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1975756360153023,1975756364149987⟩ cert1118 = true := by decide
  have h := FixedTrigCertificate.sound cert1118 FixedIntegerLogs.log1118 hc
  exact h

def cert1120 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1976259441103470,1976259449547738⟩ 4470

theorem trig1120 : Contains FixedConstants.scale ⟨-261852615881296,-261849387603634⟩
    (Real.cos (1000*Real.log (1120:ℝ))) ∧
    Contains FixedConstants.scale ⟨103253653717235,103262354251790⟩
      (Real.sin (1000*Real.log (1120:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1976259441103470,1976259449547738⟩ cert1120 = true := by decide
  have h := FixedTrigCertificate.sound cert1120 FixedIntegerLogs.log1120 hc
  exact h

def cert1121 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1976510648733404,1976510651548172⟩ 4470

theorem trig1121 : Contains FixedConstants.scale ⟨-244710557642002,-244709046266389⟩
    (Real.cos (1000*Real.log (1121:ℝ))) ∧
    Contains FixedConstants.scale ⟨-139088793179807,-139085795113769⟩
      (Real.sin (1000*Real.log (1121:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1976510648733404,1976510651548172⟩ cert1121 = true := by decide
  have h := FixedTrigCertificate.sound cert1121 FixedIntegerLogs.log1121 hc
  exact h

def cert1123 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1977012387355608,1977012389044472⟩ 4471

theorem trig1123 : Contains FixedConstants.scale ⟨187407634066826,187409532659728⟩
    (Real.cos (1000*Real.log (1123:ℝ))) ∧
    Contains FixedConstants.scale ⟨-210015373928660,-210014086200423⟩
      (Real.sin (1000*Real.log (1123:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1977012387355608,1977012389044472⟩ cert1123 = true := by decide
  have h := FixedTrigCertificate.sound cert1123 FixedIntegerLogs.log1123 hc
  exact h

def cert1124 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1977262920270912,1977262924211576⟩ 4472

theorem trig1124 : Contains FixedConstants.scale ⟨281152585705822,281152830589305⟩
    (Real.cos (1000*Real.log (1124:ℝ))) ∧
    Contains FixedConstants.scale ⟨13463408732755,13467407198374⟩
      (Real.sin (1000*Real.log (1124:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1977262920270912,1977262924211576⟩ cert1124 = true := by decide
  have h := FixedTrigCertificate.sound cert1124 FixedIntegerLogs.log1124 hc
  exact h

def cert1126 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1977763320924252,1977763323739016⟩ 4473

theorem trig1126 : Contains FixedConstants.scale ⟨-70958347644389,-70955446017570⟩
    (Real.cos (1000*Real.log (1126:ℝ))) ∧
    Contains FixedConstants.scale ⟨272384049797140,272384823412540⟩
      (Real.sin (1000*Real.log (1126:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1977763320924252,1977763323739016⟩ cert1126 = true := by decide
  have h := FixedTrigCertificate.sound cert1126 FixedIntegerLogs.log1126 hc
  exact h

def cert1127 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1978013187175143,1978013191172111⟩ 4474

theorem trig1127 : Contains FixedConstants.scale ⟨-256056707898726,-256054939733080⟩
    (Real.cos (1000*Real.log (1127:ℝ))) ∧
    Contains FixedConstants.scale ⟨116889218533523,116893395097936⟩
      (Real.sin (1000*Real.log (1127:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1978013187175143,1978013191172111⟩ cert1127 = true := by decide
  have h := FixedTrigCertificate.sound cert1127 FixedIntegerLogs.log1127 hc
  exact h

def cert1129 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1978512257565530,1978512259254394⟩ 4475

theorem trig1129 : Contains FixedConstants.scale ⟨-63073614646606,-63071855072076⟩
    (Real.cos (1000*Real.log (1129:ℝ))) ∧
    Contains FixedConstants.scale ⟨-274317540044608,-274317102065981⟩
      (Real.sin (1000*Real.log (1129:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1978512257565530,1978512259254394⟩ cert1129 = true := by decide
  have h := FixedTrigCertificate.sound cert1129 FixedIntegerLogs.log1129 hc
  exact h

def cert1130 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1978761459622522,1978761463563190⟩ 4475

theorem trig1130 : Contains FixedConstants.scale ⟨172430174055552,172434462820776⟩
    (Real.cos (1000*Real.log (1130:ℝ))) ∧
    Contains FixedConstants.scale ⟨-222476626886372,-222473970949204⟩
      (Real.sin (1000*Real.log (1130:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1978761459622522,1978761463563190⟩ cert1130 = true := by decide
  have h := FixedTrigCertificate.sound cert1130 FixedIntegerLogs.log1130 hc
  exact h

def cert1132 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1979259205069154,1979259209009818⟩ 4477

theorem trig1132 : Contains FixedConstants.scale ⟨184303038723054,184307379043549⟩
    (Real.cos (1000*Real.log (1132:ℝ))) ∧
    Contains FixedConstants.scale ⟨212741962909315,212744834461191⟩
      (Real.sin (1000*Real.log (1132:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1979259205069154,1979259209009818⟩ cert1132 = true := by decide
  have h := FixedTrigCertificate.sound cert1132 FixedIntegerLogs.log1132 hc
  exact h

def cert1133 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1979507748658729,1979507751529795⟩ 4477

theorem trig1133 : Contains FixedConstants.scale ⟨-47374035528952,-47371094462226⟩
    (Real.cos (1000*Real.log (1133:ℝ))) ∧
    Contains FixedConstants.scale ⟨277459640789864,277460182600803⟩
      (Real.sin (1000*Real.log (1133:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1979507748658729,1979507751529795⟩ cert1133 = true := by decide
  have h := FixedTrigCertificate.sound cert1133 FixedIntegerLogs.log1133 hc
  exact h

def cert1135 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1980004177333060,1980004180147828⟩ 4478

theorem trig1135 : Contains FixedConstants.scale ⟨-263235377317625,-263234302087711⟩
    (Real.cos (1000*Real.log (1135:ℝ))) ∧
    Contains FixedConstants.scale ⟨-99678854480510,-99675921542147⟩
      (Real.sin (1000*Real.log (1135:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1980004177333060,1980004180147828⟩ cert1135 = true := by decide
  have h := FixedTrigCertificate.sound cert1135 FixedIntegerLogs.log1135 hc
  exact h

def cert1136 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1980252062033400,1980252068225864⟩ 4479

theorem trig1136 : Contains FixedConstants.scale ⟨-90719985335076,-90713624838359⟩
    (Real.cos (1000*Real.log (1136:ℝ))) ∧
    Contains FixedConstants.scale ⟨-266456713652043,-266454625243363⟩
      (Real.sin (1000*Real.log (1136:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1980252062033400,1980252068225864⟩ cert1136 = true := by decide
  have h := FixedTrigCertificate.sound cert1136 FixedIntegerLogs.log1136 hc
  exact h

def cert1138 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1980747182542454,1980747185357220⟩ 4480

theorem trig1138 : Contains FixedConstants.scale ⟨278723572615229,278724022779412⟩
    (Real.cos (1000*Real.log (1138:ℝ))) ∧
    Contains FixedConstants.scale ⟨-39259650856027,-39256770598158⟩
      (Real.sin (1000*Real.log (1138:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1980747182542454,1980747185357220⟩ cert1138 = true := by decide
  have h := FixedTrigCertificate.sound cert1138 FixedIntegerLogs.log1138 hc
  exact h

def cert1139 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1980994415739472,1980994418554240⟩ 4480

theorem trig1139 : Contains FixedConstants.scale ⟨208159089368695,208161225861148⟩
    (Real.cos (1000*Real.log (1139:ℝ))) ∧
    Contains FixedConstants.scale ⟨189464823035313,189467956964081⟩
      (Real.sin (1000*Real.log (1139:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1980994415739472,1980994418554240⟩ cert1139 = true := by decide
  have h := FixedTrigCertificate.sound cert1139 FixedIntegerLogs.log1139 hc
  exact h

def cert1141 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1981488231614698,1981488234429468⟩ 4482

theorem trig1141 : Contains FixedConstants.scale ⟨-224285099412252,-224283216031249⟩
    (Real.cos (1000*Real.log (1141:ℝ))) ∧
    Contains FixedConstants.scale ⟨170071329155025,170074401887819⟩
      (Real.sin (1000*Real.log (1141:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1981488231614698,1981488234429468⟩ cert1141 = true := by decide
  have h := FixedTrigCertificate.sound cert1141 FixedIntegerLogs.log1141 hc
  exact h

def cert1142 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1981734815052956,1981734817867720⟩ 4482

theorem trig1142 : Contains FixedConstants.scale ⟨-274238282826482,-274237586861268⟩
    (Real.cos (1000*Real.log (1142:ℝ))) ∧
    Contains FixedConstants.scale ⟨-63418461204760,-63415565853181⟩
      (Real.sin (1000*Real.log (1142:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1981734815052956,1981734817867720⟩ cert1142 = true := by decide
  have h := FixedTrigCertificate.sound cert1142 FixedIntegerLogs.log1142 hc
  exact h

def cert1144 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1982227333118735,1982227339367499⟩ 4483

theorem trig1144 : Contains FixedConstants.scale ⟨111223616592675,111230094950102⟩
    (Real.cos (1000*Real.log (1144:ℝ))) ∧
    Contains FixedConstants.scale ⟨-258568018213216,-258565423233989⟩
      (Real.sin (1000*Real.log (1144:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1982227333118735,1982227339367499⟩ cert1144 = true := by decide
  have h := FixedTrigCertificate.sound cert1144 FixedIntegerLogs.log1144 hc
  exact h

def cert1145 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1982473271908618,1982473274723386⟩ 4484

theorem trig1145 : Contains FixedConstants.scale ⟨269655678057377,269656552941492⟩
    (Real.cos (1000*Real.log (1145:ℝ))) ∧
    Contains FixedConstants.scale ⟨-80709211502518,-80706300593845⟩
      (Real.sin (1000*Real.log (1145:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1982473271908618,1982473274723386⟩ cert1145 = true := by decide
  have h := FixedTrigCertificate.sound cert1145 FixedIntegerLogs.log1145 hc
  exact h

def cert1147 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1982964502359160,1982964505173930⟩ 4485

theorem trig1147 : Contains FixedConstants.scale ⟨32690708350812,32693585779502⟩
    (Real.cos (1000*Real.log (1147:ℝ))) ∧
    Contains FixedConstants.scale ⟨279569810046175,279570194004945⟩
      (Real.sin (1000*Real.log (1147:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1982964502359160,1982964505173930⟩ cert1147 = true := by decide
  have h := FixedTrigCertificate.sound cert1147 FixedIntegerLogs.log1147 hc
  exact h

def cert1148 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1983209795346068,1983209800412636⟩ 4485

theorem trig1148 : Contains FixedConstants.scale ⟨-192904913029555,-192899294843358⟩
    (Real.cos (1000*Real.log (1148:ℝ))) ∧
    Contains FixedConstants.scale ⟨204978404806991,204982290075612⟩
      (Real.sin (1000*Real.log (1148:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1983209795346068,1983209800412636⟩ cert1148 = true := by decide
  have h := FixedTrigCertificate.sound cert1148 FixedIntegerLogs.log1148 hc
  exact h

def cert1150 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1983699743212624,1983699748279196⟩ 4487

theorem trig1150 : Contains FixedConstants.scale ⟨-169426745302732,-169421262730421⟩
    (Real.cos (1000*Real.log (1150:ℝ))) ∧
    Contains FixedConstants.scale ⟨-224776374237203,-224773043875101⟩
      (Real.sin (1000*Real.log (1150:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1983699743212624,1983699748279196⟩ cert1150 = true := by decide
  have h := FixedTrigCertificate.sound cert1150 FixedIntegerLogs.log1150 hc
  exact h

def cert1151 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1983944399392040,1983944401080904⟩ 4487

theorem trig1151 : Contains FixedConstants.scale ⟨62328798682048,62330557912398⟩
    (Real.cos (1000*Real.log (1151:ℝ))) ∧
    Contains FixedConstants.scale ⟨-274487326995497,-274486893590325⟩
      (Real.sin (1000*Real.log (1151:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1983944399392040,1983944401080904⟩ cert1151 = true := by decide
  have h := FixedTrigCertificate.sound cert1151 FixedIntegerLogs.log1151 hc
  exact h

end F8Direct.FixedTrigs
