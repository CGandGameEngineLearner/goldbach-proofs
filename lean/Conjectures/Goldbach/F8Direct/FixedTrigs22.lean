import Conjectures.Goldbach.F8Direct.FixedAutoIntervals
import Conjectures.Goldbach.F8Direct.FixedIntegerLogs22

namespace F8Direct.FixedTrigs
open FixedPoint

def cert1057 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1959963737691088,1959963740505856⟩ 4433

theorem trig1057 : Contains FixedConstants.scale ⟨42098066553650,42100948204596⟩
    (Real.cos (1000*Real.log (1057:ℝ))) ∧
    Contains FixedConstants.scale ⟨278308571040225,278309049919618⟩
      (Real.sin (1000*Real.log (1057:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1959963737691088,1959963740505856⟩ cert1057 = true := by decide
  have h := FixedTrigCertificate.sound cert1057 FixedIntegerLogs.log1057 hc
  exact h

def cert1058 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1960229907315297,1960229911312261⟩ 4434

theorem trig1058 : Contains FixedConstants.scale ⟨-201034016933182,-201030858677764⟩
    (Real.cos (1000*Real.log (1058:ℝ))) ∧
    Contains FixedConstants.scale ⟨197010771868748,197015237761596⟩
      (Real.sin (1000*Real.log (1058:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1960229907315297,1960229911312261⟩ cert1058 = true := by decide
  have h := FixedTrigCertificate.sound cert1058 FixedIntegerLogs.log1058 hc
  exact h

def cert1060 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1960761493292036,1960761498358604⟩ 4435

theorem trig1060 : Contains FixedConstants.scale ⟨-124337622157463,-124332320671629⟩
    (Real.cos (1000*Real.log (1060:ℝ))) ∧
    Contains FixedConstants.scale ⟨-252526388853568,-252524014207812⟩
      (Real.sin (1000*Real.log (1060:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1960761493292036,1960761498358604⟩ cert1060 = true := by decide
  have h := FixedTrigCertificate.sound cert1060 FixedIntegerLogs.log1060 hc
  exact h

def cert1061 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1961026912234620,1961026913923484⟩ 4435

theorem trig1061 : Contains FixedConstants.scale ⟨131331959708136,131333771983077⟩
    (Real.cos (1000*Real.log (1061:ℝ))) ∧
    Contains FixedConstants.scale ⟨-248957946327179,-248957070080657⟩
      (Real.sin (1000*Real.log (1061:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1961026912234620,1961026913923484⟩ cert1061 = true := by decide
  have h := FixedTrigCertificate.sound cert1061 FixedIntegerLogs.log1061 hc
  exact h

def cert1063 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1961556997093190,1961556998782054⟩ 4437

theorem trig1063 : Contains FixedConstants.scale ⟨196533650183700,196535568597802⟩
    (Real.cos (1000*Real.log (1063:ℝ))) ∧
    Contains FixedConstants.scale ⟨201499473252244,201500836206042⟩
      (Real.sin (1000*Real.log (1063:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1961556997093190,1961556998782054⟩ cert1063 = true := by decide
  have h := FixedTrigCertificate.sound cert1063 FixedIntegerLogs.log1063 hc
  exact h

def cert1064 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1961821663386238,1961821669578706⟩ 4437

theorem trig1064 : Contains FixedConstants.scale ⟨-46893379407736,-46887101691410⟩
    (Real.cos (1000*Real.log (1064:ℝ))) ∧
    Contains FixedConstants.scale ⟨277541284445076,277542377163011⟩
      (Real.sin (1000*Real.log (1064:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1961821663386238,1961821669578706⟩ cert1064 = true := by decide
  have h := FixedTrigCertificate.sound cert1064 FixedIntegerLogs.log1064 hc
  exact h

def cert1066 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1962350256172982,1962350260113650⟩ 4438

theorem trig1066 : Contains FixedConstants.scale ⟨-250378123244126,-250376196812622⟩
    (Real.cos (1000*Real.log (1066:ℝ))) ∧
    Contains FixedConstants.scale ⟨-128607828456254,-128603681939508⟩
      (Real.sin (1000*Real.log (1066:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1962350256172982,1962350260113650⟩ cert1066 = true := by decide
  have h := FixedTrigCertificate.sound cert1066 FixedIntegerLogs.log1066 hc
  exact h

def cert1067 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1962614180769085,1962614183640149⟩ 4439

theorem trig1067 : Contains FixedConstants.scale ⟨-44468522102023,-44465582682619⟩
    (Real.cos (1000*Real.log (1067:ℝ))) ∧
    Contains FixedConstants.scale ⟨-277940615969909,-277940104198643⟩
      (Real.sin (1000*Real.log (1067:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1962614180769085,1962614183640149⟩ cert1067 = true := by decide
  have h := FixedTrigCertificate.sound cert1067 FixedIntegerLogs.log1067 hc
  exact h

def cert1069 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1963141288199078,1963141289887942⟩ 4440

theorem trig1069 : Contains FixedConstants.scale ⟨278592954487237,278593252661994⟩
    (Real.cos (1000*Real.log (1069:ℝ))) ∧
    Contains FixedConstants.scale ⟨40174305353396,40176056294202⟩
      (Real.sin (1000*Real.log (1069:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1963141288199078,1963141289887942⟩ cert1069 = true := by decide
  have h := FixedTrigCertificate.sound cert1069 FixedIntegerLogs.log1069 hc
  exact h

def cert1070 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1963404470801276,1963404474741944⟩ 4441

theorem trig1070 : Contains FixedConstants.scale ⟨133102650710888,133106808964706⟩
    (Real.cos (1000*Real.log (1070:ℝ))) ∧
    Contains FixedConstants.scale ⟨248013705263763,248015702892110⟩
      (Real.sin (1000*Real.log (1070:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1963404470801276,1963404474741944⟩ cert1070 = true := by decide
  have h := FixedTrigCertificate.sound cert1070 FixedIntegerLogs.log1070 hc
  exact h

def cert1072 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1963930100036752,1963930106229216⟩ 4442

theorem trig1072 : Contains FixedConstants.scale ⟨-276089504372838,-276088234708568⟩
    (Real.cos (1000*Real.log (1072:ℝ))) ∧
    Contains FixedConstants.scale ⟨54797390626353,54803679088548⟩
      (Real.sin (1000*Real.log (1072:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1963930100036752,1963930106229216⟩ cert1072 = true := by decide
  have h := FixedTrigCertificate.sound cert1072 FixedIntegerLogs.log1072 hc
  exact h

def cert1073 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1964192549275346,1964192552090116⟩ 4442

theorem trig1073 : Contains FixedConstants.scale ⟨-208532252342328,-208530121389150⟩
    (Real.cos (1000*Real.log (1073:ℝ))) ∧
    Contains FixedConstants.scale ⟨-189059515623072,-189056383123764⟩
      (Real.sin (1000*Real.log (1073:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1964192549275346,1964192552090116⟩ cert1073 = true := by decide
  have h := FixedTrigCertificate.sound cert1073 FixedIntegerLogs.log1073 hc
  exact h

def cert1075 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1964716710860358,1964716714801030⟩ 4444

theorem trig1075 : Contains FixedConstants.scale ⟨240996558855965,240998755199852⟩
    (Real.cos (1000*Real.log (1075:ℝ))) ∧
    Contains FixedConstants.scale ⟨-145426619771641,-145422426324044⟩
      (Real.sin (1000*Real.log (1075:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1964716710860358,1964716714801030⟩ cert1075 = true := by decide
  have h := FixedTrigCertificate.sound cert1075 FixedIntegerLogs.log1075 hc
  exact h

def cert1076 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1964978426310048,1964978430250712⟩ 4444

theorem trig1076 : Contains FixedConstants.scale ⟨260672234420101,260673815313519⟩
    (Real.cos (1000*Real.log (1076:ℝ))) ∧
    Contains FixedConstants.scale ⟨106194640371687,106198736367135⟩
      (Real.sin (1000*Real.log (1076:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1964978426310048,1964978430250712⟩ cert1076 = true := by decide
  have h := FixedTrigCertificate.sound cert1076 FixedIntegerLogs.log1076 hc
  exact h

def cert1078 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1965501127788589,1965501132911457⟩ 4445

theorem trig1078 : Contains FixedConstants.scale ⟨-175473257744436,-175467682915508⟩
    (Real.cos (1000*Real.log (1078:ℝ))) ∧
    Contains FixedConstants.scale ⟨220085223339706,220088729696310⟩
      (Real.sin (1000*Real.log (1078:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1965501127788589,1965501132911457⟩ cert1078 = true := by decide
  have h := FixedTrigCertificate.sound cert1078 FixedIntegerLogs.log1078 hc
  exact h

def cert1079 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1965762116409420,1965762119224188⟩ 4446

theorem trig1079 : Contains FixedConstants.scale ⟨-281352609120977,-281352469800657⟩
    (Real.cos (1000*Real.log (1079:ℝ))) ∧
    Contains FixedConstants.scale ⟨-8302703786469,-8299832313074⟩
      (Real.sin (1000*Real.log (1079:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1965762116409420,1965762119224188⟩ cert1079 = true := by decide
  have h := FixedTrigCertificate.sound cert1079 FixedIntegerLogs.log1079 hc
  exact h

def cert1081 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1966283366490403,1966283369361469⟩ 4447

theorem trig1081 : Contains FixedConstants.scale ⟨86012940247092,86015913982327⟩
    (Real.cos (1000*Real.log (1081:ℝ))) ∧
    Contains FixedConstants.scale ⟨-268011072341584,-268010124406505⟩
      (Real.sin (1000*Real.log (1081:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1966283366490403,1966283369361469⟩ cert1081 = true := by decide
  have h := FixedTrigCertificate.sound cert1081 FixedIntegerLogs.log1081 hc
  exact h

def cert1082 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1966543630035268,1966543632850032⟩ 4448

theorem trig1082 : Contains FixedConstants.scale ⟨265771593515990,265772594486009⟩
    (Real.cos (1000*Real.log (1082:ℝ))) ∧
    Contains FixedConstants.scale ⟨-92701821124225,-92698896927347⟩
      (Real.sin (1000*Real.log (1082:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1966543630035268,1966543632850032⟩ cert1082 = true := by decide
  have h := FixedTrigCertificate.sound cert1082 FixedIntegerLogs.log1082 hc
  exact h

def cert1084 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1967063435671220,1967063439611884⟩ 4449

theorem trig1084 : Contains FixedConstants.scale ⟨16785314187910,16789313488476⟩
    (Real.cos (1000*Real.log (1084:ℝ))) ∧
    Contains FixedConstants.scale ⟨280973782962803,280974074420742⟩
      (Real.sin (1000*Real.log (1084:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1967063435671220,1967063439611884⟩ cert1084 = true := by decide
  have h := FixedTrigCertificate.sound cert1084 FixedIntegerLogs.log1084 hc
  exact h

def cert1085 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1967322979236576,1967322983177248⟩ 4450

theorem trig1085 : Contains FixedConstants.scale ⟨-213756750605809,-213753900830703⟩
    (Real.cos (1000*Real.log (1085:ℝ))) ∧
    Contains FixedConstants.scale ⟨183128453540797,183132788459818⟩
      (Real.sin (1000*Real.log (1085:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1967322979236576,1967322983177248⟩ cert1085 = true := by decide
  have h := FixedTrigCertificate.sound cert1085 FixedIntegerLogs.log1085 hc
  exact h

def cert1087 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1967841350631862,1967841352320726⟩ 4451

theorem trig1087 : Contains FixedConstants.scale ⟨-119271345457585,-119269545885864⟩
    (Real.cos (1000*Real.log (1087:ℝ))) ∧
    Contains FixedConstants.scale ⟨-254956714158614,-254955918802210⟩
      (Real.sin (1000*Real.log (1087:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1967841350631862,1967841352320726⟩ cert1087 = true := by decide
  have h := FixedTrigCertificate.sound cert1087 FixedIntegerLogs.log1087 hc
  exact h

def cert1088 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1968100174837190,1968100183281454⟩ 4451

theorem trig1088 : Contains FixedConstants.scale ⟨130468161627888,130476992943757⟩
    (Real.cos (1000*Real.log (1088:ℝ))) ∧
    Contains FixedConstants.scale ⟨-249411504106821,-249407377261073⟩
      (Real.sin (1000*Real.log (1088:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1968100174837190,1968100183281454⟩ cert1088 = true := by decide
  have h := FixedTrigCertificate.sound cert1088 FixedIntegerLogs.log1088 hc
  exact h

def cert1090 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1968617119340262,1968617123280930⟩ 4452

theorem trig1090 : Contains FixedConstants.scale ⟨206385933126741,206388938530937⟩
    (Real.cos (1000*Real.log (1090:ℝ))) ∧
    Contains FixedConstants.scale ⟨191393713128685,191398087699970⟩
      (Real.sin (1000*Real.log (1090:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1968617119340262,1968617123280930⟩ cert1090 = true := by decide
  have h := FixedTrigCertificate.sound cert1090 FixedIntegerLogs.log1090 hc
  exact h

def cert1091 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1968875236006240,1968875237695104⟩ 4453

theorem trig1091 : Contains FixedConstants.scale ⟨-26404486813689,-26402739167268⟩
    (Real.cos (1000*Real.log (1091:ℝ))) ∧
    Contains FixedConstants.scale ⟨280233744395510,280233959347015⟩
      (Real.sin (1000*Real.log (1091:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1968875236006240,1968875237695104⟩ cert1091 = true := by decide
  have h := FixedTrigCertificate.sound cert1091 FixedIntegerLogs.log1091 hc
  exact h

def cert1093 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1969390758085712,1969390759774576⟩ 4454

theorem trig1093 : Contains FixedConstants.scale ⟨-263958714243645,-263958058968267⟩
    (Real.cos (1000*Real.log (1093:ℝ))) ∧
    Contains FixedConstants.scale ⟨-97746134039164,-97744353251592⟩
      (Real.sin (1000*Real.log (1093:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1969390758085712,1969390759774576⟩ cert1093 = true := by decide
  have h := FixedTrigCertificate.sound cert1093 FixedIntegerLogs.log1093 hc
  exact h

def cert1094 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1969648164926812,1969648167741576⟩ 4455

theorem trig1094 : Contains FixedConstants.scale ⟨-83627359797406,-83624445853510⟩
    (Real.cos (1000*Real.log (1094:ℝ))) ∧
    Contains FixedConstants.scale ⟨-268765909722426,-268765004325472⟩
      (Real.sin (1000*Real.log (1094:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1969648164926812,1969648167741576⟩ cert1094 = true := by decide
  have h := FixedTrigCertificate.sound cert1094 FixedIntegerLogs.log1094 hc
  exact h

def cert1096 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1970162273490338,1970162278556902⟩ 4456

theorem trig1096 : Contains FixedConstants.scale ⟨281177540657880,281177829836140⟩
    (Real.cos (1000*Real.log (1096:ℝ))) ∧
    Contains FixedConstants.scale ⟨-12935923331745,-12930798686263⟩
      (Real.sin (1000*Real.log (1096:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1970162273490338,1970162278556902⟩ cert1096 = true := by decide
  have h := FixedTrigCertificate.sound cert1096 FixedIntegerLogs.log1096 hc
  exact h

def cert1097 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1970418978322116,1970418980010980⟩ 4457

theorem trig1097 : Contains FixedConstants.scale ⟨182354681436388,182356569920621⟩
    (Real.cos (1000*Real.log (1097:ℝ))) ∧
    Contains FixedConstants.scale ⟨214416235152249,214417482522270⟩
      (Real.sin (1000*Real.log (1097:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1970418978322116,1970418980010980⟩ cert1097 = true := by decide
  have h := FixedTrigCertificate.sound cert1097 FixedIntegerLogs.log1097 hc
  exact h

def cert1099 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1970931682776524,1970931685591292⟩ 4458

theorem trig1099 : Contains FixedConstants.scale ⟨-252953540691049,-252952206141086⟩
    (Real.cos (1000*Real.log (1099:ℝ))) ∧
    Contains FixedConstants.scale ⟨123461086280219,123464055072376⟩
      (Real.sin (1000*Real.log (1099:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1970931682776524,1970931685591292⟩ cert1099 = true := by decide
  have h := FixedTrigCertificate.sound cert1099 FixedIntegerLogs.log1099 hc
  exact h

def cert1100 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1971187683826070,1971187690018542⟩ 4458

theorem trig1100 : Contains FixedConstants.scale ⟨-252785736768325,-252782859873219⟩
    (Real.cos (1000*Real.log (1100:ℝ))) ∧
    Contains FixedConstants.scale ⟨-123810587099790,-123804122025477⟩
      (Real.sin (1000*Real.log (1100:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1971187683826070,1971187690018542⟩ cert1100 = true := by decide
  have h := FixedTrigCertificate.sound cert1100 FixedIntegerLogs.log1100 hc
  exact h

def cert1102 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1971698992938762,1971698996879430⟩ 4459

theorem trig1102 : Contains FixedConstants.scale ⟨181580432782084,181584760674998⟩
    (Real.cos (1000*Real.log (1102:ℝ))) ∧
    Contains FixedConstants.scale ⟨-215073315060542,-215070493836508⟩
      (Real.sin (1000*Real.log (1102:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1971698992938762,1971698996879430⟩ cert1102 = true := by decide
  have h := FixedTrigCertificate.sound cert1102 FixedIntegerLogs.log1102 hc
  exact h

def cert1103 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1971954300183492,1971954301872356⟩ 4460

theorem trig1103 : Contains FixedConstants.scale ⟨281278063787192,281278183248702⟩
    (Real.cos (1000*Real.log (1103:ℝ))) ∧
    Contains FixedConstants.scale ⟨10524322886915,10526068441926⟩
      (Real.sin (1000*Real.log (1103:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1971954300183492,1971954301872356⟩ cert1103 = true := by decide
  have h := FixedTrigCertificate.sound cert1103 FixedIntegerLogs.log1103 hc
  exact h

end F8Direct.FixedTrigs
