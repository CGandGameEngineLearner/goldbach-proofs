import Conjectures.Goldbach.F8Direct.FixedAutoIntervals
import Conjectures.Goldbach.F8Direct.FixedIntegerLogs24

namespace F8Direct.FixedTrigs
open FixedPoint

def cert1153 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1984433071349348,1984433073038212⟩ 4488

theorem trig1153 : Contains FixedConstants.scale ⟨260487367196677,260488079836116⟩
    (Real.cos (1000*Real.log (1153:ℝ))) ∧
    Contains FixedConstants.scale ⟨106649508789182,106651296779700⟩
      (Real.sin (1000*Real.log (1153:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1984433071349348,1984433073038212⟩ cert1153 = true := by decide
  have h := FixedTrigCertificate.sound cert1153 FixedIntegerLogs.log1153 hc
  exact h

def cert1154 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1984677088986952,1984677091801716⟩ 4489

theorem trig1154 : Contains FixedConstants.scale ⟨87274758097597,87277676018341⟩
    (Real.cos (1000*Real.log (1154:ℝ))) ∧
    Contains FixedConstants.scale ⟨267601890705381,267602834419016⟩
      (Real.sin (1000*Real.log (1154:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1984677088986952,1984677091801716⟩ cert1154 = true := by decide
  have h := FixedTrigCertificate.sound cert1154 FixedIntegerLogs.log1154 hc
  exact h

def cert1156 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1985164490539910,1985164495606478⟩ 4490

theorem trig1156 : Contains FixedConstants.scale ⟨-278124449047278,-278123610178235⟩
    (Real.cos (1000*Real.log (1156:ℝ))) ∧
    Contains FixedConstants.scale ⟨43300853981051,43305997016122⟩
      (Real.sin (1000*Real.log (1156:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1985164490539910,1985164495606478⟩ cert1156 = true := by decide
  have h := FixedTrigCertificate.sound cert1156 FixedIntegerLogs.log1156 hc
  exact h

def cert1157 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1985407876855175,1985407879726239⟩ 4490

theorem trig1157 : Contains FixedConstants.scale ⟨-213420592384651,-213418495560156⟩
    (Real.cos (1000*Real.log (1157:ℝ))) ∧
    Contains FixedConstants.scale ⟨-183523416937151,-183520242048012⟩
      (Real.sin (1000*Real.log (1157:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1985407876855175,1985407879726239⟩ cert1157 = true := by decide
  have h := FixedTrigCertificate.sound cert1157 FixedIntegerLogs.log1157 hc
  exact h

def cert1159 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1985894016851840,1985894019666608⟩ 4492

theorem trig1159 : Contains FixedConstants.scale ⟨214509108772800,214511148742999⟩
    (Real.cos (1000*Real.log (1159:ℝ))) ∧
    Contains FixedConstants.scale ⟨-182247455217305,-182244345636241⟩
      (Real.sin (1000*Real.log (1159:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1985894016851840,1985894019666608⟩ cert1159 = true := by decide
  have h := FixedTrigCertificate.sound cert1159 FixedIntegerLogs.log1159 hc
  exact h

def cert1160 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1986136770655994,1986136776848462⟩ 4492

theorem trig1160 : Contains FixedConstants.scale ⟨277960232148225,277961267995355⟩
    (Real.cos (1000*Real.log (1160:ℝ))) ∧
    Contains FixedConstants.scale ⟨44336279964665,44342554587124⟩
      (Real.sin (1000*Real.log (1160:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1986136770655994,1986136776848462⟩ cert1160 = true := by decide
  have h := FixedTrigCertificate.sound cert1160 FixedIntegerLogs.log1160 hc
  exact h

def cert1162 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1986621655582506,1986621659523174⟩ 4493

theorem trig1162 : Contains FixedConstants.scale ⟨-85879419857482,-85875359454969⟩
    (Real.cos (1000*Real.log (1162:ℝ))) ∧
    Contains FixedConstants.scale ⟨268053901030658,268055179126752⟩
      (Real.sin (1000*Real.log (1162:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1986621655582506,1986621659523174⟩ cert1162 = true := by decide
  have h := FixedTrigCertificate.sound cert1162 FixedIntegerLogs.log1162 hc
  exact h

def cert1163 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1986863785735688,1986863787424552⟩ 4494

theorem trig1163 : Contains FixedConstants.scale ⟨-259196747088060,-259196014286009⟩
    (Real.cos (1000*Real.log (1163:ℝ))) ∧
    Contains FixedConstants.scale ⟨109750636569000,109752427252013⟩
      (Real.sin (1000*Real.log (1163:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1986863785735688,1986863787424552⟩ cert1163 = true := by decide
  have h := FixedTrigCertificate.sound cert1163 FixedIntegerLogs.log1163 hc
  exact h

def cert1165 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1987347419272306,1987347422087074⟩ 4495

theorem trig1165 : Contains FixedConstants.scale ⟨-70490842811760,-70487941592442⟩
    (Real.cos (1000*Real.log (1165:ℝ))) ∧
    Contains FixedConstants.scale ⟨-272506179009230,-272505410223116⟩
      (Real.sin (1000*Real.log (1165:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1987347419272306,1987347422087074⟩ cert1165 = true := by decide
  have h := FixedTrigCertificate.sound cert1165 FixedIntegerLogs.log1165 hc
  exact h

def cert1166 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1987588924480387,1987588928477351⟩ 4495

theorem trig1166 : Contains FixedConstants.scale ⟨160061893455904,160066194948274⟩
    (Real.cos (1000*Real.log (1166:ℝ))) ∧
    Contains FixedConstants.scale ⟨-231534527717179,-231532052846252⟩
      (Real.sin (1000*Real.log (1166:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1987588924480387,1987588928477351⟩ cert1166 = true := by decide
  have h := FixedTrigCertificate.sound cert1166 FixedIntegerLogs.log1166 hc
  exact h

def cert1168 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1988071314193470,1988071320385934⟩ 4496

theorem trig1168 : Contains FixedConstants.scale ⟨206356419308591,206361110837989⟩
    (Real.cos (1000*Real.log (1168:ℝ))) ∧
    Contains FixedConstants.scale ⟨191423391037850,191430233422956⟩
      (Real.sin (1000*Real.log (1168:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1988071314193470,1988071320385934⟩ cert1168 = true := by decide
  have h := FixedTrigCertificate.sound cert1168 FixedIntegerLogs.log1168 hc
  exact h

def cert1169 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1988312201627886,1988312204442654⟩ 4497

theorem trig1169 : Contains FixedConstants.scale ⟨-9254624104668,-9251752532227⟩
    (Real.cos (1000*Real.log (1169:ℝ))) ∧
    Contains FixedConstants.scale ⟨281322766844336,281322915688565⟩
      (Real.sin (1000*Real.log (1169:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1988312201627886,1988312204442654⟩ cert1169 = true := by decide
  have h := FixedTrigCertificate.sound cert1169 FixedIntegerLogs.log1169 hc
  exact h

def cert1171 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1988793356114512,1988793357803376⟩ 4498

theorem trig1171 : Contains FixedConstants.scale ⟨-277346568496512,-277346222584489⟩
    (Real.cos (1000*Real.log (1171:ℝ))) ∧
    Contains FixedConstants.scale ⟨-48033567616757,-48031814165824⟩
      (Real.sin (1000*Real.log (1171:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1988793356114512,1988793357803376⟩ cert1171 = true := by decide
  have h := FixedTrigCertificate.sound cert1171 FixedIntegerLogs.log1171 hc
  exact h

def cert1172 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1989033623869364,1989033627810028⟩ 4499

theorem trig1172 : Contains FixedConstants.scale ⟨-146093264743483,-146089069265520⟩
    (Real.cos (1000*Real.log (1172:ℝ))) ∧
    Contains FixedConstants.scale ⟨-240595229752952,-240593022490356⟩
      (Real.sin (1000*Real.log (1172:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1989033623869364,1989033627810028⟩ cert1172 = true := by decide
  have h := FixedTrigCertificate.sound cert1172 FixedIntegerLogs.log1172 hc
  exact h

def cert1174 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1989513547782528,1989513550597292⟩ 4500

theorem trig1174 : Contains FixedConstants.scale ⟨257980720468499,257981935048181⟩
    (Real.cos (1000*Real.log (1174:ℝ))) ∧
    Contains FixedConstants.scale ⟨-112579435441470,-112576484278176⟩
      (Real.sin (1000*Real.log (1174:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1989513547782528,1989513550597292⟩ cert1174 = true := by decide
  have h := FixedTrigCertificate.sound cert1174 FixedIntegerLogs.log1174 hc
  exact h

def cert1175 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1989753202387730,1989753206328404⟩ 4500

theorem trig1175 : Contains FixedConstants.scale ⟨254669335257264,254671125456788⟩
    (Real.cos (1000*Real.log (1175:ℝ))) ∧
    Contains FixedConstants.scale ⟨119878028639512,119882153973836⟩
      (Real.sin (1000*Real.log (1175:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1989753202387730,1989753206328404⟩ cert1175 = true := by decide
  have h := FixedTrigCertificate.sound cert1175 FixedIntegerLogs.log1175 hc
  exact h

def cert1177 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1990231901989627,1990231904860691⟩ 4501

theorem trig1177 : Contains FixedConstants.scale ⟨-151856633246474,-151853547961702⟩
    (Real.cos (1000*Real.log (1177:ℝ))) ∧
    Contains FixedConstants.scale ⟨236997453386011,236999146209681⟩
      (Real.sin (1000*Real.log (1177:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1990231901989627,1990231904860691⟩ cert1177 = true := by decide
  have h := FixedTrigCertificate.sound cert1177 FixedIntegerLogs.log1177 hc
  exact h

def cert1178 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1990470946022576,1990470949963244⟩ 4502

theorem trig1178 : Contains FixedConstants.scale ⟨-278242774565128,-278242120473353⟩
    (Real.cos (1000*Real.log (1178:ℝ))) ∧
    Contains FixedConstants.scale ⟨42533895363742,42537907460568⟩
      (Real.sin (1000*Real.log (1178:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1990470946022576,1990470949963244⟩ cert1178 = true := by decide
  have h := FixedTrigCertificate.sound cert1178 FixedIntegerLogs.log1178 hc
  exact h

def cert1180 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1990948426450636,1990948431517204⟩ 4503

theorem trig1180 : Contains FixedConstants.scale ⟨-7360076205973,-7354952763613⟩
    (Real.cos (1000*Real.log (1180:ℝ))) ∧
    Contains FixedConstants.scale ⟨-281378895081979,-281378706336095⟩
      (Real.sin (1000*Real.log (1180:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1990948426450636,1990948431517204⟩ cert1180 = true := by decide
  have h := FixedTrigCertificate.sound cert1180 FixedIntegerLogs.log1180 hc
  exact h

def cert1181 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1991186865236956,1991186866925820⟩ 4504

theorem trig1181 : Contains FixedConstants.scale ⟨205982201244566,205983525030621⟩
    (Real.cos (1000*Real.log (1181:ℝ))) ∧
    Contains FixedConstants.scale ⟨-191832193625915,-191830285691835⟩
      (Real.sin (1000*Real.log (1181:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1991186865236956,1991186866925820⟩ cert1181 = true := by decide
  have h := FixedTrigCertificate.sound cert1181 FixedIntegerLogs.log1181 hc
  exact h

def cert1183 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1991663133192049,1991663137189017⟩ 4505

theorem trig1183 : Contains FixedConstants.scale ⟨165506094880433,165510416610954⟩
    (Real.cos (1000*Real.log (1183:ℝ))) ∧
    Contains FixedConstants.scale ⟨227672121840895,227674691674039⟩
      (Real.sin (1000*Real.log (1183:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1991663133192049,1991663137189017⟩ cert1183 = true := by decide
  have h := FixedTrigCertificate.sound cert1183 FixedIntegerLogs.log1183 hc
  exact h

def cert1184 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1991900964226054,1991900971544420⟩ 4505

theorem trig1184 : Contains FixedConstants.scale ⟨-60430497801125,-60423065904900⟩
    (Real.cos (1000*Real.log (1184:ℝ))) ∧
    Contains FixedConstants.scale ⟨274911468940193,274913108670482⟩
      (Real.sin (1000*Real.log (1184:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1991900964226054,1991900971544420⟩ cert1184 = true := by decide
  have h := FixedTrigCertificate.sound cert1184 FixedIntegerLogs.log1184 hc
  exact h

def cert1186 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1992376029842458,1992376032657222⟩ 4506

theorem trig1186 : Contains FixedConstants.scale ⟨-265982446841748,-265981452265732⟩
    (Real.cos (1000*Real.log (1186:ℝ))) ∧
    Contains FixedConstants.scale ⟨-92097960177090,-92095036700925⟩
      (Real.sin (1000*Real.log (1186:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1992376029842458,1992376032657222⟩ cert1186 = true := by decide
  have h := FixedTrigCertificate.sound cert1186 FixedIntegerLogs.log1186 hc
  exact h

def cert1187 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1992613261752538,1992613263441402⟩ 4507

theorem trig1187 : Contains FixedConstants.scale ⟨-108223905858993,-108222116515246⟩
    (Real.cos (1000*Real.log (1187:ℝ))) ∧
    Contains FixedConstants.scale ⟨-259838661849201,-259837938997757⟩
      (Real.sin (1000*Real.log (1187:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1992613261752538,1992613263441402⟩ cert1187 = true := by decide
  have h := FixedTrigCertificate.sound cert1187 FixedIntegerLogs.log1187 hc
  exact h

def cert1189 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1993087124898592,1993087127713360⟩ 4508

theorem trig1189 : Contains FixedConstants.scale ⟨270360861824407,270361711742391⟩
    (Real.cos (1000*Real.log (1189:ℝ))) ∧
    Contains FixedConstants.scale ⟨-78314525456664,-78311616950621⟩
      (Real.sin (1000*Real.log (1189:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1993087124898592,1993087127713360⟩ cert1189 = true := by decide
  have h := FixedTrigCertificate.sound cert1189 FixedIntegerLogs.log1189 hc
  exact h

def cert1190 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1993323756806190,1993323761872762⟩ 4508

theorem trig1190 : Contains FixedConstants.scale ⟨238667139232297,238670027216222⟩
    (Real.cos (1000*Real.log (1190:ℝ))) ∧
    Contains FixedConstants.scale ⟨149213490141075,149218880783461⟩
      (Real.sin (1000*Real.log (1190:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1993323756806190,1993323761872762⟩ cert1190 = true := by decide
  have h := FixedTrigCertificate.sound cert1190 FixedIntegerLogs.log1190 hc
  exact h

def cert1192 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1993796426903366,1993796431969930⟩ 4509

theorem trig1192 : Contains FixedConstants.scale ⟨-174178562173086,-174173054942054⟩
    (Real.cos (1000*Real.log (1192:ℝ))) ∧
    Contains FixedConstants.scale ⟨221111262781249,221114701401254⟩
      (Real.sin (1000*Real.log (1192:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1993796426903366,1993796431969930⟩ cert1192 = true := by decide
  have h := FixedTrigCertificate.sound cert1192 FixedIntegerLogs.log1192 hc
  exact h

def cert1193 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1994032466322368,1994032468011232⟩ 4510

theorem trig1193 : Contains FixedConstants.scale ⟨-280880437996139,-280880271904953⟩
    (Real.cos (1000*Real.log (1193:ℝ))) ∧
    Contains FixedConstants.scale ⟨18285425422229,18287171773407⟩
      (Real.sin (1000*Real.log (1193:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1994032466322368,1994032468011232⟩ cert1193 = true := by decide
  have h := FixedTrigCertificate.sound cert1193 FixedIntegerLogs.log1193 hc
  exact h

def cert1195 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1994503948242688,1994503951057456⟩ 4511

theorem trig1195 : Contains FixedConstants.scale ⟨11039168645816,11042040433264⟩
    (Real.cos (1000*Real.log (1195:ℝ))) ∧
    Contains FixedConstants.scale ⟨-281258447798375,-281258281068197⟩
      (Real.sin (1000*Real.log (1195:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1994503948242688,1994503951057456⟩ cert1195 = true := by decide
  have h := FixedTrigCertificate.sound cert1195 FixedIntegerLogs.log1195 hc
  exact h

def cert1196 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1994739392505289,1994739397628153⟩ 4512

theorem trig1196 : Contains FixedConstants.scale ⟨216169505465242,216173124932596⟩
    (Real.cos (1000*Real.log (1196:ℝ))) ∧
    Contains FixedConstants.scale ⟨-180275166820099,-180269565056618⟩
      (Real.sin (1000*Real.log (1196:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1994739392505289,1994739397628153⟩ cert1196 = true := by decide
  have h := FixedTrigCertificate.sound cert1196 FixedIntegerLogs.log1196 hc
  exact h

def cert1198 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1995209694479658,1995209697294422⟩ 4513

theorem trig1198 : Contains FixedConstants.scale ⟨157777965073424,157781005207939⟩
    (Real.cos (1000*Real.log (1198:ℝ))) ∧
    Contains FixedConstants.scale ⟨233095244732962,233096976521509⟩
      (Real.sin (1000*Real.log (1198:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1995209694479658,1995209697294422⟩ cert1198 = true := by decide
  have h := FixedTrigCertificate.sound cert1198 FixedIntegerLogs.log1198 hc
  exact h

def cert1199 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1995444550528613,1995444553399677⟩ 4513

theorem trig1199 : Contains FixedConstants.scale ⟨-66726229335183,-66723274486251⟩
    (Real.cos (1000*Real.log (1199:ℝ))) ∧
    Contains FixedConstants.scale ⟨273451580174256,273452323614193⟩
      (Real.sin (1000*Real.log (1199:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1995444550528613,1995444553399677⟩ cert1199 = true := by decide
  have h := FixedTrigCertificate.sound cert1199 FixedIntegerLogs.log1199 hc
  exact h

end F8Direct.FixedTrigs
