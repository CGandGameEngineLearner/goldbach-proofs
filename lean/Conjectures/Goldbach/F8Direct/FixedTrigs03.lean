import Conjectures.Goldbach.F8Direct.FixedAutoIntervals
import Conjectures.Goldbach.F8Direct.FixedIntegerLogs03

namespace F8Direct.FixedTrigs
open FixedPoint

def cert145 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1400826012915653,1400826015561533⟩ 3168

theorem trig145 : Contains FixedConstants.scale ⟨253332705494313,253333955163760⟩
    (Real.cos (1000*Real.log (145:ℝ))) ∧
    Contains FixedConstants.scale ⟨122678619386831,122681412167405⟩
      (Real.sin (1000*Real.log (145:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1400826012915653,1400826015561533⟩ cert145 = true := by decide
  have h := FixedTrigCertificate.sound cert145 FixedIntegerLogs.log145 hc
  exact h

def cert146 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1402760556453129,1402760559099005⟩ 3173

theorem trig146 : Contains FixedConstants.scale ⟨142323497264660,142326325119108⟩
    (Real.cos (1000*Real.log (146:ℝ))) ∧
    Contains FixedConstants.scale ⟨242840334110738,242841793354618⟩
      (Real.sin (1000*Real.log (146:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1402760556453129,1402760559099005⟩ cert146 = true := by decide
  have h := FixedTrigCertificate.sound cert146 FixedIntegerLogs.log146 hc
  exact h

def cert148 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1406590206485713,1406590210257491⟩ 3181

theorem trig148 : Contains FixedConstants.scale ⟨-137204837580029,-137200844412619⟩
    (Real.cos (1000*Real.log (148:ℝ))) ∧
    Contains FixedConstants.scale ⟨245770333989837,245772311075910⟩
      (Real.sin (1000*Real.log (148:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1406590206485713,1406590210257491⟩ cert148 = true := by decide
  have h := FixedTrigCertificate.sound cert148 FixedIntegerLogs.log148 hc
  exact h

def cert149 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1408485669163025,1408485670683001⟩ 3186

theorem trig149 : Contains FixedConstants.scale ⟨-230583242085707,-230582257042791⟩
    (Real.cos (1000*Real.log (149:ℝ))) ∧
    Contains FixedConstants.scale ⟨161429515218827,161431187778700⟩
      (Real.sin (1000*Real.log (149:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1408485669163025,1408485670683001⟩ cert149 = true := by decide
  have h := FixedTrigCertificate.sound cert149 FixedIntegerLogs.log149 hc
  exact h

def cert151 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1412238724453979,1412238725973955⟩ 3194

theorem trig151 : Contains FixedConstants.scale ⟨-278040919580311,-278040625607516⟩
    (Real.cos (1000*Real.log (151:ℝ))) ∧
    Contains FixedConstants.scale ⟨-43835609465135,-43834026990734⟩
      (Real.sin (1000*Real.log (151:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1412238724453979,1412238725973955⟩ cert151 = true := by decide
  have h := FixedTrigCertificate.sound cert151 FixedIntegerLogs.log151 hc
  exact h

def cert152 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1414096650149129,1414096655046805⟩ 3198

theorem trig152 : Contains FixedConstants.scale ⟨-250460431370894,-250458053899410⟩
    (Real.cos (1000*Real.log (152:ℝ))) ∧
    Contains FixedConstants.scale ⟨-128448396033167,-128443256695467⟩
      (Real.sin (1000*Real.log (152:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1414096650149129,1414096655046805⟩ cert152 = true := by decide
  have h := FixedTrigCertificate.sound cert152 FixedIntegerLogs.log152 hc
  exact h

def cert154 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1417776114551480,1417776118379556⟩ 3207

theorem trig154 : Contains FixedConstants.scale ⟨-156888425835291,-156884314522655⟩
    (Real.cos (1000*Real.log (154:ℝ))) ∧
    Contains FixedConstants.scale ⟨-233699319228358,-233696998938458⟩
      (Real.sin (1000*Real.log (154:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1417776114551480,1417776118379556⟩ cert154 = true := by decide
  have h := FixedTrigCertificate.sound cert154 FixedIntegerLogs.log154 hc
  exact h

def cert155 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1419597965999467,1419597968645347⟩ 3211

theorem trig155 : Contains FixedConstants.scale ⟨-110102297399648,-110099523421013⟩
    (Real.cos (1000*Real.log (155:ℝ))) ∧
    Contains FixedConstants.scale ⟨-259048725351142,-259047605629873⟩
      (Real.sin (1000*Real.log (155:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1419597965999467,1419597968645347⟩ cert155 = true := by decide
  have h := FixedTrigCertificate.sound cert155 FixedIntegerLogs.log155 hc
  exact h

def cert157 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1423206669539415,1423206671059391⟩ 3219

theorem trig157 : Contains FixedConstants.scale ⟨-41387631053413,-41386049258015⟩
    (Real.cos (1000*Real.log (157:ℝ))) ∧
    Contains FixedConstants.scale ⟨-278415822285470,-278415541686139⟩
      (Real.sin (1000*Real.log (157:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1423206669539415,1423206671059391⟩ cert157 = true := by decide
  have h := FixedTrigCertificate.sound cert157 FixedIntegerLogs.log157 hc
  exact h

def cert158 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1424993817689445,1424993820335321⟩ 3223

theorem trig158 : Contains FixedConstants.scale ⟨-22924100661460,-22921395556749⟩
    (Real.cos (1000*Real.log (158:ℝ))) ∧
    Contains FixedConstants.scale ⟨-280540169032925,-280539897024134⟩
      (Real.sin (1000*Real.log (158:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1424993817689445,1424993820335321⟩ cert158 = true := by decide
  have h := FixedTrigCertificate.sound cert158 FixedIntegerLogs.log158 hc
  exact h

def cert160 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1428534427866361,1428534435015837⟩ 3231

theorem trig160 : Contains FixedConstants.scale ⟨-19442729102980,-19435517636698⟩
    (Real.cos (1000*Real.log (160:ℝ))) ∧
    Contains FixedConstants.scale ⟨-280803200747824,-280802650304810⟩
      (Real.sin (1000*Real.log (160:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1428534427866361,1428534435015837⟩ cert160 = true := by decide
  have h := FixedTrigCertificate.sound cert160 FixedIntegerLogs.log160 hc
  exact h

def cert161 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1430288173938034,1430288176640210⟩ 3235

theorem trig161 : Contains FixedConstants.scale ⟨-34186976487004,-34184211333440⟩
    (Real.cos (1000*Real.log (161:ℝ))) ∧
    Contains FixedConstants.scale ⟨-279391509048751,-279391123757468⟩
      (Real.sin (1000*Real.log (161:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1430288173938034,1430288176640210⟩ cert161 = true := by decide
  have h := FixedTrigCertificate.sound cert161 FixedIntegerLogs.log161 hc
  exact h

def cert163 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1433763218377589,1433763219897567⟩ 3243

theorem trig163 : Contains FixedConstants.scale ⟨-94475712348424,-94474106219217⟩
    (Real.cos (1000*Real.log (163:ℝ))) ∧
    Contains FixedConstants.scale ⟨-265146764848810,-265146188264703⟩
      (Real.sin (1000*Real.log (163:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1433763218377589,1433763219897567⟩ cert163 = true := by decide
  have h := FixedTrigCertificate.sound cert163 FixedIntegerLogs.log163 hc
  exact h

def cert164 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1435484782108959,1435484785880735⟩ 3247

theorem trig164 : Contains FixedConstants.scale ⟨-137226238974116,-137222245751552⟩
    (Real.cos (1000*Real.log (164:ℝ))) ∧
    Contains FixedConstants.scale ⟨-245760362617743,-245758385203916⟩
      (Real.sin (1000*Real.log (164:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1435484782108959,1435484785880735⟩ cert164 = true := by decide
  have h := FixedTrigCertificate.sound cert164 FixedIntegerLogs.log164 hc
  exact h

def cert166 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1438896642345397,1438896644991273⟩ 3254

theorem trig166 : Contains FixedConstants.scale ⟨-229651609482019,-229649921240362⟩
    (Real.cos (1000*Real.log (166:ℝ))) ∧
    Contains FixedConstants.scale ⟨-162754896608739,-162752023594820⟩
      (Real.sin (1000*Real.log (166:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1438896642345397,1438896644991273⟩ cert166 = true := by decide
  have h := FixedTrigCertificate.sound cert166 FixedIntegerLogs.log166 hc
  exact h

def cert167 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1440587188390777,1440587189910753⟩ 3258

theorem trig167 : Contains FixedConstants.scale ⟨-265420308766099,-265419736602536⟩
    (Real.cos (1000*Real.log (167:ℝ))) ∧
    Contains FixedConstants.scale ⟨-93704453073806,-93702847454538⟩
      (Real.sin (1000*Real.log (167:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1440587188390777,1440587189910753⟩ cert167 = true := by decide
  have h := FixedTrigCertificate.sound cert167 FixedIntegerLogs.log167 hc
  exact h

def cert169 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1443938119954940,1443938122657116⟩ 3266

theorem trig169 : Contains FixedConstants.scale ⟨-267000985010088,-267000058348983⟩
    (Real.cos (1000*Real.log (169:ℝ))) ∧
    Contains FixedConstants.scale ⟨89099012184876,89101817621526⟩
      (Real.sin (1000*Real.log (169:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1443938119954940,1443938122657116⟩ cert169 = true := by decide
  have h := FixedTrigCertificate.sound cert169 FixedIntegerLogs.log169 hc
  exact h

def cert170 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1445598743569081,1445598747340861⟩ 3270

theorem trig170 : Contains FixedConstants.scale ⟨-214275311243177,-214272591929827⟩
    (Real.cos (1000*Real.log (170:ℝ))) ∧
    Contains FixedConstants.scale ⟨182521450752607,182525599645235⟩
      (Real.sin (1000*Real.log (170:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1445598743569081,1445598747340861⟩ cert170 = true := by decide
  have h := FixedTrigCertificate.sound cert170 FixedIntegerLogs.log170 hc
  exact h

def cert172 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1448890886089000,1448890889917072⟩ 3277

theorem trig172 : Contains FixedConstants.scale ⟨1429635925221,1433520310360⟩
    (Real.cos (1000*Real.log (172:ℝ))) ∧
    Contains FixedConstants.scale ⟨281471298304335,281471374068949⟩
      (Real.sin (1000*Real.log (172:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1448890886089000,1448890889917072⟩ cert172 = true := by decide
  have h := FixedTrigCertificate.sound cert172 FixedIntegerLogs.log172 hc
  exact h

def cert173 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1450522630775184,1450522632351458⟩ 3281

theorem trig173 : Contains FixedConstants.scale ⟨132754988489173,132756685203279⟩
    (Real.cos (1000*Real.log (173:ℝ))) ∧
    Contains FixedConstants.scale ⟨248201217099451,248202047713128⟩
      (Real.sin (1000*Real.log (173:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1450522630775184,1450522632351458⟩ cert173 = true := by decide
  have h := FixedTrigCertificate.sound cert173 FixedIntegerLogs.log173 hc
  exact h

def cert175 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1453758009835361,1453758013607145⟩ 3288

theorem trig175 : Contains FixedConstants.scale ⟨281466694829219,281466779983681⟩
    (Real.cos (1000*Real.log (175:ℝ))) ∧
    Contains FixedConstants.scale ⟨2151744334939,2155572452383⟩
      (Real.sin (1000*Real.log (175:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1453758009835361,1453758013607145⟩ cert175 = true := by decide
  have h := FixedTrigCertificate.sound cert175 FixedIntegerLogs.log175 hc
  exact h

def cert176 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1455361859054712,1455361865134584⟩ 3292

theorem trig176 : Contains FixedConstants.scale ⟨235824464502439,235828033086854⟩
    (Real.cos (1000*Real.log (176:ℝ))) ∧
    Contains FixedConstants.scale ⟨-153672179649775,-153665699839429⟩
      (Real.sin (1000*Real.log (176:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1455361859054712,1455361865134584⟩ cert176 = true := by decide
  have h := FixedTrigCertificate.sound cert176 FixedIntegerLogs.log176 hc
  exact h

def cert178 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1458542402791152,1458542405493324⟩ 3299

theorem trig178 : Contains FixedConstants.scale ⟨-76037245524523,-76034453233652⟩
    (Real.cos (1000*Real.log (178:ℝ))) ∧
    Contains FixedConstants.scale ⟨-271010936483690,-271010141046804⟩
      (Real.sin (1000*Real.log (178:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1458542402791152,1458542405493324⟩ cert178 = true := by decide
  have h := FixedTrigCertificate.sound cert178 FixedIntegerLogs.log178 hc
  exact h

def cert179 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1460119298102554,1460119299678826⟩ 3302

theorem trig179 : Contains FixedConstants.scale ⟨-229684830635433,-229683802438757⟩
    (Real.cos (1000*Real.log (179:ℝ))) ∧
    Contains FixedConstants.scale ⟨-162706975023099,-162705240745614⟩
      (Real.sin (1000*Real.log (179:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1460119298102554,1460119299678826⟩ cert179 = true := by decide
  have h := FixedTrigCertificate.sound cert179 FixedIntegerLogs.log179 hc
  exact h

def cert181 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1463246830017826,1463246831594098⟩ 3309

theorem trig181 : Contains FixedConstants.scale ⟨-188124172135761,-188122394985480⟩
    (Real.cos (1000*Real.log (181:ℝ))) ∧
    Contains FixedConstants.scale ⟨209374164243089,209375375268297⟩
      (Real.sin (1000*Real.log (181:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1463246830017826,1463246831594098⟩ cert181 = true := by decide
  have h := FixedTrigCertificate.sound cert181 FixedIntegerLogs.log181 hc
  exact h

def cert182 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1464797659128026,1464797662956102⟩ 3313

theorem trig182 : Contains FixedConstants.scale ⟨11688181302548,11692066776426⟩
    (Real.cos (1000*Real.log (182:ℝ))) ∧
    Contains FixedConstants.scale ⟨281232009119946,281232224447119⟩
      (Real.sin (1000*Real.log (182:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1464797659128026,1464797662956102⟩ cert182 = true := by decide
  have h := FixedTrigCertificate.sound cert182 FixedIntegerLogs.log182 hc
  exact h

def cert184 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1467873918441266,1467873923395238⟩ 3320

theorem trig184 : Contains FixedConstants.scale ⟨279833276659558,279833868218525⟩
    (Real.cos (1000*Real.log (184:ℝ))) ∧
    Contains FixedConstants.scale ⟨-30355998128177,-30350978214919⟩
      (Real.sin (1000*Real.log (184:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1467873918441266,1467873923395238⟩ cert184 = true := by decide
  have h := FixedTrigCertificate.sound cert184 FixedIntegerLogs.log184 hc
  exact h

def cert185 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1469399532957945,1469399535603827⟩ 3323

theorem trig185 : Contains FixedConstants.scale ⟨158845590234098,158848453845695⟩
    (Real.cos (1000*Real.log (185:ℝ))) ∧
    Contains FixedConstants.scale ⟨-232370755922316,-232369112503369⟩
      (Real.sin (1000*Real.log (185:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1469399532957945,1469399535603827⟩ cert185 = true := by decide
  have h := FixedTrigCertificate.sound cert185 FixedIntegerLogs.log185 hc
  exact h

def cert187 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1472426174757432,1472426177459608⟩ 3330

theorem trig187 : Contains FixedConstants.scale ⟨-263743214076141,-263742193469236⟩
    (Real.cos (1000*Real.log (187:ℝ))) ∧
    Contains FixedConstants.scale ⟨-98327135758257,-98324319569686⟩
      (Real.sin (1000*Real.log (187:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1472426174757432,1472426177459608⟩ cert187 = true := by decide
  have h := FixedTrigCertificate.sound cert187 FixedIntegerLogs.log187 hc
  exact h

def cert188 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1473927377616372,1473927381444446⟩ 3334

theorem trig188 : Contains FixedConstants.scale ⟨-233420775422597,-233418448334579⟩
    (Real.cos (1000*Real.log (188:ℝ))) ∧
    Contains FixedConstants.scale ⟨157298444295906,157302556993720⟩
      (Real.sin (1000*Real.log (188:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1473927377616372,1473927381444446⟩ cert188 = true := by decide
  have h := FixedTrigCertificate.sound cert188 FixedIntegerLogs.log188 hc
  exact h

def cert190 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1476905976621361,1476905980393141⟩ 3340

theorem trig190 : Contains FixedConstants.scale ⟨237828780570040,237830966034480⟩
    (Real.cos (1000*Real.log (190:ℝ))) ∧
    Contains FixedConstants.scale ⟨150547358216416,150551389711860⟩
      (Real.sin (1000*Real.log (190:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1476905976621361,1476905980393141⟩ cert190 = true := by decide
  have h := FixedTrigCertificate.sound cert190 FixedIntegerLogs.log190 hc
  exact h

def cert191 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1478383540044880,1478383541621152⟩ 3344

theorem trig191 : Contains FixedConstants.scale ⟨251018901666565,251019698104226⟩
    (Real.cos (1000*Real.log (191:ℝ))) ∧
    Contains FixedConstants.scale ⟨-127348690532288,-127346999415103⟩
      (Real.sin (1000*Real.log (191:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1478383540044880,1478383541621152⟩ cert191 = true := by decide
  have h := FixedTrigCertificate.sound cert191 FixedIntegerLogs.log191 hc
  exact h

end F8Direct.FixedTrigs
