import Conjectures.Goldbach.F8Direct.FixedAutoIntervals
import Conjectures.Goldbach.F8Direct.FixedIntegerLogs00

namespace F8Direct.FixedTrigs
open FixedPoint

def cert1 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨0,0⟩ 0

theorem trig1 : Contains FixedConstants.scale ⟨281474948563158,281475004858154⟩
    (Real.cos (1000*Real.log (1:ℝ))) ∧
    Contains FixedConstants.scale ⟨-28147498,28147498⟩
      (Real.sin (1000*Real.log (1:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨0,0⟩ cert1 = true := by decide
  have h := FixedTrigCertificate.sound cert1 FixedIntegerLogs.log1 hc
  exact h

def cert2 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨195103585913447,195103587095643⟩ 441

theorem trig2 : Contains FixedConstants.scale ⟨-116315109344160,-116313834770304⟩
    (Real.cos (1000*Real.log (2:ℝ))) ∧
    Contains FixedConstants.scale ⟨256318088680305,256318648637486⟩
      (Real.sin (1000*Real.log (2:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨195103585913447,195103587095643⟩ cert2 = true := by decide
  have h := FixedTrigCertificate.sound cert2 FixedIntegerLogs.log2 hc
  exact h

def cert4 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨390207171826894,390207174191286⟩ 883

theorem trig4 : Contains FixedConstants.scale ⟨-185346564166952,-185343934554113⟩
    (Real.cos (1000*Real.log (4:ℝ))) ∧
    Contains FixedConstants.scale ⟨-211838793760109,-211837036690381⟩
      (Real.sin (1000*Real.log (4:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨390207171826894,390207174191286⟩ cert4 = true := by decide
  have h := FixedTrigCertificate.sound cert4 FixedIntegerLogs.log4 hc
  exact h

def cert5 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨453016498299126,453016499537622⟩ 1025

theorem trig5 : Contains FixedConstants.scale ⟨165447063169482,165448441075625⟩
    (Real.cos (1000*Real.log (5:ℝ))) ∧
    Contains FixedConstants.scale ⟨227716960465069,227717795272240⟩
      (Real.sin (1000*Real.log (5:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨453016498299126,453016499537622⟩ cert5 = true := by decide
  have h := FixedTrigCertificate.sound cert5 FixedIntegerLogs.log5 hc
  exact h

def cert7 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨547725013237109,547725014531901⟩ 1239

theorem trig7 : Contains FixedConstants.scale ⟨-84928290858666,-84926919403011⟩
    (Real.cos (1000*Real.log (7:ℝ))) ∧
    Contains FixedConstants.scale ⟨-268357198541803,-268356745383333⟩
      (Real.sin (1000*Real.log (7:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨547725013237109,547725014531901⟩ cert7 = true := by decide
  have h := FixedTrigCertificate.sound cert7 FixedIntegerLogs.log7 hc
  exact h

def cert8 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨585310757740341,585310761286929⟩ 1324

theorem trig8 : Contains FixedConstants.scale ⟨269495106595317,269496201334953⟩
    (Real.cos (1000*Real.log (8:ℝ))) ∧
    Contains FixedConstants.scale ⟨-81243780368688,-81240126593173⟩
      (Real.sin (1000*Real.log (8:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨585310757740341,585310761286929⟩ cert8 = true := by decide
  have h := FixedTrigCertificate.sound cert8 FixedIntegerLogs.log8 hc
  exact h

def cert10 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨648120084212573,648120086633265⟩ 1466

theorem trig10 : Contains FixedConstants.scale ⟨-275733894040570,-275733347983669⟩
    (Real.cos (1000*Real.log (10:ℝ))) ∧
    Contains FixedConstants.scale ⟨56559629784302,56562123320731⟩
      (Real.sin (1000*Real.log (10:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨648120084212573,648120086633265⟩ cert10 = true := by decide
  have h := FixedTrigCertificate.sound cert10 FixedIntegerLogs.log10 hc
  exact h

def cert11 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨674947515400924,674947516752012⟩ 1527

theorem trig11 : Contains FixedConstants.scale ⟨-183628912678676,-183627388643674⟩
    (Real.cos (1000*Real.log (11:ℝ))) ∧
    Contains FixedConstants.scale ⟨-213328579765454,-213327562546546⟩
      (Real.sin (1000*Real.log (11:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨674947515400924,674947516752012⟩ cert11 = true := by decide
  have h := FixedTrigCertificate.sound cert11 FixedIntegerLogs.log11 hc
  exact h

def cert13 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨721969059977470,721969061328558⟩ 1633

theorem trig13 : Contains FixedConstants.scale ⟨45133520375101,45134933606627⟩
    (Real.cos (1000*Real.log (13:ℝ))) ∧
    Contains FixedConstants.scale ⟨277832661821477,277832935701903⟩
      (Real.sin (1000*Real.log (13:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨721969059977470,721969061328558⟩ cert13 = true := by decide
  have h := FixedTrigCertificate.sound cert13 FixedIntegerLogs.log13 hc
  exact h

def cert14 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨742828599150556,742828601627544⟩ 1680

theorem trig14 : Contains FixedConstants.scale ⟨279467404736133,279467757032929⟩
    (Real.cos (1000*Real.log (14:ℝ))) ∧
    Contains FixedConstants.scale ⟨33555156727141,33557695910584⟩
      (Real.sin (1000*Real.log (14:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨742828599150556,742828601627544⟩ cert14 = true := by decide
  have h := FixedTrigCertificate.sound cert14 FixedIntegerLogs.log14 hc
  exact h

def cert16 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨780414343653788,780414348382572⟩ 1765

theorem trig16 : Contains FixedConstants.scale ⟨-37385615107362,-37380816030722⟩
    (Real.cos (1000*Real.log (16:ℝ))) ∧
    Contains FixedConstants.scale ⟨278981121703200,278981807898610⟩
      (Real.sin (1000*Real.log (16:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨780414343653788,780414348382572⟩ cert16 = true := by decide
  have h := FixedTrigCertificate.sound cert16 FixedIntegerLogs.log16 hc
  exact h

def cert17 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨797478659356508,797478660707596⟩ 1804

theorem trig17 : Contains FixedConstants.scale ⟨246580067911541,246580804235438⟩
    (Real.cos (1000*Real.log (17:ℝ))) ∧
    Contains FixedConstants.scale ⟨-135744060582148,-135742595446889⟩
      (Real.sin (1000*Real.log (17:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨797478659356508,797478660707596⟩ cert17 = true := by decide
  have h := FixedTrigCertificate.sound cert17 FixedIntegerLogs.log17 hc
  exact h

def cert19 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨828785892408788,828785893759876⟩ 1874

theorem trig19 : Contains FixedConstants.scale ⟨-202727231962937,-202726138844348⟩
    (Real.cos (1000*Real.log (19:ℝ))) ∧
    Contains FixedConstants.scale ⟨-195269960100814,-195268416416940⟩
      (Real.sin (1000*Real.log (19:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨828785892408788,828785893759876⟩ cert19 = true := by decide
  have h := FixedTrigCertificate.sound cert19 FixedIntegerLogs.log19 hc
  exact h

def cert20 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨843223670126020,843223673728908⟩ 1907

theorem trig20 : Contains FixedConstants.scale ⟨62434323405604,62438012708093⟩
    (Real.cos (1000*Real.log (20:ℝ))) ∧
    Contains FixedConstants.scale ⟨-274463338295957,-274462476107109⟩
      (Real.sin (1000*Real.log (20:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨843223670126020,843223673728908⟩ cert20 = true := by decide
  have h := FixedTrigCertificate.sound cert20 FixedIntegerLogs.log20 hc
  exact h

def cert22 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨870051101314371,870051103847655⟩ 1968

theorem trig22 : Contains FixedConstants.scale ⟨270142679703615,270143457282947⟩
    (Real.cos (1000*Real.log (22:ℝ))) ∧
    Contains FixedConstants.scale ⟨-79063850876596,-79061226931171⟩
      (Real.sin (1000*Real.log (22:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨870051101314371,870051103847655⟩ cert22 = true := by decide
  have h := FixedTrigCertificate.sound cert22 FixedIntegerLogs.log22 hc
  exact h

def cert23 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨882563160700925,882563162108309⟩ 1996

theorem trig23 : Contains FixedConstants.scale ⟨276684857310871,276685173617774⟩
    (Real.cos (1000*Real.log (23:ℝ))) ∧
    Contains FixedConstants.scale ⟨51705789186047,51707260885789⟩
      (Real.sin (1000*Real.log (23:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨882563160700925,882563162108309⟩ cert23 = true := by decide
  have h := FixedTrigCertificate.sound cert23 FixedIntegerLogs.log23 hc
  exact h

def cert25 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨906032996598252,906032999075244⟩ 2049

theorem trig25 : Contains FixedConstants.scale ⟨-86979694446667,-86977120214299⟩
    (Real.cos (1000*Real.log (25:ℝ))) ∧
    Contains FixedConstants.scale ⟨267698890146261,267699724612782⟩
      (Real.sin (1000*Real.log (25:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨906032996598252,906032999075244⟩ cert25 = true := by decide
  have h := FixedTrigCertificate.sound cert25 FixedIntegerLogs.log25 hc
  exact h

def cert26 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨917072645890917,917072648424201⟩ 2074

theorem trig26 : Contains FixedConstants.scale ⟨-271652978890197,-271652251376338⟩
    (Real.cos (1000*Real.log (26:ℝ))) ∧
    Contains FixedConstants.scale ⟨-73710326777254,-73707707452808⟩
      (Real.sin (1000*Real.log (26:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨917072645890917,917072648424201⟩ cert26 = true := by decide
  have h := FixedTrigCertificate.sound cert26 FixedIntegerLogs.log26 hc
  exact h

def cert28 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨937932185064003,937932188723187⟩ 2121

theorem trig28 : Contains FixedConstants.scale ⟨-146044248385440,-146040348707914⟩
    (Real.cos (1000*Real.log (28:ℝ))) ∧
    Contains FixedConstants.scale ⟨240622766310099,240624819185301⟩
      (Real.sin (1000*Real.log (28:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨937932185064003,937932188723187⟩ cert28 = true := by decide
  have h := FixedTrigCertificate.sound cert28 FixedIntegerLogs.log28 hc
  exact h

def cert29 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨947809514616527,947809516023911⟩ 2144

theorem trig29 : Contains FixedConstants.scale ⟨248155971050947,248156719180335⟩
    (Real.cos (1000*Real.log (29:ℝ))) ∧
    Contains FixedConstants.scale ⟨-132841232229175,-132839711197792⟩
      (Real.sin (1000*Real.log (29:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨947809514616527,947809516023911⟩ cert29 = true := by decide
  have h := FixedTrigCertificate.sound cert29 FixedIntegerLogs.log29 hc
  exact h

def cert31 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨966581467700341,966581469107725⟩ 2186

theorem trig31 : Contains FixedConstants.scale ⟨-274289994082688,-274289619105386⟩
    (Real.cos (1000*Real.log (31:ℝ))) ∧
    Contains FixedConstants.scale ⟨-63193019932427,-63191544194798⟩
      (Real.sin (1000*Real.log (31:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨966581467700341,966581469107725⟩ cert31 = true := by decide
  have h := FixedTrigCertificate.sound cert31 FixedIntegerLogs.log31 hc
  exact h

def cert32 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨975517929567235,975517935478215⟩ 2206

theorem trig32 : Contains FixedConstants.scale ⟨-238601452447846,-238598089799589⟩
    (Real.cos (1000*Real.log (32:ℝ))) ∧
    Contains FixedConstants.scale ⟨-149329332849506,-149323052648831⟩
      (Real.sin (1000*Real.log (32:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨975517929567235,975517935478215⟩ cert32 = true := by decide
  have h := FixedTrigCertificate.sound cert32 FixedIntegerLogs.log32 hc
  exact h

def cert34 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨992582245269955,992582247803239⟩ 2245

theorem trig34 : Contains FixedConstants.scale ⟨21715146489747,21717738588841⟩
    (Real.cos (1000*Real.log (34:ℝ))) ∧
    Contains FixedConstants.scale ⟨280635863590505,280636115528723⟩
      (Real.sin (1000*Real.log (34:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨992582245269955,992582247803239⟩ cert34 = true := by decide
  have h := FixedTrigCertificate.sound cert34 FixedIntegerLogs.log34 hc
  exact h

def cert35 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1000741511536235,1000741514069523⟩ 2263

theorem trig35 : Contains FixedConstants.scale ⟨167183868415251,167186632256563⟩
    (Real.cos (1000*Real.log (35:ℝ))) ∧
    Contains FixedConstants.scale ⟨-226445650696223,-226443982563236⟩
      (Real.sin (1000*Real.log (35:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1000741511536235,1000741514069523⟩ cert35 = true := by decide
  have h := FixedTrigCertificate.sound cert35 FixedIntegerLogs.log35 hc
  exact h

def cert37 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1016383034658819,1016383036066205⟩ 2299

theorem trig37 : Contains FixedConstants.scale ⟨-94622972634165,-94621481218556⟩
    (Real.cos (1000*Real.log (37:ℝ))) ∧
    Contains FixedConstants.scale ⟨-265094208774511,-265093669948630⟩
      (Real.sin (1000*Real.log (37:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1016383034658819,1016383036066205⟩ cert37 = true := by decide
  have h := FixedTrigCertificate.sound cert37 FixedIntegerLogs.log37 hc
  exact h

def cert38 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1023889478322235,1023889480855519⟩ 2316

theorem trig38 : Contains FixedConstants.scale ⟨261589802951378,261590817219852⟩
    (Real.cos (1000*Real.log (38:ℝ))) ∧
    Contains FixedConstants.scale ⟨-103917984994532,-103915334611146⟩
      (Real.sin (1000*Real.log (38:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1023889478322235,1023889480855519⟩ cert38 = true := by decide
  have h := FixedTrigCertificate.sound cert38 FixedIntegerLogs.log38 hc
  exact h

def cert40 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1038327256039467,1038327260824551⟩ 2348

theorem trig40 : Contains FixedConstants.scale ⟨224130791554492,224133958156268⟩
    (Real.cos (1000*Real.log (40:ℝ))) ∧
    Contains FixedConstants.scale ⟨170270251804451,170275436977245⟩
      (Real.sin (1000*Real.log (40:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1038327256039467,1038327260824551⟩ cert40 = true := by decide
  have h := FixedTrigCertificate.sound cert40 FixedIntegerLogs.log40 hc
  exact h

def cert41 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1045277610282065,1045277611689449⟩ 2364

theorem trig41 : Contains FixedConstants.scale ⟨275317420997308,275317772211661⟩
    (Real.cos (1000*Real.log (41:ℝ))) ∧
    Contains FixedConstants.scale ⟨58551662724995,58553136727823⟩
      (Real.sin (1000*Real.log (41:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1045277610282065,1045277611689449⟩ cert41 = true := by decide
  have h := FixedTrigCertificate.sound cert41 FixedIntegerLogs.log41 hc
  exact h

def cert43 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1058683714262106,1058683715725786⟩ 2394

theorem trig43 : Contains FixedConstants.scale ⟨-212778389583803,-212777287892799⟩
    (Real.cos (1000*Real.log (43:ℝ))) ∧
    Contains FixedConstants.scale ⟨-184266270961489,-184264623519866⟩
      (Real.sin (1000*Real.log (43:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1058683714262106,1058683715725786⟩ cert43 = true := by decide
  have h := FixedTrigCertificate.sound cert43 FixedIntegerLogs.log43 hc
  exact h

def cert44 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1065154687227818,1065154690943298⟩ 2409

theorem trig44 : Contains FixedConstants.scale ⟨-39637271139718,-39633486990509⟩
    (Real.cos (1000*Real.log (44:ℝ))) ∧
    Contains FixedConstants.scale ⟨278670122664838,278670703893647⟩
      (Real.sin (1000*Real.log (44:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1065154687227818,1065154690943298⟩ cert44 = true := by decide
  have h := FixedTrigCertificate.sound cert44 FixedIntegerLogs.log44 hc
  exact h

def cert46 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1077666746614372,1077666749203952⟩ 2437

theorem trig46 : Contains FixedConstants.scale ⟨-161421806097872,-161418996200914⟩
    (Real.cos (1000*Real.log (46:ℝ))) ∧
    Contains FixedConstants.scale ⟨230588896210455,230590534698503⟩
      (Real.sin (1000*Real.log (46:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1077666746614372,1077666749203952⟩ cert46 = true := by decide
  have h := FixedTrigCertificate.sound cert46 FixedIntegerLogs.log46 hc
  exact h

def cert47 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1083720205789478,1083720207253160⟩ 2451

theorem trig47 : Contains FixedConstants.scale ⟨35316787431514,35318311273704⟩
    (Real.cos (1000*Real.log (47:ℝ))) ∧
    Contains FixedConstants.scale ⟨-279250604945838,-279250364512444⟩
      (Real.sin (1000*Real.log (47:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1083720205789478,1083720207253160⟩ cert47 = true := by decide
  have h := FixedTrigCertificate.sound cert47 FixedIntegerLogs.log47 hc
  exact h

end F8Direct.FixedTrigs
