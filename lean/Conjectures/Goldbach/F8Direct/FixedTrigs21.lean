import Conjectures.Goldbach.F8Direct.FixedAutoIntervals
import Conjectures.Goldbach.F8Direct.FixedIntegerLogs21

namespace F8Direct.FixedTrigs
open FixedPoint

def cert1009 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1946882198417620,1946882200106484⟩ 4403

theorem trig1009 : Contains FixedConstants.scale ⟨134647248008234,134649064075989⟩
    (Real.cos (1000*Real.log (1009:ℝ))) ∧
    Contains FixedConstants.scale ⟨-247180619790395,-247179720955149⟩
      (Real.sin (1000*Real.log (1009:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1946882198417620,1946882200106484⟩ cert1009 = true := by decide
  have h := FixedTrigCertificate.sound cert1009 FixedIntegerLogs.log1009 hc
  exact h

def cert1010 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1947161023443028,1947161027383696⟩ 4404

theorem trig1010 : Contains FixedConstants.scale ⟨280542475453827,280542852572189⟩
    (Real.cos (1000*Real.log (1010:ℝ))) ∧
    Contains FixedConstants.scale ⟨-22892526623385,-22888525303523⟩
      (Real.sin (1000*Real.log (1010:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1947161023443028,1947161027383696⟩ cert1010 = true := by decide
  have h := FixedTrigCertificate.sound cert1010 FixedIntegerLogs.log1010 hc
  exact h

def cert1012 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1947717847928743,1947717853051607⟩ 4405

theorem trig1012 : Contains FixedConstants.scale ⟨-90154855720279,-90149585318987⟩
    (Real.cos (1000*Real.log (1012:ℝ))) ∧
    Contains FixedConstants.scale ⟨266646356178291,266648082735564⟩
      (Real.sin (1000*Real.log (1012:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1947717847928743,1947717853051607⟩ cert1012 = true := by decide
  have h := FixedTrigCertificate.sound cert1012 FixedIntegerLogs.log1012 hc
  exact h

def cert1013 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1947995849629842,1947995851318706⟩ 4406

theorem trig1013 : Contains FixedConstants.scale ⟨-272222714256524,-272222223729110⟩
    (Real.cos (1000*Real.log (1013:ℝ))) ∧
    Contains FixedConstants.scale ⟨71574881364697,71576645194973⟩
      (Real.sin (1000*Real.log (1013:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1947995849629842,1947995851318706⟩ cert1013 = true := by decide
  have h := FixedTrigCertificate.sound cert1013 FixedIntegerLogs.log1013 hc
  exact h

def cert1015 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1948551026152762,1948551030093434⟩ 4407

theorem trig1015 : Contains FixedConstants.scale ⟨40523957723473,40527968416766⟩
    (Real.cos (1000*Real.log (1015:ℝ))) ∧
    Contains FixedConstants.scale ⟨-278542605529867,-278541979888454⟩
      (Real.sin (1000*Real.log (1015:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1948551026152762,1948551030093434⟩ cert1015 = true := by decide
  have h := FixedTrigCertificate.sound cert1015 FixedIntegerLogs.log1015 hc
  exact h

def cert1016 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1948828204318988,1948828209385552⟩ 4408

theorem trig1016 : Contains FixedConstants.scale ⟨254474012792840,254476306620445⟩
    (Real.cos (1000*Real.log (1016:ℝ))) ∧
    Contains FixedConstants.scale ⟨-120296267057967,-120290977926237⟩
      (Real.sin (1000*Real.log (1016:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1948828204318988,1948828209385552⟩ cert1016 = true := by decide
  have h := FixedTrigCertificate.sound cert1016 FixedIntegerLogs.log1016 hc
  exact h

def cert1018 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1949381745400494,1949381748215258⟩ 4409

theorem trig1018 : Contains FixedConstants.scale ⟨12887790650763,12890662696463⟩
    (Real.cos (1000*Real.log (1018:ℝ))) ∧
    Contains FixedConstants.scale ⟨281179619219209,281179804452316⟩
      (Real.sin (1000*Real.log (1018:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1949381745400494,1949381748215258⟩ cert1018 = true := by decide
  have h := FixedTrigCertificate.sound cert1018 FixedIntegerLogs.log1018 hc
  exact h

def cert1019 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1949658108260274,1949658109949138⟩ 4410

theorem trig1019 : Contains FixedConstants.scale ⟨-226646837798608,-226645708981977⟩
    (Real.cos (1000*Real.log (1019:ℝ))) ∧
    Contains FixedConstants.scale ⟨166911111245028,166912972129125⟩
      (Real.sin (1000*Real.log (1019:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1949658108260274,1949658109949138⟩ cert1019 = true := by decide
  have h := FixedTrigCertificate.sound cert1019 FixedIntegerLogs.log1019 hc
  exact h

def cert1021 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1950210020156142,1950210021845006⟩ 4411

theorem trig1021 : Contains FixedConstants.scale ⟨-68214162418442,-68212400341361⟩
    (Real.cos (1000*Real.log (1021:ℝ))) ∧
    Contains FixedConstants.scale ⟨-273084673726772,-273084204028081⟩
      (Real.sin (1000*Real.log (1021:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1950210020156142,1950210021845006⟩ cert1021 = true := by decide
  have h := FixedTrigCertificate.sound cert1021 FixedIntegerLogs.log1021 hc
  exact h

def cert1022 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1950485569690238,1950485573630906⟩ 4411

theorem trig1022 : Contains FixedConstants.scale ⟨188578628267252,188582988906922⟩
    (Real.cos (1000*Real.log (1022:ℝ))) ∧
    Contains FixedConstants.scale ⟨-208964254150994,-208961302386488⟩
      (Real.sin (1000*Real.log (1022:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1950485569690238,1950485573630906⟩ cert1022 = true := by decide
  have h := FixedTrigCertificate.sound cert1022 FixedIntegerLogs.log1022 hc
  exact h

def cert1024 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1951035859134470,1951035870956430⟩ 4413

theorem trig1024 : Contains FixedConstants.scale ⟨123029798951583,123042084586017⟩
    (Real.cos (1000*Real.log (1024:ℝ))) ∧
    Contains FixedConstants.scale ⟨253157957030394,253163362020859⟩
      (Real.sin (1000*Real.log (1024:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1951035859134470,1951035870956430⟩ cert1024 = true := by decide
  have h := FixedTrigCertificate.sound cert1024 FixedIntegerLogs.log1024 hc
  exact h

def cert1025 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1951310606880317,1951310610764693⟩ 4413

theorem trig1025 : Contains FixedConstants.scale ⟨-140764565696843,-140760445015835⟩
    (Real.cos (1000*Real.log (1025:ℝ))) ∧
    Contains FixedConstants.scale ⟨243748989706953,243751080681328⟩
      (Real.sin (1000*Real.log (1025:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1951310606880317,1951310610764693⟩ cert1025 = true := by decide
  have h := FixedTrigCertificate.sound cert1025 FixedIntegerLogs.log1025 hc
  exact h

def cert1027 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1951859291753468,1951859294568236⟩ 4415

theorem trig1027 : Contains FixedConstants.scale ⟨-174478524020157,-174475438522620⟩
    (Real.cos (1000*Real.log (1027:ℝ))) ∧
    Contains FixedConstants.scale ⟨-220876378285521,-220874439067020⟩
      (Real.sin (1000*Real.log (1027:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1951859291753468,1951859294568236⟩ cert1027 = true := by decide
  have h := FixedTrigCertificate.sound cert1027 FixedIntegerLogs.log1027 hc
  exact h

def cert1028 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1952133232795318,1952133236735982⟩ 4415

theorem trig1028 : Contains FixedConstants.scale ⟨84432553436467,84436611643105⟩
    (Real.cos (1000*Real.log (1028:ℝ))) ∧
    Contains FixedConstants.scale ⟨-268513130546563,-268511873646881⟩
      (Real.sin (1000*Real.log (1028:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1952133232795318,1952133236735982⟩ cert1028 = true := by decide
  have h := FixedTrigCertificate.sound cert1028 FixedIntegerLogs.log1028 hc
  exact h

def cert1030 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1952680317470378,1952680321411048⟩ 4416

theorem trig1030 : Contains FixedConstants.scale ⟨219307323799421,219310051470521⟩
    (Real.cos (1000*Real.log (1030:ℝ))) ∧
    Contains FixedConstants.scale ⟨176440083624582,176444389054074⟩
      (Real.sin (1000*Real.log (1030:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1952680317470378,1952680321411048⟩ cert1030 = true := by decide
  have h := FixedTrigCertificate.sound cert1030 FixedIntegerLogs.log1030 hc
  exact h

def cert1031 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1952953462699922,1952953464388786⟩ 4417

theorem trig1031 : Contains FixedConstants.scale ⟨-21683497011310,-21681750176017⟩
    (Real.cos (1000*Real.log (1031:ℝ))) ∧
    Contains FixedConstants.scale ⟨280638511260766,280638697781787⟩
      (Real.sin (1000*Real.log (1031:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1952953462699922,1952953464388786⟩ cert1031 = true := by decide
  have h := FixedTrigCertificate.sound cert1031 FixedIntegerLogs.log1031 hc
  exact h

def cert1033 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1953498957011566,1953498958700430⟩ 4418

theorem trig1033 : Contains FixedConstants.scale ⟨-254147795865027,-254146989130083⟩
    (Real.cos (1000*Real.log (1033:ℝ))) ∧
    Contains FixedConstants.scale ⟨-120985467473428,-120983666197495⟩
      (Real.sin (1000*Real.log (1033:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1953498957011566,1953498958700430⟩ cert1033 = true := by decide
  have h := FixedTrigCertificate.sound cert1033 FixedIntegerLogs.log1033 hc
  exact h

def cert1034 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1953771307103849,1953771311100815⟩ 4419

theorem trig1034 : Contains FixedConstants.scale ⟨-44544044810897,-44539974703632⟩
    (Real.cos (1000*Real.log (1034:ℝ))) ∧
    Contains FixedConstants.scale ⟨-277928703187265,-277928011720890⟩
      (Real.sin (1000*Real.log (1034:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1953771307103849,1953771311100815⟩ cert1034 = true := by decide
  have h := FixedTrigCertificate.sound cert1034 FixedIntegerLogs.log1034 hc
  exact h

def cert1036 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1954315219722822,1954315224789392⟩ 4420

theorem trig1036 : Contains FixedConstants.scale ⟨275714044152192,275715127235235⟩
    (Real.cos (1000*Real.log (1036:ℝ))) ∧
    Contains FixedConstants.scale ⟨56651015460776,56656173080306⟩
      (Real.sin (1000*Real.log (1036:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1954315219722822,1954315224789392⟩ cert1036 = true := by decide
  have h := FixedTrigCertificate.sound cert1036 FixedIntegerLogs.log1036 hc
  exact h

def cert1037 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1954586783799560,1954586786614328⟩ 4421

theorem trig1037 : Contains FixedConstants.scale ⟨110478595373552,110481543386076⟩
    (Real.cos (1000*Real.log (1037:ℝ))) ∧
    Contains FixedConstants.scale ⟨258886091295088,258887283018313⟩
      (Real.sin (1000*Real.log (1037:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1954586783799560,1954586786614328⟩ cert1037 = true := by decide
  have h := FixedTrigCertificate.sound cert1037 FixedIntegerLogs.log1037 hc
  exact h

def cert1039 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1955129125525890,1955129127214754⟩ 4422

theorem trig1039 : Contains FixedConstants.scale ⟨-281159353853804,-281159217563952⟩
    (Real.cos (1000*Real.log (1039:ℝ))) ∧
    Contains FixedConstants.scale ⟨13326488929035,13328234721820⟩
      (Real.sin (1000*Real.log (1039:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1955129125525890,1955129127214754⟩ cert1039 = true := by decide
  have h := FixedTrigCertificate.sound cert1039 FixedIntegerLogs.log1039 hc
  exact h

def cert1040 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1955399901930384,1955399909248752⟩ 4423

theorem trig1040 : Contains FixedConstants.scale ⟨-171726153010947,-171718241772836⟩
    (Real.cos (1000*Real.log (1040:ℝ))) ∧
    Contains FixedConstants.scale ⟨-223026307957848,-223021447158869⟩
      (Real.sin (1000*Real.log (1040:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1955399901930384,1955399909248752⟩ cert1040 = true := by decide
  have h := FixedTrigCertificate.sound cert1040 FixedIntegerLogs.log1040 hc
  exact h

def cert1042 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1955940682401774,1955940685216538⟩ 4424

theorem trig1042 : Contains FixedConstants.scale ⟨268422031615983,268422948483159⟩
    (Real.cos (1000*Real.log (1042:ℝ))) ∧
    Contains FixedConstants.scale ⟨-84721758243617,-84718843127999⟩
      (Real.sin (1000*Real.log (1042:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1955940682401774,1955940685216538⟩ cert1042 = true := by decide
  have h := FixedTrigCertificate.sound cert1042 FixedIntegerLogs.log1042 hc
  exact h

def cert1043 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1956210682400134,1956210685214902⟩ 4424

theorem trig1043 : Contains FixedConstants.scale ⟨223478246867770,223480143561782⟩
    (Real.cos (1000*Real.log (1043:ℝ))) ∧
    Contains FixedConstants.scale ⟨171127689127396,171130764864764⟩
      (Real.sin (1000*Real.log (1043:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1956210682400134,1956210685214902⟩ cert1043 = true := by decide
  have h := FixedTrigCertificate.sound cert1043 FixedIntegerLogs.log1043 hc
  exact h

def cert1045 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1956749906108838,1956749910049510⟩ 4426

theorem trig1045 : Contains FixedConstants.scale ⟨-236613347490653,-236611034968065⟩
    (Real.cos (1000*Real.log (1045:ℝ))) ∧
    Contains FixedConstants.scale ⟨152453897662153,152458113355349⟩
      (Real.sin (1000*Real.log (1045:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1956749906108838,1956749910049510⟩ cert1045 = true := by decide
  have h := FixedTrigCertificate.sound cert1045 FixedIntegerLogs.log1045 hc
  exact h

def cert1046 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1957019131907688,1957019134722452⟩ 4426

theorem trig1046 : Contains FixedConstants.scale ⟨-260965936849769,-260964799331483⟩
    (Real.cos (1000*Real.log (1046:ℝ))) ∧
    Contains FixedConstants.scale ⟨-105477719722777,-105474778936683⟩
      (Real.sin (1000*Real.log (1046:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1957019131907688,1957019134722452⟩ cert1046 = true := by decide
  have h := FixedTrigCertificate.sound cert1046 FixedIntegerLogs.log1046 hc
  exact h

def cert1048 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1957556809983892,1957556815050456⟩ 4427

theorem trig1048 : Contains FixedConstants.scale ⟨186342523587098,186348100213519⟩
    (Real.cos (1000*Real.log (1048:ℝ))) ∧
    Contains FixedConstants.scale ⟨-210960599160034,-210956874281448⟩
      (Real.sin (1000*Real.log (1048:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1957556809983892,1957556815050456⟩ cert1048 = true := by decide
  have h := FixedTrigCertificate.sound cert1048 FixedIntegerLogs.log1048 hc
  exact h

def cert1049 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1957825266606502,1957825268295366⟩ 4428

theorem trig1049 : Contains FixedConstants.scale ⟨279880885075563,279881121189829⟩
    (Real.cos (1000*Real.log (1049:ℝ))) ∧
    Contains FixedConstants.scale ⟨29912109609176,29913857963188⟩
      (Real.sin (1000*Real.log (1049:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1957825266606502,1957825268295366⟩ cert1049 = true := by decide
  have h := FixedTrigCertificate.sound cert1049 FixedIntegerLogs.log1049 hc
  exact h

def cert1051 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1958361409581384,1958361411270248⟩ 4429

theorem trig1051 : Contains FixedConstants.scale ⟨-120004109791308,-120002309495032⟩
    (Real.cos (1000*Real.log (1051:ℝ))) ∧
    Contains FixedConstants.scale ⟨254611838796556,254612639012666⟩
      (Real.sin (1000*Real.log (1051:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1958361409581384,1958361411270248⟩ cert1051 = true := by decide
  have h := FixedTrigCertificate.sound cert1051 FixedIntegerLogs.log1051 hc
  exact h

def cert1052 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1958629097469202,1958629101409866⟩ 4430

theorem trig1052 : Contains FixedConstants.scale ⟨-276961240506104,-276960477511963⟩
    (Real.cos (1000*Real.log (1052:ℝ))) ∧
    Contains FixedConstants.scale ⟨50206009100041,50210027217765⟩
      (Real.sin (1000*Real.log (1052:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1958629097469202,1958629101409866⟩ cert1052 = true := by decide
  have h := FixedTrigCertificate.sound cert1052 FixedIntegerLogs.log1052 hc
  exact h

def cert1054 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1959163712970296,1959163716910964⟩ 4431

theorem trig1054 : Contains FixedConstants.scale ⟨41839830099365,41843841702159⟩
    (Real.cos (1000*Real.log (1054:ℝ))) ∧
    Contains FixedConstants.scale ⟨-278347988331687,-278347344067979⟩
      (Real.sin (1000*Real.log (1054:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1959163712970296,1959163716910964⟩ cert1054 = true := by decide
  have h := FixedTrigCertificate.sound cert1054 FixedIntegerLogs.log1054 hc
  exact h

def cert1055 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1959430640984924,1959430643799692⟩ 4432

theorem trig1055 : Contains FixedConstants.scale ⟨250534707775396,250536096414922⟩
    (Real.cos (1000*Real.log (1055:ℝ))) ∧
    Contains FixedConstants.scale ⟨-128298701540684,-128295724212880⟩
      (Real.sin (1000*Real.log (1055:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1959430640984924,1959430643799692⟩ cert1055 = true := by decide
  have h := FixedTrigCertificate.sound cert1055 FixedIntegerLogs.log1055 hc
  exact h

end F8Direct.FixedTrigs
