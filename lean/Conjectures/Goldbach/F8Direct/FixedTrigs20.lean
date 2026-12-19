import Conjectures.Goldbach.F8Direct.FixedAutoIntervals
import Conjectures.Goldbach.F8Direct.FixedIntegerLogs20

namespace F8Direct.FixedTrigs
open FixedPoint

def cert961 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1933162935400682,1933162938215450⟩ 4372

theorem trig961 : Contains FixedConstants.scale ⟨253100460240662,253101791404505⟩
    (Real.cos (1000*Real.log (961:ℝ))) ∧
    Contains FixedConstants.scale ⟨123156879910660,123159848180645⟩
      (Real.sin (1000*Real.log (961:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1933162935400682,1933162938215450⟩ cert961 = true := by decide
  have h := FixedTrigCertificate.sound cert961 FixedIntegerLogs.log961 hc
  exact h

def cert962 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1933455680549736,1933455684490406⟩ 4373

theorem trig962 : Contains FixedConstants.scale ⟨21898922132250,21902923084857⟩
    (Real.cos (1000*Real.log (962:ℝ))) ∧
    Contains FixedConstants.scale ⟨280621471330957,280621834550875⟩
      (Real.sin (1000*Real.log (962:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1933455680549736,1933455684490406⟩ cert962 = true := by decide
  have h := FixedTrigCertificate.sound cert962 FixedIntegerLogs.log962 hc
  exact h

def cert964 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1934040260150736,1934040264091402⟩ 4374

theorem trig964 : Contains FixedConstants.scale ⟨-256067316270652,-256065572576975⟩
    (Real.cos (1000*Real.log (964:ℝ))) ∧
    Contains FixedConstants.scale ⟨-116870098320820,-116865979847326⟩
      (Real.sin (1000*Real.log (964:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1934040260150736,1934040264091402⟩ cert964 = true := by decide
  have h := FixedTrigCertificate.sound cert964 FixedIntegerLogs.log964 hc
  exact h

def cert965 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1934332095863770,1934332098678540⟩ 4375

theorem trig965 : Contains FixedConstants.scale ⟨-29733915781069,-29731039456863⟩
    (Real.cos (1000*Real.log (965:ℝ))) ∧
    Contains FixedConstants.scale ⟨-279900413399951,-279900059221986⟩
      (Real.sin (1000*Real.log (965:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1934332095863770,1934332098678540⟩ cert965 = true := by decide
  have h := FixedTrigCertificate.sound cert965 FixedIntegerLogs.log965 hc
  exact h

def cert967 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1934914860561486,1934914862250350⟩ 4376

theorem trig967 : Contains FixedConstants.scale ⟨259933172601796,259933893964992⟩
    (Real.cos (1000*Real.log (967:ℝ))) ∧
    Contains FixedConstants.scale ⟨107993183006245,107994972151378⟩
      (Real.sin (1000*Real.log (967:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1934914860561486,1934914862250350⟩ cert967 = true := by decide
  have h := FixedTrigCertificate.sound cert967 FixedIntegerLogs.log967 hc
  exact h

def cert968 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1935205788542189,1935205794790953⟩ 4377

theorem trig968 : Contains FixedConstants.scale ⟨40231914131601,40238240641451⟩
    (Real.cos (1000*Real.log (968:ℝ))) ∧
    Contains FixedConstants.scale ⟨278583983165472,278584935753510⟩
      (Real.sin (1000*Real.log (968:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1935205788542189,1935205794790953⟩ cert968 = true := by decide
  have h := FixedTrigCertificate.sound cert968 FixedIntegerLogs.log968 hc
  exact h

def cert970 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1935786749580734,1935786753521402⟩ 4378

theorem trig970 : Contains FixedConstants.scale ⟨-264434483800466,-264433049187871⟩
    (Real.cos (1000*Real.log (970:ℝ))) ∧
    Contains FixedConstants.scale ⟨-96453817782066,-96449739982321⟩
      (Real.sin (1000*Real.log (970:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1935786749580734,1935786753521402⟩ cert970 = true := by decide
  have h := FixedTrigCertificate.sound cert970 FixedIntegerLogs.log970 hc
  exact h

def cert971 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1936076781619934,1936076783308798⟩ 4379

theorem trig971 : Contains FixedConstants.scale ⟨-53338691884128,-53336936473690⟩
    (Real.cos (1000*Real.log (971:ℝ))) ∧
    Contains FixedConstants.scale ⟨-276375369086152,-276374990813097⟩
      (Real.sin (1000*Real.log (971:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1936076781619934,1936076783308798⟩ cert971 = true := by decide
  have h := FixedTrigCertificate.sound cert971 FixedIntegerLogs.log971 hc
  exact h

def cert973 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1936655947880064,1936655950694832⟩ 4380

theorem trig973 : Contains FixedConstants.scale ⟨269219417413398,269220307378959⟩
    (Real.cos (1000*Real.log (973:ℝ))) ∧
    Contains FixedConstants.scale ⟨82149795794571,82152708191217⟩
      (Real.sin (1000*Real.log (973:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1936655947880064,1936655950694832⟩ cert973 = true := by decide
  have h := FixedTrigCertificate.sound cert973 FixedIntegerLogs.log973 hc
  exact h

def cert974 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1936945085015620,1936945087830384⟩ 4381

theorem trig974 : Contains FixedConstants.scale ⟨68928365380223,68931265244150⟩
    (Real.cos (1000*Real.log (974:ℝ))) ∧
    Contains FixedConstants.scale ⟨272904081431505,272904834118355⟩
      (Real.sin (1000*Real.log (974:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1936945085015620,1936945087830384⟩ cert974 = true := by decide
  have h := FixedTrigCertificate.sound cert974 FixedIntegerLogs.log974 hc
  exact h

def cert976 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1937522468096840,1937522474289304⟩ 4382

theorem trig976 : Contains FixedConstants.scale ⟨-273864378092754,-273862878431192⟩
    (Real.cos (1000*Real.log (976:ℝ))) ∧
    Contains FixedConstants.scale ⟨-65017578738931,-65011273755147⟩
      (Real.sin (1000*Real.log (976:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1937522468096840,1937522474289304⟩ cert976 = true := by decide
  have h := FixedTrigCertificate.sound cert976 FixedIntegerLogs.log976 hc
  exact h

def cert977 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1937810719197906,1937810720886770⟩ 4383

theorem trig977 : Contains FixedConstants.scale ⟨-86844647446174,-86842874458018⟩
    (Real.cos (1000*Real.log (977:ℝ))) ∧
    Contains FixedConstants.scale ⟨-267743311028187,-267742725008903⟩
      (Real.sin (1000*Real.log (977:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1937810719197906,1937810720886770⟩ cert977 = true := by decide
  have h := FixedTrigCertificate.sound cert977 FixedIntegerLogs.log977 hc
  exact h

def cert979 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1938386332278629,1938386335149693⟩ 4384

theorem trig979 : Contains FixedConstants.scale ⟨277854995400059,277855512633864⟩
    (Real.cos (1000*Real.log (979:ℝ))) ∧
    Contains FixedConstants.scale ⟨44994311362546,44997251073257⟩
      (Real.sin (1000*Real.log (979:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1938386332278629,1938386335149693⟩ cert979 = true := by decide
  have h := FixedTrigCertificate.sound cert979 FixedIntegerLogs.log979 hc
  exact h

def cert980 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1938673696600238,1938673702792710⟩ 4385

theorem trig980 : Contains FixedConstants.scale ⟨106833619402097,106840025794485⟩
    (Real.cos (1000*Real.log (980:ℝ))) ∧
    Contains FixedConstants.scale ⟨260410086847161,260412554158443⟩
      (Real.sin (1000*Real.log (980:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1938673696600238,1938673702792710⟩ cert980 = true := by decide
  have h := FixedTrigCertificate.sound cert980 FixedIntegerLogs.log980 hc
  exact h

def cert982 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1939247551651404,1939247554466168⟩ 4386

theorem trig982 : Contains FixedConstants.scale ⟨-280605672273328,-280605394684175⟩
    (Real.cos (1000*Real.log (982:ℝ))) ∧
    Contains FixedConstants.scale ⟨-22107931352365,-22105057390624⟩
      (Real.sin (1000*Real.log (982:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1939247551651404,1939247554466168⟩ cert982 = true := by decide
  have h := FixedTrigCertificate.sound cert982 FixedIntegerLogs.log982 hc
  exact h

def cert983 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1939534040765002,1939534042453866⟩ 4387

theorem trig983 : Contains FixedConstants.scale ⟨-128571389516607,-128569580300093⟩
    (Real.cos (1000*Real.log (983:ℝ))) ∧
    Contains FixedConstants.scale ⟨-250395702185563,-250394844637985⟩
      (Real.sin (1000*Real.log (983:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1939534040765002,1939534042453866⟩ cert983 = true := by decide
  have h := FixedTrigCertificate.sound cert983 FixedIntegerLogs.log983 hc
  exact h

def cert985 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1940106144010322,1940106146825090⟩ 4388

theorem trig985 : Contains FixedConstants.scale ⟨281452442558867,281452534434884⟩
    (Real.cos (1000*Real.log (985:ℝ))) ∧
    Contains FixedConstants.scale ⟨-3559416907839,-3556545767685⟩
      (Real.sin (1000*Real.log (985:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1940106144010322,1940106146825090⟩ cert985 = true := by decide
  have h := FixedTrigCertificate.sound cert985 FixedIntegerLogs.log985 hc
  exact h

def cert986 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1940391759886482,1940391763827150⟩ 4389

theorem trig986 : Contains FixedConstants.scale ⟨151588243602068,151592456462148⟩
    (Real.cos (1000*Real.log (986:ℝ))) ∧
    Contains FixedConstants.scale ⟨237166573085263,237168871184172⟩
      (Real.sin (1000*Real.log (986:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1940391759886482,1940391763827150⟩ cert986 = true := by decide
  have h := FixedTrigCertificate.sound cert986 FixedIntegerLogs.log986 hc
  exact h

def cert988 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1940962124213152,1940962129279720⟩ 4390

theorem trig988 : Contains FixedConstants.scale ⟨-279674506862063,-279673877148077⟩
    (Real.cos (1000*Real.log (988:ℝ))) ∧
    Contains FixedConstants.scale ⟨31785934759565,31791068447979⟩
      (Real.sin (1000*Real.log (988:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1940962124213152,1940962129279720⟩ cert988 = true := by decide
  have h := FixedTrigCertificate.sound cert988 FixedIntegerLogs.log988 hc
  exact h

def cert989 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1941246874963031,1941246877834095⟩ 4391

theorem trig989 : Contains FixedConstants.scale ⟨-175309210951314,-175306062342060⟩
    (Real.cos (1000*Real.log (989:ℝ))) ∧
    Contains FixedConstants.scale ⟨-220217695588823,-220215707867663⟩
      (Real.sin (1000*Real.log (989:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1941246874963031,1941246877834095⟩ cert989 = true := by decide
  have h := FixedTrigCertificate.sound cert989 FixedIntegerLogs.log989 hc
  exact h

def cert991 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1941815512033340,1941815513722204⟩ 4392

theorem trig991 : Contains FixedConstants.scale ⟨274509152723198,274509585524745⟩
    (Real.cos (1000*Real.log (991:ℝ))) ∧
    Contains FixedConstants.scale ⟨-62232453385542,-62230694200353⟩
      (Real.sin (1000*Real.log (991:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1941815512033340,1941815513722204⟩ cert991 = true := by decide
  have h := FixedTrigCertificate.sound cert991 FixedIntegerLogs.log991 hc
  exact h

def cert992 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1942099397267576,1942099404585940⟩ 4393

theorem trig992 : Contains FixedConstants.scale ⟨198980655026863,198988805134308⟩
    (Real.cos (1000*Real.log (992:ℝ))) ∧
    Contains FixedConstants.scale ⟨199078090947244,199083899369774⟩
      (Real.sin (1000*Real.log (992:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1942099397267576,1942099404585940⟩ cert992 = true := by decide
  have h := FixedTrigCertificate.sound cert992 FixedIntegerLogs.log992 hc
  exact h

def cert994 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1942666317530168,1942666321470836⟩ 4394

theorem trig994 : Contains FixedConstants.scale ⟨-265188127347876,-265186723870653⟩
    (Real.cos (1000*Real.log (994:ℝ))) ∧
    Contains FixedConstants.scale ⟨94357868650771,94361942819237⟩
      (Real.sin (1000*Real.log (994:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1942666317530168,1942666321470836⟩ cert994 = true := by decide
  have h := FixedTrigCertificate.sound cert994 FixedIntegerLogs.log994 hc
  exact h

def cert995 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1942949349767820,1942949352582590⟩ 4394

theorem trig995 : Contains FixedConstants.scale ⟨-221727906676737,-221725981274851⟩
    (Real.cos (1000*Real.log (995:ℝ))) ∧
    Contains FixedConstants.scale ⟨-173395097614944,-173392015313001⟩
      (Real.sin (1000*Real.log (995:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1942949349767820,1942949352582590⟩ cert995 = true := by decide
  have h := FixedTrigCertificate.sound cert995 FixedIntegerLogs.log995 hc
  exact h

def cert997 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1943514561317236,1943514563006100⟩ 4396

theorem trig997 : Contains FixedConstants.scale ⟨250968695726185,250969545697567⟩
    (Real.cos (1000*Real.log (997:ℝ))) ∧
    Contains FixedConstants.scale ⟨-127447610443822,-127445802445555⟩
      (Real.sin (1000*Real.log (997:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1943514561317236,1943514563006100⟩ cert997 = true := by decide
  have h := FixedTrigCertificate.sound cert997 FixedIntegerLogs.log997 hc
  exact h

def cert998 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1943796741205700,1943796744020464⟩ 4396

theorem trig998 : Contains FixedConstants.scale ⟨242483647622329,242485203463663⟩
    (Real.cos (1000*Real.log (998:ℝ))) ∧
    Contains FixedConstants.scale ⟨142930179792390,142933185840032⟩
      (Real.sin (1000*Real.log (998:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1943796741205700,1943796744020464⟩ cert998 = true := by decide
  have h := FixedTrigCertificate.sound cert998 FixedIntegerLogs.log998 hc
  exact h

def cert1000 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1944360252637719,1944360259899795⟩ 4398

theorem trig1000 : Contains FixedConstants.scale ⟨-231200758252422,-231196292459011⟩
    (Real.cos (1000*Real.log (1000:ℝ))) ∧
    Contains FixedConstants.scale ⟨160543317462426,160551090023089⟩
      (Real.sin (1000*Real.log (1000:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1944360252637719,1944360259899795⟩ cert1000 = true := by decide
  have h := FixedTrigCertificate.sound cert1000 FixedIntegerLogs.log1000 hc
  exact h

def cert1001 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1944641588615503,1944641592612471⟩ 4398

theorem trig1001 : Contains FixedConstants.scale ⟨-260067550736322,-260065925390775⟩
    (Real.cos (1000*Real.log (1001:ℝ))) ∧
    Contains FixedConstants.scale ⟨-107674982404580,-107670825701487⟩
      (Real.sin (1000*Real.log (1001:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1944641588615503,1944641592612471⟩ cert1001 = true := by decide
  have h := FixedTrigCertificate.sound cert1001 FixedIntegerLogs.log1001 hc
  exact h

def cert1003 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1945203415681124,1945203418495892⟩ 4400

theorem trig1003 : Contains FixedConstants.scale ⟨205364888060662,205367065911716⟩
    (Real.cos (1000*Real.log (1003:ℝ))) ∧
    Contains FixedConstants.scale ⟨-192493078651728,-192489933905354⟩
      (Real.sin (1000*Real.log (1003:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1945203415681124,1945203418495892⟩ cert1003 = true := by decide
  have h := FixedTrigCertificate.sound cert1003 FixedIntegerLogs.log1003 hc
  exact h

def cert1004 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1945483908391722,1945483912332386⟩ 4400

theorem trig1004 : Contains FixedConstants.scale ⟨273173532255585,273174547963729⟩
    (Real.cos (1000*Real.log (1004:ℝ))) ∧
    Contains FixedConstants.scale ⟨67851547273252,67855583279769⟩
      (Real.sin (1000*Real.log (1004:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1945483908391722,1945483912332386⟩ cert1004 = true := by decide
  have h := FixedTrigCertificate.sound cert1004 FixedIntegerLogs.log1004 hc
  exact h

def cert1006 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1946044058346920,1946044061161684⟩ 4401

theorem trig1006 : Contains FixedConstants.scale ⟨-173181985001534,-173178903330596⟩
    (Real.cos (1000*Real.log (1006:ℝ))) ∧
    Contains FixedConstants.scale ⟨221892474473051,221894397159301⟩
      (Real.sin (1000*Real.log (1006:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1946044058346920,1946044061161684⟩ cert1006 = true := by decide
  have h := FixedTrigCertificate.sound cert1006 FixedIntegerLogs.log1006 hc
  exact h

def cert1007 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1946323715574804,1946323718389572⟩ 4402

theorem trig1007 : Contains FixedConstants.scale ⟨-280447835208452,-280447538357119⟩
    (Real.cos (1000*Real.log (1007:ℝ))) ∧
    Contains FixedConstants.scale ⟨-24027620681963,-24024746189104⟩
      (Real.sin (1000*Real.log (1007:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1946323715574804,1946323718389572⟩ cert1007 = true := by decide
  have h := FixedTrigCertificate.sound cert1007 FixedIntegerLogs.log1007 hc
  exact h

end F8Direct.FixedTrigs
