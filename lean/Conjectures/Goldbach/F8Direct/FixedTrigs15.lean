import Conjectures.Goldbach.F8Direct.FixedAutoIntervals
import Conjectures.Goldbach.F8Direct.FixedIntegerLogs15

namespace F8Direct.FixedTrigs
open FixedPoint

def cert721 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1852285246494914,1852285249309684⟩ 4189

theorem trig721 : Contains FixedConstants.scale ⟨-152681368909198,-152678341084887⟩
    (Real.cos (1000*Real.log (721:ℝ))) ∧
    Contains FixedConstants.scale ⟨236466973389017,236468643945641⟩
      (Real.sin (1000*Real.log (721:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1852285246494914,1852285249309684⟩ cert721 = true := by decide
  have h := FixedTrigCertificate.sound cert721 FixedIntegerLogs.log721 hc
  exact h

def cert722 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1852675370731023,1852675374615395⟩ 4190

theorem trig722 : Contains FixedConstants.scale ⟨-260496609823478,-260495044238628⟩
    (Real.cos (1000*Real.log (722:ℝ))) ∧
    Contains FixedConstants.scale ⟨-106632627807889,-106628588670736⟩
      (Real.sin (1000*Real.log (722:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1852675370731023,1852675374615395⟩ cert722 = true := by decide
  have h := FixedTrigCertificate.sound cert722 FixedIntegerLogs.log722 hc
  exact h

def cert724 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1853454001844720,1853454005785384⟩ 4192

theorem trig724 : Contains FixedConstants.scale ⟨281450436265337,281450544539521⟩
    (Real.cos (1000*Real.log (724:ℝ))) ∧
    Contains FixedConstants.scale ⟨3710677399560,3714674474925⟩
      (Real.sin (1000*Real.log (724:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1853454001844720,1853454005785384⟩ cert724 = true := by decide
  have h := FixedTrigCertificate.sound cert724 FixedIntegerLogs.log724 hc
  exact h

def cert725 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1853842511214779,1853842515099155⟩ 4193

theorem trig725 : Contains FixedConstants.scale ⟨49654506771784,49658467837980⟩
    (Real.cos (1000*Real.log (725:ℝ))) ∧
    Contains FixedConstants.scale ⟨277059902049030,277060647214802⟩
      (Real.sin (1000*Real.log (725:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1853842511214779,1853842515099155⟩ cert725 = true := by decide
  have h := FixedTrigCertificate.sound cert725 FixedIntegerLogs.log725 hc
  exact h

def cert727 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1854617925965586,1854617927654452⟩ 4195

theorem trig727 : Contains FixedConstants.scale ⟨-150496236095964,-150494399923775⟩
    (Real.cos (1000*Real.log (727:ℝ))) ∧
    Contains FixedConstants.scale ⟨-237864587456017,-237863578179937⟩
      (Real.sin (1000*Real.log (727:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1854617925965586,1854617927654452⟩ cert727 = true := by decide
  have h := FixedTrigCertificate.sound cert727 FixedIntegerLogs.log727 hc
  exact h

def cert728 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1855004830954920,1855004837147388⟩ 4196

theorem trig728 : Contains FixedConstants.scale ⟨203955060052622,203959829095667⟩
    (Real.cos (1000*Real.log (728:ℝ))) ∧
    Contains FixedConstants.scale ⟨-193986743828817,-193979880917011⟩
      (Real.sin (1000*Real.log (728:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1855004830954920,1855004837147388⟩ cert728 = true := by decide
  have h := FixedTrigCertificate.sound cert728 FixedIntegerLogs.log728 hc
  exact h

def cert730 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1855777054752255,1855777058636627⟩ 4197

theorem trig730 : Contains FixedConstants.scale ⟨-112807056730846,-112803005043479⟩
    (Real.cos (1000*Real.log (730:ℝ))) ∧
    Contains FixedConstants.scale ⟨257881290359214,257882948506696⟩
      (Real.sin (1000*Real.log (730:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1855777054752255,1855777058636627⟩ cert730 = true := by decide
  have h := FixedTrigCertificate.sound cert730 FixedIntegerLogs.log730 hc
  exact h

def cert731 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1856162373618614,1856162376433382⟩ 4198

theorem trig731 : Contains FixedConstants.scale ⟨-275263360257484,-275262711506601⟩
    (Real.cos (1000*Real.log (731:ℝ))) ∧
    Contains FixedConstants.scale ⟨-58809809207468,-58806917313052⟩
      (Real.sin (1000*Real.log (731:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1856162373618614,1856162376433382⟩ cert731 = true := by decide
  have h := FixedTrigCertificate.sound cert731 FixedIntegerLogs.log731 hc
  exact h

def cert733 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1856931431947824,1856931433636688⟩ 4200

theorem trig733 : Contains FixedConstants.scale ⟨275926998190984,275927390353362⟩
    (Real.cos (1000*Real.log (733:ℝ))) ∧
    Contains FixedConstants.scale ⟨-55609744129442,-55607987813997⟩
      (Real.sin (1000*Real.log (733:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1856931431947824,1856931433636688⟩ cert733 = true := by decide
  have h := FixedTrigCertificate.sound cert733 FixedIntegerLogs.log733 hc
  exact h

def cert734 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1857315173743688,1857315176558452⟩ 4201

theorem trig734 : Contains FixedConstants.scale ⟨111251578787329,111254527949219⟩
    (Real.cos (1000*Real.log (734:ℝ))) ∧
    Contains FixedConstants.scale ⟨258554849756871,258556049891278⟩
      (Real.sin (1000*Real.log (734:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1857315173743688,1857315176558452⟩ cert734 = true := by decide
  have h := FixedTrigCertificate.sound cert734 FixedIntegerLogs.log734 hc
  exact h

def cert736 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1858081090268160,1858081097586524⟩ 4202

theorem trig736 : Contains FixedConstants.scale ⟨-207111194775859,-207105689323839⟩
    (Real.cos (1000*Real.log (736:ℝ))) ∧
    Contains FixedConstants.scale ⟨-190619504594968,-190611435925271⟩
      (Real.sin (1000*Real.log (736:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1858081090268160,1858081097586524⟩ cert736 = true := by decide
  have h := FixedTrigCertificate.sound cert736 FixedIntegerLogs.log736 hc
  exact h

def cert737 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1858463271783888,1858463274598656⟩ 4203

theorem trig737 : Contains FixedConstants.scale ⟨142519448732702,142522453915592⟩
    (Real.cos (1000*Real.log (737:ℝ))) ∧
    Contains FixedConstants.scale ⟨-242726837208935,-242725286136227⟩
      (Real.sin (1000*Real.log (737:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1858463271783888,1858463274598656⟩ cert737 = true := by decide
  have h := FixedTrigCertificate.sound cert737 FixedIntegerLogs.log737 hc
  exact h

def cert739 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1859226077617464,1859226079306328⟩ 4205

theorem trig739 : Contains FixedConstants.scale ⟨-27924126685146,-27922378743432⟩
    (Real.cos (1000*Real.log (739:ℝ))) ∧
    Contains FixedConstants.scale ⟨280086400420689,280086624532887⟩
      (Real.sin (1000*Real.log (739:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1859226077617464,1859226079306328⟩ cert739 = true := by decide
  have h := FixedTrigCertificate.sound cert739 FixedIntegerLogs.log739 hc
  exact h

def cert740 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1859606704784839,1859606709795113⟩ 4206

theorem trig740 : Contains FixedConstants.scale ⟨-279479175761986,-279478522420504⟩
    (Real.cos (1000*Real.log (740:ℝ))) ∧
    Contains FixedConstants.scale ⟨33459908669714,33464987107003⟩
      (Real.sin (1000*Real.log (740:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1859606704784839,1859606709795113⟩ cert740 = true := by decide
  have h := FixedTrigCertificate.sound cert740 FixedIntegerLogs.log740 hc
  exact h

def cert742 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1860366422316572,1860366426257240⟩ 4208

theorem trig742 : Contains FixedConstants.scale ⟨238225455494596,238227725876075⟩
    (Real.cos (1000*Real.log (742:ℝ))) ∧
    Contains FixedConstants.scale ⟨-149922929912071,-149918722435268⟩
      (Real.sin (1000*Real.log (742:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1860366422316572,1860366426257240⟩ cert742 = true := by decide
  have h := FixedTrigCertificate.sound cert742 FixedIntegerLogs.log742 hc
  exact h

def cert743 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1860745514379342,1860745516068208⟩ 4208

theorem trig743 : Contains FixedConstants.scale ⟨199091207025280,199092590652581⟩
    (Real.cos (1000*Real.log (743:ℝ))) ∧
    Contains FixedConstants.scale ⟨198972858497818,198974782585832⟩
      (Real.sin (1000*Real.log (743:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1860745514379342,1860745516068208⟩ cert743 = true := by decide
  have h := FixedTrigCertificate.sound cert743 FixedIntegerLogs.log743 hc
  exact h

def cert745 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1861502167462151,1861502170220623⟩ 4210

theorem trig745 : Contains FixedConstants.scale ⟨-266133889713754,-266132918450263⟩
    (Real.cos (1000*Real.log (745:ℝ))) ∧
    Contains FixedConstants.scale ⟨-91659349791906,-91656484165713⟩
      (Real.sin (1000*Real.log (745:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1861502167462151,1861502170220623⟩ cert745 = true := by decide
  have h := FixedTrigCertificate.sound cert745 FixedIntegerLogs.log745 hc
  exact h

def cert746 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1861879732852694,1861879735667458⟩ 4211

theorem trig746 : Contains FixedConstants.scale ⟨28734308896209,28737184866370⟩
    (Real.cos (1000*Real.log (746:ℝ))) ∧
    Contains FixedConstants.scale ⟨-280004492336453,-280004148180716⟩
      (Real.sin (1000*Real.log (746:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1861879732852694,1861879735667458⟩ cert746 = true := by decide
  have h := FixedTrigCertificate.sound cert746 FixedIntegerLogs.log746 hc
  exact h

def cert748 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1862633346584326,1862633351650894⟩ 4213

theorem trig748 : Contains FixedConstants.scale ⟨99666421309013,99671655525743⟩
    (Real.cos (1000*Real.log (748:ℝ))) ∧
    Contains FixedConstants.scale ⟨263237056123238,263238946334430⟩
      (Real.sin (1000*Real.log (748:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1862633346584326,1862633351650894⟩ cert748 = true := by decide
  have h := FixedTrigCertificate.sound cert748 FixedIntegerLogs.log748 hc
  exact h

def cert749 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1863009399825812,1863009402640580⟩ 4214

theorem trig749 : Contains FixedConstants.scale ⟨-232829453702486,-232827717136637⟩
    (Real.cos (1000*Real.log (749:ℝ))) ∧
    Contains FixedConstants.scale ⟨158172473946734,158175515066183⟩
      (Real.sin (1000*Real.log (749:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1863009399825812,1863009402640580⟩ cert749 = true := by decide
  have h := FixedTrigCertificate.sound cert749 FixedIntegerLogs.log749 hc
  exact h

def cert751 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1863760000772650,1863760002461514⟩ 4215

theorem trig751 : Contains FixedConstants.scale ⟨134731492039982,134733308205788⟩
    (Real.cos (1000*Real.log (751:ℝ))) ∧
    Contains FixedConstants.scale ⟨-247134710601308,-247133811189960⟩
      (Real.sin (1000*Real.log (751:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1863760000772650,1863760002461514⟩ cert751 = true := by decide
  have h := FixedTrigCertificate.sound cert751 FixedIntegerLogs.log751 hc
  exact h

def cert752 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1864134549443266,1864134555635732⟩ 4216

theorem trig752 : Contains FixedConstants.scale ⟨272085259415591,272086919642823⟩
    (Real.cos (1000*Real.log (752:ℝ))) ∧
    Contains FixedConstants.scale ⟨72089298115833,72095616349816⟩
      (Real.sin (1000*Real.log (752:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1864134549443266,1864134555635732⟩ cert752 = true := by decide
  have h := FixedTrigCertificate.sound cert752 FixedIntegerLogs.log752 hc
  exact h

def cert754 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1864882160507444,1864882164448112⟩ 4218

theorem trig754 : Contains FixedConstants.scale ⟨-274283686462185,-274282737447417⟩
    (Real.cos (1000*Real.log (754:ℝ))) ∧
    Contains FixedConstants.scale ⟨63218884253393,63222915010737⟩
      (Real.sin (1000*Real.log (754:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1864882160507444,1864882164448112⟩ cert754 = true := by decide
  have h := FixedTrigCertificate.sound cert754 FixedIntegerLogs.log754 hc
  exact h

def cert755 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1865255222753105,1865255225511577⟩ 4219

theorem trig755 : Contains FixedConstants.scale ⟨-127967615868540,-127964697549082⟩
    (Real.cos (1000*Real.log (755:ℝ))) ∧
    Contains FixedConstants.scale ⟨-250705336631860,-250703978285884⟩
      (Real.sin (1000*Real.log (755:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1865255222753105,1865255225511577⟩ cert755 = true := by decide
  have h := FixedTrigCertificate.sound cert755 FixedIntegerLogs.log755 hc
  exact h

def cert757 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1865999866517980,1865999868206844⟩ 4220

theorem trig757 : Contains FixedConstants.scale ⟨231872150116869,231873224756496⟩
    (Real.cos (1000*Real.log (757:ℝ))) ∧
    Contains FixedConstants.scale ⟨159571064027039,159572913326442⟩
      (Real.sin (1000*Real.log (757:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1865999866517980,1865999868206844⟩ cert757 = true := by decide
  have h := FixedTrigCertificate.sound cert757 FixedIntegerLogs.log757 hc
  exact h

def cert758 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1866371450136620,1866371452951384⟩ 4221

theorem trig758 : Contains FixedConstants.scale ⟨-97071081291426,-97068151712177⟩
    (Real.cos (1000*Real.log (758:ℝ))) ∧
    Contains FixedConstants.scale ⟨264207069053837,264208116442766⟩
      (Real.sin (1000*Real.log (758:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1866371450136620,1866371452951384⟩ cert758 = true := by decide
  have h := FixedTrigCertificate.sound cert758 FixedIntegerLogs.log758 hc
  exact h

def cert760 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1867113148448255,1867113154584427⟩ 4223

theorem trig760 : Contains FixedConstants.scale ⟨-43305614897994,-43299398002048⟩
    (Real.cos (1000*Real.log (760:ℝ))) ∧
    Contains FixedConstants.scale ⟨-278124674729161,-278123670671154⟩
      (Real.sin (1000*Real.log (760:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1867113148448255,1867113154584427⟩ cert760 = true := by decide
  have h := FixedTrigCertificate.sound cert760 FixedIntegerLogs.log760 hc
  exact h

def cert761 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1867483269037882,1867483270726746⟩ 4224

theorem trig761 : Contains FixedConstants.scale ⟨258109536545012,258110285881166⟩
    (Real.cos (1000*Real.log (761:ℝ))) ∧
    Contains FixedConstants.scale ⟨-112283736896368,-112281943942895⟩
      (Real.sin (1000*Real.log (761:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1867483269037882,1867483270726746⟩ cert761 = true := by decide
  have h := FixedTrigCertificate.sound cert761 FixedIntegerLogs.log761 hc
  exact h

def cert763 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1868222048364798,1868222051179566⟩ 4225

theorem trig763 : Contains FixedConstants.scale ⟨-168897654634597,-168894585213252⟩
    (Real.cos (1000*Real.log (763:ℝ))) ∧
    Contains FixedConstants.scale ⟨225170697193147,225172565798097⟩
      (Real.sin (1000*Real.log (763:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1868222048364798,1868222051179566⟩ cert763 = true := by decide
  have h := FixedTrigCertificate.sound cert763 FixedIntegerLogs.log763 hc
  exact h

def cert764 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1868590711871774,1868590715812438⟩ 4226

theorem trig764 : Contains FixedConstants.scale ⟨-261133537473512,-261131973736362⟩
    (Real.cos (1000*Real.log (764:ℝ))) ∧
    Contains FixedConstants.scale ⟨-105063202708561,-105059108945209⟩
      (Real.sin (1000*Real.log (764:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1868590711871774,1868590715812438⟩ cert764 = true := by decide
  have h := FixedTrigCertificate.sound cert764 FixedIntegerLogs.log764 hc
  exact h

def cert766 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1869326595145860,1869326597960624⟩ 4228

theorem trig766 : Contains FixedConstants.scale ⟨278533110055233,278533573647294⟩
    (Real.cos (1000*Real.log (766:ℝ))) ∧
    Contains FixedConstants.scale ⟨-40588876797182,-40585995903149⟩
      (Real.sin (1000*Real.log (766:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1869326595145860,1869326597960624⟩ cert766 = true := by decide
  have h := FixedTrigCertificate.sound cert766 FixedIntegerLogs.log766 hc
  exact h

def cert767 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1869693816302086,1869693819116854⟩ 4229

theorem trig767 : Contains FixedConstants.scale ⟨112420245582314,112423196512003⟩
    (Real.cos (1000*Real.log (767:ℝ))) ∧
    Contains FixedConstants.scale ⟨258048844549273,258050057425411⟩
      (Real.sin (1000*Real.log (767:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1869693816302086,1869693819116854⟩ cert767 = true := by decide
  have h := FixedTrigCertificate.sound cert767 FixedIntegerLogs.log767 hc
  exact h

end F8Direct.FixedTrigs
