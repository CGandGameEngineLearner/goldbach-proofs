import Conjectures.Goldbach.F8Direct.FixedAutoIntervals
import Conjectures.Goldbach.F8Direct.FixedIntegerLogs13

namespace F8Direct.FixedTrigs
open FixedPoint

def cert625 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1812065993196504,1812065998150488⟩ 4098

theorem trig625 : Contains FixedConstants.scale ⟨-227722275555624,-227719105311343⟩
    (Real.cos (1000*Real.log (625:ℝ))) ∧
    Contains FixedConstants.scale ⟨-165445864056339,-165440521338371⟩
      (Real.sin (1000*Real.log (625:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1812065993196504,1812065998150488⟩ cert625 = true := by decide
  have h := FixedTrigCertificate.sound cert625 FixedIntegerLogs.log625 hc
  exact h

def cert626 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1812515994352315,1812515997110783⟩ 4099

theorem trig626 : Contains FixedConstants.scale ⟨171735463221260,171738480275281⟩
    (Real.cos (1000*Real.log (626:ℝ))) ∧
    Contains FixedConstants.scale ⟨-223013434659848,-223011567248336⟩
      (Real.sin (1000*Real.log (626:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1812515994352315,1812515997110783⟩ cert626 = true := by decide
  have h := FixedTrigCertificate.sound cert626 FixedIntegerLogs.log626 hc
  exact h

def cert628 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1813413841366309,1813413845250677⟩ 4101

theorem trig628 : Contains FixedConstants.scale ⟨-182285275352693,-182281005370574⟩
    (Real.cos (1000*Real.log (628:ℝ))) ∧
    Contains FixedConstants.scale ⟨214477087259089,214479881693481⟩
      (Real.sin (1000*Real.log (628:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1813413841366309,1813413845250677⟩ cert628 = true := by decide
  have h := FixedTrigCertificate.sound cert628 FixedIntegerLogs.log628 hc
  exact h

def cert629 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1813861694015327,1813861696773801⟩ 4102

theorem trig629 : Contains FixedConstants.scale ⟨-210736366647380,-210734309686220⟩
    (Real.cos (1000*Real.log (629:ℝ))) ∧
    Contains FixedConstants.scale ⟨-186599444337225,-186596381674834⟩
      (Real.sin (1000*Real.log (629:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1813861694015327,1813861696773801⟩ cert629 = true := by decide
  have h := FixedTrigCertificate.sound cert629 FixedIntegerLogs.log629 hc
  exact h

def cert631 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1814755266683369,1814755268315939⟩ 4104

theorem trig631 : Contains FixedConstants.scale ⟨204460793059195,204462087547850⟩
    (Real.cos (1000*Real.log (631:ℝ))) ∧
    Contains FixedConstants.scale ⟨193451095179091,193452944820847⟩
      (Real.sin (1000*Real.log (631:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1814755266683369,1814755268315939⟩ cert631 = true := by decide
  have h := FixedTrigCertificate.sound cert631 FixedIntegerLogs.log631 hc
  exact h

def cert632 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1815200989516339,1815200994526607⟩ 4105

theorem trig632 : Contains FixedConstants.scale ⟨-196042924154582,-196037346960437⟩
    (Real.cos (1000*Real.log (632:ℝ))) ∧
    Contains FixedConstants.scale ⟨201979301869279,201983222218963⟩
      (Real.sin (1000*Real.log (632:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1815200989516339,1815200994526607⟩ cert632 = true := by decide
  have h := FixedTrigCertificate.sound cert632 FixedIntegerLogs.log632 hc
  exact h

def cert634 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1816090327801385,1816090330559853⟩ 4108

theorem trig634 : Contains FixedConstants.scale ⟨199636320493259,199638537139899⟩
    (Real.cos (1000*Real.log (634:ℝ))) ∧
    Contains FixedConstants.scale ⟨-198428018339283,-198424913434456⟩
      (Real.sin (1000*Real.log (634:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1816090327801385,1816090330559853⟩ cert634 = true := by decide
  have h := FixedTrigCertificate.sound cert634 FixedIntegerLogs.log634 hc
  exact h

def cert635 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1816533944877773,1816533947636245⟩ 4109

theorem trig635 : Contains FixedConstants.scale ⟨197374464722946,197377565635723⟩
    (Real.cos (1000*Real.log (635:ℝ))) ∧
    Contains FixedConstants.scale ⟨200674940886765,200677142985387⟩
      (Real.sin (1000*Real.log (635:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1816533944877773,1816533947636245⟩ cert635 = true := by decide
  have h := FixedTrigCertificate.sound cert635 FixedIntegerLogs.log635 hc
  exact h

def cert637 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1817419086451688,1817419090392360⟩ 4111

theorem trig637 : Contains FixedConstants.scale ⟨-196762414695620,-196758012263509⟩
    (Real.cos (1000*Real.log (637:ℝ))) ∧
    Contains FixedConstants.scale ⟨-201281418340041,-201278308748754⟩
      (Real.sin (1000*Real.log (637:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1817419086451688,1817419090392360⟩ cert637 = true := by decide
  have h := FixedTrigCertificate.sound cert637 FixedIntegerLogs.log637 hc
  exact h

def cert638 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1817860615930898,1817860619871566⟩ 4112

theorem trig638 : Contains FixedConstants.scale ⟨200851155923524,200854274099924⟩
    (Real.cos (1000*Real.log (638:ℝ))) ∧
    Contains FixedConstants.scale ⟨-197198429574960,-197194024803806⟩
      (Real.sin (1000*Real.log (638:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1817860615930898,1817860619871566⟩ cert638 = true := by decide
  have h := FixedTrigCertificate.sound cert638 FixedIntegerLogs.log638 hc
  exact h

def cert640 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1818741599693255,1818741609207123⟩ 4113

theorem trig640 : Contains FixedConstants.scale ⟨-198537166873807,-198526594633532⟩
    (Real.cos (1000*Real.log (640:ℝ))) ∧
    Contains FixedConstants.scale ⟨199528841872220,199536354198192⟩
      (Real.sin (1000*Real.log (640:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1818741599693255,1818741609207123⟩ cert640 = true := by decide
  have h := FixedTrigCertificate.sound cert640 FixedIntegerLogs.log640 hc
  exact h

def cert641 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1819181065045123,1819181066677691⟩ 4114

theorem trig641 : Contains FixedConstants.scale ⟨-201413376821156,-201412056693367⟩
    (Real.cos (1000*Real.log (641:ℝ))) ∧
    Contains FixedConstants.scale ⟨-196625144954312,-196623288412960⟩
      (Real.sin (1000*Real.log (641:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1819181065045123,1819181066677691⟩ cert641 = true := by decide
  have h := FixedTrigCertificate.sound cert641 FixedIntegerLogs.log641 hc
  exact h

def cert643 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1820057934840605,1820057936473173⟩ 4116

theorem trig643 : Contains FixedConstants.scale ⟨206517889565339,206519166515694⟩
    (Real.cos (1000*Real.log (643:ℝ))) ∧
    Contains FixedConstants.scale ⟨191253520386872,191255365394808⟩
      (Real.sin (1000*Real.log (643:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1820057934840605,1820057936473173⟩ cert643 = true := by decide
  have h := FixedTrigCertificate.sound cert643 FixedIntegerLogs.log643 hc
  exact h

def cert644 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1820495345764928,1820495350831496⟩ 4117

theorem trig644 : Contains FixedConstants.scale ⟨-187762061586208,-187756476258590⟩
    (Real.cos (1000*Real.log (644:ℝ))) ∧
    Contains FixedConstants.scale ⟨209699386372777,209703145446433⟩
      (Real.sin (1000*Real.log (644:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1820495345764928,1820495350831496⟩ cert644 = true := by decide
  have h := FixedTrigCertificate.sound cert644 FixedIntegerLogs.log644 hc
  exact h

def cert646 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1821368137678743,1821368141563115⟩ 4119

theorem trig646 : Contains FixedConstants.scale ⟨179044194794359,179048450579316⟩
    (Real.cos (1000*Real.log (646:ℝ))) ∧
    Contains FixedConstants.scale ⟨-217189253710295,-217186517716272⟩
      (Real.sin (1000*Real.log (646:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1821368137678743,1821368141563115⟩ cert646 = true := by decide
  have h := FixedTrigCertificate.sound cert646 FixedIntegerLogs.log646 hc
  exact h

def cert647 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1821803521686023,1821803523318591⟩ 4120

theorem trig647 : Contains FixedConstants.scale ⟨221422440336062,221423583580694⟩
    (Real.cos (1000*Real.log (647:ℝ))) ∧
    Contains FixedConstants.scale ⟨173780603062488,173782415105469⟩
      (Real.sin (1000*Real.log (647:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1821803521686023,1821803523318591⟩ cert647 = true := by decide
  have h := FixedTrigCertificate.sound cert647 FixedIntegerLogs.log647 hc
  exact h

def cert649 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1822672271725540,1822672274540308⟩ 4122

theorem trig649 : Contains FixedConstants.scale ⟨-230669736434510,-230667961742692⟩
    (Real.cos (1000*Real.log (649:ℝ))) ∧
    Contains FixedConstants.scale ⟨-161308823924787,-161305774867335⟩
      (Real.sin (1000*Real.log (649:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1822672271725540,1822672274540308⟩ cert649 = true := by decide
  have h := FixedTrigCertificate.sound cert649 FixedIntegerLogs.log649 hc
  exact h

def cert650 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1823105642489169,1823105647499445⟩ 4123

theorem trig650 : Contains FixedConstants.scale ⟨154042153292887,154047504645228⟩
    (Real.cos (1000*Real.log (650:ℝ))) ∧
    Contains FixedConstants.scale ⟨-235582364260292,-235579405569245⟩
      (Real.sin (1000*Real.log (650:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1823105642489169,1823105647499445⟩ cert650 = true := by decide
  have h := FixedTrigCertificate.sound cert650 FixedIntegerLogs.log650 hc
  exact h

def cert652 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1823970390204483,1823970394088853⟩ 4125

theorem trig652 : Contains FixedConstants.scale ⟨-137341441508167,-137337330443929⟩
    (Real.cos (1000*Real.log (652:ℝ))) ∧
    Contains FixedConstants.scale ⟨245694027683518,245696064268099⟩
      (Real.sin (1000*Real.log (652:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1823970390204483,1823970394088853⟩ cert652 = true := by decide
  have h := FixedTrigCertificate.sound cert652 FixedIntegerLogs.log652 hc
  exact h

def cert653 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1824401770689465,1824401772322033⟩ 4126

theorem trig653 : Contains FixedConstants.scale ⟨-250765010243757,-250764184110966⟩
    (Real.cos (1000*Real.log (653:ℝ))) ∧
    Contains FixedConstants.scale ⟨-127849532956116,-127847782929008⟩
      (Real.sin (1000*Real.log (653:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1824401770689465,1824401772322033⟩ cert653 = true := by decide
  have h := FixedTrigCertificate.sound cert653 FixedIntegerLogs.log653 hc
  exact h

def cert655 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1825262550542677,1825262553301149⟩ 4128

theorem trig655 : Contains FixedConstants.scale ⟨260551847448128,260552974094595⟩
    (Real.cos (1000*Real.log (655:ℝ))) ∧
    Contains FixedConstants.scale ⟨106490828627245,106493713130598⟩
      (Real.sin (1000*Real.log (655:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1825262550542677,1825262553301149⟩ cert655 = true := by decide
  have h := FixedTrigCertificate.sound cert655 FixedIntegerLogs.log655 hc
  exact h

def cert656 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1825691953935853,1825691960072021⟩ 4129

theorem trig656 : Contains FixedConstants.scale ⟨-94602298719985,-94595985399555⟩
    (Real.cos (1000*Real.log (656:ℝ))) ∧
    Contains FixedConstants.scale ⟨265101098298907,265103257881116⟩
      (Real.sin (1000*Real.log (656:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1825691953935853,1825691960072021⟩ cert656 = true := by decide
  have h := FixedTrigCertificate.sound cert656 FixedIntegerLogs.log656 hc
  exact h

def cert658 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1826548804940034,1826548808880704⟩ 4131

theorem trig658 : Contains FixedConstants.scale ⟨68354887239840,68358923847443⟩
    (Real.cos (1000*Real.log (658:ℝ))) ∧
    Contains FixedConstants.scale ⟨-273049034600874,-273048011628341⟩
      (Real.sin (1000*Real.log (658:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1826548804940034,1826548808880704⟩ cert658 = true := by decide
  have h := FixedTrigCertificate.sound cert658 FixedIntegerLogs.log658 hc
  exact h

def cert659 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1826976254887429,1826976256519997⟩ 4132

theorem trig659 : Contains FixedConstants.scale ⟨276242655314309,276243026879666⟩
    (Real.cos (1000*Real.log (659:ℝ))) ∧
    Contains FixedConstants.scale ⟨54018177283207,54019876314258⟩
      (Real.sin (1000*Real.log (659:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1826976254887429,1826976256519997⟩ cert659 = true := by decide
  have h := FixedTrigCertificate.sound cert659 FixedIntegerLogs.log659 hc
  exact h

def cert661 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1827829210015001,1827829211647569⟩ 4134

theorem trig661 : Contains FixedConstants.scale ⟨-280533316448472,-280533126568639⟩
    (Real.cos (1000*Real.log (661:ℝ))) ∧
    Contains FixedConstants.scale ⟨-23006804215991,-23005113528557⟩
      (Real.sin (1000*Real.log (661:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1827829210015001,1827829211647569⟩ cert661 = true := by decide
  have h := FixedTrigCertificate.sound cert661 FixedIntegerLogs.log661 hc
  exact h

def cert662 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1828254719701953,1828254722460421⟩ 4135

theorem trig662 : Contains FixedConstants.scale ⟨6400081867271,6402896870177⟩
    (Real.cos (1000*Real.log (662:ℝ))) ∧
    Contains FixedConstants.scale ⟨-281402233365399,-281402114330049⟩
      (Real.sin (1000*Real.log (662:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1828254719701953,1828254722460421⟩ cert662 = true := by decide
  have h := FixedTrigCertificate.sound cert662 FixedIntegerLogs.log662 hc
  exact h

def cert664 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1829103814172291,1829103819182559⟩ 4137

theorem trig664 : Contains FixedConstants.scale ⟨28729412509509,28734487810356⟩
    (Real.cos (1000*Real.log (664:ℝ))) ∧
    Contains FixedConstants.scale ⟨280004425558708,280004994176494⟩
      (Real.sin (1000*Real.log (664:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1829103814172291,1829103819182559⟩ cert664 = true := by decide
  have h := FixedTrigCertificate.sound cert664 FixedIntegerLogs.log664 hc
  exact h

def cert665 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1829527403945023,1829527407829399⟩ 4138

theorem trig665 : Contains FixedConstants.scale ⟨-277504973183757,-277504263691685⟩
    (Real.cos (1000*Real.log (665:ℝ))) ∧
    Contains FixedConstants.scale ⟨47107990315577,47111949321402⟩
      (Real.sin (1000*Real.log (665:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1829527403945023,1829527407829399⟩ cert665 = true := by decide
  have h := FixedTrigCertificate.sound cert665 FixedIntegerLogs.log665 hc
  exact h

def cert667 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1830372675317452,1830372678132220⟩ 4140

theorem trig667 : Contains FixedConstants.scale ⟨268335511686047,268336431424632⟩
    (Real.cos (1000*Real.log (667:ℝ))) ∧
    Contains FixedConstants.scale ⟨-84995392092194,-84992476676946⟩
      (Real.sin (1000*Real.log (667:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1830372675317452,1830372678132220⟩ cert667 = true := by decide
  have h := FixedTrigCertificate.sound cert667 FixedIntegerLogs.log667 hc
  exact h

def cert668 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1830794360217671,1830794364102039⟩ 4141

theorem trig668 : Contains FixedConstants.scale ⟨104250072664978,104254107199755⟩
    (Real.cos (1000*Real.log (668:ℝ))) ∧
    Contains FixedConstants.scale ⟨261456046373156,261457576544143⟩
      (Real.sin (1000*Real.log (668:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1830794360217671,1830794364102039⟩ cert668 = true := by decide
  have h := FixedTrigCertificate.sound cert668 FixedIntegerLogs.log668 hc
  exact h

def cert670 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1831635840595537,1831635844479909⟩ 4143

theorem trig670 : Contains FixedConstants.scale ⟨-142653786675631,-142649660543243⟩
    (Real.cos (1000*Real.log (670:ℝ))) ∧
    Contains FixedConstants.scale ⟨-242650289584592,-242648168405548⟩
      (Real.sin (1000*Real.log (670:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1831635840595537,1831635844479909⟩ cert670 = true := by decide
  have h := FixedTrigCertificate.sound cert670 FixedIntegerLogs.log670 hc
  exact h

def cert671 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1832055639843976,1832055642658744⟩ 4144

theorem trig671 : Contains FixedConstants.scale ⟨230573789239179,230575565576760⟩
    (Real.cos (1000*Real.log (671:ℝ))) ∧
    Contains FixedConstants.scale ⟨-161443405634568,-161440356230183⟩
      (Real.sin (1000*Real.log (671:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1832055639843976,1832055642658744⟩ cert671 = true := by decide
  have h := FixedTrigCertificate.sound cert671 FixedIntegerLogs.log671 hc
  exact h

end F8Direct.FixedTrigs
