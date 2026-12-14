import Conjectures.Goldbach.F8Direct.FixedAutoIntervals
import Conjectures.Goldbach.F8Direct.FixedIntegerLogs11

namespace F8Direct.FixedTrigs
open FixedPoint

def cert529 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1765126321401850,1765126324216618⟩ 3992

theorem trig529 : Contains FixedConstants.scale ⟨262477608530196,262478704923299⟩
    (Real.cos (1000*Real.log (529:ℝ))) ∧
    Contains FixedConstants.scale ⟨101651765107782,101654700659992⟩
      (Real.sin (1000*Real.log (529:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1765126321401850,1765126324216618⟩ cert529 = true := by decide
  have h := FixedTrigCertificate.sound cert529 FixedIntegerLogs.log529 hc
  exact h

def cert530 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1765657907378589,1765657911262961⟩ 3993

theorem trig530 : Contains FixedConstants.scale ⟨-178578893297470,-178574639530567⟩
    (Real.cos (1000*Real.log (530:ℝ))) ∧
    Contains FixedConstants.scale ⟨217572765739905,217575493317237⟩
      (Real.sin (1000*Real.log (530:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1765657907378589,1765657911262961⟩ cert530 = true := by decide
  have h := FixedTrigCertificate.sound cert530 FixedIntegerLogs.log530 hc
  exact h

def cert532 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1766718077472791,1766718082483063⟩ 3996

theorem trig532 : Contains FixedConstants.scale ⟨272112617174875,272113969305922⟩
    (Real.cos (1000*Real.log (532:ℝ))) ∧
    Contains FixedConstants.scale ⟨-71992269947301,-71987147334323⟩
      (Real.sin (1000*Real.log (532:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1766718077472791,1766718082483063⟩ cert532 = true := by decide
  have h := FixedTrigCertificate.sound cert532 FixedIntegerLogs.log532 hc
  exact h

def cert533 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1767246670259535,1767246673018007⟩ 3997

theorem trig533 : Contains FixedConstants.scale ⟨-13649264780706,-13646448929880⟩
    (Real.cos (1000*Real.log (533:ℝ))) ∧
    Contains FixedConstants.scale ⟨281143815636957,281144005734349⟩
      (Real.sin (1000*Real.log (533:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1767246670259535,1767246673018007⟩ cert533 = true := by decide
  have h := FixedTrigCertificate.sound cert533 FixedIntegerLogs.log533 hc
  exact h

def cert535 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1768300884887829,1768300887646301⟩ 3999

theorem trig535 : Contains FixedConstants.scale ⟨170843938864230,170846953416989⟩
    (Real.cos (1000*Real.log (535:ℝ))) ∧
    Contains FixedConstants.scale ⟨-223697143063459,-223695286687887⟩
      (Real.sin (1000*Real.log (535:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1768300884887829,1768300887646301⟩ cert535 = true := by decide
  have h := FixedTrigCertificate.sound cert535 FixedIntegerLogs.log535 hc
  exact h

def cert536 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1768826514123305,1768826519133573⟩ 4001

theorem trig536 : Contains FixedConstants.scale ⟨163988841733738,163994237609489⟩
    (Real.cos (1000*Real.log (536:ℝ))) ∧
    Contains FixedConstants.scale ⟨228766718968141,228769892657885⟩
      (Real.sin (1000*Real.log (536:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1768826514123305,1768826519133573⟩ cert536 = true := by decide
  have h := FixedTrigCertificate.sound cert536 FixedIntegerLogs.log536 hc
  exact h

def cert538 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1769874840396601,1769874843155069⟩ 4003

theorem trig538 : Contains FixedConstants.scale ⟨-11014405711034,-11011590241823⟩
    (Real.cos (1000*Real.log (538:ℝ))) ∧
    Contains FixedConstants.scale ⟨-281259528878499,-281259364627969⟩
      (Real.sin (1000*Real.log (538:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1769874840396601,1769874843155069⟩ cert538 = true := by decide
  have h := FixedTrigCertificate.sound cert538 FixedIntegerLogs.log538 hc
  exact h

def cert539 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1770397541875142,1770397545815814⟩ 4004

theorem trig539 : Contains FixedConstants.scale ⟨272926373260314,272927403221007⟩
    (Real.cos (1000*Real.log (539:ℝ))) ∧
    Contains FixedConstants.scale ⟨68838929873843,68842967060292⟩
      (Real.sin (1000*Real.log (539:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1770397541875142,1770397545815814⟩ cert539 = true := by decide
  have h := FixedTrigCertificate.sound cert539 FixedIntegerLogs.log539 hc
  exact h

def cert541 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1771440044121821,1771440045754389⟩ 4007

theorem trig541 : Contains FixedConstants.scale ⟨-194241800422582,-194239949091010⟩
    (Real.cos (1000*Real.log (541:ℝ))) ∧
    Contains FixedConstants.scale ⟨-203712818164536,-203711517337896⟩
      (Real.sin (1000*Real.log (541:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1771440044121821,1771440045754389⟩ cert541 = true := by decide
  have h := FixedTrigCertificate.sound cert541 FixedIntegerLogs.log541 hc
  exact h

def cert542 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1771959849757773,1771959852516241⟩ 4008

theorem trig542 : Contains FixedConstants.scale ⟨248924347811360,248925744037130⟩
    (Real.cos (1000*Real.log (542:ℝ))) ∧
    Contains FixedConstants.scale ⟨-131395845891863,-131392921395283⟩
      (Real.sin (1000*Real.log (542:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1771959849757773,1771959852516241⟩ cert542 = true := by decide
  have h := FixedTrigCertificate.sound cert542 FixedIntegerLogs.log542 hc
  exact h

def cert544 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1772996588923743,1772996596185811⟩ 4010

theorem trig544 : Contains FixedConstants.scale ⟨-281034342557435,-281033879757974⟩
    (Real.cos (1000*Real.log (544:ℝ))) ∧
    Contains FixedConstants.scale ⟨-15751386848362,-15744064690324⟩
      (Real.sin (1000*Real.log (544:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1772996588923743,1772996596185811⟩ cert544 = true := by decide
  have h := FixedTrigCertificate.sound cert544 FixedIntegerLogs.log544 hc
  exact h

def cert545 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1773513533426815,1773513536185287⟩ 4011

theorem trig545 : Contains FixedConstants.scale ⟨89002714042427,89005576646058⟩
    (Real.cos (1000*Real.log (545:ℝ))) ∧
    Contains FixedConstants.scale ⟨-267033100289047,-267032156489673⟩
      (Real.sin (1000*Real.log (545:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1773513533426815,1773513536185287⟩ cert545 = true := by decide
  have h := FixedTrigCertificate.sound cert545 FixedIntegerLogs.log545 hc
  exact h

def cert547 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1774544579013365,1774544580645933⟩ 4014

theorem trig547 : Contains FixedConstants.scale ⟨-210188477828941,-210187232663796⟩
    (Real.cos (1000*Real.log (547:ℝ))) ∧
    Contains FixedConstants.scale ⟨187213475952188,187215312748399⟩
      (Real.sin (1000*Real.log (547:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1774544579013365,1774544580645933⟩ cert547 = true := by decide
  have h := FixedTrigCertificate.sound cert547 FixedIntegerLogs.log547 hc
  exact h

def cert548 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1775058687576891,1775058691461259⟩ 4015

theorem trig548 : Contains FixedConstants.scale ⟨-127971116841491,-127967030353864⟩
    (Real.cos (1000*Real.log (548:ℝ))) ∧
    Contains FixedConstants.scale ⟨-250704113496093,-250702223661130⟩
      (Real.sin (1000*Real.log (548:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1775058687576891,1775058691461259⟩ cert548 = true := by decide
  have h := FixedTrigCertificate.sound cert548 FixedIntegerLogs.log548 hc
  exact h

def cert550 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1776084097912623,1776084102922899⟩ 4017

theorem trig550 : Contains FixedConstants.scale ⟨-8286136588768,-8281069292303⟩
    (Real.cos (1000*Real.log (550:ℝ))) ∧
    Contains FixedConstants.scale ⟨281352958222210,281353161987321⟩
      (Real.sin (1000*Real.log (550:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1776084097912623,1776084102922899⟩ cert550 = true := by decide
  have h := FixedTrigCertificate.sound cert550 FixedIntegerLogs.log550 hc
  exact h

def cert551 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1776595407025315,1776595409783787⟩ 4018

theorem trig551 : Contains FixedConstants.scale ⟨-270886167642762,-270885352291704⟩
    (Real.cos (1000*Real.log (551:ℝ))) ∧
    Contains FixedConstants.scale ⟨-76480621762892,-76477772051081⟩
      (Real.sin (1000*Real.log (551:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1776595407025315,1776595409783787⟩ cert551 = true := by decide
  have h := FixedTrigCertificate.sound cert551 FixedIntegerLogs.log551 hc
  exact h

def cert553 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1777615245013107,1777615247771579⟩ 4020

theorem trig553 : Contains FixedConstants.scale ⟨204647836156088,204649981877224⟩
    (Real.cos (1000*Real.log (553:ℝ))) ∧
    Contains FixedConstants.scale ⟨193252146956890,193255232664134⟩
      (Real.sin (1000*Real.log (553:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1777615245013107,1777615247771579⟩ cert553 = true := by decide
  have h := FixedTrigCertificate.sound cert553 FixedIntegerLogs.log553 hc
  exact h

def cert554 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1778123781694733,1778123784453201⟩ 4022

theorem trig554 : Contains FixedConstants.scale ⟨-235730693032381,-235729041461605⟩
    (Real.cos (1000*Real.log (554:ℝ))) ∧
    Contains FixedConstants.scale ⟨153815263765499,153818234786851⟩
      (Real.sin (1000*Real.log (554:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1778123781694733,1778123784453201⟩ cert554 = true := by decide
  have h := FixedTrigCertificate.sound cert554 FixedIntegerLogs.log554 hc
  exact h

def cert556 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1779138106469849,1779138110354217⟩ 4024

theorem trig556 : Contains FixedConstants.scale ⟨279579014324702,279579521691586⟩
    (Real.cos (1000*Real.log (556:ℝ))) ∧
    Contains FixedConstants.scale ⟨-32614785228827,-32610835827830⟩
      (Real.sin (1000*Real.log (556:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1779138106469849,1779138110354217⟩ cert556 = true := by decide
  have h := FixedTrigCertificate.sound cert556 FixedIntegerLogs.log556 hc
  exact h

def cert557 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1779643902838249,1779643904470817⟩ 4025

theorem trig557 : Contains FixedConstants.scale ⟨-30907561403894,-30905869243070⟩
    (Real.cos (1000*Real.log (557:ℝ))) ∧
    Contains FixedConstants.scale ⟨279772892643443,279773128561308⟩
      (Real.sin (1000*Real.log (557:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1779643902838249,1779643904470817⟩ cert557 = true := by decide
  have h := FixedTrigCertificate.sound cert557 FixedIntegerLogs.log557 hc
  exact h

def cert559 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1780652774239576,1780652777054344⟩ 4027

theorem trig559 : Contains FixedConstants.scale ⟨147760904602273,147763921161607⟩
    (Real.cos (1000*Real.log (559:ℝ))) ∧
    Contains FixedConstants.scale ⟨-239572156605939,-239570544282282⟩
      (Real.sin (1000*Real.log (559:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1780652774239576,1780652777054344⟩ cert559 = true := by decide
  have h := FixedTrigCertificate.sound cert559 FixedIntegerLogs.log559 hc
  exact h

def cert560 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1781155855190023,1781155862452095⟩ 4028

theorem trig560 : Contains FixedConstants.scale ⟨202231798960588,202237446524378⟩
    (Real.cos (1000*Real.log (560:ℝ))) ∧
    Contains FixedConstants.scale ⟨195774730551212,195782786489378⟩
      (Real.sin (1000*Real.log (560:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1781155855190023,1781155862452095⟩ cert560 = true := by decide
  have h := FixedTrigCertificate.sound cert560 FixedIntegerLogs.log560 hc
  exact h

def cert562 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1782159334357465,1782159337115933⟩ 4031

theorem trig562 : Contains FixedConstants.scale ⟨-103920793304048,-103917912327346⟩
    (Real.cos (1000*Real.log (562:ℝ))) ∧
    Contains FixedConstants.scale ⟨-261589789996416,-261588690544842⟩
      (Real.sin (1000*Real.log (562:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1782159334357465,1782159337115933⟩ cert562 = true := by decide
  have h := FixedTrigCertificate.sound cert562 FixedIntegerLogs.log562 hc
  exact h

def cert563 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1782659735010805,1782659736643373⟩ 4032

theorem trig563 : Contains FixedConstants.scale ⟨277361782178790,277362117907614⟩
    (Real.cos (1000*Real.log (563:ℝ))) ∧
    Contains FixedConstants.scale ⟨-47943639142183,-47941942294118⟩
      (Real.sin (1000*Real.log (563:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1782659735010805,1782659736643373⟩ cert563 = true := by decide
  have h := FixedTrigCertificate.sound cert563 FixedIntegerLogs.log563 hc
  exact h

def cert565 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1783657873709075,1783657876467547⟩ 4034

theorem trig565 : Contains FixedConstants.scale ⟨-273846644794971,-273845944807971⟩
    (Real.cos (1000*Real.log (565:ℝ))) ∧
    Contains FixedConstants.scale ⟨-65088817609466,-65085977738283⟩
      (Real.sin (1000*Real.log (565:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1783657873709075,1783657876467547⟩ cert565 = true := by decide
  have h := FixedTrigCertificate.sound cert565 FixedIntegerLogs.log565 hc
  exact h

def cert566 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1784155619155707,1784155621914175⟩ 4035

theorem trig566 : Contains FixedConstants.scale ⟨117567356366085,117570257289993⟩
    (Real.cos (1000*Real.log (566:ℝ))) ∧
    Contains FixedConstants.scale ⟨-255746078355626,-255744833323268⟩
      (Real.sin (1000*Real.log (566:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1784155619155707,1784155621914175⟩ cert566 = true := by decide
  have h := FixedTrigCertificate.sound cert566 FixedIntegerLogs.log566 hc
  exact h

def cert568 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1785148476119953,1785148481130221⟩ 4038

theorem trig568 : Contains FixedConstants.scale ⟨-205156235782395,-205152397602755⟩
    (Real.cos (1000*Real.log (568:ℝ))) ∧
    Contains FixedConstants.scale ⟨192714297056301,192719852235034⟩
      (Real.sin (1000*Real.log (568:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1785148476119953,1785148481130221⟩ cert568 = true := by decide
  have h := FixedTrigCertificate.sound cert568 FixedIntegerLogs.log568 hc
  exact h

def cert569 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1785643596629007,1785643598261577⟩ 4039

theorem trig569 : Contains FixedConstants.scale ⟨-150928024076496,-150926246657494⟩
    (Real.cos (1000*Real.log (569:ℝ))) ∧
    Contains FixedConstants.scale ⟨-237590815067169,-237589834587726⟩
      (Real.sin (1000*Real.log (569:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1785643596629007,1785643598261577⟩ cert569 = true := by decide
  have h := FixedTrigCertificate.sound cert569 FixedIntegerLogs.log569 hc
  exact h

def cert571 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1786631229139509,1786631230772077⟩ 4041

theorem trig571 : Contains FixedConstants.scale ⟨55573877785769,55575577419882⟩
    (Real.cos (1000*Real.log (571:ℝ))) ∧
    Contains FixedConstants.scale ⟨275933881753533,275934262518236⟩
      (Real.sin (1000*Real.log (571:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1786631229139509,1786631230772077⟩ cert571 = true := by decide
  have h := FixedTrigCertificate.sound cert571 FixedIntegerLogs.log571 hc
  exact h

def cert572 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1787123747205288,1787123752271856⟩ 4042

theorem trig572 : Contains FixedConstants.scale ⟨-281420096334391,-281419939916372⟩
    (Real.cos (1000*Real.log (572:ℝ))) ∧
    Contains FixedConstants.scale ⟨5559443990357,5564567185145⟩
      (Real.sin (1000*Real.log (572:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1787123747205288,1787123752271856⟩ cert572 = true := by decide
  have h := FixedTrigCertificate.sound cert572 FixedIntegerLogs.log572 hc
  exact h

def cert574 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1788106209432621,1788106213316993⟩ 4044

theorem trig574 : Contains FixedConstants.scale ⟨266373041302738,266374375795509⟩
    (Real.cos (1000*Real.log (574:ℝ))) ∧
    Contains FixedConstants.scale ⟨90955181637157,90959192783009⟩
      (Real.sin (1000*Real.log (574:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1788106209432621,1788106213316993⟩ cert574 = true := by decide
  have h := FixedTrigCertificate.sound cert574 FixedIntegerLogs.log574 hc
  exact h

def cert575 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1788596157299177,1788596161183553⟩ 4045

theorem trig575 : Contains FixedConstants.scale ⟨-134676271841619,-134672168014300⟩
    (Real.cos (1000*Real.log (575:ℝ))) ∧
    Contains FixedConstants.scale ⟨247164973355538,247166967895953⟩
      (Real.sin (1000*Real.log (575:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1788596157299177,1788596161183553⟩ cert575 = true := by decide
  have h := FixedTrigCertificate.sound cert575 FixedIntegerLogs.log575 hc
  exact h

end F8Direct.FixedTrigs
