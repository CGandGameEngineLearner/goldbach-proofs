import Conjectures.Goldbach.F8Direct.FixedAutoIntervals
import Conjectures.Goldbach.F8Direct.FixedIntegerLogs10

namespace F8Direct.FixedTrigs
open FixedPoint

def cert481 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1738352094636289,1738352097394763⟩ 3932

theorem trig481 : Contains FixedConstants.scale ⟨246490424458320,246491870962047⟩
    (Real.cos (1000*Real.log (481:ℝ))) ∧
    Contains FixedConstants.scale ⟨-135906862468796,-135903929476519⟩
      (Real.sin (1000*Real.log (481:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1738352094636289,1738352097394763⟩ cert481 = true := by decide
  have h := FixedTrigCertificate.sound cert481 FixedIntegerLogs.log481 hc
  exact h

def cert482 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1738936674237289,1738936676995759⟩ 3933

theorem trig482 : Contains FixedConstants.scale ⟨-609602943407,-606788174297⟩
    (Real.cos (1000*Real.log (482:ℝ))) ∧
    Contains FixedConstants.scale ⟨281474288501173,281474350756528⟩
      (Real.sin (1000*Real.log (482:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1738936674237289,1738936676995759⟩ cert482 = true := by decide
  have h := FixedTrigCertificate.sound cert482 FixedIntegerLogs.log482 hc
  exact h

def cert484 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1740102202628742,1740102207695310⟩ 3936

theorem trig484 : Contains FixedConstants.scale ⟨237058296165350,237061238387647⟩
    (Real.cos (1000*Real.log (484:ℝ))) ∧
    Contains FixedConstants.scale ⟨-151761816887398,-151756415737149⟩
      (Real.sin (1000*Real.log (484:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1740102202628742,1740102207695310⟩ cert484 = true := by decide
  have h := FixedTrigCertificate.sound cert484 FixedIntegerLogs.log484 hc
  exact h

def cert485 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1740683163667287,1740683166425759⟩ 3937

theorem trig485 : Contains FixedConstants.scale ⟨21439613848876,21442431291446⟩
    (Real.cos (1000*Real.log (485:ℝ))) ∧
    Contains FixedConstants.scale ⟨280657033109970,280657299732209⟩
      (Real.sin (1000*Real.log (485:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1740683163667287,1740683166425759⟩ cert485 = true := by decide
  have h := FixedTrigCertificate.sound cert485 FixedIntegerLogs.log485 hc
  exact h

def cert487 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1741841499102173,1741841500734741⟩ 3940

theorem trig487 : Contains FixedConstants.scale ⟨220029249995925,220030406298888⟩
    (Real.cos (1000*Real.log (487:ℝ))) ∧
    Contains FixedConstants.scale ⟨-175543033320599,-175541218239670⟩
      (Real.sin (1000*Real.log (487:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1741841499102173,1741841500734741⟩ cert487 = true := by decide
  have h := FixedTrigCertificate.sound cert487 FixedIntegerLogs.log487 hc
  exact h

def cert488 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1742418882183393,1742418887193661⟩ 3941

theorem trig488 : Contains FixedConstants.scale ⟨53962858102675,53967955803714⟩
    (Real.cos (1000*Real.log (488:ℝ))) ∧
    Contains FixedConstants.scale ⟨276252809559406,276253832429713⟩
      (Real.sin (1000*Real.log (488:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1742418882183393,1742418887193661⟩ cert488 = true := by decide
  have h := FixedTrigCertificate.sound cert488 FixedIntegerLogs.log488 hc
  exact h

def cert490 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1743570110686791,1743570115697067⟩ 3943

theorem trig490 : Contains FixedConstants.scale ⟨192986086679034,192991643634767⟩
    (Real.cos (1000*Real.log (490:ℝ))) ∧
    Contains FixedConstants.scale ⟨-204900586349608,-204896741492217⟩
      (Real.sin (1000*Real.log (490:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1743570110686791,1743570115697067⟩ cert490 = true := by decide
  have h := FixedTrigCertificate.sound cert490 FixedIntegerLogs.log490 hc
  exact h

def cert491 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1744143965737957,1744143967370525⟩ 3945

theorem trig491 : Contains FixedConstants.scale ⟨95823585773101,95825307671509⟩
    (Real.cos (1000*Real.log (491:ℝ))) ∧
    Contains FixedConstants.scale ⟨264661430744667,264662054187099⟩
      (Real.sin (1000*Real.log (491:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1744143965737957,1744143967370525⟩ cert491 = true := by decide
  have h := FixedTrigCertificate.sound cert491 FixedIntegerLogs.log491 hc
  exact h

def cert493 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1745288173973035,1745288176731507⟩ 3947

theorem trig493 : Contains FixedConstants.scale ⟨153327569531390,153330539422857⟩
    (Real.cos (1000*Real.log (493:ℝ))) ∧
    Contains FixedConstants.scale ⟨-236048198933702,-236046553072506⟩
      (Real.sin (1000*Real.log (493:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1745288173973035,1745288176731507⟩ cert493 = true := by decide
  have h := FixedTrigCertificate.sound cert493 FixedIntegerLogs.log493 hc
  exact h

def cert494 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1745858538299705,1745858542184077⟩ 3949

theorem trig494 : Contains FixedConstants.scale ⟨144515693251344,144519824880839⟩
    (Real.cos (1000*Real.log (494:ℝ))) ∧
    Contains FixedConstants.scale ⟨241541425664191,241543576817309⟩
      (Real.sin (1000*Real.log (494:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1745858538299705,1745858542184077⟩ cert494 = true := by decide
  have h := FixedTrigCertificate.sound cert494 FixedIntegerLogs.log494 hc
  exact h

def cert496 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1746995811354129,1746995817490297⟩ 3951

theorem trig496 : Contains FixedConstants.scale ⟨99058255410611,99064581009638⟩
    (Real.cos (1000*Real.log (496:ℝ))) ∧
    Contains FixedConstants.scale ⟨-263468393192716,-263466129985832⟩
      (Real.sin (1000*Real.log (496:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1746995811354129,1746995817490297⟩ cert496 = true := by decide
  have h := FixedTrigCertificate.sound cert496 FixedIntegerLogs.log496 hc
  exact h

def cert497 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1747562731616721,1747562734375193⟩ 3953

theorem trig497 : Contains FixedConstants.scale ⟨195508950130974,195512044069812⟩
    (Real.cos (1000*Real.log (497:ℝ))) ∧
    Contains FixedConstants.scale ⟨202492888021750,202495064466628⟩
      (Real.sin (1000*Real.log (497:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1747562731616721,1747562734375193⟩ cert497 = true := by decide
  have h := FixedTrigCertificate.sound cert497 FixedIntegerLogs.log497 hc
  exact h

def cert499 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1748693155292253,1748693156924821⟩ 3955

theorem trig499 : Contains FixedConstants.scale ⟨29954100426932,29955792386983⟩
    (Real.cos (1000*Real.log (499:ℝ))) ∧
    Contains FixedConstants.scale ⟨-279876630273274,-279876399908285⟩
      (Real.sin (1000*Real.log (499:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1748693155292253,1748693156924821⟩ cert499 = true := by decide
  have h := FixedTrigCertificate.sound cert499 FixedIntegerLogs.log499 hc
  exact h

def cert500 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1749256666724272,1749256672804152⟩ 3956

theorem trig500 : Contains FixedConstants.scale ⟨241735390852207,241738717847725⟩
    (Real.cos (1000*Real.log (500:ℝ))) ∧
    Contains FixedConstants.scale ⟨144188874332309,144195307889686⟩
      (Real.sin (1000*Real.log (500:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1749256666724272,1749256672804152⟩ cert500 = true := by decide
  have h := FixedTrigCertificate.sound cert500 FixedIntegerLogs.log500 hc
  exact h

def cert502 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1750380322478275,1750380325236743⟩ 3959

theorem trig502 : Contains FixedConstants.scale ⟨-51096468922705,-51093638813409⟩
    (Real.cos (1000*Real.log (502:ℝ))) ∧
    Contains FixedConstants.scale ⟨-276798867303980,-276798307481536⟩
      (Real.sin (1000*Real.log (502:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1750380322478275,1750380325236743⟩ cert502 = true := by decide
  have h := FixedTrigCertificate.sound cert502 FixedIntegerLogs.log502 hc
  exact h

def cert503 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1750940472433473,1750940474066041⟩ 3960

theorem trig503 : Contains FixedConstants.scale ⟨273625363330196,273625806083954⟩
    (Real.cos (1000*Real.log (503:ℝ))) ∧
    Contains FixedConstants.scale ⟨66008252653548,66009956807993⟩
      (Real.sin (1000*Real.log (503:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1750940472433473,1750940474066041⟩ cert503 = true := by decide
  have h := FixedTrigCertificate.sound cert503 FixedIntegerLogs.log503 hc
  exact h

def cert505 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1752057437529581,1752057440288053⟩ 3963

theorem trig505 : Contains FixedConstants.scale ⟨-136775380876627,-136772446204278⟩
    (Real.cos (1000*Real.log (505:ℝ))) ∧
    Contains FixedConstants.scale ⟨-246011010693429,-246009554452839⟩
      (Real.sin (1000*Real.log (505:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1752057437529581,1752057440288053⟩ cert505 = true := by decide
  have h := FixedTrigCertificate.sound cert505 FixedIntegerLogs.log505 hc
  exact h

def cert506 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1752614262015296,1752614265955964⟩ 3964

theorem trig506 : Contains FixedConstants.scale ⟨280069389417415,280069839661664⟩
    (Real.cos (1000*Real.log (506:ℝ))) ∧
    Contains FixedConstants.scale ⟨-28094234181473,-28090230649358⟩
      (Real.sin (1000*Real.log (506:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1752614262015296,1752614265955964⟩ cert506 = true := by decide
  have h := FixedTrigCertificate.sound cert506 FixedIntegerLogs.log506 hc
  exact h

def cert508 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1753724618405541,1753724622289909⟩ 3966

theorem trig508 : Contains FixedConstants.scale ⟨-214701153506450,-214698363806813⟩
    (Real.cos (1000*Real.log (508:ℝ))) ∧
    Contains FixedConstants.scale ⟨-182024597800756,-182020328981553⟩
      (Real.sin (1000*Real.log (508:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1753724618405541,1753724622289909⟩ cert508 = true := by decide
  have h := FixedTrigCertificate.sound cert508 FixedIntegerLogs.log508 hc
  exact h

def cert509 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1754278159487047,1754278161119615⟩ 3968

theorem trig509 : Contains FixedConstants.scale ⟨250722838430844,250723665091755⟩
    (Real.cos (1000*Real.log (509:ℝ))) ∧
    Contains FixedConstants.scale ⟨-127930596237619,-127928846125755⟩
      (Real.sin (1000*Real.log (509:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1754278159487047,1754278161119615⟩ cert509 = true := by decide
  have h := FixedTrigCertificate.sound cert509 FixedIntegerLogs.log509 hc
  exact h

def cert511 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1755381983776791,1755381986535263⟩ 3970

theorem trig511 : Contains FixedConstants.scale ⟨-268214969387005,-268214062984035⟩
    (Real.cos (1000*Real.log (511:ℝ))) ∧
    Contains FixedConstants.scale ⟨-85377865296751,-85375006657701⟩
      (Real.sin (1000*Real.log (511:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1755381983776791,1755381986535263⟩ cert511 = true := by decide
  have h := FixedTrigCertificate.sound cert511 FixedIntegerLogs.log511 hc
  exact h

def cert512 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1755932273221023,1755932283860787⟩ 3971

theorem trig512 : Contains FixedConstants.scale ⟨179686448129086,179698014981001⟩
    (Real.cos (1000*Real.log (512:ℝ))) ∧
    Contains FixedConstants.scale ⟨-216657505396035,-216650077302840⟩
      (Real.sin (1000*Real.log (512:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1755932273221023,1755932283860787⟩ cert512 = true := by decide
  have h := FixedTrigCertificate.sound cert512 FixedIntegerLogs.log512 hc
  exact h

def cert514 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1757029646881871,1757029649640339⟩ 3974

theorem trig514 : Contains FixedConstants.scale ⟨-279405673419180,-279405282418825⟩
    (Real.cos (1000*Real.log (514:ℝ))) ∧
    Contains FixedConstants.scale ⟨34068244662366,34071066201035⟩
      (Real.sin (1000*Real.log (514:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1757029646881871,1757029649640339⟩ cert514 = true := by decide
  have h := FixedTrigCertificate.sound cert514 FixedIntegerLogs.log514 hc
  exact h

def cert515 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1757576731556931,1757576734315405⟩ 3975

theorem trig515 : Contains FixedConstants.scale ⟨70046055592111,70048899535552⟩
    (Real.cos (1000*Real.log (515:ℝ))) ∧
    Contains FixedConstants.scale ⟨-272620098088512,-272619348024586⟩
      (Real.sin (1000*Real.log (515:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1757576731556931,1757576734315405⟩ cert515 = true := by decide
  have h := FixedTrigCertificate.sound cert515 FixedIntegerLogs.log515 hc
  exact h

def cert517 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1758667721190402,1758667724005172⟩ 3978

theorem trig517 : Contains FixedConstants.scale ⟨-234683393231912,-234681690003611⟩
    (Real.cos (1000*Real.log (517:ℝ))) ∧
    Contains FixedConstants.scale ⟨155408480415497,155411514750555⟩
      (Real.sin (1000*Real.log (517:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1758667721190402,1758667724005172⟩ cert517 = true := by decide
  have h := FixedTrigCertificate.sound cert517 FixedIntegerLogs.log517 hc
  exact h

def cert518 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1759211633809375,1759211637693749⟩ 3979

theorem trig518 : Contains FixedConstants.scale ⟨-62345857436753,-62341884391926⟩
    (Real.cos (1000*Real.log (518:ℝ))) ∧
    Contains FixedConstants.scale ⟨-274484349009175,-274483425163579⟩
      (Real.sin (1000*Real.log (518:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1759211633809375,1759211637693749⟩ cert518 = true := by decide
  have h := FixedTrigCertificate.sound cert518 FixedIntegerLogs.log518 hc
  exact h

def cert520 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1760296316016937,1760296322153109⟩ 3981

theorem trig520 : Contains FixedConstants.scale ⟨-132133400216378,-132126960633004⟩
    (Real.cos (1000*Real.log (520:ℝ))) ∧
    Contains FixedConstants.scale ⟨248533737460219,248536792576855⟩
      (Real.sin (1000*Real.log (520:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1760296316016937,1760296322153109⟩ cert520 = true := by decide
  have h := FixedTrigCertificate.sound cert520 FixedIntegerLogs.log520 hc
  exact h

def cert521 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1760837096488327,1760837098120895⟩ 3983

theorem trig521 : Contains FixedConstants.scale ⟨-188070175579590,-188068337077632⟩
    (Real.cos (1000*Real.log (521:ℝ))) ∧
    Contains FixedConstants.scale ⟨-209423926551745,-209422674708450⟩
      (Real.sin (1000*Real.log (521:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1760837096488327,1760837098120895⟩ cert521 = true := by decide
  have h := FixedTrigCertificate.sound cert521 FixedIntegerLogs.log521 hc
  exact h

def cert523 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1761915545994241,1761915547626809⟩ 3985

theorem trig523 : Contains FixedConstants.scale ⟨11789009241528,11790698584213⟩
    (Real.cos (1000*Real.log (523:ℝ))) ∧
    Contains FixedConstants.scale ⟨281227891202298,281228015899093⟩
      (Real.sin (1000*Real.log (523:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1761915545994241,1761915547626809⟩ cert523 = true := by decide
  have h := FixedTrigCertificate.sound cert523 FixedIntegerLogs.log523 hc
  exact h

def cert524 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1762453224070445,1762453227954813⟩ 3986

theorem trig524 : Contains FixedConstants.scale ⟨-269108915053681,-269107703033640⟩
    (Real.cos (1000*Real.log (524:ℝ))) ∧
    Contains FixedConstants.scale ⟨-82517940086452,-82513941858872⟩
      (Real.sin (1000*Real.log (524:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1762453224070445,1762453227954813⟩ cert524 = true := by decide
  have h := FixedTrigCertificate.sound cert524 FixedIntegerLogs.log524 hc
  exact h

def cert526 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1763525511555755,1763525514314223⟩ 3989

theorem trig526 : Contains FixedConstants.scale ⟨160168316375924,160171302719007⟩
    (Real.cos (1000*Real.log (526:ℝ))) ∧
    Contains FixedConstants.scale ⟨231459273313405,231461000029265⟩
      (Real.sin (1000*Real.log (526:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1763525511555755,1763525514314223⟩ cert526 = true := by decide
  have h := FixedTrigCertificate.sound cert526 FixedIntegerLogs.log526 hc
  exact h

def cert527 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1764060127056849,1764060129815321⟩ 3990

theorem trig527 : Contains FixedConstants.scale ⟨-270761355210631,-270760535370298⟩
    (Real.cos (1000*Real.log (527:ℝ))) ∧
    Contains FixedConstants.scale ⟨76918487949418,76921338077321⟩
      (Real.sin (1000*Real.log (527:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1764060127056849,1764060129815321⟩ cert527 = true := by decide
  have h := FixedTrigCertificate.sound cert527 FixedIntegerLogs.log527 hc
  exact h

end F8Direct.FixedTrigs
