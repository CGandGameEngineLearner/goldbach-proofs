import Conjectures.Goldbach.F8Direct.FixedAutoIntervals
import Conjectures.Goldbach.F8Direct.FixedIntegerLogs09

namespace F8Direct.FixedTrigs
open FixedPoint

def cert433 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1708760759784115,1708760761416683⟩ 3865

theorem trig433 : Contains FixedConstants.scale ⟨107032205853767,107033936436405⟩
    (Real.cos (1000*Real.log (433:ℝ))) ∧
    Contains FixedConstants.scale ⟨260330374231136,260331067391936⟩
      (Real.sin (1000*Real.log (433:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1708760759784115,1708760761416683⟩ cert433 = true := by decide
  have h := FixedTrigCertificate.sound cert433 FixedIntegerLogs.log433 hc
  exact h

def cert434 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1709410066850897,1709410070735269⟩ 3866

theorem trig434 : Contains FixedConstants.scale ⟨-264800798524451,-264799398436300⟩
    (Real.cos (1000*Real.log (434:ℝ))) ∧
    Contains FixedConstants.scale ⟨-95443459191409,-95439440583222⟩
      (Real.sin (1000*Real.log (434:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1709410066850897,1709410070735269⟩ cert434 = true := by decide
  have h := FixedTrigCertificate.sound cert434 FixedIntegerLogs.log434 hc
  exact h

def cert436 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1710704206954583,1710704210838951⟩ 3869

theorem trig436 : Contains FixedConstants.scale ⟨-64515842865753,-64511867486182⟩
    (Real.cos (1000*Real.log (436:ℝ))) ∧
    Contains FixedConstants.scale ⟨273981502045222,273982456627168⟩
      (Real.sin (1000*Real.log (436:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1710704206954583,1710704210838951⟩ cert436 = true := by decide
  have h := FixedTrigCertificate.sound cert436 FixedIntegerLogs.log436 hc
  exact h

def cert437 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1711349053109713,1711349055868185⟩ 3871

theorem trig437 : Contains FixedConstants.scale ⟨-163407651473114,-163404656913534⟩
    (Real.cos (1000*Real.log (437:ℝ))) ∧
    Contains FixedConstants.scale ⟨-229187687787470,-229185922233995⟩
      (Real.sin (1000*Real.log (437:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1711349053109713,1711349055868185⟩ cert437 = true := by decide
  have h := FixedTrigCertificate.sound cert437 FixedIntegerLogs.log437 hc
  exact h

def cert439 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1712634329769449,1712634331402017⟩ 3874

theorem trig439 : Contains FixedConstants.scale ⟨-202943142839989,-202941835527235⟩
    (Real.cos (1000*Real.log (439:ℝ))) ∧
    Contains FixedConstants.scale ⟨195043968065557,195045821138021⟩
      (Real.sin (1000*Real.log (439:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1712634329769449,1712634331402017⟩ cert439 = true := by decide
  have h := FixedTrigCertificate.sound cert439 FixedIntegerLogs.log439 hc
  exact h

def cert440 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1713274771440391,1713274777576563⟩ 3875

theorem trig440 : Contains FixedConstants.scale ⟨-17173492152875,-17167295872863⟩
    (Real.cos (1000*Real.log (440:ℝ))) ∧
    Contains FixedConstants.scale ⟨-280950994161138,-280950563317811⟩
      (Real.sin (1000*Real.log (440:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1713274771440391,1713274777576563⟩ cert440 = true := by decide
  have h := FixedTrigCertificate.sound cert440 FixedIntegerLogs.log440 hc
  exact h

def cert442 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1714551305247425,1714551309131797⟩ 3878

theorem trig442 : Contains FixedConstants.scale ⟨-273522949169208,-273521967323510⟩
    (Real.cos (1000*Real.log (442:ℝ))) ∧
    Contains FixedConstants.scale ⟨66433147613360,66437125142109⟩
      (Real.sin (1000*Real.log (442:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1714551305247425,1714551309131797⟩ cert442 = true := by decide
  have h := FixedTrigCertificate.sound cert442 FixedIntegerLogs.log442 hc
  exact h

def cert443 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1715187408286325,1715187409918893⟩ 3879

theorem trig443 : Contains FixedConstants.scale ⟨122638423313937,122640168043380⟩
    (Real.cos (1000*Real.log (443:ℝ))) ∧
    Contains FixedConstants.scale ⟨-253353441723260,-253352649351268⟩
      (Real.sin (1000*Real.log (443:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1715187408286325,1715187409918893⟩ cert443 = true := by decide
  have h := FixedTrigCertificate.sound cert443 FixedIntegerLogs.log443 hc
  exact h

def cert445 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1716455315176831,1716455317935303⟩ 3882

theorem trig445 : Contains FixedConstants.scale ⟨-273209702477326,-273208976027879⟩
    (Real.cos (1000*Real.log (445:ℝ))) ∧
    Contains FixedConstants.scale ⟨-67712715896143,-67709873912552⟩
      (Real.sin (1000*Real.log (445:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1716455315176831,1716455317935303⟩ cert445 = true := by decide
  have h := FixedTrigCertificate.sound cert445 FixedIntegerLogs.log445 hc
  exact h

def cert446 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1717087133562585,1717087136321053⟩ 3884

theorem trig446 : Contains FixedConstants.scale ⟨223396776112633,223398637311938⟩
    (Real.cos (1000*Real.log (446:ℝ))) ∧
    Contains FixedConstants.scale ⟨-171237098938749,-171234083296882⟩
      (Real.sin (1000*Real.log (446:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1717087133562585,1717087136321053⟩ cert446 = true := by decide
  have h := FixedTrigCertificate.sound cert446 FixedIntegerLogs.log446 hc
  exact h

def cert448 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1718346528717791,1718346537105759⟩ 3886

theorem trig448 : Contains FixedConstants.scale ⟨-219098898821873,-219093146201848⟩
    (Real.cos (1000*Real.log (448:ℝ))) ∧
    Contains FixedConstants.scale ⟨-176710794176070,-176701690939413⟩
      (Real.sin (1000*Real.log (448:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1718346528717791,1718346537105759⟩ cert448 = true := by decide
  have h := FixedTrigCertificate.sound cert448 FixedIntegerLogs.log448 hc
  exact h

def cert449 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1718974124276809,1718974125909377⟩ 3888

theorem trig449 : Contains FixedConstants.scale ⟨273853753354629,273854190418442⟩
    (Real.cos (1000*Real.log (449:ℝ))) ∧
    Contains FixedConstants.scale ⟨-65055940782543,-65054237076242⟩
      (Real.sin (1000*Real.log (449:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1718974124276809,1718974125909377⟩ cert449 = true := by decide
  have h := FixedTrigCertificate.sound cert449 FixedIntegerLogs.log449 hc
  exact h

def cert451 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1720225125682989,1720225128441461⟩ 3891

theorem trig451 : Contains FixedConstants.scale ⟨-135236189602843,-135233257900982⟩
    (Real.cos (1000*Real.log (451:ℝ))) ∧
    Contains FixedConstants.scale ⟨-246860461140159,-246859022143951⟩
      (Real.sin (1000*Real.log (451:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1720225125682989,1720225128441461⟩ cert451 = true := by decide
  have h := FixedTrigCertificate.sound cert451 FixedIntegerLogs.log451 hc
  exact h

def cert452 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1720848547236843,1720848551121211⟩ 3892

theorem trig452 : Contains FixedConstants.scale ⟨278606605996343,278607217274938⟩
    (Real.cos (1000*Real.log (452:ℝ))) ∧
    Contains FixedConstants.scale ⟨40077335664272,40081289558328⟩
      (Real.sin (1000*Real.log (452:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1720848547236843,1720848551121211⟩ cert452 = true := by decide
  have h := FixedTrigCertificate.sound cert452 FixedIntegerLogs.log452 hc
  exact h

def cert454 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1722091264947381,1722091267705849⟩ 3895

theorem trig454 : Contains FixedConstants.scale ⟨-43315058232740,-43312232481195⟩
    (Real.cos (1000*Real.log (454:ℝ))) ∧
    Contains FixedConstants.scale ⟨-278122679446858,-278122196981800⟩
      (Real.sin (1000*Real.log (454:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1722091264947381,1722091267705849⟩ cert454 = true := by decide
  have h := FixedTrigCertificate.sound cert454 FixedIntegerLogs.log454 hc
  exact h

def cert455 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1722710571513705,1722710575398081⟩ 3896

theorem trig455 : Contains FixedConstants.scale ⟨250321741616123,250323642978437⟩
    (Real.cos (1000*Real.log (455:ℝ))) ∧
    Contains FixedConstants.scale ⟨128709696760625,128713785114893⟩
      (Real.sin (1000*Real.log (455:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1722710571513705,1722710575398081⟩ cert455 = true := by decide
  have h := FixedTrigCertificate.sound cert455 FixedIntegerLogs.log455 hc
  exact h

def cert457 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1723945113990203,1723945115622771⟩ 3899

theorem trig457 : Contains FixedConstants.scale ⟨41648264447171,41649959320073⟩
    (Real.cos (1000*Real.log (457:ℝ))) ∧
    Contains FixedConstants.scale ⟨-278376718061491,-278376419308793⟩
      (Real.sin (1000*Real.log (457:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1723945113990203,1723945115622771⟩ cert457 = true := by decide
  have h := FixedTrigCertificate.sound cert457 FixedIntegerLogs.log457 hc
  exact h

def cert458 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1724560359522939,1724560362281407⟩ 3900

theorem trig458 : Contains FixedConstants.scale ⟨203340307168695,203342471570066⟩
    (Real.cos (1000*Real.log (458:ℝ))) ∧
    Contains FixedConstants.scale ⟨194627445652440,194630536345299⟩
      (Real.sin (1000*Real.log (458:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1724560359522939,1724560362281407⟩ cert458 = true := by decide
  have h := FixedTrigCertificate.sound cert458 FixedIntegerLogs.log458 hc
  exact h

def cert460 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1725786830826945,1725786835837217⟩ 3903

theorem trig460 : Contains FixedConstants.scale ⟨111789484276742,111794691307585⟩
    (Real.cos (1000*Real.log (460:ℝ))) ∧
    Contains FixedConstants.scale ⟨-258323895174312,-258321792395034⟩
      (Real.sin (1000*Real.log (460:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1725786830826945,1725786835837217⟩ cert460 = true := by decide
  have h := FixedTrigCertificate.sound cert460 FixedIntegerLogs.log460 hc
  exact h

def cert461 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1726398070487779,1726398072120347⟩ 3905

theorem trig461 : Contains FixedConstants.scale ⟨149899247523383,149901023573286⟩
    (Real.cos (1000*Real.log (461:ℝ))) ∧
    Contains FixedConstants.scale ⟨238239123755703,238240097176837⟩
      (Real.sin (1000*Real.log (461:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1726398070487779,1726398072120347⟩ cert461 = true := by decide
  have h := FixedTrigCertificate.sound cert461 FixedIntegerLogs.log461 hc
  exact h

def cert463 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1727616578783399,1727616580415967⟩ 3907

theorem trig463 : Contains FixedConstants.scale ⟨164873106729215,164874904261544⟩
    (Real.cos (1000*Real.log (463:ℝ))) ∧
    Contains FixedConstants.scale ⟨-228133669552440,-228132591151270⟩
      (Real.sin (1000*Real.log (463:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1727616578783399,1727616580415967⟩ cert463 = true := by decide
  have h := FixedTrigCertificate.sound cert463 FixedIntegerLogs.log463 hc
  exact h

def cert464 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1728223858270315,1728223864406483⟩ 3909

theorem trig464 : Contains FixedConstants.scale ⟨98702404951939,98708729546688⟩
    (Real.cos (1000*Real.log (464:ℝ))) ∧
    Contains FixedConstants.scale ⟨263599656873571,263601911792846⟩
      (Real.sin (1000*Real.log (464:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1728223858270315,1728223864406483⟩ cert464 = true := by decide
  have h := FixedTrigCertificate.sound cert464 FixedIntegerLogs.log464 hc
  exact h

def cert466 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1729434506886627,1729434509645095⟩ 3912

theorem trig466 : Contains FixedConstants.scale ⟨202151887270669,202154068542603⟩
    (Real.cos (1000*Real.log (466:ℝ))) ∧
    Contains FixedConstants.scale ⟨-195864608115004,-195861512874544⟩
      (Real.sin (1000*Real.log (466:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1729434506886627,1729434509645095⟩ cert466 = true := by decide
  have h := FixedTrigCertificate.sound cert466 FixedIntegerLogs.log466 hc
  exact h

def cert467 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1730037883836491,1730037885469059⟩ 3913

theorem trig467 : Contains FixedConstants.scale ⟨55028015375928,55029714796291⟩
    (Real.cos (1000*Real.log (467:ℝ))) ∧
    Contains FixedConstants.scale ⟨276043261654300,276043639189955⟩
      (Real.sin (1000*Real.log (467:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1730037883836491,1730037885469059⟩ cert467 = true := by decide
  have h := FixedTrigCertificate.sound cert467 FixedIntegerLogs.log467 hc
  exact h

def cert469 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1731240769620073,1731240772378545⟩ 3916

theorem trig469 : Contains FixedConstants.scale ⟨226498508512525,226500319019201⟩
    (Real.cos (1000*Real.log (469:ℝ))) ∧
    Contains FixedConstants.scale ⟨-167112777869993,-167109773552876⟩
      (Real.sin (1000*Real.log (469:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1731240769620073,1731240772378545⟩ cert469 = true := by decide
  have h := FixedTrigCertificate.sound cert469 FixedIntegerLogs.log469 hc
  exact h

def cert470 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1731840290002051,1731840293886425⟩ 3917

theorem trig470 : Contains FixedConstants.scale ⟨21514741248835,21518685711345⟩
    (Real.cos (1000*Real.log (470:ℝ))) ∧
    Contains FixedConstants.scale ⟨280651196926812,280651550444061⟩
      (Real.sin (1000*Real.log (470:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1731840290002051,1731840293886425⟩ cert470 = true := by decide
  have h := FixedTrigCertificate.sound cert470 FixedIntegerLogs.log470 hc
  exact h

def cert472 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1733035514064957,1733035519075225⟩ 3920

theorem trig472 : Contains FixedConstants.scale ⟨241042816656978,241045592256632⟩
    (Real.cos (1000*Real.log (472:ℝ))) ∧
    Contains FixedConstants.scale ⟨-145350014710343,-145344698636817⟩
      (Real.sin (1000*Real.log (472:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1733035514064957,1733035519075225⟩ cert472 = true := by decide
  have h := FixedTrigCertificate.sound cert472 FixedIntegerLogs.log472 hc
  exact h

def cert473 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1733631229663030,1733631232477798⟩ 3921

theorem trig473 : Contains FixedConstants.scale ⟨-843398222429,-840527153274⟩
    (Real.cos (1000*Real.log (473:ℝ))) ∧
    Contains FixedConstants.scale ⟨281473685085534,281473749800231⟩
      (Real.sin (1000*Real.log (473:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1733631229663030,1733631232477798⟩ cert473 = true := by decide
  have h := FixedTrigCertificate.sound cert473 FixedIntegerLogs.log473 hc
  exact h

def cert475 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1734818889007040,1734818892835120⟩ 3924

theorem trig475 : Contains FixedConstants.scale ⟨248355995919619,248357928207440⟩
    (Real.cos (1000*Real.log (475:ℝ))) ∧
    Contains FixedConstants.scale ⟨-132467041262145,-132463001859864⟩
      (Real.sin (1000*Real.log (475:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1734818889007040,1734818892835120⟩ cert475 = true := by decide
  have h := FixedTrigCertificate.sound cert475 FixedIntegerLogs.log475 hc
  exact h

def cert476 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1735410844420511,1735410849430783⟩ 3925

theorem trig476 : Contains FixedConstants.scale ⟨-11897372013727,-11892303952505⟩
    (Real.cos (1000*Real.log (476:ℝ))) ∧
    Contains FixedConstants.scale ⟨281223398644201,281223666731205⟩
      (Real.sin (1000*Real.log (476:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1735410844420511,1735410849430783⟩ cert476 = true := by decide
  have h := FixedTrigCertificate.sound cert476 FixedIntegerLogs.log476 hc
  exact h

def cert478 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1736591035857009,1736591038615477⟩ 3928

theorem trig478 : Contains FixedConstants.scale ⟨250024086414322,250025459348951⟩
    (Real.cos (1000*Real.log (478:ℝ))) ∧
    Contains FixedConstants.scale ⟨-129290962936442,-129288042262319⟩
      (Real.sin (1000*Real.log (478:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1736591035857009,1736591038615477⟩ cert478 = true := by decide
  have h := FixedTrigCertificate.sound cert478 FixedIntegerLogs.log478 hc
  exact h

def cert479 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1737179281099493,1737179282732061⟩ 3929

theorem trig479 : Contains FixedConstants.scale ⟨-11771344788233,-11769655447145⟩
    (Real.cos (1000*Real.log (479:ℝ))) ∧
    Contains FixedConstants.scale ⟨281228701955994,281228826540437⟩
      (Real.sin (1000*Real.log (479:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1737179281099493,1737179282732061⟩ cert479 = true := by decide
  have h := FixedTrigCertificate.sound cert479 FixedIntegerLogs.log479 hc
  exact h

end F8Direct.FixedTrigs
