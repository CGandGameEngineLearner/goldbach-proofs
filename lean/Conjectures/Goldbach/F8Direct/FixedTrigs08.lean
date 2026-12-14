import Conjectures.Goldbach.F8Direct.FixedAutoIntervals
import Conjectures.Goldbach.F8Direct.FixedIntegerLogs08

namespace F8Direct.FixedTrigs
open FixedPoint

def cert385 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1675689026937159,1675689030821535⟩ 3790

theorem trig385 : Contains FixedConstants.scale ⟨-280689257736284,-280688911106399⟩
    (Real.cos (1000*Real.log (385:ℝ))) ∧
    Contains FixedConstants.scale ⟨21017076292082,21021020582794⟩
      (Real.sin (1000*Real.log (385:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1675689026937159,1675689030821535⟩ cert385 = true := by decide
  have h := FixedTrigCertificate.sound cert385 FixedIntegerLogs.log385 hc
  exact h

def cert386 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1676419183478091,1676419186236561⟩ 3792

theorem trig386 : Contains FixedConstants.scale ⟨228708481346159,228710254958180⟩
    (Real.cos (1000*Real.log (386:ℝ))) ∧
    Contains FixedConstants.scale ⟨-164075224720638,-164072228433656⟩
      (Real.sin (1000*Real.log (386:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1676419183478091,1676419186236561⟩ cert386 = true := by decide
  have h := FixedTrigCertificate.sound cert386 FixedIntegerLogs.log386 hc
  exact h

def cert388 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1677873837195055,1677873841079423⟩ 3795

theorem trig388 : Contains FixedConstants.scale ⟨-46712554961474,-46708596276723⟩
    (Real.cos (1000*Real.log (388:ℝ))) ∧
    Contains FixedConstants.scale ⟨-277572477056461,-277571773155662⟩
      (Real.sin (1000*Real.log (388:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1677873837195055,1677873841079423⟩ cert388 = true := by decide
  have h := FixedTrigCertificate.sound cert388 FixedIntegerLogs.log388 hc
  exact h

def cert389 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1678598356035517,1678598357668085⟩ 3797

theorem trig389 : Contains FixedConstants.scale ⟨188608304220325,188610143808286⟩
    (Real.cos (1000*Real.log (389:ℝ))) ∧
    Contains FixedConstants.scale ⟨208936502915426,208937758989786⟩
      (Real.sin (1000*Real.log (389:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1678598356035517,1678598357668085⟩ cert389 = true := by decide
  have h := FixedTrigCertificate.sound cert389 FixedIntegerLogs.log389 hc
  exact h

def cert391 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1680041820057433,1680041822815905⟩ 3800

theorem trig391 : Contains FixedConstants.scale ⟨267319663174159,267320598018121⟩
    (Real.cos (1000*Real.log (391:ℝ))) ∧
    Contains FixedConstants.scale ⟨-88138314647660,-88135453009376⟩
      (Real.sin (1000*Real.log (391:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1680041820057433,1680041822815905⟩ cert391 = true := by decide
  have h := FixedTrigCertificate.sound cert391 FixedIntegerLogs.log391 hc
  exact h

def cert392 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1680760784214559,1680760790350731⟩ 3801

theorem trig392 : Contains FixedConstants.scale ⟨-173690392038291,-173683737199492⟩
    (Real.cos (1000*Real.log (392:ℝ))) ∧
    Contains FixedConstants.scale ⟨221495033598875,221499172676187⟩
      (Real.sin (1000*Real.log (392:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1680760784214559,1680760790350731⟩ cert392 = true := by decide
  have h := FixedTrigCertificate.sound cert392 FixedIntegerLogs.log392 hc
  exact h

def cert394 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1682193231624643,1682193234383111⟩ 3805

theorem trig394 : Contains FixedConstants.scale ⟨142078327045161,142081272334866⟩
    (Real.cos (1000*Real.log (394:ℝ))) ∧
    Contains FixedConstants.scale ⟨242983795132099,242985311290396⟩
      (Real.sin (1000*Real.log (394:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1682193231624643,1682193234383111⟩ cert394 = true := by decide
  have h := FixedTrigCertificate.sound cert394 FixedIntegerLogs.log394 hc
  exact h

def cert395 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1682906730075124,1682906732777300⟩ 3806

theorem trig395 : Contains FixedConstants.scale ⟨-255268351333888,-255267119623009⟩
    (Real.cos (1000*Real.log (395:ℝ))) ∧
    Contains FixedConstants.scale ⟨-118603891633469,-118601047152622⟩
      (Real.sin (1000*Real.log (395:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1682906730075124,1682906732777300⟩ cert395 = true := by decide
  have h := FixedTrigCertificate.sound cert395 FixedIntegerLogs.log395 hc
  exact h

def cert397 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1684328324422685,1684328326055253⟩ 3809

theorem trig397 : Contains FixedConstants.scale ⟨-196565405160813,-196563548752036⟩
    (Real.cos (1000*Real.log (397:ℝ))) ∧
    Contains FixedConstants.scale ⟨201470359057310,201471678698422⟩
      (Real.sin (1000*Real.log (397:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1684328324422685,1684328326055253⟩ cert397 = true := by decide
  have h := FixedTrigCertificate.sound cert397 FixedIntegerLogs.log397 hc
  exact h

def cert398 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1685036437382141,1685036440140611⟩ 3811

theorem trig398 : Contains FixedConstants.scale ⟨41283310344952,41286135084863⟩
    (Real.cos (1000*Real.log (398:ℝ))) ∧
    Contains FixedConstants.scale ⟨-278431073905537,-278430611552326⟩
      (Real.sin (1000*Real.log (398:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1685036437382141,1685036440140611⟩ cert398 = true := by decide
  have h := FixedTrigCertificate.sound cert398 FixedIntegerLogs.log398 hc
  exact h

def cert400 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1686447340252040,1686447347457816⟩ 3814

theorem trig400 : Contains FixedConstants.scale ⟨-253777706402963,-253774426196349⟩
    (Real.cos (1000*Real.log (400:ℝ))) ∧
    Contains FixedConstants.scale ⟨-121765284476768,-121757779641036⟩
      (Real.sin (1000*Real.log (400:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1686447340252040,1686447347457816⟩ cert400 = true := by decide
  have h := FixedTrigCertificate.sound cert400 FixedIntegerLogs.log400 hc
  exact h

def cert401 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1687150152333855,1687150153966425⟩ 3816

theorem trig401 : Contains FixedConstants.scale ⟨276010930272945,276011308766774⟩
    (Real.cos (1000*Real.log (401:ℝ))) ∧
    Contains FixedConstants.scale ⟨-55191649836716,-55189950351232⟩
      (Real.sin (1000*Real.log (401:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1687150152333855,1687150153966425⟩ cert401 = true := by decide
  have h := FixedTrigCertificate.sound cert401 FixedIntegerLogs.log401 hc
  exact h

def cert403 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1688550527677811,1688550530436283⟩ 3819

theorem trig403 : Contains FixedConstants.scale ⟨18391097617524,18393914352649⟩
    (Real.cos (1000*Real.log (403:ℝ))) ∧
    Contains FixedConstants.scale ⟨-280873538644452,-280873301973120⟩
      (Real.sin (1000*Real.log (403:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1688550527677811,1688550530436283⟩ cert403 = true := by decide
  have h := FixedTrigCertificate.sound cert403 FixedIntegerLogs.log403 hc
  exact h

def cert404 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1689248111057349,1689248114941717⟩ 3821

theorem trig404 : Contains FixedConstants.scale ⟨158439350645957,158443526905925⟩
    (Real.cos (1000*Real.log (404:ℝ))) ∧
    Contains FixedConstants.scale ⟨232645480546970,232647860079590⟩
      (Real.sin (1000*Real.log (404:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1689248111057349,1689248114941717⟩ cert404 = true := by decide
  have h := FixedTrigCertificate.sound cert404 FixedIntegerLogs.log404 hc
  exact h

def cert406 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1690638113767083,1690638117651455⟩ 3824

theorem trig406 : Contains FixedConstants.scale ⟨262222576593897,262224077929862⟩
    (Real.cos (1000*Real.log (406:ℝ))) ∧
    Contains FixedConstants.scale ⟨-102310808573064,-102306777695913⟩
      (Real.sin (1000*Real.log (406:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1690638113767083,1690638117651455⟩ cert406 = true := by decide
  have h := FixedTrigCertificate.sound cert406 FixedIntegerLogs.log406 hc
  exact h

def cert407 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1691330550059743,1691330552818217⟩ 3825

theorem trig407 : Contains FixedConstants.scale ⟨-139184973761378,-139182034337650⟩
    (Real.cos (1000*Real.log (407:ℝ))) ∧
    Contains FixedConstants.scale ⟨244654351801471,244655835161748⟩
      (Real.sin (1000*Real.log (407:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1691330550059743,1691330552818217⟩ cert407 = true := by decide
  have h := FixedTrigCertificate.sound cert407 FixedIntegerLogs.log407 hc
  exact h

def cert409 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1692710332669799,1692710334302367⟩ 3828

theorem trig409 : Contains FixedConstants.scale ⟨214042197025545,214043408048825⟩
    (Real.cos (1000*Real.log (409:ℝ))) ∧
    Contains FixedConstants.scale ⟨182793621581689,182795449818918⟩
      (Real.sin (1000*Real.log (409:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1692710332669799,1692710334302367⟩ cert409 = true := by decide
  have h := FixedTrigCertificate.sound cert409 FixedIntegerLogs.log409 hc
  exact h

def cert410 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1693397694494638,1693397698322714⟩ 3830

theorem trig410 : Contains FixedConstants.scale ⟨-281467665917613,-281467581953054⟩
    (Real.cos (1000*Real.log (410:ℝ))) ∧
    Contains FixedConstants.scale ⟨-2036441354917,-2032556948672⟩
      (Real.sin (1000*Real.log (410:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1693397694494638,1693397698322714⟩ cert410 = true := by decide
  have h := FixedTrigCertificate.sound cert410 FixedIntegerLogs.log410 hc
  exact h

def cert412 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1694767405084699,1694767408969069⟩ 3833

theorem trig412 : Contains FixedConstants.scale ⟨-45131905280064,-45127947804249⟩
    (Real.cos (1000*Real.log (412:ℝ))) ∧
    Contains FixedConstants.scale ⟨277833156438217,277833838229839⟩
      (Real.sin (1000*Real.log (412:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1694767405084699,1694767408969069⟩ cert412 = true := by decide
  have h := FixedTrigCertificate.sound cert412 FixedIntegerLogs.log412 hc
  exact h

def cert413 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1695449769561725,1695449772320197⟩ 3835

theorem trig413 : Contains FixedConstants.scale ⟨-148638557270151,-148635597995355⟩
    (Real.cos (1000*Real.log (413:ℝ))) ∧
    Contains FixedConstants.scale ⟨-239030462790945,-239028871492551⟩
      (Real.sin (1000*Real.log (413:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1695449769561725,1695449772320197⟩ cert413 = true := by decide
  have h := FixedTrigCertificate.sound cert413 FixedIntegerLogs.log413 hc
  exact h

def cert415 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1696809554731076,1696809557433252⟩ 3838

theorem trig415 : Contains FixedConstants.scale ⟨-254930862174377,-254929622793756⟩
    (Real.cos (1000*Real.log (415:ℝ))) ∧
    Contains FixedConstants.scale ⟨119324743601272,119327589218549⟩
      (Real.sin (1000*Real.log (415:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1696809554731076,1696809557433252⟩ cert415 = true := by decide
  have h := FixedTrigCertificate.sound cert415 FixedIntegerLogs.log415 hc
  exact h

def cert416 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1697486989544705,1697486996806773⟩ 3839

theorem trig416 : Contains FixedConstants.scale ⟨109130982114263,109138493885174⟩
    (Real.cos (1000*Real.log (416:ℝ))) ∧
    Contains FixedConstants.scale ⟨-259458159135954,-259455211161165⟩
      (Real.sin (1000*Real.log (416:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1697486989544705,1697486996806773⟩ cert416 = true := by decide
  have h := FixedTrigCertificate.sound cert416 FixedIntegerLogs.log416 hc
  exact h

def cert418 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1698836993723159,1698836997607531⟩ 3842

theorem trig418 : Contains FixedConstants.scale ⟨-249414556934951,-249412628304791⟩
    (Real.cos (1000*Real.log (418:ℝ))) ∧
    Contains FixedConstants.scale ⟨-130466686642973,-130462593846793⟩
      (Real.sin (1000*Real.log (418:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1698836993723159,1698836997607531⟩ cert418 = true := by decide
  have h := FixedTrigCertificate.sound cert418 FixedIntegerLogs.log418 hc
  exact h

def cert419 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1699509575745149,1699509577377717⟩ 3844

theorem trig419 : Contains FixedConstants.scale ⟨271265103604778,271265600961878⟩
    (Real.cos (1000*Real.log (419:ℝ))) ∧
    Contains FixedConstants.scale ⟨-75122563406650,-75120854609847⟩
      (Real.sin (1000*Real.log (419:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1699509575745149,1699509577377717⟩ cert419 = true := by decide
  have h := FixedTrigCertificate.sound cert419 FixedIntegerLogs.log419 hc
  exact h

def cert421 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1700849935309911,1700849936942479⟩ 3847

theorem trig421 : Contains FixedConstants.scale ⟨-61601587478256,-61599885335465⟩
    (Real.cos (1000*Real.log (421:ℝ))) ∧
    Contains FixedConstants.scale ⟨-274651827192689,-274651410692411⟩
      (Real.sin (1000*Real.log (421:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1700849935309911,1700849936942479⟩ cert421 = true := by decide
  have h := FixedTrigCertificate.sound cert421 FixedIntegerLogs.log421 hc
  exact h

def cert422 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1701517728599245,1701517731357713⟩ 3848

theorem trig422 : Contains FixedConstants.scale ⟨235280608209664,235282267816989⟩
    (Real.cos (1000*Real.log (422:ℝ))) ∧
    Contains FixedConstants.scale ⟨154500318222366,154503290846556⟩
      (Real.sin (1000*Real.log (422:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1701517728599245,1701517731357713⟩ cert422 = true := by decide
  have h := FixedTrigCertificate.sound cert422 FixedIntegerLogs.log422 hc
  exact h

def cert424 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1702848580906357,1702848585916625⟩ 3851

theorem trig424 : Contains FixedConstants.scale ⟨158186002484974,158191371810535⟩
    (Real.cos (1000*Real.log (424:ℝ))) ∧
    Contains FixedConstants.scale ⟨-232820126910618,-232817079429224⟩
      (Real.sin (1000*Real.log (424:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1702848580906357,1702848585916625⟩ cert424 = true := by decide
  have h := FixedTrigCertificate.sound cert424 FixedIntegerLogs.log424 hc
  exact h

def cert425 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1703511655954760,1703511659782840⟩ 3853

theorem trig425 : Contains FixedConstants.scale ⟨52902291952985,52906199180073⟩
    (Real.cos (1000*Real.log (425:ℝ))) ∧
    Contains FixedConstants.scale ⟨276458111918148,276458892022686⟩
      (Real.sin (1000*Real.log (425:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1703511655954760,1703511659782840⟩ cert425 = true := by decide
  have h := FixedTrigCertificate.sound cert425 FixedIntegerLogs.log425 hc
  exact h

def cert427 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1704833137680161,1704833140438633⟩ 3856

theorem trig427 : Contains FixedConstants.scale ⟨275487500445509,275488126707309⟩
    (Real.cos (1000*Real.log (427:ℝ))) ∧
    Contains FixedConstants.scale ⟨-57747647254890,-57744812816089⟩
      (Real.sin (1000*Real.log (427:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1704833137680161,1704833140438633⟩ cert427 = true := by decide
  have h := FixedTrigCertificate.sound cert427 FixedIntegerLogs.log427 hc
  exact h

def cert428 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1705491558415597,1705491562299965⟩ 3857

theorem trig428 : Contains FixedConstants.scale ⟨-149937933586349,-149933785369927⟩
    (Real.cos (1000*Real.log (428:ℝ))) ∧
    Contains FixedConstants.scale ⟨238216009762904,238218248757298⟩
      (Real.sin (1000*Real.log (428:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1705491558415597,1705491562299965⟩ cert428 = true := by decide
  have h := FixedTrigCertificate.sound cert428 FixedIntegerLogs.log428 hc
  exact h

def cert430 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1706803798474679,1706803802359051⟩ 3860

theorem trig430 : Contains FixedConstants.scale ⟨245463848025142,245465891117168⟩
    (Real.cos (1000*Real.log (430:ℝ))) ∧
    Contains FixedConstants.scale ⟨137748299126555,137752411328102⟩
      (Real.sin (1000*Real.log (430:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1706803798474679,1706803802359051⟩ cert430 = true := by decide
  have h := FixedTrigCertificate.sound cert430 FixedIntegerLogs.log430 hc
  exact h

def cert431 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1707457632564387,1707457634196955⟩ 3862

theorem trig431 : Contains FixedConstants.scale ⟨-268287166947851,-268286608912504⟩
    (Real.cos (1000*Real.log (431:ℝ))) ∧
    Contains FixedConstants.scale ⟨85147884742520,85149599427921⟩
      (Real.sin (1000*Real.log (431:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1707457632564387,1707457634196955⟩ cert431 = true := by decide
  have h := FixedTrigCertificate.sound cert431 FixedIntegerLogs.log431 hc
  exact h

end F8Direct.FixedTrigs
