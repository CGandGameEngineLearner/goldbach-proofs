import Conjectures.Goldbach.F8Direct.FixedAutoIntervals
import Conjectures.Goldbach.F8Direct.FixedIntegerLogs07

namespace F8Direct.FixedTrigs
open FixedPoint

def cert337 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1638207706481648,1638207708057920⟩ 3705

theorem trig337 : Contains FixedConstants.scale ⟨-78474758759300,-78473105134626⟩
    (Real.cos (1000*Real.log (337:ℝ))) ∧
    Contains FixedConstants.scale ⟨270314389021218,270314890683818⟩
      (Real.sin (1000*Real.log (337:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1638207706481648,1638207708057920⟩ cert337 = true := by decide
  have h := FixedTrigCertificate.sound cert337 FixedIntegerLogs.log337 hc
  exact h

def cert338 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1639041705868387,1639041709752759⟩ 3707

theorem trig338 : Contains FixedConstants.scale ⟨29194055673259,29198003336276⟩
    (Real.cos (1000*Real.log (338:ℝ))) ∧
    Contains FixedConstants.scale ⟨-279956930851415,-279956470923096⟩
      (Real.sin (1000*Real.log (338:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1639041705868387,1639041709752759⟩ cert338 = true := by decide
  have h := FixedTrigCertificate.sound cert338 FixedIntegerLogs.log338 hc
  exact h

def cert340 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1640702329482528,1640702334436504⟩ 3711

theorem trig340 : Contains FixedConstants.scale ⟨-77668307869657,-77663232819602⟩
    (Real.cos (1000*Real.log (340:ℝ))) ∧
    Contains FixedConstants.scale ⟨-270548665755179,-270547224546513⟩
      (Real.sin (1000*Real.log (340:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1640702329482528,1640702334436504⟩ cert340 = true := by decide
  have h := FixedTrigCertificate.sound cert340 FixedIntegerLogs.log340 hc
  exact h

def cert341 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1641528983101265,1641528985859737⟩ 3713

theorem trig341 : Contains FixedConstants.scale ⟨131046217093778,131049140958764⟩
    (Real.cos (1000*Real.log (341:ℝ))) ∧
    Contains FixedConstants.scale ⟨249107048293133,249108440677211⟩
      (Real.sin (1000*Real.log (341:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1641528983101265,1641528985859737⟩ cert341 = true := by decide
  have h := FixedTrigCertificate.sound cert341 FixedIntegerLogs.log341 hc
  exact h

def cert343 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1643175039711327,1643175043595703⟩ 3716

theorem trig343 : Contains FixedConstants.scale ⟨223855288525765,223857875968025⟩
    (Real.cos (1000*Real.log (343:ℝ))) ∧
    Contains FixedConstants.scale ⟨170633154212410,170637375386318⟩
      (Real.sin (1000*Real.log (343:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1643175039711327,1643175043595703⟩ cert343 = true := by decide
  have h := FixedTrigCertificate.sound cert343 FixedIntegerLogs.log343 hc
  exact h

def cert344 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1643994472002447,1643994477012715⟩ 3718

theorem trig344 : Contains FixedConstants.scale ⟨-256907710095698,-256905544721931⟩
    (Real.cos (1000*Real.log (344:ℝ))) ∧
    Contains FixedConstants.scale ⟨-115011943660590,-115006727835588⟩
      (Real.sin (1000*Real.log (344:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1643994472002447,1643994477012715⟩ cert344 = true := by decide
  have h := FixedTrigCertificate.sound cert344 FixedIntegerLogs.log344 hc
  exact h

def cert346 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1645626216688631,1645626219447101⟩ 3722

theorem trig346 : Contains FixedConstants.scale ⟨-280877883752695,-280877647734397⟩
    (Real.cos (1000*Real.log (346:ℝ))) ∧
    Contains FixedConstants.scale ⟨18324617485830,18327434204694⟩
      (Real.sin (1000*Real.log (346:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1645626216688631,1645626219447101⟩ cert346 = true := by decide
  have h := FixedTrigCertificate.sound cert346 FixedIntegerLogs.log346 hc
  exact h

def cert347 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1646438555408397,1646438557040967⟩ 3724

theorem trig347 : Contains FixedConstants.scale ⟨267120045555547,267120625498637⟩
    (Real.cos (1000*Real.log (347:ℝ))) ∧
    Contains FixedConstants.scale ⟨-88741429054170,-88739712051232⟩
      (Real.sin (1000*Real.log (347:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1646438555408397,1646438557040967⟩ cert347 = true := by decide
  have h := FixedTrigCertificate.sound cert347 FixedIntegerLogs.log347 hc
  exact h

def cert349 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1648056232137191,1648056233769759⟩ 3727

theorem trig349 : Contains FixedConstants.scale ⟨184328962193036,184330793354835⟩
    (Real.cos (1000*Real.log (349:ℝ))) ∧
    Contains FixedConstants.scale ⟨-212722636286869,-212721413475352⟩
      (Real.sin (1000*Real.log (349:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1648056232137191,1648056233769759⟩ cert349 = true := by decide
  have h := FixedTrigCertificate.sound cert349 FixedIntegerLogs.log349 hc
  exact h

def cert350 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1648861595748808,1648861600702788⟩ 3729

theorem trig350 : Contains FixedConstants.scale ⟨-118274827666000,-118269660653344⟩
    (Real.cos (1000*Real.log (350:ℝ))) ∧
    Contains FixedConstants.scale ⟨255419802729930,255422007539352⟩
      (Real.sin (1000*Real.log (350:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1648861595748808,1648861600702788⟩ cert350 = true := by decide
  have h := FixedTrigCertificate.sound cert350 FixedIntegerLogs.log350 hc
  exact h

def cert352 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1650465444968159,1650465452230227⟩ 3733

theorem trig352 : Contains FixedConstants.scale ⟨42480268079211,42487614260635⟩
    (Real.cos (1000*Real.log (352:ℝ))) ∧
    Contains FixedConstants.scale ⟨278249807588089,278250964177601⟩
      (Real.sin (1000*Real.log (352:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1650465444968159,1650465452230227⟩ cert352 = true := by decide
  have h := FixedTrigCertificate.sound cert352 FixedIntegerLogs.log352 hc
  exact h

def cert353 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1651263958889421,1651263960521989⟩ 3735

theorem trig353 : Contains FixedConstants.scale ⟨-124007803103642,-124006057012611⟩
    (Real.cos (1000*Real.log (353:ℝ))) ∧
    Contains FixedConstants.scale ⟨-252686854188720,-252686052987153⟩
      (Real.sin (1000*Real.log (353:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1651263958889421,1651263960521989⟩ cert353 = true := by decide
  have h := FixedTrigCertificate.sound cert353 FixedIntegerLogs.log353 hc
  exact h

def cert355 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1652854216678738,1652854219380914⟩ 3738

theorem trig355 : Contains FixedConstants.scale ⟨-249521833444550,-249520476884511⟩
    (Real.cos (1000*Real.log (355:ℝ))) ∧
    Contains FixedConstants.scale ⟨-130260234603912,-130257370669441⟩
      (Real.sin (1000*Real.log (355:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1652854216678738,1652854219380914⟩ cert355 = true := by decide
  have h := FixedTrigCertificate.sound cert355 FixedIntegerLogs.log355 hc
  exact h

def cert356 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1653645988704599,1653645992588967⟩ 3740

theorem trig356 : Contains FixedConstants.scale ⟨278209304783136,278209953323658⟩
    (Real.cos (1000*Real.log (356:ℝ))) ∧
    Contains FixedConstants.scale ⟨42748049180956,42752004913116⟩
      (Real.sin (1000*Real.log (356:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1653645988704599,1653645992588967⟩ cert356 = true := by decide
  have h := FixedTrigCertificate.sound cert356 FixedIntegerLogs.log356 hc
  exact h

def cert358 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1655222884016001,1655222886774469⟩ 3744

theorem trig358 : Contains FixedConstants.scale ⟨243076531307583,243078045662453⟩
    (Real.cos (1000*Real.log (358:ℝ))) ∧
    Contains FixedConstants.scale ⟨-141922557600039,-141919612636863⟩
      (Real.sin (1000*Real.log (358:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1655222884016001,1655222886774469⟩ cert358 = true := by decide
  have h := FixedTrigCertificate.sound cert358 FixedIntegerLogs.log358 hc
  exact h

def cert359 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1656008031465879,1656008033098447⟩ 3745

theorem trig359 : Contains FixedConstants.scale ⟨-179201598146855,-179199776561621⟩
    (Real.cos (1000*Real.log (359:ℝ))) ∧
    Contains FixedConstants.scale ⟨217059945852165,217061129566539⟩
      (Real.sin (1000*Real.log (359:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1656008031465879,1656008033098447⟩ cert359 = true := by decide
  have h := FixedTrigCertificate.sound cert359 FixedIntegerLogs.log359 hc
  exact h

def cert361 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1657571784817576,1657571787519752⟩ 3749

theorem trig361 : Contains FixedConstants.scale ⟨10543255987152,10546015092407⟩
    (Real.cos (1000*Real.log (361:ℝ))) ∧
    Contains FixedConstants.scale ⟨281277316645203,281277474193072⟩
      (Real.sin (1000*Real.log (361:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1657571784817576,1657571787519752⟩ cert361 = true := by decide
  have h := FixedTrigCertificate.sound cert361 FixedIntegerLogs.log361 hc
  exact h

def cert362 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1658350415931273,1658350418689741⟩ 3751

theorem trig362 : Contains FixedConstants.scale ⟨-112924942023932,-112922048242688⟩
    (Real.cos (1000*Real.log (362:ℝ))) ∧
    Contains FixedConstants.scale ⟨-257830864912199,-257829669801438⟩
      (Real.sin (1000*Real.log (362:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1658350415931273,1658350418689741⟩ cert362 = true := by decide
  have h := FixedTrigCertificate.sound cert362 FixedIntegerLogs.log362 hc
  exact h

def cert364 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1659901245041473,1659901250051745⟩ 3754

theorem trig364 : Contains FixedConstants.scale ⟨-260928938981129,-260926956335229⟩
    (Real.cos (1000*Real.log (364:ℝ))) ∧
    Contains FixedConstants.scale ⟨-105571381762186,-105566190852300⟩
      (Real.sin (1000*Real.log (364:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1659901245041473,1659901250051745⟩ cert364 = true := by decide
  have h := FixedTrigCertificate.sound cert364 FixedIntegerLogs.log364 hc
  exact h

def cert365 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1660673468838808,1660673471540984⟩ 3756

theorem trig365 : Contains FixedConstants.scale ⟨281448708437162,281448801616555⟩
    (Real.cos (1000*Real.log (365:ℝ))) ∧
    Contains FixedConstants.scale ⟨-3843358751326,-3840600194539⟩
      (Real.sin (1000*Real.log (365:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1660673468838808,1660673471540984⟩ cert365 = true := by decide
  have h := FixedTrigCertificate.sound cert365 FixedIntegerLogs.log365 hc
  exact h

def cert367 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1662211587830241,1662211589462809⟩ 3759

theorem trig367 : Contains FixedConstants.scale ⟨189473012778477,189474854119868⟩
    (Real.cos (1000*Real.log (367:ℝ))) ∧
    Contains FixedConstants.scale ⟨-208153922792508,-208152659921256⟩
      (Real.sin (1000*Real.log (367:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1662211587830241,1662211589462809⟩ cert367 = true := by decide
  have h := FixedTrigCertificate.sound cert367 FixedIntegerLogs.log367 hc
  exact h

def cert368 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1662977504354713,1662977510490881⟩ 3761

theorem trig368 : Contains FixedConstants.scale ⟨-87998670783449,-87992374406220⟩
    (Real.cos (1000*Real.log (368:ℝ))) ∧
    Contains FixedConstants.scale ⟨267365693026934,267367700391450⟩
      (Real.sin (1000*Real.log (368:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1662977504354713,1662977510490881⟩ cert368 = true := by decide
  have h := FixedTrigCertificate.sound cert368 FixedIntegerLogs.log368 hc
  exact h

def cert370 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1664503118871392,1664503122699470⟩ 3765

theorem trig370 : Contains FixedConstants.scale ⟨145959337336015,145963414169226⟩
    (Real.cos (1000*Real.log (370:ℝ))) ∧
    Contains FixedConstants.scale ⟨240671816898927,240673960640240⟩
      (Real.sin (1000*Real.log (370:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1664503118871392,1664503122699470⟩ cert370 = true := by decide
  have h := FixedTrigCertificate.sound cert370 FixedIntegerLogs.log370 hc
  exact h

def cert371 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1665262836403125,1665262839161597⟩ 3766

theorem trig371 : Contains FixedConstants.scale ⟨-234965455620478,-234963790354235⟩
    (Real.cos (1000*Real.log (371:ℝ))) ∧
    Contains FixedConstants.scale ⟨-154984675092243,-154981701330517⟩
      (Real.sin (1000*Real.log (371:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1665262836403125,1665262839161597⟩ cert371 = true := by decide
  have h := FixedTrigCertificate.sound cert371 FixedIntegerLogs.log371 hc
  exact h

def cert373 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1666776146939247,1666776148571815⟩ 3770

theorem trig373 : Contains FixedConstants.scale ⟨-266853974002758,-266853389175888⟩
    (Real.cos (1000*Real.log (373:ℝ))) ∧
    Contains FixedConstants.scale ⟨89538379205347,89540096736309⟩
      (Real.sin (1000*Real.log (373:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1666776146939247,1666776148571815⟩ cert373 = true := by decide
  have h := FixedTrigCertificate.sound cert373 FixedIntegerLogs.log373 hc
  exact h

def cert374 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1667529760670879,1667529764555251⟩ 3771

theorem trig374 : Contains FixedConstants.scale ⟨198522696657111,198527046420804⟩
    (Real.cos (1000*Real.log (374:ℝ))) ∧
    Contains FixedConstants.scale ⟨-199541122050344,-199538021704196⟩
      (Real.sin (1000*Real.log (374:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1667529760670879,1667529764555251⟩ cert374 = true := by decide
  have h := FixedTrigCertificate.sound cert374 FixedIntegerLogs.log374 hc
  exact h

def cert376 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1669030963529819,1669030968540089⟩ 3775

theorem trig376 : Contains FixedConstants.scale ⟨-46787978534195,-46782888648954⟩
    (Real.cos (1000*Real.log (376:ℝ))) ∧
    Contains FixedConstants.scale ⟨-277559963904144,-277559070940651⟩
      (Real.sin (1000*Real.log (376:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1669030963529819,1669030968540089⟩ cert376 = true := by decide
  have h := FixedTrigCertificate.sound cert376 FixedIntegerLogs.log376 hc
  exact h

def cert377 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1669778574593997,1669778577352469⟩ 3777

theorem trig377 : Contains FixedConstants.scale ⟨170911677991105,170914692733267⟩
    (Real.cos (1000*Real.log (377:ℝ))) ∧
    Contains FixedConstants.scale ⟨223643534969697,223645392182711⟩
      (Real.sin (1000*Real.log (377:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1669778574593997,1669778577352469⟩ cert377 = true := by decide
  have h := FixedTrigCertificate.sound cert377 FixedIntegerLogs.log377 hc
  exact h

def cert379 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1671267864223173,1671267865855741⟩ 3780

theorem trig379 : Contains FixedConstants.scale ⟨280706428583450,280706605542056⟩
    (Real.cos (1000*Real.log (379:ℝ))) ∧
    Contains FixedConstants.scale ⟨-20785786650341,-20784096298669⟩
      (Real.sin (1000*Real.log (379:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1671267864223173,1671267865855741⟩ cert379 = true := by decide
  have h := FixedTrigCertificate.sound cert379 FixedIntegerLogs.log379 hc
  exact h

def cert380 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1672009562534808,1672009567488784⟩ 3782

theorem trig380 : Contains FixedConstants.scale ⟨-235374524834849,-235371592070681⟩
    (Real.cos (1000*Real.log (380:ℝ))) ∧
    Contains FixedConstants.scale ⟨154359544463060,154364837649420⟩
      (Real.sin (1000*Real.log (380:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1672009562534808,1672009567488784⟩ cert380 = true := by decide
  have h := FixedTrigCertificate.sound cert380 FixedIntegerLogs.log380 hc
  exact h

def cert382 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1673487125958327,1673487128716795⟩ 3785

theorem trig382 : Contains FixedConstants.scale ⟨12235610820031,12238426454489⟩
    (Real.cos (1000*Real.log (382:ℝ))) ∧
    Contains FixedConstants.scale ⟨281208762883426,281208939139673⟩
      (Real.sin (1000*Real.log (382:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1673487125958327,1673487128716795⟩ cert382 = true := by decide
  have h := FixedTrigCertificate.sound cert382 FixedIntegerLogs.log382 hc
  exact h

def cert383 : FixedTrigCertificate.Certificate :=
  FixedAutoIntervals.certificate ⟨1674223009232413,1674223010864981⟩ 3787

theorem trig383 : Contains FixedConstants.scale ⟨-152059749497645,-152057970557268⟩
    (Real.cos (1000*Real.log (383:ℝ))) ∧
    Contains FixedConstants.scale ⟨-236868106403057,-236867118125209⟩
      (Real.sin (1000*Real.log (383:ℝ))) := by
  have hc : FixedTrigCertificate.check ⟨1674223009232413,1674223010864981⟩ cert383 = true := by decide
  have h := FixedTrigCertificate.sound cert383 FixedIntegerLogs.log383 hc
  exact h

end F8Direct.FixedTrigs
