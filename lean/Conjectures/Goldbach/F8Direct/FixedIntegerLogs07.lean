import Conjectures.Goldbach.F8Direct.FixedLogProducts
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs00
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs01
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs02
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs03
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs04
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs05
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs06
import Conjectures.Goldbach.F8Direct.FixedIntegerLogs06

namespace F8Direct.FixedIntegerLogs
open FixedPoint

theorem log337 : Contains FixedConstants.scale ⟨1638207706481648,1638207708057920⟩
    (Real.log (337:ℝ)) := by
  exact FixedPrimeLogs.log337

theorem log338 : Contains FixedConstants.scale ⟨1639041705868387,1639041709752759⟩
    (Real.log (338:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 169)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1443938119954940,1443938122657116⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log169

theorem log340 : Contains FixedConstants.scale ⟨1640702329482528,1640702334436504⟩
    (Real.log (340:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 170)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1445598743569081,1445598747340861⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log170

theorem log341 : Contains FixedConstants.scale ⟨1641528983101265,1641528985859737⟩
    (Real.log (341:ℝ)) := by
  exact FixedLogProducts.product_step (n := 11) (m := 31)
      (a := ⟨674947515400924,674947516752012⟩) (b := ⟨966581467700341,966581469107725⟩)
      (by decide) (by decide) FixedPrimeLogs.log11
      log31

theorem log343 : Contains FixedConstants.scale ⟨1643175039711327,1643175043595703⟩
    (Real.log (343:ℝ)) := by
  exact FixedLogProducts.product_step (n := 7) (m := 49)
      (a := ⟨547725013237109,547725014531901⟩) (b := ⟨1095450026474218,1095450029063802⟩)
      (by decide) (by decide) FixedPrimeLogs.log7
      log49

theorem log344 : Contains FixedConstants.scale ⟨1643994472002447,1643994477012715⟩
    (Real.log (344:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 172)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1448890886089000,1448890889917072⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log172

theorem log346 : Contains FixedConstants.scale ⟨1645626216688631,1645626219447101⟩
    (Real.log (346:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 173)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1450522630775184,1450522632351458⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log173

theorem log347 : Contains FixedConstants.scale ⟨1646438555408397,1646438557040967⟩
    (Real.log (347:ℝ)) := by
  exact FixedPrimeLogs.log347

theorem log349 : Contains FixedConstants.scale ⟨1648056232137191,1648056233769759⟩
    (Real.log (349:ℝ)) := by
  exact FixedPrimeLogs.log349

theorem log350 : Contains FixedConstants.scale ⟨1648861595748808,1648861600702788⟩
    (Real.log (350:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 175)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1453758009835361,1453758013607145⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log175

theorem log352 : Contains FixedConstants.scale ⟨1650465444968159,1650465452230227⟩
    (Real.log (352:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 176)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1455361859054712,1455361865134584⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log176

theorem log353 : Contains FixedConstants.scale ⟨1651263958889421,1651263960521989⟩
    (Real.log (353:ℝ)) := by
  exact FixedPrimeLogs.log353

theorem log355 : Contains FixedConstants.scale ⟨1652854216678738,1652854219380914⟩
    (Real.log (355:ℝ)) := by
  exact FixedLogProducts.product_step (n := 5) (m := 71)
      (a := ⟨453016498299126,453016499537622⟩) (b := ⟨1199837718379612,1199837719843292⟩)
      (by decide) (by decide) FixedPrimeLogs.log5
      log71

theorem log356 : Contains FixedConstants.scale ⟨1653645988704599,1653645992588967⟩
    (Real.log (356:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 178)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1458542402791152,1458542405493324⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log178

theorem log358 : Contains FixedConstants.scale ⟨1655222884016001,1655222886774469⟩
    (Real.log (358:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 179)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1460119298102554,1460119299678826⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log179

theorem log359 : Contains FixedConstants.scale ⟨1656008031465879,1656008033098447⟩
    (Real.log (359:ℝ)) := by
  exact FixedPrimeLogs.log359

theorem log361 : Contains FixedConstants.scale ⟨1657571784817576,1657571787519752⟩
    (Real.log (361:ℝ)) := by
  exact FixedLogProducts.product_step (n := 19) (m := 19)
      (a := ⟨828785892408788,828785893759876⟩) (b := ⟨828785892408788,828785893759876⟩)
      (by decide) (by decide) FixedPrimeLogs.log19
      log19

theorem log362 : Contains FixedConstants.scale ⟨1658350415931273,1658350418689741⟩
    (Real.log (362:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 181)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1463246830017826,1463246831594098⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log181

theorem log364 : Contains FixedConstants.scale ⟨1659901245041473,1659901250051745⟩
    (Real.log (364:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 182)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1464797659128026,1464797662956102⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log182

theorem log365 : Contains FixedConstants.scale ⟨1660673468838808,1660673471540984⟩
    (Real.log (365:ℝ)) := by
  exact FixedLogProducts.product_step (n := 5) (m := 73)
      (a := ⟨453016498299126,453016499537622⟩) (b := ⟨1207656970539682,1207656972003362⟩)
      (by decide) (by decide) FixedPrimeLogs.log5
      log73

theorem log367 : Contains FixedConstants.scale ⟨1662211587830241,1662211589462809⟩
    (Real.log (367:ℝ)) := by
  exact FixedPrimeLogs.log367

theorem log368 : Contains FixedConstants.scale ⟨1662977504354713,1662977510490881⟩
    (Real.log (368:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 184)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1467873918441266,1467873923395238⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log184

theorem log370 : Contains FixedConstants.scale ⟨1664503118871392,1664503122699470⟩
    (Real.log (370:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 185)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1469399532957945,1469399535603827⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log185

theorem log371 : Contains FixedConstants.scale ⟨1665262836403125,1665262839161597⟩
    (Real.log (371:ℝ)) := by
  exact FixedLogProducts.product_step (n := 7) (m := 53)
      (a := ⟨547725013237109,547725014531901⟩) (b := ⟨1117537823166016,1117537824629696⟩)
      (by decide) (by decide) FixedPrimeLogs.log7
      log53

theorem log373 : Contains FixedConstants.scale ⟨1666776146939247,1666776148571815⟩
    (Real.log (373:ℝ)) := by
  exact FixedPrimeLogs.log373

theorem log374 : Contains FixedConstants.scale ⟨1667529760670879,1667529764555251⟩
    (Real.log (374:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 187)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1472426174757432,1472426177459608⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log187

theorem log376 : Contains FixedConstants.scale ⟨1669030963529819,1669030968540089⟩
    (Real.log (376:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 188)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1473927377616372,1473927381444446⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log188

theorem log377 : Contains FixedConstants.scale ⟨1669778574593997,1669778577352469⟩
    (Real.log (377:ℝ)) := by
  exact FixedLogProducts.product_step (n := 13) (m := 29)
      (a := ⟨721969059977470,721969061328558⟩) (b := ⟨947809514616527,947809516023911⟩)
      (by decide) (by decide) FixedPrimeLogs.log13
      log29

theorem log379 : Contains FixedConstants.scale ⟨1671267864223173,1671267865855741⟩
    (Real.log (379:ℝ)) := by
  exact FixedPrimeLogs.log379

theorem log380 : Contains FixedConstants.scale ⟨1672009562534808,1672009567488784⟩
    (Real.log (380:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 190)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1476905976621361,1476905980393141⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log190

theorem log382 : Contains FixedConstants.scale ⟨1673487125958327,1673487128716795⟩
    (Real.log (382:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 191)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1478383540044880,1478383541621152⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log191

theorem log383 : Contains FixedConstants.scale ⟨1674223009232413,1674223010864981⟩
    (Real.log (383:ℝ)) := by
  exact FixedPrimeLogs.log383

end F8Direct.FixedIntegerLogs
