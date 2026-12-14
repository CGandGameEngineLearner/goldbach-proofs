import Conjectures.Goldbach.F8Direct.FixedLogProducts
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs00
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs01
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs02
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs03
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs04
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs05
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs06
import Conjectures.Goldbach.F8Direct.FixedIntegerLogs09

namespace F8Direct.FixedIntegerLogs
open FixedPoint

theorem log481 : Contains FixedConstants.scale ⟨1738352094636289,1738352097394763⟩
    (Real.log (481:ℝ)) := by
  exact FixedLogProducts.product_step (n := 13) (m := 37)
      (a := ⟨721969059977470,721969061328558⟩) (b := ⟨1016383034658819,1016383036066205⟩)
      (by decide) (by decide) FixedPrimeLogs.log13
      log37

theorem log482 : Contains FixedConstants.scale ⟨1738936674237289,1738936676995759⟩
    (Real.log (482:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 241)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1543833088323842,1543833089900116⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log241

theorem log484 : Contains FixedConstants.scale ⟨1740102202628742,1740102207695310⟩
    (Real.log (484:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 242)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1544998616715295,1544998620599667⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log242

theorem log485 : Contains FixedConstants.scale ⟨1740683163667287,1740683166425759⟩
    (Real.log (485:ℝ)) := by
  exact FixedLogProducts.product_step (n := 5) (m := 97)
      (a := ⟨453016498299126,453016499537622⟩) (b := ⟨1287666665368161,1287666666888137⟩)
      (by decide) (by decide) FixedPrimeLogs.log5
      log97

theorem log487 : Contains FixedConstants.scale ⟨1741841499102173,1741841500734741⟩
    (Real.log (487:ℝ)) := by
  exact FixedPrimeLogs.log487

theorem log488 : Contains FixedConstants.scale ⟨1742418882183393,1742418887193661⟩
    (Real.log (488:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 244)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1547315296269946,1547315300098018⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log244

theorem log490 : Contains FixedConstants.scale ⟨1743570110686791,1743570115697067⟩
    (Real.log (490:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 245)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1548466524773344,1548466528601424⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log245

theorem log491 : Contains FixedConstants.scale ⟨1744143965737957,1744143967370525⟩
    (Real.log (491:ℝ)) := by
  exact FixedPrimeLogs.log491

theorem log493 : Contains FixedConstants.scale ⟨1745288173973035,1745288176731507⟩
    (Real.log (493:ℝ)) := by
  exact FixedLogProducts.product_step (n := 17) (m := 29)
      (a := ⟨797478659356508,797478660707596⟩) (b := ⟨947809514616527,947809516023911⟩)
      (by decide) (by decide) FixedPrimeLogs.log17
      log29

theorem log494 : Contains FixedConstants.scale ⟨1745858538299705,1745858542184077⟩
    (Real.log (494:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 247)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1550754952386258,1550754955088434⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log247

theorem log496 : Contains FixedConstants.scale ⟨1746995811354129,1746995817490297⟩
    (Real.log (496:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 248)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1551892225440682,1551892230394654⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log248

theorem log497 : Contains FixedConstants.scale ⟨1747562731616721,1747562734375193⟩
    (Real.log (497:ℝ)) := by
  exact FixedLogProducts.product_step (n := 7) (m := 71)
      (a := ⟨547725013237109,547725014531901⟩) (b := ⟨1199837718379612,1199837719843292⟩)
      (by decide) (by decide) FixedPrimeLogs.log7
      log71

theorem log499 : Contains FixedConstants.scale ⟨1748693155292253,1748693156924821⟩
    (Real.log (499:ℝ)) := by
  exact FixedPrimeLogs.log499

theorem log500 : Contains FixedConstants.scale ⟨1749256666724272,1749256672804152⟩
    (Real.log (500:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 250)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1554153080810825,1554153085708509⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log250

theorem log502 : Contains FixedConstants.scale ⟨1750380322478275,1750380325236743⟩
    (Real.log (502:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 251)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1555276736564828,1555276738141100⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log251

theorem log503 : Contains FixedConstants.scale ⟨1750940472433473,1750940474066041⟩
    (Real.log (503:ℝ)) := by
  exact FixedPrimeLogs.log503

theorem log505 : Contains FixedConstants.scale ⟨1752057437529581,1752057440288053⟩
    (Real.log (505:ℝ)) := by
  exact FixedLogProducts.product_step (n := 5) (m := 101)
      (a := ⟨453016498299126,453016499537622⟩) (b := ⟨1299040939230455,1299040940750431⟩)
      (by decide) (by decide) FixedPrimeLogs.log5
      log101

theorem log506 : Contains FixedConstants.scale ⟨1752614262015296,1752614265955964⟩
    (Real.log (506:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 253)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1557510676101849,1557510678860321⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log253

theorem log508 : Contains FixedConstants.scale ⟨1753724618405541,1753724622289909⟩
    (Real.log (508:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 254)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1558621032492094,1558621035194266⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log254

theorem log509 : Contains FixedConstants.scale ⟨1754278159487047,1754278161119615⟩
    (Real.log (509:ℝ)) := by
  exact FixedPrimeLogs.log509

theorem log511 : Contains FixedConstants.scale ⟨1755381983776791,1755381986535263⟩
    (Real.log (511:ℝ)) := by
  exact FixedLogProducts.product_step (n := 7) (m := 73)
      (a := ⟨547725013237109,547725014531901⟩) (b := ⟨1207656970539682,1207656972003362⟩)
      (by decide) (by decide) FixedPrimeLogs.log7
      log73

theorem log512 : Contains FixedConstants.scale ⟨1755932273221023,1755932283860787⟩
    (Real.log (512:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 256)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1560828687307576,1560828696765144⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log256

theorem log514 : Contains FixedConstants.scale ⟨1757029646881871,1757029649640339⟩
    (Real.log (514:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 257)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1561926060968424,1561926062544696⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log257

theorem log515 : Contains FixedConstants.scale ⟨1757576731556931,1757576734315405⟩
    (Real.log (515:ℝ)) := by
  exact FixedLogProducts.product_step (n := 5) (m := 103)
      (a := ⟨453016498299126,453016499537622⟩) (b := ⟨1304560233257805,1304560234777783⟩)
      (by decide) (by decide) FixedPrimeLogs.log5
      log103

theorem log517 : Contains FixedConstants.scale ⟨1758667721190402,1758667724005172⟩
    (Real.log (517:ℝ)) := by
  exact FixedLogProducts.product_step (n := 11) (m := 47)
      (a := ⟨674947515400924,674947516752012⟩) (b := ⟨1083720205789478,1083720207253160⟩)
      (by decide) (by decide) FixedPrimeLogs.log11
      log47

theorem log518 : Contains FixedConstants.scale ⟨1759211633809375,1759211637693749⟩
    (Real.log (518:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 259)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1564108047895928,1564108050598106⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log259

theorem log520 : Contains FixedConstants.scale ⟨1760296316016937,1760296322153109⟩
    (Real.log (520:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 260)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1565192730103490,1565192735057466⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log260

theorem log521 : Contains FixedConstants.scale ⟨1760837096488327,1760837098120895⟩
    (Real.log (521:ℝ)) := by
  exact FixedPrimeLogs.log521

theorem log523 : Contains FixedConstants.scale ⟨1761915545994241,1761915547626809⟩
    (Real.log (523:ℝ)) := by
  exact FixedPrimeLogs.log523

theorem log524 : Contains FixedConstants.scale ⟨1762453224070445,1762453227954813⟩
    (Real.log (524:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 262)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1567349638156998,1567349640859170⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log262

theorem log526 : Contains FixedConstants.scale ⟨1763525511555755,1763525514314223⟩
    (Real.log (526:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 263)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1568421925642308,1568421927218580⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log263

theorem log527 : Contains FixedConstants.scale ⟨1764060127056849,1764060129815321⟩
    (Real.log (527:ℝ)) := by
  exact FixedLogProducts.product_step (n := 17) (m := 31)
      (a := ⟨797478659356508,797478660707596⟩) (b := ⟨966581467700341,966581469107725⟩)
      (by decide) (by decide) FixedPrimeLogs.log17
      log31

end F8Direct.FixedIntegerLogs
