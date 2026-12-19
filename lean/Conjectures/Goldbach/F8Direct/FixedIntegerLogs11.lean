import Conjectures.Goldbach.F8Direct.FixedLogProducts
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs00
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs01
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs02
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs03
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs04
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs05
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs06
import Conjectures.Goldbach.F8Direct.FixedIntegerLogs10

namespace F8Direct.FixedIntegerLogs
open FixedPoint

theorem log529 : Contains FixedConstants.scale ⟨1765126321401850,1765126324216618⟩
    (Real.log (529:ℝ)) := by
  exact FixedLogProducts.product_step (n := 23) (m := 23)
      (a := ⟨882563160700925,882563162108309⟩) (b := ⟨882563160700925,882563162108309⟩)
      (by decide) (by decide) FixedPrimeLogs.log23
      log23

theorem log530 : Contains FixedConstants.scale ⟨1765657907378589,1765657911262961⟩
    (Real.log (530:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 265)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1570554321465142,1570554324167318⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log265

theorem log532 : Contains FixedConstants.scale ⟨1766718077472791,1766718082483063⟩
    (Real.log (532:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 266)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1571614491559344,1571614495387420⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log266

theorem log533 : Contains FixedConstants.scale ⟨1767246670259535,1767246673018007⟩
    (Real.log (533:ℝ)) := by
  exact FixedLogProducts.product_step (n := 13) (m := 41)
      (a := ⟨721969059977470,721969061328558⟩) (b := ⟨1045277610282065,1045277611689449⟩)
      (by decide) (by decide) FixedPrimeLogs.log13
      log41

theorem log535 : Contains FixedConstants.scale ⟨1768300884887829,1768300887646301⟩
    (Real.log (535:ℝ)) := by
  exact FixedLogProducts.product_step (n := 5) (m := 107)
      (a := ⟨453016498299126,453016499537622⟩) (b := ⟨1315284386588703,1315284388108679⟩)
      (by decide) (by decide) FixedPrimeLogs.log5
      log107

theorem log536 : Contains FixedConstants.scale ⟨1768826514123305,1768826519133573⟩
    (Real.log (536:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 268)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1573722928209858,1573722932037930⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log268

theorem log538 : Contains FixedConstants.scale ⟨1769874840396601,1769874843155069⟩
    (Real.log (538:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 269)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1574771254483154,1574771256059426⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log269

theorem log539 : Contains FixedConstants.scale ⟨1770397541875142,1770397545815814⟩
    (Real.log (539:ℝ)) := by
  exact FixedLogProducts.product_step (n := 7) (m := 77)
      (a := ⟨547725013237109,547725014531901⟩) (b := ⟨1222672528638033,1222672531283913⟩)
      (by decide) (by decide) FixedPrimeLogs.log7
      log77

theorem log541 : Contains FixedConstants.scale ⟨1771440044121821,1771440045754389⟩
    (Real.log (541:ℝ)) := by
  exact FixedPrimeLogs.log541

theorem log542 : Contains FixedConstants.scale ⟨1771959849757773,1771959852516241⟩
    (Real.log (542:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 271)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1576856263844326,1576856265420598⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log271

theorem log544 : Contains FixedConstants.scale ⟨1772996588923743,1772996596185811⟩
    (Real.log (544:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 272)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1577893003010296,1577893009090168⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log272

theorem log545 : Contains FixedConstants.scale ⟨1773513533426815,1773513536185287⟩
    (Real.log (545:ℝ)) := by
  exact FixedLogProducts.product_step (n := 5) (m := 109)
      (a := ⟨453016498299126,453016499537622⟩) (b := ⟨1320497035127689,1320497036647665⟩)
      (by decide) (by decide) FixedPrimeLogs.log5
      log109

theorem log547 : Contains FixedConstants.scale ⟨1774544579013365,1774544580645933⟩
    (Real.log (547:ℝ)) := by
  exact FixedPrimeLogs.log547

theorem log548 : Contains FixedConstants.scale ⟨1775058687576891,1775058691461259⟩
    (Real.log (548:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 274)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1579955101663444,1579955104365616⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log274

theorem log550 : Contains FixedConstants.scale ⟨1776084097912623,1776084102922899⟩
    (Real.log (550:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 275)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1580980511999176,1580980515827256⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log275

theorem log551 : Contains FixedConstants.scale ⟨1776595407025315,1776595409783787⟩
    (Real.log (551:ℝ)) := by
  exact FixedLogProducts.product_step (n := 19) (m := 29)
      (a := ⟨828785892408788,828785893759876⟩) (b := ⟨947809514616527,947809516023911⟩)
      (by decide) (by decide) FixedPrimeLogs.log19
      log29

theorem log553 : Contains FixedConstants.scale ⟨1777615245013107,1777615247771579⟩
    (Real.log (553:ℝ)) := by
  exact FixedLogProducts.product_step (n := 7) (m := 79)
      (a := ⟨547725013237109,547725014531901⟩) (b := ⟨1229890231775998,1229890233239678⟩)
      (by decide) (by decide) FixedPrimeLogs.log7
      log79

theorem log554 : Contains FixedConstants.scale ⟨1778123781694733,1778123784453201⟩
    (Real.log (554:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 277)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1583020195781286,1583020197357558⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log277

theorem log556 : Contains FixedConstants.scale ⟨1779138106469849,1779138110354217⟩
    (Real.log (556:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 278)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1584034520556402,1584034523258574⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log278

theorem log557 : Contains FixedConstants.scale ⟨1779643902838249,1779643904470817⟩
    (Real.log (557:ℝ)) := by
  exact FixedPrimeLogs.log557

theorem log559 : Contains FixedConstants.scale ⟨1780652774239576,1780652777054344⟩
    (Real.log (559:ℝ)) := by
  exact FixedLogProducts.product_step (n := 13) (m := 43)
      (a := ⟨721969059977470,721969061328558⟩) (b := ⟨1058683714262106,1058683715725786⟩)
      (by decide) (by decide) FixedPrimeLogs.log13
      log43

theorem log560 : Contains FixedConstants.scale ⟨1781155855190023,1781155862452095⟩
    (Real.log (560:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 280)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1586052269276576,1586052275356452⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log280

theorem log562 : Contains FixedConstants.scale ⟨1782159334357465,1782159337115933⟩
    (Real.log (562:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 281)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1587055748444018,1587055750020290⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log281

theorem log563 : Contains FixedConstants.scale ⟨1782659735010805,1782659736643373⟩
    (Real.log (563:ℝ)) := by
  exact FixedPrimeLogs.log563

theorem log565 : Contains FixedConstants.scale ⟨1783657873709075,1783657876467547⟩
    (Real.log (565:ℝ)) := by
  exact FixedLogProducts.product_step (n := 5) (m := 113)
      (a := ⟨453016498299126,453016499537622⟩) (b := ⟨1330641375409949,1330641376929925⟩)
      (by decide) (by decide) FixedPrimeLogs.log5
      log113

theorem log566 : Contains FixedConstants.scale ⟨1784155619155707,1784155621914175⟩
    (Real.log (566:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 283)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1589052033242260,1589052034818532⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log283

theorem log568 : Contains FixedConstants.scale ⟨1785148476119953,1785148481130221⟩
    (Real.log (568:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 284)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1590044890206506,1590044894034578⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log284

theorem log569 : Contains FixedConstants.scale ⟨1785643596629007,1785643598261577⟩
    (Real.log (569:ℝ)) := by
  exact FixedPrimeLogs.log569

theorem log571 : Contains FixedConstants.scale ⟨1786631229139509,1786631230772077⟩
    (Real.log (571:ℝ)) := by
  exact FixedPrimeLogs.log571

theorem log572 : Contains FixedConstants.scale ⟨1787123747205288,1787123752271856⟩
    (Real.log (572:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 286)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1592020161291841,1592020165176213⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log286

theorem log574 : Contains FixedConstants.scale ⟨1788106209432621,1788106213316993⟩
    (Real.log (574:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 287)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1593002623519174,1593002626221350⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log287

theorem log575 : Contains FixedConstants.scale ⟨1788596157299177,1788596161183553⟩
    (Real.log (575:ℝ)) := by
  exact FixedLogProducts.product_step (n := 5) (m := 115)
      (a := ⟨453016498299126,453016499537622⟩) (b := ⟨1335579659000051,1335579661645931⟩)
      (by decide) (by decide) FixedPrimeLogs.log5
      log115

end F8Direct.FixedIntegerLogs
