import Conjectures.Goldbach.F8Direct.FixedLogProducts
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs00
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs01
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs02
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs03
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs04
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs05
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs06
import Conjectures.Goldbach.F8Direct.FixedIntegerLogs04

namespace F8Direct.FixedIntegerLogs
open FixedPoint

theorem log241 : Contains FixedConstants.scale ⟨1543833088323842,1543833089900116⟩
    (Real.log (241:ℝ)) := by
  exact FixedPrimeLogs.log241

theorem log242 : Contains FixedConstants.scale ⟨1544998616715295,1544998620599667⟩
    (Real.log (242:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 121)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1349895030801848,1349895033504024⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log121

theorem log244 : Contains FixedConstants.scale ⟨1547315296269946,1547315300098018⟩
    (Real.log (244:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 122)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1352211710356499,1352211713002375⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log122

theorem log245 : Contains FixedConstants.scale ⟨1548466524773344,1548466528601424⟩
    (Real.log (245:ℝ)) := by
  exact FixedLogProducts.product_step (n := 5) (m := 49)
      (a := ⟨453016498299126,453016499537622⟩) (b := ⟨1095450026474218,1095450029063802⟩)
      (by decide) (by decide) FixedPrimeLogs.log5
      log49

theorem log247 : Contains FixedConstants.scale ⟨1550754952386258,1550754955088434⟩
    (Real.log (247:ℝ)) := by
  exact FixedLogProducts.product_step (n := 13) (m := 19)
      (a := ⟨721969059977470,721969061328558⟩) (b := ⟨828785892408788,828785893759876⟩)
      (by decide) (by decide) FixedPrimeLogs.log13
      log19

theorem log248 : Contains FixedConstants.scale ⟨1551892225440682,1551892230394654⟩
    (Real.log (248:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 124)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1356788639527235,1356788643299011⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log124

theorem log250 : Contains FixedConstants.scale ⟨1554153080810825,1554153085708509⟩
    (Real.log (250:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 125)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1359049494897378,1359049498612866⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log125

theorem log251 : Contains FixedConstants.scale ⟨1555276736564828,1555276738141100⟩
    (Real.log (251:ℝ)) := by
  exact FixedPrimeLogs.log251

theorem log253 : Contains FixedConstants.scale ⟨1557510676101849,1557510678860321⟩
    (Real.log (253:ℝ)) := by
  exact FixedLogProducts.product_step (n := 11) (m := 23)
      (a := ⟨674947515400924,674947516752012⟩) (b := ⟨882563160700925,882563162108309⟩)
      (by decide) (by decide) FixedPrimeLogs.log11
      log23

theorem log254 : Contains FixedConstants.scale ⟨1558621032492094,1558621035194266⟩
    (Real.log (254:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 127)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1363517446578647,1363517448098623⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log127

theorem log256 : Contains FixedConstants.scale ⟨1560828687307576,1560828696765144⟩
    (Real.log (256:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 128)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1365725101394129,1365725109669501⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log128

theorem log257 : Contains FixedConstants.scale ⟨1561926060968424,1561926062544696⟩
    (Real.log (257:ℝ)) := by
  exact FixedPrimeLogs.log257

theorem log259 : Contains FixedConstants.scale ⟨1564108047895928,1564108050598106⟩
    (Real.log (259:ℝ)) := by
  exact FixedLogProducts.product_step (n := 7) (m := 37)
      (a := ⟨547725013237109,547725014531901⟩) (b := ⟨1016383034658819,1016383036066205⟩)
      (by decide) (by decide) FixedPrimeLogs.log7
      log37

theorem log260 : Contains FixedConstants.scale ⟨1565192730103490,1565192735057466⟩
    (Real.log (260:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 130)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1370089144190043,1370089147961823⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log130

theorem log262 : Contains FixedConstants.scale ⟨1567349638156998,1567349640859170⟩
    (Real.log (262:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 131)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1372246052243551,1372246053763527⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log131

theorem log263 : Contains FixedConstants.scale ⟨1568421925642308,1568421927218580⟩
    (Real.log (263:ℝ)) := by
  exact FixedPrimeLogs.log263

theorem log265 : Contains FixedConstants.scale ⟨1570554321465142,1570554324167318⟩
    (Real.log (265:ℝ)) := by
  exact FixedLogProducts.product_step (n := 5) (m := 53)
      (a := ⟨453016498299126,453016499537622⟩) (b := ⟨1117537823166016,1117537824629696⟩)
      (by decide) (by decide) FixedPrimeLogs.log5
      log53

theorem log266 : Contains FixedConstants.scale ⟨1571614491559344,1571614495387420⟩
    (Real.log (266:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 133)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1376510905645897,1376510908291777⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log133

theorem log268 : Contains FixedConstants.scale ⟨1573722928209858,1573722932037930⟩
    (Real.log (268:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 134)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1378619342296411,1378619344942287⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log134

theorem log269 : Contains FixedConstants.scale ⟨1574771254483154,1574771256059426⟩
    (Real.log (269:ℝ)) := by
  exact FixedPrimeLogs.log269

theorem log271 : Contains FixedConstants.scale ⟨1576856263844326,1576856265420598⟩
    (Real.log (271:ℝ)) := by
  exact FixedPrimeLogs.log271

theorem log272 : Contains FixedConstants.scale ⟨1577893003010296,1577893009090168⟩
    (Real.log (272:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 136)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1382789417096849,1382789421994525⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log136

theorem log274 : Contains FixedConstants.scale ⟨1579955101663444,1579955104365616⟩
    (Real.log (274:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 137)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1384851515749997,1384851517269973⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log137

theorem log275 : Contains FixedConstants.scale ⟨1580980511999176,1580980515827256⟩
    (Real.log (275:ℝ)) := by
  exact FixedLogProducts.product_step (n := 5) (m := 55)
      (a := ⟨453016498299126,453016499537622⟩) (b := ⟨1127964013700050,1127964016289634⟩)
      (by decide) (by decide) FixedPrimeLogs.log5
      log55

theorem log277 : Contains FixedConstants.scale ⟨1583020195781286,1583020197357558⟩
    (Real.log (277:ℝ)) := by
  exact FixedPrimeLogs.log277

theorem log278 : Contains FixedConstants.scale ⟨1584034520556402,1584034523258574⟩
    (Real.log (278:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 139)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1388930934642955,1388930936162931⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log139

theorem log280 : Contains FixedConstants.scale ⟨1586052269276576,1586052275356452⟩
    (Real.log (280:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 140)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1390948683363129,1390948688260809⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log140

theorem log281 : Contains FixedConstants.scale ⟨1587055748444018,1587055750020290⟩
    (Real.log (281:ℝ)) := by
  exact FixedPrimeLogs.log281

theorem log283 : Contains FixedConstants.scale ⟨1589052033242260,1589052034818532⟩
    (Real.log (283:ℝ)) := by
  exact FixedPrimeLogs.log283

theorem log284 : Contains FixedConstants.scale ⟨1590044890206506,1590044894034578⟩
    (Real.log (284:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 142)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1394941304293059,1394941306938935⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log142

theorem log286 : Contains FixedConstants.scale ⟨1592020161291841,1592020165176213⟩
    (Real.log (286:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 143)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1396916575378394,1396916578080570⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log143

theorem log287 : Contains FixedConstants.scale ⟨1593002623519174,1593002626221350⟩
    (Real.log (287:ℝ)) := by
  exact FixedLogProducts.product_step (n := 7) (m := 41)
      (a := ⟨547725013237109,547725014531901⟩) (b := ⟨1045277610282065,1045277611689449⟩)
      (by decide) (by decide) FixedPrimeLogs.log7
      log41

end F8Direct.FixedIntegerLogs
