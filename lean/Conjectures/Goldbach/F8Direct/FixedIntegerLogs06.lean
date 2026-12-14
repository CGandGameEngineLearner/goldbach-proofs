import Conjectures.Goldbach.F8Direct.FixedLogProducts
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs00
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs01
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs02
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs03
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs04
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs05
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs06
import Conjectures.Goldbach.F8Direct.FixedIntegerLogs05

namespace F8Direct.FixedIntegerLogs
open FixedPoint

theorem log289 : Contains FixedConstants.scale ⟨1594957318713016,1594957321415192⟩
    (Real.log (289:ℝ)) := by
  exact FixedLogProducts.product_step (n := 17) (m := 17)
      (a := ⟨797478659356508,797478660707596⟩) (b := ⟨797478659356508,797478660707596⟩)
      (by decide) (by decide) FixedPrimeLogs.log17
      log17

theorem log290 : Contains FixedConstants.scale ⟨1595929598829100,1595929602657176⟩
    (Real.log (290:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 145)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1400826012915653,1400826015561533⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log145

theorem log292 : Contains FixedConstants.scale ⟨1597864142366576,1597864146194648⟩
    (Real.log (292:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 146)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1402760556453129,1402760559099005⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log146

theorem log293 : Contains FixedConstants.scale ⟨1598826452042470,1598826453618742⟩
    (Real.log (293:ℝ)) := by
  exact FixedPrimeLogs.log293

theorem log295 : Contains FixedConstants.scale ⟨1600741254623742,1600741257325918⟩
    (Real.log (295:ℝ)) := by
  exact FixedLogProducts.product_step (n := 5) (m := 59)
      (a := ⟨453016498299126,453016499537622⟩) (b := ⟨1147724756324616,1147724757788296⟩)
      (by decide) (by decide) FixedPrimeLogs.log5
      log59

theorem log296 : Contains FixedConstants.scale ⟨1601693792399160,1601693797353134⟩
    (Real.log (296:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 148)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1406590206485713,1406590210257491⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log148

theorem log298 : Contains FixedConstants.scale ⟨1603589255076472,1603589257778644⟩
    (Real.log (298:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 149)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1408485669163025,1408485670683001⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log149

theorem log299 : Contains FixedConstants.scale ⟨1604532220678395,1604532223436867⟩
    (Real.log (299:ℝ)) := by
  exact FixedLogProducts.product_step (n := 13) (m := 23)
      (a := ⟨721969059977470,721969061328558⟩) (b := ⟨882563160700925,882563162108309⟩)
      (by decide) (by decide) FixedPrimeLogs.log13
      log23

theorem log301 : Contains FixedConstants.scale ⟨1606408727499215,1606408730257687⟩
    (Real.log (301:ℝ)) := by
  exact FixedLogProducts.product_step (n := 7) (m := 43)
      (a := ⟨547725013237109,547725014531901⟩) (b := ⟨1058683714262106,1058683715725786⟩)
      (by decide) (by decide) FixedPrimeLogs.log7
      log43

theorem log302 : Contains FixedConstants.scale ⟨1607342310367426,1607342313069598⟩
    (Real.log (302:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 151)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1412238724453979,1412238725973955⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log151

theorem log304 : Contains FixedConstants.scale ⟨1609200236062576,1609200242142448⟩
    (Real.log (304:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 152)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1414096650149129,1414096655046805⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log152

theorem log305 : Contains FixedConstants.scale ⟨1610124622742178,1610124625444354⟩
    (Real.log (305:ℝ)) := by
  exact FixedLogProducts.product_step (n := 5) (m := 61)
      (a := ⟨453016498299126,453016499537622⟩) (b := ⟨1157108124443052,1157108125906732⟩)
      (by decide) (by decide) FixedPrimeLogs.log5
      log61

theorem log307 : Contains FixedConstants.scale ⟨1611964335584462,1611964337160734⟩
    (Real.log (307:ℝ)) := by
  exact FixedPrimeLogs.log307

theorem log308 : Contains FixedConstants.scale ⟨1612879700464927,1612879705475199⟩
    (Real.log (308:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 154)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1417776114551480,1417776118379556⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log154

theorem log310 : Contains FixedConstants.scale ⟨1614701551912914,1614701555740990⟩
    (Real.log (310:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 155)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1419597965999467,1419597968645347⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log155

theorem log311 : Contains FixedConstants.scale ⟨1615608075486518,1615608077062790⟩
    (Real.log (311:ℝ)) := by
  exact FixedPrimeLogs.log311

theorem log313 : Contains FixedConstants.scale ⟨1617412408438868,1617412410015140⟩
    (Real.log (313:ℝ)) := by
  exact FixedPrimeLogs.log313

theorem log314 : Contains FixedConstants.scale ⟨1618310255452862,1618310258155034⟩
    (Real.log (314:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 157)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1423206669539415,1423206671059391⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log157

theorem log316 : Contains FixedConstants.scale ⟨1620097403602892,1620097407430964⟩
    (Real.log (316:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 158)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1424993817689445,1424993820335321⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log158

theorem log317 : Contains FixedConstants.scale ⟨1620986741887938,1620986743464210⟩
    (Real.log (317:ℝ)) := by
  exact FixedPrimeLogs.log317

theorem log319 : Contains FixedConstants.scale ⟨1622757030017451,1622757032775923⟩
    (Real.log (319:ℝ)) := by
  exact FixedLogProducts.product_step (n := 11) (m := 29)
      (a := ⟨674947515400924,674947516752012⟩) (b := ⟨947809514616527,947809516023911⟩)
      (by decide) (by decide) FixedPrimeLogs.log11
      log29

theorem log320 : Contains FixedConstants.scale ⟨1623638013779808,1623638022111480⟩
    (Real.log (320:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 160)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1428534427866361,1428534435015837⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log160

theorem log322 : Contains FixedConstants.scale ⟨1625391759851481,1625391763735853⟩
    (Real.log (322:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 161)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1430288173938034,1430288176640210⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log161

theorem log323 : Contains FixedConstants.scale ⟨1626264551765296,1626264554467472⟩
    (Real.log (323:ℝ)) := by
  exact FixedLogProducts.product_step (n := 17) (m := 19)
      (a := ⟨797478659356508,797478660707596⟩) (b := ⟨828785892408788,828785893759876⟩)
      (by decide) (by decide) FixedPrimeLogs.log17
      log19

theorem log325 : Contains FixedConstants.scale ⟨1628002056575722,1628002060403802⟩
    (Real.log (325:ℝ)) := by
  exact FixedLogProducts.product_step (n := 5) (m := 65)
      (a := ⟨453016498299126,453016499537622⟩) (b := ⟨1174985558276596,1174985560866180⟩)
      (by decide) (by decide) FixedPrimeLogs.log5
      log65

theorem log326 : Contains FixedConstants.scale ⟨1628866804291036,1628866806993210⟩
    (Real.log (326:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 163)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1433763218377589,1433763219897567⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log163

theorem log328 : Contains FixedConstants.scale ⟨1630588368022406,1630588372976378⟩
    (Real.log (328:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 164)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1435484782108959,1435484785880735⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log164

theorem log329 : Contains FixedConstants.scale ⟨1631445219026587,1631445221785061⟩
    (Real.log (329:ℝ)) := by
  exact FixedLogProducts.product_step (n := 7) (m := 47)
      (a := ⟨547725013237109,547725014531901⟩) (b := ⟨1083720205789478,1083720207253160⟩)
      (by decide) (by decide) FixedPrimeLogs.log7
      log47

theorem log331 : Contains FixedConstants.scale ⟨1633151133788506,1633151135364778⟩
    (Real.log (331:ℝ)) := by
  exact FixedPrimeLogs.log331

theorem log332 : Contains FixedConstants.scale ⟨1634000228258844,1634000232086916⟩
    (Real.log (332:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 166)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1438896642345397,1438896644991273⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log166

theorem log334 : Contains FixedConstants.scale ⟨1635690774304224,1635690777006396⟩
    (Real.log (334:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 167)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1440587188390777,1440587189910753⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log167

theorem log335 : Contains FixedConstants.scale ⟨1636532254682090,1636532257384266⟩
    (Real.log (335:ℝ)) := by
  exact FixedLogProducts.product_step (n := 5) (m := 67)
      (a := ⟨453016498299126,453016499537622⟩) (b := ⟨1183515756382964,1183515757846644⟩)
      (by decide) (by decide) FixedPrimeLogs.log5
      log67

end F8Direct.FixedIntegerLogs
