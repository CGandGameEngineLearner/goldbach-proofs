import Conjectures.Goldbach.F8Direct.FixedLogProducts
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs00
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs01
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs02
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs03
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs04
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs05
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs06
import Conjectures.Goldbach.F8Direct.FixedIntegerLogs08

namespace F8Direct.FixedIntegerLogs
open FixedPoint

theorem log433 : Contains FixedConstants.scale ⟨1708760759784115,1708760761416683⟩
    (Real.log (433:ℝ)) := by
  exact FixedPrimeLogs.log433

theorem log434 : Contains FixedConstants.scale ⟨1709410066850897,1709410070735269⟩
    (Real.log (434:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 217)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1514306480937450,1514306483639626⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log217

theorem log436 : Contains FixedConstants.scale ⟨1710704206954583,1710704210838951⟩
    (Real.log (436:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 218)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1515600621041136,1515600623743308⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log218

theorem log437 : Contains FixedConstants.scale ⟨1711349053109713,1711349055868185⟩
    (Real.log (437:ℝ)) := by
  exact FixedLogProducts.product_step (n := 19) (m := 23)
      (a := ⟨828785892408788,828785893759876⟩) (b := ⟨882563160700925,882563162108309⟩)
      (by decide) (by decide) FixedPrimeLogs.log19
      log23

theorem log439 : Contains FixedConstants.scale ⟨1712634329769449,1712634331402017⟩
    (Real.log (439:ℝ)) := by
  exact FixedPrimeLogs.log439

theorem log440 : Contains FixedConstants.scale ⟨1713274771440391,1713274777576563⟩
    (Real.log (440:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 220)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1518171185526944,1518171190480920⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log220

theorem log442 : Contains FixedConstants.scale ⟨1714551305247425,1714551309131797⟩
    (Real.log (442:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 221)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1519447719333978,1519447722036154⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log221

theorem log443 : Contains FixedConstants.scale ⟨1715187408286325,1715187409918893⟩
    (Real.log (443:ℝ)) := by
  exact FixedPrimeLogs.log443

theorem log445 : Contains FixedConstants.scale ⟨1716455315176831,1716455317935303⟩
    (Real.log (445:ℝ)) := by
  exact FixedLogProducts.product_step (n := 5) (m := 89)
      (a := ⟨453016498299126,453016499537622⟩) (b := ⟨1263438816877705,1263438818397681⟩)
      (by decide) (by decide) FixedPrimeLogs.log5
      log89

theorem log446 : Contains FixedConstants.scale ⟨1717087133562585,1717087136321053⟩
    (Real.log (446:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 223)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1521983547649138,1521983549225410⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log223

theorem log448 : Contains FixedConstants.scale ⟨1718346528717791,1718346537105759⟩
    (Real.log (448:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 224)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1523242942804344,1523242950010116⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log224

theorem log449 : Contains FixedConstants.scale ⟨1718974124276809,1718974125909377⟩
    (Real.log (449:ℝ)) := by
  exact FixedPrimeLogs.log449

theorem log451 : Contains FixedConstants.scale ⟨1720225125682989,1720225128441461⟩
    (Real.log (451:ℝ)) := by
  exact FixedLogProducts.product_step (n := 11) (m := 41)
      (a := ⟨674947515400924,674947516752012⟩) (b := ⟨1045277610282065,1045277611689449⟩)
      (by decide) (by decide) FixedPrimeLogs.log11
      log41

theorem log452 : Contains FixedConstants.scale ⟨1720848547236843,1720848551121211⟩
    (Real.log (452:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 226)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1525744961323396,1525744964025568⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log226

theorem log454 : Contains FixedConstants.scale ⟨1722091264947381,1722091267705849⟩
    (Real.log (454:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 227)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1526987679033934,1526987680610206⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log227

theorem log455 : Contains FixedConstants.scale ⟨1722710571513705,1722710575398081⟩
    (Real.log (455:ℝ)) := by
  exact FixedLogProducts.product_step (n := 5) (m := 91)
      (a := ⟨453016498299126,453016499537622⟩) (b := ⟨1269694073214579,1269694075860459⟩)
      (by decide) (by decide) FixedPrimeLogs.log5
      log91

theorem log457 : Contains FixedConstants.scale ⟨1723945113990203,1723945115622771⟩
    (Real.log (457:ℝ)) := by
  exact FixedPrimeLogs.log457

theorem log458 : Contains FixedConstants.scale ⟨1724560359522939,1724560362281407⟩
    (Real.log (458:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 229)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1529456773609492,1529456775185764⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log229

theorem log460 : Contains FixedConstants.scale ⟨1725786830826945,1725786835837217⟩
    (Real.log (460:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 230)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1530683244913498,1530683248741574⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log230

theorem log461 : Contains FixedConstants.scale ⟨1726398070487779,1726398072120347⟩
    (Real.log (461:ℝ)) := by
  exact FixedPrimeLogs.log461

theorem log463 : Contains FixedConstants.scale ⟨1727616578783399,1727616580415967⟩
    (Real.log (463:ℝ)) := by
  exact FixedPrimeLogs.log463

theorem log464 : Contains FixedConstants.scale ⟨1728223858270315,1728223864406483⟩
    (Real.log (464:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 232)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1533120272356868,1533120277310840⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log232

theorem log466 : Contains FixedConstants.scale ⟨1729434506886627,1729434509645095⟩
    (Real.log (466:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 233)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1534330920973180,1534330922549452⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log233

theorem log467 : Contains FixedConstants.scale ⟨1730037883836491,1730037885469059⟩
    (Real.log (467:ℝ)) := by
  exact FixedPrimeLogs.log467

theorem log469 : Contains FixedConstants.scale ⟨1731240769620073,1731240772378545⟩
    (Real.log (469:ℝ)) := by
  exact FixedLogProducts.product_step (n := 7) (m := 67)
      (a := ⟨547725013237109,547725014531901⟩) (b := ⟨1183515756382964,1183515757846644⟩)
      (by decide) (by decide) FixedPrimeLogs.log7
      log67

theorem log470 : Contains FixedConstants.scale ⟨1731840290002051,1731840293886425⟩
    (Real.log (470:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 235)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1536736704088604,1536736706790782⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log235

theorem log472 : Contains FixedConstants.scale ⟨1733035514064957,1733035519075225⟩
    (Real.log (472:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 236)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1537931928151510,1537931931979582⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log236

theorem log473 : Contains FixedConstants.scale ⟨1733631229663030,1733631232477798⟩
    (Real.log (473:ℝ)) := by
  exact FixedLogProducts.product_step (n := 11) (m := 43)
      (a := ⟨674947515400924,674947516752012⟩) (b := ⟨1058683714262106,1058683715725786⟩)
      (by decide) (by decide) FixedPrimeLogs.log11
      log43

theorem log475 : Contains FixedConstants.scale ⟨1734818889007040,1734818892835120⟩
    (Real.log (475:ℝ)) := by
  exact FixedLogProducts.product_step (n := 5) (m := 95)
      (a := ⟨453016498299126,453016499537622⟩) (b := ⟨1281802390707914,1281802393297498⟩)
      (by decide) (by decide) FixedPrimeLogs.log5
      log95

theorem log476 : Contains FixedConstants.scale ⟨1735410844420511,1735410849430783⟩
    (Real.log (476:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 238)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1540307258507064,1540307262335140⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log238

theorem log478 : Contains FixedConstants.scale ⟨1736591035857009,1736591038615477⟩
    (Real.log (478:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 239)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1541487449943562,1541487451519834⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log239

theorem log479 : Contains FixedConstants.scale ⟨1737179281099493,1737179282732061⟩
    (Real.log (479:ℝ)) := by
  exact FixedPrimeLogs.log479

end F8Direct.FixedIntegerLogs
