import Conjectures.Goldbach.F8Direct.FixedLogProducts
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs00
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs01
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs02
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs03
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs04
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs05
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs06
import Conjectures.Goldbach.F8Direct.FixedIntegerLogs07

namespace F8Direct.FixedIntegerLogs
open FixedPoint

theorem log385 : Contains FixedConstants.scale ⟨1675689026937159,1675689030821535⟩
    (Real.log (385:ℝ)) := by
  exact FixedLogProducts.product_step (n := 5) (m := 77)
      (a := ⟨453016498299126,453016499537622⟩) (b := ⟨1222672528638033,1222672531283913⟩)
      (by decide) (by decide) FixedPrimeLogs.log5
      log77

theorem log386 : Contains FixedConstants.scale ⟨1676419183478091,1676419186236561⟩
    (Real.log (386:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 193)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1481315597564644,1481315599140918⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log193

theorem log388 : Contains FixedConstants.scale ⟨1677873837195055,1677873841079423⟩
    (Real.log (388:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 194)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1482770251281608,1482770253983780⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log194

theorem log389 : Contains FixedConstants.scale ⟨1678598356035517,1678598357668085⟩
    (Real.log (389:ℝ)) := by
  exact FixedPrimeLogs.log389

theorem log391 : Contains FixedConstants.scale ⟨1680041820057433,1680041822815905⟩
    (Real.log (391:ℝ)) := by
  exact FixedLogProducts.product_step (n := 17) (m := 23)
      (a := ⟨797478659356508,797478660707596⟩) (b := ⟨882563160700925,882563162108309⟩)
      (by decide) (by decide) FixedPrimeLogs.log17
      log23

theorem log392 : Contains FixedConstants.scale ⟨1680760784214559,1680760790350731⟩
    (Real.log (392:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 196)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1485657198301112,1485657203255088⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log196

theorem log394 : Contains FixedConstants.scale ⟨1682193231624643,1682193234383111⟩
    (Real.log (394:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 197)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1487089645711196,1487089647287468⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log197

theorem log395 : Contains FixedConstants.scale ⟨1682906730075124,1682906732777300⟩
    (Real.log (395:ℝ)) := by
  exact FixedLogProducts.product_step (n := 5) (m := 79)
      (a := ⟨453016498299126,453016499537622⟩) (b := ⟨1229890231775998,1229890233239678⟩)
      (by decide) (by decide) FixedPrimeLogs.log5
      log79

theorem log397 : Contains FixedConstants.scale ⟨1684328324422685,1684328326055253⟩
    (Real.log (397:ℝ)) := by
  exact FixedPrimeLogs.log397

theorem log398 : Contains FixedConstants.scale ⟨1685036437382141,1685036440140611⟩
    (Real.log (398:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 199)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1489932851468694,1489932853044968⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log199

theorem log400 : Contains FixedConstants.scale ⟨1686447340252040,1686447347457816⟩
    (Real.log (400:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 200)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1491343754338593,1491343760362173⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log200

theorem log401 : Contains FixedConstants.scale ⟨1687150152333855,1687150153966425⟩
    (Real.log (401:ℝ)) := by
  exact FixedPrimeLogs.log401

theorem log403 : Contains FixedConstants.scale ⟨1688550527677811,1688550530436283⟩
    (Real.log (403:ℝ)) := by
  exact FixedLogProducts.product_step (n := 13) (m := 31)
      (a := ⟨721969059977470,721969061328558⟩) (b := ⟨966581467700341,966581469107725⟩)
      (by decide) (by decide) FixedPrimeLogs.log13
      log31

theorem log404 : Contains FixedConstants.scale ⟨1689248111057349,1689248114941717⟩
    (Real.log (404:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 202)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1494144525143902,1494144527846074⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log202

theorem log406 : Contains FixedConstants.scale ⟨1690638113767083,1690638117651455⟩
    (Real.log (406:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 203)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1495534527853636,1495534530555812⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log203

theorem log407 : Contains FixedConstants.scale ⟨1691330550059743,1691330552818217⟩
    (Real.log (407:ℝ)) := by
  exact FixedLogProducts.product_step (n := 11) (m := 37)
      (a := ⟨674947515400924,674947516752012⟩) (b := ⟨1016383034658819,1016383036066205⟩)
      (by decide) (by decide) FixedPrimeLogs.log11
      log37

theorem log409 : Contains FixedConstants.scale ⟨1692710332669799,1692710334302367⟩
    (Real.log (409:ℝ)) := by
  exact FixedPrimeLogs.log409

theorem log410 : Contains FixedConstants.scale ⟨1693397694494638,1693397698322714⟩
    (Real.log (410:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 205)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1498294108581191,1498294111227071⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log205

theorem log412 : Contains FixedConstants.scale ⟨1694767405084699,1694767408969069⟩
    (Real.log (412:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 206)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1499663819171252,1499663821873426⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log206

theorem log413 : Contains FixedConstants.scale ⟨1695449769561725,1695449772320197⟩
    (Real.log (413:ℝ)) := by
  exact FixedLogProducts.product_step (n := 7) (m := 59)
      (a := ⟨547725013237109,547725014531901⟩) (b := ⟨1147724756324616,1147724757788296⟩)
      (by decide) (by decide) FixedPrimeLogs.log7
      log59

theorem log415 : Contains FixedConstants.scale ⟨1696809554731076,1696809557433252⟩
    (Real.log (415:ℝ)) := by
  exact FixedLogProducts.product_step (n := 5) (m := 83)
      (a := ⟨453016498299126,453016499537622⟩) (b := ⟨1243793056431950,1243793057895630⟩)
      (by decide) (by decide) FixedPrimeLogs.log5
      log83

theorem log416 : Contains FixedConstants.scale ⟨1697486989544705,1697486996806773⟩
    (Real.log (416:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 208)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1502383403631258,1502383409711130⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log208

theorem log418 : Contains FixedConstants.scale ⟨1698836993723159,1698836997607531⟩
    (Real.log (418:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 209)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1503733407809712,1503733410511888⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log209

theorem log419 : Contains FixedConstants.scale ⟨1699509575745149,1699509577377717⟩
    (Real.log (419:ℝ)) := by
  exact FixedPrimeLogs.log419

theorem log421 : Contains FixedConstants.scale ⟨1700849935309911,1700849936942479⟩
    (Real.log (421:ℝ)) := by
  exact FixedPrimeLogs.log421

theorem log422 : Contains FixedConstants.scale ⟨1701517728599245,1701517731357713⟩
    (Real.log (422:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 211)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1506414142685798,1506414144262070⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log211

theorem log424 : Contains FixedConstants.scale ⟨1702848580906357,1702848585916625⟩
    (Real.log (424:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 212)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1507744994992910,1507744998820982⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log212

theorem log425 : Contains FixedConstants.scale ⟨1703511655954760,1703511659782840⟩
    (Real.log (425:ℝ)) := by
  exact FixedLogProducts.product_step (n := 5) (m := 85)
      (a := ⟨453016498299126,453016499537622⟩) (b := ⟨1250495157655634,1250495160245218⟩)
      (by decide) (by decide) FixedPrimeLogs.log5
      log85

theorem log427 : Contains FixedConstants.scale ⟨1704833137680161,1704833140438633⟩
    (Real.log (427:ℝ)) := by
  exact FixedLogProducts.product_step (n := 7) (m := 61)
      (a := ⟨547725013237109,547725014531901⟩) (b := ⟨1157108124443052,1157108125906732⟩)
      (by decide) (by decide) FixedPrimeLogs.log7
      log61

theorem log428 : Contains FixedConstants.scale ⟨1705491558415597,1705491562299965⟩
    (Real.log (428:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 214)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1510387972502150,1510387975204322⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log214

theorem log430 : Contains FixedConstants.scale ⟨1706803798474679,1706803802359051⟩
    (Real.log (430:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 215)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1511700212561232,1511700215263408⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log215

theorem log431 : Contains FixedConstants.scale ⟨1707457632564387,1707457634196955⟩
    (Real.log (431:ℝ)) := by
  exact FixedPrimeLogs.log431

end F8Direct.FixedIntegerLogs
