import Conjectures.Goldbach.F8Direct.FixedLogProducts
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs00
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs01
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs02
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs03
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs04
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs05
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs06
import Conjectures.Goldbach.F8Direct.FixedIntegerLogs03

namespace F8Direct.FixedIntegerLogs
open FixedPoint

theorem log193 : Contains FixedConstants.scale ⟨1481315597564644,1481315599140918⟩
    (Real.log (193:ℝ)) := by
  exact FixedPrimeLogs.log193

theorem log194 : Contains FixedConstants.scale ⟨1482770251281608,1482770253983780⟩
    (Real.log (194:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 97)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1287666665368161,1287666666888137⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log97

theorem log196 : Contains FixedConstants.scale ⟨1485657198301112,1485657203255088⟩
    (Real.log (196:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 98)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1290553612387665,1290553616159445⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log98

theorem log197 : Contains FixedConstants.scale ⟨1487089645711196,1487089647287468⟩
    (Real.log (197:ℝ)) := by
  exact FixedPrimeLogs.log197

theorem log199 : Contains FixedConstants.scale ⟨1489932851468694,1489932853044968⟩
    (Real.log (199:ℝ)) := by
  exact FixedPrimeLogs.log199

theorem log200 : Contains FixedConstants.scale ⟨1491343754338593,1491343760362173⟩
    (Real.log (200:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 100)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1296240168425146,1296240173266530⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log100

theorem log202 : Contains FixedConstants.scale ⟨1494144525143902,1494144527846074⟩
    (Real.log (202:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 101)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1299040939230455,1299040940750431⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log101

theorem log203 : Contains FixedConstants.scale ⟨1495534527853636,1495534530555812⟩
    (Real.log (203:ℝ)) := by
  exact FixedLogProducts.product_step (n := 7) (m := 29)
      (a := ⟨547725013237109,547725014531901⟩) (b := ⟨947809514616527,947809516023911⟩)
      (by decide) (by decide) FixedPrimeLogs.log7
      log29

theorem log205 : Contains FixedConstants.scale ⟨1498294108581191,1498294111227071⟩
    (Real.log (205:ℝ)) := by
  exact FixedLogProducts.product_step (n := 5) (m := 41)
      (a := ⟨453016498299126,453016499537622⟩) (b := ⟨1045277610282065,1045277611689449⟩)
      (by decide) (by decide) FixedPrimeLogs.log5
      log41

theorem log206 : Contains FixedConstants.scale ⟨1499663819171252,1499663821873426⟩
    (Real.log (206:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 103)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1304560233257805,1304560234777783⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log103

theorem log208 : Contains FixedConstants.scale ⟨1502383403631258,1502383409711130⟩
    (Real.log (208:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 104)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1307279817717811,1307279822615487⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log104

theorem log209 : Contains FixedConstants.scale ⟨1503733407809712,1503733410511888⟩
    (Real.log (209:ℝ)) := by
  exact FixedLogProducts.product_step (n := 11) (m := 19)
      (a := ⟨674947515400924,674947516752012⟩) (b := ⟨828785892408788,828785893759876⟩)
      (by decide) (by decide) FixedPrimeLogs.log11
      log19

theorem log211 : Contains FixedConstants.scale ⟨1506414142685798,1506414144262070⟩
    (Real.log (211:ℝ)) := by
  exact FixedPrimeLogs.log211

theorem log212 : Contains FixedConstants.scale ⟨1507744994992910,1507744998820982⟩
    (Real.log (212:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 106)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1312641409079463,1312641411725339⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log106

theorem log214 : Contains FixedConstants.scale ⟨1510387972502150,1510387975204322⟩
    (Real.log (214:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 107)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1315284386588703,1315284388108679⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log107

theorem log215 : Contains FixedConstants.scale ⟨1511700212561232,1511700215263408⟩
    (Real.log (215:ℝ)) := by
  exact FixedLogProducts.product_step (n := 5) (m := 43)
      (a := ⟨453016498299126,453016499537622⟩) (b := ⟨1058683714262106,1058683715725786⟩)
      (by decide) (by decide) FixedPrimeLogs.log5
      log43

theorem log217 : Contains FixedConstants.scale ⟨1514306480937450,1514306483639626⟩
    (Real.log (217:ℝ)) := by
  exact FixedLogProducts.product_step (n := 7) (m := 31)
      (a := ⟨547725013237109,547725014531901⟩) (b := ⟨966581467700341,966581469107725⟩)
      (by decide) (by decide) FixedPrimeLogs.log7
      log31

theorem log218 : Contains FixedConstants.scale ⟨1515600621041136,1515600623743308⟩
    (Real.log (218:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 109)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1320497035127689,1320497036647665⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log109

theorem log220 : Contains FixedConstants.scale ⟨1518171185526944,1518171190480920⟩
    (Real.log (220:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 110)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1323067599613497,1323067603385277⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log110

theorem log221 : Contains FixedConstants.scale ⟨1519447719333978,1519447722036154⟩
    (Real.log (221:ℝ)) := by
  exact FixedLogProducts.product_step (n := 13) (m := 17)
      (a := ⟨721969059977470,721969061328558⟩) (b := ⟨797478659356508,797478660707596⟩)
      (by decide) (by decide) FixedPrimeLogs.log13
      log17

theorem log223 : Contains FixedConstants.scale ⟨1521983547649138,1521983549225410⟩
    (Real.log (223:ℝ)) := by
  exact FixedPrimeLogs.log223

theorem log224 : Contains FixedConstants.scale ⟨1523242942804344,1523242950010116⟩
    (Real.log (224:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 112)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1328139356890897,1328139362914473⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log112

theorem log226 : Contains FixedConstants.scale ⟨1525744961323396,1525744964025568⟩
    (Real.log (226:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 113)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1330641375409949,1330641376929925⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log113

theorem log227 : Contains FixedConstants.scale ⟨1526987679033934,1526987680610206⟩
    (Real.log (227:ℝ)) := by
  exact FixedPrimeLogs.log227

theorem log229 : Contains FixedConstants.scale ⟨1529456773609492,1529456775185764⟩
    (Real.log (229:ℝ)) := by
  exact FixedPrimeLogs.log229

theorem log230 : Contains FixedConstants.scale ⟨1530683244913498,1530683248741574⟩
    (Real.log (230:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 115)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1335579659000051,1335579661645931⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log115

theorem log232 : Contains FixedConstants.scale ⟨1533120272356868,1533120277310840⟩
    (Real.log (232:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 116)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1338016686443421,1338016690215197⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log116

theorem log233 : Contains FixedConstants.scale ⟨1534330920973180,1534330922549452⟩
    (Real.log (233:ℝ)) := by
  exact FixedPrimeLogs.log233

theorem log235 : Contains FixedConstants.scale ⟨1536736704088604,1536736706790782⟩
    (Real.log (235:ℝ)) := by
  exact FixedLogProducts.product_step (n := 5) (m := 47)
      (a := ⟨453016498299126,453016499537622⟩) (b := ⟨1083720205789478,1083720207253160⟩)
      (by decide) (by decide) FixedPrimeLogs.log5
      log47

theorem log236 : Contains FixedConstants.scale ⟨1537931928151510,1537931931979582⟩
    (Real.log (236:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 118)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1342828342238063,1342828344883939⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log118

theorem log238 : Contains FixedConstants.scale ⟨1540307258507064,1540307262335140⟩
    (Real.log (238:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 119)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1345203672593617,1345203675239497⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log119

theorem log239 : Contains FixedConstants.scale ⟨1541487449943562,1541487451519834⟩
    (Real.log (239:ℝ)) := by
  exact FixedPrimeLogs.log239

end F8Direct.FixedIntegerLogs
