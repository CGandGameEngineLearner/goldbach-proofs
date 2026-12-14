import Conjectures.Goldbach.F8Direct.FixedLogProducts
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs00
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs01
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs02
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs03
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs04
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs05
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs06
import Conjectures.Goldbach.F8Direct.FixedIntegerLogs01

namespace F8Direct.FixedIntegerLogs
open FixedPoint

theorem log97 : Contains FixedConstants.scale ⟨1287666665368161,1287666666888137⟩
    (Real.log (97:ℝ)) := by
  exact FixedPrimeLogs.log97

theorem log98 : Contains FixedConstants.scale ⟨1290553612387665,1290553616159445⟩
    (Real.log (98:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 49)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1095450026474218,1095450029063802⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log49

theorem log100 : Contains FixedConstants.scale ⟨1296240168425146,1296240173266530⟩
    (Real.log (100:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 50)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1101136582511699,1101136586170887⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log50

theorem log101 : Contains FixedConstants.scale ⟨1299040939230455,1299040940750431⟩
    (Real.log (101:ℝ)) := by
  exact FixedPrimeLogs.log101

theorem log103 : Contains FixedConstants.scale ⟨1304560233257805,1304560234777783⟩
    (Real.log (103:ℝ)) := by
  exact FixedPrimeLogs.log103

theorem log104 : Contains FixedConstants.scale ⟨1307279817717811,1307279822615487⟩
    (Real.log (104:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 52)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1112176231804364,1112176235519844⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log52

theorem log106 : Contains FixedConstants.scale ⟨1312641409079463,1312641411725339⟩
    (Real.log (106:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 53)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1117537823166016,1117537824629696⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log53

theorem log107 : Contains FixedConstants.scale ⟨1315284386588703,1315284388108679⟩
    (Real.log (107:ℝ)) := by
  exact FixedPrimeLogs.log107

theorem log109 : Contains FixedConstants.scale ⟨1320497035127689,1320497036647665⟩
    (Real.log (109:ℝ)) := by
  exact FixedPrimeLogs.log109

theorem log110 : Contains FixedConstants.scale ⟨1323067599613497,1323067603385277⟩
    (Real.log (110:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 55)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1127964013700050,1127964016289634⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log55

theorem log112 : Contains FixedConstants.scale ⟨1328139356890897,1328139362914473⟩
    (Real.log (112:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 56)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1133035770977450,1133035775818830⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log56

theorem log113 : Contains FixedConstants.scale ⟨1330641375409949,1330641376929925⟩
    (Real.log (113:ℝ)) := by
  exact FixedPrimeLogs.log113

theorem log115 : Contains FixedConstants.scale ⟨1335579659000051,1335579661645931⟩
    (Real.log (115:ℝ)) := by
  exact FixedLogProducts.product_step (n := 5) (m := 23)
      (a := ⟨453016498299126,453016499537622⟩) (b := ⟨882563160700925,882563162108309⟩)
      (by decide) (by decide) FixedPrimeLogs.log5
      log23

theorem log116 : Contains FixedConstants.scale ⟨1338016686443421,1338016690215197⟩
    (Real.log (116:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 58)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1142913100529974,1142913103119554⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log58

theorem log118 : Contains FixedConstants.scale ⟨1342828342238063,1342828344883939⟩
    (Real.log (118:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 59)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1147724756324616,1147724757788296⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log59

theorem log119 : Contains FixedConstants.scale ⟨1345203672593617,1345203675239497⟩
    (Real.log (119:ℝ)) := by
  exact FixedLogProducts.product_step (n := 7) (m := 17)
      (a := ⟨547725013237109,547725014531901⟩) (b := ⟨797478659356508,797478660707596⟩)
      (by decide) (by decide) FixedPrimeLogs.log7
      log17

theorem log121 : Contains FixedConstants.scale ⟨1349895030801848,1349895033504024⟩
    (Real.log (121:ℝ)) := by
  exact FixedLogProducts.product_step (n := 11) (m := 11)
      (a := ⟨674947515400924,674947516752012⟩) (b := ⟨674947515400924,674947516752012⟩)
      (by decide) (by decide) FixedPrimeLogs.log11
      log11

theorem log122 : Contains FixedConstants.scale ⟨1352211710356499,1352211713002375⟩
    (Real.log (122:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 61)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1157108124443052,1157108125906732⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log61

theorem log124 : Contains FixedConstants.scale ⟨1356788639527235,1356788643299011⟩
    (Real.log (124:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 62)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1161685053613788,1161685056203368⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log62

theorem log125 : Contains FixedConstants.scale ⟨1359049494897378,1359049498612866⟩
    (Real.log (125:ℝ)) := by
  exact FixedLogProducts.product_step (n := 5) (m := 25)
      (a := ⟨453016498299126,453016499537622⟩) (b := ⟨906032996598252,906032999075244⟩)
      (by decide) (by decide) FixedPrimeLogs.log5
      log25

theorem log127 : Contains FixedConstants.scale ⟨1363517446578647,1363517448098623⟩
    (Real.log (127:ℝ)) := by
  exact FixedPrimeLogs.log127

theorem log128 : Contains FixedConstants.scale ⟨1365725101394129,1365725109669501⟩
    (Real.log (128:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 64)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1170621515480682,1170621522573858⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log64

theorem log130 : Contains FixedConstants.scale ⟨1370089144190043,1370089147961823⟩
    (Real.log (130:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 65)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1174985558276596,1174985560866180⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log65

theorem log131 : Contains FixedConstants.scale ⟨1372246052243551,1372246053763527⟩
    (Real.log (131:ℝ)) := by
  exact FixedPrimeLogs.log131

theorem log133 : Contains FixedConstants.scale ⟨1376510905645897,1376510908291777⟩
    (Real.log (133:ℝ)) := by
  exact FixedLogProducts.product_step (n := 7) (m := 19)
      (a := ⟨547725013237109,547725014531901⟩) (b := ⟨828785892408788,828785893759876⟩)
      (by decide) (by decide) FixedPrimeLogs.log7
      log19

theorem log134 : Contains FixedConstants.scale ⟨1378619342296411,1378619344942287⟩
    (Real.log (134:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 67)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1183515756382964,1183515757846644⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log67

theorem log136 : Contains FixedConstants.scale ⟨1382789417096849,1382789421994525⟩
    (Real.log (136:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 68)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1187685831183402,1187685834898882⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log68

theorem log137 : Contains FixedConstants.scale ⟨1384851515749997,1384851517269973⟩
    (Real.log (137:ℝ)) := by
  exact FixedPrimeLogs.log137

theorem log139 : Contains FixedConstants.scale ⟨1388930934642955,1388930936162931⟩
    (Real.log (139:ℝ)) := by
  exact FixedPrimeLogs.log139

theorem log140 : Contains FixedConstants.scale ⟨1390948683363129,1390948688260809⟩
    (Real.log (140:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 70)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1195845097449682,1195845101165166⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log70

theorem log142 : Contains FixedConstants.scale ⟨1394941304293059,1394941306938935⟩
    (Real.log (142:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 71)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1199837718379612,1199837719843292⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log71

theorem log143 : Contains FixedConstants.scale ⟨1396916575378394,1396916578080570⟩
    (Real.log (143:ℝ)) := by
  exact FixedLogProducts.product_step (n := 11) (m := 13)
      (a := ⟨674947515400924,674947516752012⟩) (b := ⟨721969059977470,721969061328558⟩)
      (by decide) (by decide) FixedPrimeLogs.log11
      log13

end F8Direct.FixedIntegerLogs
