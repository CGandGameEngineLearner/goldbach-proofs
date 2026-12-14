import Conjectures.Goldbach.F8Direct.FixedLogProducts
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs00
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs01
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs02
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs03
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs04
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs05
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs06
import Conjectures.Goldbach.F8Direct.FixedIntegerLogs00

namespace F8Direct.FixedIntegerLogs
open FixedPoint

theorem log49 : Contains FixedConstants.scale ⟨1095450026474218,1095450029063802⟩
    (Real.log (49:ℝ)) := by
  exact FixedLogProducts.product_step (n := 7) (m := 7)
      (a := ⟨547725013237109,547725014531901⟩) (b := ⟨547725013237109,547725014531901⟩)
      (by decide) (by decide) FixedPrimeLogs.log7
      log7

theorem log50 : Contains FixedConstants.scale ⟨1101136582511699,1101136586170887⟩
    (Real.log (50:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 25)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨906032996598252,906032999075244⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log25

theorem log52 : Contains FixedConstants.scale ⟨1112176231804364,1112176235519844⟩
    (Real.log (52:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 26)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨917072645890917,917072648424201⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log26

theorem log53 : Contains FixedConstants.scale ⟨1117537823166016,1117537824629696⟩
    (Real.log (53:ℝ)) := by
  exact FixedPrimeLogs.log53

theorem log55 : Contains FixedConstants.scale ⟨1127964013700050,1127964016289634⟩
    (Real.log (55:ℝ)) := by
  exact FixedLogProducts.product_step (n := 5) (m := 11)
      (a := ⟨453016498299126,453016499537622⟩) (b := ⟨674947515400924,674947516752012⟩)
      (by decide) (by decide) FixedPrimeLogs.log5
      log11

theorem log56 : Contains FixedConstants.scale ⟨1133035770977450,1133035775818830⟩
    (Real.log (56:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 28)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨937932185064003,937932188723187⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log28

theorem log58 : Contains FixedConstants.scale ⟨1142913100529974,1142913103119554⟩
    (Real.log (58:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 29)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨947809514616527,947809516023911⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log29

theorem log59 : Contains FixedConstants.scale ⟨1147724756324616,1147724757788296⟩
    (Real.log (59:ℝ)) := by
  exact FixedPrimeLogs.log59

theorem log61 : Contains FixedConstants.scale ⟨1157108124443052,1157108125906732⟩
    (Real.log (61:ℝ)) := by
  exact FixedPrimeLogs.log61

theorem log62 : Contains FixedConstants.scale ⟨1161685053613788,1161685056203368⟩
    (Real.log (62:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 31)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨966581467700341,966581469107725⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log31

theorem log64 : Contains FixedConstants.scale ⟨1170621515480682,1170621522573858⟩
    (Real.log (64:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 32)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨975517929567235,975517935478215⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log32

theorem log65 : Contains FixedConstants.scale ⟨1174985558276596,1174985560866180⟩
    (Real.log (65:ℝ)) := by
  exact FixedLogProducts.product_step (n := 5) (m := 13)
      (a := ⟨453016498299126,453016499537622⟩) (b := ⟨721969059977470,721969061328558⟩)
      (by decide) (by decide) FixedPrimeLogs.log5
      log13

theorem log67 : Contains FixedConstants.scale ⟨1183515756382964,1183515757846644⟩
    (Real.log (67:ℝ)) := by
  exact FixedPrimeLogs.log67

theorem log68 : Contains FixedConstants.scale ⟨1187685831183402,1187685834898882⟩
    (Real.log (68:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 34)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨992582245269955,992582247803239⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log34

theorem log70 : Contains FixedConstants.scale ⟨1195845097449682,1195845101165166⟩
    (Real.log (70:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 35)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1000741511536235,1000741514069523⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log35

theorem log71 : Contains FixedConstants.scale ⟨1199837718379612,1199837719843292⟩
    (Real.log (71:ℝ)) := by
  exact FixedPrimeLogs.log71

theorem log73 : Contains FixedConstants.scale ⟨1207656970539682,1207656972003362⟩
    (Real.log (73:ℝ)) := by
  exact FixedPrimeLogs.log73

theorem log74 : Contains FixedConstants.scale ⟨1211486620572266,1211486623161848⟩
    (Real.log (74:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 37)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1016383034658819,1016383036066205⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log37

theorem log76 : Contains FixedConstants.scale ⟨1218993064235682,1218993067951162⟩
    (Real.log (76:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 38)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1023889478322235,1023889480855519⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log38

theorem log77 : Contains FixedConstants.scale ⟨1222672528638033,1222672531283913⟩
    (Real.log (77:ℝ)) := by
  exact FixedLogProducts.product_step (n := 7) (m := 11)
      (a := ⟨547725013237109,547725014531901⟩) (b := ⟨674947515400924,674947516752012⟩)
      (by decide) (by decide) FixedPrimeLogs.log7
      log11

theorem log79 : Contains FixedConstants.scale ⟨1229890231775998,1229890233239678⟩
    (Real.log (79:ℝ)) := by
  exact FixedPrimeLogs.log79

theorem log80 : Contains FixedConstants.scale ⟨1233430841952914,1233430847920194⟩
    (Real.log (80:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 40)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1038327256039467,1038327260824551⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log40

theorem log82 : Contains FixedConstants.scale ⟨1240381196195512,1240381198785092⟩
    (Real.log (82:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 41)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1045277610282065,1045277611689449⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log41

theorem log83 : Contains FixedConstants.scale ⟨1243793056431950,1243793057895630⟩
    (Real.log (83:ℝ)) := by
  exact FixedPrimeLogs.log83

theorem log85 : Contains FixedConstants.scale ⟨1250495157655634,1250495160245218⟩
    (Real.log (85:ℝ)) := by
  exact FixedLogProducts.product_step (n := 5) (m := 17)
      (a := ⟨453016498299126,453016499537622⟩) (b := ⟨797478659356508,797478660707596⟩)
      (by decide) (by decide) FixedPrimeLogs.log5
      log17

theorem log86 : Contains FixedConstants.scale ⟨1253787300175553,1253787302821429⟩
    (Real.log (86:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 43)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1058683714262106,1058683715725786⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log43

theorem log88 : Contains FixedConstants.scale ⟨1260258273141265,1260258278038941⟩
    (Real.log (88:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 44)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1065154687227818,1065154690943298⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log44

theorem log89 : Contains FixedConstants.scale ⟨1263438816877705,1263438818397681⟩
    (Real.log (89:ℝ)) := by
  exact FixedPrimeLogs.log89

theorem log91 : Contains FixedConstants.scale ⟨1269694073214579,1269694075860459⟩
    (Real.log (91:ℝ)) := by
  exact FixedLogProducts.product_step (n := 7) (m := 13)
      (a := ⟨547725013237109,547725014531901⟩) (b := ⟨721969059977470,721969061328558⟩)
      (by decide) (by decide) FixedPrimeLogs.log7
      log13

theorem log92 : Contains FixedConstants.scale ⟨1272770332527819,1272770336299595⟩
    (Real.log (92:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 46)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1077666746614372,1077666749203952⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log46

theorem log94 : Contains FixedConstants.scale ⟨1278823791702925,1278823794348803⟩
    (Real.log (94:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 47)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1083720205789478,1083720207253160⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log47

theorem log95 : Contains FixedConstants.scale ⟨1281802390707914,1281802393297498⟩
    (Real.log (95:ℝ)) := by
  exact FixedLogProducts.product_step (n := 5) (m := 19)
      (a := ⟨453016498299126,453016499537622⟩) (b := ⟨828785892408788,828785893759876⟩)
      (by decide) (by decide) FixedPrimeLogs.log5
      log19

end F8Direct.FixedIntegerLogs
