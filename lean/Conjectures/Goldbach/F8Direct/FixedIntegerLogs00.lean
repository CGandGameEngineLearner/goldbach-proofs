import Conjectures.Goldbach.F8Direct.FixedLogProducts
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs00
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs01
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs02
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs03
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs04
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs05
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs06

namespace F8Direct.FixedIntegerLogs
open FixedPoint

theorem log1 : Contains FixedConstants.scale ⟨0,0⟩
    (Real.log (1:ℝ)) := by
  exact FixedLogProducts.empty_log FixedConstants.scale

theorem log2 : Contains FixedConstants.scale ⟨195103585913447,195103587095643⟩
    (Real.log (2:ℝ)) := by
  exact FixedPrimeLogs.log2

theorem log4 : Contains FixedConstants.scale ⟨390207171826894,390207174191286⟩
    (Real.log (4:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 2)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨195103585913447,195103587095643⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log2

theorem log5 : Contains FixedConstants.scale ⟨453016498299126,453016499537622⟩
    (Real.log (5:ℝ)) := by
  exact FixedPrimeLogs.log5

theorem log7 : Contains FixedConstants.scale ⟨547725013237109,547725014531901⟩
    (Real.log (7:ℝ)) := by
  exact FixedPrimeLogs.log7

theorem log8 : Contains FixedConstants.scale ⟨585310757740341,585310761286929⟩
    (Real.log (8:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 4)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨390207171826894,390207174191286⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log4

theorem log10 : Contains FixedConstants.scale ⟨648120084212573,648120086633265⟩
    (Real.log (10:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 5)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨453016498299126,453016499537622⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log5

theorem log11 : Contains FixedConstants.scale ⟨674947515400924,674947516752012⟩
    (Real.log (11:ℝ)) := by
  exact FixedPrimeLogs.log11

theorem log13 : Contains FixedConstants.scale ⟨721969059977470,721969061328558⟩
    (Real.log (13:ℝ)) := by
  exact FixedPrimeLogs.log13

theorem log14 : Contains FixedConstants.scale ⟨742828599150556,742828601627544⟩
    (Real.log (14:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 7)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨547725013237109,547725014531901⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log7

theorem log16 : Contains FixedConstants.scale ⟨780414343653788,780414348382572⟩
    (Real.log (16:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 8)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨585310757740341,585310761286929⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log8

theorem log17 : Contains FixedConstants.scale ⟨797478659356508,797478660707596⟩
    (Real.log (17:ℝ)) := by
  exact FixedPrimeLogs.log17

theorem log19 : Contains FixedConstants.scale ⟨828785892408788,828785893759876⟩
    (Real.log (19:ℝ)) := by
  exact FixedPrimeLogs.log19

theorem log20 : Contains FixedConstants.scale ⟨843223670126020,843223673728908⟩
    (Real.log (20:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 10)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨648120084212573,648120086633265⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log10

theorem log22 : Contains FixedConstants.scale ⟨870051101314371,870051103847655⟩
    (Real.log (22:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 11)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨674947515400924,674947516752012⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log11

theorem log23 : Contains FixedConstants.scale ⟨882563160700925,882563162108309⟩
    (Real.log (23:ℝ)) := by
  exact FixedPrimeLogs.log23

theorem log25 : Contains FixedConstants.scale ⟨906032996598252,906032999075244⟩
    (Real.log (25:ℝ)) := by
  exact FixedLogProducts.product_step (n := 5) (m := 5)
      (a := ⟨453016498299126,453016499537622⟩) (b := ⟨453016498299126,453016499537622⟩)
      (by decide) (by decide) FixedPrimeLogs.log5
      log5

theorem log26 : Contains FixedConstants.scale ⟨917072645890917,917072648424201⟩
    (Real.log (26:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 13)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨721969059977470,721969061328558⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log13

theorem log28 : Contains FixedConstants.scale ⟨937932185064003,937932188723187⟩
    (Real.log (28:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 14)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨742828599150556,742828601627544⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log14

theorem log29 : Contains FixedConstants.scale ⟨947809514616527,947809516023911⟩
    (Real.log (29:ℝ)) := by
  exact FixedPrimeLogs.log29

theorem log31 : Contains FixedConstants.scale ⟨966581467700341,966581469107725⟩
    (Real.log (31:ℝ)) := by
  exact FixedPrimeLogs.log31

theorem log32 : Contains FixedConstants.scale ⟨975517929567235,975517935478215⟩
    (Real.log (32:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 16)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨780414343653788,780414348382572⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log16

theorem log34 : Contains FixedConstants.scale ⟨992582245269955,992582247803239⟩
    (Real.log (34:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 17)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨797478659356508,797478660707596⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log17

theorem log35 : Contains FixedConstants.scale ⟨1000741511536235,1000741514069523⟩
    (Real.log (35:ℝ)) := by
  exact FixedLogProducts.product_step (n := 5) (m := 7)
      (a := ⟨453016498299126,453016499537622⟩) (b := ⟨547725013237109,547725014531901⟩)
      (by decide) (by decide) FixedPrimeLogs.log5
      log7

theorem log37 : Contains FixedConstants.scale ⟨1016383034658819,1016383036066205⟩
    (Real.log (37:ℝ)) := by
  exact FixedPrimeLogs.log37

theorem log38 : Contains FixedConstants.scale ⟨1023889478322235,1023889480855519⟩
    (Real.log (38:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 19)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨828785892408788,828785893759876⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log19

theorem log40 : Contains FixedConstants.scale ⟨1038327256039467,1038327260824551⟩
    (Real.log (40:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 20)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨843223670126020,843223673728908⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log20

theorem log41 : Contains FixedConstants.scale ⟨1045277610282065,1045277611689449⟩
    (Real.log (41:ℝ)) := by
  exact FixedPrimeLogs.log41

theorem log43 : Contains FixedConstants.scale ⟨1058683714262106,1058683715725786⟩
    (Real.log (43:ℝ)) := by
  exact FixedPrimeLogs.log43

theorem log44 : Contains FixedConstants.scale ⟨1065154687227818,1065154690943298⟩
    (Real.log (44:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 22)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨870051101314371,870051103847655⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log22

theorem log46 : Contains FixedConstants.scale ⟨1077666746614372,1077666749203952⟩
    (Real.log (46:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 23)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨882563160700925,882563162108309⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log23

theorem log47 : Contains FixedConstants.scale ⟨1083720205789478,1083720207253160⟩
    (Real.log (47:ℝ)) := by
  exact FixedPrimeLogs.log47

end F8Direct.FixedIntegerLogs
