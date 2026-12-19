import Conjectures.Goldbach.F8Direct.FixedLogProducts
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs00
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs01
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs02
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs03
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs04
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs05
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs06
import Conjectures.Goldbach.F8Direct.FixedIntegerLogs02

namespace F8Direct.FixedIntegerLogs
open FixedPoint

theorem log145 : Contains FixedConstants.scale ⟨1400826012915653,1400826015561533⟩
    (Real.log (145:ℝ)) := by
  exact FixedLogProducts.product_step (n := 5) (m := 29)
      (a := ⟨453016498299126,453016499537622⟩) (b := ⟨947809514616527,947809516023911⟩)
      (by decide) (by decide) FixedPrimeLogs.log5
      log29

theorem log146 : Contains FixedConstants.scale ⟨1402760556453129,1402760559099005⟩
    (Real.log (146:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 73)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1207656970539682,1207656972003362⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log73

theorem log148 : Contains FixedConstants.scale ⟨1406590206485713,1406590210257491⟩
    (Real.log (148:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 74)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1211486620572266,1211486623161848⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log74

theorem log149 : Contains FixedConstants.scale ⟨1408485669163025,1408485670683001⟩
    (Real.log (149:ℝ)) := by
  exact FixedPrimeLogs.log149

theorem log151 : Contains FixedConstants.scale ⟨1412238724453979,1412238725973955⟩
    (Real.log (151:ℝ)) := by
  exact FixedPrimeLogs.log151

theorem log152 : Contains FixedConstants.scale ⟨1414096650149129,1414096655046805⟩
    (Real.log (152:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 76)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1218993064235682,1218993067951162⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log76

theorem log154 : Contains FixedConstants.scale ⟨1417776114551480,1417776118379556⟩
    (Real.log (154:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 77)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1222672528638033,1222672531283913⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log77

theorem log155 : Contains FixedConstants.scale ⟨1419597965999467,1419597968645347⟩
    (Real.log (155:ℝ)) := by
  exact FixedLogProducts.product_step (n := 5) (m := 31)
      (a := ⟨453016498299126,453016499537622⟩) (b := ⟨966581467700341,966581469107725⟩)
      (by decide) (by decide) FixedPrimeLogs.log5
      log31

theorem log157 : Contains FixedConstants.scale ⟨1423206669539415,1423206671059391⟩
    (Real.log (157:ℝ)) := by
  exact FixedPrimeLogs.log157

theorem log158 : Contains FixedConstants.scale ⟨1424993817689445,1424993820335321⟩
    (Real.log (158:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 79)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1229890231775998,1229890233239678⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log79

theorem log160 : Contains FixedConstants.scale ⟨1428534427866361,1428534435015837⟩
    (Real.log (160:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 80)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1233430841952914,1233430847920194⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log80

theorem log161 : Contains FixedConstants.scale ⟨1430288173938034,1430288176640210⟩
    (Real.log (161:ℝ)) := by
  exact FixedLogProducts.product_step (n := 7) (m := 23)
      (a := ⟨547725013237109,547725014531901⟩) (b := ⟨882563160700925,882563162108309⟩)
      (by decide) (by decide) FixedPrimeLogs.log7
      log23

theorem log163 : Contains FixedConstants.scale ⟨1433763218377589,1433763219897567⟩
    (Real.log (163:ℝ)) := by
  exact FixedPrimeLogs.log163

theorem log164 : Contains FixedConstants.scale ⟨1435484782108959,1435484785880735⟩
    (Real.log (164:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 82)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1240381196195512,1240381198785092⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log82

theorem log166 : Contains FixedConstants.scale ⟨1438896642345397,1438896644991273⟩
    (Real.log (166:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 83)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1243793056431950,1243793057895630⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log83

theorem log167 : Contains FixedConstants.scale ⟨1440587188390777,1440587189910753⟩
    (Real.log (167:ℝ)) := by
  exact FixedPrimeLogs.log167

theorem log169 : Contains FixedConstants.scale ⟨1443938119954940,1443938122657116⟩
    (Real.log (169:ℝ)) := by
  exact FixedLogProducts.product_step (n := 13) (m := 13)
      (a := ⟨721969059977470,721969061328558⟩) (b := ⟨721969059977470,721969061328558⟩)
      (by decide) (by decide) FixedPrimeLogs.log13
      log13

theorem log170 : Contains FixedConstants.scale ⟨1445598743569081,1445598747340861⟩
    (Real.log (170:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 85)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1250495157655634,1250495160245218⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log85

theorem log172 : Contains FixedConstants.scale ⟨1448890886089000,1448890889917072⟩
    (Real.log (172:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 86)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1253787300175553,1253787302821429⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log86

theorem log173 : Contains FixedConstants.scale ⟨1450522630775184,1450522632351458⟩
    (Real.log (173:ℝ)) := by
  exact FixedPrimeLogs.log173

theorem log175 : Contains FixedConstants.scale ⟨1453758009835361,1453758013607145⟩
    (Real.log (175:ℝ)) := by
  exact FixedLogProducts.product_step (n := 5) (m := 35)
      (a := ⟨453016498299126,453016499537622⟩) (b := ⟨1000741511536235,1000741514069523⟩)
      (by decide) (by decide) FixedPrimeLogs.log5
      log35

theorem log176 : Contains FixedConstants.scale ⟨1455361859054712,1455361865134584⟩
    (Real.log (176:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 88)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1260258273141265,1260258278038941⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log88

theorem log178 : Contains FixedConstants.scale ⟨1458542402791152,1458542405493324⟩
    (Real.log (178:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 89)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1263438816877705,1263438818397681⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log89

theorem log179 : Contains FixedConstants.scale ⟨1460119298102554,1460119299678826⟩
    (Real.log (179:ℝ)) := by
  exact FixedPrimeLogs.log179

theorem log181 : Contains FixedConstants.scale ⟨1463246830017826,1463246831594098⟩
    (Real.log (181:ℝ)) := by
  exact FixedPrimeLogs.log181

theorem log182 : Contains FixedConstants.scale ⟨1464797659128026,1464797662956102⟩
    (Real.log (182:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 91)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1269694073214579,1269694075860459⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log91

theorem log184 : Contains FixedConstants.scale ⟨1467873918441266,1467873923395238⟩
    (Real.log (184:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 92)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1272770332527819,1272770336299595⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log92

theorem log185 : Contains FixedConstants.scale ⟨1469399532957945,1469399535603827⟩
    (Real.log (185:ℝ)) := by
  exact FixedLogProducts.product_step (n := 5) (m := 37)
      (a := ⟨453016498299126,453016499537622⟩) (b := ⟨1016383034658819,1016383036066205⟩)
      (by decide) (by decide) FixedPrimeLogs.log5
      log37

theorem log187 : Contains FixedConstants.scale ⟨1472426174757432,1472426177459608⟩
    (Real.log (187:ℝ)) := by
  exact FixedLogProducts.product_step (n := 11) (m := 17)
      (a := ⟨674947515400924,674947516752012⟩) (b := ⟨797478659356508,797478660707596⟩)
      (by decide) (by decide) FixedPrimeLogs.log11
      log17

theorem log188 : Contains FixedConstants.scale ⟨1473927377616372,1473927381444446⟩
    (Real.log (188:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 94)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1278823791702925,1278823794348803⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log94

theorem log190 : Contains FixedConstants.scale ⟨1476905976621361,1476905980393141⟩
    (Real.log (190:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 95)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1281802390707914,1281802393297498⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log95

theorem log191 : Contains FixedConstants.scale ⟨1478383540044880,1478383541621152⟩
    (Real.log (191:ℝ)) := by
  exact FixedPrimeLogs.log191

end F8Direct.FixedIntegerLogs
