import Conjectures.Goldbach.F8Direct.FixedLogProducts
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs00
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs01
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs02
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs03
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs04
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs05
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs06
import Conjectures.Goldbach.F8Direct.FixedIntegerLogs23

namespace F8Direct.FixedIntegerLogs
open FixedPoint

theorem log1153 : Contains FixedConstants.scale ⟨1984433071349348,1984433073038212⟩
    (Real.log (1153:ℝ)) := by
  exact FixedPrimeLogs.log1153

theorem log1154 : Contains FixedConstants.scale ⟨1984677088986952,1984677091801716⟩
    (Real.log (1154:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 577)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1789573503073505,1789573504706073⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log577

theorem log1156 : Contains FixedConstants.scale ⟨1985164490539910,1985164495606478⟩
    (Real.log (1156:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 578)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1790060904626463,1790060908510835⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log578

theorem log1157 : Contains FixedConstants.scale ⟨1985407876855175,1985407879726239⟩
    (Real.log (1157:ℝ)) := by
  exact FixedLogProducts.product_step (n := 13) (m := 89)
      (a := ⟨721969059977470,721969061328558⟩) (b := ⟨1263438816877705,1263438818397681⟩)
      (by decide) (by decide) FixedPrimeLogs.log13
      log89

theorem log1159 : Contains FixedConstants.scale ⟨1985894016851840,1985894019666608⟩
    (Real.log (1159:ℝ)) := by
  exact FixedLogProducts.product_step (n := 19) (m := 61)
      (a := ⟨828785892408788,828785893759876⟩) (b := ⟨1157108124443052,1157108125906732⟩)
      (by decide) (by decide) FixedPrimeLogs.log19
      log61

theorem log1160 : Contains FixedConstants.scale ⟨1986136770655994,1986136776848462⟩
    (Real.log (1160:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 580)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1791033184742547,1791033189752819⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log580

theorem log1162 : Contains FixedConstants.scale ⟨1986621655582506,1986621659523174⟩
    (Real.log (1162:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 581)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1791518069669059,1791518072427531⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log581

theorem log1163 : Contains FixedConstants.scale ⟨1986863785735688,1986863787424552⟩
    (Real.log (1163:ℝ)) := by
  exact FixedPrimeLogs.log1163

theorem log1165 : Contains FixedConstants.scale ⟨1987347419272306,1987347422087074⟩
    (Real.log (1165:ℝ)) := by
  exact FixedLogProducts.product_step (n := 5) (m := 233)
      (a := ⟨453016498299126,453016499537622⟩) (b := ⟨1534330920973180,1534330922549452⟩)
      (by decide) (by decide) FixedPrimeLogs.log5
      log233

theorem log1166 : Contains FixedConstants.scale ⟨1987588924480387,1987588928477351⟩
    (Real.log (1166:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 583)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1792485338566940,1792485341381708⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log583

theorem log1168 : Contains FixedConstants.scale ⟨1988071314193470,1988071320385934⟩
    (Real.log (1168:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 584)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1792967728280023,1792967733290291⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log584

theorem log1169 : Contains FixedConstants.scale ⟨1988312201627886,1988312204442654⟩
    (Real.log (1169:ℝ)) := by
  exact FixedLogProducts.product_step (n := 7) (m := 167)
      (a := ⟨547725013237109,547725014531901⟩) (b := ⟨1440587188390777,1440587189910753⟩)
      (by decide) (by decide) FixedPrimeLogs.log7
      log167

theorem log1171 : Contains FixedConstants.scale ⟨1988793356114512,1988793357803376⟩
    (Real.log (1171:ℝ)) := by
  exact FixedPrimeLogs.log1171

theorem log1172 : Contains FixedConstants.scale ⟨1989033623869364,1989033627810028⟩
    (Real.log (1172:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 586)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1793930037955917,1793930040714385⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log586

theorem log1174 : Contains FixedConstants.scale ⟨1989513547782528,1989513550597292⟩
    (Real.log (1174:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 587)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1794409961869081,1794409963501649⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log587

theorem log1175 : Contains FixedConstants.scale ⟨1989753202387730,1989753206328404⟩
    (Real.log (1175:ℝ)) := by
  exact FixedLogProducts.product_step (n := 5) (m := 235)
      (a := ⟨453016498299126,453016499537622⟩) (b := ⟨1536736704088604,1536736706790782⟩)
      (by decide) (by decide) FixedPrimeLogs.log5
      log235

theorem log1177 : Contains FixedConstants.scale ⟨1990231901989627,1990231904860691⟩
    (Real.log (1177:ℝ)) := by
  exact FixedLogProducts.product_step (n := 11) (m := 107)
      (a := ⟨674947515400924,674947516752012⟩) (b := ⟨1315284386588703,1315284388108679⟩)
      (by decide) (by decide) FixedPrimeLogs.log11
      log107

theorem log1178 : Contains FixedConstants.scale ⟨1990470946022576,1990470949963244⟩
    (Real.log (1178:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 589)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1795367360109129,1795367362867601⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log589

theorem log1180 : Contains FixedConstants.scale ⟨1990948426450636,1990948431517204⟩
    (Real.log (1180:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 590)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1795844840537189,1795844844421561⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log590

theorem log1181 : Contains FixedConstants.scale ⟨1991186865236956,1991186866925820⟩
    (Real.log (1181:ℝ)) := by
  exact FixedPrimeLogs.log1181

theorem log1183 : Contains FixedConstants.scale ⟨1991663133192049,1991663137189017⟩
    (Real.log (1183:ℝ)) := by
  exact FixedLogProducts.product_step (n := 7) (m := 169)
      (a := ⟨547725013237109,547725014531901⟩) (b := ⟨1443938119954940,1443938122657116⟩)
      (by decide) (by decide) FixedPrimeLogs.log7
      log169

theorem log1184 : Contains FixedConstants.scale ⟨1991900964226054,1991900971544420⟩
    (Real.log (1184:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 592)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1796797378312607,1796797384448777⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log592

theorem log1186 : Contains FixedConstants.scale ⟨1992376029842458,1992376032657222⟩
    (Real.log (1186:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 593)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1797272443929011,1797272445561579⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log593

theorem log1187 : Contains FixedConstants.scale ⟨1992613261752538,1992613263441402⟩
    (Real.log (1187:ℝ)) := by
  exact FixedPrimeLogs.log1187

theorem log1189 : Contains FixedConstants.scale ⟨1993087124898592,1993087127713360⟩
    (Real.log (1189:ℝ)) := by
  exact FixedLogProducts.product_step (n := 29) (m := 41)
      (a := ⟨947809514616527,947809516023911⟩) (b := ⟨1045277610282065,1045277611689449⟩)
      (by decide) (by decide) FixedPrimeLogs.log29
      log41

theorem log1190 : Contains FixedConstants.scale ⟨1993323756806190,1993323761872762⟩
    (Real.log (1190:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 595)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1798220170892743,1798220174777119⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log595

theorem log1192 : Contains FixedConstants.scale ⟨1993796426903366,1993796431969930⟩
    (Real.log (1192:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 596)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1798692840989919,1798692844874287⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log596

theorem log1193 : Contains FixedConstants.scale ⟨1994032466322368,1994032468011232⟩
    (Real.log (1193:ℝ)) := by
  exact FixedPrimeLogs.log1193

theorem log1195 : Contains FixedConstants.scale ⟨1994503948242688,1994503951057456⟩
    (Real.log (1195:ℝ)) := by
  exact FixedLogProducts.product_step (n := 5) (m := 239)
      (a := ⟨453016498299126,453016499537622⟩) (b := ⟨1541487449943562,1541487451519834⟩)
      (by decide) (by decide) FixedPrimeLogs.log5
      log239

theorem log1196 : Contains FixedConstants.scale ⟨1994739392505289,1994739397628153⟩
    (Real.log (1196:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 598)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1799635806591842,1799635810532510⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log598

theorem log1198 : Contains FixedConstants.scale ⟨1995209694479658,1995209697294422⟩
    (Real.log (1198:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 599)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1800106108566211,1800106110198779⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log599

theorem log1199 : Contains FixedConstants.scale ⟨1995444550528613,1995444553399677⟩
    (Real.log (1199:ℝ)) := by
  exact FixedLogProducts.product_step (n := 11) (m := 109)
      (a := ⟨674947515400924,674947516752012⟩) (b := ⟨1320497035127689,1320497036647665⟩)
      (by decide) (by decide) FixedPrimeLogs.log11
      log109

end F8Direct.FixedIntegerLogs
