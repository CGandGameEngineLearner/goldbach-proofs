import Conjectures.Goldbach.F8Direct.FixedLogProducts
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs00
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs01
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs02
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs03
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs04
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs05
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs06
import Conjectures.Goldbach.F8Direct.FixedIntegerLogs22

namespace F8Direct.FixedIntegerLogs
open FixedPoint

theorem log1105 : Contains FixedConstants.scale ⟨1972464217633104,1972464221573776⟩
    (Real.log (1105:ℝ)) := by
  exact FixedLogProducts.product_step (n := 5) (m := 221)
      (a := ⟨453016498299126,453016499537622⟩) (b := ⟨1519447719333978,1519447722036154⟩)
      (by decide) (by decide) FixedPrimeLogs.log5
      log221

theorem log1106 : Contains FixedConstants.scale ⟨1972718830926554,1972718834867222⟩
    (Real.log (1106:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 553)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1777615245013107,1777615247771579⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log553

theorem log1108 : Contains FixedConstants.scale ⟨1973227367608180,1973227371548844⟩
    (Real.log (1108:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 554)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1778123781694733,1778123784453201⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log554

theorem log1109 : Contains FixedConstants.scale ⟨1973481292952212,1973481294641076⟩
    (Real.log (1109:ℝ)) := by
  exact FixedPrimeLogs.log1109

theorem log1111 : Contains FixedConstants.scale ⟨1973988454631379,1973988457502443⟩
    (Real.log (1111:ℝ)) := by
  exact FixedLogProducts.product_step (n := 11) (m := 101)
      (a := ⟨674947515400924,674947516752012⟩) (b := ⟨1299040939230455,1299040940750431⟩)
      (by decide) (by decide) FixedPrimeLogs.log11
      log101

theorem log1112 : Contains FixedConstants.scale ⟨1974241692383296,1974241697449860⟩
    (Real.log (1112:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 556)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1779138106469849,1779138110354217⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log556

theorem log1114 : Contains FixedConstants.scale ⟨1974747488751696,1974747491566460⟩
    (Real.log (1114:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 557)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1779643902838249,1779643904470817⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log557

theorem log1115 : Contains FixedConstants.scale ⟨1975000045948264,1975000048763032⟩
    (Real.log (1115:ℝ)) := by
  exact FixedLogProducts.product_step (n := 5) (m := 223)
      (a := ⟨453016498299126,453016499537622⟩) (b := ⟨1521983547649138,1521983549225410⟩)
      (by decide) (by decide) FixedPrimeLogs.log5
      log223

theorem log1117 : Contains FixedConstants.scale ⟨1975504482088372,1975504483777236⟩
    (Real.log (1117:ℝ)) := by
  exact FixedPrimeLogs.log1117

theorem log1118 : Contains FixedConstants.scale ⟨1975756360153023,1975756364149987⟩
    (Real.log (1118:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 559)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1780652774239576,1780652777054344⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log559

theorem log1120 : Contains FixedConstants.scale ⟨1976259441103470,1976259449547738⟩
    (Real.log (1120:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 560)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1781155855190023,1781155862452095⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log560

theorem log1121 : Contains FixedConstants.scale ⟨1976510648733404,1976510651548172⟩
    (Real.log (1121:ℝ)) := by
  exact FixedLogProducts.product_step (n := 19) (m := 59)
      (a := ⟨828785892408788,828785893759876⟩) (b := ⟨1147724756324616,1147724757788296⟩)
      (by decide) (by decide) FixedPrimeLogs.log19
      log59

theorem log1123 : Contains FixedConstants.scale ⟨1977012387355608,1977012389044472⟩
    (Real.log (1123:ℝ)) := by
  exact FixedPrimeLogs.log1123

theorem log1124 : Contains FixedConstants.scale ⟨1977262920270912,1977262924211576⟩
    (Real.log (1124:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 562)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1782159334357465,1782159337115933⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log562

theorem log1126 : Contains FixedConstants.scale ⟨1977763320924252,1977763323739016⟩
    (Real.log (1126:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 563)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1782659735010805,1782659736643373⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log563

theorem log1127 : Contains FixedConstants.scale ⟨1978013187175143,1978013191172111⟩
    (Real.log (1127:ℝ)) := by
  exact FixedLogProducts.product_step (n := 7) (m := 161)
      (a := ⟨547725013237109,547725014531901⟩) (b := ⟨1430288173938034,1430288176640210⟩)
      (by decide) (by decide) FixedPrimeLogs.log7
      log161

theorem log1129 : Contains FixedConstants.scale ⟨1978512257565530,1978512259254394⟩
    (Real.log (1129:ℝ)) := by
  exact FixedPrimeLogs.log1129

theorem log1130 : Contains FixedConstants.scale ⟨1978761459622522,1978761463563190⟩
    (Real.log (1130:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 565)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1783657873709075,1783657876467547⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log565

theorem log1132 : Contains FixedConstants.scale ⟨1979259205069154,1979259209009818⟩
    (Real.log (1132:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 566)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1784155619155707,1784155621914175⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log566

theorem log1133 : Contains FixedConstants.scale ⟨1979507748658729,1979507751529795⟩
    (Real.log (1133:ℝ)) := by
  exact FixedLogProducts.product_step (n := 11) (m := 103)
      (a := ⟨674947515400924,674947516752012⟩) (b := ⟨1304560233257805,1304560234777783⟩)
      (by decide) (by decide) FixedPrimeLogs.log11
      log103

theorem log1135 : Contains FixedConstants.scale ⟨1980004177333060,1980004180147828⟩
    (Real.log (1135:ℝ)) := by
  exact FixedLogProducts.product_step (n := 5) (m := 227)
      (a := ⟨453016498299126,453016499537622⟩) (b := ⟨1526987679033934,1526987680610206⟩)
      (by decide) (by decide) FixedPrimeLogs.log5
      log227

theorem log1136 : Contains FixedConstants.scale ⟨1980252062033400,1980252068225864⟩
    (Real.log (1136:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 568)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1785148476119953,1785148481130221⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log568

theorem log1138 : Contains FixedConstants.scale ⟨1980747182542454,1980747185357220⟩
    (Real.log (1138:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 569)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1785643596629007,1785643598261577⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log569

theorem log1139 : Contains FixedConstants.scale ⟨1980994415739472,1980994418554240⟩
    (Real.log (1139:ℝ)) := by
  exact FixedLogProducts.product_step (n := 17) (m := 67)
      (a := ⟨797478659356508,797478660707596⟩) (b := ⟨1183515756382964,1183515757846644⟩)
      (by decide) (by decide) FixedPrimeLogs.log17
      log67

theorem log1141 : Contains FixedConstants.scale ⟨1981488231614698,1981488234429468⟩
    (Real.log (1141:ℝ)) := by
  exact FixedLogProducts.product_step (n := 7) (m := 163)
      (a := ⟨547725013237109,547725014531901⟩) (b := ⟨1433763218377589,1433763219897567⟩)
      (by decide) (by decide) FixedPrimeLogs.log7
      log163

theorem log1142 : Contains FixedConstants.scale ⟨1981734815052956,1981734817867720⟩
    (Real.log (1142:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 571)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1786631229139509,1786631230772077⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log571

theorem log1144 : Contains FixedConstants.scale ⟨1982227333118735,1982227339367499⟩
    (Real.log (1144:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 572)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1787123747205288,1787123752271856⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log572

theorem log1145 : Contains FixedConstants.scale ⟨1982473271908618,1982473274723386⟩
    (Real.log (1145:ℝ)) := by
  exact FixedLogProducts.product_step (n := 5) (m := 229)
      (a := ⟨453016498299126,453016499537622⟩) (b := ⟨1529456773609492,1529456775185764⟩)
      (by decide) (by decide) FixedPrimeLogs.log5
      log229

theorem log1147 : Contains FixedConstants.scale ⟨1982964502359160,1982964505173930⟩
    (Real.log (1147:ℝ)) := by
  exact FixedLogProducts.product_step (n := 31) (m := 37)
      (a := ⟨966581467700341,966581469107725⟩) (b := ⟨1016383034658819,1016383036066205⟩)
      (by decide) (by decide) FixedPrimeLogs.log31
      log37

theorem log1148 : Contains FixedConstants.scale ⟨1983209795346068,1983209800412636⟩
    (Real.log (1148:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 574)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1788106209432621,1788106213316993⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log574

theorem log1150 : Contains FixedConstants.scale ⟨1983699743212624,1983699748279196⟩
    (Real.log (1150:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 575)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1788596157299177,1788596161183553⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log575

theorem log1151 : Contains FixedConstants.scale ⟨1983944399392040,1983944401080904⟩
    (Real.log (1151:ℝ)) := by
  exact FixedPrimeLogs.log1151

end F8Direct.FixedIntegerLogs
