import Conjectures.Goldbach.F8Direct.FixedLogProducts
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs00
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs01
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs02
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs03
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs04
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs05
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs06
import Conjectures.Goldbach.F8Direct.FixedIntegerLogs20

namespace F8Direct.FixedIntegerLogs
open FixedPoint

theorem log1009 : Contains FixedConstants.scale ⟨1946882198417620,1946882200106484⟩
    (Real.log (1009:ℝ)) := by
  exact FixedPrimeLogs.log1009

theorem log1010 : Contains FixedConstants.scale ⟨1947161023443028,1947161027383696⟩
    (Real.log (1010:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 505)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1752057437529581,1752057440288053⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log505

theorem log1012 : Contains FixedConstants.scale ⟨1947717847928743,1947717853051607⟩
    (Real.log (1012:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 506)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1752614262015296,1752614265955964⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log506

theorem log1013 : Contains FixedConstants.scale ⟨1947995849629842,1947995851318706⟩
    (Real.log (1013:ℝ)) := by
  exact FixedPrimeLogs.log1013

theorem log1015 : Contains FixedConstants.scale ⟨1948551026152762,1948551030093434⟩
    (Real.log (1015:ℝ)) := by
  exact FixedLogProducts.product_step (n := 5) (m := 203)
      (a := ⟨453016498299126,453016499537622⟩) (b := ⟨1495534527853636,1495534530555812⟩)
      (by decide) (by decide) FixedPrimeLogs.log5
      log203

theorem log1016 : Contains FixedConstants.scale ⟨1948828204318988,1948828209385552⟩
    (Real.log (1016:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 508)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1753724618405541,1753724622289909⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log508

theorem log1018 : Contains FixedConstants.scale ⟨1949381745400494,1949381748215258⟩
    (Real.log (1018:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 509)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1754278159487047,1754278161119615⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log509

theorem log1019 : Contains FixedConstants.scale ⟨1949658108260274,1949658109949138⟩
    (Real.log (1019:ℝ)) := by
  exact FixedPrimeLogs.log1019

theorem log1021 : Contains FixedConstants.scale ⟨1950210020156142,1950210021845006⟩
    (Real.log (1021:ℝ)) := by
  exact FixedPrimeLogs.log1021

theorem log1022 : Contains FixedConstants.scale ⟨1950485569690238,1950485573630906⟩
    (Real.log (1022:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 511)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1755381983776791,1755381986535263⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log511

theorem log1024 : Contains FixedConstants.scale ⟨1951035859134470,1951035870956430⟩
    (Real.log (1024:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 512)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1755932273221023,1755932283860787⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log512

theorem log1025 : Contains FixedConstants.scale ⟨1951310606880317,1951310610764693⟩
    (Real.log (1025:ℝ)) := by
  exact FixedLogProducts.product_step (n := 5) (m := 205)
      (a := ⟨453016498299126,453016499537622⟩) (b := ⟨1498294108581191,1498294111227071⟩)
      (by decide) (by decide) FixedPrimeLogs.log5
      log205

theorem log1027 : Contains FixedConstants.scale ⟨1951859291753468,1951859294568236⟩
    (Real.log (1027:ℝ)) := by
  exact FixedLogProducts.product_step (n := 13) (m := 79)
      (a := ⟨721969059977470,721969061328558⟩) (b := ⟨1229890231775998,1229890233239678⟩)
      (by decide) (by decide) FixedPrimeLogs.log13
      log79

theorem log1028 : Contains FixedConstants.scale ⟨1952133232795318,1952133236735982⟩
    (Real.log (1028:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 514)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1757029646881871,1757029649640339⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log514

theorem log1030 : Contains FixedConstants.scale ⟨1952680317470378,1952680321411048⟩
    (Real.log (1030:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 515)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1757576731556931,1757576734315405⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log515

theorem log1031 : Contains FixedConstants.scale ⟨1952953462699922,1952953464388786⟩
    (Real.log (1031:ℝ)) := by
  exact FixedPrimeLogs.log1031

theorem log1033 : Contains FixedConstants.scale ⟨1953498957011566,1953498958700430⟩
    (Real.log (1033:ℝ)) := by
  exact FixedPrimeLogs.log1033

theorem log1034 : Contains FixedConstants.scale ⟨1953771307103849,1953771311100815⟩
    (Real.log (1034:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 517)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1758667721190402,1758667724005172⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log517

theorem log1036 : Contains FixedConstants.scale ⟨1954315219722822,1954315224789392⟩
    (Real.log (1036:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 518)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1759211633809375,1759211637693749⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log518

theorem log1037 : Contains FixedConstants.scale ⟨1954586783799560,1954586786614328⟩
    (Real.log (1037:ℝ)) := by
  exact FixedLogProducts.product_step (n := 17) (m := 61)
      (a := ⟨797478659356508,797478660707596⟩) (b := ⟨1157108124443052,1157108125906732⟩)
      (by decide) (by decide) FixedPrimeLogs.log17
      log61

theorem log1039 : Contains FixedConstants.scale ⟨1955129125525890,1955129127214754⟩
    (Real.log (1039:ℝ)) := by
  exact FixedPrimeLogs.log1039

theorem log1040 : Contains FixedConstants.scale ⟨1955399901930384,1955399909248752⟩
    (Real.log (1040:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 520)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1760296316016937,1760296322153109⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log520

theorem log1042 : Contains FixedConstants.scale ⟨1955940682401774,1955940685216538⟩
    (Real.log (1042:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 521)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1760837096488327,1760837098120895⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log521

theorem log1043 : Contains FixedConstants.scale ⟨1956210682400134,1956210685214902⟩
    (Real.log (1043:ℝ)) := by
  exact FixedLogProducts.product_step (n := 7) (m := 149)
      (a := ⟨547725013237109,547725014531901⟩) (b := ⟨1408485669163025,1408485670683001⟩)
      (by decide) (by decide) FixedPrimeLogs.log7
      log149

theorem log1045 : Contains FixedConstants.scale ⟨1956749906108838,1956749910049510⟩
    (Real.log (1045:ℝ)) := by
  exact FixedLogProducts.product_step (n := 5) (m := 209)
      (a := ⟨453016498299126,453016499537622⟩) (b := ⟨1503733407809712,1503733410511888⟩)
      (by decide) (by decide) FixedPrimeLogs.log5
      log209

theorem log1046 : Contains FixedConstants.scale ⟨1957019131907688,1957019134722452⟩
    (Real.log (1046:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 523)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1761915545994241,1761915547626809⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log523

theorem log1048 : Contains FixedConstants.scale ⟨1957556809983892,1957556815050456⟩
    (Real.log (1048:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 524)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1762453224070445,1762453227954813⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log524

theorem log1049 : Contains FixedConstants.scale ⟨1957825266606502,1957825268295366⟩
    (Real.log (1049:ℝ)) := by
  exact FixedPrimeLogs.log1049

theorem log1051 : Contains FixedConstants.scale ⟨1958361409581384,1958361411270248⟩
    (Real.log (1051:ℝ)) := by
  exact FixedPrimeLogs.log1051

theorem log1052 : Contains FixedConstants.scale ⟨1958629097469202,1958629101409866⟩
    (Real.log (1052:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 526)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1763525511555755,1763525514314223⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log526

theorem log1054 : Contains FixedConstants.scale ⟨1959163712970296,1959163716910964⟩
    (Real.log (1054:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 527)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1764060127056849,1764060129815321⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log527

theorem log1055 : Contains FixedConstants.scale ⟨1959430640984924,1959430643799692⟩
    (Real.log (1055:ℝ)) := by
  exact FixedLogProducts.product_step (n := 5) (m := 211)
      (a := ⟨453016498299126,453016499537622⟩) (b := ⟨1506414142685798,1506414144262070⟩)
      (by decide) (by decide) FixedPrimeLogs.log5
      log211

end F8Direct.FixedIntegerLogs
