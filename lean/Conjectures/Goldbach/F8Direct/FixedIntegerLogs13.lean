import Conjectures.Goldbach.F8Direct.FixedLogProducts
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs00
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs01
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs02
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs03
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs04
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs05
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs06
import Conjectures.Goldbach.F8Direct.FixedIntegerLogs12

namespace F8Direct.FixedIntegerLogs
open FixedPoint

theorem log625 : Contains FixedConstants.scale ⟨1812065993196504,1812065998150488⟩
    (Real.log (625:ℝ)) := by
  exact FixedLogProducts.product_step (n := 5) (m := 125)
      (a := ⟨453016498299126,453016499537622⟩) (b := ⟨1359049494897378,1359049498612866⟩)
      (by decide) (by decide) FixedPrimeLogs.log5
      log125

theorem log626 : Contains FixedConstants.scale ⟨1812515994352315,1812515997110783⟩
    (Real.log (626:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 313)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1617412408438868,1617412410015140⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log313

theorem log628 : Contains FixedConstants.scale ⟨1813413841366309,1813413845250677⟩
    (Real.log (628:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 314)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1618310255452862,1618310258155034⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log314

theorem log629 : Contains FixedConstants.scale ⟨1813861694015327,1813861696773801⟩
    (Real.log (629:ℝ)) := by
  exact FixedLogProducts.product_step (n := 17) (m := 37)
      (a := ⟨797478659356508,797478660707596⟩) (b := ⟨1016383034658819,1016383036066205⟩)
      (by decide) (by decide) FixedPrimeLogs.log17
      log37

theorem log631 : Contains FixedConstants.scale ⟨1814755266683369,1814755268315939⟩
    (Real.log (631:ℝ)) := by
  exact FixedPrimeLogs.log631

theorem log632 : Contains FixedConstants.scale ⟨1815200989516339,1815200994526607⟩
    (Real.log (632:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 316)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1620097403602892,1620097407430964⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log316

theorem log634 : Contains FixedConstants.scale ⟨1816090327801385,1816090330559853⟩
    (Real.log (634:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 317)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1620986741887938,1620986743464210⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log317

theorem log635 : Contains FixedConstants.scale ⟨1816533944877773,1816533947636245⟩
    (Real.log (635:ℝ)) := by
  exact FixedLogProducts.product_step (n := 5) (m := 127)
      (a := ⟨453016498299126,453016499537622⟩) (b := ⟨1363517446578647,1363517448098623⟩)
      (by decide) (by decide) FixedPrimeLogs.log5
      log127

theorem log637 : Contains FixedConstants.scale ⟨1817419086451688,1817419090392360⟩
    (Real.log (637:ℝ)) := by
  exact FixedLogProducts.product_step (n := 7) (m := 91)
      (a := ⟨547725013237109,547725014531901⟩) (b := ⟨1269694073214579,1269694075860459⟩)
      (by decide) (by decide) FixedPrimeLogs.log7
      log91

theorem log638 : Contains FixedConstants.scale ⟨1817860615930898,1817860619871566⟩
    (Real.log (638:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 319)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1622757030017451,1622757032775923⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log319

theorem log640 : Contains FixedConstants.scale ⟨1818741599693255,1818741609207123⟩
    (Real.log (640:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 320)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1623638013779808,1623638022111480⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log320

theorem log641 : Contains FixedConstants.scale ⟨1819181065045123,1819181066677691⟩
    (Real.log (641:ℝ)) := by
  exact FixedPrimeLogs.log641

theorem log643 : Contains FixedConstants.scale ⟨1820057934840605,1820057936473173⟩
    (Real.log (643:ℝ)) := by
  exact FixedPrimeLogs.log643

theorem log644 : Contains FixedConstants.scale ⟨1820495345764928,1820495350831496⟩
    (Real.log (644:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 322)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1625391759851481,1625391763735853⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log322

theorem log646 : Contains FixedConstants.scale ⟨1821368137678743,1821368141563115⟩
    (Real.log (646:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 323)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1626264551765296,1626264554467472⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log323

theorem log647 : Contains FixedConstants.scale ⟨1821803521686023,1821803523318591⟩
    (Real.log (647:ℝ)) := by
  exact FixedPrimeLogs.log647

theorem log649 : Contains FixedConstants.scale ⟨1822672271725540,1822672274540308⟩
    (Real.log (649:ℝ)) := by
  exact FixedLogProducts.product_step (n := 11) (m := 59)
      (a := ⟨674947515400924,674947516752012⟩) (b := ⟨1147724756324616,1147724757788296⟩)
      (by decide) (by decide) FixedPrimeLogs.log11
      log59

theorem log650 : Contains FixedConstants.scale ⟨1823105642489169,1823105647499445⟩
    (Real.log (650:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 325)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1628002056575722,1628002060403802⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log325

theorem log652 : Contains FixedConstants.scale ⟨1823970390204483,1823970394088853⟩
    (Real.log (652:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 326)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1628866804291036,1628866806993210⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log326

theorem log653 : Contains FixedConstants.scale ⟨1824401770689465,1824401772322033⟩
    (Real.log (653:ℝ)) := by
  exact FixedPrimeLogs.log653

theorem log655 : Contains FixedConstants.scale ⟨1825262550542677,1825262553301149⟩
    (Real.log (655:ℝ)) := by
  exact FixedLogProducts.product_step (n := 5) (m := 131)
      (a := ⟨453016498299126,453016499537622⟩) (b := ⟨1372246052243551,1372246053763527⟩)
      (by decide) (by decide) FixedPrimeLogs.log5
      log131

theorem log656 : Contains FixedConstants.scale ⟨1825691953935853,1825691960072021⟩
    (Real.log (656:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 328)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1630588368022406,1630588372976378⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log328

theorem log658 : Contains FixedConstants.scale ⟨1826548804940034,1826548808880704⟩
    (Real.log (658:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 329)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1631445219026587,1631445221785061⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log329

theorem log659 : Contains FixedConstants.scale ⟨1826976254887429,1826976256519997⟩
    (Real.log (659:ℝ)) := by
  exact FixedPrimeLogs.log659

theorem log661 : Contains FixedConstants.scale ⟨1827829210015001,1827829211647569⟩
    (Real.log (661:ℝ)) := by
  exact FixedPrimeLogs.log661

theorem log662 : Contains FixedConstants.scale ⟨1828254719701953,1828254722460421⟩
    (Real.log (662:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 331)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1633151133788506,1633151135364778⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log331

theorem log664 : Contains FixedConstants.scale ⟨1829103814172291,1829103819182559⟩
    (Real.log (664:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 332)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1634000228258844,1634000232086916⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log332

theorem log665 : Contains FixedConstants.scale ⟨1829527403945023,1829527407829399⟩
    (Real.log (665:ℝ)) := by
  exact FixedLogProducts.product_step (n := 5) (m := 133)
      (a := ⟨453016498299126,453016499537622⟩) (b := ⟨1376510905645897,1376510908291777⟩)
      (by decide) (by decide) FixedPrimeLogs.log5
      log133

theorem log667 : Contains FixedConstants.scale ⟨1830372675317452,1830372678132220⟩
    (Real.log (667:ℝ)) := by
  exact FixedLogProducts.product_step (n := 23) (m := 29)
      (a := ⟨882563160700925,882563162108309⟩) (b := ⟨947809514616527,947809516023911⟩)
      (by decide) (by decide) FixedPrimeLogs.log23
      log29

theorem log668 : Contains FixedConstants.scale ⟨1830794360217671,1830794364102039⟩
    (Real.log (668:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 334)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1635690774304224,1635690777006396⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log334

theorem log670 : Contains FixedConstants.scale ⟨1831635840595537,1831635844479909⟩
    (Real.log (670:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 335)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1636532254682090,1636532257384266⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log335

theorem log671 : Contains FixedConstants.scale ⟨1832055639843976,1832055642658744⟩
    (Real.log (671:ℝ)) := by
  exact FixedLogProducts.product_step (n := 11) (m := 61)
      (a := ⟨674947515400924,674947516752012⟩) (b := ⟨1157108124443052,1157108125906732⟩)
      (by decide) (by decide) FixedPrimeLogs.log11
      log61

end F8Direct.FixedIntegerLogs
