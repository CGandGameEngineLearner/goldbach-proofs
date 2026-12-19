import Conjectures.Goldbach.F8Direct.FixedLogProducts
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs00
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs01
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs02
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs03
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs04
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs05
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs06
import Conjectures.Goldbach.F8Direct.FixedIntegerLogs14

namespace F8Direct.FixedIntegerLogs
open FixedPoint

theorem log721 : Contains FixedConstants.scale ⟨1852285246494914,1852285249309684⟩
    (Real.log (721:ℝ)) := by
  exact FixedLogProducts.product_step (n := 7) (m := 103)
      (a := ⟨547725013237109,547725014531901⟩) (b := ⟨1304560233257805,1304560234777783⟩)
      (by decide) (by decide) FixedPrimeLogs.log7
      log103

theorem log722 : Contains FixedConstants.scale ⟨1852675370731023,1852675374615395⟩
    (Real.log (722:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 361)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1657571784817576,1657571787519752⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log361

theorem log724 : Contains FixedConstants.scale ⟨1853454001844720,1853454005785384⟩
    (Real.log (724:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 362)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1658350415931273,1658350418689741⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log362

theorem log725 : Contains FixedConstants.scale ⟨1853842511214779,1853842515099155⟩
    (Real.log (725:ℝ)) := by
  exact FixedLogProducts.product_step (n := 5) (m := 145)
      (a := ⟨453016498299126,453016499537622⟩) (b := ⟨1400826012915653,1400826015561533⟩)
      (by decide) (by decide) FixedPrimeLogs.log5
      log145

theorem log727 : Contains FixedConstants.scale ⟨1854617925965586,1854617927654452⟩
    (Real.log (727:ℝ)) := by
  exact FixedPrimeLogs.log727

theorem log728 : Contains FixedConstants.scale ⟨1855004830954920,1855004837147388⟩
    (Real.log (728:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 364)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1659901245041473,1659901250051745⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log364

theorem log730 : Contains FixedConstants.scale ⟨1855777054752255,1855777058636627⟩
    (Real.log (730:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 365)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1660673468838808,1660673471540984⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log365

theorem log731 : Contains FixedConstants.scale ⟨1856162373618614,1856162376433382⟩
    (Real.log (731:ℝ)) := by
  exact FixedLogProducts.product_step (n := 17) (m := 43)
      (a := ⟨797478659356508,797478660707596⟩) (b := ⟨1058683714262106,1058683715725786⟩)
      (by decide) (by decide) FixedPrimeLogs.log17
      log43

theorem log733 : Contains FixedConstants.scale ⟨1856931431947824,1856931433636688⟩
    (Real.log (733:ℝ)) := by
  exact FixedPrimeLogs.log733

theorem log734 : Contains FixedConstants.scale ⟨1857315173743688,1857315176558452⟩
    (Real.log (734:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 367)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1662211587830241,1662211589462809⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log367

theorem log736 : Contains FixedConstants.scale ⟨1858081090268160,1858081097586524⟩
    (Real.log (736:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 368)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1662977504354713,1662977510490881⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log368

theorem log737 : Contains FixedConstants.scale ⟨1858463271783888,1858463274598656⟩
    (Real.log (737:ℝ)) := by
  exact FixedLogProducts.product_step (n := 11) (m := 67)
      (a := ⟨674947515400924,674947516752012⟩) (b := ⟨1183515756382964,1183515757846644⟩)
      (by decide) (by decide) FixedPrimeLogs.log11
      log67

theorem log739 : Contains FixedConstants.scale ⟨1859226077617464,1859226079306328⟩
    (Real.log (739:ℝ)) := by
  exact FixedPrimeLogs.log739

theorem log740 : Contains FixedConstants.scale ⟨1859606704784839,1859606709795113⟩
    (Real.log (740:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 370)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1664503118871392,1664503122699470⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log370

theorem log742 : Contains FixedConstants.scale ⟨1860366422316572,1860366426257240⟩
    (Real.log (742:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 371)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1665262836403125,1665262839161597⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log371

theorem log743 : Contains FixedConstants.scale ⟨1860745514379342,1860745516068208⟩
    (Real.log (743:ℝ)) := by
  exact FixedPrimeLogs.log743

theorem log745 : Contains FixedConstants.scale ⟨1861502167462151,1861502170220623⟩
    (Real.log (745:ℝ)) := by
  exact FixedLogProducts.product_step (n := 5) (m := 149)
      (a := ⟨453016498299126,453016499537622⟩) (b := ⟨1408485669163025,1408485670683001⟩)
      (by decide) (by decide) FixedPrimeLogs.log5
      log149

theorem log746 : Contains FixedConstants.scale ⟨1861879732852694,1861879735667458⟩
    (Real.log (746:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 373)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1666776146939247,1666776148571815⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log373

theorem log748 : Contains FixedConstants.scale ⟨1862633346584326,1862633351650894⟩
    (Real.log (748:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 374)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1667529760670879,1667529764555251⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log374

theorem log749 : Contains FixedConstants.scale ⟨1863009399825812,1863009402640580⟩
    (Real.log (749:ℝ)) := by
  exact FixedLogProducts.product_step (n := 7) (m := 107)
      (a := ⟨547725013237109,547725014531901⟩) (b := ⟨1315284386588703,1315284388108679⟩)
      (by decide) (by decide) FixedPrimeLogs.log7
      log107

theorem log751 : Contains FixedConstants.scale ⟨1863760000772650,1863760002461514⟩
    (Real.log (751:ℝ)) := by
  exact FixedPrimeLogs.log751

theorem log752 : Contains FixedConstants.scale ⟨1864134549443266,1864134555635732⟩
    (Real.log (752:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 376)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1669030963529819,1669030968540089⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log376

theorem log754 : Contains FixedConstants.scale ⟨1864882160507444,1864882164448112⟩
    (Real.log (754:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 377)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1669778574593997,1669778577352469⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log377

theorem log755 : Contains FixedConstants.scale ⟨1865255222753105,1865255225511577⟩
    (Real.log (755:ℝ)) := by
  exact FixedLogProducts.product_step (n := 5) (m := 151)
      (a := ⟨453016498299126,453016499537622⟩) (b := ⟨1412238724453979,1412238725973955⟩)
      (by decide) (by decide) FixedPrimeLogs.log5
      log151

theorem log757 : Contains FixedConstants.scale ⟨1865999866517980,1865999868206844⟩
    (Real.log (757:ℝ)) := by
  exact FixedPrimeLogs.log757

theorem log758 : Contains FixedConstants.scale ⟨1866371450136620,1866371452951384⟩
    (Real.log (758:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 379)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1671267864223173,1671267865855741⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log379

theorem log760 : Contains FixedConstants.scale ⟨1867113148448255,1867113154584427⟩
    (Real.log (760:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 380)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1672009562534808,1672009567488784⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log380

theorem log761 : Contains FixedConstants.scale ⟨1867483269037882,1867483270726746⟩
    (Real.log (761:ℝ)) := by
  exact FixedPrimeLogs.log761

theorem log763 : Contains FixedConstants.scale ⟨1868222048364798,1868222051179566⟩
    (Real.log (763:ℝ)) := by
  exact FixedLogProducts.product_step (n := 7) (m := 109)
      (a := ⟨547725013237109,547725014531901⟩) (b := ⟨1320497035127689,1320497036647665⟩)
      (by decide) (by decide) FixedPrimeLogs.log7
      log109

theorem log764 : Contains FixedConstants.scale ⟨1868590711871774,1868590715812438⟩
    (Real.log (764:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 382)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1673487125958327,1673487128716795⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log382

theorem log766 : Contains FixedConstants.scale ⟨1869326595145860,1869326597960624⟩
    (Real.log (766:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 383)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1674223009232413,1674223010864981⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log383

theorem log767 : Contains FixedConstants.scale ⟨1869693816302086,1869693819116854⟩
    (Real.log (767:ℝ)) := by
  exact FixedLogProducts.product_step (n := 13) (m := 59)
      (a := ⟨721969059977470,721969061328558⟩) (b := ⟨1147724756324616,1147724757788296⟩)
      (by decide) (by decide) FixedPrimeLogs.log13
      log59

end F8Direct.FixedIntegerLogs
