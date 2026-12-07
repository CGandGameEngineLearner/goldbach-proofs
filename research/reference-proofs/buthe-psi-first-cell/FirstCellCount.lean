import Tile00
import Tile01
import Tile02
import Tile03
import Tile04
import Tile05
import Tile06
import Tile07
import Tile08
import Tile09
import Tile10
import Tile11
import Tile12
import Tile13
import Tile14
import Tile15
import Tile16
import Tile17
import Tile18
import Tile19
import Tile20
import Tile21
import Tile22
import Tile23
import Tile24
import Tile25
import Tile26
import Tile27
import Tile28
import Tile29
import Tile30
import Tile31
import MacrocellMass
namespace ButheRow.Macrocell
open Chebyshev

private theorem p0 : oddCount 1000000000001 65536 = 4771 := ButheSieve.Tile00.count_eq
private theorem mass0 : (131827:ℝ) ≤ psi 1000000131072 - psi 1000000000000 ∧ psi 1000000131072 - psi 1000000000000 ≤ 131828 := by
  have h := prefixMass (by decide) p0
  exact ⟨(by norm_num : (131827:ℝ) ≤ 4771*27.63102111).trans h.1,
    h.2.trans (by norm_num)⟩
private theorem p1 : oddCount 1000000000001 131072 = 9477 := addCounts (lo := 1000000000001) (w := 65536) (v := 65536) (c := 4771) (d := 4706) p0 ButheSieve.Tile01.count_eq
private theorem mass1 : (261859:ℝ) ≤ psi 1000000262144 - psi 1000000000000 ∧ psi 1000000262144 - psi 1000000000000 ≤ 261860 := by
  have h := prefixMass (by decide) p1
  exact ⟨(by norm_num : (261859:ℝ) ≤ 9477*27.63102111).trans h.1,
    h.2.trans (by norm_num)⟩
private theorem p2 : oddCount 1000000000001 196608 = 14272 := addCounts (lo := 1000000000001) (w := 131072) (v := 65536) (c := 9477) (d := 4795) p1 ButheSieve.Tile02.count_eq
private theorem mass2 : (394349:ℝ) ≤ psi 1000000393216 - psi 1000000000000 ∧ psi 1000000393216 - psi 1000000000000 ≤ 394350 := by
  have h := prefixMass (by decide) p2
  exact ⟨(by norm_num : (394349:ℝ) ≤ 14272*27.63102111).trans h.1,
    h.2.trans (by norm_num)⟩
private theorem p3 : oddCount 1000000000001 262144 = 18999 := addCounts (lo := 1000000000001) (w := 196608) (v := 65536) (c := 14272) (d := 4727) p2 ButheSieve.Tile03.count_eq
private theorem mass3 : (524961:ℝ) ≤ psi 1000000524288 - psi 1000000000000 ∧ psi 1000000524288 - psi 1000000000000 ≤ 524962 := by
  have h := prefixMass (by decide) p3
  exact ⟨(by norm_num : (524961:ℝ) ≤ 18999*27.63102111).trans h.1,
    h.2.trans (by norm_num)⟩
private theorem p4 : oddCount 1000000000001 327680 = 23728 := addCounts (lo := 1000000000001) (w := 262144) (v := 65536) (c := 18999) (d := 4729) p3 ButheSieve.Tile04.count_eq
private theorem mass4 : (655628:ℝ) ≤ psi 1000000655360 - psi 1000000000000 ∧ psi 1000000655360 - psi 1000000000000 ≤ 655629 := by
  have h := prefixMass (by decide) p4
  exact ⟨(by norm_num : (655628:ℝ) ≤ 23728*27.63102111).trans h.1,
    h.2.trans (by norm_num)⟩
private theorem p5 : oddCount 1000000000001 393216 = 28532 := addCounts (lo := 1000000000001) (w := 327680) (v := 65536) (c := 23728) (d := 4804) p4 ButheSieve.Tile05.count_eq
private theorem mass5 : (788368:ℝ) ≤ psi 1000000786432 - psi 1000000000000 ∧ psi 1000000786432 - psi 1000000000000 ≤ 788369 := by
  have h := prefixMass (by decide) p5
  exact ⟨(by norm_num : (788368:ℝ) ≤ 28532*27.63102111).trans h.1,
    h.2.trans (by norm_num)⟩
private theorem p6 : oddCount 1000000000001 458752 = 33282 := addCounts (lo := 1000000000001) (w := 393216) (v := 65536) (c := 28532) (d := 4750) p5 ButheSieve.Tile06.count_eq
private theorem mass6 : (919615:ℝ) ≤ psi 1000000917504 - psi 1000000000000 ∧ psi 1000000917504 - psi 1000000000000 ≤ 919616 := by
  have h := prefixMass (by decide) p6
  exact ⟨(by norm_num : (919615:ℝ) ≤ 33282*27.63102111).trans h.1,
    h.2.trans (by norm_num)⟩
private theorem p7 : oddCount 1000000000001 524288 = 38056 := addCounts (lo := 1000000000001) (w := 458752) (v := 65536) (c := 33282) (d := 4774) p6 ButheSieve.Tile07.count_eq
private theorem mass7 : (1051526:ℝ) ≤ psi 1000001048576 - psi 1000000000000 ∧ psi 1000001048576 - psi 1000000000000 ≤ 1051527 := by
  have h := prefixMass (by decide) p7
  exact ⟨(by norm_num : (1051526:ℝ) ≤ 38056*27.63102111).trans h.1,
    h.2.trans (by norm_num)⟩
private theorem p8 : oddCount 1000000000001 589824 = 42842 := addCounts (lo := 1000000000001) (w := 524288) (v := 65536) (c := 38056) (d := 4786) p7 ButheSieve.Tile08.count_eq
private theorem mass8 : (1183768:ℝ) ≤ psi 1000001179648 - psi 1000000000000 ∧ psi 1000001179648 - psi 1000000000000 ≤ 1183769 := by
  have h := prefixMass (by decide) p8
  exact ⟨(by norm_num : (1183768:ℝ) ≤ 42842*27.63102111).trans h.1,
    h.2.trans (by norm_num)⟩
private theorem p9 : oddCount 1000000000001 655360 = 47558 := addCounts (lo := 1000000000001) (w := 589824) (v := 65536) (c := 42842) (d := 4716) p8 ButheSieve.Tile09.count_eq
private theorem mass9 : (1314076:ℝ) ≤ psi 1000001310720 - psi 1000000000000 ∧ psi 1000001310720 - psi 1000000000000 ≤ 1314077 := by
  have h := prefixMass (by decide) p9
  exact ⟨(by norm_num : (1314076:ℝ) ≤ 47558*27.63102111).trans h.1,
    h.2.trans (by norm_num)⟩
private theorem p10 : oddCount 1000000000001 720896 = 52314 := addCounts (lo := 1000000000001) (w := 655360) (v := 65536) (c := 47558) (d := 4756) p9 ButheSieve.Tile10.count_eq
private theorem mass10 : (1445489:ℝ) ≤ psi 1000001441792 - psi 1000000000000 ∧ psi 1000001441792 - psi 1000000000000 ≤ 1445490 := by
  have h := prefixMass (by decide) p10
  exact ⟨(by norm_num : (1445489:ℝ) ≤ 52314*27.63102111).trans h.1,
    h.2.trans (by norm_num)⟩
private theorem p11 : oddCount 1000000000001 786432 = 57030 := addCounts (lo := 1000000000001) (w := 720896) (v := 65536) (c := 52314) (d := 4716) p10 ButheSieve.Tile11.count_eq
private theorem mass11 : (1575797:ℝ) ≤ psi 1000001572864 - psi 1000000000000 ∧ psi 1000001572864 - psi 1000000000000 ≤ 1575798 := by
  have h := prefixMass (by decide) p11
  exact ⟨(by norm_num : (1575797:ℝ) ≤ 57030*27.63102111).trans h.1,
    h.2.trans (by norm_num)⟩
private theorem p12 : oddCount 1000000000001 851968 = 61780 := addCounts (lo := 1000000000001) (w := 786432) (v := 65536) (c := 57030) (d := 4750) p11 ButheSieve.Tile12.count_eq
private theorem mass12 : (1707044:ℝ) ≤ psi 1000001703936 - psi 1000000000000 ∧ psi 1000001703936 - psi 1000000000000 ≤ 1707045 := by
  have h := prefixMass (by decide) p12
  exact ⟨(by norm_num : (1707044:ℝ) ≤ 61780*27.63102111).trans h.1,
    h.2.trans (by norm_num)⟩
private theorem p13 : oddCount 1000000000001 917504 = 66508 := addCounts (lo := 1000000000001) (w := 851968) (v := 65536) (c := 61780) (d := 4728) p12 ButheSieve.Tile13.count_eq
private theorem mass13 : (1837683:ℝ) ≤ psi 1000001835008 - psi 1000000000000 ∧ psi 1000001835008 - psi 1000000000000 ≤ 1837685 := by
  have h := prefixMass (by decide) p13
  exact ⟨(by norm_num : (1837683:ℝ) ≤ 66508*27.63102111).trans h.1,
    h.2.trans (by norm_num)⟩
private theorem p14 : oddCount 1000000000001 983040 = 71190 := addCounts (lo := 1000000000001) (w := 917504) (v := 65536) (c := 66508) (d := 4682) p13 ButheSieve.Tile14.count_eq
private theorem mass14 : (1967052:ℝ) ≤ psi 1000001966080 - psi 1000000000000 ∧ psi 1000001966080 - psi 1000000000000 ≤ 1967053 := by
  have h := prefixMass (by decide) p14
  exact ⟨(by norm_num : (1967052:ℝ) ≤ 71190*27.63102111).trans h.1,
    h.2.trans (by norm_num)⟩
private theorem p15 : oddCount 1000000000001 1048576 = 75923 := addCounts (lo := 1000000000001) (w := 983040) (v := 65536) (c := 71190) (d := 4733) p14 ButheSieve.Tile15.count_eq
private theorem mass15 : (2097830:ℝ) ≤ psi 1000002097152 - psi 1000000000000 ∧ psi 1000002097152 - psi 1000000000000 ≤ 2097831 := by
  have h := prefixMass (by decide) p15
  exact ⟨(by norm_num : (2097830:ℝ) ≤ 75923*27.63102111).trans h.1,
    h.2.trans (by norm_num)⟩
private theorem p16 : oddCount 1000000000001 1114112 = 80655 := addCounts (lo := 1000000000001) (w := 1048576) (v := 65536) (c := 75923) (d := 4732) p15 ButheSieve.Tile16.count_eq
private theorem mass16 : (2228580:ℝ) ≤ psi 1000002228224 - psi 1000000000000 ∧ psi 1000002228224 - psi 1000000000000 ≤ 2228581 := by
  have h := prefixMass (by decide) p16
  exact ⟨(by norm_num : (2228580:ℝ) ≤ 80655*27.63102111).trans h.1,
    h.2.trans (by norm_num)⟩
private theorem p17 : oddCount 1000000000001 1179648 = 85373 := addCounts (lo := 1000000000001) (w := 1114112) (v := 65536) (c := 80655) (d := 4718) p16 ButheSieve.Tile17.count_eq
private theorem mass17 : (2358943:ℝ) ≤ psi 1000002359296 - psi 1000000000000 ∧ psi 1000002359296 - psi 1000000000000 ≤ 2358944 := by
  have h := prefixMass (by decide) p17
  exact ⟨(by norm_num : (2358943:ℝ) ≤ 85373*27.63102111).trans h.1,
    h.2.trans (by norm_num)⟩
private theorem p18 : oddCount 1000000000001 1245184 = 90136 := addCounts (lo := 1000000000001) (w := 1179648) (v := 65536) (c := 85373) (d := 4763) p17 ButheSieve.Tile18.count_eq
private theorem mass18 : (2490549:ℝ) ≤ psi 1000002490368 - psi 1000000000000 ∧ psi 1000002490368 - psi 1000000000000 ≤ 2490551 := by
  have h := prefixMass (by decide) p18
  exact ⟨(by norm_num : (2490549:ℝ) ≤ 90136*27.63102111).trans h.1,
    h.2.trans (by norm_num)⟩
private theorem p19 : oddCount 1000000000001 1310720 = 94927 := addCounts (lo := 1000000000001) (w := 1245184) (v := 65536) (c := 90136) (d := 4791) p18 ButheSieve.Tile19.count_eq
private theorem mass19 : (2622929:ℝ) ≤ psi 1000002621440 - psi 1000000000000 ∧ psi 1000002621440 - psi 1000000000000 ≤ 2622931 := by
  have h := prefixMass (by decide) p19
  exact ⟨(by norm_num : (2622929:ℝ) ≤ 94927*27.63102111).trans h.1,
    h.2.trans (by norm_num)⟩
private theorem p20 : oddCount 1000000000001 1376256 = 99684 := addCounts (lo := 1000000000001) (w := 1310720) (v := 65536) (c := 94927) (d := 4757) p19 ButheSieve.Tile20.count_eq
private theorem mass20 : (2754370:ℝ) ≤ psi 1000002752512 - psi 1000000000000 ∧ psi 1000002752512 - psi 1000000000000 ≤ 2754372 := by
  have h := prefixMass (by decide) p20
  exact ⟨(by norm_num : (2754370:ℝ) ≤ 99684*27.63102111).trans h.1,
    h.2.trans (by norm_num)⟩
private theorem p21 : oddCount 1000000000001 1441792 = 104383 := addCounts (lo := 1000000000001) (w := 1376256) (v := 65536) (c := 99684) (d := 4699) p20 ButheSieve.Tile21.count_eq
private theorem mass21 : (2884208:ℝ) ≤ psi 1000002883584 - psi 1000000000000 ∧ psi 1000002883584 - psi 1000000000000 ≤ 2884210 := by
  have h := prefixMass (by decide) p21
  exact ⟨(by norm_num : (2884208:ℝ) ≤ 104383*27.63102111).trans h.1,
    h.2.trans (by norm_num)⟩
private theorem p22 : oddCount 1000000000001 1507328 = 109151 := addCounts (lo := 1000000000001) (w := 1441792) (v := 65536) (c := 104383) (d := 4768) p21 ButheSieve.Tile22.count_eq
private theorem mass22 : (3015953:ℝ) ≤ psi 1000003014656 - psi 1000000000000 ∧ psi 1000003014656 - psi 1000000000000 ≤ 3015955 := by
  have h := prefixMass (by decide) p22
  exact ⟨(by norm_num : (3015953:ℝ) ≤ 109151*27.63102111).trans h.1,
    h.2.trans (by norm_num)⟩
private theorem p23 : oddCount 1000000000001 1572864 = 113823 := addCounts (lo := 1000000000001) (w := 1507328) (v := 65536) (c := 109151) (d := 4672) p22 ButheSieve.Tile23.count_eq
private theorem mass23 : (3145045:ℝ) ≤ psi 1000003145728 - psi 1000000000000 ∧ psi 1000003145728 - psi 1000000000000 ≤ 3145047 := by
  have h := prefixMass (by decide) p23
  exact ⟨(by norm_num : (3145045:ℝ) ≤ 113823*27.63102111).trans h.1,
    h.2.trans (by norm_num)⟩
private theorem p24 : oddCount 1000000000001 1638400 = 118578 := addCounts (lo := 1000000000001) (w := 1572864) (v := 65536) (c := 113823) (d := 4755) p23 ButheSieve.Tile24.count_eq
private theorem mass24 : (3276431:ℝ) ≤ psi 1000003276800 - psi 1000000000000 ∧ psi 1000003276800 - psi 1000000000000 ≤ 3276432 := by
  have h := prefixMass (by decide) p24
  exact ⟨(by norm_num : (3276431:ℝ) ≤ 118578*27.63102111).trans h.1,
    h.2.trans (by norm_num)⟩
private theorem p25 : oddCount 1000000000001 1703936 = 123349 := addCounts (lo := 1000000000001) (w := 1638400) (v := 65536) (c := 118578) (d := 4771) p24 ButheSieve.Tile25.count_eq
private theorem mass25 : (3408258:ℝ) ≤ psi 1000003407872 - psi 1000000000000 ∧ psi 1000003407872 - psi 1000000000000 ≤ 3408260 := by
  have h := prefixMass (by decide) p25
  exact ⟨(by norm_num : (3408258:ℝ) ≤ 123349*27.63102111).trans h.1,
    h.2.trans (by norm_num)⟩
private theorem p26 : oddCount 1000000000001 1769472 = 127964 := addCounts (lo := 1000000000001) (w := 1703936) (v := 65536) (c := 123349) (d := 4615) p25 ButheSieve.Tile26.count_eq
private theorem mass26 : (3535775:ℝ) ≤ psi 1000003538944 - psi 1000000000000 ∧ psi 1000003538944 - psi 1000000000000 ≤ 3535777 := by
  have h := prefixMass (by decide) p26
  exact ⟨(by norm_num : (3535775:ℝ) ≤ 127964*27.63102111).trans h.1,
    h.2.trans (by norm_num)⟩
private theorem p27 : oddCount 1000000000001 1835008 = 132695 := addCounts (lo := 1000000000001) (w := 1769472) (v := 65536) (c := 127964) (d := 4731) p26 ButheSieve.Tile27.count_eq
private theorem mass27 : (3666498:ℝ) ≤ psi 1000003670016 - psi 1000000000000 ∧ psi 1000003670016 - psi 1000000000000 ≤ 3666499 := by
  have h := prefixMass (by decide) p27
  exact ⟨(by norm_num : (3666498:ℝ) ≤ 132695*27.63102111).trans h.1,
    h.2.trans (by norm_num)⟩
private theorem p28 : oddCount 1000000000001 1900544 = 137375 := addCounts (lo := 1000000000001) (w := 1835008) (v := 65536) (c := 132695) (d := 4680) p27 ButheSieve.Tile28.count_eq
private theorem mass28 : (3795811:ℝ) ≤ psi 1000003801088 - psi 1000000000000 ∧ psi 1000003801088 - psi 1000000000000 ≤ 3795813 := by
  have h := prefixMass (by decide) p28
  exact ⟨(by norm_num : (3795811:ℝ) ≤ 137375*27.63102111).trans h.1,
    h.2.trans (by norm_num)⟩
private theorem p29 : oddCount 1000000000001 1966080 = 142092 := addCounts (lo := 1000000000001) (w := 1900544) (v := 65536) (c := 137375) (d := 4717) p28 ButheSieve.Tile29.count_eq
private theorem mass29 : (3926147:ℝ) ≤ psi 1000003932160 - psi 1000000000000 ∧ psi 1000003932160 - psi 1000000000000 ≤ 3926148 := by
  have h := prefixMass (by decide) p29
  exact ⟨(by norm_num : (3926147:ℝ) ≤ 142092*27.63102111).trans h.1,
    h.2.trans (by norm_num)⟩
private theorem p30 : oddCount 1000000000001 2031616 = 146818 := addCounts (lo := 1000000000001) (w := 1966080) (v := 65536) (c := 142092) (d := 4726) p29 ButheSieve.Tile30.count_eq
private theorem mass30 : (4056731:ℝ) ≤ psi 1000004063232 - psi 1000000000000 ∧ psi 1000004063232 - psi 1000000000000 ≤ 4056732 := by
  have h := prefixMass (by decide) p30
  exact ⟨(by norm_num : (4056731:ℝ) ≤ 146818*27.63102111).trans h.1,
    h.2.trans (by norm_num)⟩
private theorem p31 : oddCount 1000000000001 2097152 = 151523 := addCounts (lo := 1000000000001) (w := 2031616) (v := 65536) (c := 146818) (d := 4705) p30 ButheSieve.Tile31.count_eq
private theorem mass31 : (4186735:ℝ) ≤ psi 1000004194304 - psi 1000000000000 ∧ psi 1000004194304 - psi 1000000000000 ≤ 4186736 := by
  have h := prefixMass (by decide) p31
  exact ⟨(by norm_num : (4186735:ℝ) ≤ 151523*27.63102111).trans h.1,
    h.2.trans (by norm_num)⟩
private theorem d0 : Drift 1000000000000 1000000000000 1000000131072 (-135193) 137573 :=
  driftCell (L := 0) (U := 131828) (by simp) mass0.2 (by decide) (by decide)
private theorem d1 : Drift 1000000000000 1000000131072 1000000262144 (-135193) 137573 :=
  driftCell (L := 131827) (U := 261860) mass0.1 mass1.2 (by decide) (by decide)
private theorem d2 : Drift 1000000000000 1000000262144 1000000393216 (-135193) 137573 :=
  driftCell (L := 261859) (U := 394350) mass1.1 mass2.2 (by decide) (by decide)
private theorem d3 : Drift 1000000000000 1000000393216 1000000524288 (-135193) 137573 :=
  driftCell (L := 394349) (U := 524962) mass2.1 mass3.2 (by decide) (by decide)
private theorem d4 : Drift 1000000000000 1000000524288 1000000655360 (-135193) 137573 :=
  driftCell (L := 524961) (U := 655629) mass3.1 mass4.2 (by decide) (by decide)
private theorem d5 : Drift 1000000000000 1000000655360 1000000786432 (-135193) 137573 :=
  driftCell (L := 655628) (U := 788369) mass4.1 mass5.2 (by decide) (by decide)
private theorem d6 : Drift 1000000000000 1000000786432 1000000917504 (-135193) 137573 :=
  driftCell (L := 788368) (U := 919616) mass5.1 mass6.2 (by decide) (by decide)
private theorem d7 : Drift 1000000000000 1000000917504 1000001048576 (-135193) 137573 :=
  driftCell (L := 919615) (U := 1051527) mass6.1 mass7.2 (by decide) (by decide)
private theorem d8 : Drift 1000000000000 1000001048576 1000001179648 (-135193) 137573 :=
  driftCell (L := 1051526) (U := 1183769) mass7.1 mass8.2 (by decide) (by decide)
private theorem d9 : Drift 1000000000000 1000001179648 1000001310720 (-135193) 137573 :=
  driftCell (L := 1183768) (U := 1314077) mass8.1 mass9.2 (by decide) (by decide)
private theorem d10 : Drift 1000000000000 1000001310720 1000001441792 (-135193) 137573 :=
  driftCell (L := 1314076) (U := 1445490) mass9.1 mass10.2 (by decide) (by decide)
private theorem d11 : Drift 1000000000000 1000001441792 1000001572864 (-135193) 137573 :=
  driftCell (L := 1445489) (U := 1575798) mass10.1 mass11.2 (by decide) (by decide)
private theorem d12 : Drift 1000000000000 1000001572864 1000001703936 (-135193) 137573 :=
  driftCell (L := 1575797) (U := 1707045) mass11.1 mass12.2 (by decide) (by decide)
private theorem d13 : Drift 1000000000000 1000001703936 1000001835008 (-135193) 137573 :=
  driftCell (L := 1707044) (U := 1837685) mass12.1 mass13.2 (by decide) (by decide)
private theorem d14 : Drift 1000000000000 1000001835008 1000001966080 (-135193) 137573 :=
  driftCell (L := 1837683) (U := 1967053) mass13.1 mass14.2 (by decide) (by decide)
private theorem d15 : Drift 1000000000000 1000001966080 1000002097152 (-135193) 137573 :=
  driftCell (L := 1967052) (U := 2097831) mass14.1 mass15.2 (by decide) (by decide)
private theorem d16 : Drift 1000000000000 1000002097152 1000002228224 (-135193) 137573 :=
  driftCell (L := 2097830) (U := 2228581) mass15.1 mass16.2 (by decide) (by decide)
private theorem d17 : Drift 1000000000000 1000002228224 1000002359296 (-135193) 137573 :=
  driftCell (L := 2228580) (U := 2358944) mass16.1 mass17.2 (by decide) (by decide)
private theorem d18 : Drift 1000000000000 1000002359296 1000002490368 (-135193) 137573 :=
  driftCell (L := 2358943) (U := 2490551) mass17.1 mass18.2 (by decide) (by decide)
private theorem d19 : Drift 1000000000000 1000002490368 1000002621440 (-135193) 137573 :=
  driftCell (L := 2490549) (U := 2622931) mass18.1 mass19.2 (by decide) (by decide)
private theorem d20 : Drift 1000000000000 1000002621440 1000002752512 (-135193) 137573 :=
  driftCell (L := 2622929) (U := 2754372) mass19.1 mass20.2 (by decide) (by decide)
private theorem d21 : Drift 1000000000000 1000002752512 1000002883584 (-135193) 137573 :=
  driftCell (L := 2754370) (U := 2884210) mass20.1 mass21.2 (by decide) (by decide)
private theorem d22 : Drift 1000000000000 1000002883584 1000003014656 (-135193) 137573 :=
  driftCell (L := 2884208) (U := 3015955) mass21.1 mass22.2 (by decide) (by decide)
private theorem d23 : Drift 1000000000000 1000003014656 1000003145728 (-135193) 137573 :=
  driftCell (L := 3015953) (U := 3145047) mass22.1 mass23.2 (by decide) (by decide)
private theorem d24 : Drift 1000000000000 1000003145728 1000003276800 (-135193) 137573 :=
  driftCell (L := 3145045) (U := 3276432) mass23.1 mass24.2 (by decide) (by decide)
private theorem d25 : Drift 1000000000000 1000003276800 1000003407872 (-135193) 137573 :=
  driftCell (L := 3276431) (U := 3408260) mass24.1 mass25.2 (by decide) (by decide)
private theorem d26 : Drift 1000000000000 1000003407872 1000003538944 (-135193) 137573 :=
  driftCell (L := 3408258) (U := 3535777) mass25.1 mass26.2 (by decide) (by decide)
private theorem d27 : Drift 1000000000000 1000003538944 1000003670016 (-135193) 137573 :=
  driftCell (L := 3535775) (U := 3666499) mass26.1 mass27.2 (by decide) (by decide)
private theorem d28 : Drift 1000000000000 1000003670016 1000003801088 (-135193) 137573 :=
  driftCell (L := 3666498) (U := 3795813) mass27.1 mass28.2 (by decide) (by decide)
private theorem d29 : Drift 1000000000000 1000003801088 1000003932160 (-135193) 137573 :=
  driftCell (L := 3795811) (U := 3926148) mass28.1 mass29.2 (by decide) (by decide)
private theorem d30 : Drift 1000000000000 1000003932160 1000004063232 (-135193) 137573 :=
  driftCell (L := 3926147) (U := 4056732) mass29.1 mass30.2 (by decide) (by decide)
private theorem d31 : Drift 1000000000000 1000004063232 1000004194304 (-135193) 137573 :=
  driftCell (L := 4056731) (U := 4186736) mass30.1 mass31.2 (by decide) (by decide)
theorem prime_count : oddCount (A+1) 2097152 = 151523 := p31
theorem massBounds : (4186735:ℝ) ≤ psi B - psi A ∧ psi B - psi A ≤ 4186736 :=
  psiMassOfCount prime_count
theorem centered : Drift A A B (-135193) 137573 :=
  (Drift.join (Drift.join (Drift.join (Drift.join (Drift.join d0 d1) (Drift.join d2 d3)) (Drift.join (Drift.join d4 d5) (Drift.join d6 d7))) (Drift.join (Drift.join (Drift.join d8 d9) (Drift.join d10 d11)) (Drift.join (Drift.join d12 d13) (Drift.join d14 d15)))) (Drift.join (Drift.join (Drift.join (Drift.join d16 d17) (Drift.join d18 d19)) (Drift.join (Drift.join d20 d21) (Drift.join d22 d23))) (Drift.join (Drift.join (Drift.join d24 d25) (Drift.join d26 d27)) (Drift.join (Drift.join d28 d29) (Drift.join d30 d31)))))
theorem buthe_of_anchor (anchor : |psi A - (A:ℝ)| ≤ 500000) {t : ℝ}
    (ha : (A:ℝ) ≤ t) (hb : t ≤ B) :
    -(0.80:ℝ) ≤ (t-psi t)/Real.sqrt t ∧ (t-psi t)/Real.sqrt t ≤ 0.81 := by
  obtain ⟨lo,hi⟩ := centered t ha hb
  obtain ⟨al,au⟩ := abs_le.mp anchor
  have ht : (1000000:ℝ) ≤ Real.sqrt t := (Real.le_sqrt (by norm_num) (by dsimp [A] at ha; linarith)).2
    (le_trans (by norm_num [A] : (1000000:ℝ)^2 ≤ A) ha)
  have pos : 0 < Real.sqrt t := by linarith
  norm_num [A] at lo hi al au
  constructor
  · apply (le_div_iff₀ pos).2; linarith only [lo,au,ht]
  · apply (div_le_iff₀ pos).2; linarith only [hi,al,ht]
end ButheRow.Macrocell
