import Conjectures.Goldbach.F8Direct.FixedLogProducts
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs00
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs01
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs02
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs03
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs04
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs05
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs06
import Conjectures.Goldbach.F8Direct.FixedIntegerLogs15

namespace F8Direct.FixedIntegerLogs
open FixedPoint

theorem log769 : Contains FixedConstants.scale ⟨1870426825031564,1870426826720430⟩
    (Real.log (769:ℝ)) := by
  exact FixedPrimeLogs.log769

theorem log770 : Contains FixedConstants.scale ⟨1870792612850606,1870792617917178⟩
    (Real.log (770:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 385)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1675689026937159,1675689030821535⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log385

theorem log772 : Contains FixedConstants.scale ⟨1871522769391538,1871522773332204⟩
    (Real.log (772:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 386)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1676419183478091,1676419186236561⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log386

theorem log773 : Contains FixedConstants.scale ⟨1871887139470190,1871887141159056⟩
    (Real.log (773:ℝ)) := by
  exact FixedPrimeLogs.log773

theorem log775 : Contains FixedConstants.scale ⟨1872614464298593,1872614468182969⟩
    (Real.log (775:ℝ)) := by
  exact FixedLogProducts.product_step (n := 5) (m := 155)
      (a := ⟨453016498299126,453016499537622⟩) (b := ⟨1419597965999467,1419597968645347⟩)
      (by decide) (by decide) FixedPrimeLogs.log5
      log155

theorem log776 : Contains FixedConstants.scale ⟨1872977423108502,1872977428175066⟩
    (Real.log (776:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 388)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1677873837195055,1677873841079423⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log388

theorem log778 : Contains FixedConstants.scale ⟨1873701941948964,1873701944763728⟩
    (Real.log (778:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 389)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1678598356035517,1678598357668085⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log389

theorem log779 : Contains FixedConstants.scale ⟨1874063502690853,1874063505449325⟩
    (Real.log (779:ℝ)) := by
  exact FixedLogProducts.product_step (n := 19) (m := 41)
      (a := ⟨828785892408788,828785893759876⟩) (b := ⟨1045277610282065,1045277611689449⟩)
      (by decide) (by decide) FixedPrimeLogs.log19
      log41

theorem log781 : Contains FixedConstants.scale ⟨1874785233780536,1874785236595304⟩
    (Real.log (781:ℝ)) := by
  exact FixedLogProducts.product_step (n := 11) (m := 71)
      (a := ⟨674947515400924,674947516752012⟩) (b := ⟨1199837718379612,1199837719843292⟩)
      (by decide) (by decide) FixedPrimeLogs.log11
      log71

theorem log782 : Contains FixedConstants.scale ⟨1875145405970880,1875145409911548⟩
    (Real.log (782:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 391)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1680041820057433,1680041822815905⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log391

theorem log784 : Contains FixedConstants.scale ⟨1875864370128006,1875864377446374⟩
    (Real.log (784:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 392)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1680760784214559,1680760790350731⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log392

theorem log785 : Contains FixedConstants.scale ⟨1876223167838541,1876223170597013⟩
    (Real.log (785:ℝ)) := by
  exact FixedLogProducts.product_step (n := 5) (m := 157)
      (a := ⟨453016498299126,453016499537622⟩) (b := ⟨1423206669539415,1423206671059391⟩)
      (by decide) (by decide) FixedPrimeLogs.log5
      log157

theorem log787 : Contains FixedConstants.scale ⟨1876939390074116,1876939391762980⟩
    (Real.log (787:ℝ)) := by
  exact FixedPrimeLogs.log787

theorem log788 : Contains FixedConstants.scale ⟨1877296817538090,1877296821478754⟩
    (Real.log (788:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 394)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1682193231624643,1682193234383111⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log394

theorem log790 : Contains FixedConstants.scale ⟨1878010315988571,1878010319872943⟩
    (Real.log (790:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 395)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1682906730075124,1682906732777300⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log395

theorem log791 : Contains FixedConstants.scale ⟨1878366388647058,1878366391461826⟩
    (Real.log (791:ℝ)) := by
  exact FixedLogProducts.product_step (n := 7) (m := 113)
      (a := ⟨547725013237109,547725014531901⟩) (b := ⟨1330641375409949,1330641376929925⟩)
      (by decide) (by decide) FixedPrimeLogs.log7
      log113

theorem log793 : Contains FixedConstants.scale ⟨1879077184420522,1879077187235290⟩
    (Real.log (793:ℝ)) := by
  exact FixedLogProducts.product_step (n := 13) (m := 61)
      (a := ⟨721969059977470,721969061328558⟩) (b := ⟨1157108124443052,1157108125906732⟩)
      (by decide) (by decide) FixedPrimeLogs.log13
      log61

theorem log794 : Contains FixedConstants.scale ⟨1879431910336132,1879431913150896⟩
    (Real.log (794:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 397)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1684328324422685,1684328326055253⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log397

theorem log796 : Contains FixedConstants.scale ⟨1880140023295588,1880140027236254⟩
    (Real.log (796:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 398)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1685036437382141,1685036440140611⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log398

theorem log797 : Contains FixedConstants.scale ⟨1880493414269174,1880493415958038⟩
    (Real.log (797:ℝ)) := by
  exact FixedPrimeLogs.log797

theorem log799 : Contains FixedConstants.scale ⟨1881198865145986,1881198867960756⟩
    (Real.log (799:ℝ)) := by
  exact FixedLogProducts.product_step (n := 17) (m := 47)
      (a := ⟨797478659356508,797478660707596⟩) (b := ⟨1083720205789478,1083720207253160⟩)
      (by decide) (by decide) FixedPrimeLogs.log17
      log47

theorem log800 : Contains FixedConstants.scale ⟨1881550926165487,1881550934553459⟩
    (Real.log (800:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 400)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1686447340252040,1686447347457816⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log400

theorem log802 : Contains FixedConstants.scale ⟨1882253738247302,1882253741062068⟩
    (Real.log (802:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 401)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1687150152333855,1687150153966425⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log401

theorem log803 : Contains FixedConstants.scale ⟨1882604485940606,1882604488755374⟩
    (Real.log (803:ℝ)) := by
  exact FixedLogProducts.product_step (n := 11) (m := 73)
      (a := ⟨674947515400924,674947516752012⟩) (b := ⟨1207656970539682,1207656972003362⟩)
      (by decide) (by decide) FixedPrimeLogs.log11
      log73

theorem log805 : Contains FixedConstants.scale ⟨1883304672237160,1883304676177832⟩
    (Real.log (805:ℝ)) := by
  exact FixedLogProducts.product_step (n := 5) (m := 161)
      (a := ⟨453016498299126,453016499537622⟩) (b := ⟨1430288173938034,1430288176640210⟩)
      (by decide) (by decide) FixedPrimeLogs.log5
      log161

theorem log806 : Contains FixedConstants.scale ⟨1883654113591258,1883654117531926⟩
    (Real.log (806:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 403)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1688550527677811,1688550530436283⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log403

theorem log808 : Contains FixedConstants.scale ⟨1884351696970796,1884351702037360⟩
    (Real.log (808:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 404)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1689248111057349,1689248114941717⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log404

theorem log809 : Contains FixedConstants.scale ⟨1884699843387654,1884699845076518⟩
    (Real.log (809:ℝ)) := by
  exact FixedPrimeLogs.log809

theorem log811 : Contains FixedConstants.scale ⟨1885394843683240,1885394845372104⟩
    (Real.log (811:ℝ)) := by
  exact FixedPrimeLogs.log811

theorem log812 : Contains FixedConstants.scale ⟨1885741699680530,1885741704747098⟩
    (Real.log (812:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 406)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1690638113767083,1690638117651455⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log406

theorem log814 : Contains FixedConstants.scale ⟨1886434135973190,1886434139913860⟩
    (Real.log (814:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 407)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1691330550059743,1691330552818217⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log407

theorem log815 : Contains FixedConstants.scale ⟨1886779716676715,1886779719435189⟩
    (Real.log (815:ℝ)) := by
  exact FixedLogProducts.product_step (n := 5) (m := 163)
      (a := ⟨453016498299126,453016499537622⟩) (b := ⟨1433763218377589,1433763219897567⟩)
      (by decide) (by decide) FixedPrimeLogs.log5
      log163

end F8Direct.FixedIntegerLogs
