import Conjectures.Goldbach.F8Direct.FixedLogProducts
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs00
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs01
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs02
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs03
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs04
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs05
import Conjectures.Goldbach.F8Direct.FixedPrimeLogs06
import Conjectures.Goldbach.F8Direct.FixedIntegerLogs19

namespace F8Direct.FixedIntegerLogs
open FixedPoint

theorem log961 : Contains FixedConstants.scale ⟨1933162935400682,1933162938215450⟩
    (Real.log (961:ℝ)) := by
  exact FixedLogProducts.product_step (n := 31) (m := 31)
      (a := ⟨966581467700341,966581469107725⟩) (b := ⟨966581467700341,966581469107725⟩)
      (by decide) (by decide) FixedPrimeLogs.log31
      log31

theorem log962 : Contains FixedConstants.scale ⟨1933455680549736,1933455684490406⟩
    (Real.log (962:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 481)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1738352094636289,1738352097394763⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log481

theorem log964 : Contains FixedConstants.scale ⟨1934040260150736,1934040264091402⟩
    (Real.log (964:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 482)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1738936674237289,1738936676995759⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log482

theorem log965 : Contains FixedConstants.scale ⟨1934332095863770,1934332098678540⟩
    (Real.log (965:ℝ)) := by
  exact FixedLogProducts.product_step (n := 5) (m := 193)
      (a := ⟨453016498299126,453016499537622⟩) (b := ⟨1481315597564644,1481315599140918⟩)
      (by decide) (by decide) FixedPrimeLogs.log5
      log193

theorem log967 : Contains FixedConstants.scale ⟨1934914860561486,1934914862250350⟩
    (Real.log (967:ℝ)) := by
  exact FixedPrimeLogs.log967

theorem log968 : Contains FixedConstants.scale ⟨1935205788542189,1935205794790953⟩
    (Real.log (968:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 484)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1740102202628742,1740102207695310⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log484

theorem log970 : Contains FixedConstants.scale ⟨1935786749580734,1935786753521402⟩
    (Real.log (970:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 485)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1740683163667287,1740683166425759⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log485

theorem log971 : Contains FixedConstants.scale ⟨1936076781619934,1936076783308798⟩
    (Real.log (971:ℝ)) := by
  exact FixedPrimeLogs.log971

theorem log973 : Contains FixedConstants.scale ⟨1936655947880064,1936655950694832⟩
    (Real.log (973:ℝ)) := by
  exact FixedLogProducts.product_step (n := 7) (m := 139)
      (a := ⟨547725013237109,547725014531901⟩) (b := ⟨1388930934642955,1388930936162931⟩)
      (by decide) (by decide) FixedPrimeLogs.log7
      log139

theorem log974 : Contains FixedConstants.scale ⟨1936945085015620,1936945087830384⟩
    (Real.log (974:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 487)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1741841499102173,1741841500734741⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log487

theorem log976 : Contains FixedConstants.scale ⟨1937522468096840,1937522474289304⟩
    (Real.log (976:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 488)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1742418882183393,1742418887193661⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log488

theorem log977 : Contains FixedConstants.scale ⟨1937810719197906,1937810720886770⟩
    (Real.log (977:ℝ)) := by
  exact FixedPrimeLogs.log977

theorem log979 : Contains FixedConstants.scale ⟨1938386332278629,1938386335149693⟩
    (Real.log (979:ℝ)) := by
  exact FixedLogProducts.product_step (n := 11) (m := 89)
      (a := ⟨674947515400924,674947516752012⟩) (b := ⟨1263438816877705,1263438818397681⟩)
      (by decide) (by decide) FixedPrimeLogs.log11
      log89

theorem log980 : Contains FixedConstants.scale ⟨1938673696600238,1938673702792710⟩
    (Real.log (980:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 490)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1743570110686791,1743570115697067⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log490

theorem log982 : Contains FixedConstants.scale ⟨1939247551651404,1939247554466168⟩
    (Real.log (982:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 491)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1744143965737957,1744143967370525⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log491

theorem log983 : Contains FixedConstants.scale ⟨1939534040765002,1939534042453866⟩
    (Real.log (983:ℝ)) := by
  exact FixedPrimeLogs.log983

theorem log985 : Contains FixedConstants.scale ⟨1940106144010322,1940106146825090⟩
    (Real.log (985:ℝ)) := by
  exact FixedLogProducts.product_step (n := 5) (m := 197)
      (a := ⟨453016498299126,453016499537622⟩) (b := ⟨1487089645711196,1487089647287468⟩)
      (by decide) (by decide) FixedPrimeLogs.log5
      log197

theorem log986 : Contains FixedConstants.scale ⟨1940391759886482,1940391763827150⟩
    (Real.log (986:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 493)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1745288173973035,1745288176731507⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log493

theorem log988 : Contains FixedConstants.scale ⟨1940962124213152,1940962129279720⟩
    (Real.log (988:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 494)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1745858538299705,1745858542184077⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log494

theorem log989 : Contains FixedConstants.scale ⟨1941246874963031,1941246877834095⟩
    (Real.log (989:ℝ)) := by
  exact FixedLogProducts.product_step (n := 23) (m := 43)
      (a := ⟨882563160700925,882563162108309⟩) (b := ⟨1058683714262106,1058683715725786⟩)
      (by decide) (by decide) FixedPrimeLogs.log23
      log43

theorem log991 : Contains FixedConstants.scale ⟨1941815512033340,1941815513722204⟩
    (Real.log (991:ℝ)) := by
  exact FixedPrimeLogs.log991

theorem log992 : Contains FixedConstants.scale ⟨1942099397267576,1942099404585940⟩
    (Real.log (992:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 496)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1746995811354129,1746995817490297⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log496

theorem log994 : Contains FixedConstants.scale ⟨1942666317530168,1942666321470836⟩
    (Real.log (994:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 497)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1747562731616721,1747562734375193⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log497

theorem log995 : Contains FixedConstants.scale ⟨1942949349767820,1942949352582590⟩
    (Real.log (995:ℝ)) := by
  exact FixedLogProducts.product_step (n := 5) (m := 199)
      (a := ⟨453016498299126,453016499537622⟩) (b := ⟨1489932851468694,1489932853044968⟩)
      (by decide) (by decide) FixedPrimeLogs.log5
      log199

theorem log997 : Contains FixedConstants.scale ⟨1943514561317236,1943514563006100⟩
    (Real.log (997:ℝ)) := by
  exact FixedPrimeLogs.log997

theorem log998 : Contains FixedConstants.scale ⟨1943796741205700,1943796744020464⟩
    (Real.log (998:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 499)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1748693155292253,1748693156924821⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log499

theorem log1000 : Contains FixedConstants.scale ⟨1944360252637719,1944360259899795⟩
    (Real.log (1000:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 500)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1749256666724272,1749256672804152⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log500

theorem log1001 : Contains FixedConstants.scale ⟨1944641588615503,1944641592612471⟩
    (Real.log (1001:ℝ)) := by
  exact FixedLogProducts.product_step (n := 7) (m := 143)
      (a := ⟨547725013237109,547725014531901⟩) (b := ⟨1396916575378394,1396916578080570⟩)
      (by decide) (by decide) FixedPrimeLogs.log7
      log143

theorem log1003 : Contains FixedConstants.scale ⟨1945203415681124,1945203418495892⟩
    (Real.log (1003:ℝ)) := by
  exact FixedLogProducts.product_step (n := 17) (m := 59)
      (a := ⟨797478659356508,797478660707596⟩) (b := ⟨1147724756324616,1147724757788296⟩)
      (by decide) (by decide) FixedPrimeLogs.log17
      log59

theorem log1004 : Contains FixedConstants.scale ⟨1945483908391722,1945483912332386⟩
    (Real.log (1004:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 502)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1750380322478275,1750380325236743⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log502

theorem log1006 : Contains FixedConstants.scale ⟨1946044058346920,1946044061161684⟩
    (Real.log (1006:ℝ)) := by
  exact FixedLogProducts.product_step (n := 2) (m := 503)
      (a := ⟨195103585913447,195103587095643⟩) (b := ⟨1750940472433473,1750940474066041⟩)
      (by decide) (by decide) FixedPrimeLogs.log2
      log503

theorem log1007 : Contains FixedConstants.scale ⟨1946323715574804,1946323718389572⟩
    (Real.log (1007:ℝ)) := by
  exact FixedLogProducts.product_step (n := 19) (m := 53)
      (a := ⟨828785892408788,828785893759876⟩) (b := ⟨1117537823166016,1117537824629696⟩)
      (by decide) (by decide) FixedPrimeLogs.log19
      log53

end F8Direct.FixedIntegerLogs
